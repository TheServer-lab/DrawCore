# drawcore_full_fixed_grid_snap.py
# Run: pip install PySide6 ; python drawcore_full_fixed_grid_snap.py

import sys, math, time, zipfile, json
from PySide6.QtCore import Qt, QPoint, QRect, QSize, QEvent, QRectF, QByteArray, QBuffer, QIODevice, QTimer
from PySide6.QtGui import QColor, QImage, QPainter, QPen, QAction, QPixmap, QIcon, QCursor, QKeySequence, QFont, QTransform, QPolygon, QTextDocument, QGuiApplication
from PySide6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QFileDialog, QHBoxLayout, QVBoxLayout,
    QPushButton, QLabel, QSlider, QMessageBox, QToolBar, QDockWidget, QFrame, QTextEdit,
    QListWidget, QListWidgetItem, QInputDialog, QComboBox, QStatusBar, QSpinBox, QCheckBox
)

# --- Constants
DEFAULT_CANVAS_SIZE = (1024, 768)
ICON_SIZE = 28
UNDO_STACK_LIMIT = 120

# --- Tools
class Tool:
    BRUSH = 'Brush'
    LINE = 'Line'
    RECT = 'Rect'
    ELLIPSE = 'Ellipse'
    ARROW = 'Arrow'
    POLYGON = 'Polygon'
    POLYLINE = 'Polyline'
    SELECTION = 'Selection'
    TEXT = 'Text'
    ERASER = 'Eraser'
    PAN = 'Pan'

# --- Small helpers
def clamp(a, b, x): return max(a, min(b, x))

def make_icon_pixmap(kind, color=QColor('black'), size=ICON_SIZE):
    pm = QPixmap(size, size); pm.fill(Qt.transparent); p = QPainter(pm); pen = QPen(color, 2); p.setPen(pen)
    cx = size//2; cy = size//2; r = size//3
    if kind == 'brush': p.setBrush(color); p.drawEllipse(cx-r//2, cy-r//2, r, r)
    elif kind == 'line': p.drawLine(4, size-6, size-4, 6)
    elif kind == 'rect': p.drawRect(6,6,size-12,size-12)
    elif kind == 'ellipse': p.drawEllipse(6,6,size-12,size-12)
    elif kind == 'text': p.drawText(pm.rect(), Qt.AlignCenter, 'T')
    elif kind == 'select': p.drawRect(6,6,size-12,size-12)
    elif kind == 'eraser': p.setBrush(QColor('white')); p.drawRect(6,6,size-12,size-12)
    elif kind == 'arrow': p.drawLine(4, size-6, size-4, 6); p.drawPolygon(QPolygon([QPoint(size-5,6), QPoint(size-9,10), QPoint(size-1,10)]))
    elif kind == 'poly':
        for i in range(5):
            ang = 2*math.pi*i/5; x = cx + int((r-4)*math.cos(ang)); y = cy + int((r-4)*math.sin(ang)); p.drawPoint(x,y)
    elif kind == 'pan': p.drawEllipse(cx-6, cy-6, 12, 12)
    p.end(); return pm

def eye_icon(open=True, size=16):
    pm = QPixmap(size, size); pm.fill(Qt.transparent); p = QPainter(pm); pen = QPen(QColor('black'), 1); p.setPen(pen)
    w=size; h=size
    p.drawArc(1, h//3-1, w-2, h//3*2, 0*16, 180*16); p.drawArc(1, h//3+1, w-2, h//3*2, 180*16, 180*16)
    p.drawEllipse(w//2-3, h//2-3, 6, 6)
    if not open: pen = QPen(QColor('black'), 2); p.setPen(pen); p.drawLine(2, h-3, w-3, 2)
    p.end(); return QIcon(pm)

# --- PaintCanvas
class PaintCanvas(QWidget):
    def __init__(self, parent=None, size=DEFAULT_CANVAS_SIZE):
        super().__init__(parent)
        self.setAttribute(Qt.WA_StaticContents); self.setFocusPolicy(Qt.StrongFocus)
        self.size_px = size

        # Layers: background first
        bg = {'name':'Background', 'image': QImage(size[0], size[1], QImage.Format_ARGB32), 'visible': True, 'opacity':1.0, 'objects': []}
        bg['image'].fill(QColor('white'))
        self.layers = [bg]; self.active_layer = 0

        # View & drawing state
        self.scale = 1.0; self.view_offset = QPoint(0,0)
        self.tool = Tool.BRUSH; self.pen_color = QColor('black'); self.pen_width = 4; self.eraser_size = 12
        self.brush_mode = 'Hard'

        # undo/redo
        self._undo_stack = []; self._redo_stack = []; self._undo_desc = []; self._redo_desc = []

        # Grid & snapping (make colors more visible)
        self.grid_enabled = True; self.grid_size = 20; self.grid_major = 5
        self.grid_color_minor = QColor(200,200,200,140)   # visible on white
        self.grid_color_major = QColor(150,150,150,200)
        self.snap_enabled = True; self.snap_threshold = 8; self.last_snap_point = None

        # interaction
        self.drawing = False; self.last_point = QPoint(); self.start_point = QPoint(); self.temp_image = None

        # selection/text/polyline/pan states
        self.selection_rect = None; self.selection_image = None; self.selection_angle = 0.0; self.selection_mode = None
        self.selection_move_start = None; self.selection_original_rect = None; self.selection_original_image = None
        self.selection_resize_handle = None; self.selection_original_angle = 0.0
        self.active_text_edit = None; self._editing_text_obj = None
        self.poly_points = []
        self._pan_last_widget = None; self._is_panning = False

        # Stable paint throttle: single timer at target FPS
        self._last_paint_time = 0.0; self._target_fps = 60.0
        self._min_frame_time = 1.0 / float(self._target_fps); self._pending_update = False
        self._paint_timer = QTimer(self); self._paint_timer.setInterval(int(1000.0/self._target_fps)); self._paint_timer.setSingleShot(False)
        self._paint_timer.timeout.connect(self._on_paint_timer)

        self.setMinimumSize(size[0], size[1])

    # --- paint scheduler
    def schedule_update(self):
        now = time.time(); elapsed = now - getattr(self, '_last_paint_time', 0.0)
        if elapsed >= self._min_frame_time:
            self._last_paint_time = now; super().update()
        else:
            self._pending_update = True
            if not self._paint_timer.isActive(): self._paint_timer.start()

    def _on_paint_timer(self):
        if getattr(self, '_pending_update', False) or getattr(self, 'drawing', False) or getattr(self, '_is_panning', False):
            self._pending_update = False; self._last_paint_time = time.time(); super().update()
        else:
            self._paint_timer.stop()

    # --- layers / composite helpers (used elsewhere)
    def composite_image(self, include_objects=True):
        out = QImage(self.size_px[0], self.size_px[1], QImage.Format_ARGB32); out.fill(Qt.transparent)
        p = QPainter(out)
        for layer in self.layers:
            if not layer.get('visible', True): continue
            img = layer['image']; op = float(layer.get('opacity', 1.0))
            if op >= 0.999: p.drawImage(0,0,img)
            else: p.save(); p.setOpacity(op); p.drawImage(0,0,img); p.restore()
            if include_objects:
                for obj in layer.get('objects', []):
                    if obj.get('type') == 'text':
                        p.save(); p.translate(obj['rect'].left(), obj['rect'].top())
                        doc = QTextDocument(); doc.setHtml(obj.get('html','')); doc.setTextWidth(obj['rect'].width()); p.setRenderHint(QPainter.TextAntialiasing, True)
                        doc.drawContents(p, QRectF(0,0,obj['rect'].width(), obj['rect'].height())); p.restore()
        p.end(); return out

    def add_layer(self, name=None):
        self.push_undo('Add layer'); name = name or f'Layer {len(self.layers)}'
        img = QImage(self.size_px[0], self.size_px[1], QImage.Format_ARGB32); img.fill(QColor(0,0,0,0))
        self.layers.append({'name':name,'image':img,'visible':True,'opacity':1.0,'objects':[]}); self.active_layer = len(self.layers)-1; self.schedule_update()

    def remove_layer(self, idx):
        if idx<0 or idx>=len(self.layers): return
        if len(self.layers)==1: return
        self.push_undo('Remove layer'); del self.layers[idx]; self.active_layer = max(0, min(self.active_layer, len(self.layers)-1)); self.schedule_update()

    def save_dcr(self, path):
        try:
            with zipfile.ZipFile(path,'w',compression=zipfile.ZIP_DEFLATED) as z:
                manifest={'size': self.size_px, 'layers': []}
                for i,l in enumerate(self.layers):
                    name = f'layer_{i}.png'
                    ba = QByteArray(); buf = QBuffer(ba); buf.open(QIODevice.WriteOnly); l['image'].save(buf,'PNG'); buf.close(); z.writestr(name, ba.data())
                    objs=[]
                    for obj in l.get('objects',[]): 
                        if obj.get('type')=='text': r=obj['rect']; objs.append({'type':'text','rect':(r.x(),r.y(),r.width(),r.height()),'html':obj.get('html','')})
                    manifest['layers'].append({'file':name,'name':l.get('name',''),'visible':bool(l.get('visible',True)),'opacity':float(l.get('opacity',1.0)),'objects':objs})
                z.writestr('manifest.json', json.dumps(manifest))
            return True
        except Exception as e:
            print('Save .dcr error', e); return False

    def load_dcr(self, path):
        try:
            with zipfile.ZipFile(path,'r') as z:
                mf = z.read('manifest.json'); manifest = json.loads(mf.decode('utf-8'))
                size = tuple(manifest.get('size', self.size_px)); layers=[]
                for entry in manifest.get('layers', []):
                    data = z.read(entry['file']); img = QImage(); img.loadFromData(data,'PNG'); objs=[]
                    for obj in entry.get('objects', []):
                        if obj.get('type')=='text':
                            x,y,w,h = obj['rect']; objs.append({'type':'text','rect': QRect(x,y,w,h),'html': obj.get('html','')})
                    layers.append({'name':entry.get('name',''),'image':img.convertToFormat(QImage.Format_ARGB32),'visible':entry.get('visible',True),'opacity':entry.get('opacity',1.0),'objects':objs})
                if layers:
                    self.push_undo('Load project'); self.layers = layers; self.active_layer=0; self.size_px=size; self.setMinimumSize(size[0],size[1]); self.schedule_update(); return True
        except Exception as e:
            print('Load .dcr error', e)
        return False

    # --- undo/redo
    def _serialize_layers(self):
        copies=[]
        for l in self.layers: copies.append({'name':l.get('name',''),'visible':bool(l.get('visible',True)),'opacity':float(l.get('opacity',1.0)),'image':QImage(l['image']),'objects':[dict(o) for o in l.get('objects',[])]})
        return copies

    def push_undo(self, desc='Change'):
        if len(self._undo_stack)>=UNDO_STACK_LIMIT: self._undo_stack.pop(0); self._undo_desc.pop(0)
        self._undo_stack.append((self._serialize_layers(), self.active_layer)); self._undo_desc.append(desc); self._redo_stack.clear(); self._redo_desc.clear()

    def undo(self):
        if not self._undo_stack: return
        self._redo_stack.append((self._serialize_layers(), self.active_layer)); self._redo_desc.append('Redo')
        layers_copy, active = self._undo_stack.pop(); desc = self._undo_desc.pop(); self.layers = layers_copy; self.active_layer = active; self.schedule_update()

    def redo(self):
        if not self._redo_stack: return
        self._undo_stack.append((self._serialize_layers(), self.active_layer)); self._undo_desc.append('Undo')
        layers_copy, active = self._redo_stack.pop(); desc = self._redo_desc.pop(); self.layers = layers_copy; self.active_layer = active; self.schedule_update()

    # --- grid & snapping
    def snap_point(self, x, y):
        if not getattr(self,'snap_enabled', False): self.last_snap_point=None; return x,y
        gs = max(1, int(self.grid_size)); sx = round(x/gs)*gs; sy = round(y/gs)*gs
        snapped_x, snapped_y = x, y
        if abs(sx-x) <= self.snap_threshold: snapped_x = sx
        if abs(sy-y) <= self.snap_threshold: snapped_y = sy
        if snapped_x!=x or snapped_y!=y: self.last_snap_point = (snapped_x, snapped_y)
        else: self.last_snap_point = None
        return snapped_x, snapped_y

    def draw_grid(self, painter):
        if not getattr(self,'grid_enabled', False): return
        iw = int(self.size_px[0]); ih = int(self.size_px[1]); gs = max(1, int(self.grid_size)); major = max(1, int(self.grid_major))
        old_pen = painter.pen()
        x=0
        while x <= iw:
            pen = QPen(self.grid_color_major) if ((x//gs)%major)==0 else QPen(self.grid_color_minor)
            pen.setWidth(1); painter.setPen(pen); painter.drawLine(x,0,x,ih); x += gs
        y=0
        while y <= ih:
            pen = QPen(self.grid_color_major) if ((y//gs)%major)==0 else QPen(self.grid_color_minor)
            pen.setWidth(1); painter.setPen(pen); painter.drawLine(0,y,iw,y); y += gs
        painter.setPen(old_pen)

    # --- coordinate mapping
    def widget_to_image(self, pos):
        iw = self.size_px[0] * self.scale; ih = self.size_px[1] * self.scale
        xoff = (self.width() - iw) / 2.0 - self.view_offset.x() * self.scale
        yoff = (self.height() - ih) / 2.0 - self.view_offset.y() * self.scale
        ix = int((pos.x() - xoff) / self.scale); iy = int((pos.y() - yoff) / self.scale)
        return QPoint(ix, iy)

    def image_to_widget(self, point):
        iw = self.size_px[0] * self.scale; ih = self.size_px[1] * self.scale
        xoff = (self.width() - iw) / 2.0 - self.view_offset.x() * self.scale
        yoff = (self.height() - ih) / 2.0 - self.view_offset.y() * self.scale
        wx = int(point.x() * self.scale + xoff); wy = int(point.y() * self.scale + yoff)
        return QPoint(wx, wy)

    def center_view_on(self, img_point):
        visible_w = int(self.width() / max(1e-6, self.scale)); visible_h = int(self.height() / max(1e-6, self.scale))
        nx = img_point.x() - visible_w // 2; ny = img_point.y() - visible_h // 2
        nx = clamp(0, max(0, self.size_px[0] - visible_w), nx); ny = clamp(0, max(0, self.size_px[1] - visible_h), ny)
        self.view_offset = QPoint(nx, ny); self.schedule_update()

    # --- drawing primitives
    def draw_line_brush(self, end_point):
        img = self.layers[self.active_layer]['image']; painter = QPainter(img)
        pen = QPen(self.pen_color, max(1,int(self.pen_width)), Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin); painter.setPen(pen)
        painter.drawLine(self.last_point, end_point); painter.end(); self.last_point = QPoint(end_point); self.schedule_update()

    def draw_arrow(self, p1, p2, head_len=12, head_angle_deg=25):
        painter = QPainter(self.layers[self.active_layer]['image'])
        pen = QPen(self.pen_color, max(1, int(self.pen_width)), Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin); painter.setPen(pen)
        painter.drawLine(p1,p2)
        dx = p2.x()-p1.x(); dy = p2.y()-p1.y(); ang = math.atan2(dy,dx)
        a1 = ang + math.radians(180 - head_angle_deg); a2 = ang - math.radians(180 - head_angle_deg)
        x1 = int(p2.x() + head_len*math.cos(a1)); y1 = int(p2.y() + head_len*math.sin(a1))
        x2 = int(p2.x() + head_len*math.cos(a2)); y2 = int(p2.y() + head_len*math.sin(a2))
        painter.setBrush(self.pen_color); painter.drawPolygon(QPolygon([p2, QPoint(x1,y1), QPoint(x2,y2)])); painter.end(); self.schedule_update()

    def draw_regular_polygon(self, center, radius, sides, rotation=0.0):
        if sides < 3 or radius <= 0: return
        pts=[]
        for i in range(sides):
            ang = rotation + 2*math.pi*i/sides; pts.append(QPoint(int(center.x()+radius*math.cos(ang)), int(center.y()+radius*math.sin(ang))))
        painter = QPainter(self.layers[self.active_layer]['image']); pen = QPen(self.pen_color, max(1,int(self.pen_width)), Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin); painter.setPen(pen)
        painter.drawPolygon(QPolygon(pts)); painter.end(); self.schedule_update()

    def draw_polyline(self, points):
        if len(points) < 2: return
        painter = QPainter(self.layers[self.active_layer]['image']); pen = QPen(self.pen_color, max(1,int(self.pen_width)), Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin); painter.setPen(pen)
        for i in range(len(points)-1): painter.drawLine(points[i], points[i+1])
        painter.end(); self.schedule_update()

    # --- text helpers (kept same)
    def start_text_edit(self, widget_pos, image_pos, initial_size=(220,100), existing_obj=None):
        if self.active_text_edit: self.commit_text_edit()
        te = QTextEdit(self); te.setAcceptRichText(True); te.setPlainText(''); te.setAttribute(Qt.WA_DeleteOnClose)
        te.setStyleSheet("background: rgba(255,255,255,230); border: 1px dashed #888;")
        f = QFont(); f.setPointSize(max(8, int(self.pen_width * 1.2))); te.setFont(f)
        x = widget_pos.x(); y = widget_pos.y(); w,h = initial_size
        te.setGeometry(x,y,w,h); te.show(); te.setFocus(); te.installEventFilter(self)
        self.active_text_edit = te; self._editing_text_obj = existing_obj
        if existing_obj:
            te.setHtml(existing_obj.get('html','')); tl = self.image_to_widget(existing_obj['rect'].topLeft()); br = self.image_to_widget(existing_obj['rect'].bottomRight())
            te.setGeometry(min(tl.x(),br.x()), min(tl.y(),br.y()), abs(br.x()-tl.x()), abs(br.y()-tl.y())); self.selection_mode = 'text_editing'
        else:
            self.selection_mode = 'text_creating'
        self.drawing = True

    def commit_text_edit(self):
        if not self.active_text_edit: return
        te = self.active_text_edit; geom = te.geometry()
        top_left_img = self.widget_to_image(geom.topLeft()); bottom_right_img = self.widget_to_image(geom.bottomRight())
        img_rect = QRect(top_left_img, bottom_right_img).normalized()
        if img_rect.width() <=0 or img_rect.height()<=0:
            te.hide(); te.deleteLater(); self.active_text_edit=None; self.selection_mode=None; self.drawing=False; self.schedule_update(); return
        html = te.toHtml(); self.push_undo('Text edit')
        if self._editing_text_obj:
            self._editing_text_obj['html']=html; self._editing_text_obj['rect']=img_rect
        else:
            obj = {'type':'text','rect':img_rect,'html':html}; self.layers[self.active_layer].setdefault('objects',[]).append(obj)
        try: te.hide(); te.deleteLater()
        except: pass
        self.active_text_edit=None; self._editing_text_obj=None; self.selection_mode=None; self.drawing=False; self.schedule_update()

    def cancel_text_edit(self):
        if not self.active_text_edit: return
        try: self.active_text_edit.hide(); self.active_text_edit.deleteLater()
        except: pass
        self.active_text_edit=None; self._editing_text_obj=None; self.selection_mode=None; self.drawing=False; self.schedule_update()

    def eventFilter(self, obj, event):
        if obj == self.active_text_edit:
            if event.type() == QEvent.KeyPress:
                if event.key() in (Qt.Key_Return, Qt.Key_Enter) and (event.modifiers() & Qt.ControlModifier): self.commit_text_edit(); return True
                if event.key() == Qt.Key_Escape: self.cancel_text_edit(); return True
            if event.type() == QEvent.FocusOut:
                QTimer.singleShot(0, self.commit_text_edit); return False
        return super().eventFilter(obj, event)

    # --- selection helpers (kept)
    def _selection_handle_at(self, pos_image):
        if not self.selection_rect: return None
        r=self.selection_rect; s=8
        handles = {'tl': r.topLeft(), 'tr': r.topRight(), 'bl': r.bottomLeft(), 'br': r.bottomRight(),
                   't': QPoint((r.left()+r.right())//2, r.top()), 'b': QPoint((r.left()+r.right())//2, r.bottom()),
                   'l': QPoint(r.left(), (r.top()+r.bottom())//2), 'r': QPoint(r.right(), (r.top()+r.bottom())//2),
                   'rot': QPoint((r.left()+r.right())//2, r.top()-24)}
        for name,hp in handles.items():
            if abs(pos_image.x()-hp.x())<=s and abs(pos_image.y()-hp.y())<=s: return name
        return None

    def _rotated_selection_image(self, image, angle_deg):
        if angle_deg % 360.0 == 0.0: return QImage(image)
        t = QTransform(); t.rotate(angle_deg)
        try: return image.transformed(t, Qt.SmoothTransformation)
        except: pm = QPixmap.fromImage(image); pm2 = pm.transformed(t, Qt.SmoothTransformation); return pm2.toImage()

    # --- mouse events (with fixes below for eraser & grid)
    def mousePressEvent(self, event):
        # PAN early
        if self.tool == Tool.PAN:
            if event.button() == Qt.LeftButton:
                self._is_panning = True; self._pan_last_widget = event.position() if hasattr(event,'position') else event.pos(); self.setCursor(QCursor(Qt.ClosedHandCursor))
            return

        if event.button() == Qt.LeftButton:
            widget_pos = event.position() if hasattr(event, 'position') else event.pos(); widget_pos = QPoint(int(widget_pos.x()), int(widget_pos.y()))
            img_pos = self.widget_to_image(widget_pos)
            mod = event.modifiers() if hasattr(event, 'modifiers') else 0
            if getattr(self,'snap_enabled', False) and not (mod & Qt.ShiftModifier):
                sx, sy = self.snap_point(img_pos.x(), img_pos.y()); img_pos = QPoint(sx, sy)
            else:
                self.last_snap_point = None

            # TEXT
            if self.tool == Tool.TEXT:
                for obj in reversed(self.layers[self.active_layer].get('objects', [])):
                    if obj.get('type')=='text' and obj['rect'].contains(img_pos):
                        self.start_text_edit(self.image_to_widget(obj['rect'].topLeft()), img_pos, existing_obj=obj); return
                self.push_undo('Start text'); self.start_text_edit(widget_pos, img_pos); return

            # SELECTION
            if self.tool == Tool.SELECTION:
                if self.selection_rect:
                    handle = self._selection_handle_at(img_pos)
                    if handle:
                        if handle == 'rot':
                            self.selection_mode='rotating'; self.selection_move_start=img_pos; self.selection_original_rect=QRect(self.selection_rect); self.selection_original_image=QImage(self.selection_image); self.selection_original_angle=self.selection_angle; self.drawing=True; return
                        else:
                            self.selection_mode='resizing'; self.selection_resize_handle=handle; self.selection_move_start=img_pos; self.selection_original_rect=QRect(self.selection_rect); self.selection_original_image=QImage(self.selection_image); self.drawing=True; return
                    if self.selection_rect.contains(img_pos):
                        self.selection_mode='moving'; self.selection_move_start=img_pos; self.selection_original_rect=QRect(self.selection_rect); self.selection_original_image=QImage(self.selection_image); self.push_undo('Move selection'); self.drawing=True; return
                self.push_undo('Start selection'); self.selection_mode='creating'; self.start_point=img_pos; self.drawing=True; self.temp_image=None; return

            # POLYLINE / POLYGON
            if self.tool == Tool.POLYLINE:
                if not self.poly_points: self.push_undo('Start polyline')
                self.poly_points.append(img_pos); self.drawing=True; self.schedule_update(); return
            if self.tool == Tool.POLYGON:
                self.push_undo('Start polygon'); self.start_point = img_pos; self.drawing=True; return

            # Other tools: begin
            self.push_undo(f'Start {self.tool}'); self.drawing=True; self.last_point=img_pos; self.start_point=img_pos
            if self.tool == Tool.BRUSH: self.draw_line_brush(img_pos)
            elif self.tool == Tool.ERASER:
                # FIX: If active layer is background, paint background color (don't clear)
                img = self.layers[self.active_layer]['image']
                painter = QPainter(img)
                if self.active_layer == 0:
                    # paint background color
                    painter.setCompositionMode(QPainter.CompositionMode_SourceOver)
                    painter.setBrush(QColor('white')); painter.setPen(Qt.NoPen)
                    painter.drawEllipse(img_pos, self.eraser_size//2, self.eraser_size//2)
                else:
                    # clear area on non-background layers
                    prev_mode = painter.compositionMode()
                    painter.setCompositionMode(QPainter.CompositionMode_Clear)
                    painter.setBrush(QColor(0,0,0,0)); painter.setPen(Qt.NoPen)
                    painter.drawEllipse(img_pos, self.eraser_size//2, self.eraser_size//2)
                    painter.setCompositionMode(prev_mode)
                painter.end(); self.schedule_update()

    def mouseMoveEvent(self, event):
        widget_pos = event.position() if hasattr(event,'position') else event.pos(); widget_pos = QPoint(int(widget_pos.x()), int(widget_pos.y()))
        # PAN behavior
        if self.tool == Tool.PAN and self._is_panning and self._pan_last_widget:
            cur = widget_pos
            dx = int((cur.x() - self._pan_last_widget.x()) / self.scale)
            dy = int((cur.y() - self._pan_last_widget.y()) / self.scale)
            self.view_offset = QPoint(max(0, self.view_offset.x() - dx), max(0, self.view_offset.y() - dy))
            self._pan_last_widget = cur; self.schedule_update(); return

        img_pos = self.widget_to_image(widget_pos)
        mod = event.modifiers() if hasattr(event, 'modifiers') else 0
        if getattr(self,'snap_enabled', False) and not (mod & Qt.ShiftModifier):
            sx, sy = self.snap_point(img_pos.x(), img_pos.y()); img_pos = QPoint(sx, sy)
        else:
            self.last_snap_point = None

        win = self.window()
        if win and hasattr(win, 'update_status'):
            try: win.update_status(img_pos.x(), img_pos.y())
            except: pass

        if (event.buttons() & Qt.LeftButton) and self.drawing:
            if self.tool == Tool.BRUSH: self.draw_line_brush(img_pos); return
            if self.tool == Tool.ERASER:
                img = self.layers[self.active_layer]['image']; painter = QPainter(img)
                if self.active_layer == 0:
                    painter.setCompositionMode(QPainter.CompositionMode_SourceOver)
                    painter.setBrush(QColor('white')); painter.setPen(Qt.NoPen); painter.drawEllipse(img_pos, self.eraser_size//2, self.eraser_size//2)
                else:
                    prev_mode = painter.compositionMode()
                    painter.setCompositionMode(QPainter.CompositionMode_Clear); painter.setBrush(QColor(0,0,0,0)); painter.setPen(Qt.NoPen); painter.drawEllipse(img_pos, self.eraser_size//2, self.eraser_size//2)
                    painter.setCompositionMode(prev_mode)
                painter.end(); self.schedule_update(); return
            # previews for shapes (line, rect, ellipse, arrow, polyline, polygon)
            if self.tool == Tool.LINE:
                self.temp_image = QImage(self.composite_image()); painter = QPainter(self.temp_image)
                pen = QPen(self.pen_color, max(1,int(self.pen_width)), Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin); painter.setPen(pen)
                painter.drawLine(self.start_point, img_pos); painter.end(); self.schedule_update(); return
            if self.tool == Tool.RECT:
                self.temp_image = QImage(self.composite_image()); painter = QPainter(self.temp_image)
                pen = QPen(self.pen_color, max(1,int(self.pen_width))); painter.setPen(pen); painter.drawRect(QRect(self.start_point, img_pos)); painter.end(); self.schedule_update(); return
            if self.tool == Tool.ELLIPSE:
                self.temp_image = QImage(self.composite_image()); painter = QPainter(self.temp_image)
                pen = QPen(self.pen_color, max(1,int(self.pen_width))); painter.setPen(pen); painter.drawEllipse(QRect(self.start_point, img_pos)); painter.end(); self.schedule_update(); return
            if self.tool == Tool.ARROW:
                self.temp_image = QImage(self.composite_image()); painter = QPainter(self.temp_image)
                pen = QPen(self.pen_color, max(1,int(self.pen_width))); painter.setPen(pen); painter.drawLine(self.start_point, img_pos)
                dx = img_pos.x()-self.start_point.x(); dy = img_pos.y()-self.start_point.y(); ang = math.atan2(dy,dx) if dx!=0 or dy!=0 else 0
                head_len = max(6, int(self.pen_width*3)); a1 = ang + math.radians(155); a2 = ang - math.radians(155)
                x1 = int(img_pos.x()+head_len*math.cos(a1)); y1 = int(img_pos.y()+head_len*math.sin(a1))
                x2 = int(img_pos.x()+head_len*math.cos(a2)); y2 = int(img_pos.y()+head_len*math.sin(a2))
                painter.drawPolygon(QPolygon([img_pos, QPoint(x1,y1), QPoint(x2,y2)])); painter.end(); self.schedule_update(); return
            if self.tool == Tool.POLYLINE:
                if self.poly_points:
                    self.temp_image = QImage(self.composite_image()); painter = QPainter(self.temp_image)
                    pen = QPen(self.pen_color, max(1,int(self.pen_width))); painter.setPen(pen)
                    for i in range(len(self.poly_points)-1): painter.drawLine(self.poly_points[i], self.poly_points[i+1])
                    painter.drawLine(self.poly_points[-1], img_pos); painter.end(); self.schedule_update(); return
            if self.tool == Tool.POLYGON:
                center = self.start_point; dx = img_pos.x()-center.x(); dy = img_pos.y()-center.y(); radius = math.hypot(dx,dy)
                sides = getattr(self, 'polygon_sides', 5); rotation = math.atan2(dy,dx)
                pts=[]
                for i in range(sides): ang = rotation + 2*math.pi*i/sides; pts.append(QPoint(int(center.x()+radius*math.cos(ang)), int(center.y()+radius*math.sin(ang))))
                self.temp_image = QImage(self.composite_image()); painter = QPainter(self.temp_image); pen = QPen(self.pen_color, max(1,int(self.pen_width))); painter.setPen(pen)
                if pts: painter.drawPolygon(QPolygon(pts)); painter.end(); self.schedule_update(); return
            if self.tool == Tool.SELECTION:
                # selection handling left as before (creating/moving/resizing/rotating previews)
                pass
        else:
            self.schedule_update()

    def mouseReleaseEvent(self, event):
        # PAN release
        if self.tool == Tool.PAN:
            if event.button() == Qt.LeftButton:
                self._is_panning = False; self._pan_last_widget = None; self.setCursor(QCursor(Qt.OpenHandCursor))
            return

        if event.button() == Qt.RightButton:
            # finish polyline
            if self.tool == Tool.POLYLINE and self.poly_points:
                self.draw_polyline(self.poly_points); self.poly_points = []; self.drawing = False; self.temp_image = None; self.schedule_update(); return
            return

        if event.button() != Qt.LeftButton: return
        if not self.drawing: return
        widget_pos = event.position() if hasattr(event, 'position') else event.pos(); widget_pos = QPoint(int(widget_pos.x()), int(widget_pos.y()))
        img_pos = self.widget_to_image(widget_pos); mod = event.modifiers() if hasattr(event, 'modifiers') else 0
        if getattr(self,'snap_enabled', False) and not (mod & Qt.ShiftModifier): sx, sy = self.snap_point(img_pos.x(), img_pos.y()); img_pos = QPoint(sx, sy)
        else: self.last_snap_point = None

        if self.tool == Tool.BRUSH: self.draw_line_brush(img_pos)
        elif self.tool == Tool.LINE:
            painter = QPainter(self.layers[self.active_layer]['image']); pen = QPen(self.pen_color, max(1,int(self.pen_width))); painter.setPen(pen); painter.drawLine(self.start_point, img_pos); painter.end(); self.schedule_update()
        elif self.tool == Tool.RECT:
            painter = QPainter(self.layers[self.active_layer]['image']); pen = QPen(self.pen_color, max(1,int(self.pen_width))); painter.setPen(pen); painter.drawRect(QRect(self.start_point, img_pos)); painter.end(); self.schedule_update()
        elif self.tool == Tool.ELLIPSE:
            painter = QPainter(self.layers[self.active_layer]['image']); pen = QPen(self.pen_color, max(1,int(self.pen_width))); painter.setPen(pen); painter.drawEllipse(QRect(self.start_point, img_pos)); painter.end(); self.schedule_update()
        elif self.tool == Tool.ARROW: self.draw_arrow(self.start_point, img_pos)
        elif self.tool == Tool.POLYLINE:
            self.drawing = True; self.temp_image = None; self.schedule_update(); return
        elif self.tool == Tool.POLYGON:
            center = self.start_point; dx = img_pos.x()-center.x(); dy = img_pos.y()-center.y(); radius = math.hypot(dx,dy); sides = getattr(self, 'polygon_sides', 5); self.draw_regular_polygon(center, radius, sides, rotation=math.atan2(dy,dx))
        elif self.tool == Tool.SELECTION:
            if self.selection_mode == 'creating':
                rect = QRect(self.start_point, img_pos).normalized()
                if rect.width()>0 and rect.height()>0:
                    self.selection_rect = rect; self.selection_image = QImage(self.layers[self.active_layer]['image'].copy(rect)); self.selection_angle = 0.0
                    painter = QPainter(self.layers[self.active_layer]['image'])
                    prev_mode = painter.compositionMode()
                    painter.setCompositionMode(QPainter.CompositionMode_Clear)
                    painter.fillRect(rect, QColor(0,0,0,0))
                    painter.setCompositionMode(prev_mode)
                    painter.end()
                else: self.selection_rect=None; self.selection_image=None
                self.selection_mode=None; self.temp_image=None; self.drawing=False; self.schedule_update(); return
            if self.selection_mode == 'moving':
                delta = img_pos - self.selection_move_start; new_rect = self.selection_original_rect.translated(delta)
                nx = max(0, min(self.size_px[0] - new_rect.width(), new_rect.x())); ny = max(0, min(self.size_px[1] - new_rect.height(), new_rect.y()))
                new_rect = QRect(nx, ny, new_rect.width(), new_rect.height())
                painter = QPainter(self.layers[self.active_layer]['image']); rotated = self._rotated_selection_image(self.selection_image, self.selection_angle)
                rx = new_rect.center().x() - rotated.width()//2; ry = new_rect.center().y() - rotated.height()//2; painter.drawImage(rx, ry, rotated); painter.end()
                self.selection_rect = QRect(new_rect); self.selection_mode=None; self.selection_move_start=None; self.selection_original_rect=None; self.selection_original_image=None; self.temp_image=None; self.drawing=False; self.schedule_update(); return
            if self.selection_mode in ('resizing','rotating'):
                painter = QPainter(self.layers[self.active_layer]['image'])
                if self.selection_mode == 'resizing' and self.selection_original_image:
                    nr = QRect(self.selection_original_rect); h = self.selection_resize_handle
                    if h == 'tl': nr.setTopLeft(img_pos)
                    elif h == 'tr': nr.setTopRight(img_pos)
                    elif h == 'bl': nr.setBottomLeft(img_pos)
                    elif h == 'br': nr.setBottomRight(img_pos)
                    nr = nr.normalized()
                    scaled = self.selection_original_image.scaled(nr.width(), nr.height(), Qt.IgnoreAspectRatio, Qt.SmoothTransformation)
                    rotated = self._rotated_selection_image(scaled, self.selection_angle)
                    rx = nr.center().x() - rotated.width()//2; ry = nr.center().y() - rotated.height()//2; painter.drawImage(rx, ry, rotated)
                    self.selection_image = scaled; self.selection_rect = QRect(nr)
                elif self.selection_mode == 'rotating' and self.selection_original_image:
                    rotated = self._rotated_selection_image(self.selection_original_image, self.selection_angle)
                    rx = self.selection_original_rect.center().x() - rotated.width()//2; ry = self.selection_original_rect.center().y() - rotated.height()//2
                    painter.drawImage(rx, ry, rotated); self.selection_image = self.selection_original_image
                painter.end(); self.selection_mode=None; self.selection_move_start=None; self.selection_original_rect=None; self.selection_original_image=None; self.temp_image=None; self.drawing=False; self.schedule_update(); return

        self.drawing=False; self.temp_image=None; self.schedule_update()

    # --- paintEvent: DRAW BACKGROUND -> GRID -> OTHER LAYERS/OBJECTS -> OVERLAYS
    def paintEvent(self, event):
        painter = QPainter(self)
        painter.fillRect(self.rect(), QColor(189,189,189))

        iw = self.size_px[0] * self.scale; ih = self.size_px[1] * self.scale
        x = (self.width() - iw) / 2.0 - self.view_offset.x() * self.scale
        y = (self.height() - ih) / 2.0 - self.view_offset.y() * self.scale
        painter.translate(x, y); painter.scale(self.scale, self.scale)

        # draw white canvas background (layer 0)
        painter.save()
        painter.setPen(QPen(QColor(140,140,140), 1)); painter.setBrush(QColor(255,255,255))
        painter.drawRect(0, 0, self.size_px[0], self.size_px[1])
        # draw background layer image (layer 0) on top of the white canvas if it's present & visible
        if len(self.layers) > 0 and self.layers[0].get('visible', True):
            painter.drawImage(0, 0, self.layers[0]['image'])
            # draw background layer's objects (e.g., text)
            for obj in self.layers[0].get('objects', []):
                if obj.get('type') == 'text':
                    painter.save(); painter.translate(obj['rect'].left(), obj['rect'].top())
                    doc = QTextDocument(); doc.setHtml(obj.get('html','')); doc.setTextWidth(obj['rect'].width()); painter.setRenderHint(QPainter.TextAntialiasing, True)
                    doc.drawContents(painter, QRectF(0,0,obj['rect'].width(), obj['rect'].height())); painter.restore()
        painter.restore()

        # draw grid on top of background
        try:
            self.draw_grid(painter)
        except Exception:
            pass

        # draw remaining layers (1..N-1) on top of grid
        for layer in self.layers[1:]:
            if not layer.get('visible', True): continue
            img = layer['image']; op = float(layer.get('opacity',1.0))
            if op >= 0.999:
                painter.drawImage(0,0,img)
            else:
                painter.save(); painter.setOpacity(op); painter.drawImage(0,0,img); painter.restore()
            # draw objects for this layer (text)
            for obj in layer.get('objects', []):
                if obj.get('type') == 'text':
                    painter.save(); painter.translate(obj['rect'].left(), obj['rect'].top())
                    doc = QTextDocument(); doc.setHtml(obj.get('html','')); doc.setTextWidth(obj['rect'].width()); painter.setRenderHint(QPainter.TextAntialiasing, True)
                    doc.drawContents(painter, QRectF(0,0,obj['rect'].width(), obj['rect'].height())); painter.restore()

        # draw temp overlay (previews) if present
        if self.temp_image is not None:
            painter.drawImage(0,0,self.temp_image)

        # selection overlay (draw on top)
        if self.selection_image and not (self.temp_image is not None and self.selection_mode in ('moving','resizing','rotating')):
            rotated = self._rotated_selection_image(self.selection_image, self.selection_angle)
            sx = self.selection_rect.center().x() - rotated.width()//2; sy = self.selection_rect.center().y() - rotated.height()//2
            painter.drawImage(sx, sy, rotated)
            pen = QPen(QColor(37,99,235), 1, Qt.DashLine); painter.setPen(pen); painter.drawRect(self.selection_rect)
            self._draw_handles(painter, self.selection_rect)

        # polyline preview on top
        if self.poly_points:
            painter.save(); pen = QPen(self.pen_color, max(1,int(self.pen_width)), Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin); painter.setPen(pen)
            for i in range(len(self.poly_points)-1): painter.drawLine(self.poly_points[i], self.poly_points[i+1]); painter.restore()

        # snap indicator on top
        if getattr(self,'last_snap_point', None):
            sp = self.last_snap_point
            if sp:
                try:
                    sx, sy = int(sp[0]), int(sp[1])
                    pen = QPen(QColor(59,130,246), 1); painter.setPen(pen)
                    painter.drawEllipse(sx - 4, sy - 4, 8, 8); painter.drawLine(sx - 6, sy, sx + 6, sy); painter.drawLine(sx, sy - 6, sx, sy + 6)
                except Exception:
                    pass

        painter.end()

    def _draw_handles(self, painter, rect):
        s = 8
        centers = [rect.topLeft(), rect.topRight(), rect.bottomLeft(), rect.bottomRight(),
                   QPoint((rect.left()+rect.right())//2, rect.top()), QPoint((rect.left()+rect.right())//2, rect.bottom()),
                   QPoint(rect.left(), (rect.top()+rect.bottom())//2), QPoint(rect.right(), (rect.top()+rect.bottom())//2)]
        for c in centers:
            cx = c.x(); cy = c.y()
            painter.fillRect(cx - s//2, cy - s//2, s, s, QColor(255,255,255))
            pen = QPen(QColor(37,99,235), 1); painter.setPen(pen); painter.drawRect(cx - s//2, cy - s//2, s, s)
        rot = QPoint((rect.left()+rect.right())//2, rect.top() - 24); rx = rot.x(); ry = rot.y(); painter.drawEllipse(rx - s//2, ry - s//2, s, s)

    def sizeHint(self): return QSize(self.size_px[0], self.size_px[1])

    def keyPressEvent(self, event):
        if event.key() in (Qt.Key_Return, Qt.Key_Enter) and self.tool == Tool.POLYLINE and self.poly_points:
            self.draw_polyline(self.poly_points); self.poly_points = []; self.schedule_update(); return
        if event.key() == Qt.Key_Delete and self.selection_rect:
            self.push_undo('Delete selection'); painter = QPainter(self.layers[self.active_layer]['image'])
            prev_mode = painter.compositionMode()
            painter.setCompositionMode(QPainter.CompositionMode_Clear)
            painter.fillRect(self.selection_rect, QColor(0,0,0,0))
            painter.setCompositionMode(prev_mode); painter.end()
            self.clear_selection_overlay(); self.schedule_update(); return
        super().keyPressEvent(event)

    def clear_selection_overlay(self):
        self.selection_rect=None; self.selection_image=None; self.selection_angle=0.0; self.selection_mode=None
        self.selection_move_start=None; self.selection_original_rect=None; self.selection_resize_handle=None; self.selection_original_image=None; self.temp_image=None
        if self.active_text_edit:
            try: self.active_text_edit.hide(); self.active_text_edit.deleteLater()
            except: pass
            self.active_text_edit=None; self._editing_text_obj=None
        self.schedule_update()

# --- MainWindow & UI
class MainWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle('DrawCore — Drafting (fixed-grid-snap)')
        self.canvas = PaintCanvas(self); self.current_file = None

        frame = QFrame(); frame.setFrameStyle(QFrame.StyledPanel); self.setCentralWidget(frame)
        main_layout = QHBoxLayout(); frame.setLayout(main_layout)

        # left toolbar
        tools = QToolBar('Tools'); tools.setIconSize(QSize(ICON_SIZE, ICON_SIZE)); tools.setMovable(False); tools.setToolButtonStyle(Qt.ToolButtonTextUnderIcon)
        self.addToolBar(Qt.LeftToolBarArea, tools)
        self.actions = {}
        def add_tool(name, icon_kind, shortcut=None):
            act = QAction(QIcon(make_icon_pixmap(icon_kind)), name, self); act.setCheckable(True)
            if shortcut: act.setShortcut(shortcut)
            tools.addAction(act); self.actions[name] = act; return act
        add_tool('Draw','brush','B').triggered.connect(lambda: self.select_tool(Tool.BRUSH))
        add_tool('Line','line','L').triggered.connect(lambda: self.select_tool(Tool.LINE))
        add_tool('Rect','rect','R').triggered.connect(lambda: self.select_tool(Tool.RECT))
        add_tool('Ellipse','ellipse',None).triggered.connect(lambda: self.select_tool(Tool.ELLIPSE))
        add_tool('Arrow','arrow',None).triggered.connect(lambda: self.select_tool(Tool.ARROW))
        add_tool('Polygon','poly',None).triggered.connect(lambda: self.select_tool(Tool.POLYGON))
        add_tool('Polyline','poly',None).triggered.connect(lambda: self.select_tool(Tool.POLYLINE))
        add_tool('Select','select','S').triggered.connect(lambda: self.select_tool(Tool.SELECTION))
        add_tool('Text','text','T').triggered.connect(lambda: self.select_tool(Tool.TEXT))
        add_tool('Eraser','eraser','E').triggered.connect(lambda: self.select_tool(Tool.ERASER))
        add_tool('Pan','pan','Space').triggered.connect(lambda: self.select_tool(Tool.PAN))

        main_layout.addWidget(self.canvas, 1)

        # properties dock
        props = QDockWidget('Properties', self); props.setFeatures(QDockWidget.NoDockWidgetFeatures)
        propw = QWidget(); play = QVBoxLayout(); propw.setLayout(play); propw.setMinimumWidth(340)
        grid_label = QLabel('<b>Grid & Snapping</b>'); play.addWidget(grid_label)
        # Use toggled(bool) instead of stateChanged(int) to avoid partial-check issues
        self.grid_cb = QCheckBox('Show grid'); self.grid_cb.setChecked(self.canvas.grid_enabled); self.grid_cb.toggled.connect(self.on_toggle_grid); play.addWidget(self.grid_cb)
        box = QHBoxLayout(); box.addWidget(QLabel('Size')); self.grid_size_spin = QSpinBox(); self.grid_size_spin.setRange(2,256); self.grid_size_spin.setValue(self.canvas.grid_size); self.grid_size_spin.valueChanged.connect(self.on_grid_size); box.addWidget(self.grid_size_spin)
        box.addWidget(QLabel('Major')); self.grid_major_spin = QSpinBox(); self.grid_major_spin.setRange(1,16); self.grid_major_spin.setValue(self.canvas.grid_major); self.grid_major_spin.valueChanged.connect(self.on_grid_major); box.addWidget(self.grid_major_spin)
        play.addLayout(box)
        # Snap checkbox uses toggled(bool) as well
        self.snap_cb = QCheckBox('Snap to grid'); self.snap_cb.setChecked(self.canvas.snap_enabled); self.snap_cb.toggled.connect(self.on_toggle_snap); play.addWidget(self.snap_cb)
        snap_box = QHBoxLayout(); snap_box.addWidget(QLabel('Threshold')); self.snap_thresh_spin = QSpinBox(); self.snap_thresh_spin.setRange(0,32); self.snap_thresh_spin.setValue(self.canvas.snap_threshold); self.snap_thresh_spin.valueChanged.connect(self.on_snap_threshold); snap_box.addWidget(self.snap_thresh_spin); play.addLayout(snap_box)

        play.addWidget(QLabel('<b>Tool Properties</b>'))
        size_box = QHBoxLayout(); size_box.addWidget(QLabel('Size')); self.size_slider = QSlider(Qt.Horizontal); self.size_slider.setRange(1,72); self.size_slider.setValue(self.canvas.pen_width); self.size_slider.valueChanged.connect(self.on_size_changed); size_box.addWidget(self.size_slider); play.addLayout(size_box)
        play.addWidget(QLabel('Brush Mode')); self.brush_mode_combo = QComboBox(); self.brush_mode_combo.addItems(['Hard','Soft']); self.brush_mode_combo.currentTextChanged.connect(self.on_brush_mode); play.addWidget(self.brush_mode_combo)

        poly_box = QHBoxLayout(); poly_box.addWidget(QLabel('Polygon sides')); self.poly_sides_spin = QSpinBox(); self.poly_sides_spin.setRange(3,12); self.poly_sides_spin.setValue(5); self.poly_sides_spin.valueChanged.connect(self.on_poly_sides); poly_box.addWidget(self.poly_sides_spin); play.addLayout(poly_box)
        play.addWidget(QLabel('Polyline: left-click to add points, Right-click or Enter to finish'))

        play.addWidget(QLabel('<b>Layers</b>'))
        self.layer_list = QListWidget(); self.layer_list.itemClicked.connect(self.on_layer_selected); self.layer_list.itemChanged.connect(self.on_layer_item_changed); play.addWidget(self.layer_list)
        layer_btns = QHBoxLayout(); add_layer_btn = QPushButton('Add'); add_layer_btn.clicked.connect(self.on_add_layer); layer_btns.addWidget(add_layer_btn)
        rem_layer_btn = QPushButton('Remove'); rem_layer_btn.clicked.connect(self.on_remove_layer); layer_btns.addWidget(rem_layer_btn); play.addLayout(layer_btns)
        play.addStretch(); props.setWidget(propw); main_layout.addWidget(props)

        # top toolbar
        top = QToolBar('Main'); top.setIconSize(QSize(18,18)); self.addToolBar(top)
        new_act = QAction('New', self); new_act.triggered.connect(self.file_new); top.addAction(new_act)
        open_act = QAction('Open', self); open_act.triggered.connect(self.file_open); top.addAction(open_act)
        save_act = QAction('Save', self); save_act.triggered.connect(self.file_save); top.addAction(save_act)
        top.addSeparator()
        undo_act = QAction('Undo', self); undo_act.setShortcut(QKeySequence.Undo); undo_act.triggered.connect(self.canvas.undo); top.addAction(undo_act)
        redo_act = QAction('Redo', self); redo_act.setShortcut(QKeySequence.Redo); redo_act.triggered.connect(self.canvas.redo); top.addAction(redo_act)
        top.addSeparator()
        copy_act = QAction('Copy', self); copy_act.triggered.connect(self.copy_composite); top.addAction(copy_act)

        # status HUD
        self.status = QStatusBar(); self.setStatusBar(self.status)
        self.coord_label = QLabel('x:0 y:0'); self.status.addPermanentWidget(self.coord_label)
        self.hud_label = QLabel(' Grid: {}px | Snap: {}'.format(self.canvas.grid_size, 'ON' if self.canvas.snap_enabled else 'OFF')); self.status.addPermanentWidget(self.hud_label)

        for name, act in self.actions.items(): act.triggered.connect(self._sync_tool_buttons)
        sc_map = {'B': Tool.BRUSH, 'L': Tool.LINE, 'R': Tool.RECT, 'S': Tool.SELECTION, 'T': Tool.TEXT, 'E': Tool.ERASER, 'Space': Tool.PAN}
        for key, t in sc_map.items(): a = QAction(self); a.setShortcut(key); a.triggered.connect(lambda checked=False, t=t: self.select_tool(t)); self.addAction(a)

        self.select_tool(Tool.BRUSH); self.update_layer_list(); self.canvas.schedule_update(); self.resize(1360,900)

    # --- UI callbacks
    def _sync_tool_buttons(self):
        for name, act in self.actions.items():
            if act.isChecked():
                mapping = {'Draw': Tool.BRUSH, 'Select': Tool.SELECTION, 'Eraser': Tool.ERASER, 'Line': Tool.LINE, 'Rect': Tool.RECT, 'Text': Tool.TEXT, 'Ellipse': Tool.ELLIPSE, 'Arrow': Tool.ARROW, 'Polygon': Tool.POLYGON, 'Polyline': Tool.POLYLINE, 'Pan': Tool.PAN}
                self.select_tool(mapping.get(name, Tool.BRUSH)); break

    def select_tool(self, tool_name):
        self.canvas.tool = tool_name
        for name, act in self.actions.items():
            mapping = {'Draw': Tool.BRUSH, 'Select': Tool.SELECTION, 'Eraser': Tool.ERASER, 'Line': Tool.LINE, 'Rect': Tool.RECT, 'Text': Tool.TEXT, 'Ellipse': Tool.ELLIPSE, 'Arrow': Tool.ARROW, 'Polygon': Tool.POLYGON, 'Polyline': Tool.POLYLINE, 'Pan': Tool.PAN}
            act.setChecked(mapping.get(name, '') == tool_name)
        if tool_name == Tool.TEXT: self.canvas.setCursor(QCursor(Qt.IBeamCursor))
        elif tool_name == Tool.PAN: self.canvas.setCursor(QCursor(Qt.OpenHandCursor))
        elif tool_name == Tool.SELECTION: self.canvas.setCursor(QCursor(Qt.ArrowCursor))
        else: self.canvas.setCursor(QCursor(Qt.CrossCursor))

    # NOTE: handlers below now use boolean toggled signals (checked: bool)
    def on_toggle_grid(self, checked):
        self.canvas.grid_enabled = bool(checked)
        # Force repaint immediately so the grid appears/disappears right away
        self.canvas.last_snap_point = None
        self.canvas.schedule_update()
        self.hud_label.setText(' Grid: {}px | Snap: {}'.format(self.canvas.grid_size, 'ON' if self.canvas.snap_enabled else 'OFF'))

    def on_grid_size(self, val):
        self.canvas.grid_size = val; self.canvas.schedule_update(); self.hud_label.setText(' Grid: {}px | Snap: {}'.format(self.canvas.grid_size, 'ON' if self.canvas.snap_enabled else 'OFF'))

    def on_grid_major(self, val):
        self.canvas.grid_major = val; self.canvas.schedule_update()

    def on_toggle_snap(self, checked):
        # Use the boolean directly and force an immediate visual update.
        self.canvas.snap_enabled = bool(checked)
        # Clear the old indicator when toggling; enabling will resume normal snap computations on move
        self.canvas.last_snap_point = None
        self.canvas.schedule_update()
        self.hud_label.setText(' Grid: {}px | Snap: {}'.format(self.canvas.grid_size, 'ON' if self.canvas.snap_enabled else 'OFF'))

    def on_snap_threshold(self, val):
        self.canvas.snap_threshold = val

    def on_size_changed(self, val):
        self.canvas.pen_width = val

    def on_brush_mode(self, val):
        self.canvas.brush_mode = val

    def on_poly_sides(self, val):
        self.canvas.polygon_sides = val; self.canvas.schedule_update()

    # --- layers UI
    def update_layer_list(self):
        self.layer_list.blockSignals(True); self.layer_list.clear()
        for i in range(len(self.canvas.layers)-1, -1, -1):
            l = self.canvas.layers[i]; item = QListWidgetItem(l.get('name',f'Layer {i}'))
            item.setFlags(item.flags() | Qt.ItemIsUserCheckable | Qt.ItemIsSelectable | Qt.ItemIsEnabled)
            item.setCheckState(Qt.Checked if l.get('visible', True) else Qt.Unchecked); item.setData(Qt.UserRole, i); item.setIcon(eye_icon(open=bool(l.get('visible', True))))
            self.layer_list.addItem(item)
            if i == self.canvas.active_layer: item.setSelected(True)
        self.layer_list.blockSignals(False)

    def on_add_layer(self):
        name, ok = QInputDialog.getText(self, 'Add layer', 'Layer name:')
        if not ok: name = None
        self.canvas.add_layer(name); self.update_layer_list()

    def on_remove_layer(self):
        item = self.layer_list.currentItem()
        if not item: QMessageBox.information(self, 'Remove layer', 'Select a layer first.'); return
        idx = item.data(Qt.UserRole); self.canvas.remove_layer(idx); self.update_layer_list()

    def on_layer_selected(self, item):
        idx = item.data(Qt.UserRole);
        if idx is None: return
        self.canvas.active_layer = idx; self.canvas.schedule_update()

    def on_layer_item_changed(self, item):
        # toggle visibility from checkbox in layer list
        idx = item.data(Qt.UserRole)
        if idx is None: return
        visible = (item.checkState() == Qt.Checked)
        if 0 <= idx < len(self.canvas.layers):
            self.canvas.layers[idx]['visible'] = visible
            # update icon
            item.setIcon(eye_icon(open=visible))
            self.canvas.schedule_update()

    # --- file ops
    def file_new(self):
        if not self.maybe_save(): return
        self.canvas.push_undo('New'); self.canvas.layers = [{'name':'Background','image':QImage(DEFAULT_CANVAS_SIZE[0], DEFAULT_CANVAS_SIZE[1], QImage.Format_ARGB32),'visible':True,'opacity':1.0,'objects':[]}]
        self.canvas.layers[0]['image'].fill(QColor('white')); self.canvas.active_layer=0; self.canvas.size_px=DEFAULT_CANVAS_SIZE; self.canvas.setMinimumSize(DEFAULT_CANVAS_SIZE[0], DEFAULT_CANVAS_SIZE[1])
        self.canvas.schedule_update(); self.update_layer_list()

    def file_open(self):
        if not self.maybe_save(): return
        path, _ = QFileDialog.getOpenFileName(self, 'Open image', '', 'Images (*.png *.jpg *.bmp *.webp)')
        if not path: return
        img = QImage(path)
        if img.isNull(): QMessageBox.warning(self, 'Open failed', 'Could not open image.'); return
        self.canvas.push_undo('Open image'); img = img.convertToFormat(QImage.Format_ARGB32)
        self.canvas.layers = [{'name':'Background','image':img,'visible':True,'opacity':1.0,'objects':[]}]
        self.canvas.active_layer=0; self.canvas.size_px=(img.width(), img.height()); self.canvas.setMinimumSize(img.width(), img.height()); self.canvas.schedule_update(); self.update_layer_list()

    def file_save(self):
        path, _ = QFileDialog.getSaveFileName(self, 'Save image', '', 'PNG Image (*.png)')
        if not path: return
        comp = self.canvas.composite_image(); ok = comp.save(path); QMessageBox.information(self, 'Saved' if ok else 'Error', 'Saved' if ok else 'Failed')

    def copy_composite(self):
        comp = self.canvas.composite_image(); QGuiApplication.clipboard().setImage(comp); QMessageBox.information(self, 'Clipboard', 'Composite copied to clipboard')

    def maybe_save(self):
        resp = QMessageBox.question(self, 'Save', 'Save current project before continuing?', QMessageBox.Yes | QMessageBox.No | QMessageBox.Cancel)
        if resp == QMessageBox.Cancel: return False
        if resp == QMessageBox.Yes:
            path, _ = QFileDialog.getSaveFileName(self, 'Save project', '', 'DrawCore Project (*.dcr)')
            if not path: return False
            if not path.lower().endswith('.dcr'): path += '.dcr'
            ok = self.canvas.save_dcr(path)
            if not ok: QMessageBox.warning(self, 'Save failed', 'Unable to save project.')
        return True

    def update_status(self, x, y):
        self.coord_label.setText(f'x:{x} y:{y}')

# --- main
if __name__ == '__main__':
    app = QApplication(sys.argv)
    w = MainWindow(); w.show(); sys.exit(app.exec())
