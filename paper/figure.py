"""Draw the two minimizing trees of order 39. Requires ReportLab."""
from math import sin, cos, pi
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
c=Canvas("tie.pdf",pagesize=(458,169),invariant=True)
c.setTitle("Two minimizing signed trees of order 39")
ink="#142D40"
plus="#007268"
minus="#BB492A"
def edge(a,b,sgn):
    c.setStrokeColor(HexColor(plus if sgn else minus))
    c.setLineWidth(1.5)
    c.setDash([] if sgn else [3.1,1.8])
    c.line(*a,*b)
    c.setDash([])
def node(a,r,fill):
    c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(ink))
    c.setLineWidth(1.1)
    c.circle(*a,r,fill=1,stroke=1)
def polar(x,y,degrees,r):
    a=degrees*pi/180
    return (x+cos(a)*r,y+sin(a)*r)
def tree(x,k):
    y=96
    q,r=divmod(38-k,k)
    for i in range(k):
        a=90+i*360/k
        hub=polar(x,y,a,34)
        pos=i%2==1
        edge((x,y),hub,pos)
        t=q+(i<r)
        for j in range(t):
            leaf=polar(x,y,a+((j+.5)/t-.5)*310/k,65)
            edge(hub,leaf,not pos)
            node(leaf,2.1,"#FFFFFF")
        node(hub,3.3,ink)
    node((x,y),4.6,"#F5C25C")
    c.setFillColor(HexColor(ink))
    c.setFont("Helvetica-Bold",10.5)
    c.drawCentredString(x,9,f"{k} branches")
tree(112,6)
tree(346,7)
c.setLineWidth(.55)
c.setStrokeColor(HexColor("#CAD6D9"))
c.line(229,24,229,157)
c.save()
