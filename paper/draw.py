"""Vector artwork for Figure 1. Requires ReportLab only to regenerate the figure."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as rgb
from math import hypot

out = Path(__file__).with_name('offspring.pdf')
c = Canvas(str(out), pagesize=(452, 108), invariant=1)
c.translate(0, 3)
c.setTitle('Two offspring laws with the same mean matrix')
c.setAuthor('aravindkarthigeyan')
blue, brown, black, line = map(rgb, ['#124f73','#9d4025','#162936','#6c8190'])
def label(x,y,s,font='Times-Roman',size=12,color=black):
    c.setFillColor(color)
    c.setFont(font,size)
    c.drawCentredString(x,y,s)
def node(x,y,a):
    color=blue if a=='A' else brown
    c.setFillColor(rgb('#f0f6f9' if a=='A' else '#fff4ed'))
    c.setStrokeColor(color)
    c.setLineWidth(1.15)
    if a=='A': c.circle(x,y,10.6,fill=1)
    else: c.roundRect(x-9.6,y-9.6,19.2,19.2,1.8,fill=1)
    label(x-.4,y-3.95,a,'Times-Italic',12.4,color)
def family(x,children):
    for dx,t in children:
        c.setLineWidth(.95)
        c.setStrokeColor(line)
        c.line(x,62,x+dx,25)
    node(x,62,'A')
    for dx,t in children: node(x+dx,25,t)
def head(x0,x1,txt):
    label((x0+x1)/2,94,txt,'Times-Bold',11.8)
    c.setStrokeColor(rgb('#aabac3'))
    c.setLineWidth(.56)
    c.line(x0,87,x1,87)
head(9,155,'Law I')
head(182,444,'Law II')
family(82,[(-26,'A'),(26,'B')])
family(239,[(0,'B')])
family(380,[(-36,'A'),(0,'A'),(36,'B')])
label(82,1,'certain','Times-Italic',11)
label(239,1,'probability 1/2','Times-Italic',11)
label(380,1,'probability 1/2','Times-Italic',11)
label(300,39,'or','Times-Italic',12)
c.showPage()
c.save()
