import numpy as np, matplotlib.pyplot as plt, json, math
from matplotlib.patches import Circle,Polygon,Wedge
from pathlib import Path
plt.rcParams.update({'font.family':'DejaVu Serif','mathtext.fontset':'dejavuserif','pdf.fonttype':42,'font.size':10})
ink='#192e42';teal='#027269';rust='#ac471f';pale='#e4f2f0';sand='#fce9dc';gray='#8297a4'
Path('figures').mkdir(exist_ok=True)
O=np.zeros(2)
def polar(a,r=1):return r*np.array([np.cos(np.deg2rad(a)),np.sin(np.deg2rad(a))])
def start(n=2,h=2.35):
 global fig,axs
 fig,axs=plt.subplots(1,n,figsize=(3.25*n,h),squeeze=False)
 for a in axs[0]:a.axis('off');a.set_aspect('equal')
 return axs[0]
def save(name):
 fig.tight_layout(pad=.2);fig.savefig('figures/'+name+'.pdf',bbox_inches='tight',pad_inches=.045);plt.close(fig)
def line(a,*pts,c=ink,ls='-',lw=1.25):a.plot(*np.array(pts).T,color=c,ls=ls,lw=lw)
def pt(a,p,t='',dx=4,dy=4,c=ink):
 a.plot(*p,'o',ms=3.7,color=c)
 if t:a.annotate('$'+t+'$',p,(dx,dy),textcoords='offset points',color=c)
def circ(a,p,r,c=teal,fill='none',ls='-'):a.add_patch(Circle(p,r,ec=c,fc=fill,ls=ls,lw=1.05))
def poly(a,P,c=teal,fill=pale):a.add_patch(Polygon(P,ec=c,fc=fill,lw=1.1))
def arrow(a,p,q,c=ink):a.annotate('',q,p,arrowprops=dict(arrowstyle='->',color=c,lw=1.4))
def lim(a,l,r,b,t):a.set(xlim=(l,r),ylim=(b,t))
a,=start(1,1.52)
poly(a,[(0,0),(6,0),(6,2.6),(3.5,2.6),(3.5,.65),(2.5,.65),(2.5,2.6),(0,2.6)])
p=(1.8,2);q=(4.2,2);line(a,p,q,c=rust,ls=':');line(a,p,(2.5,.65),(3.5,.65),q);pt(a,p,'c_1',-19);pt(a,q,'c_2');save('bay')
a,b=start()
for ax in a,b:
 lim(ax,-1.65,1.65,-1.48,1.48);circ(ax,O,1,teal,pale);pt(ax,O,'o',-11,-10)
for i,x in enumerate([12,147,259]):
 arrow(a,O,polar(x,1.26));pt(a,polar(x),['u','v','w'][i],-11 if i==1 else 5,6)
 line(b,O,polar(x+180,1.3),ls='--')
 b.text(*polar(x+180,1.42),['$-u$','$-v$','$-w$'][i],ha='center',va='center')
b.add_patch(Wedge(O,.99,192,327,color='#f5d7c3'));line(b,O,polar(259.5,1.32),ls=':',c=rust)
for x in (43,94,138,213,227,301,344):pt(b,polar(x,.77),c=teal)
save('gaps')
a,b=start()
lim(a,-1.49,1.49,-.61,1.51)
ang=lambda x,y:np.degrees(np.arctan2(y,x))
a.add_patch(Wedge(O,1,0,ang(-99,20),fc=pale))
for th,n,dx,dy in [(180,'U',-14,-6),(ang(99,-20),'V',1,-13),(ang(-24,7),'L',-12,4),(ang(24,7),'B',3,2),(90,'A',-4,4)]:
 arrow(a,O,polar(th),teal if n in 'ABL' else ink)
 a.annotate('$'+n+'$',polar(th),(dx,dy),textcoords='offset points')
for th,n,dx in [(0,'-u',-4),(ang(-99,20),'-v',-11)]:
 line(a,O,polar(th,1.23),ls='--',c=rust,lw=.9)
 a.annotate('$'+n+'$',polar(th,1.23),(dx,3),textcoords='offset points',color=rust)
pt(a,O,'o',-3,-12)
lim(b,-2.6,2.6,-.24,4.55);circ(b,(0,1.5),1.4,teal,pale)
x=np.linspace(-2.6,2.6,1000);y=(25+24*x)/7;z=(22.5-24*x)/7
b.fill_between(x,np.maximum(y,z),4.5,where=np.maximum(y,z)<4.5,color=sand)
b.plot(x,y,c=rust,lw=1.3);b.plot(x,z,c=ink,lw=1.3)
pt(b,(0,1.5),'A',-3,-14)
for y,n in [(2.9,'2.9'),(95/28,'95/28')]:
 line(b,(-.06,y),(1.45,y),ls=':',c=gray);b.text(1.54,y,'$'+n+'$',va='center',fontsize=8)
b.text(.55,4.12,'$L$',color=rust);b.text(-.95,4.12,'$B$')
save('five')
a,b=start(2,2.1)
for ax in a,b:
 lim(ax,-2.7,2.7,-.45,2.85)
 p=np.array([-2.,1.5]);q=np.array([2.,1.5]);W=np.array([0,1.5])
 line(ax,O,p,c=gray,ls='--');line(ax,O,q,c=gray,ls='--');line(ax,p,q,c=teal);line(ax,O,(0,2.55),ls=':')
 pt(ax,O,'o',-9,-10);pt(ax,p,'c_i',-10);pt(ax,q,'c_j');pt(ax,W,'W')
# r_i=5/2, r_j=3/2. The two centers are four units apart.
zi,zj=0,1
cut_y=(zi+zj)/(2*1.5/2.5)
assert abs(cut_y-5/6)<1e-14
b.fill_between([-2.7,2.7],-.45,cut_y,color=sand);line(b,(-2.7,cut_y),(2.7,cut_y),c=rust,ls='--')
for x in p,q:arrow(b,O,x/2.5)
a.annotate('remaining length',(1,1.5),(.5,2.4),ha='center',fontsize=8,arrowprops=dict(arrowstyle='->'))
save('sweep')
a,b=start(2,2.25)
for ax,angs,labs,heading in [(a,[128,74,43,-20],['g',r'p\ (Q)',r'j\ (K)','v'],'Left target'),(b,[17,43,74,180],['g',r'j\ (K)',r'p\ (Q)','u'],'Right target')]:
 lim(ax,-1.49,1.49,-.65,1.56)
 ax.set_title(heading,fontsize=10,color=ink)
 pt(ax,O,'o',-5,-12)
 for th,n in zip(angs,labs):
  arrow(ax,O,polar(th),teal if n[0] in 'guv' else ink)
  q=polar(th,1.22)
  ax.text(*q,'$'+n+'$',fontsize=9,ha='center',va='center')
 for i,(lo,hi) in enumerate(zip(angs,angs[1:])):
  sgn=np.sign(hi-lo); ang=np.linspace(lo+sgn*2,hi-sgn*2,50)
  line(ax,*[polar(t,.72) for t in ang],c=rust)
  arrow(ax,polar(ang[-1]-sgn*8,.72),polar(ang[-1],.72),rust)
save('paths')
a,b=start(2,2.4)
u_angle=97
v_angle=-u_angle
neg_v=v_angle+180
assert 0 < -np.cos(np.deg2rad(u_angle)) < .13
assert np.allclose(polar(u_angle)+polar(v_angle),[2*np.cos(np.deg2rad(u_angle)),0])
assert 0<48<neg_v<u_angle and neg_v-48<60
for ax,rot in [(a,0),(b,-16)]:
 lim(ax,-1.44,1.44,-1.34,1.38)
 ax.add_patch(Wedge(O,1,v_angle+rot,48+rot,fc=pale))
 ax.add_patch(Wedge(O,1,u_angle+rot,360+v_angle+rot,fc='#e7edf4'))
 ax.add_patch(Wedge(O,1,48+rot,u_angle+rot,fc=sand))
 circ(ax,O,1,gray)
 for th,n in [(0,'m'),(16,'a'),(48,'g'),(u_angle,'u'),(v_angle,'v')]:
  arrow(ax,O,polar(th+rot),rust if n in 'ug' else ink)
  ax.text(*polar(th+rot,1.16),'$'+n+'$',ha='center',va='center',color=ink)
 pt(ax,O,'o',-10,-10)
 if rot:
  line(ax,O,polar(neg_v+rot),ls=':',c=gray)
  ax.text(*polar(neg_v+rot,1.14),'$-v$',ha='center',va='center')
save('order')

a,b=start()
Z=np.array([0,1.]);p=np.array([.8,1.43]);circ(a,Z,1,rust,sand,':');line(a,O,p);line(a,Z,.55*p,c=teal,ls='--')
for q,n in [(Z,'Z'),(p,'p'),(.55*p,'Q'),(O,'o')]:pt(a,q,n)
circ(b,O,1.8,gray,pale);Q=.55*p;W=polar(27,1.8);c=W+.42*(W-Q)
line(b,O,p,c=gray,ls='--');line(b,Q,W,c=gray);line(b,p,W,c,c=teal)
for q,n in [(O,'o'),(p,'p'),(Q,'Q'),(W,'W'),(c,'c')]:pt(b,q,n)
lim(a,-1.4,1.4,-.3,2.3);lim(b,-2,2.85,-2,2)
save('budget')
a,b=start(2,2.8)
B=25/11;H=.11;E=(np.sqrt(1-H*H)-np.sqrt(3)*H)/2
N=np.array([polar(x) for x in np.linspace(np.degrees(np.arcsin(E)),np.degrees(np.arccos(-H)),300)])
U=np.array([polar(x) for x in np.linspace(0,360,600)])
poly(a,U/np.maximum(4/15,(U@N.T).max(axis=1)/B)[:,None]);circ(a,O,B,ink,'none','--')
s=np.sqrt(.84);k=.29;poly(b,[(-1/k,(6.3+s/k)/.4),(-1/k,-(6.3+s/k)/.4),(6.3/s,0)]);circ(b,O,3,ink,'none','--')
for ax,row in [(a,'L0'),(b,'F')]:
 pt(ax,O);ax.autoscale_view();ax.set_title(row,fontsize=9)
 for x in json.load(open('rows.json'))[row]['points']:pt(ax,np.fromstring(x[1:-1],sep=',')/1000,c=rust)
save('regions')
a,b=start(2,2.8);pts=np.array([[.35,1.92],[1.55,.01],[.37,-1.83],[-.38,-.01]])
for ax in a,b:
 circ(ax,O,3.2,gray,pale,'--')
 for i,v in enumerate(pts):pt(ax,v,'p_'+str(i),3,4)
 for i,j in [(1,3),(0,1),(1,2),(2,3),(3,0)]:
  m=(pts[i]+pts[j])/2;u,v=m-pts[i];d=np.array([-v,u]);lo=-100;hi=100
  for k in set(range(4))-{i,j}:
   den=2*(pts[k]-pts[i])@d;cut=(norm:=sum((pts[k]-m)**2)-sum(d**2))/den
   if den<0:lo=max(lo,cut)
   else:hi=min(hi,cut)
  line(ax,m+lo*d,m+hi*d,c=teal,lw=1)
lim(a,-3.55,3.55,-3.55,3.55);lim(b,-.8,3.6,-.7,3.55)
vdir=np.array([-1.,1.25])
vnormal=pts[0]-pts[3]
hit=pts[3]+vdir*((vnormal@vnormal)/(2*(vnormal@vdir)))
arrow(a,pts[3],hit,rust);pt(a,pts[3]+.43*vdir,'X',-14,-8,rust)
P=np.array([2.53088026,1.9582232]);line(b,O,P,c=rust,ls='--');line(b,pts[0],P,pts[1],c=rust);pt(b,O,'o',1,-12);pt(b,P,'W',-9,9,rust)
save('vor')
a,=start(1,1.95)
poly(a,[(-.48,-1),(2.5,-1.1),(3,0),(2.25,1.5),(-.48,1.)])
line(a,O,(3,0),(4,1.2),c=ink);line(a,(3,0),(4.56204994,0),ls=':',c=gray);line(a,(1,1),(3,0),c=rust)
for p,n in [(O,'o'),((1,1),'p'),((3,0),'Du'),((4,1.2),'c'),((4.56204994,0),'du')]:pt(a,p,n,0,-12 if p[1]==0 else 4)
lim(a,-.7,5,-1.3,1.65);save('cut')
a,=start(1,2.22);p=(4,0);e=polar(49);t=4*np.sin(np.deg2rad(25))/np.sin(np.deg2rad(74))
line(a,O,p,e*t,c=teal);line(a,O,4*e,(3.8,3.5));line(a,4*e,4.7*e,ls=':',c=gray)
for p,n in [(O,'o'),(p,'4g_i'),(e*t,'be'),(2.8*e,'se'),((3.8,3.5),'W')]:pt(a,p,n,-17 if type(p)==np.ndarray else 2,4)
lim(a,-.45,4.9,-.3,4.1);save('chord')
a,b=start(2,2.5)
ds=np.array(json.load(open('disks.json')),dtype=float)/1e27
for i in (0,1,6,11):
 x,y,r=ds[i];circ(a,(x,y),r,teal)
for p in [(0,0),(3,0),(-1.5,2.6),(-1.5,-2.6)]:pt(a,p,c=rust)
lim(a,-12,15,-14,14);lim(b,-3,3,-3,3)
for i,(x,y,r) in enumerate(ds):
 if r>100:
  v=np.array([x,y])/r;d=np.array([-v[1],v[0]]);q=float((sum(int(k)**2 for k in json.load(open('disks.json'))[i][:2])-int(json.load(open('disks.json'))[i][2])**2)/(2*int(json.load(open('disks.json'))[i][2])*10**27));line(b,q*v-8*d,q*v+8*d,c=rust,lw=.85)
 else:circ(b,(x,y),r,ink if i in (0,1,6,11) else teal)
save('lower')


# Auxiliary height construction. The right panel uses actual scalar values.
R=25/11;z=.2;d=z*z;x0=1-d
e=min(.1,(.65-1.415*z)**2/2)
y0=math.sqrt(1-e**2)
height=math.sqrt(R-1)+math.sqrt(R)*(.708*z-.44*z**3)
b0=z*math.sqrt(2*R-d)
t=b0/2+math.sqrt(R-1+(R-2)*d/2-d**2/4)
G=lambda x:((1+x)*t+(1-x)/t)/2
a,b=start(2,2.65)
circ(a,(e,y0),1,teal,pale);circ(a,(0,1),1,rust,'none','--')
lim(a,-1.27,1.47,-.26,2.28)
line(a,(x0,.4),(x0,1.83),ls=':',c=gray)
pt(a,(0,1),'Z_0',-21,1,rust);pt(a,(e,y0),'Z',5,-8,teal);pt(a,O,'o',-5,-12)
pt(a,(x0,height),'p',6,3)
a.text(x0,1.88,'$x=.96$',ha='center',fontsize=8)
b.set_aspect('auto');lim(b,.924,1.047,1.19,1.54)
X=np.linspace(.924,1.047,500)
Y=y0+np.sqrt(1-(X-e)**2)
b.fill_between(X,G(X),Y,where=Y>G(X),color=pale)
b.plot(X,Y,color=teal,lw=1.2);b.plot(X,G(X),color=ink,lw=1.15)
X1=X[X<=1];b.plot(X1,1+np.sqrt(1-X1**2),color=rust,ls='--',lw=1.1)
line(b,(x0,1.20),(x0,1.51),ls=':',c=gray)
for h in [1.28,G(x0),height,y0+math.sqrt(1-(x0-e)**2)]:b.plot(x0,h,'o',ms=1.7 if h in (height,G(x0)) else 3.5,mew=0,color=rust if h==1.28 else ink if h==G(x0) else teal)
b.annotate('$p$',(x0,height),(-15,12),textcoords='offset points',arrowprops=dict(arrowstyle='-',lw=.65))
b.text(.971,1.477,'shifted ceiling',color=teal,fontsize=9)
b.text(.927,1.205,'old ceiling',color=rust,fontsize=9)
b.text(.991,1.301,'$G_x(t)$',color=ink,fontsize=10)
save('height')
