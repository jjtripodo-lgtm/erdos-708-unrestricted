#!/usr/bin/env python3
"""Independent exact arithmetic replay. Usage: replay.py path/to/normalization.tex."""
from fractions import Fraction as F
from math import lcm, factorial
from pathlib import Path
import re,sys
S=10**16
def fl(x): return x.numerator//x.denominator
def ce(x): return -fl(-x)
def cd(a,b): return -(-a//b)
def logcore(x,y,S,m,pad):
    v=S*(x-y)//(x+y); b=v; out=0
    for i in range(m):
        out+=2*b//(2*i+1); b=b*v*v//(S*S)
    return out,out+pad
def logf(x,y=1,S=S,m=20,pad=10000):
    k=0
    while x>=2*y:y*=2;k+=1
    while x<y:x*=2;k-=1
    a,b=logcore(x,y,S,m,pad);l,h=logcore(2,1,S,m,pad)
    return (a+k*l,b+k*h) if k>=0 else (a+k*h,b+k*l)
# At most 9/8 accumulated recurrence error; initial argument error costs
# at most 1 in any power, since (2i+1)/3**(2i) <= 1; summand rounding
# costs <1 per term; geometric series remainder costs <1 unit in both modes.
H=[F(0)]
for n in range(1,1001):H.append(H[-1]+F(1,n))
Q=10**20
lg=lambda x,y=1:logf(x,y,Q,24,1000)
l,h=lg(1000)
ga=H[1000]-F(h,Q)-F(1,2000)+F(1,12*1001**2)
gb=H[1000]-F(l,Q)-F(1,2000)+F(1,12*1000**2)+F(1,6*1000**3)
g0,g1=F('.57721564'),F('.57721571')
assert g0<=ga<=gb<=g1
kl,kh=F(5614589688958881,S),F(5614595303608086,S)
ex=lambda x,j:sum((-x)**n/factorial(n) for n in range(j+1))
assert kl<=ex(gb,23)<=ex(ga,24)<=kh
m=1
for n in range(1,126):
    m=lcm(n,m);assert m**125<=2**(252*n)
logs={i:lg(i,128) for i in range(128,64*601+1)}
pat=re.findall(r'^([EFP][+-]) (.*?)(?=^[EFP][+-] |^\\end\{verbatim\})',Path(sys.argv[1]).read_text(),re.M|re.S)
assert len(pat)==6
for (key,dat),bound,e,tot in zip(pat,['.000001','.011385','.008567','.000001','.000001','.000001'],['.00005','.01205','.00870','.00005','.00005','.00005'],['-.47124','.68206','-.23200','.29010','1.08057','-.91623']):
    sig=1 if key[-1]=='+' else -1
    terms=[(int(a),F(int(b),10**8)) for a,b in re.findall(r'(-?\d+):(-?\d+)',dat)]
    for j in range(2,601):
        n=j//2
        U=sum(c*(j//abs(a)) for a,c in terms)
        W=sum(c*F(abs(a),4)*(j//abs(a))*(j//abs(a)+1) for a,c in terms if a<0)
        for i in range(64*j,64*(j+1)+1):
            t=F(i,128);l,h=logs[i]
            fv=t if key[0]=='E' else 1 if key[0]=='P' else t*(H[n]-F(l if sig>0 else h,Q))
            assert sig*(fv-U+W/t)<=F(bound)
    assert F(bound)+F(3,8*128**2)<F(e)
    s=sum(c*F(2 if a>0 else 1,abs(a)) for a,c in terms)
    de=F(1,4000000)
    rs=[1] if key[0]=='E' else [0] if key[0]=='P' else [g0,g1]
    assert all(abs(s-r)<=de for r in rs)
    b=F(0);d=(0 if key[0]=='E' else F('.58') if key[0]=='F' else sig)+de
    for a,c in terms:
        k=F(abs(a),2);lc,hc=lg(abs(a),2);c*=sig
        lb=F(lc if c>=0 else hc,Q)
        b-=c*(lb+1)/k if a>0 else c*(lb/2+F(3,4))/k
        d+=max(0,c) if a>0 else c/2+k*max(0,-c)/2400
    assert d>=0
    M=sum(abs(c) for _,c in terms)
    assert b+de+(M+de)*F(14,250000)+F('1.4')*(F(e)+300*de+d/300)<=F(tot)
print('PASS floor inequalities, gamma, kappa')
Y=250000
isp=bytearray([1])*(Y+1);isp[:2]=bytes(2)
for i in range(2,501):
    if isp[i]:isp[i*i::i]=bytes(1+(Y-i*i)//i)
ps=[i for i,x in enumerate(isp) if x]
marks=[]
for p in ps:
    e=1;u=p
    while u<=Y:marks.append((u,p,e));u*=p;e+=1
marks.sort()
assert (len(ps),ps[-1],len(marks))==(22044,249989,22191)
LT=[logf(n) for n in range(1,Y+1)]
log=lambda n:LT[n-1]
ly,hy=log(Y)
lo=hi=c=wl=wh=0
for i,(u,p,e) in enumerate(marks):
    v=marks[i+1][0]-1 if i+1<len(marks) else Y
    lp,hp=log(p); L=lp//u;U=cd(hp,u)
    lo+=L;hi+=U;c+=(e==1)
    lu,hu=log(u);lv,hv=log(v)
    wl+=L*max(0,ly-hu)//S;wh+=cd(U*(hy-lu),S)
    if v<41:continue
    assert u>=41
    assert min(100*lu-100*hi-47*S,100*lo+68*S-100*hv,13*u*S-10*c*hv,10*c*lu-9*v*S)>=0
assert -F('.001')<=F(lo-hy,S)+g0 and F(hi-ly,S)+g1<=F('.001')
sl=sum(log(n)[0]//n for n in range(1,Y+1))
sh=sum(cd(log(n)[1],n) for n in range(1,Y+1))
assert -F('.262')<=F(sl-wh,S)-g1*F(hy,S)<=F(sh-wl,S)-g0*F(ly,S)<=-F('.259')
lo=hi=S;rl=rh=0
for p in ps:
    lp,hp=log(p)
    if p>600:assert kl*S*S>=hp*hi
    lo=lo*(p-1)//p;hi=cd(hi*(p-1),p)
    if p==599:zl,zh=F(lo,S)/kh,F(hi,S)/kl
    if p>600:
        assert (lp+S*6//100)*lo>=kh*S*S
        rl+=64*S//(1000*p);rh+=cd(64*S,1000*p)
assert F('.041')<=F(rl,S)<=F(rh,S)<=F('.043')
assert F(3,20)<=zl<=zh<=F(5,32)
for n in range(5,41):
    c=sum(p<=n for p in ps[:13]);l,h=log(n)
    assert 10*c*h<=13*n*S
    if n>=27:assert 10*c*l>=9*n*S
print('PASS prime powers, anchor and ramp')
ps=[p for p in ps if p<600]
L=U=[ce(S*F(100000,128402)**j) for j in range(193)];lf=uf=L[-1]
lo=hi=S//2
for p in ps[1:]:
    lp,hp=log(p);s=cd(4*hp,S);oldH=hi
    lo=lo*(p-1)//p;hi=cd(hi*(p-1),p)
    oldL,oldU=L,U
    L=[hi if j<s else min(hi,oldL[j]+cd(oldU[j-s],p)) for j in range(193)]
    U=[oldU[j]+cd(oldH if j<s else oldL[j-s],p) for j in range(193)]
    scale=F(48*S,48*S-hp)**8/p
    lf,uf=lf+ce(max(uf,oldU[192-s])*scale),uf+ce(max(lf,oldL[192-s])*scale)
    for j in range(193):
        if (j+1)*S>=12*lp:assert F((j+1)*(L[j]+U[j]),4*S)<F('.60')
        if p==3 or (j+1)*S<=8*lp or j*S>=12*hp:continue
        if p<41:cost=F('2.6')*sum(F(1,q) for q in ps if p<q and 8*log(q)[0]<=(j+1)*S)
        else:
            r=F((j+1)*S,8*lp)-1
            cost=F('2.6')*(r-r*r/2+r**3/3+F(22*S,100*lp))
        assert F(j*(lo-L[j]),4*S)>cost
    assert F(48*(lf+uf),S)<F('.60')
print('PASS signed sieve short and long cells')
g=[{},{}];d=F(1,400)
for n in range(-1000,3602):
    t=n*d
    for i in range(2):
        if i==0 and n<=800:a,b=kl,kh
        elif i==1 and n<380:continue
        elif i==1 and n<=1200:a,b=2/t-kh,2/t-kl
        else:
            p,q=g[1-i][n-401],g[1-i][n-400];l,h=g[i][n-1]
            a=((t-d)*l-d*(p[1]+q[1])/2)/t
            b=((t-d)*h-d*(p[0]+q[0])/2+d**3/3)/t
        g[i][n]=(F(fl(a*S),S),F(ce(b*S),S))
def m(i,n):
    if i==0 and n<800:return F(0),F(0)
    if i==1 and n<=1200:return 2/(n*d)**2,2/(n*d)**2
    return tuple((a+b)/(n*d) for a,b in zip(g[i][n],g[1-i][n-400]))
def mr(i,a,b):
    if i==0 and a<800<=b:return F(0),F(1)
    return m(i,b)[0],m(i,a)[1]
def M(i,a,b):
    if i==0:
        if b<800:return F(0)
        a=max(a,800)
    if i==1 and b<800:return 4/(a*d)**3
    return (2*mr(i,a,b)[1]+mr(1-i,a-400,b-400)[1])/(a*d)
def h(t):return F('.085')*(F('3.2')/max(F('3.2'),t))**8
for i,tab in enumerate([L,U]):
    for j in range(192):
        t=zh*(F(j+1,4)+F('.2')+8*zh)
        if t<[2,F('.95')][i]:continue
        assert zl*g[i][ce(t*400)][0]+zl**3*h(t)>F(tab[j],S)
assert zl**3*h(zh*(48+F('.2')+8*zh))>=F(max(lf,uf),S)
for i,start in [(0,800),(1,380)]:
    j=1-i
    for n in range(start,3600):
        a=n*d;b=(n+1)*d;z=n-400
        ml,mh=mr(j,z,z+1);mu=M(j,z,z+1);must=M(j,z-10,z+11)
        l=mr(i,z-410,z-389)[0] if z-10>=800 else F(0)
        left=6*m(i,n+1)[0]+(-3*h(a) if n<1280 else 5*h(b))
        right=F('.08')*mh+F('.0128')*must+F('1.004')*h((z-10)*d)+F('.00011')*l+F('.09')*max((b+F('.16'))*mu-3*ml-l,0)
        assert left>right,(i,n)
for start,stop,cap in [(2360,2760,1000),(2760,3200,100)]:
    assert all(((n+1)*d)**8*(g[0][n][1]+g[1][n][1])<=cap for n in range(start,stop))
assert 3*(g[0][1200][1]+g[1][1200][1])<=F('.615')
for n in range(804,1241):
    a=n*d;b=(n+1)*d
    upper=F('1.47')*(b-2) if n<940 else F('1.225')*(b-2)+F('.07875')
    assert a*(kl-g[0][n][1])>=upper
print('PASS directed startup, compensation, tail controls and terminal pay')
