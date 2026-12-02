"""Independent exact audit of the square-11 two-step support interface.

Reads frozen round05 poses; proves no upper-corner scalar facts.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'input/research-work/square-packing-467553-round05'))
from near_endpoint import poses,direction
sys.path.insert(0,str(ROOT/'input/research-work/square-packing-467553-round06'))
from free_corner_neighbors import rat_dir,mask_at,GRID

ETA=F(13,10**10);RHO=F(1,100)
REF=poses();D0=F(1,20);C0,S0=direction(D0)
TAN_MAX=F(40,399)
WHITE_COST=(1+F('1.39')-F(283,200)*2*(D0+F('.011')))/2


def audit_interval(lo,hi):
    cs=(direction(hi)[0],direction(lo)[0])
    ss=(direction(lo)[1],direction(hi)[1])
    assert min(cs+ss)>0
    # H(t)-1.39 has a concave quadratic numerator, hence endpoint positivity
    # proves H>=1.39 on the whole interval. H<=1.5 follows from unit length.
    assert all(sum(direction(t))>F('1.39') for t in (lo,hi))
    cd=max(abs(c-s) for c,s in (direction(lo),direction(hi)))
    gamma=(cd+F('1.5')*F('.022'))/2
    def rect(i,j):
        dx=REF[j][0]-REF[i][0];dy=REF[j][1]-REF[i][1]
        xx=(dx-2*RHO,dx+2*RHO);yy=(dy-2*RHO,dy+2*RHO)
        uv=[c*x+s*y for c,s,x,y in product(cs,ss,xx,yy)]
        fv=[-s*x+c*y for c,s,x,y in product(cs,ss,xx,yy)]
        return xx,yy,min(uv),max(uv),max(map(abs,fv))
    x1,y1,u1lo,u1hi,f1=rect(2,10)
    x2,y2,u2lo,u2hi,f2=rect(10,11)
    _,_,_,_,fs=rect(2,11)
    assert min(x1+y1+x2+y2)>0
    assert x2[1]**2+y2[1]**2<((1+C0+S0)/2)**2
    assert max(x1[1]+F('.022')*y1[1],y1[1]+F('.022')*x1[1])<WHITE_COST
    for umin,umax,f in ((u1lo,u1hi,f1),(u2lo,u2hi,f2)):
        assert f+S0*umax<1
        assert C0*umin-S0*f>0
    assert f2<1
    # The wall contribution for square2 is exact in the actual direction w.
    wall_gain=F('.494')*cs[0]+F('.46')*ss[0]-(F('.011')*F('1.5')+cd)/2
    assert wall_gain>0
    ta=F(1,2)-gamma-fs
    tb=C0*(1-D0)/2-gamma-f1
    spare=min(ta,tb)
    penalty=TAN_MAX*max(F(0),-spare)
    # Lower minus upper for w.P11, retaining correlation c(x11-1)+s(y11-2).
    px=REF[11][0]+RHO-1
    py=REF[11][1]+RHO-2
    lower_gap=F(3,2)-cs[1]*px-ss[1]*py-penalty
    return spare,wall_gain,penalty,lower_gap


def main():
    tlo,thi=F('.3620439'),F('.4075')
    clo,slo=direction(tlo);chi,shi=direction(thi)
    r13lo=(slo-ETA)/(1+clo+ETA)
    r13hi=(shi+ETA)/(1+chi-ETA)
    r11lo=(r13lo-F(1,25))/(1+r13lo*F(1,25))
    r11hi=(r13hi+F(1,25))/(1-r13hi*F(1,25))
    assert r11lo>F('.316') and r11hi<F('.456')
    print('r11 preliminary exact bounds:',float(r11lo),float(r11hi))
    spare,wall,_,_=audit_interval(F('.316'),F('.41'))
    assert spare>0
    print('entire accepted r11 range: spare>',float(spare),'wall gain>',float(wall))
    rows=[audit_interval(F(i,1000),F(i+1,1000)) for i in range(410,456)]
    gap=min(row[3] for row in rows)
    assert gap>0
    print('46 rejected high-r11 intervals: gap>',float(gap),
          'largest negative-spare penalty=',float(max(row[2] for row in rows)))
    # Exhaust every actual own11 direction and every surviving low-red
    # direction, with the standard closed-cell g<-17/500 deletion rule.
    rg=[F(i,2000) for i in range(632,821)]
    bg=[F(i,2000) for i in range(461,662)]+[F('.3309487')]
    xy=[(REF[15][k]-REF[11][k])*GRID for k in (0,1)]
    assert all(x.denominator==1 for x in xy)
    assert sum(map(abs,xy))<=2*GRID
    masks={}
    for ra,rb in zip(rg,rg[1:]):
        for ba,bb in zip(bg,bg[1:]):
            mask=mask_at(11,15,(rat_dir((ra+rb)/2),rat_dir((ba+bb)/2,-1)),
                         *map(int,xy))
            masks[mask]=masks.get(mask,0)+1
            assert mask in (0,2)
    print('own11->15 closed SAT cells:',sum(masks.values()),'mask counts=',masks)
    print('Generalized signed-spare transfer and angle truncation PASS')

if __name__=='__main__':main()
