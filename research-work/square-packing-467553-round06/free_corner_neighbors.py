"""Repeat the local axis check allowing 7, 14 and 16 to rotate freely.

The walls enclose their half-angle parameters in [-11/1000,11/1000].
Integer products compare the signed projections with rational thresholds.
"""

from fractions import Fraction as F
from functools import cache
import argparse
from corner_modes import DIVISIONS, NONRED, RED_PAIRS, TMIN, BMID, TOL, intervals, check
from near_endpoint import FROZEN, GRID, T, direction, poses


FREED = {7,14,16}


def rat_dir(z, sign=1):
    a,b=z.numerator,z.denominator
    return b*b-a*a,sign*2*a*b,b*b+a*a


ZERO=rat_dir(F(0))
REF_BLUE=rat_dir(T)
MODE_AXIS={"x":(1,0,1),"y":(0,1,1),"v":REF_BLUE,
           "u":(REF_BLUE[1],-REF_BLUE[0],REF_BLUE[2])}
STEPS = tuple(rat_dir(F(2*k+1,2*DIVISIONS)) for k in range(-22,22))
TAU = 2*GRID*TOL
check(TAU.denominator==1,"tolerance does not match comparison scale")
TAU = int(TAU)


def mask_at(i,j,dirs,dx,dy):
    masks=0
    for owner in range(2):
        a,b,q=dirs[owner]
        c,d,r=dirs[1-owner]
        for basis,(n,m) in enumerate(((a,b),(-b,a))):
            proj=2*(dx*n+dy*m)*r
            width=GRID*(q*r+abs(n*c+m*d)+abs(-n*d+m*c))-TAU*q*r
            index=2*(2*owner+basis)
            if proj>=width:masks|=1<<(index+1)
            if -proj>=width:masks|=1<<index
    return masks


def target(label,i,j):
    nx,ny,nq=MODE_AXIS[label]; mask=0
    for owner,k in enumerate((i,j)):
        x,y,z=REF_BLUE if k in range(8,14) else ZERO
        for basis,(a,b) in enumerate(((x,y),(-y,x))):
            for sign in (-1,1):
                if (a*nq*sign,b*nq*sign)==(nx*z,ny*z):
                    mask|=1<<(2*(2*owner+basis)+int(sign>0))
    return mask


def check_axes(all_white=False, detached=(), blue_test=None):
    nonred_pairs = [row for row in NONRED if not any(i in detached for i in row[:2])]
    free=FREED|{0,1,2,3,4,6} if all_white else FREED
    base=poses()
    for i,axis in ((7,0),(7,1),(14,1),(16,0)):
        check(base[i][axis]>=FROZEN-F(1,2),"missing reference wall")
    for i in free:
        x,y=base[i][:2]
        check(min(x,y,FROZEN-x,FROZEN-y)<=F(500001,1000000),"too far from a wall")
    if all_white:
        for i,j,axis in ((0,1,1),(0,2,0),(4,6,0)):
            check(base[i][axis]==base[j][axis],"stack centers transversely unequal in reference")
        check(abs(base[8][0]-base[2][0])+F(2,100)<F(225,1000),"stack oblique shift")
        hmax=2*(F(500001,1000000)+F(1,100))
        cos_sin=(hmax*hmax-1)/2
        check(cos_sin/F(7,10)<F(29,1000)
              and 1-F(29,1000)**2>F(999,1000)**2
              and cos_sin/F(999,1000)<F(21,1000)
              and F(21,1999)<F(11,1000),"free wall angle cap")
        cos_rel=F(999,1000)**2-F(21,1000)**2
        check(F(42,1000)/(1+cos_rel)<F(3,100),"relative white half-angle cap")
        check(min(F(494,1000), F(485,1000))-F(21,1000)>F(46,100),
              "wall stack transfer")
        support_loss=(F(27,100)+F(11,1000)*F(3,2))/2
        check(F(225,1000)+support_loss<F(46,100),"2 to 8 transfer")
        check(min(F(7,10),F(55,100))*(F(494,1000)+F(46,100))>support_loss,
              "oblique arrivals and lower chain endpoint")
    centers=[(int(x*GRID),int(y*GRID)) for x,y,_,_ in base]
    check(all(F(x,GRID)==p[0] and F(y,GRID)==p[1] for (x,y),p in zip(centers,base)),
          "coordinate scale mismatch")
    @cache
    def choices_aux(i,j,blue,red):
        dx=centers[j][0]-centers[i][0];dy=centers[j][1]-centers[i][1]
        check(abs(dx)+abs(dy)<=2*GRID,"bad center-difference bound")
        orient=lambda k: red if k==15 else (blue if 8<=k<=13 else ZERO)
        if i not in free and j not in free:
            return mask_at(i,j,(orient(i),orient(j)),dx,dy)
        if i in free and j in free:
            mask=0
            for z in STEPS:
                for w in STEPS:
                    mask|=mask_at(i,j,(z,w),dx,dy)
            return mask
        mask=0
        for w in STEPS:
            mask|=mask_at(i,j,(w if i in free else orient(i),w if j in free else orient(j)),dx,dy)
        return mask
    def choices(i,j,v,p):
        return choices_aux(i,j,v if 8<=i<=13 or 8<=j<=13 else ZERO,p if 15 in (i,j) else ZERO)
    blue=[]
    for lower,upper in intervals(TMIN):
        v=rat_dir((lower+upper)/2)
        opts=[]
        for i,j,label in nonred_pairs:
            m=choices(i,j,v,ZERO)
            if m==0:break
            opts.append((m,target(label,i,j)))
        else:
            if blue_test is not None and not blue_test(lower,upper,v):
                continue
            check(all((m&~n)==0 for m,n in opts),f"wrong nonred axis at {lower}")
            blue.append((lower,upper,v))
    red=[]
    for lower,upper in intervals(BMID):
        p=rat_dir((lower+upper)/2,-1)
        opts=[choices(i,j,ZERO,p) for i,j,_ in RED_PAIRS[:3]]
        if not all(opts):continue
        needed=(1,2) if upper<=BMID else (0,1)
        check(all(opts[k]==1<<(2*RED_PAIRS[k][2]+1) for k in needed),
              f"wrong red/white axis at {lower}")
        red.append((lower,upper,p))
    check(all(F(31,100)<=lo and hi<=F(41,100) for lo,hi,_ in blue),"blue hull too wide")
    check(all(F(22,100)<=lo and hi<=F(52,100) for lo,hi,_ in red),"red hull too wide")
    mixed=empty=0
    for lt,ut,v in blue:
        if ut<=TMIN:continue
        for lb,ub,p in red:
            if lb>=BMID:continue
            m=choices(11,15,v,p)
            check(m in (0,2),f"wrong mixed axis at {lt},{lb}")
            mixed+=1;empty+=not m
    # Conservative explicit lower bounds for the single-square support
    # differences in RIGHT_CORNER.txt, section 7, after multiplication by 2.
    A=F(989,1000);B=F(11,1000);hMax=F(3,2)
    f14=(A*F(55,100)-F(27,100)-B*hMax)*F(57,100)+A*F(41,100)-F(49,100)-B*hMax
    f16=(A*F(70,100)-F(27,100)-B*hMax)*F(41,100)+A*F(57,100)-F(49,100)-B*hMax
    check(f14>F(4,100) and f16>F(2,10),"corner transfer slack not positive")
    print("fully free wall neighbors (0-based):",sorted(free))
    print("surviving global blue half-angle intervals:",len(blue),"hull",blue[0][0],blue[-1][1])
    print("surviving full red half-angle intervals:",len(red),"hull",red[0][0],red[-1][1])
    print("joint boxes tested:",mixed,"empty:",empty,"incorrect signed axes: 0")
    print("two wall transfer coefficients >=",f14,f16)
    return blue[0][0], blue[-1][1]


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-white",action="store_true",
                        help="also free the six previously near-axial wall squares")
    check_axes(all_white=parser.parse_args().all_white)
