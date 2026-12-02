"""Prove the required separating axes from coordinate neighborhoods, uniformly in angles."""

from fractions import Fraction as F
from pathlib import Path
import sys

from dual_mode import P, T0, B0, TOP, SIDE, bernstein, check

sys.path.insert(0,str(Path(__file__).resolve().parents[1] / 'square-packing-467553-round05'))
from near_endpoint import poses, FROZEN

RHO = F(1,100)
ETA = F(14,10**10)
OLD = [(3,9,'u'),(9,11,'u'),(11,13,'u'),(13,6,'u'),(4,6,'y')]
A = [(0,1,'x'),(0,2,'y'),(1,12,'v'),(2,8,'y'),(8,9,'v'),(9,14,'v'),
     (12,13,'v'),(13,16,'v'),(14,15,'q'),(15,16,'q')]
B = [(0,1,'x'),(0,2,'y'),(1,12,'v'),(2,10,'v'),(15,7,'z'),(10,11,'v'),
     (11,15,'v'),(12,13,'v'),(13,16,'v'),(15,16,'q')]


def exclude_competitors(name, box, pairs):
    t,b = P({(1,0):1}),P({(0,1):1})
    H,C,U = 1+t*t,1-t*t,2*t
    V,D,E = 1+b*b,1-b*b,2*b
    hv = H*V
    vectors = {'x': (hv,0), 'y': (0,hv), 'v': (C*V,U*V), 'u': (U*V,-C*V),
               'q': (H*D,-H*E), 'z': (H*E,H*D)}
    group_axes = [('x','y'),('v','u'),('q','z')]
    h,g,j = (C+U)*V,(D+E)*H,(C*D-U*E)+(C*E+U*D)
    # On the physical ranges the entries are the true widths times H*V.
    width = [[hv,h,g],[h,hv,j],[g,j,hv]]
    axis_group = {x:i for i,row in enumerate(group_axes) for x in row}
    points = [(x,y) for x,y,a,b in poses()]
    group = [1 if 8<=i<=13 else 2 if i==15 else 0 for i in range(17)]
    low = None
    axes_checked=0
    for i,j,desired in pairs:
        x,y = points[i]
        u,v = points[j]
        dirs = set(group_axes[group[i]])|set(group_axes[group[j]])
        for axis in sorted(dirs):
            z,w = vectors[axis]
            ng = axis_group[axis]
            hsum = width[group[i]][ng]+width[group[j]][ng]
            l1 = width[0][ng]
            for sign in (1,-1):
                if axis==desired and sign==1:
                    continue
                # For a wrong axis require a strictly negative signed gap even
                # after accounting for the entire center box and angular dispersion.
                poly = hsum-2*sign*((u-x)*z+(v-y)*w)-4*RHO*l1-36*ETA*hv
                n,m,least = bernstein(poly,*box)
                if least<=0:
                    raise ValueError(f'{name} failed on {(i,j,axis,sign)}, control {float(least)}')
                low=least if low is None else min(low,least)
                axes_checked+=1
    print(f'{name}: {axes_checked} signed candidates rejected, min cleared control > '
          f'{int(low*10**7)}/10^7')


def main():
    verify = F(13,50)
    exclude_competitors('low main angle, pair 8/9 cannot fit', (F(0),verify,F(0),TOP), [(8,9,None)])
    exclude_competitors('oblique chain', (verify,T0,F(0),TOP), OLD)
    exclude_competitors('upper beta branch A', (T0,TOP,B0,TOP), A)
    exclude_competitors('lower beta branch B', (T0,TOP,F(0),B0), B)
    check(14*ETA <= 1-FROZEN/SIDE,'insufficient center dilation')


if __name__=='__main__':
    main()
