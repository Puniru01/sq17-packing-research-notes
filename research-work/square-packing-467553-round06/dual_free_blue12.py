"""Rational bounds for one independently rotating blue square. No angle grid."""

from fractions import Fraction as F
from dual_center_boxes import poses, T0, TOP, FROZEN, SIDE, ETA
from dual_mode import check


def main():
    c = lambda t: (1-t*t)/(1+t*t)
    s = lambda t: 2*t/(1+t*t)
    check(F('.70') < c(TOP) <= c(T0) < F('.77'), 'cosine range')
    check(F('.63') < s(T0) <= s(TOP) < F('.71'), 'sine range')
    coords = poses()
    rho=F('.010001')
    boxes=[(F('.79'),F('.831'),F('.888'),F('.929')),
           (F('.696'),F('.737'),F('.682'),F('.723'))]
    sums=[]
    for (i,j),box,fmax in zip([(1,12),(12,13)],boxes,[F('.22'),F('.12')]):
        x0,x1,y0,y1 = box
        dx=coords[j][0]-coords[i][0]; dy=coords[j][1]-coords[i][1]
        check(x0<dx-2*rho and dx+2*rho<x1 and y0<dy-2*rho and dy+2*rho<y1,
              'relative center enclosure')
        check(-fmax < -F('.71')*x1+F('.70')*y0 and -F('.63')*x0+F('.77')*y1 < fmax,
              'transverse displacement')
        pmin=F('.70')*x0+F('.63')*y0; pmax=F('.77')*x1+F('.71')*y1
        check(fmax+F(8,17)*pmax<1 and F(15,17)*pmin-F(8,17)*fmax>0,
              'spurious blue separating axis')
        sums.append(fmax)
    # The bottom wall and center box bound square 1's rotation relative to an axis.
    e=F('.011'); h=(1+2*e-e*e)/(1+e*e)
    check(2*(coords[1][1]+rho)<h, 'white orientation too far from coordinate axes')
    x0,x1,y0,y1=boxes[0]
    check(max(x1+F('.022')*y1,y1+F('.022')*x1)<1, 'white separating axis possible')
    derivative = ((F('.77')-F('.63'))+F('1.5')*F('.022'))/2
    loss = sums[0]+derivative
    gain = min(F(1,2)-sums[1], F(1,2)*F(15,17)*(1-F(1,4)))
    check(gain-loss>F(1,50), 'insufficient total projection gain')
    check(SIDE-FROZEN<F(1,10**6) and SIDE/FROZEN-1>4*ETA, 'dilation and snap')
    check(4*F(1,10**6)*F(3,2)*(1+TOP**2)**2 < F('.0011'), 'prior untargeted margins')
    print('allowed |tan(delta/2)| <= 1/4; two-edge net gain >', gain-loss,
          'times |tan(delta)| for a nonzero delta')
    print('center radius used for the two edges =',rho, '; no rectangle sampling')


if __name__=='__main__':
    main()
