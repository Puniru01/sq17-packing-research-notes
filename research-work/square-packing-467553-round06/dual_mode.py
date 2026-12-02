"""Exact stress identities and Bernstein bounds for the Bidwell projection mode.

Square indices are zero based. An ordered edge i,j,n means that the upper
projection endpoint of i is at most the lower endpoint of j along n.
Polynomial coefficients are rational. Neither numerical LP nor sampling is
used in this checker.
"""

from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys


SIDE = F('4.675530093604550951633')
T0 = F('0.36204389331432338345')
B0 = F('0.33094867472273991043')
TOP = F(83, 200)
GAP = F(1, 10**22)


def reference_neighborhood():
    previous = Path(__file__).resolve().parents[1] / 'square-packing-467553-round05'
    sys.path.insert(0, str(previous))
    from near_endpoint import FROZEN, T, BETA, direction, poses, radius
    check(T == T0 and BETA == B0, 'reference parameter mismatch')
    c,s = direction(T)
    d,e = direction(BETA)
    axes = {'x': (1,0), 'y': (0,1), 'u': (s,-c), 'v': (c,s), 'q': (d,-e), 'z': (e,d)}
    edges = [(3,9,'u'),(9,11,'u'),(11,13,'u'),(13,6,'u'),(4,6,'y'),
             (0,1,'x'),(0,2,'y'),(1,12,'v'),(2,8,'y'),(8,9,'v'),(9,14,'v'),
             (12,13,'v'),(13,16,'v'),(14,15,'q'),(15,16,'q'),(2,10,'v'),
             (15,7,'z'),(10,11,'v'),(11,15,'v')]
    points = poses()
    worst = F(-10)
    for i,j,axis in edges:
        x,y,a,b = points[i]
        u,v,f,g = points[j]
        correct = []
        for n,m in ((a,b),(-b,a),(f,g),(-g,f)):
            for sign in (1,-1):
                z,w = sign*n,sign*m
                margin = ((u-x)*z+(v-y)*w-radius(a,b,z,w)-radius(f,g,z,w))
                if (z,w) == axes[axis]:
                    correct.append(margin)
                else:
                    worst = max(worst,margin)
        check(correct and min(correct)>0,'reference directed separator mismatch')
    rho, spread, eta = F('0.01'), F(1,4000), F('0.0000000014')
    # Each coordinate of direction(p) has derivative of modulus <=2.
    total = 2*spread+eta
    check(worst < -F(1,20) and 4*rho+18*total<F(1,20), 'ambiguous separating axis')
    check(14*eta <= 1-FROZEN/SIDE, 'dilation is insufficient')
    print('reference arrays:', len(edges), 'directed pairs; every competing signed margin < -1/20')
    print('center, half-angle, within-group component radii:',rho,spread,eta)


class P:
    """Polynomials in the two half-angle parameters t,b."""

    def __init__(self, terms):
        if isinstance(terms, P):
            self.terms = terms.terms
        elif isinstance(terms, dict):
            self.terms = {k: v for k, v in terms.items() if v}
        else:
            self.terms = {(0, 0): terms} if terms else {}

    def __add__(self, other):
        out = self.terms.copy()
        for k, v in P(other).terms.items():
            out[k] = out.get(k, 0) + v
        return P(out)

    __radd__ = __add__

    def __neg__(self):
        return P({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-P(other))

    def __rsub__(self, other):
        return P(other) - self

    def __mul__(self, other):
        out = {}
        for (u, v), a in self.terms.items():
            for (r, s), b in P(other).terms.items():
                k = (u+r, v+s)
                out[k] = out.get(k, 0) + a*b
        return P(out)

    __rmul__ = __mul__


def check(cond, message):
    if not cond:
        raise ValueError(message)


def bernstein(p, a, b, c, d):
    """Convert each power monomial directly to Bernstein form on a rectangle."""
    n = max(u for u, v in p.terms)
    m = max(v for u, v in p.terms)

    def basis(z, width, degree, i, power):
        return sum(comb(power, k) * z**(power-k) * width**k
                   * F(comb(i, k), comb(degree, k)) for k in range(min(i, power)+1))

    bx = [[basis(a, b-a, n, i, u) for u in range(n+1)] for i in range(n+1)]
    by = [[basis(c, d-c, m, j, v) for v in range(m+1)] for j in range(m+1)]
    rows = [[sum(q*bx[i][u]*by[j][v] for (u,v),q in p.terms.items())
             for j in range(m+1)] for i in range(n+1)]
    return n, m, min(min(row) for row in rows)


def verify_mode(mode):
    t, b = P({(1,0): 1}), P({(0,1): 1})
    H, C, U = 1+t*t, 1-t*t, 2*t
    V, D, E = 1+b*b, 1-b*b, 2*b
    K, M = C*D-U*E, C*E+U*D
    # Every displayed normal is scaled by H*V here.
    hv = H*V
    normals = {'x': (hv,0), 'y': (0,hv), 'v': (C*V,U*V),
               'q': (H*D,-H*E), 'z': (H*E,H*D)}
    if mode == 'A':
        # Stress multipliers have been scaled by C*U*V.
        scale = C*U*V
        wall = [(0,'x',1,C*C*E), (0,'y',1,U*U*D), (1,'y',1,C*U*E),
                (8,'x',1,C*U*D), (14,'y',-1,(E*C+D*U)*U),
                (16,'x',-1,(D*U+C*E)*C)]
        edges = [(0,1,'x',C*C*E), (0,2,'y',U*U*D), (1,12,'v',C*E*H),
                 (2,8,'y',U*U*D), (8,9,'v',U*D*H), (9,14,'v',U*D*H),
                 (12,13,'v',C*E*H), (13,16,'v',C*E*H),
                 (14,15,'q',scale), (15,16,'q',scale)]
        num = (D*U*((SIDE-2)*C*H-2*H*H-C*U-(3-SIDE)*U*H)
               + E*C*H*((SIDE-3)*U-2*H-(3-SIDE)*C)-V*C*U*H)
        den = scale*H
        identity_factor = 2*V
        box = (T0, TOP, B0, TOP)
    else:
        # Scale the second ray by k=(cd-se) before clearing denominators.
        scale = U*H*V*V
        wall = [(0,'x',1,C*E*K), (0,'y',1,U*U*V*V), (1,'y',1,U*E*K),
                (2,'x',1,C*U*V*V), (7,'x',-1,U*E*M), (7,'y',-1,U*D*M),
                (16,'x',-1,(D*U+C*E)*K)]
        edges = [(0,1,'x',C*E*K), (0,2,'y',U*U*V*V), (1,12,'v',E*H*K),
                 (2,10,'v',scale), (15,7,'z',U*V*M), (10,11,'v',scale),
                 (11,15,'v',scale), (12,13,'v',E*H*K), (13,16,'v',E*H*K),
                 (15,16,'q',U*V*K)]
        num = (K*((SIDE-1)*D*U-E*(2*U+2*H+(3-SIDE)*C)-V*U)
               + M*U*((SIDE-1)*(D+E)-V) - (2*H+C+2*U)*V*V*U)
        den = scale
        identity_factor = 2*hv
        box = (T0, TOP, F(0), B0)

    center = [[P(0),P(0)] for _ in range(17)]
    costs = [[P(0) for _ in range(3)] for _ in range(17)]
    side_coefficient = P(0)

    def incident(i, axis, sign, w):
        for j, n in enumerate(normals[axis]):
            center[i][j] += sign*w*n
        group = 0 if axis in ('x','y') else 1 if axis == 'v' else 2
        costs[i][group] += w

    for i,axis,sign,w in wall:
        incident(i,axis,sign,w)
        if sign == -1:
            side_coefficient += w
    for i,j,axis,w in edges:
        incident(i,axis,-1,w)
        incident(j,axis,1,w)
    check(all(not p.terms for row in center for p in row), 'center coefficient did not cancel')

    nom_width = [[hv,(C+U)*V,(D+E)*H],[(C+U)*V,hv,K+M],[(D+E)*H,K+M,hv]]
    loss = P(0)
    for i, ws in enumerate(costs):
        nominal = 1 if 8 <= i <= 13 else 2 if i == 15 else 0
        loss += sum(w*g for w,g in zip(ws,nom_width[nominal]))
    raw = 2*SIDE*hv*side_coefficient-loss
    check(not (raw-identity_factor*num).terms, 'weighted support identity failed')

    n, m, least = bernstein(-num-GAP*den, *box)
    check(least > 0, 'sign certificate failed')
    print(f'{mode}: balanced {len(wall)} walls + {len(edges)} ordered pairs; '
          f'{n+1} x {m+1} strictly positive Bernstein coefficients')
    print(f'    least cleared control > {int(least*10**25)}/10^25')


def main():
    # If 0<=t<=T0 the old five-square chain forces L>= (6+4t)/(1+2t-t^2).
    # Its left-minus-right numerator is strictly decreasing throughout this interval.
    check(4-2*SIDE+2*SIDE*T0 < 0, 'chain monotonicity')
    deficit = 6+4*T0-SIDE*(1+2*T0-T0*T0)
    check(deficit > GAP*(1+T0*T0), 'chain sign')
    print('excluded closed side =', SIDE)
    print('cut parameters =', T0, B0)
    print('first chain at cut, normalized slack >', int(deficit/(1+T0*T0)*10**25), '/10^25')
    verify_mode('A')
    verify_mode('B')
    reference_neighborhood()
    print('All three modes exclude the stated side, with normalized residual below -1e-22.')


if __name__ == '__main__':
    main()
