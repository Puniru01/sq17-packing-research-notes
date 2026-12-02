"""Exact endpoint identities and monotonicity for the branch residuals.

The two sparse root polynomials define the Bidwell endpoint in
Sq17Lean/EndpointRootData.lean at commit 0a7167efa8dcae7fa73855890630fb7e2de550ed.
Their unique special root is localized by Sq17Lean/EndpointRoot.lean.
"""

from fractions import Fraction as F
from dual_mode import P, bernstein, check


POLY0 = P({(0,1):1,(1,0):1,(1,1):-1,(1,2):-3,(2,0):-3,(2,2):1,
           (3,0):-1,(3,2):-1,(4,0):-1,(4,1):-1,(4,2):-1,(5,1):1})
POLY1 = P({(0,1):-1,(0,2):4,(0,3):-1,(1,1):3,(1,2):-2,(1,3):-5,(1,4):2,
           (2,1):-4,(2,2):-2,(2,3):4,(2,4):2,(3,0):-2,(3,2):2,(4,0):-2,
           (4,1):1,(4,2):-2,(4,3):1,(5,1):1,(5,3):1})
T = P({(1,0):1})
B = P({(0,1):1})
H,C,U = 1+T*T,1-T*T,2*T
V,D,E = 1+B*B,1-B*B,2*B
DEN_A,DEN_B = V*C*H*U,H*V*V*U


def numerators(L):
    a = (D*((L-2)*C*H-2*H*H-C*U-(3-L)*U*H)*U
         +E*((L-3)*U-2*H-(3-L)*C)*C*H-V*C*H*U)
    b = ((C*D-U*E)*((D*(L-1)-2*E-V)*U-E*(2*H+(3-L)*C))
         +(C*E+U*D)*((D+E)*(L-1)-V)*U-(2*H+C+2*U)*V*V*U)
    return a,b


def derivative(p, axis):
    out = {}
    for (i,j),v in p.terms.items():
        if axis == 0 and i:
            out[i-1,j]=v*i
        if axis == 1 and j:
            out[i,j-1]=v*j
    return P(out)


def check_identities():
    w,n = 1+2*T-T*T,6+4*T
    a0,b0 = numerators(0)
    a1,b1 = numerators(1)
    aa,bb = w*a0+n*(a1-a0),w*b0+n*(b1-b0)
    # At L=n/w, A=poly0/[t(t+1)HV], B-kA=2*poly1/[V²(t+1)H²].
    a = aa*T*(T+1)*H*V-POLY0*w*DEN_A
    b = ((bb*DEN_A*H*V-(C*D-U*E)*aa*DEN_B)*V*V*(T+1)*H*H
         -2*POLY1*w*DEN_A*DEN_B*H*V)
    check(not a.terms, 'first root polynomial identity failed')
    check(not b.terms, 'second root polynomial identity failed')


def check_derivatives():
    for L in (F('4.67553'),F('4.67554')):
        a,b = numerators(L)
        for name,p,ib,sgn in (
            ('A',a,(F('.3309'),F(1)),-1),
            ('B',b,(F(0),F('.331')),1)):
            lower_t = bernstein(-derivative(p,0),F('.362'),F('.415'),*ib)[2]
            lower_b = bernstein(sgn*derivative(p,1),F('.362'),F('.415'),*ib)[2]
            check(lower_t>0 and lower_b>0, 'nonmonotone Bernstein enclosure')
            print(f'L={L}, {name}, lower controls for -partial_t and {sgn}*partial_b',
                  lower_t, lower_b)
    a0,b0 = numerators(0)
    a1,b1 = numerators(1)
    for name,p,ib in [('A',a1-a0,(F('.3309'),F(1))),('B',b1-b0,(F(0),F('.331')))]:
        lb = bernstein(p,F('.362'),F('.415'),*ib)[2]
        check(lb>1,'nonpositive slope in the container side')
        print(f'{name}, lower control for partial_L', lb)


if __name__ == '__main__':
    check_identities()
    print('both endpoint polynomial identities passed coefficientwise')
    check_derivatives()
