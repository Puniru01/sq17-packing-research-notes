"""Exact scalar bridge for a free square-11 direction.

All arithmetic uses Fraction. No geometric/SAT assumptions are established by
this file: the report records the precise inequalities to which it applies.
It verifies positivity over CLOSED rectangles by Bernstein coefficients.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json

S=F('4.67553')
U=F('4.675530093604552')
TMIN=F('0.3620439')
TMID=F('0.363')
TMAX=F('0.41')
BCUT=F('0.3308')
BMID=F('0.3309487')
GAP=F(1,10**7)
ETA=F(13,10**10)


def pieces(t,b,L=S):
    T,C,R=1+t*t,1-t*t,2*t
    J,D,E=1+b*b,1-b*b,2*b
    K=(L-3)*(C+R)-2*T
    Q=J*J*R
    ZX=(L-2)*Q-(D+E)*J*R+D*E*K
    ZY=(L-3)*Q+(E-D)*J*R-E*E*K
    GN=6-L+(4-2*L)*t+L*t*t
    VN=C*ZX+R*ZY
    WN=-R*ZX+C*ZY
    return T,Q,ZX,ZY,GN,VN,WN


def values(t,b,L=S):
    T,Q,X,Y,G,V,W=pieces(t,b,L)
    return {'Zx':X/Q,'Zy':Y/Q,'G':G/T,'D':V/(T*Q),
            'J':W/(T*Q),'F':V/(T*Q)-2,
            'coupled':V/(T*Q)-2-G/(20*T),
            'norm_margin':4-(X*X+Y*Y)/(Q*Q)}


def polys(kind,t,b,L=S):
    T,Q,X,Y,G,V,W=pieces(t,b,L)
    if kind=='norm':
        # ||Z||<2-GAP; degree <= (4,8).
        return (2-GAP)**2*Q*Q-X*X-Y*Y
    if kind=='coupled':
        # F(v)-G/20 < -GAP; degree <= (4,4).
        return (2-GAP)*T*Q-V+G*Q/20
    if kind=='D_positive':
        # v dot Z > 0; degree <= (4,4).
        return V
    if kind=='J_upper':
        # J < 7/400; degree <= (4,4).
        return F(7,400)*T*Q-W
    if kind=='J_lower':
        # J > -7/400; degree <= (4,4).
        return F(7,400)*T*Q+W
    raise ValueError(kind)


def controls(values):
    n=len(values)-1
    if n==0:return values[:]
    rows=[]
    for k,val in enumerate(values):
        x=F(k,n)
        rows.append([comb(n,i)*x**i*(1-x)**(n-i) for i in range(n+1)]+[val])
    for i in range(n+1):
        pivot=next(k for k in range(i,n+1) if rows[k][i])
        rows[i],rows[pivot]=rows[pivot],rows[i]
        v=rows[i][i]
        rows[i]=[x/v for x in rows[i]]
        for k in range(n+1):
            if k!=i:
                m=rows[k][i]
                rows[k]=[x-m*y for x,y in zip(rows[k],rows[i])]
    return [row[-1] for row in rows]


def certificate(kind,rect,L=S):
    n,m=(4,8) if kind=='norm' else (4,4)
    ta,tb,ba,bb=rect
    cols=[]
    for j in range(m+1):
        b=ba+(bb-ba)*F(j,m)
        cols.append(controls([polys(kind,ta+(tb-ta)*F(i,n),b,L)
                              for i in range(n+1)]))
    rows=[controls([col[i] for col in cols]) for i in range(n+1)]
    # Independent rational interpolation identity check on a denser grid.
    for i in range(n+2):
        for j in range(m+2):
            u,v=F(i,n+1),F(j,m+1)
            val=sum(rows[k][l]*comb(n,k)*u**k*(1-u)**(n-k)
                    *comb(m,l)*v**l*(1-v)**(m-l)
                    for k in range(n+1) for l in range(m+1))
            expected=polys(kind,ta+(tb-ta)*u,ba+(bb-ba)*v,L)
            assert val==expected,(kind,'identity failure',i,j)
    minimum=min(map(min,rows))
    return {'kind':kind,'rectangle':[str(z) for z in rect],
            'bidegree':[n,m],'minimum_control':str(minimum),
            'positive':minimum>0,
            'controls':[[str(z) for z in row] for row in rows]}


def main():
    jobs=[('norm',(TMID,TMAX,F(0),BMID)),
          ('norm',(TMIN,TMID,F(0),BCUT))]
    corner=(TMIN,TMID,BCUT,BMID)
    jobs.extend((kind,corner) for kind in ('coupled','D_positive','J_upper','J_lower'))
    records=[]
    for kind,rect in jobs:
        record=certificate(kind,rect)
        records.append(record)
        print(kind,record['rectangle'],'min=',float(F(record['minimum_control'])),
              'positive=',record['positive'],flush=True)
        assert record['positive'],(kind,rect,record['minimum_control'])
    # The common-direction lower-chain coefficient after converting each
    # actual anchor costs at most 2 eta in the sine per anchor.
    low_error=F('11.74')*ETA
    high_error=F('9.308e-8')
    assert high_error+low_error/20<GAP
    print('allowed high error=',high_error,'low error=',low_error,
          'combined=',high_error+low_error/20,'<',GAP)
    control=values(TMIN,BMID,U)
    assert control['coupled']>0
    print('U control at (TMIN,BMID): coupled residual=',float(control['coupled']),'>0')
    reference_t=F('0.36204389331432338345')
    reference_b=F('0.33094867472273991043')
    actual_control=values(reference_t,reference_b,U)
    assert actual_control['G']<0 and actual_control['F']>0
    print('U reference parameters: G=',float(actual_control['G']),
          'F=',float(actual_control['F']))
    # A whole rational parameter box surviving the LOW scalar relaxation
    # alone, while violating the old three-blue eta-nearness assumption.
    # It is not claimed to be a true packing; the new upper bridge closes it.
    ta,tb=F('.362044'),F('.362044001')
    aa,ab=F(4,10**8),F(6,10**8)
    g_upper=values(ta,F(0))['G']
    derivative_upper=(4-2*S)*(1-tb*tb)+(4*S-12)*tb
    assert derivative_upper<0
    sin_min=2*aa/(1+aa*aa)
    sin_max=2*ab/(1+ab*ab)
    low_upper=g_upper+F(7,20)*sin_max
    c_min=(1-tb*tb)/(1+tb*tb)
    coordinate_distance_lower=c_min*sin_min
    assert low_upper<0 and coordinate_distance_lower>2*ETA
    survivor={'status':'scalar lower-chain relaxation only; not a true packing',
              'closed_t_interval':[str(ta),str(tb)],
              'closed_relative_half_angle_interval':[str(-ab),str(-aa)],
              'G_plus_0.35_abs_sin_upper':str(low_upper),
              'square11_vs_anchor_y_component_gap_lower':str(coordinate_distance_lower),
              'three_blue_necessary_gap_cap':str(2*ETA),
              'new_scalar_bridge_excludes_this_box':True}
    Path(__file__).with_name('LOW_ONLY_SURVIVOR.json').write_text(
        json.dumps(survivor,ensure_ascii=False,indent=2)+'\n')
    print('LOW-only box: scalar upper=',float(low_upper),
          'direction component gap lower=',float(coordinate_distance_lower))
    report={'side':str(S),'gap':str(GAP),'certificates':records,
            'error_budget':{'high':str(high_error),'low':str(low_error),
                            'combined':str(high_error+low_error/20)},
            'U_control':{'side':str(U),'t':str(TMIN),'b':str(BMID),
                         'coupled_residual':str(control['coupled'])},
            'U_reference_control':{'t':str(reference_t),'b':str(reference_b),
                                   'G':str(actual_control['G']),
                                   'F':str(actual_control['F'])},
            'low_only_survivor':survivor}
    path=Path(__file__).with_name('SCALAR_BRIDGE_CERTIFICATE.json')
    path.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print('wrote',path.name)

if __name__=='__main__':main()
