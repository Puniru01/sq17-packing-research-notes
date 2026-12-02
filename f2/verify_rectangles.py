"""Replay the rectangle DAG using plain Python integers. Run with python -B."""
from collections import Counter
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
LABELS=[0,1,4,6,8,12,16,17,18,19,20]

def require(test,msg):
    if not test:
        raise ValueError(msg)

def split(b,axis,z):
    require(axis in (0,1) and b[2*axis] <= z <= b[2*axis+1], 'invalid closed cut')
    l,r=list(b),list(b)
    l[2*axis+1]=r[2*axis]=z
    return l,r

def collision(u,v):
    def rad(b):
        h=min(1415,2*b[1],2*(4676-b[0]),2*b[3],2*(4676-b[2]))
        require(h>0,'invalid wall range')
        return 500000//h
    x=max(u[1]-v[0],v[1]-u[0])
    y=max(u[3]-v[2],v[3]-u[2])
    if x*x+y*y<1000000:
        return 'disk_disk'
    a,b=rad(u),rad(v)
    if max(x,y)<a+b:
        return 'square_square'
    if any(max(0,x-r)**2+max(0,y-r)**2<250000 for r in (a,b)):
        return 'mixed'
    return None

def verify():
    data=json.loads((HERE/'F2_RECTANGLES.json').read_text(encoding='utf-8'))
    require(data['labels']==LABELS,'wrong labels')
    require(collision([500,500,500,500],[1500,1500,500,500]) is None,'legal contact rejected')
    require(collision([500,500,500,500],[1499,1499,500,500]) is not None,'overlap missed')
    facts=[]
    counts=Counter()
    for i,u,r in data['facts']:
        def known(n,j,v):
            require(0<=n<len(facts) and facts[n]==(j,v),'invalid earlier fact')
        def check_peer(j,v,t):
            if t==0:
                why=collision(u,v)
                require(why is not None,'compatible rectangle pair')
                counts[why]+=1
            elif isinstance(t,int):
                known(t-1,j,v)
            else:
                axis,z,left,right=t
                a,b=split(v,axis,z)
                check_peer(j,a,left)
                check_peer(j,b,right)
        op=r[0]
        if op=='p':
            a,b,c=data['facets'][i][r[1]]
            minimum=a*u[0 if a>=0 else 1]+b*u[2 if b>=0 else 3]
            require(c<minimum,'wrong polygon exclusion')
        elif op=='s':
            _,axis,z,l,k=r
            a,b=split(u,axis,z)
            known(l,i,a)
            known(k,i,b)
        elif op=='v':
            _,j,t=r
            require(0<=j<len(LABELS) and i!=j,'invalid peer')
            check_peer(j,data['bounds'][j],t)
        else:
            raise ValueError(op)
        counts[op]+=1
        facts.append((i,u))
    target=LABELS.index(12)
    require(facts[data['end']]==(target,data['bounds'][target]),'incomplete root')
    print(json.dumps({'accepted':True,'facts':len(facts),'empty_cell':12,'counts':dict(counts)}))

if __name__=='__main__':
    verify()
