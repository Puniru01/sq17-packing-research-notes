#!/usr/bin/env python3
"""Exact complete arc-consistency cover for one SQ17 branch; not an exclusion.

Every real configuration in the original strict branch has a state in the
reported surviving domains. Closed supersets and tangencies are retained.
"""
from pathlib import Path
from fractions import Fraction as F
import sys,json,time,argparse,hashlib
try:
 import resource
except ImportError:
 resource=None
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'source'))
import shared_center_filter as engine
LABELS_IN_SQUARE_ORDER=[0,4,6,2,1,12,7,3,14,5,18,20,8,21,9,13,11]
LABELS=sorted(LABELS_IN_SQUARE_ORDER)
def need(ok,s):
 if not ok:raise ValueError(s)
def bits(d):
 while d:
  q=d&-d;d-=q;yield q.bit_length()-1
def digest(d):
 return hashlib.sha256(','.join(hex(d[i]) for i in LABELS).encode()).hexdigest()
def model_hash(sol,support,initial):
 h=hashlib.sha256(digest(initial).encode())
 for i in LABELS:
  h.update(str(sol.prepared[i][0].tolist()).encode())
  h.update(str(sol.prepared[i][2]).encode())
 for (i,j),rows in sorted(support.items()):
  n=(len(sol.prepared[j][0])+7)//8
  h.update(str((i,j,n,len(rows))).encode())
  for row in rows:h.update(row.to_bytes(n,'little'))
 return h.hexdigest()
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--mesh',type=int,default=65);p.add_argument('--angles',type=int,default=20);p.add_argument('--certificate',type=Path,default=HERE/'BRANCH_COVER_CERTIFICATE.json');p.add_argument('--replay',action='store_true');p.add_argument('--report',type=Path,default=HERE/'BRANCH_COVER_REPORT.json');p.add_argument('--search-output',type=Path);p.add_argument('--check-witness',type=Path);a=p.parse_args()
 need(sys.flags.optimize==0,'preserved engine asserts require nonoptimized Python')
 start=time.perf_counter();engine.FRAME=467553
 sol=engine.Solver(HERE/'source/cells.json',a.mesh,a.angles,4)
 sol.cells[0]=engine.cut(sol.cells[0],1,F(447,500),True)
 sol.cells[2]=engine.cut(sol.cells[2],1,F(378153,100000),False)
 for z in LABELS: sol.prepare(z)
 initial={z:(1<<len(sol.prepared[z][0]))-1 for z in LABELS}
 support={};neighbors={z:[] for z in LABELS}
 for i in LABELS:
  for j in LABELS:
   if i==j:continue
   rel=sol.pair(i,j)
   if rel is not None:support[i,j]=rel;neighbors[i].append(j)
 print('Model built states',sum(d.bit_count() for d in initial.values()),'seconds',time.perf_counter()-start,flush=True)
 def revise(d,i,j):return sum(1<<u for u in bits(d[i]) if support[i,j][u]&d[j])
 d=initial.copy();trace=[];queue=LABELS[:]
 while queue:
  j=queue.pop()
  for i in neighbors[j]:
   live=revise(d,i,j)
   if live!=d[i]:
    trace.append([i,j,d[i].bit_count(),live.bit_count()]);d[i]=live
    need(live>0,'empty domain encountered; upgrade to exclusion certificate')
    if i not in queue:queue.append(i)
 final={}
 for z in LABELS:
  live=list(bits(d[z]));boxes=[sol.prepared[z][0][u,:4].tolist() for u in live];offset=sol.prepared[z][2]
  angles=sorted({next(k for k in range(sol.n) if offset[k]<=u<offset[k+1]) for u in live})
  final[str(z)]={'square_index':LABELS_IN_SQUARE_ORDER.index(z),'live_state_indices':live,
   'bitmask_hex':hex(d[z]),'state_count':len(live),'angle_cell_indices':angles,
   'coordinate_hull_units_1e5':[min(q[0] for q in boxes),max(q[1] for q in boxes),min(q[2] for q in boxes),max(q[3] for q in boxes)]}
 body={'schema':'SQ17-LAST11-COMPLETE-AC-COVER-v1','status':'NONEMPTY COMPLETE OUTER COVER; NOT A PACKING OR EXCLUSION',
  'S':'467553/100000','requested_branch':'original closed cell memberships and y0>447/500, y3<378153/100000',
  'covered_superset':'y0>=447/500, y3<=378153/100000', 'labels_in_square_order':LABELS_IN_SQUARE_ORDER,
  'mesh_thousandths':a.mesh,'angle_intervals':a.angles,'chord_subdivisions':4,
  'halfangle_stops':[str(x) for x in sol.stops],
  'source_engine_sha256':hashlib.sha256((HERE/'source/shared_center_filter.py').read_bytes()).hexdigest(),
  'cells_sha256':hashlib.sha256((HERE/'source/cells.json').read_bytes()).hexdigest(),
  'initial_state_counts':{str(z):initial[z].bit_count() for z in LABELS},
  'model_sha256':model_hash(sol,support,initial),'initial_domain_sha256':digest(initial),
  'revisions':trace,'final_domain_sha256':digest(d),'surviving_domains':final,
  'actual_configuration_cover':'every actual simultaneous configuration maps to at least one tuple of these surviving states, all listed binary relations holding',
  'scope':'only actual mask3439615 and branch(1,1); no reference center boxes or anchor directions',
  'whole_occupancy_classes_removed':0,'target_branch_excluded':False,'lean_run':False}
 raw=json.dumps(body,indent=2)+'\n'
 if a.replay:
  need(a.certificate.read_text()==raw,'certificate recomputation mismatch')
 else:a.certificate.write_text(raw)
 # A separate non-search trace replay also checks every inference and final fixed point.
 replay=initial.copy()
 for i,j,before,after in body['revisions']:
  need(replay[i].bit_count()==before,'wrong trace input')
  live=revise(replay,i,j);need(live!=replay[i] and live.bit_count()==after,'unsupported deletion');replay[i]=live
 need(digest(replay)==body['final_domain_sha256'],'final trace digest mismatch')
 need(all(revise(replay,i,j)==replay[i] for i,j in support),'not a fixed point')
 if a.search_output:
  candidate=sol.solve(LABELS,20000)
  candidate['frame']='467553/100000'
  candidate['scope']='outer finite relaxation only, no actual square packing certified'
  a.search_output.write_text(json.dumps(candidate,indent=2)+'\n')
  print('SEARCH',candidate['result'],'nodes',candidate['nodes'],flush=True)
 witness_path=a.check_witness or a.search_output
 if witness_path:
  candidate=json.loads(witness_path.read_text());need(candidate['result']=='relaxation feasible','no candidate to replay')
  witness={int(z):row['state'] for z,row in candidate['witness'].items()}
  need(set(witness)==set(LABELS),'missing candidate square')
  for z,u in witness.items():
   need((replay[z]>>u)&1,'candidate is outside complete residual cover')
   row=candidate['witness'][str(z)];need(row['box_units_1e5']==sol.prepared[z][0][u,:4].tolist(),'candidate box altered')
   offset=sol.prepared[z][2];aa=next(k for k in range(sol.n) if offset[k]<=u<offset[k+1])
   need(row['angle_interval']==[str(sol.stops[aa]),str(sol.stops[aa+1])],'candidate angle altered')
  need(max(v[1] for v in sol.exact_polygons[0][witness[0]])>F(447,500),
       'candidate square0 state lies only on the strict excluded boundary')
  need(min(v[1] for v in sol.exact_polygons[2][witness[2]])<F(378153,100000),
       'candidate square3 state lies only on the strict excluded boundary')
  pairs=0
  for q,i in enumerate(LABELS):
   for j in LABELS[:q]:
    rel=sol.pair(i,j)
    need(rel is None or (rel[witness[i]]>>witness[j])&1,'candidate pair has no support')
    pairs+=1
  need(pairs==136,'missing candidate pair')
  print('WITNESS REPLAY PASS: 17 shared states, all136 outer pair relations; endpoint states meet strict branch; NOT real squares',flush=True)
 summary={'status':'PASS','certificate_sha256':hashlib.sha256(raw.encode()).hexdigest(),
  'initial_states':sum(x.bit_count() for x in initial.values()),'surviving_states':sum(x.bit_count() for x in d.values()),
  'revisions':len(trace),'wall_seconds':time.perf_counter()-start,
  'max_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss if resource is not None else None,
  'relation_pairs':len(support)//2,'target_branch_excluded':False,'lean_run':False}
 a.report.write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2),flush=True)
 for z in LABELS:print('label',z,'square',LABELS_IN_SQUARE_ORDER.index(z),'hull',final[str(z)]['coordinate_hull_units_1e5'],'angles',final[str(z)]['angle_cell_indices'],flush=True)
if __name__=='__main__':main()
