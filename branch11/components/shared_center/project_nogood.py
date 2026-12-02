#!/usr/bin/env python3
"""Project the exact shared-centre contradiction to its nine used squares.

This is a forbidden simultaneous STATE PATTERN, not a forbidden full cell set.
The other eight squares are irrelevant to this particular contradiction.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse,hashlib,json
from shared_center_lp import build,exact_combination,need,LABELS


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input',required=True,type=Path)
    ap.add_argument('--certificate',required=True,type=Path)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--replay',type=Path)
    a=ap.parse_args();inp=json.loads(a.input.read_text());cert=json.loads(a.certificate.read_text())
    boxes,angles,rows,pairs=build(inp['outer_assignment'],inp['cells'])
    digest=hashlib.sha256(json.dumps(rows,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    need(digest==cert['linear_system_sha256'],'linear system mismatch')
    weights=[F(0)]*len(rows);used=set();selected=[]
    for index,value in cert['nonzero_weights']:
        need(0<=index<len(rows) and not weights[index],'invalid weight index')
        weights[index]=F(value);need(weights[index]>0,'nonpositive active weight')
        row=rows[index];parts=row['tag'].split('_')
        deps={int(parts[1]),int(parts[2])} if parts[0]=='pair' else {int(parts[1])}
        need(parts[0] in ('pair','box','wall','cell'),'unknown dependency type')
        need({int(k)//2 for k in row['coefficients']}<=deps,'row has an unrecorded variable')
        used|=deps;selected.append({'index':index,'tag':row['tag'],'square_dependencies':sorted(deps)})
    combo=exact_combination(rows,weights,boxes)
    need(combo==cert['exact_combination'] and F(combo['strict_contradiction'])>0,'invalid exact contradiction')
    need(used=={3,7,9,10,12,13,14,15,16},'unexpected projected square set')
    for i in set(range(17))-used:
        need(all(F(combo['weighted_coefficients'][2*i+k])==0 for k in (0,1)),
             'discarded square has a residual coefficient')
    pattern=[]
    for i in sorted(used):
        w=inp['outer_assignment']['witness'][str(LABELS[i])]
        pattern.append({'square_index':i,'cell_label':LABELS[i],'state_index_in_final50_model':w['state'],
                        'closed_center_box':[str(v) for v in boxes[i]],
                        'closed_halfangle_interval':[str(v) for v in angles[i]]})
    body={'schema':'SQ17-LAST11-PROJECTED-STATE-NOGOOD-v1',
          'status':'these nine closed box/angle states cannot occur simultaneously',
          'scope':'only this nine-state geometric pattern, not the nine full polygon cells and not the complete(1,1) branch',
          'square_indices':sorted(used),'state_pattern':pattern,'active_row_dependencies':selected,
          'source_linear_system_sha256':digest,'strict_gap':combo['strict_contradiction'],
          'other_eight_squares':'arbitrary; not used in any active row or residual term',
          'cannot_delete_individual_states':True,'whole_branch_excluded':False,'whole_occupancy_classes_removed':0}
    raw=json.dumps(body,indent=2)+'\n'
    if a.replay:need(a.replay.read_text()==raw,'projected certificate differs')
    else:a.output.write_text(raw)
    print('PASS nine-square state nogood:',sorted(used))
    print('Exactly16 active rows; unused variables have zero coefficients. Entire(1,1) remains OPEN.')


if __name__=='__main__':main()
