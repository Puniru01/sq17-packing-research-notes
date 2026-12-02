"""Replay the five (1,1) checks offline. Requires Python 3.10+ and NumPy."""
import json
from pathlib import Path
import subprocess
import sys
import argparse
from uuid import uuid4

ROOT=Path(__file__).resolve().parent

def run(name,*args):
    print(name,flush=True)
    subprocess.run([sys.executable,'-B',*map(str,args)],cwd=ROOT,check=True)

def main():
    if sys.flags.optimize:
        raise ValueError('Run without Python optimization. Some component checks use assert.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,help='new directory for the generated evidence')
    args=parser.parse_args()
    out=(args.out or Path.cwd()/('sq17-replay-'+uuid4().hex[:10])).resolve()
    out.mkdir(parents=True,exist_ok=False)
    scope=out/'scope.json'
    run('1/5 scope, reference layout and controls','components/audit/scope_audit.py',
        '--input','components/audit/BRANCH_CONTROL_INPUT.json','--out',scope)
    expected=ROOT/'components/audit/SCOPE_AUDIT_CERTIFICATE.json'
    if scope.read_bytes().replace(b'\r\n',b'\n')!=expected.read_bytes().replace(b'\r\n',b'\n'):
        raise ValueError('changed scope certificate')
    run('2/5 exact angle vertices','components/angle/left_angle_certificate.py',
        '--input','input/geometry_input.json','--replay','components/angle/LEFT_ANGLE_CERTIFICATE.json')
    data='components/shared_center/SHARED_CENTER_INPUT.json'
    combo='components/shared_center/SHARED_CENTER_CERTIFICATE.json'
    run('3/5 rational shared-center contradiction','components/shared_center/shared_center_lp.py',
        '--input',data,'--replay',combo)
    run('4/5 nine-square projection','components/shared_center/project_nogood.py',
        '--input',data,'--certificate',combo,'--replay','components/shared_center/PROJECTED_NOGOOD.json')
    summary=out/'finite.json'
    run('5/5 finite outer cover','components/finite/branch_cover.py','--mesh','50','--angles','20',
        '--certificate','components/finite/BRANCH50_COVER_CERTIFICATE.json','--replay',
        '--report',summary,'--check-witness','components/finite/full50a20.json')
    result=json.loads(summary.read_text(encoding='utf-8'))
    if (result['status'],result['surviving_states'],result['target_branch_excluded'])!=('PASS',23782,False):
        raise ValueError('unexpected finite-cover result')
    print('Five checks passed. The (1,1) branch remains open. Evidence:',out)

if __name__=='__main__':
    main()
