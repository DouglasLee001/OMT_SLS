#!/usr/bin/env python3
"""Run finite-optimality examples and independently check exported evidence."""
from pathlib import Path
import json,os,subprocess,sys,tempfile

ROOT=Path(__file__).resolve().parents[1]

def command(args,ok=True):
    r=subprocess.run(args,cwd=ROOT,text=True,capture_output=True,timeout=75)
    if ok and r.returncode:raise RuntimeError(r.stdout+'\n'+r.stderr)
    if not ok and not r.returncode:raise RuntimeError('Invalid evidence was accepted')
    return r

def main():
    command([sys.executable,'-B','tools/verify_bound_certificate.py','--source','examples/two-count.smt2',
             '--certificate','examples/two-count.certificate.json'])
    command([sys.executable,'-B','tools/verify_source_witness.py','--source','examples/two-count.smt2',
             '--witness','examples/two-count.witness.json','--expected-objective=-840'])
    with tempfile.TemporaryDirectory(prefix='mica-check-') as temporary:
        path=Path(temporary)/'invalid-witness.json'
        witness=json.loads((ROOT/'examples/two-count.witness.json').read_text())
        witness['assignment']['x']['value']='99'
        path.write_text(json.dumps(witness))
        command([sys.executable,'-B','tools/verify_source_witness.py','--source','examples/two-count.smt2',
                 '--witness',str(path),'--expected-objective=-840'],ok=False)
    results=[]
    for name,objective in [('two-count','-840'),('box-square','0')]:
        r=command(['bash','run.sh',f'examples/{name}.smt2','--seed=1','--timeout=45'])
        events=[]
        for line in r.stdout.splitlines():
            try:events.append(json.loads(line))
            except json.JSONDecodeError:pass
        finals=[event for event in events if isinstance(event,dict) and event.get('event')=='final']
        assert finals,name
        final=finals[-1]
        assert final['objective_value']==objective and final['is_optimal'] is True,final
        assert final['model_validated'] is True,final
        if final.get('optimality_source_assignment'):
            with tempfile.TemporaryDirectory(prefix='mica-source-model-') as temporary:
                path=Path(temporary)/'witness.json'
                path.write_text(json.dumps(dict(schema='omt-complete-source-witness-v1',recorded_original_U=objective,
                                                assignment=final['optimality_source_assignment'])))
                command([sys.executable,'-B','tools/verify_source_witness.py','--source',f'examples/{name}.smt2',
                         '--witness',str(path),f'--expected-objective={objective}'])
        results.append(dict(example=name,objective=objective,optimal=True))
    print(json.dumps(dict(valid=True,independent_evidence_checks=True,invalid_witness_rejected=True,
                          solver=os.environ.get('MICA_BINARY','bundled'),examples=results)))

if __name__=='__main__':main()
