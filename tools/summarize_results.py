#!/usr/bin/env python3
"""Recompute the archived internal metrics from portable per-case records."""
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction
import csv,gzip,json,math

ROOT=Path(__file__).resolve().parents[1]

def score(row):
    if row['state']=='A1':return (2,Fraction(0))
    if row['state']=='C':return (0,Fraction(0))
    value=Fraction(row['objective'])
    return (1,-value if row['direction']=='min' else value)

def main():
    records={};counts=defaultdict(Counter);times=defaultdict(Fraction)
    inputs=json.loads((ROOT/'evaluation/inputs.json').read_text())
    known={row['name']:row for row in inputs}
    with gzip.open(ROOT/'evaluation/per-case.csv.gz','rt',newline='',encoding='utf-8') as stream:
        for row in csv.DictReader(stream):
            key=(row['configuration'],int(row['seed']),row['input'])
            assert key not in records,key
            assert row['direction']==known[row['input']]['direction']
            records[key]=row
            counts[key[:2]][row['state']]+=1
            times[key[:2]]+=Fraction(row['time_to_certification_seconds']) if row['state'] in ('A1','A2') else 2400
    assert len(records)==157750
    expected=json.loads((ROOT/'evaluation/summary.json').read_text())
    result={}
    for config,metric in expected['metrics'].items():
        per_seed=[counts[(config,seed)] for seed in range(1,6)]
        assert all(sum(c.values())==6310 for c in per_seed)
        states={state:sum(c[state] for c in per_seed)/5 for state in ['A1','A2','B','C']}
        certified=states['A1']+states['A2'];feasible=certified+states['B']
        par2=float(sum(times[(config,seed)] for seed in range(1,6))/31550)
        assert all(math.isclose(states[s],metric['mean_states'][s],abs_tol=1e-8) for s in states)
        assert math.isclose(certified,metric['mean_certified'],abs_tol=1e-8)
        assert math.isclose(feasible,metric['mean_feasible'],abs_tol=1e-8)
        assert math.isclose(par2,metric['mean_par2'],abs_tol=1e-7),(config,par2,metric['mean_par2'])
        result[config]=dict(certified=round(certified,1),feasible=round(feasible,1),par2_seconds=par2)
    wdl=Counter()
    for seed in range(1,6):
        for name in known:
            a=score(records[('mica',seed,name)]);b=score(records[('reference',seed,name)])
            wdl['win' if a>b else 'loss' if a<b else 'tie']+=1
    assert dict(wdl)==expected['acceptance']['objective_wdl']
    print(json.dumps(dict(valid=True,inputs=len(known),executions=len(records),metrics=result,
                          mica_vs_reference=dict(wdl),joint_gate_passed=expected['acceptance']['passed']),indent=2))

if __name__=='__main__':main()
