"""Search subdirections of a displacement between two integer models.

Each nonzero integer coordinate can keep its entire displacement or become
stationary. Starting at full support, branch only at a falsified clause. If
all coordinates in that clause keep their displacements then it remains false
for every extension of the current deletions. Thus every witness below the
current mask must delete at least one active coordinate of this clause.

Exhaustion rules out this finite family through this endpoint, with its
Boolean assignment fixed. It gives no conclusion about boundedness.
"""
from dataclasses import dataclass
from math import isfinite
from time import monotonic

from ray_domain_search import along, tail_valid


@dataclass(frozen=True)
class Result:
    status: str
    direction: tuple
    masks: int
    evaluations: int


def search(q, previous, base, *, limit=256, evaluations=40000, seconds=2.0):
    if limit < 0 or evaluations < 0 or not isfinite(seconds) or seconds < 0:
        raise ValueError('invalid search budget')
    end = monotonic() + seconds
    n = len(q['variables'])
    if len(previous) != n or len(base) != n:
        raise ValueError('wrong displacement dimension')
    diff = tuple(base[j] - previous[j] if q['variables'][j][0] == 'I' else 0 for j in range(n))

    def support(p):
        return frozenset(v for a, factors in p[1] if a for v, power in factors if power and diff[v])

    obj = support(q['objective'])
    uses = {j: support(p) if op != 'B' else frozenset() for j, (op, p) in q['literals'].items()}
    live = frozenset(i for i, v in enumerate(diff) if v)
    seen = set()
    pending = [live]
    cache = {}
    used = 0

    def result(status, d=()):
        return Result(status, d, len(seen), used)

    def evaluate(j, mask, d):
        nonlocal used
        if monotonic() >= end:
            raise TimeoutError
        signature = (j, mask & (obj if j == 0 else uses[j]))
        if signature not in cache:
            if used >= evaluations:
                raise TimeoutError
            used += 1
            if j == 0:
                p = along(q['objective'], base, d)
                cache[signature] = len(p) > 1 and (p[-1] > 0) == (q['direction'] == 'max')
            else:
                op, atom = q['literals'][j]
                cache[signature] = base[atom] == 1 if op == 'B' else tail_valid(along(atom, base, d), op)
        return cache[signature]

    try:
        while pending:
            if monotonic() >= end:
                return result('limit')
            mask = pending.pop()
            if mask in seen:
                continue
            if len(seen) >= limit:
                return result('limit')
            seen.add(mask)
            if not obj & mask:
                continue
            d = tuple(v if j in mask else 0 for j, v in enumerate(diff))
            if not evaluate(0, mask, d):
                conflict = obj & mask
            else:
                conflict = None
                for clause in q['clauses']:
                    if any(evaluate(abs(l), mask, d) == (l > 0) for l in clause):
                        continue
                    variables = mask.intersection(set().union(*(uses[abs(l)] for l in clause)))
                    if conflict is None or len(variables) < len(conflict):
                        conflict = variables
                    if not conflict:
                        break
                if conflict is None:
                    return result('witness', d) if monotonic() < end else result('limit')
            # Explore deletions outside the objective first, then break ties by index.
            for j in sorted(conflict, key=lambda k: (k in obj, k), reverse=True):
                child = mask - {j}
                if child not in seen:
                    pending.append(child)
    except (TimeoutError, OverflowError):
        return result('limit')
    return result('exhausted') if monotonic() < end else result('limit')

