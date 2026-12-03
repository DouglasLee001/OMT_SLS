# Remove the objective-neighborhood enhancement group

**Goal:** Physically remove the remaining grouped objective-neighborhood enhancement and provide a normal full-suite command for node2/node3, 180 cases per node, 1200 seconds per case.

**Boundary:** Match the former `--no-sls-objective-neighborhoods` behavior: raw coordinate evaluation in feasible search; no projected effective-quadratic probes, feasible paired exchanges, strict objective-frontier probes, difference repair, or disjunctive repair. Preserve shared definition projection for initialization, infeasible repair, restart kicks and accepted-direction acceleration. Keep basic coordinate candidate generation/ranking, zero-product infeasible repair, strict-bound NIA repair, large-target probing, optional slack repair and every existing proof backend.

Delete the now-unused difference/disjunctive headers and their dedicated tests/Makefile targets; remove only obsolete difference-baseline branches from the retained optional slack tests. Retire native/runtime controls, telemetry and the empty ablation runner/suite. Generic Slurm `--wait` and normal full-run scripts remain.

## Work

- [x] Confirm old binary/adapter violate the removed-control contract.
- [x] Remove active optimizer enhancement bodies and exclusively used helpers/tests/build entries.
- [x] Clean interfaces, telemetry and obsolete runner; preserve shared projection and optional slack tests.
- [x] Rebuild and inspect source/binary for removed enhancement symbols.
- [x] Run retained shared-State/slack checks, CLI/adapter/launcher and search/proof regressions; assess any intentionally obsolete trajectory expectations explicitly.
- [x] Review preserved mechanisms, record verification and provide the run command.

## Verification

- Build and dependency refresh exit 0; `/tmp/remove-objective-neighborhoods-build.log`, `/tmp/remove-objective-neighborhoods-dependencies.log`.
- Rebuilt `build/z3` SHA256: `5cdd6d0f9fa87baffba277a8b9b1b5ed8ebf88bfd43a138e1f7327632c96b0b9`.
- `nm -C` has no frontier, difference/disjunctive-repair, plateau or block-repair implementation symbols. Dedicated obsolete test executables were removed if present.
- Native retired-control/ordinary-entry CLI 6, embedded CLI 11, adapter 4 and launcher 42 tests pass.
- Shared definition-projection/decision-coordinate executables and optional slack candidate/State integration checks pass.
- Historical committed suite: 68 tests, 65 passed, 2 failed, 1 pre-existing optional-data skip; `/tmp/no-objective-neighborhoods-regressions.json`. The failures require the removed coupled feasible-move capability: `test_coupled_equality_requires_feasible_two_variable_improvement` and `test_rejected_pair_move_preserves_other_candidate_evaluations`.
- Controlled replay with the previous frozen binary `NIA_20261107_174842_008163/source/nia_ls`: both tests pass when enabled and reproduce the same failures when `--no-sls-objective-neighborhoods` is appended (timeout instead of target 50; objective 65 instead of 24). Wrapper execution was traced to avoid cached Python module globals. Evidence: `/tmp/no-objective-neighborhoods-retired-tests.json`.
- Frozen historical tests were not changed or weakened. This confirms removed capability, not a new cleanup-specific discrepancy for those cases; full-suite performance remains for the user to measure.
- Read-only review confirmed old-OFF coordinate semantics and preserved shared projection, repair, optional slack and proof configuration. `git diff --check` passes.

No formal experiment submission or git commit is requested. Historical snapshots and the original NIA_LS remain version records.
