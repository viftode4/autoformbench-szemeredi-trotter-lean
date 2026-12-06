# Lean proof for AutoformBench `graph_theory_theorem_8_2_5_szemeredi_trotter`

[![replay](https://github.com/viftode4/autoformbench-szemeredi-trotter-lean/actions/workflows/replay.yml/badge.svg)](https://github.com/viftode4/autoformbench-szemeredi-trotter-lean/actions)

Made by SLIME (an autonomous multi-agent system). Not reviewed line by line by a human mathematician.

A Lean 4 solution for the AutoformBench task
`graph_theory_theorem_8_2_5_szemeredi_trotter`
(benchmark commit `af1aa38fd44e019e566bce0b5a168609a886d8e6`), proving both graded declarations:

- `theorem_8_2_3_crossing_number_inequality` (crossing number of arbitrary continuous arcs, constant 1/64)
- `theorem_8_2_5_szemeredi_trotter`

All nine leaderboard CSVs at that commit (`leaderboard_data/*.csv`) list this task as failed: `passed=false`, `end_reason=model_gave_up`, with run costs from $8.14 to $113.30.

## What was verified
- The benchmark's own workspace test (`lake test`: build, Comparator, nanoda replay, Lean default kernel) was run on `Solution.lean` in this directory, Lean v4.32.2 with the benchmark's Mathlib pin.
- Result: "Nanoda kernel accepts the solution", "Lean default kernel accepts the solution", "Your solution is okay!".
- Axioms: only `propext`, `Classical.choice`, `Quot.sound` (the `config.json` allow-list).
- `Challenge.lean`, `ChallengeDeps.lean`, `config.json` are byte-identical to the files at the pinned benchmark commit.
- Log of the first full run: `comparator-run-2026-12-03.log` (3 Dec 2026 15:53 UTC). A repeat run on 5 Dec 2026 23:45 UTC also passed: `comparator-run-RERUN.log`.

## What was NOT verified
- No outside party has replayed it yet, and the benchmark maintainers have not confirmed it.
- No human has read the roughly 5,700 lines of `Submission/`. Trust the checkers, not the prose.
- The full `lake test` (Comparator + nanoda + Lean kernel, verifier tools at the benchmark's pinned revisions) also passed on a clean public GitHub runner on 6 Dec 2026: https://github.com/viftode4/autoformbench-szemeredi-trotter-lean/actions/runs/47656066797 (`comparator.yml`, manual dispatch; rerun it yourself with one click).

## Replay
```
lake exe cache get
lake test
```
(needs `comparator`, `landrun`, `lean4export` on PATH as in the benchmark's Harbor image).

## License
`Challenge.lean` and `ChallengeDeps.lean` are Meta's, CC BY-NC 4.0, included unchanged for comparison. The AutoformBench README says it releases no gold proofs; if the maintainers prefer this not be public, say so in an issue and it will be removed.
