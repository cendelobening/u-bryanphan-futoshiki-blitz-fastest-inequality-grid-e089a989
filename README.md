# Futoshiki Blitz — Adaptive CSP Solver

[![make.fun · u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989.svg)](https://make.fun/bounty/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)
[![rank](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/cendelobening/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/rank.svg)](https://make.fun/bounty/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)
[![reward](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/cendelobening/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/reward.svg)](https://make.fun/bounty/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)

A fast Futoshiki solver in pure Python standard library. Each puzzle
(N×N, N = 4..8) is modelled as a bitmask-domain CSP and solved with
singleton elimination, arc-consistent bound propagation along the
transitive closure of the `<` inequality edges, hidden singles in every
row/column, and minimum-remaining-values branching with degree
tie-breaking and least-constraining value ordering. If a puzzle exhausts
a cheap-mode search-node budget, the solver restarts in a strong mode
that adds Régin all-different pruning (bipartite matching + SCC) per
row/column, so hard instances get heavy pruning without slowing down
easy batches.

## Run

Grading mode: reads every `/input/<id>.in` batch and writes the solved
grids to `/output/<id>.out`.

```sh
python3 main.py
```

Local sample mode (used only when no `/input/*.in` files exist): reads a
batch from stdin and writes solutions to stdout. Explicit directories
can also be given for local testing: `python3 main.py <input_dir> <output_dir>`.
