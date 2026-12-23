# KenKen Cage Solver

Fast exact KenKen (Calcudoku) solver in pure Python 3.13, standard library only.

Reads the single `<id>.in` file in `/input` (or `$MAKEFUN_INPUT_DIR`) and
writes `<id>.out` to `/output` (or `$MAKEFUN_OUTPUT_DIR`). Input is a batch
of puzzles; output is one line of row-major digits per puzzle.

Approach: enumerate each cage's value tuples (respecting row/column
conflicts inside the cage, and restricted by givens), keep candidate
bitmasks per cell, propagate cage tuple filtering plus row/column
singleton and hidden-single rules through a work queue, and branch on the
cell with the fewest candidates.

[![make.fun · u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530](https://make.fun/badge/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530.svg)](https://make.fun/bounty/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530)
[![rank](https://make.fun/badge/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530/Chesterlm10/kenken-cage-solver/rank.svg)](https://make.fun/bounty/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530)
[![reward](https://make.fun/badge/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530/Chesterlm10/kenken-cage-solver/reward.svg)](https://make.fun/bounty/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530)

Built for the [KenKen Cage Blitz bounty on make.fun](https://make.fun/bounty/u-bryanphan-kenken-cage-blitz-fastest-arithmetic-grid-b0c50530). Run: `python3 -P -s main.py` (reads `/input/<id>.in`, writes `/output/<id>.out`).
