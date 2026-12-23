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
