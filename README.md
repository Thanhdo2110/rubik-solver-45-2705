# Rubik's Cube solver — make.fun bounty entry

One self-contained TypeScript program (`main.ts`) that solves every 3x3x3 instance it is given in a
single run, using a two-phase (Kociemba-style) search built from scratch: cubie model, move tables and
four pruning tables computed at start-up, then iterative-deepening searches that keep the shortest
answer they find. Every search is cut by a **count of expanded nodes**, never by the clock, so the same
input always produces the same output.

Run it on a directory of instances:

```
MAKEFUN_INPUT_DIR=<instances> MAKEFUN_OUTPUT_DIR=<out> node main.ts
```

Each instance is a directory holding `cube.txt` (54 facelets, Kociemba order); the answer is written to
`<out>/<instance>/solution.txt` as a half-turn-metric move string.

MIT licensed.
