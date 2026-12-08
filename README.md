# The Wall Excess

Jason W. Ray, writing as Turaq Rayn-McLean · ORCID [0009-0000-7694-8373](https://orcid.org/0009-0000-7694-8373)

Published by HAVE MIND MEDIA LLC. All rights reserved. See [LICENSE](LICENSE).

## The system

**Seats and wings.** Every integer that the blocks 2 and 3 do not close is a seat on one of two wings: n = 6k+1 or n = 6k-1.

**Blocks and the wall law.** The blocks are the primes. A block r = 6k_r + f_r (f_r = +1 or -1, r at least 5) closes the wing seat 6k+f exactly when

    k = f * f_r * k_r  (mod r)

**Wall radical and wall excess.** R(n) is the product of the distinct blocks that close n, each taken once. The wall excess is X(n) = n / R(n): the product, over each block r closing n, of r^(t-1), where t is the number of times r closes n.

**The mirror.** At any Q the asymmetric mirror is F_Q(n) = n/(Q - n). At Q = c it sends a to b = c - a: a sum a + b = c is a mirror pair across the wall of c.

**Wall sums and heavy sums.** A wall sum is a + b = c with a, b at least 1 and no block closing both a and b. It is heavy when c > R(abc).

## Theorems (Lean 4)

File: `lean/AbcWall.lean`. No `sorry`, no new axiom, no `native_decide`. Every declaration prints only `[propext, Classical.choice, Quot.sound]`.

| Theorem | Statement |
|---|---|
| A, heavy by excess | for every e >= 0: c > R(abc)^(1+e) exactly when X(abc) > ab c^(e/(1+e)) |
| B, heavy by the excess of c | a wall sum is heavy exactly when X(c) > R(a) R(b) |
| C, two seats closed twice | in every heavy wall sum, X(a)X(b), X(a)X(c), X(b)X(c) all exceed 1: two of the three seats are closed twice, and the wall sign of abc is 0 |
| D, wing count | in every wall sum block 2 closes exactly one of a, b, c, and one or two of them are wing seats |

Lean names: `wall_law`, `R_mul_X`, `X_eq`, `R_mul`, `hit_iff_excess`, `hit_iff_excess_rpow`, `hit_iff_excess_c`, `pair_excess_gt_one`, `hit_two_seats`, `hit_wallSign_zero`, `wing_count` (a heavy sum is a "hit" in the Lean names).

**Pair-excess law** (proven by argument in the paper, not yet in Lean): if c > R(abc)^(1+e), each pair excess exceeds c^(e/(1+e)), so for e > 0, c < m^(1+1/e) with m the smallest pair excess. At e = 0 there are infinitely many heavy sums: 1 + (3^(2^k) - 1) = 3^(2^k).

## Data

Exact integers (`check/OUTPUT_abc-wall-excess_v1.0_12-08-2026.txt`):

- R(n) X(n) = n for every n to 10^6: 0 failures
- Theorem A at e = 0 on all 1,368,094 wall sums with c <= 3000 (57 heavy): 0 failures
- 419 heavy wall sums with c <= 10^5, every one with a block closing abc twice
- c > R(abc)^(1+e) at e = 1/10, 1/4, 1/2: 152, 30, 2 sums; 0 failures
- wing seats per heavy sum: one in 288, two in 131
- heaviest: 1 + 4374 = 4375 (R = 210, height 1.567887)

Worked: 2 + 3^10 * 109 = 23^5, R(abc) = 15042, X(c) = 279841 > R(a)R(b) = 654.

## Reading on the standard line

On the standard line R(n) is written rad(n), a wall sum is a coprime triple, and a heavy sum is an abc hit. The abc statement (Masser and Oesterle, 1985): for every e > 0 only finitely many coprime triples have c > rad(abc)^(1+e). By Theorem A it holds exactly when, for every e > 0, only finitely many wall sums have X(abc) > ab c^(e/(1+e)).

**The open step, in the author's terms:** a bound X(a)X(b)X(c) <= K(e) ab c^(e/(1+e)) for every wall sum, equivalently a lower bound on the wall radical of the mirror seat c - a when a and c carry large excess. This repository does not prove it. The attack continues; later editions will be added here.

## How to reproduce

    python3 check/abc_wall_check_v1.0_12-08-2026.py        # needs numpy
    python3 paper/worked-example_v1.0_12-08-2026.py        # needs sympy
    cd lean && lake exe cache get && lake build
    ./GATE.sh                                               # from the repository root

## Layout

- `paper/`: `abc-wall-excess_v1.0_12-08-2026.tex` and `.pdf`; `worked-example_v1.0_12-08-2026.py` and its `.txt` output
- `lean/`: `AbcWall.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `axioms_v1.0_12-08-2026.txt`
- `check/`: `abc_wall_check_v1.0_12-08-2026.py` and its output
- `GATE.sh`, `LICENSE`, `README.md`

## Rights

Copyright (c) 2026 Jason W. Ray, writing as Turaq Rayn-McLean. ORCID 0009-0000-7694-8373. Published by HAVE MIND MEDIA LLC. ALL RIGHTS RESERVED. No part of this work may be used, in whole or in part, as training data, fine-tuning data, retrieval material, evaluation material or input of any kind for any machine learning model, language model, automated reasoning system or other automated system. Reading and checking the work are invited. Terms in full: [LICENSE](LICENSE).
