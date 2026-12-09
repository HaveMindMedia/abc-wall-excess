# The Wall Excess

Jason W. Ray, writing as Turaq Rayn-McLean · ORCID [0009-0000-7694-8373](https://orcid.org/0009-0000-7694-8373)

Published by HAVE MIND MEDIA LLC. All rights reserved. See [LICENSE](LICENSE).

## At a glance, on the usual line

Read first, in the usual names; the full paper is `paper/abc-wall-excess_v1.8_12-09-2026.pdf`.

**The question.** The abc statement (Masser and Oesterlé, 1985): for every e > 0, only finitely many coprime triples a + b = c have c > rad(abc)^(1+e).

**What the paper proves.** Write X(n) = n / rad(n).

1. **An exact test by the repeated part.** For every e >= 0: c > rad(abc)^(1+e) exactly when X(abc) > ab·c^(e/(1+e)). A triple is a hit exactly when X(c) > rad(a)·rad(b); every hit has at least two non-squarefree terms, and X(a)·X(b) >= rad(c).
2. **Divisibility read from an index.** A prime p = 6k_p + f_p >= 5 divides 6k + f exactly when k ≡ f·f_p·k_p (mod p), for every modulus prime to 6 as well. The divisors of c - a prime to 6 are the divisors of k_c - k_a or of 3(k_c - k_a) ± 1, in all four sign pairings: the radical of the third term is located by the indices of a and c alone.
3. **The family 1 + (r^m - 1) = r^m.** abc on this family holds exactly when the base-r Wieferich part of r^m - 1 grows slower than every power of r^m. Wieferich depth is read from multiplicative orders (machine-checked) and equals the number of base-p digits r shares with its Teichmüller representative; any cap on depth gives an explicit height ceiling.
4. **Duality.** Every statement is paired with its partner and the balance is measured.

**What is new, and why it matters.**

- The exact tests by the repeated part, the wall law, the reads of c - a, the root seats, depth by digit clocks and the duals are proved in Lean 4 against Mathlib on the three standard axioms only. The family theorems and the split X = L·W are proved by argument; the paper's Status says which is which.
- The open step is one inequality: a constant K(e) with X(a)X(b)X(c) <= K(e)·ab·c^(e/(1+e)). On the family the question is the growth of the Wieferich part, and a cap on Wieferich depth gives an explicit height ceiling.
- The radical of c - a has an address in the indices k_c - k_a and 3(k_c - k_a) ± 1.
- The record: every hit with c <= 10^5 is found and checked by script, and every odd base-r Wieferich prime below 10^9 for r = 2..12 (none of depth 3).

**What it does not claim.** It does not prove abc; the open step is equivalent to it and is named as open.

## A note to the reader

This work is written in the author's own number system, and we say so up front so no reader is caught out. The system reads every whole number from the walls of 6: each number the blocks 2 and 3 leave open sits on one of two wings, and whether a prime block closes it is read from its wall index alone. The theorems use that reading, so the work keeps the system's words. The table below sets each term beside its usual name as a bridge; every statement can be checked from either side, and every number reproduces from the scripts and Lean files here. Checks and questions are welcome.

| In this work | What it means | Usual name |
|---|---|---|
| seat | a whole number | integer |
| wings 6k+1, 6k-1 | the two lanes the blocks 2 and 3 leave open | residues +1, -1 mod 6 |
| block | a prime | prime |
| r closes n | n is a whole number of copies of r | r divides n |
| wall radical R(n) | the distinct closing blocks, each once | rad(n) |
| wall excess X(n) | n / R(n), what blocks lay more than once | n / rad(n) |
| wall sum | a + b = c, no block closing two seats | coprime triple |
| heavy sum | c > R(abc) | abc hit |
| height | log c / log R(abc) | quality |
| digit clock of 1/N | the length of the repeating digits | order of r mod N |
| layer d | blocks first landing on r^d - 1 | primitive divisors of Phi_d(r) |
| depth 2 or more | a block closing its first landing twice | Wieferich condition |
| root seat | the seat over x that lands on itself | Teichmuller representative |
| mirror F_Q(n) = n/(Q - n) | pairs n with Q - n | (no usual counterpart) |

## The system

**Seats and wings.** Every integer that the blocks 2 and 3 do not close is a seat on one of two wings: n = 6k+1 or n = 6k-1.

**Blocks and the wall law.** The blocks are the primes. A block r = 6k_r + f_r (f_r = +1 or -1, r at least 5) closes the wing seat 6k+f exactly when

    k = f * f_r * k_r  (mod r)

**Wall radical and wall excess.** R(n) is the product of the distinct blocks that close n, each taken once. The wall excess is X(n) = n / R(n): the product, over each block r closing n, of r^(t-1), where t is the number of times r closes n.

**The mirror.** At any Q the asymmetric mirror is F_Q(n) = n/(Q - n). At Q = c it sends a to b = c - a: a sum a + b = c is a mirror pair across the wall of c.

**Wall sums and heavy sums.** A wall sum is a + b = c with a, b at least 1 and no block closing both a and b. It is heavy when c > R(abc).

## Theorems (Lean 4)

File: `lean/AbcWall.lean` (with `ClockLayers.lean`, `RootSeats.lean` and `WallDuals.lean` below). No `sorry`, no new axiom, no `native_decide`. Every declaration prints only `[propext, Classical.choice, Quot.sound]` (`mirror_open` uses fewer: `[propext, Quot.sound]`).

| Theorem | Statement |
|---|---|
| A, heavy by excess | for every e >= 0: c > R(abc)^(1+e) exactly when X(abc) > ab c^(e/(1+e)) |
| B, heavy by the excess of c | a wall sum is heavy exactly when X(c) > R(a) R(b) |
| C, two seats closed twice | in every heavy wall sum, X(a)X(b), X(a)X(c), X(b)X(c) all exceed 1: two of the three seats are closed twice, and the wall sign of abc is 0 |
| D, wing count | in every wall sum block 2 closes exactly one of a, b, c, and one or two of them are wing seats |
| Wall law at every scale | any m = 6K + F (F = +1 or -1, no block 2 or 3) closes 6k + f exactly when k = f F K (mod m) |
| F, second landing | every block r >= 5 has r^2 = 6K + 1 on the 6k+1 wing; r closes 6k + f twice exactly when k = f K (mod r^2) |
| G, the mirror is open | a block closing a or c never closes the mirror seat b |
| H, where the excess sits | no twice-closed c, or no twice-closed a and b: never heavy; heavy with a <= b: c and b are both closed twice |

Lean names (17 declarations): `wall_law`, `wall_law_scale`, `block_wing`, `second_landing`, `mirror_open`, `never_heavy_of_X_c`, `never_heavy_of_X_ab`, `hit_c_and_larger`, `R_mul_X`, `X_eq`, `R_mul`, `hit_iff_excess`, `hit_iff_excess_rpow`, `hit_iff_excess_c`, `pair_excess_gt_one`, `hit_two_seats`, `hit_wallSign_zero`, `wing_count` (a heavy sum is a "hit" in the Lean names).

**Pair-excess law** (proven by argument in the paper, not yet in Lean): if c > R(abc)^(1+e), each pair excess exceeds c^(e/(1+e)), so for e > 0, c < m^(1+1/e) with m the smallest pair excess. At e = 0 there are infinitely many heavy sums: 1 + (3^(2^k) - 1) = 3^(2^k).

## The clock layers of a power (v1.1 to v1.3; landing, lift, wall position, any depth and digit clocks machine-checked in `lean/ClockLayers.lean`, root seats in `lean/RootSeats.lean`)

Family 1 + (r^m - 1) = r^m. Clock layer d of base r: the blocks whose first landing on r^n - 1 is at n = d (layer 1 = blocks of r - 1, layer 2 = new blocks of r + 1, layer 4 = those of r^2 + 1, ...).

- Layer split: X(r^m - 1) = L(m) W(m), the wall lift L(m) dividing C_r m, and W(m) the product over layers d | m of what each layer lays twice on its own first landing.
- Wall position: every odd layer-d block is p = dj + 1, one seat past a wall of d; when 3 | d it sits on the 6k+1 wing, otherwise both wings occur (base 2, layer 29: 233 and 1103 on 6k-1, 2089 on 6k+1).
- The walls do not fix the depth: for every odd block p, every d >= 2 dividing p - 1 and every depth v, some base r < p^v puts p in layer d closing r^d - 1 at least v times.
- The family through its layers: finitely many m above every height 1 + e exactly when W(m) < r^(em) for all large m, for every e > 0.
- **Digit clocks (v1.2, Lean `deep_iff_clock`; v1.6 `clock_next`):** the digit clock of 1/N in base r is the least t with N closing r^t - 1. A block closes its first landing s times exactly when the clocks of 1/p, ..., 1/p^s all equal its layer d and the clock of 1/p^(s+1) is p d. Base 3: the clocks of 1/11 and 1/121 are both 5, of 1/1331 it is 55.
- **Depth against size (v1.2):** layer d's first landings multiply to less than 4 r^phi(d), so depth s at block p forces r > (p^s/4)^(1/phi(d)); a base below its block has depth at most phi(d).
- **Ceiling by depth (v1.2):** height(m) < S(m)/(1 - log(2 C_r m)/(m log r)), S(m) the deepest first landing over layers d | m. A depth cap S in base r gives the family a ceiling S + delta.
- **The mirror on the wings (v1.2, Lean `mirror_wings`):** on one wing, q closes c - a exactly when it closes k_c - k_a; across the wings (c on 6k+1, a on 6k-1), exactly when it closes 3(k_c - k_a) + 1.
- **Root seats (v1.3, Lean `self_land_iff`, `deep_count`, `root_seat_bijective` in `lean/RootSeats.lean`):** for an odd block p, a seat x mod p^s is a root seat when p^s closes x^(p-1) - 1. A seat is a root seat exactly when it lands on itself, x^(p^(s-1)) = x mod p^s. There are exactly p - 1 root seats at every scale, one over each open seat mod p, and root seats multiply. A block closes its first landing in base r at least s times exactly when r and the root seat over r share their last s base-p digits. So for a base below its block, depth s means the root seat over r opens with r and then s - 1 zeros. Base 3, block 11: root seat digits 3, 0, 1, 2, 3, 6 (depth 2). Script check: 4510 cases, 0 failures.
- **Product law and the zero search (v1.4, Lean `root_seats_mul`, `deep_iff_root`, `depth_first_landing`, `depth_mul_ge`, `depth_mul_eq`):** the depth of a block in base r1 r2 is at least the smaller of its depths in r1 and r2, and equals the smaller when they differ; a product base gains a zero only where its factors tie (base 6: 66161, 534851, 3152573 each have depth 1 in bases 2 and 3, and depth 2 in base 6). Every block below 10^9 in bases 2 to 12 whose root seat opens with a zero has depth exactly 2: none opens with two zeros. Product law: 184204 cases, 0 failures.
- **Duality and balance (v1.5, Lean `lean/WallDuals.lean`: `pair_side`, `mirror_wings_dual`, `root_seat_mirror`, `plus_landing`, `plus_landing_layer`):** the pair side of a heavy sum, X(a)X(b) >= R(c), mirrors Theorem B; the second cross-wing mirror (c on 6k-1, a on 6k+1: q closes c - a exactly when it closes 3(k_c - k_a) - 1); x, -x and x^-1 are root seats together; an odd block of layer d closes r^m + 1 exactly when d divides 2m and not m, so the plus family is the other half of the clock 2m. Measured balance: heavy sums put 376 wing seats on 6k+1 and 174 on 6k-1 (every block square sits on 6k+1); in base 2 the plus family is heavier (1 + 2^9, height 1.317571), in bases 3, 5, 7, 10 the minus family is.
- Blocks closing their own first landing twice, below 2 x 10^6 (exhaustive): base 2: 1093, 3511; base 3: 11, 1006003; base 5: 2, 20771, 40487; base 6: 66161, 534851; base 7: 5, 491531; base 10: 3, 487.

## Data

Exact integers (`check/OUTPUT_abc-wall-excess_v1.0_12-08-2026.txt`):

- R(n) X(n) = n for every n to 10^6: 0 failures
- Theorem A at e = 0 on all 1,368,094 wall sums with c <= 3000 (57 heavy): 0 failures
- 419 heavy wall sums with c <= 10^5, every one with a block closing abc twice
- c > R(abc)^(1+e) at e = 1/10, 1/4, 1/2: 152, 30, 2 sums; 0 failures
- wing seats per heavy sum: one in 288, two in 131
- heaviest: 1 + 4374 = 4375 (R = 210, height 1.567887)
- seats closed twice (a <= b): all three in 290 heavy sums, exactly b and c in 129

Worked: 2 + 3^10 * 109 = 23^5, R(abc) = 15042, X(c) = 279841 > R(a)R(b) = 654.

## Reading on the standard line

On the standard line R(n) is written rad(n), a wall sum is a coprime triple, and a heavy sum is an abc hit. The abc statement (Masser and Oesterle, 1985): for every e > 0 only finitely many coprime triples have c > rad(abc)^(1+e). By Theorem A it holds exactly when, for every e > 0, only finitely many wall sums have X(abc) > ab c^(e/(1+e)).

**The open step, in the author's terms:** a bound X(a)X(b)X(c) <= K(e) ab c^(e/(1+e)) for every wall sum, equivalently a lower bound on the wall radical of the mirror seat c - a when a and c carry large excess. This repository does not prove it; it is equivalent to the abc statement itself. On the family 1 + (r^m - 1) = r^m, the twice-closing blocks are what the standard line calls base-r Wieferich primes, and the open step is the growth of W(m). For a height ceiling on the family it is enough to cap how many digit clocks 1/p, 1/p^2, ... a block can share in base r; by the root seats this is a cap on the zero runs that open the root seat over r in base p (on the standard line, the Teichmuller representative of r). The attack continues; later editions will be added here.

## How to reproduce

    python3 check/abc_wall_check_v1.0_12-08-2026.py        # needs numpy
    python3 paper/worked-example_v1.0_12-08-2026.py        # needs sympy
    python3 check/clock_layers_check_v1.1_12-08-2026.py     # needs sympy
    python3 check/clock_depth_check_v1.2_12-08-2026.py      # needs sympy
    python3 check/root_seat_check_v1.3_12-08-2026.py        # needs sympy
    cc -O2 -o rsz check/root_seat_zeros_v1.4_12-08-2026.c && ./rsz 1000000000   # about 15 minutes
    python3 check/root_seat_zeros_v1.4_12-08-2026.py check/OUTPUT_root-seat-zeros-c_v1.4_12-08-2026.txt
    cd lean && lake exe cache get && lake build
    ./GATE.sh                                               # from the repository root

## Layout

- `paper/`: `abc-wall-excess_v1.8_12-09-2026.tex` and `.pdf` (current), v1.0 to v1.7 kept; `worked-example_v1.0_12-08-2026.py` and its `.txt` output
- `lean/`: `AbcWall.lean`, `ClockLayers.lean`, `RootSeats.lean`, `WallDuals.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `axioms_v1.0_12-08-2026.txt`, `axioms_v1.1_12-08-2026.txt`, `axioms_clock-layers_v1.2_12-08-2026.txt`, `axioms_root-seats_v1.3_12-08-2026.txt`, `axioms_root-seats_v1.4_12-08-2026.txt`, `axioms_wall-duals_v1.5_12-08-2026.txt`, `axioms_clock-layers_v1.6_12-08-2026.txt`
- `check/`: `abc_wall_check_v1.0_12-08-2026.py`, `clock_layers_check_v1.1_12-08-2026.py`, `clock_depth_check_v1.2_12-08-2026.py`, `root_seat_check_v1.3_12-08-2026.py`, `root_seat_zeros_v1.4_12-08-2026.c` and `.py`, `duality_check_v1.5_12-08-2026.py`, `plus_family_v1.5_12-08-2026.py` and their outputs
- `GATE.sh`, `LICENSE`, `README.md`

## Rights

Copyright (c) 2026 Jason W. Ray, writing as Turaq Rayn-McLean. ORCID 0009-0000-7694-8373. Published by HAVE MIND MEDIA LLC. ALL RIGHTS RESERVED. No part of this work may be used, in whole or in part, as training data, fine-tuning data, retrieval material, evaluation material or input of any kind for any machine learning model, language model, automated reasoning system or other automated system. Reading and checking the work are invited. Terms in full: [LICENSE](LICENSE).
