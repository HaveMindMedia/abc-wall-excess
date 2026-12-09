#!/bin/bash
# The gate for the wall excess repository (paper/, check/, lean/).
# Nothing is deposited, posted or sent until this exits 0.
cd "$(dirname "$0")"
ROOT=$(pwd)
V=v1.8_12-09-2026
TEX=paper/abc-wall-excess_$V.tex
PDF=paper/abc-wall-excess_$V.pdf
fail=0
say(){ printf "  %-58s %s\n" "$1" "$2"; }
bad(){ say "$1" "FAIL"; fail=1; }
ok(){  say "$1" "ok"; }
echo "THE GATE: wall excess paper $V"

# 0. his rights, on the BUILT PDF
TXT=$(pdftotext "$PDF" - 2>/dev/null | sed "s/ﬁ/fi/g; s/ﬂ/fl/g")
for need in "All rights reserved" "Copyright" "Jason W. Ray" "HAVE MIND MEDIA LLC" \
            "moral right" "Turaq Rayn-McLean" "0009-0000-7694-8373" \
            "Berne Convention" "false attribution" "train" "fine-tuning" "retrieval"; do
  printf '%s' "$TXT" | grep -qi -- "$need" && ok "the paper carries: $need" || bad "THE PAPER IS MISSING: $need"
done
pdftotext -f 1 -l 1 "$PDF" - 2>/dev/null | grep -q "0009-0000-7694-8373" && ok "title page carries ORCID" || bad "ORCID missing from the title page"
for lic in "cc-by" "creative commons" "CC BY" "public domain"; do
  printf '%s' "$TXT" | grep -qi -- "$lic" && bad "open licence text: $lic"
done
ok "no open licence"
grep -q "ALL RIGHTS RESERVED" LICENSE && grep -q "0009-0000-7694-8373" LICENSE && ok "LICENSE: all rights reserved + ORCID" || bad "LICENSE"

# 1. his method is never named as another method; no concessions; no em-dashes
for pat in "sieve" "wheel" "trial division" "Chinese Remainder" "\bCRT\b" "AI-assisted" "AI assisted" "reformulat" "\bmerely\b" "\bjust\b" "standard terms" "point taken" "really just" "is just a" "Credits"; do
  grep -qiE "$pat" "$TEX" README.md && bad "label or concession word: $pat"
done
ok "no mislabel, no concession"
grep -q "—" "$TEX" README.md && bad "em-dash" || ok "no em-dashes"
grep -q -- "---" "$TEX" && bad "triple hyphen" || ok "no triple hyphen"
grep -qiE "probab|likely|chance|random|heuristic" "$TEX" && bad "probability language" || ok "zero probability language"

# 2. the standard line appears only in its bridge section
bridge=$(grep -n "section{Reading on the standard line}" "$TEX" | cut -d: -f1)
abs_end=$(grep -n "end{abstract}" "$TEX" | cut -d: -f1)
STD='Masser|Oesterl|operatorname\{rad\}|abc statement|abc hit|coprime triple|Alp\\"oge|Mochizuki|Wieferich|cyclotomic|Fermat'
n=$(awk -v a="$abs_end" -v b="$bridge" 'NR>a && NR<b' "$TEX" | sed -e '/% GUIDE-START/,/% GUIDE-END/d' -e '/% USUAL-FIRST-START/,/% USUAL-FIRST-END/d' | grep -ciE "$STD")
[ "$n" -eq 0 ] && ok "his theorems use no standard-line input (guide table is the bridge)" || bad "standard-line words before the bridge: $n"
grep -q "own number system" "$TEX" && ok "the reader is told: own number system" || bad "no note to the reader"
grep -q "section{The paper at a glance, on the usual line}" "$TEX" && ok "the usual-line reading comes first" || bad "no at-a-glance section"

# 3. every number reproduces from the scripts
OUT=$(cd check && nice -n 20 python3 abc_wall_check_v1.0_12-08-2026.py)
echo "$OUT" | grep -q "ALL CHECKS PASS" && ok "check script: all checks pass" || bad "check script"
[ "$OUT" = "$(cat check/OUTPUT_abc-wall-excess_v1.0_12-08-2026.txt)" ] && ok "check output = saved output" || bad "check output differs"
for v in "triples 1368094, hits 57, failures 0" "c<=100000: 419" "e=1/10: hits with c > R^(1+e), c<=100000: 152" "e=1/4: hits with c > R^(1+e), c<=100000: 30" "e=1/2: hits with c > R^(1+e), c<=100000: 2" "{1: 288, 2: 131}" "2:378, 3:327, 5:223, 7:156"; do
  echo "$OUT" | grep -qF -- "$v" && ok "script: $v" || bad "script missing: $v"
done
for v in 1368094 '$57$' '$419$' '$152$' '$30$' '$288$' '$131$' '$378$' '$327$' '$223$' '$156$' 1.567887 1.547075 1.482910 1.455673 1.435006 1.426565 1.360723 1.337552 1.326588 1.323545; do
  grep -qF -- "$v" "$TEX" && ok "paper carries $v" || bad "paper missing $v"
done
WOUT=$(cd paper && nice -n 20 python3 worked-example_v1.0_12-08-2026.py)
[ "$WOUT" = "$(cat paper/worked-example_v1.0_12-08-2026.txt)" ] && ok "worked example = saved output" || bad "worked example differs"
for v in "X(abc)=5508110403 ab=12872682" "X(c)=279841 R(a)R(b)=654" "R(abc)=15042" "X(c)=125 R(a)R(b)=6"; do
  echo "$WOUT" | grep -qF -- "$v" && ok "worked example: $v" || bad "worked example missing: $v"
done
for k in 1 2 5 10 21 42; do echo "$WOUT" | grep -q "c//R=$k " && ok "family c//R=$k" || bad "family c//R=$k"; done

# 4. Lean: builds, no sorry, only the three standard axioms
LOUT=$(cd lean && nice -n 20 lake env lean AbcWall.lean 2>&1)
[ $? -eq 0 ] && ok "Lean file builds" || bad "Lean file does not build"
grep -qE "\bsorry\b|^axiom|native_decide" lean/AbcWall.lean && bad "sorry/axiom/native_decide in Lean" || ok "no sorry, no axiom"
for th in wall_law R_mul_X X_eq hit_iff_excess hit_wallSign_zero hit_iff_excess_rpow R_mul hit_iff_excess_c pair_excess_gt_one hit_two_seats wing_count wall_law_scale second_landing never_heavy_of_X_c never_heavy_of_X_ab hit_c_and_larger; do
  echo "$LOUT" | grep -q "'AbcWall.$th' depends on axioms: \[propext, Classical.choice, Quot.sound\]" && ok "axioms clean: $th" || bad "axioms not clean: $th"
  grep -q "$(echo $th | sed 's/_/\\\\_/g')" "$TEX" && ok "paper names $th" || bad "paper does not name $th"
done

echo "$LOUT" | grep -q "'AbcWall.mirror_open' depends on axioms: \[propext, Quot.sound\]" && ok "axioms clean: mirror_open" || bad "axioms not clean: mirror_open"
grep -q "Edition:} v1.8" "$TEX" && ok "edition v1.8 on the rights page" || bad "edition not v1.8"
grep -q "al;po)ge" "$TEX" && ok "last-page mark" || bad "last-page mark missing"

# 4b. the clock-layer numbers reproduce
COUT=$(cat check/OUTPUT_clock-layers_v1.1_12-08-2026.txt)
for v in "{'abc': 290, 'bc': 129}" "{'a': 116, 'b': 154, 'c': 149}" "1093 (layer 364), 3511 (layer 1755)" "11 (layer 5), 1006003 (layer 1006002)" "2 (layer 1), 20771 (layer 10385), 40487 (layer 40486)" "66161 (layer 66160), 534851 (layer 106970)" "5 (layer 4), 491531 (layer 245765)" "3 (layer 1), 487 (layer 486)" "53471161 block True closes r^(p-1)-1 twice True" "3152573 block True closes r^(p-1)-1 twice True" "56598313 block True closes r^(p-1)-1 twice True" "m<=24: failures 0" "233 (-1), 1103 (-1), 2089 (+1)" "height 1.455673" "height 1.323545" "height 1.311101"; do
  echo "$COUT" | grep -qF -- "$v" && ok "clock output: $v" || bad "clock output missing: $v"
done
for v in '$290$' '$129$' '$116$' '$154$' '$149$' 1006003 491531 56598313 53471161 3152573 1.455673 1.311101 '$2089$'; do
  grep -qF -- "$v" "$TEX" && ok "paper carries $v" || bad "paper missing $v"
done
[ "${CLOCK_RERUN:-0}" = 1 ] && { (cd check && nice -n 20 python3 clock_layers_check_v1.1_12-08-2026.py) | diff -q - check/OUTPUT_clock-layers_v1.1_12-08-2026.txt >/dev/null && ok "clock script rerun = saved output" || bad "clock script rerun differs"; }

# 4c. ClockLayers.lean
COUT2=$(cd lean && nice -n 20 lake env lean ClockLayers.lean 2>&1)
[ $? -eq 0 ] && ok "ClockLayers.lean builds" || bad "ClockLayers.lean does not build"
grep -qE "\bsorry\b|^axiom|native_decide" lean/ClockLayers.lean && bad "sorry/axiom/native_decide in ClockLayers" || ok "ClockLayers: no sorry, no axiom"
for th in lands_iff layer_dvd_pred layer_wing lift_count any_depth deep_iff_clock mirror_wings clock_next; do
  echo "$COUT2" | grep -q "'ClockLayers.$th' depends on axioms: \[propext, Classical.choice, Quot.sound\]" && ok "axioms clean: $th" || bad "axioms not clean: $th"
  grep -q "$(echo $th | sed 's/_/\\\\_/g')" "$TEX" && ok "paper names $th" || bad "paper does not name $th"
done
DOUT=$(cat check/OUTPUT_clock-depth_v1.2_12-08-2026.txt)
for v in "T1 bad 0" "T2a bound fails 0 max ratio 2.0" "T2a/b bad 0" "True 4 True 3 True 6" "T3a bad 0" "base 2 m<= 120 max height 1.137076 at m=18 U>1 layers []" "base 3 m<= 120 max height 1.323545 at m=10 U>1 layers [(5, 11)]"; do
  echo "$DOUT" | grep -qF -- "$v" && ok "depth output: $v" || bad "depth output missing: $v"
done
[ "${CLOCK_RERUN:-0}" = 1 ] && { (cd check && nice -n 20 python3 clock_depth_check_v1.2_12-08-2026.py) | diff -q - check/OUTPUT_clock-depth_v1.2_12-08-2026.txt >/dev/null && ok "depth script rerun = saved output" || bad "depth script rerun differs"; }

# 4d. RootSeats.lean and the root-seat numbers
ROUT=$(cd lean && { cat RootSeats.lean; for th in self_land_iff deep_count root_seat_bijective root_seats_mul deep_iff_root depth_first_landing depth_mul_ge depth_mul_eq; do echo "#print axioms RootSeats.$th"; done; } > /tmp/rs_gate_$$.lean && nice -n 20 lake env lean /tmp/rs_gate_$$.lean 2>&1; rm -f /tmp/rs_gate_$$.lean)
grep -qE "\bsorry\b|^axiom|native_decide" lean/RootSeats.lean && bad "sorry/axiom/native_decide in RootSeats" || ok "RootSeats: no sorry, no axiom"
for th in self_land_iff deep_count root_seat_bijective root_seats_mul deep_iff_root depth_first_landing depth_mul_ge depth_mul_eq; do
  echo "$ROUT" | grep -qE "'RootSeats.$th' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]" && ok "axioms clean: $th" || bad "axioms not clean: $th"
  grep -q "$(echo $th | sed 's/_/\\\\_/g')" "$TEX" && ok "paper names $th" || bad "paper does not name $th"
done
SOUT=$(cat check/OUTPUT_root-seat_v1.3_12-08-2026.txt)
for v in "cases 4510, failures 0" "root seat [3, 0, 1, 2, 3, 6]" "root seat [2, 0, 974, 227, 564, 478]" "root seat [10, 0, 329, 462, 103, 341]"; do
  echo "$SOUT" | grep -qF -- "$v" && ok "root-seat output: $v" || bad "root-seat output missing: $v"
done
for v in '$4510$' '3,0,1,2,3,6' '2,0,974,227,564,478' '10,0,329,462,103,341'; do
  grep -qF -- "$v" "$TEX" && ok "paper carries $v" || bad "paper missing $v"
done
(cd check && nice -n 20 python3 root_seat_check_v1.3_12-08-2026.py) | diff -q - check/OUTPUT_root-seat_v1.3_12-08-2026.txt >/dev/null && ok "root-seat script rerun = saved output" || bad "root-seat script rerun differs"

ZOUT=$(cat check/OUTPUT_root-seat-zeros_v1.4_12-08-2026.txt)
for v in "deepest block below 10^9 in bases 2..12: depth 2" "product law: 184204 cases, failures 0" "base 6: 66161 (depth 2), 534851 (depth 2), 3152573 (depth 2)" "base 11: 71 (depth 2)" "base 12: 2693 (depth 2), 123653 (depth 2)"; do
  echo "$ZOUT" | grep -qF -- "$v" && ok "zeros output: $v" || bad "zeros output missing: $v"
done
for v in '$184204$' '$66161$' '$123653$' '$2693$' '$71$'; do
  grep -qF -- "$v" "$TEX" && ok "paper carries $v" || bad "paper missing $v"
done
[ "${CLOCK_RERUN:-0}" = 1 ] && { (cd check && nice -n 20 python3 root_seat_zeros_v1.4_12-08-2026.py OUTPUT_root-seat-zeros-c_v1.4_12-08-2026.txt) | diff -q - check/OUTPUT_root-seat-zeros_v1.4_12-08-2026.txt >/dev/null && ok "zeros script rerun = saved output" || bad "zeros script rerun differs"; }

# 4e. WallDuals.lean and the duality counts
WOUT2=$(cd lean && { cat WallDuals.lean; for th in pair_side mirror_wings_dual root_seat_mirror plus_landing plus_landing_layer; do echo "#print axioms WallDuals.$th"; done; } > /tmp/wd_gate_$$.lean && nice -n 20 lake env lean /tmp/wd_gate_$$.lean 2>&1; rm -f /tmp/wd_gate_$$.lean)
grep -qE "\bsorry\b|^axiom|native_decide" lean/WallDuals.lean && bad "sorry/axiom/native_decide in WallDuals" || ok "WallDuals: no sorry, no axiom"
for th in pair_side mirror_wings_dual root_seat_mirror plus_landing plus_landing_layer; do
  echo "$WOUT2" | grep -qE "'WallDuals.$th' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]" && ok "axioms clean: $th" || bad "axioms not clean: $th"
  grep -q "$(echo $th | sed 's/_/\\\\_/g')" "$TEX" && ok "paper names $th" || bad "paper does not name $th"
done
DU=$(cat check/OUTPUT_duality_v1.5_12-08-2026.txt check/OUTPUT_plus-family_v1.5_12-08-2026.txt)
for v in "wing seats on 6k+1 376, on 6k-1 174" "'a': [172, 58], 'b': [98, 60], 'c': [106, 56]" "{'a': 88, 'b': 157, 'c': 143, 'none': 31}" "X(a)X(b) >= R(c) in 419 of 419; X(c) > X(a)X(b) in 106" "plus family landing: 48126 cases, failures 0" "mirror root seats: 3102 cases, failures 0" "R(abc) = 5559060566555526, heavy False" "base 2, m<=60: minus family heavy 13, top (1.137076, 18); plus family heavy 14, top (1.317571, 9)" "base 3, m<=60: minus family heavy 37, top (1.323545, 10); plus family heavy 4, top (1.071547, 21)" "base 7, m<=60: minus family heavy 34, top (1.455673, 4); plus family heavy 4, top (1.069996, 10)" "base 10, m<=60: minus family heavy 9, top (1.050342, 9); plus family heavy 4, top (1.003777, 11)" "base 5, m<=60: minus family heavy 21, top (1.099707, 6); plus family heavy 5, top (1.044343, 21)"; do
  echo "$DU" | grep -qF -- "$v" && ok "duality output: $v" || bad "duality output missing: $v"
done
for v in '$376$' '$174$' '$313$' '$106$' '$88$' '$157$' '$143$' '$31$' 1.317571 1.071547 1.044343 1.069996 1.003777 1.099707 1.050342; do
  grep -qF -- "$v" "$TEX" && ok "paper carries $v" || bad "paper missing $v"
done

# 5. the paper builds clean
B=$(cd paper && nice -n 20 tectonic "$(basename "$TEX")" 2>&1)
echo "$B" | grep -qi "^error" && bad "paper does not build" || ok "paper builds"
echo "$B" | grep -qi "undefined" && bad "undefined reference" || ok "every reference resolves"
echo "$B" | grep -qi "overfull" && bad "overfull line" || ok "no overfull line"

echo
echo "  pages: $(pdfinfo "$PDF" 2>/dev/null | awk '/^Pages/{print $2}')"
[ "$fail" -eq 0 ] && echo "  THE GATE IS OPEN" || echo "  THE GATE IS SHUT"
exit $fail
