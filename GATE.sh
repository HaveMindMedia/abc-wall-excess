#!/bin/bash
# The gate for the wall excess repository (paper/, check/, lean/).
# Nothing is deposited, posted or sent until this exits 0.
cd "$(dirname "$0")"
ROOT=$(pwd)
V=v1.0_12-08-2026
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
STD='Masser|Oesterl|operatorname\{rad\}|abc statement|abc hit|coprime triple|Alp\\"oge|Mochizuki'
n=$(awk -v a="$abs_end" -v b="$bridge" 'NR>a && NR<b' "$TEX" | grep -ciE "$STD")
[ "$n" -eq 0 ] && ok "his theorems use no standard-line input" || bad "standard-line words before the bridge: $n"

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
for th in wall_law R_mul_X X_eq hit_iff_excess hit_wallSign_zero hit_iff_excess_rpow R_mul hit_iff_excess_c pair_excess_gt_one hit_two_seats wing_count; do
  echo "$LOUT" | grep -q "'AbcWall.$th' depends on axioms: \[propext, Classical.choice, Quot.sound\]" && ok "axioms clean: $th" || bad "axioms not clean: $th"
  grep -q "$(echo $th | sed 's/_/\\\\_/g')" "$TEX" && ok "paper names $th" || bad "paper does not name $th"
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
