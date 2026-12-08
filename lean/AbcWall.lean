/-
AbcWall.lean  (abc on the wings v1.0, 12-08-2026)
Author of the system: Jason W. Ray, writing as Turaq Rayn-McLean.

Seat n >= 1.  A prime block r closes n when r ∣ n; it closes n t times when r^t ∣ n and not r^(t+1).
Wall radical R n : the product of the distinct blocks that close n, each taken once.
Wall excess  X n : n / R n, the product over each closing block r of r^(t-1).
A wall triple is a + b = c with a, b ≥ 1 and no block closing both a and b.
A hit is a wall triple with c > R (a*b*c).
-/
import Mathlib

open ArithmeticFunction Finset

namespace AbcWall

/-- Wing seat: `n % 6 = 1` (seat `6k+1`) or `n % 6 = 5` (seat `6k-1`). -/
def isWing (n : ℕ) : Prop := n % 6 = 1 ∨ n % 6 = 5

instance : DecidablePred isWing := fun n => by unfold isWing; infer_instance

/-- Wall law (as in WallBalance, 12-07-2026): block `r = 6 kr + fr` closes seat `6k + f`
exactly when `k ≡ f * fr * kr (mod r)`. -/
theorem wall_law (r : ℕ) (hr : r.Prime) (hr5 : 5 ≤ r) (kr fr k f : ℤ)
    (hfr : fr = 1 ∨ fr = -1) (hf : f = 1 ∨ f = -1) (hrep : (r : ℤ) = 6 * kr + fr) :
    (r : ℤ) ∣ 6 * k + f ↔ k ≡ f * fr * kr [ZMOD r] := by
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.1 hr
  have e : 6 * k + f = 6 * (k - f * fr * kr) + (r : ℤ) * (f * fr) := by
    rw [hrep]; rcases hfr with rfl | rfl <;> rcases hf with rfl | rfl <;> ring
  have h6 : ¬ (r : ℤ) ∣ 6 := by
    intro h
    have h' : r ∣ 6 := by exact_mod_cast h
    have : r ≤ 6 := Nat.le_of_dvd (by norm_num) h'
    interval_cases r
    all_goals omega
  rw [e, dvd_add_left (dvd_mul_right _ _), Int.modEq_iff_dvd, dvd_sub_comm]
  constructor
  · intro h; exact (hp.dvd_or_dvd h).resolve_left h6
  · intro h; exact dvd_mul_of_dvd_right h 6

/-- Wall radical: the distinct closing blocks, each once. -/
def R (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Wall excess. -/
def X (n : ℕ) : ℕ := n / R n

lemma R_dvd (n : ℕ) : R n ∣ n := Nat.prod_primeFactors_dvd n

lemma R_pos (n : ℕ) : 0 < R n :=
  Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem R_mul_X (n : ℕ) : R n * X n = n := Nat.mul_div_cancel' (R_dvd n)

/-- The wall excess is the product over each closing block of `r^(t-1)`, `t` = times it closes. -/
theorem X_eq (n : ℕ) (hn : n ≠ 0) :
    X n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
  have key : n = R n * ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    rw [R, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun q hp => ?_)
    have h1 : 1 ≤ n.factorization q :=
      (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp) hn).1
        (Nat.dvd_of_mem_primeFactors hp)
    rw [← pow_succ', Nat.sub_add_cancel h1]
  have := R_mul_X n
  exact Nat.eq_of_mul_eq_mul_left (R_pos n) (this.trans key)

lemma X_pos {n : ℕ} (hn : 0 < n) : 0 < X n := by
  rcases Nat.eq_zero_or_pos (X n) with h | h
  · have := R_mul_X n; rw [h, mul_zero] at this; omega
  · exact h

/-- **Hit by excess.** A sum `a + b = c` (a, b ≥ 1) has `c > R(abc)` exactly when the wall excess
of `abc` is larger than `a*b`. -/
theorem hit_iff_excess (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a + b = c) :
    R (a * b * c) < c ↔ a * b < X (a * b * c) := by
  have hcpos : 0 < c := by omega
  have hn : 0 < a * b * c := by positivity
  have hRX := R_mul_X (a * b * c)
  have hX := X_pos hn
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have h1 : R (a * b * c) * X (a * b * c) < c * X (a * b * c) := Nat.mul_lt_mul_of_pos_right h hX
    have h2 : c * X (a * b * c) ≤ c * (a * b) := Nat.mul_le_mul_left c h'
    have : a * b * c < a * b * c := by
      calc a * b * c = R (a * b * c) * X (a * b * c) := hRX.symm
        _ < c * X (a * b * c) := h1
        _ ≤ c * (a * b) := h2
        _ = a * b * c := by ring
    exact lt_irrefl _ this
  · intro h
    by_contra h'
    push Not at h'
    have h1 : c * (a * b) < c * X (a * b * c) := Nat.mul_lt_mul_of_pos_left h hcpos
    have h2 : c * X (a * b * c) ≤ R (a * b * c) * X (a * b * c) := Nat.mul_le_mul_right _ h'
    have : a * b * c < a * b * c := by
      calc a * b * c = c * (a * b) := by ring
        _ < c * X (a * b * c) := h1
        _ ≤ R (a * b * c) * X (a * b * c) := h2
        _ = a * b * c := hRX
    exact lt_irrefl _ this

/-- **Every hit closes twice.** If `c > R(abc)` then some block closes `abc` twice:
the wall sign of `abc` is 0. -/
theorem hit_wallSign_zero (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (_hc : a + b = c)
    (hit : R (a * b * c) < c) : moebius (a * b * c) = 0 := by
  by_contra h0
  have hs : Squarefree (a * b * c) := (moebius_ne_zero_iff_squarefree).1 h0
  have hR : R (a * b * c) = a * b * c := Nat.prod_primeFactors_of_squarefree hs
  have : c ≤ a * b * c := by
    have : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  omega

/-- **Hit by excess, every exponent.** For `e ≥ 0`:
`c > R(abc)^(1+e)` exactly when `X(abc) > a*b*c^(e/(1+e))`. -/
theorem hit_iff_excess_rpow (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a + b = c)
    (e : ℝ) (he : 0 ≤ e) :
    (R (a * b * c) : ℝ) ^ (1 + e) < c ↔
      (a : ℝ) * b * (c : ℝ) ^ (e / (1 + e)) < X (a * b * c) := by
  set s : ℝ := 1 + e with hs
  have spos : 0 < s := by linarith
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hRpos : (0 : ℝ) < R (a * b * c) := by exact_mod_cast R_pos _
  have habpos : (0 : ℝ) < (a : ℝ) * b := by positivity
  have hRX : (R (a * b * c) : ℝ) * X (a * b * c) = a * b * c := by
    exact_mod_cast R_mul_X (a * b * c)
  -- c = c^(1/s) * c^(e/s)
  have hsplit : (c : ℝ) ^ s⁻¹ * (c : ℝ) ^ (e / s) = c := by
    rw [← Real.rpow_add hcpos]
    have : s⁻¹ + e / s = 1 := by field_simp; ring
    rw [this, Real.rpow_one]
  have hce : (0 : ℝ) < (c : ℝ) ^ (e / s) := Real.rpow_pos_of_pos hcpos _
  -- left side: R^s < c  ↔  R < c^(1/s)
  have L : (R (a * b * c) : ℝ) ^ s < c ↔ (R (a * b * c) : ℝ) < (c : ℝ) ^ s⁻¹ :=
    (Real.lt_rpow_inv_iff_of_pos hRpos.le hcpos.le spos).symm
  rw [L]
  constructor
  · intro h
    -- a b c^(e/s) R < a b c^(e/s) c^(1/s) = a b c = R X
    have h1 : (a : ℝ) * b * (c : ℝ) ^ (e / s) * R (a * b * c) <
        (a : ℝ) * b * (c : ℝ) ^ (e / s) * (c : ℝ) ^ s⁻¹ :=
      mul_lt_mul_of_pos_left h (by positivity)
    have h2 : (a : ℝ) * b * (c : ℝ) ^ (e / s) * (c : ℝ) ^ s⁻¹ = R (a * b * c) * X (a * b * c) := by
      rw [hRX, mul_assoc ((a : ℝ) * b), mul_comm ((c : ℝ) ^ (e / s)), hsplit]
    rw [h2] at h1
    have h3 : (a : ℝ) * b * (c : ℝ) ^ (e / s) * R (a * b * c) =
        R (a * b * c) * ((a : ℝ) * b * (c : ℝ) ^ (e / s)) := by ring
    rw [h3] at h1
    exact lt_of_mul_lt_mul_left h1 hRpos.le
  · intro h
    -- R X = a b c^(e/s) c^(1/s), and X > a b c^(e/s)
    have h1 : (R (a * b * c) : ℝ) * ((a : ℝ) * b * (c : ℝ) ^ (e / s)) <
        R (a * b * c) * X (a * b * c) := mul_lt_mul_of_pos_left h hRpos
    have h2 : (R (a * b * c) : ℝ) * X (a * b * c) =
        ((a : ℝ) * b * (c : ℝ) ^ (e / s)) * (c : ℝ) ^ s⁻¹ := by
      rw [hRX, mul_assoc ((a : ℝ) * b), mul_comm ((c : ℝ) ^ (e / s)), hsplit]
    rw [h2, mul_comm (R (a * b * c) : ℝ)] at h1
    exact lt_of_mul_lt_mul_left h1 (by positivity)

/-- The wall radical multiplies across seats that share no block. -/
lemma R_mul {m n : ℕ} (h : Nat.Coprime m n) : R (m * n) = R m * R n := by
  unfold R
  rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union (Nat.Coprime.disjoint_primeFactors h)]

/-- **Hit by the excess of c.** In a wall triple, `c > R(abc)` exactly when the excess of `c`
alone is larger than `R(a) * R(b)`. -/
theorem hit_iff_excess_c (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hc : a + b = c) : R (a * b * c) < c ↔ R a * R b < X c := by
  have hac : Nat.Coprime a c := by
    rw [← hc, add_comm]; exact Nat.coprime_add_self_right.2 hab
  have hbc : Nat.Coprime b c := by
    rw [← hc]; exact Nat.coprime_add_self_right.2 hab.symm
  have habc : Nat.Coprime (a * b) c := Nat.Coprime.mul_left hac hbc
  rw [R_mul habc, R_mul hab]
  have hRc := R_mul_X c
  have hRcpos := R_pos c
  constructor
  · intro h
    have : R a * R b * R c < X c * R c := by
      calc R a * R b * R c < c := h
        _ = X c * R c := by rw [mul_comm]; exact hRc.symm
    exact Nat.lt_of_mul_lt_mul_right this
  · intro h
    calc R a * R b * R c < X c * R c := Nat.mul_lt_mul_of_pos_right h hRcpos
      _ = c := by rw [mul_comm]; exact hRc

/-- Two seats whose distinct blocks fall short of the seats themselves carry excess together. -/
lemma pair_excess_gt_one (m n : ℕ) (h : R m * R n < m * n) : 1 < X m * X n := by
  by_contra h'
  push Not at h'
  have e : m * n = (R m * R n) * (X m * X n) := by
    calc m * n = (R m * X m) * (R n * X n) := by rw [R_mul_X, R_mul_X]
      _ = (R m * R n) * (X m * X n) := by ring
  have : m * n ≤ R m * R n := by
    calc m * n = (R m * R n) * (X m * X n) := e
      _ ≤ (R m * R n) * 1 := Nat.mul_le_mul_left _ h'
      _ = R m * R n := mul_one _
  omega

/-- **Every hit has two seats closed twice.** In a wall triple with `c > R(abc)`, each pair of
seats carries excess (`X a * X b > 1`, `X a * X c > 1`, `X b * X c > 1`), so at least two of
`a, b, c` are closed twice by some block. -/
theorem hit_two_seats (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hc : a + b = c) (hit : R (a * b * c) < c) :
    1 < X a * X b ∧ 1 < X a * X c ∧ 1 < X b * X c ∧
      ((1 < X a ∧ 1 < X b) ∨ (1 < X a ∧ 1 < X c) ∨ (1 < X b ∧ 1 < X c)) := by
  have hac : Nat.Coprime a c := by
    rw [← hc, add_comm]; exact Nat.coprime_add_self_right.2 hab
  have hbc : Nat.Coprime b c := by
    rw [← hc]; exact Nat.coprime_add_self_right.2 hab.symm
  rw [R_mul (Nat.Coprime.mul_left hac hbc), R_mul hab] at hit
  have pa := R_pos a; have pb := R_pos b; have pc := R_pos c
  -- R c ≥ 2 because c ≥ 2
  have hc2 : 2 ≤ R c := by
    have hcge : 2 ≤ c := by omega
    obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
    have hmem : p ∈ c.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpc, by omega⟩
    have : p ∣ R c := Finset.dvd_prod_of_mem _ hmem
    exact le_trans hp.two_le (Nat.le_of_dvd pc this)
  have hab1 : c ≤ a * b + 1 := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [← hc]; ring_nf; omega
  have h1 : R a * R b < a * b := by
    have : 2 * (R a * R b) ≤ R a * R b * R c := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hc2
    have : 0 < R a * R b := Nat.mul_pos pa pb
    omega
  have h2 : R a * R c < a * c := by
    have u : R a * R c ≤ R a * R b * R c := by
      calc R a * R c = R a * R c * 1 := (mul_one _).symm
        _ ≤ R a * R c * R b := Nat.mul_le_mul_left _ pb
        _ = R a * R b * R c := by ring
    have v : c ≤ a * c := Nat.le_mul_of_pos_left c ha
    omega
  have h3 : R b * R c < b * c := by
    have u : R b * R c ≤ R a * R b * R c := by
      calc R b * R c = R b * R c * 1 := (mul_one _).symm
        _ ≤ R b * R c * R a := Nat.mul_le_mul_left _ pa
        _ = R a * R b * R c := by ring
    have v : c ≤ b * c := Nat.le_mul_of_pos_left c hb
    omega
  have q1 := pair_excess_gt_one a b h1
  have q2 := pair_excess_gt_one a c h2
  have q3 := pair_excess_gt_one b c h3
  refine ⟨q1, q2, q3, ?_⟩
  have xa := X_pos ha; have xb := X_pos hb; have xc := X_pos (show 0 < c by omega)
  by_cases A : 1 < X a
  · by_cases B : 1 < X b
    · exact Or.inl ⟨A, B⟩
    · have : X b = 1 := by omega
      simp only [this, one_mul] at q3
      exact Or.inr (Or.inl ⟨A, by omega⟩)
  · have : X a = 1 := by omega
    simp only [this, one_mul] at q1 q2
    exact Or.inr (Or.inr ⟨q1, q2⟩)

/-- The residue table behind `wing_count`, checked over all 36 pairs of residues mod 6. -/
lemma wc_table : ∀ x y : Fin 6, ¬ (x.val % 2 = 0 ∧ y.val % 2 = 0) → ¬ (x.val % 3 = 0 ∧ y.val % 3 = 0) →
    ((x.val % 2 = 0 ∧ y.val % 2 = 1 ∧ (x.val + y.val) % 6 % 2 = 1) ∨
      (x.val % 2 = 1 ∧ y.val % 2 = 0 ∧ (x.val + y.val) % 6 % 2 = 1) ∨
      (x.val % 2 = 1 ∧ y.val % 2 = 1 ∧ (x.val + y.val) % 6 % 2 = 0)) ∧
    1 ≤ (if x.val = 1 ∨ x.val = 5 then 1 else 0) + (if y.val = 1 ∨ y.val = 5 then 1 else 0) +
      (if (x.val + y.val) % 6 = 1 ∨ (x.val + y.val) % 6 = 5 then 1 else 0) ∧
    (if x.val = 1 ∨ x.val = 5 then 1 else 0) + (if y.val = 1 ∨ y.val = 5 then 1 else 0) +
      (if (x.val + y.val) % 6 = 1 ∨ (x.val + y.val) % 6 = 5 then 1 else 0) ≤ 2 := by
  decide

/-- **Wing count.** In a wall triple, block 2 closes exactly one of `a, b, c`, and one or two of
`a, b, c` are wing seats. -/
theorem wing_count (a b c : ℕ) (hab : Nat.Coprime a b) (hc : a + b = c) :
    ((a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 1) ∨
      (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 0)) ∧
    1 ≤ (if isWing a then 1 else 0) + (if isWing b then 1 else 0) + (if isWing c then 1 else 0) ∧
    (if isWing a then 1 else 0) + (if isWing b then 1 else 0) + (if isWing c then 1 else 0) ≤ 2 := by
  have n2 : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
    rw [hab.gcd_eq_one] at this; omega
  have n3 : ¬ (a % 3 = 0 ∧ b % 3 = 0) := by
    rintro ⟨h1, h2⟩
    have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
    rw [hab.gcd_eq_one] at this; omega
  have hc6 : c % 6 = (a % 6 + b % 6) % 6 := by omega
  have e1 : a % 2 = a % 6 % 2 := by omega
  have e2 : b % 2 = b % 6 % 2 := by omega
  have e3 : c % 2 = (a % 6 + b % 6) % 6 % 2 := by omega
  have e4 : a % 3 = a % 6 % 3 := by omega
  have e5 : b % 3 = b % 6 % 3 := by omega
  rw [e1, e2] at n2
  rw [e4, e5] at n3
  have T := wc_table ⟨a % 6, Nat.mod_lt _ (by norm_num)⟩ ⟨b % 6, Nat.mod_lt _ (by norm_num)⟩ n2 n3
  simp only [isWing, hc6, e1, e2, e3]
  exact T

end AbcWall

#print axioms AbcWall.wall_law
#print axioms AbcWall.R_mul_X
#print axioms AbcWall.X_eq
#print axioms AbcWall.hit_iff_excess
#print axioms AbcWall.hit_wallSign_zero
#print axioms AbcWall.hit_iff_excess_rpow
#print axioms AbcWall.R_mul
#print axioms AbcWall.hit_iff_excess_c
#print axioms AbcWall.pair_excess_gt_one
#print axioms AbcWall.hit_two_seats
#print axioms AbcWall.wing_count
