/-
ClockLayers.lean  (abc on the wings v1.2, 12-08-2026)
Author of the system: Jason W. Ray, writing as Turaq Rayn-McLean.

The clock layers of a power. Base r. A block p that does not close r first lands on r^n - 1
at depth n = layer r p. These theorems put the layer split of the family 1 + (r^m - 1) = r^m
on the machine: which blocks close r^m - 1, where every layer block sits, and how many times
it closes r^m - 1.
-/
import Mathlib

namespace ClockLayers

/-- The clock layer of block `p` in base `r`: the depth of its first landing on `r^n - 1`. -/
noncomputable def layer (r p : ℕ) : ℕ := orderOf (r : ZMod p)

lemma cast_pow_sub_one (r m p : ℕ) (hr : 1 ≤ r) :
    (((r ^ m - 1 : ℕ)) : ZMod p) = (r : ZMod p) ^ m - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hr)]; push_cast; ring

/-- **Landing.** A block `p` not closing `r` closes `r^m - 1` exactly when its layer divides `m`. -/
theorem lands_iff (r p m : ℕ) (hr : 1 ≤ r) :
    p ∣ r ^ m - 1 ↔ layer r p ∣ m := by
  rw [layer, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff, cast_pow_sub_one r m p hr,
    sub_eq_zero]

/-- **One seat past a wall of its layer.** Every block `p` not closing `r` has its layer dividing
`p - 1`. -/
theorem layer_dvd_pred (r p : ℕ) [hp : Fact p.Prime] (hpr : ¬ p ∣ r) : layer r p ∣ p - 1 := by
  rw [layer, orderOf_dvd_iff_pow_eq_one]
  apply ZMod.pow_card_sub_one_eq_one
  rwa [Ne, ZMod.natCast_eq_zero_iff]

/-- **The wing of a layer block.** If 3 divides the layer of a block `p ≥ 5`, `p` sits on the
`6k + 1` wing. -/
theorem layer_wing (r p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hpr : ¬ p ∣ r)
    (h3 : 3 ∣ layer r p) : p % 6 = 1 := by
  have h := dvd_trans h3 (layer_dvd_pred r p hpr)
  have hodd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h2 | h2
    · omega
    · exact h2
  omega

/-- **The lift through the walls.** For an odd block `p` not closing `r ≥ 2`, with layer `d`
dividing `m ≠ 0`, `p` closes `r^m - 1` exactly as many times as it closes its first landing
`r^d - 1`, plus the number of times it closes `m`. -/
theorem lift_count (r p m : ℕ) [hp : Fact p.Prime] (hodd : Odd p) (hr : 2 ≤ r)
    (hpr : ¬ p ∣ r) (hdm : layer r p ∣ m) (hm : m ≠ 0) :
    padicValNat p (r ^ m - 1) =
      padicValNat p (r ^ layer r p - 1) + padicValNat p m := by
  set d := layer r p with hd
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h] at hdm; exact absurd (zero_dvd_iff.1 hdm) hm
    · exact h
  obtain ⟨q, hq⟩ := hdm
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hm hq
  have hland : p ∣ r ^ d - 1 := (lands_iff r p d (by omega)).2 dvd_rfl
  have hnot : ¬ p ∣ r ^ d := fun h => hpr (hp.out.dvd_of_dvd_pow h)
  have hlt : 1 < r ^ d := Nat.one_lt_pow (by omega) (by omega)
  have key := padicValNat.pow_sub_pow (p := p) hodd hlt (by simpa using hland) hnot hq0
  rw [one_pow] at key
  have hpd : ¬ p ∣ d := by
    intro h
    have h1 := Nat.le_of_dvd (by have := hp.out.two_le; omega) (layer_dvd_pred r p hpr)
    have h2 := Nat.le_of_dvd hdpos h
    have := hp.out.two_le
    omega
  have hvd : padicValNat p d = 0 := padicValNat.eq_zero_of_not_dvd hpd
  rw [hq, pow_mul, key, padicValNat.mul (by omega) hq0, hvd, zero_add]

/-- **The walls do not fix the depth.** For every odd block `p`, every layer `d ≥ 2` dividing
`p - 1` and every depth `v ≥ 1`, some base `r` with `2 ≤ r < p^v` puts `p` in layer `d`, and `p`
closes the first landing `r^d - 1` at least `v` times (`p^v ∣ r^d - 1`). -/
theorem any_depth (p d v : ℕ) [hp : Fact p.Prime] (hodd : Odd p) (hd2 : 2 ≤ d) (hdp : d ∣ p - 1)
    (hv : 1 ≤ v) :
    ∃ r, 2 ≤ r ∧ r < p ^ v ∧ layer r p = d ∧ p ^ v ∣ r ^ d - 1 := by
  have hp2 : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.2 hodd) even_two
  haveI : NeZero (p ^ v) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  haveI := ZMod.isCyclic_units_of_prime_pow p hp.out hp2 v
  -- an element of order exactly d among the open seats mod p^v
  have hcard : d ∣ Fintype.card (ZMod (p ^ v))ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp.out (by omega)]
    exact Dvd.dvd.mul_left hdp _
  have hcount := IsCyclic.card_orderOf_eq_totient hcard
  have hpos : 0 < Nat.totient d := Nat.totient_pos.2 (by omega)
  obtain ⟨g, hg⟩ : ∃ g : (ZMod (p ^ v))ˣ, orderOf g = d := by
    by_contra h
    push Not at h
    have : (Finset.univ.filter fun a : (ZMod (p ^ v))ˣ => orderOf a = d) = ∅ := by
      ext a; simp [h a]
    rw [this] at hcount; simp at hcount; omega
  set r := ((g : ZMod (p ^ v))).val with hr
  have hrcast : ((r : ℕ) : ZMod (p ^ v)) = (g : ZMod (p ^ v)) := ZMod.natCast_zmod_val _
  -- p^v closes r^n - 1 exactly when g^n = 1
  have hclose : ∀ n, 1 ≤ r → (p ^ v ∣ r ^ n - 1 ↔ g ^ n = 1) := by
    intro n h1
    rw [← ZMod.natCast_eq_zero_iff, cast_pow_sub_one r n (p ^ v) h1, hrcast, sub_eq_zero,
      ← Units.val_pow_eq_pow_val, Units.val_eq_one]
  have hr0 : r ≠ 0 := by
    intro h0
    have hg0 : (g : ZMod (p ^ v)) = 0 := by rw [← hrcast, h0, Nat.cast_zero]
    have hpv : 1 < p ^ v := Nat.one_lt_pow (by omega) hp.out.one_lt
    haveI : Nontrivial (ZMod (p ^ v)) := ZMod.nontrivial_iff.2 (by omega)
    exact g.ne_zero hg0
  have hr1 : r ≠ 1 := by
    intro h1
    have : (g : ZMod (p ^ v)) = 1 := by rw [← hrcast, h1, Nat.cast_one]
    have hg1 : g = 1 := Units.val_eq_one.1 this
    rw [hg1, orderOf_one] at hg; omega
  have hr2 : 2 ≤ r := by omega
  have hrlt : r < p ^ v := ZMod.val_lt _
  have hdeep : p ^ v ∣ r ^ d - 1 := (hclose d (by omega)).2 (hg ▸ pow_orderOf_eq_one g)
  refine ⟨r, hr2, hrlt, ?_, hdeep⟩
  -- layer = d
  have hpr : ¬ p ∣ r := by
    intro h
    have h1 : p ∣ r ^ d - 1 := dvd_trans (dvd_pow_self p (by omega)) hdeep
    have h2 : p ∣ r ^ d := dvd_pow h (by omega)
    have h3 : p ∣ r ^ d - (r ^ d - 1) := Nat.dvd_sub h2 h1
    have hge : 1 ≤ r ^ d := Nat.one_le_pow _ _ (by omega)
    rw [Nat.sub_sub_self hge] at h3
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 h3)
  set e := layer r p with he
  have hed : e ∣ d := (lands_iff r p d (by omega)).1 (dvd_trans (dvd_pow_self p (by omega)) hdeep)
  have he0 : e ≠ 0 := by rintro h; rw [h] at hed; omega
  -- r^(e p^(v-1)) - 1 is closed by p at least v times
  have hlift := lift_count r p (e * p ^ (v - 1)) hodd hr2 hpr (dvd_mul_right e _)
    (Nat.mul_ne_zero he0 (pow_ne_zero _ hp.out.ne_zero))
  have hland : 1 ≤ padicValNat p (r ^ e - 1) := by
    have hd' : p ∣ r ^ e - 1 := (lands_iff r p e (by omega)).2 dvd_rfl
    have hne : r ^ e - 1 ≠ 0 := by
      have : 1 < r ^ e := Nat.one_lt_pow he0 (by omega)
      omega
    exact one_le_padicValNat_of_dvd hne hd'
  have hvm : padicValNat p (e * p ^ (v - 1)) ≥ v - 1 := by
    rw [padicValNat.mul he0 (pow_ne_zero _ hp.out.ne_zero), padicValNat.prime_pow]; omega
  have hne2 : r ^ (e * p ^ (v - 1)) - 1 ≠ 0 := by
    have : 1 < r ^ (e * p ^ (v - 1)) :=
      Nat.one_lt_pow (Nat.mul_ne_zero he0 (pow_ne_zero _ hp.out.ne_zero)) (by omega)
    omega
  have hdvd : p ^ v ∣ r ^ (e * p ^ (v - 1)) - 1 := by
    rw [padicValNat_dvd_iff_le hne2]
    have h3 : padicValNat p (r ^ (e * p ^ (v - 1)) - 1) =
        padicValNat p (r ^ e - 1) + padicValNat p (e * p ^ (v - 1)) := by
      rw [he]; exact hlift
    omega
  have hgpow : g ^ (e * p ^ (v - 1)) = 1 := (hclose _ (by omega)).1 hdvd
  have hd_dvd : d ∣ e * p ^ (v - 1) := hg ▸ orderOf_dvd_of_pow_eq_one hgpow
  have hcop : Nat.Coprime d (p ^ (v - 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
    intro h
    have := Nat.le_of_dvd (by omega) h
    have := Nat.le_of_dvd (by have := hp.out.two_le; omega) hdp
    omega
  have hde : d ∣ e := hcop.dvd_of_dvd_mul_right hd_dvd
  exact Nat.dvd_antisymm hed hde

/-- **Digit clocks.** `layer r N` is the digit clock of `1/N` in base `r` (the least `t` with `N`
closing `r^t - 1`). A block `p` closes its first landing `r^d - 1` at least `s` times exactly when
the digit clock of `1/p^s` runs as short as the digit clock of `1/p`. -/
theorem deep_iff_clock (r p s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    p ^ s ∣ r ^ layer r p - 1 ↔ layer r (p ^ s) = layer r p := by
  constructor
  · intro h
    apply Nat.dvd_antisymm ((lands_iff r (p ^ s) _ hr).1 h)
    apply (lands_iff r p _ hr).1
    exact dvd_trans (dvd_pow_self p (by omega)) ((lands_iff r (p ^ s) _ hr).2 dvd_rfl)
  · intro h
    rw [← h]; exact (lands_iff r (p ^ s) _ hr).2 dvd_rfl

/-- **The mirror on the wings.** Let `q` share no block with 6 (for instance a block power `p^v`,
`p ≥ 5`). For seats `a = 6 k_a + f_a` and `c = 6 k_c + f_c`:
on the same wing, `q` closes `c - a` exactly when it closes `k_c - k_a`;
with `c` on the `6k+1` wing and `a` on the `6k-1` wing, `q` closes `c - a` exactly when it closes
`3 (k_c - k_a) + 1`. -/
theorem mirror_wings (q : ℕ) (hq : Nat.Coprime q 6) (kc ka f : ℤ) :
    ((q : ℤ) ∣ (6 * kc + f) - (6 * ka + f) ↔ (q : ℤ) ∣ kc - ka) ∧
    ((q : ℤ) ∣ (6 * kc + 1) - (6 * ka - 1) ↔ (q : ℤ) ∣ 3 * (kc - ka) + 1) := by
  have hc6 : IsCoprime (q : ℤ) 6 := by exact_mod_cast (Nat.isCoprime_iff_coprime).2 hq
  have hc2 : IsCoprime (q : ℤ) 2 := by
    have : (6 : ℤ) = 2 * 3 := by norm_num
    rw [this] at hc6; exact hc6.of_mul_right_left
  constructor
  · have e : (6 * kc + f) - (6 * ka + f) = 6 * (kc - ka) := by ring
    rw [e]
    exact ⟨fun h => hc6.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 6⟩
  · have e : (6 * kc + 1) - (6 * ka - 1) = 2 * (3 * (kc - ka) + 1) := by ring
    rw [e]
    exact ⟨fun h => hc2.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 2⟩

/-- **The next clock.** If an odd block `p` closes its first landing `r^d - 1` exactly `s` times,
the digit clock of `1/p^(s+1)` is `p * d`. -/
theorem clock_next (r p s : ℕ) [hp : Fact p.Prime] (hodd : Odd p) (hr : 2 ≤ r)
    (hpr : ¬ p ∣ r) (hexact : padicValNat p (r ^ layer r p - 1) = s) :
    layer r (p ^ (s + 1)) = p * layer r p := by
  set d := layer r p with hd
  have hp2 := hp.out.two_le
  have hd0 : d ≠ 0 := by
    intro h0
    have := layer_dvd_pred r p hpr
    rw [← hd, h0, zero_dvd_iff] at this
    omega
  have hpd0 : p * d ≠ 0 := Nat.mul_ne_zero (by omega) hd0
  -- p^(s+1) closes r^(p d) - 1
  have hA : p ^ (s + 1) ∣ r ^ (p * d) - 1 := by
    have hlift := lift_count r p (p * d) hodd hr hpr (dvd_mul_left d p) hpd0
    have hne : r ^ (p * d) - 1 ≠ 0 := by
      have : 1 < r ^ (p * d) := Nat.one_lt_pow hpd0 (by omega)
      omega
    have h1 : 1 ≤ padicValNat p (p * d) :=
      one_le_padicValNat_of_dvd hpd0 (dvd_mul_right p d)
    rw [padicValNat_dvd_iff_le hne, hlift, ← hd, hexact]
    omega
  set L := layer r (p ^ (s + 1)) with hL
  have hLpd : L ∣ p * d := (lands_iff r (p ^ (s + 1)) _ (by omega)).1 hA
  have hdL : d ∣ L := by
    apply (lands_iff r p _ (by omega)).1
    exact dvd_trans (dvd_pow_self p (by omega)) ((lands_iff r (p ^ (s + 1)) _ (by omega)).2 dvd_rfl)
  have hLd : L ≠ d := by
    intro h
    have h1 : p ^ (s + 1) ∣ r ^ d - 1 := by
      rw [← h]; exact (lands_iff r (p ^ (s + 1)) _ (by omega)).2 dvd_rfl
    have hne : r ^ d - 1 ≠ 0 := by
      have : 1 < r ^ d := Nat.one_lt_pow hd0 (by omega)
      omega
    rw [padicValNat_dvd_iff_le hne] at h1
    omega
  obtain ⟨j, hj⟩ := hdL
  have hjp : j ∣ p := by
    rw [hj, mul_comm p d] at hLpd
    exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hd0)).1 hLpd
  rcases (Nat.dvd_prime hp.out).1 hjp with h | h
  · exact absurd (by rw [hj, h, mul_one]) hLd
  · rw [hj, h, mul_comm]

end ClockLayers

#print axioms ClockLayers.lands_iff
#print axioms ClockLayers.layer_dvd_pred
#print axioms ClockLayers.layer_wing
#print axioms ClockLayers.lift_count
#print axioms ClockLayers.any_depth
#print axioms ClockLayers.deep_iff_clock
#print axioms ClockLayers.mirror_wings
#print axioms ClockLayers.clock_next
