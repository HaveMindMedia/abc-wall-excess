/-
  Wall duals. Copyright (c) 2026 Jason W. Ray, writing as Turaq Rayn-McLean.
  ORCID 0009-0000-7694-8373. HAVE MIND MEDIA LLC. All rights reserved.
  The mirror partners of the wall-excess theorems: the pair side of a heavy sum,
  the second cross-wing mirror, mirror and inverse root seats, and the plus family.
-/
import Mathlib

namespace WallDuals

/-- pair side of a heavy sum: if R(a)R(b)R(c) < c = a + b then X(a)X(b) >= R(c). -/
theorem pair_side (a b c Ra Rb Rc Xa Xb : ℕ) (ha : Ra * Xa = a) (hb : Rb * Xb = b)
    (habc : a + b = c) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hheavy : Ra * Rb * Rc < c) :
    Rc ≤ Xa * Xb := by
  have hab : c ≤ a * b + 1 := by
    have : (a - 1) * (b - 1) + a + b = a * b + 1 := by
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      simp; ring
    omega
  have hRa : 0 < Ra := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hRb : 0 < Rb := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have h1 : Ra * Rb * Rc ≤ Ra * Rb * (Xa * Xb) := by
    have : a * b = Ra * Rb * (Xa * Xb) := by rw [← ha, ← hb]; ring
    omega
  exact Nat.le_of_mul_le_mul_left h1 (Nat.mul_pos hRa hRb)

/-- the second cross-wing mirror: c on 6k-1, a on 6k+1. -/
theorem mirror_wings_dual (q : ℕ) (hq : Nat.Coprime q 6) (kc ka : ℤ) :
    (q : ℤ) ∣ (6 * kc - 1) - (6 * ka + 1) ↔ (q : ℤ) ∣ 3 * (kc - ka) - 1 := by
  have hc6 : IsCoprime (q : ℤ) 6 := by exact_mod_cast (Nat.isCoprime_iff_coprime).2 hq
  have hc2 : IsCoprime (q : ℤ) 2 := by
    have : (6 : ℤ) = 2 * 3 := by norm_num
    rw [this] at hc6; exact hc6.of_mul_right_left
  have e : (6 * kc - 1) - (6 * ka + 1) = 2 * (3 * (kc - ka) - 1) := by ring
  rw [e]
  exact ⟨fun h => hc2.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 2⟩

/-- mirror and inverse root seats: x, -x and x⁻¹ are root seats together (p odd). -/
theorem root_seat_mirror {n : ℕ} (p : ℕ) (hodd : Odd p) (x : (ZMod n)ˣ) :
    ((-x) ^ (p - 1) = 1 ↔ x ^ (p - 1) = 1) ∧ (x⁻¹ ^ (p - 1) = 1 ↔ x ^ (p - 1) = 1) := by
  obtain ⟨k, hk⟩ := hodd
  have he : p - 1 = 2 * k := by omega
  refine ⟨?_, ?_⟩
  · rw [he, pow_mul, pow_mul, neg_sq]
  · rw [inv_pow, inv_eq_one]

/-- the plus family: in a field, x^m = -1 exactly when x^(2m) = 1 and x^m ≠ 1
    (char ≠ 2); with x = r mod p this reads: an odd block closes r^m + 1 exactly when
    its layer divides 2m and does not divide m. -/
theorem plus_landing {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (x : F) (m : ℕ) :
    x ^ m = -1 ↔ (x ^ (2 * m) = 1 ∧ x ^ m ≠ 1) := by
  constructor
  · intro h
    refine ⟨by rw [mul_comm, pow_mul, h]; norm_num, ?_⟩
    intro h1; rw [h1] at h
    apply h2; linear_combination h
  · rintro ⟨h, h1⟩
    have hsq : (x ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact h
    rcases sq_eq_one_iff.mp hsq with h' | h'
    · exact absurd h' h1
    · exact h'

theorem plus_landing_layer (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (r m : ℕ) :
    ((r : ZMod p) ^ m = -1) ↔
      (orderOf (r : ZMod p) ∣ 2 * m ∧ ¬ orderOf (r : ZMod p) ∣ m) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp this
    exact hp2 this
  rw [plus_landing h2, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one]

end WallDuals
