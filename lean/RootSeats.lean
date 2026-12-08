/-
  Root seats. Copyright (c) 2026 Jason W. Ray, writing as Turaq Rayn-McLean.
  ORCID 0009-0000-7694-8373. HAVE MIND MEDIA LLC. All rights reserved.
  Block p (odd), scale p^s. A base seat x mod p^s is DEEP when x^(p-1) = 1:
  then p closes r^(p-1) - 1 at least s times (depth >= s).
-/
import Mathlib

open Function

namespace RootSeats

variable {p s : ℕ}

/-- self-landing: x is deep at scale p^s exactly when x^(p^(s-1)) = x. -/
theorem self_land_iff (hp : p.Prime) (hs : 1 ≤ s) [NeZero (p ^ s)] (x : (ZMod (p ^ s))ˣ) :
    x ^ (p - 1) = 1 ↔ x ^ (p ^ (s - 1)) = x := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpow : 1 ≤ p ^ (s - 1) := Nat.one_le_pow _ _ hp.pos
  have hdvd : p - 1 ∣ p ^ (s - 1) - 1 := by
    exact Nat.sub_one_dvd_pow_sub_one p (s - 1)
  constructor
  · intro h
    obtain ⟨k, hk⟩ := hdvd
    calc x ^ (p ^ (s - 1)) = x ^ (p ^ (s - 1) - 1) * x := by
          rw [← pow_succ, Nat.sub_add_cancel hpow]
      _ = x := by rw [hk, pow_mul, h, one_pow, one_mul]
  · intro h
    have h1 : x ^ (p ^ (s - 1) - 1) = 1 := by
      have : x ^ (p ^ (s - 1) - 1) * x = 1 * x := by
        rw [← pow_succ, Nat.sub_add_cancel hpow, h, one_mul]
      exact mul_right_cancel this
    have hcard : Fintype.card (ZMod (p ^ s))ˣ = p ^ (s - 1) * (p - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
    have ho1 : orderOf x ∣ p ^ (s - 1) - 1 := orderOf_dvd_of_pow_eq_one h1
    have ho2 : orderOf x ∣ p ^ (s - 1) * (p - 1) := hcard ▸ orderOf_dvd_card
    have hcop : Nat.Coprime (orderOf x) (p ^ (s - 1)) := by
      apply Nat.Coprime.coprime_dvd_left ho1
      have : Nat.Coprime (p ^ (s - 1) - 1) (p ^ (s - 1) - 1 + 1) := by
        simp
      rwa [Nat.sub_add_cancel hpow] at this
    exact orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_left ho2)

/-- exactly p - 1 deep seats at every scale p^s (p odd). -/
theorem deep_count (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    Nat.card (powMonoidHom (p - 1) : (ZMod (p ^ s))ˣ →* (ZMod (p ^ s))ˣ).ker = p - 1 := by
  have := ZMod.isCyclic_units_of_prime_pow p hp hp2 s
  have : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by omega)]
  exact Nat.gcd_eq_right (dvd_mul_left _ _)

/-- one root seat over each seat: reduction mod p is a bijection from the deep seats
    at scale p^s onto the open seats mod p. -/
theorem root_seat_bijective (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) :
    Bijective (fun x : (powMonoidHom (p - 1) : (ZMod (p ^ s))ˣ →* (ZMod (p ^ s))ˣ).ker =>
      ZMod.unitsMap (dvd_pow_self p (by omega : s ≠ 0)) (x : (ZMod (p ^ s))ˣ)) := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd : p ∣ p ^ s := dvd_pow_self p (by omega)
  set f := ZMod.unitsMap (n := p) hd
  have hsurj : Surjective f := ZMod.unitsMap_surjective hd
  -- the seats over 1 mod p number p^(s-1)
  have hker : Nat.card f.ker = p ^ (s - 1) := by
    have h := Subgroup.card_mul_index f.ker
    have hA : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hB : Nat.card (ZMod (p ^ s))ˣ = p ^ (s - 1) * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, hA, hB] at h
    exact Nat.eq_of_mul_eq_mul_right (by have := hp.two_le; omega) h
  have hinj : Injective (fun x : (powMonoidHom (p - 1) : (ZMod (p ^ s))ˣ →* (ZMod (p ^ s))ˣ).ker =>
      f (x : (ZMod (p ^ s))ˣ)) := by
    intro x y hxy
    simp only at hxy
    set z : (ZMod (p ^ s))ˣ := (x : (ZMod (p ^ s))ˣ) * (y : (ZMod (p ^ s))ˣ)⁻¹
    have hz1 : z ^ (p - 1) = 1 := by
      have hx := x.2; have hy := y.2
      simp only [MonoidHom.mem_ker, powMonoidHom_apply] at hx hy
      simp [z, mul_pow, hx, hy]
    have hz2 : z ∈ f.ker := by simp [z, MonoidHom.mem_ker, map_mul, hxy]
    have ho1 : orderOf z ∣ p - 1 := orderOf_dvd_of_pow_eq_one hz1
    have ho2 : orderOf z ∣ p ^ (s - 1) := by
      have := Subgroup.orderOf_dvd_natCard f.ker hz2
      rwa [hker] at this
    have hcop : Nat.Coprime (p - 1) (p ^ (s - 1)) := by
      apply Nat.Coprime.pow_right
      have : Nat.Coprime (p - 1) (p - 1 + 1) := by simp
      rwa [Nat.sub_add_cancel hp.one_lt.le] at this
    have : orderOf z = 1 := Nat.eq_one_of_dvd_coprimes hcop ho1 ho2
    have hz : z = 1 := orderOf_eq_one_iff.mp this
    apply Subtype.ext
    simpa [z, mul_inv_eq_one] using hz
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  rw [← Nat.card_eq_fintype_card, deep_count hp hp2 hs, ZMod.card_units_eq_totient,
    Nat.totient_prime hp]

/-- root seats multiply: the product of two root seats is a root seat. -/
theorem root_seats_mul (x y : (ZMod (p ^ s))ˣ) (hx : x ^ (p - 1) = 1) (hy : y ^ (p - 1) = 1) :
    (x * y) ^ (p - 1) = 1 := by
  rw [mul_pow, hx, hy, one_mul]

/-- depth read on the seats: p^s closes r^(p-1) - 1 exactly when r is a root seat mod p^s. -/
theorem deep_iff_root (r : ℕ) (hr : 1 ≤ r) :
    p ^ s ∣ r ^ (p - 1) - 1 ↔ ((r : ZMod (p ^ s))) ^ (p - 1) = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hr), sub_eq_zero]
  push_cast; rfl

/-- the depth on the first landing equals the depth on p - 1 (d any landing dividing p - 1). -/
theorem depth_first_landing (r d : ℕ) [hp : Fact p.Prime] (hodd : Odd p) (hr : 2 ≤ r)
    (hpr : ¬ p ∣ r) (hd : d ∣ p - 1) (hd0 : 0 < d) (hland : p ∣ r ^ d - 1) :
    padicValNat p (r ^ (p - 1) - 1) = padicValNat p (r ^ d - 1) := by
  obtain ⟨q, hq⟩ := hd
  have hp2 := hp.out.two_le
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; omega
  have hnot : ¬ p ∣ r ^ d := fun h => hpr (hp.out.dvd_of_dvd_pow h)
  have hlt : 1 < r ^ d := Nat.one_lt_pow (by omega) (by omega)
  have key := padicValNat.pow_sub_pow (p := p) hodd hlt (by simpa using hland) hnot hq0
  rw [one_pow] at key
  have hqp : ¬ p ∣ q := by
    intro h
    have h1 : q ≤ p - 1 := by
      rw [hq]; exact Nat.le_mul_of_pos_left q hd0
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) h
    omega
  rw [hq, pow_mul, key, padicValNat.eq_zero_of_not_dvd hqp, add_zero]

/-- product law, floor: bases both deep to p^s give a product deep to p^s. -/
theorem depth_mul_ge (q : ℤ) (r1 r2 : ℤ) (n : ℕ) (h1 : q ∣ r1 ^ n - 1) (h2 : q ∣ r2 ^ n - 1) :
    q ∣ (r1 * r2) ^ n - 1 := by
  have : (r1 * r2) ^ n - 1 = (r1 ^ n - 1) + r1 ^ n * (r2 ^ n - 1) := by ring
  rw [this]; exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)

/-- product law, tie: if r2 is deeper than r1, the product keeps exactly r1's depth. -/
theorem depth_mul_eq (q : ℤ) (r1 r2 : ℤ) (n : ℕ) (h1 : ¬ q ∣ r1 ^ n - 1) (h2 : q ∣ r2 ^ n - 1) :
    ¬ q ∣ (r1 * r2) ^ n - 1 := by
  intro h
  apply h1
  have : r1 ^ n - 1 = ((r1 * r2) ^ n - 1) - r1 ^ n * (r2 ^ n - 1) := by ring
  rw [this]; exact dvd_sub h (dvd_mul_of_dvd_right h2 _)

end RootSeats
