/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorLiteralsData
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorMoments
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The literals of the exterior program are the rounded moments

`exteriorLiterals` passes `ExteriorLiterals.check` (`exteriorLiterals_check`), its `Ĵ_n` are
within `1` of `2^56 J_n` (`abs_jHat_sub_le`: for `n ≥ 1` by the integer test
`|Ĵ_n · 2n · 377^n + 2^56 B_n| ≤ 2n · 377^n` along the recursion of `ballTrig`, for `n = 0` from
`π` to twenty digits and twelve terms of the arctangent series of `5/27`), and its `μ̂_e` are within
`1` of `2^56 / (1 - 4e²)` (`abs_muHat_sub_le`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis CAS.Numerics Real

/-- The stored exterior moment literals satisfy their symmetry, sign-complement and magnitude
checks. -/
theorem exteriorLiterals_check : exteriorLiterals.check = true := by
  decide +kernel

/-! ### The moments `J_n`, `n ≥ 1` -/

/-- The test `|Ĵ_n · 2n · 377^n + 2^56 b| ≤ 2n · 377^n` for `p = 377^n`. -/
def jRoundTest (L : ExteriorLiterals) (n : ℕ) (b : ℤ) (p : ℕ) : Bool :=
  Nat.ble (Int.natAbs (Int.add (Int.mul (L.jHat n) (Int.ofNat (Nat.mul (Nat.mul 2 n) p)))
    (Int.mul (2 ^ 56 : ℕ) b))) (Nat.mul (Nat.mul 2 n) p)

/-- The test for `n, n + 1, …, n + fuel - 1`, the state `(a, b, p)` following `ballTrig` and
`377^n`. -/
def jRoundTests (L : ExteriorLiterals) : ℕ → ℕ → ℤ → ℤ → ℕ → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, n, a, b, p => jRoundTest L n b p &&
      jRoundTests L fuel (n + 1) (Int.sub (Int.mul (-135) a) (Int.mul 352 b))
        (Int.sub (Int.mul 352 a) (Int.mul 135 b)) (Nat.mul 377 p)

/-- The integer recurrence checker supplies each individual exterior β-moment rounding test
throughout its requested interval. -/
theorem jRoundTests_spec (L : ExteriorLiterals) (fuel n : ℕ)
    (h : jRoundTests L fuel n (ballTrig n).1 (ballTrig n).2 (377 ^ n) = true) :
    ∀ i, n ≤ i → i < n + fuel → jRoundTest L i (ballTrig i).2 (377 ^ i) = true := by
  induction fuel generalizing n with
  | zero => intro i h1 h2; omega
  | succ fuel ih =>
    simp only [jRoundTests, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · have e : jRoundTests L fuel (n + 1) (ballTrig (n + 1)).1 (ballTrig (n + 1)).2
          (377 ^ (n + 1)) = true := by
        have h2' := h.2
        simp only [ballTrig, pow_succ] at h2' ⊢
        rw [show 377 ^ n * 377 = Nat.mul 377 (377 ^ n) by rw [Nat.mul_comm]; rfl]
        convert h2' using 2
      exact ih (n + 1) e i hlt (by omega)

/-- All 600 positive β-moment rounding tests pass, starting from the exact first-angle numerators
`(-135, 352)` and denominator 377. -/
theorem jRoundTests_true : jRoundTests exteriorLiterals 600 1 (-135) 352 377 = true := by
  decide +kernel

/-- For positive indices below 601, the stored β moment is within one integer unit of the exact
moment scaled by `2^56`. -/
theorem abs_jHat_sub_le_of_pos {n : ℕ} (hn : 0 < n) (hn' : n < 601) :
    |(exteriorLiterals.jHat n : ℝ) - 2 ^ 56 * ballMoment n| ≤ 1 := by
  have h := jRoundTests_spec exteriorLiterals 600 1 (by simpa [ballTrig] using jRoundTests_true)
    n hn (by omega)
  simp only [jRoundTest, Nat.ble_eq] at h
  set B := (ballTrig n).2
  set J := exteriorLiterals.jHat n
  have hd : (0 : ℝ) < 2 * n * 377 ^ n := by positivity
  have h1 : (J * ((2 * n * 377 ^ n : ℕ) : ℤ) + ((2 ^ 56 : ℕ) : ℤ) * B).natAbs ≤
      2 * n * 377 ^ n := h
  have h' : |(J : ℝ) * (2 * n * 377 ^ n) + 2 ^ 56 * B| ≤ (2 * n * 377 ^ n : ℝ) := by
    have h0 : (((J * ((2 * n * 377 ^ n : ℕ) : ℤ) + ((2 ^ 56 : ℕ) : ℤ) * B).natAbs : ℕ) : ℝ) ≤
        ((2 * n * 377 ^ n : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_natAbs, Int.cast_abs] at h0
    push_cast at h0
    norm_num
    exact h0
  rw [ballMoment_of_pos hn]
  rw [show (J : ℝ) - 2 ^ 56 * (-(B : ℝ) / (2 * n * 377 ^ n)) =
      ((J : ℝ) * (2 * n * 377 ^ n) + 2 ^ 56 * B) / (2 * n * 377 ^ n) by field_simp; ring,
    abs_div, abs_of_pos hd, div_le_one hd]
  exact h'

/-! ### The moment `J_0 = π/4 - arctan (5/27)` -/

/-- The stored zero-frequency exterior β moment has its specified integer value. -/
theorem jHat_zero : exteriorLiterals.jHat 0 = 43399377081974234 := by
  decide +kernel

/-- The stored zero-frequency β moment is within one integer unit of `2^56` times the exterior
interval length. -/
theorem abs_jHat_sub_le_zero : |(exteriorLiterals.jHat 0 : ℝ) - 2 ^ 56 * ballMoment 0| ≤ 1 := by
  have ha := abs_arctan_sub_arctanPartialSum_le (x := 5 / 27) (by norm_num) 12
  have hp1 := pi_gt_d20
  have hp2 := pi_lt_d20
  rw [jHat_zero, ballMoment_zero]
  simp only [arctanPartialSum, Finset.sum_range_succ, Finset.sum_range_zero] at ha
  rw [abs_le] at ha ⊢
  norm_num at ha ⊢
  constructor <;> nlinarith [ha.1, ha.2]

/-- All 601 stored exterior β moments have error at most one unit at scale `2^56`, including
frequency zero. -/
theorem abs_jHat_sub_le {n : ℕ} (hn : n < 601) :
    |(exteriorLiterals.jHat n : ℝ) - 2 ^ 56 * ballMoment n| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact abs_jHat_sub_le_zero
  · exact abs_jHat_sub_le_of_pos hpos hn

/-! ### The moments `μ_e` -/

/-- The test of `μ̂_e`: `μ̂_0 = 2^56`, and `|μ̂_e (4e² - 1) + 2^56| ≤ 4e² - 1` for `e ≥ 1`. -/
def muRoundTest (L : ExteriorLiterals) (e : ℕ) : Bool :=
  cond (Nat.beq e 0) (L.muHat 0 == ((2 ^ 56 : ℕ) : ℤ))
    (Nat.ble (Int.natAbs (Int.add (Int.mul (L.muHat e) (Int.ofNat (Nat.sub (Nat.mul 4 (Nat.mul e e))
      1))) (2 ^ 56 : ℕ))) (Nat.sub (Nat.mul 4 (Nat.mul e e)) 1))

/-- All 301 quarter-sine moment rounding tests pass. -/
theorem muRoundTests_true : (List.range 301).all (muRoundTest exteriorLiterals) = true := by
  decide +kernel

/-- Every stored quarter-sine moment through index 300 has error at most one unit at scale
`2^56`. -/
theorem abs_muHat_sub_le {e : ℕ} (he : e < 301) :
    |(exteriorLiterals.muHat e : ℝ) - 2 ^ 56 * quarterSinMoment e| ≤ 1 := by
  have h := muRoundTests_true
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h e he
  rw [quarterSinMoment]
  rcases Nat.eq_zero_or_pos e with rfl | hpos
  · have h0' : (exteriorLiterals.muHat 0 == ((2 ^ 56 : ℕ) : ℤ)) = true := h'
    have : exteriorLiterals.muHat 0 = 2 ^ 56 := by
      have := beq_iff_eq.mp h0'
      exact_mod_cast this
    rw [this]
    norm_num
  · have hne : Nat.beq e 0 = false := by
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rfl
    simp only [muRoundTest, hne, Bool.cond_false, Nat.ble_eq] at h'
    set M := exteriorLiterals.muHat e
    have h4 : 4 * (e * e) - 1 + 1 = 4 * (e * e) := by
      have : 1 ≤ e * e := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have h1 : (M * ((4 * (e * e) - 1 : ℕ) : ℤ) + ((2 ^ 56 : ℕ) : ℤ)).natAbs ≤
        4 * (e * e) - 1 := h'
    have hd : ((4 * (e * e) - 1 : ℕ) : ℝ) = 4 * (e : ℝ) ^ 2 - 1 := by
      have : ((4 * (e * e) - 1 : ℕ) : ℝ) + 1 = 4 * (e : ℝ) ^ 2 := by
        exact_mod_cast (show (4 * (e * e) - 1 + 1 : ℕ) = 4 * e ^ 2 by rw [h4]; ring)
      linarith
    have hpos' : (0 : ℝ) < 4 * (e : ℝ) ^ 2 - 1 := by
      have : (1 : ℝ) ≤ e := by exact_mod_cast hpos
      nlinarith
    have h0 : (((M * ((4 * (e * e) - 1 : ℕ) : ℤ) + ((2 ^ 56 : ℕ) : ℤ)).natAbs : ℕ) : ℝ) ≤
        ((4 * (e * e) - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_natAbs, Int.cast_abs] at h0
    push_cast at h0
    rw [hd] at h0
    have hne' : (1 : ℝ) - 4 * (e : ℝ) ^ 2 ≠ 0 := by linarith
    rw [show (M : ℝ) - 2 ^ 56 * (1 / (1 - 4 * (e : ℝ) ^ 2)) =
        ((M : ℝ) * (4 * (e : ℝ) ^ 2 - 1) + 2 ^ 56) / (4 * (e : ℝ) ^ 2 - 1) by
          rw [eq_div_iff hpos'.ne']
          field_simp
          ring,
      abs_div, abs_of_pos hpos', div_le_one hpos']
    norm_num at h0 ⊢
    exact h0

end NavierStokes.Nonuniqueness.FiniteRank
