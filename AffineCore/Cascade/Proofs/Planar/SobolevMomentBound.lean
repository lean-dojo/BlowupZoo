/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

public import AffineCore.Design.Statement.Planar
import BoussinesqBlowup.CurlInversion.Basic
import BoussinesqBlowup.Analysis.DiffToolkit

/-!
# Lemma 3.1 (f): Sobolev and moment norms of a compactly supported function

For `h` of class `C^r` vanishing outside radius `R`, with every partial derivative of order at most
`r` bounded by `B`, the `W^{r,1}` norm `sobolevW1 r h` plus the moment norm `momentNorm r h` is at
most `C(r + 2, 2) π R² (1 + max(1, R)^r) B` (`SobolevMomentBoundStatement.proof`). The count
`C(r + 2, 2)` is the number of multi-indices of order at most `r` in two variables.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff

namespace AffineCore.Planar

open PDE

namespace SobolevMomentBoundStatement

open BoussinesqBlowup

/-- The multi-indices of order at most `r` are the union over `n ≤ r` of the antidiagonals of `n`.
-/
private theorem multiIndices_eq_biUnion (r : ℕ) :
    multiIndices r = (Finset.range (r + 1)).biUnion (fun n ↦
      Finset.HasAntidiagonal.antidiagonal n) := by
  ext ⟨i, j⟩
  simp only [multiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨⟨_, _⟩, hij⟩
    exact ⟨i + j, Nat.lt_succ_of_le hij, rfl⟩
  · rintro ⟨n, hn, hij⟩
    omega

/-- The sum `∑_{n ≤ r} (n + 1)` equals `C(r + 2, 2)`. -/
private theorem sum_range_succ_eq_choose (r : ℕ) :
    ∑ n ∈ Finset.range (r + 1), (n + 1) = Nat.choose (r + 2) 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ' (r + 2) 1
    rw [Nat.choose_one_right] at h
    have e1 : r + 1 + 2 = r + 2 + 1 := by ring
    rw [e1, h]
    ring

/-- There are `C(r + 2, 2)` multi-indices of order at most `r` in two variables. -/
private theorem card_multiIndices (r : ℕ) : (multiIndices r).card = Nat.choose (r + 2) 2 := by
  rw [multiIndices_eq_biUnion, Finset.card_biUnion]
  · simp only [Finset.Nat.card_antidiagonal]
    exact sum_range_succ_eq_choose r
  · intro n _ m _ hnm
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨i, j⟩ hi hj
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi hj
    exact hnm (hi.symm.trans hj)

/-- The word of a multi-index `(a, b)` has length `a + b`. -/
private theorem length_multiWord (α : ℕ × ℕ) : (multiWord α).length = α.1 + α.2 := by
  simp [multiWord]

/-- A function vanishing outside radius `R` and bounded by `C` on that ball has `∫ |F| ≤ C π R²`. -/
private theorem integral_abs_le (F : R2 → ℝ) (R C : ℝ) (hR : 0 ≤ R)
    (hzero : ∀ x : R2, R < ‖x‖ → F x = 0) (hbound : ∀ x : R2, ‖x‖ ≤ R → |F x| ≤ C) :
    ∫ x, |F x| ≤ C * (Real.pi * R ^ 2) := by
  have hset : ∫ x, |F x| = ∫ x in closedBall (0 : R2) R, |F x| := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ ?_)).symm
    have hx' : R < ‖x‖ := by
      simpa [mem_closedBall, dist_zero_right, not_le] using hx
    rw [hzero x hx', abs_zero]
  rw [hset]
  have hvol : volume (closedBall (0 : R2) R) < ⊤ := by
    rw [EuclideanSpace.volume_closedBall_fin_two]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have h := norm_setIntegral_le_of_norm_le_const hvol (f := fun x ↦ |F x|) (C := C)
    (fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact hbound x (by simpa [mem_closedBall, dist_zero_right] using hx))
  have hreal : volume.real (closedBall (0 : R2) R) = Real.pi * R ^ 2 := by
    rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  rw [hreal] at h
  exact (Real.le_norm_self _).trans h

/-- On the ball of radius `R`, the monomial `x₀^a x₁^b` is at most `R^(a + b)` in absolute value. -/
private theorem monomial_abs_le (x : R2) (R : ℝ) (hx : ‖x‖ ≤ R) (a b : ℕ) :
    |(x 0) ^ a * (x 1) ^ b| ≤ R ^ (a + b) := by
  rw [abs_mul, abs_pow, abs_pow, pow_add]
  have h0 : |x 0| ≤ R := (BoussinesqBlowup.abs_apply_le_norm x 0).trans hx
  have h1 : |x 1| ≤ R := (BoussinesqBlowup.abs_apply_le_norm x 1).trans hx
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h0 a) (pow_le_pow_left₀ (abs_nonneg _) h1 b)
    (pow_nonneg (abs_nonneg _) b) (pow_nonneg ((abs_nonneg _).trans h0) a)

end SobolevMomentBoundStatement

open BoussinesqBlowup Planar.SobolevMomentBoundStatement in
/-- Lemma 3.1 (f). For `R > 0` and `h` of class `C^r` vanishing outside radius `R` with all partial
derivatives of order at most `r` bounded by `B`, `sobolevW1 r h + momentNorm r h ≤ C(r + 2, 2) π R²
(1 + max(1, R)^r) B`. -/
theorem SobolevMomentBoundStatement.proof : SobolevMomentBoundStatement := by
  intro r R h B hR _ hzero hB
  have hR0 : 0 ≤ R := hR.le
  have hsupp := Evolution.tsupport_subset_of_vanish (g := h) (ρ := R) hzero
  have hmax1 : 1 ≤ max 1 R := le_max_left 1 R
  have hW : ∀ α ∈ multiIndices r,
      ∫ x, |iteratedPartialDeriv (multiWord α) h x| ≤ B * (Real.pi * R ^ 2) := by
    intro α hα
    have hlen : (multiWord α).length ≤ r := by
      rw [length_multiWord]
      exact (Finset.mem_filter.mp hα).2
    refine integral_abs_le _ R B hR0 (fun x hx ↦ ?_) (fun x _ ↦ hB _ hlen x)
    refine CurlInversion.iteratedPartialDeriv_eq_zero_of_notMem h _ x (fun hmem ↦ ?_)
    have := hsupp hmem
    rw [mem_closedBall, dist_zero_right] at this
    exact absurd hx (not_lt.mpr this)
  have hM : ∀ α ∈ multiIndices r,
      ∫ x, |(x 0) ^ α.1 * (x 1) ^ α.2 * h x| ≤ (max 1 R) ^ r * B * (Real.pi * R ^ 2) := by
    intro α hα
    have hord : α.1 + α.2 ≤ r := (Finset.mem_filter.mp hα).2
    refine integral_abs_le _ R ((max 1 R) ^ r * B) hR0 (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [hzero x hx, mul_zero]
    · rw [abs_mul]
      have hmono : |(x 0) ^ α.1 * (x 1) ^ α.2| ≤ (max 1 R) ^ r :=
        calc |(x 0) ^ α.1 * (x 1) ^ α.2| ≤ R ^ (α.1 + α.2) := monomial_abs_le x R hx _ _
          _ ≤ (max 1 R) ^ (α.1 + α.2) := pow_le_pow_left₀ hR0 (le_max_right 1 R) _
          _ ≤ (max 1 R) ^ r := pow_le_pow_right₀ hmax1 hord
      exact mul_le_mul hmono (hB [] (by simp) x) (abs_nonneg _)
          (pow_nonneg (zero_le_one.trans hmax1) r)
  have hW' : sobolevW1 r h ≤ (Nat.choose (r + 2) 2 : ℝ) * (B * (Real.pi * R ^ 2)) := by
    unfold sobolevW1
    refine (Finset.sum_le_sum hW).trans ?_
    rw [Finset.sum_const, card_multiIndices, nsmul_eq_mul]
  have hM' : momentNorm r h ≤
      (Nat.choose (r + 2) 2 : ℝ) * ((max 1 R) ^ r * B * (Real.pi * R ^ 2)) := by
    unfold momentNorm
    refine (Finset.sum_le_sum hM).trans ?_
    rw [Finset.sum_const, card_multiIndices, nsmul_eq_mul]
  calc sobolevW1 r h + momentNorm r h
      ≤ (Nat.choose (r + 2) 2 : ℝ) * (B * (Real.pi * R ^ 2))
          + (Nat.choose (r + 2) 2 : ℝ) * ((max 1 R) ^ r * B * (Real.pi * R ^ 2)) :=
            add_le_add hW' hM'
    _ = (Nat.choose (r + 2) 2 : ℝ) * Real.pi * R ^ 2 * (1 + (max 1 R) ^ r) * B := by ring

end AffineCore.Planar
