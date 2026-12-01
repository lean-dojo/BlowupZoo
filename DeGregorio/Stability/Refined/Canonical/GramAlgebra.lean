/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.ReserveAlgebra

/-!
# Removing the endpoint poles from the refined Gram integrands

Multiplying each numerator by `x² (10-x)` and the weight by its square
preserves every signed Gram density. The resulting expressions use the two
rescaled coefficient jets already enclosed by the reserve replay. The smooth
cutoff remains in the profile factor; replacing it by its extreme values
would lose too much information for the trace estimate.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Comparison Set
open _root_.DeGregorio.LinearStability

/-- The boundary reserve after multiplication by `x⁴ (10-x)²`. -/
def scaledBoundaryWeight (x d a b : ℝ) (left : Bool) : ℝ :=
  (147 / 20) * kernelNumerator x * x * (10 - x) / ((x + 10) * (-d)) -
    scaledBulk x a b left

/-- The six numerators after multiplication by `x² (10-x)`. -/
def scaledNumerator (x a b : ℝ) (left : Bool) (i : Fin 3 × Bool) : ℝ :=
  let c := VelocityMoments.gc 10 x * x ^ 2 * (10 - x)
  match i with
  | (0, false) => c
  | (0, true) => (a - 7 / 100) * x * (10 - x) + (49 * Real.pi / 4400) * c
  | (1, false) => c - 2 * x * (10 - x) / Real.pi
  | (1, true) => if left then b * x * (10 - x) else 0
  | (2, false) => c + 2 * x ^ 3 / (Real.pi * (10 + x))
  | (2, true) => if left then 0 else -b * (10 - x) ^ 2

/-- The rescaled numerator formulas retain the exact signed pairing. -/
private theorem scaledNumerator_eq (A AX : ℝ → ℝ) (i : Fin 3 × Bool)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    scaledNumerator x (x * A x) (x ^ 2 * AX x) (decide (x ≤ 13 / 2)) i =
      (x ^ 2 * (10 - x)) * Refined.numerators 10 A AX i x := by
  have hx0 := hx.1.ne'
  have hr : 10 - x ≠ 0 := by linarith [hx.2]
  have hp : x + 10 ≠ 0 := by linarith [hx.1]
  have hV : 100 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hpi := Real.pi_ne_zero
  obtain ⟨i, b⟩ := i
  fin_cases i <;> cases b <;>
    simp only [scaledNumerator, Refined.numerators, Refined.r1, Refined.r2, Refined.r3,
      Refined.stepRight, Refined.stepLeft, VelocityMoments.g0, VelocityMoments.gL]
  · cas
  · cas using hx0
  · cas using hx0 hpi
  · by_cases h : x ≤ 13 / 2
    · simp only [h, decide_true, ite_true]
      cas
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, mul_zero]
  · cas using hV hp hpi
  · by_cases h : x ≤ 13 / 2
    · simp only [h, decide_true, ite_true, sub_self, mul_zero]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, sub_zero, mul_one]
      cas

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "D₀" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "W₀" => Refined.boundaryWeight 10 A₀ refinedCoefficientRightDeriv φ
local notation "n₀" => Refined.numerators 10 A₀ refinedCoefficientRightDeriv

/-- The cleared denominator is exactly the canonical boundary reserve. -/
private theorem scaledBoundaryWeight_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    scaledBoundaryWeight x (D₀ x) (x * A₀ x) (x ^ 2 * refinedCoefficientRightDeriv x)
      (decide (x ≤ 13 / 2)) = (x ^ 4 * (10 - x) ^ 2) * W₀ x := by
  have hd := (profileCombination_exactSlopes_neg hx).ne
  have hx0 := hx.1.ne'
  have hr : 10 - x ≠ 0 := by linarith [hx.2]
  have hp : x + 10 ≠ 0 := by linarith [hx.1]
  have hV : 100 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hphi : x ^ 4 * (10 - x) ^ 2 * φ x =
      kernelNumerator x * x * (10 - x) / ((x + 10) * (-D₀ x)) := by
    unfold energyWeight
    rw [singularKernel_eq hx0 hV]
    cas using hd
  have hterm : (147 / 20) * kernelNumerator x * x * (10 - x) /
      ((x + 10) * (-D₀ x)) = (147 / 20) * (x ^ 4 * (10 - x) ^ 2 * φ x) := by
    rw [hphi]
    cas
  unfold scaledBoundaryWeight
  rw [scaledBulk_eq A₀ refinedCoefficientRightDeriv φ hx, hterm]
  unfold Refined.boundaryWeight
  cas

/-- The rational rescaling preserves every Gram integrand, including its sign. -/
theorem gramDensity_eq_scaled {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10)
    (i j : Fin 3 × Bool) :
    n₀ i x * n₀ j x / W₀ x =
      scaledNumerator x (x * A₀ x) (x ^ 2 * refinedCoefficientRightDeriv x)
          (decide (x ≤ 13 / 2)) i *
        scaledNumerator x (x * A₀ x) (x ^ 2 * refinedCoefficientRightDeriv x)
          (decide (x ≤ 13 / 2)) j /
        scaledBoundaryWeight x (D₀ x) (x * A₀ x)
          (x ^ 2 * refinedCoefficientRightDeriv x) (decide (x ≤ 13 / 2)) := by
  rw [scaledNumerator_eq A₀ refinedCoefficientRightDeriv i hx,
    scaledNumerator_eq A₀ refinedCoefficientRightDeriv j hx, scaledBoundaryWeight_eq hx]
  have hx0 := hx.1.ne'
  have hr : 10 - x ≠ 0 := by linarith [hx.2]
  by_cases hW : W₀ x = 0
  · simp only [hW, mul_zero, div_zero]
  · cas using hx0 hr hW

end DeGregorio.Stability.Refined.Canonical
