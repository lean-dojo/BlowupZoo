/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Boundary
public import DeGregorio.Stability.Refined.Canonical.JetRanges
public import DeGregorio.Profiles.EnergyWeights.Comparison

/-!
# Clearing the poles in the refined boundary weight

Multiplication by `x⁴ (10-x)²` removes the endpoint poles in supplementary
(8.22). A nonnegative reserve margin leaves at least half the vorticity weight
for the six boundary vectors. The margin is affine in the profile factor,
so the existing cutoff bounds reduce it to its two constituent factors.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8, equations (8.22) and (8.29).
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Comparison CAS.Splines Set
open _root_.DeGregorio.LinearStability

/-- The rescaled coefficient `x f'' ψ`. -/
def scaledCoefficient (x f fxx : ℝ) : ℝ :=
  fxx * (100 - x ^ 2) / (100 * (-f))

/-- The rescaled outgoing derivative `x² (f'' ψ)'`. -/
def scaledCoefficientDeriv (x f fx fxx fxxx : ℝ) : ℝ :=
  (x * (-f) * (100 - x ^ 2) * fxxx +
    fxx * (x * (100 - x ^ 2) * fx - (x ^ 2 + 100) * (-f))) / (100 * (-f) ^ 2)

/-- The nonsingular part of the scaled bulk density, on either side of `6.5`. -/
def scaledBulk (x a b : ℝ) (left : Bool) : ℝ :=
  x ^ 4 * (10 - x) ^ 2 / 2500 +
    625 * (a - 11 / 100 + 13 * x ^ 2 / 10000) ^ 2 * x ^ 2 * (10 - x) ^ 2 +
    (2 + x ^ 2 / 20) * (10 - x) ^ 2 +
    (3 / 100) * x ^ 4 * (1 + (10 - x) ^ 2 / (10 + x) ^ 2) +
    if left then (20 / 9) * b ^ 2 * (10 - x) ^ 2 * x ^ 6 / (250 + x ^ 2)
    else (100 / 27) * b ^ 2 * (10 - x) ^ 6

/-- The reserve after clearing the remaining positive profile denominator. -/
def reserveMargin (x d e : ℝ) : ℝ :=
  (137 / 20) * kernelNumerator x * x * (10 - x) - e * (x + 10) * (-d)

/-- The cutoff enters the reserve affinely. -/
private theorem reserveMargin_blend (x d₀ d₁ e c : ℝ) :
    reserveMargin x (c * d₀ + (1 - c) * d₁) e =
      c * reserveMargin x d₀ e + (1 - c) * reserveMargin x d₁ e := by
  unfold reserveMargin
  cas

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "D₀" => profileCombination 10 originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)

/-- Two factor margins on their cutoff supports imply the reserve margin. -/
theorem reserveMargin_nonneg_of_factors {x e : ℝ}
    (hleft : x < 6 → 0 ≤ reserveMargin x (originProfileFactor f₀ (deriv f₀) x) e)
    (hright : 4 < x → 0 ≤ reserveMargin x (rightProfileFactor 10 f₀ (deriv f₀) x) e) :
    0 ≤ reserveMargin x (D₀ x) e := by
  rcases le_or_gt x 4 with hl | hl
  · simpa only [profileCombination, originCutoff_eq_one hl, rightCutoff_eq_zero hl,
      one_mul, zero_mul, add_zero] using hleft (by linarith)
  rcases le_or_gt 6 x with hr | hr
  · simpa only [profileCombination, originCutoff_eq_zero hr, rightCutoff_eq_one hr,
      zero_mul, one_mul, zero_add] using hright (by linarith)
  change 0 ≤ reserveMargin x
    (originCutoff x * _ + (1 - originCutoff x) * _) e
  rw [reserveMargin_blend]
  exact add_nonneg (mul_nonneg (originCutoff_nonneg x) (hleft hr))
    (mul_nonneg (sub_nonneg.mpr (originCutoff_le_one x)) (hright hl))

/-- The first rescaling cancels the `1/x` factor of the derivative weight. -/
theorem scaledCoefficient_eq_actual {x : ℝ} (hx : x ∈ Ioo 0 10) :
    scaledCoefficient x (f₀ x) (deriv (deriv f₀) x) = x * A₀ x := by
  have hf := (interpolatedProfile_exactSlopes_neg hx).ne
  have hx0 := hx.1.ne'
  unfold scaledCoefficient derivativeEnergyWeight
  cas

/-- The second rescaling uses the outgoing cubic jet at every knot. -/
theorem scaledCoefficientDeriv_eq_actual (i : Fin 8000) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Ico (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    scaledCoefficientDeriv x (f₀ x) (deriv f₀ x) (deriv (deriv f₀) x)
      ((((referenceInput exactSlopes).polynomialData referenceMesh).piece i
        ).derivative.derivative.derivative.eval x) =
      x ^ 2 * refinedCoefficientRightDeriv x := by
  have hf := (interpolatedProfile_exactSlopes_neg hx).ne
  have hx0 := hx.1.ne'
  rw [refinedCoefficientRightDeriv_eq_panel i hx hpanel,
    deriv_derivativeEnergyWeight_exactSlopes hx]
  have hp := (referenceInput exactSlopes).deriv_deriv_compactOddProfile_eq_piece
    referenceMesh referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1
    c2SlopeEquations_exactSlopes i (by simpa only [referenceMesh_endpoints.2] using hx)
      ⟨hpanel.1, hpanel.2.le⟩
  change deriv (deriv f₀) x = _ at hp
  rw [← hp]
  unfold scaledCoefficientDeriv derivativeEnergyWeight
  cas

/-- The rescaled bulk formula is exact on both sides of the step cutoff. -/
theorem scaledBulk_eq (A AX phi : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo 0 10) :
    scaledBulk x (x * A x) (x ^ 2 * AX x) (decide (x ≤ 13 / 2)) =
      (x ^ 4 * (10 - x) ^ 2) * (Refined.bulkDensity 10 A AX phi x - (3 / 20) * phi x) := by
  have hx0 := hx.1.ne'
  have hr : x - 10 ≠ 0 := by linarith [hx.2]
  have hp : x + 10 ≠ 0 := by linarith [hx.1]
  have hden : 250 + x ^ 2 ≠ 0 := by positivity
  have hleft := (Refined.leftDenominator_pos hx0).ne'
  unfold scaledBulk Refined.bulkDensity Refined.hilbertRemainder
    Refined.stepRight Refined.stepLeft
  by_cases h : x ≤ 13 / 2
  · simp only [h, decide_true, ite_true, sub_self, mul_zero, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_one, add_zero]
    unfold Refined.leftDenominator at hleft ⊢
    cas using hleft
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, sub_zero, mul_one,
      mul_zero, zero_div, add_zero]
    cas

/-- A nonnegative cleared margin leaves half the canonical vorticity weight. -/
theorem half_energyWeight_le_boundaryWeight_of_margin {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hm : 0 ≤ reserveMargin x (D₀ x)
      (scaledBulk x (x * A₀ x) (x ^ 2 * refinedCoefficientRightDeriv x)
        (decide (x ≤ 13 / 2)))) :
    (1 / 2) * φ x ≤ Refined.boundaryWeight 10 A₀ refinedCoefficientRightDeriv φ x := by
  have hd := profileCombination_exactSlopes_neg hx
  have hx0 := hx.1.ne'
  have hr : 10 - x ≠ 0 := by linarith [hx.2]
  have hp : x + 10 ≠ 0 := by linarith [hx.1]
  have hV : 100 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hphi : x ^ 4 * (10 - x) ^ 2 * φ x =
      kernelNumerator x * x * (10 - x) / ((x + 10) * (-D₀ x)) := by
    unfold energyWeight
    rw [singularKernel_eq hx0 hV]
    cas using hd.ne
  have hscale : 0 < x ^ 4 * (10 - x) ^ 2 :=
    mul_pos (pow_pos hx.1 _) (sq_pos_of_ne_zero hr)
  have hden : 0 < (x + 10) * (-D₀ x) :=
    mul_pos (by linarith [hx.1]) (neg_pos.mpr hd)
  rw [scaledBulk_eq A₀ refinedCoefficientRightDeriv φ hx] at hm
  unfold reserveMargin at hm
  have hbound : x ^ 4 * (10 - x) ^ 2 *
      (Refined.bulkDensity 10 A₀ refinedCoefficientRightDeriv φ x - (3 / 20) * φ x) ≤
      (137 / 20) * (x ^ 4 * (10 - x) ^ 2 * φ x) := by
    rw [hphi, ← mul_div_assoc]
    apply (le_div_iff₀ hden).mpr
    nlinarith [hm]
  have h := (mul_le_mul_iff_right₀ hscale).mp (by
    simpa only [mul_assoc, mul_left_comm (137 / 20 : ℝ)] using hbound)
  unfold Refined.boundaryWeight
  linarith

end DeGregorio.Stability.Refined.Canonical
