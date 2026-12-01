/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.PsiFloor.Checks
public import DeGregorio.Certificates.PsiFloor.Soundness
public import DeGregorio.Certificates.ProfileFactors.Signs
public import DeGregorio.Profiles.EnergyWeights.Definitions
public import DeGregorio.LinearStability.Estimates.HigherOrder

/-!
# The canonical derivative-energy weight dominates the paper comparison weight

The complete finite Bernstein check proves a polynomial margin on every
closed panel. Clearing the positive denominators, using the certified sign of
the profile, gives `comparisonPsi ≤ derivativeEnergyWeight` on `(0,10)`.
The result is unconditional.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Lemma 10.1, the bound `ψ ≥ ψ₁ = 0.97 (1/x² + 0.01)` of (10.1).
-/

@[expose] public section

noncomputable section

open Set CAS.Splines

namespace DeGregorio.Profiles

open GlobalReplay

namespace PsiFloorCertificate

/-- The entire closed physical panel satisfies the comparison margin for the
canonical spline, including its shared knots. -/
private theorem panel_margin_nonneg (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    0 ≤ 100 * x * (100 - x ^ 2) +
      97 * (100 + x ^ 2) * interpolatedProfile exactSlopes x := by
  let z := (x - referenceMesh.panelLeft i) / (1 / 800)
  have hz : z ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hx.1) (by norm_num)
    · apply (div_le_one (by norm_num : (0 : ℝ) < 1 / 800)).mpr
      linarith [referenceMesh_panel_width i, hx.2]
  have hcoord : ((i.val : ℝ) + z) / 800 = x := by
    change ((i.val : ℝ) + (x - (i.val : ℝ) / 800) / (1 / 800)) / 800 = x
    cas
  have hf : interpolatedProfile exactSlopes x =
      hermiteValue (1 / 800)
        (EndpointReplay.sourceRoundedValues i.castSucc)
        (EndpointReplay.sourceRoundedValues i.succ)
        (exactSlopes i.castSucc) (exactSlopes i.succ) z := by
    change (referenceInput exactSlopes).compactOddProfile referenceMesh x = _
    rw [(referenceInput exactSlopes).compactOddProfile_eq_piece referenceMesh
      referenceMesh_endpoints.1 (referenceInput_endpoints exactSlopes).1 i hx]
    change (hermitePolynomial (referenceMesh.panelLeft i)
      (referenceMesh.panelRight i - referenceMesh.panelLeft i)
      (EndpointReplay.sourceRoundedValues i.castSucc)
      (EndpointReplay.sourceRoundedValues i.succ)
      (exactSlopes i.castSucc) (exactSlopes i.succ)).eval x = _
    rw [hermitePolynomial_eval, referenceMesh_panel_width]
  have hlo :
      (((slopeInteger i.val - residualBudget : ℤ) : ℝ) / denominator) ≤
        exactSlopes i.castSucc := by
    convert (exact_slopes_mem i.castSucc).1 using 1
    change _ = (slopeInteger i.val : ℝ) / denominator - GlobalReplay.slopeError
    push_cast
    simp only [GlobalReplay.slopeError]
    ring
  have hhi : exactSlopes i.succ ≤
      (((slopeInteger (i.val + 1) + residualBudget : ℤ) : ℝ) / denominator) := by
    convert (exact_slopes_mem i.succ).2 using 1
    change _ = (slopeInteger (i.val + 1) : ℝ) / denominator + GlobalReplay.slopeError
    push_cast
    simp only [GlobalReplay.slopeError]
    ring
  have hH :
      hermiteValue (1 / 800)
        ((valueInteger i.val : ℝ) / denominator)
        ((valueInteger (i.val + 1) : ℝ) / denominator)
        (((slopeInteger i.val - residualBudget : ℤ) : ℝ) / denominator)
        (((slopeInteger (i.val + 1) + residualBudget : ℤ) : ℝ) / denominator) z ≤
      interpolatedProfile exactSlopes x := by
    rw [hf]
    simp only [EndpointReplay.sourceRoundedValues, all_values_eq]
    exact hermiteValue_mono_slopes (by norm_num) hlo hhi hz
  have hmargin := margin_nonneg_of_integer i.val (all_panels i) hz
  rw [hcoord] at hmargin
  exact hmargin.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hH (by positivity)))

end PsiFloorCertificate

/-- All closed panels, including the support endpoints, satisfy the exact
polynomial margin underlying the derivative-weight comparison. -/
private theorem derivativeWeight_margin_exactSlopes_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 10) :
    0 ≤ 100 * x * (100 - x ^ 2) +
      97 * (100 + x ^ 2) * interpolatedProfile exactSlopes x := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rwa [referenceMesh_endpoints.1, referenceMesh_endpoints.2])
  exact PsiFloorCertificate.panel_margin_nonneg i hi

/-- The paper comparison weight is a lower bound for the canonical
derivative-energy weight on its positive support. -/
theorem comparisonPsi_le_derivativeEnergyWeight_exactSlopes {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 10) :
    comparisonPsi x ≤
      _root_.DeGregorio.LinearStability.derivativeEnergyWeight 10
        (interpolatedProfile exactSlopes) x := by
  have hf := interpolatedProfile_exactSlopes_neg hx
  have hmargin := derivativeWeight_margin_exactSlopes_nonneg ⟨hx.1.le, hx.2.le⟩
  have hscale : 0 < -10000 * x ^ 2 * interpolatedProfile exactSlopes x := by
    nlinarith [sq_pos_of_pos hx.1, mul_neg_of_pos_of_neg (sq_pos_of_pos hx.1) hf]
  have hid :
      (-10000 * x ^ 2 * interpolatedProfile exactSlopes x) *
        (_root_.DeGregorio.LinearStability.derivativeEnergyWeight 10
          (interpolatedProfile exactSlopes) x - comparisonPsi x) =
      100 * x * (100 - x ^ 2) +
        97 * (100 + x ^ 2) * interpolatedProfile exactSlopes x := by
    unfold _root_.DeGregorio.LinearStability.derivativeEnergyWeight comparisonPsi
    have hxne := hx.1.ne'
    have hfne := hf.ne
    cas
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hid.symm ▸ hmargin) hscale)

end DeGregorio.Profiles
