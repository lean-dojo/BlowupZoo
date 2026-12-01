/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.CoefficientEnvelopes
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.ProfileJets

/-!
# Divided-profile derivatives through five

The checked coefficient envelopes bound complete panels. On the first panel
only the constant coefficient is exactly zero; the quadratic rounding term is retained.
-/

@[expose] public noncomputable section

open Set CAS.Splines
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

open LeftNormalizedIntegral

/-- The first divided derivative is at most `9/32` throughout the left half. -/
theorem abs_deriv_dividedCandidatePanel_le (i : Fin 4000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft (i.castAdd 4000))
      (referenceMesh.panelRight (i.castAdd 4000))) (hx0 : 0 < x) :
    |deriv (dividedCandidatePanel (i.castAdd 4000)) x| ≤ 9 / 32 := by
  rw [(hasDerivAt_dividedCandidatePanel _ hx0.ne').deriv]
  have hc := (Rat.cast_le (K := ℝ)).mpr ((coefficient_envelopes.1 i).1)
  push_cast at hc
  have hd := abs_constant_div_pow_le_left (i.castAdd 4000) hx.1 hx0 2
  simp only [Fin.val_castAdd] at hd
  have hr : x ≤ (i.val + 1 : ℝ) / 800 := by
    simpa [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot] using hx.2
  calc
    _ ≤ |(candidatePanelCoefficients (i.castAdd 4000) 0 0 : ℝ) / x ^ 2| +
        |(candidatePanelCoefficients (i.castAdd 4000) 0 2 : ℝ)| +
        2 * |(candidatePanelCoefficients (i.castAdd 4000) 0 3 : ℝ)| * x := by
      have h := (abs_add_le
        (-(candidatePanelCoefficients (i.castAdd 4000) 0 0 : ℝ) / x ^ 2 +
          (candidatePanelCoefficients (i.castAdd 4000) 0 2 : ℝ))
        (2 * (candidatePanelCoefficients (i.castAdd 4000) 0 3 : ℝ) * x)).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      simpa only [neg_div, abs_neg, abs_mul, abs_of_pos hx0,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] using h
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left hr
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg
          (candidatePanelCoefficients (i.castAdd 4000) 0 3 : ℝ)))
      linarith

/-- The second divided derivative is at most `0.055` throughout the left half. -/
theorem abs_deriv_two_dividedCandidatePanel_le (i : Fin 4000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft (i.castAdd 4000))
      (referenceMesh.panelRight (i.castAdd 4000))) (hx0 : 0 < x) :
    |deriv (deriv (dividedCandidatePanel (i.castAdd 4000))) x| ≤ 11 / 200 := by
  rw [(hasDerivAt_deriv_dividedCandidatePanel _ hx0.ne').deriv]
  have hc := (Rat.cast_le (K := ℝ)).mpr ((coefficient_envelopes.1 i).2)
  push_cast at hc
  have hd := abs_constant_div_pow_le_left (i.castAdd 4000) hx.1 hx0 3
  simp only [Fin.val_castAdd] at hd
  have h := abs_add_le
    (2 * (candidatePanelCoefficients (i.castAdd 4000) 0 0 : ℝ) / x ^ 3)
    (2 * (candidatePanelCoefficients (i.castAdd 4000) 0 3 : ℝ))
  simp only [mul_div_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  rw [mul_div_assoc] at hc ⊢
  linarith

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
