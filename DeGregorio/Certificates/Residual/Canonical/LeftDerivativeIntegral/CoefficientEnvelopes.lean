/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.EnvelopePairs
public meta import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.EnvelopePairs
public import CAS.Numerics.Tactic

/-!
# Divided-profile coefficient envelopes

Dividing a cubic profile panel by the coordinate leaves a quadratic and a
reciprocal term. The first two bounds cover every target panel in `[0,5]`;
the third-jet bound covers the larger source interval `[0,8]` used by the
convolution estimate. Smaller target intervals reuse these same checks.
The inequalities are checked on the integer numerators of the coefficients
(`envelopeCheck`, `thirdEnvelopeCheck`).
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

private theorem origin_checked : envelopeOriginCheck = true := by
  cega [fast]

private theorem envelopes_checked_0 : natAll 1999 (fun k ↦ envelopeCheck (1 + k)) = true := by
  cega [fast]

private theorem envelopes_checked_1 :
    natAll 2000 (fun k ↦ envelopeCheck (2000 + k)) = true := by
  cega [fast]

private theorem third_checked_0 : natAll 3200 (fun k ↦ thirdEnvelopeCheck (0 + k)) = true := by
  cega [fast]

private theorem third_checked_1 :
    natAll 3200 (fun k ↦ thirdEnvelopeCheck (3200 + k)) = true := by
  cega [fast]

/-- Complete-panel envelopes for the first two divided derivatives and the third source jet. -/
theorem coefficient_envelopes :
    (∀ i : Fin 4000,
      (|candidatePanelCoefficients (i.castAdd 4000) 0 0| / ((i.val : ℚ) / 800) ^ 2 +
        |candidatePanelCoefficients (i.castAdd 4000) 0 2| +
        2 * |candidatePanelCoefficients (i.castAdd 4000) 0 3| *
          ((i.val + 1 : ℚ) / 800) ≤ 9 / 32) ∧
      (2 * |candidatePanelCoefficients (i.castAdd 4000) 0 0| / ((i.val : ℚ) / 800) ^ 3 +
        2 * |candidatePanelCoefficients (i.castAdd 4000) 0 3| ≤ 11 / 200)) ∧
    (∀ i : Fin 6400, 6 * |candidatePanelCoefficients (i.castAdd 1600) 0 3| ≤ 1 / 7) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by norm_num⟩ := Fin.ext h0
      subst hi
      exact envelope_of_originCheck origin_checked
    · have hc : envelopeCheck i.val = true := by
        rcases (by omega : i.val < 2000 ∨ 2000 ≤ i.val) with h | h
        · exact natAll_range_spec envelopes_checked_0 (by omega) (by omega)
        · exact natAll_range_spec envelopes_checked_1 h (by omega)
      exact envelope_of_check (by omega) h0 hc
  · have hc : thirdEnvelopeCheck i.val = true := by
      rcases (by omega : i.val < 3200 ∨ 3200 ≤ i.val) with h | h
      · exact natAll_range_spec third_checked_0 (by omega) (by omega)
      · exact natAll_range_spec third_checked_1 h (by omega)
    exact thirdEnvelope_of_check (by omega) hc

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
