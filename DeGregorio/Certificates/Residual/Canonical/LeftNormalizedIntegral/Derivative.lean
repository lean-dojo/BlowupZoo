/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.Midpoints
public import DeGregorio.Certificates.Residual.Convolution.SecondDerivative

/-!
# Differentiating the origin-normalized candidate residual

The differentiated quotient retains `x F' - 2 F` as one expression.
On the first panel a second identity cancels the polynomial's quadratic term
from the constant normalization contribution. It exposes the velocity combination
`x² U'' - 2 x U' + 2 U`, whose linear velocity jet cancels exactly.
-/

@[expose] public noncomputable section

open Filter Set CAS.Splines CAS.Continuum RationalInterval
open DeGregorio.Profiles
open scoped Topology

namespace DeGregorio.Certificates.Residual

/-- The derivative of the divided residual retains both quotient-rule terms together. -/
theorem hasDerivAt_candidateLeftNormalizedResidual (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    HasDerivAt candidateLeftNormalizedResidual
      ((x * deriv (candidatePanelResidual i) x - 2 * candidatePanelResidual i x) / x ^ 3)
      x := by
  have hx0 : x ≠ 0 := by
    have hl : 0 ≤ referenceMesh.panelLeft i := by
      change 0 ≤ (i.val : ℝ) / 800
      positivity
    exact (hl.trans_lt hx.1).ne'
  have hf := (Convolution.hasDerivAt_candidatePanelResidual i hx).differentiableAt.hasDerivAt
  have hd := hf.div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx0)
  have heq : candidateLeftNormalizedResidual =ᶠ[𝓝 x]
      (fun y ↦ candidatePanelResidual i y / y ^ 2) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact candidateLeftNormalizedResidual_eq_panel i (Ioo_subset_Icc_self hy)
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert hd using 1 <;> cas using hx0

/-- A cubic vanishing at zero gives a cancellation-preserving quotient derivative. -/
theorem normalized_cubic_residual_derivative_identity
    (a b d c u u₁ u₂ x : ℝ) (hx : x ≠ 0) :
    (x * (u₂ * (a * x + b * x ^ 2 + d * x ^ 3) -
        (c * x + u) * (2 * b + 6 * d * x)) -
      2 * ((c + u₁) * (a * x + b * x ^ 2 + d * x ^ 3) -
        (c * x + u) * (a + 2 * b * x + 3 * d * x ^ 2))) / x ^ 3 =
      (a + b * x) * ((x ^ 2 * u₂ - 2 * x * u₁ + 2 * u) / x ^ 3) +
        d * (x * u₂ - 2 * (c + u₁)) := by
  cas using hx

namespace Convolution

/-- The existing midpoint enclosures bound the whole differentiated quotient numerator. -/
def normalizedResidualDerivInterval (i : Fin 8000) : RationalInterval :=
  (((const (referenceMidpointQ i)).mul (midpointResidualDeriv i)).sub
    ((const 2).mul (residualInterval i))).divPositive
      (const (referenceMidpointQ i ^ 3))
      (by
        have hi : 0 ≤ (i.val : ℚ) := Nat.cast_nonneg _
        change 0 < referenceMidpointQ i ^ 3
        unfold referenceMidpointQ
        positivity)

/-- No separate bounds on `F' / x²` and `F / x³` enter the midpoint enclosure. -/
theorem normalizedResidualDerivInterval_sound (i : Fin 8000) :
    (normalizedResidualDerivInterval i).MemReal
      (deriv candidateLeftNormalizedResidual (referenceMidpointQ i)) := by
  have hx := referenceMidpoint_mem_panel i
  rw [(hasDerivAt_candidateLeftNormalizedResidual i hx).deriv,
    (hasDerivAt_candidatePanelResidual i hx).deriv]
  have h := divPositive_sound
    (by
      have hi : 0 ≤ (i.val : ℚ) := Nat.cast_nonneg _
      change 0 < referenceMidpointQ i ^ 3
      unfold referenceMidpointQ
      positivity)
    (sub_sound
      (mul_sound (memReal_const (referenceMidpointQ i)) (midpointResidualDeriv_sound i))
      (mul_sound (memReal_const 2) (residualInterval_candidate_sound i)))
    (memReal_const (referenceMidpointQ i ^ 3))
  simpa only [normalizedResidualDerivInterval, Rat.cast_pow, Rat.cast_ofNat] using h

end Convolution

end DeGregorio.Certificates.Residual
