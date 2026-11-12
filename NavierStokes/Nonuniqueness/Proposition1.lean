/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.SmoothExactProfile
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenEvenFields
import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Gram
import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableResidual
import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Final
import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMapNorms
import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Final
import NavierStokes.Nonuniqueness.Profile.FluidCompensation
import NavierStokes.Nonuniqueness.Profile.RefinedResidualEnergy

/-!
# Proposition 1 of Hou, Wang and Yang

The nineteen frozen even finite-rank fields `frozenEvenFields` satisfy the profile certificates
(`profileCertificates`): the residual energy of the frozen candidate, the fluid compensation
inequality, the even capture certificate, and the operator, interaction and residual Gram bounds
of the fields. With the three map norms of the finite-rank reconstruction they give a split of
the exact correction (`exists_isExactCorrectionSplit`), so Proposition 1 holds
(`exactProfile_spec`, `exactProfile_sub_bounds`): the exact profile `Ũ = Ū + U₁ + U₂` is an even
axisymmetric weak profile with `‖U₁‖_{L²} ≤ r₀`, `‖∇U₁‖_{L²} ≤ r₁`, `‖U₂‖_{L²} ≤ G^U r₀`,
`|U₂| ≤ G^U_∞ r₀` and `|∇U₂| ≤ G^U_∇ r₀`.

The smooth member `smoothExactProfile` of the class of `Ũ` is then smooth and divergence free,
solves the profile equation with its Riesz pressure at every point, and has bounded derivatives of
every order that lie in `L⁴` and tend to zero at infinity, with derivatives of positive order and
the pressure gradient in `L²` (`smoothExactProfile_spec` and the lemmas of `SmoothExactProfile`).

## Implementation notes

The certificates are those of the verification in Section 4.5.1, checked for the refined candidate
`frozenCandidate` rather than the published profile and with the frozen constants of
`Nonuniqueness.Frozen`, so the radii `r₀` and `r₁` are not the paper's `x₀ᵁ` and `x₁ᵁ`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v2](https://arxiv.org/abs/2509.25116v2).
  Propositions 1 and 3, with the bounds (4.29) and (4.30) and the verification of Section 4.5.1.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness

open MeasureTheory Filter FiniteRank NavierStokes.Nonuniqueness
open scoped Topology

set_option linter.missingDocs true

/-- **The profile certificates of the frozen even fields.** -/
theorem profileCertificates : ProfileCertificates frozenEvenFields where
  residual_energy := SpectralProfile.refinedCandidate_compactifiedResidualEnergy_le
  fluid_compensation := SpectralProfile.frozen_fluid_compensation
  even_capture := inferInstance
  even_operator := EvenOp.even_operator_frozenEvenFields
  even_interaction := EvenInteraction.even_interaction_frozenEvenFields
  even_residual_gram := Ball.evenTab_residual_gram

/-- **A split of the exact correction exists**, from the profile certificates and the map norms
of the frozen even fields. -/
theorem exists_isExactCorrectionSplit : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂ :=
  exists_isExactCorrectionSplit_of_certificates frozenEvenFields frozenEvenFields_scale_pos
    profileCertificates EvenMass.frozenEvenFields_norm_massCLM_le
    EvenSup.frozenEvenFields_norm_representative_le EvenGrad.frozenEvenFields_gradientNorm_le

/-- **Proposition 1 (exact profile).** The exact correction is solenoidal, its `H¹` part has the
radii `r₀`, `r₁`, and the exact profile is an even axisymmetric weak profile. -/
theorem exactProfile_spec :
    Stationary.divergenceCLM exactCorrection = 0 ∧
      ‖Stationary.massCLM exactCorrectionCore‖ ≤ (Frozen.r0 : ℝ) ∧
      ‖Stationary.gradientCLM exactCorrectionCore‖ ≤ (Frozen.r1 : ℝ) ∧
      WeakProfileEquation exactProfile ∧ IsEvenAxisymmetric exactProfile :=
  exactProfile_spec_of_exists exists_isExactCorrectionSplit

/-- **Bounds of the finite-rank part `U₂`**: `‖U₂‖_{L²} ≤ G^U r₀`, `‖U₂‖_∞ ≤ G^U_∞ r₀` and
`‖∇U₂‖_∞ ≤ G^U_∇ r₀`, the gradient in the pointwise Frobenius norm. -/
theorem exactProfile_sub_bounds :
    ‖Stationary.massCLM exactCorrectionFiniteRank‖ ≤ (Frozen.mapNorm : ℝ) * Frozen.r0 ∧
      (∀ᵐ x ∂volume, ‖Stationary.representative exactCorrectionFiniteRank x‖ ≤
        (Frozen.pointwiseMapNorm : ℝ) * Frozen.r0) ∧
      ∀ᵐ x ∂volume, gradientNorm exactCorrectionFiniteRank x ≤
        (Frozen.gradientMapNorm : ℝ) * Frozen.r0 :=
  exactProfile_sub_bounds_of_exists exists_isExactCorrectionSplit

/-- The smooth exact profile is smooth, every derivative of `smoothExactProfile - referenceField`
is square integrable, its Riesz pressure is smooth, and the profile equation holds at every
point. -/
theorem smoothExactProfile_spec :
    ContDiff ℝ (⊤ : ℕ∞) smoothExactProfile ∧
      (∀ k, MemLp (iteratedFDeriv ℝ k (smoothExactProfile - referenceField)) 2 volume) ∧
      ContDiff ℝ (⊤ : ℕ∞) (rieszPressure smoothExactProfile) ∧
      ∀ x, stationaryVelocityOperator smoothExactProfile x +
        gradient (rieszPressure smoothExactProfile) x = 0 :=
  smoothExactProfile_spec_of_exists exists_isExactCorrectionSplit

end NavierStokes.Nonuniqueness
