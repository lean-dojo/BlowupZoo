/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.LinearizedResidual
public import NavierStokes.Nonuniqueness.Profile.GradientIntegrability
public import NavierStokes.Nonuniqueness.Profile.HessianWeakDerivatives
public import NavierStokes.Nonuniqueness.Profile.Smoothness
public import NavierStokes.Nonuniqueness.Profile.CartesianReconstruction
public import NavierStokes.Nonuniqueness.Profile.Decay
public import NavierStokes.Nonuniqueness.Profile.LocalLipschitz
public import PDE.Fluid.NavierStokes.Nonuniqueness.ClassicalProfile

/-!
# Decaying fields and profiles of level 8 in the classical identities of PDEAtlas

## Motivation

PDEAtlas integrates the linearized operator by parts across the origin, for a base and a field
that are smooth away from the origin and have locally integrable derivatives. Level 8 has two
classes of fields: the decaying fields (`DecayingFieldBounds`) and the profiles of its layout
(`CandidateCoefficients`). Do they meet the hypotheses of these identities, and is a profile a
coefficient of the weak linearization?

## The idea

Yes, by theorems of level 8. A decaying field is continuous and `C²` away from the origin, and
its first and second derivatives are square integrable, so their entries are locally
integrable. A profile with a positive scale is continuous, `C¹` and divergence free away from
the origin, with derivatives in `L²`. A profile is bounded and continuous, so its components
are elements of `L^∞(ℝ³)`.

## Main results

* `DecayingFieldBounds.locallyIntegrable_partialDeriv`,
  `DecayingFieldBounds.locallyIntegrable_partialDeriv_partialDeriv` (scope: all decaying
  fields): the first and the diagonal second partial derivatives of the components are locally
  integrable.
* `DecayingFieldBounds.integral_inner_profileAdjoint` (all decaying fields `v` that are
  divergence free away from the origin, all bases `A` with the regularity above, all smooth
  compactly supported `φ`): `∫ v · (𝓛^A)* φ = ∫ (𝓛^A v) · φ`.
* `CandidateCoefficients.classical_cartesianVelocity` (all coefficient arrays with a positive
  scale): the four hypotheses on the base.
* `CandidateCoefficients.cartesianVelocityTop`, `cartesianVelocityTop_ae` (all coefficient
  arrays): the components of the profile as elements of `L^∞(ℝ³)`.

## Relations

The identity is PDEAtlas's
`integral_inner_profileAdjoint_eq_integral_inner_stationaryVelocityLinearization`. The classes
and their bounds are level 8's (`Profile/LinearizedResidual.lean`, `Profile/Decay.lean`,
`Profile/GradientIntegrability.lean`, `Profile/HessianWeakDerivatives.lean`). Level 8 has the
last two results for its frozen candidate only: `Eigenvalue.frozenCandidate_classical`,
`memLp_top_frozenCandidate_component`, `frozenLinfty`, `frozenLinfty_ae`
(`Eigenvalue/Capture.lean`); `Eigenvalue.frozenLinfty_eq_cartesianVelocityTop`
(`Exact/Profile/Level8Links.lean`) shows that its coefficient is the one here. The module
belongs next to `Profile/LinearizedResidual.lean`, which this library does not edit.
`Candidates/WeakIdentities.lean` applies the results to the November profile, eigenfunction and
odd fields.

## What stays open

Level 8's `Eigenvalue.frozenCandidate_classical` and `frozenLinfty_ae` keep their own proofs:
they are `classical_cartesianVelocity` and `cartesianVelocityTop_ae` at the frozen candidate.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace Sobolev

namespace NavierStokes.SpectralProfile

/-- The first partial derivatives of the components of a decaying field are locally integrable,
for all decaying fields: they are square integrable, as coordinates of the derivative. -/
theorem DecayingFieldBounds.locallyIntegrable_partialDeriv {v : ℝ^3 → ℝ^3}
    (hv : DecayingFieldBounds v) (i j : Fin 3) :
    LocallyIntegrable (PDE.partialDeriv j (fun x ↦ v x i)) volume :=
  (memLp_partialDeriv_component_of_memLp_fderiv
    (fun hx ↦ (hv.contDiffAt hx).differentiableAt (by norm_num)) hv.memLp_two_fderiv
    i j).locallyIntegrable (by norm_num)

/-- The diagonal second partial derivatives of the components of a decaying field are locally
integrable, for all decaying fields: they are square integrable, as coordinates of the second
derivative. -/
theorem DecayingFieldBounds.locallyIntegrable_partialDeriv_partialDeriv {v : ℝ^3 → ℝ^3}
    (hv : DecayingFieldBounds v) (i j : Fin 3) :
    LocallyIntegrable (PDE.partialDeriv j (PDE.partialDeriv j (fun x ↦ v x i))) volume :=
  (memLp_two_secondPartialDeriv_component_of_hessian hv.contDiffAt hv.memLp_two_hessian
    i j j).locallyIntegrable (by norm_num)

/-- **The linearization and its adjoint on a decaying field**, for all decaying fields `v` that
are divergence free away from the origin, all bases `A` that are continuous on `ℝ³`, `C¹` and
divergence free away from the origin with locally integrable first partial derivatives, and all
smooth compactly supported `φ`:

`∫ v · (𝓛^A)* φ = ∫ (𝓛^A v) · φ`,

with `𝓛^A v = -½ (v + ξ·∇v) + (A·∇)v + (v·∇)A - Δv` and `(𝓛^A)* φ = profileAdjoint A φ`. A
decaying field is continuous and `C²` away from the origin, and its first and second partial
derivatives are locally integrable. So PDEAtlas's identity for fields that are smooth away from
the origin applies. -/
theorem DecayingFieldBounds.integral_inner_profileAdjoint {A v : ℝ^3 → ℝ^3}
    (hv : DecayingFieldBounds v) (hdiv : ∀ {x : ℝ^3}, x ≠ 0 → PDE.divergence v x = 0)
    (hAc : Continuous A) (hA : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 A x)
    (hAdiv : ∀ x : ℝ^3, x ≠ 0 → PDE.divergence A x = 0)
    (hAD : ∀ i j, LocallyIntegrable (PDE.partialDeriv j (fun x ↦ A x i)) volume)
    {φ : ℝ^3 → ℝ^3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ x, ⟪v x, Nonuniqueness.profileAdjoint A φ x⟫ =
      ∫ x, ⟪stationaryVelocityLinearization A v x, φ x⟫ :=
  Nonuniqueness.integral_inner_profileAdjoint_eq_integral_inner_stationaryVelocityLinearization
    hAc hA hAdiv hAD hv.continuous (fun _ hx ↦ hv.contDiffAt hx) (fun _ hx ↦ hdiv hx)
    hv.locallyIntegrable_partialDeriv hv.locallyIntegrable_partialDeriv_partialDeriv hφ hφc

variable {N K : ℕ} (B : CandidateCoefficients N K)

/-- **A profile of level 8's layout meets the hypotheses of the classical identities**, for all
coefficient arrays with a positive scale: the field is continuous on `ℝ³`, `C¹` and divergence
free away from the origin, and its first partial derivatives are locally integrable. These are
the four hypotheses on the base in PDEAtlas's integrations by parts across the origin. Each is
a theorem of level 8. -/
theorem CandidateCoefficients.classical_cartesianVelocity (hscale : 0 < B.scale) :
    Continuous B.cartesianVelocity ∧
      (∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 B.cartesianVelocity x) ∧
      (∀ x : ℝ^3, x ≠ 0 → PDE.divergence B.cartesianVelocity x = 0) ∧
      ∀ i j, LocallyIntegrable (PDE.partialDeriv j (fun x ↦ B.cartesianVelocity x i)) volume :=
  ⟨(B.baseFieldBounds hscale).continuous,
    fun _ hx ↦ (B.contDiffAt_cartesianVelocity hx).of_le (by simp),
    fun _ hx ↦ B.divergence_cartesianVelocity hx,
    fun i j ↦ (B.memLp_partialDeriv_cartesianVelocity_component hscale (p := 2) (by norm_num)
      i j).locallyIntegrable (by norm_num)⟩

/-- The components of a profile of level 8's layout are bounded continuous functions, so they
are in `L^∞(ℝ³)`, for all coefficient arrays. -/
theorem CandidateCoefficients.memLp_top_cartesianVelocity_component (i : Fin 3) :
    MemLp (fun x ↦ B.cartesianVelocity x i) ∞ (domainMeasure 3 (Set.univ : Set (ℝ^3))) := by
  obtain ⟨C, -, hC⟩ := B.exists_bound_cartesianVelocity
  have hc : Continuous fun x ↦ B.cartesianVelocity x i :=
    (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).continuous.comp
      B.locallyLipschitz_cartesianVelocity.continuous
  exact memLp_top_of_bound hc.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦
    ((Real.norm_eq_abs _).trans_le (PiLp.norm_apply_le (B.cartesianVelocity x) i)).trans (hC x))

/-- **A profile of level 8's layout as coefficients of the weak linearization**: its components
as elements of `L^∞(ℝ³)`, for all coefficient arrays. -/
def CandidateCoefficients.cartesianVelocityTop (i : Fin 3) : DerivLp 3 ∞ Set.univ :=
  (B.memLp_top_cartesianVelocity_component i).toLp _

/-- The class `cartesianVelocityTop i` is the component `i` of the profile, almost
everywhere. -/
theorem CandidateCoefficients.cartesianVelocityTop_ae (i : Fin 3) :
    (B.cartesianVelocityTop i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ B.cartesianVelocity x i := by
  have h := (B.memLp_top_cartesianVelocity_component i).coeFn_toLp
  simp only [domainMeasure, Measure.restrict_univ] at h
  exact h

end NavierStokes.SpectralProfile
