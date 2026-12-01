/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.SobolevFields
public import NavierStokes.Nonuniqueness.Exact.Candidates.ClassicalFields
public import NavierStokes.Nonuniqueness.Exact.Eigenpair.Fields
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.WeakLinearizationIdentity
import PDE.Analysis.MeasureTheory.Function.LocalL2

/-!
# Three weak identities of the November eigenpair

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 4.4, pp. 38-39:

> As in (4.13), for `j = 1, …, m` we construct `φ̄_j^v ∈ H¹ ∩ H²` satisfying
> `L₀ φ̄_j^v = P_v Π Q ψ̄_j^v + r_j^v` […]
> integration by parts in (4.6) gives `λ_lin((I + G^v) v₁) = ⟨v₁, g₀ + g_U⟩` (4.49), where
> `h₀ := ½ x·∇v̄ − Δv̄ − (Ū·∇)v̄ + (∇Ū)ᵀ v̄`.

## Motivation

`Eigenpair.Fields.exists_eigenpairPerturbation` proves Proposition 2 from fields of the whole space.
Three of its hypotheses are not numbers. They are identities between the fields: the equation of
`v̄` with its residual `E^v`, in weak form (`hres`); the equations of the fields `φ_j^v`, tested
with the class (`h445`); and the field `h₀` of (4.49) in the sense of distributions (`h449`). Do the
November fields satisfy them?

## The idea

They do, and for one reason. Each identity moves derivatives between a November field and a
smooth compactly supported test field. The fields `v̄` and `φ_j^v` are decaying fields:
continuous on `ℝ³`, twice continuously differentiable away from the origin, with square
integrable first and second derivatives. The profile `Ū` is continuous, `C¹` and divergence free
away from the origin, with square integrable first derivatives. For such functions integration
by parts against a test function holds across the origin, because a point is removable in
dimension three.

* For `hres` and `h445` the identity is `∫ v·(𝓛^U)* φ = ∫ (𝓛^U v)·φ`. PDEAtlas has it for fields
  that are smooth away from the origin, and a decaying field meets its hypotheses. For `v̄` the
  pressure adds `∫ ∇q̄·φ`, which is zero for a divergence-free `φ`.
* For `h449` the derivatives go the other way, from the test field `φ` to `v̄`. The gradient term
  is `∫ ∇φ:∇v̄ = -∫ φ·Δv̄`. The convection form at `(φ, v̄)` has two terms, since `div φ = 0`:
  `∫ ((Ū·∇)φ)·v̄ = -∫ φ·(Ū·∇)v̄` because `div Ū = 0`, and
  `-∑ᵢⱼ ∫ Ūᵢ φⱼ ∂ⱼv̄ᵢ = ∑ᵢⱼ ∫ (∂ⱼŪᵢ) v̄ᵢ φⱼ` because `div φ = 0`. The drift term
  `½ ∫ (ξ·∇v̄)·φ` is not integrated by parts.

## Main results

All of them are about one example, the November data.

* `November.classical_Ubar`, `November.gradientRepresentative_vbarH1_partialDeriv_ae`: `Ū` meets
  the hypotheses on the base, and the weak gradient of `v̄` is the classical one.
* `November.weakEigenResidual`: `WeakEigenResidual Ū λ̄ v̄ E^v`, the hypothesis `hres`.
* `November.fOddL2`, `November.inner_fOddL2`: the fields `(𝓛^U - λ̄) φ_j^v` in `L²(ℝ³)³` and the
  hypothesis `h445` for them, against every smooth compactly supported field.
* `November.weakForm_vbar_eq_inner_h0`: the hypothesis `h449` for the field `h₀`, against every
  divergence-free test field.

## Relations

The first identity is `SpectralProfile.DecayingFieldBounds.integral_inner_profileAdjoint`, for
all decaying fields, and the facts on `Ū` are
`SpectralProfile.CandidateCoefficients.classical_cartesianVelocity`, for all profiles of level
8's layout (`Candidates/ClassicalFields.lean`). Level 8 has the identity for its own layouts,
proved from the layout (`FiniteRank.DecayingCoefficients.integral_inner_profileAdjoint`, and
`Eigenvalue.integral_weakEigenDensity_velocityH1` for the odd fields); they are special cases.

`weakEigenResidual` uses PDEAtlas's `integral_weakEigenDensity_eq_integral_inner_profileAdjoint`
and `integral_inner_gradient_eq_zero`, the staged `weakEigenDensity_add_eigenvalue`, and level
8's weak derivatives of the stored odd pressure. It is the model of
`CandidateCoefficients.weakProfileResidual` (`Exact/Profile/CandidateInputs.lean`) for the
eigenpair. `inner_fOddL2` uses `Stationary.inner_massCLM_eq_integral` (staged) and
`Selfsimilar.inner_massField_massCLM`. `weakForm_vbar_eq_inner_h0` is the general identity
`Nonuniqueness.gradientForm_add_convectionForm_add_testedDrift_eq_integral`, staged in
`Upstream/PDEAtlas/Fluid/NavierStokes/Nonuniqueness/WeakLinearizationIdentity.lean`, at `Ū` and
`v̄`.

The three November theorems are the hypotheses `hres`, `h445` and `h449` of
`Eigenpair.Fields.exists_eigenpairPerturbation` and of `November.propositions_of_printed`
(`Candidates/EigenpairPerturbation.lean`), for the fields `eigenFields`. The left side of
`weakForm_vbar_eq_inner_h0` is the hypothesis of
`DilationTestSpace.linearization_apply_eq_of_adjoint_tests` (staged), through
`Eigenpair.linearization_apply_eq_inner_h0`.

## What stays open

Nothing in the three identities. The printed bounds of Section 4.5.1 that
`November.propositions_of_printed` assumes are not touched here.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open CAS.Numerics (binary64DyadicValue)

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- **`Ū` meets the hypotheses of the classical identities**: the November profile is continuous
on `ℝ³`, `C¹` and divergence free away from the origin, and its first partial derivatives are
locally integrable. These are the hypotheses `hUbarc`, `hUbar1`, `hUbardiv` and `hUbarD` of
`Eigenpair.Fields.exists_eigenpairPerturbation`. It is
`CandidateCoefficients.classical_cartesianVelocity` at the November profile. -/
theorem classical_Ubar : Continuous Ubar ∧ (∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 Ubar x) ∧
    (∀ x : ℝ^3, x ≠ 0 → PDE.divergence Ubar x = 0) ∧
    ∀ i j, LocallyIntegrable (PDE.partialDeriv j (fun x ↦ Ubar x i)) volume :=
  profile.classical_cartesianVelocity profile_scale_pos

/-- The weak gradient entries of `vbarH1` are the classical partial derivatives of `v̄`, almost
everywhere. This is the statement for the element of `H¹` of every decaying field, at `v̄`. -/
theorem gradientRepresentative_vbarH1_partialDeriv_ae (i j : Fin 3) :
    (fun x ↦ Stationary.gradientRepresentative vbarH1 x i j) =ᵐ[volume]
      PDE.partialDeriv j (fun x ↦ vbar x i) :=
  decayingFieldBounds_vbar.gradientRepresentative_velocityH1_ae divergence_vbar i j

/-- **The equation of `v̄` with its residual, in weak form** (the second equation of
Assumption 1, pp. 5-6): for every smooth compactly supported divergence-free `φ`, the weak
eigenvalue density of `v̄` at the profile `Ū` with `μ = -λ̄` is integrable, and

`∫ weakEigenDensity Ū (-λ̄) v̄ φ = ∫ E^v·φ`,  `E^v = 𝓛^U v̄ - λ̄ v̄ + ∇q̄`.

This is the hypothesis `hres` of `Eigenpair.Fields.exists_eigenpairPerturbation`.

The density at `μ = 0` integrates to `∫ v̄·(𝓛^U)* φ`, by PDEAtlas's identity for fields that are
smooth away from the origin, and this is `∫ (𝓛^U v̄)·φ` by
`DecayingFieldBounds.integral_inner_profileAdjoint`. The shift of `μ` adds `-λ̄ ∫ v̄·φ`. The
pressure `q̄` is a constant times the stored pressure of level 8's odd layout, whose gradient
pairs to zero with a divergence-free test field. -/
theorem weakEigenResidual :
    WeakEigenResidual Ubar lambdaBar vbarH1 (eigenResidual vbar qbar lambdaBar) := by
  intro φ hφ
  obtain ⟨hUc, hU1, hUdiv, hUD⟩ := classical_Ubar
  have hv := decayingFieldBounds_vbar
  have hφ2 : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  -- The density at `μ = 0` is the pairing of `𝓛^U v̄` with `φ`.
  obtain ⟨hint0, hI0⟩ := integral_weakEigenDensity_eq_integral_inner_profileAdjoint hUc hU1
    hUdiv hUD hv.continuous (fun _ hx ↦ (hv.contDiffAt hx).of_le (by simp))
    (fun _ hx ↦ divergence_vbar hx) hv.locallyIntegrable_partialDeriv representative_vbarH1_ae
    gradientRepresentative_vbarH1_partialDeriv_ae hφ.1 hφ.2.1
  have hL := hv.integral_inner_profileAdjoint divergence_vbar hUc hU1 hUdiv hUD hφ.1 hφ.2.1
  -- The shift of the eigenvalue.
  have hshift : weakEigenDensity Ubar (-lambdaBar) vbarH1 φ = fun x ↦
      weakEigenDensity Ubar 0 vbarH1 φ x +
        -lambdaBar * ⟪Stationary.representative vbarH1 x, φ x⟫ :=
    funext fun x ↦ by
      have h := weakEigenDensity_add_eigenvalue Ubar 0 (-lambdaBar) vbarH1 φ x
      rwa [zero_add] at h
  have hpairI : Integrable (fun x ↦ ⟪Stationary.representative vbarH1 x, φ x⟫) volume :=
    integrable_inner_of_memLp_two (Stationary.memLp_representative vbarH1) hφ2
  have hpair : ∫ x, ⟪Stationary.representative vbarH1 x, φ x⟫ = ∫ x, ⟪vbar x, φ x⟫ :=
    integral_congr_ae (by
      filter_upwards [representative_vbarH1_ae] with x hx
      rw [hx])
  -- The pressure term: `q̄` is a constant times the stored pressure of the odd layout.
  obtain ⟨P, hP, hPq⟩ : ∃ P : FiniteRank.OddCoefficients 300 150, 0 < P.scale ∧
      Data.Eigenpair.field.oddPressure = P.cartesianPressure :=
    ⟨⟨(binary64DyadicValue Data.Eigenpair.field.scale : ℚ), fun _ _ ↦ 0, fun _ _ ↦ 0,
      fun m l ↦ (Data.value Data.Eigenpair.field.p m l : ℚ)⟩, rawEigenfunction_scale_pos, rfl⟩
  have hq : qbar = (-rawNorm⁻¹) • P.cartesianPressure := by
    rw [← hPq]
    exact funext fun y ↦ by rw [qbar, Pi.smul_apply, smul_eq_mul, neg_mul]
  have hq0 : ∫ x, ⟪gradient qbar x, φ x⟫ = 0 := by
    have h := integral_inner_gradient_eq_zero
      ((P.memLp_two_cartesianPressure hP).locallyIntegrable (by norm_num))
      (P.hasWeakDerivativeOn_cartesianPressure hP)
      (fun i ↦ (P.memLp_two_partialDeriv_cartesianPressure hP i).locallyIntegrable
        (by norm_num)) hφ
    have e : (fun x ↦ ⟪gradient qbar x, φ x⟫) =
        fun x ↦ -rawNorm⁻¹ * ⟪gradient P.cartesianPressure x, φ x⟫ := by
      funext x
      rw [hq, NavierStokes.gradient_const_smul_field, Pi.smul_apply, real_inner_smul_left]
    rw [e, integral_const_mul, h, mul_zero]
  -- The pairing of the residual with `φ`.
  have hLint : Integrable (fun x ↦ ⟪stationaryVelocityLinearization Ubar vbar x, φ x⟫) volume :=
    integrable_inner_of_memLp_two (hv.memLp_two_stationaryVelocityLinearization
      (profile.baseFieldBounds profile_scale_pos)) hφ2
  have hvint : Integrable (fun x ↦ ⟪vbar x, φ x⟫) volume :=
    integrable_inner_of_memLp_two memLp_vbar hφ2
  have hqint : Integrable (fun x ↦ ⟪gradient qbar x, φ x⟫) volume :=
    integrable_inner_of_memLp_two memLp_gradient_qbar hφ2
  have hres : ∫ x, ⟪eigenResidual vbar qbar lambdaBar x, φ x⟫ =
      (∫ x, ⟪stationaryVelocityLinearization Ubar vbar x, φ x⟫) -
        lambdaBar * ∫ x, ⟪vbar x, φ x⟫ := by
    have hpt : (fun x ↦ ⟪eigenResidual vbar qbar lambdaBar x, φ x⟫) = fun x ↦
        ⟪stationaryVelocityLinearization Ubar vbar x, φ x⟫ - lambdaBar * ⟪vbar x, φ x⟫ +
          ⟪gradient qbar x, φ x⟫ := by
      funext x
      simp only [eigenResidual, linearizedVelocityResidual, inner_add_left, inner_sub_left,
        real_inner_smul_left]
    have hI : Integrable (fun x ↦ ⟪stationaryVelocityLinearization Ubar vbar x, φ x⟫ -
        lambdaBar * ⟪vbar x, φ x⟫) volume := hLint.sub (hvint.const_mul lambdaBar)
    rw [hpt, integral_add hI hqint, integral_sub hLint (hvint.const_mul lambdaBar),
      integral_const_mul, hq0, add_zero]
  -- The two parts of the statement.
  have hi : Integrable (weakEigenDensity Ubar (-lambdaBar) vbarH1 φ) := by
    rw [hshift]
    exact hint0.add (hpairI.const_mul _)
  refine ⟨hi, ?_⟩
  rw [hshift]
  refine (integral_add hint0 (hpairI.const_mul _)).trans ?_
  rw [integral_const_mul, hI0, hL, hpair, hres]
  ring

/-- The right side `(𝓛^U - λ̄) φ_j^v` of the equation of `φ_j^v`, in `L²(ℝ³)³`. -/
def fOddL2 (j : Fin 25) : M :=
  Selfsimilar.massField (linearizedVelocityResidual Ubar (phiOdd j) lambdaBar)
    (memLp_two_linearizedVelocityResidual (profile.baseFieldBounds profile_scale_pos)
      (decayingFieldBounds_phiOdd j) lambdaBar)

/-- **The equations of the fields `φ_j^v`, tested with the class** ((4.45), p. 38): for every
smooth compactly supported divergence-free odd field `t` that is orthogonal to `v̄`,

`⟨φ_j^v, (𝓛^U)* t⟩ - λ̄ ⟨φ_j^v, t⟩ = ⟨(𝓛^U - λ̄) φ_j^v, t⟩`.

This is the hypothesis `h445` of `Eigenpair.Fields.exists_eigenpairPerturbation`, with
`(𝓛^U - λ̄) φ_j^v` in the place of `Q ψ̄_j^v + r_j^v`. It holds for every smooth compactly supported
`t`: the symmetry, the divergence and the orthogonality of `t` are not used.

The first term is `∫ (𝓛^U φ_j^v)·t` by `DecayingFieldBounds.integral_inner_profileAdjoint`, and
the two pairings of classes are integrals of the functions that represent them. -/
theorem inner_fOddL2 (j : Fin 25) (t : Eigenpair.TestField vbarH1) :
    (∫ x, ⟪Stationary.representative (phiOddH1 j) x, profileAdjoint Ubar t.φ x⟫) -
      lambdaBar * ⟪Stationary.massCLM (phiOddH1 j), Stationary.massCLM t.toH1⟫ =
        ⟪fOddL2 j, Stationary.massCLM t.toH1⟫ := by
  obtain ⟨hUc, hU1, hUdiv, hUD⟩ := classical_Ubar
  have hv := decayingFieldBounds_phiOdd j
  have hφ2 : MemLp t.φ 2 volume :=
    t.solenoidal.1.continuous.memLp_of_hasCompactSupport t.solenoidal.2.1
  have hrep := Stationary.representative_testFieldH1_ae t.solenoidal.1 t.solenoidal.2.1
  -- The pairing with the adjoint.
  have h1 : ∫ x, ⟪Stationary.representative (phiOddH1 j) x, profileAdjoint Ubar t.φ x⟫ =
      ∫ x, ⟪stationaryVelocityLinearization Ubar (phiOdd j) x, t.φ x⟫ :=
    (integral_congr_ae (by
      filter_upwards [representative_phiOddH1_ae j] with x hx
      rw [hx])).trans (hv.integral_inner_profileAdjoint (divergence_phiOdd j) hUc hU1 hUdiv hUD
        t.solenoidal.1 t.solenoidal.2.1)
  -- The two pairings of classes.
  have h2 : ⟪Stationary.massCLM (phiOddH1 j), Stationary.massCLM t.toH1⟫ =
      ∫ x, ⟪phiOdd j x, t.φ x⟫ :=
    Stationary.inner_massCLM_eq_integral (memLp_two_phiOdd j) hφ2 (representative_phiOddH1_ae j)
      hrep
  have h3 : ⟪fOddL2 j, Stationary.massCLM t.toH1⟫ =
      ∫ x, ⟪linearizedVelocityResidual Ubar (phiOdd j) lambdaBar x, t.φ x⟫ :=
    Selfsimilar.inner_massField_massCLM (memLp_two_linearizedVelocityResidual
      (profile.baseFieldBounds profile_scale_pos) (decayingFieldBounds_phiOdd j) lambdaBar)
      t.toH1 hφ2 hrep
  have hpt : (fun x ↦ ⟪linearizedVelocityResidual Ubar (phiOdd j) lambdaBar x, t.φ x⟫) =
      fun x ↦ ⟪stationaryVelocityLinearization Ubar (phiOdd j) x, t.φ x⟫ -
        lambdaBar * ⟪phiOdd j x, t.φ x⟫ := by
    funext x
    simp only [linearizedVelocityResidual, inner_sub_left, real_inner_smul_left]
  rw [h1, h2, h3, hpt, integral_sub (integrable_inner_of_memLp_two
    (hv.memLp_two_stationaryVelocityLinearization (profile.baseFieldBounds profile_scale_pos))
    hφ2) ((integrable_inner_of_memLp_two (memLp_two_phiOdd j) hφ2).const_mul lambdaBar),
    integral_const_mul]

/-- **The field `h₀` of (4.49) in the sense of distributions** (p. 39): for the `L^∞` class `b`
of `Ū` and every smooth compactly supported divergence-free `φ`,

`∫ ∇φ : ∇v̄ + ∫ ((Ū·∇)φ + (φ·∇)Ū)·v̄ + ½ ∫ (ξ·∇v̄)·φ = ∫ h₀·φ`,
`h₀ = ½ ξ·∇v̄ - Δv̄ - (Ū·∇)v̄ + (∇Ū)ᵀ v̄`.

This is the hypothesis `h449` of `Eigenpair.Fields.exists_eigenpairPerturbation`, which asks it for
the odd test fields only. It is `gradientForm_add_convectionForm_add_testedDrift_eq_integral` for
`Ū` and `v̄`: `Ū` is continuous, `C¹` and divergence free away from the origin, and `v̄` is a
decaying field whose element of `H¹` has the classical derivatives as weak gradient. -/
theorem weakForm_vbar_eq_inner_h0 (b : Fin 3 → DerivLp 3 ∞ Set.univ)
    (hb : ∀ i, (b i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ Ubar x i) (φ : ℝ^3 → ℝ^3)
    (hφ : IsSolenoidalTestField φ) :
    Selfsimilar.gradientForm (Stationary.testFieldH1 φ hφ.1 hφ.2.1) vbarH1 +
      Selfsimilar.convectionForm b (Stationary.testFieldH1 φ hφ.1 hφ.2.1) vbarH1 +
      1 / 2 * Selfsimilar.testedDrift hφ.1.continuous hφ.2.1 vbarH1 =
        ⟪Selfsimilar.massField h0 memLp_two_h0,
          Stationary.massCLM (Stationary.testFieldH1 φ hφ.1 hφ.2.1)⟫ := by
  obtain ⟨hUc, hU1, hUdiv, hUD⟩ := classical_Ubar
  have hv := decayingFieldBounds_vbar
  have h := gradientForm_add_convectionForm_add_testedDrift_eq_integral b hb hUc hU1 hUdiv hUD
    hv.continuous (fun _ hx ↦ hv.contDiffAt hx) hv.locallyIntegrable_partialDeriv
    hv.locallyIntegrable_partialDeriv_partialDeriv representative_vbarH1_ae
    gradientRepresentative_vbarH1_partialDeriv_ae hφ
  exact h.trans (Selfsimilar.inner_massField_massCLM memLp_two_h0 _
    (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1)
    (Stationary.representative_testFieldH1_ae hφ.1 hφ.2.1)).symm

end NavierStokes.Nonuniqueness.Exact.November
