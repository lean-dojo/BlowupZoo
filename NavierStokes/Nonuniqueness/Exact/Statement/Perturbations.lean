/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Statement.ApproximateSolution
public import PDE.Fluid.NavierStokes.Nonuniqueness.EigenPerturbation
public import PDE.Fluid.NavierStokes.Nonuniqueness.ProfileExhaustion
public import PDE.Fluid.NavierStokes.Nonuniqueness.WeakEquationsAdd

/-!
# Propositions 1 and 2 of Hou, Wang and Yang: the statements

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, p. 6. The two propositions read:

> **Proposition 1 (Exact self-similar profile)** If Assumptions 1 and 6 hold, then there exists
> a `U` satisfying the following equation in the distributional sense:
> `-½ U - ½ ξ·∇U - ΔU + Π(Ū·∇U + U·∇Ū + U·∇U) = -Π E_U`, `div U = 0` (1.16), so that
> `Ũ = Ū + U` (1.17) solves the first and third equations of (1.12). Moreover, the perturbation
> `U ∈ H¹` satisfies `‖U‖_{L²} ≲ ε_U`.
>
> **Proposition 2 (Exact unstable eigenpair)** If Assumptions 1, 6, and 7 hold, then there
> exists `(λ, v)` satisfying the following equation in the distributional sense:
> `-½ v - ½ ξ·∇v - Δv + Π(Ũ·∇v + U·∇v̄ + v·∇Ũ + v̄·∇U) = λ̄ v + λ v̄ + λ v - Π E_v`,
> `div v = 0` (1.18). Here, `Ũ = Ū + U` is the solution stated in Proposition 1. Hence,
> `(λ̃, ṽ) = (λ̄ + λ, v̄ + v)` is an eigenpair of the linearized operator and solves the second and
> fourth equations of (1.12). Additionally, `v ∈ H¹` satisfies the orthogonality condition
> `⟨v, v̄⟩ = 0`, and the following estimate holds for `(v, λ)`: `‖v‖_{L²} + |λ| ≲ ε_v + ε_U`.
> Therefore, `ṽ` is nontrivial, and the eigenvalue `λ̃` is strictly negative.

## Motivation

What do the two computer-assisted propositions assert, in a form that the proof of Theorem 2 can
use and that the proofs of Sections 3 and 4 can aim at? The sentences "so that", "Hence" and
"Therefore" are small arguments of their own, and we want Lean to check them once, for every
tuple, before any number is computed.

## The idea

The perturbations `U` and `v` lie in `H¹(ℝ³)³`, and the equations are tested with smooth
compactly supported divergence-free fields, which removes the Leray projection `Π` and the
pressures. This is the weak form that PDEAtlas uses for (1.12) (`WeakProfileEquation`,
`WeakEigenEquation`), so one weak form serves the whole proof.

* (1.16) is `ProfilePerturbationEquation`. Its density pairs `U` with the formal adjoint of the
  linearization at `Ū` (`profileAdjoint`) and subtracts the quadratic flux `U·(Dφ U)`. This is what
  the weak profile density gains when `Ū` is replaced by `Ū + U`, an identity at each point
  (`weakProfileDensity_add`). So, if `Ū` satisfies its own equation weakly with the residual
  `E_U` (`WeakProfileResidual`), the sum `Ũ = Ū + U` satisfies the weak profile equation: this is
  "so that" (`ProfilePerturbationEquation.weakProfileEquation`).
* (1.18) is `EigenpairPerturbationEquation`. Its density collects the terms of the weak eigenvalue
  density of `(λ̄ + λ, v̄ + v)` at `Ũ` that are not in the residual equation of `v̄`
  (`WeakEigenResidual`). Adding the two gives the eigenvalue equation: this is "Hence"
  (`EigenpairPerturbationEquation.weakEigenEquation`).
* "Therefore": `⟨ṽ, v̄⟩ = ⟨v̄, v̄⟩ + ⟨v, v̄⟩ = 1`, so `ṽ ≠ 0` (`EigenpairPerturbation.ne_zero`). And
  `λ̃ = λ̄ + λ ≤ λ̄ + C (ε_v + ε_U)`, which is negative as soon as the bound is below `-λ̄`
  (`EigenpairPerturbation.eigenvalue_neg`). The paper's "Therefore" is this comparison of numbers.

## Main results

* `ProfilePerturbation`, `EigenpairPerturbation` (**all** tuples): the conclusions of the two
  propositions for a perturbation `U`, respectively `(λ, v)`, with the constant `C` of "`≲`"
  explicit.
* `ProfilePerturbationEquation.weakProfileEquation` (**all**): (1.17), the profile equation of
  `Ū + U`.
* `EigenpairPerturbationEquation.weakEigenEquation` (**all**): the eigenvalue equation of
  `(λ̄ + λ, v̄ + v)`.
* `EigenpairPerturbation.ne_zero`, `EigenpairPerturbation.eigenvalue_neg` (**all**): the last
  sentence.
* `EigenpairPerturbation.exists_unstable` (**all**): the unstable eigenvalue in the form that
  Section 2.2 takes (`UnstableProfile.unstable`).

## Readings

* "`≲`" hides a constant. For fixed data a statement with some constant is empty, so the
  structures carry the constant `C`, and the proofs of Sections 4.3 and 4.4 name it.
* "In the distributional sense" is read as tested with divergence-free fields, as in
  Theorem 2's "weak solution". The form with a pressure, tested with all fields, follows by the
  identification of the pressure and is proved with the regularity of the profile.
* `v̄` enters as an element of `H¹(ℝ³)³`. Assumption 1 does not give this; it is the first
  clause of `ApproximateSolution.Supplement`.
* `‖·‖_{L²}` and `⟨·, ·⟩` are those of `L²(ℝ³)³`, through `Stationary.massCLM`.

## Relations

Uses `profileAdjoint`, `weakProfileDensity_add` and `weakEigenDensity_add_representative` of
PDEAtlas, and `weakEigenDensity_add_ae`, `weakEigenDensity_add_eigenvalue` (staged for it).
`weakProfileResidual_zero_iff` and `weakEigenResidual_zero_iff` say that the residual equations
with zero residual are `WeakProfileEquation` and `WeakEigenEquation`. The existing statement
`NavierStokes.Nonuniqueness.HasUnstableCorrection` of this level has the conclusions of Proposition
1 in the split form of its own proof. The proofs of the two propositions (Sections 3 and 4 of the
paper) produce `ProfilePerturbation` and `EigenpairPerturbation`, and Theorem 2 consumes them.

## What stays open

The propositions themselves: no `U` and no `(λ, v)` is constructed here. And the two residual
equations are hypotheses. For a candidate of the level's representation the first one is
`CandidateCoefficients.integral_weakProfileDensity_cartesianVelocity`; in general they follow
from the equations of `ApproximateSolution` away from the origin once the fields and the pressures
are locally integrable enough to integrate by parts across the origin.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-! ### The weak forms of the two equations of Assumption 1 -/

/-- **The first equation of Assumption 1, weakly.** For every smooth compactly supported
divergence-free `φ`, the weak profile density of `Ū` integrates to `⟨E_U, φ⟩`. This is
`-½ Ū - ½ ξ·∇Ū + Ū·∇Ū - ΔŪ + ∇P̄ = E_U` tested with `φ`, after the integrations by parts that
remove the derivatives of `Ū` and the pressure. -/
def WeakProfileResidual (Ubar EU : ℝ^3 → ℝ^3) : Prop :=
  ∀ φ : ℝ^3 → ℝ^3, IsSolenoidalTestField φ →
    Integrable (weakProfileDensity Ubar φ) ∧
      ∫ x, weakProfileDensity Ubar φ x = ∫ x, ⟪EU x, φ x⟫

/-- With zero residual, the weak residual equation of the profile is the weak profile
equation. -/
theorem weakProfileResidual_zero_iff {U : ℝ^3 → ℝ^3} :
    WeakProfileResidual U 0 ↔ WeakProfileEquation U := by
  simp [WeakProfileResidual, WeakProfileEquation]

/-- **The second equation of Assumption 1, weakly.** For every smooth compactly supported
divergence-free `φ`, the weak eigenvalue density of `v̄ ∈ H¹` at the profile `Ū`, with
`μ = -λ̄`, integrates to `⟨E_v, φ⟩`. This is
`-½ v̄ - ½ ξ·∇v̄ + Ū·∇v̄ + v̄·∇Ū + ∇q̄ - Δv̄ = λ̄ v̄ + E_v` tested with `φ`. -/
def WeakEigenResidual (Ubar : ℝ^3 → ℝ^3) (lambdabar : ℝ) (vbar : H) (Ev : ℝ^3 → ℝ^3) : Prop :=
  ∀ φ : ℝ^3 → ℝ^3, IsSolenoidalTestField φ →
    Integrable (weakEigenDensity Ubar (-lambdabar) vbar φ) ∧
      ∫ x, weakEigenDensity Ubar (-lambdabar) vbar φ x = ∫ x, ⟪Ev x, φ x⟫

/-- With zero residual, the weak residual equation of the eigenpair is the weak eigenvalue
equation with `μ = -λ̄`. -/
theorem weakEigenResidual_zero_iff {U : ℝ^3 → ℝ^3} {lam : ℝ} {v : H} :
    WeakEigenResidual U lam v 0 ↔ WeakEigenEquation U (-lam) v := by
  simp [WeakEigenResidual, WeakEigenEquation]

/-! ### Proposition 1 -/

/-- The density of (1.16) tested with `φ`: `U·(φ + ½ Dφ ξ - Δφ - (Dφ)ᵀ Ū - Dφ Ū) - U·(Dφ U)`,
the weak form of `-½ U - ½ ξ·∇U - ΔU + Ū·∇U + U·∇Ū + U·∇U` with every derivative moved to `φ`.
The first factor is `profileAdjoint Ū φ`, the formal adjoint of the linearization at `Ū`. -/
def profilePerturbationDensity (Ubar U φ : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ :=
  ⟪U x, profileAdjoint Ubar φ x⟫ - ⟪U x, fderiv ℝ φ x (U x)⟫

/-- **Equation (1.16)** for the perturbation `U`, tested with every smooth compactly supported
divergence-free `φ`:
`-½ U - ½ ξ·∇U - ΔU + Π(Ū·∇U + U·∇Ū + U·∇U) = -Π E_U`. -/
def ProfilePerturbationEquation (Ubar EU U : ℝ^3 → ℝ^3) : Prop :=
  ∀ φ : ℝ^3 → ℝ^3, IsSolenoidalTestField φ →
    Integrable (profilePerturbationDensity Ubar U φ) ∧
      ∫ x, profilePerturbationDensity Ubar U φ x = -∫ x, ⟪EU x, φ x⟫

/-- **"so that `Ũ = Ū + U` (1.17) solves the first […] equation of (1.12)".** If `Ū` satisfies
its equation weakly with the residual `E_U`, and `U` satisfies (1.16), then `Ū + U` is a weak
solution of the profile equation. The density of the sum is the sum of the two densities at
every point, and the two residual terms cancel. -/
theorem ProfilePerturbationEquation.weakProfileEquation {Ubar EU U : ℝ^3 → ℝ^3}
    (h : ProfilePerturbationEquation Ubar EU U)
    (hres : WeakProfileResidual Ubar EU) : WeakProfileEquation (Ubar + U) := fun φ hφ ↦ by
  obtain ⟨h1, h2⟩ := hres φ hφ
  obtain ⟨h3, h4⟩ := h φ hφ
  have hfun : weakProfileDensity (Ubar + U) φ =
      fun x ↦ weakProfileDensity Ubar φ x + profilePerturbationDensity Ubar U φ x :=
    funext fun x ↦ (weakProfileDensity_add Ubar U φ x).trans (add_sub_assoc _ _ _)
  rw [hfun]
  exact ⟨h1.add h3, by rw [integral_add h1 h3, h2, h4, add_neg_cancel]⟩

/-- **The conclusion of Proposition 1** (p. 6) for a perturbation `U ∈ H¹(ℝ³)³`, with the
constant `C` of "`‖U‖_{L²} ≲ ε_U`" explicit: `div U = 0`, the equation (1.16), and
`‖U‖_{L²} ⩽ C ε_U`. Proposition 1 says that, under Assumptions 1 and 6, such a `U` exists. -/
structure ProfilePerturbation (Ubar EU : ℝ^3 → ℝ^3) (epsU C : ℝ) (U : H) : Prop where
  /-- "`div U = 0`". -/
  divergenceFree : Stationary.divergenceCLM U = 0
  /-- "(1.16)", tested with divergence-free fields. -/
  profilePerturbationEquation : ProfilePerturbationEquation Ubar EU (Stationary.representative U)
  /-- "`‖U‖_{L²} ≲ ε_U`", with the constant `C`. -/
  norm_le : ‖Stationary.massCLM U‖ ≤ C * epsU

/-- **(1.17)**: with the perturbation of Proposition 1, `Ũ = Ū + U` solves the first equation of
(1.12) weakly, as soon as `Ū` satisfies its own equation weakly with the residual `E_U`. -/
theorem ProfilePerturbation.weakProfileEquation {Ubar EU : ℝ^3 → ℝ^3} {epsU C : ℝ} {U : H}
    (h : ProfilePerturbation Ubar EU epsU C U) (hres : WeakProfileResidual Ubar EU) :
    WeakProfileEquation (Ubar + Stationary.representative U) :=
  h.profilePerturbationEquation.weakProfileEquation hres

/-- With the perturbation of Proposition 1, `Ũ = Ū + U` solves the third equation of (1.12):
it is divergence-free in the sense of distributions, because `Ū` and `U` are. -/
theorem ProfilePerturbation.divergenceFree_profile {Ubar EU : ℝ^3 → ℝ^3} {epsU C : ℝ} {U : H}
    (h : ProfilePerturbation Ubar EU epsU C U)
    (hdiv : IncompressibleFlow.DistributionallyDivergenceFree Ubar) :
    IncompressibleFlow.DistributionallyDivergenceFree (Ubar + Stationary.representative U) :=
  hdiv.add (Stationary.distributionallyDivergenceFree_representative h.divergenceFree)

/-! ### Proposition 2 -/

/-- The density of (1.18) tested with `φ`. The first term has every term of (1.18) that
carries `v`: it is the weak eigenvalue density of `v` at the profile `Ũ = Ū + U` with
`μ = -(λ̄ + λ)`. The next three are `U·∇v̄ + v̄·∇U` with the derivative of `U` moved to `v̄ ⊗ φ`,
and the last is `-λ v̄`. -/
def eigenPerturbationDensity (Ubar : ℝ^3 → ℝ^3) (U : H) (lambdabar lam : ℝ) (vbar v : H)
    (φ : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ :=
  weakEigenDensity (Ubar + Stationary.representative U) (-(lambdabar + lam)) v φ x +
    (∑ i, ∑ j, Stationary.representative U x j * Stationary.gradientRepresentative vbar x i j *
      φ x i) -
    (∑ j, Stationary.gradientRepresentative vbar x j j) * ⟪Stationary.representative U x, φ x⟫ -
    ⟪Stationary.representative U x, fderiv ℝ φ x (Stationary.representative vbar x)⟫ -
    lam * ⟪Stationary.representative vbar x, φ x⟫

/-- **Equation (1.18)** for the perturbation `(λ, v)`, tested with every smooth compactly
supported divergence-free `φ`:
`-½ v - ½ ξ·∇v - Δv + Π(Ũ·∇v + U·∇v̄ + v·∇Ũ + v̄·∇U) = λ̄ v + λ v̄ + λ v - Π E_v`,
with `Ũ = Ū + U`. -/
def EigenpairPerturbationEquation (Ubar : ℝ^3 → ℝ^3) (U : H) (lambdabar lam : ℝ) (vbar v : H)
    (Ev : ℝ^3 → ℝ^3) :
    Prop :=
  ∀ φ : ℝ^3 → ℝ^3, IsSolenoidalTestField φ →
    Integrable (eigenPerturbationDensity Ubar U lambdabar lam vbar v φ) ∧
      ∫ x, eigenPerturbationDensity Ubar U lambdabar lam vbar v φ x = -∫ x, ⟪Ev x, φ x⟫

/-- **"Hence, `(λ̃, ṽ) = (λ̄ + λ, v̄ + v)` is an eigenpair of the linearized operator and solves
the second […] equation of (1.12)".** If `v̄` satisfies its equation weakly with the residual
`E_v`, and `(λ, v)` satisfies (1.18), then `v̄ + v` is a weak eigenfunction of the linearization
at `Ũ = Ū + U` with `μ = -(λ̄ + λ)`. The eigenvalue density is additive in the eigenfunction and
affine in the profile and in the eigenvalue, so it is the sum of the densities of the two
equations, and the two residual terms cancel. -/
theorem EigenpairPerturbationEquation.weakEigenEquation {Ubar : ℝ^3 → ℝ^3} {U : H}
    {lambdabar lam : ℝ} {vbar v : H} {Ev : ℝ^3 → ℝ^3}
    (h : EigenpairPerturbationEquation Ubar U lambdabar lam vbar v Ev)
    (hres : WeakEigenResidual Ubar lambdabar vbar Ev) :
    WeakEigenEquation (Ubar + Stationary.representative U) (-(lambdabar + lam)) (vbar + v) :=
  fun φ hφ ↦ by
  obtain ⟨h1, h2⟩ := hres φ hφ
  obtain ⟨h3, h4⟩ := h φ hφ
  have hae : weakEigenDensity (Ubar + Stationary.representative U) (-(lambdabar + lam))
      (vbar + v) φ =ᵐ[volume] fun x ↦ weakEigenDensity Ubar (-lambdabar) vbar φ x +
        eigenPerturbationDensity Ubar U lambdabar lam vbar v φ x := by
    filter_upwards [weakEigenDensity_add_ae (Ubar + Stationary.representative U)
      (-(lambdabar + lam)) vbar v φ] with x hx
    -- The density of `v̄` at `Ũ`: change the profile, then the eigenvalue.
    have e1 := weakEigenDensity_add_representative Ubar U (-(lambdabar + lam)) vbar φ x
    have e2 := weakEigenDensity_add_eigenvalue Ubar (-lambdabar) (-lam) vbar φ x
    rw [← neg_add] at e2
    rw [hx, e1, e2]
    simp only [eigenPerturbationDensity]
    ring
  exact ⟨(h1.add h3).congr hae.symm,
    by rw [integral_congr_ae hae, integral_add h1 h3, h2, h4, add_neg_cancel]⟩

/-- **The conclusion of Proposition 2** (p. 6) for a perturbation `(λ, v)` with `v ∈ H¹(ℝ³)³`,
with the constant `C` of "`‖v‖_{L²} + |λ| ≲ ε_v + ε_U`" explicit: `div v = 0`, the equation
(1.18), `⟨v, v̄⟩ = 0`, and `‖v‖_{L²} + |λ| ⩽ C (ε_v + ε_U)`. Here `U` is the perturbation of
Proposition 1, and `v̄` is an element of `H¹`. Proposition 2 says that, under Assumptions 1, 6
and 7, such a `(λ, v)` exists. -/
structure EigenpairPerturbation (Ubar : ℝ^3 → ℝ^3) (U : H) (lambdabar : ℝ) (vbar : H)
    (Ev : ℝ^3 → ℝ^3) (epsU epsv C : ℝ) (lam : ℝ) (v : H) : Prop where
  /-- "`div v = 0`". -/
  divergenceFree : Stationary.divergenceCLM v = 0
  /-- "(1.18)", tested with divergence-free fields. -/
  eigenpairPerturbationEquation : EigenpairPerturbationEquation Ubar U lambdabar lam vbar v Ev
  /-- "the orthogonality condition `⟨v, v̄⟩ = 0`", in `L²(ℝ³)³`. -/
  orthogonal : ⟪Stationary.massCLM v, Stationary.massCLM vbar⟫ = 0
  /-- "`‖v‖_{L²} + |λ| ≲ ε_v + ε_U`", with the constant `C`. -/
  norm_add_abs_le : ‖Stationary.massCLM v‖ + |lam| ≤ C * (epsv + epsU)

namespace EigenpairPerturbation

variable {Ubar : ℝ^3 → ℝ^3} {U : H} {lambdabar : ℝ} {vbar : H} {Ev : ℝ^3 → ℝ^3}
  {epsU epsv C lam : ℝ} {v : H}

/-- **"Hence, `(λ̃, ṽ) = (λ̄ + λ, v̄ + v)` is an eigenpair"**: with the perturbation of
Proposition 2, `ṽ = v̄ + v` is a weak eigenfunction of the linearization at `Ũ = Ū + U` with
`μ = -λ̃ = -(λ̄ + λ)`, as soon as `v̄` satisfies its own equation weakly with the residual
`E_v`. -/
theorem weakEigenEquation (h : EigenpairPerturbation Ubar U lambdabar vbar Ev epsU epsv C lam v)
    (hres : WeakEigenResidual Ubar lambdabar vbar Ev) :
    WeakEigenEquation (Ubar + Stationary.representative U) (-(lambdabar + lam)) (vbar + v) :=
  h.eigenpairPerturbationEquation.weakEigenEquation hres

/-- With the perturbation of Proposition 2, `ṽ = v̄ + v` solves the fourth equation of (1.12):
`div ṽ = 0`, because `div v̄ = 0` and `div v = 0`. -/
theorem divergenceFree_eigenfunction
    (h : EigenpairPerturbation Ubar U lambdabar vbar Ev epsU epsv C lam v)
    (hdiv : Stationary.divergenceCLM vbar = 0) : Stationary.divergenceCLM (vbar + v) = 0 := by
  rw [map_add, hdiv, h.divergenceFree, add_zero]

/-- **"Therefore, `ṽ` is nontrivial"**: if `‖v̄‖_{L²} = 1`, then `ṽ = v̄ + v ≠ 0`. By the
orthogonality `⟨v, v̄⟩ = 0`, `⟨ṽ, v̄⟩ = ⟨v̄, v̄⟩ = 1`. -/
theorem ne_zero (h : EigenpairPerturbation Ubar U lambdabar vbar Ev epsU epsv C lam v)
    (hnorm : ‖Stationary.massCLM vbar‖ = 1) : vbar + v ≠ 0 := fun h0 ↦ by
  have h1 : ⟪Stationary.massCLM (vbar + v), Stationary.massCLM vbar⟫ = 1 := by
    rw [map_add, inner_add_left, h.orthogonal, add_zero, real_inner_self_eq_norm_sq, hnorm,
      one_pow]
  rw [h0, map_zero, inner_zero_left] at h1
  exact zero_ne_one h1

/-- **"and the eigenvalue `λ̃` is strictly negative"**: if the bound `C (ε_v + ε_U)` of
Proposition 2 is below `-λ̄`, then `λ̃ = λ̄ + λ < 0`. This comparison of two numbers is what the
paper's "Therefore" rests on. -/
theorem eigenvalue_neg (h : EigenpairPerturbation Ubar U lambdabar vbar Ev epsU epsv C lam v)
    (hsmall : C * (epsv + epsU) < -lambdabar) : lambdabar + lam < 0 := by
  have h1 := h.norm_add_abs_le
  have h2 := norm_nonneg (Stationary.massCLM v)
  have h3 := le_abs_self lam
  linarith

/-- **The unstable eigenvalue that Section 2.2 takes.** With the perturbation of
Proposition 2, a normalized `v̄` that is divergence-free and satisfies its equation weakly, and
the bound of the proposition below `-λ̄`: the linearization at `Ũ = Ū + U` has the weak
eigenvalue `μ = -λ̃ > 0` with a nonzero divergence-free eigenfunction in `H¹`. This is the
field `unstable` of `Exact.UnstableProfile`, for the profile `Ũ` as an almost everywhere
class. -/
theorem exists_unstable (h : EigenpairPerturbation Ubar U lambdabar vbar Ev epsU epsv C lam v)
    (hres : WeakEigenResidual Ubar lambdabar vbar Ev) (hdiv : Stationary.divergenceCLM vbar = 0)
    (hnorm : ‖Stationary.massCLM vbar‖ = 1) (hsmall : C * (epsv + epsU) < -lambdabar) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ w : H, w ≠ 0 ∧ Stationary.divergenceCLM w = 0 ∧
      WeakEigenEquation (Ubar + Stationary.representative U) μ w :=
  ⟨-(lambdabar + lam), by linarith [h.eigenvalue_neg hsmall], vbar + v, h.ne_zero hnorm,
    h.divergenceFree_eigenfunction hdiv, h.weakEigenEquation hres⟩

end EigenpairPerturbation

end NavierStokes.Nonuniqueness.Exact
