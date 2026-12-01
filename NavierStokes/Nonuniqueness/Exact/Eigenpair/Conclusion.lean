/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Eigenpair.Bounds
public import PDE.Fluid.NavierStokes.Nonuniqueness.EigenAdjoint
public import PDE.Fluid.NavierStokes.Nonuniqueness.EigenOrthogonalTests
public import PDE.Fluid.NavierStokes.Selfsimilar.GraphWeakFunctional
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.TestFieldPairings
public import PDE.Fluid.NavierStokes.Nonuniqueness.Symmetry.OddTests
public import PDE.Fluid.NavierStokes.Selfsimilar.WeightedRepresenters
public import PDE.Fluid.NavierStokes.Nonuniqueness.Symmetry.EigenTests
import PDE.Analysis.MeasureTheory.Function.LocalL2

/-!
# Proposition 2 of Hou, Wang and Yang from the fields of Section 4.4

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 4.4, p. 42:

> By symmetry, it suffices to consider test functions in the prescribed symmetry class. […]
> the remaining component along `v̄` vanishes by (4.6).

## Motivation

The correction `v₁` satisfies (4.48) tested with the fields of the class: smooth, compactly
supported, divergence-free, odd, and orthogonal to `v̄`. How does (1.18) against every
divergence-free test field follow?

## The idea

Add the equation of `v̄` to (4.48). With `v = v₁ + G^v v₁` and `λ = λ_lin(v) + λ_con`, the sum
is the weak eigenvalue equation of `ṽ = v̄ + v` at the profile `Ũ = Ū + U` with the eigenvalue
`λ̃ = λ̄ + λ`, tested with the fields of the class:

* the equations (4.45) of the `φ̄ⱼ^v` turn the finite-rank term into the terms of `G^v v₁`, so
  that `v₁` is replaced by `v` (`Fields.tested_sum`);
* for a divergence-free `v ∈ H¹` the pairing with the adjoint is the weak eigenvalue density
  of `v` at `Ū` (`integral_weakEigenDensity_eq_integral_inner_profileAdjoint_of_divergenceFree`);
* the terms with `U` are the change of the density under `Ū ↦ Ū + U`
  (`integral_weakEigenDensity_add_representative`).

The class is then enlarged in two steps.

First the direction of `v̄` (`direction`). The equation holds against every odd test field up
to a multiple `c ⟨φ, v̄⟩`. The only term of the equation that is not continuous in the `H¹`
norm of the test field is the drift `∫ (ξ·∇ṽ)·φ`, and the equation expresses it through
continuous terms. So `ṽ` lies in the graph domain of the linearization, where the equation can
be tested with every divergence-free field of `H¹` in the odd class, and `v̄` is one. The same
holds for `v̄` with its own equation. Testing both with `v̄` and moving the drift from `v` to
`v̄` by the dilation identity gives `c = λ_lin(v) + λ_con - λ + ⟨E_v, v̄⟩ = 0`. This is the
paper's "the remaining component along `v̄` vanishes by (4.6)", with no weight on `v̄`.

Then from the odd test fields to all test fields the equation extends by the symmetry of `Ũ`
and `ṽ` (`WeakEigenEquation.of_symmetric_tests`). Subtracting the equation of `v̄` gives
(1.18).

## Main results

* `EigenpairPerturbationEquation.of_weakEigenEquation` (all fields): (1.18) from the weak eigenvalue
  equation of `(λ̄ + λ, v̄ + v)` at `Ū + U` and the residual equation of `v̄`.
* `Fields.tested_sum` (all fields): the finite-rank term absorbed into `v = v₁ + G^v v₁`.
* `Fields.integral_weakEigenDensity_eq_zero_of_tested` (all fields with a classical bounded
  background): the weak eigenvalue equation of `ṽ` tested with a field of the class.
* `exists_graphDomain_of_weakEigenResidual` (all odd divergence-free `v̄` with a residual
  equation): `⟨L v̄, w⟩ - λ̄ ⟨v̄, w⟩ = ⟨E_v, w⟩` for every divergence-free `w ∈ H¹` of the odd
  class.
* `exists_graphDomain_of_eq_mul` (all odd divergence-free fields): a weak eigenvalue equation
  at `Ū + U` up to `c ⟨φ, w₀⟩`, tested with every divergence-free `w ∈ H¹` of the odd class.
* `linearization_apply_eq_inner_h0` (all `v̄`, `h₀` with `h449`, all `w` of the graph domain):
  `⟨L w, v̄⟩ = ⟨h₀, w⟩ + ⟨w, v̄⟩`, that is, (4.49) represents (4.6).
* `direction` (all fields `Ū`, `U`, `v̄`, `h₀`, `E_v` and `v` with the stated properties):
  the equation of `ṽ` against the odd test fields orthogonal to `v̄` gives the equation against
  all odd test fields.
* `Fields.eigenpairPerturbationEquation` (all fields, given the direction of `v̄`): (1.18).
* `Fields.exists_eigenpairPerturbation` (all fields with the stated bounds): Proposition 2 with its
  explicit constant.

## Readings

* The background `Ū` is bounded and continuous, `C¹` and divergence-free off the origin, with
  locally integrable first derivatives. Assumption 1 prints `Ū ∈ C^∞(ℝ³ \ {0}) ∩ H²_loc`
  with decay `|x|⁻¹`, which gives these properties.
* The equations of the `φ̄ⱼ^v`, `L₀ φ̄ⱼ^v = P_v Π (Q ψ̄ⱼ^v + rⱼ^v)`, enter tested with the fields
  of the class (`h445`), where the projection `P_v Π` drops out.
* `E_v` is a square integrable field, and `Fields.Ev` is its class.
* The paper obtains the direction of `v̄` from the definition (4.6) of `λ`, that is by
  testing with `v̄`, which is not compactly supported. `direction` proves it from three
  properties of the data: `‖v̄‖₂ = 1` and `⟨E_v, v̄⟩ = 0` (Assumption 1), and the field `h₀` of
  (4.49) in the sense of distributions, tested with the odd divergence-free test fields
  (`h449`). The functional `λ_lin` is defined by `h₀` as in (4.49); `h449` is what links it to
  (4.6).

## Relations

`Fields.exists_eigenpairPerturbation` is `eigenpairPerturbation_of_correction` with the correction
of `Fields.exists_correction` and (1.18) from `Fields.eigenpairPerturbationEquation` and
`direction`. It produces the structure `EigenpairPerturbation` of `Statement/Perturbations.lean`.
`EigenpairPerturbationEquation.of_weakEigenEquation` is the converse of
`EigenpairPerturbationEquation.weakEigenEquation`. `direction` uses
`integral_weakEigenDensity_eq_mul_of_orthogonal_tests`, the graph domain of PDEAtlas
(`Selfsimilar.DilationTestSpace.exists_linearization_apply_eq_of_weakEigen_eq`,
`linearization_apply_eq_of_adjoint_tests`) and `Symmetry.mem_space_oddSolenoidalTestSpace_iff`.

## What stays open

The hypotheses `h423`, `h450`, `h457`, `h445` and `h449` for given fields.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open SobolevSpace.Inequalities
open PDE.Analysis.Evolution (restrictForm restrictForm_apply)
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 univ)
local notation "Eo" => Selfsimilar.DilationTestSpace.space oddSolenoidalTestSpace
local notation "Go" => Selfsimilar.DilationTestSpace.graphDomain oddSolenoidalTestSpace

/-- **(1.18) from the eigenvalue equation of `(λ̄ + λ, v̄ + v)`.** If `v̄` satisfies its equation
weakly with the residual `E_v`, and `v̄ + v` is a weak eigenfunction of the linearization at
`Ū + U` with `μ = -(λ̄ + λ)`, then `(λ, v)` satisfies (1.18). This is the converse of
`EigenpairPerturbationEquation.weakEigenEquation`: the density of (1.18) is the difference of the
two densities almost everywhere. -/
theorem EigenpairPerturbationEquation.of_weakEigenEquation {Ubar : ℝ^3 → ℝ^3} {U : H}
    {lambdabar lam : ℝ} {vbar v : H} {Ev : ℝ^3 → ℝ^3}
    (hres : WeakEigenResidual Ubar lambdabar vbar Ev)
    (h : WeakEigenEquation (Ubar + Stationary.representative U) (-(lambdabar + lam))
      (vbar + v)) :
    EigenpairPerturbationEquation Ubar U lambdabar lam vbar v Ev := fun φ hφ ↦ by
  obtain ⟨h1, h2⟩ := hres φ hφ
  obtain ⟨h3, h4⟩ := h φ hφ
  have hae : eigenPerturbationDensity Ubar U lambdabar lam vbar v φ =ᵐ[volume] fun x ↦
      weakEigenDensity (Ubar + Stationary.representative U) (-(lambdabar + lam)) (vbar + v) φ x -
        weakEigenDensity Ubar (-lambdabar) vbar φ x := by
    filter_upwards [weakEigenDensity_add_ae (Ubar + Stationary.representative U)
      (-(lambdabar + lam)) vbar v φ] with x hx
    have e1 := weakEigenDensity_add_representative Ubar U (-(lambdabar + lam)) vbar φ x
    have e2 := weakEigenDensity_add_eigenvalue Ubar (-lambdabar) (-lam) vbar φ x
    rw [← neg_add] at e2
    rw [hx, e1, e2]
    simp only [eigenPerturbationDensity]
    ring
  exact ⟨(h3.sub h1).congr hae.symm,
    by rw [integral_congr_ae hae, integral_sub h3 h1, h4, h2, zero_sub]⟩

namespace Eigenpair

/-- The inner product of two square integrable fields is integrable. -/
private theorem integrable_inner_of_memLp {f g : ℝ^3 → ℝ^3} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable (fun x ↦ ⟪f x, g x⟫) volume :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _)

/-- **The equation of `v̄` on the graph domain.** Let `v̄` be odd and divergence-free and
satisfy its equation weakly with the residual `E_v`. Then `v̄` lies in the graph domain of the
linearization at `Ū`, and for every divergence-free `w ∈ H¹(ℝ³)³` of the odd class

`⟨L v̄, w⟩ - λ̄ ⟨v̄, w⟩ = ⟨E_v, w⟩`.

The field `w` need not have compact support. -/
theorem exists_graphDomain_of_weakEigenResidual {Ubar : ℝ^3 → ℝ^3} {vbar : H} {lambdabar : ℝ}
    {Ev : ℝ^3 → ℝ^3} (hEv2 : MemLp Ev 2 volume) (b : Fin 3 → DerivLp 3 ∞ univ)
    (hb : ∀ i, (b i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ Ubar x i)
    (hvbarodd : vbar ∈ oddSectorH1) (hvbardiv : Stationary.divergenceCLM vbar = 0)
    (hres : WeakEigenResidual Ubar lambdabar vbar Ev) :
    ∃ vb : Go, ((vb : Eo) : H) = vbar ∧ ∀ w : Eo,
      oddSolenoidalTestSpace.linearization b vb w +
        -lambdabar * Stationary.massPairing vbar (w : H) =
          ⟪Selfsimilar.massField Ev hEv2, Stationary.massCLM (w : H)⟫ := by
  have hvbE : vbar ∈ Eo :=
    (mem_space_oddSolenoidalTestSpace_iff vbar).mpr ⟨hvbardiv, hvbarodd⟩
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ₀ : StrongDual ℝ Eo, ∀ w : Eo,
      ℓ₀ w = ⟪Selfsimilar.massField Ev hEv2, Stationary.massCLM (w : H)⟫ :=
    ⟨((innerSL ℝ (Selfsimilar.massField Ev hEv2)).comp Stationary.massCLM).comp
      (Submodule.subtypeL Eo), fun _ ↦ rfl⟩
  have hR0 : ∀ χ : oddSolenoidalTestSpace.carrier,
      ∫ x, weakEigenDensity Ubar (-lambdabar) vbar χ x = ℓ₀ (oddSolenoidalTestSpace.point χ) :=
    fun χ ↦ ((hres χ χ.2.1).2).trans ((Selfsimilar.inner_massField_massCLM hEv2
      (oddSolenoidalTestSpace.toH1 χ) (χ.2.1.1.continuous.memLp_of_hasCompactSupport χ.2.1.2.1)
      (Stationary.representative_testFieldH1_ae χ.2.1.1 χ.2.1.2.1)).symm.trans
        (hℓ₀ (oddSolenoidalTestSpace.point χ)).symm)
  obtain ⟨vb, hvb, hR⟩ :=
    oddSolenoidalTestSpace.exists_linearization_apply_eq_of_weakEigen_eq Ubar b hb hvbE hR0
  exact ⟨vb, hvb, fun w ↦ (hR w).trans (hℓ₀ w)⟩

/-- **A weak eigenvalue equation up to a multiple of `w₀`, on the graph domain.** Let `ṽ` be
odd and divergence-free, and let its weak eigenvalue density at the profile `Ū + U` integrate
to `c ⟨φ, w₀⟩` against every odd divergence-free test field `φ`. Then `ṽ` lies in the graph
domain of the linearization at `Ū`, and for every divergence-free `w ∈ H¹(ℝ³)³` of the odd
class

`⟨L ṽ, w⟩ + μ ⟨ṽ, w⟩ + ⟨(U·∇)ṽ + (ṽ·∇)U, w⟩ = c ⟨w, w₀⟩`.

The terms with `U ∈ H¹` are continuous in the `H¹` norm of the test field
(`integral_weakEigenDensity_add_representative`), so they go to the right side. -/
theorem exists_graphDomain_of_eq_mul {Ubar : ℝ^3 → ℝ^3} {U vt w₀ : H} {μ c : ℝ}
    (b : Fin 3 → DerivLp 3 ∞ univ) (hb : ∀ i, (b i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ Ubar x i)
    (hvtodd : vt ∈ oddSectorH1) (hvtdiv : Stationary.divergenceCLM vt = 0)
    (hall : ∀ φ (hφ : IsSolenoidalTestField φ), IsOddAxisymmetric φ →
      ∫ x, weakEigenDensity (Ubar + Stationary.representative U) μ vt φ x =
        c * ⟪Stationary.massCLM (Stationary.testFieldH1 φ hφ.1 hφ.2.1), Stationary.massCLM w₀⟫) :
    ∃ h : Go, ((h : Eo) : H) = vt ∧ ∀ w : Eo,
      oddSolenoidalTestSpace.linearization b h w + μ * Stationary.massPairing vt (w : H) =
        c * ⟪Stationary.massCLM (w : H), Stationary.massCLM w₀⟫ -
          eigenPerturbation U vt (w : H) := by
  have hvtE : vt ∈ Eo := (mem_space_oddSolenoidalTestSpace_iff vt).mpr ⟨hvtdiv, hvtodd⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : StrongDual ℝ Eo, ∀ w : Eo,
      ℓ w = c * ⟪Stationary.massCLM (w : H), Stationary.massCLM w₀⟫ -
        eigenPerturbation U vt (w : H) :=
    ⟨(c • Selfsimilar.massForm.flip w₀ - eigenPerturbation U vt).comp (Submodule.subtypeL Eo),
      fun _ ↦ rfl⟩
  have hS0 : ∀ χ : oddSolenoidalTestSpace.carrier,
      ∫ x, weakEigenDensity Ubar μ vt χ x = ℓ (oddSolenoidalTestSpace.point χ) :=
    fun χ ↦ by
      obtain ⟨hi, -⟩ := Selfsimilar.integral_weakEigenDensity Ubar b hb μ vt χ.2.1.1 χ.2.1.2.1
      obtain ⟨-, hI⟩ := integral_weakEigenDensity_add_representative Ubar U μ hvtdiv χ.2.1.1
        χ.2.1.2.1 hi
      rw [hall χ χ.2.1 χ.2.2] at hI
      exact (eq_sub_of_add_eq hI.symm).trans (hℓ (oddSolenoidalTestSpace.point χ)).symm
  obtain ⟨h, hh, hS⟩ :=
    oddSolenoidalTestSpace.exists_linearization_apply_eq_of_weakEigen_eq Ubar b hb hvtE hS0
  exact ⟨h, hh, fun w ↦ (hS w).trans (hℓ w)⟩

/-- **(4.49) represents (4.6).** Let `v̄` be a field of the graph domain and let `h₀` be the
field of (4.49) in the sense of distributions (`h449`): for every odd divergence-free test
field `φ`,

`∫ ∇φ : ∇v̄ + ∫ ((Ū·∇)φ + (φ·∇)Ū)·v̄ + ½ ∫ (ξ·∇v̄)·φ = ∫ h₀·φ`.

Then for every `w` of the graph domain `⟨L w, v̄⟩ = ⟨h₀, w⟩ + ⟨w, v̄⟩`: the pairing of (4.6),
which contains `Δw` and `ξ·∇w`, is the `L²` pairing of `w` with `h₀ + v̄`. -/
theorem linearization_apply_eq_inner_h0 {vbar : H} {h0 : M} (b : Fin 3 → DerivLp 3 ∞ univ)
    (vb : Go) (hvb : ((vb : Eo) : H) = vbar)
    (h449 : ∀ φ (hφ : IsSolenoidalTestField φ), IsOddAxisymmetric φ →
      Selfsimilar.gradientForm (Stationary.testFieldH1 φ hφ.1 hφ.2.1) vbar +
        Selfsimilar.convectionForm b (Stationary.testFieldH1 φ hφ.1 hφ.2.1) vbar +
        1 / 2 * Selfsimilar.testedDrift hφ.1.continuous hφ.2.1 vbar =
          ⟪h0, Stationary.massCLM (Stationary.testFieldH1 φ hφ.1 hφ.2.1)⟫)
    (w : Go) :
    oddSolenoidalTestSpace.linearization b w (vb : Eo) =
      ⟪h0, Stationary.massCLM ((w : Eo) : H)⟫ + Stationary.massPairing ((w : Eo) : H) vbar := by
  obtain ⟨ℓh, hℓh⟩ : ∃ ℓh : StrongDual ℝ Eo, ∀ w : Eo,
      ℓh w = ⟪h0, Stationary.massCLM (w : H)⟫ :=
    ⟨((innerSL ℝ h0).comp Stationary.massCLM).comp (Submodule.subtypeL Eo), fun _ ↦ rfl⟩
  refine (oddSolenoidalTestSpace.linearization_apply_eq_of_adjoint_tests b vb (g := ℓh)
    (fun χ ↦ by
      simp only [hℓh, hvb]
      exact h449 χ χ.2.1 χ.2.2) w).trans ?_
  rw [hℓh, hvb]
  push_cast
  ring

/-- **The direction of `v̄`** ("the remaining component along `v̄` vanishes by (4.6)", p. 42).
Let `v̄` be odd, divergence-free and normalized in `L²`, with its equation weakly with the
residual `E_v` and `⟨E_v, v̄⟩ = 0`. Let `h₀` be the field of (4.49) in the sense of
distributions (`h449`): for every odd divergence-free test field `φ`,

`∫ ∇φ : ∇v̄ + ∫ ((Ū·∇)φ + (φ·∇)Ū)·v̄ + ½ ∫ (ξ·∇v̄)·φ = ∫ h₀·φ`,

that is `h₀ = ½ ξ·∇v̄ - Δv̄ - (Ū·∇)v̄ + (∇Ū)ᵀ v̄`. Let `v` be odd, divergence-free and orthogonal
to `v̄`, and let `λ = λ_lin(v) + λ_con` with `λ_lin(v) = ⟨h₀ - (U·∇)v̄ + (∇U)ᵀ v̄, v⟩` as in
(4.49). If the weak eigenvalue equation of `ṽ = v̄ + v` at `Ũ = Ū + U` with the eigenvalue
`λ̄ + λ` holds against the odd divergence-free test fields orthogonal to `v̄`, then it holds
against all odd divergence-free test fields.

The equation holds against all odd test fields up to `c ⟨φ, v̄⟩`, with one number `c`. The
drift of `ṽ` is then continuous in the `H¹` norm of the test field, so `ṽ` lies in the graph
domain of the linearization, and so does `v̄`, by its own equation. There both equations can be
tested with `v̄`, which is not compactly supported:

`⟨L v̄, v̄⟩ = λ̄`,  `⟨L ṽ, v̄⟩ - (λ̄ + λ) + ⟨(U·∇)ṽ + (ṽ·∇)U, v̄⟩ = c`.

The dilation identity moves the drift from `v` to `v̄`, so `⟨L v, v̄⟩ = ⟨h₀, v⟩`, and the
difference of the two lines is `c = λ_lin(v) + λ_con - λ = 0`. No weight on `v̄` is used. -/
theorem direction {Ubar : ℝ^3 → ℝ^3} {U vbar : H} {lambdabar : ℝ} {h0 : M} {Ev : ℝ^3 → ℝ^3}
    (hEv2 : MemLp Ev 2 volume)
    (b : Fin 3 → DerivLp 3 ∞ univ) (hb : ∀ i, (b i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ Ubar x i)
    (hUbarc : Continuous Ubar) (hUdiv : Stationary.divergenceCLM U = 0)
    (hvbarodd : vbar ∈ oddSectorH1) (hvbardiv : Stationary.divergenceCLM vbar = 0)
    (hnorm : ‖Stationary.massCLM vbar‖ = 1)
    (hEv0 : ⟪Selfsimilar.massField Ev hEv2, Stationary.massCLM vbar⟫ = 0)
    (hres : WeakEigenResidual Ubar lambdabar vbar Ev)
    (h449 : ∀ φ (hφ : IsSolenoidalTestField φ), IsOddAxisymmetric φ →
      Selfsimilar.gradientForm (Stationary.testFieldH1 φ hφ.1 hφ.2.1) vbar +
        Selfsimilar.convectionForm b (Stationary.testFieldH1 φ hφ.1 hφ.2.1) vbar +
        1 / 2 * Selfsimilar.testedDrift hφ.1.continuous hφ.2.1 vbar =
          ⟪h0, Stationary.massCLM (Stationary.testFieldH1 φ hφ.1 hφ.2.1)⟫)
    {v : H} (hvodd : v ∈ oddSectorH1) (hvdiv : Stationary.divergenceCLM v = 0)
    (hvorth : ⟪Stationary.massCLM v, Stationary.massCLM vbar⟫ = 0)
    {lin : ℝ} (hlin : lin = ⟪h0, Stationary.massCLM v⟫ + lamLinU U vbar v)
    (hclass : ∀ φ (hφ : IsSolenoidalTestField φ), IsOddAxisymmetric φ →
      ⟪Stationary.massCLM (Stationary.testFieldH1 φ hφ.1 hφ.2.1), Stationary.massCLM vbar⟫ = 0 →
      ∫ x, weakEigenDensity (Ubar + Stationary.representative U)
        (-(lambdabar + (lin + lamCon U vbar))) (vbar + v) φ x = 0)
    (φ : ℝ^3 → ℝ^3) (hφ : IsSolenoidalTestField φ) (hφodd : IsOddAxisymmetric φ) :
    ∫ x, weakEigenDensity (Ubar + Stationary.representative U)
      (-(lambdabar + (lin + lamCon U vbar))) (vbar + v) φ x = 0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = -(lambdabar + (lin + lamCon U vbar)) := ⟨_, rfl⟩
  rw [← hμ] at hclass ⊢
  -- If every odd test field is orthogonal to `v̄`, there is nothing to prove.
  by_cases hex : ∃ ψ, ∃ hψ : IsSolenoidalTestField ψ, IsOddAxisymmetric ψ ∧
      ⟪Stationary.massCLM (Stationary.testFieldH1 ψ hψ.1 hψ.2.1), Stationary.massCLM vbar⟫ ≠ 0
  swap
  · refine hclass φ hφ hφodd ?_
    by_contra hne
    exact hex ⟨φ, hφ, hφodd, hne⟩
  obtain ⟨ψ, hψ, hψodd, hψv⟩ := hex
  -- The equation holds against every odd test field up to `c ⟨φ, v̄⟩`.
  have hV := Stationary.memLp_representative U
  have hall := integral_weakEigenDensity_eq_mul_of_orthogonal_tests (μ := μ) (v := vbar + v) vbar
    (hUbarc.aestronglyMeasurable.add hV.aestronglyMeasurable)
    (MeasureTheory.locallyIntegrable_norm_add_sq hUbarc.aestronglyMeasurable
      hV.aestronglyMeasurable (hUbarc.norm.pow 2).locallyIntegrable hV.locallyIntegrable_norm_sq)
    hclass hψ hψodd hψv
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c =
      (∫ x, weakEigenDensity (Ubar + Stationary.representative U) μ (vbar + v) ψ x) /
        ⟪Stationary.massCLM (Stationary.testFieldH1 ψ hψ.1 hψ.2.1), Stationary.massCLM vbar⟫ :=
    ⟨_, rfl⟩
  rw [← hc] at hall
  suffices hc0 : c = 0 by rw [hall φ hφ hφodd, hc0, zero_mul]
  -- Both `v̄` and `ṽ = v̄ + v` lie in the graph domain and satisfy their equations there.
  obtain ⟨vb, hvb, hR⟩ :=
    exists_graphDomain_of_weakEigenResidual hEv2 b hb hvbarodd hvbardiv hres
  obtain ⟨vt, hvt, hS⟩ := exists_graphDomain_of_eq_mul b hb (add_mem hvbarodd hvodd)
    (by rw [map_add, hvbardiv, hvdiv, add_zero]) hall
  -- The `L²` pairings.
  have hin (u w : H) : Stationary.massPairing u w =
      ⟪Stationary.massCLM u, Stationary.massCLM w⟫ := by
    rw [← Selfsimilar.massForm_apply]
    rfl
  have hmbb : Stationary.massPairing vbar vbar = 1 := by
    rw [Selfsimilar.massPairing_self_eq_norm_sq, hnorm, one_pow]
  have hibb : ⟪Stationary.massCLM vbar, Stationary.massCLM vbar⟫ = 1 := by rw [← hin, hmbb]
  have hmtb : Stationary.massPairing (vbar + v) vbar = 1 := by
    rw [hin, map_add, inner_add_left, hvorth, add_zero, hibb]
  -- Both equations tested with `v̄`.
  have hRb := hR (vb : Eo)
  rw [hvb, hmbb, hEv0] at hRb
  have hSb := hS (vb : Eo)
  rw [hvb, hmtb, hibb] at hSb
  -- The equation of `v = ṽ - v̄` tested with `v̄`: the functional of (4.6) is `⟨h₀, v⟩`.
  have hvg : (((vt - vb : Go) : Eo) : H) = v := by
    rw [Submodule.coe_sub, Submodule.coe_sub, hvt, hvb, add_sub_cancel_left]
  have hB : oddSolenoidalTestSpace.linearization b (vt - vb) (vb : Eo) =
      ⟪h0, Stationary.massCLM v⟫ :=
    (linearization_apply_eq_inner_h0 b vb hvb h449 (vt - vb)).trans
      (by rw [hvg, hin, hvorth, add_zero])
  have hsplit : oddSolenoidalTestSpace.linearization b vt (vb : Eo) =
      oddSolenoidalTestSpace.linearization b vb (vb : Eo) +
        oddSolenoidalTestSpace.linearization b (vt - vb) (vb : Eo) :=
    (DFunLike.congr_fun ((congrArg (oddSolenoidalTestSpace.linearization b)
      (add_sub_cancel vb vt).symm).trans
        (map_add (oddSolenoidalTestSpace.linearization b) vb (vt - vb))) (vb : Eo)).trans
          (add_apply _ _ _)
  -- The terms with `U`.
  have hE : eigenPerturbation U (vbar + v) vbar = Stationary.convectionTrilinear U v vbar +
      lamCon U vbar + Stationary.convectionTrilinear v U vbar := by
    have h1 := Stationary.convectionTrilinear_self_eq_zero hUdiv vbar
    have h2 := Stationary.convectionTrilinear_skew hvbardiv vbar U
    have h3 := Stationary.convectionTrilinear_skew hvdiv vbar U
    refine (eigenPerturbation_apply U (vbar + v) vbar).trans ?_
    simp only [map_add, add_apply, lamCon]
    linarith
  have hLU : lamLinU U vbar v = Stationary.convectionTrilinear v U vbar +
      Stationary.convectionTrilinear U v vbar := by
    have h4 := Stationary.convectionTrilinear_skew hUdiv vbar v
    have h5 := lamLinU_apply U vbar v
    linarith
  linarith [hRb, hSb, hsplit, hB, hE, hLU, hμ, hlin]

namespace Fields

variable {F : Type*} [Fintype F] {Ubar : ℝ^3 → ℝ^3} {ρ₀ : ℝ}

/-- **The finite-rank term absorbed into `v = v₁ + G^v v₁`.** If the fields `φ̄ⱼ^v` satisfy their
equations (4.45) tested with the fields of the class, then for every `v₁` and every test field
of the class

`⟨v₁, (L^U)* φ⟩ - λ̄ ⟨v₁, φ⟩ + ∑ⱼ ⟨qⱼ, v₁⟩ ⟨Q ψ̄ⱼ + rⱼ, φ⟩ = ⟨v, (L^U)* φ⟩ - λ̄ ⟨v, φ⟩`.

This is `L₀ G^v = -L_ap^v` (4.47) in weak form. -/
theorem tested_sum (D : Fields F Ubar ρ₀) (hUbarm : AEStronglyMeasurable Ubar volume)
    (hUbar2 : LocallyIntegrable (fun x ↦ ‖Ubar x‖ ^ 2) volume)
    (h445 : ∀ j, ∀ t : TestField D.vbar,
      (∫ x, ⟪Stationary.representative (D.Φ j) x, profileAdjoint Ubar t.φ x⟫) -
        D.lambdabar * ⟪Stationary.massCLM (D.Φ j), Stationary.massCLM t.toH1⟫ =
          ⟪D.f j, Stationary.massCLM t.toH1⟫)
    (v₁ : H) (t : TestField D.vbar) :
    (∫ x, ⟪Stationary.representative v₁ x, profileAdjoint Ubar t.φ x⟫) -
        D.lambdabar * ⟪Stationary.massCLM v₁, Stationary.massCLM t.toH1⟫ +
        ∑ j, ⟪D.q j, Stationary.massCLM v₁⟫ * ⟪D.f j, Stationary.massCLM t.toH1⟫ =
      (∫ x, ⟪Stationary.representative (v₁ + D.G v₁) x, profileAdjoint Ubar t.φ x⟫) -
        D.lambdabar * ⟪Stationary.massCLM (v₁ + D.G v₁), Stationary.massCLM t.toH1⟫ := by
  have hA (w : H) := inner_massCLM_profileAdjointCoordinates hUbarm hUbar2 t.solenoidal.1
    t.solenoidal.2.1 w
  have hG : D.G v₁ = ∑ j, ⟪D.q j, Stationary.massCLM v₁⟫ • D.Φ j :=
    finiteRankCorrection_apply D.q D.Φ v₁
  have hsum : ∑ j, ⟪D.q j, Stationary.massCLM v₁⟫ * ⟪D.f j, Stationary.massCLM t.toH1⟫ =
      ∑ j, ⟪D.q j, Stationary.massCLM v₁⟫ * ⟪Stationary.massCLM (D.Φ j),
          profileAdjointCoordinates hUbarm hUbar2 t.solenoidal.1 t.solenoidal.2.1⟫ -
        D.lambdabar * ∑ j, ⟪D.q j, Stationary.massCLM v₁⟫ *
          ⟪Stationary.massCLM (D.Φ j), Stationary.massCLM t.toH1⟫ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← h445 j t, ← hA (D.Φ j)]
    ring
  rw [← hA v₁, ← hA (v₁ + D.G v₁), hG, hsum]
  simp only [map_add, map_sum, map_smul, inner_add_left, sum_inner, real_inner_smul_left]
  ring

/-- **The weak eigenvalue equation of `ṽ = v̄ + v` tested with a field of the class.** Let `v₁`
be divergence-free and satisfy (4.48) tested with the field `t` of the class. With
`v = v₁ + G^v v₁` and `λ = λ_lin(v) + λ_con`, the weak eigenvalue density of `v̄ + v` at the
profile `Ū + U` with `μ = -(λ̄ + λ)`, tested with `t`, is integrable with integral zero.

The background `Ū` is bounded and continuous, `C¹` and divergence-free off the origin, with
locally integrable first derivatives; `v̄` is divergence-free and satisfies its equation with
the residual `E_v`; the `φ̄ⱼ^v` satisfy (4.45) tested with the class. -/
theorem integral_weakEigenDensity_eq_zero_of_tested (D : Fields F Ubar ρ₀) {Ev : ℝ^3 → ℝ^3}
    (hEv2 : MemLp Ev 2 volume) (hEv : D.Ev = Selfsimilar.massField Ev hEv2)
    (b : Fin 3 → DerivLp 3 ∞ univ) (hb : ∀ i, (b i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ Ubar x i)
    (hUbarc : Continuous Ubar) (hUbar1 : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 Ubar x)
    (hUbardiv : ∀ x : ℝ^3, x ≠ 0 → PDE.divergence Ubar x = 0)
    (hUbarD : ∀ i j, LocallyIntegrable (PDE.partialDeriv j (fun x ↦ Ubar x i)) volume)
    (hvbardiv : Stationary.divergenceCLM D.vbar = 0)
    (hres : WeakEigenResidual Ubar D.lambdabar D.vbar Ev)
    (h445 : ∀ j, ∀ t : TestField D.vbar,
      (∫ x, ⟪Stationary.representative (D.Φ j) x, profileAdjoint Ubar t.φ x⟫) -
        D.lambdabar * ⟪Stationary.massCLM (D.Φ j), Stationary.massCLM t.toH1⟫ =
          ⟪D.f j, Stationary.massCLM t.toH1⟫)
    {v₁ : H} (hdiv : Stationary.divergenceCLM v₁ = 0) (t : TestField D.vbar)
    (htested : (∫ x, ⟪Stationary.representative v₁ x, profileAdjoint Ubar t.φ x⟫) +
      D.perturbation v₁ t.toH1 - D.lamLin v₁ * D.coupling v₁ t.toH1 = D.forcing t.toH1) :
    Integrable (weakEigenDensity (Ubar + Stationary.representative D.U)
        (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar))) (D.vbar + (v₁ + D.G v₁)) t.φ) ∧
      ∫ x, weakEigenDensity (Ubar + Stationary.representative D.U)
        (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar))) (D.vbar + (v₁ + D.G v₁)) t.φ x =
          0 := by
  have hUbarm : AEStronglyMeasurable Ubar volume := hUbarc.aestronglyMeasurable
  have hUbar2 : LocallyIntegrable (fun x ↦ ‖Ubar x‖ ^ 2) volume :=
    (hUbarc.norm.pow 2).locallyIntegrable
  have hvdiv : Stationary.divergenceCLM (v₁ + D.G v₁) = 0 := by
    rw [map_add, hdiv, zero_add]
    exact divergenceCLM_finiteRankCorrection D.Φ_div v₁
  have hsumdiv : Stationary.divergenceCLM (D.vbar + (v₁ + D.G v₁)) = 0 := by
    rw [map_add, hvbardiv, hvdiv, add_zero]
  have hφ2 : MemLp t.φ 2 volume :=
    t.solenoidal.1.continuous.memLp_of_hasCompactSupport t.solenoidal.2.1
  -- The `L²` pairings with the test field.
  have hpairI (w : H) : Integrable (fun x ↦ ⟪Stationary.representative w x, t.φ x⟫) volume :=
    integrable_inner_of_memLp (Stationary.memLp_representative w) hφ2
  have hpair (w : H) : ∫ x, ⟪Stationary.representative w x, t.φ x⟫ =
      ⟪Stationary.massCLM w, Stationary.massCLM t.toH1⟫ :=
    (Stationary.inner_massCLM_testFieldH1 w t.solenoidal.1 t.solenoidal.2.1).symm
  have hEvT : ⟪D.Ev, Stationary.massCLM t.toH1⟫ = ∫ x, ⟪Ev x, t.φ x⟫ := by
    rw [hEv]
    exact Selfsimilar.inner_massField_massCLM hEv2 t.toH1 hφ2
      (Stationary.representative_testFieldH1_ae t.solenoidal.1 t.solenoidal.2.1)
  have horthT : ⟪Stationary.massCLM D.vbar, Stationary.massCLM t.toH1⟫ = 0 := by
    rw [real_inner_comm]
    exact t.orthogonal
  -- The residual equation of `v̄` and the adjoint identity for `v`.
  obtain ⟨hr1, hr2⟩ := hres t.φ t.solenoidal
  obtain ⟨ha1, ha2⟩ := integral_weakEigenDensity_eq_integral_inner_profileAdjoint_of_divergenceFree
    b hb hUbarc hUbar1 hUbardiv hUbarD hvdiv t.solenoidal.1 t.solenoidal.2.1
  -- Shifts of the eigenvalue.
  have hs1 : weakEigenDensity Ubar (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar))) D.vbar
      t.φ = fun x ↦ weakEigenDensity Ubar (-D.lambdabar) D.vbar t.φ x +
        -(D.lamLin v₁ + lamCon D.U D.vbar) * ⟪Stationary.representative D.vbar x, t.φ x⟫ :=
    funext fun x ↦ by
      rw [neg_add]
      exact weakEigenDensity_add_eigenvalue Ubar (-D.lambdabar) _ D.vbar t.φ x
  have hs2 : weakEigenDensity Ubar (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar)))
      (v₁ + D.G v₁) t.φ = fun x ↦ weakEigenDensity Ubar 0 (v₁ + D.G v₁) t.φ x +
        -(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar)) *
          ⟪Stationary.representative (v₁ + D.G v₁) x, t.φ x⟫ :=
    funext fun x ↦ by
      have h := weakEigenDensity_add_eigenvalue Ubar 0
        (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar))) (v₁ + D.G v₁) t.φ x
      rwa [zero_add] at h
  have hi1 : Integrable (weakEigenDensity Ubar
      (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar))) D.vbar t.φ) := by
    rw [hs1]
    exact hr1.add ((hpairI D.vbar).const_mul _)
  have hi2 : Integrable (weakEigenDensity Ubar
      (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar))) (v₁ + D.G v₁) t.φ) := by
    rw [hs2]
    exact ha1.add ((hpairI (v₁ + D.G v₁)).const_mul _)
  have hI1 : ∫ x, weakEigenDensity Ubar (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar)))
      D.vbar t.φ x = ∫ x, ⟪Ev x, t.φ x⟫ := by
    rw [hs1]
    refine (integral_add hr1 ((hpairI D.vbar).const_mul _)).trans ?_
    rw [integral_const_mul, hr2, hpair D.vbar, horthT, mul_zero, add_zero]
  have hI2 : ∫ x, weakEigenDensity Ubar (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar)))
      (v₁ + D.G v₁) t.φ x =
        (∫ x, ⟪Stationary.representative (v₁ + D.G v₁) x, profileAdjoint Ubar t.φ x⟫) +
          -(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar)) *
            ⟪Stationary.massCLM (v₁ + D.G v₁), Stationary.massCLM t.toH1⟫ := by
    rw [hs2]
    refine (integral_add ha1 ((hpairI (v₁ + D.G v₁)).const_mul _)).trans ?_
    rw [integral_const_mul, ha2, hpair (v₁ + D.G v₁)]
  -- Additivity in the eigenfunction, then the change of the profile.
  have hadd := weakEigenDensity_add_ae Ubar (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar)))
    D.vbar (v₁ + D.G v₁) t.φ
  have hi3 : Integrable (weakEigenDensity Ubar
      (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar))) (D.vbar + (v₁ + D.G v₁)) t.φ) :=
    (hi1.add hi2).congr hadd.symm
  have hI3 : ∫ x, weakEigenDensity Ubar (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar)))
      (D.vbar + (v₁ + D.G v₁)) t.φ x = (∫ x, ⟪Ev x, t.φ x⟫) +
        ((∫ x, ⟪Stationary.representative (v₁ + D.G v₁) x, profileAdjoint Ubar t.φ x⟫) +
          -(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar)) *
            ⟪Stationary.massCLM (v₁ + D.G v₁), Stationary.massCLM t.toH1⟫) :=
    (integral_congr_ae hadd).trans ((integral_add hi1 hi2).trans (by rw [hI1, hI2]))
  obtain ⟨hi4, hI4⟩ := integral_weakEigenDensity_add_representative Ubar D.U
    (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar))) hsumdiv t.solenoidal.1 t.solenoidal.2.1
    hi3
  refine ⟨hi4, hI4.trans ?_⟩
  have hE : eigenPerturbation D.U (D.vbar + (v₁ + D.G v₁)) t.toH1 =
      Stationary.convectionTrilinear D.U D.vbar t.toH1 +
        Stationary.convectionTrilinear D.U (v₁ + D.G v₁) t.toH1 +
        Stationary.convectionTrilinear D.vbar D.U t.toH1 +
        Stationary.convectionTrilinear (v₁ + D.G v₁) D.U t.toH1 := by
    have hskew := Stationary.convectionTrilinear_skew hsumdiv t.toH1 D.U
    refine (eigenPerturbation_apply D.U _ t.toH1).trans ?_
    rw [hskew]
    simp only [map_add, add_apply]
    ring
  -- The tested equation, with `v₁` replaced by `v` through the equations of the `φ̄ⱼ`.
  have hsum := tested_sum D hUbarm hUbar2 h445 v₁ t
  have hP := perturbation_apply D v₁ t.toH1
  have hLC : D.lamLin v₁ * D.coupling v₁ t.toH1 = D.lamLin v₁ *
      ⟪Stationary.massCLM (v₁ + D.G v₁), Stationary.massCLM t.toH1⟫ :=
    congrArg (D.lamLin v₁ * ·) (coupling_apply D v₁ t.toH1)
  have hF := forcing_apply D t.toH1
  have hEq : (∫ x, weakEigenDensity Ubar (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar)))
      (D.vbar + (v₁ + D.G v₁)) t.φ x) + eigenPerturbation D.U (D.vbar + (v₁ + D.G v₁)) t.toH1 =
        0 := by
    rw [hI3, hE]
    linarith
  exact hEq

/-- **(1.18) for the pair of Proposition 2**, given the direction of `v̄`. Let `v₁` be in the
odd class and divergence-free, and satisfy (4.48) tested with the fields of the class. If the
weak eigenvalue equation of `ṽ = v̄ + v` extends from the odd test fields orthogonal to `v̄` to
all odd test fields (`hvbar`), then `(λ, v) = (λ_lin(v) + λ_con, v₁ + G^v v₁)` satisfies (1.18)
against every divergence-free test field. The extension from the odd test fields to all test
fields is by symmetry: `Ū + U` is even and `v̄ + v` is odd. -/
theorem eigenpairPerturbationEquation (D : Fields F Ubar ρ₀) {Ev : ℝ^3 → ℝ^3}
    (hEv2 : MemLp Ev 2 volume) (hEv : D.Ev = Selfsimilar.massField Ev hEv2)
    (b : Fin 3 → DerivLp 3 ∞ univ) (hb : ∀ i, (b i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ Ubar x i)
    (hUbarc : Continuous Ubar) (hUbar1 : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 Ubar x)
    (hUbardiv : ∀ x : ℝ^3, x ≠ 0 → PDE.divergence Ubar x = 0)
    (hUbarD : ∀ i j, LocallyIntegrable (PDE.partialDeriv j (fun x ↦ Ubar x i)) volume)
    (hUbareven : IsEvenAxisymmetric Ubar) (hUeven : D.U ∈ evenSectorH1)
    (hvbarodd : D.vbar ∈ oddSectorH1) (hvbardiv : Stationary.divergenceCLM D.vbar = 0)
    (hΦodd : ∀ j, D.Φ j ∈ oddSectorH1) (hres : WeakEigenResidual Ubar D.lambdabar D.vbar Ev)
    (h445 : ∀ j, ∀ t : TestField D.vbar,
      (∫ x, ⟪Stationary.representative (D.Φ j) x, profileAdjoint Ubar t.φ x⟫) -
        D.lambdabar * ⟪Stationary.massCLM (D.Φ j), Stationary.massCLM t.toH1⟫ =
          ⟪D.f j, Stationary.massCLM t.toH1⟫)
    {v₁ : H} (hodd : v₁ ∈ oddSectorH1) (hdiv : Stationary.divergenceCLM v₁ = 0)
    (htested : ∀ t : TestField D.vbar,
      (∫ x, ⟪Stationary.representative v₁ x, profileAdjoint Ubar t.φ x⟫) +
        D.perturbation v₁ t.toH1 - D.lamLin v₁ * D.coupling v₁ t.toH1 = D.forcing t.toH1)
    (hvbar : (∀ t : TestField D.vbar,
        ∫ x, weakEigenDensity (Ubar + Stationary.representative D.U)
          (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar))) (D.vbar + (v₁ + D.G v₁))
            t.φ x = 0) →
      ∀ φ, IsSolenoidalTestField φ → IsOddAxisymmetric φ →
        ∫ x, weakEigenDensity (Ubar + Stationary.representative D.U)
          (-(D.lambdabar + (D.lamLin v₁ + lamCon D.U D.vbar))) (D.vbar + (v₁ + D.G v₁))
            φ x = 0) :
    EigenpairPerturbationEquation Ubar D.U D.lambdabar (D.lamLin v₁ + lamCon D.U D.vbar) D.vbar
        (v₁ + D.G v₁) Ev := by
  have hV := Stationary.memLp_representative D.U
  have hGodd : D.G v₁ ∈ oddSectorH1 := by
    change finiteRankCorrection D.q D.Φ v₁ ∈ oddSectorH1
    rw [finiteRankCorrection_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hΦodd j)
  refine EigenpairPerturbationEquation.of_weakEigenEquation hres
      (WeakEigenEquation.of_symmetric_tests
    (hUbareven.add (mem_evenSectorH1_iff.mp hUeven))
    (hUbarc.aestronglyMeasurable.add hV.aestronglyMeasurable)
    (MeasureTheory.locallyIntegrable_norm_add_sq hUbarc.aestronglyMeasurable
      hV.aestronglyMeasurable (hUbarc.norm.pow 2).locallyIntegrable hV.locallyIntegrable_norm_sq)
    (mem_oddSectorH1_iff.mp (add_mem hvbarodd (add_mem hodd hGodd)))
    (hvbar fun t ↦ (integral_weakEigenDensity_eq_zero_of_tested D hEv2 hEv b hb hUbarc hUbar1
      hUbardiv hUbarD hvbardiv hres h445 hdiv t (htested t)).2))

/-- **Proposition 2 (Exact unstable eigenpair)**, p. 6, from the fields of Section 4.4. Under
the hypotheses of `Fields.exists_correction`, of `Fields.eigenpairPerturbationEquation` and of
`direction`, with the fields `φ̄ⱼ^v` orthogonal to `v̄`, there is `(λ, v)` with `div v = 0`, (1.18),
`⟨v, v̄⟩ = 0` and

`‖v‖₂ + |λ| ≤ (1 + Θ_φ) N₀ / √η + lcon + (M₅ + ε₅ / √η) N₀`,
`N₀ = ε̂ / (2 ((ã - η b) (b - c / (2 √η)))^{1/2})`,

written as `C (ε_v + ε_U)`. Here `v = v₁ + G^v v₁` and `λ = λ_lin(v) + λ_con`.

The hypotheses on `v̄` beyond the bounds are those of Assumption 1 and of (4.49): `‖v̄‖₂ = 1`,
`⟨E_v, v̄⟩ = 0`, and `h₀ = ½ ξ·∇v̄ - Δv̄ - (Ū·∇)v̄ + (∇Ū)ᵀ v̄` in the sense of distributions
(`h449`). With them the direction of `v̄` is proved (`direction`), so (1.18) holds against
every divergence-free test field. -/
theorem exists_eigenpairPerturbation (D : Fields F Ubar ρ₀) {Ev : ℝ^3 → ℝ^3}
    (hEv2 : MemLp Ev 2 volume) (hEv : D.Ev = Selfsimilar.massField Ev hEv2)
    (b : Fin 3 → DerivLp 3 ∞ univ) (hb : ∀ i, (b i : ℝ^3 → ℝ) =ᵐ[volume] fun x ↦ Ubar x i)
    (hUbarc : Continuous Ubar) (hUbar1 : ∀ x : ℝ^3, x ≠ 0 → ContDiffAt ℝ 1 Ubar x)
    (hUbardiv : ∀ x : ℝ^3, x ≠ 0 → PDE.divergence Ubar x = 0)
    (hUbarD : ∀ i j, LocallyIntegrable (PDE.partialDeriv j (fun x ↦ Ubar x i)) volume)
    (hUbareven : IsEvenAxisymmetric Ubar) (hUeven : D.U ∈ evenSectorH1)
    (hvbarodd : D.vbar ∈ oddSectorH1) (hvbardiv : Stationary.divergenceCLM D.vbar = 0)
    (hΦodd : ∀ j, D.Φ j ∈ oddSectorH1)
    (hΦorth : ∀ j, ⟪Stationary.massCLM (D.Φ j), Stationary.massCLM D.vbar⟫ = 0)
    (hnorm : ‖Stationary.massCLM D.vbar‖ = 1)
    (hEv0 : ⟪D.Ev, Stationary.massCLM D.vbar⟫ = 0)
    (hres : WeakEigenResidual Ubar D.lambdabar D.vbar Ev)
    (h449 : ∀ φ (hφ : IsSolenoidalTestField φ), IsOddAxisymmetric φ →
      Selfsimilar.gradientForm (Stationary.testFieldH1 φ hφ.1 hφ.2.1) D.vbar +
        Selfsimilar.convectionForm b (Stationary.testFieldH1 φ hφ.1 hφ.2.1) D.vbar +
        1 / 2 * Selfsimilar.testedDrift hφ.1.continuous hφ.2.1 D.vbar =
          ⟪D.h0, Stationary.massCLM (Stationary.testFieldH1 φ hφ.1 hφ.2.1)⟫)
    (h445 : ∀ j, ∀ t : TestField D.vbar,
      (∫ x, ⟪Stationary.representative (D.Φ j) x, profileAdjoint Ubar t.φ x⟫) -
        D.lambdabar * ⟪Stationary.massCLM (D.Φ j), Stationary.massCLM t.toH1⟫ =
          ⟪D.f j, Stationary.massCLM t.toH1⟫)
    {η R a b' c Θs M₅ ε₅ εhat η₁ M₁ M₂ g lcon Θφ Θdφ Cℓ epsU epsv : ℝ}
    (h7 : EigenpairBoundedMapping η R a b' c Θs M₅ ε₅ εhat) (hc : 0 ≤ c) (hM₅ : 0 ≤ M₅)
    (hε₅ : 0 ≤ ε₅) (hεhat : 0 ≤ εhat) (heps : 0 < epsv + epsU)
    (hco : Coefficients sobolevProductConstantThree η₁ D.lambdabar M₁ M₂ g Θs lcon Θφ Θdφ a b' c)
    (hΘφ : 0 ≤ Θφ) (hΘdφ : 0 ≤ Θdφ) (hg : ‖Stationary.gradientCLM D.U‖ ≤ g)
    (hlcon : |lamCon D.U D.vbar| ≤ lcon)
    (h421 : ∀ w : H, ‖Stationary.massCLM (D.G w)‖ ≤ Θφ * ‖Stationary.massCLM w‖)
    (h421' : ∀ w : H, ‖Stationary.gradientCLM (D.G w)‖ ≤ Θdφ * ‖Stationary.massCLM w‖)
    (hΘs : ∀ w : H, |⟪Stationary.massCLM (w + D.G w), Stationary.massCLM w⟫| ≤
      Θs * ‖Stationary.massCLM w‖ ^ 2)
    (h423 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ truncatedSpace D.vbar ρ,
      (1 / 4 - η₁ - M₂) *
          ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        (1 - M₁) *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
        similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball (D.background ρ) 0
            (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
          ∑ j, ⟪D.q j, Stationary.massCLM
              (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫ *
            ⟪D.f j, Stationary.massCLM
              (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫)
    (h453 : ∀ w ∈ oddSectorH1, Stationary.divergenceCLM w = 0 →
      ⟪Stationary.massCLM w, Stationary.massCLM D.vbar⟫ = 0 → |D.lamLin w| ≤ (M₅ + ε₅ / √η) *
        √(η * ‖Stationary.massCLM w‖ ^ 2 + ‖Stationary.gradientCLM w‖ ^ 2))
    (hCℓ : 0 ≤ Cℓ) (hℓ2 : ∀ w : H, |D.lamLin w| ≤ Cℓ * ‖Stationary.massCLM w‖)
    (h458 : ∀ z : H, |D.forcing z| ≤ εhat * ‖Stationary.massCLM z‖) :
    ∃ (lam : ℝ) (v : H), EigenpairPerturbation Ubar D.U D.lambdabar D.vbar Ev epsU epsv
      (((1 + Θφ) / √η * (εhat / (2 * √((aTilde a Θs M₅ ε₅ η R - η * b') *
          (b' - c / (2 * √η))))) + lcon +
        (M₅ + ε₅ / √η) * (εhat / (2 * √((aTilde a Θs M₅ ε₅ η R - η * b') *
          (b' - c / (2 * √η)))))) / (epsv + epsU)) lam v := by
  obtain ⟨v₁, hodd, hdiv, horth, -, hN, htested⟩ := D.exists_correction
    hUbarc.aestronglyMeasurable (hUbarc.norm.pow 2).locallyIntegrable h7 hc hM₅ hε₅ hco hΘφ hΘdφ
    hg hlcon h421 h421' hΘs h423 h453 hCℓ hℓ2 h458
  -- `v = v₁ + G^v v₁` is odd, divergence-free and orthogonal to `v̄`.
  have hGodd : D.G v₁ ∈ oddSectorH1 := by
    change finiteRankCorrection D.q D.Φ v₁ ∈ oddSectorH1
    rw [finiteRankCorrection_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hΦodd j)
  have hvdiv : Stationary.divergenceCLM (v₁ + D.G v₁) = 0 := by
    rw [map_add, hdiv, zero_add]
    exact divergenceCLM_finiteRankCorrection D.Φ_div v₁
  have hvorth : ⟪Stationary.massCLM (v₁ + D.G v₁), Stationary.massCLM D.vbar⟫ = 0 := by
    rw [map_add, inner_add_left, horth, zero_add]
    change ⟪Stationary.massCLM (finiteRankCorrection D.q D.Φ v₁), _⟫ = 0
    rw [finiteRankCorrection_apply, map_sum, sum_inner]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, inner_smul_left, hΦorth j, mul_zero]
  have hEv0' : ⟪Selfsimilar.massField Ev hEv2, Stationary.massCLM D.vbar⟫ = 0 := by
    rw [← hEv]
    exact hEv0
  exact ⟨_, _, eigenpairPerturbation_of_correction D.lamLin D.q D.Φ (lamCon D.U D.vbar)
      h7 hM₅ hε₅ hεhat
    hΘφ heps D.Φ_div hΦorth h421 hlcon hdiv horth hN (h453 v₁ hodd hdiv horth)
    (D.eigenpairPerturbationEquation hEv2 hEv b hb hUbarc hUbar1 hUbardiv hUbarD hUbareven hUeven
        hvbarodd hvbardiv
      hΦodd hres h445 hodd hdiv htested fun hclass ↦
        direction hEv2 b hb hUbarc D.U_div hvbarodd hvbardiv hnorm hEv0' hres h449
          (add_mem hodd hGodd) hvdiv hvorth (D.lamLin_apply v₁)
          fun χ hχ hχodd hχorth ↦ hclass ⟨χ, hχ, hχodd, hχorth⟩)⟩

end Fields

end Eigenpair

end NavierStokes.Nonuniqueness.Exact
