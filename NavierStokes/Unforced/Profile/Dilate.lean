/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsField

/-!
# Calculus for the rescaled field `√μ f(√μ ·)`

Each space derivative of the rescaled field `dilateField μ f = √μ f(√μ ·)` brings a factor `√μ`, so
its Laplacian and its advection term scale alike, by `(√μ)³`. `Breakdown.dilateCalculus_holds`
proves it for every smooth `f`: the derivative, the Laplacian and the advection term of
`dilateField μ f` at `x` are `(√μ)²`, `(√μ)³` and `(√μ)³` times those of `f` at `√μ x`.
`Breakdown.gradientScale_holds` is the rule for a scalar function, `Breakdown.decayFieldSub_holds`
shows that a difference of decay fields is a decay field, and `NavierStokes.Unforced.Profile.Orbit`
uses all three.

## Motivation

The profile in physical variables is a rescaling of a time slice of the profile:
`u(t) = dilateField (1 - t)⁻¹ (W(s))`, where `dilateField μ f = √μ f(√μ ·)`. To check that `u`
solves the Navier–Stokes equations one needs the derivatives of a rescaled field. The module
proves these rules and that differences of decay fields are decay fields. It serves step 1 of
the chain, from a profile to an orbit (question `unforced`). The chains space, torus, weak
and cell reach the module.

## The idea

By the chain rule each derivative in space of `f(λ ·)` brings a factor `λ`. With `λ = √μ` and
the prefactor `λ`, the first derivative of the rescaled field is `λ² ∇f(λx)`, the Laplacian is
`λ³ Δf(λx)`, and the advection term `(g·∇)g` is `λ³ ((f·∇)f)(λx)`. The Laplacian and the
advection term scale in the same way; this is the scaling invariance of the equations. For a
scalar function `g`, `∇(g(c ·))(x) = c ∇g(cx)`. The difference of two decay fields is smooth
and divergence free, and its bounds follow from the triangle inequality.

## Main results

* **all** `Breakdown.dilateCalculus_holds`: for every `μ`, every smooth `f` and every `x`, the
  derivative, the sum of the second partial derivatives and the advection term of
  `dilateField μ f` at `x` are `(√μ)²`, `(√μ)³` and `(√μ)³` times those of `f` at `√μ x`
  (`DilateCalculus`).
* **general lemma** `Breakdown.gradientScale_holds`: for a smooth scalar function `g` and a real
  `c`, the gradient of `y ↦ g(c y)` at `x` is `c` times the gradient of `g` at `c x`
  (`GradientScale`).
* **all** `Breakdown.decayFieldSub_holds`: the difference of two decay fields is a decay field
  (`DecayFieldSub`).

There are three private lemmas.

## Relations

The statements are defined in `NavierStokes.Unforced.Profile.StatementsField`.
`NavierStokes.Unforced.Profile.Orbit` passes the theorems to
`Breakdown.decayFieldDilate_holds`, `Breakdown.physicalMomentum_holds` and
`Breakdown.embeddedOrbitOfParts_holds`. `NavierStokes.Unforced.CertTorus.WindowResidual` uses
the first two.

## What stays open

Nothing: the rules are proved for all smooth fields as stated.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private lemma fderiv_smul_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a c : ℝ) (f : Space → F) :
    fderiv ℝ (fun y => a • f (c • y)) = fun x => (a * c) • fderiv ℝ f (c • x) := by
  have h : (fun y => a • f (c • y)) = a • (fun y => f (c • y)) := rfl
  rw [h, fderiv_const_smul_field]
  funext x
  rw [Pi.smul_apply, fderiv_comp_smul, smul_smul]

private lemma fderiv_dilateField (μ : ℝ) (f : Space → Space) :
    fderiv ℝ (dilateField μ f) =
      fun x => (Real.sqrt μ * Real.sqrt μ) • fderiv ℝ f (Real.sqrt μ • x) :=
  fderiv_smul_comp_smul _ _ f

private lemma fderiv_fderiv_dilateField (μ : ℝ) (f : Space → Space) :
    fderiv ℝ (fderiv ℝ (dilateField μ f)) =
      fun x => (Real.sqrt μ * Real.sqrt μ * Real.sqrt μ) •
        fderiv ℝ (fderiv ℝ f) (Real.sqrt μ • x) := by
  rw [fderiv_dilateField]
  exact fderiv_smul_comp_smul _ _ (fderiv ℝ f)

/-- The difference of two decay fields is a decay field (`DecayFieldSub`). -/
theorem decayFieldSub_holds : DecayFieldSub := by
  intro f g hf hg
  obtain ⟨hfs, hfd, Cf, hCf⟩ := hf
  obtain ⟨hgs, hgd, Cg, hCg⟩ := hg
  have hfD : Differentiable ℝ f := hfs.differentiable (by simp)
  have hgD : Differentiable ℝ g := hgs.differentiable (by simp)
  have hder : ∀ y, fderiv ℝ (f - g) y = fderiv ℝ f y - fderiv ℝ g y :=
    fun y => fderiv_sub (hfD y) (hgD y)
  refine ⟨hfs.sub hgs, ?_, Cf + Cg, ?_⟩
  · intro y
    have h1 := hfd y
    have h2 := hgd y
    unfold divergenceAt at h1 h2 ⊢
    simp only [hder, sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib,
      h1, h2, sub_zero]
  · intro y
    obtain ⟨hf1, hf2⟩ := hCf y
    obtain ⟨hg1, hg2⟩ := hCg y
    refine ⟨?_, ?_⟩
    · calc ‖(f - g) y‖ = ‖f y - g y‖ := rfl
        _ ≤ ‖f y‖ + ‖g y‖ := norm_sub_le _ _
        _ ≤ Cf / (1 + ‖y‖) + Cg / (1 + ‖y‖) := add_le_add hf1 hg1
        _ = (Cf + Cg) / (1 + ‖y‖) := (add_div _ _ _).symm
    · calc ‖fderiv ℝ (f - g) y‖ = ‖fderiv ℝ f y - fderiv ℝ g y‖ := by rw [hder]
        _ ≤ ‖fderiv ℝ f y‖ + ‖fderiv ℝ g y‖ := norm_sub_le _ _
        _ ≤ Cf / (1 + ‖y‖) ^ 2 + Cg / (1 + ‖y‖) ^ 2 := add_le_add hf2 hg2
        _ = (Cf + Cg) / (1 + ‖y‖) ^ 2 := (add_div _ _ _).symm

/-- The derivative, the sum of the second partial derivatives and the advection term of
`dilateField μ f` are those of `f` at `√μ x` times powers of `√μ`. For every `μ`, every smooth `f`
and every `x`, the three quantities at `x` are `(√μ)²`, `(√μ)³` and `(√μ)³` times those of `f` at
`√μ x` (`DilateCalculus`). -/
theorem dilateCalculus_holds : DilateCalculus := by
  intro μ f _ x
  refine ⟨?_, ?_, ?_⟩
  · rw [fderiv_dilateField, sq]
  · unfold sumSecondPartialsAt
    simp only [iteratedFDeriv_two_apply, fderiv_fderiv_dilateField,
      smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_three, mul_assoc]
  · unfold advectionAt
    rw [fderiv_dilateField]
    simp only [dilateField, smul_apply, map_smul, smul_smul]
    rw [pow_three]

/-- For a smooth scalar function `g` and a real `c`, the gradient of `y ↦ g(c y)` at `x` is `c`
times the gradient of `g` at `c x` (`GradientScale`). -/
theorem gradientScale_holds : GradientScale := by
  intro c g _ x
  unfold gradientAt
  have h : fderiv ℝ (fun y => g (c • y)) x = c • fderiv ℝ g (c • x) := fderiv_comp_smul c
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply, smul_eq_mul, mul_smul]

end Breakdown
