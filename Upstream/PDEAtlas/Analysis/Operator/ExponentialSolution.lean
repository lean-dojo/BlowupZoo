/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.LinearPMap

/-!
# An eigenvector of a linear operator gives an exponential solution

## Motivation

Let `A` be a linear operator on a complex normed space, defined on a subspace, with
`A x = μ x`. Does `u(τ) = e^{μτ} x` solve `u' = A u` for all real `τ`, and how fast does it
decay as `τ → -∞`? Hou, Wang and Yang (arXiv:2509.25116v3, p. 4) say this of the linearized
operator: "`Ũ_lin` solves the linearized equation `∂_τ Ũ_lin = L_Ũ Ũ_lin` (1.11) and decays at
the rate `O(e^{aτ})`".

## The idea

The domain of `A` is a subspace, so `e^{μτ} x` is in it and `A (e^{μτ} x) = e^{μτ} μ x`. The
derivative of `τ ↦ e^{μτ} x` is `e^{μτ} μ x`. The norm of `e^{μτ} x` is `e^{Re μ τ} ‖x‖`.

## Main results

* `hasDerivAt_cexp_mul_smul` (**all** complex normed spaces, all `μ`, `x` and real `τ`): the
  derivative of `τ ↦ e^{μτ} x`.
* `LinearPMap.hasDerivAt_exp_smul_of_mem_graph_smul` (**all** partial operators on a complex
  normed space, all eigenvectors, all real `τ`): `u(τ) = e^{μτ} x` is in the domain of `A`,
  `u'(τ) = A u(τ)`, and `‖u(τ)‖ = e^{Re μ τ} ‖x‖`.

## Relations

Used by `NavierStokes.Nonuniqueness.Exact.hasDerivAt_exp_smul_of_mem_graph`. For the generator of a
semigroup the staged `IsComplexLinear.apply_eq_exp_smul_of_mem_graph_smul` says that the semigroup
moves along this solution: `T(t) x = e^{μt} x`.

## What stays open

Nothing in this file.
-/

@[expose] public noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The derivative of `τ ↦ e^{μτ} x` at a real `τ` is `e^{μτ} μ x`, in a complex normed
space. -/
theorem hasDerivAt_cexp_mul_smul (μ : ℂ) (x : X) (τ : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ Complex.exp (μ * σ) • x) (Complex.exp (μ * τ) • μ • x) τ := by
  have h : HasDerivAt (fun σ : ℝ ↦ μ * (σ : ℂ)) μ τ := by
    simpa using ((hasDerivAt_id τ).ofReal_comp).const_mul μ
  rw [smul_smul]
  exact h.cexp.smul_const x

namespace LinearPMap

/-- **An eigenvector gives an exponential solution of `u' = A u` on the whole line.** If
`A x = μ x` for a linear operator `A` defined on a subspace of a complex normed space, then for
every real `τ` the vector `u(τ) = e^{μτ} x` is in the domain of `A` with
`A u(τ) = e^{μτ} μ x`, this is the derivative of `u` at `τ`, and `‖u(τ)‖ = e^{Re μ τ} ‖x‖`. -/
theorem hasDerivAt_exp_smul_of_mem_graph_smul {A : X →ₗ.[ℂ] X} {x : X} {μ : ℂ}
    (h : (x, μ • x) ∈ A.graph) (τ : ℝ) :
    (Complex.exp (μ * τ) • x, Complex.exp (μ * τ) • μ • x) ∈ A.graph ∧
      HasDerivAt (fun σ : ℝ ↦ Complex.exp (μ * σ) • x) (Complex.exp (μ * τ) • μ • x) τ ∧
      ‖Complex.exp (μ * τ) • x‖ = Real.exp (μ.re * τ) * ‖x‖ :=
  ⟨A.graph.smul_mem (Complex.exp (μ * τ)) h, hasDerivAt_cexp_mul_smul μ x τ, by
    rw [norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]⟩

end LinearPMap
