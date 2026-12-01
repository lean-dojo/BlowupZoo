/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.LinearStateClosed
public import NavierStokes.Unforced.FracCert.SolenoidalSplit
public import NavierStokes.Unforced.FracCert.GradientOrthogonal

/-!
# A limit in L² of square integrable gradient fields is a gradient field

## Motivation

The linear problem of the steady certificate is posed up to gradient fields, and its
solutions are limits of solutions for approximating right sides. The gradient fields of
the approximations converge in `L²`, and the limit must again be a gradient field. This
module proves it, the proposition `GradientClosedStatement`. It serves the analogue with
fractional dissipation of the step "a certificate gives a weak profile"
(question `unforced`).

## The idea

Let `gradClosure` be the closure in `L²` of the gradients of test functions. Its
orthogonal complement consists of solenoidal fields. A square integrable gradient field is
orthogonal to every solenoidal field, so each `Qₙ` is orthogonal to that complement, and
so is the limit `Q₀`. Hence `Q₀` lies in the double orthogonal complement, which is
`gradClosure` itself, and every element of `gradClosure` is a gradient field.

## Main results

* **general lemma** `Breakdown.SteadyCert.gradientClosed`: the proposition
  `GradientClosedStatement`: if `Qₙ` are gradient fields in `L²`, `Q₀` is in `L²` and
  `∫ |Qₙ - Q₀|² → 0`, then `Q₀` is a gradient field. No hypothesis.
* **general lemma** `Breakdown.SteadyCert.GradientClosedInternal.closed_of_orthogonal`: the same
  from `GradientOrthogonalStatement`.
* **general lemma** `Breakdown.SteadyCert.GradientClosedInternal.gradient_congr`: a field in `L²`
  that equals a gradient field almost everywhere is a gradient field.
* **general lemma** `Breakdown.SteadyCert.GradientClosedInternal.norm_sub_sq`: the squared distance
  of two elements of `L²` is the integral of `|F - G|²` for representatives `F`, `G`.

## Relations

`Breakdown.SteadyCert.GradientClosedStatement` is defined in
`NavierStokes.Unforced.FracCert.LinearStateClosed`. The proof uses
`Breakdown.SteadyCert.gradientOrthogonal` and the space
`Breakdown.SteadyCert.Internal.SolenoidalSplit.gradClosure` of
`NavierStokes.Unforced.FracCert.SolenoidalSplit`. `NavierStokes.Unforced.FracCert.Main`
passes the result to `Breakdown.SteadyCert.linearStateClosed`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal InnerProductSpace
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown.SteadyCert

namespace GradientClosedInternal

open Internal.SolenoidalSplit

theorem gradient_congr {Q Q' : Space → Space} (hQ : IsGradientField Q) (h' : MemLp Q' 2 volume)
    (he : Q =ᵐ[volume] Q') : IsGradientField Q' := by
  obtain ⟨q, hq, -, -, hw⟩ := hQ
  refine ⟨q, hq, fun K _ => (h'.integrable_norm_pow two_ne_zero).integrableOn, h'.aestronglyMeasurable, fun φ hφ j => ?_⟩
  rw [hw φ hφ j]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [he] with y hy
  rw [hy]

theorem norm_sub_sq (f g : L2F) {F G : Space → Space} (hf : (f : Space → Space) =ᵐ[volume] F)
    (hg : (g : Space → Space) =ᵐ[volume] G) : ‖f - g‖ ^ 2 = ∫ y, ‖F y - G y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g, hf, hg] with y h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, real_inner_self_eq_norm_sq]

theorem closed_of_orthogonal (horth : GradientOrthogonalStatement) : GradientClosedStatement := by
  intro Q Q₀ hg hL h0L ht
  let u : L2F := h0L.toLp Q₀
  let un : ℕ → L2F := fun n => (hL n).toLp (Q n)
  have hconv : Tendsto un atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hs : (fun n => ‖un n - u‖) = fun n => Real.sqrt (∫ y, ‖Q n y - Q₀ y‖ ^ 2) := by
      funext n
      rw [← norm_sub_sq _ _ (hL n).coeFn_toLp h0L.coeFn_toLp, Real.sqrt_sq (norm_nonneg _)]
    rw [hs]
    have h := (Real.continuous_sqrt.tendsto 0).comp ht
    rw [Real.sqrt_zero] at h
    exact h
  have hmem : u ∈ gradClosure := by
    rw [← Submodule.orthogonal_orthogonal gradClosure, Submodule.mem_orthogonal]
    intro z hz
    have hzero : ∀ n, inner ℝ z (un n) = 0 := by
      intro n
      rw [MeasureTheory.L2.inner_def, ← horth (Q n) z (hg n) (hL n) (solenoidal_of_mem hz)]
      refine integral_congr_ae ?_
      filter_upwards [(hL n).coeFn_toLp] with y hy
      rw [hy, real_inner_comm]
    have hlim : Tendsto (fun n => inner ℝ z (un n)) atTop (𝓝 (inner ℝ z u)) :=
      tendsto_const_nhds.inner hconv
    simp only [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  exact gradient_congr (gradient_of_mem hmem) h0L h0L.coeFn_toLp

end GradientClosedInternal

theorem gradientClosed : GradientClosedStatement :=
  Breakdown.SteadyCert.GradientClosedInternal.closed_of_orthogonal gradientOrthogonal

end Breakdown.SteadyCert
