/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/LimitDerivatives.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Uniform limits of spatial derivatives are the derivatives of the limit

If maps `U j` of class `C^m` converge uniformly on an open set `s`, and so do their derivatives of
each order `k ≤ m`, then the limit is `C^m` on `s` and its derivatives are the limits of the
derivatives. `TorusEuler.contDiffOn_of_uniform_spatial_derivatives` proves this for maps between
real normed spaces, by applying the classical theorem on uniform limits of derivatives order by
order. `Euler.Torus.Limit.InductiveLimitAssembly` applies the form with a parameter,
`TorusEuler.contDiffOn_slice_of_uniform_spatial_derivatives`, to the stages, with a set of times as
the parameter set.

## Motivation

The stages converge uniformly, and so do their spatial derivatives up to a given order. Is the
limit then differentiable to that order, with these limits as its derivatives? This is the step
of Section 8.1 of the paper (proof of Proposition 8.1) that turns convergence of the stages in the
spatial `C^m` norms into regularity of the limit velocity. The proof of Theorem 1.1 uses it twice:
before the final time, and on compact sets away from the lattice up to the final time
(Proposition 8.4).

## The idea

The classical theorem says: if functions converge at each point of an open set and their
derivatives converge uniformly there, then the limit is differentiable and its derivative is the
limit of the derivatives. Apply it order by order. The derivatives of order `k` of the stages
converge uniformly to a candidate `p k`, and their derivatives, which are the derivatives of
order `k + 1`, converge uniformly to `p (k + 1)`. So `p k` is differentiable with derivative
`p (k + 1)`. Each `p k` is continuous as a uniform limit of continuous functions. Hence the
candidates form a Taylor series of the limit up to the order `m`, and the limit is `C^m` with
the derivatives `p k`.

## Main results

* **lemma** `TorusEuler.hasFDerivAt_of_uniform_spatial_limits`: for maps between real normed
  spaces and an open set `s`: if `U j → u` and `DU j → D` uniformly on `s`, and `DU j x` is the
  derivative of `U j` at every `x ∈ s`, then `D x` is the derivative of `u` at every `x ∈ s`.
* **lemma** `TorusEuler.contDiffOn_of_uniform_spatial_derivatives`: let `s` be open and `m` a
  natural number. If every `U j` is `C^m` on `s`, `U j → u` uniformly on `s`, and for each
  `k ≤ m` the derivatives of order `k` of the `U j` converge uniformly on `s` to `p · k`, then
  `u` is `C^m` on `s` and its derivative of order `k` equals `p · k` on `s`, for each `k ≤ m`.
* **lemma** `TorusEuler.contDiffOn_slice_of_uniform_spatial_derivatives`: the same with a
  parameter `t` in an arbitrary set `I`: if the convergences are uniform on `I ×ˢ s`, then for
  every `t ∈ I` the slice `u t` is `C^m` on `s` with the derivatives `p t · k`.

## Relations

The first lemma is Mathlib's `hasFDerivAt_of_tendstoUniformlyOn` in the form used here. The third
is a corollary of the second, by restriction to one value of the parameter.
`TorusEuler.exists_inductive_velocity_limit_and_spatial_jets`
(`Euler.Torus.Limit.InductiveLimitAssembly`) applies the third lemma to the stages, with a time
interval as the parameter set. `TorusEuler.contDiffOn_closure_of_uniform_jets`
(`Euler.Torus.Terminal.MixedLimits`) uses the first.

## What stays open

Uniform convergence of the derivatives is a hypothesis. `Euler.Torus.Limit.InductiveLimitAssembly`
proves it for the stages from the bounds (7.4) of the induction. The lemmas give no rate, and they
say nothing about derivatives in the parameter: regularity in time is proved in
`Euler.Torus.Limit.EulerJointRegularity`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace TorusEuler

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform convergence of spatial differentials on an open set identifies the
differential of the velocity limit there.

For maps between real normed spaces and an open set `s`: if `U j → u` and `DU j → D` uniformly on
`s`, and `DU j x` is the derivative of `U j` at each `x ∈ s`, then `D x` is the derivative of `u`
at each `x ∈ s`. It is the one-derivative step of `contDiffOn_of_uniform_spatial_derivatives`.
The proof is Mathlib's theorem on uniform limits of derivatives. -/
theorem hasFDerivAt_of_uniform_spatial_limits
    {s : Set E} (hs : IsOpen s) {U : ℕ → E → G} {u : E → G}
    {DU : ℕ → E → (E →L[ℝ] G)} {D : E → (E →L[ℝ] G)}
    (hU : TendstoUniformlyOn U u atTop s) (hD : TendstoUniformlyOn DU D atTop s)
    (hderiv : ∀ j x, x ∈ s → HasFDerivAt (U j) (DU j x) x)
    {x : E} (hx : x ∈ s) :
    HasFDerivAt u (D x) x :=
  hasFDerivAt_of_tendstoUniformlyOn hs hD hderiv (fun _ hy => hU.tendsto_at hy) hx

/-- Uniform limits of the spatial derivatives of smooth approximants through
a finite order are the corresponding derivatives of the limit on an open set.
Here `p x k` is the candidate limit of the order-`k` derivative at `x`.

The hypotheses: `s` is open, every `U j` is `C^m` on `s`, `U j → u` uniformly on `s`, and for
each `k ≤ m` the derivatives of order `k` of the `U j` converge to `p · k` uniformly on `s`. The
conclusion: `u` is `C^m` on `s`, and its derivative of order `k` is `p · k` on `s` for each
`k ≤ m`. The slice form below is what the limit of the stages uses. The proof shows that `p` is a
Taylor series of `u` up to order `m`: the order zero is the limit of the values, each `p k` has the
derivative `p (k + 1)` by `hasFDerivAt_of_uniform_spatial_limits`, and each `p k` is continuous
as a uniform limit of continuous functions. -/
theorem contDiffOn_of_uniform_spatial_derivatives
    {s : Set E} (hs : IsOpen s) (m : ℕ) {U : ℕ → E → G} {u : E → G}
    {p : E → FormalMultilinearSeries ℝ E G}
    (hU : ∀ j, ContDiffOn ℝ m (U j) s) (hu : TendstoUniformlyOn U u atTop s)
    (hp : ∀ k ≤ m, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (U j))
      (fun x => p x k) atTop s) :
    ContDiffOn ℝ m u s ∧ ∀ k ≤ m, EqOn (iteratedFDeriv ℝ k u) (fun x => p x k) s := by
  have hWithin (k : ℕ) (hk : k ≤ m) :
      TendstoUniformlyOn (fun j => iteratedFDerivWithin ℝ k (U j) s)
        (fun x => p x k) atTop s :=
    (hp k hk).congr (Eventually.of_forall fun j =>
      (iteratedFDerivWithin_of_isOpen (f := U j) k hs).symm)
  have hTaylor (j : ℕ) :
      HasFTaylorSeriesUpToOn m (U j) (ftaylorSeriesWithin ℝ (U j) s) s :=
    (hU j).ftaylorSeriesWithin hs.uniqueDiffOn
  have hpTaylor : HasFTaylorSeriesUpToOn m u p s := by
    constructor
    · intro x hx
      let evalZero := continuousMultilinearCurryFin0 (𝕜 := ℝ) (G := E) (G' := G)
      have hz := evalZero.continuous.continuousAt.tendsto.comp
        ((hWithin 0 (Nat.zero_le m)).tendsto_at hx)
      exact tendsto_nhds_unique_of_eventuallyEq hz (hu.tendsto_at hx)
        (Eventually.of_forall fun j => (hTaylor j).zero_eq x hx)
    · intro k hk x hx
      have hk' : k < m := by exact_mod_cast hk
      let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin k.succ => E) G
      have hD := curry.isometry.uniformContinuous.comp_tendstoUniformlyOn
        (hWithin k.succ (Nat.succ_le_of_lt hk'))
      have hderiv (j : ℕ) (y : E) (hy : y ∈ s) :
          HasFDerivAt (iteratedFDerivWithin ℝ k (U j) s)
            ((iteratedFDerivWithin ℝ k.succ (U j) s y).curryLeft) y :=
        ((hTaylor j).fderivWithin k hk y hy).hasFDerivAt (hs.mem_nhds hy)
      exact (hasFDerivAt_of_uniform_spatial_limits hs (hWithin k hk'.le)
        hD hderiv hx).hasFDerivWithinAt
    · intro k hk
      have hk' : k ≤ m := by exact_mod_cast hk
      exact (hWithin k hk').continuousOn (Frequently.of_forall fun j => (hTaylor j).cont k hk)
  refine ⟨hpTaylor.contDiffOn, fun k hk x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen k hs hx]
  exact (hpTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (by exact_mod_cast hk) hs.uniqueDiffOn hx).symm

/-- Uniform convergence on a product set gives spatial differentiability and
identifies the derivatives on each fixed-parameter slice. The parameter set
may be a closed time slab.

The hypotheses: `s` is open, `I` is any set of parameters, every `U j t` with `t ∈ I` is `C^m` on
`s`, and the values and the spatial derivatives of order `k ≤ m` of the `U j` converge to `u` and
to `p · · k` uniformly on `I ×ˢ s`. The conclusion: for every `t ∈ I` the slice `u t` is `C^m` on
`s` and its derivative of order `k` is `p t · k` on `s`, for each `k ≤ m`.
`exists_inductive_velocity_limit_and_spatial_jets` applies it to the stages, to obtain the
spatial derivatives of the limit velocity at each time. The proof restricts the uniform
convergence to the slice at `t` and applies `contDiffOn_of_uniform_spatial_derivatives`. -/
theorem contDiffOn_slice_of_uniform_spatial_derivatives
    {A : Type*} {I : Set A} {s : Set E} (hs : IsOpen s) (m : ℕ)
    {U : ℕ → A → E → G} {u : A → E → G} {p : A → E → FormalMultilinearSeries ℝ E G}
    (hU : ∀ j t, t ∈ I → ContDiffOn ℝ m (U j t) s)
    (hu : TendstoUniformlyOn (fun j => Function.uncurry (U j))
      (Function.uncurry u) atTop (I ×ˢ s))
    (hp : ∀ k ≤ m, TendstoUniformlyOn
      (fun j (tx : A × E) => iteratedFDeriv ℝ k (U j tx.1) tx.2)
      (fun tx : A × E => p tx.1 tx.2 k) atTop (I ×ˢ s))
    {t : A} (ht : t ∈ I) :
    ContDiffOn ℝ m (u t) s ∧
      ∀ k ≤ m, EqOn (iteratedFDeriv ℝ k (u t)) (fun x => p t x k) s := by
  refine contDiffOn_of_uniform_spatial_derivatives hs m (fun j => hU j t ht) ?_ ?_
  · exact (hu.comp (fun x : E => (t, x))).mono (fun _ hx => ⟨ht, hx⟩)
  · intro k hk
    exact ((hp k hk).comp (fun x : E => (t, x))).mono (fun _ hx => ⟨ht, hx⟩)

end TorusEuler
