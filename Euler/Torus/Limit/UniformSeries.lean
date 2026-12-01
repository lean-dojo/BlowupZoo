/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/UniformSeries.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Uniform limits from summable increments

If `dist (F n x) (F (n + 1) x) ≤ b n` on a set and `∑ b n` converges, then `F n` converges uniformly
on the set, and the distance to the limit is at most the tail of the series. The lemma
`TorusEuler.exists_uniformLimit_of_summable_increments` gives a limit `f` with
`dist (F n x) (f x) ≤ ∑' k, b (n + k)`, for values in a complete metric space.
`TorusEuler.exists_continuousOn_uniformLimit_of_summable_increments` adds that `f` is continuous
when every `F n` is. `Euler.Torus.Limit.InductiveLimitAssembly` uses both and
`Euler.Torus.Terminal.MixedLimits` the first.

## Motivation

The stages change from one step to the next by an amount that is at most `1/λ_{n+1}` in the
norms that the induction controls. Why do they converge, and how far is a stage from the limit?
This is the first step of Section 8 of the paper: the increments are summable, so the stages
converge uniformly, with an error bounded by the tail of the series. The same step gives the
convergence of the spatial derivatives in Propositions 8.1 and 8.4.

## The idea

If `dist (F n x) (F (n + 1) x) ≤ b n` for all `x` in a set and `∑ b n` converges, then at each
point the sequence `F n x` is a Cauchy sequence, and its limit `f x` satisfies
`dist (F n x) (f x) ≤ ∑_{k ≥ 0} b (n + k)`. The right side does not depend on `x` and tends to
zero, so the convergence is uniform on the set. A uniform limit of continuous functions is
continuous.

## Main results

* **lemma** `TorusEuler.exists_uniformLimit_of_summable_increments`: for functions `F n` on any
  type with values in a metric space in which Cauchy sequences converge, a set `s` and a
  summable sequence `b`: if `dist (F n x) (F (n + 1) x) ≤ b n` for all `n ≥ N` and `x ∈ s`, then
  there is `f` with `F n → f` uniformly on `s` and `dist (F n x) (f x) ≤ ∑' k, b (n + k)` for
  `n ≥ N` and `x ∈ s`.
* **lemma** `TorusEuler.exists_continuousOn_uniformLimit_of_summable_increments`: if moreover
  every `F n` is continuous on `s`, the limit `f` is continuous on `s`.

## Relations

The module uses Mathlib only. `TorusEuler.exists_inductive_velocity_limit_and_spatial_jets`
(`Euler.Torus.Limit.InductiveLimitAssembly`) applies the second lemma to the velocities of the
stages, with `b n = 2/λ_{n+1}`, and the first to each of their spatial derivatives where the
oscillations vanish. `Euler.Torus.Terminal.MixedLimits` uses the first for the derivatives in
time and space.

## What stays open

The bounds for the increments are hypotheses; for the stages they are the bounds (7.4) of
Theorem 7.1. The lemmas say nothing about derivatives of the limit: that is
`Euler.Torus.Limit.Derivatives`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TorusEuler

/-- Summable uniform bounds on consecutive increments give uniform convergence
on the set and a pointwise tail bound, as used in §8.

Let `F n` be functions on a type `α` with values in a metric space in which Cauchy sequences
converge, `s` a set of `α`, `b` a summable real sequence and `N` an index. If
`dist (F n x) (F (n + 1) x) ≤ b n` for all `n ≥ N` and all `x ∈ s`, then there is a function `f`
such that `F n → f` uniformly on `s`, and `dist (F n x) (f x) ≤ ∑' k, b (n + k)` for all `n ≥ N`
and `x ∈ s`. With `b n = 1/λ_{n+1}` this is the convergence of the stages and of their
derivatives, with the tail `2/λ_{n+1}` of the paper. The proof: at each point the sequence is
Cauchy by comparison with the series, and the tail bound, which is uniform in `x`, tends to
zero. -/
theorem exists_uniformLimit_of_summable_increments
    {α E : Type*} [MetricSpace E] [CompleteSpace E] {s : Set α}
    {F : ℕ → α → E} {b : ℕ → ℝ} (N : ℕ) (hb : Summable b)
    (hstep : ∀ n ≥ N, ∀ x ∈ s, dist (F n x) (F (n + 1) x) ≤ b n) :
    ∃ f : α → E, TendstoUniformlyOn F f atTop s ∧
      ∀ n ≥ N, ∀ x ∈ s, dist (F n x) (f x) ≤ ∑' k, b (n + k) := by
  classical
  have hshift (n : ℕ) (hn : N ≤ n) (x : α) (hx : x ∈ s) :
      ∀ k : ℕ, dist (F (k + n) x) (F (k.succ + n) x) ≤ b (k + n) := by
    intro k
    rw [Nat.succ_add]
    exact hstep (k + n) (hn.trans (Nat.le_add_left n k)) x hx
  have hpoint (x : α) (hx : x ∈ s) : ∃ y, Tendsto (fun n => F n x) atTop (𝓝 y) := by
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable _ (hshift N le_rfl x hx) ((summable_nat_add_iff N).2 hb))
    exact ⟨y, (tendsto_add_atTop_iff_nat N).1 hy⟩
  let f (x : α) : E := if hx : x ∈ s then (hpoint x hx).choose else F 0 x
  have hf (x : α) (hx : x ∈ s) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    simpa only [f, dite_eq_left hx] using (hpoint x hx).choose_spec
  have htail (n : ℕ) (hn : N ≤ n) (x : α) (hx : x ∈ s) :
      dist (F n x) (f x) ≤ ∑' k, b (n + k) := by
    have hFn := (hf x hx).comp (tendsto_add_atTop_nat n)
    simpa only [zero_add, Nat.add_comm] using dist_le_tsum_of_dist_le_of_tendsto₀
      (fun k => b (k + n)) (hshift n hn x hx) ((summable_nat_add_iff n).2 hb) hFn
  refine ⟨f, Metric.tendstoUniformlyOn_iff.2 ?_, htail⟩
  intro ε hε
  have hbTail : Tendsto (fun n => ∑' k, b (n + k)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using (tendsto_sum_nat_add (f := b))
  filter_upwards [eventually_ge_atTop N, Metric.tendsto_nhds.mp hbTail ε hε] with n hn hεn x hx
  rw [Real.dist_eq, sub_zero] at hεn
  rw [dist_comm]
  exact ((htail n hn x hx).trans (le_abs_self _)).trans_lt hεn

/-- Continuity on a set passes to the uniform limit of the increment series: under the
hypotheses of `exists_uniformLimit_of_summable_increments`, if `α` is a topological space and
every `F n` is continuous on `s`, then the limit `f` can be taken continuous on `s`, with the
same uniform convergence and the same tail bound. The limit velocity of the stages, continuous
up to the final time, is obtained from this lemma. -/
theorem exists_continuousOn_uniformLimit_of_summable_increments
    {α E : Type*} [TopologicalSpace α] [MetricSpace E] [CompleteSpace E] {s : Set α}
    {F : ℕ → α → E} {b : ℕ → ℝ} (N : ℕ) (hb : Summable b)
    (hstep : ∀ n ≥ N, ∀ x ∈ s, dist (F n x) (F (n + 1) x) ≤ b n)
    (hF : ∀ n, ContinuousOn (F n) s) :
    ∃ f : α → E, ContinuousOn f s ∧ TendstoUniformlyOn F f atTop s ∧
      ∀ n ≥ N, ∀ x ∈ s, dist (F n x) (f x) ≤ ∑' k, b (n + k) := by
  obtain ⟨f, hf, htail⟩ := exists_uniformLimit_of_summable_increments N hb hstep
  exact ⟨f, hf.continuousOn (Frequently.of_forall hF), hf, htail⟩

end TorusEuler
