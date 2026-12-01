/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/OffOriginLimits.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.PeriodicLift
public import Euler.Torus.Limit.Derivatives
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Limits at the final time on compact sets away from the lattice

A field that is continuous on `[0, T] × K`, with `K` compact, converges to its values at `T`,
uniformly on `K`, as `t ↑ T`. This is `TorusEuler.tendstoUniformlyOn_terminal_of_continuousOn`, and
`TorusEuler.hasOffOriginLimits_timeDerivative_of_dynamics` shows that if `∂ₜu = g` off the lattice
on `[0, T)`, then the limits of `g` away from the lattice are limits of `∂ₜu`.
`TorusEuler.exists_offOrigin_compact_neighborhood` gives a compact set off the lattice a compact
neighbourhood that avoids the lattice. `Euler.Torus.Limit.InductiveLimitAssembly` and
`Euler.Torus.Limit.OffOriginMomentumLimits` use them.

## Motivation

Theorem 1.1 of the paper says that the velocity and its time derivative converge, with all
spatial derivatives, on every compact set that avoids the singular point, as `t ↑ T`. This is
Proposition 8.4 (Section 8.3). This module holds the three general steps that turn convergence
of the stages near such a compact set into the two limit clauses `TorusEuler.HasOffOriginLimits`
of the statement: room around the compact set, the limit of a field that is continuous up to
the final time, and the passage from a field `g` to the time derivative that it equals.
Question `euler-singular-time` of the site.

## The idea

The singular points are the lattice `ℤ³`, a closed set. A compact set `K` in its complement has
a positive distance to it, so a closed neighbourhood of `K` of some radius `r > 0` is still
compact and avoids the lattice. A function that is continuous on the compact set `[0, T] × K` is
uniformly continuous there, so its values at times `t < T` converge to its values at `T`,
uniformly on `K`. Finally, if the time derivative of `u` within `[0, T)` equals a field `g` at
every point off the lattice, then `∂ₜu` and `g` coincide on open sets off the lattice, with all
their spatial derivatives, so the limits of `g` are limits of `∂ₜu`.

## Main results

* **lemma** `TorusEuler.exists_offOrigin_compact_neighborhood`: for every compact `K` in the
  complement of the lattice there is `r > 0` such that the closed `r`-neighbourhood of `K` is
  compact and avoids the lattice, and every point of `K` is farther than `r` from every lattice
  point.
* **lemma** `TorusEuler.tendstoUniformlyOn_terminal_of_continuousOn`: for metric spaces, `T ≥ 0`
  and a compact `K`: if `(t, x) ↦ w t x` is continuous on `[0, T] × K`, then `w t → w T` uniformly
  on `K` as `t → T` within `[0, T)`.
* **all** `TorusEuler.hasOffOriginLimits_timeDerivative_of_dynamics`: for all fields `u` and `g`:
  if for every `t ∈ [0, T)` and every `x` off the lattice the function `s ↦ u s x` has the
  derivative `g t x` within `[0, T)` at `t`, and `g` has limits away from the lattice at `T`, then
  `timeDerivative T u` has limits away from the lattice at `T`.

## Relations

The module uses the lattice and its complement from `Euler.Torus.Statement` and
`Euler.Torus.Flow.PeriodicLift`. `TorusEuler.hasOffOriginLimits_of_inductive_velocity_jets`
(`Euler.Torus.Limit.InductiveLimitAssembly`) uses the first two lemmas for the limits of the
velocity. The first is also used for the far part of the pressure
(`Euler.Torus.Limit.OffOriginPressure`, `Euler.Torus.Limit.OffOriginMultiplierKernel`) and in
`Euler.Torus.Terminal.MixedLimits`. `TorusEuler.IsEulerSolution.hasOffOriginLimits_timeDerivative`
(`Euler.Torus.Limit.OffOriginMomentumLimits`) applies the third with
`g = -((u·∇)u + ∇p)`, the right side of the momentum equation.

## What stays open

The continuity up to the final time and the limits of `g` are hypotheses. For the velocity they
are proved in `Euler.Torus.Limit.InductiveLimitAssembly`; for the pressure gradient in
`Euler.Torus.Limit.OffOriginPressureAssembly`. Nothing is said at the lattice points, and no rate
of convergence is given.
-/

@[expose] public section

open Filter Metric Set
open scoped ContDiff Topology

namespace TorusEuler

/-- A compact subset of the punctured lift has a compact neighborhood
uniformly separated from the singular lattice.

For every compact `K ⊆ offOrigin` there is `r > 0` such that the closed `r`-neighbourhood of `K`
is compact and contained in `offOrigin`, contains the open `r`-neighbourhood of `K`, and every
point of `K` has distance larger than `r` to every lattice point. The limits away from the
lattice use the neighbourhood as the open set on which the limit is smooth, and the far part of
the pressure uses the distance `r`. The proof: `offOrigin` is open, so a closed thickening of the
compact set `K` fits inside it. -/
theorem exists_offOrigin_compact_neighborhood {K : Set Vec3}
    (hK : IsCompact K) (hKo : K ⊆ offOrigin) :
    ∃ r > (0 : ℝ), IsCompact (cthickening r K) ∧
      K ⊆ thickening r K ∧ thickening r K ⊆ cthickening r K ∧
      cthickening r K ⊆ offOrigin ∧
      ∀ x ∈ K, ∀ n : Fin 3 → ℤ, r < dist (latticeVector n) x := by
  obtain ⟨r, hr, hro⟩ := hK.exists_cthickening_subset_open isOpen_offOrigin hKo
  refine ⟨r, hr, hK.cthickening, self_subset_thickening hr K, thickening_subset_cthickening r K,
    hro, fun x hx n => lt_of_not_ge ?_⟩
  intro hn
  exact (hro (mem_cthickening_of_dist_le _ _ r K hx hn)) (mem_range_self n)

/-- A continuous spatial field on a closed slab over a compact set
converges uniformly to its terminal trace.

For metric spaces `X` and `Y`, a time `T ≥ 0` and a compact set `K ⊆ X`: if `(t, x) ↦ w t x` is
continuous on `[0, T] × K`, then `w t → w T` uniformly on `K` as `t → T` within `[0, T)`. Applied
to the spatial derivatives of the limit velocity it gives the limits of the velocity away from
the lattice. The proof: a continuous function on the compact set `[0, T] × K` is uniformly
continuous. -/
theorem tendstoUniformlyOn_terminal_of_continuousOn
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {T : ℝ} (hT : 0 ≤ T) {K : Set X} (hK : IsCompact K) {w : ℝ → X → Y}
    (hw : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ K)) :
    TendstoUniformlyOn w (w T) (𝓝[Ico 0 T] T) K := by
  have hu := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hw
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  have htime : ∀ᶠ t in 𝓝[Ico 0 T] T, t ∈ ball T δ :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds T hδ)
  filter_upwards [self_mem_nhdsWithin, htime] with t ht hdist x hx
  exact hclose (x := (T, x)) (y := (t, x)) ⟨⟨hT, le_rfl⟩, hx⟩
    ⟨⟨ht.1, ht.2.le⟩, hx⟩ (by simpa only [dist_prod_same_right, dist_comm T t, mem_ball] using hdist)

/-- A preterminal time derivative can be identified by within-interval
dynamics. Its spatial limits follow from those of the identified field.

Let `u` and `g` be fields depending on time. If for every `t ∈ [0, T)` and every `x` in
`offOrigin` the function `s ↦ u s x` has the derivative `g t x` within `[0, T)` at `t`, and if
`HasOffOriginLimits T g` holds, then `HasOffOriginLimits T (timeDerivative T u)` holds, with the
same open sets and the same limit functions. `IsEulerSolution.hasOffOriginLimits_timeDerivative`
uses it to obtain the limits of `∂ₜu` from those of `(u·∇)u + ∇p`. The proof: on each open set
off the lattice `timeDerivative T u t` and `g t` are the same function, so their iterated
derivatives agree there. -/
theorem hasOffOriginLimits_timeDerivative_of_dynamics
    {T : ℝ} {u g : Velocity}
    (hdynamics : ∀ t ∈ Ico 0 T, ∀ x ∈ offOrigin,
      HasDerivWithinAt (fun s => u s x) (g t x) (Ico 0 T) t)
    (hg : HasOffOriginLimits T g) :
    HasOffOriginLimits T (timeDerivative T u) := by
  intro K hK hKo m
  obtain ⟨U, v, hU, hKU, hUo, hv, hlim⟩ := hg K hK hKo m
  refine ⟨U, v, hU, hKU, hUo, hv, fun k hk => (hlim k hk).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro x hx
  have hxU := hKU hx
  have heq : EqOn (g t) (timeDerivative T u t) U := fun y hy =>
    ((hdynamics t ht y (hUo hy)).derivWithin (uniqueDiffOn_Ico _ _ t ht)).symm
  rw [← iteratedFDerivWithin_of_isOpen k hU hxU,
    ← iteratedFDerivWithin_of_isOpen k hU hxU]
  exact iteratedFDerivWithin_congr heq hxU k

end TorusEuler
