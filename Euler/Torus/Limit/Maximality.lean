/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/Maximality.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Statement
public import Mathlib.Tactic.FinCases

/-!
# Blowup of the vorticity at the origin excludes a continuation

A smooth continuation beyond `T` would make the vorticity at the origin continuous at `t = T`, so it
cannot exist when that vorticity tends to infinity as `t ↑ T`.
`TorusEuler.IsEulerSolution.isMaximal_of_tendsto_curl_atTop` proves it: if `(u, p)` is a solution on
`[0, T)` and `‖curl (u t) 0‖ → ∞` as `t ↑ T`, then no solution `(v, q)` on a longer `[0, S)` has
`v t = u t` on `[0, T)`. `Euler.Torus.Limit.TerminalIntegrals` uses it for the maximality clause of
`TorusEuler.EulerSingularityWitness`, and the proof uses no uniqueness theorem.

## Motivation

Can a solution whose vorticity at the origin tends to infinity as `t ↑ T` be continued as a
smooth solution beyond `T`? It cannot. This is the implication in Corollary 8.3 of the paper
(Section 8.2) that identifies the final time of the construction with the maximal time of
existence, and it gives the clause of Theorem 1.1 that the solution is maximal.
Question `euler-lifespan` of the site.

## The idea

Suppose `(v, q)` is a smooth periodic solution on `[0, S)` with `S > T` that agrees with `u` on
`[0, T)`. Then `v` is smooth near the point `(T, 0)`, so `curl v(t, 0)` is continuous at `t = T`
and has a finite limit there. For `t < T` it equals `curl u(t, 0)`, which tends to infinity. A
function cannot have both limits along the same nontrivial filter. The argument uses no
uniqueness theorem: the continuation is assumed to agree with `u` before `T`.

## Main results

* **all** `TorusEuler.IsEulerSolution.isMaximal_of_tendsto_curl_atTop`: every smooth periodic
  Euler solution `(u, p)` on `[0, T)` with `|curl u(t, 0)| → ∞` as `t ↑ T` is maximal: for no
  `S > T` is there a solution `(v, q)` on `[0, S)` with `v t = u t` for all `t ∈ [0, T)`.
* **lemma** `TorusEuler.continuous_curlOfDerivative`: the curl of a velocity gradient is a
  continuous function of the gradient.

## Relations

The module uses the definitions of `Euler.Torus.Statement` and its lemma
`TorusEuler.terminalTime_neBot`, which says that the limit `t ↑ T` is not an empty notion.
`TorusEuler.theorem11Witness_of_solution_and_terminal_bounds`
(`Euler.Torus.Limit.TerminalIntegrals`) uses the theorem for the maximality clause of the
conclusions of Theorem 1.1. `TorusEuler.EulerSingularityWitness.not_exists_longer`
(`Euler.Torus.Outline`) combines maximality with the uniqueness theorem
`TorusEuler.IsEulerSolution.velocity_eq_on_common_interval`: the datum has no smooth periodic
solution on any longer interval. The continuity of the curl is also used in
`Euler.Torus.Limit.TerminalCurlIntegral` and `Euler.Torus.Limit.TerminalIntegrals`.

## What stays open

The blowup of the vorticity at the origin is a hypothesis. It is proved for the limit of the
stages in `Euler.Torus.Limit.InductiveStages`. The theorem excludes continuations
that are smooth periodic solutions in the sense of `TorusEuler.IsEulerSolution` and agree with
`u` on `[0, T)`. It says nothing about weaker notions of solution. The paper states the result
for the maximal classical solution of the datum, which the classical theory provides; here no
existence theorem for the Euler equations is used.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace TorusEuler

/-- The curl is a continuous function of the velocity gradient: `curlOfDerivative`, which reads
the curl off the matrix of a linear map of `ℝ³`, is continuous in the operator norm. It gives
the continuity in time of the vorticity at the origin of a smooth solution. The proof: each
coordinate of the curl is a difference of two entries of the matrix. -/
theorem continuous_curlOfDerivative :
    Continuous (curlOfDerivative : (Vec3 →L[ℝ] Vec3) → Vec3) := by
  have hcoord (j i : Fin 3) :
      Continuous (fun D : Vec3 →L[ℝ] Vec3 => (D (EuclideanSpace.single j 1)) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
      (continuous_id.clm_apply continuous_const)
  unfold curlOfDerivative
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (hcoord 1 2).sub (hcoord 2 1)
  · exact (hcoord 2 0).sub (hcoord 0 2)
  · exact (hcoord 0 1).sub (hcoord 1 0)

/-- The maximal-lifespan implication of Corollary 8.3.

Let `(u, p)` be a smooth periodic Euler solution on `[0, T)` in the sense of `IsEulerSolution`.
If `‖curl (u t) 0‖ → ∞` as `t ↑ T` within `[0, T)`, then `(u, p)` is maximal: for no `S > T` is
there a solution `(v, q)` on `[0, S)` with `v t = u t` for all `t ∈ [0, T)`. This gives the
maximality clause of Theorem 1.1. The proof: such a `v` is smooth near `(T, 0)`, so
`‖curl (v t) 0‖` is continuous at `t = T`; it agrees with `‖curl (u t) 0‖` on `[0, T)`, which
therefore has a finite limit as `t ↑ T`, and this contradicts the divergence. -/
theorem IsEulerSolution.isMaximal_of_tendsto_curl_atTop
    {T : ℝ} {u : Velocity} {p : Pressure} (hu : IsEulerSolution T u p)
    (hblowup : Tendsto (fun t => ‖curl (u t) 0‖) (𝓝[Ico 0 T] T) atTop) :
    IsMaximalEulerSolution T u p := by
  refine ⟨hu, ?_⟩
  rintro S hTS ⟨v, q, hv, hagree⟩
  -- the continuation `v` is smooth on a neighbourhood of the point `(T, 0)`
  have htime : Ico 0 S ∈ 𝓝 T :=
    mem_of_superset (Ioo_mem_nhds hu.time_pos hTS) Ioo_subset_Ico_self
  have hslab : Ico 0 S ×ˢ (univ : Set Vec3) ∈ 𝓝 (T, (0 : Vec3)) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod htime univ_mem
  have hsmooth : ContDiffAt ℝ ∞ (Function.uncurry v) (T, (0 : Vec3)) :=
    hv.smooth_velocity.contDiffAt hslab
  have hderiv : ContinuousAt (fun t => fderiv ℝ (v t) (0 : Vec3)) T :=
    (hsmooth.fderiv (g := fun _ => (0 : Vec3)) (m := 0) contDiffAt_const (by simp)).continuousAt
  have hcurl : ContinuousAt (fun t => ‖curl (v t) 0‖) T :=
    (continuous_curlOfDerivative.continuousAt.comp hderiv).norm
  -- so the vorticity of `u` at the origin has a finite limit as `t ↑ T`
  have hfinite : Tendsto (fun t => ‖curl (u t) 0‖) (𝓝[Ico 0 T] T)
      (𝓝 ‖curl (v T) 0‖) := by
    apply (hcurl.continuousWithinAt : ContinuousWithinAt _ (Ico 0 T) T).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hagree t ht]
  let _ := terminalTime_neBot hu.time_pos
  exact (not_tendsto_atTop_of_tendsto_nhds hfinite) hblowup

end TorusEuler
