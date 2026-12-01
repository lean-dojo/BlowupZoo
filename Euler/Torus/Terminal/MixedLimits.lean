/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMixedLimits.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Limit.InductiveStages
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smoothness up to the final time from summable bounds for the increments

A uniform limit of smooth functions whose derivatives of every order converge uniformly on the
closure of a convex open set is smooth on the closure.
`TorusEuler.InductiveEulerStages.terminal_joint_jets_of_increment_bounds` applies this to the
stages: summable bounds for the joint derivatives of their increments on `[0, T]` times a closed
ball make the uniform limit `u` smooth there.
`TorusEuler.InductiveEulerStages.HasTerminalMixedIncrementBounds` states the bounds `λ_{n+1}⁻¹` for
the increments without their oscillations, at every order in time and space, for large `n`.
`Euler.Torus.Terminal.MixedStageLimits` uses both.

## Motivation

Section 3 of the auxiliary note on terminal smoothness proves the auxiliary theorem from
Lemma 1.2. Near a compact set away from the origin only finitely many oscillations `O_j` are
present, the bounds (1.2) for the other part of the increments are summable, and so the
sequence `U_j` converges there with every derivative in time and space, up to the time `T_∞`.
Which statements make this argument rigorous? This module states the conclusion of Lemma 1.2
for a family of stages, proves that a uniform limit with uniformly convergent derivatives of
every order is smooth up to the boundary of a convex open set, and removes the oscillation near
a point away from the lattice. It serves the auxiliary theorem on terminal smoothness.

## The idea

Let smooth functions `U_j` converge uniformly on the closure of a convex open set, together with
their derivatives of every order. In the open set the limits of the derivatives are the
derivatives of the limit, by the theorem on uniform limits of derivatives. At a boundary point
the limit of the derivatives of order `k + 1` is continuous on the closure, and the set is
convex, so the limit of the derivatives of order `k` is differentiable within the closure with
that derivative. So the limits form a Taylor series of the limit function on the closure, and
the limit is smooth there. If the differences of consecutive `U_j` have summable bounds at each
order, the derivatives converge uniformly. For the stages: the oscillation `O_{n+1}` lives
within the distance `λ_n⁻¹` of the lattice, so on a small ball about a point away from the
lattice it vanishes for all large `n`, during the whole time interval of the stage. There the
bound of Lemma 1.2 is a bound for all mixed derivatives of `U_{n+1} - U_n`.

## Main results

* **definition** `TorusEuler.InductiveEulerStages.HasTerminalMixedIncrementBounds`: the
  conclusion of Lemma 1.2 for a family of stages: for all `q` and `m` and for all large `n`, at
  every time `t ∈ [0, S_{n+1}]` the time derivative of order `q`, at a fixed point and within
  `[0, S_{n+1}]`, of `U_{n+1} - U_n - O_{n+1}` is of class `C^{m,1/2}` in space with norm at most
  `λ_{n+1}⁻¹`.
* **lemma** `TorusEuler.contDiffOn_closure_of_uniform_jets`: let `s` be open and convex with a
  closure of unique differentiability, let `U_j` be smooth on the closure, and let `U_j` and,
  for every `k`, their derivatives of order `k` within the closure converge uniformly on the
  closure, to `u` and to `p · k`. Then `u` is smooth on the closure and its derivative of order
  `k` within the closure is `p · k`.
* **lemma** `TorusEuler.contDiffOn_closure_of_summable_jet_increments`: the same conclusion, with
  uniform convergence of all derivatives, when for each `k` the differences of the derivatives
  of order `k` of consecutive `U_j` are bounded on the closure, for large `j`, by the terms of a
  convergent series.
* **family** `TorusEuler.InductiveEulerStages.eventually_mixed_increment_le_near_offOrigin`: for
  every family of stages with the bounds of Lemma 1.2 and with `λ_n⁻¹ → 0`, every point `c` away
  from the lattice has a radius `r > 0` such that, for all `q`, `m` and all large `n`, the mixed
  derivative of `U_{n+1} - U_n` with `q` time and `m` spatial derivatives is at most `λ_{n+1}⁻¹`
  on `[0, S_{n+1}]` times the closed ball of radius `r` about `c`.
* **family** `TorusEuler.InductiveEulerStages.terminal_joint_jets_of_increment_bounds`: for a
  family of stages with `0 < T ≤ S_j` and `S_{j+1} ≤ S_j` for all `j`, whose velocities converge
  uniformly on `[0, T] × ℝ³` to `u`: if on `[0, T]` times a closed ball of positive radius the
  joint derivatives of each order `k` of `U_{j+1} - U_j` are bounded, for large `j`, by the terms
  of a convergent series, then `u` is smooth on that cylinder and the joint derivatives of the
  `U_j` converge uniformly to those of `u` there.

## Relations

The module uses `TorusEuler.hasFDerivAt_of_uniform_spatial_limits`
(`Euler.Torus.Limit.Derivatives`), `TorusEuler.exists_uniformLimit_of_summable_increments`
(`Euler.Torus.Limit.UniformSeries`), `TorusEuler.exists_offOrigin_compact_neighborhood`
(`Euler.Torus.Limit.OffOriginLimits`), and the record `TorusEuler.InductiveEulerStages`
(`Euler.Torus.Limit.InductiveStages`) with its fields `smooth` and
`oscillation_support`. The definition strengthens the field `correction_bound` of that record,
which is the second bound of (7.4): there the time order is zero and `m` is at most the order
`q_{n+1}` of the stage. `TorusEuler.InductiveEulerStages.terminalTimeBounds_of_step` proves the
definition from the step of the induction on the time order, and it is a clause of
`TorusEuler.AuxiliaryTerminalSmoothness`. The two results on stages are combined in
`TorusEuler.InductiveEulerStages.terminal_joint_jets_locally_of_mixed_increment_bounds`.

## What stays open

`HasTerminalMixedIncrementBounds` is only a definition here; it is proved for the scheduled
constructions in the other modules of this folder. The uniform convergence of the velocities
on `[0, T] × ℝ³` and the summable bounds for the joint derivatives are hypotheses of
`terminal_joint_jets_of_increment_bounds`; the first comes from the limit theorem of Section 8,
the second from Lemma 1.2 by `TorusEuler.norm_iteratedFDerivWithin_uncurry_le_of_mixed`. The
note states the convergence in `C^q([0, T_∞]; C^m(K))` for compact sets `K`; here it is joint
smoothness on `[0, T]` times a closed ball about each point away from the lattice.
-/

@[expose] public section

open Filter Metric Set
open scoped ContDiff Topology

namespace TorusEuler

namespace InductiveEulerStages

/-- The mixed-derivative increment bound in the terminal smoothness note.
Time differentiation is at a fixed Eulerian spatial point and uses the
closed slab of the child stage. In detail: a family `s` of stages has the property when for all
`q` and `m` there is an index from which on, for every `n` and every time `t ∈ [0, S_{n+1}]`, the
field `x ↦ ∂ₜ^q (U_{n+1} - U_n - O_{n+1})(t, x)` is of class `C^{m,1/2}` on `ℝ³` with norm at most
`λ_{n+1}⁻¹`. This is the conclusion (1.2) of Lemma 1.2 of the auxiliary note, with the index `j`
of the note equal to `n + 1`; the starting index may depend on `q` and `m`. It is a clause of
`AuxiliaryTerminalSmoothness`, and `terminal_contDiffOn_of_mixed_increment_bounds` derives from
it the smoothness of the limit up to the final time away from the lattice. -/
def HasTerminalMixedIncrementBounds (s : InductiveEulerStages) : Prop :=
  ∀ q m : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (s.slab (n + 1)),
    let v (x : Vec3) := iteratedDerivWithin q
      (fun r => s.velocity (n + 1) r x - s.velocity n r x - s.oscillation (n + 1) r x)
      (Icc 0 (s.slab (n + 1))) t
    SpatialHolderHalf m v ∧ spatialHolderHalfNorm m v ≤ (s.frequency (n + 1))⁻¹

end InductiveEulerStages

section UniformDerivatives

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform limits of smooth functions and all their derivatives on the
closure of a convex open region are smooth up to the boundary. Here the
derivatives of the approximants are taken within the closed region. In detail: let `s` be an
open convex set of a normed space whose closure has unique derivatives, and let `U j` be smooth
on the closure of `s`. Assume that `U j → u` uniformly on the closure and that, for every `k`,
the derivatives of order `k` of `U j` within the closure converge uniformly on the closure to
`x ↦ p x k`. Then `u` is smooth on the closure of `s`, and its derivative of order `k` within the
closure is `p · k`. `contDiffOn_closure_of_summable_jet_increments` supplies the limits `p` from
summable bounds. The proof shows that `p` is a Taylor series of `u` on the closure: in `s` by
the theorem on uniform limits of derivatives, and at the boundary because a function that is
differentiable in a convex open set, with a derivative that has a continuous extension to the
closure, is differentiable within the closure. -/
theorem contDiffOn_closure_of_uniform_jets
    {s : Set E} (hs : IsOpen s) (hconv : Convex ℝ s)
    (hunique : UniqueDiffOn ℝ (closure s))
    {U : ℕ → E → F} {u : E → F} {p : E → FormalMultilinearSeries ℝ E F}
    (hU : ∀ j, ContDiffOn ℝ ∞ (U j) (closure s))
    (hu : TendstoUniformlyOn U u atTop (closure s))
    (hp : ∀ k : ℕ, TendstoUniformlyOn
      (fun j => iteratedFDerivWithin ℝ k (U j) (closure s)) (fun x => p x k) atTop (closure s)) :
    ContDiffOn ℝ ∞ u (closure s) ∧
      ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k u (closure s)) (fun x => p x k) (closure s) := by
  have hTaylor (j : ℕ) :
      HasFTaylorSeriesUpToOn ∞ (U j) (ftaylorSeriesWithin ℝ (U j) (closure s)) (closure s) :=
    (hU j).ftaylorSeriesWithin hunique
  have hlt (k : ℕ) : (k : ℕ∞ω) < ∞ := by exact_mod_cast ENat.natCast_lt_top k
  -- the limits `p` are a Taylor series of `u` on the closure
  have hpTaylor : HasFTaylorSeriesUpToOn ∞ u p (closure s) := by
    apply (hasFTaylorSeriesUpToOn_top_iff' (by rfl)).2
    constructor
    -- order zero: `p · 0` is the limit `u` of the values
    · intro x hx
      let evalZero := continuousMultilinearCurryFin0 (𝕜 := ℝ) (G := E) (G' := F)
      have hz := evalZero.continuous.continuousAt.tendsto.comp ((hp 0).tendsto_at hx)
      exact tendsto_nhds_unique_of_eventuallyEq hz (hu.tendsto_at hx)
        (Eventually.of_forall fun j => (hTaylor j).zero_eq x hx)
    -- order `k + 1`: `p · (k + 1)` is the derivative of `p · k`, first in `s`, then on the closure
    · intro k x hx
      let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin k.succ => E) F
      have hD := curry.isometry.uniformContinuous.comp_tendstoUniformlyOn (hp k.succ)
      have hderiv (j : ℕ) (y : E) (hy : y ∈ s) :
          HasFDerivAt (iteratedFDerivWithin ℝ k (U j) (closure s))
            ((iteratedFDerivWithin ℝ k.succ (U j) (closure s) y).curryLeft) y :=
        ((hTaylor j).fderivWithin k (hlt k) y (subset_closure hy)).hasFDerivAt
          (mem_of_superset (hs.mem_nhds hy) subset_closure)
      have hOpen (y : E) (hy : y ∈ s) :
          HasFDerivAt (fun z => p z k) ((p y k.succ).curryLeft) y :=
        hasFDerivAt_of_uniform_spatial_limits hs ((hp k).mono subset_closure)
          (hD.mono subset_closure) hderiv hy
      have hc (i : ℕ) : ContinuousOn (fun z => p z i) (closure s) :=
        (hp i).continuousOn
          (Frequently.of_forall fun j => (hTaylor j).cont i (hlt i).le)
      have hct : ContinuousOn (fun z => (p z k.succ).curryLeft) (closure s) :=
        curry.continuous.comp_continuousOn (hc k.succ)
      refine hasFDerivWithinAt_closure_of_tendsto_fderiv
        (fun y hy => (hOpen y hy).differentiableAt.differentiableWithinAt)
        hconv hs (fun y hy => (hc k y hy).mono subset_closure) ?_
      apply ((hct x hx).mono subset_closure).tendsto.congr'
      exact eventually_nhdsWithin_of_forall fun y hy => (hOpen y hy).fderiv.symm
  exact ⟨hpTaylor.contDiffOn, fun k x hx =>
    (hpTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn
      (hlt k).le hunique hx).symm⟩

/-- Summable consecutive differences at each derivative order give smoothness
on a closed convex slab. The given limit identifies the zero-order series. In detail: let `s` be
an open convex set whose closure has unique derivatives, let `U j` be smooth on the closure with
values in a Banach space, and let `U j → u` uniformly on the closure. Assume that for every `k`
there is a summable sequence `b` such that, for all large `j` and all points of the closure, the
derivatives of order `k` of `U j` and of `U (j + 1)` within the closure differ by at most `b j`.
Then `u` is smooth on the closure, and for every `k` the derivatives of order `k` of the `U j`
converge uniformly on the closure to that of `u`.
`InductiveEulerStages.terminal_joint_jets_of_increment_bounds` applies this to the stages on a
time interval times a ball. The proof obtains the limits of the derivatives from
`exists_uniformLimit_of_summable_increments` and applies `contDiffOn_closure_of_uniform_jets`. -/
theorem contDiffOn_closure_of_summable_jet_increments [CompleteSpace F]
    {s : Set E} (hs : IsOpen s) (hconv : Convex ℝ s)
    (hunique : UniqueDiffOn ℝ (closure s))
    {U : ℕ → E → F} {u : E → F}
    (hU : ∀ j, ContDiffOn ℝ ∞ (U j) (closure s))
    (hu : TendstoUniformlyOn U u atTop (closure s))
    (hinc : ∀ k : ℕ, ∃ b : ℕ → ℝ, Summable b ∧ ∀ᶠ j in atTop, ∀ z ∈ closure s,
      dist (iteratedFDerivWithin ℝ k (U j) (closure s) z)
        (iteratedFDerivWithin ℝ k (U (j + 1)) (closure s) z) ≤ b j) :
    ContDiffOn ℝ ∞ u (closure s) ∧ ∀ k : ℕ, TendstoUniformlyOn
      (fun j => iteratedFDerivWithin ℝ k (U j) (closure s))
      (iteratedFDerivWithin ℝ k u (closure s)) atTop (closure s) := by
  have h (k : ℕ) : ∃ v : E → (E [×k]→L[ℝ] F), TendstoUniformlyOn
      (fun j => iteratedFDerivWithin ℝ k (U j) (closure s)) v atTop (closure s) := by
    obtain ⟨b, hb, hstep⟩ := hinc k
    obtain ⟨N, hN⟩ := eventually_atTop.1 hstep
    obtain ⟨v, hv, _⟩ := exists_uniformLimit_of_summable_increments N hb hN
    exact ⟨v, hv⟩
  choose v hv using h
  obtain ⟨hSmooth, hIdent⟩ := contDiffOn_closure_of_uniform_jets hs hconv hunique hU hu
    (p := fun x k => v k x) hv
  exact ⟨hSmooth, fun k => (hv k).congr_right (fun x hx => (hIdent k hx).symm)⟩

end UniformDerivatives

namespace InductiveEulerStages

/-- Near each point of the punctured lift, the mixed-derivative estimate
for the correction is eventually an estimate for the full increment.
The oscillation vanishes on the neighborhood throughout the child slab. In detail: let `s` be a
family of stages with `HasTerminalMixedIncrementBounds` and with `λ_n⁻¹ → 0`, and let `c` be a
point away from the lattice. Then there is `r > 0` such that for all `q` and `m` and all large
`n`, for every `t ∈ [0, S_{n+1}]` and every `x` in the closed ball of radius `r` about `c`, the
spatial derivative of order `m` at `x` of `y ↦ ∂ₜ^q (U_{n+1} - U_n)(t, y)` has norm at most
`λ_{n+1}⁻¹`. This is the step of Section 3 of the auxiliary note that says that only finitely
many oscillations meet a neighborhood of a compact set away from the origin;
`terminal_joint_jets_locally_of_mixed_increment_bounds` uses it. The proof takes `r` a quarter of
a distance `R` from `c` to the lattice: once `λ_n⁻¹ < R / 2`, the support of `O_{n+1}`, which is
within `λ_n⁻¹` of the lattice, does not meet the ball of radius `R / 2` about `c`. -/
theorem eventually_mixed_increment_le_near_offOrigin (s : InductiveEulerStages)
    (hBounds : s.HasTerminalMixedIncrementBounds)
    (hRadius : Tendsto (fun n => (s.frequency n)⁻¹) atTop (𝓝 0))
    {c : Vec3} (hc : c ∈ offOrigin) :
    ∃ r > (0 : ℝ), ∀ q m : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (s.slab (n + 1)),
      ∀ x ∈ closedBall c r,
        ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin q
          (fun v => s.velocity (n + 1) v y - s.velocity n v y)
          (Icc 0 (s.slab (n + 1))) t) x‖ ≤ (s.frequency (n + 1))⁻¹ := by
  obtain ⟨R, hR, _, _, _, _, hSep⟩ := exists_offOrigin_compact_neighborhood
    isCompact_singleton (singleton_subset_iff.mpr hc)
  refine ⟨R / 4, by positivity, fun q m => ?_⟩
  have hSmall : ∀ᶠ n in atTop, (s.frequency n)⁻¹ < R / 2 :=
    hRadius.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hSmall, hBounds q m] with n hn hB t ht x hx
  let I := Icc 0 (s.slab (n + 1))
  let U (r : ℝ) (y : Vec3) := s.velocity (n + 1) r y - s.velocity n r y
  let V (r : ℝ) (y : Vec3) := U r y - s.oscillation (n + 1) r y
  have hOsc (r : ℝ) (hr : r ∈ I) (y : Vec3) (hy : y ∈ ball c (R / 2)) :
      s.oscillation (n + 1) r y = 0 := by
    by_contra hne
    obtain ⟨z, hz⟩ := s.oscillation_support n r hr y hne
    have hdist := mem_ball.mp hy
    have htri := dist_triangle (latticeVector z) y c
    linarith [hSep c (mem_singleton c) z]
  have hSlices : EqOn (fun y => iteratedDerivWithin q (fun r => U r y) I t)
      (fun y => iteratedDerivWithin q (fun r => V r y) I t) (ball c (R / 2)) := by
    intro y hy
    apply iteratedDerivWithin_congr _ ht
    intro r hr
    change U r y = U r y - s.oscillation (n + 1) r y
    rw [hOsc r hr y hy, sub_zero]
  have hx' : x ∈ ball c (R / 2) :=
    mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))
  have hmEq : iteratedFDeriv ℝ m (fun y => iteratedDerivWithin q (fun r => U r y) I t) x =
      iteratedFDeriv ℝ m (fun y => iteratedDerivWithin q (fun r => V r y) I t) x := by
    rw [← iteratedFDerivWithin_of_isOpen m isOpen_ball hx',
      ← iteratedFDerivWithin_of_isOpen m isOpen_ball hx']
    exact iteratedFDerivWithin_congr hSlices hx' m
  change ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin q (fun r => U r y) I t) x‖ ≤ _
  rw [hmEq]
  exact (norm_iteratedFDeriv_le_spatialHolderHalfNorm (hB t ht).1 le_rfl x).trans (hB t ht).2

/-- On a closed space-time cylinder, summable bounds for the joint
derivatives of the increments yield the joint jets of the selected limit. In detail: let `s` be
a family of stages and `T > 0` with `T ≤ S_j` and `S_{j+1} ≤ S_j` for all `j`, let the velocities
`U_j` converge uniformly on `[0, T] × ℝ³` to `u`, let `r > 0`, and let `weight k` be a summable
sequence for every `k`. Assume that for every `k` and all large `j` the joint derivative of
order `k` of `U_{j+1} - U_j`, within `[0, S_{j+1}] × ℝ³`, has norm at most `weight k j` at every
point of the cylinder `S = [0, T] × closedBall c r`. Then `u` is smooth on `S`, and for every `k`
the derivatives of order `k` of the `U_j` within `S` converge uniformly on `S` to that of `u`.
`terminal_joint_jets_locally_of_mixed_increment_bounds` applies this with the weights
`2 ^ k * λ_{j+1}⁻¹`. The proof is `contDiffOn_closure_of_summable_jet_increments` on the open
cylinder `(0, T) × ball c r`, whose closure is `S`. -/
theorem terminal_joint_jets_of_increment_bounds (s : InductiveEulerStages)
    {T : ℝ} (hT : 0 < T) (hSlab : ∀ j, T ≤ s.slab j)
    (hSlabDecrease : ∀ j, s.slab (j + 1) ≤ s.slab j)
    {u : Velocity} (hLimit : TendstoUniformlyOn (fun j => Function.uncurry (s.velocity j))
      (Function.uncurry u) atTop (Icc 0 T ×ˢ (univ : Set Vec3)))
    {c : Vec3} {r : ℝ} (hr : 0 < r)
    {weight : ℕ → ℕ → ℝ} (hSum : ∀ k, Summable (weight k))
    (hJoint : ∀ k : ℕ, ∀ᶠ j in atTop, ∀ z ∈ Icc 0 T ×ˢ closedBall c r,
      ‖iteratedFDerivWithin ℝ k
        (fun v : ℝ × Vec3 => s.velocity (j + 1) v.1 v.2 - s.velocity j v.1 v.2)
        (Icc 0 (s.slab (j + 1)) ×ˢ (univ : Set Vec3)) z‖ ≤ weight k j) :
    let S := Icc 0 T ×ˢ closedBall c r
    ContDiffOn ℝ ∞ (Function.uncurry u) S ∧
      ∀ k : ℕ, TendstoUniformlyOn
        (fun j => iteratedFDerivWithin ℝ k (Function.uncurry (s.velocity j)) S)
        (iteratedFDerivWithin ℝ k (Function.uncurry u) S) atTop S := by
  intro S
  let V := Ioo (0 : ℝ) T ×ˢ ball c r
  have hClosure : closure V = S := by
    dsimp only [S, V]
    rw [closure_prod_eq, closure_Ioo hT.ne, closure_ball c hr.ne']
  have hUniqueBall : UniqueDiffOn ℝ (closedBall c r) := by
    apply uniqueDiffOn_convex (convex_closedBall c r)
    rw [interior_closedBall c hr.ne']
    exact ⟨c, mem_ball_self hr⟩
  have hUnique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod hUniqueBall
  have hSub (j : ℕ) : S ⊆ Icc 0 (s.slab j) ×ˢ (univ : Set Vec3) :=
    prod_mono (Icc_subset_Icc_right (hSlab j)) (subset_univ _)
  have hStage (j : ℕ) : ContDiffOn ℝ ∞ (Function.uncurry (s.velocity j)) S :=
    (s.smooth j).mono (hSub j)
  have hLocal : TendstoUniformlyOn (fun j => Function.uncurry (s.velocity j))
      (Function.uncurry u) atTop S :=
    hLimit.mono (prod_mono_right (subset_univ _))
  rw [← hClosure]
  apply contDiffOn_closure_of_summable_jet_increments (isOpen_Ioo.prod isOpen_ball)
    ((convex_Ioo _ _).prod (convex_ball _ _)) (hClosure ▸ hUnique)
    (fun j => hClosure ▸ hStage j) (hClosure ▸ hLocal)
  intro k
  refine ⟨weight k, hSum k, ?_⟩
  rw [hClosure]
  filter_upwards [hJoint k] with j hj z hz
  let G : (ℝ × Vec3) → Vec3 := fun v => s.velocity (j + 1) v.1 v.2 - s.velocity j v.1 v.2
  let A := Icc 0 (s.slab (j + 1)) ×ˢ (univ : Set Vec3)
  have hUniqueA : UniqueDiffOn ℝ A :=
    (uniqueDiffOn_Icc (hT.trans_le (hSlab (j + 1)))).prod uniqueDiffOn_univ
  have hG : ContDiffOn ℝ k G A :=
    ((s.smooth (j + 1)).sub ((s.smooth j).mono
      (prod_mono_left (Icc_subset_Icc_right (hSlabDecrease j))))).of_le (by simp)
  rw [dist_comm, dist_eq_norm, ← iteratedFDerivWithin_sub_apply
    (((hStage (j + 1)).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)) z hz)
    (((hStage j).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)) z hz) hUnique hz]
  change ‖iteratedFDerivWithin ℝ k G S z‖ ≤ _
  rw [iteratedFDerivWithin_subset (hSub (j + 1)) hUnique hUniqueA hG hz]
  exact hj z hz

end InductiveEulerStages

end TorusEuler
