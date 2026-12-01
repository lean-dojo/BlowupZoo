/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalScheduledNormContinuity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Limit.PeriodicEulerLimit
public import Euler.Torus.Terminal.ScheduledStages

/-!
# Continuity in time, in the spatial norms of the two auxiliary estimates

## Motivation

The auxiliary note on terminal smoothness states its two estimates in norms of continuous
curves. Lemma 1.2 bounds `∂ₜ^q (U_j - U_{j-1} - O_j)` in `C([0, S_j]; C^{m,1/2})`, and Lemma 1.3
bounds `∂ₜⁱ U_j` and `∂ₜⁱ R_j` in `C([0, S_j]; L^∞)`, where `U_j` is the velocity of the stage `j`,
`R_j` its residual, `O_j` its oscillation and `[0, S_j]` its time slab. The library proves the
bounds at every time of the slab. The norms of the note say in addition that the fields are
continuous in time with values in the spatial norm. Are they? This module proves it for the
stages of every scheduled construction and for all orders. It serves the auxiliary theorem on
terminal smoothness, through the statement of its two lemmas in the norms of the note.

## The idea

The fields in question are smooth in `(t, x)` on the closed slab and periodic in space, and so
are their time derivatives of every order at fixed points. Let `F` be such a field on
`[0, T] × ℝ³`. Every spatial derivative of `F` is continuous in `(t, x)`. By periodicity its
supremum over `ℝ³` is a supremum over one compact cell, and a continuous function on the compact
set `[0, T] × cell` is uniformly continuous. So the spatial derivatives of `F(r) - F(t)` up to a
fixed order tend to zero uniformly in `x` as `r → t`. The order `0` is the continuity in the
supremum norm. For the `C^{m,1/2}` norm one more derivative is used: the increment of a function
`g` over a vector `v` is at most `2 sup|g|` and at most `sup|∇g| |v|`, so the Hölder seminorm of
exponent one half of `g` is at most `(2 sup|g| sup|∇g|)^(1/2)`. Hence the `C^{m,1/2}` norm of
`F(r) - F(t)` is at most `3 (m + 1) δ` when its derivatives of the orders `0, …, m + 1` are at
most `δ` everywhere.
For the stages: `U_{n+2}` is the Fourier cutoff of step `n` and `R_{n+2}` is its residual, and the
increment `U_{n+2} - U_{n+1} - O_{n+2}` is the mean correction of the step plus the difference
between the cutoff and the approximate velocity. All of these are smooth on the closed slab
and periodic.

## Main results

* **definition** `TorusEuler.ContinuousOnSlabInSpatialNorm`: for a number `T`, a functional `norm`
  on the fields `ℝ³ → ℝ³` and a time-dependent field `f`, the property that for every
  `t ∈ [0, T]` the number `norm (f r - f t)` tends to zero as `r → t` within `[0, T]`.
* **lemma** `TorusEuler.slabTimeJet_normContinuity`: let `T > 0`, and let `f` be smooth in `(t, x)`
  on `[0, T] × ℝ³` and periodic in space at every time of `[0, T]`. Then for all `q` and `m` the
  time derivative `∂ₜ^q f`, taken at fixed points within `[0, T]`, is continuous in time on
  `[0, T]` in the supremum norm and in the `C^{m,1/2}` norm, in the sense of the definition.
* **family** `TorusEuler.ScheduledEulerConstruction.selectedStep_slabTimeJet_normContinuity`:
  for every scheduled construction, every step `n` and all orders `q`, `m`: on the slab
  `[0, S_{n+2}]` of the stage `n + 2`, the fields `∂ₜ^q U_{n+2}` and `∂ₜ^q R_{n+2}` are continuous
  in time in the supremum norm, and `∂ₜ^q (U_{n+2} - U_{n+1} - O_{n+2})` is continuous in time in
  the `C^{m,1/2}` norm.

## Relations

The time derivatives at fixed points are `TorusEuler.slabTimeJet`; they are smooth on the slab
and periodic by `TorusEuler.slabTimeJet_smooth`, `TorusEuler.slabTimeJet_slice_smooth` and
`TorusEuler.slabTimeJet_periodic` (`Euler.Torus.Terminal.TimeJet`). The norms are
`TorusEuler.spatialSupNorm` and `TorusEuler.spatialHolderHalfNorm`
(`Euler.Torus.Fourier.HolderTail`). The uniform continuity in time of the spatial derivatives
is `TorusEuler.continuousOn_periodicVelocityJets_of_joint_spatialJets`
(`Euler.Torus.Limit.PeriodicEulerMomentumJets`), applied to the derivatives that
`TorusEuler.stage_spatial_jets_of_joint_smoothness` (`Euler.Torus.Limit.InductiveLimitAssembly`)
provides. The bound for the `C^{m,1/2}` norm of a difference is
`TorusEuler.spatialHolderHalf_sub_le_of_uniform_jet_error`
(`Euler.Torus.Limit.PeriodicEulerLimit`). The stages are the fields of the steps by
`TorusEuler.ScheduledEulerConstruction.selectedStep_velocity_eq`,
`TorusEuler.ScheduledEulerConstruction.selectedStep_residual_eq` and
`TorusEuler.ScheduledEulerConstruction.selectedStep_increment_eq`
(`Euler.Torus.Terminal.ScheduledStages`). Later use: `TorusEuler.auxiliaryLemma12` and
`TorusEuler.auxiliaryLemma13` (`Euler.Torus.Paper.AuxiliaryStatements`) add this continuity to
the bounds of `TorusEuler.auxiliaryTerminalSmoothness` and so state Lemmas 1.2 and 1.3 in the
norms of the note. The proof of the auxiliary theorem does not use this module.

## What stays open

No bound is proved here. The bounds (1.2) and (1.3) of the note are the predicates
`TorusEuler.InductiveEulerStages.HasTerminalMixedIncrementBounds` and
`TorusEuler.InductiveEulerStages.StageTimeBounds`, and this module adds the continuity only,
without a modulus. Continuity is stated through the norm of differences; no space of curves
with values in `C^{m,1/2}` is formed. The theorem is about the stages `n + 2`, which are the
cutoffs of the steps, so the first two stages are not covered; the two lemmas of the note are
statements for large indices. The lemma gives the continuity of `∂ₜ^q U` and `∂ₜ^q R` in every
`C^{m,1/2}` norm as well, and the theorem keeps the supremum norm of Lemma 1.3.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace TorusEuler

noncomputable section

/-- Continuity of a spatial field on the closed time slab in the specified
spatial norm, expressed through the spatial norm of differences. In detail: for a number `T`, a
functional `norm` on the fields `ℝ³ → ℝ³` and a time-dependent field `f`, the property says that
for every `t ∈ [0, T]` the number `norm (f r - f t)` tends to zero as `r` tends to `t` within
`[0, T]`. With `spatialSupNorm` and `spatialHolderHalfNorm m` for `norm`, this is the continuity
in time that is part of the norms `C([0, S_j]; L^∞)` and `C([0, S_j]; C^{m,1/2})` of Lemmas 1.3
and 1.2 of the auxiliary note. `auxiliaryLemma13` and `auxiliaryLemma12` state it for the
stages of a construction. -/
def ContinuousOnSlabInSpatialNorm (T : ℝ) (norm : (Vec3 → Vec3) → ℝ)
    (f : Velocity) : Prop :=
  ∀ t ∈ Icc 0 T, Tendsto (fun r => norm (f r - f t)) (𝓝[Icc 0 T] t) (𝓝 0)

set_option maxHeartbeats 1200000 in
/-- One additional uniformly continuous spatial derivative controls the
half-Hölder difference of the fixed-point time jets on the whole torus. In detail: let `T > 0`,
let `f` be smooth in `(t, x)` on `[0, T] × ℝ³`, and let `f t` be periodic in space for every
`t ∈ [0, T]`. Then, for all `q` and `m`, the time derivative of order `q` of `f` at fixed points
within `[0, T]`, `slabTimeJet 0 T q f`, is continuous in time on `[0, T]` in the supremum norm
and in the `C^{m,1/2}` norm: `ContinuousOnSlabInSpatialNorm T` holds for it with
`spatialSupNorm` and with `spatialHolderHalfNorm m`.

`ScheduledEulerConstruction.selectedStep_slabTimeJet_normContinuity` applies the lemma to the
fields of a step. Idea of the proof: the time derivative `F` is again smooth on the slab and
periodic. Its spatial derivatives of the orders `0, …, m + 1` are continuous in `(t, x)`, and by
periodicity the tuple of these derivatives is a continuous function of the time for the
supremum norm over space (`continuousOn_periodicVelocityJets_of_joint_spatialJets`). So the
derivatives of `F r - F t` of these orders are at most a number `δ` that tends to zero as `r`
tends to `t`. The supremum norm of `F r - F t` is at most `δ`, and its `C^{m,1/2}` norm is at
most `3 * (m + 1) * δ` by `spatialHolderHalf_sub_le_of_uniform_jet_error`. -/
theorem slabTimeJet_normContinuity {T : ℝ} (hT : 0 < T) {f : Velocity}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (f t)) (q m : ℕ) :
    ContinuousOnSlabInSpatialNorm T spatialSupNorm (slabTimeJet 0 T q f) ∧
      ContinuousOnSlabInSpatialNorm T (spatialHolderHalfNorm m) (slabTimeJet 0 T q f) := by
  classical
  let I : Set ℝ := Icc 0 T
  let F := slabTimeJet 0 T q f
  have hF (t : ℝ) (ht : t ∈ I) : ContDiff ℝ ∞ (F t) :=
    slabTimeJet_slice_smooth hT hf q ht
  -- the time derivative `F` at each time of the slab, as a smooth periodic field
  let v (t : ℝ) : smoothPeriodicVelocity :=
    if ht : t ∈ I then ⟨F t, hF t ht, slabTimeJet_periodic hper q ht⟩ else 0
  have hv (t : ℝ) (ht : t ∈ I) : (v t : Vec3 → Vec3) = F t := by
    simp only [v, dite_eq_left ht]
  -- the spatial derivatives of the orders `0, …, m + 1`, continuous in time for the sup norm
  let J t := periodicVelocityJets (m + 1) (v t)
  let J' (t : ℝ) := (J t : SpatialJetTuple Vec3 Vec3 (m + 1))
  have hJ : ContinuousOn J I :=
    continuousOn_periodicVelocityJets_of_joint_spatialJets v
      (fun k => ((stage_spatial_jets_of_joint_smoothness hT (slabTimeJet_smooth hT hf q)).2 k).congr
        fun p hp => by rw [hv p.1 hp.1]) (m + 1)
  -- at every point, a derivative of `F r - F t` is at most the distance of the two tuples
  have hDiff {t r : ℝ} (ht : t ∈ I) (hr : r ∈ I) (k : ℕ) (hk : k ≤ m + 1) (x : Vec3) :
      ‖iteratedFDeriv ℝ k (F r) x - iteratedFDeriv ℝ k (F t) x‖ ≤ dist (J r) (J t) := by
    let i : Fin (m + 1 + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hEval (s : ℝ) (hs : s ∈ I) : J' s i x = iteratedFDeriv ℝ k (F s) x := by
      calc
        J' s i x = iteratedFDeriv ℝ (i : ℕ) (v s : Vec3 → Vec3) x :=
          periodicVelocityJets_apply (m + 1) (v s) i x
        _ = _ := congrArg (fun g : Vec3 → Vec3 => iteratedFDeriv ℝ k g x) (hv s hs)
    change _ ≤ dist (J' r) (J' t)
    calc
      _ = dist (J' r i x) (J' t i x) := by
        rw [dist_eq_norm, hEval r hr, hEval t ht]
      _ ≤ _ := (BoundedContinuousFunction.dist_coe_le_dist x).trans (dist_le_pi_dist (J' r) (J' t) i)
  -- this distance tends to zero as `r` tends to `t` within the slab
  have hDist (t : ℝ) (ht : t ∈ I) :
      Tendsto (fun r => dist (J r) (J t)) (𝓝[I] t) (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℝ => J t) (𝓝[I] t) (𝓝 (J t)) := tendsto_const_nhds
    simpa only [dist_self] using (hJ t ht).dist hConst
  constructor
  · intro t ht
    -- the supremum norm: the order `0` of the tuple
    have hb (r : ℝ) (hr : r ∈ I) (x : Vec3) : ‖(F r - F t) x‖ ≤ dist (J r) (J t) := by
      have h := hDiff ht hr 0 (Nat.zero_le _) x
      rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h
      exact h
    refine squeeze_zero' ?_ ?_ (hDist t ht)
    · filter_upwards [self_mem_nhdsWithin (a := t) (s := I)] with r hr
      have hB : BddAbove (range fun x => ‖(F r - F t) x‖) := ⟨_, forall_mem_range.mpr (hb r hr)⟩
      exact (norm_nonneg _).trans (norm_le_spatialSupNorm hB 0)
    · filter_upwards [self_mem_nhdsWithin (a := t) (s := I)] with r hr
      exact ciSup_le (hb r hr)
  · intro t ht
    -- the half-Hölder norm: at most `3 * (m + 1)` times the distance of the two tuples
    have hb (r : ℝ) (hr : r ∈ I) := spatialHolderHalf_sub_le_of_uniform_jet_error (m := m)
      (dist_nonneg (x := J r) (y := J t)) (hF r hr) (hF t ht) (hDiff ht hr)
    have hLimit : Tendsto (fun r => (3 * ((m : ℝ) + 1)) * dist (J r) (J t))
        (𝓝[I] t) (𝓝 0) := by
      simpa only [mul_zero] using (hDist t ht).const_mul (3 * ((m : ℝ) + 1))
    refine squeeze_zero' ?_ ?_ hLimit
    · filter_upwards [self_mem_nhdsWithin (a := t) (s := I)] with r hr
      exact (norm_nonneg _).trans (norm_iteratedFDeriv_le_spatialHolderHalfNorm (hb r hr).1 (Nat.zero_le m) 0)
    · filter_upwards [self_mem_nhdsWithin (a := t) (s := I)] with r hr
      exact (hb r hr).2

namespace ScheduledEulerConstruction

set_option maxHeartbeats 1800000 in
/-- The actual cutoff velocity and residual are continuous in the
supremum norm after each time derivative. The actual correction is
continuous in every spatial half-Hölder norm after each time derivative. In detail: let `c` be a
scheduled construction, `n` a step and `q`, `m` orders, and let `T` be the length of the slab
of the stage `n + 2` of its sequence of stages. Then the time derivatives of order `q` of the
velocity `U_{n+2}` of this stage and of its residual `R_{n+2}` are continuous in time on `[0, T]`
in the supremum norm, and the time derivative of order `q` of `U_{n+2} - U_{n+1} - O_{n+2}`,
where `O_{n+2}` is the oscillation of the stage, is continuous in time on `[0, T]` in the
`C^{m,1/2}` norm. The time derivatives are taken at fixed points within `[0, T]`, and continuity
is `ContinuousOnSlabInSpatialNorm`.

This is the continuity in time in the norms of Lemmas 1.2 and 1.3 of the auxiliary note;
`auxiliaryLemma12` and `auxiliaryLemma13` add it to the bounds of the two lemmas. Idea of the
proof: the stage `n + 2` is the Fourier cutoff that step `n` stores, and by
`selectedStep_increment_eq` the increment is the mean correction of the step plus the
difference between the velocity of the cutoff and the approximate velocity. These fields are
smooth on the closed slab and periodic, so `slabTimeJet_normContinuity` applies to each of
them. -/
theorem selectedStep_slabTimeJet_normContinuity {P : InductiveEulerParameters}
    (c : ScheduledEulerConstruction P) (n q m : ℕ) :
    let s := c.construction.stages
    let T := s.slab (n + 2)
    ContinuousOnSlabInSpatialNorm T spatialSupNorm (slabTimeJet 0 T q (s.velocity (n + 2))) ∧
      ContinuousOnSlabInSpatialNorm T spatialSupNorm (slabTimeJet 0 T q (s.residual (n + 2))) ∧
      ContinuousOnSlabInSpatialNorm T (spatialHolderHalfNorm m) (slabTimeJet 0 T q
        (fun r x => s.velocity (n + 2) r x - s.velocity (n + 1) r x - s.oscillation (n + 2) r x)) := by
  let d := c.selectedStep n
  let b := d.selected.approximation
  let T := c.construction.stages.slab (n + 2)
  let I : Set ℝ := Icc 0 T
  let J := I ×ˢ (univ : Set Vec3)
  let s := d.stage.cutoff
  let G (r : ℝ) (x : Vec3) := b.meanCorrection r x + (s.velocity r x - b.velocity r x)
  have hT : 0 < T := d.selected.time_pos
  have hV : ContDiffOn ℝ ∞ (Function.uncurry s.velocity) J := s.smooth_velocity
  have hR : ContDiffOn ℝ ∞ (Function.uncurry s.residual) J := s.smooth_residual hT
  have hG : ContDiffOn ℝ ∞ (Function.uncurry G) J :=
    d.selected.properties.mean_smooth.add (hV.sub d.selected.properties.velocity_smooth)
  have hGper (t : ℝ) (ht : t ∈ I) : SpatiallyPeriodic (G t) := by
    intro k x
    obtain ⟨hApprox, _, _, _, hMean⟩ := d.selected.properties.periodic t ht
    change SpatiallyPeriodic (b.velocity t) at hApprox
    change SpatiallyPeriodic (b.meanCorrection t) at hMean
    dsimp only [G]
    rw [hMean k x, hApprox k x, s.periodic_velocity t k x]
  dsimp only
  rw [c.selectedStep_increment_eq n, c.selectedStep_velocity_eq n, c.selectedStep_residual_eq n]
  exact ⟨(slabTimeJet_normContinuity hT hV (fun t _ => s.periodic_velocity t) q m).1,
    (slabTimeJet_normContinuity hT hR (fun _ ht => s.periodic_residual ht) q m).1,
    (slabTimeJet_normContinuity hT hG hGper q m).2⟩

end ScheduledEulerConstruction

end

end TorusEuler
