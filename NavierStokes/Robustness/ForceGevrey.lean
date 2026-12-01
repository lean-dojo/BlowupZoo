/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.LateRest
import Questions.NavierStokes

/-!
# Flat functions near the singular point: the bands

## Motivation

Question `analytic` (Hou's third question; thought experiment `analytic-force`): can a force that
is flat at the singular point `(t, x) = (1, 0)` be real-analytic or of a Gevrey class there? The
force of the forced Navier–Stokes blowup is flat at that point
(`NavierStokesR3.breakdown_refined`; in the paper, Lemma 10.2, (10.6)). This module is a
criterion, for an arbitrary function on space-time that is flat at the point: a lower bound on
the bands of the construction excludes every Gevrey class, and nonzero values on the bands
exclude analyticity. The statements about a force that use it are
`NavierStokes.StageWindow.not_gevreyAt_of_point_lower` and
`NavierStokes.ForceCurl.not_gevreyAt_of_curl_band_lower`.

## The idea

The band `l` of the construction is the region where the similarity scale `q` is about `2⁻ˡ`,
and the waves live in the cone `r² / 2 ≤ X_b q` around the axis. A point of this cone with
`q ≤ 2 · 2⁻ˡ` lies within a constant times `(2^(-(1/2 - h)))ˡ` of the singular point: its
distance in time is at most `q`, and the square of its distance in space is at most
`2 X_b q + q^(1 - 2 h)`. So the points of the bands approach the singular point geometrically. A
function that is flat at a point and has Gevrey bounds of order `s` near it is small near the
point: at distance `d` its norm is at most a constant times `(R d)ᵐ (m!)^(s - 1)`, for every
order `m`. At the distance of the band `l`, with `m` a large multiple of `l`, this is smaller
than `exp (-K l²)` for large `l`. So lower bounds `exp (-K l²)` in infinitely many bands exclude
every Gevrey class. A flat function that is real-analytic at the point vanishes near it, so
nonzero values in infinitely many bands exclude analyticity.

## Main results

* **general lemma** `NavierStokes.ForceGevrey.norm_sub_singular_le`: for `0 < h < 1/2` and
  `X_b ≥ 0`, a point with `t < 1`, similarity scale `q ≤ 1` and `r² / 2 ≤ X_b q` is within
  `√(2 X_b + 1) q^(1/2 - h)` of the singular point, in the norm of `ℝ × ℝ³` (the larger of
  `|t - 1|` and `‖x‖`).
* **general lemma** `NavierStokes.ForceGevrey.not_gevreyAt_of_band_lower`: for every function from
  space-time to a real normed space that is flat at `(1, 0)`, every `0 < h < 1/2`, `X_b ≥ 0` and
  real `K`: if for infinitely many `l` there is such a point with `q ≤ 2 · 2⁻ˡ` where the norm of
  the function is at least `exp (-K l²)`, then it is of Gevrey class `s` near `(1, 0)` for no
  real `s`. The class is meant for the function of `(t, x)`, on balls of `ℝ × ℝ³`.
* **general lemma** `NavierStokes.ForceGevrey.not_analyticAt_of_band_ne_zero`: under the same
  conditions, if the function, with values in a complete space, is not zero at such a point for
  infinitely many `l`, it is not real-analytic at `(1, 0)`.

## Relations

* `not_gevreyAt_of_band_lower` is a corollary of `NavierStokes.FlatAt.not_gevreyAt`
  (`NavierStokes.Robustness.Gevrey`), the criterion for points that approach a flat point
  geometrically, with `r = 2^(-(1/2 - h))` and `C₀ = √(2 X_b + 1) · 2^(1/2 - h)`.
  `not_analyticAt_of_band_ne_zero` uses `NavierStokes.FlatAt.eventuallyEq_zero_of_analyticAt` of
  the same module.
* The distance bounds use `NavierStokes.LocalScaleGeometry.time_dist_le` and
  `NavierStokes.LocalScaleGeometry.spatial_norm_sq_le` of the default library.
* Used later: `NavierStokes.StageWindow.not_gevreyAt_of_point_lower` applies both criteria to a
  field that is flat at `(1, 0)`, and `NavierStokes.ForceCurl.not_gevreyAt_of_curl_band_lower`
  applies both to the spatial curl of a field. `NavierStokes.FlatExample.bandSum_not_gevreyAt`
  applies the criterion for the Gevrey classes to an explicit function. The distance bound
  `norm_sub_singular_le_pow` is also used by
  `NavierStokes.GappedFlow.exists_le_iteratedFDeriv_bound` and
  `NavierStokes.ForceCurl.exists_mem_cylinder_of_band`.

## What stays open

This file proves no lower bound. The hypothesis of `not_gevreyAt_of_band_lower` is proved for a
toy function in `NavierStokes.FlatExample.timeBand_band_lower`, and
`NavierStokes.StageWindow.exists_schedule_force_lower` proves it for every force of named fields,
the compact fields of the stages of the construction summed with a waiting schedule. It is not
proved for the force of the witness that the proof of `NavierStokesR3.breakdown` takes. The
conclusions are about the function of `(t, x)` at the one point `(1, 0)`. Nothing is said about
analyticity in the space variable at a fixed time.

## Implementation notes

The bands of the construction are the regions where the similarity scale `q` is about `2⁻ˡ`,
and the waves live where `r² / 2 ≤ X_b q`. The distance bound uses
`LocalScaleGeometry.time_dist_le` and `LocalScaleGeometry.spatial_norm_sq_le`. The general
theorems on flat functions, Gevrey bounds and analytic functions are in
`NavierStokes.Robustness.Gevrey`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.ForceGevrey

open ProblemStatement

/-- **Distance of a band from the singular point.** For `0 < h < 1/2`, a point `w = (t, x)` with
`t < 1`, similarity scale `q ≤ 1` and `r² / 2 ≤ X_b q`, where `X_b ≥ 0`, satisfies
`‖w - (1, 0)‖ ≤ √(2 X_b + 1) q^(1/2 - h)`, in the norm of `ℝ × ℝ³`.

Why it matters: the points of the bands, where the lower bounds of the construction hold, tend to
the singular point at a rate given by the similarity scale.
Proof idea: the distance in time is at most `q`
(`NavierStokes.LocalScaleGeometry.time_dist_le`) and the square of the distance in space is at
most `2 X_b q + q^(1 - 2 h)` (`NavierStokes.LocalScaleGeometry.spatial_norm_sq_le`). For `q ≤ 1`
one has `q ≤ q^(1/2 - h)` and `q ≤ q^(1 - 2 h)`, so both distances are at most the right
side. -/
theorem norm_sub_singular_le {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {w : SpaceTime}
    (hw : w.1 < 1) {Xb : ℝ} (hXb : 0 ≤ Xb) (hq1 : PhysicalWaveSum.physicalQ h w ≤ 1)
    (hX : AxisymmetricFields.radialEnergy w.2 ≤ Xb * PhysicalWaveSum.physicalQ h w) :
    ‖w - ((1 : ℝ), (0 : ℝ^3))‖ ≤
      Real.sqrt (2 * Xb + 1) * PhysicalWaveSum.physicalQ h w ^ (1 / 2 - h) := by
  have hq := PhysicalWaveSum.physicalQ_pos hh hh1 hw
  set q : ℝ := PhysicalWaveSum.physicalQ h w with hqq
  set A : ℝ := q ^ (1 / 2 - h) with hA
  have hA0 : 0 < A := Real.rpow_pos_of_pos hq _
  have hAsq : A ^ 2 = q ^ (1 - 2 * h) := by
    rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1
    push_cast
    ring
  have hqA : q ≤ A := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith : 1 / 2 - h ≤ 1)
    rwa [Real.rpow_one] at h1
  have hqA2 : q ≤ A ^ 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith : 1 - 2 * h ≤ 1)
    rw [Real.rpow_one] at h1
    rwa [hAsq]
  have hspace2 : ‖w.2‖ ^ 2 ≤ (2 * Xb + 1) * A ^ 2 := by
    have h1 := LocalScaleGeometry.spatial_norm_sq_le hh hh1 hw (X1 := Xb)
      ((div_le_iff₀ hq).2 hX)
    rw [← hAsq] at h1
    nlinarith [mul_le_mul_of_nonneg_left hqA2 hXb]
  have hroot : 1 ≤ Real.sqrt (2 * Xb + 1) := Real.one_le_sqrt.2 (by linarith)
  have hspace : ‖w.2‖ ≤ Real.sqrt (2 * Xb + 1) * A := by
    rw [← Real.sqrt_sq hA0.le, ← Real.sqrt_mul (by linarith)]
    exact Real.le_sqrt_of_sq_le hspace2
  have htime : |w.1 - 1| ≤ Real.sqrt (2 * Xb + 1) * A :=
    ((LocalScaleGeometry.time_dist_le hh hh1 hw).trans hqA).trans
      (le_mul_of_one_le_left hA0.le hroot)
  rw [Prod.norm_def]
  simpa using max_le htime hspace

/-- **Distance of the band `l` from the singular point.** For `0 < h < 1/2`, `X_b ≥ 0` and
`l ≥ 1`, a point `w = (t, x)` with `t < 1`, similarity scale `q ≤ 2 · 2⁻ˡ` and `r² / 2 ≤ X_b q`
satisfies `‖w - (1, 0)‖ ≤ √(2 X_b + 1) · 2^(1/2 - h) · (2^(-(1/2 - h)))ˡ`. -/
theorem norm_sub_singular_le_pow {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {w : SpaceTime}
    (hw : w.1 < 1) {Xb : ℝ} (hXb : 0 ≤ Xb) {l : ℕ} (hl1 : 1 ≤ l)
    (hq : PhysicalWaveSum.physicalQ h w ≤ 2 * ChartScales.Q l)
    (hX : AxisymmetricFields.radialEnergy w.2 ≤ Xb * PhysicalWaveSum.physicalQ h w) :
    ‖w - ((1 : ℝ), (0 : ℝ^3))‖ ≤
      Real.sqrt (2 * Xb + 1) * (2 : ℝ) ^ (1 / 2 - h) * ((2 : ℝ) ^ (-(1 / 2 - h))) ^ l := by
  set a : ℝ := 1 / 2 - h with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have hqpos : 0 < PhysicalWaveSum.physicalQ h w := PhysicalWaveSum.physicalQ_pos hh hh1 hw
  -- `2 Q_l = 2^(1 - l) ≤ 1` for `l ≥ 1`.
  have hQ : 2 * ChartScales.Q l = (2 : ℝ) ^ (1 - (l : ℝ)) := by
    change 2 * (2 : ℝ) ^ (-(l : ℝ)) = _
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
  have hQ1 : 2 * ChartScales.Q l ≤ 1 := by
    rw [hQ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
          linarith)
  have hdist := norm_sub_singular_le hh hh1 hw hXb (hq.trans hQ1) hX
  have hpow : PhysicalWaveSum.physicalQ h w ^ a ≤ (2 : ℝ) ^ a * ((2 : ℝ) ^ (-a)) ^ l := by
    calc
      PhysicalWaveSum.physicalQ h w ^ a ≤ (2 * ChartScales.Q l) ^ a :=
        Real.rpow_le_rpow hqpos.le hq ha0.le
      _ = (2 : ℝ) ^ a * ((2 : ℝ) ^ (-a)) ^ l := by
        rw [hQ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1
        ring
  calc
    ‖w - ((1 : ℝ), (0 : ℝ^3))‖ ≤
        Real.sqrt (2 * Xb + 1) * PhysicalWaveSum.physicalQ h w ^ a := hdist
    _ ≤ Real.sqrt (2 * Xb + 1) * ((2 : ℝ) ^ a * ((2 : ℝ) ^ (-a)) ^ l) :=
      mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * Xb + 1) * (2 : ℝ) ^ a * ((2 : ℝ) ^ (-a)) ^ l := by ring

/-- **A lower bound on the bands excludes every Gevrey class.** Let `0 < h < 1/2`, `X_b ≥ 0`, and
let `f` be a function on space-time, with values in a real normed space, that is flat at the
singular point `(1, 0)`. Suppose that for infinitely many `l` there is a point `w` with `t < 1`,
similarity scale `q ≤ 2 · 2⁻ˡ` and `r² / 2 ≤ X_b q` at which `exp (-K l²) ≤ ‖f w‖`. Then `f` is of
Gevrey class `s` near `(1, 0)` for no real `s`: on no ball around `(1, 0)` is `f` smooth with
bounds `C Rᵐ (m!)ˢ` on its derivatives. The hypothesis is not proved in this file:
`NavierStokes.FlatExample.timeBand_band_lower` proves it for a toy function, and
`NavierStokes.StageWindow.exists_schedule_force_lower` for every force of named fields, the
compact fields of the stages of the construction summed with a waiting schedule. It is not proved
for the force of the witness that the proof of `NavierStokesR3.breakdown` takes.

Why it matters: this is the criterion in the variables of the construction. With it a lower
bound for a flat force on the bands gives that the force is in no Gevrey class near the singular
point, as a function of `(t, x)`.
Proof idea: a point of the band `l` is within `√(2 X_b + 1) · 2^(1/2 - h) · (2^(-(1/2 - h)))ˡ` of
`(1, 0)` (`norm_sub_singular_le_pow`), so one point for each band gives the hypotheses of
`NavierStokes.FlatAt.not_gevreyAt` with the ratio `2^(-(1/2 - h)) < 1`. -/
@[answers analytic : lemma]
theorem not_gevreyAt_of_band_lower {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {f : SpaceTime → F}
    (hflat : FlatAt f ((1 : ℝ), (0 : ℝ^3))) {Xb K : ℝ} (hXb : 0 ≤ Xb)
    (hlow : ∃ᶠ l : ℕ in atTop, ∃ w : SpaceTime, w.1 < 1 ∧
      PhysicalWaveSum.physicalQ h w ≤ 2 * ChartScales.Q l ∧
      AxisymmetricFields.radialEnergy w.2 ≤ Xb * PhysicalWaveSum.physicalQ h w ∧
      Real.exp (-K * (l : ℝ) ^ 2) ≤ ‖f w‖) (s : ℝ) :
    ¬ GevreyAt s f ((1 : ℝ), (0 : ℝ^3)) := by
  classical
  set a : ℝ := 1 / 2 - h with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  -- One point for each band that has one.
  let P : ℕ → SpaceTime → Prop := fun l w ↦ w.1 < 1 ∧
    PhysicalWaveSum.physicalQ h w ≤ 2 * ChartScales.Q l ∧
    AxisymmetricFields.radialEnergy w.2 ≤ Xb * PhysicalWaveSum.physicalQ h w ∧
    Real.exp (-K * (l : ℝ) ^ 2) ≤ ‖f w‖
  let x : ℕ → SpaceTime := fun l ↦
    if hl : ∃ w, P l w then Classical.choose hl else ((1 : ℝ), (0 : ℝ^3))
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ (-a) := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-a) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine hflat.not_gevreyAt (x := x) (C₀ := Real.sqrt (2 * Xb + 1) * (2 : ℝ) ^ a)
    (K := K) hr0 hr1 ?_ s
  refine (hlow.and_eventually (eventually_ge_atTop 1)).mono ?_
  rintro l ⟨hl, hl1⟩
  have hxl : x l = Classical.choose hl := dite_eq_left hl
  obtain ⟨hw, hq, hX, hf⟩ := Classical.choose_spec hl
  rw [← hxl] at hw hq hX hf
  exact ⟨norm_sub_singular_le_pow hh hh1 hw hXb hl1 hq hX, hf⟩

/-- **Nonzero values on the bands exclude analyticity.** Let `0 < h < 1/2`, `X_b ≥ 0`, and let
`f` be a function on space-time, with values in a complete real normed space, that is flat at the
singular point `(1, 0)`. Suppose that for infinitely many `l` there is a point `w` with `t < 1`,
similarity scale `q ≤ 2 · 2⁻ˡ` and `r² / 2 ≤ X_b q` at which `f w ≠ 0`. Then `f` is not
real-analytic at `(1, 0)`: a flat analytic function vanishes near the point, and these points
tend to it.

Why it matters: analyticity at the singular point is excluded from nonzero values alone, with
no rate. A force with the lower bounds of `not_gevreyAt_of_band_lower` has such values.
Proof idea: a function that is flat and real-analytic at `(1, 0)` vanishes on a ball around it
(`NavierStokes.FlatAt.eventuallyEq_zero_of_analyticAt`), and by `norm_sub_singular_le_pow` a point
of a late band lies in that ball. -/
theorem not_analyticAt_of_band_ne_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {f : SpaceTime → F}
    (hflat : FlatAt f ((1 : ℝ), (0 : ℝ^3))) {Xb : ℝ} (hXb : 0 ≤ Xb)
    (hne : ∃ᶠ l : ℕ in atTop, ∃ w : SpaceTime, w.1 < 1 ∧
      PhysicalWaveSum.physicalQ h w ≤ 2 * ChartScales.Q l ∧
      AxisymmetricFields.radialEnergy w.2 ≤ Xb * PhysicalWaveSum.physicalQ h w ∧ f w ≠ 0) :
    ¬ AnalyticAt ℝ f ((1 : ℝ), (0 : ℝ^3)) := by
  intro ha
  obtain ⟨ε, hε, hzero⟩ := Metric.eventually_nhds_iff.1
    (hflat.eventuallyEq_zero_of_analyticAt ha).eventually
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 - h)) := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-(1 / 2 - h)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have htend : Tendsto (fun l : ℕ ↦ Real.sqrt (2 * Xb + 1) * (2 : ℝ) ^ (1 / 2 - h) *
      ((2 : ℝ) ^ (-(1 / 2 - h))) ^ l) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul
      (Real.sqrt (2 * Xb + 1) * (2 : ℝ) ^ (1 / 2 - h))
    rwa [mul_zero] at h0
  obtain ⟨l, ⟨w, hw, hq, hX, hfw⟩, hl1, hlt⟩ := (hne.and_eventually
    ((eventually_ge_atTop 1).and (htend.eventually (gt_mem_nhds hε)))).exists
  refine hfw (hzero ?_)
  rw [dist_eq_norm]
  exact (norm_sub_singular_le_pow hh hh1 hw hXb hl1 hq hX).trans_lt hlt

end NavierStokes.ForceGevrey
