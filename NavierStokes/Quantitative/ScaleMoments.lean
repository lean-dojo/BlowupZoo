/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Iteration.Endpoint.BaseError
import NavierStokes.Quantitative.CriticalNorms
import Questions.NavierStokes

/-!
# Moments near the singular point: a power of the similarity scale in a cone, a bound beyond it

## Motivation

Question `truncation` (Hou's fourth question; thought experiment `truncate-cycles`): when the
construction is cut after finitely many correction cycles, in which Lebesgue classes is the
force that is left, near the singular point? The upper bounds of the library for such a force
have one shape: a power of the similarity scale, up to logarithms, in a cone around the axis,
and a constant beyond the cone. This module of general lemmas turns a bound of that shape into
finite moments. The results that use it answer the question `truncation`: the moments of the
residuals of the stages of the correction cycles (`NavierStokes.StageResidual`) and of the force
of the stage sum cut after finitely many cycles (`NavierStokes.TruncatedFlow`). It is also used
for the residual of the base flow (`NavierStokes.ForceThreshold`).

## The idea

The `p`-th power of the field is integrated over space at each time by counting volume on
dyadic shells of the similarity scale, and then over time. No change of variables is used.

Let `q` be the similarity scale of a point of space-time before time one, for an exponent
`0 < h < 1/2`, `X = r² / (2 q)` its radial similarity variable and `η = z q ^ (-(1/2 - h))` its
axial similarity variable (`|η| < 1`). At a time `t` put `τ = 1 - t`. Every point has `q ≥ τ`
and `|z| < q ^ (1/2 - h)`, and in the cone `X ≤ X_b` also `r² ≤ 2 X_b q`. So the points of the
cone with `2ᵏ τ ≤ q < 2ᵏ⁺¹ τ`, on which `q ^ (-s) ≤ (2ᵏ τ) ^ (-s)`, lie in a box of volume
`16 X_b (2ᵏ⁺¹ τ) ^ (3/2 - h)`. For `s > 3/2 - h` the sum over `k` is a geometric series, a
constant times `τ ^ (3/2 - h - s)`, and this is integrable up to `τ = 0` when `s < 5/2 - h`. A
field with `‖g‖ ≤ C q ^ (-α)` in the cone has `‖g‖ ^ p ≤ C ^ p q ^ (-p α)` there, and as `q ≤ 1`
this is at most `C ^ p q ^ (-s)` for `s = max (p α) (2 - h)`, which lies in that range when
`p α < 5/2 - h`. A power of `1 + |log q|` is at most a constant times `q ^ (-δ)` for every
`δ > 0`, and `δ` is chosen after `p`.

For a field that is continuous on a product of a set of times and a set of space, the theorem
of Tonelli identifies the finiteness of the iterated integral with membership in the Lebesgue
space of the product set.

## Main results

The field `g` is any field on space-time with values in a normed group, and `q`, `X` are as
above. All statements are general: they hold for every field with the stated bounds.

* **general lemma** `NavierStokes.ScaleMoments.lintegral_lt_top_of_log_bound`: let `X_b ≥ 0`,
  `C ≥ 0`, `e` and `D` real, `k` natural, and let `g` satisfy, at the points near the singular point
  `(1, 0)` before time one, `‖g‖ ≤ C q ^ e (1 + |log q|) ^ k` where `X ≤ X_b` and `‖g‖ ≤ D` where
  `X > X_b`. Then there are `T₀ < 1` and `ρ₀ > 0` such that for every `p ≥ 0` with
  `p · (-e) < 5/2 - h` the iterated lower integral of `‖g‖ ^ p` over `‖x‖ ≤ ρ₀` and then over
  `T₀ < t < 1` is finite. `T₀` and `ρ₀` do not depend on `p`.
* **general lemma** `NavierStokes.ScaleMoments.lintegral_lt_top_of_scale_bound`: let `X_b ≥ 0`,
  `C ≥ 0`, `ε > 0` and let `g` satisfy, at every point with `1 - ε < t < 1` and `‖x‖ < ε`: `q ≤ 1`,
  `‖g‖ ≤ C q ^ (-α)` where `X ≤ X_b`, and `‖g‖ ≤ C` where `X > X_b`. Then for every `p ≥ 0` with
  `p α < 5/2 - h` the iterated lower integral of `‖g‖ ^ p` over `‖x‖ ≤ ε/2` and then over
  `1 - ε/2 < t < 1` is finite; `α` is any real number.
* **general lemma** `NavierStokes.ScaleMoments.exists_log_pow_le`,
  `NavierStokes.ScaleMoments.rpow_mul_log_pow_le`: for every `k` and `δ > 0` there is `M ≥ 0`
  with `(1 + |log q|) ^ k ≤ M q ^ (-δ)` for `0 < q ≤ 1`. So
  `C q ^ e (1 + |log q|) ^ k ≤ C M q ^ (e - δ)` there, for `C ≥ 0`.
* **general lemma** `NavierStokes.ScaleMoments.memLp_restrict_prod_iff`,
  `NavierStokes.ScaleMoments.memLp_iff_of_continuousOn`: for s-finite measures `μ`, `ν`, any
  sets `s`, `t` and `p > 0`, a function `g` is in `L^p` of `s ×ˢ t` for `μ.prod ν` (`MemLp`) if
  and only if it is almost everywhere strongly measurable there and the iterated lower integral
  of `‖g‖ ^ p` over `t` and then over `s` is finite (Tonelli). For measurable sets `A` of times
  and `K` of space and a field `g` that is continuous on `A ×ˢ K`, `g` is in `L^p` of `A ×ˢ K`
  for the Lebesgue measure of space-time if and only if that iterated integral is finite.
* **general lemma** `NavierStokes.ScaleMoments.tendsto_zero_of_le_rpow`: a function whose norm is
  eventually at most `C q ^ r` along a filter on which `q` tends to zero, with `r > 0`, tends to
  zero along that filter.
* **general lemma** `NavierStokes.ScaleMoments.dist_singular_lt`,
  `NavierStokes.ScaleMoments.eventually_mem_cylinder`: a point with `1 - ε < t < 1` and
  `‖x‖ < ε` is within `ε` of `(1, 0)`. For every `ε > 0`, near `(1, 0)`, before time one, a
  point has `1 - ε < t < 1` and `‖x‖ < ε`.
* **one example** `NavierStokes.ScaleMoments.ofReal_five_thirds`: the exponent `5/3` as an
  extended nonnegative number.

## Relations

* Inside the module: `lintegral_lt_top_of_log_bound` is a corollary of
  `lintegral_lt_top_of_scale_bound` with `α = -e + δ`, where `exists_log_pow_le` pays for the
  logarithm. `memLp_iff_of_continuousOn` is a corollary of `memLp_restrict_prod_iff`.
* Used here: `NavierStokes.LocalScaleGeometry.time_dist_le` (`q ≥ 1 - t`),
  `NavierStokes.SimilarityCoordinates.coordinateEta_abs_lt_one` (`|η| < 1`), the boxes of
  `NavierStokes.CriticalNorms` with `NavierStokes.CriticalNorms.volume_box_widths`, the filter
  `NavierStokes.GlobalBaseError.originPast` (the approach to the singular point from times
  before one), and Tonelli's theorem `MeasureTheory.setLIntegral_prod` of Mathlib.
* Used later: `NavierStokes.StageResidual.lintegral_lt_top_of_bounds` applies
  `lintegral_lt_top_of_log_bound` to the cone of the construction; from it come
  `NavierStokes.StageResidual.stage_lintegral_residual_lt_top` and
  `NavierStokes.TruncatedFlow.lintegral_force_lt_top`.
  `NavierStokes.ForceThreshold.lintegral_residual_lt_top` applies it to the residual of the base
  flow. `NavierStokes.TruncatedFlow.memLp_force` and
  `NavierStokes.ForceThreshold.memLp_residual_iff` use `memLp_iff_of_continuousOn`, and
  `NavierStokes.StageResidual.residual_tendsto_zero` uses `tendsto_zero_of_le_rpow`.

## What stays open

* These are sufficient conditions from bounds from above. Nothing here says that a moment is
  infinite.
* In the statements on moments the integrals are iterated lower integrals, first over space
  and then over time, and no measurability is asked. The two statements with `MemLp` are for a
  product measure: `memLp_restrict_prod_iff` for any two s-finite measures, with almost
  everywhere strong measurability as part of the statement, and `memLp_iff_of_continuousOn`
  for the Lebesgue measure of space-time and a field that is continuous on the set.
* The cylinders are small and end at the singular time; `T₀` and `ρ₀` come from an existence
  statement.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NavierStokes.ScaleMoments

open ProblemStatement CorrectionInitialization AxisymmetricFields
open CriticalNorms (box widths)

/-- A point `(t, x)` with `1 - ε < t < 1` and `‖x‖ < ε` is within `ε` of the singular point
`(1, 0)`.

Why it matters: a bound that holds near the singular point then holds on a cylinder
`1 - ε < t < 1`, `‖x‖ < ε`, the sets over which the moments are taken.
Proof idea: the distance of `ℝ × ℝ³` is the larger of `|t - 1|` and `‖x‖`. -/
theorem dist_singular_lt {ε t : ℝ} (ht1 : 1 - ε < t) (ht : t < 1) {x : ℝ^3}
    (hx : ‖x‖ < ε) : dist ((t, x) : SpaceTime) ((1 : ℝ), (0 : ℝ^3)) < ε := by
  rw [Prod.dist_eq]
  refine max_lt ?_ ?_
  · change dist t 1 < ε
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 ht)]
    linarith
  · change dist x 0 < ε
    rw [dist_zero_right]
    exact hx

/-- Near the singular point `(1, 0)`, before time one, a point `(t, x)` has `1 - ε < t < 1` and
`‖x‖ < ε`, for every `ε > 0`.

Why it matters: a bound on such a cylinder is a bound along the approach to the singular point
from times before one, the form in which the theorems on residuals state their bounds.
Proof idea: the time and the norm of the space coordinate are continuous at `(1, 0)`. -/
theorem eventually_mem_cylinder {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in GlobalBaseError.originPast, 1 - ε < w.1 ∧ w.1 < 1 ∧ ‖w.2‖ < ε := by
  have h1 : ∀ᶠ w in 𝓝 ((1 : ℝ), (0 : ℝ^3)), 1 - ε < w.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))
  have h2 : ∀ᶠ w in 𝓝 ((1 : ℝ), (0 : ℝ^3)), ‖w.2‖ < ε :=
    continuous_snd.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖(0 : ℝ^3)‖ < ε by rwa [norm_zero]))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
    GlobalBaseError.originPast_before] with w hw1 hw2 hw
  exact ⟨hw1, hw, hw2⟩

/-! ### Integrability from a bound by a power of the similarity scale -/

/-- A point before time one whose radial similarity variable is at most `Xb` and whose
similarity scale is at most `Λ` lies in the box with half-widths `√(2 Xb) √Λ`, `√(2 Xb) √Λ`,
`Λ ^ D`, where `D = 1/2 - h`: `r² = 2 X q` and `|z| = |η| q ^ D` with `|η| < 1`. -/
private theorem mem_box_of_scale_le {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {Xb : ℝ}
    (hXb : 0 ≤ Xb) {t : ℝ} (ht : t < 1) {x : ℝ^3} {Λ : ℝ}
    (hX : radialEnergy x / PhysicalWaveSum.physicalQ h (t, x) ≤ Xb)
    (hq : PhysicalWaveSum.physicalQ h (t, x) ≤ Λ) :
    x ∈ box (widths (Real.sqrt (2 * Xb)) 1 (CoordinateAlgebra.D h) Λ) := by
  have hqpos : 0 < PhysicalWaveSum.physicalQ h (t, x) :=
    PhysicalWaveSum.physicalQ_pos hh hh1 (w := (t, x)) ht
  have hΛ : 0 < Λ := hqpos.trans_le hq
  have hs : radialEnergy x ≤ Xb * PhysicalWaveSum.physicalQ h (t, x) :=
    (div_le_iff₀ hqpos).1 hX
  have hre : 2 * radialEnergy x = x 0 ^ 2 + x 1 ^ 2 := by
    unfold radialEnergy
    ring
  -- the two horizontal coordinates: `r² = 2 X q ≤ 2 Xb Λ`
  have hsum : x 0 ^ 2 + x 1 ^ 2 ≤ 2 * Xb * Λ := by
    have h1 := mul_le_mul_of_nonneg_left hq hXb
    linarith
  have hsq : Real.sqrt (2 * Xb * Λ) = Real.sqrt (2 * Xb) * Real.sqrt Λ :=
    Real.sqrt_mul (by positivity) Λ
  have h0 : |x 0| ≤ Real.sqrt (2 * Xb) * Real.sqrt Λ := by
    rw [← hsq]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (x 1)])
  have h1 : |x 1| ≤ Real.sqrt (2 * Xb) * Real.sqrt Λ := by
    rw [← hsq]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (x 0)])
  -- the vertical coordinate: `|z| = |η| q ^ D` with `|η| < 1` and `q ≤ Λ`
  have hDpos : 0 < CoordinateAlgebra.D h := by
    unfold CoordinateAlgebra.D
    linarith
  have hD : (1 - 2 * h) / 2 = CoordinateAlgebra.D h := by
    unfold CoordinateAlgebra.D
    ring
  have hηdef : SimilarityProfile.eta h (profilePoint t x) =
      x 2 / PhysicalWaveSum.physicalQ h (t, x) ^ ((1 - 2 * h) / 2) := rfl
  have hηlt : |SimilarityProfile.eta h (profilePoint t x)| < 1 :=
    SimilarityCoordinates.coordinateEta_abs_lt_one (a := 2 * h) (by linarith) (by linarith)
      (p := (1 - t, x 2)) (sub_pos.2 ht)
  have hqD : 0 < PhysicalWaveSum.physicalQ h (t, x) ^ CoordinateAlgebra.D h :=
    Real.rpow_pos_of_pos hqpos _
  have h2 : |x 2| ≤ 1 * Λ ^ CoordinateAlgebra.D h := by
    rw [hηdef, hD, abs_div, abs_of_pos hqD, div_lt_one hqD] at hηlt
    rw [one_mul]
    exact hηlt.le.trans (Real.rpow_le_rpow hqpos.le hq hDpos.le)
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The summand of the dyadic estimate: `(2ᵏ τ) ^ (-s) (2ᵏ⁺¹ τ) ^ β = 2 ^ β τ ^ (β - s) aᵏ` with
the ratio `a = 2 ^ (β - s)`. -/
private theorem shell_term {τ : ℝ} (hτ : 0 < τ) (s β : ℝ) (k : ℕ) :
    (2 ^ k * τ) ^ (-s) * (2 ^ (k + 1) * τ) ^ β =
      2 ^ β * τ ^ (β - s) * ((2 : ℝ) ^ (β - s)) ^ k := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hk : ∀ y : ℝ, ((2 : ℝ) ^ k) ^ y = ((2 : ℝ) ^ y) ^ k := by
    intro y
    rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul h2, mul_comm, Real.rpow_mul h2,
      Real.rpow_natCast]
  rw [Real.mul_rpow (by positivity) hτ.le, Real.mul_rpow (by positivity) hτ.le, pow_succ,
    Real.mul_rpow (by positivity) h2, hk, hk, sub_eq_add_neg,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add hτ, mul_pow]
  ring

/-- **The dyadic estimate at one time.** For `0 < h < 1/2`, `Xb ≥ 0`, `t < 1` and `s ≥ 0` the
integral over space of `q ^ (-s)` on the cone `r² / (2 q) ≤ Xb` is at most the sum over `k` of
`(2ᵏ τ) ^ (-s)` times the volume `16 Xb (2ᵏ⁺¹ τ) ^ (3/2 - h)` of a box that contains the
points of the cone with `2ᵏ τ ≤ q < 2ᵏ⁺¹ τ`, where `τ = 1 - t`. -/
private theorem lintegral_scale_le {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {Xb : ℝ}
    (hXb : 0 ≤ Xb) {t : ℝ} (ht : t < 1) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ x : ℝ^3, (if radialEnergy x / PhysicalWaveSum.physicalQ h (t, x) ≤ Xb then
        ENNReal.ofReal (PhysicalWaveSum.physicalQ h (t, x) ^ (-s)) else 0) ≤
      ∑' k : ℕ, ENNReal.ofReal ((2 ^ k * (1 - t)) ^ (-s)) *
        ENNReal.ofReal (16 * Xb * (2 ^ (k + 1) * (1 - t)) ^ (3 / 2 - h)) := by
  have hτ : 0 < 1 - t := sub_pos.2 ht
  -- pointwise: a point of the cone lies in the box of the dyadic shell of its scale
  have hpt : ∀ x : ℝ^3, (if radialEnergy x / PhysicalWaveSum.physicalQ h (t, x) ≤ Xb then
        ENNReal.ofReal (PhysicalWaveSum.physicalQ h (t, x) ^ (-s)) else 0) ≤
      ∑' k : ℕ, (box (widths (Real.sqrt (2 * Xb)) 1 (CoordinateAlgebra.D h)
        (2 ^ (k + 1) * (1 - t)))).indicator
          (fun _ ↦ ENNReal.ofReal ((2 ^ k * (1 - t)) ^ (-s))) x := by
    intro x
    split_ifs with hX
    · have hqτ : 1 - t ≤ PhysicalWaveSum.physicalQ h (t, x) := by
        have h1 := LocalScaleGeometry.time_dist_le hh hh1 (w := (t, x)) ht
        rwa [abs_sub_comm, abs_of_pos hτ] at h1
      obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near
        (x := PhysicalWaveSum.physicalQ h (t, x) / (1 - t)) (y := 2)
        ((one_le_div hτ).2 hqτ) one_lt_two
      have hlo : 2 ^ n * (1 - t) ≤ PhysicalWaveSum.physicalQ h (t, x) :=
        (le_div_iff₀ hτ).1 hn1
      have hhi : PhysicalWaveSum.physicalQ h (t, x) ≤ 2 ^ (n + 1) * (1 - t) :=
        ((div_lt_iff₀ hτ).1 hn2).le
      have hmem := mem_box_of_scale_le hh hh1 hXb ht hX hhi
      calc ENNReal.ofReal (PhysicalWaveSum.physicalQ h (t, x) ^ (-s))
          ≤ ENNReal.ofReal ((2 ^ n * (1 - t)) ^ (-s)) :=
            ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith))
        _ = (box (widths (Real.sqrt (2 * Xb)) 1 (CoordinateAlgebra.D h)
              (2 ^ (n + 1) * (1 - t)))).indicator
                (fun _ ↦ ENNReal.ofReal ((2 ^ n * (1 - t)) ^ (-s))) x :=
            (Set.indicator_of_mem hmem
              (fun _ ↦ ENNReal.ofReal ((2 ^ n * (1 - t)) ^ (-s)))).symm
        _ ≤ ∑' k : ℕ, (box (widths (Real.sqrt (2 * Xb)) 1 (CoordinateAlgebra.D h)
              (2 ^ (k + 1) * (1 - t)))).indicator
                (fun _ ↦ ENNReal.ofReal ((2 ^ k * (1 - t)) ^ (-s))) x :=
            le_tsum (fun k : ℕ ↦ (box (widths (Real.sqrt (2 * Xb)) 1
              (CoordinateAlgebra.D h) (2 ^ (k + 1) * (1 - t)))).indicator
                (fun _ ↦ ENNReal.ofReal ((2 ^ k * (1 - t)) ^ (-s))) x) n
    · exact zero_le
  -- the volume of the box of shell `k`
  have hvol : ∀ k : ℕ, volume (box (widths (Real.sqrt (2 * Xb)) 1 (CoordinateAlgebra.D h)
      (2 ^ (k + 1) * (1 - t)))) =
      ENNReal.ofReal (16 * Xb * (2 ^ (k + 1) * (1 - t)) ^ (3 / 2 - h)) := by
    intro k
    have hD : 1 + CoordinateAlgebra.D h = 3 / 2 - h := by
      unfold CoordinateAlgebra.D
      ring
    rw [CriticalNorms.volume_box_widths (Real.sqrt_nonneg _) (by positivity) 1
      (CoordinateAlgebra.D h), Real.sq_sqrt (by positivity), hD]
    congr 1
    ring
  -- integrate the pointwise bound and exchange the integral with the sum over the shells
  calc ∫⁻ x : ℝ^3, (if radialEnergy x / PhysicalWaveSum.physicalQ h (t, x) ≤ Xb then
        ENNReal.ofReal (PhysicalWaveSum.physicalQ h (t, x) ^ (-s)) else 0)
      ≤ ∫⁻ x : ℝ^3, ∑' k : ℕ, (box (widths (Real.sqrt (2 * Xb)) 1 (CoordinateAlgebra.D h)
          (2 ^ (k + 1) * (1 - t)))).indicator
            (fun _ ↦ ENNReal.ofReal ((2 ^ k * (1 - t)) ^ (-s))) x := lintegral_mono hpt
    _ = ∑' k : ℕ, ∫⁻ x : ℝ^3, (box (widths (Real.sqrt (2 * Xb)) 1 (CoordinateAlgebra.D h)
          (2 ^ (k + 1) * (1 - t)))).indicator
            (fun _ ↦ ENNReal.ofReal ((2 ^ k * (1 - t)) ^ (-s))) x :=
        lintegral_tsum fun k ↦
          (measurable_const.indicator (CriticalNorms.measurableSet_box _)).aemeasurable
    _ = ∑' k : ℕ, ENNReal.ofReal ((2 ^ k * (1 - t)) ^ (-s)) *
          ENNReal.ofReal (16 * Xb * (2 ^ (k + 1) * (1 - t)) ^ (3 / 2 - h)) := by
        refine tsum_congr fun k ↦ ?_
        rw [lintegral_indicator_const (CriticalNorms.measurableSet_box _), hvol k]

/-- The dyadic sum is a geometric series: for `τ > 0` and `Xb ≥ 0` it is
`16 Xb 2 ^ β (1 - 2 ^ (β - s))⁻¹ τ ^ (β - s)`, in the extended nonnegative numbers. -/
private theorem tsum_shell {τ : ℝ} (hτ : 0 < τ) {Xb : ℝ} (hXb : 0 ≤ Xb) (s β : ℝ) :
    ∑' k : ℕ, ENNReal.ofReal ((2 ^ k * τ) ^ (-s)) *
        ENNReal.ofReal (16 * Xb * (2 ^ (k + 1) * τ) ^ β) =
      ENNReal.ofReal (16 * Xb * 2 ^ β) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (β - s)))⁻¹ *
        ENNReal.ofReal (τ ^ (β - s)) := by
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (β - s) := Real.rpow_nonneg (by norm_num) _
  have h2β : (0 : ℝ) ≤ (2 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
  have hτe : 0 ≤ τ ^ (β - s) := Real.rpow_nonneg hτ.le _
  have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 ^ k * τ) ^ (-s)) *
      ENNReal.ofReal (16 * Xb * (2 ^ (k + 1) * τ) ^ β) =
      ENNReal.ofReal (16 * Xb * 2 ^ β) * ENNReal.ofReal (τ ^ (β - s)) *
        ENNReal.ofReal ((2 : ℝ) ^ (β - s)) ^ k := by
    intro k
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      ← ENNReal.ofReal_pow h2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h := shell_term hτ s β k
    linear_combination (16 * Xb) * h
  rw [tsum_congr hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  ring

/-- `(1 - t) ^ e` is integrable up to `t = 1` for `e > -1`. -/
private theorem lintegral_one_sub_rpow_lt_top {e : ℝ} (he : -1 < e) (T₀ : ℝ) :
    ∫⁻ t in Ioo T₀ 1, ENNReal.ofReal ((1 - t) ^ e) < ∞ := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ e) volume T₀ 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1 - T₀) (b := 0) he).comp_sub_left 1
    simpa using h
  have h2 : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ e) (Ioo T₀ 1) := h1.1.mono_set Ioo_subset_Ioc_self
  refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) h2.2
  exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_eq (Real.eNorm_eq_ofReal_abs _).symm

/-- **Integrability from a bound by a power of the similarity scale.** Let `0 < h < 1/2`,
`Xb ≥ 0`, `C ≥ 0`, `ε > 0`, and let `g` be a field on space-time such that at every point
`(t, x)` with `1 - ε < t < 1` and `‖x‖ < ε` the similarity scale `q` is at most one,
`‖g‖ ≤ C q ^ (-α)` where `r² / (2 q) ≤ Xb`, and `‖g‖ ≤ C` where `r² / (2 q) > Xb`. Then for every
`p ≥ 0` with `p α < 5/2 - h` the iterated lower integral of `‖g‖ ^ p`, over the closed ball of
radius `ε/2` and then over the times `1 - ε/2 < t < 1`, is finite. No measurability of `g` is
assumed, and `α` is any real number. The dyadic estimate needs an exponent `s` of `q` with
`3/2 - h < s < 5/2 - h`; as `q ≤ 1`, the bound `q ^ (-p α)` is at most `q ^ (-s)` for
`s = max (p α) (2 - h)`.

Why it matters: this is the count behind every moment of this folder: a bound by a power of the
similarity scale in the cone gives finite moments for the exponents `p` with `p α < 5/2 - h`.
Proof idea: at a time `t` the points of the cone with `2ᵏ (1 - t) ≤ q < 2ᵏ⁺¹ (1 - t)` lie in a
box of volume `16 X_b (2ᵏ⁺¹ (1 - t)) ^ (3/2 - h)`; the sum over `k` is a geometric series, a
constant times `(1 - t) ^ (3/2 - h - s)`, which is integrable up to `t = 1`. Beyond the cone the
field is bounded on a ball of finite volume. -/
theorem lintegral_lt_top_of_scale_bound {E : Type*} [NormedAddCommGroup E] {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {Xb C ε α : ℝ} (hXb : 0 ≤ Xb) (hC : 0 ≤ C) (hε : 0 < ε)
    {g : SpaceTime → E}
    (hb : ∀ t : ℝ, 1 - ε < t → t < 1 → ∀ x : ℝ^3, ‖x‖ < ε →
      PhysicalWaveSum.physicalQ h (t, x) ≤ 1 ∧
      (radialEnergy x / PhysicalWaveSum.physicalQ h (t, x) ≤ Xb →
        ‖g (t, x)‖ ≤ C * PhysicalWaveSum.physicalQ h (t, x) ^ (-α)) ∧
      (Xb < radialEnergy x / PhysicalWaveSum.physicalQ h (t, x) → ‖g (t, x)‖ ≤ C))
    {p : ℝ} (hp : 0 ≤ p) (hpα : p * α < 5 / 2 - h) :
    ∫⁻ t in Ioo (1 - ε / 2) 1, ∫⁻ x in Metric.closedBall (0 : ℝ^3) (ε / 2),
      ‖g (t, x)‖ₑ ^ p < ∞ := by
  -- an exponent `s ≥ p α` of the scale in the range of the dyadic estimate
  obtain ⟨s, hps, hs1, hs2⟩ : ∃ s : ℝ, p * α ≤ s ∧ 3 / 2 - h < s ∧ s < 5 / 2 - h :=
    ⟨max (p * α) (2 - h), le_max_left _ _, by linarith [le_max_right (p * α) (2 - h)],
      max_lt hpα (by linarith)⟩
  have hs : 0 ≤ s := by linarith
  have he : -1 < 3 / 2 - h - s := by linarith
  have hgeo : ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 - h - s)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  -- the integral over space at one time
  have hinner : ∀ t ∈ Ioo (1 - ε / 2) 1,
      ∫⁻ x in Metric.closedBall (0 : ℝ^3) (ε / 2), ‖g (t, x)‖ₑ ^ p ≤
        ENNReal.ofReal (C ^ p) * volume (Metric.closedBall (0 : ℝ^3) (ε / 2)) +
          ENNReal.ofReal (C ^ p) * (ENNReal.ofReal (16 * Xb * 2 ^ (3 / 2 - h)) *
            (1 - ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 - h - s)))⁻¹) *
            ENNReal.ofReal ((1 - t) ^ (3 / 2 - h - s)) := by
    intro t ht
    have ht1 : t < 1 := ht.2
    have hτ : 0 < 1 - t := sub_pos.2 ht1
    have hpt : ∀ x ∈ Metric.closedBall (0 : ℝ^3) (ε / 2), ‖g (t, x)‖ₑ ^ p ≤
        ENNReal.ofReal (C ^ p) *
          (1 + (if radialEnergy x / PhysicalWaveSum.physicalQ h (t, x) ≤ Xb then
            ENNReal.ofReal (PhysicalWaveSum.physicalQ h (t, x) ^ (-s)) else 0)) := by
      intro x hx
      have hxε : ‖x‖ < ε := by
        have h3 : ‖x‖ ≤ ε / 2 := mem_closedBall_zero_iff.1 hx
        linarith
      obtain ⟨hq1, hin, hout⟩ := hb t (by linarith [ht.1]) ht1 x hxε
      have hqpos : 0 < PhysicalWaveSum.physicalQ h (t, x) :=
        PhysicalWaveSum.physicalQ_pos hh hh1 (w := (t, x)) ht1
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
      by_cases hX : radialEnergy x / PhysicalWaveSum.physicalQ h (t, x) ≤ Xb
      · rw [ite_eq_left hX]
        have h3 : ‖g (t, x)‖ ^ p ≤ C ^ p * PhysicalWaveSum.physicalQ h (t, x) ^ (-s) := by
          calc ‖g (t, x)‖ ^ p ≤ (C * PhysicalWaveSum.physicalQ h (t, x) ^ (-α)) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) (hin hX) hp
            _ = C ^ p * PhysicalWaveSum.physicalQ h (t, x) ^ (-(p * α)) := by
                rw [Real.mul_rpow hC (Real.rpow_nonneg hqpos.le _), ← Real.rpow_mul hqpos.le]
                congr 2
                ring
            _ ≤ C ^ p * PhysicalWaveSum.physicalQ h (t, x) ^ (-s) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_ge hqpos hq1 (neg_le_neg hps))
                  (Real.rpow_nonneg hC p)
        calc ENNReal.ofReal (‖g (t, x)‖ ^ p)
            ≤ ENNReal.ofReal (C ^ p * PhysicalWaveSum.physicalQ h (t, x) ^ (-s)) :=
              ENNReal.ofReal_le_ofReal h3
          _ = ENNReal.ofReal (C ^ p) *
              ENNReal.ofReal (PhysicalWaveSum.physicalQ h (t, x) ^ (-s)) :=
              ENNReal.ofReal_mul (Real.rpow_nonneg hC p)
          _ ≤ ENNReal.ofReal (C ^ p) *
              (1 + ENNReal.ofReal (PhysicalWaveSum.physicalQ h (t, x) ^ (-s))) :=
              mul_le_mul_right le_add_self _
      · rw [ite_eq_right hX, add_zero, mul_one]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (norm_nonneg _) (hout (not_le.1 hX)) hp)
    calc ∫⁻ x in Metric.closedBall (0 : ℝ^3) (ε / 2), ‖g (t, x)‖ₑ ^ p
        ≤ ∫⁻ x in Metric.closedBall (0 : ℝ^3) (ε / 2), ENNReal.ofReal (C ^ p) *
            (1 + (if radialEnergy x / PhysicalWaveSum.physicalQ h (t, x) ≤ Xb then
              ENNReal.ofReal (PhysicalWaveSum.physicalQ h (t, x) ^ (-s)) else 0)) :=
          setLIntegral_mono' Metric.isClosed_closedBall.measurableSet hpt
      _ = ENNReal.ofReal (C ^ p) * (volume (Metric.closedBall (0 : ℝ^3) (ε / 2)) +
            ∫⁻ x in Metric.closedBall (0 : ℝ^3) (ε / 2),
              (if radialEnergy x / PhysicalWaveSum.physicalQ h (t, x) ≤ Xb then
                ENNReal.ofReal (PhysicalWaveSum.physicalQ h (t, x) ^ (-s)) else 0)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
            setLIntegral_one]
      _ ≤ ENNReal.ofReal (C ^ p) * (volume (Metric.closedBall (0 : ℝ^3) (ε / 2)) +
            ENNReal.ofReal (16 * Xb * 2 ^ (3 / 2 - h)) *
              (1 - ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 - h - s)))⁻¹ *
              ENNReal.ofReal ((1 - t) ^ (3 / 2 - h - s))) := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans
            ((lintegral_scale_le hh hh1 hXb ht1 hs).trans_eq
              (tsum_shell hτ hXb s (3 / 2 - h)))
      _ = _ := by ring
  -- the integral over time
  have hK₁ : ENNReal.ofReal (C ^ p) * volume (Metric.closedBall (0 : ℝ^3) (ε / 2)) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top
  have hK₂ : ENNReal.ofReal (C ^ p) * (ENNReal.ofReal (16 * Xb * 2 ^ (3 / 2 - h)) *
      (1 - ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 - h - s)))⁻¹) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hgeo)))
  calc ∫⁻ t in Ioo (1 - ε / 2) 1, ∫⁻ x in Metric.closedBall (0 : ℝ^3) (ε / 2),
        ‖g (t, x)‖ₑ ^ p
      ≤ ∫⁻ t in Ioo (1 - ε / 2) 1,
          (ENNReal.ofReal (C ^ p) * volume (Metric.closedBall (0 : ℝ^3) (ε / 2)) +
            ENNReal.ofReal (C ^ p) * (ENNReal.ofReal (16 * Xb * 2 ^ (3 / 2 - h)) *
              (1 - ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 - h - s)))⁻¹) *
              ENNReal.ofReal ((1 - t) ^ (3 / 2 - h - s))) :=
        setLIntegral_mono' measurableSet_Ioo hinner
    _ = ENNReal.ofReal (C ^ p) * volume (Metric.closedBall (0 : ℝ^3) (ε / 2)) *
          volume (Ioo (1 - ε / 2) (1 : ℝ)) +
        ENNReal.ofReal (C ^ p) * (ENNReal.ofReal (16 * Xb * 2 ^ (3 / 2 - h)) *
          (1 - ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 - h - s)))⁻¹) *
          ∫⁻ t in Ioo (1 - ε / 2) 1, ENNReal.ofReal ((1 - t) ^ (3 / 2 - h - s)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ hK₂.ne]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hK₁ measure_Ioo_lt_top,
        ENNReal.mul_lt_top hK₂ (lintegral_one_sub_rpow_lt_top he _)⟩

/-! ### A bound with a power of the logarithm of the scale -/

/-- Every power of `1 + |log q|` is at most a constant times `q^(-δ)` on `0 < q ≤ 1`, for every
`δ > 0`.

Why it matters: a logarithmic factor in a bound costs only an arbitrarily small power of the
scale, so it does not change which moments are finite.
Proof idea: with `x = -log q ≥ 0`, `m = k + 1` and `c = max 1 (m / δ)`,
`1 + x ≤ c (1 + δ x / m) ≤ c exp (δ x / m)`, and the power `m` of the right side is
`cᵐ q^(-δ)`. -/
theorem exists_log_pow_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → (1 + |Real.log q|) ^ k ≤ M * q ^ (-δ) := by
  set m : ℝ := ((k + 1 : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by positivity
  set c : ℝ := max 1 (m / δ) with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc2 : m / δ ≤ c := le_max_right _ _
  refine ⟨c ^ (k + 1), by positivity, fun q hq hq1 ↦ ?_⟩
  have hx : 0 ≤ -Real.log q := neg_nonneg.2 (Real.log_nonpos hq.le hq1)
  rw [abs_of_nonpos (Real.log_nonpos hq.le hq1)]
  have hy : 0 ≤ δ * -Real.log q / m := by positivity
  have h1 : 1 + -Real.log q ≤ c * (1 + δ * -Real.log q / m) := by
    have he : -Real.log q = m / δ * (δ * -Real.log q / m) := by field_simp
    calc
      1 + -Real.log q = 1 + m / δ * (δ * -Real.log q / m) := by rw [← he]
      _ ≤ c + c * (δ * -Real.log q / m) :=
        add_le_add hc1 (mul_le_mul_of_nonneg_right hc2 hy)
      _ = c * (1 + δ * -Real.log q / m) := by ring
  have h2 : 1 + δ * -Real.log q / m ≤ Real.exp (δ * -Real.log q / m) := by
    linarith [Real.add_one_le_exp (δ * -Real.log q / m)]
  have h3 : Real.exp (δ * -Real.log q / m) ^ (k + 1) = q ^ (-δ) := by
    rw [← Real.exp_natCast_mul, Real.rpow_def_of_pos hq, ← hm]
    congr 1
    field_simp
  calc
    (1 + -Real.log q) ^ k ≤ (1 + -Real.log q) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ k)
    _ ≤ (c * Real.exp (δ * -Real.log q / m)) ^ (k + 1) :=
      pow_le_pow_left₀ (by linarith) (h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))) _
    _ = c ^ (k + 1) * q ^ (-δ) := by rw [mul_pow, h3]

/-- A power `q ^ e` times a power of `1 + |log q|` is at most a constant times `q ^ (e - δ)`:
if `(1 + |log q|) ^ k ≤ M q ^ (-δ)` at a `q > 0` and `C ≥ 0`, then
`C q ^ e (1 + |log q|) ^ k ≤ C M q ^ (e - δ)`.

Why it matters: a bound with a logarithm becomes a bound by a pure power, at the loss `δ` in the
exponent.
Proof idea: multiply the hypothesis by `C q ^ e ≥ 0` and add the exponents. -/
theorem rpow_mul_log_pow_le {C M δ q : ℝ} {k : ℕ} (hC : 0 ≤ C) (hq : 0 < q)
    (hlog : (1 + |Real.log q|) ^ k ≤ M * q ^ (-δ)) (e : ℝ) :
    C * q ^ e * (1 + |Real.log q|) ^ k ≤ C * M * q ^ (e - δ) := by
  calc C * q ^ e * (1 + |Real.log q|) ^ k
      ≤ C * q ^ e * (M * q ^ (-δ)) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hC (Real.rpow_nonneg hq.le _))
    _ = C * M * q ^ (e - δ) := by
        rw [sub_eq_add_neg, Real.rpow_add hq]
        ring

/-- **Integrability from a bound by a power of the similarity scale and a power of its
logarithm.** Let `0 < h < 1/2` and `Xb ≥ 0`, and let `g` be a field on space-time such that at
the points near the singular point `(1, 0)`, before time one, `‖g‖ ≤ C q ^ e (1 + |log q|) ^ k`
where `r² / (2 q) ≤ Xb` and `‖g‖ ≤ D` where `r² / (2 q) > Xb`; here `C ≥ 0`, `e` and `D` are
any real numbers and `k` is any natural number. Then there are `T₀ < 1` and `ρ₀ > 0` such that
for every `p ≥ 0` with `p · (-e) < 5/2 - h` the iterated lower integral of `‖g‖ ^ p`, over the
closed ball of radius `ρ₀` and then over the times `T₀ < t < 1`, is finite. `T₀` and `ρ₀` do
not depend on `p`, and no measurability of `g` is assumed. The logarithm costs a power `q ^ (-δ)`
with `δ > 0` as small as `p` requires (`exists_log_pow_le`); the rest is
`lintegral_lt_top_of_scale_bound`. For `e ≥ 0` the condition holds for every `p ≥ 0`. The
statement is general: it holds for every field with these two bounds.

Why it matters: the upper bounds for the residuals of the stages and for the force of the cut
flow have this form, so this one count gives their moments on small cylinders that end at the
singular time (`NavierStokes.StageResidual.stage_lintegral_residual_lt_top`,
`NavierStokes.TruncatedFlow.lintegral_force_lt_top`). It is a sufficient condition from an upper
bound: nothing here says that a moment is infinite when the condition fails.
Proof idea: the two bounds hold on a cylinder `1 - ε < t < 1`, `‖x‖ < ε`, where also `q ≤ 1`.
For a given `p` choose `δ > 0` with `p (-e + δ) < 5/2 - h`, replace the logarithm by `M q^(-δ)`
and apply `lintegral_lt_top_of_scale_bound` with `α = -e + δ` and the constant `max (C M) D`. -/
@[answers truncation : lemma]
theorem lintegral_lt_top_of_log_bound {E : Type*} [NormedAddCommGroup E] {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {Xb C D e : ℝ} {k : ℕ} (hXb : 0 ≤ Xb) (hC : 0 ≤ C)
    {g : SpaceTime → E}
    (hin : ∀ᶠ w in GlobalBaseError.originPast,
      radialEnergy w.2 / PhysicalWaveSum.physicalQ h w ≤ Xb →
        ‖g w‖ ≤ C * PhysicalWaveSum.physicalQ h w ^ e *
          (1 + |Real.log (PhysicalWaveSum.physicalQ h w)|) ^ k)
    (hout : ∀ᶠ w in GlobalBaseError.originPast,
      Xb < radialEnergy w.2 / PhysicalWaveSum.physicalQ h w → ‖g w‖ ≤ D) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ p : ℝ, 0 ≤ p → p * -e < 5 / 2 - h →
      ∫⁻ t in Ioo T₀ 1, ∫⁻ x in Metric.closedBall (0 : ℝ^3) ρ₀, ‖g (t, x)‖ₑ ^ p < ∞ := by
  have hq1 : ∀ᶠ w in GlobalBaseError.originPast, PhysicalWaveSum.physicalQ h w ≤ 1 :=
    (GlobalBaseError.originPast_q_tendsto_zero hh hh1).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
  have hev := hin.and (hout.and hq1)
  rw [GlobalBaseError.originPast, eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨1 - ε / 2, by linarith, ε / 2, by positivity, fun p hp hlt ↦ ?_⟩
  obtain ⟨δ, hδ, hpδ⟩ := exists_pos_mul_lt (sub_pos.2 hlt) p
  obtain ⟨M, hM, hlog⟩ := exists_log_pow_le k hδ
  refine lintegral_lt_top_of_scale_bound hh hh1 (Xb := Xb) (C := max (C * M) D)
    (α := -e + δ) hXb ((mul_nonneg hC hM).trans (le_max_left _ _)) hε (g := g)
    (fun t ht1 ht x hx ↦ ?_) hp (by rw [mul_add]; linarith)
  obtain ⟨hin', hout', hq⟩ := hball (dist_singular_lt ht1 ht hx)
    (show ((t, x) : SpaceTime) ∈ SpacetimeEndpoint.openPast 1 from ⟨ht, mem_univ _⟩)
  have hqpos : 0 < PhysicalWaveSum.physicalQ h (t, x) :=
    PhysicalWaveSum.physicalQ_pos hh hh1 (w := (t, x)) ht
  refine ⟨hq, fun hX ↦ ?_, fun hX ↦ (hout' hX).trans (le_max_right _ _)⟩
  have he : -(-e + δ) = e - δ := by ring
  rw [he]
  exact ((hin' hX).trans (rpow_mul_log_pow_le hC hqpos (hlog _ hqpos hq) e)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hqpos.le _))

/-! ### A limit -/

/-- A function whose norm is eventually at most `C q ^ r` along a filter on which `q` tends to
zero, with `r > 0`, tends to zero along that filter. No sign of `C` or of `q` is asked.

Why it matters: a bound by a positive power of the similarity scale gives the limit zero at the
singular point (`NavierStokes.StageResidual.residual_tendsto_zero`).
Proof idea: `q ^ r` tends to `0 ^ r = 0` by the continuity of the power at zero for `r > 0`;
then squeeze. -/
theorem tendsto_zero_of_le_rpow {α E : Type*} [NormedAddCommGroup E] {l : Filter α}
    {q : α → ℝ} {G : α → E} {C r : ℝ} (hr : 0 < r) (hq : Tendsto q l (𝓝 0))
    (hb : ∀ᶠ w in l, ‖G w‖ ≤ C * q w ^ r) : Tendsto G l (𝓝 0) := by
  have h1 : Tendsto (fun w ↦ q w ^ r) l (𝓝 ((0 : ℝ) ^ r)) :=
    (Real.continuousAt_rpow_const 0 _ (Or.inr hr.le)).tendsto.comp hq
  have h2 := h1.const_mul C
  rw [Real.zero_rpow hr.ne', mul_zero] at h2
  exact squeeze_zero_norm' hb h2

/-! ### Lebesgue classes on product sets -/

/-- **Membership in a Lebesgue class on a product set.** Let `μ` and `ν` be s-finite measures,
`s` and `t` any sets, `g` a function on the product with values in a normed group and `p > 0`.
Then `g` is in `L^p` of `s ×ˢ t` for the product measure (`MemLp`: almost everywhere strongly
measurable with a finite `L^p` functional, which is a quasinorm for `p < 1`) if and only if it
is almost everywhere strongly measurable for the restricted product measure and the iterated
lower integral of `‖g‖ ^ p`, over `t` and then over `s`, is finite. This is Tonelli's theorem
(`MeasureTheory.setLIntegral_prod`) with the definition of `MemLp`.

Why it matters: the moment theorems of this folder bound iterated integrals; this turns them
into statements about Lebesgue classes on cylinders of space-time. -/
theorem memLp_restrict_prod_iff {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {g : α × β → E} {s : Set α} {t : Set β} {p : ℝ} (hp : 0 < p) :
    MemLp g (ENNReal.ofReal p) ((μ.prod ν).restrict (s ×ˢ t)) ↔
      AEStronglyMeasurable g ((μ.prod ν).restrict (s ×ˢ t)) ∧
        ∫⁻ x in s, ∫⁻ y in t, ‖g (x, y)‖ₑ ^ p ∂ν ∂μ < ∞ := by
  have key : ∀ _ : AEStronglyMeasurable g ((μ.prod ν).restrict (s ×ˢ t)),
      (MemLp g (ENNReal.ofReal p) ((μ.prod ν).restrict (s ×ˢ t)) ↔
        ∫⁻ x in s, ∫⁻ y in t, ‖g (x, y)‖ₑ ^ p ∂ν ∂μ < ∞) := fun hm ↦ by
    have hint : ∫⁻ w in s ×ˢ t, ‖g w‖ₑ ^ p ∂μ.prod ν =
        ∫⁻ x in s, ∫⁻ y in t, ‖g (x, y)‖ₑ ^ p ∂ν ∂μ :=
      setLIntegral_prod _ (hm.eNorm.pow_const p)
    have hiff := eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal hp.le, hint] at hiff
    exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hp).ne').trans hiff
  exact ⟨fun h ↦ ⟨h.aestronglyMeasurable, (key h.aestronglyMeasurable).1 h⟩,
    fun h ↦ (key h.1).2 h.2⟩

/-- **Membership in a Lebesgue class on a product set of space-time, for a continuous field.**
Let `A` be a measurable set of times, `K` a measurable set of space and `g` a field that is
continuous on `A ×ˢ K`. For `p > 0`, `g` is in `L^p` of `A ×ˢ K` for the Lebesgue measure of
space-time (`MemLp`) if and only if the iterated lower integral of `‖g‖ ^ p`, over `K` and then
over `A`, is finite (`memLp_restrict_prod_iff`; the continuity gives the measurability).

Why it matters: the forces and residuals of this folder are continuous before the singular
time, so for them a finite iterated integral is membership in `L^p` of the cylinder
(`NavierStokes.TruncatedFlow.memLp_force`, `NavierStokes.ForceThreshold.memLp_residual_iff`). -/
theorem memLp_iff_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {g : SpaceTime → E} {A : Set ℝ} {K : Set ℝ^3} (hA : MeasurableSet A) (hK : MeasurableSet K)
    (hg : ContinuousOn g (A ×ˢ K)) {p : ℝ} (hp : 0 < p) :
    MemLp g (ENNReal.ofReal p) (volume.restrict (A ×ˢ K)) ↔
      ∫⁻ t in A, ∫⁻ x in K, ‖g (t, x)‖ₑ ^ p < ∞ :=
  (memLp_restrict_prod_iff hp).trans (and_iff_right (hg.aestronglyMeasurable (hA.prod hK)))

/-- The exponent `5/3` as an extended nonnegative number: `ENNReal.ofReal (5/3) = 5/3`.

Why it matters: the statements on the class `L^(5/3)` carry the exponent as a quotient of
extended nonnegative numbers, and the general statements carry `ENNReal.ofReal p`.
Proof idea: the conversion of a quotient of positive reals. -/
theorem ofReal_five_thirds : ENNReal.ofReal (5 / 3 : ℝ) = 5 / 3 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

end NavierStokes.ScaleMoments
