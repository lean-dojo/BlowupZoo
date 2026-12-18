/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import PDE.Analysis.Complex.Definitions

/-!
# The limit of a sequence of curves that converges geometrically in `Hᵐ`

Let `Gₙ` be curves of symbols, continuous in `Hᵐ` on `[a, b]`, with `‖Gₙ(t)‖²_{Hᵐ} ≤ B`, the
symmetry `Gₙ(t)(-ξ) = conj Gₙ(t)(ξ)` almost everywhere, and `‖G_{n+1}(t) - Gₙ(t)‖²_{Hᵐ} ≤ K (1/4)ⁿ`.
`Breakdown.SmoothFlow.hsCurve_limit` gives a curve `L`, continuous in `Hᵐ`, with the same bound and
symmetry, such that `sup_t ‖Gₙ(t) - L(t)‖²_{Hᵐ}` tends to zero.
`Breakdown.SmoothFlow.exists_varConst_fixedPoint` in
`NavierStokes.Unforced.Uniqueness.RegLocalAuxFix` applies it to the Picard iterates, and
`NavierStokes.Unforced.Frac.RegPowerLocal` uses it too.

## Motivation

The Picard iteration produces a sequence of curves of symbols whose consecutive distances decrease
geometrically. Does it have a limit that is again a continuous curve? This module says yes. It
serves the local existence of the regularity step of the chain from a profile to the breakdown on
`ℝ³` (question `unforced`).

## The idea

The norm `‖f‖_{Hᵐ}` is the `L²` norm for the measure `(1 + |ξ|²)ᵐ dξ`, which has the same null
sets as Lebesgue measure, and `L²` of that measure is complete. At each time the sequence is a
Cauchy sequence there, so it has a limit. The convergence is uniform in time because the bound
`K (1/4)ⁿ` of the steps is. A uniform limit of continuous curves is continuous, the bound `B`
passes to the limit, and so does the symmetry `G(-ξ) = conj G(ξ)`, which holds almost
everywhere.

## Main results

* **general lemma** `Breakdown.SmoothFlow.hsCurve_limit`: let `Gₙ` be curves that are continuous in
  `Hᵐ` on `[a, b]`, with `‖Gₙ(t)‖²_{Hᵐ} ≤ B`, with `Gₙ(t)(-ξ) = conj Gₙ(t)(ξ)` for almost every `ξ`,
  and with `‖G_{n+1}(t) - Gₙ(t)‖²_{Hᵐ} ≤ K (1/4)ⁿ` for all `t` in `[a, b]`. Then there is a curve
  `L`, continuous in `Hᵐ` on `[a, b]`, with the same bound and the same symmetry, such that
  `sup_t ‖Gₙ(t) - L(t)‖²_{Hᵐ}` tends to zero.

## Relations

Uses the definitions of `NavierStokes.Unforced.Uniqueness.RegToolkit`. Used by
`Breakdown.SmoothFlow.exists_varConst_fixedPoint` in
`NavierStokes.Unforced.Uniqueness.RegLocalAuxFix` and by
`NavierStokes.Unforced.Frac.RegPowerLocal`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

private def hsMeasure (m : ℕ) : Measure Space :=
  volume.withDensity (fun ξ => ENNReal.ofReal (hsWeight m ξ))

private theorem hsMeasure_ac (m : ℕ) : hsMeasure m ≪ volume :=
  withDensity_absolutelyContinuous _ _

private theorem volume_ac_hsMeasure (m : ℕ) : (volume : Measure Space) ≪ hsMeasure m :=
  withDensity_absolutelyContinuous' (pmap_measurable_weight m).aemeasurable
    (Eventually.of_forall fun ξ => by
      unfold hsWeight
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity)

private theorem eLpNorm_hsMeasure (m : ℕ) (f : Space → Coef)
    (hf : AEStronglyMeasurable f (hsMeasure m)) :
    eLpNorm f 2 (hsMeasure m) = hsNormSq m f ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  unfold hsMeasure hsNormSq
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (pmap_measurable_weight m)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply, ENNReal.toReal_ofNat, ENNReal.rpow_two]

private theorem hsNormSq_eq_eLpNorm (m : ℕ) (f : Space → Coef)
    (hf : AEStronglyMeasurable f (hsMeasure m)) :
    hsNormSq m f = eLpNorm f 2 (hsMeasure m) ^ 2 := by
  rw [eLpNorm_hsMeasure m f hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem eLpNorm_le_sqrt (m : ℕ) {f : Space → Coef} {X : ℝ}
    (hf : AEStronglyMeasurable f (hsMeasure m)) (h : hsNormSq m f ≤ ENNReal.ofReal X) :
    eLpNorm f 2 (hsMeasure m) ≤ ENNReal.ofReal (Real.sqrt X) := by
  rw [eLpNorm_hsMeasure m f hf]
  rcases le_or_gt X 0 with hX | hX
  · rw [ENNReal.ofReal_of_nonpos hX] at h
    rw [nonpos_iff_eq_zero.mp h, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le
  · calc hsNormSq m f ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal X ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt X) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hX.le (by norm_num), Real.sqrt_eq_rpow]

private theorem memLp_hsMeasure (m : ℕ) {f : Space → Coef}
    (hf : AEStronglyMeasurable f volume) (h : hsNormSq m f < ⊤) :
    MemLp f 2 (hsMeasure m) := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  rw [eLpNorm_hsMeasure m f (AEStronglyMeasurable.mono_ac (hsMeasure_ac m) hf)]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.ne

private theorem eLpNorm_Lp_hsMeasure (m : ℕ) (u : Lp Coef 2 (hsMeasure m)) :
    eLpNorm u 2 (hsMeasure m) = ENNReal.ofReal ‖u‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]

private theorem hsNormSq_comp_neg (m : ℕ) (f : Space → Coef) :
    hsNormSq m (fun ξ => f (-ξ)) = hsNormSq m f := by
  unfold hsNormSq
  have hw : ∀ ξ : Space, hsWeight m (-ξ) = hsWeight m ξ := fun ξ => by simp [hsWeight]
  calc ∫⁻ ξ, ENNReal.ofReal (hsWeight m ξ) * ‖f (-ξ)‖ₑ ^ 2
      = ∫⁻ ξ, ENNReal.ofReal (hsWeight m (-ξ)) * ‖f (-ξ)‖ₑ ^ 2 := by simp_rw [hw]
    _ = _ := lintegral_neg_eq_self (fun ξ => ENNReal.ofReal (hsWeight m ξ) * ‖f ξ‖ₑ ^ 2)

private theorem enorm_conjVec_eq (z : Coef) : ‖conjVec z‖ₑ = ‖z‖ₑ := by
  have h : ‖conjVec z‖ = ‖z‖ := by
    simp [EuclideanSpace.norm_eq, conjVec]
  rw [← ofReal_norm, h, ofReal_norm]

private theorem hsNormSq_comp_conj (m : ℕ) (f : Space → Coef) :
    hsNormSq m (fun ξ => conjVec (f ξ)) = hsNormSq m f := by
  simp only [hsNormSq, enorm_conjVec_eq]

/-- A sequence of curves with geometrically small steps in `Hᵐ` has a continuous limit curve. The
curves `G n` are continuous in `Hᵐ` on `[a, b]` with squared norm at most `B`, satisfy
`G n t (-ξ) = conjVec (G n t ξ)` almost everywhere, and have steps of squared norm at most
`K (1/4)ⁿ`; the limit keeps the bound and the symmetry, and the convergence is uniform on `[a, b]`.
The proof reads the `Hᵐ` norm as the norm of `L²((1 + |ξ|²)ᵐ dξ)`, which is complete: the sequence
is Cauchy at each time, with a rate that is uniform in time, so the limit is continuous. -/
theorem hsCurve_limit (m : ℕ) (a b B K : ℝ) (G : ℕ → ℝ → Space → Coef)
    (hG : ∀ n, IsHsCurve m (G n) a b)
    (hB : ∀ n, ∀ t ∈ Icc a b, hsNormSq m (G n t) ≤ ENNReal.ofReal B)
    (hconj : ∀ n, ∀ t ∈ Icc a b, ∀ᵐ ξ ∂volume, G n t (-ξ) = conjVec (G n t ξ))
    (hstep : ∀ n, ∀ t ∈ Icc a b, hsNormSq m (G (n + 1) t - G n t) ≤ ENNReal.ofReal (K * (1 / 4) ^ n)) :
    ∃ L : ℝ → Space → Coef, IsHsCurve m L a b ∧
      (∀ t ∈ Icc a b, hsNormSq m (L t) ≤ ENNReal.ofReal B) ∧
      (∀ t ∈ Icc a b, ∀ᵐ ξ ∂volume, L t (-ξ) = conjVec (L t ξ)) ∧
      Tendsto (fun n => ⨆ t ∈ Icc a b, hsNormSq m (G n t - L t)) atTop (𝓝 0) := by
  -- For `t` in `Icc a b`, `G n t` is square integrable for `hsMeasure m`. Its class in
  -- `Lp Coef 2 (hsMeasure m)` is `Φ n t`, set to zero for other `t`.
  have hmem : ∀ n, ∀ t ∈ Icc a b, MemLp (G n t) 2 (hsMeasure m) := fun n t ht =>
    memLp_hsMeasure m ((hG n).1 t ht).1 ((hG n).1 t ht).2
  let Φ : ℕ → ℝ → Lp Coef 2 (hsMeasure m) := fun n t =>
    if h : t ∈ Icc a b then (hmem n t h).toLp (G n t) else 0
  have hΦ : ∀ n, ∀ t ∈ Icc a b, (Φ n t : Space → Coef) =ᵐ[hsMeasure m] G n t := by
    intro n t ht
    simp only [Φ, dite_eq_left ht]
    exact MemLp.coeFn_toLp _
  have hdistΦ : ∀ n k t s, t ∈ Icc a b → s ∈ Icc a b →
      dist (Φ n t) (Φ k s) = (eLpNorm (G n t - G k s) 2 (hsMeasure m)).toReal := by
    intro n k t s ht hs
    rw [dist_eq_norm, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (Φ n t) (Φ k s), hΦ n t ht, hΦ k s hs] with ξ h1 h2 h3
    simp only [h1, Pi.sub_apply, h2, h3]
  -- The hypothesis `hstep` gives `dist (Φ n t) (Φ (n + 1) t) ≤ 2 * Real.sqrt K / 2 / 2 ^ n`, the
  -- square root of `K * (1 / 4) ^ n`.
  have hstep' : ∀ n t, dist (Φ n t) (Φ (n + 1) t) ≤ 2 * Real.sqrt K / 2 / 2 ^ n := by
    intro n t
    by_cases ht : t ∈ Icc a b
    · rw [hdistΦ n (n + 1) t t ht ht, eLpNorm_sub_comm]
      have h1 := eLpNorm_le_sqrt m
        ((hmem (n + 1) t ht).aestronglyMeasurable.sub (hmem n t ht).aestronglyMeasurable)
        (hstep n t ht)
      have h2 : Real.sqrt (K * (1 / 4) ^ n) = 2 * Real.sqrt K / 2 / 2 ^ n := by
        rw [Real.sqrt_mul' _ (by positivity)]
        have h4 : ((1 : ℝ) / 4) ^ n = ((1 / 2) ^ n) ^ 2 := by
          rw [sq, ← mul_pow]
          norm_num
        rw [h4, Real.sqrt_sq (by positivity), div_pow, one_pow]
        ring
      rw [h2] at h1
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    · simp only [Φ, dite_eq_right ht, dist_self]
      positivity
  -- So `Φ n t` is a Cauchy sequence in `n` for each `t`. Its limit is `Λ t`, and
  -- `dist (Φ n t) (Λ t) ≤ 2 * Real.sqrt K / 2 ^ n` (`hrate`).
  have hcseq : ∀ t, CauchySeq (fun n => Φ n t) := fun t =>
    cauchySeq_of_le_geometric_two (fun n => hstep' n t)
  let Λ : ℝ → Lp Coef 2 (hsMeasure m) := fun t => limUnder atTop (fun n => Φ n t)
  have hΛ : ∀ t, Tendsto (fun n => Φ n t) atTop (𝓝 (Λ t)) := fun t =>
    (hcseq t).tendsto_limUnder
  have hrate : ∀ n t, dist (Φ n t) (Λ t) ≤ 2 * Real.sqrt K / 2 ^ n := fun n t =>
    dist_le_of_le_geometric_two_of_tendsto (fun k => hstep' k t) (hΛ t) n
  have h0 : Tendsto (fun n : ℕ => 2 * Real.sqrt K / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hGL : ∀ n, ∀ t ∈ Icc a b, eLpNorm (G n t - (Λ t : Space → Coef)) 2 (hsMeasure m) ≤
      ENNReal.ofReal (2 * Real.sqrt K / 2 ^ n) := by
    intro n t ht
    have h1 : eLpNorm (G n t - (Λ t : Space → Coef)) 2 (hsMeasure m) =
        ENNReal.ofReal (dist (Φ n t) (Λ t)) := by
      rw [dist_eq_norm, ← eLpNorm_Lp_hsMeasure]
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (Φ n t) (Λ t), hΦ n t ht] with ξ h1 h2
      simp only [h1, Pi.sub_apply, h2]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (hrate n t)
  have hHsL : ∀ t s, hsNormSq m ((Λ t : Space → Coef) - Λ s) =
      ENNReal.ofReal (dist (Λ t) (Λ s)) ^ 2 := by
    intro t s
    rw [hsNormSq_eq_eLpNorm m _ ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)),
      dist_eq_norm, ← eLpNorm_Lp_hsMeasure]
    congr 1
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
  -- Each `Φ n` is continuous on `Icc a b` by the hypothesis `hG`, and the convergence is uniform
  -- there (`hunif`), so `Λ` is continuous on `Icc a b`.
  have hcontΦ : ∀ n, ContinuousOn (Φ n) (Icc a b) := by
    intro n t₀ ht₀
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun t => (hsNormSq m (G n t - G n t₀) ^ (1 / 2 : ℝ)).toReal)
        (𝓝[Icc a b] t₀) (𝓝 0) := by
      have h3 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp ((hG n).2 t₀ ht₀)
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
      rw [ENNReal.toReal_zero] at h2
      exact h2
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hdistΦ n n t t₀ ht ht₀, eLpNorm_hsMeasure m _
      ((hmem n t ht).aestronglyMeasurable.sub (hmem n t₀ ht₀).aestronglyMeasurable)]
  have hunif : TendstoUniformlyOn Φ Λ atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h0 (Iio_mem_nhds hε)] with n hn t _
    rw [dist_comm]
    exact (hrate n t).trans_lt hn
  have hcontΛ : ContinuousOn Λ (Icc a b) :=
    hunif.continuousOn (Frequently.of_forall hcontΦ)
  -- The limit curve is `Λ t` as a function. First part, `IsHsCurve`: it is measurable, of finite
  -- norm, and continuous at `t₀` by `hcontΛ` and `hHsL`.
  refine ⟨fun t => (Λ t : Space → Coef), ⟨fun t _ => ⟨?_, ?_⟩, fun t₀ ht₀ => ?_⟩, ?_, ?_, ?_⟩
  · exact (Lp.stronglyMeasurable _).aestronglyMeasurable
  · rw [hsNormSq_eq_eLpNorm m _ (Lp.aestronglyMeasurable _), eLpNorm_Lp_hsMeasure]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  · have h1 := hcontΛ t₀ ht₀
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero] at h1
    have h2 : Tendsto (fun t => ENNReal.ofReal (dist (Λ t) (Λ t₀))) (𝓝[Icc a b] t₀) (𝓝 0) := by
      have h3 := ENNReal.tendsto_ofReal h1
      rwa [ENNReal.ofReal_zero] at h3
    have h3 := ((ENNReal.continuous_pow 2).tendsto' 0 0 (by simp)).comp h2
    refine h3.congr' (Eventually.of_forall fun t => ?_)
    exact (hHsL t t₀).symm
  -- Second part, the bound: `‖Φ n t‖ ≤ Real.sqrt B` for every `n`, hence `‖Λ t‖ ≤ Real.sqrt B`.
  · intro t ht
    have hn : ∀ n, ‖Φ n t‖ ≤ Real.sqrt B := by
      intro n
      have h1 : ‖Φ n t‖ = (eLpNorm (G n t) 2 (hsMeasure m)).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae (hΦ n t ht)]
      rw [h1]
      exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _)
        (eLpNorm_le_sqrt m (hmem n t ht).aestronglyMeasurable (hB n t ht))
    have hlim : ‖Λ t‖ ≤ Real.sqrt B :=
      le_of_tendsto' ((continuous_norm.tendsto _).comp (hΛ t)) hn
    show hsNormSq m (Λ t : Space → Coef) ≤ ENNReal.ofReal B
    rw [hsNormSq_eq_eLpNorm m _ (Lp.aestronglyMeasurable _), eLpNorm_Lp_hsMeasure,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    rcases le_or_gt 0 B with hB0 | hB0
    · apply ENNReal.ofReal_le_ofReal
      calc ‖Λ t‖ ^ 2 ≤ Real.sqrt B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlim 2
        _ = B := Real.sq_sqrt hB0
    · rw [Real.sqrt_eq_zero_of_nonpos hB0.le] at hlim
      have h1 : ‖Λ t‖ = 0 := le_antisymm hlim (norm_nonneg _)
      simp [h1]
  -- Third part, the symmetry: `Λ t (-ξ) - conjVec (Λ t ξ)` has norm at most twice that of
  -- `G n t - Λ t` for every `n` (hypothesis `hconj`), so it is zero.
  · intro t ht
    show ∀ᵐ ξ ∂volume, (Λ t : Space → Coef) (-ξ) = conjVec ((Λ t : Space → Coef) ξ)
    have hbound : ∀ n, eLpNorm
        (fun ξ => (Λ t : Space → Coef) (-ξ) - conjVec ((Λ t : Space → Coef) ξ)) 2
        (hsMeasure m) ≤ 2 * ENNReal.ofReal (2 * Real.sqrt K / 2 ^ n) := by
      intro n
      set D : Space → Coef := G n t - (Λ t : Space → Coef) with hD
      have hDv : AEStronglyMeasurable D volume :=
        ((hG n).1 t ht).1.sub (Lp.stronglyMeasurable _).aestronglyMeasurable
      have hDneg : AEStronglyMeasurable (fun ξ => D (-ξ)) (hsMeasure m) :=
        AEStronglyMeasurable.mono_ac (hsMeasure_ac m)
          (hDv.comp_measurePreserving (Measure.measurePreserving_neg volume))
      have hDconj : AEStronglyMeasurable (fun ξ => conjVec (D ξ)) (hsMeasure m) :=
        conjVec.continuous.comp_aestronglyMeasurable
          (AEStronglyMeasurable.mono_ac (hsMeasure_ac m) hDv)
      have hae : (fun ξ => (Λ t : Space → Coef) (-ξ) - conjVec ((Λ t : Space → Coef) ξ))
          =ᵐ[hsMeasure m] -((fun ξ => D (-ξ)) - (fun ξ => conjVec (D ξ))) := by
        filter_upwards [(hsMeasure_ac m).ae_le (hconj n t ht)] with ξ hξ
        simp only [hD, Pi.neg_apply, Pi.sub_apply, map_sub, hξ]
        abel
      rw [eLpNorm_congr_ae hae, eLpNorm_neg]
      calc eLpNorm ((fun ξ => D (-ξ)) - (fun ξ => conjVec (D ξ))) 2 (hsMeasure m)
          ≤ eLpNorm (fun ξ => D (-ξ)) 2 (hsMeasure m) +
              eLpNorm (fun ξ => conjVec (D ξ)) 2 (hsMeasure m) :=
            eLpNorm_sub_le (by norm_num)
        _ = 2 * eLpNorm D 2 (hsMeasure m) := by
            rw [eLpNorm_hsMeasure m _ hDneg, eLpNorm_hsMeasure m _ hDconj,
              eLpNorm_hsMeasure m _ (AEStronglyMeasurable.mono_ac (hsMeasure_ac m) hDv),
              hsNormSq_comp_neg, hsNormSq_comp_conj, two_mul]
        _ ≤ 2 * ENNReal.ofReal (2 * Real.sqrt K / 2 ^ n) := by
            gcongr
            exact hGL n t ht
    have hlim : Tendsto (fun n : ℕ => 2 * ENNReal.ofReal (2 * Real.sqrt K / 2 ^ n)) atTop (𝓝 0) := by
      have h2 := ENNReal.tendsto_ofReal h0
      rw [ENNReal.ofReal_zero] at h2
      have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
      rwa [mul_zero] at h3
    have hzero := le_antisymm (ge_of_tendsto' hlim hbound) (zero_le)
    have hae0 := (volume_ac_hsMeasure m).ae_le ((eLpNorm_eq_zero_iff (by norm_num)).mp hzero)
    filter_upwards [hae0] with ξ hξ
    exact sub_eq_zero.mp hξ
  -- Fourth part: on `Icc a b`, `hsNormSq m (G n t - Λ t)` is at most
  -- `ENNReal.ofReal (2 * Real.sqrt K / 2 ^ n) ^ 2` by `hGL`, and this tends to zero.
  · have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * Real.sqrt K / 2 ^ n) ^ 2) atTop (𝓝 0) := by
      have h2 := ENNReal.tendsto_ofReal h0
      rw [ENNReal.ofReal_zero] at h2
      exact ((ENNReal.continuous_pow 2).tendsto' 0 0 (by simp)).comp h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => zero_le)
      (fun n => ?_)
    refine iSup₂_le fun t ht => ?_
    rw [hsNormSq_eq_eLpNorm m _
      ((hmem n t ht).aestronglyMeasurable.sub (Lp.aestronglyMeasurable _))]
    exact pow_le_pow_left₀ (zero_le) (hGL n t ht) 2

end Breakdown.SmoothFlow
