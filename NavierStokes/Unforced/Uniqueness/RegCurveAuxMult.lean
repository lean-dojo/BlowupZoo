/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegCurveAuxMeasure
public import PDE.Analysis.Complex.Definitions

/-!
# Multiplication by a symbol as a bounded linear map between weighted `L¹` spaces

The maps `f ↦ -4π² |ξ|² f` and `f ↦ -P(ξ) f` on symbols are continuous linear maps between weighted
`L¹` spaces. `Breakdown.SmoothFlow.exists_clm_mulNormSq` gives the first, from the weight `k + 2` to
the weight `k`, and `Breakdown.SmoothFlow.exists_clm_divFree` the second, on the space of weight
`k`, where `P(ξ)` removes the component along `ξ`. Both come from the general construction
`Breakdown.SmoothFlow.Internal.exists_clm_mult`, and `NavierStokes.Unforced.Uniqueness.RegCurve`
uses them for the time derivative of a solution.

## Motivation

The time derivative of a solution on the Fourier side contains the terms `-4π² |ξ|² f` and the
projection orthogonal to `ξ`. To differentiate in time one needs them as continuous linear maps.
This module constructs these maps. It serves the smoothness in time of the regularity step of the
chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

Let `Φ(ξ, z)` be measurable, real linear in `z`, with
`(1 + |ξ|)ᵏ |Φ(ξ, z)| ≤ C (1 + |ξ|)^{k'} |z|`. Then `f ↦ Φ(ξ, f(ξ))` maps
`L¹((1 + |ξ|)^{k'} dξ)` to `L¹((1 + |ξ|)ᵏ dξ)` with norm at most `C`. The weighted measures have
the same null sets, so the map is defined on classes. Two cases are used: `Φ(ξ, z) = -4π² |ξ|² z`
with `k' = k + 2`, and `Φ(ξ, z) = -P(ξ) z` with `k' = k`, where `P(ξ)` removes the component of
`z` along `ξ` and has norm bounded by a constant.

## Main results

* **general lemma** `Breakdown.SmoothFlow.Internal.memLp_mult`: under the bound above, without
  linearity, `Φ(ξ, f(ξ))` is integrable for the weight `k` when `f` is for the weight `k'`, and
  its norm is at most `C` times the norm of `f`.
* **construction** `Breakdown.SmoothFlow.Internal.exists_clm_mult`: if moreover `Φ` is additive
  and real homogeneous in `z`, there is a continuous linear map between the two `L¹` spaces
  whose value on the class of `f` is the class of `Φ(ξ, f(ξ))`.
* **construction** `Breakdown.SmoothFlow.exists_clm_mulNormSq`: the map for
  `f ↦ -4π² |ξ|² f`, from the weight `k + 2` to the weight `k`.
* **construction** `Breakdown.SmoothFlow.exists_clm_divFree`: the map for `f ↦ -P(ξ) f`, on the
  space of weight `k`.
* **general lemma** `Breakdown.SmoothFlow.Internal.norm_divFreeC_le`: `|P(ξ) z| ≤ (1 + 3c) |z|`,
  where `c` is the norm of the embedding of `ℝ³` into `ℂ³`.
* And 5 further lemmas on the weight and on the norms of `ξ · z` and of the frequency vector.

## Relations

Uses the measure `Breakdown.SmoothFlow.weightedVolume` of
`NavierStokes.Unforced.Uniqueness.RegCurveAuxMeasure`. The two maps are used by
`NavierStokes.Unforced.Uniqueness.RegCurve`, `NavierStokes.Unforced.CertTorus.SymbolCurve` and
`NavierStokes.Unforced.CertTorus.WienerSolution`;
`NavierStokes.Unforced.Frac.RegPowerWeightCurve` uses the general construction.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

namespace Internal

theorem weight_ne_zero (k : ℕ) (ξ : Space) : ENNReal.ofReal ((1 + ‖ξ‖) ^ k) ≠ 0 := by
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

theorem ac_weighted (k k' : ℕ) : weightedVolume k ≪ weightedVolume k' :=
  (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous' (measurable_weight k').aemeasurable
      (Eventually.of_forall (weight_ne_zero k')))

/-- Let `Φ(ξ, z)` be jointly measurable with `(1 + |ξ|)ᵏ |Φ(ξ, z)| ≤ C (1 + |ξ|)^(k') |z|` and
`C ≥ 0`. If `f` is integrable for `weightedVolume k'`, the measure `(1 + |ξ|)^(k') dξ`, then
`ξ ↦ Φ(ξ, f(ξ))` is integrable for `weightedVolume k`, with norm at most `C` times the norm of `f`.
No linearity of `Φ` in `z` is used. -/
theorem memLp_mult (k k' : ℕ) (Φ : Space → Coef → Coef)
    (hΦm : Measurable (Function.uncurry Φ)) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ ξ z, (1 + ‖ξ‖) ^ k * ‖Φ ξ z‖ ≤ C * ((1 + ‖ξ‖) ^ k' * ‖z‖))
    {f : Space → Coef} (hf : MemLp f 1 (weightedVolume k')) :
    MemLp (fun ξ => Φ ξ (f ξ)) 1 (weightedVolume k) ∧
      eLpNorm (fun ξ => Φ ξ (f ξ)) 1 (weightedVolume k) ≤
        ENNReal.ofReal C * eLpNorm f 1 (weightedVolume k') := by
  have hfm : AEStronglyMeasurable f (weightedVolume k) := hf.aestronglyMeasurable.mono_ac (ac_weighted k k')
  have hgm : AEStronglyMeasurable (fun ξ => Φ ξ (f ξ)) (weightedVolume k) := by
    refine (hΦm.comp (measurable_id.prodMk hfm.measurable_mk)).aestronglyMeasurable.congr ?_
    filter_upwards [hfm.ae_eq_mk] with ξ hξ
    simp [Function.uncurry, hξ]
  have hle : eLpNorm (fun ξ => Φ ξ (f ξ)) 1 (weightedVolume k) ≤
      ENNReal.ofReal C * eLpNorm f 1 (weightedVolume k') := by
    rw [eLpNorm_one_eq_lintegral_eNorm hgm, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      Breakdown.SmoothFlow.lintegral_weightedVolume, Breakdown.SmoothFlow.lintegral_weightedVolume, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    calc ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ‖Φ ξ (f ξ)‖ₑ
        = ENNReal.ofReal ((1 + ‖ξ‖) ^ k * ‖Φ ξ (f ξ)‖) := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
      _ ≤ ENNReal.ofReal (C * ((1 + ‖ξ‖) ^ k' * ‖f ξ‖)) := ENNReal.ofReal_le_ofReal (hb ξ (f ξ))
      _ = ENNReal.ofReal C * (ENNReal.ofReal ((1 + ‖ξ‖) ^ k') * ‖f ξ‖ₑ) := by
          rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (by positivity), ofReal_norm]
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (lt_of_le_of_lt hle
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)), hle⟩

/-- Let `Φ(ξ, z)` be jointly measurable, additive and real homogeneous in `z`, with
`(1 + |ξ|)ᵏ |Φ(ξ, z)| ≤ C (1 + |ξ|)^(k') |z|` and `C ≥ 0`. Then there is a continuous linear map
from `L¹` of `weightedVolume k'` to `L¹` of `weightedVolume k` whose value on the class of `f` is
the class of `ξ ↦ Φ(ξ, f(ξ))`. -/
theorem exists_clm_mult (k k' : ℕ) (Φ : Space → Coef → Coef)
    (hΦm : Measurable (Function.uncurry Φ))
    (hadd : ∀ ξ z w, Φ ξ (z + w) = Φ ξ z + Φ ξ w)
    (hsmul : ∀ ξ (c : ℝ) z, Φ ξ (c • z) = c • Φ ξ z) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ ξ z, (1 + ‖ξ‖) ^ k * ‖Φ ξ z‖ ≤ C * ((1 + ‖ξ‖) ^ k' * ‖z‖)) :
    ∃ L : Lp Coef 1 (weightedVolume k') →L[ℝ] Lp Coef 1 (weightedVolume k),
      ∀ (f : Space → Coef) (hf : MemLp f 1 (weightedVolume k')),
        ∃ hg : MemLp (fun ξ => Φ ξ (f ξ)) 1 (weightedVolume k),
          L (hf.toLp f) = hg.toLp _ := by
  have H := fun (u : Lp Coef 1 (weightedVolume k')) =>
    memLp_mult k k' Φ hΦm C hC hb (Lp.memLp u)
  let T : Lp Coef 1 (weightedVolume k') →ₗ[ℝ] Lp Coef 1 (weightedVolume k) :=
    { toFun := fun u => (H u).1.toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [(ac_weighted k k').ae_le (Lp.coeFn_add u v)] with ξ hξ
        simp only [Pi.add_apply]
        rw [hξ, Pi.add_apply, hadd]
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [(ac_weighted k k').ae_le (Lp.coeFn_smul c u)] with ξ hξ
        simp [hξ, hsmul] }
  refine ⟨T.mkContinuous C fun u => ?_, fun f hf => ⟨(memLp_mult k k' Φ hΦm C hC hb hf).1, ?_⟩⟩
  · change ‖(H u).1.toLp _‖ ≤ C * ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def]
    calc (eLpNorm (fun ξ => Φ ξ (u ξ)) 1 (weightedVolume k)).toReal
        ≤ (ENNReal.ofReal C * eLpNorm u 1 (weightedVolume k')).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u))
            (H u).2
      _ = C * (eLpNorm u 1 (weightedVolume k')).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  · change (H _).1.toLp _ = _
    apply MemLp.toLp_congr
    filter_upwards [(ac_weighted k k').ae_le (MemLp.coeFn_toLp hf)] with ξ hξ
    simp [hξ]

theorem norm_dot_le (ξ : Space) (z : Coef) :
    ‖∑ i, ((ξ i : ℝ) : ℂ) * z i‖ ≤ 3 * ‖ξ‖ * ‖z‖ := by
  calc ‖∑ i, ((ξ i : ℝ) : ℂ) * z i‖ ≤ ∑ i, ‖((ξ i : ℝ) : ℂ) * z i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖ξ‖ * ‖z‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (PiLp.norm_apply_le ξ i) (PiLp.norm_apply_le z i) (norm_nonneg _)
          (norm_nonneg _)
    _ = 3 * ‖ξ‖ * ‖z‖ := by simp; ring

theorem norm_freqVec_le (ξ : Space) : ‖freqVec ξ‖ ≤ ‖complexifyVec‖ * ‖ξ‖ :=
  complexifyVec.le_opNorm ξ

/-- `‖divFreeC ξ z‖ ≤ (1 + 3c) ‖z‖`, where `c = ‖complexifyVec‖` is the norm of the embedding of
`ℝ³` into `ℂ³`. -/
theorem norm_divFreeC_le (ξ : Space) (z : Coef) :
    ‖divFreeC ξ z‖ ≤ (1 + 3 * ‖complexifyVec‖) * ‖z‖ := by
  have hS := norm_dot_le ξ z
  have hv := norm_freqVec_le ξ
  have ha : 0 ≤ ‖complexifyVec‖ := norm_nonneg _
  have hinv : (‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ 1 := by
    rcases eq_or_ne ‖ξ‖ 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ (by positivity)]
  calc ‖divFreeC ξ z‖
      ≤ ‖z‖ + ‖(((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * ∑ i, ((ξ i : ℝ) : ℂ) * z i‖ * ‖freqVec ξ‖ := by
        unfold divFreeC
        exact (norm_sub_le _ _).trans (by rw [norm_smul])
    _ ≤ ‖z‖ + ((‖ξ‖ ^ 2)⁻¹ * (3 * ‖ξ‖ * ‖z‖)) * (‖complexifyVec‖ * ‖ξ‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        gcongr
    _ = ‖z‖ + 3 * ‖complexifyVec‖ * ((‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2) * ‖z‖ := by ring
    _ ≤ ‖z‖ + 3 * ‖complexifyVec‖ * 1 * ‖z‖ := by gcongr
    _ = (1 + 3 * ‖complexifyVec‖) * ‖z‖ := by ring

end Internal

open Internal

/-- Multiplication by `-4π² |ξ|²` is a continuous linear map from `L¹` of `weightedVolume (k + 2)`
to `L¹` of `weightedVolume k`. Its value on the class of `f` is the class of `ξ ↦ -4π² |ξ|² f(ξ)`,
for every `f` integrable for the first measure. -/
theorem exists_clm_mulNormSq (k : ℕ) :
    ∃ L : Lp Coef 1 (weightedVolume (k + 2)) →L[ℝ] Lp Coef 1 (weightedVolume k),
      ∀ (f : Space → Coef) (hf : MemLp f 1 (weightedVolume (k + 2))),
        ∃ hg : MemLp (fun ξ => -(((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) • f ξ) 1 (weightedVolume k),
          L (hf.toLp f) = hg.toLp _ := by
  refine exists_clm_mult k (k + 2) (fun ξ z => -(((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) • z) ?_
    (fun ξ z w => smul_add _ z w) (fun ξ c z => smul_comm _ c z) (4 * π ^ 2) (by positivity) ?_
  · change Measurable fun p : Space × Coef => -(((4 * π ^ 2 * ‖p.1‖ ^ 2 : ℝ)) : ℂ) • p.2
    exact (by fun_prop : Continuous fun p : Space × Coef =>
      -(((4 * π ^ 2 * ‖p.1‖ ^ 2 : ℝ)) : ℂ) • p.2).measurable
  · intro ξ z
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_add]
    have h0 : ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by
      gcongr
      linarith [norm_nonneg ξ]
    calc (1 + ‖ξ‖) ^ k * (4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖z‖)
        = 4 * π ^ 2 * ((1 + ‖ξ‖) ^ k * ‖ξ‖ ^ 2 * ‖z‖) := by ring
      _ ≤ 4 * π ^ 2 * ((1 + ‖ξ‖) ^ k * (1 + ‖ξ‖) ^ 2 * ‖z‖) := by gcongr

/-- Minus the projection `divFreeC ξ` is a continuous linear map of `L¹` of `weightedVolume k` to
itself. Its value on the class of `f` is the class of `ξ ↦ -divFreeC ξ (f ξ)`, for every `f`
integrable for this measure. -/
theorem exists_clm_divFree (k : ℕ) :
    ∃ L : Lp Coef 1 (weightedVolume k) →L[ℝ] Lp Coef 1 (weightedVolume k),
      ∀ (f : Space → Coef) (hf : MemLp f 1 (weightedVolume k)),
        ∃ hg : MemLp (fun ξ => -divFreeC ξ (f ξ)) 1 (weightedVolume k),
          L (hf.toLp f) = hg.toLp _ := by
  refine exists_clm_mult k k (fun ξ z => -divFreeC ξ z) ?_ ?_ ?_ (1 + 3 * ‖complexifyVec‖)
    (by positivity) ?_
  · change Measurable fun p : Space × Coef => -divFreeC p.1 p.2
    have hq : Measurable freqVec := complexifyVec.continuous.measurable
    unfold divFreeC
    fun_prop
  · intro ξ z w
    ext i
    simp [divFreeC, Fin.sum_univ_three]
    ring
  · intro ξ c z
    ext i
    simp [divFreeC, Fin.sum_univ_three, Complex.real_smul]
    ring
  · intro ξ z
    rw [norm_neg]
    calc (1 + ‖ξ‖) ^ k * ‖divFreeC ξ z‖ ≤ (1 + ‖ξ‖) ^ k * ((1 + 3 * ‖complexifyVec‖) * ‖z‖) := by
          gcongr
          exact norm_divFreeC_le ξ z
      _ = (1 + 3 * ‖complexifyVec‖) * ((1 + ‖ξ‖) ^ k * ‖z‖) := by ring

end Breakdown.SmoothFlow
