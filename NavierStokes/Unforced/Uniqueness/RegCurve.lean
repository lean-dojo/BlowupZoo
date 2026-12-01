/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Uniqueness.RegToolkit
public import NavierStokes.Unforced.Uniqueness.RegCurveAuxMult
public import NavierStokes.Unforced.Uniqueness.RegCurveAuxBilin
public import NavierStokes.Unforced.Uniqueness.RegCurveAuxPointwise
public import NavierStokes.Unforced.Uniqueness.RegCurveAuxPartition
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Lp.Curves

/-!
# A solution on the Fourier side is smooth in time with values in weighted `L¹` spaces

A solution on the Fourier side is smooth in time as a curve in the weighted spaces
`L¹((1 + |ξ|)ᵏ dξ)`. `Breakdown.SmoothFlow.contDiffOn_toWeightL1` says: if `T > 0` and `F` is
continuous in every `Hᵐ` on `[0, T]`, satisfies the Duhamel formula and is solenoidal at each time,
then `t ↦ F(t)` is `n` times continuously differentiable on `[0, T]` in that space, for every `k`
and `n`. Its derivative is `-4π² |ξ|² F(t) + N(F(t))` by
`Breakdown.SmoothFlow.hasDerivWithinAt_toWeightL1`, and
`NavierStokes.Unforced.Uniqueness.RegPhysAux` uses both theorems.

## Motivation

Is a solution on the Fourier side smooth in time? Smoothness in time of the symbol, in a space
that controls all derivatives in `x`, makes the physical field smooth in `(t, x)`. This module
proves it. It serves the regularity step of the chain from a profile to the breakdown on `ℝ³`
(question `unforced`).

## The idea

Let `F` be a curve of symbols that is continuous in every `Hᵐ`, satisfies the Duhamel formula
and is solenoidal. Then `F(t)` lies in `L¹((1 + |ξ|)ᵏ dξ)` for every `k`, and the curve is
continuous there, because `H^{k+2}` embeds into this space. At each frequency the time
derivative of `F` is `-4π² |ξ|² F + N(F)`, where `N` is the nonlinear term. As a map between
weighted `L¹` spaces this expression is a continuous linear map of `F` in the space of weight
`k + 2` plus a continuous bilinear map of `F` in the space of weight `k + 1`, so it is a smooth
function of the curve. Induction on the order of differentiation gives all time derivatives.

## Main results

* **definition** `Breakdown.SmoothFlow.weightL1Measure`: the measure `(1 + |ξ|)ᵏ dξ` on `ℝ³`.
* **definition** `Breakdown.SmoothFlow.toWeightL1`: the class of a symbol in `L¹` of that
  measure, and zero if the symbol is not integrable for it.
* **definition** `Breakdown.SmoothFlow.timeDerivSymbol`: the symbol `-4π² |ξ|² f(ξ) + N(f)(ξ)`,
  the right side of the equations on the Fourier side.
* **all** `Breakdown.SmoothFlow.hasDerivWithinAt_toWeightL1`: for `T > 0`, a curve `F` that is
  continuous in every `Hᵐ` on `[0, T]`, satisfies the Duhamel formula and is solenoidal at each
  time, and every `k`, the curve `t ↦ F(t)` in `L¹((1 + |ξ|)ᵏ dξ)` has at each `t` of `[0, T]`
  the derivative `-4π² |ξ|² F(t) + N(F(t))` within `[0, T]`.
* **all** `Breakdown.SmoothFlow.contDiffOn_toWeightL1`: under the same hypotheses this curve is
  `n` times continuously differentiable on `[0, T]`, for every `k` and `n`.
* **general lemma** `Breakdown.SmoothFlow.volume_ac_weightL1`,
  `Breakdown.SmoothFlow.lintegral_weightL1Measure`, in the last section of the file: basic facts
  that several modules use. Each has its own docstring.

## Relations

Uses `Breakdown.SmoothFlow.exists_bilin_advection`, `Breakdown.SmoothFlow.exists_clm_mulNormSq`,
`Breakdown.SmoothFlow.exists_clm_divFree`,
`PDE.Analysis.hasDerivWithinAt_toLp_of_pointwise_coef` and
`Breakdown.SmoothFlow.hasDerivWithinAt_apply_of_varConst` of the four modules `RegCurveAux*`.
The two theorems are used by `NavierStokes.Unforced.Uniqueness.RegPhysAux` and
`NavierStokes.Unforced.Uniqueness.RegPhysAuxPressure`. The three definitions are used by about
thirty modules, most of them in the folders `CertTorus` and `Frac`.

## What stays open

Nothing beyond the hypotheses on the curve, which the continuation argument supplies.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

/-- The measure `(1 + |ξ|)ᵏ dξ` on `ℝ³`. -/
def weightL1Measure (k : ℕ) : Measure Space :=
  volume.withDensity (fun ξ => ENNReal.ofReal ((1 + ‖ξ‖) ^ k))

open scoped Classical in
/-- The class of a symbol `f` in `L¹` of the measure `(1 + |ξ|)ᵏ dξ` (`weightL1Measure k`), and zero
if `f` is not integrable for this measure. -/
def toWeightL1 (k : ℕ) (f : Space → Coef) : Lp Coef 1 (weightL1Measure k) :=
  if h : MemLp f 1 (weightL1Measure k) then h.toLp f else 0

/-- The symbol `-4π² |ξ|² f(ξ) + N(f)(ξ)`, the right side of the equations on the Fourier side. Here
`N(f)` is the nonlinear term `nonlinSymbol f`. -/
def timeDerivSymbol (f : Space → Coef) (ξ : Space) : Coef :=
  -(((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) • f ξ + nonlinSymbol f ξ

theorem toWeightL1_eq_toLp {k : ℕ} {f : Space → Coef} (hf : MemLp f 1 (weightL1Measure k)) :
    toWeightL1 k f = hf.toLp f := by
  unfold toWeightL1
  rw [dite_eq_left hf]

theorem memLp_weightL1_of_curve {T : ℝ} {F : ℝ → Space → Coef}
    (hF : ∀ m, IsHsCurve m F 0 T) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLp (F t) 1 (weightL1Measure k) :=
  memLp_weightedVolume_of_hsNormSq ((hF (k + 2)).1 t ht).1 ((hF (k + 2)).1 t ht).2

theorem continuousOn_toWeightL1_curve {T : ℝ} {F : ℝ → Space → Coef}
    (hF : ∀ m, IsHsCurve m F 0 T) (k : ℕ) :
    ContinuousOn (fun τ => toWeightL1 k (F τ)) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := weightedFreqL1_le k
  intro t ht
  have key : ∀ s ∈ Icc 0 T, edist (toWeightL1 k (F s)) (toWeightL1 k (F t)) ≤
      ENNReal.ofReal C * hsNormSq (k + 2) (F s - F t) ^ (1 / 2 : ℝ) := by
    intro s hs
    rw [toWeightL1_eq_toLp (memLp_weightL1_of_curve hF k hs),
      toWeightL1_eq_toLp (memLp_weightL1_of_curve hF k ht), Lp.edist_toLp_toLp,
      eLpNorm_one_eq_lintegral_eNorm ((memLp_weightL1_of_curve hF k hs).aestronglyMeasurable.sub
        (memLp_weightL1_of_curve hF k ht).aestronglyMeasurable)]
    have := lintegral_weightedVolume k (fun ξ => ‖(F s - F t) ξ‖ₑ)
    rw [show weightL1Measure k = weightedVolume k from rfl, this]
    exact hC _
  have hlim : Tendsto (fun s => ENNReal.ofReal C * hsNormSq (k + 2) (F s - F t) ^ (1 / 2 : ℝ))
      (𝓝[Icc 0 T] t) (𝓝 0) := by
    have h0 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp
      ((hF (k + 2)).2 t ht)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h0
    have := ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal C)
    rw [mul_zero] at this
    exact this
  rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using key s hs

private theorem bilin_weightL1 (k : ℕ) :
    ∃ B : Lp Coef 1 (weightL1Measure (k + 1)) →L[ℝ] Lp Coef 1 (weightL1Measure (k + 1)) →L[ℝ]
        Lp Coef 1 (weightL1Measure k),
      ∀ (f g : Space → Coef) (hf : MemLp f 1 (weightL1Measure (k + 1)))
        (hg : MemLp g 1 (weightL1Measure (k + 1))),
        ∃ h : MemLp (advectionBilin f g) 1 (weightL1Measure k),
          B (hf.toLp f) (hg.toLp g) = h.toLp _ :=
  exists_bilin_advection k

private theorem timeDeriv_repr (k : ℕ) :
    ∃ Φ : Lp Coef 1 (weightL1Measure (k + 2)) × Lp Coef 1 (weightL1Measure (k + 1)) →
        Lp Coef 1 (weightL1Measure k), (∀ n : WithTop ℕ∞, ContDiff ℝ n Φ) ∧
      ∀ (f : Space → Coef) (hf2 : MemLp f 1 (weightL1Measure (k + 2)))
        (hf1 : MemLp f 1 (weightL1Measure (k + 1))),
        ∃ h : MemLp (timeDerivSymbol f) 1 (weightL1Measure k),
          Φ (hf2.toLp f, hf1.toLp f) = h.toLp _ := by
  obtain ⟨L, hL⟩ : ∃ L : Lp Coef 1 (weightL1Measure (k + 2)) →L[ℝ] Lp Coef 1 (weightL1Measure k),
      ∀ (f : Space → Coef) (hf : MemLp f 1 (weightL1Measure (k + 2))),
        ∃ hg : MemLp (fun ξ => -(((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) • f ξ) 1 (weightL1Measure k),
          L (hf.toLp f) = hg.toLp _ := exists_clm_mulNormSq k
  obtain ⟨P, hP⟩ : ∃ L : Lp Coef 1 (weightL1Measure k) →L[ℝ] Lp Coef 1 (weightL1Measure k),
      ∀ (f : Space → Coef) (hf : MemLp f 1 (weightL1Measure k)),
        ∃ hg : MemLp (fun ξ => -divFreeC ξ (f ξ)) 1 (weightL1Measure k),
          L (hf.toLp f) = hg.toLp _ := exists_clm_divFree k
  obtain ⟨B, hB⟩ := bilin_weightL1 k
  refine ⟨fun p => L p.1 + P (B p.2 p.2), fun n => ?_, ?_⟩
  · exact (L.contDiff.comp contDiff_fst).add
      (P.contDiff.comp (B.isBoundedBilinearMap.contDiff.comp (contDiff_snd.prodMk contDiff_snd)))
  · intro f hf2 hf1
    obtain ⟨hg, hLg⟩ := hL f hf2
    obtain ⟨hb, hBb⟩ := hB f f hf1 hf1
    obtain ⟨hp, hPp⟩ := hP _ hb
    refine ⟨hg.add hp, ?_⟩
    simp only
    rw [hLg, hBb, hPp]
    exact (MemLp.toLp_add hg hp).symm

/-- As a curve in `L¹((1 + |ξ|)ᵏ dξ)`, `t ↦ F(t)` has at each `t` of `[0, T]` the derivative
`-4π² |ξ|² F(t) + N(F(t))` within `[0, T]`. This is for `T > 0`, every `k`, and a curve `F` of
symbols that is continuous in every `Hᵐ` on `[0, T]`, satisfies the Duhamel formula and is
solenoidal at each time. The curve is `τ ↦ toWeightL1 k (F τ)`, the derivative is
`toWeightL1 k (timeDerivSymbol (F t))`, and `N` is `nonlinSymbol`. -/
theorem hasDerivWithinAt_toWeightL1 {T : ℝ} (hT : 0 < T) {F : ℝ → Space → Coef}
    (hF : ∀ m, IsHsCurve m F 0 T) (hd : IsVarConstSymbol F 0 T)
    (_hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ => toWeightL1 k (F τ)) (toWeightL1 k (timeDerivSymbol (F t)))
      (Icc 0 T) t := by
  obtain ⟨Φ, hΦ, hΦeq⟩ := timeDeriv_repr k
  have hD : ∀ s ∈ Icc 0 T, ∃ h : MemLp (timeDerivSymbol (F s)) 1 (weightL1Measure k),
      Φ (toWeightL1 (k + 2) (F s), toWeightL1 (k + 1) (F s)) = h.toLp _ := by
    intro s hs
    rw [toWeightL1_eq_toLp (memLp_weightL1_of_curve hF (k + 2) hs),
      toWeightL1_eq_toLp (memLp_weightL1_of_curve hF (k + 1) hs)]
    exact hΦeq _ _ _
  choose hDm hDeq using hD
  have hcN : ∀ ξ, ContinuousOn (fun s => nonlinSymbol (F s) ξ) (Icc 0 T) := fun ξ =>
    ((continuous_projC_fixed ξ).comp_continuousOn (continuousOn_advectionSymbol_apply (hF 1) ξ)).neg
  have hder : ∀ ξ, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ => F τ ξ) (timeDerivSymbol (F s) ξ) (Icc 0 T) s :=
    fun ξ s hs => hasDerivWithinAt_apply_of_varConst hT hd (hcN ξ) hs
  have hvc : ∀ ξ, ContinuousOn (fun s => timeDerivSymbol (F s) ξ) (Icc 0 T) := by
    intro ξ
    have h1 : ContinuousOn (fun s => F s ξ) (Icc 0 T) := fun s hs => (hder ξ s hs).continuousWithinAt
    exact (h1.const_smul (-(((4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ))).add (hcN ξ)
  have hcont : ContinuousWithinAt
      (fun s => Φ (toWeightL1 (k + 2) (F s), toWeightL1 (k + 1) (F s))) (Icc 0 T) t :=
    ((hΦ 0).continuous.comp_continuousOn ((continuousOn_toWeightL1_curve hF (k + 2)).prodMk
      (continuousOn_toWeightL1_curve hF (k + 1)))) t ht
  have hlim : Tendsto (fun s => ∫⁻ ξ, ‖timeDerivSymbol (F s) ξ - timeDerivSymbol (F t) ξ‖ₑ
      ∂weightL1Measure k) (𝓝[Icc 0 T] t) (𝓝 0) := by
    rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0] at hcont
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hDeq s hs, hDeq t ht, Lp.edist_toLp_toLp, eLpNorm_one_eq_lintegral_eNorm
      ((hDm s hs).aestronglyMeasurable.sub (hDm t ht).aestronglyMeasurable)]
    rfl
  rw [toWeightL1_eq_toLp (hDm t ht)]
  exact hasDerivWithinAt_toLp_of_pointwise_coef (convex_Icc 0 T) ht
    (fun s hs => memLp_weightL1_of_curve hF k hs) hDm hder hvc hlim
    (fun s hs => toWeightL1_eq_toLp _)

/-- The curve `τ ↦ toWeightL1 k (F τ)` in `L¹((1 + |ξ|)ᵏ dξ)` is `n` times continuously
differentiable on `[0, T]`, for every `k` and `n`. This is for `T > 0` and a curve `F` of symbols
that is continuous in every `Hᵐ` on `[0, T]`, satisfies the Duhamel formula and is solenoidal at
each time. -/
theorem contDiffOn_toWeightL1 {T : ℝ} (hT : 0 < T) {F : ℝ → Space → Coef}
    (hF : ∀ m, IsHsCurve m F 0 T) (hd : IsVarConstSymbol F 0 T)
    (hs : ∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) (k n : ℕ) :
    ContDiffOn ℝ n (fun τ => toWeightL1 k (F τ)) (Icc 0 T) := by
  induction n generalizing k with
  | zero => exact contDiffOn_zero.mpr (continuousOn_toWeightL1_curve hF k)
  | succ n ih =>
    obtain ⟨Φ, hΦ, hΦeq⟩ := timeDeriv_repr k
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hT)]
    refine ⟨fun t ht => (hasDerivWithinAt_toWeightL1 hT hF hd hs k ht).differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have heq : ∀ t ∈ Icc 0 T, derivWithin (fun τ => toWeightL1 k (F τ)) (Icc 0 T) t =
        Φ (toWeightL1 (k + 2) (F t), toWeightL1 (k + 1) (F t)) := by
      intro t ht
      rw [(hasDerivWithinAt_toWeightL1 hT hF hd hs k ht).derivWithin (uniqueDiffOn_Icc hT t ht)]
      obtain ⟨h, hh⟩ := hΦeq (F t) (memLp_weightL1_of_curve hF (k + 2) ht)
        (memLp_weightL1_of_curve hF (k + 1) ht)
      rw [toWeightL1_eq_toLp (memLp_weightL1_of_curve hF (k + 2) ht),
        toWeightL1_eq_toLp (memLp_weightL1_of_curve hF (k + 1) ht), hh, toWeightL1_eq_toLp h]
    exact ContDiffOn.congr ((hΦ n).comp_contDiffOn ((ih (k + 2)).prodMk (ih (k + 1)))) heq

end Breakdown.SmoothFlow

/-! ### Lemmas shared by several modules -/

namespace Breakdown.SmoothFlow

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal FourierTransform Topology in
/-- For every `k` and every function `f : ℝ³ → ℂ³`,
`∫⁻ ξ, ‖f ξ‖ₑ ∂weightL1Measure k = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ‖f ξ‖ₑ`. No
measurability of `f` is assumed. -/
theorem lintegral_weightL1Measure (k : ℕ) (f : Space → Coef) :
    ∫⁻ ξ, ‖f ξ‖ₑ ∂weightL1Measure k = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ‖f ξ‖ₑ :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable volume (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal Topology in
/-- Lebesgue measure on `ℝ³` is absolutely continuous with respect to `weightL1Measure k`, the
measure with the density `(1 + ‖ξ‖) ^ k`. The density is measurable and nowhere zero. -/
theorem volume_ac_weightL1 (k : ℕ) : (volume : Measure Space) ≪ weightL1Measure k :=
  withDensity_absolutelyContinuous' (measurable_weight k).aemeasurable
    (Eventually.of_forall (Internal.weight_ne_zero k))

end Breakdown.SmoothFlow
