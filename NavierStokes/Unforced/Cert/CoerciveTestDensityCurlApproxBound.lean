/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApproxBase
public import PDE.Analysis.MeasureTheory.Lintegral
public import PDE.Analysis.Scalar.Sums

/-!
# Mollification does not increase the `L²` norm and bounds the curl by the `L²` norm

Mollifying two square integrable fields `X`, `Y` in space does not move them apart: the period
integral of `‖moll k X - moll k Y‖²` is at most that of `‖X - Y‖²`.
`Breakdown.Coercive.Internal.CurlGraphMollify.curl_moll_sub_le` bounds the same integral for the
curls of the two mollified fields by `C` times that of `‖X - Y‖²`, with a finite `C` that depends on
`k`. The first bound is `Breakdown.Coercive.Internal.CurlGraphMollify.moll_sub_le`, and both are
Young's inequality for a convolution at each time.
`Breakdown.Coercive.exists_solenoidalPart_approx_core` uses them.

## Motivation

To replace a sequence of test fields by its mollifications one needs two estimates in `L²`
over one period: the mollified fields stay as close to each other as the fields, and the curls
of the mollified fields are controlled by the fields. This module proves both. It serves the
coercive estimate of a certificate (question `unforced`), in the chains coercive and cell.

## The idea

Both estimates are Young's inequality for a convolution of an integrable kernel with a square
integrable field: `‖κ * g‖_{L²} ≤ ‖κ‖_{L¹} ‖g‖_{L²}`. It is proved here from the
Cauchy-Schwarz inequality `(∫ a b)² ≤ (∫ a)(∫ a b²)` and Tonelli's theorem. For the
mollifier the kernel has integral one, so the constant is one. A partial derivative of a
mollified field is the convolution with the partial derivative of the kernel, which is
continuous with compact support, so the curl of the mollified field is bounded with a
constant that depends on `k`. The estimates are made at each time and then integrated over
the period.

## Main results

* **general lemma** `Breakdown.Coercive.Internal.CurlGraphMollify.moll_sub_le`: for `X`, `Y` square
  integrable over a period, the integral over a period of `|moll k X - moll k Y|²` is at most
  that of `|X - Y|²`.
* **general lemma** `Breakdown.Coercive.Internal.CurlGraphMollify.curl_moll_sub_le`: for each `k`
  there is a finite constant `C` such that for all such `X`, `Y` the integral over a period of
  `|curl (moll k X) - curl (moll k Y)|²` is at most `C` times that of `|X - Y|²`.
* **general lemma**
  `Breakdown.Coercive.Internal.CurlGraphMollify.BoundInternal.lintegral_conv_sq_le`: for a
  continuous kernel `κ` and a measurable field `g` on `ℝ³`,
  `∫ |∫ κ(x) g(y - x) dx|² dy ≤ (∫ |κ|)² ∫ |g|²`.
* **general lemma**
  `Breakdown.Coercive.Internal.CurlGraphMollify.BoundInternal.sq_lintegral_mul_le`: for measurable
  `a`, `b ≥ 0` on a measure space, `(∫ a b)² ≤ (∫ a)(∫ a b²)`.
* **general lemma** `Breakdown.Coercive.Internal.CurlGraphMollify.BoundInternal.fderiv_moll_apply`:
  for a locally integrable slice `X σ`, the partial derivative `∂ⱼ (moll k X σ)(y)` is
  `∫ dker k j (t) X σ (y - t) dt`, where `dker k j` is the partial derivative of the kernel.
* **general lemma** `Breakdown.Coercive.Internal.CurlGraphMollify.BoundInternal.slice_sq_le`,
  `Breakdown.Coercive.Internal.CurlGraphMollify.BoundInternal.curl_slice_sq_le`: the two
  estimates at a fixed time, for slices in `L²(ℝ³)`.

And 13 further lemmas on the kernel and on the curl of a matrix.

## Relations

The module uses the kernel and the mollification of
`NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApproxBase`. Its two main lemmas are used
by `Breakdown.Coercive.exists_solenoidalPart_approx_core` of
`NavierStokes.Unforced.Cert.CoerciveTestDensityCurlApprox`.

## What stays open

Nothing: the lemmas are proved in full generality as stated. The constant of the curl
estimate depends on `k` and is not uniform.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Filter Topology

noncomputable section

namespace Breakdown.Coercive

namespace Internal.CurlGraphMollify

open Internal.TestDensityProof


namespace BoundInternal

/-- For a continuous kernel `κ` and a measurable field `g` on `ℝ³`,
`∫ |∫ κ(x) g(y - x) dx|² dy ≤ (∫ |κ|)² ∫ |g|²`. -/
theorem lintegral_conv_sq_le {κ : Space → ℝ} (hk : Continuous κ) {g : Space → Space}
    (hg : AEStronglyMeasurable g volume) :
    ∫⁻ y, ‖∫ x, κ x • g (y - x)‖ₑ ^ 2 ≤ (∫⁻ x, ‖κ x‖ₑ) ^ 2 * ∫⁻ y, ‖g y‖ₑ ^ 2 := by
  have hka : AEMeasurable (fun x => ‖κ x‖ₑ) volume := hk.measurable.eNorm.aemeasurable
  have hgy : ∀ y : Space, AEMeasurable (fun x => ‖g (y - x)‖ₑ) volume := fun y =>
    (hg.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume y)).eNorm
  have hj : AEMeasurable (Function.uncurry fun y x : Space => ‖κ x‖ₑ * ‖g (y - x)‖ₑ ^ 2)
      ((volume : Measure Space).prod volume) := by
    have h1 : AEMeasurable (fun p : Space × Space => ‖κ p.2‖ₑ) ((volume : Measure Space).prod volume) :=
      (hk.measurable.eNorm.comp measurable_snd).aemeasurable
    have h2 : AEMeasurable (fun p : Space × Space => ‖g (p.1 - p.2)‖ₑ)
        ((volume : Measure Space).prod volume) :=
      (hg.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)).eNorm
    exact h1.mul (h2.pow_const 2)
  calc ∫⁻ y, ‖∫ x, κ x • g (y - x)‖ₑ ^ 2
      ≤ ∫⁻ y, (∫⁻ x, ‖κ x‖ₑ * ‖g (y - x)‖ₑ) ^ 2 := by
        refine lintegral_mono fun y => ?_
        gcongr
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        simp only [eNorm_smul]
    _ ≤ ∫⁻ y, (∫⁻ x, ‖κ x‖ₑ) * ∫⁻ x, ‖κ x‖ₑ * ‖g (y - x)‖ₑ ^ 2 :=
        lintegral_mono fun y => PDE.Analysis.sq_lintegral_mul_le_lintegral_mul_sq hka (hgy y)
    _ = (∫⁻ x, ‖κ x‖ₑ) * ∫⁻ y, ∫⁻ x, ‖κ x‖ₑ * ‖g (y - x)‖ₑ ^ 2 := by
        have hm : AEMeasurable (fun y => ∫⁻ x, ‖κ x‖ₑ * ‖g (y - x)‖ₑ ^ 2) volume :=
          hj.lintegral_prod_right'
        rw [lintegral_const_mul'' _ hm]
    _ = (∫⁻ x, ‖κ x‖ₑ) * ∫⁻ x, ∫⁻ y, ‖κ x‖ₑ * ‖g (y - x)‖ₑ ^ 2 := by
        rw [lintegral_lintegral_swap hj]
    _ = (∫⁻ x, ‖κ x‖ₑ) * ∫⁻ x, ‖κ x‖ₑ * ∫⁻ y, ‖g y‖ₑ ^ 2 := by
        congr 1
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top]
        congr 1
        exact lintegral_sub_right_eq_self (fun y => ‖g y‖ₑ ^ 2) x
    _ = _ := by
        rw [lintegral_mul_const'' _ hka]
        ring

theorem ofReal_sq_norm (v : Space) : ENNReal.ofReal (‖v‖ ^ 2) = ‖v‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem kern_continuous (k : ℕ) : Continuous (kern k) := (bump k).continuous_normed

theorem lintegral_kern (k : ℕ) : ∫⁻ x, ‖kern k x‖ₑ = 1 := by
  have hn : ∀ x, 0 ≤ kern k x := fun x => (bump k).nonneg_normed x
  have e : ∀ x, ‖kern k x‖ₑ = ENNReal.ofReal (kern k x) := fun x => by
    rw [← ofReal_norm, Real.norm_of_nonneg (hn x)]
  have hi : Integrable (kern k) volume := (bump k).integrable_normed
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  rw [show ∫ x, kern k x = 1 from (bump k).integral_normed, ENNReal.ofReal_one]

theorem moll_apply (k : ℕ) (X : ℝ → Space → Space) (σ : ℝ) (y : Space) :
    moll k X σ y = ∫ x, kern k x • X σ (y - x) := by
  simp [moll, convolution_def]

theorem moll_sub_slice (k : ℕ) {X Y : ℝ → Space → Space} {σ : ℝ}
    (hX : LocallyIntegrable (X σ) volume) (hY : LocallyIntegrable (Y σ) volume) (y : Space) :
    moll k X σ y - moll k Y σ y = ∫ x, kern k x • (X σ (y - x) - Y σ (y - x)) := by
  have h1 := (kern_compact k).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (kern_continuous k) hX y
  have h2 := (kern_compact k).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (kern_continuous k) hY y
  simp only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] at h1 h2
  rw [moll_apply, moll_apply, ← integral_sub h1 h2]
  simp only [smul_sub]

theorem slice_sq_le (k : ℕ) {X Y : ℝ → Space → Space} {σ : ℝ}
    (hX : MemLp (X σ) 2 volume) (hY : MemLp (Y σ) 2 volume) :
    ∫⁻ y, ENNReal.ofReal (‖moll k X σ y - moll k Y σ y‖ ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (‖X σ y - Y σ y‖ ^ 2) := by
  have h1 := hX.locallyIntegrable (by norm_num)
  have h2 := hY.locallyIntegrable (by norm_num)
  simp_rw [ofReal_sq_norm, moll_sub_slice k h1 h2]
  have h := lintegral_conv_sq_le (kern_continuous k) (hX.aestronglyMeasurable.sub hY.aestronglyMeasurable)
  rw [lintegral_kern, one_pow, one_mul] at h
  simpa using h

theorem norm_curlVec_sub_le (G₁ G₂ : Space →L[ℝ] Space) :
    ‖curlVec G₁ - curlVec G₂‖ ≤ ∑ j : Fin 3, 9 * ‖G₁ (unitVector j) - G₂ (unitVector j)‖ := by
  have hε : ∀ i j l : Fin 3, |alternatingSymbol i j l| ≤ 1 := by
    intro i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [alternatingSymbol]
  unfold curlVec
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i : Fin 3, ‖(∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * G₁ (unitVector j) l) •
        unitVector i - (∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * G₂ (unitVector j) l) •
        unitVector i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ‖G₁ (unitVector j) - G₂ (unitVector j)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sub_smul, norm_smul, show ‖unitVector i‖ = 1 by simp [unitVector], mul_one,
          ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [← mul_sub, Real.norm_eq_abs, abs_mul]
        have hl : |G₁ (unitVector j) l - G₂ (unitVector j) l| ≤ ‖G₁ (unitVector j) - G₂ (unitVector j)‖ := by
          have := PiLp.norm_apply_le (G₁ (unitVector j) - G₂ (unitVector j)) l
          simpa [Real.norm_eq_abs] using this
        calc |alternatingSymbol i j l| * |G₁ (unitVector j) l - G₂ (unitVector j) l|
            ≤ 1 * ‖G₁ (unitVector j) - G₂ (unitVector j)‖ :=
              mul_le_mul (hε i j l) hl (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_three]
        ring

def dker (k : ℕ) (j : Fin 3) (x : Space) : ℝ := fderiv ℝ (kern k) x (unitVector j)

theorem dker_continuous (k : ℕ) (j : Fin 3) : Continuous (dker k j) :=
  ((kern_smooth k).continuous_fderiv (by simp)).clm_apply continuous_const

theorem dker_compact (k : ℕ) (j : Fin 3) : HasCompactSupport (dker k j) := by
  refine ((kern_compact k).fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx ?_
  simp [dker, h0]

theorem lintegral_dker_lt_top (k : ℕ) (j : Fin 3) : ∫⁻ x, ‖dker k j x‖ₑ < ⊤ :=
  ((dker_continuous k j).integrable_of_hasCompactSupport (dker_compact k j)).hasFiniteIntegral

/-- For a locally integrable slice `X σ`, the partial derivative `∂ⱼ (moll k X σ)(y)` is
`∫ dker k j (t) X σ (y - t) dt`. Here `dker k j` is the partial derivative in the direction `j` of
the kernel `kern k` of the mollification. -/
theorem fderiv_moll_apply (k : ℕ) {X : ℝ → Space → Space} {σ : ℝ}
    (hX : LocallyIntegrable (X σ) volume) (y : Space) (j : Fin 3) :
    fderiv ℝ (moll k X σ) y (unitVector j) = ∫ t, dker k j t • X σ (y - t) := by
  have h := (kern_compact k).hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    ((kern_smooth k).of_le (by simp)) hX y
  have hi := ((kern_compact k).fderiv (𝕜 := ℝ)).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompL Space)
    ((kern_smooth k).continuous_fderiv (by simp)) hX y
  unfold moll
  rw [h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hi]
  simp [dker]

theorem dker_sub_slice (k : ℕ) (j : Fin 3) {X Y : ℝ → Space → Space} {σ : ℝ}
    (hX : LocallyIntegrable (X σ) volume) (hY : LocallyIntegrable (Y σ) volume) (y : Space) :
    fderiv ℝ (moll k X σ) y (unitVector j) - fderiv ℝ (moll k Y σ) y (unitVector j) =
      ∫ t, dker k j t • (X σ (y - t) - Y σ (y - t)) := by
  have h1 := (dker_compact k j).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (dker_continuous k j) hX y
  have h2 := (dker_compact k j).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (dker_continuous k j) hY y
  simp only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply] at h1 h2
  rw [fderiv_moll_apply k hX, fderiv_moll_apply k hY, ← integral_sub h1 h2]
  simp only [smul_sub]

theorem curl_slice_sq_le (k : ℕ) {X Y : ℝ → Space → Space} {σ : ℝ}
    (hX : MemLp (X σ) 2 volume) (hY : MemLp (Y σ) 2 volume) :
    ∫⁻ y, ENNReal.ofReal
        (‖curlVec (fderiv ℝ (moll k X σ) y) - curlVec (fderiv ℝ (moll k Y σ) y)‖ ^ 2) ≤
      (243 * ∑ j : Fin 3, (∫⁻ x, ‖dker k j x‖ₑ) ^ 2) *
        ∫⁻ y, ENNReal.ofReal (‖X σ y - Y σ y‖ ^ 2) := by
  have h1 := hX.locallyIntegrable (by norm_num)
  have h2 := hY.locallyIntegrable (by norm_num)
  set D : Fin 3 → Space → Space := fun j y => ∫ t, dker k j t • (X σ (y - t) - Y σ (y - t)) with hDdef
  have hDc : ∀ j, Continuous (D j) := by
    intro j
    have e : D j = convolution (dker k j) (fun x => X σ x - Y σ x)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      funext y
      simp [hDdef, convolution_def]
    rw [e]
    exact (dker_compact k j).continuous_convolution_left _ (dker_continuous k j) (h1.sub h2)
  have hpt : ∀ y, ENNReal.ofReal
      (‖curlVec (fderiv ℝ (moll k X σ) y) - curlVec (fderiv ℝ (moll k Y σ) y)‖ ^ 2) ≤
      243 * ∑ j : Fin 3, ‖D j y‖ₑ ^ 2 := by
    intro y
    have hb := norm_curlVec_sub_le (fderiv ℝ (moll k X σ) y) (fderiv ℝ (moll k Y σ) y)
    simp only [dker_sub_slice k _ h1 h2 y] at hb
    have hs : ‖curlVec (fderiv ℝ (moll k X σ) y) - curlVec (fderiv ℝ (moll k Y σ) y)‖ ^ 2 ≤
        243 * ∑ j : Fin 3, ‖D j y‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (sq_sum_fin_three_nine_mul_le fun j => ‖D j y‖)
    calc _ ≤ ENNReal.ofReal (243 * ∑ j : Fin 3, ‖D j y‖ ^ 2) := ENNReal.ofReal_le_ofReal hs
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
        simp only [ofReal_sq_norm]
        norm_num
  calc _ ≤ ∫⁻ y, 243 * ∑ j : Fin 3, ‖D j y‖ₑ ^ 2 := lintegral_mono hpt
    _ = 243 * ∑ j : Fin 3, ∫⁻ y, ‖D j y‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_finsetSum' _ fun j _ => ((hDc j).measurable.eNorm.pow_const 2).aemeasurable]
    _ ≤ 243 * ∑ j : Fin 3, (∫⁻ x, ‖dker k j x‖ₑ) ^ 2 *
          ∫⁻ y, ‖X σ y - Y σ y‖ₑ ^ 2 := by
        gcongr with j
        exact lintegral_conv_sq_le (dker_continuous k j) (g := fun x => X σ x - Y σ x) (hX.aestronglyMeasurable.sub hY.aestronglyMeasurable)
    _ = _ := by
        simp only [ofReal_sq_norm]
        rw [mul_assoc, Finset.sum_mul]

end BoundInternal

open BoundInternal

/-- For `X`, `Y` square integrable over a period, the integral over a period of
`|moll k X - moll k Y|²` is at most that of `|X - Y|²`. -/
theorem moll_sub_le (k : ℕ) {X Y : ℝ → Space → Space}
    (hX : MemLp (fun z : ℝ × Space => X z.1 z.2) 2 periodMeasure)
    (hY : MemLp (fun z : ℝ × Space => Y z.1 z.2) 2 periodMeasure) :
    periodLIntegral (fun σ y => ‖moll k X σ y - moll k Y σ y‖ ^ 2) ≤
      periodLIntegral (fun σ y => ‖X σ y - Y σ y‖ ^ 2) := by
  unfold periodLIntegral
  refine lintegral_mono_ae ?_
  filter_upwards [slice_memLp hX, slice_memLp hY] with σ h1 h2
  exact slice_sq_le k h1 h2

/-- For each `k` there is a finite `C` such that the integral over a period of
`|curl (moll k X) - curl (moll k Y)|²` is at most `C` times that of `|X - Y|²`. This holds for all
`X`, `Y` that are square integrable over a period. -/
theorem curl_moll_sub_le (k : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ X Y : ℝ → Space → Space,
    MemLp (fun z : ℝ × Space => X z.1 z.2) 2 periodMeasure →
    MemLp (fun z : ℝ × Space => Y z.1 z.2) 2 periodMeasure →
    periodLIntegral (fun σ y =>
        ‖curlVec (fderiv ℝ (moll k X σ) y) - curlVec (fderiv ℝ (moll k Y σ) y)‖ ^ 2) ≤
      C * periodLIntegral (fun σ y => ‖X σ y - Y σ y‖ ^ 2) := by
  have hne : (243 * ∑ j : Fin 3, (∫⁻ x, ‖dker k j x‖ₑ) ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.sum_ne_top.2 fun j _ => ENNReal.pow_ne_top (lintegral_dker_lt_top k j).ne)
  refine ⟨_, hne, fun X Y hX hY => ?_⟩
  unfold periodLIntegral
  rw [← lintegral_const_mul' _ _ hne]
  refine lintegral_mono_ae ?_
  filter_upwards [slice_memLp hX, slice_memLp hY] with σ h1 h2
  exact curl_slice_sq_le k h1 h2

end Internal.CurlGraphMollify

end Breakdown.Coercive
