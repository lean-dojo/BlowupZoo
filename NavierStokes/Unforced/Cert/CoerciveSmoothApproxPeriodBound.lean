/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveSmoothApproxKernel
public import NavierStokes.Unforced.Cert.TranslationCriterion
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# Convolution with an integrable kernel is bounded on L² of one period

The fields of the coercive theorems are periodic in time and square integrable only over one period,
so the `L²` bound of a convolution is needed on one period.
`Breakdown.Coercive.Internal.SmoothApprox.period_convolution_sq_le` gives
`∫∫ |φ * w|² ≤ (∫ |φ|)² ∫∫ |w|²` over `[0, 1] × ℝ³`, for a continuous kernel `φ` of compact support
and a measurable `w` of period one in time.
`Breakdown.Coercive.Internal.SmoothApprox.period_convolution_weighted_sq_le` is the same with a
weight `wt(y)` and a factor `c`, if `wt(y) ≤ c wt(y − z)` whenever `φ(t, z) ≠ 0`, and
`NavierStokes.Unforced.Cert.CoerciveSmoothApproxClass` uses both.

## Motivation

The fields of the coercive theorems are periodic in time and square integrable over one
period, not over the whole time axis. So the usual `L²` bound of a convolution must be stated
on one period. This module proves it, with and without a weight in space. It serves the
smooth approximation in the coercive estimate of a certificate (question `unforced`). The
chains coercive, cell and fractional reach it.

## The idea

Let `φ` be a continuous kernel of compact support on `ℝ × ℝ³` and `w` a field of period one in
time. By the Cauchy–Schwarz inequality, `|(φ * w)(x)|² ≤ (∫ |φ|) ∫ |φ(t)| |w(x − t)|² dt`. The
integral over one period of a time shift of a periodic function is its integral over one
period. So `∫∫ |φ * w|² ≤ (∫ |φ|)² ∫∫ |w|²`, both double integrals over `[0, 1] × ℝ³`. With a
weight `wt(y)` in space such that `wt(y) ≤ c wt(y − z)` for the shifts `z` in the support of the
kernel, the same argument gives the weighted bound with the extra factor `c`.

## Main results

* **general lemma** `Breakdown.Coercive.Internal.SmoothApprox.period_convolution_sq_le`: for a
  continuous `φ` of compact support and a measurable `w` of period one in time, the integral
  over a period of `|∫ φ(t) w((σ, y) − t) dt|²` is at most `(∫ |φ|)²` times the integral over a
  period of `|w|²`.
* **general lemma** `Breakdown.Coercive.Internal.SmoothApprox.period_convolution_weighted_sq_le`:
  the same with a measurable weight `wt(y)` on both sides and the factor `c ≥ 0`, if
  `wt(y) ≤ c wt(y − z)` for all `y` whenever `φ(t, z) ≠ 0`.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveSmoothApproxKernel` and
`NavierStokes.Unforced.Cert.TranslationCriterion`. From the second it takes
`PDE.Analysis.lintegral_Icc_comp_add_of_periodic`, the invariance under a time
shift of the integral of a periodic function over one period. The bounds are used in
`NavierStokes.Unforced.Cert.CoerciveSmoothApproxClass`,
`NavierStokes.Unforced.Cert.CoerciveSmoothApproxClassTransport`,
`NavierStokes.Unforced.Cert.CoerciveSmoothApproxLimitsWhole` and
`NavierStokes.Unforced.CertCell.ActuatorPairingGradientDensity`. The first lemma is also used
in `NavierStokes.Unforced.FracCell.RowTurnPair` and
`NavierStokes.Unforced.FracCert.DriftEnergyLocal`.

The module uses the shared lemma `PDE.Analysis.sq_lintegral_mul_le_lintegral_mul_sq` of
`PDE.Analysis.MeasureTheory.Lintegral`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology Convolution
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothApprox

/-- The integral over a period of `|∫ φ(t) w((σ, y) − t) dt|²` is at most `(∫ |φ|)²` times the
integral over a period of `|w|²`. Here `φ` is continuous with compact support on `ℝ × ℝ³`, and `w`
is measurable with period one in time. -/
theorem period_convolution_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ × Space → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {w : ℝ → Space → E}
    (hw : AEStronglyMeasurable (joint w) volume) (hper : IsTimePeriodic w) :
    periodLIntegral (fun σ y => ‖∫ t, φ t • joint w ((σ, y) - t)‖ ^ 2) ≤
      (∫⁻ t, ‖φ t‖ₑ) ^ 2 * periodLIntegral (fun σ y => ‖w σ y‖ ^ 2) := by
  have hH := prodVolume_addInvariant
  set F : ℝ × Space → ℝ≥0∞ := fun z => ENNReal.ofReal (‖joint w z‖ ^ 2) with hFdef
  have hF : AEMeasurable F volume := (hw.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hC : (∫⁻ t, ‖φ t‖ₑ) ≠ ⊤ := (hφ.integrable_of_hasCompactSupport hφc).2.ne
  have hpt : ∀ x : ℝ × Space, ENNReal.ofReal (‖∫ t, φ t • joint w (x - t)‖ ^ 2) ≤
      (∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ‖φ t‖ₑ * F (x - t) := by
    intro x
    have h1 : ‖∫ t, φ t • joint w (x - t)‖ₑ ≤ ∫⁻ t, ‖φ t‖ₑ * ‖joint w (x - t)‖ₑ :=
      (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (by simp only [eNorm_smul]))
    have hm : AEMeasurable (fun t => ‖joint w (x - t)‖ₑ) volume :=
      hw.eNorm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume x)
    calc ENNReal.ofReal (‖∫ t, φ t • joint w (x - t)‖ ^ 2) = ‖∫ t, φ t • joint w (x - t)‖ₑ ^ 2 := by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ (∫⁻ t, ‖φ t‖ₑ * ‖joint w (x - t)‖ₑ) ^ 2 := by gcongr
      _ ≤ (∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ‖φ t‖ₑ * ‖joint w (x - t)‖ₑ ^ 2 :=
          sq_lintegral_mul_le_lintegral_mul_sq hφ.eNorm.aemeasurable hm
      _ = (∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ‖φ t‖ₑ * F (x - t) := by
          simp only [hFdef, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hac : ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) ≪ volume := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := Space)]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod
      Measure.AbsolutelyContinuous.rfl
  have hK0 : AEMeasurable (fun p : (ℝ × Space) × (ℝ × Space) => ‖φ p.2‖ₑ * F (p.1 - p.2))
      (volume.prod volume) :=
    (hφ.eNorm.measurable.comp measurable_snd).aemeasurable.mul
      (hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume))
  have hK : AEMeasurable (fun p : (ℝ × Space) × (ℝ × Space) => ‖φ p.2‖ₑ * F (p.1 - p.2))
      (((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)).prod volume) := hK0.mono_ac (hac.prod Measure.AbsolutelyContinuous.rfl)
  have hshift : ∀ t : ℝ × Space, ∫⁻ x, F (x - t) ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) = periodLIntegral (fun σ y => ‖w σ y‖ ^ 2) := by
    intro t
    have hm : AEMeasurable (fun x => F (x - t)) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) :=
      (hF.comp_quasiMeasurePreserving (measurePreserving_sub_right (volume : Measure (ℝ × Space)) t).quasiMeasurePreserving).mono_ac
        hac
    refine (lintegral_prod _ hm).trans ?_
    unfold periodLIntegral
    have e1 : ∀ σ : ℝ, ∫⁻ y, F ((σ, y) - t) = ∫⁻ y, ENNReal.ofReal (‖w (σ + -t.1) y‖ ^ 2) := by
      intro σ
      have := lintegral_sub_right_eq_self (μ := (volume : Measure Space)) (fun y => ENNReal.ofReal (‖w (σ - t.1) y‖ ^ 2)) t.2
      simpa [hFdef, joint, sub_eq_add_neg] using this
    simp_rw [e1]
    exact lintegral_Icc_comp_add_of_periodic
      (fun σ => ∫⁻ y, ENNReal.ofReal (‖w σ y‖ ^ 2)) (fun σ => by simp only [hper σ]) (-t.1)
  calc periodLIntegral (fun σ y => ‖∫ t, φ t • joint w ((σ, y) - t)‖ ^ 2)
      ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ‖φ t‖ₑ * F ((σ, y) - t) :=
        lintegral_mono fun σ => lintegral_mono fun y => hpt (σ, y)
    _ = (∫⁻ t, ‖φ t‖ₑ) * ∫⁻ x, (∫⁻ t, ‖φ t‖ₑ * F (x - t)) ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := by
        simp_rw [lintegral_const_mul' _ _ hC]
        congr 1
        exact (lintegral_prod _ hK.lintegral_prod_right').symm
    _ = (∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ∫⁻ x, ‖φ t‖ₑ * F (x - t) ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := by
        congr 1
        exact lintegral_lintegral_swap (f := fun x t => ‖φ t‖ₑ * F (x - t)) hK
    _ = (∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ‖φ t‖ₑ * periodLIntegral (fun σ y => ‖w σ y‖ ^ 2) := by
        congr 1
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top, hshift]
    _ = (∫⁻ t, ‖φ t‖ₑ) ^ 2 * periodLIntegral (fun σ y => ‖w σ y‖ ^ 2) := by
        rw [lintegral_mul_const _ hφ.eNorm.measurable, sq, mul_assoc]

/-- The integral over a period of `|∫ φ(t) w((σ, y) − t) dt|² wt(y)` is at most `c (∫ |φ|)²` times
the integral over a period of `|w|² wt(y)`. Here `φ` is continuous with compact support on `ℝ × ℝ³`,
`w` is measurable with period one in time, `wt` is measurable and `c ≥ 0`. The weight must satisfy
`wt(y) ≤ c wt(y − z)` for all `y` whenever `φ(t, z) ≠ 0`. -/
theorem period_convolution_weighted_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ × Space → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {w : ℝ → Space → E}
    (hw : AEStronglyMeasurable (joint w) volume) (hper : IsTimePeriodic w)
    {wt : Space → ℝ} (hwtm : Measurable wt) {c : ℝ} (hc : 0 ≤ c)
    (hwtc : ∀ t : ℝ × Space, φ t ≠ 0 → ∀ y, wt y ≤ c * wt (y - t.2)) :
    periodLIntegral (fun σ y => ‖∫ t, φ t • joint w ((σ, y) - t)‖ ^ 2 * wt y) ≤
      ENNReal.ofReal c * (∫⁻ t, ‖φ t‖ₑ) ^ 2 * periodLIntegral (fun σ y => ‖w σ y‖ ^ 2 * wt y) := by
  have hH := prodVolume_addInvariant
  set F : ℝ × Space → ℝ≥0∞ := fun z => ENNReal.ofReal (‖joint w z‖ ^ 2 * wt z.2) with hFdef
  have hF : AEMeasurable F volume :=
    ((hw.norm.aemeasurable.pow_const 2).mul (hwtm.comp measurable_snd).aemeasurable).ennreal_ofReal
  have hC : (∫⁻ t, ‖φ t‖ₑ) ≠ ⊤ := (hφ.integrable_of_hasCompactSupport hφc).2.ne
  have hpt : ∀ x : ℝ × Space, ENNReal.ofReal (‖∫ t, φ t • joint w (x - t)‖ ^ 2 * wt x.2) ≤
      ENNReal.ofReal c * ((∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ‖φ t‖ₑ * F (x - t)) := by
    intro x
    have h1 : ‖∫ t, φ t • joint w (x - t)‖ₑ ≤ ∫⁻ t, ‖φ t‖ₑ * ‖joint w (x - t)‖ₑ :=
      (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (by simp only [eNorm_smul]))
    have hm : AEMeasurable (fun t => ‖joint w (x - t)‖ₑ) volume :=
      hw.eNorm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume x)
    have hpw : ∀ t, ‖φ t‖ₑ * (‖joint w (x - t)‖ₑ ^ 2 * ENNReal.ofReal (wt x.2)) ≤
        ENNReal.ofReal c * (‖φ t‖ₑ * F (x - t)) := by
      intro t
      by_cases h0 : φ t = 0
      · simp [h0]
      · have hb := hwtc t h0 x.2
        have e : F (x - t) = ‖joint w (x - t)‖ₑ ^ 2 * ENNReal.ofReal (wt (x.2 - t.2)) := by
          simp only [hFdef, Prod.snd_sub]
          rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [e]
        calc ‖φ t‖ₑ * (‖joint w (x - t)‖ₑ ^ 2 * ENNReal.ofReal (wt x.2))
            ≤ ‖φ t‖ₑ * (‖joint w (x - t)‖ₑ ^ 2 * ENNReal.ofReal (c * wt (x.2 - t.2))) := by
              gcongr
          _ = ENNReal.ofReal c * (‖φ t‖ₑ * (‖joint w (x - t)‖ₑ ^ 2 *
                ENNReal.ofReal (wt (x.2 - t.2)))) := by
              rw [ENNReal.ofReal_mul hc]
              ring
    calc ENNReal.ofReal (‖∫ t, φ t • joint w (x - t)‖ ^ 2 * wt x.2)
        = ‖∫ t, φ t • joint w (x - t)‖ₑ ^ 2 * ENNReal.ofReal (wt x.2) := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ (∫⁻ t, ‖φ t‖ₑ * ‖joint w (x - t)‖ₑ) ^ 2 * ENNReal.ofReal (wt x.2) := by gcongr
      _ ≤ ((∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ‖φ t‖ₑ * ‖joint w (x - t)‖ₑ ^ 2) * ENNReal.ofReal (wt x.2) := by
          gcongr
          exact sq_lintegral_mul_le_lintegral_mul_sq hφ.eNorm.aemeasurable hm
      _ = (∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ‖φ t‖ₑ * (‖joint w (x - t)‖ₑ ^ 2 * ENNReal.ofReal (wt x.2)) := by
          rw [mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          simp only [mul_assoc]
      _ ≤ (∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ENNReal.ofReal c * (‖φ t‖ₑ * F (x - t)) := by
          exact mul_le_mul (le_refl _) (lintegral_mono hpw) zero_le zero_le
      _ = ENNReal.ofReal c * ((∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ‖φ t‖ₑ * F (x - t)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          ring
  have hac : ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) ≪ volume := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := Space)]
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod
      Measure.AbsolutelyContinuous.rfl
  have hK0 : AEMeasurable (fun p : (ℝ × Space) × (ℝ × Space) => ‖φ p.2‖ₑ * F (p.1 - p.2))
      (volume.prod volume) :=
    (hφ.eNorm.measurable.comp measurable_snd).aemeasurable.mul
      (hF.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume))
  have hK : AEMeasurable (fun p : (ℝ × Space) × (ℝ × Space) => ‖φ p.2‖ₑ * F (p.1 - p.2))
      (((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)).prod volume) := hK0.mono_ac (hac.prod Measure.AbsolutelyContinuous.rfl)
  have hshift : ∀ t : ℝ × Space, ∫⁻ x, F (x - t) ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) =
      periodLIntegral (fun σ y => ‖w σ y‖ ^ 2 * wt y) := by
    intro t
    have hm : AEMeasurable (fun x => F (x - t)) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) :=
      (hF.comp_quasiMeasurePreserving (measurePreserving_sub_right (volume : Measure (ℝ × Space))
        t).quasiMeasurePreserving).mono_ac hac
    refine (lintegral_prod _ hm).trans ?_
    unfold periodLIntegral
    have e1 : ∀ σ : ℝ, ∫⁻ y, F ((σ, y) - t) =
        ∫⁻ y, ENNReal.ofReal (‖w (σ + -t.1) y‖ ^ 2 * wt y) := by
      intro σ
      have := lintegral_sub_right_eq_self (μ := (volume : Measure Space))
        (fun y => ENNReal.ofReal (‖w (σ - t.1) y‖ ^ 2 * wt y)) t.2
      simpa [hFdef, joint, sub_eq_add_neg] using this
    simp_rw [e1]
    exact lintegral_Icc_comp_add_of_periodic
      (fun σ => ∫⁻ y, ENNReal.ofReal (‖w σ y‖ ^ 2 * wt y)) (fun σ => by simp only [hper σ]) (-t.1)
  calc periodLIntegral (fun σ y => ‖∫ t, φ t • joint w ((σ, y) - t)‖ ^ 2 * wt y)
      ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y,
          ENNReal.ofReal c * ((∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ‖φ t‖ₑ * F ((σ, y) - t)) :=
        lintegral_mono fun σ => lintegral_mono fun y => hpt (σ, y)
    _ = ENNReal.ofReal c * ((∫⁻ t, ‖φ t‖ₑ) * ∫⁻ x, (∫⁻ t, ‖φ t‖ₑ * F (x - t)) ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space))) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ hC]
        congr 2
        exact (lintegral_prod _ hK.lintegral_prod_right').symm
    _ = ENNReal.ofReal c * ((∫⁻ t, ‖φ t‖ₑ) * ∫⁻ t, ∫⁻ x, ‖φ t‖ₑ * F (x - t) ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space))) := by
        congr 2
        exact lintegral_lintegral_swap (f := fun x t => ‖φ t‖ₑ * F (x - t)) hK
    _ = ENNReal.ofReal c * ((∫⁻ t, ‖φ t‖ₑ) *
          ∫⁻ t, ‖φ t‖ₑ * periodLIntegral (fun σ y => ‖w σ y‖ ^ 2 * wt y)) := by
        congr 2
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul' _ _ eNorm_ne_top, hshift]
    _ = ENNReal.ofReal c * (∫⁻ t, ‖φ t‖ₑ) ^ 2 * periodLIntegral (fun σ y => ‖w σ y‖ ^ 2 * wt y) := by
        rw [lintegral_mul_const _ hφ.eNorm.measurable, sq]
        ring

end Internal.SmoothApprox

end Coercive

end Breakdown
