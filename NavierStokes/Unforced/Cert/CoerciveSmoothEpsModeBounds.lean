/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsSquare
public import NavierStokes.Unforced.Cert.CoerciveAbsorb
import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# Bounds and integrability of the eps integrand of one mode

## Motivation

The eps pairing is a sum over the modes of integrals of the integrand
`I_ι(f) = Re(i ε_ι ω_ι · conj(ω_ι(f)))`. To integrate it and to sum the integrals one needs a
bound of the integrand by squared amplitudes of modes. This module gives the bound and the
integrability of one mode. It serves the coercive estimate of a certificate
(question `unforced`). The chains coercive and cell reach it.

## The idea

Since `|ε_ι| ≤ epsSup` and the curl of a gradient mode is bounded by the gradient mode,
`|I_ι(f)| ≤ epsSup (|∇v_ι|² + |∇f_ι|²)`. By the Parseval identity for the modes, the integral
over one period of the squared amplitude of the mode `ι` of a field `G` is at most the
integral of `|G|²`. So the squared amplitude of one mode of a square-integrable periodic field
is integrable on `[0, 1] × ℝ³`, and so is `I_ι(f)` when `∇v` and `∇f` are such fields.

## Main results

* **all** `Breakdown.Coercive.SmoothEpsInternal.integrable_epsIntegrand`: if
  `ModeSquareSumHolds` and `SmoothPerturbationIsPerturbationHolds` hold, then in an
  `EpsSetting`, for a field `f` whose gradient is measurable, periodic in time and square
  integrable over one period, and for each mode `ι`, the function `I_ι(f)` is integrable on
  `[0, 1] × ℝ³`.
* **all** `Breakdown.Coercive.SmoothEpsInternal.abs_epsIntegrand_le`: if `|epsW| ≤ epsSup` for
  every class, then `|I_ι(f)| ≤ epsSup (|∇v_ι|² + |∇f_ι|²)` at every point.
* **general lemma** `Breakdown.Coercive.SmoothEpsInternal.lintegral_modeGrad_le`: if
  `ModeSquareSumHolds` holds, then for a measurable periodic `G` with `∫∫ |G|² < ∞` and each
  mode `ι`, `∫∫ |G_ι|² ≤ ∫∫ |G|²` over one period.
* **general lemma** `Breakdown.Coercive.SmoothEpsInternal.integrable_cnormSq_modeGrad`,
  `Breakdown.Coercive.SmoothEpsInternal.integrable_cnormSq_modeSecondDeriv`: under the same
  hypotheses the squared amplitude of one mode of a gradient field, and of a second
  derivative field, is integrable on `[0, 1] × ℝ³`.
* **general lemma** `Breakdown.Coercive.SmoothEpsInternal.aesm_cnormSq_modeGrad`,
  `Breakdown.Coercive.SmoothEpsInternal.aesm_epsIntegrand`: the squared amplitude of a gradient
  mode and the integrand `I_ι(f)` are measurable, for measurable fields and continuous weights.

## Relations

The integrand is `Breakdown.Coercive.SmoothEpsInternal.epsIntegrand` of
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsSetting`. The module imports
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsSquare` and
`NavierStokes.Unforced.Cert.CoerciveAbsorb`. Its results are used in
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsIntegrable` and
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsSummable`.

The module uses the shared lemma `Breakdown.epsW_continuous` of
`NavierStokes.Unforced.Cert.CoerciveStatementLemmas`.

The module uses the shared lemmas `PDE.Analysis.abs_le_mul_add_of_abs_le` of
`PDE.Analysis.Scalar.Inequalities`.

## What stays open

The two propositions are hypotheses here. The module proves bounds and integrability only.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace SmoothEpsInternal

open Internal.Absorb

theorem lintegral_modeGrad_le (hPars : ModeSquareSumHolds) {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hGm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (hGp : IsTimePeriodic G)
    (hGf : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤) (ι : ℤ × ℤ) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad ι G σ y)))
      ≤ periodLIntegral (fun σ y => matSq (G σ y)) := by
  rw [hPars.2.1 G hGm hGp hGf]
  exact le_tsum (fun ι => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeGrad ι G σ y))) ι

theorem aesm_cnormSq_modeGrad {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hGm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (ι : ℤ × ℤ) :
    AEStronglyMeasurable (fun z : ℝ × Space => cnormSq (modeGrad ι G z.1 z.2)) slabMeasure :=
  (aesm_cnormSq fun ij => Internal.FieldModes.aestronglyMeasurable_modeGrad hGm ι ij).mono_ac ac_slab

theorem integrable_cnormSq_modeGrad (hPars : ModeSquareSumHolds) {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hGm : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume) (hGp : IsTimePeriodic G)
    (hGf : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤) (ι : ℤ × ℤ) :
    Integrable (fun z : ℝ × Space => cnormSq (modeGrad ι G z.1 z.2)) slabMeasure :=
  ModeL2Internal.integrable_of_periodLIntegral (fun σ y => cnormSq (modeGrad ι G σ y))
    (aesm_cnormSq_modeGrad hGm ι) (fun _ _ => cnorm_nonneg _)
    (lt_of_le_of_lt (lintegral_modeGrad_le hPars hGm hGp hGf ι) hGf)

theorem integrable_cnormSq_modeSecondDeriv (hPars : ModeSquareSumHolds) {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hHm : AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume) (hHp : IsTimePeriodic H)
    (hHf : periodLIntegral (fun σ y => secondDerivSq (H σ y)) < ⊤) (ι : ℤ × ℤ) :
    Integrable (fun z : ℝ × Space => cnormSq (modeSecondDeriv ι H z.1 z.2)) slabMeasure := by
  have hle : (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeSecondDeriv ι H σ y)))
      ≤ periodLIntegral (fun σ y => secondDerivSq (H σ y)) := by
    rw [hPars.2.2.1 H hHm hHp hHf]
    exact le_tsum
      (fun ι => ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (cnormSq (modeSecondDeriv ι H σ y))) ι
  exact ModeL2Internal.integrable_of_periodLIntegral (fun σ y => cnormSq (modeSecondDeriv ι H σ y))
    ((aesm_cnormSq fun ijl => aesm_modeSecondDeriv hHm ι ijl).mono_ac ac_slab) (fun _ _ => cnorm_nonneg _)
    (lt_of_le_of_lt hle hHf)

theorem abs_epsIntegrand_le {C : Type} (m : ModeWeights C) {epsSup : ℝ} (hle : ∀ c y, |m.epsW c y| ≤ epsSup)
    (v f : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    |epsIntegrand m v f ι σ y| ≤
      epsSup * (cnormSq (modeGrad ι (gradField v) σ y) + cnormSq (modeGrad ι (gradField f) σ y)) :=
  abs_le_mul_add_of_abs_le (ModeL2Internal.abs_re_weighted_le (m.epsW (m.classOf ι) y)
    (curlOfGrad (modeGrad ι (gradField v) σ y)) (curlOfGrad (modeGrad ι (gradField f) σ y)) one_pos)
    (hle (m.classOf ι) y) (abs_nonneg _) (cnorm_nonneg _) (cnorm_nonneg _)
    (Internal.FieldModes.cnormSq_curlOfGrad_le _) (Internal.FieldModes.cnormSq_curlOfGrad_le _)

theorem aesm_epsIntegrand {C : Type} (m : ModeWeights C) (hw : ∀ c, Continuous (m.epsW c))
    {v f : ℝ → Space → Space}
    (hv : AEStronglyMeasurable (fun z : ℝ × Space => gradField v z.1 z.2) volume)
    (hf : AEStronglyMeasurable (fun z : ℝ × Space => gradField f z.1 z.2) volume) (ι : ℤ × ℤ) :
    AEStronglyMeasurable (fun z : ℝ × Space => epsIntegrand m v f ι z.1 z.2) slabMeasure := by
  have hc : ∀ (K : ℝ → Space → (Space →L[ℝ] Space)),
      AEStronglyMeasurable (fun z : ℝ × Space => K z.1 z.2) volume →
      ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => curlOfGrad (modeGrad ι K z.1 z.2) i) volume := by
    intro K hK i
    unfold curlOfGrad
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
      (Internal.FieldModes.aestronglyMeasurable_modeGrad hK ι (l, j)).const_mul _
  have hd := ModeL2Internal.aestronglyMeasurable_cdot (hc _ hv) (hc _ hf)
  have hwt : AEStronglyMeasurable (fun z : ℝ × Space => ((m.epsW (m.classOf ι) z.2 : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.comp ((hw _).comp continuous_snd)).aestronglyMeasurable
  unfold epsIntegrand
  exact (Complex.continuous_re.comp_aestronglyMeasurable ((aestronglyMeasurable_const.mul hwt).mul hd)).mono_ac
    ac_slab

theorem integrable_epsIntegrand (hPars : ModeSquareSumHolds) (hSP : SmoothPerturbationIsPerturbationHolds) {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C} {w : Space → ℝ}
    {W : ℝ → Space → Space} {w₀ epsSup epsGradSup ratio : ℝ} {v : ℝ → Space → Space}
    (hS : EpsSetting m P b w W w₀ epsSup epsGradSup ratio v) {f : ℝ → Space → Space}
    (hfm : AEStronglyMeasurable (fun z : ℝ × Space => gradField f z.1 z.2) volume) (hfp : IsTimePeriodic (gradField f))
    (hff : periodLIntegral (fun σ y => matSq (gradField f σ y)) < ⊤) (ι : ℤ × ℤ) :
    Integrable (fun z : ℝ × Space => epsIntegrand m v f ι z.1 z.2) slabMeasure := by
  have hv := hSP P v hS.smooth
  have i1 := integrable_cnormSq_modeGrad hPars hv.measurable_gradient hv.periodic_gradient hv.gradient_finite ι
  have i2 := integrable_cnormSq_modeGrad hPars hfm hfp hff ι
  refine ((i1.add i2).const_mul epsSup).mono'
    (aesm_epsIntegrand m (epsW_continuous hS.admissible) hv.measurable_gradient hfm ι) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact abs_epsIntegrand_le m hS.admissible.epsW_le v f ι z.1 z.2

end SmoothEpsInternal

end Coercive

end Breakdown
