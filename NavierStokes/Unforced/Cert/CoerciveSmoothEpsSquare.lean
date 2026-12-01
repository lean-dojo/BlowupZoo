/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsSetting
public import NavierStokes.Unforced.Cert.CoerciveAbsorb
public import NavierStokes.Unforced.Cert.CoerciveSmoothEpsRightGradient

/-!
# The gradients of the right side and of the Laplacian are square integrable

The eps estimate needs the gradients of the right side `smoothRight P W v` and of the viscous term
`−Δv` to be measurable, periodic in time and square integrable over one period. In an `EpsSetting`,
`Breakdown.Coercive.SmoothEpsInternal.square_gradSmoothRight` and
`Breakdown.Coercive.SmoothEpsInternal.square_gradSumSecondPartials` prove these properties for the
two fields. An `EpsSetting` holds admissible mode weights, a profile with valid flow bounds and
decay, and a smooth perturbation `v`. `NavierStokes.Unforced.Cert.CoerciveSmoothEpsIntegrable` uses
both results.

## Motivation

The integrand of the eps estimate is used with two fields in its second slot: the right side
`smoothRight P W v` and the viscous term `−Δv`. For both, the gradient must be measurable,
periodic in time and square integrable over one period. This module proves it in the setting
of the eps estimate. It serves the coercive estimate of a certificate (question `unforced`).
The chains coercive and cell reach it.

## The idea

For the right side the statement is that of the module on its gradient, read in an
`EpsSetting`. For the viscous term, `|∇Δv|² ≤ 3 c² ‖∇³v‖²` with the norm `c` of the trace map,
and the third derivative of a smooth perturbation is square integrable over one period.
Measurability follows from continuity, and periodicity from that of `v` and `W`.

## Main results

* **all** `Breakdown.Coercive.SmoothEpsInternal.square_gradSmoothRight`,
  `Breakdown.Coercive.SmoothEpsInternal.square_gradSumSecondPartials`: in an `EpsSetting`, the
  gradient of `smoothRight P W v`, and the gradient of `−Δv`, is measurable, periodic in time
  and square integrable over one period.
* **all** `Breakdown.Coercive.SmoothEpsInternal.periodLIntegral_gradSmoothRight_lt_top`,
  `Breakdown.Coercive.SmoothEpsInternal.periodLIntegral_gradSumSecondPartials_lt_top`: the two
  square integrabilities alone.
* **general lemma** `Breakdown.Coercive.SmoothEpsInternal.columnSq_gradSumSecondPartials_le`: for a
  field `f` of class `C³` on `ℝ³`, `|∇Δf|² ≤ 3 ‖negTraceMap‖² ‖∇³f‖²`.
* **general lemma** `Breakdown.Coercive.SmoothEpsInternal.contDiff_smoothRight`,
  `Breakdown.Coercive.SmoothEpsInternal.contDiff_secondDerivField_one`: for `v` of class `C³`
  and `W` of class `C²` in `(σ, y)`, the fields `smoothRight P W v` and `∇²v` are of class `C¹`
  in `(σ, y)`.
* **general lemma** `Breakdown.Coercive.SmoothEpsInternal.negSumSecondPartialsOfField_periodic`:
  periodicity in time of `−Δv` for a field `v` that is periodic in time.
* **definition** `Breakdown.Coercive.SmoothEpsInternal.negTraceMap`: minus the trace of a
  second derivative as a continuous linear map.

There are 4 further lemmas on derivatives and norms.

## Relations

The module uses
`Breakdown.Coercive.Internal.SmoothRightGradient.gradField_smoothRight_sq_finite` of
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsRightGradient`. Its results are used in
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsIntegrable`,
`NavierStokes.Unforced.Cert.CoerciveSmoothEpsSummable` and
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCore`. Periodicity in time of the right
side and of the gradient of a periodic field is taken from
`Breakdown.Coercive.Internal.SmoothRightGradient.smoothRight_periodic` and
`Breakdown.Coercive.Internal.FieldModes.gradField_periodic`.

## What stays open

Nothing: the statements hold in every `EpsSetting`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace SmoothEpsInternal

open Internal.Absorb

/-- If `v` has period one in time, so has `negSumSecondPartials v`, the field `-Δv`. -/
theorem negSumSecondPartialsOfField_periodic {v : ℝ → Space → Space} (hv : IsTimePeriodic v) :
    IsTimePeriodic (negSumSecondPartials v) := by
  intro σ y
  have ev : v (σ + 1) = v σ := funext (hv σ)
  unfold negSumSecondPartials secondDerivField
  rw [ev]

theorem contDiff_secondDerivField_one {v : ℝ → Space → Space} (hV : ContDiff ℝ 3 (fun z : ℝ × Space => v z.1 z.2)) :
    ContDiff ℝ 1 (fun z : ℝ × Space => fderiv ℝ (fun x => fderiv ℝ (v z.1) x) z.2) := by
  have hg : ContDiff ℝ 2 (fun z : ℝ × Space => fderiv ℝ (v z.1) z.2) :=
    ContDiff.fderiv (f := fun (p : ℝ × Space) (x : Space) => v p.1 x) (g := fun p => p.2)
      (hV.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by norm_num)
  exact ContDiff.fderiv (f := fun (p : ℝ × Space) (x : Space) => fderiv ℝ (v p.1) x) (g := fun p => p.2)
    (hg.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by norm_num)

theorem contDiff_smoothRight {P : ℝ} {W v : ℝ → Space → Space}
    (hV : ContDiff ℝ 3 (fun z : ℝ × Space => v z.1 z.2)) (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) :
    ContDiff ℝ 1 (fun z : ℝ × Space => smoothRight P W v z.1 z.2) := by
  have hV1 : ContDiff ℝ 1 (fun z : ℝ × Space => v z.1 z.2) := hV.of_le (by norm_num)
  have hW1 : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2) := hW.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (fun z : ℝ × Space => fderiv ℝ (fun q : ℝ × Space => v q.1 q.2) z ((1 : ℝ), (0 : Space))) :=
    (hV.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgv : ContDiff ℝ 1 (fun z : ℝ × Space => fderiv ℝ (v z.1) z.2) := cont_gradField (hV.of_le (by norm_num))
  have hgW : ContDiff ℝ 1 (fun z : ℝ × Space => fderiv ℝ (W z.1) z.2) := cont_gradField hW
  have hH := contDiff_secondDerivField_one hV
  have hT : ContDiff ℝ 1 (fun z : ℝ × Space => secondDerivTrace (secondDerivField v z.1 z.2)) := by
    unfold secondDerivTrace secondDerivField
    exact ContDiff.sum fun j _ => (hH.clm_apply contDiff_const).clm_apply contDiff_const
  have e : (fun z : ℝ × Space => smoothRight P W v z.1 z.2) = fun z =>
      (1 / P) • fderiv ℝ (fun q : ℝ × Space => v q.1 q.2) z ((1 : ℝ), (0 : Space)) + (1 / 2 : ℝ) • v z.1 z.2
        + (1 / 2 : ℝ) • fderiv ℝ (v z.1) z.2 z.2 - secondDerivTrace (secondDerivField v z.1 z.2)
        + fderiv ℝ (v z.1) z.2 (W z.1 z.2) + fderiv ℝ (W z.1) z.2 (v z.1 z.2) := by
    funext z
    unfold smoothRight
    rw [deriv_time_eq (hV.differentiable (by norm_num)) z.1 z.2]
  rw [e]
  exact (((((hd.const_smul _).add (hV1.const_smul _)).add ((hgv.clm_apply contDiff_snd).const_smul _)).sub hT).add
    (hgv.clm_apply hW1)).add (hgW.clm_apply hV1)

theorem periodLIntegral_gradSmoothRight_lt_top {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C} {w : Space → ℝ}
    {W : ℝ → Space → Space} {w₀ epsSup epsGradSup ratio : ℝ} {v : ℝ → Space → Space}
    (hS : EpsSetting m P b w W w₀ epsSup epsGradSup ratio v) :
    periodLIntegral (fun σ y => matSq (gradField (smoothRight P W v) σ y)) < ⊤ :=
  Internal.SmoothRightGradient.gradField_smoothRight_sq_finite hS.smooth hS.flow_smooth hS.flow_decay

/-- Minus the trace of a second derivative as a continuous linear map. -/
def negTraceMap : (Space →L[ℝ] Space →L[ℝ] Space) →L[ℝ] Space :=
  -∑ j : Fin 3, (ContinuousLinearMap.apply ℝ Space (unitVector j)).comp
    (ContinuousLinearMap.apply ℝ (Space →L[ℝ] Space) (unitVector j))

theorem negTraceMap_apply (H : Space →L[ℝ] Space →L[ℝ] Space) : negTraceMap H = -secondDerivTrace H := by
  simp [negTraceMap, secondDerivTrace]

/-- For a field `f` of class `C³` on `ℝ³`, `|∇Δf|² ≤ 3 ‖negTraceMap‖² ‖∇³f‖²`. -/
theorem columnSq_gradSumSecondPartials_le {f : Space → Space} (hf : ContDiff ℝ 3 f) (y : Space) :
    matSq (fderiv ℝ (fun x => -secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ f x) x)) y)
      ≤ 3 * ‖negTraceMap‖ ^ 2 * ‖iteratedFDeriv ℝ 3 f y‖ ^ 2 := by
  have h2 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := 2) (by norm_num)
  have h1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := h2.fderiv_right (m := 1) (by norm_num)
  have hT : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) y := h1.differentiable (by norm_num) y
  have e : (fun x => -secondDerivTrace (fderiv ℝ (fun x => fderiv ℝ f x) x)) = fun x => negTraceMap (fderiv ℝ (fderiv ℝ f) x) :=
    funext fun x => (negTraceMap_apply _).symm
  have hd : fderiv ℝ (fun x => negTraceMap (fderiv ℝ (fderiv ℝ f) x)) y = negTraceMap.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y) :=
    (negTraceMap.hasFDerivAt.comp y hT.hasFDerivAt).fderiv
  have hn : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y‖ = ‖iteratedFDeriv ℝ 3 f y‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv (f := fderiv ℝ f), norm_iteratedFDeriv_fderiv]
  rw [e, hd]
  refine (matNorm_le _).trans ?_
  have hc : ‖negTraceMap.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y)‖ ≤ ‖negTraceMap‖ * ‖iteratedFDeriv ℝ 3 f y‖ := by
    rw [← hn]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have hc2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  nlinarith [hc2]

theorem periodLIntegral_gradSumSecondPartials_lt_top {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C} {w : Space → ℝ}
    {W : ℝ → Space → Space} {w₀ epsSup epsGradSup ratio : ℝ} {v : ℝ → Space → Space}
    (hS : EpsSetting m P b w W w₀ epsSup epsGradSup ratio v) :
    periodLIntegral (fun σ y => matSq (gradField (negSumSecondPartials v) σ y)) < ⊤ := by
  have h3 := hS.smooth.derivatives_finite 3 (by norm_num)
  have hV3 : ContDiff ℝ 3 (fun z : ℝ × Space => v z.1 z.2) := contDiff_infty.mp hS.smooth.smooth 3
  have hs : ∀ σ, ContDiff ℝ 3 (v σ) := fun σ => hV3.comp (contDiff_const.prodMk contDiff_id)
  set c : ℝ := 3 * ‖negTraceMap‖ ^ 2
  have hc : 0 ≤ c := by positivity
  have hle : periodLIntegral (fun σ y => matSq (gradField (negSumSecondPartials v) σ y)) ≤
      ENNReal.ofReal c * periodLIntegral (fun σ y => ‖iteratedFDeriv ℝ 3 (v σ) y‖ ^ 2) := by
    unfold periodLIntegral
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun σ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have := columnSq_gradSumSecondPartials_le (hs σ) y
    unfold gradField negSumSecondPartials secondDerivField
    linarith
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3)

theorem square_gradSmoothRight {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C} {w : Space → ℝ}
    {W : ℝ → Space → Space} {w₀ epsSup epsGradSup ratio : ℝ} {v : ℝ → Space → Space}
    (hS : EpsSetting m P b w W w₀ epsSup epsGradSup ratio v) :
    AEStronglyMeasurable (fun z : ℝ × Space => gradField (smoothRight P W v) z.1 z.2) volume ∧
      IsTimePeriodic (gradField (smoothRight P W v)) ∧
      periodLIntegral (fun σ y => matSq (gradField (smoothRight P W v) σ y)) < ⊤ :=
  ⟨(continuous_gradField (contDiff_smoothRight (contDiff_infty.mp hS.smooth.smooth 3)
      hS.flow_smooth)).aestronglyMeasurable,
    Breakdown.Coercive.Internal.FieldModes.gradField_periodic (Breakdown.Coercive.Internal.SmoothRightGradient.smoothRight_periodic hS.smooth.periodic hS.flow_periodic),
    periodLIntegral_gradSmoothRight_lt_top hS⟩

theorem square_gradSumSecondPartials {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C} {w : Space → ℝ}
    {W : ℝ → Space → Space} {w₀ epsSup epsGradSup ratio : ℝ} {v : ℝ → Space → Space}
    (hS : EpsSetting m P b w W w₀ epsSup epsGradSup ratio v) :
    AEStronglyMeasurable (fun z : ℝ × Space => gradField (negSumSecondPartials v) z.1 z.2) volume ∧
      IsTimePeriodic (gradField (negSumSecondPartials v)) ∧
      periodLIntegral (fun σ y => matSq (gradField (negSumSecondPartials v) σ y)) < ⊤ := by
  have hH := contDiff_secondDerivField_one (contDiff_infty.mp hS.smooth.smooth 3)
  have hL : ContDiff ℝ 1 (fun z : ℝ × Space => negSumSecondPartials v z.1 z.2) := by
    unfold negSumSecondPartials secondDerivTrace secondDerivField
    exact (ContDiff.sum fun j _ => (hH.clm_apply contDiff_const).clm_apply contDiff_const).neg
  exact ⟨(continuous_gradField hL).aestronglyMeasurable,
    Breakdown.Coercive.Internal.FieldModes.gradField_periodic (negSumSecondPartialsOfField_periodic hS.smooth.periodic), periodLIntegral_gradSumSecondPartials_lt_top hS⟩

end SmoothEpsInternal

end Coercive

end Breakdown
