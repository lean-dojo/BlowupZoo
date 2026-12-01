/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.GivenProfileDefs
public import NavierStokes.Unforced.FracCell.GivenProfileBoundsFieldParts
public import NavierStokes.Unforced.FracCell.FieldJointSmooth
import PDE.Analysis.Scalar.Powers

/-!
# Decay of a chart field and of its derivative in the phase, uniform in the phase

## Motivation

The given profile is a finite sum of chart fields `fieldOf P F β`, taken at a phase `β` that
depends on the parameter. The decay clauses of the certificate need bounds for one chart
field that are uniform for `β` in a bounded set, and the tangent fields need the same for the
derivative in `β`. This module proves both. It serves the analogue with fractional
dissipation (question `unforced`), in the step from the cell system to the cell certificate
(the clauses on the given profile).

## The idea

Split space into a ball and its complement. Far from the origin the module
`NavierStokes.Unforced.FracCell.GivenProfileBoundsFieldParts` gives
`|f| ≤ C |y|⁻¹`, `|∇f| ≤ C |y|⁻²` and a Lipschitz constant `C |y|⁻³` for `∇f` on unit balls,
uniformly in `|β| ≤ B`. On the ball, `f` and `∇f` are continuous jointly in `(β, y)`, so they
are bounded on the compact set `|β| ≤ B`, `|y| ≤ R`, and `∇f` is Lipschitz there with one
constant for all these `β`. Comparing `|y|^(-k)` with `(1 + |y|)^(-k)` on the two regions
gives bounds of the form `C (1 + |y|)^(-k)` everywhere. The divergence of `f` vanishes almost
everywhere and is continuous, so it vanishes everywhere. The derivative in `β` is treated in
the same way; it is divergence free because `f` is divergence free for every `β` and is
jointly smooth at almost every point.

## Main results

* **all** `Breakdown.FracCellInternal.fieldOf_decay`: for valid chart parameters `P`, field
  data `F` with `IsFieldData P 1 F` and every `B` there is `C` such that for all `|β| ≤ B`
  the field `fieldOf P F β` is `C¹` and for all `y`: `‖f y‖ ≤ C (1 + ‖y‖)⁻¹`,
  `‖fderiv ℝ f y‖ ≤ C (1 + ‖y‖)⁻²`, and `fderiv ℝ f` is Lipschitz on the open unit ball
  about `y` with constant `C (1 + ‖y‖)⁻³`.
* **all** `Breakdown.FracCellInternal.fieldOf_divergence`: under the same hypotheses on `P`
  and `F`, `divergenceAt (fieldOf P F β) y = 0` for all `β` and `y`.
* **all** `Breakdown.FracCellInternal.fieldOf_phaseDeriv_regular`: the field
  `y ↦ deriv (fun β => fieldOf P F β y) β₀` is `C¹`, has divergence zero at every point,
  and is bounded by `C (1 + ‖y‖)⁻¹`, its derivative by `C (1 + ‖y‖)⁻²`.

The module has 9 private lemmas, among them the comparison of the weights near and far.

## Relations

The module uses the far bounds, the joint continuity and the uniform Lipschitz bound of
`NavierStokes.Unforced.FracCell.GivenProfileBoundsFieldParts`, and the joint smoothness of
`NavierStokes.Unforced.FracCell.FieldJointSmooth`. Its results are used by
`NavierStokes.Unforced.FracCell.GivenProfileBounds`,
`NavierStokes.Unforced.FracCell.GivenProfileDriftSt`,
`NavierStokes.Unforced.FracCell.GivenAuxInverseSquare` and
`NavierStokes.Unforced.FracCell.SystemBridgeSumWeights`.

## What stays open

Nothing: the statements hold for all valid chart parameters and all field data of order one
(`IsFieldData P 1 F`), as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace FracCellInternal

open CellCert.GivenFields

private theorem fieldOf_contDiff_one (P : ChartParams) (hP : IsChartParams P) (F : FieldData)
    (hF : IsFieldData P 1 F) (β : ℝ) : ContDiff ℝ 1 (fieldOf P F β) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fieldOf_differentiable P hP F hF β, ?_⟩
  have h := (fieldOf_fderiv_joint_continuous P hP F hF).comp
    (continuous_const.prodMk continuous_id : Continuous fun y : Space => ((β, y) : ℝ × Space))
  exact h

private theorem fieldOf_near_bounds (P : ChartParams) (hP : IsChartParams P) (F : FieldData)
    (hF : IsFieldData P 1 F) (B R : ℝ) :
    ∃ C : ℝ, ∀ β : ℝ, |β| ≤ B → ∀ y : Space, ‖y‖ ≤ R →
      ‖fieldOf P F β y‖ ≤ C ∧ ‖fderiv ℝ (fieldOf P F β) y‖ ≤ C ∧
        LipschitzOnWith (Real.toNNReal C) (fderiv ℝ (fieldOf P F β)) (Metric.ball y 1) := by
  have hS : IsCompact (Set.Icc (-B) B ×ˢ Metric.closedBall (0 : Space) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C1, h1⟩ := hS.exists_bound_of_continuousOn (fieldOf_joint_continuous P hP F hF).continuousOn
  obtain ⟨C2, h2⟩ :=
    hS.exists_bound_of_continuousOn (fieldOf_fderiv_joint_continuous P hP F hF).continuousOn
  obtain ⟨K, hK⟩ := fieldOf_fderiv_slope_uniform P hP F hF B (R + 1)
  refine ⟨max (max C1 C2) (K : ℝ), fun β hβ y hy => ?_⟩
  have hq : ((β, y) : ℝ × Space) ∈ Set.Icc (-B) B ×ˢ Metric.closedBall (0 : Space) R := by
    refine ⟨abs_le.mp hβ, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hy
  refine ⟨((h1 _ hq).trans (le_max_left C1 C2)).trans (le_max_left _ _),
    ((h2 _ hq).trans (le_max_right C1 C2)).trans (le_max_left _ _), ?_⟩
  have hsub : Metric.ball y 1 ⊆ Metric.closedBall (0 : Space) (R + 1) := by
    intro z hz
    rw [Metric.mem_ball] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have := norm_le_norm_add_norm_sub' z y
    rw [dist_eq_norm] at hz
    linarith
  refine ((hK β hβ).mono hsub).weaken ?_
  calc K = Real.toNNReal (K : ℝ) := (Real.toNNReal_coe).symm
    _ ≤ Real.toNNReal (max (max C1 C2) (K : ℝ)) := Real.toNNReal_le_toNNReal (le_max_right _ _)

theorem fieldOf_decay (P : ChartParams) (hP : IsChartParams P) (F : FieldData)
    (hF : IsFieldData P 1 F) (B : ℝ) :
    ∃ C : ℝ, ∀ β : ℝ, |β| ≤ B → ContDiff ℝ 1 (fieldOf P F β) ∧ ∀ y : Space,
      ‖fieldOf P F β y‖ ≤ C * (1 + ‖y‖) ^ (-(1 : ℝ)) ∧
        ‖fderiv ℝ (fieldOf P F β) y‖ ≤ C * (1 + ‖y‖) ^ (-(2 : ℝ)) ∧
          LipschitzOnWith (Real.toNNReal (C * (1 + ‖y‖) ^ (-(3 : ℝ))))
            (fderiv ℝ (fieldOf P F β)) (Metric.ball y 1) := by
  obtain ⟨R0, Cf, hfar⟩ := fieldOf_far_bounds P hP F hF B
  obtain ⟨Cn, hnear⟩ := fieldOf_near_bounds P hP F hF B (max R0 1)
  have hR1 : 1 ≤ max R0 1 := le_max_right _ _
  refine ⟨|Cn| * (1 + max R0 1) ^ (3 : ℝ) + |Cf| * (2 : ℝ) ^ (3 : ℝ), fun β hβ =>
    ⟨fieldOf_contDiff_one P hP F hF β, fun y => ?_⟩⟩
  rcases le_total ‖y‖ (max R0 1) with h | h
  · obtain ⟨a1, a2, a3⟩ := hnear β hβ y h
    refine ⟨a1.trans (le_abs_add_abs_mul_rpow_neg (by norm_num) (by norm_num) (norm_nonneg y) h Cn Cf),
      a2.trans (le_abs_add_abs_mul_rpow_neg (by norm_num) (by norm_num) (norm_nonneg y) h Cn Cf),
      a3.weaken (Real.toNNReal_le_toNNReal
        (le_abs_add_abs_mul_rpow_neg (by norm_num) (by norm_num) (norm_nonneg y) h Cn Cf))⟩
  · obtain ⟨a1, a2, a3⟩ := hfar β hβ y ((le_max_left _ _).trans h)
    refine ⟨a1.trans (mul_rpow_neg_le_add_mul_rpow (by norm_num) (by norm_num) hR1 h Cn Cf),
      a2.trans (mul_rpow_neg_le_add_mul_rpow (by norm_num) (by norm_num) hR1 h Cn Cf),
      a3.weaken (Real.toNNReal_le_toNNReal
        (mul_rpow_neg_le_add_mul_rpow (by norm_num) (by norm_num) hR1 h Cn Cf))⟩

theorem fieldOf_divergence (P : ChartParams) (hP : IsChartParams P) (F : FieldData)
    (hF : IsFieldData P 1 F) (β : ℝ) (y : Space) : divergenceAt (fieldOf P F β) y = 0 :=
  Breakdown.FracInternal.divergenceAt_eq_zero_of_ae (fieldOf_contDiff_one P hP F hF β) (fieldOf_div_ae P hP F hF β) y

private theorem fieldOf_joint_contDiffAt_ae (P : ChartParams) (hP : IsChartParams P) (F : FieldData)
    (β₀ : ℝ) :
    ∀ᵐ y ∂(volume : Measure Space),
      ContDiffAt ℝ 2 (fun q : ℝ × Space => fieldOf P F q.1 q.2) ((β₀, y) : ℝ × Space) := by
  have hS : ∀ S : Spline, ∀ᵐ y ∂(volume : Measure Space),
      chartT P y ∉ S.mesh.tBreaks ∧ |heightRatio y| ∉ S.mesh.xBreaks :=
    fun S => (FracInternal.ae_generic P hP.L0_pos S.mesh.tBreaks S.mesh.xBreaks).mono
      fun y h => ⟨h.2.2.2.1, h.2.2.2.2⟩
  have hall : ∀ᵐ y ∂(volume : Measure Space), ∀ n ∈ F.modes,
      ∀ S ∈ [(F.amp n).radialAmp, (F.amp n).polarAmp, (F.amp n).streamAmp, (F.amp n).swirlAmp],
        chartT P y ∉ S.mesh.tBreaks ∧ |heightRatio y| ∉ S.mesh.xBreaks := by
    rw [Filter.eventually_all_finset]
    intro n _
    filter_upwards [hS (F.amp n).radialAmp, hS (F.amp n).polarAmp, hS (F.amp n).streamAmp,
      hS (F.amp n).swirlAmp] with y h1 h2 h3 h4
    intro S hS'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
    rcases hS' with rfl | rfl | rfl | rfl <;> assumption
  filter_upwards [FracInternal.ae_generic P hP.L0_pos [] [], hall] with y h0 hg
  have hy0 : y ≠ 0 := fun h => h0.2.1 (by simp [h])
  have hx0 : heightRatio y ≠ 0 := by
    unfold heightRatio
    exact div_ne_zero h0.2.2.1 (norm_ne_zero_iff.2 hy0)
  exact (FracInternal.FieldJoint.joint_fieldOf P hP F hy0 h0.2.1 hx0 hg β₀).of_le
    (WithTop.coe_le_coe.2 le_top)

private theorem phaseDeriv_div_of_smooth (P : ChartParams) (hP : IsChartParams P) (F : FieldData)
    (hF : IsFieldData P 1 F) (β₀ : ℝ) (y : Space)
    (hC : ContDiffAt ℝ 2 (fun q : ℝ × Space => fieldOf P F q.1 q.2) ((β₀, y) : ℝ × Space)) :
    divergenceAt (fun y => deriv (fun β => fieldOf P F β y) β₀) y = 0 := by
  set G : ℝ × Space → Space := fun q => fieldOf P F q.1 q.2 with hG
  have hdiff : ∀ᶠ q in nhds ((β₀, y) : ℝ × Space), DifferentiableAt ℝ G q :=
    (hC.eventually (by simp)).mono fun q hq => hq.differentiableAt (by norm_num)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ G) (β₀, y) :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsym := hC.isSymmSndFDerivAt (by simp)
  have hsl : ∀ b : ℝ, HasFDerivAt (fun y' : Space => ((b, y') : ℝ × Space))
      ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) y := fun b =>
    (hasFDerivAt_const b y).prodMk (hasFDerivAt_id y)
  have hbl : ∀ z : Space,
      HasDerivAt (fun b : ℝ => ((b, z) : ℝ × Space)) ((1 : ℝ), (0 : Space)) β₀ :=
    fun z => (hasDerivAt_id' β₀).prodMk (hasDerivAt_const β₀ z)
  have hty : Filter.Tendsto (fun y' : Space => ((β₀, y') : ℝ × Space)) (nhds y) (nhds (β₀, y)) :=
    (hsl β₀).continuousAt.tendsto
  have htb : Filter.Tendsto (fun b : ℝ => ((b, y) : ℝ × Space)) (nhds β₀) (nhds (β₀, y)) :=
    (hbl y).continuousAt.tendsto
  have hgeq : (fun y' => deriv (fun β => fieldOf P F β y') β₀) =ᶠ[nhds y]
      fun y' => fderiv ℝ G (β₀, y') ((1 : ℝ), (0 : Space)) := by
    filter_upwards [hty.eventually hdiff] with y' hy'
    exact (hy'.hasFDerivAt.comp_hasDerivAt β₀ (hbl y')).deriv
  have hfd : ∀ v : Space, fderiv ℝ (fun y' => deriv (fun β => fieldOf P F β y') β₀) y v =
      fderiv ℝ (fderiv ℝ G) (β₀, y) ((0 : ℝ), v) ((1 : ℝ), (0 : Space)) := by
    intro v
    rw [hgeq.fderiv_eq]
    have h1 : HasFDerivAt (fun y' : Space => fderiv ℝ G (β₀, y') ((1 : ℝ), (0 : Space))) _ y :=
      (hD2.hasFDerivAt.comp y (hsl β₀)).clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : Space)) y)
    rw [h1.fderiv]
    simp
  set Λ : ((ℝ × Space) →L[ℝ] Space) →L[ℝ] ℝ := ∑ i : Fin 3,
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ Space ((0 : ℝ), unitVector i)) with hΛ
  have hΛa : ∀ L : (ℝ × Space) →L[ℝ] Space, Λ L = ∑ i : Fin 3, (L ((0 : ℝ), unitVector i)) i := by
    intro L
    simp [hΛ]
  have hzero : (fun b : ℝ => Λ (fderiv ℝ G (b, y))) =ᶠ[nhds β₀] fun _ => (0 : ℝ) := by
    filter_upwards [htb.eventually hdiff] with b hb
    have h2 : fderiv ℝ (fieldOf P F b) y =
        (fderiv ℝ G (b, y)).comp ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) :=
      (hb.hasFDerivAt.comp y (hsl b)).fderiv
    have hdz := fieldOf_divergence P hP F hF b y
    unfold divergenceAt at hdz
    rw [h2] at hdz
    rw [hΛa]
    simpa using hdz
  have hder : HasDerivAt (fun b : ℝ => Λ (fderiv ℝ G (b, y)))
      (Λ (fderiv ℝ (fderiv ℝ G) (β₀, y) ((1 : ℝ), (0 : Space)))) β₀ :=
    Λ.hasFDerivAt.comp_hasDerivAt β₀ (hD2.hasFDerivAt.comp_hasDerivAt β₀ (hbl y))
  have hval : Λ (fderiv ℝ (fderiv ℝ G) (β₀, y) ((1 : ℝ), (0 : Space))) = 0 := by
    rw [← hder.deriv, hzero.deriv_eq]
    simp
  rw [hΛa] at hval
  unfold divergenceAt
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hval
  rw [hfd, hsym ((0 : ℝ), unitVector i) ((1 : ℝ), (0 : Space))]

theorem fieldOf_phaseDeriv_regular (P : ChartParams) (hP : IsChartParams P) (F : FieldData)
    (hF : IsFieldData P 1 F) (β₀ : ℝ) :
    ContDiff ℝ 1 (fun y => deriv (fun β => fieldOf P F β y) β₀) ∧
      (∀ y, divergenceAt (fun y => deriv (fun β => fieldOf P F β y) β₀) y = 0) ∧
        ∃ C : ℝ, ∀ y, ‖deriv (fun β => fieldOf P F β y) β₀‖ ≤ C * (1 + ‖y‖)⁻¹ ∧
          ‖fderiv ℝ (fun y => deriv (fun β => fieldOf P F β y) β₀) y‖ ≤ C * (1 + ‖y‖) ^ (-2 : ℝ) := by
  have hc := phaseDeriv_contDiff P hP F hF β₀
  refine ⟨hc, Breakdown.FracInternal.divergenceAt_eq_zero_of_ae hc ?_, ?_⟩
  · filter_upwards [fieldOf_joint_contDiffAt_ae P hP F β₀] with y hy
    exact phaseDeriv_div_of_smooth P hP F hF β₀ y hy
  obtain ⟨R0, Cf, hfar⟩ := phaseDeriv_far_bounds P hP F hF β₀
  have hR1 : 1 ≤ max R0 1 := le_max_right _ _
  obtain ⟨C1, h1⟩ := (isCompact_closedBall (0 : Space) (max R0 1)).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  obtain ⟨C2, h2⟩ := (isCompact_closedBall (0 : Space) (max R0 1)).exists_bound_of_continuousOn
    (hc.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨|max C1 C2| * (1 + max R0 1) ^ (3 : ℝ) + |Cf| * (2 : ℝ) ^ (3 : ℝ), fun y => ?_⟩
  have hp : 0 < 1 + ‖y‖ := by positivity
  rw [← Real.rpow_neg_one]
  rcases le_total ‖y‖ (max R0 1) with h | h
  · have hy : y ∈ Metric.closedBall (0 : Space) (max R0 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact h
    exact ⟨((h1 y hy).trans (le_max_left C1 C2)).trans
        (le_abs_add_abs_mul_rpow_neg (by norm_num) (by norm_num) (norm_nonneg y) h (max C1 C2) Cf),
      ((h2 y hy).trans (le_max_right C1 C2)).trans
        (le_abs_add_abs_mul_rpow_neg (by norm_num) (by norm_num) (norm_nonneg y) h (max C1 C2) Cf)⟩
  · obtain ⟨a1, a2⟩ := hfar y ((le_max_left _ _).trans h)
    exact ⟨a1.trans (mul_rpow_neg_le_add_mul_rpow (by norm_num) (by norm_num) hR1 h (max C1 C2) Cf),
      a2.trans (mul_rpow_neg_le_add_mul_rpow (by norm_num) (by norm_num) hR1 h (max C1 C2) Cf)⟩

end FracCellInternal

end Breakdown
