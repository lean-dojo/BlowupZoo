/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.Defs
public import NavierStokes.Unforced.FracCell.StatementDefs
public import NavierStokes.Unforced.FracCell.GivenToolkit
public import NavierStokes.Unforced.FracCell.GivenAuxActuatorOpen
public import NavierStokes.Unforced.FracCell.GivenProfileSmoothModes

/-!
# A chart field is `C¹` with locally Lipschitz gradient, divergence free and symmetric

## Motivation

The given profile and several auxiliary fields of the cell system are finite combinations
of chart fields `fieldOf P D β`. Their qualitative clauses reduce to the same facts for one
chart field. This module proves these facts. It serves the analogue with fractional
dissipation (question `unforced`), in the step from the cell system to the cell certificate.

## The idea

A chart field is the sum of its angular modes `modeFieldOf P D β n`. Each mode is `C¹`: off
the origin and off the axis by the smoothness of the chart, at the origin and on the axis by
the vanishing orders that valid field data impose. The gradient of each mode is locally
Lipschitz, so on a closed ball it is Lipschitz, and finite sums keep this. For the
divergence, at a generic point the divergence of a mode is
`Re (decay · phase · reducedDivergence) / |y|`. For a mode `n ≠ 0` the third component of
the reduced field is defined so that `reducedDivergence` vanishes identically; for `n = 0`
the field comes from a stream function, and it vanishes off the break points. So the
divergence is zero almost everywhere, and by continuity everywhere. The symmetries hold
almost everywhere by `NavierStokes.Unforced.FracCell.GivenToolkit`.

## Main results

All statements assume valid chart parameters `P` and field data `D` of order one.

* **all** `Breakdown.FracInternal.fieldOf_contDiff`: `fieldOf P D β` is `C¹`.
* **all** `Breakdown.FracInternal.fieldOf_fderiv_slopeOn`: for every `R` the gradient of the
  field is Lipschitz on the closed ball of radius `R` about the origin.
* **all** `Breakdown.FracInternal.fieldOf_divergence_ae`,
  `Breakdown.FracInternal.fieldOf_divergence`: the divergence of the field is zero almost
  everywhere, and at every point.
* **all** `Breakdown.FracInternal.fieldOf_turn`, `Breakdown.FracInternal.fieldOf_mirror`: for
  almost every `y`, `fieldOf P D β (turnStep P.m y) = turnStep P.m (fieldOf P D β y)` and
  `fieldOf P D β (mirror y) = mirror (fieldOf P D β y)`.

The module has 5 private lemmas.

## Relations

The module uses the results on one mode of
`NavierStokes.Unforced.FracCell.GivenProfileSmoothModes` and
`NavierStokes.Unforced.FracCell.GivenAuxActuatorOpen`, and
`Breakdown.FracInternal.ae_generic`, `Breakdown.FracInternal.divergenceAt_eq_zero_of_ae`,
`Breakdown.FracInternal.fieldOf_turn_ae`, `Breakdown.FracInternal.fieldOf_mirror_ae` of
`NavierStokes.Unforced.FracCell.GivenToolkit`. It is imported by 7 modules, among them
`NavierStokes.Unforced.FracCell.GivenProfileSmooth`,
`NavierStokes.Unforced.FracCell.GivenProfileBoundsFieldParts` and
`NavierStokes.Unforced.FracCell.GivenProfilePowerFieldParts`.

## What stays open

Nothing: the statements hold for all valid chart parameters and field data of order one.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace FracInternal

open CellCert.GivenFields SteadyCert

private theorem modeFieldOf_contDiff_all {P : ChartParams} {D : FieldData} (hP : IsChartParams P)
    (hD : IsFieldData P 1 D) (β : ℝ) (n : ℤ) (hn : n ∈ D.modes) : ContDiff ℝ 1 (modeFieldOf P D β n) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases h0 : n = 0
  · subst h0
    by_cases hy : y = 0
    · subst hy
      exact modeFieldOf_contDiffAt_origin_mean P hP hD β hn
    · have hph : modePhase P 0 β = fun _ => 1 := by
        funext z
        simp [modePhase]
      refine modeFieldOf_contDiffAt_of P hP D β 0 (reducedField_mean_contDiff P hP hD β hn) y hy ?_
      rw [hph]
      exact contDiffAt_const
  · by_cases hy : y = 0
    · subst hy
      exact modeFieldOf_contDiffAt_origin_wave P hP hD β n hn h0
    exact modeFieldOf_contDiffAt_axis_of P hP hD β n hn h0 y hy

theorem fieldOf_contDiff {P : CellCert.GivenFields.ChartParams} {D : CellCert.GivenFields.FieldData}
    (hP : IsChartParams P) (hD : IsFieldData P 1 D) (β : ℝ) : ContDiff ℝ 1 (fieldOf P D β) := by
  rw [CellCert.GivenFields.field_modes]
  exact ContDiff.sum fun n hn => (modeFieldOf_contDiff_all hP hD β n hn).const_smul (1 : ℝ)

theorem fieldOf_fderiv_slopeOn {P : CellCert.GivenFields.ChartParams} {D : CellCert.GivenFields.FieldData}
    (hP : IsChartParams P) (hD : IsFieldData P 1 D) (β : ℝ) :
    ∀ R : ℝ, ∃ C : NNReal, LipschitzOnWith C (fderiv ℝ (fieldOf P D β)) (Metric.closedBall 0 R) := by
  have hdiff : ∀ n ∈ D.modes, Differentiable ℝ (modeFieldOf P D β n) := fun n hn =>
    (modeFieldOf_contDiff_all hP hD β n hn).differentiable (by norm_num)
  have hloc : ∀ n ∈ D.modes, LocallyLipschitz (fderiv ℝ (modeFieldOf P D β n)) := by
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      exact modeFieldOf_fderiv_locallySlope_mean hP hD β hn
    · exact modeFieldOf_fderiv_locallySlope_wave hP hD β n hn h0
  have hmode : ∀ n ∈ D.modes, ∀ R : ℝ, ∃ C : NNReal,
      LipschitzOnWith C (fderiv ℝ (modeFieldOf P D β n)) (Metric.closedBall 0 R) := fun n hn R =>
    (hloc n hn).locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R)
  have hsum := slopeOn_finset_sum D.modes (fun _ => (1 : ℝ))
    (fun n => fderiv ℝ (modeFieldOf P D β n)) hmode
  have heq : fderiv ℝ (fieldOf P D β) = fun z => ∑ n ∈ D.modes, (1 : ℝ) • fderiv ℝ (modeFieldOf P D β n) z := by
    rw [CellCert.GivenFields.field_modes]
    exact fderiv_finset_sum_smul D.modes (fun _ => (1 : ℝ)) (fun n => modeFieldOf P D β n) hdiff
  rw [heq]
  exact hsum

private theorem divergenceAt_sum_of {s : Finset ℤ} {f : ℤ → Space → Space} {y : Space}
    (hf : ∀ n ∈ s, DifferentiableAt ℝ (f n) y) :
    divergenceAt (fun z => ∑ n ∈ s, f n z) y = ∑ n ∈ s, divergenceAt (f n) y := by
  unfold divergenceAt
  rw [fderiv_fun_sum hf, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem fieldOf_divergence_ae {P : CellCert.GivenFields.ChartParams} {D : CellCert.GivenFields.FieldData}
    (hP : IsChartParams P) (_hD : IsFieldData P 1 D) (β : ℝ) :
    ∀ᵐ y ∂volume, divergenceAt (fieldOf P D β) y = 0 := by
  have hS : ∀ S : Spline, ∀ᵐ y ∂(volume : Measure Space),
      chartT P y ∉ S.mesh.tBreaks ∧ |heightRatio y| ∉ S.mesh.xBreaks :=
    fun S => (ae_generic P hP.L0_pos S.mesh.tBreaks S.mesh.xBreaks).mono
      fun y h => ⟨h.2.2.2.1, h.2.2.2.2⟩
  have hall : ∀ᵐ y ∂(volume : Measure Space), ∀ n ∈ D.modes,
      ∀ S ∈ [(D.amp n).radialAmp, (D.amp n).polarAmp, (D.amp n).streamAmp, (D.amp n).swirlAmp],
        chartT P y ∉ S.mesh.tBreaks ∧ |heightRatio y| ∉ S.mesh.xBreaks := by
    rw [Filter.eventually_all_finset]
    intro n _
    filter_upwards [hS (D.amp n).radialAmp, hS (D.amp n).polarAmp, hS (D.amp n).streamAmp,
      hS (D.amp n).swirlAmp] with y h1 h2 h3 h4
    intro S hS'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'
    rcases hS' with rfl | rfl | rfl | rfl <;> assumption
  filter_upwards [ae_generic P hP.L0_pos [] [], hall] with y h0 hg
  have hy1 : y 1 ≠ 0 := h0.2.1
  have hy0 : y ≠ 0 := fun h => hy1 (by simp [h])
  have hx0 : heightRatio y ≠ 0 := div_ne_zero h0.2.2.1 (norm_ne_zero_iff.2 hy0)
  have hR : ∀ n ∈ D.modes, ∀ k : Fin 3, DifferentiableAt ℝ (fun q : ℝ × ℝ => reducedField P D n β q.1 q.2 k)
      ((chartT P y, heightRatio y) : ℝ × ℝ) :=
    fun n hn k => reducedField_differentiableAt_generic P hP D n β hx0 (hg n hn) k
  have hmode : ∀ n ∈ D.modes, divergenceAt (modeFieldOf P D β n) y = 0 := by
    intro n hn
    rw [modeFieldOf_divergence_eq hP D β n hy1 (hR n hn)]
    by_cases h0' : n = 0
    · subst h0'
      have hs := hg 0 hn (D.amp 0).streamAmp (by simp)
      rw [reducedDivergence_mean_eq_zero P D β hx0 hs.1 hs.2]
      simp
    · rw [wave_div_zero P hP.m_pos.ne' D n h0']
      simp
  have heq : fieldOf P D β = fun z => ∑ n ∈ D.modes, modeFieldOf P D β n z := by
    rw [CellCert.GivenFields.field_modes]
    simp
  rw [heq, divergenceAt_sum_of (fun n hn => modeFieldOf_differentiableAt_of hP D β n hy1 (hR n hn))]
  exact Finset.sum_eq_zero hmode

theorem fieldOf_divergence {P : CellCert.GivenFields.ChartParams} {D : CellCert.GivenFields.FieldData}
    (hP : IsChartParams P) (hD : IsFieldData P 1 D) (β : ℝ) : ∀ y, divergenceAt (fieldOf P D β) y = 0 :=
  divergenceAt_eq_zero_of_ae (fieldOf_contDiff hP hD β) (fieldOf_divergence_ae hP hD β)

theorem fieldOf_turn {P : CellCert.GivenFields.ChartParams} {D : CellCert.GivenFields.FieldData}
    (hP : IsChartParams P) (_hD : IsFieldData P 1 D) (β : ℝ) :
    ∀ᵐ y ∂volume, fieldOf P D β (turnStep P.m y) = turnStep P.m (fieldOf P D β y) :=
  fieldOf_turn_ae P D β hP.m_pos.ne'

theorem fieldOf_mirror {P : CellCert.GivenFields.ChartParams} {D : CellCert.GivenFields.FieldData}
    (_hP : IsChartParams P) (_hD : IsFieldData P 1 D) (β : ℝ) :
    ∀ᵐ y ∂volume, fieldOf P D β (mirror y) = mirror (fieldOf P D β y) :=
  fieldOf_mirror_ae P D β

end FracInternal

end Breakdown
