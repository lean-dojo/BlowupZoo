/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDensityModesWeak

/-!
# The density of the form is integrable on the solid of a cell

## Motivation

The integral of the density of the form over a cell is rewritten in cylindrical coordinates and
in angular modes. For this the density must be integrable on the solid of the cell. This module
proves it, up to the integrability of the coupling term `jForm`, which it states as a
proposition. It serves the analogue with fractional dissipation (question `unforced`).

## The idea

The density at a point is a sum of the squares `|H|²`, `|∇ curl|²`, `|curl G|²` and `|G|²` with
bounded coefficients, of the coupling term `jForm` with the model fields, and of the pairings
`κ_i ⟨G, modelActuatorGrad_i⟩`. For a field of second order `|G|²` and `|H|²` are integrable.
The other squares are bounded by them: `|curl M|² ≤ 2 entrySq M` and
`curlGradSq H ≤ 2 fullSecondSq H`. A pairing of two matrix fields is bounded by the sum of their
squares, `|⟨G, A⟩| ≤ entrySq G + entrySq A`, and the model actuator gradients and the model pin
fields are square integrable by `IsFormData`. The coupling term is treated in the next module.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.densityIntegrable_of`: `JFormIntegrableStatement`
  implies `DensityIntegrableStatement`: for `1 < α < 5/4`, form data `c`, a cell box `K` and an
  admissible tuple `x`, the density `localDensity c α x` is integrable on `K.solid`, and so is
  `⟨G, modelPinField_i⟩` for each `i`.
* **definition** `Breakdown.CellCert.CellAnalysis.JFormIntegrableStatement`: for the same data,
  `y ↦ jForm (c.modelStrain y) (c.modelCurlGrad y) (G y) (v y)` is integrable on `K.solid`.
* **general lemma** `Breakdown.CellCert.curlOf_sq_le` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.Core`), `Breakdown.CellCert.curlGrad_le` (in
  `NavierStokes.Unforced.FracCell.Defs`): `‖curlOf M‖² ≤ 2 entrySq M` and `curlGradSq H ≤ 2
  fullSecondSq H`.
* **general lemma** `Breakdown.SteadyCert.entryInner_int` (in
  `NavierStokes.Unforced.FracCert.DefsLemmas`): `|entryInner G A| ≤ entrySq G + entrySq A`, and the
  pairing of two measurable matrix fields with integrable `entrySq` is integrable.
* **general lemma** `Breakdown.FracInternal.CellDensityModesBound.cont_curl`,
  `Breakdown.FracInternal.CellDensityModesBound.cont_curlGrad`, `Breakdown.CellCert.nonneg_curlGrad`
  (in `NavierStokes.Unforced.FracCell.Defs`): the inequality for the curl in coordinates, the
  continuity of `‖curlOf M‖²` and of `curlGradSq`, and `0 ≤ curlGradSq H`.

Two further lemmas are not listed.

## Relations

The statement `Breakdown.CellCert.CellAnalysis.DensityIntegrableStatement` is in
`NavierStokes.Unforced.FracCell.CellDensityModesParts`. The module imports
`NavierStokes.Unforced.FracCell.CellDensityModesWeak`. The theorem is used by
`NavierStokes.Unforced.FracCell.CellDensityModes`, and the proposition on `jForm` is proved in
`NavierStokes.Unforced.FracCell.CellDensityModesCoupling`.

## What stays open

`JFormIntegrableStatement` is a hypothesis here. It is proved in
`NavierStokes.Unforced.FracCell.CellDensityModesCoupling`
(`Breakdown.CellCert.CellAnalysis.jFormIntegrable`).
-/

@[expose] public section

open MeasureTheory Real

noncomputable section

namespace Breakdown.FracInternal.CellDensityModesBound

open SteadyCert CellCert CellCert.CellAnalysis FracInternal.CellDensityModesMirror Assembly

theorem cont_curl : Continuous (fun M : Space →L[ℝ] Space => ‖curlOf M‖ ^ 2) := by
  unfold curlOf entry; fun_prop

theorem cont_curlGrad : Continuous (fun H : Space →L[ℝ] Space →L[ℝ] Space => curlGradSq H) := by
  unfold curlGradSq; fun_prop



end Breakdown.FracInternal.CellDensityModesBound

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly FracInternal.CellDensityModesBound

def JFormIntegrableStatement : Prop :=
  ∀ (α : ℝ), 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (c : FracCellData k N), IsFormData α c →
    ∀ (K : CellBox), IsCellBox K → ∀ x : FieldTuple k, IsAdmissible c x →
      IntegrableOn (fun y => jForm (c.modelStrain y) (c.modelCurlGrad y) (x.2.1 y) (x.1 y)) K.solid

theorem densityIntegrable_of (hj : JFormIntegrableStatement) : DensityIntegrableStatement := by
  intro α hα₁ hα₂ k N c hc K hK _ _ _ x hx
  have hs := hx.1
  have hE : Integrable (fun y => entrySq (x.2.1 y)) := hs.gradient_two
  have hF : Integrable (fun y => CellCert.fullSecondSq (x.2.2.1 y)) := hs.second_two
  have hC : Integrable (fun y => curlGradSq (x.2.2.1 y)) := by
    refine (hF.const_mul 2).mono' (cont_curlGrad.comp_aestronglyMeasurable hs.measurable_second)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nonneg_curlGrad _)]
    exact curlGrad_le _
  have hV : Integrable (fun y => ‖curlOf (x.2.1 y)‖ ^ 2) := by
    refine (hE.const_mul 2).mono' (cont_curl.comp_aestronglyMeasurable hs.measurable_gradient)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact curlOf_sq_le _
  have hW : Integrable (fun y => (c.curlWeight - c.coercivity * c.weight y) * entrySq (x.2.1 y)) := by
    refine hE.bdd_mul (c := |c.curlWeight| + |c.coercivity| * (|c.weightMin| + |c.weightMax|))
      ((measurable_const.sub (measurable_const.mul hc.base.weight_measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    have h1 := hc.base.weight_lower y
    have h2 := hc.base.weight_upper y
    have h3 : |c.weight y| ≤ |c.weightMin| + |c.weightMax| := by
      rw [abs_le]; constructor <;> cases abs_cases c.weightMin <;> cases abs_cases c.weightMax <;> linarith
    rw [Real.norm_eq_abs]
    calc |c.curlWeight - c.coercivity * c.weight y| ≤ |c.curlWeight| + |c.coercivity * c.weight y| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; gcongr
  have hAct : Integrable (fun y => ∑ i, x.2.2.2.1 i * entryInner (x.2.1 y) (c.modelActuatorGrad i y)) :=
    integrable_finsetSum _ fun i _ => (SteadyCert.entryInner_int hs.measurable_gradient (hc.modelActuatorGrad_data i).1
      hE (hc.modelActuatorGrad_data i).2.1).const_mul _
  refine ⟨?_, fun i => (SteadyCert.entryInner_int hs.measurable_gradient (hc.modelPin_data i).1 hE
    (hc.modelPin_data i).2.1).integrableOn⟩
  have hJ := hj α hα₁ hα₂ c hc K hK x hx
  unfold CellSplit.localDensity
  exact (((((hF.const_mul _).add (hC.const_mul _)).add ((hV.const_mul _).add hW)).integrableOn).add hJ).add
    hAct.integrableOn

end Breakdown.CellCert.CellAnalysis
