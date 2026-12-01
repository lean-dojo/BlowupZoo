/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.FormNegativeFinite
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.MeasureTheory.Measurability
public import PDE.Analysis.Topology.Series

/-!
# The quantity of one cell, split into resolved modes, charges and the stretch term

For one cell we pass from integrals of positive and negative parts in `[0, ∞]`, summed over all
modes, to real integrals. The identity is `Breakdown.CertCell.Assembly.allocationSplitHolds`: if the
densities are measurable and the four integrals are finite, then
`cellPos - cellNeg - offPos + offNeg` of a cell equals
`resolvedAmount + offChargeAmount + stretchAmount`.
`Breakdown.CertCell.cellResidualFromConditions_of` in
`NavierStokes.Unforced.CertCell.CellLayerResidualClosed` passes it to
`Breakdown.CertCell.Assembly.cellResidual_of_conditions`.

## Motivation

In the cell layer the form on the half plane is given by integrals of positive and negative
parts, with values in `[0, ∞]`, summed over all modes. The calculus on one cell works with
real integrals and with the finitely many modes that the cell resolves. This module makes
the passage for one cell. It serves the coercive clause in the cell layer
(question `unforced`), chain cell.

## The idea

A measurable function whose positive and negative parts have finite integrals is integrable,
and its integral is the difference of the two. Apply this on the rectangle of the cell, with
the weight `r`, to the density of each mode, to the model density of each mode that the cell
does not resolve, and to the mean of the stretch form over the time and the angle. Then
split the sums over the modes: for a resolved mode the density stays; for another mode the
density minus its model density stays. Series in `[0, ∞]` with finite sums may be subtracted
term by term.

## Main results

* **all** `Breakdown.CertCell.Assembly.allocationSplitHolds`: the proposition
  `AllocationSplitHolds`. For cell layer data `D` and a cell calculus entry `R` with
  `AssemblyRegular D R`, `TrueFieldRegular D`, `IsCellMesh D.mesh`, `EntryChargesRegular D R`,
  `CellDensityMeasurable D` and `CellPiecesFinite D R`: for every cell `K` and every tuple
  with `IsCellTuple`, the real number `cellPos - cellNeg - offPos + offNeg` equals
  `resolvedAmount + offChargeAmount + stretchAmount`. The proof does not use the first
  hypothesis.
* **all** `Breakdown.CertCell.Assembly.allocationSplit_of_regular`: the same statement with
  the five other hypotheses as arguments.
* **general lemma** `PDE.Analysis.integrable_of_lintegral_pos_neg_ne_top` (in `PDE.Analysis.MeasureTheory.Integrability`),
  `PDE.Analysis.integral_eq_lintegral_sub_of_ne_top` (in `PDE.Analysis.MeasureTheory.Integral`): the fact
  on positive and negative parts.
* **all** `Breakdown.CertCell.Assembly.Internal.AllocationSplitParts.density_sub_offMode`:
  the density of a mode minus its model density, written with the charges of the mode and
  of the entry.

Four further lemmas are steps of these proofs.

## Relations

`Breakdown.CertCell.Assembly.AllocationSplit` and the three amounts are defined in
`NavierStokes.Unforced.CertCell.AssemblyStatements`; `cellPos`, `cellNeg`, `offPos` and
`offNeg` in `NavierStokes.Unforced.CertCell.CellCalculusStatements`. The result is used by
`NavierStokes.Unforced.CertCell.CellLayerResidualClosed`, as an input of
`Breakdown.CertCell.Assembly.cellResidual_of_conditions`.

The module uses the shared lemmas `PDE.Analysis.toReal_tsum_sub_eq_sum_add_tsum` of
`PDE.Analysis.Topology.Series`.

The module uses the shared lemmas `PDE.Analysis.setIntegral_mean_mul_fst_eq_lintegral_sub` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

The identity is bookkeeping and contains no estimate. Its hypotheses, measurability of the
densities and finiteness of the four integrals, are proved in other modules from the
conditions of a cell system.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

namespace Internal.AllocationSplitParts


/-- The density of the mode `ι` minus its model density, written with the mode charges `mc` and the
entry charges `ec`. That is, `D.labelDensity q v G H ι p` minus `TailBand.offModeDensity` at `p`
equals `(mc.curl + ec.curlCharge) |curl g|² + (s mc.gradient mc.length / 2 + ec.gradCharge) |g|² +
(s mc.gradient / (2 mc.length) + ec.velCharge) |u|² + s mc.product |g| |u|`. Here
`g = labelGrad D.azimuthOrder ι G p`, `u = labelVel D.azimuthOrder ι v p` and `s = ec.stretchConst`.
-/
theorem density_sub_offMode {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (q : Fin k → ℝ)
    (mc : ModeCharges) (ec : TailBand.EntryCharges) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ) :
    D.labelDensity q v G H ι p - TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn
        mc ec D.azimuthOrder ι v G H p
      = (mc.curl ι p + ec.curlCharge p) * Real.sqrt (cnormSq (curlOfGrad (labelGrad D.azimuthOrder ι G p))) ^ 2
        + (ec.stretchConst * mc.gradient ι p * mc.length ι p / 2 + ec.gradCharge p)
          * Real.sqrt (cnormSq (labelGrad D.azimuthOrder ι G p)) ^ 2
        + (ec.stretchConst * mc.gradient ι p * (mc.length ι p)⁻¹ / 2 + ec.velCharge p)
          * Real.sqrt (cnormSq (labelVel D.azimuthOrder ι v p)) ^ 2
        + ec.stretchConst * mc.product ι p
          * (Real.sqrt (cnormSq (labelGrad D.azimuthOrder ι G p)) * Real.sqrt (cnormSq (labelVel D.azimuthOrder ι v p))) := by
  have eD : D.labelDensity q v G H ι p = TailBand.labelQuad (TailBand.modeCoef (D.pieces q) (D.cert.period q)
      (D.bounds q) D.cert.weightFn D.azimuthOrder ι p) D.azimuthOrder ι v G H p :=
    TailBand.modeTerm_eq_labelQuad _ _ _ _ _ _ _ _ _ _
  rw [eD]
  simp only [TailBand.offModeDensity, TailBand.labelQuad, TailBand.PointCoef.quad, TailBand.PointCoef.withStretch]
  ring

end Internal.AllocationSplitParts

open Internal.AllocationSplitParts in
/-- If the cell layer data `D` and the entry `R` satisfy five hypotheses, then `AllocationSplit D R`
holds. The hypotheses are `TrueFieldRegular D`, `IsCellMesh D.mesh`, `EntryChargesRegular D R`,
`CellDensityMeasurable D` and `CellPiecesFinite D R`. The conclusion says that for every cell `K`
and every tuple with `IsCellTuple`, `cellPos - cellNeg - offPos + offNeg` equals
`resolvedAmount + offChargeAmount + stretchAmount`. -/
theorem allocationSplit_of_regular {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    (R : CellCalculusEntry D) (hTF : TrueFieldRegular D) (hM : IsCellMesh D.mesh)
    (hreg : EntryChargesRegular D R) (hDM : CellDensityMeasurable D) (hfin : CellPiecesFinite D R) :
    AllocationSplit D R := by
  intro K q v G H g κ F Pg ht
  obtain ⟨hNf, hOPf, hONf⟩ := hfin K q v G H g κ F Pg ht
  have hPf := ht.pos_finite
  have hv := ht.perturbation
  obtain ⟨hLDm, -⟩ := hDM q ht.param v G H g hv K
  obtain ⟨-, -, hSI, -⟩ := hTF
  have hSIm := hSI q ht.param v G H g hv K
  have hae := rect_ae_le_halfPlane (hM.box_valid K)
  have hμ : volume.restrict (D.mesh.box K).rect ≤ volume.restrict halfPlane := Measure.restrict_mono_ae hae
  have hpos : ∀ᵐ p ∂(volume.restrict (D.mesh.box K).rect), 0 < p.1 :=
    (ae_restrict_iff' (CellCert.CellAnalysis.rect_meas _)).2 (hae.mono fun p h hp => (h hp).1)
  have hst := setIntegral_mean_mul_fst_eq_lintegral_sub hpos
    (fun p τ φ => CoerciveWeak.stretchFormWith D.given D.givenHess v G τ (axialRot φ (planePoint p))) hSIm
    (ne_top_of_lt (lt_of_le_of_lt le_add_self hPf)) (ne_top_of_lt (lt_of_le_of_lt le_add_self hNf))
  have hFm : ∀ ι, AEStronglyMeasurable (fun p => D.labelDensity q v G H ι p * p.1)
      (volume.restrict (D.mesh.box K).rect) := fun ι => (hLDm ι).mul measurable_fst.aestronglyMeasurable
  have hOm : ∀ ι, AEStronglyMeasurable (fun p => TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q)
      D.cert.weightFn (D.charges (some K)) (R.entryCharges K ι) D.azimuthOrder ι v G H p * p.1)
      (volume.restrict (D.mesh.box K).rect) := by
    intro ι
    obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hreg.measurable K ι
    obtain ⟨hLV, hLG, -⟩ := TailBand.aestronglyMeasurable_labelFields hv D.azimuthOrder ι
    have hLV' := hLV.mono_measure hμ
    have hLG' := hLG.mono_measure hμ
    have hcurl : Continuous (fun x : Fin 3 × Fin 3 → ℂ => cnormSq (curlOfGrad x)) := by
      unfold cnormSq curlOfGrad
      fun_prop
    have hgap := aemeasurable_quadratic_form_sqrt (R.entryCharges K ι).stretchConst m4.aemeasurable m1.aemeasurable
      m2.aemeasurable m3.aemeasurable m5.aemeasurable m6.aemeasurable m7.aemeasurable
      (hcurl.comp_aestronglyMeasurable hLG').aemeasurable
      (Breakdown.Coercive.Internal.FieldModes.continuous_cnormSq.comp_aestronglyMeasurable hLG').aemeasurable
      (Breakdown.Coercive.Internal.FieldModes.continuous_cnormSq.comp_aestronglyMeasurable hLV').aemeasurable
    refine (((hLDm ι).sub hgap.aestronglyMeasurable).mul measurable_fst.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun p => ?_)
    have e := density_sub_offMode D q (D.charges (some K)) (R.entryCharges K ι) ι v G H p
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [← e]
    ring
  have ha : (∑' ι : ℤ × ℤ, ∫⁻ p in (D.mesh.box K).rect, ENNReal.ofReal (D.labelDensity q v G H ι p * p.1)) ≠ ⊤ :=
    ne_top_of_lt (lt_of_le_of_lt le_self_add hPf)
  have hb : (∑' ι : ℤ × ℤ, ∫⁻ p in (D.mesh.box K).rect, ENNReal.ofReal (-(D.labelDensity q v G H ι p * p.1))) ≠ ⊤ :=
    ne_top_of_lt (lt_of_le_of_lt le_self_add hNf)
  have hled := toReal_tsum_sub_eq_sum_add_tsum (D.mesh.resolved K)
    (fun ι => ∫⁻ p in (D.mesh.box K).rect, ENNReal.ofReal (D.labelDensity q v G H ι p * p.1))
    (fun ι => ∫⁻ p in (D.mesh.box K).rect, ENNReal.ofReal (-(D.labelDensity q v G H ι p * p.1)))
    (fun ι => if ι ∈ D.mesh.resolved K then 0 else ∫⁻ p in (D.mesh.box K).rect,
      ENNReal.ofReal (TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn
        (D.charges (some K)) (R.entryCharges K ι) D.azimuthOrder ι v G H p * p.1))
    (fun ι => if ι ∈ D.mesh.resolved K then 0 else ∫⁻ p in (D.mesh.box K).rect,
      ENNReal.ofReal (-(TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn
        (D.charges (some K)) (R.entryCharges K ι) D.azimuthOrder ι v G H p * p.1)))
    (fun ι => ∫ p in (D.mesh.box K).rect, D.labelDensity q v G H ι p * p.1)
    (fun ι => if ι ∈ D.mesh.resolved K then 0 else ∫ p in (D.mesh.box K).rect,
      (D.labelDensity q v G H ι p - TailBand.offModeDensity (D.pieces q) (D.cert.period q) (D.bounds q)
        D.cert.weightFn (D.charges (some K)) (R.entryCharges K ι) D.azimuthOrder ι v G H p) * p.1)
    ha hb hOPf.ne hONf.ne
    (fun ι => integral_eq_lintegral_sub_of_ne_top (hFm ι) (ne_top_of_tsum_ne_top ha ι) (ne_top_of_tsum_ne_top hb ι))
    (fun ι hι => ⟨by simp [hι], by simp [hι]⟩)
    (fun ι hι => by
      have hc := ne_top_of_tsum_ne_top hOPf.ne ι
      have hd := ne_top_of_tsum_ne_top hONf.ne ι
      simp only [ite_eq_right hι] at hc hd ⊢
      rw [← integral_eq_lintegral_sub_of_ne_top (hOm ι) hc hd, ← integral_sub
        (integrable_of_lintegral_pos_neg_ne_top (hFm ι) (ne_top_of_tsum_ne_top ha ι) (ne_top_of_tsum_ne_top hb ι))
        (integrable_of_lintegral_pos_neg_ne_top (hOm ι) hc hd)]
      simp only [sub_mul])
  have hpA : (cellPos D K q v G H).toReal
      = (∑' ι : ℤ × ℤ, ∫⁻ p in (D.mesh.box K).rect, ENNReal.ofReal (D.labelDensity q v G H ι p * p.1)).toReal
        + (∫⁻ p in (D.mesh.box K).rect, D.stretchPosMean v G p * ENNReal.ofReal p.1).toReal :=
    ENNReal.toReal_add ha (ne_top_of_lt (lt_of_le_of_lt le_add_self hPf))
  have hnA : (cellNeg D K q v G H).toReal
      = (∑' ι : ℤ × ℤ, ∫⁻ p in (D.mesh.box K).rect, ENNReal.ofReal (-(D.labelDensity q v G H ι p * p.1))).toReal
        + (∫⁻ p in (D.mesh.box K).rect, D.stretchNegMean v G p * ENNReal.ofReal p.1).toReal :=
    ENNReal.toReal_add hb (ne_top_of_lt (lt_of_le_of_lt le_add_self hNf))
  have hS : stretchAmount D K v G = (∫⁻ p in (D.mesh.box K).rect, D.stretchPosMean v G p * ENNReal.ofReal p.1).toReal
      - (∫⁻ p in (D.mesh.box K).rect, D.stretchNegMean v G p * ENNReal.ofReal p.1).toReal := hst
  rw [hpA, hnA, hS]
  unfold resolvedAmount offChargeAmount offPos offNeg
  beta_reduce at hled
  linarith

/-- The proposition `AllocationSplitHolds`. For cell layer data `D` and a cell calculus entry `R`
with `AssemblyRegular D R`, `TrueFieldRegular D`, `IsCellMesh D.mesh`, `EntryChargesRegular D R`,
`CellDensityMeasurable D` and `CellPiecesFinite D R`: for every cell `K` and every tuple with
`IsCellTuple`, the real number `cellPos - cellNeg - offPos + offNeg` equals
`resolvedAmount + offChargeAmount + stretchAmount`. The proof does not use the first hypothesis. -/
theorem allocationSplitHolds : AllocationSplitHolds :=
  fun D R _ hTF hM hreg hDM hfin => allocationSplit_of_regular D R hTF hM hreg hDM hfin

end Assembly

end CertCell

end Breakdown
