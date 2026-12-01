/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.ModeTermFlip
public import NavierStokes.Unforced.CertCell.CouplingGlobalLeaf
import PDE.Analysis.ENNReal.Basic

/-!
# The bound of the sum of the cell forms by the half plane form

The tree certificate of the cell layer treats one quadratic form: the sum of the cell forms, the
credit forms and a form in the multipliers. `Breakdown.CertCell.Assembly.initialStateHolds_of_split`
proves `InitialStateHolds` from `FormSplitHolds` and `Coupling.GlobalLeafHolds`: at the data of an
admissible tuple, this sum is at most the value of the coercive form on the half plane. The bounds
of the single cell forms, the vanishing of the off modes, the sign of the exterior part and the
bounds of the shares are hypotheses of that proposition.
`NavierStokes.Unforced.CertCell.CellLayerPartStages` uses the theorem.

## Motivation

The tree certificate of the cell layer treats one quadratic form in finitely many variables:
the sum of the cell forms, the credit forms and a form in the multipliers. This module shows
that this sum, at the data of a perturbation, is at most the value of the coercive form on
the half plane. It serves the cell layer (question `unforced`): it proves the proposition
`InitialStateHolds`, the first step of the proof of the half plane bound.

## The idea

Fix an admissible tuple: a perturbation with right side `F` and multipliers `κ`, and a
periodic pressure for the flip average of `F`. Each cell form is at most the part of the half
plane form on its cell plus the row share and the pair share of the cell, minus the pair
slack and the credit share (`CellFormBoundsHold`); the off modes of the cell contribute
nothing negative (`OffModesVanish`). Sum over the cells. The half plane form is the sum of
the cell parts and the exterior part, and the exterior part is nonnegative. The row shares
add up to the row term of the form, the pair shares are bounded by the actuator and pin
pairings, and the credit forms by the credit shares. The inequality `2 ζ h - ζ²/t ≤ t h²` for
the pin variables `ζ` (`GlobalLeafHolds`) turns the pin pairings into the pin term of the
form.

## Main results

* **all** `Breakdown.CertCell.Assembly.initialStateBound_of_split`: assume `FormSplitHolds`
  and `Coupling.GlobalLeafHolds`. Let `D`, `R` be cell layer data and a cell calculus entry
  with a valid mesh, positive pin weight, coercivity of the pieces equal to `D.coercivity`,
  `FormNegFinite`, `CellFormBoundsHold`, `OffModesVanish`, `ExteriorNonneg`, `RowSharesMatch`,
  `CreditLeavesBound`, `PairSharesBound D R ePair`, nonnegative costs `R.kappaCost K` and
  `∑ K, R.kappaCost K + ePair ≤ e`. Then `InitialStateBound D R e`: for every admissible
  tuple `x`, all `ζ`, `η` and every periodic pressure that commutes with the flip and makes
  the flip average of `x.F` a strong right side, `initialStateValue ≤ x.value`.
* **all** `Breakdown.CertCell.Assembly.initialStateHolds_of_split`: `FormSplitHolds` and
  `Coupling.GlobalLeafHolds` give the proposition `InitialStateHolds`.
* **all** `Breakdown.CertCell.Assembly.Internal.InitialLink.formPos_withFormCoercivity`: if
  the coercivity of the pieces is `D.coercivity`, replacing the form coercivity by
  `D.coercivity` changes neither `formPos` nor `formNeg`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.InitialLink.flipAverage_measurable`,
  `Breakdown.CertCell.flipAverage_periodic` (in `NavierStokes.Unforced.CertCell.TopStatements`),
  `Breakdown.CertCell.Assembly.Internal.InitialLink.flipAverage_finite`: the flip average of a
  measurable, periodic, square integrable field has the same three properties.

There are two further lemmas, `max_sub_max_neg` and `norm_sq_half_sum_le`.

## Relations

The propositions are stated in `NavierStokes.Unforced.CertCell.TopStatements`
(`Breakdown.CertCell.InitialStateHolds`, `Breakdown.CertCell.InitialStateBound`) and in
`NavierStokes.Unforced.CertCell.AssemblyStatements`
(`Breakdown.CertCell.Assembly.FormSplitHolds`).
`NavierStokes.Unforced.CertCell.CellLayerPartStages` calls
`Breakdown.CertCell.Assembly.initialStateHolds_of_split` with
`Breakdown.CertCell.Assembly.formSplit_holds` and `Breakdown.CertCell.Coupling.globalLeaf`.
The bound is one of the two hypotheses of `Breakdown.CertCell.TreeReduction`.

The module uses the shared lemmas `PDE.Analysis.le_toReal_sub_toReal_of_ofReal_le` of
`PDE.Analysis.ENNReal.Basic`.

## What stays open

The bounds of the single cell forms, the vanishing of the off modes, the sign of the exterior
part and the bounds of the row, pair and credit shares are hypotheses here. Other modules of
the cell layer prove them from the conditions of a cell system.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCalculus

namespace Internal.InitialLink

/-- If `(D.pieces q).c = D.coercivity`, setting the constant `c` of the pieces to the coercivity of
`D` changes neither `formPos` nor `formNeg` at `q`. That is, `D.withFormCoercivity D.coercivity` and
`D` have the same `formPos q v G H` and the same `formNeg q v G H`. -/
theorem formPos_withFormCoercivity {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
    {q : Fin k → ℝ} (hc : (D.pieces q).c = D.coercivity) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    (D.withFormCoercivity D.coercivity).formPos q v G H = D.formPos q v G H ∧
      (D.withFormCoercivity D.coercivity).formNeg q v G H = D.formNeg q v G H := by
  have hp : ({ D.pieces q with c := D.coercivity } : PieceWeights C nE nM) = D.pieces q := by
    rw [← hc]
  have hl : ∀ ι p, (D.withFormCoercivity D.coercivity).labelDensity q v G H ι p = D.labelDensity q v G H ι p := by
    intro ι p
    unfold CellLayerData.labelDensity CellLayerData.withFormCoercivity
    dsimp only
    rw [hp]
  constructor
  · unfold CellLayerData.formPos
    simp only [hl]
    rfl
  · unfold CellLayerData.formNeg
    simp only [hl]
    rfl

open Bridge.Internal.ModeTermFlip (flipIsometryEquiv) in
theorem flipAverage_measurable {F : ℝ → Space → Space}
    (hF : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) :
    AEStronglyMeasurable (fun z : ℝ × Space => flipAverage F z.1 z.2) volume := by
  have hmp : MeasurePreserving (Prod.map id flipPoint : ℝ × Space → ℝ × Space) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod flipIsometryEquiv.measurePreserving
  have hc : AEStronglyMeasurable (fun z : ℝ × Space => flipPoint (F z.1 (flipPoint z.2))) volume :=
    flipIsometryEquiv.continuous.comp_aestronglyMeasurable (hF.comp_measurePreserving hmp)
  exact (hF.add hc).const_smul (1 / 2 : ℝ)

open Bridge.Internal.ModeTermFlip (flipIsometryEquiv) in
theorem flipAverage_finite {F : ℝ → Space → Space}
    (hF : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume)
    (hF2 : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) :
    periodLIntegral (fun σ y => ‖flipAverage F σ y‖ ^ 2) < ⊤ := by
  have hFr : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
    rw [Measure.volume_eq_prod] at hF
    exact hF.mono_ac (Measure.AbsolutelyContinuous.prod
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) Measure.AbsolutelyContinuous.rfl)
  have hle : periodLIntegral (fun σ y => ‖flipAverage F σ y‖ ^ 2)
      ≤ 2 * periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) := by
    unfold periodLIntegral
    rw [← lintegral_const_mul' 2 _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [hFr.prodMk_left] with σ hσ
    have hmeas : AEMeasurable (fun y => ENNReal.ofReal (‖F σ y‖ ^ 2)) volume :=
      (hσ.norm.pow 2).aemeasurable.ennreal_ofReal
    have hc : ∫⁻ y, ENNReal.ofReal (‖F σ (flipPoint y)‖ ^ 2) = ∫⁻ y, ENNReal.ofReal (‖F σ y‖ ^ 2) :=
      flipIsometryEquiv.measurePreserving.lintegral_comp_emb
        flipIsometryEquiv.toMeasurableEquiv.measurableEmbedding (fun y => ENNReal.ofReal (‖F σ y‖ ^ 2))
    calc ∫⁻ y, ENNReal.ofReal (‖flipAverage F σ y‖ ^ 2)
        ≤ ∫⁻ y, (ENNReal.ofReal (‖F σ y‖ ^ 2) + ENNReal.ofReal (‖F σ (flipPoint y)‖ ^ 2)) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (norm_sq_average_le _ _)
      _ = (∫⁻ y, ENNReal.ofReal (‖F σ y‖ ^ 2)) + ∫⁻ y, ENNReal.ofReal (‖F σ (flipPoint y)‖ ^ 2) :=
          lintegral_add_left' hmeas _
      _ = 2 * ∫⁻ y, ENNReal.ofReal (‖F σ y‖ ^ 2) := by
          rw [hc, two_mul]
  exact hle.trans_lt (ENNReal.mul_lt_top (by simp) hF2)

end Internal.InitialLink

open Internal.InitialLink in
/-- If `FormSplitHolds` and `Coupling.GlobalLeafHolds` hold, hypotheses on the cells give the bound
`InitialStateBound D R e` of the initial state. Here `D`, `R` are cell layer data and a cell
calculus entry with a valid mesh, positive pin weight, `(D.pieces q).c = D.coercivity` for the
parameters `q`, `FormNegFinite`, `CellFormBoundsHold`, `OffModesVanish`, `ExteriorNonneg`,
`RowSharesMatch`, `CreditLeavesBound`, `PairSharesBound D R ePair`, nonnegative costs
`R.kappaCost K` and `∑ K, R.kappaCost K + ePair ≤ e`. The conclusion says that for every admissible
tuple `x`, all `ζ`, `η` and every periodic pressure that commutes with the flip and makes the flip
average of `x.F` a strong right side, `initialStateValue ≤ x.value`. -/
theorem initialStateBound_of_split (hS : FormSplitHolds) (hG : Coupling.GlobalLeafHolds)
    {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculus.CellCalculusEntry D)
    (hmesh : IsCellMesh D.mesh) (ht : 0 < D.pinWeight)
    (hc : ∀ q ∈ D.cert.params, (D.pieces q).c = D.coercivity)
    (hN : FormNegFinite D D.coercivity) (hCell : CellCalculus.CellFormBoundsHold D R)
    (hOff : OffModesVanish D R) (hExt : ExteriorNonneg D) (hRow : RowSharesMatch D)
    (hCredit : CreditLeavesBound D R) (e ePair : ℝ) (hPair : PairSharesBound D R ePair)
    (hE : ∑ K, R.kappaCost K + ePair ≤ e) (hk : ∀ K, 0 ≤ R.kappaCost K) : InitialStateBound D R e := by
  intro q hq x ζ η Pg hPg hPgFlip hSR
  obtain ⟨hPosEq, hNegEq⟩ := formPos_withFormCoercivity D (hc q hq) x.v x.G x.H
  have hPf : D.formPos q x.v x.G x.H ≠ ⊤ := by
    rw [← hPosEq]
    exact x.pos_finite.ne
  have hNf : D.formNeg q x.v x.G x.H ≠ ⊤ := by
    rw [← hNegEq]
    exact (hN q hq x.v x.G x.H x.g x.perturbation).ne
  obtain ⟨hsP, hsN⟩ := hS D hmesh q x.v x.G x.H
  have hSumP : (∑ K, cellPos D K q x.v x.G x.H) ≠ ⊤ :=
    ne_top_of_le_ne_top hPf (hsP ▸ le_self_add)
  have hSumN : (∑ K, cellNeg D K q x.v x.G x.H) ≠ ⊤ :=
    ne_top_of_le_ne_top hNf (hsN ▸ le_self_add)
  have hExtP : extPos D q x.v x.G x.H ≠ ⊤ :=
    ne_top_of_le_ne_top hPf (hsP ▸ le_add_self)
  have hExtN : extNeg D q x.v x.G x.H ≠ ⊤ :=
    ne_top_of_le_ne_top hNf (hsN ▸ le_add_self)
  have hCP : ∀ K, cellPos D K q x.v x.G x.H ≠ ⊤ := fun K =>
    ne_top_of_le_ne_top hSumP (Finset.single_le_sum (f := fun K => cellPos D K q x.v x.G x.H)
      (fun _ _ => bot_le) (Finset.mem_univ K))
  have hCN : ∀ K, cellNeg D K q x.v x.G x.H ≠ ⊤ := fun K =>
    ne_top_of_le_ne_top hSumN (Finset.single_le_sum (f := fun K => cellNeg D K q x.v x.G x.H)
      (fun _ _ => bot_le) (Finset.mem_univ K))
  have hPosReal : (D.formPos q x.v x.G x.H).toReal
      = (∑ K, (cellPos D K q x.v x.G x.H).toReal) + (extPos D q x.v x.G x.H).toReal := by
    rw [hsP, ENNReal.toReal_add hSumP hExtP, ENNReal.toReal_sum (fun K _ => hCP K)]
  have hNegReal : (D.formNeg q x.v x.G x.H).toReal
      = (∑ K, (cellNeg D K q x.v x.G x.H).toReal) + (extNeg D q x.v x.G x.H).toReal := by
    rw [hsN, ENNReal.toReal_add hSumN hExtN, ENNReal.toReal_sum (fun K _ => hCN K)]
  have hExtLe : (extNeg D q x.v x.G x.H).toReal ≤ (extPos D q x.v x.G x.H).toReal :=
    ENNReal.toReal_mono hExtP (hExt q hq x.v x.G x.H x.g x.perturbation).2
  have hFm := flipAverage_measurable x.right_measurable
  have hFp := flipAverage_periodic x.right_periodic
  have hF2 := flipAverage_finite x.right_measurable x.right_finite
  have hκ : 0 ≤ ∑ i, x.κ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcell : ∀ K, CellCert.CellFormula.quadFormValue (R.cellForm K)
        (cellState D.mesh K (R.layouts K) x.v x.G x.H Pg x.κ ζ (fun j => η (R.portKey K j)))
        + pairStrainSlack D K (R.pairSlackLabels K) (R.pairSlackWeight K) x.G + creditShare D R K x.v
      ≤ (cellPos D K q x.v x.G x.H).toReal - (cellNeg D K q x.v x.G x.H).toReal
        + (rowShare D K (flipAverage x.F) + pairShare D K R.pairLabels (R.pairProfile K) x.κ ζ x.G)
        + R.kappaCost K * ∑ i, x.κ i ^ 2 := by
    intro K
    exact le_toReal_sub_toReal_of_ofReal_le (hCP K) (hCN K) (hOff q hq x.v x.G x.H x.g x.perturbation K)
      (mul_nonneg (hk K) hκ)
      (hCell K q hq x.v x.G x.H x.g x.perturbation x.κ (flipAverage x.F) Pg hFm hFp hF2 hPg hPgFlip hSR ζ
        (fun j => η (R.portKey K j)))
  have hsum := Finset.sum_le_sum (fun K (_ : K ∈ Finset.univ) => hcell K)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hkap : ∑ K, R.kappaCost K * ∑ i, x.κ i ^ 2 = (∑ K, R.kappaCost K) * ∑ i, x.κ i ^ 2 :=
    (Finset.sum_mul _ _ _).symm
  have hkapE : (∑ K, R.kappaCost K) * ∑ i, x.κ i ^ 2 + ePair * ∑ i, x.κ i ^ 2 ≤ e * ∑ i, x.κ i ^ 2 := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hE hκ
  have hrow := hRow q hq x
  have hpair := hPair q hq x ζ
  have hcred := hCredit q hq x Pg ζ η
  have hg := hG D.pinWeight 0 (fun i => multiplierRight (D.pieces q) x.v x.G x.H (D.cert.actuator i))
    (fun i => pinValue (D.cert.pin i) x.G) x.κ ζ ht
  rw [Finset.sum_add_distrib] at hg
  have h2 : ∑ i, 2 * ζ i * pinValue (D.cert.pin i) x.G = 2 * ∑ i, ζ i * pinValue (D.cert.pin i) x.G := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at hg
  have hT : 0 < 4 * Real.pi := by positivity
  have hgT := div_le_div_of_nonneg_right
    (show 2 * ∑ i, ζ i * pinValue (D.cert.pin i) x.G - ∑ i, ζ i ^ 2 / D.pinWeight
      ≤ D.pinWeight * ∑ i, pinValue (D.cert.pin i) x.G ^ 2 by linarith) hT.le
  have hz : ∑ i, ζ i ^ 2 / (4 * Real.pi * D.pinWeight) = (∑ i, ζ i ^ 2 / D.pinWeight) / (4 * Real.pi) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [div_div, mul_comm (4 * Real.pi)]
  have hvec : vecNorm (fun i => pinValue (D.cert.pin i) x.G) ^ 2 = ∑ i, pinValue (D.cert.pin i) x.G ^ 2 := by
    unfold vecNorm
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  unfold initialStateValue globalForm AdmissibleTuple.value formValueWith CellLayerData.formScalarWith
  rw [hPosEq, hNegEq, hPosReal, hNegReal, hz, hvec]
  simp only [div_eq_mul_inv] at hgT hpair hrow ⊢
  linarith

/-- `FormSplitHolds` and `Coupling.GlobalLeafHolds` imply `InitialStateHolds`. This says that
`InitialStateBound D R e` holds under hypotheses on the mesh, the model, the pieces, the cell forms
and the row, pair and credit shares: at the data of a perturbation, the sum of the cell forms, the
credit forms and a form in the multipliers is at most the value of the coercive form on the half
plane. `FormSplitHolds` splits `formPos` and `formNeg` into cell parts and an exterior part, and
`Coupling.GlobalLeafHolds` is the inequality `2 ζ h - ζ²/t ≤ t h²` summed over the pins. -/
theorem initialStateHolds_of_split (hS : FormSplitHolds) (hG : Coupling.GlobalLeafHolds) : InitialStateHolds := by
  intro k C nE nM D R hmesh ht _hmodel hc hN hCell hOff hExt hRow hCredit hk e ePair hPair hE
  exact initialStateBound_of_split hS hG D R hmesh ht hc hN hCell hOff hExt hRow hCredit e ePair hPair hE hk

end Assembly

end CertCell

end Breakdown
