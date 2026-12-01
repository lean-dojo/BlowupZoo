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
public import NavierStokes.Unforced.FracCell.MeshDataAffineModes
public import PDE.Analysis.MeasureTheory.Integrability
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.Topology.Compactness

/-!
# The state of a cell lies in the range of the rows, up to gauge and pressure constants

The tree certificate applies to the true fields only if the state of each cell is a state that the
rows of the tree entry can produce. The main result is
`Breakdown.CertCell.Assembly.cellStateInRowRange_holds`: under `CellCalculusConditions D R` and
`RowsMatchFields D R T W`, the vector `cellState` of every cell tuple satisfies `InRowRange W K`.
The gauge directions and the free constant of the pressure potential go into the coefficients `β`
and `γ` of `InRowRange`. `Breakdown.CertCell.cellLayerParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerClosed` uses it.

## Motivation

The tree certificate of the cell layer bounds a quadratic form on the states that the rows
of the tree entry can produce. It applies to the true fields only if the state of each cell,
computed from a perturbation and its pressure, is such a state. This module proves it. It
serves the coercive clause in the cell layer (question `unforced`), chain cell.

## The idea

By the hypothesis `RowsMatchFields`, the value of each used row at the global field data is
the corresponding entry of the shifted field data `T.fieldShifted`. The state of the cell
differs from these entries in two ways. The gauge directions of the tree entry enter with
the coefficients `-T.fieldGauge`. The pressure enters through a potential, which is
determined up to an
additive constant: a shift of the constant changes the pressure moments on the face segments
by a multiple of the moments of the constant one (`moment_shift`). The multiple is the gap
between the mean of the potential over the unit ball and the gauge value of the layout. The
components of the state that hold the multipliers are real.

## Main results

* **all** `Breakdown.CertCell.Assembly.cellStateInRowRange_holds`: the proposition
  `CellStateInRowRangeHolds`. For cell layer data `D`, a cell calculus entry `R`, a tree
  entry `T` and a row entry `W` with `IsCellMesh D.mesh`, `CellCalculusConditions D R`,
  `TreeRowConditions D R e T W` and `RowsMatchFields D R T W`: for every cell `K` and every
  tuple with `IsCellTuple`, the vector `cellState` satisfies `InRowRange W K`. That is, there
  are real values `y` of the slaved variables, coefficients `β` of the gauge directions and
  coefficients `γ` of the head units such that every used row variable is the row value at
  `y` plus the two combinations, and the components for `κ` and `ζ` are real.

This is the only public declaration; 13 private lemmas are steps of the proof.

## Relations

`Breakdown.CertCell.Assembly.InRowRange` is defined in
`NavierStokes.Unforced.CertCell.StatementDefs` and the proposition in
`NavierStokes.Unforced.CertCell.AssemblyStatements`. The module uses
`gradient_modes_affine` and `gradient_modes_integrable` of
`NavierStokes.Unforced.FracCell.MeshDataAffineModes`. The result is used by
`NavierStokes.Unforced.CertCell.CellLayerClosed` and becomes the field `states_in` of
`Breakdown.CertCell.CellLayerParts`.

## What stays open

`RowsMatchFields` and the conditions on the cell calculus and on the tree rows are hypotheses
here; they come from other modules and from the conditions of a cell system. This docstring
describes the roles of the gauge directions and of the head units from the statement and the
proof of this module only.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus SteadyCert

private theorem presMode_one_int (m : ℕ) (n : ℤ) {s : Set (ℝ × ℝ)} (hs : IsCompact s) :
    IntegrableOn (fun p : ℝ × ℝ => presMode m n (fun _ => 1) p.1 p.2) s := by
  rw [CellCert.CellFormula.presMode_one_const]
  exact continuousOn_const.integrableOn_compact hs

private theorem radial_shift (c o lo hi : ℝ) (t : ℝ → ℝ) {F1 F2 U dF : ℝ × ℝ → ℂ} (k : ℂ)
    (hF : ∀ᵐ p ∂volume, F1 p = F2 p + k * U p)
    (iF : IntegrableOn (fun p : ℝ × ℝ => (((1 / (c - o)) * t p.2 : ℝ) : ℂ) * F2 p)
      (Icc (min c o) (max c o) ×ˢ Icc lo hi))
    (iG : IntegrableOn (fun p : ℝ × ℝ => ((((p.1 - o) / (c - o)) * t p.2 : ℝ) : ℂ) * dF p)
      (Icc (min c o) (max c o) ×ˢ Icc lo hi))
    (iU : IntegrableOn (fun p : ℝ × ℝ => (((1 / (c - o)) * t p.2 : ℝ) : ℂ) * U p)
      (Icc (min c o) (max c o) ×ˢ Icc lo hi)) :
    radialStripMoment c o lo hi F1 dF t =
      radialStripMoment c o lo hi F2 dF t + k * radialStripMoment c o lo hi U (fun _ => 0) t := by
  unfold radialStripMoment
  have e1 := setIntegral_eq_add_const_mul_setIntegral (s := Icc (min c o) (max c o) ×ˢ Icc lo hi)
    (I1 := fun p => ((((1 / (c - o) : ℝ)) : ℂ) * F1 p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dF p) * ((t p.2 : ℝ) : ℂ))
    (I2 := fun p => ((((1 / (c - o) : ℝ)) : ℂ) * F2 p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * dF p) * ((t p.2 : ℝ) : ℂ))
    (IU := fun p => ((((1 / (c - o) : ℝ)) : ℂ) * U p + (((p.1 - o) / (c - o) : ℝ) : ℂ) * 0) * ((t p.2 : ℝ) : ℂ)) k
    (by filter_upwards [ae_restrict_of_ae hF] with p hp; rw [hp]; ring)
    ((iF.add iG).congr_fun (fun p _ => by simp only [Pi.add_apply]; push_cast; ring)
      (measurableSet_Icc.prod measurableSet_Icc))
    (iU.congr_fun (fun p _ => by push_cast; ring) (measurableSet_Icc.prod measurableSet_Icc))
  simp only [mul_zero, add_zero] at e1 ⊢
  rw [e1]
  ring

private theorem height_shift (c o lo hi : ℝ) (wt t : ℝ → ℝ) {F1 F2 U dF : ℝ × ℝ → ℂ} (k : ℂ)
    (hF : ∀ᵐ p ∂volume, F1 p = F2 p + k * U p)
    (iF : IntegrableOn (fun p : ℝ × ℝ => (((1 / (c - o)) * (wt p.1 * t p.1) : ℝ) : ℂ) * F2 p)
      (Icc lo hi ×ˢ Icc (min c o) (max c o)))
    (iG : IntegrableOn (fun p : ℝ × ℝ => ((((p.2 - o) / (c - o)) * (wt p.1 * t p.1) : ℝ) : ℂ) * dF p)
      (Icc lo hi ×ˢ Icc (min c o) (max c o)))
    (iU : IntegrableOn (fun p : ℝ × ℝ => (((1 / (c - o)) * (wt p.1 * t p.1) : ℝ) : ℂ) * U p)
      (Icc lo hi ×ˢ Icc (min c o) (max c o))) :
    heightStripMoment c o lo hi wt F1 dF t =
      heightStripMoment c o lo hi wt F2 dF t + k * heightStripMoment c o lo hi wt U (fun _ => 0) t := by
  unfold heightStripMoment
  have e1 := setIntegral_eq_add_const_mul_setIntegral (s := Icc lo hi ×ˢ Icc (min c o) (max c o))
    (I1 := fun p => ((((1 / (c - o) : ℝ)) : ℂ) * F1 p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF p) *
      ((wt p.1 * t p.1 : ℝ) : ℂ))
    (I2 := fun p => ((((1 / (c - o) : ℝ)) : ℂ) * F2 p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * dF p) *
      ((wt p.1 * t p.1 : ℝ) : ℂ))
    (IU := fun p => ((((1 / (c - o) : ℝ)) : ℂ) * U p + (((p.2 - o) / (c - o) : ℝ) : ℂ) * 0) *
      ((wt p.1 * t p.1 : ℝ) : ℂ)) k
    (by filter_upwards [ae_restrict_of_ae hF] with p hp; rw [hp]; ring)
    ((iF.add iG).congr_fun (fun p _ => by simp only [Pi.add_apply]; push_cast; ring)
      (measurableSet_Icc.prod measurableSet_Icc))
    (iU.congr_fun (fun p _ => by push_cast; ring) (measurableSet_Icc.prod measurableSet_Icc))
  simp only [mul_zero, add_zero] at e1 ⊢
  rw [e1]
  ring

private theorem potential_shift_ae {m : ℕ} {Q : Space → Space} (hQ : IsGradientField Q) (n : ℤ) (e e' : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂volume, presMode m n (fun y => potentialOf Q y - e) p.1 p.2 =
      presMode m n (fun y => potentialOf Q y - e') p.1 p.2 +
        ((e' - e : ℝ) : ℂ) * presMode m n (fun _ => 1) p.1 p.2 := by
  have hQQ : (1 : ℝ) • Q + (0 : ℝ) • Q = Q := by simp
  have hC : potentialOf ((1 : ℝ) • Q + (0 : ℝ) • Q) =ᵐ[volume]
      fun y => 1 * potentialOf Q y + 0 * potentialOf Q y + 0 :=
    Filter.Eventually.of_forall fun y => by simp
  have h := MeshDataAffineModes.gradient_modes_affine m Q Q hQ hQ 1 0 0 e' 0 e hC n
  rw [hQQ] at h
  filter_upwards [h] with p hp
  rw [hp.1]
  push_cast
  ring

private theorem moment_shift (S : FaceSegment)
    (hS : S.radial = true → S.level ≠ 0 ∧ 0 ≤ min S.level S.other)
    (m : ℕ) {Q : Space → Space} (hQ : IsGradientField Q) (n : ℤ) (e e' : ℝ) (d : ℕ) :
    S.moment true (fun p => presMode m n (fun y => potentialOf Q y - e) p.1 p.2)
        (fun p => modeVec m n Q p.1 p.2 0) (fun p => modeVec m n Q p.1 p.2 2) d =
      S.moment true (fun p => presMode m n (fun y => potentialOf Q y - e') p.1 p.2)
          (fun p => modeVec m n Q p.1 p.2 0) (fun p => modeVec m n Q p.1 p.2 2) d +
        ((e' - e : ℝ) : ℂ) * S.moment true (fun p => presMode m n (fun _ => 1) p.1 p.2)
          (fun _ => 0) (fun _ => 0) d := by
  have hae := potential_shift_ae (m := m) hQ n e e'
  have htc : Continuous (S.test d) := by unfold FaceSegment.test; fun_prop
  unfold FaceSegment.moment
  by_cases hr : S.radial = true
  · simp only [hr, ite_true]
    obtain ⟨hl, hmin⟩ := hS hr
    have hs := isCompact_Icc_prod_Icc (min S.level S.other) (max S.level S.other) S.lo S.hi
    have hint := MeshDataAffineModes.gradient_modes_integrable m Q hQ n e'
      (min S.level S.other) (max S.level S.other) S.lo S.hi
    exact radial_shift _ _ _ _ _ _ hae (integrableOn_ofReal_mul_of_continuous hs (by fun_prop) hint.1)
      (integrableOn_sub_div_mul_of_fst_mul htc hl hmin (hint.2 0)) (integrableOn_ofReal_mul_of_continuous hs (by fun_prop) (presMode_one_int m n hs))
  · simp only [hr, ite_false, Bool.false_eq_true, ite_true]
    have hs := isCompact_Icc_prod_Icc S.lo S.hi (min S.level S.other) (max S.level S.other)
    have hint := MeshDataAffineModes.gradient_modes_integrable m Q hQ n e'
      S.lo S.hi (min S.level S.other) (max S.level S.other)
    refine height_shift _ _ _ _ _ _ _ hae (integrableOn_ofReal_mul_of_continuous hs (by fun_prop) hint.1) ?_
      (integrableOn_ofReal_mul_of_continuous hs (by fun_prop) (presMode_one_int m n hs))
    refine (integrableOn_ofReal_mul_of_continuous hs (B := fun p => (p.2 - S.other) / (S.level - S.other) * S.test d p.1)
      (by fun_prop) (hint.2 2)).congr_fun (fun p _ => ?_) hs.measurableSet
    push_cast
    ring

private def ballGaugeGap (L : CellLayout) {j : ℕ} (x : CellCert.Assembly.FieldTuple j) : ℝ :=
  (⨍ z in Metric.ball (0 : Space) 1, potentialOf x.2.2.2.2 z) - (L.gaugeValue x / L.gaugeUnit).re

private theorem trueData_eq_head (L : CellLayout)
    (hL : ∀ s, (L.presSegment s).radial = true →
      (L.presSegment s).level ≠ 0 ∧ 0 ≤ min (L.presSegment s).level (L.presSegment s).other)
    {j : ℕ} (x : CellCert.Assembly.FieldTuple j) (hx : IsGradientField x.2.2.2.2) (d : L.Datum) :
    L.trueData x d = headData L x d + (ballGaugeGap L x : ℂ) * presUnitMoment L d := by
  rcases d with i | i | i | i | i | i | i | i
  · show L.trueData x _ = L.trueData x _ + _ * 0; ring
  · show L.trueData x _ = L.trueData x _ + _ * 0; ring
  · show L.trueData x _ = L.trueData x _ + _ * 0; ring
  · show L.trueData x _ = L.trueData x _ + _ * 0; ring
  · exact moment_shift (L.presSegment i.2.1) (hL i.2.1) L.order hx i.1 _ _ i.2.2
  · show L.trueData x _ = L.trueData x _ + _ * 0; ring
  · show L.trueData x _ = L.trueData x _ + _ * 0; ring
  · show L.trueData x _ = L.trueData x _ + _ * 0; ring

/-- The proposition `CellStateInRowRangeHolds`. For cell layer data `D`, a cell calculus entry `R`,
a tree entry `T` and a row entry `W` with `IsCellMesh D.mesh`, `CellCalculusConditions D R`,
`TreeRowConditions D R e T W` and `RowsMatchFields D R T W`: for every cell `K` and every tuple with
`IsCellTuple`, the vector `cellState` satisfies `InRowRange W K`. That is, there are real values `y`
of the slaved variables, coefficients `β` of the gauge directions and coefficients `γ` of the head
units such that every used row variable is the row value at `y` plus the two combinations, and the
components for `κ` and `ζ` are real. -/
theorem cellStateInRowRange_holds : CellStateInRowRangeHolds := by
  intro k C nE nM D R e T W _ hcc _ hrm K q v G H g κ F Pg htup ζ η
  have hgeo : ∀ ι ∈ D.mesh.resolved K, ∀ s, (((R.layouts K).layout ι).presSegment s).radial = true →
      (((R.layouts K).layout ι).presSegment s).level ≠ 0 ∧
        0 ≤ min (((R.layouts K).layout ι).presSegment s).level (((R.layouts K).layout ι).presSegment s).other := by
    intro ι hι s hr
    obtain ⟨hseg, hlev⟩ := hcc.pressure_placed K ι hι
    obtain ⟨c, S, _, _, hcl⟩ := (hcc.layouts_valid K).layout_valid ι hι
    have hb := hcl.box_valid.r_order
    have hbe := hcl.box_eq
    obtain ⟨_, _, hoth⟩ := hseg.2.2.2.2.1 s hr
    refine ⟨hlev s hr, le_min ?_ ?_⟩
    · rcases hseg.1 s with ⟨_, hl | hl⟩ | ⟨hnr, _⟩
      · rw [hl, hbe]; linarith
      · rw [hl, hbe]; linarith
      · exact absurd hr hnr
    · rw [hoth, hbe]
      rcases hseg.1 s with ⟨_, hl | hl⟩ | ⟨hnr, _⟩
      · rw [hl, hbe]; linarith
      · rw [hl, hbe]; linarith
      · exact absurd hr hnr
  have hgr := htup.pressure.harmonic_gradient
  unfold InRowRange
  refine ⟨T.fieldData v G H Pg κ, fun c => -T.fieldGauge c v G H Pg,
    fun ι => (ballGaugeGap ((R.layouts K).layout ι) (cosTuple (labelTime ι) v G H Pg) : ℂ) +
      Complex.I * (ballGaugeGap ((R.layouts K).layout ι) (sinTuple (labelTime ι) v G H Pg) : ℂ), ?_, ?_, ?_⟩
  · intro d hd
    rw [hrm q htup.param v G H g htup.perturbation Pg htup.pressure htup.pressure_flip κ K d hd]
    have hsum : ∀ γ : ℤ × ℤ → ℂ, ∑ ι ∈ D.mesh.resolved K, γ ι * headUnit D R K ι (Sum.inl (Sum.inl d)) =
        γ d.1.1 * presUnitMoment ((R.layouts K).layout d.1.1) d.2 := by
      intro γ
      rw [Finset.sum_eq_single d.1.1]
      · simp [headUnit]
      · intro b _ hb
        simp [headUnit, Ne.symm hb]
      · intro h
        exact absurd d.1.2 h
    rw [hsum]
    simp only [cellState, Sum.elim_inl, modeData, harmonicData, TreeEntry.fieldShifted, TreeEntry.fieldHead,
      headHarmonic]
    rw [trueData_eq_head _ (hgeo _ d.1.2) (cosTuple (labelTime d.1.1) v G H Pg) (hgr _).1 d.2,
      trueData_eq_head _ (hgeo _ d.1.2) (sinTuple (labelTime d.1.1) v G H Pg) (hgr _).2 d.2]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  · intro i
    simp [cellState]
  · intro i
    simp [cellState]

end Assembly

end CertCell

end Breakdown
