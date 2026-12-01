/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.FormulaDataDefs
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula

/-!
# The real coordinates of the shifted data of a cell are determined by the system coordinates

## Motivation

The matrices of the cell calculus are real, and the data of a field in a cell layout are
complex numbers, one family for each angular mode. For a real field the data of the mode `-n`
are the conjugates of the data of the mode `n`, and some data vanish. So the vector of the
real and imaginary parts of all data is determined by a part of it, the system coordinates.
This module proves this for the data shifted by a pressure gauge. It serves the analogue with
fractional dissipation, in the bound of one cell (question `unforced`).

## The idea

A coordinate is a pair `(d, i)` of a datum `d` and `i = 0` (real part) or `i = 1` (imaginary
part). It is a system coordinate if the mode of `d` is positive, or zero with `i = 0`, and `d`
is neither plane deleted nor gauge deleted. `expandSystem` keeps the system coordinates, gives
a coordinate of negative mode the value of the conjugate datum with the sign `+` for `i = 0`
and `-` for `i = 1`, and puts zero elsewhere. The shifted data are fixed by it for three
reasons. The pressure shift vanishes at data of nonzero mode, and the true data of the
conjugate datum are the conjugates (`ConjugateDataStatement`). The plane deleted data, moments
on the plane `z = 0`, vanish (`PlaneDeletedStatement`), and the shift vanishes there. A datum
of mode zero is its own conjugate, so it is real, and the shift is real. The gauge deleted
data vanish by hypothesis.

## Main results

* **all** `Breakdown.CellCert.CellFormula.shiftedRealReduction_of`: `ConjugateDataStatement` and
  `PlaneDeletedStatement` imply `ShiftedRealReductionStatement`: for a pressure layout `L` of a
  cell, a gauge shift `g` with `IsGaugeShift c L g` and an admissible field `x` whose shifted
  data vanish at every gauge deleted datum,
  `L.expandSystem (L.realPart (L.shiftedData g x)) = L.realPart (L.shiftedData g x)`.
* **general lemma** `Breakdown.CellCert.CellFormula.ShiftedRealReduction.Internal.modeOf_conj`: if
  the set of modes of the layout is symmetric, the mode of the conjugate datum is minus the mode.
* **general lemma**
  `Breakdown.CellCert.CellFormula.ShiftedRealReduction.Internal.conj_of_modeOf_zero`: a datum of
  mode zero is its own conjugate datum.
* **general lemma** `Breakdown.CellCert.CellFormula.ShiftedRealReduction.Internal.shift_im`,
  `Breakdown.CellCert.CellFormula.ShiftedRealReduction.Internal.shift_of_modeOf_ne`,
  `Breakdown.CellCert.CellFormula.ShiftedRealReduction.Internal.shift_of_plane`: the pressure
  shift is real, and it vanishes at data of nonzero mode and at plane deleted data.

The module has 4 further lemmas on the conjugate datum and the deleted data.

## Relations

The three statements are defined in `NavierStokes.Unforced.FracCell.FormulaDataDefs`, the
layout with `conjDatum`, `IsPlaneDeleted`, `IsGaugeDeleted` and `expandSystem` in
`NavierStokes.Unforced.FracCell.StatementDefs`. The hypotheses are proved in
`NavierStokes.Unforced.FracCell.ConjugateData` and
`NavierStokes.Unforced.FracCell.PlaneDeleted`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` applies the theorem for the comparison of
the cell matrix with the cell form.

## What stays open

The two statements are hypotheses here. That the shifted data vanish at the gauge deleted data
is a hypothesis of the conclusion; `GaugeShiftOfStatement` of the same statement module
provides it for a gauge shift built from two linear functionals.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

namespace ShiftedRealReduction.Internal

variable (L : CellLayout)

theorem negMode_val (hs : ∀ n ∈ L.modes, -n ∈ L.modes) (n : L.modes) : (L.negMode n).1 = -n.1 := by
  unfold CellLayout.negMode
  rw [dite_eq_left (hs _ n.2)]

theorem modeOf_conj (hs : ∀ n ∈ L.modes, -n ∈ L.modes) (d : L.Datum) :
    L.modeOf (L.conjDatum d) = -L.modeOf d := by
  rcases d with i | i | i | i | i | i | i | i <;>
    simp [CellLayout.modeOf, CellLayout.conjDatum, negMode_val L hs]

theorem conj_of_modeOf_zero (d : L.Datum) (h : L.modeOf d = 0) : L.conjDatum d = d := by
  rcases d with i | i | i | i | i | i | i | i <;>
    simp only [CellLayout.modeOf, CellLayout.conjDatum, Sum.elim_inl, Sum.elim_inr, Sum.map_inl,
      Sum.map_inr, id] at h ⊢
  all_goals first
    | rw [negMode_zero L _ h]

theorem plane_conj (d : L.Datum) : L.IsPlaneDeleted (L.conjDatum d) ↔ L.IsPlaneDeleted d := by
  rcases d with i | i | i | i | i | i | i | i <;>
    simp [CellLayout.IsPlaneDeleted, CellLayout.conjDatum]

theorem modeOf_of_gauge (d : L.Datum) (h : L.IsGaugeDeleted d) : L.modeOf d = 0 := by
  rcases d with i | i | i | i | i | i | i | i <;>
    simp [CellLayout.IsGaugeDeleted, CellLayout.modeOf] at h ⊢
  exact h.1

theorem shift_im {k : ℕ} (g : GaugeShift k) (x : FieldTuple k) (d : L.Datum) :
    (L.pressureShift g x d).im = 0 := by
  rcases d with i | i | i | i | i | i | i | i <;>
    simp only [CellLayout.pressureShift, Sum.elim_inl, Sum.elim_inr, Complex.zero_im]
  split_ifs <;> simp

theorem shift_of_modeOf_ne {k : ℕ} (g : GaugeShift k) (x : FieldTuple k) (d : L.Datum)
    (h : L.modeOf d ≠ 0) : L.pressureShift g x d = 0 := by
  rcases d with i | i | i | i | i | i | i | i <;>
    simp only [CellLayout.pressureShift, CellLayout.modeOf, Sum.elim_inl, Sum.elim_inr] at h ⊢
  rw [ite_eq_right h]

theorem shift_of_plane {k : ℕ} (g : GaugeShift k) (x : FieldTuple k) (d : L.Datum)
    (h : L.IsPlaneDeleted d) : L.pressureShift g x d = 0 := by
  rcases d with i | i | i | i | i | i | i | i <;>
    simp only [CellLayout.pressureShift, CellLayout.IsPlaneDeleted, Sum.elim_inl, Sum.elim_inr] at h ⊢

end ShiftedRealReduction.Internal

open ShiftedRealReduction.Internal in
theorem shiftedRealReduction_of (h1 : ConjugateDataStatement) (h2 : PlaneDeletedStatement) :
    ShiftedRealReductionStatement := by
  intro k N c K S B L g hL hg x hx hgd
  have hs := hL.modes_symm
  have hconj := h1 c K S B L hL x hx
  have hplane := h2 c K S B L hL x hx
  have hsh_plane : ∀ d, L.IsPlaneDeleted d → L.shiftedData g x d = 0 := fun d hd => by
    simp [CellLayout.shiftedData, hplane d hd, shift_of_plane L g x d hd]
  funext p
  obtain ⟨d, i⟩ := p
  unfold CellLayout.expandSystem
  split_ifs with hr hn
  · rfl
  · obtain ⟨hneg, -⟩ := hn
    have hm1 : L.modeOf d ≠ 0 := hneg.ne
    have hm2 : L.modeOf (L.conjDatum d) ≠ 0 := by rw [modeOf_conj L hs]; omega
    have e1 : L.shiftedData g x (L.conjDatum d) = (starRingEnd ℂ) (L.shiftedData g x d) := by
      simp only [CellLayout.shiftedData, shift_of_modeOf_ne L g x _ hm1, shift_of_modeOf_ne L g x _ hm2,
        hconj, add_zero]
    simp only [CellLayout.realPart, e1, CellLayout.partSign]
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
  · by_cases hp : L.IsPlaneDeleted d
    · simp [CellLayout.realPart, hsh_plane d hp]
    by_cases hG : L.IsGaugeDeleted d
    · simp [CellLayout.realPart, hgd d hG]
    have hr' : ¬ (0 < L.modeOf d ∨ (L.modeOf d = 0 ∧ i = 0)) := fun h => hr ⟨h, hp, hG⟩
    rcases lt_trichotomy (L.modeOf d) 0 with hlt | heq | hgt
    · exfalso
      apply hn
      refine ⟨hlt, ?_, ?_, ?_⟩
      · left
        show 0 < L.modeOf (L.conjDatum d)
        rw [modeOf_conj L hs]
        omega
      · rw [plane_conj]
        exact hp
      · intro hG'
        have h3 : L.modeOf (L.conjDatum d) = 0 := modeOf_of_gauge L _ hG'
        rw [modeOf_conj L hs] at h3
        exact hlt.ne (neg_eq_zero.mp h3)
    · have hi : i ≠ 0 := fun hi => hr' (Or.inr ⟨heq, hi⟩)
      have hc := hconj d
      rw [conj_of_modeOf_zero L d heq] at hc
      have him : (L.trueData x d).im = 0 := Complex.conj_eq_iff_im.mp hc.symm
      simp [CellLayout.realPart, hi, CellLayout.shiftedData, Complex.add_im, him, shift_im L g x d]
    · exact absurd (Or.inl hgt) hr'

end Breakdown.CellCert.CellFormula
