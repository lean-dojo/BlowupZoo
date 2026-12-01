/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowsMatchConj
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Assembly

/-!
# The rows of the tree entry match the fields: induction on the rank, and the leaf rows

The tree entry writes every variable of a cell as a row, a linear combination of global variables,
and a row is right if its value on the global data of a perturbation is the datum of the cell,
shifted by the gauge. `Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_kinds` proves this for
all rows, `RowsMatchFieldsHolds`, if it holds for the key, split, flux, derived and normal rows. The
proof is an induction on the rank, and the sixth kind, the leaf rows, is settled here by
`Breakdown.CertCell.Assembly.leafRow_fields`. `NavierStokes.Unforced.CertCell.RowsMatchKinds`
applies the theorem.

## Motivation

The tree certificate of the cell layer is an inequality for a quadratic form in global
variables, while the form of each cell is written in the variables of that cell. The tree
entry gives every cell variable as a linear combination of global variables, a row. Are the
rows right, that is, does a row applied to the global data of a perturbation give the datum
of the cell? This module reduces the question to five kinds of rows and answers it for a
sixth kind, the leaf rows. It serves the tree certificate of the cell layer (question
`unforced`).

## The idea

A row entry `W` gives each variable `d` of a cell `K` a vector `W.rowVec K d` on the global
variables, a rank and a reason: key, split, flux, derived, normal, leaf or unused. The goal
`RowsMatchFields` says: for every parameter, every perturbation `(v, G, H, g)`, every
pressure gradient `Pg` of period one in time that commutes with the flip, every `κ` and
every row that is not unused,
`W.rowValue K d (T.fieldData v G H Pg κ) = T.fieldShifted K v G H Pg κ d`. The right side is
the datum of the cell, with the pressure moments shifted by the gauge of the tree. The
condition `justified` of `TreeRowConditions` says that each row satisfies the defining
relation of its reason. Rows of the first five kinds may refer to rows of lower rank in the
same cell, so the proof is an induction on the rank; `RowKindMatch W P` is the induction
step for the rows with the property `P`. A leaf row reads two global variables, which hold
the real and the imaginary part of the datum of a source variable of the same cell. The
source is `d` itself or the variable of the opposite label, and then the row conjugates.
For it the claim follows from the definition of the global data, from the conjugation rule
for data of opposite labels, and, for a row without imaginary part, from the fact that the
datum of the label `(0, 0)` is real.

## Main results

* **definition** `Breakdown.CertCell.Assembly.RowKindMatch`: `RowKindMatch W P` says that for
  all fields with `GaugeKey.fieldHyp`, every `κ`, every cell `K` and every `d` with `P K d`,
  if the row value equals the shifted datum at all rows of lower rank in `K` that are not
  unused, then it does at `d`.
* **definition** `Breakdown.CertCell.Assembly.IsKeyRow`,
  `Breakdown.CertCell.Assembly.IsSplitRow`, `Breakdown.CertCell.Assembly.IsFluxRow`,
  `Breakdown.CertCell.Assembly.IsDerivedRow`, `Breakdown.CertCell.Assembly.IsNormalRow`: the
  row at `d` satisfies `W.KeyRow`, `W.SplitRow`, `W.FluxRow`, `W.DerivedRow` or `W.NormalRow`
  for some choice of the auxiliary data.
* **definition** `Breakdown.CertCell.Assembly.RowMatchHypotheses`: the nineteen hypotheses of
  `RowsMatchFieldsHolds` as one structure, among them the mode class, the valid mesh, the
  cell calculus conditions, the gauge and key conditions and `TreeRowConditions`.
* **definition** `Breakdown.CertCell.Assembly.KeyRowsMatchHolds`,
  `Breakdown.CertCell.Assembly.SplitRowsMatchHolds`,
  `Breakdown.CertCell.Assembly.FluxRowsMatchHolds`,
  `Breakdown.CertCell.Assembly.DerivedRowsMatchHolds`,
  `Breakdown.CertCell.Assembly.NormalRowsMatchHolds`: for all data with `RowMatchHypotheses`,
  `RowKindMatch` holds for the rows of the named kind.
* **all** `Breakdown.CertCell.Assembly.leafRow_fields`: under `CellCalculusConditions`, the
  gauge conditions, `T.FieldGaugeHolds` and `T.GaugeRowTransport W.rowVec`, for all fields
  and every leaf row `W.LeafRow K d cj source re im`, the row value at `d` equals the
  shifted datum at `d`.
* **all** `Breakdown.CertCell.Assembly.rowsMatchFields_of_kinds`: `RowMatchHypotheses` and
  `RowKindMatch` for the five kinds give `RowsMatchFields D R T W`.
* **all** `Breakdown.CertCell.Assembly.rowsMatchFieldsHolds_of_kinds`: the five propositions
  of the previous item give `RowsMatchFieldsHolds`.
* **all** `Breakdown.CertCell.Assembly.rowsMatchStateOfFields_holds`: the proposition
  `RowsMatchStateOfFieldsHolds`. Under `PressureFacts D`, `PressureRecovered D` and
  `ChosenPressureFlips D`, `RowsMatchFields D R T W` implies `RowsMatchState D R T W`: the
  rows give the shifted state of every admissible tuple, taken with its chosen pressure.

The other 14 public declarations, in the namespace
`Breakdown.CertCell.Assembly.Internal.LeafRows`, are the steps of the leaf case.

## Relations

`Breakdown.CertCell.Assembly.RowsMatchFields`,
`Breakdown.CertCell.Assembly.RowsMatchFieldsHolds` and
`Breakdown.CertCell.Assembly.RowsMatchStateOfFieldsHolds` are defined in
`NavierStokes.Unforced.CertCell.AssemblyStatements`; the kinds of rows are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`. The module uses the conjugation rules of
`NavierStokes.Unforced.CertCell.RowsMatchConj`. The five kinds are proved in
`NavierStokes.Unforced.CertCell.RowsMatchKinds`, and
`NavierStokes.Unforced.CertCell.CellLayerClosed` uses `rowsMatchStateOfFields_holds`.

## What stays open

The five propositions for the other kinds of rows are hypotheses here. The conditions on the
tree entry and the row entry are hypotheses, which the conditions of a cell system supply.
-/

@[expose] public section

open MeasureTheory ComplexConjugate

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus CellCert.CellCoordinates

variable {k : ℕ} {C : Type} {nE nM : ℕ}

namespace Internal.LeafRows

theorem sum_partVec_two {S : Type} [Fintype S] (r i : S) (cj : Bool) (F : S → ℂ) :
    ∑ a, partVec (some r) (some i) cj a * F a = F r + (if cj then -Complex.I else Complex.I) * F i := by
  classical
  simp only [partVec, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Option.some.injEq]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

theorem sum_partVec_one {S : Type} [Fintype S] (r : S) (cj : Bool) (F : S → ℂ) :
    ∑ a, partVec (some r) none cj a * F a = F r := by
  classical
  simp only [partVec, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Option.some.injEq]
  rw [Finset.sum_ite_eq]
  simp

theorem fieldData_cell {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (κ : Fin k → ℝ)
    {a : T.Slaved} {K : Fin D.mesh.count} {d : CellVar D.mesh K (R.layouts K)}
    (h : T.evalCell a = some ⟨K, d⟩) :
    T.fieldData v G H Pg κ a = if T.evalImag a then (T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d))).im
      else (T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d))).re := by
  simp only [TreeEntry.fieldData, h]

theorem varDir_cell {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (c : Fin T.gauge.count) {a : T.Slaved} {K : Fin D.mesh.count} {d : CellVar D.mesh K (R.layouts K)}
    (h : T.evalCell a = some ⟨K, d⟩) : T.varDir c a = T.gaugeDir K c (Sum.inl (Sum.inl d)) := by
  simp only [TreeEntry.varDir, h]

theorem fieldShifted_cell {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (κ : Fin k → ℝ)
    (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) :
    T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d))
      = headHarmonic ((R.layouts K).layout d.1.1) (labelTime d.1.1) v G H Pg d.2
        + ∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K c (Sum.inl (Sum.inl d)) := rfl

theorem gaugeDir_cell {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (K : Fin D.mesh.count) (c : Fin T.gauge.count) (d : CellVar D.mesh K (R.layouts K)) :
    T.gaugeDir K c (Sum.inl (Sum.inl d)) = T.gauge.dir c d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2) := rfl

theorem conj_gaugeDir {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (K : Fin D.mesh.count) (c : Fin T.gauge.count) (d : CellVar D.mesh K (R.layouts K)) :
    conj (T.gaugeDir K c (Sum.inl (Sum.inl d))) = T.gaugeDir K c (Sum.inl (Sum.inl d)) := by
  rw [gaugeDir_cell]
  simp only [GaugeKey.GaugeKeyValues.dir, Complex.conj_ofReal]

theorem layout_facts {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (hcc : CellCalculusConditions D R)
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    ((R.layouts K).layout ι.1).order = D.azimuthOrder ∧ ∀ n ∈ ((R.layouts K).layout ι.1).modes, n = ι.1.1 := by
  obtain ⟨c, S, hco, hS, hcl⟩ := (hcc.layouts_valid K).layout_valid ι.1 ι.2
  refine ⟨hcl.order_eq.trans hco, fun n hn => ?_⟩
  rw [hcl.modes_eq, hS] at hn
  simpa using hn

theorem gaugeSum_zeroLabel_im {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (hGc : T.gauge.Conditions) (hG : T.FieldGaugeHolds) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space)
    (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) (h0 : d.1.1 = 0) :
    (∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K c (Sum.inl (Sum.inl d))).im = 0 := by
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro c _
  rw [gaugeDir_cell]
  by_cases hd : T.gauge.dir c d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2) = 0
  · simp [hd]
  · obtain ⟨hl, -⟩ := T.gauge.dir_support hd
    have hself := hGc.conj_self c (hl.symm.trans h0)
    have hre : (T.fieldGauge c v G H Pg).im = 0 := by
      have := hG.conj v G H Pg c
      rw [hself] at this
      exact Complex.conj_eq_iff_im.mp this.symm
    simp only [GaugeKey.GaugeKeyValues.dir, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hre]
    ring

theorem fieldShifted_zeroLabel_im {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (hcc : CellCalculusConditions D R) (hGc : T.gauge.Conditions) (hG : T.FieldGaugeHolds) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (Pg : ℝ → Space → Space) (κ : Fin k → ℝ) (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K))
    (h0 : d.1.1 = 0) : (T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d))).im = 0 := by
  have hm := (layout_facts hcc K d.1).2
  have ht : labelTime d.1.1 = 0 := by rw [h0]; rfl
  rw [fieldShifted_cell, Complex.add_im, gaugeSum_zeroLabel_im T hGc hG v G H Pg K d h0, ht,
    Internal.DatumConj.headHarmonic_zero_im _ (fun n hn => by rw [hm n hn, h0]; rfl)]
  simp

theorem conj_gaugeSum_swap {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (hGc : T.gauge.Conditions) (hG : T.FieldGaugeHolds) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (K : Fin D.mesh.count)
    (s : CellVar D.mesh K (R.layouts K)) :
    ∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K (T.gauge.conjClass c) (Sum.inl (Sum.inl s))
      = conj (∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K c (Sum.inl (Sum.inl s))) := by
  have hinv : Function.Involutive T.gauge.conjClass := hGc.conj_invol
  rw [map_sum, ← Equiv.sum_comp hinv.toPerm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [Function.Involutive.coe_toPerm, hinv c, map_mul, conj_gaugeDir, hG.conj v G H Pg c]

end Internal.LeafRows

namespace Internal.LeafRows

theorem gaugeSum_deleted {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R)
    (hGc : T.gauge.Conditions) (hG : T.FieldGaugeHolds) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (K : Fin D.mesh.count)
    (d s : CellVar D.mesh K (R.layouts K)) (hl : s.1.1 = -d.1.1)
    (hcd : ConjDatum ((R.layouts K).layout d.1.1) ((R.layouts K).layout s.1.1) d.2 s.2)
    (hdel : T.gauge.DeletedOmitted d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2)) :
    ∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K c (Sum.inl (Sum.inl d))
      = conj (∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K c (Sum.inl (Sum.inl s))) := by
  obtain ⟨e, he⟩ := hdel
  obtain ⟨rad, lev, lo, hi, t, dd, hp⟩ := hGc.deleted_pressure e
  rw [he] at hp
  have hk : keyOf ((R.layouts K).layout d.1.1) d.2 = SkeletonKey.pressure 0 rad lev lo hi t dd := hp
  have hks := Internal.DatumConj.keyOf_conj_of_modeZero _ _ d.2 s.2 hcd ⟨rad, lev, lo, hi, t, dd, hk⟩
  have he' : T.gauge.deletedKey (T.gauge.conjClass e) = (s.1.1, keyOf ((R.layouts K).layout d.1.1) d.2) := by
    refine Prod.ext ?_ ?_
    · rw [hGc.deleted_label, hGc.conj_label, ← hGc.deleted_label, he, hl]
    · rw [hGc.deleted_conj, he]
  have h1 := hG.deleted v G H Pg e
  have h2 := hG.deleted v G H Pg (T.gauge.conjClass e)
  rw [he] at h1
  rw [he'] at h2
  have ht : labelTime s.1.1 = -labelTime d.1.1 := by rw [hl, labelTime_neg]
  have hkc : keyHarmonic T.keyLayout (labelTime s.1.1) v G H Pg (keyOf ((R.layouts K).layout d.1.1) d.2)
      = conj (keyHarmonic T.keyLayout (labelTime d.1.1) v G H Pg (keyOf ((R.layouts K).layout d.1.1) d.2)) := by
    rw [ht]
    exact keyHarmonic_negFreq_eq_conj _ _ _ _ _ _ _ (by rw [hk]; rfl)
  simp only [TreeEntry.fieldKey] at h1 h2
  have hgs : ∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K c (Sum.inl (Sum.inl s))
      = ∑ c, T.fieldGauge c v G H Pg * T.gauge.dir c s.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2) := by
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [gaugeDir_cell, hks]
  have h2' := congrArg conj h2
  rw [map_add, hkc, Complex.conj_conj, map_zero] at h2'
  rw [hgs]
  show ∑ c, T.fieldGauge c v G H Pg * T.gauge.dir c d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2) = _
  linear_combination h1 - h2'

theorem gaugeDir_transport {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
    (W : RowEntry D R T) (htr : T.GaugeRowTransport W.rowVec) (K : Fin D.mesh.count)
    (d s : CellVar D.mesh K (R.layouts K)) (r i : T.Slaved)
    (hvec : W.rowVec K d = partVec (some r) (some i) true)
    (hrc : T.evalCell r = some ⟨K, s⟩) (hri : T.evalImag r = false)
    (hic : T.evalCell i = some ⟨K, s⟩) (hii : T.evalImag i = true)
    (hdel : ¬ T.gauge.DeletedOmitted d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2)) (c : Fin T.gauge.count) :
    T.gaugeDir K c (Sum.inl (Sum.inl d)) = T.gaugeDir K (T.gauge.conjClass c) (Sum.inl (Sum.inl s)) := by
  let _ := T.slavedFintype
  have h := htr K d c hdel
  rw [hvec, sum_partVec_two] at h
  rw [h]
  simp only [TreeEntry.varPartDir, hri, hii, varDir_cell T _ hrc, varDir_cell T _ hic, ite_true,
    Bool.false_eq_true, ite_false]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

end Internal.LeafRows

open Internal.LeafRows in
/-- A leaf row applied to the global data gives the shifted datum of its cell variable. Under
`CellCalculusConditions D R`, `T.gauge.Conditions`, `T.FieldGaugeHolds` and
`T.GaugeRowTransport W.rowVec`, for all fields and every `W.LeafRow K d cj source re im`:
`W.rowValue K d (T.fieldData v G H Pg κ) = T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d))`. The
proof writes the row value as the real part of the shifted datum of `source` plus `±i` times its
imaginary part (`sum_partVec_two`), where the datum of `d` is that of `source` or, for the opposite
label, its conjugate (`headHarmonic_negLabel`, `gaugeDir_transport`), and a row without imaginary
part has a real datum (`fieldShifted_zeroLabel_im`). -/
theorem leafRow_fields {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
    (W : RowEntry D R T) (hcc : CellCalculusConditions D R) (hGc : T.gauge.Conditions) (hG : T.FieldGaugeHolds)
    (htr : T.GaugeRowTransport W.rowVec) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (κ : Fin k → ℝ)
    (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) (cj : Bool) (source : CellVar D.mesh K (R.layouts K))
    (re im : Option T.Slaved) (hw : W.LeafRow K d cj source re im) :
    W.rowValue K d (T.fieldData v G H Pg κ) = T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d)) := by
  let _ := T.slavedFintype
  obtain ⟨hs0, hs1, hsome, hre, him, hnone, hvec⟩ := hw
  obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hrc, hri⟩ := hre r rfl
  have hfr : ((T.fieldData v G H Pg κ r : ℝ) : ℂ)
      = ((T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl source))).re : ℂ) := by
    rw [fieldData_cell T v G H Pg κ hrc, hri]
    rfl
  rw [rowValue_sum, hvec]
  cases cj with
  | false =>
    have hsd := hs0 rfl
    subst hsd
    cases im with
    | none =>
      have h0 := hnone rfl
      rw [sum_partVec_one, hfr]
      apply Complex.ext <;> simp [fieldShifted_zeroLabel_im T hcc hGc hG v G H Pg κ K _ h0]
    | some i =>
      obtain ⟨hic, hii⟩ := him i rfl
      have hfi : ((T.fieldData v G H Pg κ i : ℝ) : ℂ)
          = ((T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl source))).im : ℂ) := by
        rw [fieldData_cell T v G H Pg κ hic, hii]
        rfl
      rw [sum_partVec_two, hfr, hfi]
      apply Complex.ext <;> simp
  | true =>
    obtain ⟨hl, hcd⟩ := hs1 rfl
    have hord : ((R.layouts K).layout source.1.1).order = ((R.layouts K).layout d.1.1).order := by
      rw [(layout_facts hcc K source.1).1, (layout_facts hcc K d.1).1]
    have ht : labelTime source.1.1 = -labelTime d.1.1 := by rw [hl, labelTime_neg]
    have hhead : headHarmonic ((R.layouts K).layout d.1.1) (labelTime d.1.1) v G H Pg d.2
        = conj (headHarmonic ((R.layouts K).layout source.1.1) (labelTime source.1.1) v G H Pg source.2) := by
      rw [ht, Internal.DatumConj.headHarmonic_negLabel _ _ hord (labelTime d.1.1) v G H Pg d.2 source.2 hcd,
        Complex.conj_conj]
    have hfs : ∀ hg : ∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K c (Sum.inl (Sum.inl d))
          = conj (∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K c (Sum.inl (Sum.inl source))),
        T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d)) = conj (T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl source))) := by
      intro hg
      rw [fieldShifted_cell T v G H Pg κ K d, fieldShifted_cell T v G H Pg κ K source, hhead, hg, map_add]
    cases im with
    | none =>
      have h0 := hnone rfl
      have hs0' : source.1.1 = 0 := by rw [hl, h0]; rfl
      have hsd : source.1.1 = d.1.1 := by rw [hs0', h0]; rfl
      have hg : ∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K c (Sum.inl (Sum.inl d))
          = conj (∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K c (Sum.inl (Sum.inl source))) := by
        rw [Complex.conj_eq_iff_im.mpr (gaugeSum_zeroLabel_im T hGc hG v G H Pg K source hs0')]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [gaugeDir_cell, gaugeDir_cell, Internal.DatumConj.dir_keyOf_conj _ _ _ _ _ d.2 source.2 hcd, hsd]
      rw [sum_partVec_one, hfr, hfs hg]
      have hz := fieldShifted_zeroLabel_im T hcc hGc hG v G H Pg κ K source hs0'
      apply Complex.ext <;> simp [hz]
    | some i =>
      obtain ⟨hic, hii⟩ := him i rfl
      have hfi : ((T.fieldData v G H Pg κ i : ℝ) : ℂ)
          = ((T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl source))).im : ℂ) := by
        rw [fieldData_cell T v G H Pg κ hic, hii]
        rfl
      have hg : ∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K c (Sum.inl (Sum.inl d))
          = conj (∑ c, T.fieldGauge c v G H Pg * T.gaugeDir K c (Sum.inl (Sum.inl source))) := by
        by_cases hdel : T.gauge.DeletedOmitted d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2)
        · exact gaugeSum_deleted T hGc hG v G H Pg K d source hl hcd hdel
        · rw [← conj_gaugeSum_swap T hGc hG v G H Pg K source]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [gaugeDir_transport W htr K d source r i hvec hrc hri hic hii hdel c]
      rw [sum_partVec_two, hfr, hfi, hfs hg]
      apply Complex.ext <;> simp

section RowInduction

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}

/-- The step of the induction on the rank for the rows with the property `P`: a row matches the
fields if the rows of lower rank in its cell do. For all fields with
`GaugeKey.fieldHyp D q v G H g Pg`, every `κ`, every cell `K` and every `d` with `P K d`, if
`W.rowValue K d' (T.fieldData v G H Pg κ) = T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d'))` for
every `d'` with `W.rank K d' < W.rank K d` that is not unused, then the same equality holds at `d`.
-/
def RowKindMatch (W : RowEntry D R T) (P : ∀ K : Fin D.mesh.count, CellVar D.mesh K (R.layouts K) → Prop) : Prop :=
  ∀ (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g Pg : ℝ → Space → Space),
    GaugeKey.fieldHyp D q v G H g Pg → ∀ (κ : Fin k → ℝ) (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)),
      P K d →
      (∀ d' : CellVar D.mesh K (R.layouts K), W.rank K d' < W.rank K d → ¬ (W.reason K d').IsUnused →
        W.rowValue K d' (T.fieldData v G H Pg κ) = T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d'))) →
      W.rowValue K d (T.fieldData v G H Pg κ) = T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d))

def IsKeyRow (W : RowEntry D R T) (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) : Prop :=
  ∃ rd re im, W.KeyRow K d rd re im

def IsSplitRow (W : RowEntry D R T) (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) : Prop :=
  ∃ w, W.SplitRow K d w

def IsFluxRow (W : RowEntry D R T) (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) : Prop :=
  ∃ w, W.FluxRow K d w

def IsDerivedRow (W : RowEntry D R T) (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) : Prop :=
  ∃ rows mult, W.DerivedRow K d rows mult

def IsNormalRow (W : RowEntry D R T) (K : Fin D.mesh.count) (d : CellVar D.mesh K (R.layouts K)) : Prop :=
  ∃ pcoef pdeg, W.NormalRow K d pcoef pdeg

end RowInduction

/-- The nineteen hypotheses of `RowsMatchFieldsHolds` as one structure. Among them are the mode
class, the valid mesh, the cell calculus conditions, the gauge and key conditions of the tree entry
`T` and `TreeRowConditions D R e T W`. Ten of them are propositions that do not depend on the data,
from `HarmonicRelationsStatement` to `Bridge.ScalarPlaneFlipHolds`. -/
structure RowMatchHypotheses (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ) (T : TreeEntry D R)
    (W : RowEntry D R T) : Prop where
  mode_class : Bridge.IsModeClass D.cert.symmetries D.azimuthOrder
  mesh_valid : IsCellMesh D.mesh
  cell_conditions : CellCalculusConditions D R
  relations : HarmonicRelationsStatement
  strip_trace : Bridge.StripMomentTraceHolds
  trace_match : Bridge.TraceMatchHolds
  trace_height : Bridge.TraceHeightHolds
  corner_trace : Bridge.CornerTraceHolds
  corner_match : Bridge.CornerMatchHolds
  height_deriv : Bridge.ModeHeightDerivHolds
  strip_flip : Bridge.StripDataFlipHolds
  corner_flip : Bridge.CornerDataFlipHolds
  plane_flip : Bridge.ScalarPlaneFlipHolds
  pressure : PressureFacts D
  gauge_keys : T.GaugeKeyConditions
  real_keys : T.RealKeyConditions
  field_gauge : T.FieldGaugeHolds
  transport : T.GaugeRowTransport W.rowVec
  rows : TreeRowConditions D R e T W

def KeyRowsMatchHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
    (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → RowKindMatch W (IsKeyRow W)

def SplitRowsMatchHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
    (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → RowKindMatch W (IsSplitRow W)

def FluxRowsMatchHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
    (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → RowKindMatch W (IsFluxRow W)

def DerivedRowsMatchHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
    (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → RowKindMatch W (IsDerivedRow W)

def NormalRowsMatchHolds : Prop :=
  ∀ {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM) (R : CellCalculusEntry D) (e : ℝ)
    (T : TreeEntry D R) (W : RowEntry D R T), RowMatchHypotheses D R e T W → RowKindMatch W (IsNormalRow W)

/-- The rows match the fields if the rows of the kinds key, split, flux, derived and normal do.
Given `RowMatchHypotheses D R e T W` and `RowKindMatch W P` for `P` equal to `IsKeyRow W`,
`IsSplitRow W`, `IsFluxRow W`, `IsDerivedRow W` and `IsNormalRow W`, the conclusion is
`RowsMatchFields D R T W`: every row that is not unused maps the field data to the shifted datum of
its variable. The proof is an induction on the rank `W.rank K d`: `justified` of `TreeRowConditions`
gives the kind of the row, the five hypotheses treat their kinds with the rows of lower rank, and
`leafRow_fields` treats the leaf rows. -/
theorem rowsMatchFields_of_kinds {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {e : ℝ}
    {T : TreeEntry D R} {W : RowEntry D R T} (h : RowMatchHypotheses D R e T W)
    (hkey : RowKindMatch W (IsKeyRow W)) (hsplit : RowKindMatch W (IsSplitRow W))
    (hflux : RowKindMatch W (IsFluxRow W)) (hder : RowKindMatch W (IsDerivedRow W))
    (hnorm : RowKindMatch W (IsNormalRow W)) : RowsMatchFields D R T W := by
  intro q hq v G H g hpert Pg hP hflip κ K
  have hfh : GaugeKey.fieldHyp D q v G H g Pg := ⟨hq, h.mode_class, hpert, hP, hflip⟩
  suffices main : ∀ (n : ℕ) (d : CellVar D.mesh K (R.layouts K)), W.rank K d < n → ¬ (W.reason K d).IsUnused →
      W.rowValue K d (T.fieldData v G H Pg κ) = T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d)) by
    intro d hd
    exact main _ d (Nat.lt_succ_self _) hd
  intro n
  induction n with
  | zero => intro d hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro d hlt hd
    have hprev : ∀ d' : CellVar D.mesh K (R.layouts K), W.rank K d' < W.rank K d → ¬ (W.reason K d').IsUnused →
        W.rowValue K d' (T.fieldData v G H Pg κ) = T.fieldShifted K v G H Pg κ (Sum.inl (Sum.inl d')) :=
      fun d' hr hu => ih d' (by omega) hu
    have hj := h.rows.justified K d
    unfold RowEntry.Accounted at hj
    split at hj
    · exact hkey q v G H g Pg hfh κ K d ⟨_, _, _, hj⟩ hprev
    · exact hsplit q v G H g Pg hfh κ K d ⟨_, hj⟩ hprev
    · exact hflux q v G H g Pg hfh κ K d ⟨_, hj⟩ hprev
    · exact hder q v G H g Pg hfh κ K d ⟨_, _, hj⟩ hprev
    · exact hnorm q v G H g Pg hfh κ K d ⟨_, _, hj⟩ hprev
    · exact leafRow_fields W h.cell_conditions h.gauge_keys.values h.field_gauge h.transport v G H Pg κ K d _ _ _ _ hj
    · next hw => exact absurd (by rw [hw]; exact trivial) hd

/-- The five propositions for the kinds of rows give `RowsMatchFieldsHolds`. The hypotheses are
`KeyRowsMatchHolds`, `SplitRowsMatchHolds`, `FluxRowsMatchHolds`, `DerivedRowsMatchHolds` and
`NormalRowsMatchHolds`. The proof packs the nineteen hypotheses of `RowsMatchFieldsHolds` into
`RowMatchHypotheses` and applies `rowsMatchFields_of_kinds` to the five propositions at these
hypotheses. -/
theorem rowsMatchFieldsHolds_of_kinds (hkey : KeyRowsMatchHolds) (hsplit : SplitRowsMatchHolds)
    (hflux : FluxRowsMatchHolds) (hder : DerivedRowsMatchHolds) (hnorm : NormalRowsMatchHolds) :
    RowsMatchFieldsHolds := by
  intro k C nE nM D R e T W h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have h : RowMatchHypotheses D R e T W :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  exact rowsMatchFields_of_kinds h (hkey D R e T W h) (hsplit D R e T W h) (hflux D R e T W h)
    (hder D R e T W h) (hnorm D R e T W h)

/-- If the rows match the fields, they match the state of every admissible tuple, taken with its
chosen pressure. That is, under `PressureFacts D`, `PressureRecovered D` and
`ChosenPressureFlips D`, `RowsMatchFields D R T W` implies `RowsMatchState D R T W`. This is the
proposition `RowsMatchStateOfFieldsHolds`. -/
theorem rowsMatchStateOfFields_holds : RowsMatchStateOfFieldsHolds := by
  intro k C nE nM D R T W _ hP hC hF q hq x K d hd
  exact hF q hq x.v x.G x.H x.g x.perturbation (chosenPressure D x) (hP q hq x) (hC q hq x) x.κ K d hd

end Assembly

end CertCell

end Breakdown
