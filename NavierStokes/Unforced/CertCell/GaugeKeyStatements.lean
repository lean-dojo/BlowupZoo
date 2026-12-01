/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.TopStatements
public import NavierStokes.Unforced.CertCell.GaugeKeyValues
public import NavierStokes.Unforced.CertCell.StatementDefs

/-!
# The gauge statement: what the tree may omit from the data of a perturbation

Some parts of the key values of a perturbation have no variable in the tree, which is harmless only
if these parts vanish for every perturbation. The main result is
`Breakdown.CertCell.TreeEntry.fieldGaugeHolds_of`: if the gauge values satisfy their conditions and
four inputs on the key values hold, then the gauge statement `FieldGaugeHolds` holds. The inputs are
`FieldKeyConjHolds`, `FieldRealLabelZero`, `FieldPlanePairZero` and `FieldPlaneOddZero`, and
`NavierStokes.Unforced.CertCell.CellLayerClosed` applies the theorem to their proofs.

## Motivation

The tree certificate reads real variables off a perturbation: real and imaginary parts of
the key values of each label, with the pressure keys shifted by the gauge. Some parts have
no variable in the tree. This is harmless only if these parts vanish for every perturbation.
This module states the facts that make it so and derives the gauge statement from them. It
serves the cell layer, which derives the coercive estimate of an extended certificate from
a cell system (question `unforced`).

## The idea

The shifted key value is `fieldKey = keyHarmonic + Σ_c fieldGauge c · dir c`, where the
coefficients `fieldGauge c` are chosen so that the shifted value vanishes at the deleted key
of each gauge class. A key on the plane `z = 0` has a plane sign `±1`, the sign by which its
datum changes under `z ↦ −z`. A part of a key value is omitted in four cases: the imaginary
part for the label zero; for a label with time frequency zero and a key on the plane, the
imaginary part if the plane sign is `+1` and the real part if it is `−1`; the whole value for
a label of angular index zero and a key on the plane with sign `−1`; and the deleted keys.
The first three are consequences of symmetries of the perturbation: the field is real, and
it is invariant under `z ↦ −z`. The gauge directions do not meet the second and third case,
and in the first case the gauge coefficient is real because the class is its own conjugate.

## Main results

* **definition** `Breakdown.CertCell.TreeEntry.FieldGaugeHolds`: the structure of three
  facts: `FieldGaugeConj`, `FieldDeletedZero` and `FieldKeyPartZero`.
* **definition** `Breakdown.CertCell.TreeEntry.FieldGaugeConj`,
  `Breakdown.CertCell.TreeEntry.FieldDeletedZero`,
  `Breakdown.CertCell.TreeEntry.FieldKeyPartZero`: the gauge coefficient of the conjugate class
  is the conjugate; the shifted value at each deleted key is zero; every omitted part of a
  shifted key value is zero, for fields that satisfy `fieldHyp`.
* **definition** `Breakdown.CertCell.TreeEntry.FieldKeyConjHolds`,
  `Breakdown.CertCell.TreeEntry.FieldRealLabelZero`,
  `Breakdown.CertCell.TreeEntry.FieldPlanePairZero`,
  `Breakdown.CertCell.TreeEntry.FieldPlaneOddZero`: the four inputs: conjugation of the key
  values under `ν ↦ −ν`, and the vanishing of the omitted parts in the first three cases.
* **definition** `Breakdown.CertCell.GaugeKey.fieldHyp`: the parameter lies in the parameter
  set, the symmetry set is a mode class, `(v, G, H, g)` is a perturbation, and `Pg` is a
  periodic pressure that is compatible with the reflection.
* **all** `Breakdown.CertCell.TreeEntry.fieldGaugeHolds_of`: if the gauge values satisfy their
  conditions and the four inputs hold, then `T.FieldGaugeHolds` holds.
* **all** `Breakdown.CertCell.TreeEntry.fieldDeletedZero_of`,
  `Breakdown.CertCell.TreeEntry.fieldGaugeConj_of`,
  `Breakdown.CertCell.TreeEntry.fieldKeyPartZero_of`: the three facts, each from the conditions
  on the gauge values and the inputs it needs.
* **general lemma** `Breakdown.CertCell.TreeEntry.fieldGauge_eq`, `Breakdown.CertCell.labelTime_neg`
  (in `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`): the gauge coefficient is
  `shiftValue` of the key values at the deleted keys; `labelTime (−ι) = −labelTime ι`.

The module has 7 further declarations, most of which state and prove the same facts for an
admissible tuple with its chosen pressure; they are not listed.

## Relations

The gauge values, their conditions and the omitted parts are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`, `fieldGauge` and `fieldKey` in
`NavierStokes.Unforced.CertCell.TopStatements`, and the algebra of the shift in
`NavierStokes.Unforced.CertCell.GaugeKeyValues`. The four inputs are proved in
`NavierStokes.Unforced.CertCell.GaugeKeyConj`, `NavierStokes.Unforced.CertCell.GaugeKeyRealLabel`,
`NavierStokes.Unforced.CertCell.GaugePlanePair` and `NavierStokes.Unforced.CertCell.GaugePlaneOdd`.
`Breakdown.CertCell.fieldGauge_closed` (`NavierStokes.Unforced.CertCell.CellLayerClosed`) applies
`fieldGaugeHolds_of`, and the `RowsMatch` modules use `FieldGaugeHolds`.

## What stays open

The four inputs are hypotheses of `fieldGaugeHolds_of`; they are proved in the modules named
above. The conditions on the gauge values are conditions on the data of a cell system.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace GaugeKey

variable {k : ℕ} {C : Type} {nE nM : ℕ}

/-- The hypotheses on the fields in the gauge statements, for cell layer data `D` and a parameter
`q`. The parameter lies in the parameter set, the symmetry set is a mode class, `(v, G, H, g)` is a
perturbation, and `Pg` is a periodic pressure that commutes with the flip `flipPoint` almost
everywhere. -/
def fieldHyp (D : CellLayerData k C nE nM) (q : Fin k → ℝ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g Pg : ℝ → Space → Space) : Prop :=
  q ∈ D.cert.params ∧ Bridge.IsModeClass D.cert.symmetries D.azimuthOrder ∧
    IsPerturbation D.cert.symmetries (D.cert.period q) v G H g ∧
    CellCalculus.IsPeriodicPressure Pg ∧ ∀ᵐ z : ℝ × Space, Pg z.1 (flipPoint z.2) = flipPoint (Pg z.1 z.2)

end GaugeKey

namespace TreeEntry

open CellCert.CellCoordinates

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
  (T : TreeEntry D R)

def FieldKeyConjHolds : Prop :=
  ∀ (ν : ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (key : SkeletonKey),
    GaugeKey.keyMode key = some 0 →
      keyHarmonic T.keyLayout (-ν) v G H Pg key = (starRingEnd ℂ) (keyHarmonic T.keyLayout ν v G H Pg key)

def FieldRealLabelZero : Prop :=
  ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (key : SkeletonKey),
    GaugeKey.keyMode key = some 0 → (keyHarmonic T.keyLayout 0 v G H Pg key).im = 0

def FieldPlanePairZero : Prop :=
  ∀ (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g Pg : ℝ → Space → Space),
    GaugeKey.fieldHyp D q v G H g Pg → ∀ (ι : ℤ × ℤ) (key : SkeletonKey) (imag : Bool),
      GaugeKey.PlanePairOmitted ι key imag → GaugeKey.KeyInHalfPlane key → GaugeKey.keyPart imag (keyHarmonic T.keyLayout (labelTime ι) v G H Pg key) = 0

def FieldPlaneOddZero : Prop :=
  ∀ (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g Pg : ℝ → Space → Space),
    GaugeKey.fieldHyp D q v G H g Pg → ∀ (ι : ℤ × ℤ) (key : SkeletonKey),
      GaugeKey.PlaneOddOmitted ι key → GaugeKey.KeyInHalfPlane key → keyHarmonic T.keyLayout (labelTime ι) v G H Pg key = 0

def FieldGaugeConj : Prop :=
  ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (c : Fin T.gauge.count),
    T.fieldGauge (T.gauge.conjClass c) v G H Pg = (starRingEnd ℂ) (T.fieldGauge c v G H Pg)

def FieldDeletedZero : Prop :=
  ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (e : Fin T.gauge.count),
    T.fieldKey v G H Pg (T.gauge.deletedKey e).1 (T.gauge.deletedKey e).2 = 0

def FieldKeyPartZero : Prop :=
  ∀ (q : Fin k → ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g Pg : ℝ → Space → Space),
    GaugeKey.fieldHyp D q v G H g Pg → ∀ (ι : ℤ × ℤ) (key : SkeletonKey) (imag : Bool),
      T.KeyPartOmitted ι key imag → GaugeKey.keyPart imag (T.fieldKey v G H Pg ι key) = 0

/-- The gauge statement of a tree entry `T`: the three propositions `FieldGaugeConj`,
`FieldDeletedZero` and `FieldKeyPartZero` as the fields of one structure. They say that the gauge
coefficient of the conjugate class is the conjugate, that the shifted value at each deleted key is
zero, and that every omitted part of a shifted key value is zero for fields that satisfy `fieldHyp`.
-/
structure FieldGaugeHolds : Prop where
  conj : T.FieldGaugeConj
  deleted : T.FieldDeletedZero
  omitted : T.FieldKeyPartZero

theorem fieldGauge_eq (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (c : Fin T.gauge.count) :
    T.fieldGauge c v G H Pg = T.gauge.shiftValue (fun e => keyHarmonic T.keyLayout (labelTime (T.gauge.deletedKey e).1)
      v G H Pg (T.gauge.deletedKey e).2) c := rfl

theorem fieldDeletedZero_of (hG : T.gauge.Conditions) : T.FieldDeletedZero := by
  intro v G H Pg e
  simp only [fieldKey, T.fieldGauge_eq]
  exact T.gauge.deleted_shift_zero hG (fun e' => keyHarmonic T.keyLayout (labelTime (T.gauge.deletedKey e').1)
    v G H Pg (T.gauge.deletedKey e').2) e

theorem fieldGaugeConj_of (hG : T.gauge.Conditions) (hK : T.FieldKeyConjHolds) : T.FieldGaugeConj := by
  intro v G H Pg c
  rw [T.fieldGauge_eq, T.fieldGauge_eq]
  apply T.gauge.shift_conj hG
  intro e
  obtain ⟨rad, lev, lo, hi, t, d, hd⟩ := hG.deleted_pressure e
  have hl : (T.gauge.deletedKey (T.gauge.conjClass e)).1 = -(T.gauge.deletedKey e).1 := by
    rw [hG.deleted_label, hG.deleted_label, hG.conj_label]
  simp only [hl, hG.deleted_conj, labelTime_neg]
  apply hK
  rw [hd]; rfl

theorem fieldKeyPartZero_of (hG : T.gauge.Conditions) (hc : T.FieldGaugeConj) (h0 : T.FieldRealLabelZero)
    (h1 : T.FieldPlanePairZero) (h2 : T.FieldPlaneOddZero) : T.FieldKeyPartZero := by
  intro q v G H g Pg hyp ι key imag h
  rcases h with h | ⟨h, hgeo⟩ | ⟨h, hgeo⟩ | ⟨e, he⟩
  · obtain ⟨rfl, hm, rfl⟩ := h
    have hlt : labelTime (0 : ℤ × ℤ) = 0 := by simp [labelTime]
    simp only [GaugeKey.keyPart, ite_true, fieldKey, Complex.add_im, Complex.im_sum, hlt]
    rw [h0 v G H Pg key hm, zero_add]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hd : T.gauge.dir c 0 key = 0
    · simp [hd]
    · obtain ⟨hl, -⟩ := T.gauge.dir_support hd
      have hself := hG.conj_self c hl.symm
      have hre : (T.fieldGauge c v G H Pg).im = 0 := by
        have := hc v G H Pg c
        rw [hself] at this
        exact Complex.conj_eq_iff_im.mp this.symm
      simp only [GaugeKey.GaugeKeyValues.dir, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hre]
      ring
  · have hz : ∀ c, T.gauge.dir c ι key = 0 := by
      intro c
      by_contra hd
      obtain ⟨hl, -⟩ := T.gauge.dir_support hd
      have ha := hG.label_axis c
      rw [← hl] at ha
      obtain ⟨h1', h2', -⟩ := h
      omega
    simp only [fieldKey, hz, mul_zero, Finset.sum_const_zero, add_zero]
    exact h1 q v G H g Pg hyp ι key imag h hgeo
  · have hz : ∀ c, T.gauge.dir c ι key = 0 := by
      intro c
      by_contra hd
      obtain ⟨-, rad, lev, lo, hi, t, d, rfl⟩ := T.gauge.dir_support hd
      obtain ⟨-, -, hs⟩ := h
      simp only [GaugeKey.planeSign] at hs
      split_ifs at hs; simp at hs; norm_num at hs
    simp only [fieldKey, hz, mul_zero, Finset.sum_const_zero, add_zero, h2 q v G H g Pg hyp ι key h hgeo]
    cases imag <;> simp [GaugeKey.keyPart]
  · have hz := T.fieldDeletedZero_of hG v G H Pg e
    rw [he] at hz
    simp [hz, GaugeKey.keyPart]

/-- The gauge statement `FieldGaugeHolds` of a tree entry follows from four inputs on the key
values. The hypotheses are the conditions on the gauge values and `FieldKeyConjHolds`,
`FieldRealLabelZero`, `FieldPlanePairZero` and `FieldPlaneOddZero`. The proof puts together the
three facts of the structure, each under the conditions on the gauge values:
`Breakdown.CertCell.TreeEntry.fieldGaugeConj_of` from `FieldKeyConjHolds`,
`Breakdown.CertCell.TreeEntry.fieldDeletedZero_of`, and
`Breakdown.CertCell.TreeEntry.fieldKeyPartZero_of` from the first of them and the last three inputs.
-/
theorem fieldGaugeHolds_of (hG : T.gauge.Conditions) (hK : T.FieldKeyConjHolds) (h0 : T.FieldRealLabelZero)
    (h1 : T.FieldPlanePairZero) (h2 : T.FieldPlaneOddZero) : T.FieldGaugeHolds :=
  ⟨T.fieldGaugeConj_of hG hK, T.fieldDeletedZero_of hG,
    T.fieldKeyPartZero_of hG (T.fieldGaugeConj_of hG hK) h0 h1 h2⟩

end TreeEntry

end CertCell

end Breakdown
