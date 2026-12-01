/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.GaugeKeyStatements
public import NavierStokes.Unforced.FracCell.ConjugateData
public import NavierStokes.Unforced.FracCell.MeshDataAffineModes

/-!
# The key values of the label zero are real

Among the complex data of a perturbation, those of the time harmonic zero with angular index zero
are real, so the tree has no variable for their imaginary parts.
`Breakdown.CertCell.TreeEntry.fieldRealLabelZero_holds` proves it for every tree entry `T`: for all
fields and every key with `keyMode key = some 0`, the imaginary part of
`keyHarmonic T.keyLayout 0 v G H Pg key` is zero. The sine harmonic of order zero is zero, and the
key value of the cosine harmonic is real for such a key.
`NavierStokes.Unforced.CertCell.CellLayerClosed` uses the theorem.

## Motivation

Among the complex data of a perturbation, those of the time harmonic zero with angular index
zero are real numbers. The tree therefore has no variable for their imaginary parts. This
module proves that these imaginary parts vanish. It serves the gauge statement of the cell
layer (question `unforced`).

## The idea

The sine harmonic of order zero of any field is zero, because `sin 0 = 0`. So the key value
of the harmonic zero is the key value of the cosine tuple plus `i` times the key value of
the zero tuple. The key values of the zero tuple vanish, and the key value of a real field
for a key of angular index zero is real. Hence the imaginary part is zero.

## Main results

* **all** `Breakdown.CertCell.TreeEntry.fieldRealLabelZero_holds`: every tree entry `T`
  satisfies `T.FieldRealLabelZero`: for all fields and every key with `keyMode key = some 0`,
  the imaginary part of `keyHarmonic T.keyLayout 0 v G H Pg key` is zero.
* **all** `Breakdown.CertCell.RealLabelZeroInternal.keyHarmonic_label_zero_im`: the same
  statement for an arbitrary cell layout.
* **general lemma** `Breakdown.CertCell.RealLabelZeroInternal.keyValue_real`: for a key of angular
  index zero, `keyValue L x key` equals its conjugate.

There are 14 further lemmas: the reality of the modes of angular index zero, the conjugate of
a pressure mode, and the vanishing of modes and moments of the zero tuple.

## Relations

`Breakdown.CertCell.TreeEntry.FieldRealLabelZero` is defined in
`NavierStokes.Unforced.CertCell.GaugeKeyStatements`. `Breakdown.CertCell.fieldGauge_closed`
(`NavierStokes.Unforced.CertCell.CellLayerClosed`) passes the result to
`Breakdown.CertCell.TreeEntry.fieldGaugeHolds_of`. Several lemmas repeat lemmas of
`NavierStokes.Unforced.CertCell.GaugeKeyConj` and
`NavierStokes.Unforced.CertCell.AssemblyTreeStateZero` in another namespace.

The module uses the shared lemmas `Breakdown.CertCell.CellCalculus.sinTuple_at_zero` of
`NavierStokes.Unforced.CertCell.CellCalculusStatements`, and `Breakdown.CertCell.keyValue_of_zero`
of `NavierStokes.Unforced.CertCell.TopStatements`.

## What stays open

Nothing: the statement is proved for all fields.
-/

@[expose] public section

open MeasureTheory ComplexConjugate

noncomputable section

namespace Breakdown

namespace CertCell

namespace RealLabelZeroInternal

open CellCert CellCert.CellCoordinates CellCert.CellFormula CellCert.CellAnalysis
open CellCert.CellFormula.ConjugateDataInternal

section Layout

variable (L : CellLayout) {j : ℕ} (x : Assembly.FieldTuple j)

theorem headPressure_real : (fun p => conj (headPressure L 0 x p)) = headPressure L 0 x := by
  funext p
  simp only [headPressure]
  rw [CellCert.CellFormula.conj_presMode, neg_zero]

/-- For a key of angular index zero, `keyValue L x key` equals its conjugate. -/
theorem keyValue_real (key : SkeletonKey) (h : GaugeKey.keyMode key = some 0) :
    conj (keyValue L x key) = keyValue L x key := by
  cases key with
  | velocity n rad lev lo hi t a d =>
      simp only [GaugeKey.keyMode, Option.some.injEq] at h
      subst h
      simp only [keyValue]
      rw [conj_segMoment, CellCert.CellFormula.velMode_real, CellCert.CellFormula.gradModeOf_real, CellCert.CellFormula.gradModeOf_real]
  | gradient n rad lev lo hi t a d =>
      simp only [GaugeKey.keyMode, Option.some.injEq] at h
      subst h
      simp only [keyValue]
      split_ifs
      · rw [conj_segMoment, CellCert.CellFormula.gradModeOf_real, CellCert.CellFormula.secondModeOf_real, CellCert.CellFormula.secondModeOf_real]
      · rw [conj_segMoment, CellCert.CellFormula.gradModeOf_real, CellCert.CellFormula.secondModeOf_real, CellCert.CellFormula.secondModeOf_real]
  | pressure n rad lev lo hi t d =>
      simp only [GaugeKey.keyMode, Option.some.injEq] at h
      subst h
      simp only [keyValue]
      rw [conj_segMoment, headPressure_real, CellCert.CellFormula.pressureGradMode_real, CellCert.CellFormula.pressureGradMode_real]
  | corner n p a =>
      simp only [GaugeKey.keyMode, Option.some.injEq] at h
      subst h
      simp only [keyValue]
      rw [conj_corner, CellCert.CellFormula.velMode_real, CellCert.CellFormula.gradModeOf_real, CellCert.CellFormula.gradModeOf_real, CellCert.CellFormula.secondModeOf_real]
  | stream p =>
      simp only [keyValue]
      rw [conj_heightStrip, CellCert.CellFormula.velMode_real, CellCert.CellFormula.gradModeOf_real]
  | private_ =>
      simp [keyValue]

end Layout

/-- For every cell layout `L`, all fields and every key with `keyMode key = some 0`, the imaginary
part of `keyHarmonic L 0 v G H Pg key` is zero. -/
theorem keyHarmonic_label_zero_im (L : CellLayout) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (key : SkeletonKey)
    (h : GaugeKey.keyMode key = some 0) : (keyHarmonic L 0 v G H Pg key).im = 0 := by
  simp only [keyHarmonic, CellCalculus.sinTuple_at_zero, keyValue_of_zero, mul_zero, add_zero]
  exact Complex.conj_eq_iff_im.mp (keyValue_real L _ key h)

end RealLabelZeroInternal

namespace TreeEntry

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- Every tree entry `T` satisfies `T.FieldRealLabelZero`. That is, for all fields `v`, `G`, `H`,
`Pg` and every key with `keyMode key = some 0`, the imaginary part of
`keyHarmonic T.keyLayout 0 v G H Pg key` is zero. -/
theorem fieldRealLabelZero_holds (T : TreeEntry D R) : T.FieldRealLabelZero :=
  fun v G H Pg key h => RealLabelZeroInternal.keyHarmonic_label_zero_im T.keyLayout v G H Pg key h

end TreeEntry

end CertCell

end Breakdown
