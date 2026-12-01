/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.GaugeKeyConj

/-!
# Cell data of opposite angular index and opposite time frequency are complex conjugates

For a real field the angular mode of index `-n` is the complex conjugate of the mode of index `n`,
and the data of a cell inherit this.
`Breakdown.CertCell.Assembly.Internal.DatumConj.headHarmonic_negLabel` is the rule with the time
frequency: for layouts of the same order and `ConjDatum L L' d d'`, `headHarmonic L' (-ν) v G H Pg
d' = conj (headHarmonic L ν v G H Pg d)`. `Breakdown.CertCell.Assembly.leafRow_fields` in
`NavierStokes.Unforced.CertCell.RowsMatchAssemble` uses it for a row that reads a cell variable
through the variable of the opposite label.

## Motivation

A row of the tree entry may read a cell variable through the variable of the opposite label,
with a complex conjugation. This is right because the fields are real. This module proves
the conjugation rule for the data of a cell layout. It serves the leaf rows in the proof
that the rows match the fields, in the cell layer (question `unforced`).

## The idea

For a real field the angular mode of index `-n` is the complex conjugate of the mode of
index `n`. The data of a cell are integrals of modes against real polynomials, so the datum
at index `-n` is the conjugate of the datum at index `n`. `ConjDatum L L' d d'` says that
`d'` is the datum of the layout `L'` at the same place as the datum `d` of `L`, with the
opposite angular index. The data of a time frequency `ν` are those of the cosine harmonic
plus `i` times those of the sine harmonic. Replacing `ν` by `-ν` keeps the cosine harmonic
and changes the sign of the sine harmonic, and the data are odd in the field. Together:
`headHarmonic L' (-ν) d' = conj (headHarmonic L ν d)`. For angular index zero and
frequency zero the datum is real. The gauge directions depend only on the key of a datum,
which conjugate data share up to the angular index.

## Main results

* **general lemma** `Breakdown.CertCell.Assembly.Internal.DatumConj.headHarmonic_negLabel`: for
  layouts `L`, `L'` of the same order, all fields and `ConjDatum L L' d d'`,
  `headHarmonic L' (-ν) v G H Pg d' = conj (headHarmonic L ν v G H Pg d)`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.DatumConj.headHarmonic_zero_im`: if every
  angular index of `L` is zero, `headHarmonic L 0 v G H Pg d` has imaginary part zero.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.DatumConj.headData_conj`: for one field
  tuple `x`, `headData L' x d' = conj (headData L x d)` for conjugate data.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.DatumConj.headData_negField`:
  `headData L (-x) d = -headData L x d`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.DatumConj.presMode_negMode`:
  `presMode m (-n) P r z = conj (presMode m n P r z)`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.DatumConj.dir_keyOf_conj`: for gauge key
  values `Γ` and conjugate data, `Γ.dir c ι (keyOf L' d') = Γ.dir c ι (keyOf L d)`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.DatumConj.keyOf_conj_of_modeZero`: if the
  key of `d` is a pressure key of angular index zero, conjugate data have the same key.

There are 4 further public declarations.

## Relations

`Breakdown.CertCell.headData` and `Breakdown.CertCell.headHarmonic` are defined in
`NavierStokes.Unforced.CertCell.TopStatements`, and
`Breakdown.CertCell.Assembly.ConjDatum` in `NavierStokes.Unforced.CertCell.StatementDefs`.
The proofs use the conjugation lemmas of `NavierStokes.Unforced.CertCell.GaugeKeyConj` and
of the fractional cell folder. The results are used by
`Breakdown.CertCell.Assembly.leafRow_fields` in
`NavierStokes.Unforced.CertCell.RowsMatchAssemble`.

## What stays open

Nothing: the lemmas are proved for all fields and all layouts as stated.
-/

@[expose] public section

open MeasureTheory ComplexConjugate

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus CellCert.CellCoordinates

namespace Internal.DatumConj

theorem coef_negField (B : CellBases) (K : CellBox) (F : ℝ × ℝ → ℂ) (j l : ℕ) :
    B.coef K (-F) j l = -B.coef K F j l := by
  unfold CellBases.coef
  rw [← integral_neg]
  congr 1
  funext p
  simp only [Pi.neg_apply]
  ring

theorem extraValue_negField (L : CellLayout) {j : ℕ} (x : CellCert.Assembly.FieldTuple j) (n : ℤ) (e : Fin 4)
    (a : Fin 3) (d : ℕ) : L.extraValue n (-x) e a d = -L.extraValue n x e a d := by
  unfold CellLayout.extraValue
  simp only [CellCert.CellFormula.velMode_negField, CellCert.CellFormula.gradModeOf_negField,
    CellCert.CellFormula.radial_neg, CellCert.CellFormula.height_neg]
  split_ifs <;> rfl

/-- `headData L (-x) d = -headData L x d`. -/
theorem headData_negField (L : CellLayout) {j : ℕ} (x : CellCert.Assembly.FieldTuple j) (d : L.Datum) :
    headData L (-x) d = -headData L x d := by
  rcases d with i | i | i | i | i | i | c | i
  · show L.trueData (-x) (Sum.inl i) = -L.trueData x (Sum.inl i)
    simp only [CellLayout.trueData, Sum.elim_inl, CellCert.CellFormula.gradModeOf_negField, coef_negField]
  · show L.trueData (-x) (Sum.inr (Sum.inl i)) = -L.trueData x (Sum.inr (Sum.inl i))
    simp only [CellLayout.trueData, Sum.elim_inl, Sum.elim_inr, CellCert.CellFormula.velMode_negField, coef_negField]
  · show L.trueData (-x) (Sum.inr (Sum.inr (Sum.inl i))) = -L.trueData x (Sum.inr (Sum.inr (Sum.inl i)))
    simp only [CellLayout.trueData, Sum.elim_inl, Sum.elim_inr, CellCert.CellFormula.velMode_negField,
      CellCert.CellFormula.gradModeOf_negField, CellCert.CellFormula.moment_negField]
  · show L.trueData (-x) (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
      = -L.trueData x (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    simp only [CellLayout.trueData, Sum.elim_inl, Sum.elim_inr, CellCert.CellFormula.gradModeOf_negField,
      CellCert.CellFormula.secondModeOf_negField, CellCert.CellFormula.moment_negField]
    split_ifs <;> rfl
  · simp only [headData]
    rw [CellCert.CellFormula.moment_congr_ae _ _ (KeyConjInternal.headPressure_negField L x i.1),
      CellCert.CellFormula.pressureGradMode_negField, CellCert.CellFormula.pressureGradMode_negField,
      CellCert.CellFormula.moment_negField]
  · show L.trueData (-x) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
      = -L.trueData x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
    simp only [CellLayout.trueData, Sum.elim_inl, Sum.elim_inr, CellCert.CellFormula.velMode_negField,
      CellCert.CellFormula.gradModeOf_negField, CellCert.CellFormula.secondModeOf_negField,
      CellCert.CellFormula.corner_neg]
  · show L.trueData (-x) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))))
      = -L.trueData x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))))
    simp only [CellLayout.trueData, Sum.elim_inl, Sum.elim_inr, CellCert.CellFormula.velMode_negField,
      CellCert.CellFormula.gradModeOf_negField, CellCert.CellFormula.height_neg]
  · show L.trueData (-x) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))
      = -L.trueData x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))))
    simp only [CellLayout.trueData, Sum.elim_inr, extraValue_negField]

end Internal.DatumConj

namespace Internal.DatumConj

/-- `presMode m (-n) P r z = conj (presMode m n P r z)`. -/
theorem presMode_negMode (m : ℕ) (n : ℤ) (P : Space → ℝ) (r z : ℝ) :
    presMode m (-n) P r z = conj (presMode m n P r z) := by
  unfold presMode
  rw [ConjugateDataInternal.conj_angle]

/-- For layouts `L`, `L'` of the same order and a field tuple `x`,
`headData L' x d' = conj (headData L x d)` when `ConjDatum L L' d d'` holds. `ConjDatum L L' d d'`
says that `d'` is the datum of `L'` at the same place as the datum `d` of `L`, with the opposite
angular index. -/
theorem headData_conj (L L' : CellLayout) (hord : L'.order = L.order) {j : ℕ} (x : CellCert.Assembly.FieldTuple j)
    (d : L.Datum) (d' : L'.Datum) (h : ConjDatum L L' d d') : headData L' x d' = conj (headData L x d) := by
  have hv : ∀ n a, L'.velMode n x a = L.velMode n x a := fun n a => by
    funext p; simp only [CellLayout.velMode, hord]
  have hg : ∀ n a b, L'.gradModeOf n x a b = L.gradModeOf n x a b := fun n a b => by
    simp only [CellLayout.gradModeOf, hord]
  have hs : ∀ n a b c, L'.secondModeOf n x a b c = L.secondModeOf n x a b c := fun n a b c => by
    simp only [CellLayout.secondModeOf, hord]
  have hp : ∀ n a, L'.pressureGradMode n x a = L.pressureGradMode n x a := fun n a => by
    funext p; simp only [CellLayout.pressureGradMode, hord]
  have hh : ∀ n, headPressure L' n x = headPressure L n x := fun n => by
    funext p; simp only [headPressure, hord]
  rcases d with i | i | i | i | i | i | c | i <;> rcases d' with i' | i' | i' | i' | i' | i' | c' | i' <;>
    simp only [ConjDatum] at h
  · obtain ⟨hK, hB, hn, ha, hb, hj, hl⟩ := h
    show L'.trueData x (Sum.inl i') = conj (L.trueData x (Sum.inl i))
    simp only [CellLayout.trueData, Sum.elim_inl]
    rw [ConjugateDataInternal.conj_coef, ← ConjugateDataInternal.gradModeOf_neg, hg, hn, hK, hB, ha, hb, hj, hl]
  · obtain ⟨hK, hB, hn, ha, hj, hl⟩ := h
    show L'.trueData x (Sum.inr (Sum.inl i')) = conj (L.trueData x (Sum.inr (Sum.inl i)))
    simp only [CellLayout.trueData, Sum.elim_inl, Sum.elim_inr]
    rw [ConjugateDataInternal.conj_coef, ← ConjugateDataInternal.velMode_neg, hv, hn, hK, hB, ha, hj, hl]
  · obtain ⟨hn, hS, ha, hj⟩ := h
    show L'.trueData x (Sum.inr (Sum.inr (Sum.inl i'))) = conj (L.trueData x (Sum.inr (Sum.inr (Sum.inl i))))
    simp only [CellLayout.trueData, Sum.elim_inl, Sum.elim_inr]
    rw [ConjugateDataInternal.conj_segMoment, ← ConjugateDataInternal.velMode_neg,
      ← ConjugateDataInternal.gradModeOf_neg, ← ConjugateDataInternal.gradModeOf_neg, hv, hg, hg, hn, hS, ha, hj]
  · obtain ⟨hn, hS, ha, hj⟩ := h
    show L'.trueData x (Sum.inr (Sum.inr (Sum.inr (Sum.inl i'))))
      = conj (L.trueData x (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    simp only [CellLayout.trueData, Sum.elim_inl, Sum.elim_inr]
    rw [hS, ha, hj]
    split_ifs <;>
      rw [ConjugateDataInternal.conj_segMoment, ← ConjugateDataInternal.gradModeOf_neg,
        ← ConjugateDataInternal.secondModeOf_neg, ← ConjugateDataInternal.secondModeOf_neg, hg, hs, hs, hn]
  · obtain ⟨hn, hS, hj⟩ := h
    simp only [headData]
    rw [ConjugateDataInternal.conj_segMoment, ← ConjugateDataInternal.pressureGradMode_neg,
      ← ConjugateDataInternal.pressureGradMode_neg, hp, hp, hh, hn, hS, hj]
    congr 1
    funext p
    simp only [headPressure, presMode_negMode]
  · obtain ⟨hn, hc, ho, ha⟩ := h
    show L'.trueData x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i'))))))
      = conj (L.trueData x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))))
    simp only [CellLayout.trueData, Sum.elim_inl, Sum.elim_inr]
    rw [ConjugateDataInternal.conj_corner, ← ConjugateDataInternal.velMode_neg,
      ← ConjugateDataInternal.gradModeOf_neg, ← ConjugateDataInternal.gradModeOf_neg,
      ← ConjugateDataInternal.secondModeOf_neg, hv, hg, hg, hs, hn, hc, ho, ha]
  · obtain ⟨hc, ho⟩ := h
    show L'.trueData x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c')))))))
      = conj (L.trueData x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))))))
    simp only [CellLayout.trueData, Sum.elim_inl, Sum.elim_inr]
    rw [ConjugateDataInternal.conj_heightStrip, ← ConjugateDataInternal.velMode_neg,
      ← ConjugateDataInternal.gradModeOf_neg, neg_zero, hv, hg, hc, ho]
  · obtain ⟨hK, hB, hn, he, ha, hj⟩ := h
    show L'.trueData x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i')))))))
      = conj (L.trueData x (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))))
    simp only [CellLayout.trueData, Sum.elim_inr]
    rw [← ConjugateDataInternal.extraValue_neg, ← hn, ← he, ← ha, ← hj]
    unfold CellLayout.extraValue CellLayout.sideTest
    simp only [hv, hg, hK, hB]

end Internal.DatumConj

namespace Internal.DatumConj

/-- For layouts `L`, `L'` of the same order, all fields and `ConjDatum L L' d d'`, `headHarmonic L'
(-ν) v G H Pg d' = conj (headHarmonic L ν v G H Pg d)`. -/
theorem headHarmonic_negLabel (L L' : CellLayout) (hord : L'.order = L.order) (ν : ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (Pg : ℝ → Space → Space) (d : L.Datum) (d' : L'.Datum) (h : ConjDatum L L' d d') :
    headHarmonic L' (-ν) v G H Pg d' = conj (headHarmonic L ν v G H Pg d) := by
  unfold headHarmonic
  rw [CellCalculus.cosTuple_negFreq, CellCalculus.sinTuple_negFreq, headData_negField,
    headData_conj L L' hord _ d d' h, headData_conj L L' hord _ d d' h, map_add, map_mul, Complex.conj_I]
  ring

theorem conjDatum_self (L : CellLayout) (hm : ∀ n ∈ L.modes, n = 0) (d : L.Datum) : ConjDatum L L d d := by
  rcases d with i | i | i | i | i | i | c | i <;>
    first | (simp [ConjDatum]; done) | simp [ConjDatum, hm _ i.1.2]

/-- If every angular index of `L` is zero, `headHarmonic L 0 v G H Pg d` has imaginary part zero. -/
theorem headHarmonic_zero_im (L : CellLayout) (hm : ∀ n ∈ L.modes, n = 0) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (Pg : ℝ → Space → Space) (d : L.Datum) : (headHarmonic L 0 v G H Pg d).im = 0 := by
  have h := headHarmonic_negLabel L L rfl 0 v G H Pg d d (conjDatum_self L hm d)
  rw [neg_zero] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- For gauge key values `Γ` and data with `ConjDatum L L' d d'`,
`Γ.dir c ι (keyOf L' d') = Γ.dir c ι (keyOf L d)`. -/
theorem dir_keyOf_conj (Γ : GaugeKey.GaugeKeyValues) (c : Fin Γ.count) (ι : ℤ × ℤ) (L L' : CellLayout)
    (d : L.Datum) (d' : L'.Datum) (h : ConjDatum L L' d d') : Γ.dir c ι (keyOf L' d') = Γ.dir c ι (keyOf L d) := by
  rcases d with i | i | i | i | i | i | c | i <;> rcases d' with i' | i' | i' | i' | i' | i' | c' | i' <;>
    simp only [ConjDatum] at h <;>
    simp [keyOf, GaugeKey.GaugeKeyValues.dir, GaugeKey.GaugeKeyValues.dirReal]
  obtain ⟨hn, hS, hj⟩ := h
  rw [hn, ← hS, ← hj]
  by_cases hz : (i.1 : ℤ) = 0
  · rw [hz, neg_zero]
  · have hz' : -(i.1 : ℤ) ≠ 0 := neg_ne_zero.mpr hz
    simp [hz, hz']

/-- If `ConjDatum L L' d d'` holds and the key of `d` is a pressure key of angular index zero, then
`keyOf L' d' = keyOf L d`. -/
theorem keyOf_conj_of_modeZero (L L' : CellLayout) (d : L.Datum) (d' : L'.Datum) (h : ConjDatum L L' d d')
    (hk : ∃ rad lev lo hi t dd, keyOf L d = SkeletonKey.pressure 0 rad lev lo hi t dd) : keyOf L' d' = keyOf L d := by
  obtain ⟨rad, lev, lo, hi, t, dd, hk⟩ := hk
  rcases d with i | i | i | i | i | i | c | i <;> rcases d' with i' | i' | i' | i' | i' | i' | c' | i' <;>
    simp only [ConjDatum] at h <;> simp only [keyOf, Sum.elim_inl, Sum.elim_inr] at hk ⊢ <;>
    try (simp at hk; done)
  obtain ⟨hn, hS, hj⟩ := h
  have h0 : (i.1 : ℤ) = 0 := (SkeletonKey.pressure.inj hk).1
  rw [hn, ← hS, ← hj, h0, neg_zero]

end Internal.DatumConj

end Assembly

end CertCell

end Breakdown
