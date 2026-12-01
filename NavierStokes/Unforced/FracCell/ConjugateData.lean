/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.StCoordsProof

/-!
# The data of the mode `-n` are the complex conjugates of the data of the mode `n`

The fields are real, so the angular mode `-n` of a field is the complex conjugate of its mode `n`,
and conjugation passes through every integral that defines a datum of a cell.
`Breakdown.CellCert.CellFormula.conjugateData_holds` proves `ConjugateDataStatement`: for a pressure
layout `L` and an admissible field `x`, `L.trueData x (L.conjDatum d) = conj (L.trueData x d)` for
every datum `d`. `NavierStokes.Unforced.FracCell.CellAnalysisAssembly` uses it, and
`NavierStokes.Unforced.CertCell.RowsMatchConj` and four other modules use the lemmas on single data.

## Motivation

The data of a field in a cell are complex numbers: coefficients and moments of its angular
modes. The fields are real. Do the data of the mode `-n` carry new information? This module
proves that they are the complex conjugates of the data of the mode `n`, so the form of a cell
can be written in real coordinates. It serves the analogue with fractional dissipation, in the
cell calculus; the cell layer of the unforced equations also reaches it (question `unforced`).

## The idea

For a real function `g` on the circle, the conjugate of `(1/2π) ∫ e^{-inmθ} g(θ) dθ` is the
same integral with `-n` in place of `n`. Every datum of a cell layout is an integral of angular
modes of the velocity, of its two weak derivatives, of the pressure gradient or of the pressure
against real weights: a coefficient in the polynomial basis, a moment on a segment of a side, a
corner moment or an extra value on a side. Complex conjugation passes through each of these
integrals. So the datum at the conjugate index is the conjugate of the datum.

## Main results

* **all** `Breakdown.CellCert.CellFormula.conjugateData_holds`: the proposition
  `ConjugateDataStatement`. For a pressure layout `L` of a cell and an admissible field `x`,
  `L.trueData x (L.conjDatum d) = conj (L.trueData x d)` for every datum `d`.
* **general lemma** `Breakdown.CellCert.CellFormula.ConjugateDataInternal.conj_angle`: the statement
  on the coefficient of a real function on the circle.
* **general lemma** `Breakdown.CellCert.CellFormula.ConjugateDataInternal.conj_heightStrip`,
  `Breakdown.CellCert.CellFormula.ConjugateDataInternal.conj_corner`,
  `Breakdown.CellCert.CellFormula.ConjugateDataInternal.conj_segMoment`,
  `Breakdown.CellCert.CellFormula.ConjugateDataInternal.conj_coef`: the conjugate of a strip
  moment, of a corner moment, of a segment moment and of a basis coefficient is the same
  expression of the conjugate functions.
* **general lemma** `Breakdown.CellCert.CellFormula.ConjugateDataInternal.velMode_neg`,
  `Breakdown.CellCert.CellFormula.ConjugateDataInternal.gradModeOf_neg`,
  `Breakdown.CellCert.CellFormula.ConjugateDataInternal.secondModeOf_neg`,
  `Breakdown.CellCert.CellFormula.ConjugateDataInternal.pressureGradMode_neg`: the modes with
  index `-n` of the velocity, of the gradient, of the second derivative and of the pressure
  gradient are the conjugates of the modes with index `n`.

The module has 5 further lemmas of the same kind.

* **general lemma** `Breakdown.CellCert.CellFormula.conj_presMode`,
  `Breakdown.CellCert.CellFormula.gradModeOf_real`,
  `Breakdown.CellCert.CellFormula.pressureGradMode_real`,
  `Breakdown.CellCert.CellFormula.secondModeOf_real`, `Breakdown.CellCert.CellFormula.velMode_real`,
  in the last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The proposition `Breakdown.CellCert.CellFormula.ConjugateDataStatement` is defined in
`NavierStokes.Unforced.FracCell.FormulaDataDefs`. The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`. The lemmas on single data are used by
`NavierStokes.Unforced.CertCell.GaugeKeyConj`, `NavierStokes.Unforced.CertCell.GaugeKeyRealLabel`,
`NavierStokes.Unforced.CertCell.GaugePlanePairKeys`, `NavierStokes.Unforced.CertCell.RowsMatchConj`
and `NavierStokes.Unforced.CertCell.RowsMatchKeyData`.

## What stays open

Nothing: the proposition is proved as stated. Of the pressure layout the proof uses only that
the set of modes is symmetric under `n ↦ -n`. The single lemmas hold for every layout and every
field tuple.
-/

@[expose] public section

open MeasureTheory Matrix ComplexConjugate

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis

namespace ConjugateDataInternal

theorem conj_intervalIntegral (a b : ℝ) (f : ℝ → ℂ) :
    conj (∫ t in a..b, f t) = ∫ t in a..b, conj (f t) := by
  simp only [intervalIntegral, map_sub, integral_conj]

/-- The angular coefficient of index `-n` of a real function `g` is the complex conjugate of its
coefficient of index `n`. Here the coefficient of index `n` is `(1 / (2π)) * ∫ θ in 0..2π, exp
(-(azimuth m n * θ) * I) * g θ`. -/
theorem conj_angle (m : ℕ) (n : ℤ) (g : ℝ → ℝ) :
    conj ((1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) * (g θ : ℂ)) =
    (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(azimuth m (-n) * θ : ℝ) * Complex.I) * (g θ : ℂ) := by
  rw [map_mul, conj_intervalIntegral]
  congr 1
  · simp [map_ofNat]
  · congr 1
    funext θ
    rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
    congr 2
    simp [azimuth, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]

theorem conj_edgeSign (c o : ℝ) : conj (edgeSign c o) = edgeSign c o := by
  unfold edgeSign
  split_ifs <;> simp

theorem conj_radialStrip (c o lo hi : ℝ) (F dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ) :
    conj (radialStripMoment c o lo hi F dF t) =
      radialStripMoment c o lo hi (fun p => conj (F p)) (fun p => conj (dF p)) t := by
  simp only [radialStripMoment, map_mul, conj_edgeSign, ← integral_conj, map_add, Complex.conj_ofReal]

theorem conj_heightStrip (c o lo hi : ℝ) (wt : ℝ → ℝ) (F dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ) :
    conj (heightStripMoment c o lo hi wt F dF t) =
      heightStripMoment c o lo hi wt (fun p => conj (F p)) (fun p => conj (dF p)) t := by
  simp only [heightStripMoment, map_mul, conj_edgeSign, ← integral_conj, map_add, Complex.conj_ofReal]

theorem conj_corner (cr orr cz oz : ℝ) (F Fr Fz Frz : ℝ × ℝ → ℂ) :
    conj (cornerMoment cr orr cz oz F Fr Fz Frz) =
      cornerMoment cr orr cz oz (fun p => conj (F p)) (fun p => conj (Fr p)) (fun p => conj (Fz p))
        (fun p => conj (Frz p)) := by
  simp only [cornerMoment, map_mul, conj_edgeSign, ← integral_conj, map_add, Complex.conj_ofReal]

theorem conj_segMoment (S : FaceSegment) (w : Bool) (F dFr dFz : ℝ × ℝ → ℂ) (d : ℕ) :
    conj (S.moment w F dFr dFz d) =
      S.moment w (fun p => conj (F p)) (fun p => conj (dFr p)) (fun p => conj (dFz p)) d := by
  unfold FaceSegment.moment
  split_ifs <;> first
    | exact conj_radialStrip _ _ _ _ _ _ _
    | exact conj_heightStrip _ _ _ _ _ _ _ _

theorem conj_coef (B : CellBases) (K : CellBox) (F : ℝ × ℝ → ℂ) (j l : ℕ) :
    conj (B.coef K F j l) = B.coef K (fun p => conj (F p)) j l := by
  simp only [CellBases.coef, ← integral_conj, map_mul, Complex.conj_ofReal]

variable (L : CellLayout) {k : ℕ} (x : FieldTuple k)

theorem velMode_neg (n : ℤ) (a : Fin 3) :
    L.velMode (-n) x a = fun p => conj (L.velMode n x a p) := by
  funext p
  simp only [CellLayout.velMode, modeVec]
  rw [conj_angle]

theorem gradModeOf_neg (n : ℤ) (a b : Fin 3) :
    L.gradModeOf (-n) x a b = fun p => conj (L.gradModeOf n x a b p) := by
  funext p
  simp only [CellLayout.gradModeOf, gradMode, modeMat]
  rw [conj_angle]

theorem secondModeOf_neg (n : ℤ) (a b c : Fin 3) :
    L.secondModeOf (-n) x a b c = fun p => conj (L.secondModeOf n x a b c p) := by
  funext p
  simp only [CellLayout.secondModeOf, modeThird]
  rw [conj_angle]

theorem pressureGradMode_neg (n : ℤ) (a : Fin 3) :
    L.pressureGradMode (-n) x a = fun p => conj (L.pressureGradMode n x a p) := by
  funext p
  simp only [CellLayout.pressureGradMode, modeVec]
  rw [conj_angle]

theorem pressMode_neg (n : ℤ) :
    L.pressMode (-n) x = fun p => conj (L.pressMode n x p) := by
  funext p
  simp only [CellLayout.pressMode, presMode]
  rw [conj_angle]

theorem extraValue_neg (n : ℤ) (e : Fin 4) (a : Fin 3) (d : ℕ) :
    L.extraValue (-n) x e a d = conj (L.extraValue n x e a d) := by
  unfold CellLayout.extraValue
  split_ifs <;>
    simp only [conj_radialStrip, conj_heightStrip, velMode_neg, gradModeOf_neg]

end ConjugateDataInternal

open ConjugateDataInternal in
theorem conjugateData_holds : ConjugateDataStatement := by
  intro k N c K S B L hL x _ d
  have hneg : ∀ n : L.modes, ((L.negMode n : L.modes) : ℤ) = -(n : ℤ) := by
    intro n
    simp [CellLayout.negMode, hL.modes_symm n.1 n.2]
  rcases d with i | i | i | i | i | i | c | i
  · simp only [CellLayout.conjDatum, Sum.map_inl, CellLayout.trueData, Sum.elim_inl]
    rw [hneg, conj_coef, gradModeOf_neg]
  · simp only [CellLayout.conjDatum, Sum.map_inl, Sum.map_inr, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr]
    rw [hneg, conj_coef, velMode_neg]
  · simp only [CellLayout.conjDatum, Sum.map_inl, Sum.map_inr, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr]
    rw [hneg, conj_segMoment, velMode_neg, gradModeOf_neg, gradModeOf_neg]
  · simp only [CellLayout.conjDatum, Sum.map_inl, Sum.map_inr, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr]
    rw [hneg]
    split_ifs
    · rw [conj_segMoment, gradModeOf_neg, secondModeOf_neg, secondModeOf_neg]
    · rw [conj_segMoment, gradModeOf_neg, secondModeOf_neg, secondModeOf_neg]
  · simp only [CellLayout.conjDatum, Sum.map_inl, Sum.map_inr, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr]
    rw [hneg, conj_segMoment, pressMode_neg, pressureGradMode_neg, pressureGradMode_neg]
  · simp only [CellLayout.conjDatum, Sum.map_inl, Sum.map_inr, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr]
    rw [hneg, conj_corner, velMode_neg, gradModeOf_neg, gradModeOf_neg, secondModeOf_neg]
  · simp only [CellLayout.conjDatum, Sum.map_inl, Sum.map_inr, CellLayout.trueData, Sum.elim_inl, Sum.elim_inr, id]
    rw [conj_heightStrip, ← velMode_neg, ← gradModeOf_neg, neg_zero]
  · simp only [CellLayout.conjDatum, Sum.map_inr, CellLayout.trueData, Sum.elim_inr]
    rw [hneg, extraValue_neg]

end Breakdown.CellCert.CellFormula

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellFormula

section

open MeasureTheory ComplexConjugate

/-- For every cell layout `L`, field tuple `x` and index `a`, the mode `L.velMode 0 x a` of index
zero equals its pointwise complex conjugate. Conjugation sends the mode of index `n` to the
mode of index `-n`, and `-0 = 0`. -/
theorem velMode_real (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (a : Fin 3) : (fun p => conj (L.velMode 0 x a p)) = L.velMode 0 x a := by
  have h := ConjugateDataInternal.velMode_neg L x 0 a
  rw [neg_zero] at h
  exact h.symm

/-- For every cell layout `L`, field tuple `x` and indices `a`, `b`, the mode
`L.gradModeOf 0 x a b` of index zero equals its pointwise complex conjugate. Conjugation sends
the mode of index `n` to the mode of index `-n`, and `-0 = 0`. -/
theorem gradModeOf_real (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (a b : Fin 3) : (fun p => conj (L.gradModeOf 0 x a b p)) = L.gradModeOf 0 x a b := by
  have h := ConjugateDataInternal.gradModeOf_neg L x 0 a b
  rw [neg_zero] at h
  exact h.symm

/-- For every cell layout `L`, field tuple `x` and indices `a`, `b`, `c`, the mode
`L.secondModeOf 0 x a b c` of index zero equals its pointwise complex conjugate. Conjugation
sends the mode of index `n` to the mode of index `-n`, and `-0 = 0`. -/
theorem secondModeOf_real (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (a b c : Fin 3) :
    (fun p => conj (L.secondModeOf 0 x a b c p)) = L.secondModeOf 0 x a b c := by
  have h := ConjugateDataInternal.secondModeOf_neg L x 0 a b c
  rw [neg_zero] at h
  exact h.symm

/-- For every cell layout `L`, field tuple `x` and index `a`, the mode `L.pressureGradMode 0 x a`
of index zero equals its pointwise complex conjugate. Conjugation sends the mode of index `n`
to the mode of index `-n`, and `-0 = 0`. -/
theorem pressureGradMode_real (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (a : Fin 3) :
    (fun p => conj (L.pressureGradMode 0 x a p)) = L.pressureGradMode 0 x a := by
  have h := ConjugateDataInternal.pressureGradMode_neg L x 0 a
  rw [neg_zero] at h
  exact h.symm

/-- For every real scalar field `P` on `ℝ³`, the complex conjugate of the azimuthal mode
`presMode m n P r z` is the mode of index `-n`:
`conj (presMode m n P r z) = presMode m (-n) P r z`. Conjugation passes under the integral, and
`P` is real valued. -/
theorem conj_presMode (m : ℕ) (n : ℤ) (P : Space → ℝ) (r z : ℝ) :
    conj (presMode m n P r z) = presMode m (-n) P r z := by
  unfold presMode
  rw [ConjugateDataInternal.conj_angle]

end

end Breakdown.CellCert.CellFormula
