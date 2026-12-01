/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.ExactVars
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddTableMaps
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Bounds

/-!
# The exact variables of the stored odd field as values of tables of rational arrays

## Motivation

The 29 exact variables of the columns `l ≥ 1`, of the swirl and of the pressure of a stored odd
field are values of tables with real coefficients. The row program works on packed data rows, which
are rational arrays. How far is an exact variable from the value of the same table of another
rational array?

## The idea

If the array of the stored odd field is rational, its table is the map of the table of the rational
array, and the operators of a factor commute with the map (`TrigPoly2.map_dβ`, `map_dθ`,
`map_divSinβ`, `map_divSinθ`, `map_divCosβ`), so the exact variable is the value of the table of the
rational array. A table is additive in its array and the operators are additive, so the values of
the tables of two arrays differ by the value of the table of the difference of the arrays, which is
at most its `ℓ¹` norm.

## Main results

All for every stored odd field `B`, every profile `A`, rational arrays and every `(β, θ)` (scope:
all).

* `laterVelocityTrig_zero_eq_map`, `laterVelocityTrig_one_eq_map`, `laterVelocityTrig_two_eq_map`,
  `firstColumn_pressureTrig_eq_map`: the four tables as maps.
* `eigenExactVars_eq_eval_0` to `_28`: the exact variables `14` to `39` and `50` to `52` as values
  of tables of rational arrays.
* `abs_eval_eigenTable_add_sub_le_0` to `_28`: the change of the value with the array.
* `abs_eigenExactVars_sub_eval_le_0` to `_28`: an exact variable against the value of the table of
  another rational array.

## Relations

This is the twin of `exactNodeVars_eq_factorTable` and `abs_eval_factorTable_add_sub_le`
(`ExactCert/Residual/FactorTables.lean`), one statement for each factor. The lemmas on the tables
are those of `EigenResidual.OddTableMaps`. With the second array the `dataArray` of the stored rows,
the last family gives the hypothesis `hE` of `OddTables.Sound.abs_sub_eigenProgramVars_0` to `_28`
(`EigenResidual.FactorVars`).

## What stays open

The arrays of the stored odd field are assumed rational here, and the `ℓ¹` norm of the table of the
difference of the two arrays is a hypothesis. For the November eigenfunction both are in
`EigenResidual.EigenArrays` and `EigenNorms`; that its later polar array is close to the stored
polar rows is the stencil test of `EigenResidual.PolarRowChecks`, with `LaterPolarData`.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

variable {M L : ℕ}

/-! ### The tables of a stored odd field as maps of tables with rational coefficients -/

/-- The radial table of the later columns of a stored odd field whose later radial array is
rational is the map of the table of the rational array. For all stored odd fields. -/
theorem laterVelocityTrig_zero_eq_map (B : Eigenpair.CandidateCoefficients M L)
    {aR : Fin M → Fin L → ℚ} (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) :
    B.laterVelocityTrig 0 = (Eigenpair.SineTrig.radialTable aR).map (algebraMap ℚ ℝ) := by
  rw [Eigenpair.SineTrig.map_radialTable]
  simp only [eq_ratCast, Eigenpair.CandidateCoefficients.laterVelocityTrig, h,
    Matrix.cons_val_zero]

/-- The polar table of the later columns of a stored odd field whose later polar array is
rational is the map of the table of the rational array. For all stored odd fields. -/
theorem laterVelocityTrig_one_eq_map (B : Eigenpair.CandidateCoefficients M L)
    {bP : Fin (M + 1) → Fin L → ℚ} (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) :
    B.laterVelocityTrig 1 = (Eigenpair.SineTrig.polarTable bP).map (algebraMap ℚ ℝ) := by
  rw [Eigenpair.SineTrig.map_polarTable]
  simp only [eq_ratCast, Eigenpair.CandidateCoefficients.laterVelocityTrig, h,
    Matrix.cons_val_one, Matrix.cons_val_zero]

/-- The swirl table of a stored odd field whose swirl array is rational is the map of the
table of the rational array. For all stored odd fields. -/
theorem laterVelocityTrig_two_eq_map (B : Eigenpair.CandidateCoefficients M L)
    {aS : Fin M → Fin L → ℚ} (h : B.swirl = fun m l ↦ (aS m l : ℝ)) :
    B.laterVelocityTrig 2 = (Eigenpair.SineTrig.swirlTable aS).map (algebraMap ℚ ℝ) := by
  rw [Eigenpair.SineTrig.map_swirlTable]
  simp only [eq_ratCast, Eigenpair.CandidateCoefficients.laterVelocityTrig, h,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- The pressure table of a stored odd field whose pressure array is rational is the map of
the table of the rational array. For all stored odd fields. -/
theorem firstColumn_pressureTrig_eq_map (B : Eigenpair.CandidateCoefficients M L)
    {aP : Fin M → Fin L → ℚ} (h : B.pressure = fun m l ↦ (aP m l : ℝ)) :
    B.firstColumn.pressureTrig = (FiniteRank.OddTrig.pressureTable aP).map (algebraMap ℚ ℝ) := by
  rw [FiniteRank.OddTrig.map_pressureTable]
  simp only [eq_ratCast, FiniteRank.OddCoefficients.pressureTrig,
    Eigenpair.CandidateCoefficients.firstColumn, h]

/-! ### The 29 exact variables -/

/-- The exact variable `14` (`V0`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_0 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 14 = TrigPoly2.eval
        (Eigenpair.SineTrig.radialTable aR)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_zero_eq_map B h
  change (B.laterVelocityTrig 0).eval β θ = _
  simp only [h0]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `0` (`V0`) by at most the
`ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_0 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (Eigenpair.SineTrig.radialTable (a + Δ))
        β θ -
      TrigPoly2.eval
        (Eigenpair.SineTrig.radialTable a)
        β θ| ≤
      TrigPoly2.l1Norm
        (Eigenpair.SineTrig.radialTable Δ) := by
  simp only [Eigenpair.SineTrig.radialTable_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `14` (`V0`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_0 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (Eigenpair.SineTrig.radialTable (aR - r))
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 14 - TrigPoly2.eval
        (Eigenpair.SineTrig.radialTable r)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_0 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_0 r (aR - r) β θ
  rw [show r + (aR - r) = aR by abel] at e
  exact e.trans hΔ

/-- The exact variable `15` (`V0b`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_1 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 15 = TrigPoly2.eval
        ((Eigenpair.SineTrig.radialTable aR).dβ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_zero_eq_map B h
  change (B.laterVelocityTrig 0).dβ.eval β θ = _
  simp only [h0, ← map_dβ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `1` (`V0b`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_1 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        ((Eigenpair.SineTrig.radialTable (a + Δ)).dβ)
        β θ -
      TrigPoly2.eval
        ((Eigenpair.SineTrig.radialTable a).dβ)
        β θ| ≤
      TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.radialTable Δ).dβ) := by
  simp only [Eigenpair.SineTrig.radialTable_add, dβ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `15` (`V0b`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_1 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.radialTable (aR - r)).dβ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 15 - TrigPoly2.eval
        ((Eigenpair.SineTrig.radialTable r).dβ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_1 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_1 r (aR - r) β θ
  rw [show r + (aR - r) = aR by abel] at e
  exact e.trans hΔ

/-- The exact variable `16` (`V0bb`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_2 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 16 = TrigPoly2.eval
        (((Eigenpair.SineTrig.radialTable aR).dβ).dβ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_zero_eq_map B h
  change (B.laterVelocityTrig 0).dβ.dβ.eval β θ = _
  simp only [h0, ← map_dβ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `2` (`V0bb`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_2 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (((Eigenpair.SineTrig.radialTable (a + Δ)).dβ).dβ)
        β θ -
      TrigPoly2.eval
        (((Eigenpair.SineTrig.radialTable a).dβ).dβ)
        β θ| ≤
      TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.radialTable Δ).dβ).dβ) := by
  simp only [Eigenpair.SineTrig.radialTable_add, dβ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `16` (`V0bb`) of a stored odd field with a rational array against the value
of the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_2 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.radialTable (aR - r)).dβ).dβ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 16 - TrigPoly2.eval
        (((Eigenpair.SineTrig.radialTable r).dβ).dβ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_2 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_2 r (aR - r) β θ
  rw [show r + (aR - r) = aR by abel] at e
  exact e.trans hΔ

/-- The exact variable `17` (`V0t`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_3 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 17 = TrigPoly2.eval
        ((Eigenpair.SineTrig.radialTable aR).dθ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_zero_eq_map B h
  change (B.laterVelocityTrig 0).dθ.eval β θ = _
  simp only [h0, ← map_dθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `3` (`V0t`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_3 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        ((Eigenpair.SineTrig.radialTable (a + Δ)).dθ)
        β θ -
      TrigPoly2.eval
        ((Eigenpair.SineTrig.radialTable a).dθ)
        β θ| ≤
      TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.radialTable Δ).dθ) := by
  simp only [Eigenpair.SineTrig.radialTable_add, dθ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `17` (`V0t`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_3 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.radialTable (aR - r)).dθ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 17 - TrigPoly2.eval
        ((Eigenpair.SineTrig.radialTable r).dθ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_3 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_3 r (aR - r) β θ
  rw [show r + (aR - r) = aR by abel] at e
  exact e.trans hΔ

/-- The exact variable `18` (`Q0`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_4 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 18 = TrigPoly2.eval
        (divSinβ (Eigenpair.SineTrig.radialTable aR))
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_zero_eq_map B h
  change (divSinβ (B.laterVelocityTrig 0)).eval β θ = _
  simp only [h0, ← map_divSinβ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `4` (`Q0`) by at most the
`ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_4 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (divSinβ (Eigenpair.SineTrig.radialTable (a + Δ)))
        β θ -
      TrigPoly2.eval
        (divSinβ (Eigenpair.SineTrig.radialTable a))
        β θ| ≤
      TrigPoly2.l1Norm
        (divSinβ (Eigenpair.SineTrig.radialTable Δ)) := by
  simp only [Eigenpair.SineTrig.radialTable_add, divSinβ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `18` (`Q0`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_4 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (divSinβ (Eigenpair.SineTrig.radialTable (aR - r)))
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 18 - TrigPoly2.eval
        (divSinβ (Eigenpair.SineTrig.radialTable r))
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_4 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_4 r (aR - r) β θ
  rw [show r + (aR - r) = aR by abel] at e
  exact e.trans hΔ

/-- The exact variable `19` (`Q0t`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_5 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 19 = TrigPoly2.eval
        ((divSinβ (Eigenpair.SineTrig.radialTable aR)).dθ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_zero_eq_map B h
  change (divSinβ (B.laterVelocityTrig 0)).dθ.eval β θ = _
  simp only [h0, ← map_dθ, ← map_divSinβ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `5` (`Q0t`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_5 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        ((divSinβ (Eigenpair.SineTrig.radialTable (a + Δ))).dθ)
        β θ -
      TrigPoly2.eval
        ((divSinβ (Eigenpair.SineTrig.radialTable a)).dθ)
        β θ| ≤
      TrigPoly2.l1Norm
        ((divSinβ (Eigenpair.SineTrig.radialTable Δ)).dθ) := by
  simp only [Eigenpair.SineTrig.radialTable_add, dθ_add, divSinβ_add, eval_add,
    add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `19` (`Q0t`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_5 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        ((divSinβ (Eigenpair.SineTrig.radialTable (aR - r))).dθ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 19 - TrigPoly2.eval
        ((divSinβ (Eigenpair.SineTrig.radialTable r)).dθ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_5 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_5 r (aR - r) β θ
  rw [show r + (aR - r) = aR by abel] at e
  exact e.trans hΔ

/-- The exact variable `20` (`Z`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_6 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 20 = TrigPoly2.eval
        (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable aR)).dθ))
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_zero_eq_map B h
  change (radialDθDivSinβθ B.laterVelocityTrig).eval β θ = _
  simp only [radialDθDivSinβθ, h0, ← map_dθ, ← map_divSinβ, ← map_divSinθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `6` (`Z`) by at most the
`ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_6 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (a + Δ))).dθ))
        β θ -
      TrigPoly2.eval
        (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable a)).dθ))
        β θ| ≤
      TrigPoly2.l1Norm
        (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable Δ)).dθ)) := by
  simp only [Eigenpair.SineTrig.radialTable_add, dθ_add, divSinβ_add, divSinθ_add, eval_add,
    add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `20` (`Z`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_6 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (aR - r))).dθ))
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 20 - TrigPoly2.eval
        (divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable r)).dθ))
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_6 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_6 r (aR - r) β θ
  rw [show r + (aR - r) = aR by abel] at e
  exact e.trans hΔ

/-- The exact variable `21` (`Zt`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_7 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 21 = TrigPoly2.eval
        ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable aR)).dθ)).dθ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_zero_eq_map B h
  change (radialDθDivSinβθ B.laterVelocityTrig).dθ.eval β θ = _
  simp only [radialDθDivSinβθ, h0, ← map_dθ, ← map_divSinβ, ← map_divSinθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `7` (`Zt`) by at most the
`ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_7 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (a + Δ))).dθ)).dθ)
        β θ -
      TrigPoly2.eval
        ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable a)).dθ)).dθ)
        β θ| ≤
      TrigPoly2.l1Norm
        ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable Δ)).dθ)).dθ) := by
  simp only [Eigenpair.SineTrig.radialTable_add, dθ_add, divSinβ_add, divSinθ_add, eval_add,
    add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `21` (`Zt`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_7 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable (aR - r))).dθ)).dθ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 21 - TrigPoly2.eval
        ((divSinθ ((divSinβ (Eigenpair.SineTrig.radialTable r)).dθ)).dθ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_7 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_7 r (aR - r) β θ
  rw [show r + (aR - r) = aR by abel] at e
  exact e.trans hΔ

/-- The exact variable `22` (`V1`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_8 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 22 = TrigPoly2.eval
        (Eigenpair.SineTrig.polarTable bP)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_one_eq_map B h
  change (B.laterVelocityTrig 1).eval β θ = _
  simp only [h0]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `8` (`V1`) by at most the
`ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_8 (a Δ : Fin (M + 1) → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (Eigenpair.SineTrig.polarTable (a + Δ))
        β θ -
      TrigPoly2.eval
        (Eigenpair.SineTrig.polarTable a)
        β θ| ≤
      TrigPoly2.l1Norm
        (Eigenpair.SineTrig.polarTable Δ) := by
  simp only [Eigenpair.SineTrig.polarTable_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `22` (`V1`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_8 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (r : Fin (M + 1) → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (Eigenpair.SineTrig.polarTable (bP - r))
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 22 - TrigPoly2.eval
        (Eigenpair.SineTrig.polarTable r)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_8 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_8 r (bP - r) β θ
  rw [show r + (bP - r) = bP by abel] at e
  exact e.trans hΔ

/-- The exact variable `23` (`V1b`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_9 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 23 = TrigPoly2.eval
        ((Eigenpair.SineTrig.polarTable bP).dβ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_one_eq_map B h
  change (B.laterVelocityTrig 1).dβ.eval β θ = _
  simp only [h0, ← map_dβ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `9` (`V1b`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_9 (a Δ : Fin (M + 1) → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        ((Eigenpair.SineTrig.polarTable (a + Δ)).dβ)
        β θ -
      TrigPoly2.eval
        ((Eigenpair.SineTrig.polarTable a).dβ)
        β θ| ≤
      TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.polarTable Δ).dβ) := by
  simp only [Eigenpair.SineTrig.polarTable_add, dβ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `23` (`V1b`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_9 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (r : Fin (M + 1) → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.polarTable (bP - r)).dβ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 23 - TrigPoly2.eval
        ((Eigenpair.SineTrig.polarTable r).dβ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_9 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_9 r (bP - r) β θ
  rw [show r + (bP - r) = bP by abel] at e
  exact e.trans hΔ

/-- The exact variable `24` (`V1bb`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_10 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 24 = TrigPoly2.eval
        (((Eigenpair.SineTrig.polarTable bP).dβ).dβ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_one_eq_map B h
  change (B.laterVelocityTrig 1).dβ.dβ.eval β θ = _
  simp only [h0, ← map_dβ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `10` (`V1bb`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_10 (a Δ : Fin (M + 1) → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (((Eigenpair.SineTrig.polarTable (a + Δ)).dβ).dβ)
        β θ -
      TrigPoly2.eval
        (((Eigenpair.SineTrig.polarTable a).dβ).dβ)
        β θ| ≤
      TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.polarTable Δ).dβ).dβ) := by
  simp only [Eigenpair.SineTrig.polarTable_add, dβ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `24` (`V1bb`) of a stored odd field with a rational array against the value
of the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_10 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (r : Fin (M + 1) → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.polarTable (bP - r)).dβ).dβ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 24 - TrigPoly2.eval
        (((Eigenpair.SineTrig.polarTable r).dβ).dβ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_10 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_10 r (bP - r) β θ
  rw [show r + (bP - r) = bP by abel] at e
  exact e.trans hΔ

/-- The exact variable `25` (`V1t`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_11 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 25 = TrigPoly2.eval
        ((Eigenpair.SineTrig.polarTable bP).dθ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_one_eq_map B h
  change (B.laterVelocityTrig 1).dθ.eval β θ = _
  simp only [h0, ← map_dθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `11` (`V1t`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_11 (a Δ : Fin (M + 1) → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        ((Eigenpair.SineTrig.polarTable (a + Δ)).dθ)
        β θ -
      TrigPoly2.eval
        ((Eigenpair.SineTrig.polarTable a).dθ)
        β θ| ≤
      TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.polarTable Δ).dθ) := by
  simp only [Eigenpair.SineTrig.polarTable_add, dθ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `25` (`V1t`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_11 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (r : Fin (M + 1) → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.polarTable (bP - r)).dθ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 25 - TrigPoly2.eval
        ((Eigenpair.SineTrig.polarTable r).dθ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_11 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_11 r (bP - r) β θ
  rw [show r + (bP - r) = bP by abel] at e
  exact e.trans hΔ

/-- The exact variable `26` (`W1`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_12 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 26 = TrigPoly2.eval
        (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable bP)))
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_one_eq_map B h
  change (polarDivSinβθ B.laterVelocityTrig).eval β θ = _
  simp only [polarDivSinβθ, h0, ← map_divSinβ, ← map_divSinθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `12` (`W1`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_12 (a Δ : Fin (M + 1) → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (a + Δ))))
        β θ -
      TrigPoly2.eval
        (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable a)))
        β θ| ≤
      TrigPoly2.l1Norm
        (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable Δ))) := by
  simp only [Eigenpair.SineTrig.polarTable_add, divSinβ_add, divSinθ_add, eval_add,
    add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `26` (`W1`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_12 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (r : Fin (M + 1) → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (bP - r))))
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 26 - TrigPoly2.eval
        (divSinθ (divSinβ (Eigenpair.SineTrig.polarTable r)))
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_12 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_12 r (bP - r) β θ
  rw [show r + (bP - r) = bP by abel] at e
  exact e.trans hΔ

/-- The exact variable `27` (`W1t`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_13 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 27 = TrigPoly2.eval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable bP))).dθ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_one_eq_map B h
  change (polarDivSinβθ B.laterVelocityTrig).dθ.eval β θ = _
  simp only [polarDivSinβθ, h0, ← map_dθ, ← map_divSinβ, ← map_divSinθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `13` (`W1t`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_13 (a Δ : Fin (M + 1) → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (a + Δ)))).dθ)
        β θ -
      TrigPoly2.eval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable a))).dθ)
        β θ| ≤
      TrigPoly2.l1Norm
        ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable Δ))).dθ) := by
  simp only [Eigenpair.SineTrig.polarTable_add, dθ_add, divSinβ_add, divSinθ_add, eval_add,
    add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `27` (`W1t`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_13 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (r : Fin (M + 1) → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (bP - r)))).dθ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 27 - TrigPoly2.eval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable r))).dθ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_13 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_13 r (bP - r) β θ
  rw [show r + (bP - r) = bP by abel] at e
  exact e.trans hΔ

/-- The exact variable `28` (`W1tt`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_14 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 28 = TrigPoly2.eval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable bP))).dθ).dθ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_one_eq_map B h
  change (polarDivSinβθ B.laterVelocityTrig).dθ.dθ.eval β θ = _
  simp only [polarDivSinβθ, h0, ← map_dθ, ← map_divSinβ, ← map_divSinθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `14` (`W1tt`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_14 (a Δ : Fin (M + 1) → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (a + Δ)))).dθ).dθ)
        β θ -
      TrigPoly2.eval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable a))).dθ).dθ)
        β θ| ≤
      TrigPoly2.l1Norm
        (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable Δ))).dθ).dθ) := by
  simp only [Eigenpair.SineTrig.polarTable_add, dθ_add, divSinβ_add, divSinθ_add, eval_add,
    add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `28` (`W1tt`) of a stored odd field with a rational array against the value
of the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_14 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (r : Fin (M + 1) → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable (bP - r)))).dθ).dθ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 28 - TrigPoly2.eval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.polarTable r))).dθ).dθ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_14 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_14 r (bP - r) β θ
  rw [show r + (bP - r) = bP by abel] at e
  exact e.trans hΔ

/-- The exact variable `29` (`V2`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_15 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 29 = TrigPoly2.eval
        (Eigenpair.SineTrig.swirlTable aS)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_two_eq_map B h
  change (B.laterVelocityTrig 2).eval β θ = _
  simp only [h0]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `15` (`V2`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_15 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (Eigenpair.SineTrig.swirlTable (a + Δ))
        β θ -
      TrigPoly2.eval
        (Eigenpair.SineTrig.swirlTable a)
        β θ| ≤
      TrigPoly2.l1Norm
        (Eigenpair.SineTrig.swirlTable Δ) := by
  simp only [Eigenpair.SineTrig.swirlTable_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `29` (`V2`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_15 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (Eigenpair.SineTrig.swirlTable (aS - r))
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 29 - TrigPoly2.eval
        (Eigenpair.SineTrig.swirlTable r)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_15 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_15 r (aS - r) β θ
  rw [show r + (aS - r) = aS by abel] at e
  exact e.trans hΔ

/-- The exact variable `30` (`V2b`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_16 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 30 = TrigPoly2.eval
        ((Eigenpair.SineTrig.swirlTable aS).dβ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_two_eq_map B h
  change (B.laterVelocityTrig 2).dβ.eval β θ = _
  simp only [h0, ← map_dβ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `16` (`V2b`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_16 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        ((Eigenpair.SineTrig.swirlTable (a + Δ)).dβ)
        β θ -
      TrigPoly2.eval
        ((Eigenpair.SineTrig.swirlTable a).dβ)
        β θ| ≤
      TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.swirlTable Δ).dβ) := by
  simp only [Eigenpair.SineTrig.swirlTable_add, dβ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `30` (`V2b`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_16 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.swirlTable (aS - r)).dβ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 30 - TrigPoly2.eval
        ((Eigenpair.SineTrig.swirlTable r).dβ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_16 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_16 r (aS - r) β θ
  rw [show r + (aS - r) = aS by abel] at e
  exact e.trans hΔ

/-- The exact variable `31` (`V2bb`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_17 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 31 = TrigPoly2.eval
        (((Eigenpair.SineTrig.swirlTable aS).dβ).dβ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_two_eq_map B h
  change (B.laterVelocityTrig 2).dβ.dβ.eval β θ = _
  simp only [h0, ← map_dβ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `17` (`V2bb`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_17 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (((Eigenpair.SineTrig.swirlTable (a + Δ)).dβ).dβ)
        β θ -
      TrigPoly2.eval
        (((Eigenpair.SineTrig.swirlTable a).dβ).dβ)
        β θ| ≤
      TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.swirlTable Δ).dβ).dβ) := by
  simp only [Eigenpair.SineTrig.swirlTable_add, dβ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `31` (`V2bb`) of a stored odd field with a rational array against the value
of the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_17 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (((Eigenpair.SineTrig.swirlTable (aS - r)).dβ).dβ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 31 - TrigPoly2.eval
        (((Eigenpair.SineTrig.swirlTable r).dβ).dβ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_17 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_17 r (aS - r) β θ
  rw [show r + (aS - r) = aS by abel] at e
  exact e.trans hΔ

/-- The exact variable `32` (`V2t`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_18 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 32 = TrigPoly2.eval
        ((Eigenpair.SineTrig.swirlTable aS).dθ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_two_eq_map B h
  change (B.laterVelocityTrig 2).dθ.eval β θ = _
  simp only [h0, ← map_dθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `18` (`V2t`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_18 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        ((Eigenpair.SineTrig.swirlTable (a + Δ)).dθ)
        β θ -
      TrigPoly2.eval
        ((Eigenpair.SineTrig.swirlTable a).dθ)
        β θ| ≤
      TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.swirlTable Δ).dθ) := by
  simp only [Eigenpair.SineTrig.swirlTable_add, dθ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `32` (`V2t`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_18 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        ((Eigenpair.SineTrig.swirlTable (aS - r)).dθ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 32 - TrigPoly2.eval
        ((Eigenpair.SineTrig.swirlTable r).dθ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_18 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_18 r (aS - r) β θ
  rw [show r + (aS - r) = aS by abel] at e
  exact e.trans hΔ

/-- The exact variable `33` (`V2q`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_19 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 33 = TrigPoly2.eval
        (divSinθ (Eigenpair.SineTrig.swirlTable aS))
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_two_eq_map B h
  change (swirlDivSinθ B.laterVelocityTrig).eval β θ = _
  simp only [swirlDivSinθ, h0, ← map_divSinθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `19` (`V2q`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_19 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (divSinθ (Eigenpair.SineTrig.swirlTable (a + Δ)))
        β θ -
      TrigPoly2.eval
        (divSinθ (Eigenpair.SineTrig.swirlTable a))
        β θ| ≤
      TrigPoly2.l1Norm
        (divSinθ (Eigenpair.SineTrig.swirlTable Δ)) := by
  simp only [Eigenpair.SineTrig.swirlTable_add, divSinθ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `33` (`V2q`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_19 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (divSinθ (Eigenpair.SineTrig.swirlTable (aS - r)))
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 33 - TrigPoly2.eval
        (divSinθ (Eigenpair.SineTrig.swirlTable r))
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_19 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_19 r (aS - r) β θ
  rw [show r + (aS - r) = aS by abel] at e
  exact e.trans hΔ

/-- The exact variable `34` (`W2`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_20 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 34 = TrigPoly2.eval
        (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable aS)))
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_two_eq_map B h
  change (swirlDivSinβθ B.laterVelocityTrig).eval β θ = _
  simp only [swirlDivSinβθ, h0, ← map_divSinβ, ← map_divSinθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `20` (`W2`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_20 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (a + Δ))))
        β θ -
      TrigPoly2.eval
        (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable a)))
        β θ| ≤
      TrigPoly2.l1Norm
        (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable Δ))) := by
  simp only [Eigenpair.SineTrig.swirlTable_add, divSinβ_add, divSinθ_add, eval_add,
    add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `34` (`W2`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_20 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (aS - r))))
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 34 - TrigPoly2.eval
        (divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable r)))
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_20 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_20 r (aS - r) β θ
  rw [show r + (aS - r) = aS by abel] at e
  exact e.trans hΔ

/-- The exact variable `35` (`W2t`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_21 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 35 = TrigPoly2.eval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable aS))).dθ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_two_eq_map B h
  change (swirlDivSinβθ B.laterVelocityTrig).dθ.eval β θ = _
  simp only [swirlDivSinβθ, h0, ← map_dθ, ← map_divSinβ, ← map_divSinθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `21` (`W2t`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_21 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (a + Δ)))).dθ)
        β θ -
      TrigPoly2.eval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable a))).dθ)
        β θ| ≤
      TrigPoly2.l1Norm
        ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable Δ))).dθ) := by
  simp only [Eigenpair.SineTrig.swirlTable_add, dθ_add, divSinβ_add, divSinθ_add, eval_add,
    add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `35` (`W2t`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_21 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (aS - r)))).dθ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 35 - TrigPoly2.eval
        ((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable r))).dθ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_21 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_21 r (aS - r) β θ
  rw [show r + (aS - r) = aS by abel] at e
  exact e.trans hΔ

/-- The exact variable `36` (`W2tt`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_22 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 36 = TrigPoly2.eval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable aS))).dθ).dθ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_two_eq_map B h
  change (swirlDivSinβθ B.laterVelocityTrig).dθ.dθ.eval β θ = _
  simp only [swirlDivSinβθ, h0, ← map_dθ, ← map_divSinβ, ← map_divSinθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `22` (`W2tt`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_22 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (a + Δ)))).dθ).dθ)
        β θ -
      TrigPoly2.eval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable a))).dθ).dθ)
        β θ| ≤
      TrigPoly2.l1Norm
        (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable Δ))).dθ).dθ) := by
  simp only [Eigenpair.SineTrig.swirlTable_add, dθ_add, divSinβ_add, divSinθ_add, eval_add,
    add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `36` (`W2tt`) of a stored odd field with a rational array against the value
of the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_22 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable (aS - r)))).dθ).dθ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 36 - TrigPoly2.eval
        (((divSinθ (divSinβ (Eigenpair.SineTrig.swirlTable r))).dθ).dθ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_22 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_22 r (aS - r) β θ
  rw [show r + (aS - r) = aS by abel] at e
  exact e.trans hΔ

/-- The exact variable `37` (`D0`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_23 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 37 = TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.radialTable aR))
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_zero_eq_map B h
  change (divCosβ (B.laterVelocityTrig 0)).eval β θ = _
  simp only [h0, ← map_divCosβ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `23` (`D0`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_23 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.radialTable (a + Δ)))
        β θ -
      TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.radialTable a))
        β θ| ≤
      TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.radialTable Δ)) := by
  simp only [Eigenpair.SineTrig.radialTable_add, divCosβ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `37` (`D0`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_23 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aR : Fin M → Fin L → ℚ}
    (h : B.laterRadial = fun m l ↦ (aR m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.radialTable (aR - r)))
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 37 - TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.radialTable r))
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_23 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_23 r (aR - r) β θ
  rw [show r + (aR - r) = aR by abel] at e
  exact e.trans hΔ

/-- The exact variable `38` (`D1`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_24 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 38 = TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.polarTable bP))
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_one_eq_map B h
  change (divCosβ (B.laterVelocityTrig 1)).eval β θ = _
  simp only [h0, ← map_divCosβ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `24` (`D1`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_24 (a Δ : Fin (M + 1) → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.polarTable (a + Δ)))
        β θ -
      TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.polarTable a))
        β θ| ≤
      TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.polarTable Δ)) := by
  simp only [Eigenpair.SineTrig.polarTable_add, divCosβ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `38` (`D1`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_24 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {bP : Fin (M + 1) → Fin L → ℚ}
    (h : B.laterPolar = fun m l ↦ (bP m l : ℝ)) (r : Fin (M + 1) → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.polarTable (bP - r)))
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 38 - TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.polarTable r))
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_24 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_24 r (bP - r) β θ
  rw [show r + (bP - r) = bP by abel] at e
  exact e.trans hΔ

/-- The exact variable `39` (`D2`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_25 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 39 = TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.swirlTable aS))
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := laterVelocityTrig_two_eq_map B h
  change (divCosβ (B.laterVelocityTrig 2)).eval β θ = _
  simp only [h0, ← map_divCosβ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `25` (`D2`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_25 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.swirlTable (a + Δ)))
        β θ -
      TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.swirlTable a))
        β θ| ≤
      TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.swirlTable Δ)) := by
  simp only [Eigenpair.SineTrig.swirlTable_add, divCosβ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `39` (`D2`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_25 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aS : Fin M → Fin L → ℚ}
    (h : B.swirl = fun m l ↦ (aS m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (divCosβ (Eigenpair.SineTrig.swirlTable (aS - r)))
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 39 - TrigPoly2.eval
        (divCosβ (Eigenpair.SineTrig.swirlTable r))
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_25 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_25 r (aS - r) β θ
  rw [show r + (aS - r) = aS by abel] at e
  exact e.trans hΔ

/-- The exact variable `50` (`P`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_26 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aP : Fin M → Fin L → ℚ}
    (h : B.pressure = fun m l ↦ (aP m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 50 = TrigPoly2.eval
        (FiniteRank.OddTrig.pressureTable aP)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := firstColumn_pressureTrig_eq_map B h
  change B.firstColumn.pressureTrig.eval β θ = _
  simp only [h0]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `26` (`P`) by at most the
`ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_26 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        (FiniteRank.OddTrig.pressureTable (a + Δ))
        β θ -
      TrigPoly2.eval
        (FiniteRank.OddTrig.pressureTable a)
        β θ| ≤
      TrigPoly2.l1Norm
        (FiniteRank.OddTrig.pressureTable Δ) := by
  simp only [FiniteRank.OddTrig.pressureTable_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `50` (`P`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_26 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aP : Fin M → Fin L → ℚ}
    (h : B.pressure = fun m l ↦ (aP m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        (FiniteRank.OddTrig.pressureTable (aP - r))
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 50 - TrigPoly2.eval
        (FiniteRank.OddTrig.pressureTable r)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_26 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_26 r (aP - r) β θ
  rw [show r + (aP - r) = aP by abel] at e
  exact e.trans hΔ

/-- The exact variable `51` (`Pb`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_27 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aP : Fin M → Fin L → ℚ}
    (h : B.pressure = fun m l ↦ (aP m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 51 = TrigPoly2.eval
        ((FiniteRank.OddTrig.pressureTable aP).dβ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := firstColumn_pressureTrig_eq_map B h
  change B.firstColumn.pressureTrig.dβ.eval β θ = _
  simp only [h0, ← map_dβ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `27` (`Pb`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_27 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        ((FiniteRank.OddTrig.pressureTable (a + Δ)).dβ)
        β θ -
      TrigPoly2.eval
        ((FiniteRank.OddTrig.pressureTable a).dβ)
        β θ| ≤
      TrigPoly2.l1Norm
        ((FiniteRank.OddTrig.pressureTable Δ).dβ) := by
  simp only [FiniteRank.OddTrig.pressureTable_add, dβ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `51` (`Pb`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_27 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aP : Fin M → Fin L → ℚ}
    (h : B.pressure = fun m l ↦ (aP m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        ((FiniteRank.OddTrig.pressureTable (aP - r)).dβ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 51 - TrigPoly2.eval
        ((FiniteRank.OddTrig.pressureTable r).dβ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_27 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_27 r (aP - r) β θ
  rw [show r + (aP - r) = aP by abel] at e
  exact e.trans hΔ

/-- The exact variable `52` (`Pt`) of a stored odd field with a rational array is the value of the
table of the array, for every `(β, θ)`. -/
theorem eigenExactVars_eq_eval_28 (B : Eigenpair.CandidateCoefficients M L) {N K : ℕ}
    (A : CandidateCoefficients N K) {aP : Fin M → Fin L → ℚ}
    (h : B.pressure = fun m l ↦ (aP m l : ℝ)) (β θ : ℝ) :
    eigenExactVars B A β θ 52 = TrigPoly2.eval
        ((FiniteRank.OddTrig.pressureTable aP).dθ)
        β θ := by
  have hf : ∀ c : ℚ, algebraMap ℝ ℝ (algebraMap ℚ ℝ c) = algebraMap ℚ ℝ c := fun _ ↦ rfl
  have h0 := firstColumn_pressureTrig_eq_map B h
  change B.firstColumn.pressureTrig.dθ.eval β θ = _
  simp only [h0, ← map_dθ]
  exact eval_map _ hf _ _ _

/-- Changing the array by `Δ` changes the value of the table of the factor `28` (`Pt`) by at most
the `ℓ¹` norm of the table of `Δ`, for all rational arrays and every `(β, θ)`. -/
theorem abs_eval_eigenTable_add_sub_le_28 (a Δ : Fin M → Fin L → ℚ) (β θ : ℝ) :
    |TrigPoly2.eval
        ((FiniteRank.OddTrig.pressureTable (a + Δ)).dθ)
        β θ -
      TrigPoly2.eval
        ((FiniteRank.OddTrig.pressureTable a).dθ)
        β θ| ≤
      TrigPoly2.l1Norm
        ((FiniteRank.OddTrig.pressureTable Δ).dθ) := by
  simp only [FiniteRank.OddTrig.pressureTable_add, dθ_add, eval_add, add_sub_cancel_left]
  exact abs_eval_le_l1Norm _ _ _

/-- The exact variable `52` (`Pt`) of a stored odd field with a rational array against the value of
the table of another rational array `r`: at most a bound of the `ℓ¹` norm of the table of the
difference, for every `(β, θ)`. -/
theorem abs_eigenExactVars_sub_eval_le_28 (B : Eigenpair.CandidateCoefficients M L)
    {N K : ℕ} (A : CandidateCoefficients N K) {aP : Fin M → Fin L → ℚ}
    (h : B.pressure = fun m l ↦ (aP m l : ℝ)) (r : Fin M → Fin L → ℚ) {νΔ : ℝ}
    (hΔ : TrigPoly2.l1Norm
        ((FiniteRank.OddTrig.pressureTable (aP - r)).dθ)
        ≤ νΔ) (β θ : ℝ) :
    |eigenExactVars B A β θ 52 - TrigPoly2.eval
        ((FiniteRank.OddTrig.pressureTable r).dθ)
        β θ| ≤ νΔ := by
  rw [eigenExactVars_eq_eval_28 B A h β θ]
  have e := abs_eval_eigenTable_add_sub_le_28 r (aP - r) β θ
  rw [show r + (aP - r) = aP by abel] at e
  exact e.trans hΔ

end NavierStokes.Nonuniqueness.Exact.EigenResidual
