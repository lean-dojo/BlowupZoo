/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Data.List.GetD

public import AffineCore.Cascade.Statement.Induction
public import AffineCore.Cascade.Framework.Constants

/-!
# The level table of Proposition 5.7 (i)

Proposition 5.7 (i) states its amplitudes through a table `LevelTableCoeffs` of the statement, whose
rows are built recursively. The framework computes the same numbers with `CascadeCoeffs` and its
rows `LevelRow`. `tableOf` and `rowOf` translate, and `table_agree` shows that the entries `calC`,
`calCp` and `frakS` of the table are the framework's `Ccal`, `Ccalp` and `sfrak`.
-/

public section

noncomputable section
open Real

namespace AffineCore.Construction.Cascade.TableTranslation

open AffineCore.Framework.Cascade AffineCore.Cascade

/-- A framework level row as a statement table row. -/
def rowOf (R : LevelRow) : TableRow := ⟨R.C, R.Cp, R.S⟩

/-- The statement table coefficients of framework cascade coefficients. -/
@[expose] def tableOf (K : CascadeCoeffs) : LevelTableCoeffs := ⟨K.E0, K.cprime, K.csfrak, K.Dcoef⟩

/-- The table coefficients of `tableOf K` are nonnegative. -/
theorem tableOf_nonneg (K : CascadeCoeffs) : (tableOf K).CoeffsNonneg :=
  ⟨K.E0_nonneg, K.cprime_nonneg, K.csfrak_nonneg, K.Dcoef_nonneg⟩

/-- The zero row translates to the zero row. -/
private theorem rowOf_zero : rowOf LevelRow.zero = TableRow.zeroRow := rfl

/-- Reading row `i` of a translated list of rows, with the zero row as default, translates row `i`.
-/
private theorem getD_map_rowOf (rows : List LevelRow) (i : ℕ) :
    (rows.map rowOf).getD i TableRow.zeroRow = rowOf (rows.getD i LevelRow.zero) := by
  rw [← rowOf_zero, List.getD_map]

/-- The backward row lookup commutes with the translation. -/
private theorem rowBack_map (rows : List LevelRow) (k : ℕ) :
    LevelTableCoeffs.rowBack (rows.map rowOf) k = rowOf (CascadeCoeffs.back rows k) := by
  unfold LevelTableCoeffs.rowBack CascadeCoeffs.back
  rw [List.length_map]
  split_ifs
  · exact getD_map_rowOf rows _
  · rfl

/-- The next row of the statement table is the translation of the framework's next row. -/
private theorem rowNext_map (K : CascadeCoeffs) (rows : List LevelRow) :
    (tableOf K).rowNext (rows.map rowOf) = rowOf (K.nextRow rows) := by
  simp only [LevelTableCoeffs.rowNext, CascadeCoeffs.nextRow, rowBack_map, getD_map_rowOf,
    List.length_map, rowOf, tableOf]

/-- The first rows of the statement table are the translated framework rows. -/
private theorem tableRows_eq (K : CascadeCoeffs) (n : ℕ) :
    (tableOf K).tableRows n = (K.levelRows n).map rowOf := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [LevelTableCoeffs.tableRows, CascadeCoeffs.levelRows, ih, List.map_append,
      List.map_cons, List.map_nil, rowNext_map]

/-- Row `n` of the statement table is the translated framework row `n`. -/
private theorem tableRow_eq (K : CascadeCoeffs) (n : ℕ) :
    (tableOf K).tableRow n = rowOf (K.row n) := by
  unfold LevelTableCoeffs.tableRow CascadeCoeffs.row
  rw [tableRows_eq, getD_map_rowOf]

/-- The table entry `calC n r` is the framework's `Ccal n r`. -/
theorem calC_eq (K : CascadeCoeffs) (n r : ℕ) : (tableOf K).calC n r = K.Ccal n r := by
  unfold LevelTableCoeffs.calC CascadeCoeffs.Ccal; rw [tableRow_eq]; rfl

/-- The table entry `calCp n r` is the framework's `Ccalp n r`. -/
theorem calCp_eq (K : CascadeCoeffs) (n r : ℕ) : (tableOf K).calCp n r = K.Ccalp n r := by
  unfold LevelTableCoeffs.calCp CascadeCoeffs.Ccalp; rw [tableRow_eq]; rfl

/-- The table entry `frakS n r` is the framework's `sfrak n r`. -/
theorem frakS_eq (K : CascadeCoeffs) (n r : ℕ) : (tableOf K).frakS n r = K.sfrak n r := by
  unfold LevelTableCoeffs.frakS CascadeCoeffs.sfrak; rw [tableRow_eq]; rfl

/-- All three table entries agree with the framework coefficients at every level and order. -/
theorem table_agree (K : CascadeCoeffs) : ∀ n r : ℕ, (tableOf K).calC n r = K.Ccal n r ∧
    (tableOf K).calCp n r = K.Ccalp n r ∧ (tableOf K).frakS n r = K.sfrak n r :=
  fun n r ↦ ⟨calC_eq K n r, calCp_eq K n r, frakS_eq K n r⟩

/-- The stream function constant `pfrak W Cb r` is
`π / 2 · 2^r · kapRec (zetaLo²)⁻¹ zetaHi² (Cbar Cb) r`. -/
theorem pfrak_eq (W : LemmaSWindows) (Cb : ℕ → ℝ) (r : ℕ) :
    pfrak W Cb r =
      π / 2 * 2 ^ r * kapRec (W.zetaLo ^ 2)⁻¹ (W.zetaHi ^ 2) (Cbar Cb) r := by rfl

end AffineCore.Construction.Cascade.TableTranslation
