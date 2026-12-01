/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.InstanceStatements
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
public import PDE.Analysis.Scalar.Sums
public import PDE.Analysis.Complex.Numbers
public import PDE.Analysis.MeasureTheory.Integral

/-!
# The Gram matrix of the generators is positive definite

The explicit matrix `testPairingMatrix` of the pairings of the generators splits into blocks by cell
and label, and each block is a positive multiple of the form of a Gram matrix of test polynomials.
The main result is `Breakdown.CertCell.Instance.rowPairingPosDef`: for row values with
`IsRowValues`, `R.testPairingMatrix M.box` is positive definite.
`NavierStokes.Unforced.CertCell.CellLayerConclusion` uses it, and
`NavierStokes.Unforced.CertCell.InstanceClassForm` uses the block lemmas `entry_eq` and
`entry_zero`.

## Motivation

The row fields are defined with the inverse square root of the Gram matrix of the
generators, so this matrix must be positive definite. By the pairing formula it is the
explicit matrix `testPairingMatrix`. Is that matrix positive definite when the Gram matrices
of the test polynomials on each cell and label are? The module proves the proposition
`RowPairingPosDef`. It serves the instance part of the cell layer (question `unforced`).

## The idea

Two rows are in the same block if they have the same cell and labels equal up to sign. The
matrix vanishes between different blocks, so the quadratic form of a real vector `x` is the
sum of the forms of the blocks. A row of a block has a label `ι`, a test index and a part
(real, with factor `1`, or imaginary, with factor `-i`). Collect the coefficients of `x`
into the complex vector `rowVec` indexed by the test indices. Then the form of the block is
`2π` times `blockFactor ι` times `Re ⟨rowVec, B rowVec⟩`, where `B` is the Gram matrix
`testBlockMatrix` of the test polynomials with the weight `r` on the rectangle. `B` is
positive definite by the clause `block_posDef` of `IsRowValues`, and `rowVec` is not zero if
`x` is not zero at a row of the block.

## Main results

* **all** `Breakdown.CertCell.Instance.rowPairingPosDef`: the proposition `RowPairingPosDef`.
  For row values with `IsRowValues`, the matrix `R.testPairingMatrix M.box` is positive
  definite.
* **definition** `Breakdown.CertCell.Instance.Internal.RowPairing.blockEntry`,
  `Breakdown.CertCell.Instance.Internal.RowPairing.blockFactor`,
  `Breakdown.CertCell.Instance.Internal.RowPairing.rowVec`: the entry of the Gram matrix of
  the tests of a cell and a label, the factor `2` if `ι = -ι` and `1` otherwise, and the
  complex vector of a real vector `x` on one cell and label.
* **all** `Breakdown.CertCell.Instance.Internal.RowPairing.entry_zero`,
  `Breakdown.CertCell.Instance.Internal.RowPairing.entry_eq`: the entry `(a, b)` of
  `testPairingMatrix` is zero if the rows are in different blocks, and for rows with the
  same cell and label it is `2π blockFactor` times the real part of the product of the two
  factors and one block entry.
* **all** `Breakdown.CertCell.Instance.Internal.RowPairing.quad_split`: the quadratic form
  of `x` is the sum over the pairs (cell, label) of the forms restricted to the rows with
  that cell and label.
* **all** `Breakdown.CertCell.Instance.Internal.RowPairing.block_quad`: the restricted form
  is `2π blockFactor ι Re ⟨rowVec, testBlockMatrix rowVec⟩`.
* **all** `Breakdown.CertCell.Instance.Internal.RowPairing.block_pos`: this number is
  positive if `x` is not zero at a row of the block.

There are 16 further lemmas: symmetry of the entries, conjugation of block entries, sums
over the rows of a block, and continuity and compactness on a rectangle.

## Relations

The proposition, `Breakdown.CertCell.RowValues.testPairingMatrix` and
`Breakdown.CertCell.RowValues.SameBlock` are defined in
`NavierStokes.Unforced.CertCell.InstanceStatements`; `IsRowValues` in
`NavierStokes.Unforced.CertCell.StatementDefs`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerConclusion`; the block description is used in
`NavierStokes.Unforced.CertCell.InstanceClassForm`.

## What stays open

Positive definiteness of the Gram matrix of the test polynomials of each cell and label is
the clause `block_posDef` of `IsRowValues`. It is a condition of the cell system on finitely
many matrices of integrals of polynomials.
-/

open PDE.Analysis

@[expose] public section

open scoped ComplexOrder
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Instance

open CellCert.CellAnalysis (CellBox)

namespace Internal

namespace RowPairing

variable {count rowCount : ℕ}

def blockEntry (R : RowValues count rowCount) (box : Fin count → CellBox) (K : Fin count) (ι : ℤ × ℤ)
    (i j : ℕ) : ℂ :=
  ∫ p in (box K).rect, (p.1 : ℂ) * ∑ c : Fin 3,
    (R.testField K ι j c).eval (box K) p * starRingEnd ℂ ((R.testField K ι i c).eval (box K) p)

def blockFactor (ι : ℤ × ℤ) : ℝ := if ι = -ι then 2 else 1

def rowVec (R : RowValues count rowCount) (x : Fin rowCount → ℝ) (K : Fin count) (ι : ℤ × ℤ) :
    Fin (R.testCount K ι) → ℂ := fun j =>
  ∑ a, if (R.cellOf a = K ∧ R.labelOf a = ι) ∧ R.testOf a = (j : ℕ) then
    (x a : ℂ) * rowPartFactor (R.realPart a) else 0

theorem blockFactor_pos (ι : ℤ × ℤ) : 0 < blockFactor ι := by
  unfold blockFactor; split_ifs <;> norm_num

theorem testBlockMatrix_apply (R : RowValues count rowCount) (box : Fin count → CellBox) (K : Fin count)
    (ι : ℤ × ℤ) (i j : Fin (R.testCount K ι)) :
    R.testBlockMatrix box K ι i j = blockEntry R box K ι i j := rfl

theorem blockEntry_integrable (R : RowValues count rowCount) (box : Fin count → CellBox) (K : Fin count)
    (ι : ℤ × ℤ) (i j : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * ∑ c : Fin 3,
      (R.testField K ι j c).eval (box K) p * starRingEnd ℂ ((R.testField K ι i c).eval (box K) p))
      (box K).rect := by
  refine ContinuousOn.integrableOn_compact (CellCert.CellAnalysis.rect_compact _) (Continuous.continuousOn ?_)
  refine (Complex.continuous_ofReal.comp continuous_fst).mul (continuous_finsetSum _ fun c _ => ?_)
  exact (cellPoly_eval_continuous _ _).mul (Complex.continuous_conj.comp (cellPoly_eval_continuous _ _))

theorem blockEntry_conj (R : RowValues count rowCount) (box : Fin count → CellBox) (K : Fin count)
    (ι : ℤ × ℤ) (i j : ℕ) :
    blockEntry R box K ι j i = starRingEnd ℂ (blockEntry R box K ι i j) := by
  unfold blockEntry
  rw [← integral_conj]
  congr 1
  funext p
  simp only [map_mul, map_sum, Complex.conj_conj, Complex.conj_ofReal]
  congr 1
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

variable {M : CellMesh} {R : RowValues M.count rowCount} {m : ℕ} {tauMax : ℝ}

theorem sameBlock_label (hR : IsRowValues M R m tauMax) {a b : Fin rowCount} (h : R.SameBlock a b) :
    R.labelOf a = R.labelOf b :=
  h.2.elim id (hR.rows_one_member a b h.1)

theorem sameBlock_symm {a b : Fin rowCount} (h : R.SameBlock a b) : R.SameBlock b a :=
  ⟨h.1.symm, h.2.elim (fun e => Or.inl e.symm) (fun e => Or.inr (by rw [e, neg_neg]))⟩

theorem entry_zero {a b : Fin rowCount} (h : ¬ R.SameBlock a b) :
    R.testPairingMatrix M.box a b = 0 := by
  simp only [RowValues.testPairingMatrix, ite_eq_right h]

theorem entry_eq (hR : IsRowValues M R m tauMax) (a b : Fin rowCount)
    (hK : R.cellOf b = R.cellOf a) (hι : R.labelOf b = R.labelOf a) :
    R.testPairingMatrix M.box a b = 2 * Real.pi * blockFactor (R.labelOf a) *
      (rowPartFactor (R.realPart a) * starRingEnd ℂ (rowPartFactor (R.realPart b)) *
        blockEntry R M.box (R.cellOf a) (R.labelOf a) (R.testOf b) (R.testOf a)).re := by
  have hsb : R.SameBlock a b := ⟨hK.symm, Or.inl hι.symm⟩
  have hint := blockEntry_integrable R M.box (R.cellOf a) (R.labelOf a) (R.testOf b) (R.testOf a)
  have hvb : ∀ c p, R.testValue M.box b c p =
      (R.testField (R.cellOf a) (R.labelOf a) (R.testOf b) c).eval (M.box (R.cellOf a)) p := by
    intro c p
    unfold RowValues.testValue
    rw [hK, hι]
  simp only [RowValues.testPairingMatrix]
  rw [ite_eq_left hsb]
  simp only [ite_eq_left hι.symm, hvb]
  unfold RowValues.testValue
  by_cases hs : R.labelOf a = -R.labelOf a
  · have hra := hR.zero_label_real a hs
    have hrb := hR.zero_label_real b (by rw [hι]; exact hs)
    have hlt : R.testOf b < R.testCount (R.cellOf a) (R.labelOf a) := by
      have := hR.test_index b
      rwa [hK, hι] at this
    have hconj := (hR.tests_conj (R.cellOf a) (R.labelOf a) (hR.row_tested a)).2 (R.testOf b) hlt
    rw [← hs] at hconj
    have hs' : R.labelOf a = -R.labelOf b := by rw [hι]; exact hs
    simp only [ite_eq_left hs']
    have key := setIntegral_fst_mul_re_const_mul _ _ hint ((2 : ℝ) : ℂ)
    rw [Complex.re_ofReal_mul] at key
    unfold blockEntry
    simp only [blockFactor, ite_eq_left hs, hra, hrb, rowPartFactor, ↓reduceIte, map_one, one_mul]
    rw [mul_assoc (2 * Real.pi) 2, ← key]
    congr 2
    funext p
    congr 1
    rw [Complex.ofReal_ofNat, two_mul]
    congr 2
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    exact hconj c p
  · have hs' : ¬ R.labelOf a = -R.labelOf b := by rw [hι]; exact hs
    simp only [ite_eq_right hs']
    have key := setIntegral_fst_mul_re_const_mul _ _ hint
      (rowPartFactor (R.realPart a) * starRingEnd ℂ (rowPartFactor (R.realPart b)))
    unfold blockEntry
    simp only [blockFactor, ite_eq_right hs, mul_one, add_zero]
    rw [← key]

theorem entry_symm (hR : IsRowValues M R m tauMax) (a b : Fin rowCount) :
    R.testPairingMatrix M.box b a = R.testPairingMatrix M.box a b := by
  by_cases hsb : R.SameBlock a b
  · have hK : R.cellOf b = R.cellOf a := hsb.1.symm
    have hι : R.labelOf b = R.labelOf a := (sameBlock_label hR hsb).symm
    rw [entry_eq hR a b hK hι, entry_eq hR b a hK.symm hι.symm, hK, hι]
    congr 1
    rw [← Complex.conj_re]
    congr 1
    rw [blockEntry_conj]
    simp only [map_mul, Complex.conj_conj]
    ring
  · rw [entry_zero hsb, entry_zero (fun h => hsb (sameBlock_symm h))]

theorem mulVec_rowVec (hR : IsRowValues M R m tauMax) (x : Fin rowCount → ℝ) (K : Fin M.count)
    (ι : ℤ × ℤ) (i : Fin (R.testCount K ι)) :
    (Matrix.mulVec (R.testBlockMatrix M.box K ι) (rowVec R x K ι)) i =
      ∑ a, if R.cellOf a = K ∧ R.labelOf a = ι then
        blockEntry R M.box K ι i (R.testOf a) * ((x a : ℂ) * rowPartFactor (R.realPart a)) else 0 := by
  simp only [Matrix.mulVec, dotProduct, rowVec, Finset.mul_sum, mul_ite, mul_zero, testBlockMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine sum_fin_ite_and_eq_val _ (R.testOf a) _ (fun h => ?_)
    (fun n => blockEntry R M.box K ι i n * ((x a : ℂ) * rowPartFactor (R.realPart a)))
  obtain ⟨h1, h2⟩ := h
  rw [← h1, ← h2]
  exact hR.test_index a

theorem quad_rowVec (hR : IsRowValues M R m tauMax) (x : Fin rowCount → ℝ) (K : Fin M.count)
    (ι : ℤ × ℤ) :
    star (rowVec R x K ι) ⬝ᵥ (Matrix.mulVec (R.testBlockMatrix M.box K ι) (rowVec R x K ι)) =
      ∑ b, ∑ a, if (R.cellOf b = K ∧ R.labelOf b = ι) ∧ (R.cellOf a = K ∧ R.labelOf a = ι) then
        (x b : ℂ) * starRingEnd ℂ (rowPartFactor (R.realPart b)) *
          blockEntry R M.box K ι (R.testOf b) (R.testOf a) * ((x a : ℂ) * rowPartFactor (R.realPart a))
        else 0 := by
  simp only [dotProduct, mulVec_rowVec hR, Pi.star_apply, rowVec, star_sum, star_ite_zero,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_fin_ite_and_eq_val _ (R.testOf b) _ (fun h => by
      obtain ⟨h1, h2⟩ := h
      rw [← h1, ← h2]
      exact hR.test_index b)
    (fun n => star ((x b : ℂ) * rowPartFactor (R.realPart b)) *
      ∑ a, if R.cellOf a = K ∧ R.labelOf a = ι then
        blockEntry R M.box K ι n (R.testOf a) * ((x a : ℂ) * rowPartFactor (R.realPart a)) else 0)]
  by_cases hb : R.cellOf b = K ∧ R.labelOf b = ι
  · rw [ite_eq_left hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : R.cellOf a = K ∧ R.labelOf a = ι
    · rw [ite_eq_left ha, ite_eq_left ⟨hb, ha⟩]
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.2), mul_zero]
  · rw [ite_eq_right hb]
    exact (Finset.sum_eq_zero fun a _ => ite_eq_right (fun h => hb h.1)).symm


/-- For row values (`IsRowValues`), the form of `testPairingMatrix` on the rows of one cell and
label is `2π blockFactor ι` times a form of `testBlockMatrix`. Precisely, for a real `x`, the sum of
`x a * R.testPairingMatrix M.box a b * x b` over the rows `a`, `b` with cell `K` and label `ι`
equals `2π * blockFactor ι * Re ⟨u, R.testBlockMatrix M.box K ι *ᵥ u⟩` with `u = rowVec R x K ι`. -/
theorem block_quad (hR : IsRowValues M R m tauMax) (x : Fin rowCount → ℝ) (K : Fin M.count) (ι : ℤ × ℤ) :
    ∑ a, ∑ b, (if (R.cellOf a = K ∧ R.labelOf a = ι) ∧ (R.cellOf b = K ∧ R.labelOf b = ι) then
      x a * R.testPairingMatrix M.box a b * x b else 0) =
      2 * Real.pi * blockFactor ι *
        (star (rowVec R x K ι) ⬝ᵥ (Matrix.mulVec (R.testBlockMatrix M.box K ι) (rowVec R x K ι))).re := by
  rw [quad_rowVec hR, Complex.re_sum, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hab : (R.cellOf a = K ∧ R.labelOf a = ι) ∧ (R.cellOf b = K ∧ R.labelOf b = ι)
  · rw [ite_eq_left hab, ite_eq_left ⟨hab.2, hab.1⟩]
    obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hab
    rw [entry_eq hR a b (hb1.trans ha1.symm) (hb2.trans ha2.symm), ha1, ha2]
    rw [show (x b : ℂ) * starRingEnd ℂ (rowPartFactor (R.realPart b)) *
        blockEntry R M.box K ι (R.testOf b) (R.testOf a) * ((x a : ℂ) * rowPartFactor (R.realPart a)) =
        ((x a * x b : ℝ) : ℂ) * (rowPartFactor (R.realPart a) * starRingEnd ℂ (rowPartFactor (R.realPart b)) *
          blockEntry R M.box K ι (R.testOf b) (R.testOf a)) by push_cast; ring, Complex.re_ofReal_mul]
    ring
  · rw [ite_eq_right hab, ite_eq_right (fun h => hab ⟨h.2, h.1⟩), Complex.zero_re, mul_zero]

theorem rowVec_ne_zero (hR : IsRowValues M R m tauMax) (x : Fin rowCount → ℝ) (a0 : Fin rowCount)
    (hx : x a0 ≠ 0) : rowVec R x (R.cellOf a0) (R.labelOf a0) ≠ 0 := by
  intro h
  have hj := congrFun h ⟨R.testOf a0, hR.test_index a0⟩
  have key : (starRingEnd ℂ (rowPartFactor (R.realPart a0)) *
      rowVec R x (R.cellOf a0) (R.labelOf a0) ⟨R.testOf a0, hR.test_index a0⟩).re = x a0 := by
    simp only [rowVec, Finset.mul_sum, Complex.re_sum, mul_ite, mul_zero]
    rw [Finset.sum_eq_single a0]
    · rw [ite_eq_left ⟨⟨rfl, rfl⟩, rfl⟩]
      cases h0 : R.realPart a0 <;> simp [rowPartFactor]
    · intro b _ hb
      split_ifs with hc
      · have hne : R.realPart b ≠ R.realPart a0 :=
          fun e => hb (hR.rows_distinct b a0 hc.1.1 hc.1.2 hc.2 e)
        cases hb' : R.realPart b <;> cases ha' : R.realPart a0 <;> simp_all [rowPartFactor]
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hj] at key
  simp at key
  exact hx key.symm

theorem block_nonneg (hR : IsRowValues M R m tauMax) (x : Fin rowCount → ℝ) (a0 : Fin rowCount) :
    0 ≤ (star (rowVec R x (R.cellOf a0) (R.labelOf a0)) ⬝ᵥ
      (Matrix.mulVec (R.testBlockMatrix M.box (R.cellOf a0) (R.labelOf a0))
        (rowVec R x (R.cellOf a0) (R.labelOf a0)))).re := by
  by_cases hw : rowVec R x (R.cellOf a0) (R.labelOf a0) = 0
  · rw [hw]; simp
  · exact ((Complex.pos_iff.mp
      ((hR.block_posDef _ _ (hR.row_tested a0)).dotProduct_mulVec_pos hw)).1).le

/-- For row values (`IsRowValues`), the form of the block of a row `a0` is positive at `rowVec` of a
real vector `x` with `x a0 ≠ 0`. Precisely, `0 < Re ⟨u, R.testBlockMatrix M.box K ι *ᵥ u⟩` with
`K = R.cellOf a0`, `ι = R.labelOf a0` and `u = rowVec R x K ι`. -/
theorem block_pos (hR : IsRowValues M R m tauMax) (x : Fin rowCount → ℝ) (a0 : Fin rowCount)
    (hx : x a0 ≠ 0) :
    0 < (star (rowVec R x (R.cellOf a0) (R.labelOf a0)) ⬝ᵥ
      (Matrix.mulVec (R.testBlockMatrix M.box (R.cellOf a0) (R.labelOf a0))
        (rowVec R x (R.cellOf a0) (R.labelOf a0)))).re :=
  (Complex.pos_iff.mp ((hR.block_posDef _ _ (hR.row_tested a0)).dotProduct_mulVec_pos
    (rowVec_ne_zero hR x a0 hx))).1

/-- For row values (`IsRowValues`), the form of `R.testPairingMatrix M.box` at a real `x` is the sum
over the pairs (cell, label) of its restricted forms. The restricted form of a pair is the sum of
`x a * R.testPairingMatrix M.box a b * x b` over the rows `a`, `b` with that cell and label. -/
theorem quad_split (hR : IsRowValues M R m tauMax) (x : Fin rowCount → ℝ) :
    star x ⬝ᵥ (Matrix.mulVec (R.testPairingMatrix M.box) x) =
      ∑ β ∈ Finset.univ.image (fun a => (R.cellOf a, R.labelOf a)),
        ∑ a, ∑ b, (if (R.cellOf a = β.1 ∧ R.labelOf a = β.2) ∧ (R.cellOf b = β.1 ∧ R.labelOf b = β.2) then
          x a * R.testPairingMatrix M.box a b * x b else 0) := by
  rw [Finset.sum_comm]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hterm : ∀ β : Fin M.count × (ℤ × ℤ),
      (if (R.cellOf a = β.1 ∧ R.labelOf a = β.2) ∧ (R.cellOf b = β.1 ∧ R.labelOf b = β.2) then
        x a * R.testPairingMatrix M.box a b * x b else 0) =
      if (R.cellOf a, R.labelOf a) = β then x a * R.testPairingMatrix M.box a b * x b else 0 := by
    intro β
    by_cases hsb : R.SameBlock a b
    · rw [← hsb.1, ← sameBlock_label hR hsb]
      simp only [and_self, Prod.ext_iff]
    · rw [entry_zero hsb]
      simp
  simp only [hterm]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ← mul_assoc]

end RowPairing

end Internal

open Internal.RowPairing in
/-- For row values with `IsRowValues`, the matrix `R.testPairingMatrix M.box` is positive definite.
The proof takes symmetry from `entry_symm`, splits the quadratic form of a vector `x ≠ 0` into
blocks by `quad_split`, and writes each block by `block_quad` as `2π blockFactor ι` times the form
of `testBlockMatrix` at `rowVec`. Every block is nonnegative by `block_nonneg`, and the block of a
row where `x` is not zero is positive by `block_pos`. -/
theorem rowPairingPosDef : RowPairingPosDef := by
  intro rowCount M R m tauMax hR
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun a b => ?_, fun x hx => ?_⟩
  · rw [star_trivial]
    exact entry_symm hR a b
  · obtain ⟨a0, ha0⟩ : ∃ a, x a ≠ 0 := Function.ne_iff.mp hx
    rw [quad_split hR]
    refine Finset.sum_pos' (fun β hβ => ?_) ⟨(R.cellOf a0, R.labelOf a0),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hβ
      rw [block_quad hR]
      exact mul_nonneg (mul_pos (by positivity) (blockFactor_pos _)).le (block_nonneg hR x a)
    · rw [block_quad hR]
      exact mul_pos (mul_pos (by positivity) (blockFactor_pos _)) (block_pos hR x a0 ha0)

end Instance

end CertCell

end Breakdown
