/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The constants of the cascade

The bookkeeping of the constants in the cascade induction. `ProfileNorms` holds nonnegative
increasing bounds on the profiles (`η`, `F`, `F'`, the bump `f`) and `UniversalData` the constants
that do not depend on the layer: the coefficient bounds `Cbar`, `Cbarp`, `cbar`, the propagator
constants `CR`, `CRc`, the rate `kap0` and the bracket bound `Ybr`. `CascadeCoeffs` are the inputs
of the level recursion and `LeafConsts` the constants of its leaves, combined by
`CascadeCoeffs.ofLeaf`.

The recursion `levelRows` produces, level by level, a row `(C, C', 𝔰)` of constants for each order
`r`: `C_0 = E0`, and each new row is built from the previous two by `nextRow`, with the quadratic
sums that come from the products of lower levels (`Ccal_succ`, `Ccalp_succ_succ`, `sfrak_succ`). All
rows are nonnegative (`row_nonneg`), and `Mcal k` is their maximum over the levels `n ≤ 4k + 20` and
the orders `r ≤ k`.
-/

public section

noncomputable section
open Real

namespace AffineCore.Framework.Cascade

/-- Bounds on the derivatives of the profiles, by order: `η`, `F`, `F'`, the bump `f`, and a
constant `μ₂`, all nonnegative and increasing in the order. -/
structure ProfileNorms where
  /-- Derivative bounds of the smooth step `η`. -/
  eta : ℕ → ℝ
  /-- Derivative bounds of the profile `F`. -/
  F : ℕ → ℝ
  /-- Derivative bounds of `F'`. -/
  Fpr : ℕ → ℝ
  /-- Derivative bounds of the bump `f`. -/
  f : ℕ → ℝ
  /-- The constant `μ₂` of the profiles. -/
  mu2 : ℝ
  /-- The bounds of `η` are nonnegative. -/
  eta_nonneg : ∀ k, 0 ≤ eta k
  /-- The bounds of `F` are nonnegative. -/
  F_nonneg : ∀ k, 0 ≤ F k
  /-- The bounds of `F'` are nonnegative. -/
  Fpr_nonneg : ∀ k, 0 ≤ Fpr k
  /-- The bounds of the bump are nonnegative. -/
  f_nonneg : ∀ k, 0 ≤ f k
  /-- `μ₂ ≥ 0`. -/
  mu2_nonneg : 0 ≤ mu2
  /-- The bounds of `η` increase with the order. -/
  eta_mono : Monotone eta
  /-- The bounds of `F` increase with the order. -/
  F_mono : Monotone F
  /-- The bounds of `F'` increase with the order. -/
  Fpr_mono : Monotone Fpr
  /-- The bounds of the bump increase with the order. -/
  f_mono : Monotone f

/-- The constants of the cascade that do not depend on the layer, with their positivity and
monotonicity. -/
structure UniversalData where

  /-- Coefficient bound of order `r`. -/
  Cbar : ℕ → ℝ

  /-- Second coefficient bound of order `r`. -/
  Cbarp : ℕ → ℝ

  /-- Lower-order coefficient bound of order `r`. -/
  cbar : ℕ → ℝ

  /-- Propagator constant. -/
  CR : ℝ

  /-- Propagator constant of order `k`. -/
  CRc : ℕ → ℝ

  /-- Positive base rate `κ₀`. -/
  kap0 : ℝ

  /-- Bound on the bracket factor, at least `1`. -/
  Ybr : ℝ
  /-- The profile norms. -/
  prof : ProfileNorms
  /-- `Cbar r ≥ 1`. -/
  one_le_Cbar : ∀ r, 1 ≤ Cbar r
  /-- `Cbarp r ≥ 1`. -/
  one_le_Cbarp : ∀ r, 1 ≤ Cbarp r
  /-- `cbar r ≥ 1`. -/
  one_le_cbar : ∀ r, 1 ≤ cbar r
  /-- `Cbar` increases with the order. -/
  Cbar_mono : Monotone Cbar
  /-- `Cbarp` increases with the order. -/
  Cbarp_mono : Monotone Cbarp
  /-- `cbar` increases with the order. -/
  cbar_mono : Monotone cbar
  /-- `CR ≥ 0`. -/
  CR_nonneg : 0 ≤ CR
  /-- `CRc k ≥ 0`. -/
  CRc_nonneg : ∀ k, 0 ≤ CRc k
  /-- `κ₀ > 0`. -/
  kap0_pos : 0 < kap0
  /-- `Ybr ≥ 1`. -/
  one_le_Ybr : 1 ≤ Ybr

namespace UniversalData

/-- `Cbar r ≥ 0`. -/
theorem Cbar_nonneg (U : UniversalData) (r : ℕ) : 0 ≤ U.Cbar r :=
  zero_le_one.trans (U.one_le_Cbar r)
/-- `Cbarp r ≥ 0`. -/
private theorem Cbarp_nonneg (U : UniversalData) (r : ℕ) : 0 ≤ U.Cbarp r :=
  zero_le_one.trans (U.one_le_Cbarp r)
/-- `cbar r ≥ 0`. -/
theorem cbar_nonneg (U : UniversalData) (r : ℕ) : 0 ≤ U.cbar r :=
  zero_le_one.trans (U.one_le_cbar r)
/-- `Ybr ≥ 0`. -/
theorem Ybr_nonneg (U : UniversalData) : 0 ≤ U.Ybr := zero_le_one.trans U.one_le_Ybr

/-- The level-zero constant of order `r`: `2^r` times the profile bounds of `η`, `F`, `f` and
`Cbarp r`. -/
@[expose] def Eseq (U : UniversalData) (r : ℕ) : ℝ :=
  2 ^ r * U.prof.eta r * U.Cbarp r * U.prof.F r * U.prof.f r

/-- The level-zero constants are nonnegative. -/
theorem Eseq_nonneg (U : UniversalData) (r : ℕ) : 0 ≤ U.Eseq r := by
  unfold Eseq
  have h1 := U.prof.eta_nonneg r
  have h2 := U.Cbarp_nonneg r
  have h3 := U.prof.F_nonneg r
  have h4 := U.prof.f_nonneg r
  positivity

end UniversalData

/-- The maximum of `c` over the indices `0..N`. -/
def cmax (c : ℕ → ℝ) (N : ℕ) : ℝ := (Finset.range (N + 1)).sup' (by simp) c

/-- Each `c j` with `j ≤ N` is at most the maximum. -/
theorem le_cmax (c : ℕ → ℝ) {j N : ℕ} (h : j ≤ N) : c j ≤ cmax c N :=
  Finset.le_sup' c (Finset.mem_range.2 (Nat.lt_succ_of_le h))

/-- The maximum of nonnegative values is nonnegative. -/
theorem cmax_nonneg (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) (N : ℕ) : 0 ≤ cmax c N :=
  (hc 0).trans (le_cmax c (Nat.zero_le N))

/-- The Duhamel sequence: `CR` at zero, then at each step the maximum of the previous value and
`2^N cmax c N` times it plus one. -/
@[expose] def duhSeq (CR : ℝ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => CR
  | N + 1 => max (duhSeq CR c N) (2 ^ N * cmax c N * duhSeq CR c N + 1)

/-- The Duhamel sequence increases at each step. -/
theorem duhSeq_succ_ge (CR : ℝ) (c : ℕ → ℝ) (N : ℕ) : duhSeq CR c N ≤ duhSeq CR c (N + 1) :=
  le_max_left _ _

/-- The Duhamel sequence is monotone. -/
theorem duhSeq_mono (CR : ℝ) (c : ℕ → ℝ) : Monotone (duhSeq CR c) :=
  monotone_nat_of_le_succ (duhSeq_succ_ge CR c)

/-- The Duhamel sequence is nonnegative when `CR` is. -/
theorem duhSeq_nonneg {CR : ℝ} (hCR : 0 ≤ CR) (c : ℕ → ℝ) (N : ℕ) : 0 ≤ duhSeq CR c N :=
  hCR.trans (duhSeq_mono CR c (Nat.zero_le N))

/-- Each step of the Duhamel sequence dominates `2^N cmax c N` times the previous value plus one. -/
theorem duhSeq_succ_ge' (CR : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    2 ^ N * cmax c N * duhSeq CR c N + 1 ≤ duhSeq CR c (N + 1) := le_max_right _ _

/-- The inputs of the level recursion, by order: the level-zero constants `E0`, the factor `c'` of
the derivative rows, the factor `c_𝔰` of the source rows and the Duhamel factor `D`. -/
structure CascadeCoeffs where
  /-- Level-zero constants. -/
  E0 : ℕ → ℝ
  /-- Factor of the `C'` rows. -/
  cprime : ℕ → ℝ
  /-- Factor of the source rows `𝔰`. -/
  csfrak : ℕ → ℝ
  /-- Duhamel factor. -/
  Dcoef : ℕ → ℝ
  /-- The level-zero constants are nonnegative. -/
  E0_nonneg : ∀ r, 0 ≤ E0 r
  /-- The factors of the `C'` rows are nonnegative. -/
  cprime_nonneg : ∀ r, 0 ≤ cprime r
  /-- The factors of the source rows are nonnegative. -/
  csfrak_nonneg : ∀ r, 0 ≤ csfrak r
  /-- The Duhamel factors are nonnegative. -/
  Dcoef_nonneg : ∀ r, 0 ≤ Dcoef r

/-- The constants of the cascade leaves: `cth` for the temperature, `com` for the vorticity and
`cZ`. -/
structure LeafConsts where
  /-- Temperature leaf constant. -/
  cth : ℕ → ℝ
  /-- Vorticity leaf constant. -/
  com : ℕ → ℝ
  /-- The leaf constant `cZ`. -/
  cZ : ℕ → ℝ
  /-- The temperature leaf constants are nonnegative. -/
  cth_nonneg : ∀ r, 0 ≤ cth r
  /-- The vorticity leaf constants are nonnegative. -/
  com_nonneg : ∀ r, 0 ≤ com r
  /-- The leaf constants `cZ` are nonnegative. -/
  cZ_nonneg : ∀ r, 0 ≤ cZ r

/-- The recursion inputs from the universal data and the leaf constants: `E0 = Eseq`, `c' = cZ`,
`c_𝔰 = cth + com`. -/
@[expose] def CascadeCoeffs.ofLeaf (U : UniversalData) (L : LeafConsts) : CascadeCoeffs where
  E0 := U.Eseq
  cprime := L.cZ
  csfrak := fun r ↦ L.cth r + L.com r
  Dcoef := fun r ↦ π / 2 * duhSeq U.CR (fun j ↦ 2 * U.cbar j) r
  E0_nonneg := U.Eseq_nonneg
  cprime_nonneg := L.cZ_nonneg
  csfrak_nonneg := fun r ↦ add_nonneg (L.cth_nonneg r) (L.com_nonneg r)
  Dcoef_nonneg := fun r ↦ mul_nonneg (by positivity) (duhSeq_nonneg U.CR_nonneg _ r)

/-- One row of the level recursion: constants `C`, `C'` and `𝔰` by order. -/
structure LevelRow where
  /-- The level constants `C`. -/
  C : ℕ → ℝ
  /-- The derivative constants `C'`. -/
  Cp : ℕ → ℝ
  /-- The source constants `𝔰`. -/
  S : ℕ → ℝ

namespace LevelRow

/-- The zero row. -/
@[expose] def zero : LevelRow := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The zero row has `C = 0`. -/
@[simp] theorem zero_C (r : ℕ) : zero.C r = 0 := by rfl
/-- The zero row has `C' = 0`. -/
@[simp] theorem zero_Cp (r : ℕ) : zero.Cp r = 0 := by rfl
/-- The zero row has `𝔰 = 0`. -/
@[simp] theorem zero_S (r : ℕ) : zero.S r = 0 := by rfl

/-- All entries of a row are nonnegative. -/
def Nonneg (R : LevelRow) : Prop := (∀ r, 0 ≤ R.C r) ∧ (∀ r, 0 ≤ R.Cp r) ∧ ∀ r, 0 ≤ R.S r

end LevelRow

namespace CascadeCoeffs

/-- The `k`-th row from the end of a list of rows, and the zero row past the start. -/
@[expose] def back (rows : List LevelRow) (k : ℕ) : LevelRow :=
  if k ≤ rows.length then rows.getD (rows.length - k) LevelRow.zero else LevelRow.zero

/-- The next row from the rows so far: `C' = c' (C_{n-1}(r + 1) + C_{n-2}(r + 2))`, the source row
`𝔰` from the previous two rows and the quadratic sums over pairs of earlier rows, and
`C = 4 D 𝔰`. -/
@[expose] def nextRow (K : CascadeCoeffs) (rows : List LevelRow) : LevelRow :=
  let n := rows.length
  let Cat : ℕ → ℕ → ℝ := fun i r ↦ (rows.getD i LevelRow.zero).C r
  let Cpat : ℕ → ℕ → ℝ := fun i r ↦ (rows.getD i LevelRow.zero).Cp r
  let Cp : ℕ → ℝ := fun r ↦ K.cprime r * ((back rows 1).C (r + 1) + (back rows 2).C (r + 2))
  let S : ℕ → ℝ := fun r ↦ K.csfrak r *
    ((back rows 1).C (r + 2) + (back rows 2).C (r + 3)
      + (∑ i ∈ Finset.range n, Cat i (r + 2) * (Cat (n - 1 - i) (r + 2) + Cpat (n - 1 - i) (r + 2)))
      + (∑ i ∈ Finset.range (n - 1),
          Cat i (r + 3) * (Cat (n - 2 - i) (r + 3) + Cpat (n - 2 - i) (r + 3))))
  ⟨fun r ↦ 4 * K.Dcoef r * S r, Cp, S⟩

/-- The first `n + 1` rows of the level recursion. -/
@[expose] def levelRows (K : CascadeCoeffs) : ℕ → List LevelRow
  | 0 => [⟨K.E0, fun _ ↦ 0, fun _ ↦ 0⟩]
  | n + 1 => levelRows K n ++ [K.nextRow (levelRows K n)]

/-- `levelRows n` has `n + 1` rows. -/
private theorem length_levelRows (K : CascadeCoeffs) (n : ℕ) : (K.levelRows n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [levelRows, ih]

/-- The `i`-th row does not change as the recursion goes on. -/
private theorem levelRows_getD_of_le (K : CascadeCoeffs) {i n : ℕ} (h : i ≤ n) :
    (K.levelRows n).getD i LevelRow.zero = (K.levelRows i).getD i LevelRow.zero := by
  induction n with
  | zero => simp only [nonpos_iff_eq_zero] at h; subst h; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 1) with hi | hi
    · rw [levelRows, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [length_levelRows]; exact hi),
        ← List.getD_eq_getElem?_getD]
      exact ih (Nat.lt_succ_iff.1 hi)
    · have : i = n + 1 := le_antisymm h hi
      subst this; rfl

/-- The `n`-th row of the level recursion. -/
@[expose] def row (K : CascadeCoeffs) (n : ℕ) : LevelRow := (K.levelRows n).getD n LevelRow.zero

/-- The level constant `C` of level `n` and order `r`. -/
@[expose] def Ccal (K : CascadeCoeffs) (n r : ℕ) : ℝ := (K.row n).C r

/-- The derivative constant `C'` of level `n` and order `r`. -/
@[expose] def Ccalp (K : CascadeCoeffs) (n r : ℕ) : ℝ := (K.row n).Cp r

/-- The source constant `𝔰` of level `n` and order `r`. -/
@[expose] def sfrak (K : CascadeCoeffs) (n r : ℕ) : ℝ := (K.row n).S r

/-- Row `n + 1` is the next row of the first `n + 1` rows. -/
private theorem row_succ (K : CascadeCoeffs) (n : ℕ) :
    K.row (n + 1) = K.nextRow (K.levelRows n) := by
  unfold row
  rw [levelRows, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_levelRows])]
  simp [length_levelRows]

/-- Entry `i` of `levelRows n` is row `i`. -/
private theorem getD_levelRows_eq_row (K : CascadeCoeffs) {i n : ℕ} (h : i ≤ n) :
    (K.levelRows n).getD i LevelRow.zero = K.row i := K.levelRows_getD_of_le h

/-- The last of the first `n + 1` rows is row `n`. -/
private theorem back_levelRows_one (K : CascadeCoeffs) (n : ℕ) :
    back (K.levelRows n) 1 = K.row n := by
  unfold back
  rw [length_levelRows]
  simp [row]

/-- Before level zero there is only the zero row. -/
private theorem back_levelRows_two_zero (K : CascadeCoeffs) :
    back (K.levelRows 0) 2 = LevelRow.zero := by
  rfl

/-- The second to last of the first `n + 2` rows is row `n`. -/
private theorem back_levelRows_two_succ (K : CascadeCoeffs) (n : ℕ) :
    back (K.levelRows (n + 1)) 2 = K.row n := by
  unfold back
  rw [length_levelRows]
  simp only [show 2 ≤ n + 1 + 1 by omega, ite_true, show n + 1 + 1 - 2 = n by omega]
  exact K.getD_levelRows_eq_row (Nat.le_succ n)

/-- `C_{n+1}(r) = 4 D(r) 𝔰_{n+1}(r)`. -/
theorem Ccal_succ (K : CascadeCoeffs) (n r : ℕ) :
    K.Ccal (n + 1) r = 4 * K.Dcoef r * K.sfrak (n + 1) r := by
  unfold Ccal sfrak
  rw [row_succ]
  rfl

/-- `C'_1(r) = c'(r) C_0(r + 1)`. -/
theorem Ccalp_one (K : CascadeCoeffs) (r : ℕ) : K.Ccalp 1 r = K.cprime r * K.Ccal 0 (r + 1) := by
  unfold Ccalp
  rw [row_succ]
  change K.cprime r * ((back (K.levelRows 0) 1).C (r + 1) + (back (K.levelRows 0) 2).C (r + 2)) = _
  rw [back_levelRows_one, back_levelRows_two_zero]
  simp [Ccal]

/-- `C'_{n+2}(r) = c'(r) (C_{n+1}(r + 1) + C_n(r + 2))`. -/
theorem Ccalp_succ_succ (K : CascadeCoeffs) (n r : ℕ) :
    K.Ccalp (n + 2) r = K.cprime r * (K.Ccal (n + 1) (r + 1) + K.Ccal n (r + 2)) := by
  unfold Ccalp
  rw [row_succ]
  change K.cprime r * ((back (K.levelRows (n + 1)) 1).C (r + 1)
    + (back (K.levelRows (n + 1)) 2).C (r + 2)) = _
  rw [back_levelRows_one, back_levelRows_two_succ]
  rfl

/-- The source constant of level `n + 1`: `c_𝔰(r)` times the previous two level constants at higher
order plus the quadratic sums `Σ C_i (C_{n-i} + C'_{n-i})` at orders `r + 2` and `r + 3`. -/
theorem sfrak_succ (K : CascadeCoeffs) (n r : ℕ) :
    K.sfrak (n + 1) r = K.csfrak r *
      ((K.Ccal n (r + 2) + (if n = 0 then 0 else K.Ccal (n - 1) (r + 3)))
        + (∑ i ∈ Finset.range (n + 1),
          K.Ccal i (r + 2) * (K.Ccal (n - i) (r + 2) + K.Ccalp (n - i) (r + 2)))
        + (∑ i ∈ Finset.range n, K.Ccal i (r + 3) *
          (K.Ccal (n - 1 - i) (r + 3) + K.Ccalp (n - 1 - i) (r + 3)))) := by
  unfold sfrak
  rw [row_succ]
  unfold nextRow
  simp only [length_levelRows]
  rw [back_levelRows_one]
  congr 1
  congr 1
  · congr 1
    · congr 1
      cases n with
      | zero => rw [back_levelRows_two_zero]; simp
      | succ m =>
        rw [back_levelRows_two_succ]
        simp [Ccal]
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hj : n - i ≤ n := Nat.sub_le n i
      rw [show n + 1 - 1 - i = n - i by omega, K.getD_levelRows_eq_row hi',
          K.getD_levelRows_eq_row hj]
      rfl
  · apply Finset.sum_congr (by rw [show n + 1 - 1 = n by omega])
    intro i hi
    have hi' : i ≤ n := le_of_lt (Finset.mem_range.1 hi)
    have hj : n - 1 - i ≤ n := by omega
    rw [show n + 1 - 2 - i = n - 1 - i by omega, K.getD_levelRows_eq_row hi',
        K.getD_levelRows_eq_row hj]
    rfl

/-- Every row of the level recursion is nonnegative. -/
private theorem row_nonneg (K : CascadeCoeffs) : ∀ n, (K.row n).Nonneg := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact ⟨K.E0_nonneg, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    | succ n =>
      have hget : ∀ i r, 0 ≤ ((K.levelRows n).getD i LevelRow.zero).C r ∧
          0 ≤ ((K.levelRows n).getD i LevelRow.zero).Cp r := by
        intro i r
        by_cases hi : i ≤ n
        · rw [K.getD_levelRows_eq_row hi]
          exact ⟨(ih i (Nat.lt_succ_of_le hi)).1 r, (ih i (Nat.lt_succ_of_le hi)).2.1 r⟩
        · rw [List.getD_eq_default _ _ (by rw [length_levelRows]; omega)]
          simp
      have hb1 : ∀ r, 0 ≤ (back (K.levelRows n) 1).C r := by
        intro r; rw [back_levelRows_one]; exact (ih n (Nat.lt_succ_self n)).1 r
      have hb2 : ∀ r, 0 ≤ (back (K.levelRows n) 2).C r := by
        intro r
        cases n with
        | zero => rw [back_levelRows_two_zero]; simp
        | succ m => rw [back_levelRows_two_succ]; exact (ih m (by omega)).1 r
      have hS : ∀ r, 0 ≤ (K.nextRow (K.levelRows n)).S r := by
        intro r
        change 0 ≤ K.csfrak r * _
        refine mul_nonneg (K.csfrak_nonneg r) ?_
        refine add_nonneg (add_nonneg (add_nonneg (hb1 _) (hb2 _)) ?_) ?_
        · exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hget _ _).1
            (add_nonneg (hget _ _).1 (hget _ _).2))
        · exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hget _ _).1
            (add_nonneg (hget _ _).1 (hget _ _).2))
      rw [row_succ]
      refine ⟨fun r ↦ ?_, fun r ↦ ?_, hS⟩
      · change 0 ≤ 4 * K.Dcoef r * (K.nextRow (K.levelRows n)).S r
        exact mul_nonneg (mul_nonneg (by norm_num) (K.Dcoef_nonneg r)) (hS r)
      · change 0 ≤ K.cprime r * _
        exact mul_nonneg (K.cprime_nonneg r) (add_nonneg (hb1 _) (hb2 _))

/-- `C ≥ 0`. -/
theorem Ccal_nonneg (K : CascadeCoeffs) (n r : ℕ) : 0 ≤ K.Ccal n r := (K.row_nonneg n).1 r
/-- `C' ≥ 0`. -/
theorem Ccalp_nonneg (K : CascadeCoeffs) (n r : ℕ) : 0 ≤ K.Ccalp n r := (K.row_nonneg n).2.1 r
/-- `𝔰 ≥ 0`. -/
theorem sfrak_nonneg (K : CascadeCoeffs) (n r : ℕ) : 0 ≤ K.sfrak n r := (K.row_nonneg n).2.2 r

/-- `Mcal k`: the maximum of `C + C' + 𝔰 + C(·, 0)` over the levels `n ≤ 4k + 20` and orders
`r ≤ k`. -/
@[expose] def Mcal (K : CascadeCoeffs) (k : ℕ) : ℝ :=
  (Finset.range (4 * k + 21)).sup' (by simp) fun n ↦
    (Finset.range (k + 1)).sup' (by simp) fun r ↦
      K.Ccal n r + K.Ccalp n r + K.sfrak n r + K.Ccal n 0

/-- Every level `n ≤ 4k + 20` and order `r ≤ k` is bounded by `Mcal k`. -/
theorem le_Mcal (K : CascadeCoeffs) {k n r : ℕ} (hn : n ≤ 4 * k + 20) (hr : r ≤ k) :
    K.Ccal n r + K.Ccalp n r + K.sfrak n r + K.Ccal n 0 ≤ K.Mcal k := by
  unfold Mcal
  have h1 : K.Ccal n r + K.Ccalp n r + K.sfrak n r + K.Ccal n 0
      ≤ (Finset.range (k + 1)).sup' (by simp) (fun r' ↦
        K.Ccal n r' + K.Ccalp n r' + K.sfrak n r' + K.Ccal n 0) :=
    Finset.le_sup' (fun r' ↦ K.Ccal n r' + K.Ccalp n r' + K.sfrak n r' + K.Ccal n 0) (b := r)
      (Finset.mem_range.2 (by omega))
  exact h1.trans (Finset.le_sup' (fun n' ↦ (Finset.range (k + 1)).sup' (by simp) fun r' ↦
    K.Ccal n' r' + K.Ccalp n' r' + K.sfrak n' r' + K.Ccal n' 0) (b :=
      n) (Finset.mem_range.2 (by omega)))

/-- `Mcal k ≥ 0`. -/
theorem Mcal_nonneg (K : CascadeCoeffs) (k : ℕ) : 0 ≤ K.Mcal k :=
  le_trans
    (by have := K.Ccal_nonneg 0 0; have := K.Ccalp_nonneg 0 0; have := K.sfrak_nonneg 0 0; linarith)
    (K.le_Mcal (k := k) (n := 0) (r := 0) (by omega) (by omega))

end CascadeCoeffs

end AffineCore.Framework.Cascade
