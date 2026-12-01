/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.EntryPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.QRowsError
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.WordRows
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows

/-!
# The entry rows of a compensation matrix at a node

## Motivation

The bounds (4.77), (4.79), (4.80), (4.83) and (4.84) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) are about the fields `Q ψ` on the ball. A certificate computes, at each radius of a
quadrature rule, the six entries of `Q` as trigonometric sums in the polar angle with integer
coefficients. How far are these sums from the entries of `Q`, for any table of coefficients and
any assignment of trigonometric families to the entries?

## The idea

At the radial argument `t` an entry is `∑ₙ (∑ₘ qₘₙ fₘ(t)) gₙ(θ)`, with radial functions `fₘ`
and angular functions `gₙ`. The program replaces `fₘ(t)` by a number on the grid `2⁻⁴⁸`, the
coefficient `qₘₙ` by a number on the grid `2⁻⁶⁴`, and the inner sum by a number on the grid
`2⁻⁵²`. Each of the three steps moves the value by half a grid unit at most, and the powers of
the rotation that give `fₘ(t)` add `2400` units of `2⁻⁷²`. Since `|fₘ| ≤ 1` and `|gₙ| ≤ 1`, the
errors add up to a bound that depends on the table only through the sum `B` of the absolute
values of its coefficients. The angular functions are sines or cosines of the frequencies
`2n + o`, so the `150` coefficients sit at the slots `300 ± (2n + o)` of a row of `601` slots,
and the row is symmetric for cosines and antisymmetric for sines.

Level 8 proves all this for its March table and its March families. The steps that do not
mention the table or the families are used here as they are. The others are stated again with
the table, the kind of the angular functions and the frequency offset as arguments, with level
8's proofs. The coefficient matrix is tied to the exact coefficient rows of a table of binary64
words by level 8's row test, after the rows are moved to slots that the test can read.

## Main results

All for every table of `300` by `150` numerators of absolute value at most `2 ^ 128`, every
radial family `cos((2m+1) t)` or `sin((2m+2) t)`, every angular family and every node `u / v`
with `0 < v` (scope: all), except where an example is named.

* `Forcing.matrixCoeff`, `Forcing.entryCoeff`, `Forcing.entryRow`, `Forcing.nodeEntryRow`: the
  coefficients of the matrix, of the angular modes and of the rows.
* `Forcing.MatrixChecked`, `Forcing.MatrixChecked.of_wideRows`, `Forcing.matrixLit_eq`: a
  literal that passes the test against a list of coefficient rows is the matrix of their
  rounded numerators.
* `Forcing.entryRows_get`: the six rows of the program are the rows `nodeEntryRow`.
* `Forcing.zFits_entryRow`, `Forcing.entryRow_eq_zero`, `Forcing.isTwoSided_entryRow`: the rows
  fit their slots, vanish past slot `600` and are two-sided of the kind of the entry.
* `Forcing.abs_entryCoeff_sub_le`, `Forcing.abs_trigSum_entryRow_sub_le`: the error of one
  coefficient and of the angular sum, `rowsError B` for a table of budget `B`.
* `Forcing.EntryRowsAt`, `Forcing.entryRowsAt_of_rows`, `Forcing.entryRowsAt_of_words`: the five
  facts for an expansion whose coefficients are the values of six tables of binary64 words.
* `Forcing.entryRowsAt_november` (one example, the November `Q`): the rows of `compensation`
  are within `qRowsError ≤ 8 · 10⁻¹⁴` of twice the entries, for matrix literals that pass the
  test.
* `Forcing.gramQRows_eq_entryRows`, `Forcing.qHat_eq_nodeEntryRow`,
  `Forcing.entryRowsAt_march` (one example, level 8's March `Q`): level 8's program, rows and
  statements are the case of the March families. An `example` with the type of level 8's
  `gramQRows_get` proves it from `entryRows_get`.

## Relations

Used as they are, from `NavierStokes/Nonuniqueness/Ball/QGram/`: `gFromMatrix_eq`,
`rhoPacked_signed`, `abs_rhoCos_trigPi_le`, `abs_rhoSin_trigPi_le`, `twoSidedRow` with
`zPack_shiftRow_evenRow`, `twoSidedRow_reflect`, `twoSidedRow_eq_zero`, `abs_twoSidedRow_le`,
`trigSum_twoSidedRow`, `abs_rhoVal_sub_le`, `rowCheck_spec`, `litRow_eq`,
`zShift_signed_of_row`, `slot_litRow_biasRow`. Stated again with arguments: level 8's
`zConv_qMatrixCoeff`, `gFromMatrix_qMatrix64`, `qTwoSidedZ_eq`, `gramQRows_eq`, `abs_gCoeff_le`,
`abs_gCoeff_sub_le`, `abs_trigSum_qHat_sub_le`, `qMatrixLit_eq`. The coefficient rows and their
budget are the ball lane's `RowsOf`, `numerator`, `sum_abs_numerator_le`, `rowsOf_of_checks`
(`Exact/Ball/Pairing/`), and for November `rowsOf_compensation`, `coefficientRows_total`
(`ExactCert/Ball/Rows.lean`). The generated modules `ExactCert/Forcing/EntryMatrices/` have the
literals and their tests, and `ExactCert/Forcing/EntryRows.lean` closes `entryRowsAt_november`.
The node certificates of the forcing rows use `EntryRowsAt`.

## What stays open

The radial families `cos(2m t)` and `sin((2m+1) t)` are not covered. The bound `rowsError B` is
uniform in the angle and in the node; it does not use the decay of the coefficients. The size
of the rows (the guard of `56` bits and the cap on the sum of their absolute values) is a test
of the node certificate and is not proved here. Level 8's `abs_gCoeff_sub_le`,
`abs_trigSum_qHat_sub_le`, `qTwoSidedZ_eq` and `qMatrixLit_eq` are not derived from the
statements here; `entryRowsAt_march` uses level 8's theorems.
-/

@[expose] public noncomputable section

open CAS.Numerics NavierStokes.SpectralProfile Finset
open NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Pairing

namespace NavierStokes.Nonuniqueness.Exact

namespace TrigFamily

/-- The frequency offset of every family is `0`, `1` or `2`. -/
theorem offset_toNat_le (f : TrigFamily) : f.offset.toNat ≤ 2 := by
  cases f <;> decide

/-- The `n`-th function of a family is the sine or the cosine, by `isSin`, of the frequency
`2n + offset`. -/
theorem trigFun_isSin_offset (f : TrigFamily) (n : ℕ) (θ : ℝ) :
    trigFun f.isSin ((2 * n + f.offset.toNat : ℝ) * θ) = f.mode n θ := by
  cases f <;> simp [trigFun, isSin, offset, mode]

end TrigFamily

namespace Forcing

/-! ### The coefficients of the matrix and of the rows -/

/-- The coefficients of the matrix of a table of numerators `num` on the grid `2 ^ (-128)`:
slot `302 y + 300 - m` holds the numerator `(m, n)` rounded to the grid `2 ^ (-64)`, with
`n = y`, or `n = 149 - y` when `rev`; the slots `302 y` and `302 y + 301` are empty. This is
level 8's `qMatrixCoeff` with the table as an argument. -/
def matrixCoeff (num : ℕ → ℕ → ℤ) (rev : Bool) (x : ℕ) : ℤ :=
  if x % 302 ≠ 0 ∧ x % 302 ≤ 300 ∧ x / 302 < 150 then
    zShift 64 (num (300 - x % 302) (qCol rev (x / 302))) else 0

/-- Coefficient `n` of the angular modes of an entry: the radial values `r` (grid `2 ^ (-48)`)
against the rounded numerators (grid `2 ^ (-64)`), rounded to the grid `2 ^ (-52)`. This is
level 8's `gCoeff` with the radial values and the table as arguments. -/
def entryCoeff (r : ℕ → ℤ) (num : ℕ → ℕ → ℤ) (n : ℕ) : ℤ :=
  zShift 60 (∑ m ∈ range 300, r m * zShift 64 (num m n))

/-- The doubled two-sided row of an entry, `601` slots on the grid `2 ^ (-52)`: the coefficients
`entryCoeff r num` of angular functions of the kind `isSin` and the frequencies `2n + f0`. -/
def entryRow (isSin : Bool) (f0 : ℕ) (r : ℕ → ℤ) (num : ℕ → ℕ → ℤ) : ℕ → ℤ :=
  twoSidedRow isSin f0 (entryCoeff r num)

/-- The rounded radial values at the rotation `w`, on the grid `2 ^ (-48)`: those of
`sin((2m+2) t)` when `isSin`, those of `cos((2m+1) t)` otherwise. -/
def rhoOf (isSin : Bool) (w : ℤ × ℤ) : ℕ → ℤ := bif isSin then rhoSin w else rhoCos w

/-- The coefficients of row `s` of `entryRows` at `t = u π / (2 v)` for the families `rad`, `ang`
and the tables of numerators `num`. -/
def nodeEntryRow (rad ang : Fin 6 → TrigFamily) (num : Fin 6 → ℕ → ℕ → ℤ) (u v : ℕ)
    (s : Fin 6) : ℕ → ℤ :=
  entryRow (ang s).isSin (ang s).offset.toNat (rhoOf (rad s).isSin (trigPi v 72 u)) (num s)

/-! ### Rounding a numerator -/

/-- A numerator of absolute value at most `2 ^ 128` rounds to at most `2 ^ 64 + 1`. -/
theorem abs_zShift_numerator_le {c : ℤ} (h : |c| ≤ 2 ^ 128) : |zShift 64 c| ≤ 2 ^ 64 + 1 :=
  abs_zShift_le (by norm_num) (h.trans (by norm_num))

/-- Rounding a numerator from the grid `2 ^ (-128)` to `2 ^ (-64)` moves its value by at most
`2 ^ (-65)`. -/
theorem abs_zShift_numerator_sub_le (c : ℤ) :
    |(zShift 64 c : ℝ) / 2 ^ 64 - (c : ℝ) / 2 ^ 128| ≤ 1 / 2 ^ 65 := by
  have h := abs_zShift_sub_le 64 (by norm_num) c
  have e : (zShift 64 c : ℝ) / 2 ^ 64 - (c : ℝ) / 2 ^ 128 =
      ((zShift 64 c : ℝ) - (c : ℝ) / 2 ^ 64) / 2 ^ 64 := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), div_le_iff₀ (by positivity)]
  calc _ ≤ 1 / 2 := h
    _ = 1 / 2 ^ 65 * 2 ^ 64 := by norm_num

/-- A column index of the matrix stays below `150` in both orders. -/
theorem qCol_lt (rev : Bool) {y : ℕ} (hy : y < 150) : qCol rev y < 150 := by
  cases rev
  · exact hy
  · rw [qCol_true]
    omega

/-- Every coefficient of the matrix is at most `2 ^ 65` in absolute value. -/
theorem abs_matrixCoeff_le {num : ℕ → ℕ → ℤ}
    (hnum : ∀ m < 300, ∀ n < 150, |num m n| ≤ 2 ^ 128) (rev : Bool) (x : ℕ) :
    |matrixCoeff num rev x| ≤ 2 ^ 65 := by
  unfold matrixCoeff
  split_ifs with h
  · exact (abs_zShift_numerator_le (hnum _ (by omega) _ (qCol_lt rev h.2.2))).trans
      (by norm_num)
  · simp

/-! ### One product with the matrix -/

/-- Slot `302 n + 300` of the product of a radial row with the matrix. -/
theorem zConv_matrixCoeff (num : ℕ → ℕ → ℤ) (rev : Bool) (r : ℕ → ℤ) {n : ℕ} (hn : n < 150) :
    zConv 300 45300 r (matrixCoeff num rev) (302 * n + 300) =
      ∑ m ∈ range 300, r m * zShift 64 (num m (qCol rev n)) := by
  unfold zConv
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  have hcond : ∀ j, (i + j = 302 * n + 300) ↔ (302 * n + 300 - i = j) := fun j ↦ by omega
  simp_rw [hcond]
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]
  unfold matrixCoeff
  rw [ite_eq_left (by omega), show 300 - (302 * n + 300 - i) % 302 = i by omega,
    show (302 * n + 300 - i) / 302 = n by omega]

/-- **The coefficients of an entry from one product.** For radial values of absolute value at
most `2 ^ 49` and a table of numerators of absolute value at most `2 ^ 128`, `gFromMatrix` gives
the `150` coefficients `∑ₘ rₘ q̂ₘₙ`, rounded to the grid `2 ^ (-52)`, at the even slots. -/
theorem gFromMatrix_matrixCoeff {num : ℕ → ℕ → ℤ}
    (hnum : ∀ m < 300, ∀ n < 150, |num m n| ≤ 2 ^ 128) (rev : Bool) {r : ℕ → ℤ}
    (hr : ∀ m < 300, |r m| ≤ 2 ^ 49) :
    gFromMatrix (zPack 128 300 r) (zPack 128 45300 (matrixCoeff num rev)) = zPack 128 300
      (evenRow fun n ↦ zShift 60 (∑ m ∈ range 300, r m * zShift 64 (num m (qCol rev n)))) := by
  rw [gFromMatrix_eq hr fun j _ ↦ abs_matrixCoeff_le hnum rev j]
  refine zPack_congr fun x hx ↦ ?_
  unfold evenRow
  by_cases h : x % 2 = 0
  · rw [ite_eq_left h, ite_eq_left ⟨h, by omega⟩, zConv_matrixCoeff num rev r (by omega)]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.1)]

/-! ### The doubled two-sided rows -/

/-- **The doubled two-sided row of an entry**, for any kind and any frequency offset up to `2`.
This is level 8's `qTwoSidedZ_eq` with the kind and the offset as arguments. -/
theorem twoSidedZ_eq (isSin : Bool) {f0 : ℕ} (hf : f0 ≤ 2) (g : ℕ → ℤ) :
    twoSidedZ isSin f0 (zPack 128 300 (evenRow g))
        (zPack 128 300 (evenRow fun n ↦ g (149 - n))) =
      zPack 128 601 (twoSidedRow isSin f0 g) := by
  have hG := zPack_shiftRow_evenRow g (k := 300 + f0) (by omega)
  have hR := zPack_shiftRow_evenRow (fun n ↦ g (149 - n)) (k := 2 - f0) (by omega)
  unfold twoSidedZ twoSidedRow
  rw [zUp_zPack, zUp_zPack, hG, hR]
  cases isSin
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_def]
    rw [zPack_add]
    exact zPack_congr fun x _ ↦ by ring
  · simp only [↓reduceIte, Int.Internal.Linear.sub_fold]
    rw [zPack_sub]
    exact zPack_congr fun x _ ↦ by ring

/-- The two products of a radial row with the matrix in both column orders, combined, are the
packed row `entryRow`. -/
theorem twoSidedZ_gFromMatrix {num : ℕ → ℕ → ℤ}
    (hnum : ∀ m < 300, ∀ n < 150, |num m n| ≤ 2 ^ 128) {r : ℕ → ℤ}
    (hr : ∀ m < 300, |r m| ≤ 2 ^ 49) (isSin : Bool) {f0 : ℕ} (hf : f0 ≤ 2) :
    twoSidedZ isSin f0
        (gFromMatrix (zPack 128 300 r) (zPack 128 45300 (matrixCoeff num false)))
        (gFromMatrix (zPack 128 300 r) (zPack 128 45300 (matrixCoeff num true))) =
      zPack 128 601 (entryRow isSin f0 r num) := by
  rw [gFromMatrix_matrixCoeff hnum false hr, gFromMatrix_matrixCoeff hnum true hr]
  exact twoSidedZ_eq isSin hf (entryCoeff r num)

/-! ### The radial rows -/

/-- The rounded radial values of both families are at most `2 ^ 49` in absolute value. -/
theorem abs_rhoOf_le {u v : ℕ} (hv : 0 < v) (isSin : Bool) {m : ℕ} (hm : m < 300) :
    |rhoOf isSin (trigPi v 72 u) m| ≤ 2 ^ 49 := by
  cases isSin
  · simpa only [rhoOf, Bool.cond_false] using abs_rhoCos_trigPi_le (u := u) hv hm
  · simpa only [rhoOf, Bool.cond_true] using abs_rhoSin_trigPi_le (u := u) hv hm

/-- The radial row that `entryRows` selects for a family is the packed row of `rhoOf`. -/
theorem radialRow_eq {u v : ℕ} (hv : 0 < v) (isSin : Bool) :
    (bif isSin then Int.sub (Int.ofNat (rhoPacked (trigPi v 72 u)).2) (zBias 128 300)
      else Int.sub (Int.ofNat (rhoPacked (trigPi v 72 u)).1) (zBias 128 300)) =
      zPack 128 300 (rhoOf isSin (trigPi v 72 u)) := by
  obtain ⟨hc, hs⟩ := rhoPacked_signed (w := trigPi v 72 u)
    (fun m hm ↦ (abs_rhoCos_trigPi_le hv hm).trans (by norm_num))
    (fun m hm ↦ (abs_rhoSin_trigPi_le hv hm).trans (by norm_num))
  -- rewrite before comparing: a comparison of the two sides as they stand unfolds the programs
  cases isSin
  · rw [Bool.cond_false, hc]
    rfl
  · rw [Bool.cond_true, hs]
    rfl

/-- For the two families that level 8 serves, the radial values are level 8's `rhoVal` of its
entry with that family. -/
theorem rhoOf_eq_rhoVal (u v : ℕ) {f : TrigFamily} (hf : f = .cosOdd ∨ f = .sinEven) (m : ℕ) :
    rhoOf f.isSin (trigPi v 72 u) m = rhoVal u v (rhoSlot f) m := by
  rcases hf with rfl | rfl
  · exact rhoCos_eq_rhoVal u v (s := 0) (Or.inl rfl) m
  · exact rhoSin_eq_rhoVal u v (s := 2) (by decide) m

/-- **The error of a radial value.** For `cos((2m+1) t)` and `sin((2m+2) t)` at
`t = u π / (2 v)`, the rounded value is within `rhoError` of the function. -/
theorem abs_rhoOf_sub_le {u v : ℕ} (hv : 0 < v) {f : TrigFamily}
    (hf : f = .cosOdd ∨ f = .sinEven) {m : ℕ} (hm : m < 300) :
    |(rhoOf f.isSin (trigPi v 72 u) m : ℝ) / 2 ^ 48 - f.mode m (u * Real.pi / (2 * v))| ≤
      rhoError := by
  rw [rhoOf_eq_rhoVal u v hf, ← compensationRadialMode_rhoSlot hf]
  exact abs_rhoVal_sub_le hv _ hm

/-! ### The rows of the program -/

/-- **The entry rows of the program.** At `t = u π / (2 v)`, `v > 0`, for matrices `Q s rev`
that are the packed coefficients `matrixCoeff (num s) rev`, the six rows of `entryRows` are the
packed rows `nodeEntryRow`. This is level 8's `gramQRows_eq` with the families and the tables as
arguments. -/
theorem entryRows_eq {rad ang : Fin 6 → TrigFamily} {num : Fin 6 → ℕ → ℕ → ℤ}
    (hnum : ∀ s, ∀ m < 300, ∀ n < 150, |num s m n| ≤ 2 ^ 128) {Q : Fin 6 → Bool → ℤ}
    (hQ : ∀ s rev, Q s rev = zPack 128 45300 (matrixCoeff (num s) rev)) {u v : ℕ}
    (hv : 0 < v) :
    entryRows rad ang Q u v =
      ⟨zPack 128 601 (nodeEntryRow rad ang num u v 0),
        zPack 128 601 (nodeEntryRow rad ang num u v 1),
        zPack 128 601 (nodeEntryRow rad ang num u v 2),
        zPack 128 601 (nodeEntryRow rad ang num u v 3),
        zPack 128 601 (nodeEntryRow rad ang num u v 4),
        zPack 128 601 (nodeEntryRow rad ang num u v 5)⟩ := by
  have key : ∀ t : Fin 6, twoSidedZ (ang t).isSin (ang t).offset.toNat
      (gFromMatrix (zPack 128 300 (rhoOf (rad t).isSin (trigPi v 72 u)))
        (zPack 128 45300 (matrixCoeff (num t) false)))
      (gFromMatrix (zPack 128 300 (rhoOf (rad t).isSin (trigPi v 72 u)))
        (zPack 128 45300 (matrixCoeff (num t) true))) =
      zPack 128 601 (nodeEntryRow rad ang num u v t) := fun t ↦
    twoSidedZ_gFromMatrix (r := rhoOf (rad t).isSin (trigPi v 72 u)) (hnum t)
      (fun m hm ↦ abs_rhoOf_le hv _ hm) (ang t).isSin (TrigFamily.offset_toNat_le (ang t))
  unfold entryRows
  dsimp only
  rw [radialRow_eq hv (rad 0).isSin, radialRow_eq hv (rad 1).isSin,
    radialRow_eq hv (rad 2).isSin, radialRow_eq hv (rad 3).isSin,
    radialRow_eq hv (rad 4).isSin, radialRow_eq hv (rad 5).isSin,
    hQ 0 false, hQ 0 true, hQ 1 false, hQ 1 true, hQ 2 false, hQ 2 true,
    hQ 3 false, hQ 3 true, hQ 4 false, hQ 4 true, hQ 5 false, hQ 5 true,
    key 0, key 1, key 2, key 3, key 4, key 5]

/-- Row `s` of `entryRows` is the packed row `nodeEntryRow … s`. -/
theorem entryRows_get {rad ang : Fin 6 → TrigFamily} {num : Fin 6 → ℕ → ℕ → ℤ}
    (hnum : ∀ s, ∀ m < 300, ∀ n < 150, |num s m n| ≤ 2 ^ 128) {Q : Fin 6 → Bool → ℤ}
    (hQ : ∀ s rev, Q s rev = zPack 128 45300 (matrixCoeff (num s) rev)) {u v : ℕ}
    (hv : 0 < v) (s : Fin 6) :
    (entryRows rad ang Q u v).get s = zPack 128 601 (nodeEntryRow rad ang num u v s) := by
  rw [entryRows_eq hnum hQ hv]
  fin_cases s <;> simp [Six.get]

/-! ### Symmetry, support and size of the rows -/

/-- The rows vanish past slot `600`. -/
theorem entryRow_eq_zero (isSin : Bool) {f0 : ℕ} (hf : f0 ≤ 2) (r : ℕ → ℤ)
    (num : ℕ → ℕ → ℤ) {x : ℕ} (hx : 601 ≤ x) : entryRow isSin f0 r num x = 0 :=
  twoSidedRow_eq_zero _ hf _ hx

/-- **Symmetry of the rows.** `entryRow … (600 - q) = ± entryRow … q`, with `-` for sines. -/
theorem entryRow_reflect (isSin : Bool) {f0 : ℕ} (hf : f0 ≤ 2) (r : ℕ → ℤ)
    (num : ℕ → ℕ → ℤ) {q : ℕ} (hq : q ≤ 600) :
    entryRow isSin f0 r num (600 - q) = (if isSin then -1 else 1) * entryRow isSin f0 r num q :=
  twoSidedRow_reflect _ hf _ hq

/-- **The rows are two-sided:** symmetric for cosines, antisymmetric for sines. -/
theorem isTwoSided_entryRow (isSin : Bool) {f0 : ℕ} (hf : f0 ≤ 2) (r : ℕ → ℤ)
    (num : ℕ → ℕ → ℤ) : IsTwoSided 300 isSin fun x ↦ (entryRow isSin f0 r num x : ℝ) := by
  intro q hq
  change (entryRow isSin f0 r num (600 - q) : ℝ) =
    if isSin then -(entryRow isSin f0 r num q : ℝ) else (entryRow isSin f0 r num q : ℝ)
  rw [entryRow_reflect isSin hf r num (by omega)]
  cases isSin <;> simp

/-- A doubled two-sided row reads only the coefficients `g n` with `n < 150`. -/
theorem twoSidedRow_congr (isSin : Bool) (f0 : ℕ) {g g' : ℕ → ℤ} (h : ∀ n < 150, g n = g' n) :
    twoSidedRow isSin f0 g = twoSidedRow isSin f0 g' := by
  have h1 : evenRow g = evenRow g' := by
    funext x
    unfold evenRow
    split_ifs with hx
    · exact h _ hx.2
    · rfl
  have h2 : (evenRow fun n ↦ g (149 - n)) = evenRow fun n ↦ g' (149 - n) := by
    funext x
    unfold evenRow
    split_ifs with hx
    · exact h _ (by omega)
    · rfl
  funext x
  unfold twoSidedRow
  rw [h1, h2]

/-- A doubled two-sided row is at most twice the bound of its first `150` coefficients. This is
level 8's `abs_twoSidedRow_le` with the bound asked only where the row reads. -/
theorem abs_twoSidedRow_le_of_lt (isSin : Bool) (f0 : ℕ) {g : ℕ → ℤ} {G : ℤ} (hG : 0 ≤ G)
    (hg : ∀ n < 150, |g n| ≤ G) (x : ℕ) : |twoSidedRow isSin f0 g x| ≤ 2 * G := by
  rw [twoSidedRow_congr isSin f0 (g' := fun n ↦ if n < 150 then g n else 0)
    fun n hn ↦ (ite_eq_left hn).symm]
  refine abs_twoSidedRow_le isSin f0 hG (fun n ↦ ?_) x
  split_ifs with hn
  · exact hg n hn
  · simpa using hG

/-- Every coefficient of the angular modes is at most `2 ^ 64` in absolute value, without any
guard. -/
theorem abs_entryCoeff_le {r : ℕ → ℤ} (hr : ∀ m < 300, |r m| ≤ 2 ^ 49) {num : ℕ → ℕ → ℤ}
    (hnum : ∀ m < 300, ∀ n < 150, |num m n| ≤ 2 ^ 128) {n : ℕ} (hn : n < 150) :
    |entryCoeff r num n| ≤ 2 ^ 64 := by
  have hS : |∑ m ∈ range 300, r m * zShift 64 (num m n)| ≤ 2 ^ 63 * 2 ^ 60 := by
    calc _ ≤ ∑ m ∈ range 300, |r m * zShift 64 (num m n)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ range 300, (2 ^ 49 * 2 ^ 65 : ℤ) := sum_le_sum fun m hm ↦ by
          rw [abs_mul]
          exact mul_le_mul (hr m (mem_range.mp hm))
            ((abs_zShift_numerator_le (hnum m (mem_range.mp hm) n hn)).trans (by norm_num))
            (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ 63 * 2 ^ 60 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          norm_num
  unfold entryCoeff
  exact (abs_zShift_le (by norm_num) hS).trans (by norm_num)

/-- **The rows fit their slots**: every coefficient is at most `2 ^ 65` in absolute value. -/
theorem zFits_entryRow {r : ℕ → ℤ} (hr : ∀ m < 300, |r m| ≤ 2 ^ 49) {num : ℕ → ℕ → ℤ}
    (hnum : ∀ m < 300, ∀ n < 150, |num m n| ≤ 2 ^ 128) (isSin : Bool) (f0 : ℕ) :
    ZFits 128 601 (entryRow isSin f0 r num) :=
  zFits_of_abs_le (g := 65) (by norm_num) fun x _ ↦
    (abs_twoSidedRow_le_of_lt isSin f0 (by norm_num)
      (fun n hn ↦ abs_entryCoeff_le hr hnum hn) x).trans (by norm_num)

/-- **The size of an angular sum.** For any row `c` of `601` slots on the grid `2 ^ (-52)` and
any kind, `|P(θ)| ≤ ∑ₓ |c x| / 2 ^ 52`. Level 8's `abs_trigSum_qHat_le` is the case of its
rows. -/
theorem abs_trigSum_div_le (c : ℕ → ℤ) (isSin : Bool) (θ : ℝ) :
    |trigSum 300 (fun x ↦ (c x : ℝ) / 2 ^ 52) isSin θ| ≤
      (∑ x ∈ range 601, |(c x : ℝ)|) / 2 ^ 52 := by
  refine (abs_trigSum_le_sum_abs _ _ _ _).trans (le_of_eq ?_)
  rw [sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52)]

/-! ### The error -/

/-- The bound on `|P_s(θ) - 2 Q_s(t, θ)|` for a table whose absolute coefficients add up to at
most `B`: twice the sum of `150` final roundings `2 ^ (-53)`, the radial errors `rhoError`
against the budget, and `45000` coefficient roundings `2 ^ (-65)`. -/
def rowsError (B : ℕ) : ℝ :=
  2 * (150 / 2 ^ 53 + B * rhoError + 45000 * (rhoError + 1) / 2 ^ 65)

/-- For the budget `12` the bound is level 8's `qRowsError`, at most `8 · 10⁻¹⁴`. -/
theorem rowsError_twelve : rowsError 12 = qRowsError := by
  rw [rowsError, qRowsError, Nat.cast_ofNat]

/-- **The error of one coefficient.** For radial values within `rhoError` of numbers `ρ m` of
absolute value at most `1`, coefficient `n` is within the stated bound of `∑ₘ qₘₙ ρₘ`, with
`qₘₙ = num m n / 2 ^ 128`. This is level 8's `abs_gCoeff_sub_le` with the radial values and the
table as arguments. -/
theorem abs_entryCoeff_sub_le {r : ℕ → ℤ} {ρ : ℕ → ℝ}
    (hr : ∀ m < 300, |(r m : ℝ) / 2 ^ 48 - ρ m| ≤ rhoError) (hρ : ∀ m < 300, |ρ m| ≤ 1)
    (num : ℕ → ℕ → ℤ) (n : ℕ) :
    |(entryCoeff r num n : ℝ) / 2 ^ 52 - ∑ m ∈ range 300, (num m n : ℝ) / 2 ^ 128 * ρ m| ≤
      1 / 2 ^ 53 + ∑ m ∈ range 300,
        (rhoError * (|(num m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 / 2 ^ 65) := by
  obtain ⟨S, hS⟩ : ∃ S, ∑ m ∈ range 300, r m * zShift 64 (num m n) = S := ⟨_, rfl⟩
  have h1 : |(entryCoeff r num n : ℝ) / 2 ^ 52 - (S : ℝ) / 2 ^ 112| ≤ 1 / 2 ^ 53 := by
    have h := abs_zShift_sub_le 60 (by norm_num) S
    have e : (entryCoeff r num n : ℝ) / 2 ^ 52 - (S : ℝ) / 2 ^ 112 =
        ((zShift 60 S : ℝ) - (S : ℝ) / 2 ^ 60) / 2 ^ 52 := by
      unfold entryCoeff
      rw [hS]
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52), div_le_iff₀ (by positivity)]
    calc _ ≤ 1 / 2 := h
      _ = 1 / 2 ^ 53 * 2 ^ 52 := by norm_num
  have h2 : (S : ℝ) / 2 ^ 112 = ∑ m ∈ range 300,
      (r m : ℝ) / 2 ^ 48 * ((zShift 64 (num m n) : ℝ) / 2 ^ 64) := by
    rw [← hS]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun m _ ↦ ?_
    field_simp
  have h3 : |∑ m ∈ range 300, (r m : ℝ) / 2 ^ 48 * ((zShift 64 (num m n) : ℝ) / 2 ^ 64) -
      ∑ m ∈ range 300, (num m n : ℝ) / 2 ^ 128 * ρ m| ≤
      ∑ m ∈ range 300, (rhoError * (|(num m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 / 2 ^ 65) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
    have ha := hr m (mem_range.mp hm)
    have hb := abs_zShift_numerator_sub_le (num m n)
    have hρ' := hρ m (mem_range.mp hm)
    have hb' : |(zShift 64 (num m n) : ℝ) / 2 ^ 64| ≤ |(num m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65 := by
      have hc : |(num m n : ℝ) / 2 ^ 128| = |(num m n : ℝ)| / 2 ^ 128 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
      have := abs_sub_abs_le_abs_sub ((zShift 64 (num m n) : ℝ) / 2 ^ 64)
        ((num m n : ℝ) / 2 ^ 128)
      linarith
    calc |(r m : ℝ) / 2 ^ 48 * ((zShift 64 (num m n) : ℝ) / 2 ^ 64) -
          (num m n : ℝ) / 2 ^ 128 * ρ m|
        = |((r m : ℝ) / 2 ^ 48 - ρ m) * ((zShift 64 (num m n) : ℝ) / 2 ^ 64) +
            ρ m * ((zShift 64 (num m n) : ℝ) / 2 ^ 64 - (num m n : ℝ) / 2 ^ 128)| := by
          congr 1
          ring
      _ ≤ |(r m : ℝ) / 2 ^ 48 - ρ m| * |(zShift 64 (num m n) : ℝ) / 2 ^ 64| +
          |ρ m| * |(zShift 64 (num m n) : ℝ) / 2 ^ 64 - (num m n : ℝ) / 2 ^ 128| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ rhoError * (|(num m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 * (1 / 2 ^ 65) :=
          add_le_add (mul_le_mul ha hb' (abs_nonneg _) rhoError_nonneg)
            (mul_le_mul hρ' hb (abs_nonneg _) zero_le_one)
      _ = rhoError * (|(num m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 / 2 ^ 65 := by ring
  rw [h2] at h1
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h3)

/-- **The error of the angular sum of a row.** For radial values within `rhoError` of numbers
`ρ m` of absolute value at most `1` and a table whose absolute numerators add up to at most
`B · 2 ^ 128`, the angular sum of the row is within `rowsError B` of twice
`∑ₘ ∑ₙ qₘₙ ρₘ gₙ(θ)` at every `θ`, where `gₙ` is the sine or the cosine of the frequency
`2n + f0`. This is level 8's `abs_trigSum_qHat_sub_le` with the radial values, the table, the
kind and the offset as arguments. -/
theorem abs_trigSum_entryRow_sub_le {r : ℕ → ℤ} {ρ : ℕ → ℝ}
    (hr : ∀ m < 300, |(r m : ℝ) / 2 ^ 48 - ρ m| ≤ rhoError) (hρ : ∀ m < 300, |ρ m| ≤ 1)
    {num : ℕ → ℕ → ℤ} {B : ℕ}
    (hB : ∑ m ∈ range 300, ∑ n ∈ range 150, |(num m n : ℝ)| ≤ (B : ℝ) * 2 ^ 128)
    (isSin : Bool) {f0 : ℕ} (hf : f0 ≤ 2) (θ : ℝ) :
    |trigSum 300 (fun x ↦ (entryRow isSin f0 r num x : ℝ) / 2 ^ 52) isSin θ -
        2 * ∑ m ∈ range 300, ∑ n ∈ range 150, (num m n : ℝ) / 2 ^ 128 * ρ m *
          trigFun isSin ((2 * n + f0 : ℝ) * θ)| ≤ rowsError B := by
  unfold entryRow
  rw [trigSum_twoSidedRow isSin hf]
  have hT : ∀ n : ℕ, |trigFun isSin ((2 * n + f0 : ℝ) * θ)| ≤ 1 := fun n ↦ by
    cases isSin
    · exact Real.abs_cos_le_one _
    · exact Real.abs_sin_le_one _
  have hswap : ∑ m ∈ range 300, ∑ n ∈ range 150, (num m n : ℝ) / 2 ^ 128 * ρ m *
      trigFun isSin ((2 * n + f0 : ℝ) * θ) =
      ∑ n ∈ range 150, (∑ m ∈ range 300, (num m n : ℝ) / 2 ^ 128 * ρ m) *
        trigFun isSin ((2 * n + f0 : ℝ) * θ) := by
    rw [sum_comm]
    exact sum_congr rfl fun n _ ↦ (sum_mul _ _ _).symm
  rw [hswap, ← mul_sub, ← sum_sub_distrib]
  have hterm : ∀ n ∈ range 150,
      |(entryCoeff r num n : ℝ) / 2 ^ 52 * trigFun isSin ((2 * n + f0 : ℝ) * θ) -
        (∑ m ∈ range 300, (num m n : ℝ) / 2 ^ 128 * ρ m) *
          trigFun isSin ((2 * n + f0 : ℝ) * θ)| ≤
      1 / 2 ^ 53 + ∑ m ∈ range 300,
        (rhoError * (|(num m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 / 2 ^ 65) := by
    intro n _
    rw [← sub_mul, abs_mul]
    calc _ ≤ |(entryCoeff r num n : ℝ) / 2 ^ 52 -
            ∑ m ∈ range 300, (num m n : ℝ) / 2 ^ 128 * ρ m| * 1 :=
          mul_le_mul_of_nonneg_left (hT n) (abs_nonneg _)
      _ ≤ _ := by
          rw [mul_one]
          exact abs_entryCoeff_sub_le hr hρ num n
  have hK : ∑ n ∈ range 150, ∑ m ∈ range 300, |(num m n : ℝ)| ≤ (B : ℝ) * 2 ^ 128 := by
    rw [sum_comm]
    exact hB
  have e : ∀ n, ∑ m ∈ range 300,
      (rhoError * (|(num m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 / 2 ^ 65) =
      rhoError / 2 ^ 128 * ∑ m ∈ range 300, |(num m n : ℝ)| +
        ∑ _m ∈ range 300, (rhoError + 1) / 2 ^ 65 := by
    intro n
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ ↦ by ring
  have hX : rhoError / 2 ^ 128 * ∑ n ∈ range 150, ∑ m ∈ range 300, |(num m n : ℝ)| ≤
      B * rhoError := by
    calc _ ≤ rhoError / 2 ^ 128 * ((B : ℝ) * 2 ^ 128) :=
          mul_le_mul_of_nonneg_left hK (div_nonneg rhoError_nonneg (by positivity))
      _ = B * rhoError := by field_simp
  calc |2 * ∑ n ∈ range 150,
        ((entryCoeff r num n : ℝ) / 2 ^ 52 * trigFun isSin ((2 * n + f0 : ℝ) * θ) -
          (∑ m ∈ range 300, (num m n : ℝ) / 2 ^ 128 * ρ m) *
            trigFun isSin ((2 * n + f0 : ℝ) * θ))|
      = 2 * |∑ n ∈ range 150,
        ((entryCoeff r num n : ℝ) / 2 ^ 52 * trigFun isSin ((2 * n + f0 : ℝ) * θ) -
          (∑ m ∈ range 300, (num m n : ℝ) / 2 ^ 128 * ρ m) *
            trigFun isSin ((2 * n + f0 : ℝ) * θ))| := by
        rw [abs_mul, abs_two]
    _ ≤ 2 * ∑ n ∈ range 150, (1 / 2 ^ 53 + ∑ m ∈ range 300,
          (rhoError * (|(num m n : ℝ)| / 2 ^ 128 + 1 / 2 ^ 65) + 1 / 2 ^ 65)) := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    _ = 2 * (150 / 2 ^ 53 + rhoError / 2 ^ 128 *
          ∑ n ∈ range 150, ∑ m ∈ range 300, |(num m n : ℝ)| +
            45000 * (rhoError + 1) / 2 ^ 65) := by
        rw [sum_add_distrib, sum_congr rfl fun n _ ↦ e n, sum_add_distrib, ← mul_sum]
        simp only [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ rowsError B := by
        unfold rowsError
        linarith

/-! ### The test of a matrix literal -/

/-- **Narrowing a coefficient row.** For a row whose `150` signed slots of `222` bits are at
most `2 ^ 128` in absolute value, `narrowRow` holds the same entries in signed slots of `192`
bits. -/
theorem signedSlot_narrowRow {x : ℕ} (hx : ∀ k < 150, |signedSlot 222 k x| ≤ 2 ^ 128) {k : ℕ}
    (hk : k < 150) : signedSlot 192 k (narrowRow x) = signedSlot 222 k x := by
  have h222 : slotBias 222 = 2 ^ 221 := slotBias_succ 221
  have h192 : slotBias 192 = 2 ^ 191 := slotBias_succ 191
  have hb : ∀ j < 150, 2 ^ 221 ≤ slot 222 j x + 2 ^ 128 ∧ slot 222 j x ≤ 2 ^ 221 + 2 ^ 128 := by
    intro j hj
    have h := abs_le.mp (hx j hj)
    unfold signedSlot at h
    rw [h222] at h
    push_cast at h
    constructor <;> omega
  have hlt : ∀ j < 150,
      Nat.sub (slot 222 j x) (Nat.sub (Nat.pow 2 221) (Nat.pow 2 191)) < 2 ^ 192 := by
    intro j hj
    have := hb j hj
    simp only [Nat.sub_eq, Nat.pow_eq]
    omega
  unfold signedSlot narrowRow
  rw [slot_packed_eq hlt, ite_eq_left hk, h192, h222]
  have := hb k hk
  simp only [Nat.sub_eq, Nat.pow_eq]
  omega

/-- A matrix literal `L` has passed the test against the list `rows` of coefficient rows of one
entry, in the column order `rev`: it has the size and the empty slots of a matrix (`qEdgeOk`),
and every radial row passes `matrixRowCheck`. The kernel checks both parts. -/
structure MatrixChecked (rows : List ℕ) (rev : Bool) (L : ℕ) : Prop where
  /-- The literal fits `45300` slots, and its slots `302 n` and `302 n + 301` are empty. -/
  edge : qEdgeOk L = true
  /-- Row `m` of the literal is the rounded coefficient row `m`. -/
  row : ∀ m < 300, matrixRowCheck rev (rows.getD m 0) (litRow L (300 - m)) = true

/-- **The matrix literal.** A literal that has passed the test against a list of coefficient
rows is the matrix of their numerators rounded to the grid `2 ^ (-64)`, plus the bias. This is
the statement of level 8's `qMatrixLit_eq`, for the test `MatrixChecked` on any list of
coefficient rows. -/
theorem matrixLit_eq {rows : List ℕ} (hrows : CoefficientRows rows) {rev : Bool} {L : ℕ}
    (h : MatrixChecked rows rev L) :
    (L : ℤ) = zPack 128 45300 (matrixCoeff (numerator rows) rev) + zBias 128 45300 := by
  obtain ⟨h0, hrow⟩ := h
  unfold qEdgeOk at h0
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨hsz, hl0⟩, hl301⟩ := h0
  have hL : L < 2 ^ (128 * 45300) := lt_of_shiftRight_beq hsz
  have h128 : slotBias 128 = 2 ^ 127 := slotBias_succ 127
  have hslot : ∀ q < 45300, signedSlot 128 q L = matrixCoeff (numerator rows) rev q := by
    intro q hq
    have hk : q / 302 < 150 := by omega
    have hq' : 302 * (q / 302) + q % 302 = q := Nat.div_add_mod q 302
    unfold signedSlot matrixCoeff
    rw [h128]
    by_cases hedge : q % 302 = 0 ∨ q % 302 = 301
    · rw [ite_eq_right (by omega)]
      have h127 : slot 128 q L = 2 ^ 127 := by
        rw [← hq']
        rcases hedge with he | he
        · rw [he]; exact slot_litRow_biasRow hk (Nat.eq_of_beq_eq_true hl0)
        · rw [he]; exact slot_litRow_biasRow hk (Nat.eq_of_beq_eq_true hl301)
      rw [h127]
      norm_num
    · rw [ite_eq_left ⟨by omega, by omega, hk⟩]
      have hm : 300 - q % 302 < 300 := by omega
      have hj := hrow (300 - q % 302) hm
      rw [show 300 - (300 - q % 302) = q % 302 by omega] at hj
      unfold matrixRowCheck at hj
      obtain ⟨-, hspec⟩ := rowCheck_spec (w := 192) (by norm_num) (by norm_num)
        (litRow_eq L _) (fun _ _ ↦ slot_lt 128 _ L) hj
      have h1 := hspec _ hk
      rw [hq'] at h1
      have hz := zShift_signed_of_row (w := 192) (by norm_num) h1
      rw [Nat.cast_pow, Nat.cast_ofNat, hz]
      have hc : qCol rev (q / 302) = bif rev then 149 - q / 302 else q / 302 := by
        cases rev <;> rfl
      have hn := signedSlot_narrowRow (hrows.abs_le _ hm) (qCol_lt rev hk)
      rw [← hc]
      unfold numerator
      rw [← hn]
      unfold signedSlot
      rw [slotBias_eq_pow (by norm_num), Nat.cast_pow, Nat.cast_ofNat]
  rw [zPack, zBias_eq (by norm_num), ← sum_add_distrib, cast_eq_sum_signedSlot hL]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [hslot q (mem_range.mp hq), h128]
  push_cast
  ring

/-- The signed matrix of a literal that is a packed row plus the bias is the packed row. -/
theorem matrixOfLit_eq {L : ℕ} {c : ℕ → ℤ} (h : (L : ℤ) = zPack 128 45300 c + zBias 128 45300) :
    matrixOfLit L = zPack 128 45300 c := by
  unfold matrixOfLit
  rw [Int.Internal.Linear.sub_fold, Int.ofNat_eq_natCast, h, add_sub_cancel_right]

/-- The test of a matrix literal against the coefficient rows stored in one literal `wide`
(`wideRows wide`), with the rows read as slots of the literal: the form in which a certificate
module states it. -/
theorem MatrixChecked.of_wideRows {wide L : ℕ} {rev : Bool} (hedge : qEdgeOk L = true)
    (hrow : ∀ m : Fin 300,
      matrixRowCheck rev (slot (222 * 150) m wide) (litRow L (300 - m)) = true) :
    MatrixChecked (wideRows wide) rev L :=
  ⟨hedge, fun m hm ↦ by
    rw [wideRows_getD _ hm]
    exact hrow ⟨m, hm⟩⟩

/-! ### The entry rows of an expansion -/

/-- **What the entry rows certify** for the expansion `E` at the radial argument `t`: the six
rows `q` of a node are the packed rows of the coefficients `Qc s` (`601` slots on the grid
`2 ^ (-52)`), which fit their slots, vanish past slot `600`, are two-sided of the kind of the
angular family of the entry, and whose angular sums are within `ε` of twice the entries of `E`
at every angle. The first three are the fields of level 8's `NodeInputs` about the entry rows.
-/
structure EntryRowsAt (E : Expansion 300 150) (q : Six) (Qc : Fin 6 → ℕ → ℤ) (t ε : ℝ) :
    Prop where
  /-- Each row is the packed row of its coefficients. -/
  q_eq : ∀ s, q.get s = zPack 128 601 (Qc s)
  /-- The coefficients fit signed slots of `128` bits. -/
  q_fits : ∀ s, ZFits 128 601 (Qc s)
  /-- The coefficients vanish from slot `601` on. -/
  q_supp : ∀ s x, 601 ≤ x → Qc s x = 0
  /-- Each row is symmetric (cosines) or antisymmetric (sines). -/
  twoSided : ∀ s, IsTwoSided 300 (E.angular s).isSin fun x ↦ (Qc s x : ℝ)
  /-- The angular sum of each row is within `ε` of twice the entry. -/
  abs_sub_le : ∀ s θ, |trigSum 300 (fun x ↦ (Qc s x : ℝ) / 2 ^ 52) (E.angular s).isSin θ -
    2 * E.normalizedEntry s t θ| ≤ ε

/-- The entries of an expansion from the numerators of its coefficient rows, as sums over
ranges, with the angular functions written as sines and cosines of the frequencies `2n + o`. -/
theorem normalizedEntry_eq_range_sum {E : Expansion 300 150} {rows : Fin 6 → List ℕ}
    (hE : RowsOf E rows) (s : Fin 6) (t θ : ℝ) :
    E.normalizedEntry s t θ = ∑ m ∈ range 300, ∑ n ∈ range 150,
      (numerator (rows s) m n : ℝ) / 2 ^ 128 * (E.radial s).mode m t *
        trigFun (E.angular s).isSin ((2 * n + (E.angular s).offset.toNat : ℝ) * θ) := by
  unfold Expansion.normalizedEntry
  rw [Finset.sum_range]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_range]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [hE.coefficient, TrigFamily.trigFun_isSin_offset]

/-- **The entry rows of an expansion at a node.** Let the lists `rows s` be the coefficient
rows of the expansion `E`, with absolute numerators that add up to at most `B · 2 ^ 128` for
every entry, and let the literals `lit s rev` pass the test against them. Then at
`t = u π / (2 v)`, `v > 0`, the rows of `entryRows` for the families of `E` are the packed rows
`nodeEntryRow`, and they certify the entries of `E` within `rowsError B`. -/
theorem entryRowsAt_of_rows {E : Expansion 300 150} {rows : Fin 6 → List ℕ} (hE : RowsOf E rows)
    {B : ℕ} (hB : ∀ s, natSum 300 (rowAbsSum (rows s)) ≤ B * 2 ^ 128) {lit : Fin 6 → Bool → ℕ}
    (hlit : ∀ s rev, MatrixChecked (rows s) rev (lit s rev)) {u v : ℕ} (hv : 0 < v) :
    EntryRowsAt E (entryRows E.radial E.angular (fun s rev ↦ matrixOfLit (lit s rev)) u v)
      (nodeEntryRow E.radial E.angular (fun s ↦ numerator (rows s)) u v)
      (u * Real.pi / (2 * v)) (rowsError B) where
  q_eq := entryRows_get (num := fun s ↦ numerator (rows s)) (fun s ↦ (hE.fits s).abs_le)
    (fun s rev ↦ matrixOfLit_eq (matrixLit_eq (hE.fits s) (hlit s rev))) hv
  q_fits s := zFits_entryRow (r := rhoOf (E.radial s).isSin (trigPi v 72 u))
    (num := numerator (rows s)) (fun m hm ↦ abs_rhoOf_le hv _ hm) (hE.fits s).abs_le _ _
  q_supp s _ hx := entryRow_eq_zero _ (TrigFamily.offset_toNat_le _) _ _ hx
  twoSided s := isTwoSided_entryRow _ (TrigFamily.offset_toNat_le _) _ _
  abs_sub_le s θ := by
    rw [normalizedEntry_eq_range_sum hE]
    exact abs_trigSum_entryRow_sub_le (r := rhoOf (E.radial s).isSin (trigPi v 72 u))
      (ρ := fun m ↦ (E.radial s).mode m (u * Real.pi / (2 * v))) (num := numerator (rows s))
      (fun m hm ↦ abs_rhoOf_sub_le hv (hE.radial s) hm)
      (fun m _ ↦ (E.radial s).abs_mode_le_one m _) (sum_abs_numerator_le (hB s))
      (E.angular s).isSin (TrigFamily.offset_toNat_le _) θ

/-- **The entry rows of an expansion of binary64 words at a node.** If the coefficients of `E`
are the values of six tables of words, its radial families are `cos((2m+1) t)` or
`sin((2m+2) t)`, the literals `wide s` pass the test `wideRowCheck` against the tables, their
absolute numerators add up to at most `B · 2 ^ 128`, and the matrix literals pass the test
against them, then the rows of `entryRows` certify the entries of `E` within `rowsError B`. -/
theorem entryRowsAt_of_words {E : Expansion 300 150} {table : Fin 6 → ℕ → ℕ} {wide : Fin 6 → ℕ}
    (hcoef : ∀ s (m : Fin 300) (n : Fin 150),
      E.coefficient s m n = ((Data.value (table s) m n : ℚ) : ℝ))
    (hrad : ∀ s, E.radial s = .cosOdd ∨ E.radial s = .sinEven)
    (hwide : ∀ s, ∀ m : Fin 300, wideRowCheck (table s m) (slot (222 * 150) m (wide s)) = true)
    {B : ℕ} (hB : ∀ s, natSum 300 (rowAbsSum (wideRows (wide s))) ≤ B * 2 ^ 128)
    {lit : Fin 6 → Bool → ℕ} (hlit : ∀ s rev, MatrixChecked (wideRows (wide s)) rev (lit s rev))
    {u v : ℕ} (hv : 0 < v) :
    EntryRowsAt E (entryRows E.radial E.angular (fun s rev ↦ matrixOfLit (lit s rev)) u v)
      (nodeEntryRow E.radial E.angular (fun s ↦ numerator (wideRows (wide s))) u v)
      (u * Real.pi / (2 * v)) (rowsError B) :=
  entryRowsAt_of_rows (rowsOf_of_checks hcoef hrad hwide) hB hlit hv

/-! ### The November `Q` -/

/-- **The entry rows of the November `Q` at a node** (one example). For matrix literals that
pass the test against the coefficient rows `November.coefficientRows`, the rows of `entryRows`
at `t = u π / (2 v)`, `v > 0`, are within `qRowsError ≤ 8 · 10⁻¹⁴` of twice the entries of
`November.compensation` at every angle. The generated modules of
`ExactCert/Forcing/EntryMatrices/` have the literals and their tests;
`November.entryRowsAt_compensation` (`ExactCert/Forcing/EntryRows.lean`) is the statement without
the hypothesis. -/
theorem entryRowsAt_november {lit : Fin 6 → Bool → ℕ}
    (hlit : ∀ s rev, MatrixChecked (November.coefficientRows s) rev (lit s rev)) {u v : ℕ}
    (hv : 0 < v) :
    EntryRowsAt November.compensation
      (entryRows November.compensation.radial November.compensation.angular
        (fun s rev ↦ matrixOfLit (lit s rev)) u v)
      (nodeEntryRow November.compensation.radial November.compensation.angular
        (fun s ↦ numerator (November.coefficientRows s)) u v)
      (u * Real.pi / (2 * v)) qRowsError := by
  have h := entryRowsAt_of_rows (u := u) November.rowsOf_compensation
    November.coefficientRows_total hlit hv
  rw [rowsError_twelve] at h
  exact h

/-! ### Level 8's rows are the case of the March families -/

/-- The six rows of `entryRows` for the March families, from any two radial rows `ρc` and `ρs`,
are the six rows of level 8's program. The radial rows are variables here, so that the comparison
of the two sides does not unfold the programs that compute them. -/
theorem marchRows_eq (Q : Fin 6 → Bool → ℤ) (ρc ρs : ℤ) :
    (⟨qTwoSidedZ 0 (gFromMatrix ρc (Q 0 false)) (gFromMatrix ρc (Q 0 true)),
      qTwoSidedZ 1 (gFromMatrix ρc (Q 1 false)) (gFromMatrix ρc (Q 1 true)),
      qTwoSidedZ 2 (gFromMatrix ρs (Q 2 false)) (gFromMatrix ρs (Q 2 true)),
      qTwoSidedZ 3 (gFromMatrix ρc (Q 3 false)) (gFromMatrix ρc (Q 3 true)),
      qTwoSidedZ 4 (gFromMatrix ρs (Q 4 false)) (gFromMatrix ρs (Q 4 true)),
      qTwoSidedZ 5 (gFromMatrix ρs (Q 5 false)) (gFromMatrix ρs (Q 5 true))⟩ : Six) =
      ⟨twoSidedZ (marchAngular 0).isSin (marchAngular 0).offset.toNat
          (gFromMatrix (bif (marchRadial 0).isSin then ρs else ρc) (Q 0 false))
          (gFromMatrix (bif (marchRadial 0).isSin then ρs else ρc) (Q 0 true)),
        twoSidedZ (marchAngular 1).isSin (marchAngular 1).offset.toNat
          (gFromMatrix (bif (marchRadial 1).isSin then ρs else ρc) (Q 1 false))
          (gFromMatrix (bif (marchRadial 1).isSin then ρs else ρc) (Q 1 true)),
        twoSidedZ (marchAngular 2).isSin (marchAngular 2).offset.toNat
          (gFromMatrix (bif (marchRadial 2).isSin then ρs else ρc) (Q 2 false))
          (gFromMatrix (bif (marchRadial 2).isSin then ρs else ρc) (Q 2 true)),
        twoSidedZ (marchAngular 3).isSin (marchAngular 3).offset.toNat
          (gFromMatrix (bif (marchRadial 3).isSin then ρs else ρc) (Q 3 false))
          (gFromMatrix (bif (marchRadial 3).isSin then ρs else ρc) (Q 3 true)),
        twoSidedZ (marchAngular 4).isSin (marchAngular 4).offset.toNat
          (gFromMatrix (bif (marchRadial 4).isSin then ρs else ρc) (Q 4 false))
          (gFromMatrix (bif (marchRadial 4).isSin then ρs else ρc) (Q 4 true)),
        twoSidedZ (marchAngular 5).isSin (marchAngular 5).offset.toNat
          (gFromMatrix (bif (marchRadial 5).isSin then ρs else ρc) (Q 5 false))
          (gFromMatrix (bif (marchRadial 5).isSin then ρs else ρc) (Q 5 true))⟩ :=
  rfl

/-- Level 8's program `gramQRows` is `entryRows` with the March families. -/
theorem gramQRows_eq_entryRows (Q : Fin 6 → Bool → ℤ) (u v : ℕ) :
    gramQRows Q u v = entryRows marchRadial marchAngular Q u v :=
  marchRows_eq Q _ _

/-- Level 8's rows `qHat` are the rows `nodeEntryRow` for the March families and level 8's
table `qNum`. -/
theorem qHat_eq_nodeEntryRow (u v : ℕ) (s : Fin 6) :
    qHat u v s = nodeEntryRow marchRadial marchAngular qNum u v s := by
  have hr : rhoOf (marchRadial s).isSin (trigPi v 72 u) = rhoVal u v s := by
    funext m
    fin_cases s
    · exact rhoCos_eq_rhoVal u v (Or.inl rfl) m
    · exact rhoCos_eq_rhoVal u v (Or.inr (Or.inl rfl)) m
    · exact rhoSin_eq_rhoVal u v (by decide) m
    · exact rhoCos_eq_rhoVal u v (Or.inr (Or.inr rfl)) m
    · exact rhoSin_eq_rhoVal u v (by decide) m
    · exact rhoSin_eq_rhoVal u v (by decide) m
  have hb : (marchAngular s).isSin = entryIsSin s := by fin_cases s <;> rfl
  have ho : (marchAngular s).offset.toNat = freqOffset s := by fin_cases s <;> rfl
  unfold nodeEntryRow
  rw [hr, hb, ho]
  rfl

/-- **Level 8's `gramQRows_get` from the general statement**: the rows of `gramQRows` on level
8's matrices are the packed rows `qHat`, as the case of `entryRows_get` for the March families
and the table `qNum`. The type is that of level 8's theorem. -/
example : type_of% @gramQRows_get := by
  intro u v hv s
  rw [gramQRows_eq_entryRows, qHat_eq_nodeEntryRow]
  exact entryRows_get (num := qNum) (fun s m _ n _ ↦ abs_qNum_le s m n)
    (fun s rev ↦ qMatrix64_eq s rev) hv s

/-- The kinds of the angular families of the March expansion are level 8's `entryIsSin`. -/
theorem ofMarch_angular_isSin {M L : ℕ} (C : CompensationCoefficients M L) (s : Fin 6) :
    ((Expansion.ofMarch C).angular s).isSin = entryIsSin s := by
  fin_cases s <;> rfl

/-- **Level 8's rows certify the March `Q`** (one example): `gramQRows` on level 8's matrices
and the rows `qHat` satisfy `EntryRowsAt` for the expansion of `publishedCompensation`, within
`qRowsError`. The five facts are level 8's theorems. -/
theorem entryRowsAt_march {u v : ℕ} (hv : 0 < v) :
    EntryRowsAt (Expansion.ofMarch publishedCompensation)
      (gramQRows (fun s rev ↦ qMatrix64 s rev) u v) (qHat u v) (u * Real.pi / (2 * v))
      qRowsError where
  q_eq := gramQRows_get hv
  q_fits := zFits_qHat hv
  q_supp s _ hx := qHat_eq_zero u v s hx
  twoSided s := by
    rw [ofMarch_angular_isSin]
    exact isTwoSided_qHat u v s
  abs_sub_le s θ := by
    rw [ofMarch_angular_isSin, Expansion.ofMarch_normalizedEntry]
    exact abs_trigSum_qHat_sub_le hv s θ

end Forcing

end NavierStokes.Nonuniqueness.Exact
