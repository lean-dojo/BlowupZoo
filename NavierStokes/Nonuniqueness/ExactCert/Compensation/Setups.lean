/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Compensation.AngCosEven1025
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.AngSinEven1025
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.AngSinOdd1025
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.AngCosOdd1025
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.AngCosEven2049
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.AngSinEven2049
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.AngSinOdd2049
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.AngCosOdd2049
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.AngCosEven4097
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.AngSinEven4097
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.AngSinOdd4097
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.AngCosOdd4097
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.TrigTable
public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows
public import NavierStokes.Nonuniqueness.Exact.Compensation.Certificate

/-!
# The setups of the compensation certificates of the November data

## Motivation

The programs of `Exact/Compensation/Programs.lean` run on a setup: a trigonometric lookup,
coefficient rows and stored angular rows. Which setups do the certificates of (4.70) and (4.72)
of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) use, and do they evaluate the November `Q`
and its quotient `Q̂ = Q / cos t`?

## The idea

The coefficient rows are the slots of the six literals of the certificate of (6.6), which the
kernel has compared with the words of `approx_Q.mat`. The angular rows are those of the four
families at `1025`, `2049` and `4097` nodes. A setup without quotient and with the radial family
`cos((2m+1) t)` evaluates `Q`; a setup with quotient and the radial family `cos(2k t)` evaluates
`Q̂`. The budget of an entry of `Q` is `12`, from the sum of the absolute numerators.

## Main results

All for one example, the November `Q`.

* `rows`, `angular`, `ang1025`, `ang2049`, `ang4097`, `hat1025`, …, `q4097`: the tables and the
  six setups.
* `sound`: a setup with these tables is sound for the mesh `8192`, when its stored angular
  rows are the rows of the angular modes at its nodes.
* `evaluates_q`, `evaluates_hat`: the setups evaluate `compensation` with budget `12` and
  `compensation.hat` with budget `600 · 12`.
* `hatSetup`, `qSetup`, `hatSetup_spec`, `qSetup_spec`: the setup of a band by its number of
  angular cells.

## Relations

`rowsOf_compensation`, `coefficientRows_total` (`ExactCert/Ball/Rows.lean`), `trigSound`
(`TrigTable.lean`), the checks of the angular rows, `Compensation.evaluates_of_rows`,
`Compensation.evaluates_hat` (`Exact/Compensation/Evaluation.lean`).

## What stays open

Nothing here: no test of a line is run in this module.

Written by `Computation/Exact/generate-compensation-bands.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November.Bands

open CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact NavierStokes.Nonuniqueness.Exact.Compensation
open NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The literal of the coefficient rows of the entry `s`. -/
def lit (s : Fin 6) : ℕ := pick6 wideA11 wideA12 wideA13 wideA22 wideA23 wideA33 s.val

/-- The coefficient row of the radial mode `m` of the entry `s`. -/
def rows (s : Fin 6) (m : ℕ) : ℕ := slot (222 * 150) m (lit s)

/-- The angular family of the entry `s` of the November `Q`. -/
def angular (s : Fin 6) : TrigFamily :=
  pick6 .cosEven .sinEven .sinOdd .cosEven .cosOdd .cosEven s.val

/-- The literal of an entry is the literal that the certificate of the entries of (6.6) reads. -/
theorem lit_eq (s : Fin 6) : lit s = wideLit s := by
  fin_cases s <;> rfl

/-- The rows are the rows of the list `coefficientRows`. -/
theorem rows_eq (s : Fin 6) {m : ℕ} (hm : m < 300) : rows s m = (coefficientRows s).getD m 0 := by
  rw [rows, lit_eq]
  exact (wideRows_getD _ hm).symm

/-- Every numerator is at most `2 ^ 128` in absolute value. -/
theorem rows_abs (s : Fin 6) {m : ℕ} (hm : m < 300) {l : ℕ} (hl : l < 150) :
    (signedSlot 222 l (rows s m)).natAbs ≤ 2 ^ 128 := by
  have h := (rowsOf_compensation.fits s).abs_le m hm l hl
  rw [rows_eq s hm]
  have h' : ((signedSlot 222 l ((coefficientRows s).getD m 0)).natAbs : ℤ) ≤ 2 ^ 128 := by
    rw [← Int.abs_eq_natAbs]
    exact h
  exact_mod_cast h'

/-- The coefficients of the November `Q` are the numerators of the rows over `2 ^ 128`. -/
theorem coefficient_eq (s : Fin 6) (m : Fin 300) (l : Fin 150) :
    compensation.coefficient s m l = (signedSlot 222 l (rows s m) : ℝ) / 2 ^ 128 := by
  rw [rowsOf_compensation.coefficient s m l, rows_eq s m.isLt]
  rfl

/-- The budget of an entry of the November `Q` is `12`. -/
theorem budget (s : Fin 6) :
    ∑ m ∈ range 300, ∑ l ∈ range 150, |(signedSlot 222 l (rows s m) : ℝ)| ≤
      ((12 : ℕ) : ℝ) * 2 ^ 128 := by
  refine le_trans (le_of_eq ?_) (sum_abs_numerator_le (coefficientRows_total s))
  exact sum_congr rfl fun m hm ↦ sum_congr rfl fun l _ ↦ by
    rw [rows_eq s (mem_range.mp hm)]
    rfl

/-- The angular families of the November `Q` are those of the setups. -/
theorem angular_eq (s : Fin 6) : compensation.angular s = angular s := by
  fin_cases s <;> rfl

/-- The stored angular rows of the six entries at 1025 nodes. -/
def ang1025 (s : Fin 6) (l : ℕ) : ℕ :=
  pick6 (angCosEven1025 l) (angSinEven1025 l) (angSinOdd1025 l) (angCosEven1025 l)
    (angCosOdd1025 l) (angCosEven1025 l) s.val

/-- The stored angular rows at 1025 nodes are the rows of the angular modes of the entries. -/
theorem ang1025_eq : ∀ s, ∀ l < 150, ang1025 s l = angularRow trig (angular s) 1025 8 l := by
  intro s l hl
  fin_cases s
  · exact Nat.eq_of_beq_eq_true (angCosEven1025_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angSinEven1025_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angSinOdd1025_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angCosEven1025_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angCosOdd1025_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angCosEven1025_check ⟨l, hl⟩)

/-- The setup of `Q̂` with 1025 angular nodes. -/
def hat1025 : Setup := ⟨trig, .cosEven, true, angular, rows, ang1025, 1025⟩

/-- The setup of `Q` with 1025 angular nodes. -/
def q1025 : Setup := ⟨trig, .cosOdd, false, angular, rows, ang1025, 1025⟩

/-- The stored angular rows of the six entries at 2049 nodes. -/
def ang2049 (s : Fin 6) (l : ℕ) : ℕ :=
  pick6 (angCosEven2049 l) (angSinEven2049 l) (angSinOdd2049 l) (angCosEven2049 l)
    (angCosOdd2049 l) (angCosEven2049 l) s.val

/-- The stored angular rows at 2049 nodes are the rows of the angular modes of the entries. -/
theorem ang2049_eq : ∀ s, ∀ l < 150, ang2049 s l = angularRow trig (angular s) 2049 4 l := by
  intro s l hl
  fin_cases s
  · exact Nat.eq_of_beq_eq_true (angCosEven2049_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angSinEven2049_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angSinOdd2049_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angCosEven2049_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angCosOdd2049_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angCosEven2049_check ⟨l, hl⟩)

/-- The setup of `Q̂` with 2049 angular nodes. -/
def hat2049 : Setup := ⟨trig, .cosEven, true, angular, rows, ang2049, 2049⟩

/-- The setup of `Q` with 2049 angular nodes. -/
def q2049 : Setup := ⟨trig, .cosOdd, false, angular, rows, ang2049, 2049⟩

/-- The stored angular rows of the six entries at 4097 nodes. -/
def ang4097 (s : Fin 6) (l : ℕ) : ℕ :=
  pick6 (angCosEven4097 l) (angSinEven4097 l) (angSinOdd4097 l) (angCosEven4097 l)
    (angCosOdd4097 l) (angCosEven4097 l) s.val

/-- The stored angular rows at 4097 nodes are the rows of the angular modes of the entries. -/
theorem ang4097_eq : ∀ s, ∀ l < 150, ang4097 s l = angularRow trig (angular s) 4097 2 l := by
  intro s l hl
  fin_cases s
  · exact Nat.eq_of_beq_eq_true (angCosEven4097_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angSinEven4097_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angSinOdd4097_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angCosEven4097_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angCosOdd4097_check ⟨l, hl⟩)
  · exact Nat.eq_of_beq_eq_true (angCosEven4097_check ⟨l, hl⟩)

/-- The setup of `Q̂` with 4097 angular nodes. -/
def hat4097 : Setup := ⟨trig, .cosEven, true, angular, rows, ang4097, 4097⟩

/-- The setup of `Q` with 4097 angular nodes. -/
def q4097 : Setup := ⟨trig, .cosOdd, false, angular, rows, ang4097, 4097⟩

/-- **Sound tables.** A setup with the lookup, the rows and the angular families of this module,
and stored angular rows that are the rows of the angular modes, is sound for the mesh `8192`. -/
theorem sound {ang : Fin 6 → ℕ → ℕ} {count stride : ℕ} (radial : TrigFamily) (hat : Bool)
    (h : ∀ s, ∀ l < 150, ang s l = angularRow trig (angular s) count stride l) :
    Sound ⟨trig, radial, hat, angular, rows, ang, count⟩ 8192 stride where
  trig := trigSound
  rows_lt _ _ _ := slot_lt _ _ _
  rows_abs s _ hm _ hl := rows_abs s hm hl
  ang := h

/-- **A setup without quotient evaluates the November `Q`**, with budget `12`. -/
theorem evaluates_q (ang : Fin 6 → ℕ → ℕ) (count : ℕ) :
    Evaluates ⟨trig, .cosOdd, false, angular, rows, ang, count⟩ compensation
      (fun s m l ↦ signedSlot 222 l (rows s m)) ((12 : ℕ) : ℝ) :=
  evaluates_of_rows rfl (fun _ ↦ rfl) angular_eq coefficient_eq budget

/-- **A setup with quotient evaluates `Q̂`**, the quotient of the November `Q` by `cos t`, with
budget `600 · 12`. -/
theorem evaluates_hat (ang : Fin 6 → ℕ → ℕ) (count : ℕ) :
    Evaluates ⟨trig, .cosEven, true, angular, rows, ang, count⟩ compensation.hat
      (fun s k l ↦ ∑ m ∈ range 300, quotientWeight k m * signedSlot 222 l (rows s m))
      (600 * ((12 : ℕ) : ℝ)) :=
  Compensation.evaluates_hat rfl rfl angular_eq coefficient_eq budget

/-- The setup of `Q̂` for a band with `nθ` angular cells: `1024`, `2048`, or else `4096`. -/
def hatSetup (nθ : ℕ) : Setup :=
  cond (Nat.beq nθ 1024) hat1025 (cond (Nat.beq nθ 2048) hat2049 hat4097)

/-- The setup of `Q` for a band with `nθ` angular cells. -/
def qSetup (nθ : ℕ) : Setup :=
  cond (Nat.beq nθ 1024) q1025 (cond (Nat.beq nθ 2048) q2049 q4097)

/-- The setup of `Q̂` for `nθ ∈ {1024, 2048, 4096}` is sound with the stride `8192 / nθ`, has
`nθ + 1` angular nodes and evaluates `Q̂`. -/
theorem hatSetup_spec {nθ : ℕ} (h : nθ = 1024 ∨ nθ = 2048 ∨ nθ = 4096) :
    Sound (hatSetup nθ) 8192 (8192 / nθ) ∧ (hatSetup nθ).count = nθ + 1 ∧
      ∃ num, Evaluates (hatSetup nθ) compensation.hat num (600 * ((12 : ℕ) : ℝ)) := by
  rcases h with rfl | rfl | rfl
  · exact ⟨sound .cosEven true ang1025_eq, rfl, _, evaluates_hat ang1025 1025⟩
  · exact ⟨sound .cosEven true ang2049_eq, rfl, _, evaluates_hat ang2049 2049⟩
  · exact ⟨sound .cosEven true ang4097_eq, rfl, _, evaluates_hat ang4097 4097⟩

/-- The setup of `Q` for `nθ ∈ {1024, 2048, 4096}` is sound with the stride `8192 / nθ`, has
`nθ + 1` angular nodes and evaluates `Q`. -/
theorem qSetup_spec {nθ : ℕ} (h : nθ = 1024 ∨ nθ = 2048 ∨ nθ = 4096) :
    Sound (qSetup nθ) 8192 (8192 / nθ) ∧ (qSetup nθ).count = nθ + 1 ∧
      ∃ num, Evaluates (qSetup nθ) compensation num ((12 : ℕ) : ℝ) := by
  rcases h with rfl | rfl | rfl
  · exact ⟨sound .cosOdd false ang1025_eq, rfl, _, evaluates_q ang1025 1025⟩
  · exact ⟨sound .cosOdd false ang2049_eq, rfl, _, evaluates_q ang2049 2049⟩
  · exact ⟨sound .cosOdd false ang4097_eq, rfl, _, evaluates_q ang4097 4097⟩

end NavierStokes.Nonuniqueness.Exact.November.Bands
