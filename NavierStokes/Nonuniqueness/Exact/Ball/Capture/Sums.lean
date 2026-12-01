/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public import Upstream.PDEAtlas.Analysis.Matrix.EnvelopeCongruence
public import Mathlib.Algebra.BigOperators.Field

/-!
# The two sums of (4.76) from integer checks

## Motivation

The display (4.76) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) bounds `ε₃` and `ε₄` by
`2.8·10⁻⁷`. For each sector these are the Gram test
`∑ᵢⱼ (Cᵀ A C - Λ̄)ᵢⱼ² / (λ̄ᵢ λ̄ⱼ)` and the residual test `∑ⱼₖ (A C - B C Λ̄)ₖⱼ² / Bₖₖ / λ̄ⱼ²` on the
stored eigenvectors. The matrix `A` is a matrix of integrals, known through an integer centre
and an envelope of its entry errors. Which finite checks on integers bound the two sums?

## The idea

Take the matrix `P` with an integer centre `c` and the envelope
`|P - c| ≤ ε_A w₁ w₁ᵀ + ε_R w₂ w₂ᵀ + τ s sᵀ`. For columns `S` with integer numerators, the
products `c S` and `Sᵀ c S` are integers over powers of two, and the envelope contributes
products of the three weighted sums `IM`, `IA`, `IL` of the absolute values of each column
(`PDE.Analysis.Matrix.sum_sq_gram_sub_diagonal_div_le`, `sum_sq_residual_div_le`). So every
entry of the Gram test is at most an integer over a fixed power of two, and every entry of the
residual test an integer over `dE` times a fixed power of two, for the denominator `dE` of the
energies, exactly as the programs `gramEntry` and `residueEntry` compute them. A reciprocal of
an eigenvalue or of an energy is replaced by an integer above it (`ceilInv`), and the sums
become two inequalities between natural numbers.

## Main results

All for arbitrary sizes, tables and exponents that satisfy `Columns` or `Tables` (scope: all).

* `Columns`: the facts about the integer tables of the columns: the envelope of the entries, the
  columns as integers over a power of two, the products of the centre with the columns, and the
  three weighted column sums. `Tables` adds the eigenvalues as integers over a power of two.
* `Columns.abs_gram_sub_le`: every entry of `Sᵀ P S` lies within the integer of the envelope,
  over a power of two, of the integer Gram entry of the centre.
* `Tables.gram_entry_eq`, `Tables.residue_entry_eq`: an entry of each test is the integer of
  its program over a power of two (Gram test) or over `dE` times a power of two (residual test).
* `absColumnSum_eq`: the program is the sum over the first `N` indices.
* `Tables.gram_sum_le`: the Gram test is at most `(εn / εd)²` when
  `εd² · gramSum ≤ εn² · 2 ^ (2 Z + 2 s)`.
* `Tables.residue_sum_le`: the residual test is at most `(ρn / ρd)²` when the column sums are
  at most `SP` and `ρd² · residueSum ≤ ρn² · dE · 2 ^ (…)`, for energies between `ElO / dE` and
  `EhI / dE`.

## Relations

The programs are in `Capture/SumPrograms.lean`. The envelope of the November entries in the
shape of `Columns.entry` is `abs_sub_center_le_of_class` (`Capture/Envelope.lean`), and the
products of the centre come from `signedSlot_limbRow` (`Capture/Limbs.lean`). The two general
tests at a centre are in `Upstream/PDEAtlas/Analysis/Matrix/EnvelopeCongruence.lean`. PDEAtlas's
`residualMatrix_le_of_center` bounds a residual through the norm of the error matrix; with the
errors of the pairing certificate that bound, evaluated in floating point outside Lean, is
above `2.8·10⁻⁷` (README of `Exact/`, "How (4.76) is proved"), which is why the sums are taken on
the eigenvectors here. `ExactCert/Capture/{Even,Odd}/Sums.lean` instantiate the two theorems, and
`ExactCert/Capture/Final.lean` concludes (4.76). `Columns.abs_gram_sub_le` serves the lower
bound of the next eigenvalue of Section 6.3, where the one column is a new vector and has no
eigenvalue (`ExactCert/Capture/{Even,Odd}/Next.lean`).

## What stays open

Nothing here. The theorems say nothing about how small the two sums are: that is the content
of the checks.
-/

@[expose] public section

open Finset CAS.Numerics PDE.Analysis.Matrix

namespace NavierStokes.Nonuniqueness.Exact.Ball.Capture

/-- **An integer above a reciprocal.** For `n > 0`, `2 ^ c / n ≤ ceilInv (s + c) n / 2 ^ s`: the
quotient `2 ^ (s + c) / n` rounded down, plus one, is above the exact quotient. -/
theorem two_pow_div_le_ceilInv {s c n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ c / n ≤ (ceilInv (s + c) n : ℝ) / 2 ^ s := by
  have h : 2 ^ (s + c) < n * (2 ^ (s + c) / n + 1) := Nat.lt_mul_div_succ _ hn
  have h' : (2 : ℝ) ^ (s + c) < n * (ceilInv (s + c) n : ℝ) := by
    unfold ceilInv
    exact_mod_cast h
  rw [div_le_div_iff₀ (by exact_mod_cast hn) (by positivity)]
  rw [pow_add] at h'
  linarith [mul_comm ((2 : ℝ) ^ c) (2 ^ s), mul_comm (ceilInv (s + c) n : ℝ) (n : ℝ)]

/-- For `n > 0`, `1 / n ≤ ceilInv s n / 2 ^ s`. -/
theorem inv_le_ceilInv {s n : ℕ} (hn : 0 < n) : 1 / (n : ℝ) ≤ (ceilInv s n : ℝ) / 2 ^ s := by
  simpa using two_pow_div_le_ceilInv (s := s) (c := 0) hn

/-- A number over `2 ^ g` is the number times `2 ^ a` over `2 ^ (g + a)`. -/
private theorem div_two_pow_eq (x : ℝ) {g a Z : ℕ} (h : g + a = Z) :
    x / 2 ^ g = x * 2 ^ a / 2 ^ Z := by
  rw [← h, pow_add]
  field_simp

/-- A product of three numbers over powers of two, as one number over a power of two. -/
private theorem div_mul_div_mul_div (x y z : ℝ) (α β γ : ℕ) :
    x / 2 ^ α * (y / 2 ^ β) * (z / 2 ^ γ) = x * y * z / 2 ^ (α + β + γ) := by
  rw [pow_add, pow_add]
  field_simp

/-- A number times two numbers over powers of two, as one number over a power of two. -/
private theorem mul_div_mul_div (x y z : ℝ) (β γ : ℕ) :
    x * (y / 2 ^ β) * (z / 2 ^ γ) = x * y * z / 2 ^ (β + γ) := by
  rw [pow_add]
  field_simp

/-- **A weighted sum of a column of integers over a power of two.** If `x k = C k / 2 ^ c` and
`I = ∑ k, |C k| * W k`, then `∑ k, |x k| * (W k / 2 ^ s) = I / 2 ^ (c + s)`. -/
theorem sum_abs_mul_eq {N : ℕ} {x : Fin N → ℝ} {C : Fin N → ℤ} {W : Fin N → ℕ} {I c s : ℕ}
    (hx : ∀ k, x k = (C k : ℝ) / 2 ^ c) (hI : I = ∑ k, (C k).natAbs * W k) :
    ∑ k, |x k| * ((W k : ℝ) / 2 ^ s) = (I : ℝ) / 2 ^ (c + s) := by
  rw [hI, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hx k, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ c), Nat.cast_mul, Nat.cast_natAbs,
    Int.cast_abs, pow_add]
  field_simp

/-- The program `absColumnSum` is the sum `∑ a, |C a| * W a` over the first `N` indices. -/
theorem absColumnSum_eq (N : ℕ) (C : ℕ → ℤ) (W : ℕ → ℕ) :
    absColumnSum N C W = ∑ a : Fin N, (C a).natAbs * W a := by
  rw [absColumnSum, natSum_eq_sum, Finset.sum_range]

/-- The energy bound `((n / 2⁶⁴ / 32)² + 1/200) · lo / 2⁶⁴` of a ball mode with root numerator `n`
and squared-norm numerator `lo` is the integer `(200 n² + 2¹³⁸) lo` over `200 · 2²⁰²`. -/
theorem energy_bound_eq (n lo : ℕ) :
    (((n : ℝ) / 2 ^ 64 / 32) ^ 2 + 1 / 200) * ((lo : ℝ) / 2 ^ 64) =
      (((n ^ 2 * 200 + 2 ^ 138) * lo : ℕ) : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) := by
  push_cast
  field_simp
  ring

/-- **The integer tables of the columns of a matrix.** The matrix `P` on `N` coordinates has an
integer centre `cI` (with the scalings `2 ^ p` on both sides, over `2 ^ (sc + 2 q)`) and an
entry envelope of three rank-one terms with the weights `W1 / 2 ^ s1`, `W2 / 2 ^ s2` and
`2 ^ p / 2 ^ q` and the constants `eA / 2 ^ sA`, `eR`, `2 ^ (-sT)`. The `m` columns `S` have the
integer numerators `Cn` over `2 ^ cp`. The table `T` holds the products of the centre with the
scaled columns, and `IM`, `IA`, `IL` the three weighted sums of the absolute values of each
column. -/
structure Columns (N m : ℕ) (P : Fin N → Fin N → ℝ) (S : Fin N → Fin m → ℝ)
    (sc q cp s1 s2 sA sT eA eR : ℕ) (cI : ℕ → ℕ → ℤ) (p W1 W2 : ℕ → ℕ) (Cn T : ℕ → ℕ → ℤ)
    (IM IA IL : ℕ → ℕ) : Prop where
  /-- Every entry of `P` lies within three rank-one terms of the centre. -/
  entry : ∀ a b : Fin N, |P a b - ((2 ^ p a : ℕ) : ℝ) * (cI a b : ℝ) * ((2 ^ p b : ℕ) : ℝ) /
      2 ^ (sc + 2 * q)| ≤ (eA : ℝ) / 2 ^ sA * ((W1 a : ℝ) / 2 ^ s1) * ((W1 b : ℝ) / 2 ^ s1) +
      (eR : ℝ) * ((W2 a : ℝ) / 2 ^ s2) * ((W2 b : ℝ) / 2 ^ s2) +
      1 / 2 ^ sT * (((2 ^ p a : ℕ) : ℝ) / 2 ^ q) * (((2 ^ p b : ℕ) : ℝ) / 2 ^ q)
  /-- The columns are the numerators over `2 ^ cp`. -/
  coeff : ∀ (k : Fin N) (j : Fin m), S k j = (Cn k j : ℝ) / 2 ^ cp
  /-- The table `T` holds the products of the centre with the scaled columns. -/
  product : ∀ (k : Fin N) (j : Fin m), T k j = ∑ l : Fin N, cI k l * (Cn l j * 2 ^ p l)
  /-- The sums of the absolute values of the columns with the weights `W1`. -/
  sumM : ∀ j : Fin m, IM j = ∑ a : Fin N, (Cn a j).natAbs * W1 a
  /-- The sums of the absolute values of the columns with the weights `W2`. -/
  sumA : ∀ j : Fin m, IA j = ∑ a : Fin N, (Cn a j).natAbs * W2 a
  /-- The sums of the absolute values of the columns with the weights `2 ^ p`. -/
  sumL : ∀ j : Fin m, IL j = ∑ a : Fin N, (Cn a j).natAbs * 2 ^ p a

/-- **The integer tables of a matrix on given columns with eigenvalues.** The tables of the
columns (`Columns`), and numbers `lam`, one for each column, with the positive numerators `Lam`
over `2 ^ cμ`: the eigenvalues of the two tests. -/
structure Tables (N m : ℕ) (P : Fin N → Fin N → ℝ) (S : Fin N → Fin m → ℝ) (lam : Fin m → ℝ)
    (sc q cp s1 s2 cμ sA sT eA eR : ℕ) (cI : ℕ → ℕ → ℤ) (p W1 W2 : ℕ → ℕ) (Cn T : ℕ → ℕ → ℤ)
    (Lam IM IA IL : ℕ → ℕ) : Prop
    extends Columns N m P S sc q cp s1 s2 sA sT eA eR cI p W1 W2 Cn T IM IA IL where
  /-- The numbers `lam` are the numerators over `2 ^ cμ`. -/
  eigenvalue : ∀ j : Fin m, lam j = (Lam j : ℝ) / 2 ^ cμ
  /-- The numerators of `lam` are positive. -/
  eigenvalue_pos : ∀ j : Fin m, 0 < Lam j

namespace Columns

variable {N m : ℕ} {P : Fin N → Fin N → ℝ} {S : Fin N → Fin m → ℝ}
  {sc q cp s1 s2 sA sT eA eR : ℕ} {cI : ℕ → ℕ → ℤ} {p W1 W2 : ℕ → ℕ} {Cn T : ℕ → ℕ → ℤ}
  {IM IA IL : ℕ → ℕ}

/-- The centre in real scales. -/
noncomputable def center (sc q : ℕ) (cI : ℕ → ℕ → ℤ) (p : ℕ → ℕ) {N : ℕ} (a b : Fin N) : ℝ :=
  ((2 ^ p a : ℕ) : ℝ) * (cI a b : ℝ) * ((2 ^ p b : ℕ) : ℝ) / 2 ^ (sc + 2 * q)

/-- The row weights of the three terms of the envelope. -/
noncomputable def rowWeight (s1 s2 sA sT q eA eR : ℕ) (p W1 W2 : ℕ → ℕ) {N : ℕ} (r : Fin 3)
    (k : Fin N) : ℝ :=
  match r with
  | 0 => (eA : ℝ) / 2 ^ sA * ((W1 k : ℝ) / 2 ^ s1)
  | 1 => (eR : ℝ) * ((W2 k : ℝ) / 2 ^ s2)
  | 2 => 1 / 2 ^ sT * (((2 ^ p k : ℕ) : ℝ) / 2 ^ q)

/-- The column weights of the three terms of the envelope. -/
noncomputable def colWeight (s1 s2 q : ℕ) (p W1 W2 : ℕ → ℕ) {N : ℕ} (r : Fin 3) (k : Fin N) : ℝ :=
  match r with
  | 0 => (W1 k : ℝ) / 2 ^ s1
  | 1 => (W2 k : ℝ) / 2 ^ s2
  | 2 => ((2 ^ p k : ℕ) : ℝ) / 2 ^ q

/-- The envelope of `Columns.entry` as a sum over its three terms. -/
theorem envelope (h : Columns N m P S sc q cp s1 s2 sA sT eA eR cI p W1 W2 Cn T IM IA IL)
    (k l : Fin N) : |P k l - center sc q cI p k l| ≤
      ∑ r, rowWeight s1 s2 sA sT q eA eR p W1 W2 r k * colWeight s1 s2 q p W1 W2 r l := by
  refine (h.entry k l).trans (le_of_eq ?_)
  rw [Fin.sum_univ_three]
  simp only [rowWeight, colWeight]

/-- The three weighted sums of a column, in the row form. -/
theorem sum_abs_mul_rowWeight
    (h : Columns N m P S sc q cp s1 s2 sA sT eA eR cI p W1 W2 Cn T IM IA IL)
    (j : Fin m) :
    (∑ k, |S k j| * rowWeight s1 s2 sA sT q eA eR p W1 W2 0 k =
        (eA : ℝ) / 2 ^ sA * ((IM j : ℝ) / 2 ^ (cp + s1))) ∧
      (∑ k, |S k j| * rowWeight s1 s2 sA sT q eA eR p W1 W2 1 k =
        (eR : ℝ) * ((IA j : ℝ) / 2 ^ (cp + s2))) ∧
      ∑ k, |S k j| * rowWeight s1 s2 sA sT q eA eR p W1 W2 2 k =
        1 / 2 ^ sT * ((IL j : ℝ) / 2 ^ (cp + q)) := by
  have hM := sum_abs_mul_eq (s := s1) (fun k : Fin N ↦ h.coeff k j) (h.sumM j)
  have hA := sum_abs_mul_eq (s := s2) (fun k : Fin N ↦ h.coeff k j) (h.sumA j)
  have hL := sum_abs_mul_eq (s := q) (fun k : Fin N ↦ h.coeff k j) (h.sumL j)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hM, mul_sum]
    exact sum_congr rfl fun k _ ↦ by simp only [rowWeight]; ring
  · rw [← hA, mul_sum]
    exact sum_congr rfl fun k _ ↦ by simp only [rowWeight]; ring
  · rw [← hL, mul_sum]
    exact sum_congr rfl fun k _ ↦ by simp only [rowWeight]; ring

/-- The three weighted sums of a column, in the column form. -/
theorem sum_colWeight_mul_abs
    (h : Columns N m P S sc q cp s1 s2 sA sT eA eR cI p W1 W2 Cn T IM IA IL)
    (j : Fin m) :
    (∑ l, colWeight s1 s2 q p W1 W2 0 l * |S l j| = (IM j : ℝ) / 2 ^ (cp + s1)) ∧
      (∑ l, colWeight s1 s2 q p W1 W2 1 l * |S l j| = (IA j : ℝ) / 2 ^ (cp + s2)) ∧
      ∑ l, colWeight s1 s2 q p W1 W2 2 l * |S l j| = (IL j : ℝ) / 2 ^ (cp + q) := by
  have hM := sum_abs_mul_eq (s := s1) (fun k : Fin N ↦ h.coeff k j) (h.sumM j)
  have hA := sum_abs_mul_eq (s := s2) (fun k : Fin N ↦ h.coeff k j) (h.sumA j)
  have hL := sum_abs_mul_eq (s := q) (fun k : Fin N ↦ h.coeff k j) (h.sumL j)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hM]
    exact sum_congr rfl fun k _ ↦ by simp only [colWeight]; ring
  · rw [← hA]
    exact sum_congr rfl fun k _ ↦ by simp only [colWeight]; ring
  · rw [← hL]
    exact sum_congr rfl fun k _ ↦ by simp only [colWeight]; ring

/-- **The product of the centre with a column** is the integer product over a power of two:
`∑ l, center k l * S l j = 2 ^ p k * T k j / 2 ^ (sc + 2 q + cp)`. -/
theorem sum_center_mul
    (h : Columns N m P S sc q cp s1 s2 sA sT eA eR cI p W1 W2 Cn T IM IA IL)
    (k : Fin N) (j : Fin m) :
    ∑ l, center sc q cI p k l * S l j =
      ((2 ^ p k : ℕ) : ℝ) * (T k j : ℝ) / 2 ^ (sc + 2 * q + cp) := by
  rw [h.product k j, Int.cast_sum, mul_sum, sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [h.coeff l j, center]
  push_cast
  rw [pow_add (2 : ℝ) (sc + 2 * q) cp]
  field_simp

/-- **The Gram matrix of the centre on two columns** is the integer Gram entry over a power of
two: `∑ k l, S k i * center k l * S l j = G0 i j / 2 ^ (sc + 2 q + 2 cp)`. -/
theorem sum_sum_mul_center_mul
    (h : Columns N m P S sc q cp s1 s2 sA sT eA eR cI p W1 W2 Cn T IM IA IL)
    {G0 : ℕ → ℕ → ℤ} (hG : ∀ i j : Fin m, G0 i j = ∑ k : Fin N, Cn k i * 2 ^ p k * T k j)
    (i j : Fin m) :
    ∑ k, ∑ l, S k i * center sc q cI p k l * S l j =
      (G0 i j : ℝ) / 2 ^ (sc + 2 * q + 2 * cp) := by
  rw [hG i j, Int.cast_sum, sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  have e : ∑ l, S k i * center sc q cI p k l * S l j =
      S k i * ∑ l, center sc q cI p k l * S l j := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [e, h.sum_center_mul k j, h.coeff k i]
  push_cast
  rw [show sc + 2 * q + 2 * cp = sc + 2 * q + cp + cp by ring, pow_add (2 : ℝ) (sc + 2 * q + cp) cp]
  field_simp

/-- **The envelope of a Gram entry, as an integer over a power of two.** The three terms of
the envelope on the columns `i` and `j`, with their weighted column sums, add up to
`(eA IM i IM j 2 ^ b + eR IA i IA j 2 ^ c + IL i IL j 2 ^ d) / 2 ^ Z` when the exponents `b`, `c`,
`d` move the three terms to the grid `2 ^ (-Z)`. -/
theorem sum_envelope_eq
    (h : Columns N m P S sc q cp s1 s2 sA sT eA eR cI p W1 W2 Cn T IM IA IL)
    {b c d Z : ℕ} (hb : sA + 2 * s1 + 2 * cp + b = Z) (hc : 2 * s2 + 2 * cp + c = Z)
    (hd : sT + 2 * q + 2 * cp + d = Z) (i j : Fin m) :
    ∑ r, (∑ k, |S k i| * rowWeight s1 s2 sA sT q eA eR p W1 W2 r k) *
        ∑ l, colWeight s1 s2 q p W1 W2 r l * |S l j| =
      ((eA * IM i * IM j * 2 ^ b + eR * IA i * IA j * 2 ^ c + IL i * IL j * 2 ^ d : ℕ) : ℝ) /
        2 ^ Z := by
  obtain ⟨r0, r1, r2⟩ := h.sum_abs_mul_rowWeight i
  obtain ⟨c0, c1, c2⟩ := h.sum_colWeight_mul_abs j
  have e2 : (eA : ℝ) / 2 ^ sA * ((IM i : ℝ) / 2 ^ (cp + s1)) * ((IM j : ℝ) / 2 ^ (cp + s1)) =
      (eA : ℝ) * IM i * IM j * 2 ^ b / 2 ^ Z :=
    (div_mul_div_mul_div _ _ _ _ _ _).trans (div_two_pow_eq _ (by omega))
  have e3 : (eR : ℝ) * ((IA i : ℝ) / 2 ^ (cp + s2)) * ((IA j : ℝ) / 2 ^ (cp + s2)) =
      (eR : ℝ) * IA i * IA j * 2 ^ c / 2 ^ Z :=
    (mul_div_mul_div _ _ _ _ _).trans (div_two_pow_eq _ (by omega))
  have e4 : 1 / 2 ^ sT * ((IL i : ℝ) / 2 ^ (cp + q)) * ((IL j : ℝ) / 2 ^ (cp + q)) =
      (IL i : ℝ) * IL j * 2 ^ d / 2 ^ Z := by
    rw [div_mul_div_mul_div, one_mul]
    exact div_two_pow_eq _ (by omega)
  rw [Fin.sum_univ_three, r0, r1, r2, c0, c1, c2, e2, e3, e4]
  push_cast
  ring

/-- **Every Gram entry of the matrix on the columns, enclosed.** Let `G0` hold the integer Gram
entries `∑ k, Cn k i · 2 ^ p k · T k j` of the centre. Then the entry `(Sᵀ P S) i j` of the matrix
`P`, which is known only through its centre and envelope, lies within
`(eA IM i IM j 2 ^ b + eR IA i IA j 2 ^ c + IL i IL j 2 ^ d) / 2 ^ Z` of
`G0 i j / 2 ^ (sc + 2 q + 2 cp)`, when the exponents `b`, `c`, `d` move the three terms of the
envelope to the grid `2 ^ (-Z)`. The proof is `abs_sum_sum_mul_le_of_envelope` with
`sum_envelope_eq`. -/
theorem abs_gram_sub_le
    (h : Columns N m P S sc q cp s1 s2 sA sT eA eR cI p W1 W2 Cn T IM IA IL)
    {G0 : ℕ → ℕ → ℤ} (hG : ∀ i j : Fin m, G0 i j = ∑ k : Fin N, Cn k i * 2 ^ p k * T k j)
    {b c d Z : ℕ} (hb : sA + 2 * s1 + 2 * cp + b = Z) (hc : 2 * s2 + 2 * cp + c = Z)
    (hd : sT + 2 * q + 2 * cp + d = Z) (i j : Fin m) :
    |(∑ k, ∑ l, S k i * P k l * S l j) - (G0 i j : ℝ) / 2 ^ (sc + 2 * q + 2 * cp)| ≤
      ((eA * IM i * IM j * 2 ^ b + eR * IA i * IA j * 2 ^ c + IL i * IL j * 2 ^ d : ℕ) : ℝ) /
        2 ^ Z := by
  have hH := abs_sum_sum_mul_le_of_envelope (D := fun k l ↦ P k l - center sc q cI p k l)
    h.envelope (fun k ↦ S k i) (fun l ↦ S l j)
  have e : (∑ k, ∑ l, S k i * P k l * S l j) - (G0 i j : ℝ) / 2 ^ (sc + 2 * q + 2 * cp) =
      ∑ k, ∑ l, S k i * (P k l - center sc q cI p k l) * S l j := by
    rw [← h.sum_sum_mul_center_mul hG i j]
    simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [e, ← h.sum_envelope_eq hb hc hd i j]
  exact hH

end Columns

namespace Tables

open Columns

variable {N m : ℕ} {P : Fin N → Fin N → ℝ} {S : Fin N → Fin m → ℝ} {lam : Fin m → ℝ}
  {sc q cp s1 s2 cμ sA sT eA eR : ℕ} {cI : ℕ → ℕ → ℤ} {p W1 W2 : ℕ → ℕ} {Cn T : ℕ → ℕ → ℤ}
  {Lam IM IA IL : ℕ → ℕ}

/-- The numbers `lam` are positive. -/
theorem eigenvalue_real_pos
    (h : Tables N m P S lam sc q cp s1 s2 cμ sA sT eA eR cI p W1 W2 Cn T Lam IM IA IL)
    (j : Fin m) : 0 < lam j := by
  rw [h.eigenvalue j]
  have := h.eigenvalue_pos j
  positivity

/-- **An entry of the Gram test, as an integer over a power of two.** Let `G0` hold the integer
Gram entries of the centre and let `cμ ≤ sc + 2 q + 2 cp`. The defect of the Gram matrix of the
centre at `(i, j)` plus the three terms of the envelope on the columns `i` and `j` is
`gramEntry … i j / 2 ^ Z`, with no rounding, when the four exponents `a`, `b`, `c`, `d` move the
four terms to the grid `2 ^ (-Z)`. -/
theorem gram_entry_eq
    (h : Tables N m P S lam sc q cp s1 s2 cμ sA sT eA eR cI p W1 W2 Cn T Lam IM IA IL)
    {G0 : ℕ → ℕ → ℤ} (hG : ∀ i j : Fin m, G0 i j = ∑ k : Fin N, Cn k i * 2 ^ p k * T k j)
    {a b c d Z : ℕ} (ha : sc + 2 * q + 2 * cp + a = Z) (hb : sA + 2 * s1 + 2 * cp + b = Z)
    (hc : 2 * s2 + 2 * cp + c = Z) (hd : sT + 2 * q + 2 * cp + d = Z)
    (hcμ : cμ ≤ sc + 2 * q + 2 * cp) (i j : Fin m) :
    |(∑ k, ∑ l, S k i * center sc q cI p k l * S l j) - if i = j then lam i else 0| +
      ∑ r, (∑ k, |S k i| * rowWeight s1 s2 sA sT q eA eR p W1 W2 r k) *
        ∑ l, colWeight s1 s2 q p W1 W2 r l * |S l j| =
    (gramEntry a b c d eA eR (gramDefect (sc + 2 * q + 2 * cp - cμ) G0 Lam) IM IA IL i j : ℝ) /
      2 ^ Z := by
  have hdef : |(∑ k, ∑ l, S k i * center sc q cI p k l * S l j) - if i = j then lam i else 0| =
      (gramDefect (sc + 2 * q + 2 * cp - cμ) G0 Lam i j : ℝ) / 2 ^ (sc + 2 * q + 2 * cp) := by
    rw [h.sum_sum_mul_center_mul hG i j]
    have hg : (2 : ℝ) ^ (sc + 2 * q + 2 * cp) = 2 ^ cμ * 2 ^ (sc + 2 * q + 2 * cp - cμ) := by
      rw [← pow_add, Nat.add_sub_cancel' hcμ]
    have hdiag : (if i = j then lam i else 0) =
        ((cond (Nat.beq i j) ((Lam i * 2 ^ (sc + 2 * q + 2 * cp - cμ) : ℕ) : ℤ) 0 : ℤ) : ℝ) /
          2 ^ (sc + 2 * q + 2 * cp) := by
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, Nat.beq_refl, Bool.cond_true, h.eigenvalue i, hg]
        push_cast
        field_simp
      · have hv : Nat.beq i j = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]
          exact fun hh ↦ hij (Fin.ext hh)
        rw [ite_eq_right hij, hv, Bool.cond_false, Int.cast_zero, zero_div]
    rw [hdiag, ← sub_div, ← Int.cast_sub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ _),
      ← Int.cast_abs, gramDefect, Nat.cast_natAbs]
  have e1 := div_two_pow_eq (gramDefect (sc + 2 * q + 2 * cp - cμ) G0 Lam i j : ℝ) ha
  rw [hdef, h.sum_envelope_eq hb hc hd i j, e1, gramEntry]
  push_cast
  ring

/-- The Gram test from entries over a power of two: if every entry bound is `E i j / 2 ^ Z` and
`εd² · gramSum m (s + cμ) E Lam ≤ εn² · 2 ^ (2 Z + 2 s)`, the Gram test of the columns is at most
`(εn / εd)²`. The reciprocals of the eigenvalues are bounded by `ceilInv`. -/
theorem gram_sum_le_of_entries
    (h : Tables N m P S lam sc q cp s1 s2 cμ sA sT eA eR cI p W1 W2 Cn T Lam IM IA IL)
    {E : ℕ → ℕ → ℕ} {Z s εn εd : ℕ} (hεd : 0 < εd)
    (hent : ∀ i j : Fin m,
      |(∑ k, ∑ l, S k i * center sc q cI p k l * S l j) - if i = j then lam i else 0| +
        ∑ r, (∑ k, |S k i| * rowWeight s1 s2 sA sT q eA eR p W1 W2 r k) *
          ∑ l, colWeight s1 s2 q p W1 W2 r l * |S l j| = (E i j : ℝ) / 2 ^ Z)
    (hcheck : εd ^ 2 * gramSum m (s + cμ) E Lam ≤ εn ^ 2 * 2 ^ (2 * Z + 2 * s)) :
    ∑ i, ∑ j, ((∑ k, ∑ l, S k i * P k l * S l j) - if i = j then lam i else 0) ^ 2 /
      (lam i * lam j) ≤ ((εn : ℝ) / εd) ^ 2 := by
  refine (sum_sq_gram_sub_diagonal_div_le h.envelope S h.eigenvalue_real_pos).trans ?_
  have hterm : ∀ i j : Fin m,
      (|(∑ k, ∑ l, S k i * center sc q cI p k l * S l j) - if i = j then lam i else 0| +
        ∑ r, (∑ k, |S k i| * rowWeight s1 s2 sA sT q eA eR p W1 W2 r k) *
          ∑ l, colWeight s1 s2 q p W1 W2 r l * |S l j|) ^ 2 / (lam i * lam j) ≤
      (E i j : ℝ) ^ 2 * (ceilInv (s + cμ) (Lam i) : ℝ) * (ceilInv (s + cμ) (Lam j) : ℝ) /
        2 ^ (2 * Z + 2 * s) := by
    intro i j
    rw [hent i j]
    have hi := two_pow_div_le_ceilInv (s := s) (c := cμ) (h.eigenvalue_pos i)
    have hj := two_pow_div_le_ceilInv (s := s) (c := cμ) (h.eigenvalue_pos j)
    have hLi : (0 : ℝ) < Lam i := by exact_mod_cast h.eigenvalue_pos i
    have hLj : (0 : ℝ) < Lam j := by exact_mod_cast h.eigenvalue_pos j
    calc ((E i j : ℝ) / 2 ^ Z) ^ 2 / (lam i * lam j)
        = ((E i j : ℝ) / 2 ^ Z) ^ 2 * ((2 ^ cμ / (Lam i : ℝ)) * (2 ^ cμ / (Lam j : ℝ))) := by
          rw [h.eigenvalue i, h.eigenvalue j]
          field_simp
      _ ≤ ((E i j : ℝ) / 2 ^ Z) ^ 2 * (((ceilInv (s + cμ) (Lam i) : ℝ) / 2 ^ s) *
            ((ceilInv (s + cμ) (Lam j) : ℝ) / 2 ^ s)) := by
          gcongr
      _ = _ := by
          rw [pow_add (2 : ℝ) (2 * Z) (2 * s), pow_mul' (2 : ℝ) 2 Z, pow_mul' (2 : ℝ) 2 s]
          field_simp
  have hsum : ((gramSum m (s + cμ) E Lam : ℕ) : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
      (E i j : ℝ) ^ 2 * (ceilInv (s + cμ) (Lam i) : ℝ) * (ceilInv (s + cμ) (Lam j) : ℝ) := by
    simp only [gramSum, natSum_eq_sum, Finset.sum_range]
    push_cast
    rfl
  calc _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        (E i j : ℝ) ^ 2 * (ceilInv (s + cμ) (Lam i) : ℝ) * (ceilInv (s + cμ) (Lam j) : ℝ) /
          2 ^ (2 * Z + 2 * s) := sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hterm i j
    _ = (gramSum m (s + cμ) E Lam : ℝ) / 2 ^ (2 * Z + 2 * s) := by
        rw [hsum]
        simp only [sum_div]
    _ ≤ ((εn : ℝ) / εd) ^ 2 := by
        have hc := (Nat.cast_le (α := ℝ)).mpr hcheck
        push_cast at hc
        have hd : (0 : ℝ) < εd := by exact_mod_cast hεd
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

/-- **The Gram test from one integer check.** Let the tables satisfy `Tables`, let `G0` hold the
integer Gram entries `∑ k, Cn k i · 2 ^ p k · T k j` of the centre, let `cμ ≤ sc + 2 q + 2 cp` and
`0 < εd`, and let the exponents move the four terms of an entry to the grid `2 ^ (-Z)`. If

`εd² · gramSum m (s + cμ) (gramEntry …) Lam ≤ εn² · 2 ^ (2 Z + 2 s)`,

an inequality between natural numbers, then
`∑ᵢⱼ ((Sᵀ P S) i j - δᵢⱼ lam i)² / (lam i · lam j) ≤ (εn / εd)²`. This is the first sum of (4.76)
for the matrix `P` of integrals, which is known only through its centre and envelope. The proof
is `sum_sq_gram_sub_diagonal_div_le` with `gram_entry_eq`. -/
theorem gram_sum_le
    (h : Tables N m P S lam sc q cp s1 s2 cμ sA sT eA eR cI p W1 W2 Cn T Lam IM IA IL)
    {G0 : ℕ → ℕ → ℤ} (hG : ∀ i j : Fin m, G0 i j = ∑ k : Fin N, Cn k i * 2 ^ p k * T k j)
    {a b c d Z s εn εd : ℕ} (ha : sc + 2 * q + 2 * cp + a = Z) (hb : sA + 2 * s1 + 2 * cp + b = Z)
    (hc : 2 * s2 + 2 * cp + c = Z) (hd : sT + 2 * q + 2 * cp + d = Z)
    (hcμ : cμ ≤ sc + 2 * q + 2 * cp) (hεd : 0 < εd)
    (hcheck : εd ^ 2 * gramSum m (s + cμ)
      (gramEntry a b c d eA eR (gramDefect (sc + 2 * q + 2 * cp - cμ) G0 Lam) IM IA IL) Lam ≤
        εn ^ 2 * 2 ^ (2 * Z + 2 * s)) :
    ∑ i, ∑ j, ((∑ k, ∑ l, S k i * P k l * S l j) - if i = j then lam i else 0) ^ 2 /
      (lam i * lam j) ≤ ((εn : ℝ) / εd) ^ 2 :=
  h.gram_sum_le_of_entries hεd (fun i j ↦ h.gram_entry_eq hG ha hb hc hd hcμ i j) hcheck

/-- **An entry of the residual test, as an integer over a fixed denominator.** For energies
between `ElO k / dE` and `EhI k / dE`, the residual at the centre at `(k, j)`, plus the width of
the energy interval, plus the three terms of the envelope of the row `k` on the column `j`, is
`residueEntry … k j / (dE · 2 ^ (cμ + (sc + 2 q) + cp + x))`, with no rounding. -/
theorem residue_entry_eq
    (h : Tables N m P S lam sc q cp s1 s2 cμ sA sT eA eR cI p W1 W2 Cn T Lam IM IA IL)
    {ElO EhI : ℕ → ℕ} {dE : ℕ} (hdE : 0 < dE) (hle : ∀ k : Fin N, ElO k ≤ EhI k)
    {x a b c : ℕ} (ha : sA + s1 + (cp + s1) + a = cμ + (sc + 2 * q) + cp + x)
    (hb : s2 + (cp + s2) + b = cμ + (sc + 2 * q) + cp + x)
    (hc : sT + q + (cp + q) + c = cμ + (sc + 2 * q) + cp + x) (k : Fin N) (j : Fin m) :
    |(∑ l, center sc q cI p k l * S l j) - lam j * ((ElO k : ℝ) / dE * S k j)| +
        lam j * (((EhI k : ℝ) / dE - (ElO k : ℝ) / dE) * |S k j|) +
        ∑ r, rowWeight s1 s2 sA sT q eA eR p W1 W2 r k *
          ∑ l, colWeight s1 s2 q p W1 W2 r l * |S l j| =
      (residueEntry x dE (residueCenter dE cμ (sc + 2 * q) T Cn p ElO Lam)
        (residueWidth (sc + 2 * q) Cn ElO EhI Lam)
        (residueEnvelope a b c eA eR p W1 W2 IM IA IL) k j : ℝ) /
        (dE * 2 ^ (cμ + (sc + 2 * q) + cp + x)) := by
  obtain ⟨c0, c1, c2⟩ := h.sum_colWeight_mul_abs j
  have hd : (0 : ℝ) < dE := by exact_mod_cast hdE
  have hcen : |(∑ l, center sc q cI p k l * S l j) - lam j * ((ElO k : ℝ) / dE * S k j)| =
      (residueCenter dE cμ (sc + 2 * q) T Cn p ElO Lam k j : ℝ) /
        (dE * 2 ^ (cμ + (sc + 2 * q) + cp)) := by
    have e : (∑ l, center sc q cI p k l * S l j) - lam j * ((ElO k : ℝ) / dE * S k j) =
        (((((dE * 2 ^ cμ * 2 ^ p k : ℕ) : ℤ) * T k j -
          ((Lam j * ElO k * 2 ^ (sc + 2 * q) : ℕ) : ℤ) * Cn k j : ℤ)) : ℝ) /
          (dE * 2 ^ (cμ + (sc + 2 * q) + cp)) := by
      rw [h.sum_center_mul k j, h.eigenvalue j, h.coeff k j]
      push_cast
      rw [pow_add (2 : ℝ) (cμ + (sc + 2 * q)) cp, pow_add (2 : ℝ) cμ (sc + 2 * q),
        pow_add (2 : ℝ) (sc + 2 * q) cp]
      field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < dE * 2 ^ _), ← Int.cast_abs,
      residueCenter, Nat.cast_natAbs]
  have hwid : lam j * (((EhI k : ℝ) / dE - (ElO k : ℝ) / dE) * |S k j|) =
      (residueWidth (sc + 2 * q) Cn ElO EhI Lam k j : ℝ) /
        (dE * 2 ^ (cμ + (sc + 2 * q) + cp)) := by
    rw [h.eigenvalue j, h.coeff k j, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ cp),
      residueWidth]
    push_cast [Nat.cast_sub (hle k), Nat.cast_natAbs]
    rw [pow_add (2 : ℝ) (cμ + (sc + 2 * q)) cp, pow_add (2 : ℝ) cμ (sc + 2 * q)]
    field_simp
  have e2 : (eA : ℝ) / 2 ^ sA * ((W1 k : ℝ) / 2 ^ s1) * ((IM j : ℝ) / 2 ^ (cp + s1)) =
      (eA : ℝ) * W1 k * IM j * 2 ^ a / 2 ^ (cμ + (sc + 2 * q) + cp + x) :=
    (div_mul_div_mul_div _ _ _ _ _ _).trans (div_two_pow_eq _ ha)
  have e3 : (eR : ℝ) * ((W2 k : ℝ) / 2 ^ s2) * ((IA j : ℝ) / 2 ^ (cp + s2)) =
      (eR : ℝ) * W2 k * IA j * 2 ^ b / 2 ^ (cμ + (sc + 2 * q) + cp + x) :=
    (mul_div_mul_div _ _ _ _ _).trans (div_two_pow_eq _ hb)
  have e4 : 1 / 2 ^ sT * (((2 ^ p k : ℕ) : ℝ) / 2 ^ q) * ((IL j : ℝ) / 2 ^ (cp + q)) =
      ((2 ^ p k : ℕ) : ℝ) * IL j * 2 ^ c / 2 ^ (cμ + (sc + 2 * q) + cp + x) := by
    rw [div_mul_div_mul_div, one_mul]
    exact div_two_pow_eq _ hc
  rw [hcen, hwid, Fin.sum_univ_three, c0, c1, c2]
  simp only [rowWeight]
  rw [e2, e3, e4, residueEntry, residueEnvelope]
  push_cast
  rw [pow_add (2 : ℝ) (cμ + (sc + 2 * q) + cp) x]
  field_simp

/-- The residual test from entries over a fixed denominator: if every entry bound is
`E k j / (dE · 2 ^ G)`, the column sums `residueColumn` are at most `SP`, and
`ρd² · residueSum m (s + cμ) SP Lam ≤ ρn² · dE · 2 ^ (2 G + Y + 2 s)`, the residual test of the
columns is at most `(ρn / ρd)²`. The reciprocals of the lower energies and of the eigenvalues
are bounded by `ceilInv`. -/
theorem residue_sum_le_of_entries
    (h : Tables N m P S lam sc q cp s1 s2 cμ sA sT eA eR cI p W1 W2 Cn T Lam IM IA IL)
    {e : Fin N → ℝ} {ElO EhI : ℕ → ℕ} {dE : ℕ} (hdE : 0 < dE) (hElO : ∀ k : Fin N, 0 < ElO k)
    (hlo : ∀ k : Fin N, (ElO k : ℝ) / dE ≤ e k) (hhi : ∀ k : Fin N, e k ≤ (EhI k : ℝ) / dE)
    {E : ℕ → ℕ → ℕ} {SP : ℕ → ℕ} {G Y s ρn ρd : ℕ} (hρd : 0 < ρd)
    (hent : ∀ (k : Fin N) (j : Fin m),
      |(∑ l, center sc q cI p k l * S l j) - lam j * ((ElO k : ℝ) / dE * S k j)| +
        lam j * (((EhI k : ℝ) / dE - (ElO k : ℝ) / dE) * |S k j|) +
        ∑ r, rowWeight s1 s2 sA sT q eA eR p W1 W2 r k *
          ∑ l, colWeight s1 s2 q p W1 W2 r l * |S l j| = (E k j : ℝ) / (dE * 2 ^ G))
    (hcol : ∀ j : Fin m, residueColumn N Y E ElO j ≤ SP j)
    (hcheck : ρd ^ 2 * residueSum m (s + cμ) SP Lam ≤ ρn ^ 2 * (dE * 2 ^ (2 * G + Y + 2 * s))) :
    ∑ j, (∑ k, ((∑ l, P k l * S l j) - lam j * (e k * S k j)) ^ 2 / e k) / lam j ^ 2 ≤
      ((ρn : ℝ) / ρd) ^ 2 := by
  have hd : (0 : ℝ) < dE := by exact_mod_cast hdE
  have hlo0 : ∀ k : Fin N, (0 : ℝ) < (ElO k : ℝ) / dE := fun k ↦
    div_pos (by exact_mod_cast hElO k) hd
  refine (sum_sq_residual_div_le h.envelope S h.eigenvalue_real_pos hlo0 hlo hhi).trans ?_
  have hcolumn : ∀ j : Fin m,
      (∑ k : Fin N, (|(∑ l, center sc q cI p k l * S l j) - lam j * ((ElO k : ℝ) / dE * S k j)| +
        lam j * (((EhI k : ℝ) / dE - (ElO k : ℝ) / dE) * |S k j|) +
        ∑ r, rowWeight s1 s2 sA sT q eA eR p W1 W2 r k *
          ∑ l, colWeight s1 s2 q p W1 W2 r l * |S l j|) ^ 2 / ((ElO k : ℝ) / dE)) / lam j ^ 2 ≤
      (SP j : ℝ) * (ceilInv (s + cμ) (Lam j) : ℝ) ^ 2 / (dE * 2 ^ (2 * G + Y + 2 * s)) := by
    intro j
    have hLj : (0 : ℝ) < Lam j := by exact_mod_cast h.eigenvalue_pos j
    have hj := two_pow_div_le_ceilInv (s := s) (c := cμ) (h.eigenvalue_pos j)
    have hsumk : ∑ k : Fin N, (|(∑ l, center sc q cI p k l * S l j) -
          lam j * ((ElO k : ℝ) / dE * S k j)| +
        lam j * (((EhI k : ℝ) / dE - (ElO k : ℝ) / dE) * |S k j|) +
        ∑ r, rowWeight s1 s2 sA sT q eA eR p W1 W2 r k *
          ∑ l, colWeight s1 s2 q p W1 W2 r l * |S l j|) ^ 2 / ((ElO k : ℝ) / dE) ≤
        (SP j : ℝ) / (dE * 2 ^ (2 * G + Y)) := by
      have hterm : ∀ k : Fin N, ((E k j : ℝ) / (dE * 2 ^ G)) ^ 2 / ((ElO k : ℝ) / dE) ≤
          (E k j : ℝ) ^ 2 * (ceilInv Y (ElO k) : ℝ) / (dE * 2 ^ (2 * G + Y)) := by
        intro k
        have hk := inv_le_ceilInv (s := Y) (hElO k)
        have hEl : (0 : ℝ) < ElO k := by exact_mod_cast hElO k
        calc ((E k j : ℝ) / (dE * 2 ^ G)) ^ 2 / ((ElO k : ℝ) / dE)
            = (E k j : ℝ) ^ 2 / (dE * 2 ^ (2 * G)) * (1 / (ElO k : ℝ)) := by
              rw [pow_mul' (2 : ℝ) 2 G]
              field_simp
          _ ≤ (E k j : ℝ) ^ 2 / (dE * 2 ^ (2 * G)) * ((ceilInv Y (ElO k) : ℝ) / 2 ^ Y) := by
              gcongr
          _ = _ := by
              rw [pow_add (2 : ℝ) (2 * G) Y]
              field_simp
      have hcast : ((residueColumn N Y E ElO j : ℕ) : ℝ) =
          ∑ k : Fin N, (E k j : ℝ) ^ 2 * (ceilInv Y (ElO k) : ℝ) := by
        simp only [residueColumn, natSum_eq_sum, Finset.sum_range]
        push_cast
        rfl
      calc _ = ∑ k : Fin N, ((E k j : ℝ) / (dE * 2 ^ G)) ^ 2 / ((ElO k : ℝ) / dE) :=
            sum_congr rfl fun k _ ↦ by rw [hent k j]
        _ ≤ ∑ k : Fin N, (E k j : ℝ) ^ 2 * (ceilInv Y (ElO k) : ℝ) / (dE * 2 ^ (2 * G + Y)) :=
            sum_le_sum fun k _ ↦ hterm k
        _ = (residueColumn N Y E ElO j : ℝ) / (dE * 2 ^ (2 * G + Y)) := by
            rw [hcast, sum_div]
        _ ≤ (SP j : ℝ) / (dE * 2 ^ (2 * G + Y)) := by
            have := (Nat.cast_le (α := ℝ)).mpr (hcol j)
            gcongr
    calc _ ≤ (SP j : ℝ) / (dE * 2 ^ (2 * G + Y)) / lam j ^ 2 :=
          div_le_div_of_nonneg_right hsumk (sq_nonneg _)
      _ = (SP j : ℝ) / (dE * 2 ^ (2 * G + Y)) * (2 ^ cμ / (Lam j : ℝ)) ^ 2 := by
          rw [h.eigenvalue j]
          field_simp
      _ ≤ (SP j : ℝ) / (dE * 2 ^ (2 * G + Y)) * ((ceilInv (s + cμ) (Lam j) : ℝ) / 2 ^ s) ^ 2 := by
          gcongr
      _ = _ := by
          rw [pow_add (2 : ℝ) (2 * G + Y) (2 * s), pow_mul' (2 : ℝ) 2 s]
          field_simp
  have hcast : ((residueSum m (s + cμ) SP Lam : ℕ) : ℝ) =
      ∑ j : Fin m, (SP j : ℝ) * (ceilInv (s + cμ) (Lam j) : ℝ) ^ 2 := by
    simp only [residueSum, natSum_eq_sum, Finset.sum_range]
    push_cast
    rfl
  calc _ ≤ ∑ j : Fin m, (SP j : ℝ) * (ceilInv (s + cμ) (Lam j) : ℝ) ^ 2 /
        (dE * 2 ^ (2 * G + Y + 2 * s)) := sum_le_sum fun j _ ↦ hcolumn j
    _ = (residueSum m (s + cμ) SP Lam : ℝ) / (dE * 2 ^ (2 * G + Y + 2 * s)) := by
        rw [hcast, sum_div]
    _ ≤ ((ρn : ℝ) / ρd) ^ 2 := by
        have hc := (Nat.cast_le (α := ℝ)).mpr hcheck
        push_cast at hc
        have hρ : (0 : ℝ) < ρd := by exact_mod_cast hρd
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

/-- **The residual test from integer checks.** Let the tables satisfy `Tables`, let the
energies `e k` lie between `ElO k / dE` and `EhI k / dE` with `ElO k > 0` and `dE > 0`, let
`0 < ρd`, and let the exponents move the terms of an entry to one grid. If the sum of every
column is at most `SP j`,

`residueColumn N Y (residueEntry …) ElO j ≤ SP j`,

and `ρd² · residueSum m (s + cμ) SP Lam ≤ ρn² · dE · 2 ^ (…)`, inequalities between natural
numbers, then
`∑ⱼ (∑ₖ ((P S) k j - lam j · e k · S k j)² / e k) / lam j² ≤ (ρn / ρd)²`. This is the second sum
of (4.76). The proof is `sum_sq_residual_div_le` with `residue_entry_eq`. -/
theorem residue_sum_le
    (h : Tables N m P S lam sc q cp s1 s2 cμ sA sT eA eR cI p W1 W2 Cn T Lam IM IA IL)
    {e : Fin N → ℝ} {ElO EhI : ℕ → ℕ} {dE : ℕ} (hdE : 0 < dE) (hElO : ∀ k : Fin N, 0 < ElO k)
    (hlo : ∀ k : Fin N, (ElO k : ℝ) / dE ≤ e k) (hhi : ∀ k : Fin N, e k ≤ (EhI k : ℝ) / dE)
    {x a b c Y s ρn ρd : ℕ} {SP : ℕ → ℕ}
    (ha : sA + s1 + (cp + s1) + a = cμ + (sc + 2 * q) + cp + x)
    (hb : s2 + (cp + s2) + b = cμ + (sc + 2 * q) + cp + x)
    (hc : sT + q + (cp + q) + c = cμ + (sc + 2 * q) + cp + x) (hρd : 0 < ρd)
    (hcol : ∀ j : Fin m, residueColumn N Y
      (residueEntry x dE (residueCenter dE cμ (sc + 2 * q) T Cn p ElO Lam)
        (residueWidth (sc + 2 * q) Cn ElO EhI Lam)
        (residueEnvelope a b c eA eR p W1 W2 IM IA IL)) ElO j ≤ SP j)
    (hcheck : ρd ^ 2 * residueSum m (s + cμ) SP Lam ≤
      ρn ^ 2 * (dE * 2 ^ (2 * (cμ + (sc + 2 * q) + cp + x) + Y + 2 * s))) :
    ∑ j, (∑ k, ((∑ l, P k l * S l j) - lam j * (e k * S k j)) ^ 2 / e k) / lam j ^ 2 ≤
      ((ρn : ℝ) / ρd) ^ 2 := by
  have hd : (0 : ℝ) < dE := by exact_mod_cast hdE
  have hle : ∀ k : Fin N, ElO k ≤ EhI k := fun k ↦ by
    have := (hlo k).trans (hhi k)
    rw [div_le_div_iff_of_pos_right hd] at this
    exact_mod_cast this
  exact h.residue_sum_le_of_entries hdE hElO hlo hhi hρd
    (fun k j ↦ h.residue_entry_eq hdE hle ha hb hc k j) hcol hcheck

end Tables

end NavierStokes.Nonuniqueness.Exact.Ball.Capture
