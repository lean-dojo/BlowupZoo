/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.MassCross
public import NavierStokes.Nonuniqueness.Exact.OddFields.MassFamilyPrograms
public import NavierStokes.Nonuniqueness.Exact.OddFields.StageSound
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionTables
public import Upstream.SymLean.Numerics.StoredMultiple

/-!
# One mass pairing of a family of stored odd fields, from rounded rows and their row sums

## Motivation

The tests of (4.78), (4.82), (4.87) and of `Θ_s^v` of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, pp. 43-44 and p. 46) use single mass pairings `∫ ⟨v_i, v_j⟩` of stored odd
fields: the 25 odd inverse fields with each other and with the eigenfunction, the trial of
(4.87) with the eigenfunction. The kernel checks integer row sums of rounded rows. What does a
row sum say about one pairing, for every family of stored odd fields, and how is a family
enlarged by one field?

## The idea

Let `n` stored odd fields with 300 by 150 modes have one scale `s`, and let rounded first-stage
rows `X` on the grid `2⁻⁵²` be within `δ_j` of the six tables of the field `j` at every node of
the mass rule. Then for every pair

`|∫ ⟨v_i, v_j⟩ - 4π s³ · crossFactor · R_ij| ≤ 4π s³ · E`,

where `R_ij` is the integer row sum `rowSumOf` of the pair, `crossFactor = π / (606 · 2⁶⁵ ·
2¹⁹³ (2⁵²)²)` and `E` is small if the diagonal row sums `R_ii`, `R_jj` are bounded. A row sum is
within `76 · 2²⁷²` of `2²⁷²` times the sum of the stored values of the 76 checked batches, so the
factor in front of a stored unit is `π / (606 · 2⁹⁰)`.

A family with one more field at the end (`Fin.snoc`) has the rows `snocRow n X Y`, and its node
errors are those of the first `n` fields and of the new one. A single field whose data rows
pass the check of the sum of their absolute numerators has the node error
`partNodeErrorOf (2¹⁰ S / 2^D)`.

## Main results

* `snocRow_of_lt`, `snocRow_of_le` (all rows, all indices): the rows of a family with one more
  field.
* `abs_massNodeValue_sub_roundedPartV_snoc_le` (all families, all new fields, all rows on one
  grid): the node errors of a family with one more field.
* `abs_massNodeValue_sub_roundedPartV_le_of_stageAbsSumCheck` (all stored odd fields with data
  rows, all grids, widths, bounds and sound literals): the node error of one field from a
  passing check of the sum of its absolute numerators.
* `abs_rowSumOf_sub_storedGramOf_le` (all families, all stored values that pass the 76 checks
  `massCheckOf`): every row sum against the stored matrix.
* `crossFactor`, `crossMatrixTerm`, `crossFactor_mul_two_pow`,
  `le_crossFactor_mul_two_pow_and_le`, `crossFactor_mul_le`, `abs_crossFactor_mul_le`: the
  factor of a row sum, and the factor of a stored unit from both sides.
* `crossS`, `sum_massOmega_le_sq`: the 304 weights of the mass rule add up to at most `17.78²`.
* `abs_integral_inner_sub_rowSumOf_le` (all families of one positive scale, all rows on the
  grid `2⁻⁵²` with node errors `δ`, all pairs, all bounds that meet the hypotheses): one pairing
  from both sides, with the row sum.

## Relations

Uses `abs_integral_inner_sub_rowGramOf_le`, `sum_parts_sq`,
`FiniteRank.sum_massOmega_div_mul_rowGramOf_eq` (`MassCross.lean`),
`abs_massNodeValue_sub_roundedPartV_le_of_sum`,
`sum_sum_abs_signedSlot_stageData_div_le_of_stageAbsSumCheck`, `roundedPartV_congr`
(`StageSound.lean`), `snocRow`, `massCheckOf` (`MassFamilyPrograms.lean`), the general
`FiniteRank.abs_rowSumOf_sub_le` (`Exact/Trial/MassFinal.lean`), Mathlib's `Fin.snoc`, level 8's
`sum_massOmega_eq` and `wordsSound_trigTableLiteral606`.

`ExactCert/OddFields/CrossFinal.lean` applies these statements to the 25 odd inverse fields with
the eigenfunction (`crossField`, `crossRow`), and `ExactCert/OddFields/AuxiliaryMassFinal.lean` to
the trial of (4.87) with the eigenfunction. `ExactCert/OddFields/CoefficientSums.lean` takes the
node errors of the eigenfunction and of the trial from the statement for one field.
`ExactCert/OddMatrix/MassEnclosure.lean` uses the factors for the enclosure of `H`.

## What stays open

The grid `2⁻⁵²`, the rule 606 and the 150 columns are fixed, as in the programs. The names
`crossFactor`, `crossMatrixTerm`, `crossS` are older than this module: they were written for the
pairings with the eigenfunction and hold for every family.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open MeasureTheory CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenMass (sum_massOmega_eq)
open NavierStokes.SpectralProfile (trigTableLiteral606)
open NavierStokes.SpectralProfile.Eigenpair (CandidateCoefficients)
open scoped RealInnerProductSpace

/-! ### A family with one more field -/

/-- The row of a field `j < n` of a family with one more field is the row `X j c a` of the
first `n` fields, for all rows, components and `β` rows: the condition of `snocRow` is true. -/
theorem snocRow_of_lt {n j : ℕ} (hj : j < n) (X : ℕ → ℕ → ℕ → ℕ) (Y : ℕ → ℕ → ℕ) (c a : ℕ) :
    snocRow n X Y j c a = X j c a := by
  have h : Nat.blt j n = true := Nat.blt_eq.mpr hj
  rw [snocRow, h, Bool.cond_true]

/-- The row of a field `j ≥ n` of a family with one more field is the row `Y c a` of the new
field, for all rows, components and `β` rows: the condition of `snocRow` is false. -/
theorem snocRow_of_le {n j : ℕ} (hj : n ≤ j) (X : ℕ → ℕ → ℕ → ℕ) (Y : ℕ → ℕ → ℕ) (c a : ℕ) :
    snocRow n X Y j c a = Y c a := by
  have h : Nat.blt j n = false :=
    Bool.eq_false_iff.mpr fun h' ↦ absurd (Nat.blt_eq.mp h') (Nat.not_lt.mpr hj)
  rw [snocRow, h, Bool.cond_false]

/-- **The node errors of a family with one more field.** Let the six tables of each of `n`
stored odd fields `F j` at the nodes of the mass rule be within `δ j` of the node values of
rounded rows `X` on the grid `2^-g`, and the tables of one more field `G` within `δ'` of the
node values of the rows of the field `j'` of rows `X'`. Then the tables of the family
`Fin.snoc F G` are within `Fin.snoc δ δ'` of the node values of the rows `snocRow n X (X' j')`,
for every field, table and node. The last field reads the rows `X' j'` and every other field
its rows `X` (`snocRow_of_le`, `snocRow_of_lt`, `roundedPartV_congr`). -/
theorem abs_massNodeValue_sub_roundedPartV_snoc_le {n n' g : ℕ}
    {F : Fin n → CandidateCoefficients 300 150} {G : CandidateCoefficients 300 150}
    {X X' : ℕ → ℕ → ℕ → ℕ} {j' : Fin n'} {δ : Fin n → ℝ} {δ' : ℝ}
    (hF : ∀ (j : Fin n) (p : Fin 2 × Fin 3) (a : Fin 304) (b : Fin 613),
      |(F j).massNodeValue p a b - roundedPartV g X j p a b| ≤ δ j)
    (hG : ∀ (p : Fin 2 × Fin 3) (a : Fin 304) (b : Fin 613),
      |G.massNodeValue p a b - roundedPartV g X' j' p a b| ≤ δ')
    (j : Fin (n + 1)) (p : Fin 2 × Fin 3) (a : Fin 304) (b : Fin 613) :
    |(Fin.snoc (α := fun _ ↦ CandidateCoefficients 300 150) F G j).massNodeValue p a b -
        roundedPartV g (snocRow n X (X' j')) j p a b| ≤ Fin.snoc (α := fun _ ↦ ℝ) δ δ' j := by
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.snoc_last,
      roundedPartV_congr (X := snocRow n X (X' j')) (j := Fin.last n) (X' := X') (j' := j') g
        (fun c a ↦ snocRow_of_le (Fin.val_last n).ge X (X' j') c a) p a b]
    exact hG p a b
  | cast k =>
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc,
      roundedPartV_congr (X := snocRow n X (X' j')) (j := Fin.castSucc k) (X' := X) (j' := k) g
        (fun c a ↦ snocRow_of_lt (lt_of_eq_of_lt (Fin.val_castSucc k) k.isLt) X (X' j') c a)
        p a b]
    exact hF k p a b

/-- **The node error of one stored odd field from the sum of its absolute numerators.** For a
field with data rows `FieldRows` on the grid `2^-D` in slots of width `w = r + 127`,
`1 ≤ r ≤ D`, with a numerator bound `d` that meets the two fit conditions, a literal of sound
words, and rows that pass `stageAbsSumCheck w S`: every table `p` at every node `(a, b)` of the
mass rule is within `partNodeErrorOf (2¹⁰ S / 2^D) (D - r)` of the node value of the rows
`rowStage`, for the field as a family of one field. It is
`abs_massNodeValue_sub_roundedPartV_le_of_sum` with the bound of the sums from the check
(`sum_sum_abs_signedSlot_stageData_div_le_of_stageAbsSumCheck`). -/
theorem abs_massNodeValue_sub_roundedPartV_le_of_stageAbsSumCheck
    {B : CandidateCoefficients 300 150} {D w r d S : ℕ} {rad sw : ℕ → ℕ}
    (hB : FieldRows B D w d rad sw) {lit : ℕ} (hlit : WordsSound 606 lit) (hr : 1 ≤ r)
    (hrw : r + 127 = w) (hrD : r ≤ D)
    (h₁ : 2 * 600 * ((4 * 300 + 10) * 2 ^ 52) * d < 2 ^ w)
    (h₂ : 600 * ((4 * 300 + 10) * 2 ^ 52) * d < 2 ^ (r + 125))
    (hS : stageAbsSumCheck w S rad sw = true) (p : Fin 2 × Fin 3) (a : Fin 304)
    (b : Fin 613) :
    |B.massNodeValue p a b -
        roundedPartV (D - r) (rowStage w r lit (fun _ ↦ rad) (fun _ ↦ sw))
          (⟨0, Nat.one_pos⟩ : Fin 1) p a b| ≤
      partNodeErrorOf (2 ^ 10 * (S : ℝ) / 2 ^ D) (D - r) :=
  abs_massNodeValue_sub_roundedPartV_le_of_sum (F := fun _ : Fin 1 ↦ B) (rad := fun _ ↦ rad)
    (sw := fun _ ↦ sw) (fun _ ↦ hB) hlit hr hrw hrD h₁ h₂ ⟨0, Nat.one_pos⟩
    (fun c ↦ sum_sum_abs_signedSlot_stageData_div_le_of_stageAbsSumCheck hS D c) p a b

/-! ### The row sums against the stored values -/

/-- **The row sums of a family against its stored values.** If every one of the 76 batches of a
family of `n` fields with the rows `X` passes its check `massCheckOf` with the stored values
`sums t`, every row sum is within `76 · 2²⁷²` of `2²⁷²` times the stored matrix
`storedGramOf n sums`, for all `i, j < n`. The check is the hypothesis of the general
`FiniteRank.abs_rowSumOf_sub_le` by definition. -/
theorem abs_rowSumOf_sub_storedGramOf_le {n : ℕ} {X : ℕ → ℕ → ℕ → ℕ} {sums : ℕ → ℕ}
    (h : ∀ t < 76, massCheckOf n X t (sums t) = true) {i j : ℕ} (hi : i < n) (hj : j < n) :
    |rowSumOf trigTableLiteral606 X massCol i j - 2 ^ 272 * storedGramOf n sums i j| ≤
      76 * 2 ^ 272 :=
  abs_rowSumOf_sub_le h hi hj

/-! ### The factor of a row sum -/

/-- The factor of a row sum in a node Gram number: `π / (606 · 2⁶⁵ · 2¹⁹³ (2⁵²)²)`, for rounded
rows on the grid `2⁻⁵²`. -/
def crossFactor : ℝ := Real.pi / (606 * 2 ^ 65 * (2 ^ 193 * (2 ^ 52) ^ 2))

/-- The rounding of the integer matrices in the bound of a pairing, for a bound `S²` of the sum
of the row weights: `S² / (2¹⁹³ (2⁵²)²) · 3 · 2⁸ (150 · 2⁶⁶)²`. -/
def crossMatrixTerm (S : ℝ) : ℝ :=
  S ^ 2 / (2 ^ 193 * (2 ^ 52) ^ 2) * (3 * (2 ^ 8 * (150 * 2 ^ 66) ^ 2))

/-- The factor of a row sum is not negative. -/
theorem crossFactor_nonneg : 0 ≤ crossFactor := by
  rw [crossFactor]
  positivity

-- `ring` evaluates the closed power `2^272`
set_option exponentiation.threshold 400 in
/-- The factor of a row sum times `2²⁷²`, the unit of the stored values: `π / (606 · 2⁹⁰)`. -/
theorem crossFactor_mul_two_pow (X : ℝ) :
    crossFactor * (2 ^ 272 * X) = Real.pi / (606 * 2 ^ 90) * X := by
  rw [crossFactor]
  ring

/-- For `X ≥ 0`, the factor of a row sum times `2²⁷² X` is between `3.141592 / (606 · 2⁹⁰) · X`
and `3.141593 / (606 · 2⁹⁰) · X`: the two bounds of `π` with six digits. -/
theorem le_crossFactor_mul_two_pow_and_le {X : ℝ} (hX : 0 ≤ X) :
    3.141592 / (606 * 2 ^ 90) * X ≤ crossFactor * (2 ^ 272 * X) ∧
      crossFactor * (2 ^ 272 * X) ≤ 3.141593 / (606 * 2 ^ 90) * X := by
  rw [crossFactor_mul_two_pow]
  exact ⟨mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right Real.pi_gt_d6.le (by positivity)) hX,
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right Real.pi_lt_d6.le (by positivity)) hX⟩

/-- For a real number `x ≤ 2²⁷² X` with `X ≥ 0`, `crossFactor · x ≤ 3.141593 / (606 · 2⁹⁰) · X`. -/
theorem crossFactor_mul_le {x X : ℝ} (hx : x ≤ 2 ^ 272 * X) (hX : 0 ≤ X) :
    crossFactor * x ≤ 3.141593 / (606 * 2 ^ 90) * X :=
  (mul_le_mul_of_nonneg_left hx crossFactor_nonneg).trans (le_crossFactor_mul_two_pow_and_le hX).2

/-- For a real number with `|x| ≤ 2²⁷² X`, `|crossFactor · x| ≤ 3.141593 / (606 · 2⁹⁰) · X`. -/
theorem abs_crossFactor_mul_le {x X : ℝ} (hx : |x| ≤ 2 ^ 272 * X) :
    |crossFactor * x| ≤ 3.141593 / (606 * 2 ^ 90) * X := by
  have hX : 0 ≤ X :=
    (mul_nonneg_iff_of_pos_left (pow_pos (by norm_num : (0 : ℝ) < 2) 272)).mp
      ((abs_nonneg x).trans hx)
  rw [abs_mul, abs_of_nonneg crossFactor_nonneg]
  exact crossFactor_mul_le hx hX

/-- A number `S` with `∑ₐ Ωₐ ≤ S²` for the 304 weights `Ω` of the mass rule: `17.78`. -/
def crossS : ℝ := 1778 / 100

/-- The 304 weights of the mass rule add up to at most `crossS² = 17.78²`: the sum is
`π / (606 · 2⁶⁵) · 2246954853215722011966704`, about `315.7`. -/
theorem sum_massOmega_le_sq : ∑ a : Fin 304, massOmega trigTableLiteral606 a ≤ crossS ^ 2 := by
  rw [sum_massOmega_eq]
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right Real.pi_lt_d6.le (by positivity)) (by norm_num)).trans
    (by norm_num [crossS])

/-! ### One pairing from both sides -/

/-- **One mass pairing of a family of stored odd fields from both sides, with the row sum.**
Let `n` stored odd fields with 300 by 150 modes have one scale `s > 0`, and let the six tables
of the field `j` at the nodes of the mass rule be within `δ j ≥ 0` of the node values of rounded
rows `X` on the grid `2⁻⁵²`. For a pair `i`, `j` and numbers `Bᵢ, Bⱼ, S ≥ 0` with `∑ₐ Ωₐ ≤ S²` for
the weights `Ω` of the mass rule and `crossFactor · R_ii + crossMatrixTerm S ≤ Bᵢ²`, the same
for `j`, where `R` is the row sum `rowSumOf` of the rows `X`,

`|∫ ⟨v_i, v_j⟩ - 4π s³ · crossFactor · R_ij| ≤ 4π s³ (2⁻⁴⁰ Bᵢ Bⱼ + S (Δᵢ Bⱼ + Δⱼ Bᵢ) + S² Δᵢ Δⱼ +
crossMatrixTerm S)` with `Δ = 49/20 · δ`. It is `abs_integral_inner_sub_rowGramOf_le` on the grid
`2⁻⁵²` with the row sums in the place of the row-weighted sums
(`FiniteRank.sum_massOmega_div_mul_rowGramOf_eq`); the six squares of a node error add up to
`6 δ² ≤ (49/20 · δ)²` (`sum_parts_sq`). -/
theorem abs_integral_inner_sub_rowSumOf_le {n : ℕ} {F : Fin n → CandidateCoefficients 300 150}
    {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s) (X : ℕ → ℕ → ℕ → ℕ) {δ : Fin n → ℝ}
    (hδ0 : ∀ j, 0 ≤ δ j)
    (hδ : ∀ (j : Fin n) (p : Fin 2 × Fin 3) (a : Fin 304) (b : Fin 613),
      |(F j).massNodeValue p a b - roundedPartV 52 X j p a b| ≤ δ j)
    (i j : Fin n) {Bi Bj S : ℝ} (hBi : 0 ≤ Bi) (hBj : 0 ≤ Bj) (hS : 0 ≤ S)
    (hNi : crossFactor * (rowSumOf trigTableLiteral606 X massCol i i : ℝ) +
      crossMatrixTerm S ≤ Bi ^ 2)
    (hNj : crossFactor * (rowSumOf trigTableLiteral606 X massCol j j : ℝ) +
      crossMatrixTerm S ≤ Bj ^ 2)
    (hSum : ∑ a : Fin 304, massOmega trigTableLiteral606 a ≤ S ^ 2) :
    |(∫ x, ⟪(F i).cartesianVelocity x, (F j).cartesianVelocity x⟫) -
        4 * Real.pi * s ^ 3 *
          (crossFactor * (rowSumOf trigTableLiteral606 X massCol i j : ℝ))| ≤
      4 * Real.pi * s ^ 3 * (1 / 2 ^ 40 * (Bi * Bj) +
        S * (49 / 20 * δ i * Bj + 49 / 20 * δ j * Bi) +
        S ^ 2 * (49 / 20 * δ i * (49 / 20 * δ j)) + crossMatrixTerm S) := by
  have hT : (∑ a : Fin 304, massOmega trigTableLiteral606 a) / (2 ^ 193 * (2 ^ 52) ^ 2) *
      (3 * (2 ^ 8 * (150 * 2 ^ 66) ^ 2)) ≤ crossMatrixTerm S := by
    rw [crossMatrixTerm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hSum (by positivity))
      (by positivity)
  have hG : ∀ u v : ℕ, ∑ a : Fin 304,
      massOmega trigTableLiteral606 a / (2 ^ 193 * (2 ^ 52) ^ 2) *
        (rowGramOf (fun j k ↦ X j k a) massCol u v : ℝ) =
      crossFactor * (rowSumOf trigTableLiteral606 X massCol u v : ℝ) := fun u v ↦ by
    rw [crossFactor]
    exact sum_massOmega_div_mul_rowGramOf_eq _ _ _ _ u v
  -- the six squares of a node error
  have hsq : ∀ k : Fin n, ∑ _p : Fin 2 × Fin 3, δ k ^ 2 ≤ (49 / 20 * δ k) ^ 2 := fun k ↦ by
    rw [sum_parts_sq]
    nlinarith [sq_nonneg (δ k)]
  have hpos : (0 : ℝ) ≤ 4 * Real.pi * s ^ 3 :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (pow_nonneg hs.le 3)
  have h := abs_integral_inner_sub_rowGramOf_le (F := F) hs hF (g := 52) X (fun k _ ↦ δ k)
    (fun k p a b ↦ hδ k p a b) wordsSound_trigTableLiteral606 i j (Δi := 49 / 20 * δ i)
    (Δj := 49 / 20 * δ j) hBi hBj (mul_nonneg (by norm_num) (hδ0 i))
    (mul_nonneg (by norm_num) (hδ0 j)) hS
    ((add_le_add (hG i i).le hT).trans hNi) ((add_le_add (hG j j).le hT).trans hNj)
    (hsq i) (hsq j) hSum
  rw [hG] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hT) hpos)

end NavierStokes.Nonuniqueness.Exact.OddFields
