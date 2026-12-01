/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.MassRows
public import NavierStokes.Nonuniqueness.Exact.Trial.MassPrograms
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Fields
public import NavierStokes.Nonuniqueness.Exact.Candidates.InverseEven
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Final

/-!
# An upper matrix for the mass Gram matrix of the even inverse fields

## Motivation

(4.79) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) bounds
`‖G^U f‖_{L²}` by `4.29 ‖f‖_{L²}`. Remark 8 (p. 33) reduces it to two matrices, one above the
Gram matrix of the fields `q_j` and one above the Gram matrix of the 18 even inverse fields
`φ_j`. Which matrix is above the second one, and what does the kernel have to check for it?

## The idea

The mass `∫ |∑ⱼ cⱼ φⱼ|²` of every combination is at most a weighted sum over the `β` rows of
the mass rule of the forms of the integer row Gram matrices, plus the errors of the node values
(`integral_norm_sq_sum_smul_le_rowGramOf`). The row sums are cut into 76 batches. If every batch
passes its check against stored integers, the form of the summed row Gram matrices is at most
`2^r (cᵀ G c + 76 n |c|²)` with the stored matrix `G` (`rowSumOf_form_le`). The forms of
the row Gram matrices are nonnegative (`rowSumOf_form_nonneg`), so the factor `π` in front may
be replaced by a rational number above it. What is left is arithmetic with five numbers.

For the November fields this gives, for any stored values `sums` that pass the 76 checks, the
matrix `κ₁ G + κ₂ I`, with `G` the sum of the stored values and two rational numbers `κ₁`, `κ₂`
(`integral_norm_sq_sum_smul_phiEven_le`). The stored values are an argument here, so this module
does not depend on the 76 certificate modules.

## Main results

* `rowSumOf`, `storedGramOf`, `abs_rowSumOf_sub_le`, `rowSumOf_form_le` (scope: all `n`, all
  rows, all stored values that pass the 76 checks, all `r`): the summed row Gram matrix against
  the stored matrix. The last is the case `N = 76` of `form_le_of_abs_sub_stored_le` (all `n`,
  `r`, `N`, all integer matrices `R`, `S` with `|R - 2^r S| ≤ N 2^r` entry by entry), which the
  gradient rows use with `N = 302` (`Exact/Trial/GradRowSums.lean`).
* `sum_massOmega_div_mul_eq_of`, `sum_massOmega_mul_form_eq_rowSumOf` (all rows, all
  denominators): the row-weighted form as a multiple of the form of `rowSumOf`.
* `rowGramOf_form_nonneg`, `rowSumOf_form_nonneg` (all `n`, all rows).
* `dotProduct_smul_add_diagonal_mulVec` (all real square matrices): the form of `κ₁ A + κ₂ I`.
* `sum_fin_const_le`, `node_bound_arith` (all `n`; all real numbers with the stated signs): the
  arithmetic of a bound from node approximations. `Exact/Trial/GradFinal.lean` uses both, and
  the form of `κ₁ A + κ₂ I` above, for the gradient.
* `November.trialMassCheck_eq` (all batches `t`, all stored values `S`): the check of a batch in
  terms of the general programs.
* `November.integral_norm_sq_sum_smul_rawInverseEven_le` (one example, the 18 even inverse
  fields of the November data; all stored values that pass the checks): the mass of every
  combination of the stored fields `Φ_j`.
* `November.trialMassUpper`, `November.trialMassUpper_apply`,
  `November.integral_norm_sq_sum_smul_phiEven_le` (the same scope): the hypothesis `hV` of
  `November.even_amplification_le_of_upper` for `V = trialMassUpper sums`.

## Relations

The general lemmas are the twins of level 8's `abs_evenMassRowSum_sub_le`,
`sum_massOmega_div_mul_eq`, `sum_massOmega_mul_form_eq`, `massRowGram_form_nonneg`,
`evenMassRowSum_form_nonneg`, `evenMassRowSum_form_le` (`Profile/FiniteRank/MassBound.lean`,
`EvenMass/Final.lean`) with the rows, the number of fields and the grid as variables; the
instance is the twin of `integral_norm_sq_sum_smul_storedEvenField_le`. The rows and their bound
are `Exact.Interaction.fieldRows` and `coeffSum`; the words, the columns and the sum of the row
weights are level 8's (`wordsSound_trigTableLiteral606`, `EvenMass.massCol_eq`,
`EvenMass.sum_massOmega_eq`). `ExactCert/TrialGram/MassFinal.lean` applies the last theorem to the
stored values of the 76 batches. `Exact/Trial/MassUpper.lean` replaces `trialMassUpper sums` by
the integer matrix `trialMassVz sums` on the grid `2⁻⁴⁰` above it, for the exact check of (4.79).
`Exact/Trial/GradFinal.lean` is the twin of this module for the gradient form.

## What stays open

The matrix above the Gram matrix of the `q_j` and the certificate `hcert` of
`November.even_amplification_le_of_upper` are not in this module. The first is `evenQUpper`
(`Exact/Forcing/EvenQBound.lean`). The second comes from a dense check that is a hypothesis of
`even_amplification_le_of_families` (`Exact/Trial/MassUpper.lean`) and is stated for the November
data in `ExactCert/TrialGram/Bound.lean`. The number `κ₂` is `1.37 · 10⁻³`: it comes from the
rounding of the first stage to the grid `2⁻⁴⁴` and from `η = 1/4096`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory PDE.Analysis CAS.Numerics Finset
open CAS.Analysis

variable {n : ℕ}

/-! ### The summed row Gram matrix and the stored matrix -/

/-- The row-weighted integer Gram matrix over the rows `1 ≤ a ≤ 303` of the mass rule, for rows
`X j k a`. Level 8's `evenMassRowSum` for any rows. -/
def rowSumOf (lit : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) (i j : ℕ) : ℤ :=
  ∑ a ∈ range 303, (massRowWeight lit (a + 1) : ℤ) *
    rowGramOf (fun j k ↦ X j k (a + 1)) Mcol i j

/-- The stored Gram matrix of `n` fields: the sum over the 76 batches of the signed slots of
width `128` of the stored values, slot `n i + j`. Level 8's `evenMassGram` for any stored
values. -/
def storedGramOf (n : ℕ) (sums : ℕ → ℕ) (i j : ℕ) : ℤ :=
  ∑ t ∈ range 76, signedSlot 128 (n * i + j) (sums t)

/-- **The summed row Gram matrix against the stored matrix.** If every one of the 76 batches
passes its check, every entry of the row-weighted Gram matrix is within `76 · 2^r` of `2^r`
times the stored matrix. Twin of `abs_evenMassRowSum_sub_le`. -/
theorem abs_rowSumOf_sub_le {r lit : ℕ} {X : ℕ → ℕ → ℕ → ℕ} {Mcol : ℕ → ℕ → ℕ}
    {sums : ℕ → ℕ}
    (h : ∀ t < 76, rowPartialCheckOf n r (fun m ↦ signedSlot 128 m (sums t))
      (rowPartialOf lit X Mcol (1 + 4 * t) (massRangeCount t)) = true)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    |rowSumOf lit X Mcol i j - 2 ^ r * storedGramOf n sums i j| ≤ 76 * 2 ^ r := by
  have hs := sum_range_303_eq_ranges (fun a ↦ (massRowWeight lit a : ℤ) *
    rowGramOf (fun j k ↦ X j k a) Mcol i j)
  rw [rowSumOf, hs, storedGramOf, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _t ∈ range 76, (2 : ℤ) ^ r := sum_le_sum fun t ht ↦ by
          rw [← rowPartialOf_eq_sum]
          exact abs_sub_le_of_rowPartialCheckOf (h t (mem_range.mp ht)) hi hj
    _ = 76 * 2 ^ r := by simp

/-- The row-weighted sums over the nodes `a ≥ 1`, for any denominator `K`. Level 8's
`sum_massOmega_div_mul_eq` is the case `K = 2^265`. -/
theorem sum_massOmega_div_mul_eq_of (lit : ℕ) (K : ℝ) (Q : ℕ → ℝ) :
    ∑ a : Fin 304, massOmega lit a / K * Q a =
      Real.pi / (606 * 2 ^ 65 * K) *
        ∑ a ∈ range 303, (massRowWeight lit (a + 1) : ℝ) * Q (a + 1) := by
  rw [Fin.sum_univ_succ, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun a ↦ Real.pi / (606 * 2 ^ 65 * K) *
      ((massRowWeight lit (a + 1) : ℝ) * Q (a + 1))) 303]
  have h0 : massOmega lit 0 = 0 := by simp [massOmega]
  rw [h0, zero_div, zero_mul, zero_add]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [massOmega, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
  ring

/-- **The row-weighted form of a combination** is a multiple of the form of the summed row Gram
matrix. Twin of `sum_massOmega_mul_form_eq`. -/
theorem sum_massOmega_mul_form_eq_rowSumOf (lit : ℕ) (K : ℝ) (X : ℕ → ℕ → ℕ → ℕ)
    (Mcol : ℕ → ℕ → ℕ) (c : Fin n → ℝ) :
    ∑ a : Fin 304, massOmega lit a / K * ∑ i, ∑ j, c i * c j *
        (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ) =
      Real.pi / (606 * 2 ^ 65 * K) * ∑ i, ∑ j, c i * c j * (rowSumOf lit X Mcol i j : ℝ) := by
  rw [sum_massOmega_div_mul_eq_of lit K (fun a ↦ ∑ i, ∑ j, c i * c j *
    (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ))]
  congr 1
  simp only [rowSumOf, Finset.mul_sum]
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun a _ ↦ by ring

/-! ### The forms are nonnegative -/

/-- The form of the integer row Gram matrix of any rows `R j k` is nonnegative: it is above a
sum of squares. Twin of `massRowGram_form_nonneg`. -/
theorem rowGramOf_form_nonneg (hconv : massConvBoundCheck = true) {Mcol : ℕ → ℕ → ℕ}
    (hcol : ∀ k < 3, ∀ l' < 150, Mcol k l' = massHatColumn k l') (R : ℕ → ℕ → ℕ)
    (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (rowGramOf R Mcol i j : ℝ) := by
  set E : ℕ → Fin n → Fin n → ℝ := fun k i j ↦
    (massEntry (massSpread (R i k)) (massCombined (R j k) (Mcol k)) : ℝ)
  have hk : ∀ k < 3, 0 ≤ ∑ i, ∑ j, c i * c j * E k i j := fun k hk ↦ by
    have h := sum_quarterSinWeight_mul_sq_le_massEntry_grid hconv hk (hcol k hk) (g := 0)
      (fun j : Fin n ↦ R j k) c
    have h0 : 0 ≤ ∑ b : Fin 613, quarterSinWeight 612 b * (∑ j, c j * ((∑ l : Fin 150,
        (massRounded (R j k) l : ℝ) *
          massTheta k l ((b : ℕ) * Real.pi / (2 * 612))) / 2 ^ 0)) ^ 2 :=
      sum_nonneg fun b _ ↦ mul_nonneg (quarterSinWeight_pos (by norm_num) _).le (sq_nonneg _)
    have := h0.trans h
    have h2 : (0 : ℝ) < 2 ^ 193 * (2 ^ 0) ^ 2 := by positivity
    simpa [E] using (div_nonneg_iff.mp this).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_le.mpr h2)
  have hrow : ∀ i j : Fin n, (rowGramOf R Mcol i j : ℝ) = E 0 i j + E 1 i j + E 2 i j := by
    intro i j
    simp only [rowGramOf, E]
    push_cast
    rfl
  have : ∑ i, ∑ j, c i * c j * (rowGramOf R Mcol i j : ℝ) =
      ∑ i, ∑ j, c i * c j * E 0 i j + ∑ i, ∑ j, c i * c j * E 1 i j +
        ∑ i, ∑ j, c i * c j * E 2 i j := by
    simp only [hrow, mul_add, Finset.sum_add_distrib]
  rw [this]
  have := hk 0 (by norm_num)
  have := hk 1 (by norm_num)
  have := hk 2 (by norm_num)
  linarith

/-- The form of the summed row Gram matrix is nonnegative. Twin of
`evenMassRowSum_form_nonneg`. -/
theorem rowSumOf_form_nonneg (hconv : massConvBoundCheck = true) {Mcol : ℕ → ℕ → ℕ}
    (hcol : ∀ k < 3, ∀ l' < 150, Mcol k l' = massHatColumn k l') (lit : ℕ)
    (X : ℕ → ℕ → ℕ → ℕ) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (rowSumOf lit X Mcol i j : ℝ) := by
  have h := sum_massOmega_mul_form_eq_rowSumOf lit 1 X Mcol c
  have hpos : 0 < Real.pi / (606 * 2 ^ 65 * 1) := by positivity
  have hnn : 0 ≤ ∑ a : Fin 304, massOmega lit a / 1 * ∑ i, ∑ j, c i * c j *
      (rowGramOf (fun j k ↦ X j k a) Mcol i j : ℝ) :=
    sum_nonneg fun a _ ↦ mul_nonneg (div_nonneg (massOmega_nonneg _ a) (by positivity))
      (rowGramOf_form_nonneg hconv hcol (fun j k ↦ X j k a) c)
  rw [h] at hnn
  exact (mul_nonneg_iff_of_pos_left hpos).mp hnn

/-- **The form of an integer matrix against a stored matrix.** If every entry of `R` is within
`N · 2^r` of `2^r` times the entry of `S`, then `cᵀ R c ≤ 2^r (cᵀ S c + n N |c|²)`; the number
`n N` is given as a real number `m`. -/
theorem form_le_of_abs_sub_stored_le {r N : ℕ} {R S : ℕ → ℕ → ℤ}
    (h : ∀ i < n, ∀ j < n, |R i j - 2 ^ r * S i j| ≤ N * 2 ^ r)
    {m : ℝ} (hm : (n : ℝ) * N = m) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * (R i j : ℝ) ≤
      2 ^ r * (∑ i : Fin n, ∑ j : Fin n, (S i j : ℝ) * c i * c j + m * ∑ j, c j ^ 2) := by
  subst hm
  have h' := sum_sum_mul_mul_le_of_abs_sub_le
    (A := fun i j : Fin n ↦ (R i j : ℝ))
    (B := fun i j : Fin n ↦ 2 ^ r * (S i j : ℝ)) (e := N * 2 ^ r)
    (by positivity) (fun i j ↦ by
      have := h i i.isLt j j.isLt
      exact_mod_cast this) c
  have e : ∑ i : Fin n, ∑ j : Fin n, c i * c j * (2 ^ r * (S i j : ℝ)) =
      2 ^ r * ∑ i : Fin n, ∑ j : Fin n, (S i j : ℝ) * c i * c j := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  refine h'.trans (le_of_eq ?_)
  rw [e]
  ring

/-- **The form of the summed row Gram matrix against the stored matrix.** If the 76 batches pass
their checks, `cᵀ (rowSumOf) c ≤ 2^r (cᵀ G c + 76 n |c|²)` with the stored matrix `G`; the number
`76 n` is given as a real number `m`. Twin of `evenMassRowSum_form_le`. -/
theorem rowSumOf_form_le {r lit : ℕ} {X : ℕ → ℕ → ℕ → ℕ} {Mcol : ℕ → ℕ → ℕ} {sums : ℕ → ℕ}
    (h : ∀ t < 76, rowPartialCheckOf n r (fun m ↦ signedSlot 128 m (sums t))
      (rowPartialOf lit X Mcol (1 + 4 * t) (massRangeCount t)) = true)
    {m : ℝ} (hm : (n : ℝ) * 76 = m) (c : Fin n → ℝ) :
    ∑ i, ∑ j, c i * c j * (rowSumOf lit X Mcol i j : ℝ) ≤
      2 ^ r * (∑ i : Fin n, ∑ j : Fin n, (storedGramOf n sums i j : ℝ) * c i * c j +
        m * ∑ j, c j ^ 2) :=
  form_le_of_abs_sub_stored_le (N := 76)
    (fun i hi j hj ↦ by exact_mod_cast abs_rowSumOf_sub_le h hi hj) (by exact_mod_cast hm) c

/-! ### The form of `κ₁ A + κ₂ I`, and the arithmetic of the constants -/

open Matrix in
/-- The quadratic form of the matrix `κ₁ A + κ₂ I` at `c` is `κ₁ cᵀ A c + κ₂ |c|²`. -/
theorem dotProduct_smul_add_diagonal_mulVec (A : Fin n → Fin n → ℝ) (κ₁ κ₂ : ℝ)
    (c : Fin n → ℝ) :
    c ⬝ᵥ (κ₁ • Matrix.of A + Matrix.diagonal fun _ ↦ κ₂) *ᵥ c =
      κ₁ * ∑ i, ∑ j, A i j * c i * c j + κ₂ * ∑ j, c j ^ 2 := by
  have h1 : c ⬝ᵥ Matrix.of A *ᵥ c = ∑ i, ∑ j, A i j * c i * c j := by
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have h2 : c ⬝ᵥ (Matrix.diagonal fun _ ↦ κ₂) *ᵥ c = κ₂ * ∑ j, c j ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, h1, h2]

/-- A sum of `n` equal terms `x ≤ y` is at most `m y`, for `m = n` as a real number. -/
theorem sum_fin_const_le {m x y : ℝ} (hm : (n : ℝ) = m) (h : x ≤ y) :
    ∑ _j : Fin n, x ≤ m * y := by
  subst hm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)

/-- The arithmetic of a bound from node approximations, for real numbers. With `0 ≤ X ≤ K Y`,
`P ≤ P'`, `D ≤ D'` and `Q ≤ Q'`, the two terms `(1 + η) (P / c₁) X` and `(1 + 1/η) (P / c₂) W D N`
are bounded by `A₁ Y` and `A₂ N` when `A₁`, `A₂` are above the two products of constants. Used
for the mass and for the gradient of the even inverse fields, with `P = π`. -/
theorem node_bound_arith {Q Q' P P' c₁ c₂ W D D' X Y N K A₁ A₂ η : ℝ} (hη : 0 < η)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ Q') (hP0 : 0 ≤ P) (hP : P ≤ P') (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hW : 0 ≤ W) (hD0 : 0 ≤ D) (hD : D ≤ D') (hX0 : 0 ≤ X) (hK : 0 < K) (hXY : X ≤ K * Y)
    (hN : 0 ≤ N) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (h1 : (1 + η) * (P' / c₁) * K ≤ A₁)
    (h2 : (1 + 1 / η) * (P' / c₂ * W * D') ≤ A₂) :
    Q * ((1 + η) * (P / c₁ * X) + (1 + 1 / η) * (P / c₂ * W * D) * N) ≤
      Q' * (A₁ * Y + A₂ * N) := by
  have hY : 0 ≤ Y := (mul_nonneg_iff_of_pos_left hK).mp (hX0.trans hXY)
  have hη1 : 0 ≤ 1 + η := by linarith
  have hη2 : 0 ≤ 1 + 1 / η := by positivity
  have hP'0 : 0 ≤ P' := hP0.trans hP
  have e1 : P / c₁ * X ≤ P' / c₁ * (K * Y) :=
    mul_le_mul (div_le_div_of_nonneg_right hP hc₁.le) hXY hX0 (div_nonneg hP'0 hc₁.le)
  have e2 : P / c₂ * W * D ≤ P' / c₂ * W * D' :=
    mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hP hc₂.le) hW) hD hD0
      (mul_nonneg (div_nonneg hP'0 hc₂.le) hW)
  have hin : (1 + η) * (P / c₁ * X) + (1 + 1 / η) * (P / c₂ * W * D) * N ≤
      A₁ * Y + A₂ * N := by
    calc (1 + η) * (P / c₁ * X) + (1 + 1 / η) * (P / c₂ * W * D) * N
        ≤ (1 + η) * (P' / c₁ * (K * Y)) + (1 + 1 / η) * (P' / c₂ * W * D') * N :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hη1)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hη2) hN)
      _ = (1 + η) * (P' / c₁) * K * Y + (1 + 1 / η) * (P' / c₂ * W * D') * N := by ring
      _ ≤ A₁ * Y + A₂ * N :=
          add_le_add (mul_le_mul_of_nonneg_right h1 hY) (mul_le_mul_of_nonneg_right h2 hN)
  have hR : 0 ≤ A₁ * Y + A₂ * N := add_nonneg (mul_nonneg hA₁ hY) (mul_nonneg hA₂ hN)
  exact (mul_le_mul_of_nonneg_left hin hQ0).trans (mul_le_mul_of_nonneg_right hQ hR)

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenMass (massCol massCol_eq massConvBound_check
  sum_massOmega_eq)
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction (angularT evenAngularRowsSound)
open NavierStokes.SpectralProfile (trigTableLiteral606)
open scoped Matrix

/-! ### The even inverse fields of the November data -/

/-- The check of batch `t` is the general check of `Exact/Trial/MassRowPrograms.lean` for the
rounded first-stage rows of the November fields, by unfolding the definitions. The batch and the
stored value are variables, so nothing is evaluated. -/
theorem trialMassCheck_eq (t S : ℕ) :
    trialMassCheck t S = rowPartialCheckOf 18 272 (fun m ↦ signedSlot 128 m S)
      (rowPartialOf trigTableLiteral606
        (roundedRowStage 186 59 trigTableLiteral606 Interaction.rad Interaction.pol
          Interaction.sw)
        massCol (1 + 4 * t) (massRangeCount t)) :=
  rfl

set_option exponentiation.threshold 400 in
/-- **The mass of a combination of the stored even inverse fields `Φ_j`.** For stored values
`sums` that pass the 76 checks `trialMassCheck`, with `G = storedGramOf 18 sums`,
`∫ |∑ⱼ cⱼ Φⱼ|² ≤ 4 · 3.141593 · 22³ (A₁ (cᵀ G c + 1368 |c|²) + A₂ |c|²)` for every `c`, with
`A₁ = 93412087671175 / 2¹²⁸` and `A₂ = 3475759773073571095598415580938 / 2¹²⁸`. The proof is
`integral_norm_sq_sum_smul_le_rowGramOf` for the data rows of `Exact.Interaction.fieldRows`
(grid `2⁻¹⁰³`, slots of 186 bits, rounded by `2⁵⁹`), with `η = 1/4096`, the 76 checks, and the
arithmetic of the constants. Twin of `integral_norm_sq_sum_smul_storedEvenField_le`. -/
theorem integral_norm_sq_sum_smul_rawInverseEven_le (sums : ℕ → ℕ)
    (hsums : ∀ t < 76, trialMassCheck t (sums t) = true) (c : Fin 18 → ℝ) :
    ∫ x, ‖∑ j, c j • (rawInverseEven j).cartesianVelocity x‖ ^ 2 ≤
      4 * 3.141593 * 22 ^ 3 * ((93412087671175 : ℝ) / 2 ^ 128 *
        (∑ i : Fin 18, ∑ j : Fin 18, (storedGramOf 18 sums i j : ℝ) * c i * c j +
          1368 * ∑ j, c j ^ 2) +
        (3475759773073571095598415580938 : ℝ) / 2 ^ 128 * ∑ j, c j ^ 2) := by
  have hcb := fun k hk ↦ NavierStokes.SpectralProfile.centralBinomLiteral_check ⟨k, hk⟩
  have hcol : ∀ k < 3, ∀ l' < 150, massCol k l' = massHatColumn k l' :=
    fun k hk l' hl' ↦ massCol_eq hk hl'
  have hchecks := fun t ht ↦ (trialMassCheck_eq t (sums t)).symm.trans (hsums t ht)
  have hδ := abs_massNodeValue_sub_roundedNodeV_le (F := rawInverseEven)
    (fun j ↦ Interaction.fieldRows j) hcb (T := fun κ ↦ (angularT κ : ℝ))
    evenAngularRowsSound.part_le (fun κ ↦ Nat.cast_nonneg _) wordsSound_trigTableLiteral606
    (r := 59) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Interaction.dataBound]) (by norm_num [Interaction.dataBound])
    (C := (Interaction.coeffBound : ℝ) / 2 ^ 103)
    (fun j arr βk ↦ fieldCoeffSum_le_of_check (Interaction.fieldRows j) (Interaction.coeffSum j)
      arr βk)
  have h := integral_norm_sq_sum_smul_le_rowGramOf (F := rawInverseEven) (s := 22)
    (by norm_num) rawInverseEven_scale _ _ hδ wordsSound_trigTableLiteral606
    massConvBound_check hcol (η := 1 / 4096) (by norm_num) c
  refine h.trans ?_
  rw [sum_massOmega_mul_form_eq_rowSumOf, sum_massOmega_eq]
  exact node_bound_arith (D' := 18 * (4386821 / 10000000000000000000000)) (by norm_num)
    (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Real.pi_lt_d6.le (by norm_num))
      (by norm_num))
    Real.pi_pos.le Real.pi_lt_d6.le (by positivity) (by positivity) (by norm_num)
    (sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ sq_nonneg _)
    (sum_fin_const_le (by norm_num) (by
      simp only [Fin.sum_univ_three, roundedNodeError, angularT, Interaction.coeffBound]
      norm_num))
    (rowSumOf_form_nonneg massConvBound_check hcol _ _ c) (by positivity)
    (rowSumOf_form_le hchecks (by norm_num) c) (sum_nonneg fun j _ ↦ sq_nonneg _)
    (by positivity) (by positivity) (by norm_num) (by norm_num)

/-- The fields `φ_j = -Φ_j` of the paper and the stored fields have the same combinations up to
the sign, so the same norms. -/
theorem norm_sum_smul_phiEven (c : Fin 18 → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖∑ k, c k • phiEven k y‖ = ‖∑ k, c k • (rawInverseEven k).cartesianVelocity y‖ := by
  simp only [phiEven, smul_neg, Finset.sum_neg_distrib, norm_neg]

/-- The coefficient `κ₁` of the stored Gram matrix in the upper matrix of the mass form. -/
def trialMassKappa₁ : ℝ := 4 * 3.141593 * 22 ^ 3 * (93412087671175 / 2 ^ 128)

/-- The coefficient `κ₂` of the identity in the upper matrix of the mass form, about
`1.37 · 10⁻³`. -/
def trialMassKappa₂ : ℝ :=
  4 * 3.141593 * 22 ^ 3 *
    (1368 * (93412087671175 / 2 ^ 128) + 3475759773073571095598415580938 / 2 ^ 128)

/-- **The upper matrix of the mass form of the even inverse fields**: `κ₁ G + κ₂ I`, with the
stored Gram matrix `G = storedGramOf 18 sums` of stored values `sums`. -/
def trialMassUpper (sums : ℕ → ℕ) : Matrix (Fin 18) (Fin 18) ℝ :=
  trialMassKappa₁ • Matrix.of (fun i j : Fin 18 ↦ (storedGramOf 18 sums i j : ℝ)) +
    Matrix.diagonal fun _ ↦ trialMassKappa₂

/-- The entries of the upper matrix: `κ₁ Gᵢⱼ`, plus `κ₂` on the diagonal. -/
theorem trialMassUpper_apply (sums : ℕ → ℕ) (i j : Fin 18) :
    trialMassUpper sums i j =
      trialMassKappa₁ * (storedGramOf 18 sums i j : ℝ) +
        if i = j then trialMassKappa₂ else 0 := by
  simp [trialMassUpper, Matrix.diagonal_apply]

/-- **The hypothesis `hV` of `even_amplification_le_of_upper` from the 76 checks.** For stored
values `sums` that pass the checks `trialMassCheck`, the matrix `trialMassUpper sums` is above the
Gram matrix of the fields `φ_j` of the paper in the order of quadratic forms:
`∫ |∑ₖ cₖ φₖ|² ≤ cᵀ V c` for every `c`. This is what Remark 8 (p. 33) of arXiv:2509.25116v3
needs of the fields `φ_j` for (4.79). The proof is the bound for the stored fields `Φ_j = -φ_j`
and the form of `κ₁ G + κ₂ I`. -/
theorem integral_norm_sq_sum_smul_phiEven_le (sums : ℕ → ℕ)
    (hsums : ∀ t < 76, trialMassCheck t (sums t) = true) (c : Fin 18 → ℝ) :
    ∫ y, ‖∑ k, c k • phiEven k y‖ ^ 2 ≤ c ⬝ᵥ trialMassUpper sums *ᵥ c := by
  have h := integral_norm_sq_sum_smul_rawInverseEven_le sums hsums c
  simp only [norm_sum_smul_phiEven]
  rw [trialMassUpper, dotProduct_smul_add_diagonal_mulVec]
  refine h.trans (le_of_eq ?_)
  unfold trialMassKappa₁ trialMassKappa₂
  ring

end NavierStokes.Nonuniqueness.Exact.November
