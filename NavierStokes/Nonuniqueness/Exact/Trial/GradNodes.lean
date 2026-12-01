/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.GradEntries
public import NavierStokes.Nonuniqueness.Exact.Trial.GradRows
public import NavierStokes.Nonuniqueness.Exact.Trial.GradColumnSound
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The row form of the gradient at the nodes of the rule in `θ`

## Motivation

The gradient rows of (4.80) give, at one `β` row, an integer matrix `gradRowGramOf` for the
fields (`Exact/Trial/GradRowPrograms.lean`). Is the sum over the 613 nodes in `θ` of the squares
of the nine frame entries of every combination of the fields at most the form of that matrix?

## The idea

At a node `b` the factor `v` of a field is the integer `∑ₗ h'ₗ θₗ(b)` (`gradFactorInt`): the
rounded slots `h'` of the stage of `v` against the stored angular slots of the kind of `v`. The
nine entries are linear in the ten factors. So the entries of a combination `∑ⱼ cⱼ φⱼ` are the
entries of the combined factors `Φ_v(b) = ∑ⱼ cⱼ (factor v of φⱼ)`, and the sum of the squares of
the nine entries is a sum of eighteen products `Φ_v Φ_v'` with the coefficients of
`gradRowGramOf`. One of them, `Φ₈²`, carries `cos² θ_b`.

The weight `w'_b` of a node is at most `Ω₀(b) / K`, and `w'_b cos² θ_b` is at most
`Ω₉(b) / (2¹²⁴ K)`. The eight entries without the cosine give a sum of squares, and the first
bound is applied to that sum as a whole, because the cross products have no sign. This is why
the matrices other than `9` must have the same node weights.

For one product the sum over the nodes is exchanged with the sums over the slots:
`∑_b Ω_b Φ_v(b) Φ_v'(b) = ∑ₗ ∑ₗ' Hₗ H'ₗ' (∑_b Ω_b θₗ(b) θ'ₗ'(b))` with `Hₗ = ∑ⱼ cⱼ h'ⱼₗ`. The
inner sum is an entry of an angular Gram matrix. A stored column holds it divided by `2^s` and
rounded (`GradColumnsSound`). So the product is `2^s` times the form of the stored matrix, up
to `2^(s-1) (∑ₗ |Hₗ|) (∑ₗ' |H'ₗ'|)`, and the form of the stored matrix is the sum over the pairs
of fields of `cᵢ cⱼ` times `gradTerm` (`gradTerm_eq`). With `|h'| ≤ 2⁶⁶` and the inequality of
Cauchy and Schwarz, `(∑ₗ |Hₗ|)² ≤ (150 · 2⁶⁶)² n ∑ⱼ cⱼ²`. The shift is `94`, and `218 = 94 + 124`
for the matrix `9`. So every product has the factor `2⁹⁴ / K`, and the eighteen errors add up to
`23 · 2⁹³ (150 · 2⁶⁶)² n ∑ⱼ cⱼ² / K`.

## Main results

* `sum_sum_mul_mul_sum_sum_two`, `sum_weight_mul_sum_mul_sum_eq`, `abs_sum_sum_mul_mul_le`,
  `abs_sum_sum_mul_sub_two_pow_mul_le`, `sum_abs_sum_mul_le` (scope: all sizes, all real
  coefficients, all integer rows and weights): the double sums of the argument.
* `gradFactorInt` (definition): the integer node value of a factor.
* `gradTerm_eq` (all sound columns, all rows, the eleven matrices): one term of the row Gram
  entry is the bilinear form of the stored matrix in the rounded slots.
* `sum_mul_gradEntryOf`, `sum_sq_gradEntryOf` (all factor values): the nine entries are linear
  in the factors, and the sum of their squares in the ten factor values.
* `abs_sum_nodes_factor_sub_gradTerm_le` with its cases `…_of_ne` and
  `abs_sum_nodes_factor_nine_sub_gradTerm_le` (all sound columns, all rows, all `n` and `c`, all
  pairs of factors whose kinds are those of the matrix): one product of two combined factors
  over the nodes against the stored form.
* `sum_weight_mul_sum_sq_gradEntryOf_le` (all sound columns with one weight for the matrices
  other than `9`, all node weights below them, all `n`, all rows, all `c`): the row form at the
  nodes is at most `2⁹⁴ / K` times the form of `gradRowGramOf`, plus the rounding of the columns.

## Relations

`gradTerm`, `gradRowGramOf`, `gradMatrixShift`, `gradMatrixRowKind`, `gradMatrixColKind` are
defined in `Exact/Trial/GradRowPrograms.lean`, `gradFactorStage` in `Exact/Trial/GradRows.lean`,
`gradEntryOf` in `Exact/Trial/GradEntries.lean`. Level 8 gives `gradFactorAngular`
(`Profile/FiniteRank/GradientFactorValues.lean`), `massEntry_eq` and `abs_massRounded_le`
(`Profile/FiniteRank/MassGramRows.lean`); its `sum_sum_mul_mul_sum_sum`
(`Profile/FiniteRank/MassBound.lean`) is the case of one family of
`sum_sum_mul_mul_sum_sum_two`. The inequality of Cauchy and Schwarz is Mathlib's
`sq_sum_le_card_mul_sum_sq`. The twin for the mass is
`sum_quarterSinWeight_mul_sq_le_massEntry_grid` (`Exact/Trial/MassRows.lean`). The weights of
the instance are `gradAngularWeight 612 lit`, with `gradAngularWeight_of_ne`,
`quarterSinWeight_le_gradAngularWeight` and `quarterSinWeight_mul_cos_sq_le_gradAngularWeight`
(`Exact/Trial/GradAngularWeights.lean`) for the three hypotheses on the weights, `K = 612 · 2¹⁰⁰`.
`GradColumnsSound` is the structure of `Exact/Trial/GradColumnSound.lean`, which a kernel test of
the stored columns gives. `sum_quarterSinWeight_mul_sum_sq_gradNodeV_le`
(`Exact/Trial/GradFinal.lean`) applies the main theorem at every `β` row.

## What stays open

Nothing here. The link of the numbers `gradFactorInt / 2¹²⁶` to the factor values of the fields
and the sum over the `β` rows are in `Exact/Trial/GradFinal.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset

/-! ### Double sums -/

/-- Two double sums over two families and their indices: the sum over the pairs `(i, j)` of
`cᵢ cⱼ` times the form of `M` at the rows `x i`, `y j` is the form of `M` at the two combined
rows. For all finite index types and all `n`. Level 8's `sum_sum_mul_mul_sum_sum` is the case
`y = x`. -/
theorem sum_sum_mul_mul_sum_sum_two {ι : Type*} [Fintype ι] (c : ι → ℝ) (x y : ι → ℕ → ℝ)
    (M : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ i, ∑ j, c i * c j * (∑ l ∈ range n, x i l * ∑ l' ∈ range n, y j l' * M l l') =
      ∑ l ∈ range n, ∑ l' ∈ range n, (∑ i, c i * x i l) * (∑ j, c j * y j l') * M l l' := by
  set F : ι → ι → ℕ → ℕ → ℝ := fun i j l l' ↦ c i * x i l * (c j * y j l') * M l l'
  have hf : ∀ i j, c i * c j * (∑ l ∈ range n, x i l * ∑ l' ∈ range n, y j l' * M l l') =
      ∑ l ∈ range n, ∑ l' ∈ range n, F i j l l' := by
    intro i j
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun l _ ↦ sum_congr rfl fun l' _ ↦ by simp only [F]; ring
  have hg : ∀ l l', (∑ i, c i * x i l) * (∑ j, c j * y j l') * M l l' =
      ∑ i, ∑ j, F i j l l' := by
    intro l l'
    rw [Finset.sum_mul, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  simp only [hf, hg]
  calc ∑ i, ∑ j, ∑ l ∈ range n, ∑ l' ∈ range n, F i j l l'
      = ∑ i, ∑ l ∈ range n, ∑ j, ∑ l' ∈ range n, F i j l l' :=
        sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ l ∈ range n, ∑ i, ∑ j, ∑ l' ∈ range n, F i j l l' := Finset.sum_comm
    _ = ∑ l ∈ range n, ∑ i, ∑ l' ∈ range n, ∑ j, F i j l l' :=
        sum_congr rfl fun l _ ↦ sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ l ∈ range n, ∑ l' ∈ range n, ∑ i, ∑ j, F i j l l' :=
        sum_congr rfl fun l _ ↦ Finset.sum_comm

/-- Level 8's `sum_sum_mul_mul_sum_sum` is `sum_sum_mul_mul_sum_sum_two` for one family. The
type is that of level 8's theorem. -/
example : type_of% @sum_sum_mul_mul_sum_sum := by
  intro ι _ c x M n
  exact sum_sum_mul_mul_sum_sum_two c x x M n

/-- **A weighted sum over nodes of a product of two combinations of rows.** For real
coefficients `H`, `H'`, integer rows `x l`, `y l'` and natural node weights `Ω`: the sum over
the nodes `b < q` of `Ω_b (∑ₗ Hₗ xₗ(b)) (∑ₗ' H'ₗ' yₗ'(b))` is the form `∑ₗ ∑ₗ' Hₗ H'ₗ' Mₗₗ'` of
the integer Gram entries `Mₗₗ' = ∑_b Ω_b xₗ(b) yₗ'(b)`. For all `L` and `q`. -/
theorem sum_weight_mul_sum_mul_sum_eq (L q : ℕ) (Ω : ℕ → ℕ) (H H' : ℕ → ℝ)
    (x y : ℕ → ℕ → ℤ) :
    ∑ b ∈ range q, (Ω b : ℝ) *
        ((∑ l ∈ range L, H l * (x l b : ℝ)) * ∑ l' ∈ range L, H' l' * (y l' b : ℝ)) =
      ∑ l ∈ range L, ∑ l' ∈ range L, H l * H' l' *
        ((∑ b ∈ range q, (Ω b : ℤ) * (x l b * y l' b) : ℤ) : ℝ) := by
  have hterm : ∀ b, (Ω b : ℝ) *
      ((∑ l ∈ range L, H l * (x l b : ℝ)) * ∑ l' ∈ range L, H' l' * (y l' b : ℝ)) =
      ∑ l ∈ range L, ∑ l' ∈ range L,
        H l * H' l' * ((Ω b : ℝ) * ((x l b : ℝ) * (y l' b : ℝ))) := by
    intro b
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun l' _ ↦ by ring
  rw [sum_congr rfl fun b _ ↦ hterm b, Finset.sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l' _ ↦ ?_
  rw [← Finset.mul_sum]
  push_cast
  rfl

/-- **A bilinear double sum against small entries.** If `|D l l'| ≤ E` for `l, l' < L`, then
`|∑ₗ ∑ₗ' Hₗ H'ₗ' Dₗₗ'| ≤ E (∑ₗ |Hₗ|) (∑ₗ' |H'ₗ'|)`. For all `L` and all real `H`, `H'`, `D`. -/
theorem abs_sum_sum_mul_mul_le {L : ℕ} {E : ℝ} (H H' : ℕ → ℝ) (D : ℕ → ℕ → ℝ)
    (hD : ∀ l < L, ∀ l' < L, |D l l'| ≤ E) :
    |∑ l ∈ range L, ∑ l' ∈ range L, H l * H' l' * D l l'| ≤
      E * (∑ l ∈ range L, |H l|) * ∑ l' ∈ range L, |H' l'| := by
  calc |∑ l ∈ range L, ∑ l' ∈ range L, H l * H' l' * D l l'|
      ≤ ∑ l ∈ range L, |∑ l' ∈ range L, H l * H' l' * D l l'| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ range L, ∑ l' ∈ range L, |H l * H' l' * D l l'| :=
        sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ range L, ∑ l' ∈ range L, E * (|H l| * |H' l'|) := by
        refine sum_le_sum fun l hl ↦ sum_le_sum fun l' hl' ↦ ?_
        rw [abs_mul, abs_mul, mul_comm E]
        exact mul_le_mul_of_nonneg_left (hD l (mem_range.mp hl) l' (mem_range.mp hl'))
          (by positivity)
    _ = E * (∑ l ∈ range L, |H l|) * ∑ l' ∈ range L, |H' l'| := by
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        exact sum_congr rfl fun l _ ↦ by rw [Finset.mul_sum]

/-- **The rounding of a stored integer matrix in a bilinear double sum.** If the integers
`M l l'` are within `2^(s-1)` of `2^s` times the integers `Gh l l'` for `l, l' < L`, the form
`∑ₗ ∑ₗ' Hₗ H'ₗ' Mₗₗ'` is within `2^(s-1) (∑ₗ |Hₗ|) (∑ₗ' |H'ₗ'|)` of `2^s` times the form of `Gh`.
For all `L`, `s` and all real `H`, `H'`. -/
theorem abs_sum_sum_mul_sub_two_pow_mul_le {L s : ℕ} (H H' : ℕ → ℝ) (M Gh : ℕ → ℕ → ℤ)
    (h : ∀ l < L, ∀ l' < L, |M l l' - 2 ^ s * Gh l l'| ≤ 2 ^ (s - 1)) :
    |∑ l ∈ range L, ∑ l' ∈ range L, H l * H' l' * (M l l' : ℝ) -
        2 ^ s * ∑ l ∈ range L, ∑ l' ∈ range L, H l * H' l' * (Gh l l' : ℝ)| ≤
      2 ^ (s - 1) * (∑ l ∈ range L, |H l|) * ∑ l' ∈ range L, |H' l'| := by
  have hD : ∀ l < L, ∀ l' < L, |(M l l' : ℝ) - 2 ^ s * (Gh l l' : ℝ)| ≤ 2 ^ (s - 1) := by
    intro l hl l' hl'
    exact_mod_cast h l hl l' hl'
  have he : ∑ l ∈ range L, ∑ l' ∈ range L, H l * H' l' * (M l l' : ℝ) -
      2 ^ s * ∑ l ∈ range L, ∑ l' ∈ range L, H l * H' l' * (Gh l l' : ℝ) =
      ∑ l ∈ range L, ∑ l' ∈ range L,
        H l * H' l' * ((M l l' : ℝ) - 2 ^ s * (Gh l l' : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun l' _ ↦ by ring
  rw [he]
  exact abs_sum_sum_mul_mul_le H H' (fun l l' ↦ (M l l' : ℝ) - 2 ^ s * (Gh l l' : ℝ)) hD

/-- **The absolute sum of the slots of a combination of rows.** If the entries `x j l` are at
most `B` in absolute value, then `∑_{l < L} |∑ⱼ cⱼ xⱼₗ| ≤ L (B ∑ⱼ |cⱼ|)`. For all finite index
types and all `L`. -/
theorem sum_abs_sum_mul_le {ι : Type*} [Fintype ι] (c : ι → ℝ) (x : ι → ℕ → ℝ) {B : ℝ}
    (L : ℕ) (hx : ∀ j l, |x j l| ≤ B) :
    ∑ l ∈ range L, |∑ j, c j * x j l| ≤ L * (B * ∑ j, |c j|) := by
  have hterm : ∀ l, |∑ j, c j * x j l| ≤ B * ∑ j, |c j| := by
    intro l
    calc |∑ j, c j * x j l| ≤ ∑ j, |c j * x j l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, B * |c j| := by
          refine sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hx j l) (abs_nonneg _)
      _ = B * ∑ j, |c j| := by rw [Finset.mul_sum]
  calc ∑ l ∈ range L, |∑ j, c j * x j l| ≤ ∑ _l ∈ range L, B * ∑ j, |c j| :=
        sum_le_sum fun l _ ↦ hterm l
    _ = L * (B * ∑ j, |c j|) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **The sum over nodes of the signed combination of eighteen terms** with the coefficients of
`gradRowGramOf`, for any function `F m v v' b` of a matrix, two factors and a node, and any
divisor `d` of the term of the matrix `9`: the sum of the combination is the combination of the
sums. For all `q`. -/
theorem sum_range_gradCombination (q : ℕ) (d : ℝ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ b ∈ range q,
        (2 * F 0 0 0 b + F 1 1 1 b + F 2 2 2 b + F 3 3 3 b + F 1 4 4 b + F 2 5 5 b +
          2 * F 6 6 6 b + 2 * F 0 7 7 b + F 9 8 8 b / d + F 10 9 9 b - F 4 3 4 b -
          F 5 4 3 b + 2 * F 7 6 7 b + 2 * F 8 7 6 b + F 8 0 6 b + F 7 6 0 b + F 0 0 7 b +
          F 0 7 0 b) =
      2 * ∑ b ∈ range q, F 0 0 0 b + ∑ b ∈ range q, F 1 1 1 b + ∑ b ∈ range q, F 2 2 2 b +
        ∑ b ∈ range q, F 3 3 3 b + ∑ b ∈ range q, F 1 4 4 b + ∑ b ∈ range q, F 2 5 5 b +
        2 * ∑ b ∈ range q, F 6 6 6 b + 2 * ∑ b ∈ range q, F 0 7 7 b +
        (∑ b ∈ range q, F 9 8 8 b) / d + ∑ b ∈ range q, F 10 9 9 b -
        ∑ b ∈ range q, F 4 3 4 b - ∑ b ∈ range q, F 5 4 3 b +
        2 * ∑ b ∈ range q, F 7 6 7 b + 2 * ∑ b ∈ range q, F 8 7 6 b +
        ∑ b ∈ range q, F 8 0 6 b + ∑ b ∈ range q, F 7 6 0 b + ∑ b ∈ range q, F 0 0 7 b +
        ∑ b ∈ range q, F 0 7 0 b := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [Finset.sum_range_succ]
    rw [ih]
    ring

/-! ### The shifts of the stored matrices -/

/-- The shift of the stored matrix `9` is `218`. -/
theorem gradMatrixShift_nine : gradMatrixShift 9 = 218 := by
  unfold gradMatrixShift
  rw [show Nat.beq 9 9 = true from rfl, Bool.cond_true]

/-! ### The stored columns and the terms of the row Gram entry -/

/-- The integer node value of the gradient factor `v` at the node `b` of the rule in `θ`, from
the rounded stages `Xr s` of one field at one `β` row and the angular rows `Θ`. -/
def gradFactorInt (Θ : ℕ → ℕ → ℕ) (Xr : ℕ → ℕ) (b v : ℕ) : ℤ :=
  ∑ l ∈ range 150, massRounded (Xr (gradFactorStage v)) l *
    signedSlot 233 b (Θ (gradFactorAngular v) l)

/-- One term of the row Gram entry is the bilinear form of the stored matrix in the rounded
slots: for sound columns, `gradTerm X G i j s₁ s₂ m` is `∑ₗ ∑ₗ' h'ᵢₗ h'ⱼₗ' Ĝₗₗ'` with the rounded
slots of the stage `s₁` of field `i` and of the stage `s₂` of field `j` and the stored entries
`Ĝₗₗ'` of the matrix `m`. It is level 8's `massEntry_eq` for the stored columns. -/
theorem gradTerm_eq {Ω : ℕ → ℕ → ℕ} {Θ G : ℕ → ℕ → ℕ} (hG : GradColumnsSound Ω Θ G)
    (X : ℕ → ℕ → ℕ) (i j s₁ s₂ : ℕ) {m : ℕ} (hm : m < 11) :
    gradTerm X G i j s₁ s₂ m =
      ∑ l ∈ range 150, massRounded (X i s₁) l * ∑ l' ∈ range 150, massRounded (X j s₂) l' *
        signedSlot massWidth (149 - l) (G m l') := by
  unfold gradTerm
  exact massEntry_eq (M := fun l l' ↦ signedSlot massWidth (149 - l) (G m l')) (hG.lt m hm)
    (fun _ _ _ _ ↦ rfl) (hG.natAbs_le m hm)

/-- **The stored form of one term for a combination of fields.** For sound columns, the sum
over the pairs of fields of `cᵢ cⱼ` times `gradTerm X G i j s₁ s₂ m` is the form of the stored
matrix `m` at the combined slots `∑ᵢ cᵢ h'ᵢₗ` of the stage `s₁` and `∑ⱼ cⱼ h'ⱼₗ'` of the stage
`s₂`. For all `n`, all rows and all `c`. -/
theorem sum_sum_mul_mul_gradTerm {n : ℕ} {Ω : ℕ → ℕ → ℕ} {Θ G : ℕ → ℕ → ℕ}
    (hG : GradColumnsSound Ω Θ G) (X : ℕ → ℕ → ℕ) (c : Fin n → ℝ) (s₁ s₂ : ℕ) {m : ℕ}
    (hm : m < 11) :
    ∑ i, ∑ j, c i * c j * (gradTerm X G i j s₁ s₂ m : ℝ) =
      ∑ l ∈ range 150, ∑ l' ∈ range 150,
        (∑ i, c i * (massRounded (X i s₁) l : ℝ)) *
          (∑ j, c j * (massRounded (X j s₂) l' : ℝ)) *
          (signedSlot massWidth (149 - l) (G m l') : ℝ) := by
  rw [← sum_sum_mul_mul_sum_sum_two c (fun i l ↦ (massRounded (X i s₁) l : ℝ))
    (fun j l' ↦ (massRounded (X j s₂) l' : ℝ))
    (fun l l' ↦ (signedSlot massWidth (149 - l) (G m l') : ℝ)) 150]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [gradTerm_eq hG X i j s₁ s₂ hm]
  push_cast
  rfl

/-- **The sum over the nodes against the stored form, for any coefficients.** For sound columns
and real coefficients `H`, `H'`: the sum over the 613 nodes with the weights of the matrix `m`
of the product of `∑ₗ Hₗ θₗ(b)` (the kind of the rows of `m`) and `∑ₗ' H'ₗ' θ'ₗ'(b)` (the kind
of its columns) is within `2^(s-1) (∑ₗ |Hₗ|) (∑ₗ' |H'ₗ'|)` of `2^s` times the form of the stored
matrix, `s = gradMatrixShift m`. -/
theorem abs_sum_nodes_sub_storedForm_le {Ω : ℕ → ℕ → ℕ} {Θ G : ℕ → ℕ → ℕ}
    (hG : GradColumnsSound Ω Θ G) {m : ℕ} (hm : m < 11) (H H' : ℕ → ℝ) :
    |∑ b ∈ range 613, (Ω m b : ℝ) *
        ((∑ l ∈ range 150, H l * (signedSlot 233 b (Θ (gradMatrixRowKind m) l) : ℝ)) *
          ∑ l' ∈ range 150, H' l' * (signedSlot 233 b (Θ (gradMatrixColKind m) l') : ℝ)) -
      2 ^ gradMatrixShift m * ∑ l ∈ range 150, ∑ l' ∈ range 150,
        H l * H' l' * (signedSlot massWidth (149 - l) (G m l') : ℝ)| ≤
      2 ^ (gradMatrixShift m - 1) * (∑ l ∈ range 150, |H l|) * ∑ l' ∈ range 150, |H' l'| := by
  have h1 := sum_weight_mul_sum_mul_sum_eq 150 613 (Ω m) H H'
    (fun l b ↦ signedSlot 233 b (Θ (gradMatrixRowKind m) l))
    (fun l' b ↦ signedSlot 233 b (Θ (gradMatrixColKind m) l'))
  have h2 := abs_sum_sum_mul_sub_two_pow_mul_le (L := 150) (s := gradMatrixShift m) H H'
    (fun l l' ↦ ∑ b ∈ range 613, (Ω m b : ℤ) *
      (signedSlot 233 b (Θ (gradMatrixRowKind m) l) *
        signedSlot 233 b (Θ (gradMatrixColKind m) l')))
    (fun l l' ↦ signedSlot massWidth (149 - l) (G m l')) (hG.abs_sub_le m hm)
  rw [h1]
  exact h2

/-! ### The nine entries of a combination -/

/-- **The nine entries are linear in the factor values.** A combination of the entries of the
families `V j` of factor values is the entry of the combined factor values. For all finite sets
of indices, all `κ` and all nine entries. -/
theorem sum_mul_gradEntryOf {ι : Type*} (s : Finset ι) (c : ι → ℝ) (κ : ℝ) (V : ι → ℕ → ℝ)
    (i k : Fin 3) :
    ∑ j ∈ s, c j * gradEntryOf κ (V j) i k =
      gradEntryOf κ (fun v ↦ ∑ j ∈ s, c j * V j v) i k := by
  fin_cases i <;> fin_cases k <;>
    simp only [gradEntryOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [← Finset.sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ mul_sub _ _ _
  · rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ mul_neg _ _
  · rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ mul_add _ _ _
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by ring

/-- The sum of the squares of the nine entries, in the ten factor values. -/
theorem sum_sq_gradEntryOf (κ : ℝ) (V : ℕ → ℝ) :
    ∑ p : Fin 3 × Fin 3, gradEntryOf κ V p.1 p.2 ^ 2 =
      2 * V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 + V 4 ^ 2 + V 5 ^ 2 + 2 * V 6 ^ 2 + 2 * V 7 ^ 2 +
        κ ^ 2 * V 8 ^ 2 + V 9 ^ 2 - 2 * (V 3 * V 4) + 4 * (V 6 * V 7) + 2 * (V 0 * V 6) +
        2 * (V 0 * V 7) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, gradEntryOf, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- **The weighted sum of the squares of the nine entries at one node.** If `w ≤ W` and
`w κ² ≤ W₉`, then `w` times the sum of the squares of the nine entries is at most `W` times the
signed sum of the seventeen products of two factor values other than `V₈²`, with the
coefficients of `gradRowGramOf`, plus `W₉ V₈²`. The eight entries without `κ` give a sum of
squares, so `w ≤ W` is applied to that sum as a whole. For all real numbers. -/
theorem weight_mul_sum_sq_gradEntryOf_le {w κ W W₉ : ℝ} (hw : w ≤ W) (hw9 : w * κ ^ 2 ≤ W₉)
    (V : ℕ → ℝ) :
    w * ∑ p : Fin 3 × Fin 3, gradEntryOf κ V p.1 p.2 ^ 2 ≤
      W * (2 * (V 0 * V 0) + V 1 * V 1 + V 2 * V 2 + V 3 * V 3 + V 4 * V 4 + V 5 * V 5 +
        2 * (V 6 * V 6) + 2 * (V 7 * V 7) + V 9 * V 9 - V 3 * V 4 - V 4 * V 3 +
        2 * (V 6 * V 7) + 2 * (V 7 * V 6) + V 0 * V 6 + V 6 * V 0 + V 0 * V 7 + V 7 * V 0) +
        W₉ * (V 8 * V 8) := by
  have hS : 0 ≤ V 0 ^ 2 + (V 3 - V 4) ^ 2 + V 5 ^ 2 + V 1 ^ 2 + (V 6 + V 7) ^ 2 + V 2 ^ 2 +
      V 9 ^ 2 + (V 0 + V 6 + V 7) ^ 2 := by positivity
  rw [sum_sq_gradEntryOf]
  calc _ = w * (V 0 ^ 2 + (V 3 - V 4) ^ 2 + V 5 ^ 2 + V 1 ^ 2 + (V 6 + V 7) ^ 2 + V 2 ^ 2 +
          V 9 ^ 2 + (V 0 + V 6 + V 7) ^ 2) + w * κ ^ 2 * V 8 ^ 2 := by ring
    _ ≤ W * (V 0 ^ 2 + (V 3 - V 4) ^ 2 + V 5 ^ 2 + V 1 ^ 2 + (V 6 + V 7) ^ 2 + V 2 ^ 2 +
          V 9 ^ 2 + (V 0 + V 6 + V 7) ^ 2) + W₉ * V 8 ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hw hS)
          (mul_le_mul_of_nonneg_right hw9 (sq_nonneg (V 8)))
    _ = _ := by ring

/-! ### One product of two combined factors over the nodes -/

/-- **The factor of a combination at a node.** The combination `∑ⱼ cⱼ (factor v of field j)` of
the integer node values is `∑ₗ Hₗ θₗ(b)` with the combined rounded slots
`Hₗ = ∑ⱼ cⱼ h'ⱼₗ` of the stage of `v` and the stored angular slots of the kind of `v`. For all
`n`, all rows, all nodes and factors. -/
theorem sum_mul_gradFactorInt {n : ℕ} (c : Fin n → ℝ) (Θ : ℕ → ℕ → ℕ) (X : ℕ → ℕ → ℕ)
    (b v : ℕ) :
    ∑ j, c j * (gradFactorInt Θ (X j) b v : ℝ) =
      ∑ l ∈ range 150, (∑ j, c j * (massRounded (X j (gradFactorStage v)) l : ℝ)) *
        (signedSlot 233 b (Θ (gradFactorAngular v) l) : ℝ) := by
  have e : ∀ j : Fin n, c j * (gradFactorInt Θ (X j) b v : ℝ) =
      ∑ l ∈ range 150, c j * (massRounded (X j (gradFactorStage v)) l : ℝ) *
        (signedSlot 233 b (Θ (gradFactorAngular v) l) : ℝ) := by
    intro j
    unfold gradFactorInt
    push_cast
    rw [Finset.mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [sum_congr rfl fun j _ ↦ e j, Finset.sum_comm]
  exact sum_congr rfl fun l _ ↦ by rw [Finset.sum_mul]

/-- **One product of two combined factors over the nodes against the stored form.** For sound
columns, a matrix `m < 11` and two factors `v`, `v'` whose angular kinds are the kinds of the
rows and of the columns of `m`, with stages `s₁`, `s₂`: the sum over the 613 nodes with the
weights of `m` of the product of the two combined factors is within
`2^(s-1) (150 · 2⁶⁶ ∑ⱼ |cⱼ|)²` of `2^s ∑ᵢ ∑ⱼ cᵢ cⱼ gradTerm X G i j s₁ s₂ m`, with
`s = gradMatrixShift m`. For all `n`, all rows and all `c`. -/
theorem abs_sum_nodes_factor_sub_gradTerm_le {n : ℕ} {Ω : ℕ → ℕ → ℕ} {Θ G : ℕ → ℕ → ℕ}
    (hG : GradColumnsSound Ω Θ G) (X : ℕ → ℕ → ℕ) (c : Fin n → ℝ) (m v v' s₁ s₂ : ℕ)
    (hm : m < 11) (hv : gradFactorAngular v = gradMatrixRowKind m)
    (hv' : gradFactorAngular v' = gradMatrixColKind m) (hs₁ : gradFactorStage v = s₁)
    (hs₂ : gradFactorStage v' = s₂) :
    |∑ b ∈ range 613, (Ω m b : ℝ) *
        ((∑ j, c j * (gradFactorInt Θ (X j) b v : ℝ)) *
          ∑ j, c j * (gradFactorInt Θ (X j) b v' : ℝ)) -
      2 ^ gradMatrixShift m * ∑ i, ∑ j, c i * c j * (gradTerm X G i j s₁ s₂ m : ℝ)| ≤
      2 ^ (gradMatrixShift m - 1) * (150 * 2 ^ 66 * ∑ j, |c j|) ^ 2 := by
  subst hs₁ hs₂
  have hA : ∀ s : ℕ, ∑ l ∈ range 150, |∑ j, c j * (massRounded (X j s) l : ℝ)| ≤
      150 * 2 ^ 66 * ∑ j, |c j| := by
    intro s
    have h := sum_abs_sum_mul_le c (fun j l ↦ (massRounded (X j s) l : ℝ)) (B := 2 ^ 66) 150
      (fun j l ↦ by exact_mod_cast abs_massRounded_le (X j s) l)
    calc ∑ l ∈ range 150, |∑ j, c j * (massRounded (X j s) l : ℝ)|
        ≤ ((150 : ℕ) : ℝ) * (2 ^ 66 * ∑ j, |c j|) := h
      _ = 150 * 2 ^ 66 * ∑ j, |c j| := by push_cast; ring
  have hA0 : 0 ≤ 150 * 2 ^ 66 * ∑ j, |c j| :=
    mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ abs_nonneg (c j))
  have h := abs_sum_nodes_sub_storedForm_le hG hm
    (fun l ↦ ∑ j, c j * (massRounded (X j (gradFactorStage v)) l : ℝ))
    (fun l ↦ ∑ j, c j * (massRounded (X j (gradFactorStage v')) l : ℝ))
  rw [← hv, ← hv'] at h
  simp only [sum_mul_gradFactorInt]
  rw [sum_sum_mul_mul_gradTerm hG X c (gradFactorStage v) (gradFactorStage v') hm]
  refine h.trans ?_
  calc _ ≤ 2 ^ (gradMatrixShift m - 1) * (150 * 2 ^ 66 * ∑ j, |c j|) *
          (150 * 2 ^ 66 * ∑ j, |c j|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hA (gradFactorStage v)) (by positivity))
          (hA (gradFactorStage v')) (sum_nonneg fun l _ ↦ abs_nonneg _)
          (mul_nonneg (by positivity) hA0)
    _ = 2 ^ (gradMatrixShift m - 1) * (150 * 2 ^ 66 * ∑ j, |c j|) ^ 2 := by ring

/-- The case of a stored matrix other than `9` of `abs_sum_nodes_factor_sub_gradTerm_le`: the
shift is `94`, so the product over the nodes is within `2⁹³ (150 · 2⁶⁶ ∑ⱼ |cⱼ|)²` of `2⁹⁴` times
the stored form. -/
theorem abs_sum_nodes_factor_sub_gradTerm_le_of_ne {n : ℕ} {Ω : ℕ → ℕ → ℕ} {Θ G : ℕ → ℕ → ℕ}
    (hG : GradColumnsSound Ω Θ G) (X : ℕ → ℕ → ℕ) (c : Fin n → ℝ) (m v v' s₁ s₂ : ℕ)
    (hm : m < 11) (hm9 : m ≠ 9) (hv : gradFactorAngular v = gradMatrixRowKind m)
    (hv' : gradFactorAngular v' = gradMatrixColKind m) (hs₁ : gradFactorStage v = s₁)
    (hs₂ : gradFactorStage v' = s₂) :
    |∑ b ∈ range 613, (Ω m b : ℝ) *
        ((∑ j, c j * (gradFactorInt Θ (X j) b v : ℝ)) *
          ∑ j, c j * (gradFactorInt Θ (X j) b v' : ℝ)) -
      2 ^ 94 * ∑ i, ∑ j, c i * c j * (gradTerm X G i j s₁ s₂ m : ℝ)| ≤
      2 ^ 93 * (150 * 2 ^ 66 * ∑ j, |c j|) ^ 2 := by
  have h := abs_sum_nodes_factor_sub_gradTerm_le hG X c m v v' s₁ s₂ hm hv hv' hs₁ hs₂
  rw [gradMatrixShift_of_ne hm9, show 94 - 1 = 93 from rfl] at h
  exact h

/-- The case of the stored matrix `9` of `abs_sum_nodes_factor_sub_gradTerm_le`: the shift is
`218 = 94 + 124`, so the product over the nodes divided by `2¹²⁴` is within
`2⁹³ (150 · 2⁶⁶ ∑ⱼ |cⱼ|)²` of `2⁹⁴` times the stored form. -/
theorem abs_sum_nodes_factor_nine_sub_gradTerm_le {n : ℕ} {Ω : ℕ → ℕ → ℕ} {Θ G : ℕ → ℕ → ℕ}
    (hG : GradColumnsSound Ω Θ G) (X : ℕ → ℕ → ℕ) (c : Fin n → ℝ) (v v' s₁ s₂ : ℕ)
    (hv : gradFactorAngular v = gradMatrixRowKind 9)
    (hv' : gradFactorAngular v' = gradMatrixColKind 9) (hs₁ : gradFactorStage v = s₁)
    (hs₂ : gradFactorStage v' = s₂) :
    |(∑ b ∈ range 613, (Ω 9 b : ℝ) *
        ((∑ j, c j * (gradFactorInt Θ (X j) b v : ℝ)) *
          ∑ j, c j * (gradFactorInt Θ (X j) b v' : ℝ))) / 2 ^ 124 -
      2 ^ 94 * ∑ i, ∑ j, c i * c j * (gradTerm X G i j s₁ s₂ 9 : ℝ)| ≤
      2 ^ 93 * (150 * 2 ^ 66 * ∑ j, |c j|) ^ 2 := by
  have h := abs_sum_nodes_factor_sub_gradTerm_le hG X c 9 v v' s₁ s₂ (by norm_num) hv hv'
    hs₁ hs₂
  rw [gradMatrixShift_nine, show 218 - 1 = 217 from rfl] at h
  have h2 : (0 : ℝ) < 2 ^ 124 := by positivity
  have e : ∀ x t : ℝ, x / 2 ^ 124 - 2 ^ 94 * t = (x - 2 ^ 218 * t) / 2 ^ 124 :=
    fun x t ↦ by ring
  rw [e, abs_div, abs_of_pos h2, div_le_iff₀ h2]
  exact h.trans (le_of_eq (by ring))

/-! ### The row form at the nodes -/

/-- **The row form of the gradient at the nodes of the rule in `θ`.** Let the columns `G` be
sound for the rows `Θ` and the node weights `Ω`, and let the matrices other than `9` have the
node weights `Ω 0` at the 613 nodes. Let `K > 0` and let `w'`, `κ` be such that at every node
`b < 613`: `w' b ≤ Ω 0 b / K` and `w' b · (κ b)² ≤ Ω 9 b / (2¹²⁴ K)`. No sign of `w' b` is
asked. Then for all rounded stages `X j s` of `n` fields and all
real `c`: the sum over the nodes `b < 613` of `w' b` times the sum over the nine entries `p` of
the squares of `∑ⱼ cⱼ gradEntryOf (κ b) (the ten integer factors of field j at b) p` is at most
`(2⁹⁴ ∑ᵢ ∑ⱼ cᵢ cⱼ gradRowGramOf X G i j + 23 · 2⁹³ (150 · 2⁶⁶)² n ∑ⱼ cⱼ²) / K`.

Scope: all sound columns, all such weights, all numbers of fields, all rows, all `c`. It is the
step of (4.80) from the node values in `θ` to the integer row Gram matrix; the twin for the mass
is `sum_quarterSinWeight_mul_sq_le_massEntry_grid`.

Idea: the entries of a combination are the entries of the combined factors
(`sum_mul_gradEntryOf`). At a node the two bounds on the weight give the eighteen products of
`gradRowGramOf` (`weight_mul_sum_sq_gradEntryOf_le`). Each product over the nodes is `2⁹⁴` times
its stored form up to `2⁹³ (150 · 2⁶⁶ ∑ⱼ |cⱼ|)²` (`abs_sum_nodes_factor_sub_gradTerm_le`), the
sum of the absolute coefficients is `23`, and `(∑ⱼ |cⱼ|)² ≤ n ∑ⱼ cⱼ²`. -/
theorem sum_weight_mul_sum_sq_gradEntryOf_le {n : ℕ} {Ω : ℕ → ℕ → ℕ} {Θ G : ℕ → ℕ → ℕ}
    (hG : GradColumnsSound Ω Θ G) (w' κ : ℕ → ℝ) {K : ℝ} (hK : 0 < K)
    (hΩ : ∀ m < 11, m ≠ 9 → ∀ b < 613, Ω m b = Ω 0 b)
    (hw : ∀ b < 613, w' b ≤ (Ω 0 b : ℝ) / K)
    (hw9 : ∀ b < 613, w' b * κ b ^ 2 ≤ (Ω 9 b : ℝ) / (K * 2 ^ 124))
    (X : ℕ → ℕ → ℕ) (c : Fin n → ℝ) :
    ∑ b ∈ range 613, w' b * ∑ p : Fin 3 × Fin 3,
        (∑ j : Fin n, c j *
          gradEntryOf (κ b) (fun v ↦ (gradFactorInt Θ (X j) b v : ℝ)) p.1 p.2) ^ 2 ≤
      (2 ^ 94 * ∑ i : Fin n, ∑ j : Fin n, c i * c j * (gradRowGramOf X G i j : ℝ) +
        23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * n * ∑ j, c j ^ 2) / K := by
  -- the combined factors `Φ v b`, the products `F m v v' b` at a node, their sums `P m v v'`
  -- over the nodes, the stored forms `T s₁ s₂ m`, and the error `E` of one product
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℕ → ℝ, ∀ v b,
      Φ v b = ∑ j, c j * (gradFactorInt Θ (X j) b v : ℝ) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → ℕ → ℕ → ℝ, ∀ m v v' b,
      F m v v' b = (Ω m b : ℝ) * (Φ v b * Φ v' b) := ⟨_, fun _ _ _ _ ↦ rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → ℕ → ℝ, ∀ m v v',
      P m v v' = ∑ b ∈ range 613, (Ω m b : ℝ) *
        ((∑ j, c j * (gradFactorInt Θ (X j) b v : ℝ)) *
          ∑ j, c j * (gradFactorInt Θ (X j) b v' : ℝ)) := ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℕ → ℝ, ∀ s₁ s₂ m,
      T s₁ s₂ m = ∑ i, ∑ j, c i * c j * (gradTerm X G i j s₁ s₂ m : ℝ) :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 2 ^ 93 * (150 * 2 ^ 66 * ∑ j, |c j|) ^ 2 := ⟨_, rfl⟩
  have hFP : ∀ m v v', ∑ b ∈ range 613, F m v v' b = P m v v' := fun m v v' ↦ by
    rw [hP]
    exact sum_congr rfl fun b _ ↦ by rw [hF, hΦ, hΦ]
  -- step 1: the entries of the combination are the entries of the combined factors
  have hlin : ∀ (b : ℕ) (i k : Fin 3),
      ∑ j, c j * gradEntryOf (κ b) (fun v ↦ (gradFactorInt Θ (X j) b v : ℝ)) i k =
        gradEntryOf (κ b) (fun v ↦ Φ v b) i k := fun b i k ↦
    (sum_mul_gradEntryOf univ c (κ b) (fun j v ↦ (gradFactorInt Θ (X j) b v : ℝ)) i k).trans
      (congrArg (fun V ↦ gradEntryOf (κ b) V i k) (funext fun v ↦ (hΦ v b).symm))
  -- step 2: at a node, the eighteen products with the weights of their matrices
  have hnode : ∀ b ∈ range 613, w' b * ∑ p : Fin 3 × Fin 3,
      (∑ j : Fin n, c j *
        gradEntryOf (κ b) (fun v ↦ (gradFactorInt Θ (X j) b v : ℝ)) p.1 p.2) ^ 2 ≤
      (2 * F 0 0 0 b + F 1 1 1 b + F 2 2 2 b + F 3 3 3 b + F 1 4 4 b + F 2 5 5 b +
        2 * F 6 6 6 b + 2 * F 0 7 7 b + F 9 8 8 b / 2 ^ 124 + F 10 9 9 b - F 4 3 4 b -
        F 5 4 3 b + 2 * F 7 6 7 b + 2 * F 8 7 6 b + F 8 0 6 b + F 7 6 0 b + F 0 0 7 b +
        F 0 7 0 b) / K := by
    intro b hb
    have hb' : b < 613 := mem_range.mp hb
    simp only [hlin]
    refine (weight_mul_sum_sq_gradEntryOf_le (hw b hb') (hw9 b hb') fun v ↦ Φ v b).trans
      (le_of_eq ?_)
    simp only [hF]
    rw [hΩ 1 (by norm_num) (by norm_num) b hb', hΩ 2 (by norm_num) (by norm_num) b hb',
      hΩ 3 (by norm_num) (by norm_num) b hb', hΩ 4 (by norm_num) (by norm_num) b hb',
      hΩ 5 (by norm_num) (by norm_num) b hb', hΩ 6 (by norm_num) (by norm_num) b hb',
      hΩ 7 (by norm_num) (by norm_num) b hb', hΩ 8 (by norm_num) (by norm_num) b hb',
      hΩ 10 (by norm_num) (by norm_num) b hb']
    ring
  have hsum : ∑ b ∈ range 613, w' b * ∑ p : Fin 3 × Fin 3,
      (∑ j : Fin n, c j *
        gradEntryOf (κ b) (fun v ↦ (gradFactorInt Θ (X j) b v : ℝ)) p.1 p.2) ^ 2 ≤
      (2 * P 0 0 0 + P 1 1 1 + P 2 2 2 + P 3 3 3 + P 1 4 4 + P 2 5 5 + 2 * P 6 6 6 +
        2 * P 0 7 7 + P 9 8 8 / 2 ^ 124 + P 10 9 9 - P 4 3 4 - P 5 4 3 + 2 * P 7 6 7 +
        2 * P 8 7 6 + P 8 0 6 + P 7 6 0 + P 0 0 7 + P 0 7 0) / K := by
    refine (sum_le_sum hnode).trans (le_of_eq ?_)
    rw [← Finset.sum_div, sum_range_gradCombination 613 (2 ^ 124) F]
    simp only [hFP]
  -- steps 3 to 6: each product over the nodes against its stored form
  have hterm : ∀ m v v' s₁ s₂ : ℕ, m < 11 → m ≠ 9 →
      gradFactorAngular v = gradMatrixRowKind m → gradFactorAngular v' = gradMatrixColKind m →
      gradFactorStage v = s₁ → gradFactorStage v' = s₂ →
      |P m v v' - 2 ^ 94 * T s₁ s₂ m| ≤ E := by
    intro m v v' s₁ s₂ hm hm9 hv hv' hs₁ hs₂
    rw [hP, hT, hE]
    exact abs_sum_nodes_factor_sub_gradTerm_le_of_ne hG X c m v v' s₁ s₂ hm hm9 hv hv' hs₁ hs₂
  -- step 7: the eighteen terms (matrix, two factors, two stages)
  have h1 := hterm 0 0 0 0 0 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h2 := hterm 1 1 1 1 1 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h3 := hterm 2 2 2 2 2 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h4 := hterm 3 3 3 3 3 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h5 := hterm 1 4 4 4 4 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h6 := hterm 2 5 5 5 5 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h7 := hterm 6 6 6 4 4 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h8 := hterm 0 7 7 3 3 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h9 : |P 9 8 8 / 2 ^ 124 - 2 ^ 94 * T 5 5 9| ≤ E := by
    rw [hP, hT, hE]
    exact abs_sum_nodes_factor_nine_sub_gradTerm_le hG X c 8 8 5 5 rfl rfl rfl rfl
  have h10 := hterm 10 9 9 5 5 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h11 := hterm 4 3 4 3 4 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h12 := hterm 5 4 3 4 3 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h13 := hterm 7 6 7 4 3 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h14 := hterm 8 7 6 3 4 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h15 := hterm 8 0 6 0 4 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h16 := hterm 7 6 0 4 0 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h17 := hterm 0 0 7 0 3 (by norm_num) (by norm_num) rfl rfl rfl rfl
  have h18 := hterm 0 7 0 3 0 (by norm_num) (by norm_num) rfl rfl rfl rfl
  -- the form of `gradRowGramOf` is the signed sum of the eighteen stored forms
  have hR : ∑ i, ∑ j, c i * c j * (gradRowGramOf X G i j : ℝ) =
      2 * T 0 0 0 + T 1 1 1 + T 2 2 2 + T 3 3 3 + T 4 4 1 + T 5 5 2 + 2 * T 4 4 6 +
        2 * T 3 3 0 + T 5 5 9 + T 5 5 10 - T 3 4 4 - T 4 3 5 + 2 * T 4 3 7 + 2 * T 3 4 8 +
        T 0 4 8 + T 4 0 7 + T 0 3 0 + T 3 0 0 := by
    simp only [hT, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    unfold gradRowGramOf
    push_cast
    ring
  -- step 5: the inequality of Cauchy and Schwarz for the error
  have h3' : (∑ j, |c j|) ^ 2 ≤ n * ∑ j, c j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := fun j ↦ |c j|)
    simpa only [card_univ, Fintype.card_fin, sq_abs] using this
  have hEle : E ≤ 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * (n * ∑ j, c j ^ 2) := by
    rw [hE]
    calc 2 ^ 93 * (150 * 2 ^ 66 * ∑ j, |c j|) ^ 2
        = 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * (∑ j, |c j|) ^ 2 := by ring
      _ ≤ 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * (n * ∑ j, c j ^ 2) :=
          mul_le_mul_of_nonneg_left h3' (by positivity)
  -- the sum of the eighteen bounds; the absolute coefficients add up to `23`
  refine hsum.trans (div_le_div_of_nonneg_right ?_ hK.le)
  rw [hR]
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).2, (abs_le.mp h3).2, (abs_le.mp h4).2,
    (abs_le.mp h5).2, (abs_le.mp h6).2, (abs_le.mp h7).2, (abs_le.mp h8).2, (abs_le.mp h9).2,
    (abs_le.mp h10).2, (abs_le.mp h11).1, (abs_le.mp h12).1, (abs_le.mp h13).2,
    (abs_le.mp h14).2, (abs_le.mp h15).2, (abs_le.mp h16).2, (abs_le.mp h17).2,
    (abs_le.mp h18).2, hEle]

end NavierStokes.Nonuniqueness.FiniteRank
