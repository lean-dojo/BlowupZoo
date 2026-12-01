/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.FiniteRankBounds
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Vectors
public import NavierStokes.Nonuniqueness.Ball.QGram.NodeSound
public import Upstream.SymLean.Numerics.SandwichLDL

/-!
# The bounds of the map `G^U` from a total of the node family and dense checks

## Motivation

The node family of the fields `Q ψ̄_j` ends in one natural number, the total `T` of the weighted
pair rows over the `1280` nodes. The bounds (4.79), (4.80), (4.83), (4.84) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) are statements about all square integrable fields. Which exact
checks on `T` give them, once the Gram entries of the fields `q_j^U` are known to be near the
numbers read from `T`?

## The idea

The entry `(i, j)` of the Gram matrix of the fields `q_j^U = Q ψ̄_j / λ̄_j` is read from `T` as a
rational number: the slot of the pair over the product of the two eigenvalues. Rounded to the
grid `2⁻⁴⁰` these numbers give two integer matrices, the centre of `5.25 I - G` and an upper
matrix `U` of `G` with a small multiple of the identity added. For (4.84) the dense `LDLᵀ` check
of the centre bounds the largest eigenvalue of `G`. For the spectral bounds of Remark 8 the
upper matrix `U` and an upper matrix `V` of the second family enter the integer matrix of
`t U - U V U`, whose dense check is exact, and a second check of `U` shows that `U` is onto.
These are the tests of the authors' code, run by the kernel on integers.

## Main results

All for one example, the November data, and every total `T` and error `e` that satisfy the
hypotheses.

* `evenQGramQ T`, `evenQCenter T`, `evenQUpper T`: the rational Gram entries read from `T`, the
  centre of `5.25 I - G` and the upper matrix of `G` on the grid `2⁻⁴⁰`.
* `even_coefficients_le_of_enclosure`: `EvenCoefficientsLe` from
  `|∫ ⟨q_a, q_b⟩ - evenQGramQ T a b| ≤ e` and the dense check of the centre with
  `18 (e + 2⁻⁴⁰) ≤ τ`.
* `integral_norm_sq_sum_smul_qEven_le_evenQUpper`: the upper matrix is above the Gram matrix.
* `evenQUpper_facts`: the three matrix hypotheses of the spectral bounds of Remark 8 from the
  enclosure and two dense checks, for any integer matrix `V` and any rational `t`.
* `even_amplification_le_of_ldltCheck`, `even_grad_amplification_le_of_ldltCheck`,
  `even_forcing_le_of_ldltCheck`: `EvenAmplificationLe`, `EvenGradAmplificationLe`, `EvenForcingLe`
  from the same enclosure, an integer upper matrix `V` of the second family, and the two dense
  checks.

## Relations

`even_coefficients_le_of_ldltCheck`, `even_amplification_le_of_upper`,
`even_grad_amplification_le_of_upper`, `even_forcing_le_of_upper`
(`Candidates/FiniteRankBounds.lean`); `Selfsimilar.integral_norm_sq_sum_smul_le_upperMatrix`;
`CAS.Numerics.dotProduct_mulVec_mulVec_le_of_ldltCheck`, `mulVec_surjective_of_ldltCheck` (staged,
`Upstream/SymLean/Numerics/SandwichLDL.lean`). The numerators `evenK6Lam` of the eigenvalues are the
ball lane's (`ExactCert/Capture/Even/Vectors.lean`), and `pairIdx` is level 8's. The enclosure
`henc` is `evenQ_gram_enclosure` (`Forcing/EvenQEnclosure.lean`), from the rule of
`Forcing/EvenQRule.lean`; the total is `ExactCert/EvenQGram/Total.lean`, and
`ExactCert/EvenQGram/Bound.lean` has the checks of `evenQCenter` and `evenQUpper`.

## What stays open

The enclosure `henc` and the upper matrices `V` of the fields `φⱼ^U`, `∇φⱼ^U`, `Fⱼ^U` are
hypotheses here. (4.77) uses the trace of a product of two Gram matrices and is not covered by
these checks.
-/

@[expose] public noncomputable section

open MeasureTheory CAS.Numerics
open NavierStokes.Nonuniqueness.Ball
open scoped RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Exact.November

/-- The entry `(i, j)` of the Gram matrix of the fields `qⱼ^U` as a rational number read from a
total `T` of the node family: the rational part of the pair `(min i j, max i j)`, in signed slots
of `256` bits on the grid `2 ^ (-168)`, over the product of the two eigenvalues, whose numerators
`evenK6Lam` are on the grid `2 ^ (-54)`. -/
def evenQGramQ (T : ℕ) (i j : Fin 18) : ℚ :=
  (signedSlot 256 (2 * pairIdx 18 (min i j) (max i j)) T : ℚ) /
    (2 ^ 60 * ((evenK6Lam i : ℚ) * evenK6Lam j))

/-- The centre of `5.25 I` minus the Gram matrix, on the grid `2 ^ (-40)`, rounded down. -/
def evenQCenter (T : ℕ) (i j : Fin 18) : ℤ :=
  ⌊(2 ^ 40 : ℚ) * ((if i = j then 21 / 4 else 0) - evenQGramQ T i j)⌋

/-- The centre as a function of natural numbers, zero outside `18 × 18`: the form that the
proposal of a factor reads. -/
def evenQCenterN (T : ℕ) (i j : ℕ) : ℤ :=
  if h : i < 18 ∧ j < 18 then evenQCenter T ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The rational Gram entries are symmetric. -/
theorem evenQGramQ_comm (T : ℕ) (i j : Fin 18) : evenQGramQ T i j = evenQGramQ T j i := by
  unfold evenQGramQ
  rw [min_comm, max_comm, mul_comm (evenK6Lam i : ℚ)]

/-- The Gram matrix of the fields `qⱼ^U` is symmetric. -/
theorem integral_inner_qEven_comm (i j : Fin 18) :
    ∫ x, ⟪qEven i x, qEven j x⟫ = ∫ x, ⟪qEven j x, qEven i x⟫ :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)

/-- **(4.84) from an enclosure of the Gram matrix at the entries read from a total.** If
`|∫ ⟨q_a, q_b⟩ - evenQGramQ T a b| ≤ e` for all `a ≤ b` and the dense check of the centre
`evenQCenter T` passes with `18 (e + 2 ^ (-40)) ≤ τ`, then `Θ_Q^U ≤ 5.25`. -/
theorem even_coefficients_le_of_enclosure {T : ℕ} {e : ℝ}
    (henc : ∀ a b : Fin 18, a ≤ b →
      |(∫ x, ⟪qEven a x, qEven b x⟫) - (evenQGramQ T a b : ℝ)| ≤ e)
    {L : Fin 18 → Fin 18 → ℤ} {d : Fin 18 → ℕ} {τ : ℚ}
    (hldl : ldltCheck (evenQCenter T) L d 40 τ = true)
    (hε : 18 * (e + 1 / 2 ^ 40) ≤ τ) : EvenCoefficientsLe := by
  refine even_coefficients_le_of_ldltCheck hldl (ε := e + 1 / 2 ^ 40) (fun i j ↦ ?_) hε
  have henc' : |(∫ x, ⟪qEven i x, qEven j x⟫) - (evenQGramQ T i j : ℝ)| ≤ e := by
    rcases le_total i j with h | h
    · exact henc i j h
    · rw [evenQGramQ_comm, integral_inner_qEven_comm]
      exact henc j i h
  obtain ⟨x, hx⟩ : ∃ x : ℚ,
      x = (2 ^ 40 : ℚ) * ((if i = j then 21 / 4 else 0) - evenQGramQ T i j) := ⟨_, rfl⟩
  have hM : evenQCenter T i j = ⌊x⌋ := by rw [hx, evenQCenter]
  have hfl : |(x : ℝ) - ((⌊x⌋ : ℤ) : ℝ)| ≤ 1 := by
    have h1 : ((⌊x⌋ : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast Int.floor_le x
    have h2 : (x : ℝ) < ((⌊x⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one x
    rw [abs_le]
    constructor <;> linarith
  have hxR : (x : ℝ) =
      2 ^ 40 * ((if i = j then (525 / 100 : ℝ) else 0) - (evenQGramQ T i j : ℝ)) := by
    rw [hx]
    push_cast
    split_ifs <;> norm_num
  have hid : (if i = j then (525 / 100 : ℝ) else 0) - (∫ x, ⟪qEven i x, qEven j x⟫) -
      (evenQCenter T i j : ℝ) / 2 ^ 40 =
      -((∫ x, ⟪qEven i x, qEven j x⟫) - (evenQGramQ T i j : ℝ)) +
        ((x : ℝ) - ((⌊x⌋ : ℤ) : ℝ)) / 2 ^ 40 := by
    rw [hM, hxR]
    field_simp
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]
    exact henc'
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    exact div_le_div_of_nonneg_right hfl (by positivity)


/-! ### The upper matrix of the Gram matrix -/

/-- The upper matrix of the Gram matrix of the fields `qⱼ^U` on the grid `2 ^ (-40)`: the
entries read from a total, rounded down, with `2 ^ 22` units added on the diagonal. -/
def evenQUpper (T : ℕ) (i j : Fin 18) : ℤ :=
  ⌊(2 ^ 40 : ℚ) * evenQGramQ T i j⌋ + if i = j then 2 ^ 22 else 0

/-- The upper matrix as a function of natural numbers, zero outside `18 × 18`: the form that
the proposal of a factor reads. -/
def evenQUpperN (T : ℕ) (i j : ℕ) : ℤ :=
  if h : i < 18 ∧ j < 18 then evenQUpper T ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The upper matrix is symmetric. -/
theorem evenQUpper_comm (T : ℕ) (i j : Fin 18) : evenQUpper T i j = evenQUpper T j i := by
  unfold evenQUpper
  rw [evenQGramQ_comm T i j]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- **The upper matrix is above the Gram matrix of the fields `qⱼ^U`.** If
`|∫ ⟨q_a, q_b⟩ - evenQGramQ T a b| ≤ e` for all `a ≤ b` and `18 (e + 2 ^ (-40)) ≤ 2 ^ (-18)`,
then `∫ |∑ₖ xₖ qₖ|² ≤ xᵀ U x` for all `x`, with `U = evenQUpper T / 2 ^ 40`: the hypothesis `hU`
of the spectral bounds of Remark 8. -/
theorem integral_norm_sq_sum_smul_qEven_le_evenQUpper {T : ℕ} {e : ℝ}
    (henc : ∀ a b : Fin 18, a ≤ b →
      |(∫ x, ⟪qEven a x, qEven b x⟫) - (evenQGramQ T a b : ℝ)| ≤ e)
    (he : 18 * (e + 1 / 2 ^ 40) ≤ 2 ^ 22 / 2 ^ 40) (x : Fin 18 → ℝ) :
    ∫ y, ‖∑ k, x k • qEven k y‖ ^ 2 ≤
      x ⬝ᵥ (Matrix.of fun i j ↦ (evenQUpper T i j : ℝ) / 2 ^ 40) *ᵥ x := by
  set C : Matrix (Fin 18) (Fin 18) ℝ :=
    Matrix.of fun i j ↦ ((⌊(2 ^ 40 : ℚ) * evenQGramQ T i j⌋ : ℤ) : ℝ) / 2 ^ 40 with hC
  set E : Matrix (Fin 18) (Fin 18) ℝ := Matrix.of fun _ _ ↦ e + 1 / 2 ^ 40 with hE
  have hCE : ∀ i j, |(∫ x, ⟪qEven i x, qEven j x⟫) - C i j| ≤ E i j := by
    intro i j
    have henc' : |(∫ x, ⟪qEven i x, qEven j x⟫) - (evenQGramQ T i j : ℝ)| ≤ e := by
      rcases le_total i j with h | h
      · exact henc i j h
      · rw [evenQGramQ_comm, integral_inner_qEven_comm]
        exact henc j i h
    obtain ⟨y, hy⟩ : ∃ y : ℚ, y = (2 ^ 40 : ℚ) * evenQGramQ T i j := ⟨_, rfl⟩
    have hfl : |(y : ℝ) - ((⌊y⌋ : ℤ) : ℝ)| ≤ 1 := by
      have h1 : ((⌊y⌋ : ℤ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast Int.floor_le y
      have h2 : (y : ℝ) < ((⌊y⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one y
      rw [abs_le]
      constructor <;> linarith
    have hyR : (y : ℝ) = 2 ^ 40 * (evenQGramQ T i j : ℝ) := by
      rw [hy]
      push_cast
      ring
    have hid : (∫ x, ⟪qEven i x, qEven j x⟫) - C i j =
        ((∫ x, ⟪qEven i x, qEven j x⟫) - (evenQGramQ T i j : ℝ)) +
          ((y : ℝ) - ((⌊y⌋ : ℤ) : ℝ)) / 2 ^ 40 := by
      simp only [hC, Matrix.of_apply]
      rw [← hy, hyR]
      field_simp
      ring
    rw [hid]
    simp only [hE, Matrix.of_apply]
    refine (abs_add_le _ _).trans (add_le_add henc' ?_)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    exact div_le_div_of_nonneg_right hfl (by positivity)
  have h1 := Selfsimilar.integral_norm_sq_sum_smul_le_upperMatrix qEven memLp_two_qEven hCE
    (p := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos) x
  refine h1.trans ?_
  have hU : (Matrix.of fun i j ↦ (evenQUpper T i j : ℝ) / 2 ^ 40) =
      C + Matrix.diagonal fun _ : Fin 18 ↦ (2 ^ 22 / 2 ^ 40 : ℝ) := by
    ext i j
    simp only [hC, evenQUpper, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h]
      push_cast
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      push_cast
      ring
  have hw : ∀ i, schurWeight E (fun _ ↦ (1 : ℝ)) i = 18 * (e + 1 / 2 ^ 40) := fun i ↦ by
    unfold schurWeight
    simp only [hE, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hU, upperMatrix, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_diagonal_mulVec, dotProduct_diagonal_mulVec]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [hw i]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)


/-! ### The spectral bounds from the upper matrix and dense checks -/

/-- **The three matrix facts of the spectral bounds.** Let the Gram entries of the fields `qⱼ^U`
be within `e` of the rationals read from a total `T`, with `18 (e + 2⁻⁴⁰) ≤ 2⁻¹⁸`, and let the
dense checks of
`t U - U V U` (shift `0`, `t = tn / td`) and of `U` (shift `τ > 0`) pass, for
`U = evenQUpper T / 2 ^ 40` and an integer matrix `V = Vz / 2 ^ b`. Then `U` is above the Gram
matrix of the `qⱼ^U`, `(U x)ᵀ V (U x) ≤ t xᵀ U x` for all `x`, and `U` is onto: the hypotheses
`hU`, `hcert`, `hsurj` of the bounds of Remark 8. -/
theorem evenQUpper_facts {T : ℕ} {e : ℝ}
    (henc : ∀ a b : Fin 18, a ≤ b →
      |(∫ x, ⟪qEven a x, qEven b x⟫) - (evenQGramQ T a b : ℝ)| ≤ e)
    (he : 18 * (e + 1 / 2 ^ 40) ≤ 2 ^ 22 / 2 ^ 40) {Vz : Fin 18 → Fin 18 → ℤ} {b : ℕ}
    {tn td : ℤ} (htd : 0 < td) {L L' : Fin 18 → Fin 18 → ℤ} {d d' : Fin 18 → ℕ} {τ : ℚ}
    (hK : ldltCheck (sandwichResidual (evenQUpper T) Vz 40 b tn td) L d (2 * 40 + b) 0 = true)
    (hU : ldltCheck (evenQUpper T) L' d' 40 τ = true) (hτ : 0 < τ) :
    (∀ x : Fin 18 → ℝ, ∫ y, ‖∑ k, x k • qEven k y‖ ^ 2 ≤
        x ⬝ᵥ (Matrix.of fun i j ↦ (evenQUpper T i j : ℝ) / 2 ^ 40) *ᵥ x) ∧
      (∀ x : Fin 18 → ℝ,
        ((Matrix.of fun i j ↦ (evenQUpper T i j : ℝ) / 2 ^ 40) *ᵥ x) ⬝ᵥ
            (Matrix.of fun i j ↦ (Vz i j : ℝ) / 2 ^ b) *ᵥ
              ((Matrix.of fun i j ↦ (evenQUpper T i j : ℝ) / 2 ^ 40) *ᵥ x) ≤
          (tn : ℝ) / td * (x ⬝ᵥ (Matrix.of fun i j ↦ (evenQUpper T i j : ℝ) / 2 ^ 40) *ᵥ x)) ∧
      Function.Surjective (Matrix.of fun i j ↦ (evenQUpper T i j : ℝ) / 2 ^ 40).mulVec :=
  ⟨integral_norm_sq_sum_smul_qEven_le_evenQUpper henc he,
    dotProduct_mulVec_mulVec_le_of_ldltCheck htd (evenQUpper_comm T) hK,
    mulVec_surjective_of_ldltCheck hU hτ⟩

/-- **(4.79) from the upper matrix of the Gram matrix and two dense checks.** With the
hypotheses of `evenQUpper_facts` for `t = 4.29²` and `V = Vz / 2 ^ b` above the Gram matrix of
the fields `φⱼ^U`: `Θ_φ^U ≤ 4.29`. -/
theorem even_amplification_le_of_ldltCheck {T : ℕ} {e : ℝ}
    (henc : ∀ a b : Fin 18, a ≤ b →
      |(∫ x, ⟪qEven a x, qEven b x⟫) - (evenQGramQ T a b : ℝ)| ≤ e)
    (he : 18 * (e + 1 / 2 ^ 40) ≤ 2 ^ 22 / 2 ^ 40) {Vz : Fin 18 → Fin 18 → ℤ} {b : ℕ}
    (hV : ∀ c : Fin 18 → ℝ, ∫ y, ‖∑ k, c k • phiEven k y‖ ^ 2 ≤
      c ⬝ᵥ (Matrix.of fun i j ↦ (Vz i j : ℝ) / 2 ^ b) *ᵥ c)
    {L L' : Fin 18 → Fin 18 → ℤ} {d d' : Fin 18 → ℕ} {τ : ℚ}
    (hK : ldltCheck (sandwichResidual (evenQUpper T) Vz 40 b (429 ^ 2) (100 ^ 2)) L d
      (2 * 40 + b) 0 = true)
    (hU : ldltCheck (evenQUpper T) L' d' 40 τ = true) (hτ : 0 < τ) : EvenAmplificationLe := by
  obtain ⟨h1, h2, h3⟩ := evenQUpper_facts henc he (by norm_num) hK hU hτ
  have ht : (((429 ^ 2 : ℤ) : ℝ) / ((100 ^ 2 : ℤ) : ℝ)) = (429 / 100) ^ 2 := by norm_num
  rw [ht] at h2
  exact even_amplification_le_of_upper h1 hV h2 h3

/-- **(4.80) from the upper matrix of the Gram matrix and two dense checks**: as
`even_amplification_le_of_ldltCheck`, with `V` above the Gram matrix of the gradients `∇φⱼ^U` and
`4.8²`. -/
theorem even_grad_amplification_le_of_ldltCheck {T : ℕ} {e : ℝ}
    (henc : ∀ a b : Fin 18, a ≤ b →
      |(∫ x, ⟪qEven a x, qEven b x⟫) - (evenQGramQ T a b : ℝ)| ≤ e)
    (he : 18 * (e + 1 / 2 ^ 40) ≤ 2 ^ 22 / 2 ^ 40) {Vz : Fin 18 → Fin 18 → ℤ} {b : ℕ}
    (hV : ∀ c : Fin 18 → ℝ, ∑ i : Fin 3,
      ∫ y, ‖∑ k, c k • fderiv ℝ (phiEven k) y (EuclideanSpace.single i 1)‖ ^ 2 ≤
        c ⬝ᵥ (Matrix.of fun i j ↦ (Vz i j : ℝ) / 2 ^ b) *ᵥ c)
    {L L' : Fin 18 → Fin 18 → ℤ} {d d' : Fin 18 → ℕ} {τ : ℚ}
    (hK : ldltCheck (sandwichResidual (evenQUpper T) Vz 40 b (48 ^ 2) (10 ^ 2)) L d
      (2 * 40 + b) 0 = true)
    (hU : ldltCheck (evenQUpper T) L' d' 40 τ = true) (hτ : 0 < τ) : EvenGradAmplificationLe := by
  obtain ⟨h1, h2, h3⟩ := evenQUpper_facts henc he (by norm_num) hK hU hτ
  have ht : (((48 ^ 2 : ℤ) : ℝ) / ((10 ^ 2 : ℤ) : ℝ)) = (48 / 10) ^ 2 := by norm_num
  rw [ht] at h2
  exact even_grad_amplification_le_of_upper h1 hV h2 h3

/-- **(4.83) from the upper matrix of the Gram matrix and two dense checks**: as
`even_amplification_le_of_ldltCheck`, with `V` above the Gram matrix of the fields `Fⱼ^U` and
`0.0638²`. -/
theorem even_forcing_le_of_ldltCheck {T : ℕ} {e : ℝ}
    (henc : ∀ a b : Fin 18, a ≤ b →
      |(∫ x, ⟪qEven a x, qEven b x⟫) - (evenQGramQ T a b : ℝ)| ≤ e)
    (he : 18 * (e + 1 / 2 ^ 40) ≤ 2 ^ 22 / 2 ^ 40) {Vz : Fin 18 → Fin 18 → ℤ} {b : ℕ}
    (hV : ∀ c : Fin 18 → ℝ, ∫ y, ‖∑ k, c k • forcingEven k y‖ ^ 2 ≤
      c ⬝ᵥ (Matrix.of fun i j ↦ (Vz i j : ℝ) / 2 ^ b) *ᵥ c)
    {L L' : Fin 18 → Fin 18 → ℤ} {d d' : Fin 18 → ℕ} {τ : ℚ}
    (hK : ldltCheck (sandwichResidual (evenQUpper T) Vz 40 b (638 ^ 2) ((10 ^ 4) ^ 2)) L d
      (2 * 40 + b) 0 = true)
    (hU : ldltCheck (evenQUpper T) L' d' 40 τ = true) (hτ : 0 < τ) : EvenForcingLe := by
  obtain ⟨h1, h2, h3⟩ := evenQUpper_facts henc he (by norm_num) hK hU hτ
  have ht : (((638 ^ 2 : ℤ) : ℝ) / (((10 ^ 4) ^ 2 : ℤ) : ℝ)) = (638 / 10 ^ 4) ^ 2 := by norm_num
  rw [ht] at h2
  exact even_forcing_le_of_upper h1 hV h2 h3

end NavierStokes.Nonuniqueness.Exact.November
