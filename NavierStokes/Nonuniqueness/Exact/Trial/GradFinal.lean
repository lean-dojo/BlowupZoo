/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.GradNodes
public import NavierStokes.Nonuniqueness.Exact.Trial.GradRowSums
public import NavierStokes.Nonuniqueness.Exact.Trial.GradAngularWeights
public import NavierStokes.Nonuniqueness.Exact.Trial.GradPrograms
public import NavierStokes.Nonuniqueness.Exact.Trial.MassFinal

/-!
# The gradient energy of the even inverse fields from the 302 row checks

## Motivation

(4.80) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) bounds `‖∇(G^U f)‖`.
Through Remark 8 (p. 33) it needs a matrix `V` above the Gram matrix of the gradients of the 18
fields `φ_j^U` in the order of quadratic forms: `∑ᵢ ∫ |∑ₖ cₖ ∂ᵢφₖ|² ≤ cᵀ V c` for all `c`. Which
matrix do the 302 kernel checks of the gradient rows give, and with which constants?

## The idea

The gradient energy of a combination is a sum over the nodes of the rule `304 × 613` of the
squares of the nine entries of the frame matrix of the derivative (`Exact/Trial/GramRules.lean`).
At a node the entries are `gradEntryOf` of ten factor values, and each factor value is within a
small error of the sum of the rounded slots of a first stage against level 8's stored angular
slots (`Exact/Trial/GradRows.lean`). So the node sum is at most `(1 + η)` times the node sum of
the approximations plus an error term (`Exact/Trial/NodeGram.lean`). At a `β` row the node sum
of the approximations over `θ` is at most the form of the integer row Gram matrix
(`Exact/Trial/GradNodes.lean`, with sound stored columns), and the rows add up, with their
integer weights, to the form of the summed row Gram matrix, which the 302 checks compare with
the stored matrix (`Exact/Trial/GradRowSums.lean`). What is left is the arithmetic of the
constants, the one of the mass form (`node_bound_arith`).

For the November data the scale is `22`, the grid of a factor value is `2⁻¹²⁶`, `η = 1/512`, and
the result is the matrix `κ₁ S + κ₂ I` with the stored matrix `S`,
`κ₁ = (513/512) · 11 · 3.141593² / (8 · 606 · 612 · 2⁶⁶)` and `κ₂` about `0.0233`. Almost all of
`κ₂` is the rounding of the first stages to the grid `2⁻⁴⁴` in the factor of the angular kind `3`,
whose stored slots are only known to be below `45150`.

## Main results

* `gradNodeV` (definition), `gradEntryOf_div`, `AngularRowsSound.abs_signedSlot_le`,
  `gradFactorError` (scope: all sound angular rows; all rows).
* `abs_eval_gradientTrig_sub_gradNodeV_le` (all families of decaying fields with `300 × 150`
  modes of one positive scale, all rows whose factor values are within `ε v` of the factors at
  the nodes): each gradient table at a node is within `gradEntryError ε / (8 s)` of `gradNodeV`.
* `sum_quarterSinWeight_mul_sum_sq_gradNodeV_le` (all sound stored columns for the weights of
  the rule `612`, all rows, all `n`, all `s, d > 0`): the node form of one `β` row is at most a
  multiple of the form of the integer row Gram matrix plus the rounding of the columns.
* `sum_integral_norm_sq_sum_smul_fderiv_le_gradRowGramOf` (all such families and rows, all sound
  words of the rule `606`): the gradient energy of every combination is at most the weighted
  sum of the row forms plus the node errors.
* `sum_integral_norm_sq_sum_smul_fderiv_rawInverseEven_le`,
  `sum_integral_norm_sq_sum_smul_fderiv_phiEven_le` (one example, the November data; for all
  sound stored columns and all stored values that pass the 302 checks): the bound with
  `trialGradUpper`, the hypothesis `hV` of `even_grad_amplification_le_of_upper`.

## Relations

Twin of `Exact/Trial/MassFinal.lean`. Uses `sum_integral_norm_sq_sum_smul_fderiv_le_of_nodes`
(`NodeGram.lean`), `sum_weight_mul_sum_sq_gradEntryOf_le` (`GradNodes.lean`),
`abs_gradientFactorValue_sub_rounded_le` (`GradRows.lean`),
`DecayingCoefficients.abs_eval_gradientTrig_sub_gradEntryOf_le` (`GradEntries.lean`),
`quarterSinWeight_le_gradAngularWeight`, `quarterSinWeight_mul_cos_sq_le_gradAngularWeight`
(`GradAngularWeights.lean`), `quarterTrapezoidWeight_mul_gradNodeT_sq_le` (`GradWeights.lean`),
`sum_gradOmega_mul_eq`, `gradRowSumOf_form_le` (`GradRowSums.lean`), `node_bound_arith`,
`dotProduct_smul_add_diagonal_mulVec` (`MassFinal.lean`); the rows and their bound are
`Exact.Interaction.fieldRows` and `coeffSum`, the angular rows level 8's
`EvenInteraction.evenAngularRowsSound`. `Exact/Trial/GradUpper.lean` replaces `trialGradUpper`
by an integer matrix on the grid `2⁻⁴⁰`; `ExactCert/TrialGram/GradBound.lean` applies it to the
stored values of the family.

## What stays open

The sound stored columns, the 302 checks and the sum of the row weights are hypotheses here;
they are kernel facts of `ExactCert/TrialGram/`. The dense check of `4.8² U - U V U` is in
`ExactCert/TrialGram/GradBound.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open CAS.Analysis
open NavierStokes.SpectralProfile (trigTableLiteral612)

variable {n : ℕ}

/-! ### The node values from the rounded stages -/

/-- **The node value of an entry of the frame matrix of the derivative** of field `j` at the
node `(a, b)` of the rule `304 × 613`, from the rounded stages `X j s a` and the angular rows
`Θ`: the entry `p` of `gradEntryOf` for the integer factor values `gradFactorInt`, over
`8 s d`, where `1 / d` is the grid of a factor value. -/
def gradNodeV (s d : ℝ) (Θ : ℕ → ℕ → ℕ) (X : ℕ → ℕ → ℕ → ℕ) (j : Fin n) (p : Fin 3 × Fin 3)
    (a : Fin 304) (b : Fin 613) : ℝ :=
  gradEntryOf (Real.cos ((b : ℕ) * Real.pi / (2 * (612 : ℕ))))
    (fun v ↦ (gradFactorInt Θ (fun s ↦ X j s a) b v : ℝ)) p.1 p.2 / (8 * s * d)

/-- The nine entries are linear in the factor values: dividing the ten values by `d` divides
every entry by `d`. -/
theorem gradEntryOf_div (κ : ℝ) (V : ℕ → ℝ) (d : ℝ) (i j : Fin 3) :
    gradEntryOf κ (fun v ↦ V v / d) i j = gradEntryOf κ V i j / d := by
  fin_cases i <;> fin_cases j <;>
    simp only [gradEntryOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    ring

/-- The factor node value in the form of `abs_gradientFactorValue_sub_rounded_le`, the sum of
the rounded slots against the stored angular slots over `2^q` on the grid `2^-g`, is the integer
node value `gradFactorInt` over `2^q 2^g`. -/
theorem sum_massRounded_mul_signedSlot_div (Θ : ℕ → ℕ → ℕ) (Xr : ℕ → ℕ) (q g b v : ℕ) :
    (∑ l : Fin 150, (massRounded (Xr (gradFactorStage v)) l : ℝ) *
      ((signedSlot 233 b (Θ (gradFactorAngular v) l) : ℝ) / 2 ^ q)) / 2 ^ g =
    (gradFactorInt Θ Xr b v : ℝ) / (2 ^ q * 2 ^ g) := by
  unfold gradFactorInt
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ (massRounded (Xr (gradFactorStage v)) l : ℝ) *
    ((signedSlot 233 b (Θ (gradFactorAngular v) l) : ℝ) / 2 ^ q)) 150]
  push_cast
  simp only [mul_div_assoc']
  rw [← Finset.sum_div, div_div]

/-- **The stored slots of sound angular rows are at most `(T + e) 2^q`**: the angular part is at
most `T`, the stored slot times the scale is within `e` of it, and the scale is at least `1`.
For all sound rows, all kinds and all nodes. -/
theorem AngularRowsSound.abs_signedSlot_le {L P q w₂ t : ℕ} {T e : ℕ → ℝ} {Θ : ℕ → ℕ → ℕ}
    (hΘ : AngularRowsSound L P q w₂ t T e Θ) {κ : ℕ} (hκ : κ < 7) {l : ℕ} (hl : l < L) {b : ℕ}
    (hb : b ≤ P) : |(signedSlot w₂ b (Θ κ l) : ℝ)| ≤ (T κ + e κ) * 2 ^ q := by
  have h1 : |angularPart L κ (trigModes ((b : ℝ) * Real.pi / (2 * P))) ⟨l, hl⟩| ≤ T κ :=
    hΘ.part_le κ hκ ⟨l, hl⟩ _
  have h2 : |angularPart L κ (trigModes ((b : ℝ) * Real.pi / (2 * P))) ⟨l, hl⟩ -
      (angularScale κ l : ℝ) * (signedSlot w₂ b (Θ κ l) : ℝ) / 2 ^ q| ≤ e κ :=
    hΘ.row_le κ hκ ⟨l, hl⟩ b hb
  have hs : (1 : ℝ) ≤ angularScale κ l := one_le_angularScale κ l
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  have h3 : |(angularScale κ l : ℝ) * (signedSlot w₂ b (Θ κ l) : ℝ) / 2 ^ q| ≤ T κ + e κ := by
    have h := abs_sub_abs_le_abs_sub
      ((angularScale κ l : ℝ) * (signedSlot w₂ b (Θ κ l) : ℝ) / 2 ^ q)
      (angularPart L κ (trigModes ((b : ℝ) * Real.pi / (2 * P))) ⟨l, hl⟩)
    rw [abs_sub_comm] at h
    linarith
  rw [abs_div, abs_mul, abs_of_pos hq, abs_of_pos (by linarith : (0 : ℝ) < angularScale κ l),
    div_le_iff₀ hq] at h3
  exact (le_mul_of_one_le_left (abs_nonneg _) hs).trans h3

/-- The error of the gradient factor `v` from the rounded first stage on the grid `2^-g`: level
8's error of the words and of the angular rows with the weighted coefficient sum `8 C`, plus
`150 (T + e) (1/2 + 2⁻⁶³) / 2^g` for the rounding, with the bounds `T`, `e` of the angular kind
of the factor. -/
def gradFactorError (C : ℝ) (T e : ℕ → ℝ) (g v : ℕ) : ℝ :=
  8 * C * (1 / 2 ^ 62 * T (gradFactorAngular v) + (1 + 1 / 2 ^ 62) * e (gradFactorAngular v)) +
    150 * (T (gradFactorAngular v) + e (gradFactorAngular v)) * (1 / 2 + 1 / 2 ^ 63) / 2 ^ g

/-- **The gradient tables at the nodes from the rounded stages.** For decaying fields of one
scale `s > 0` and rows `X j s a` whose factor node values, in the form of
`abs_gradientFactorValue_sub_rounded_le` with the angular grid `2^-q` and the grid `2^-g`, are
within `ε v` of the ten gradient factors at the nodes of the rule `304 × 613`: every gradient
table at a node is within `gradEntryError ε / (8 s)` of `gradNodeV s (2^q 2^g)`. -/
theorem abs_eval_gradientTrig_sub_gradNodeV_le {F : Fin n → DecayingCoefficients 300 150}
    {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {q g : ℕ} {Θ : ℕ → ℕ → ℕ}
    {X : ℕ → ℕ → ℕ → ℕ} {ε : ℕ → ℝ}
    (hε : ∀ (j : Fin n) (a : Fin 304) (b : Fin 613), ∀ v < 10,
      |gradientFactorValue (F j) (trigModes (((a : ℕ) : ℝ) * Real.pi / (2 * ((303 : ℕ) : ℝ))))
          (trigModes (((b : ℕ) : ℝ) * Real.pi / (2 * ((612 : ℕ) : ℝ)))) v -
        (∑ l : Fin 150, (massRounded (X j (gradFactorStage v) a) l : ℝ) *
          ((signedSlot 233 b (Θ (gradFactorAngular v) l) : ℝ) / 2 ^ q)) / 2 ^ g| ≤ ε v)
    (j : Fin n) (p : Fin 3 × Fin 3) (a : Fin 304) (b : Fin 613) :
    |((F j).gradientTrig p.1 p.2).eval (((a : ℕ) : ℝ) * Real.pi / (2 * ((303 : ℕ) : ℝ)))
        (((b : ℕ) : ℝ) * Real.pi / (2 * ((612 : ℕ) : ℝ))) -
      gradNodeV s (2 ^ q * 2 ^ g) Θ X j p a b| ≤ gradEntryError ε p.1 p.2 / (8 * s) := by
  have hβ := mem_Icc_beta_node (a := a) (N := 303) (by norm_num) (by have := a.isLt; omega)
  have hθ := mem_Icc_theta_node (b := b) (P := 612) (by norm_num) (by have := b.isLt; omega)
  have h := (F j).abs_eval_gradientTrig_sub_gradEntryOf_le ((hF j).symm ▸ hs) hβ hθ
    (W := fun v ↦ (gradFactorInt Θ (fun s ↦ X j s a) b v : ℝ) / (2 ^ q * 2 ^ g)) (ε := ε)
    (fun v hv ↦ by
      rw [← sum_massRounded_mul_signedSlot_div]
      exact hε j a b v hv) p.1 p.2
  rw [gradEntryOf_div, hF j, div_div] at h
  rw [gradNodeV, mul_comm (8 * s) (2 ^ q * 2 ^ g)]
  exact h

/-! ### The node form of one `β` row -/

/-- **The node form of one `β` row is at most the form of the integer row Gram matrix.** For
sound stored columns `G` for the angular rows `Θ` and the weights of the rule `612`, rows
`X j s a` and every `c`: the sine-rule sum over the `613` nodes of the squares of the nine
entries of the combination of the node values `gradNodeV s d` is at most
`(2⁹⁴ cᵀ R c + 23 · 2⁹³ (150 · 2⁶⁶)² n |c|²) / (612 · 2¹⁰⁰ (8 s d)²)` with the integer row Gram
matrix `R = gradRowGramOf` of the row `a`. -/
theorem sum_quarterSinWeight_mul_sum_sq_gradNodeV_le {Θ G : ℕ → ℕ → ℕ}
    (hG : GradColumnsSound (gradAngularWeight 612 trigTableLiteral612) Θ G) {s d : ℝ}
    (hs : 0 < s) (hd : 0 < d) (X : ℕ → ℕ → ℕ → ℕ) (c : Fin n → ℝ) (a : Fin 304) :
    ∑ b : Fin 613, quarterSinWeight 612 b *
        ∑ p : Fin 3 × Fin 3, (∑ j, c j * gradNodeV s d Θ X j p a b) ^ 2 ≤
      (2 ^ 94 * ∑ i, ∑ j, c i * c j * (gradRowGramOf (fun j s ↦ X j s a) G i j : ℝ) +
        23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * n * ∑ j, c j ^ 2) /
          (612 * 2 ^ 100 * (8 * s * d) ^ 2) := by
  have h5 := sum_weight_mul_sum_sq_gradEntryOf_le hG (fun b ↦ quarterSinWeight 612 b)
    (fun b ↦ Real.cos ((b : ℕ) * Real.pi / (2 * (612 : ℕ)))) (K := 612 * 2 ^ 100)
    (by positivity)
    (fun m _ h9 b _ ↦ (gradAngularWeight_of_ne h9 b).trans
      (gradAngularWeight_of_ne (by norm_num) b).symm)
    (fun b _ ↦ quarterSinWeight_le_gradAngularWeight (by norm_num) b)
    (fun b hb ↦ quarterSinWeight_mul_cos_sq_le_gradAngularWeight (by omega))
    (fun j s ↦ X j s a) c
  have hD : (0 : ℝ) < (8 * s * d) ^ 2 := by positivity
  -- a combination of node values is the combination of the integer entries over `8 s d`
  have hlin : ∀ (b : Fin 613) (p : Fin 3 × Fin 3), ∑ j, c j * gradNodeV s d Θ X j p a b =
      (∑ j, c j * gradEntryOf (Real.cos ((b : ℕ) * Real.pi / (2 * (612 : ℕ))))
        (fun v ↦ (gradFactorInt Θ (fun s ↦ X j s a) b v : ℝ)) p.1 p.2) / (8 * s * d) := by
    intro b p
    rw [Finset.sum_div]
    exact sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
  calc ∑ b : Fin 613, quarterSinWeight 612 b *
        ∑ p : Fin 3 × Fin 3, (∑ j, c j * gradNodeV s d Θ X j p a b) ^ 2
      = (∑ b ∈ range 613, quarterSinWeight 612 b * ∑ p : Fin 3 × Fin 3,
          (∑ j, c j * gradEntryOf (Real.cos ((b : ℕ) * Real.pi / (2 * (612 : ℕ))))
            (fun v ↦ (gradFactorInt Θ (fun s ↦ X j s a) b v : ℝ)) p.1 p.2) ^ 2) /
          (8 * s * d) ^ 2 := by
        rw [← Fin.sum_univ_eq_sum_range (fun b ↦ quarterSinWeight 612 b *
          ∑ p : Fin 3 × Fin 3,
            (∑ j, c j * gradEntryOf (Real.cos ((b : ℕ) * Real.pi / (2 * (612 : ℕ))))
              (fun v ↦ (gradFactorInt Θ (fun s ↦ X j s a) b v : ℝ)) p.1 p.2) ^ 2) 613,
          Finset.sum_div]
        refine sum_congr rfl fun b _ ↦ ?_
        simp only [hlin, div_pow]
        rw [← Finset.sum_div]
        exact (mul_div_assoc _ _ _).symm
    _ ≤ (2 ^ 94 * ∑ i, ∑ j, c i * c j * (gradRowGramOf (fun j s ↦ X j s a) G i j : ℝ) +
          23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * n * ∑ j, c j ^ 2) / (612 * 2 ^ 100) /
            (8 * s * d) ^ 2 := div_le_div_of_nonneg_right h5 hD.le
    _ = _ := by rw [div_div]

/-! ### The gradient energy from rounded rows -/

/-- **The gradient energy of a combination from rounded rows.** For `n` decaying fields of one
scale `s > 0` with `300 × 150` modes, rows `X j s a` whose node values `gradNodeV s d` are
within `δ j p` of the gradient tables at the nodes of the rule `304 × 613`, sound words of the
rule `606` and sound stored columns: the gradient energy of every combination is at most the
weighted sum over the `β` rows of the bounds of `sum_quarterSinWeight_mul_sum_sq_gradNodeV_le`
plus the node errors. Twin of `integral_norm_sq_sum_smul_le_rowGramOf`. -/
theorem sum_integral_norm_sq_sum_smul_fderiv_le_gradRowGramOf
    {F : Fin n → DecayingCoefficients 300 150} {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s)
    {d : ℝ} (hd : 0 < d) {Θ G : ℕ → ℕ → ℕ} (X : ℕ → ℕ → ℕ → ℕ) (δ : Fin n → Fin 3 × Fin 3 → ℝ)
    (hδ : ∀ (j : Fin n) (p : Fin 3 × Fin 3) (a : Fin 304) (b : Fin 613),
      |((F j).gradientTrig p.1 p.2).eval (((a : ℕ) : ℝ) * Real.pi / (2 * ((303 : ℕ) : ℝ)))
          (((b : ℕ) : ℝ) * Real.pi / (2 * ((612 : ℕ) : ℝ))) -
        gradNodeV s d Θ X j p a b| ≤ δ j p)
    {lit : ℕ} (hlit : WordsSound 606 lit)
    (hG : GradColumnsSound (gradAngularWeight 612 trigTableLiteral612) Θ G) {η : ℝ}
    (hη : 0 < η) (c : Fin n → ℝ) :
    ∑ i : Fin 3, ∫ y, ‖∑ k, c k • fderiv ℝ (F k).cartesianVelocity y
        (EuclideanSpace.single i 1)‖ ^ 2 ≤
      4 * Real.pi * s ^ 3 * ((1 + η) * ∑ a : Fin 304, gradOmega lit a *
          ((2 ^ 94 * ∑ i, ∑ j, c i * c j * (gradRowGramOf (fun j s ↦ X j s a) G i j : ℝ) +
            23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * n * ∑ j, c j ^ 2) /
              (612 * 2 ^ 100 * (8 * s * d) ^ 2)) +
        (1 + 1 / η) * ((∑ a : Fin 304, gradOmega lit a) * (∑ j, ∑ p, δ j p ^ 2)) *
          ∑ j, c j ^ 2) := by
  refine (sum_integral_norm_sq_sum_smul_fderiv_le_of_nodes F hs hF (N := 303) (P := 612)
    (by norm_num) (by norm_num) (fun a ↦ gradNodeT 303 a)
    (fun j p a b ↦ ((F j).gradientTrig p.1 p.2).eval (((a : ℕ) : ℝ) * Real.pi /
      (2 * ((303 : ℕ) : ℝ))) (((b : ℕ) : ℝ) * Real.pi / (2 * ((612 : ℕ) : ℝ))))
    (gradNodeV s d Θ X)
    (fun j p a b ↦ (F j).eval_weightedGradientTrig_node (by norm_num) a _ p.1 p.2) δ hδ
    (gradOmega lit) (fun b ↦ quarterSinWeight 612 b)
    (quarterTrapezoidWeight_mul_gradNodeT_sq_le hlit) (fun _ ↦ le_rfl) hη c).trans ?_
  rw [sum_quarterSinWeight (by norm_num), mul_one]
  gcongr
  rw [sum_sum_mul_mul_nodeGramOf]
  refine sum_le_sum fun a _ ↦ ?_
  calc ∑ b : Fin 613, gradOmega lit a * quarterSinWeight 612 b *
        ∑ p : Fin 3 × Fin 3, (∑ j, c j * gradNodeV s d Θ X j p a b) ^ 2
      = gradOmega lit a * ∑ b : Fin 613, quarterSinWeight 612 b *
          ∑ p : Fin 3 × Fin 3, (∑ j, c j * gradNodeV s d Θ X j p a b) ^ 2 := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun b _ ↦ by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_quarterSinWeight_mul_sum_sq_gradNodeV_le hG hs hd X c a) (gradOmega_nonneg lit a)

/-- **The row-weighted form of a combination** is a multiple of the form of the summed row Gram
matrix of the gradient. Twin of `sum_massOmega_mul_form_eq_rowSumOf`. -/
theorem sum_gradRowWeight_mul_form_eq_gradRowSumOf (lit : ℕ) (X : ℕ → ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ) (c : Fin n → ℝ) :
    ∑ a ∈ range 302, (gradRowWeight lit (a + 1) : ℝ) * ∑ i, ∑ j, c i * c j *
        (gradRowGramOf (fun j s ↦ X j s (a + 1)) G i j : ℝ) =
      ∑ i, ∑ j, c i * c j * (gradRowSumOf lit X G i j : ℝ) := by
  simp only [gradRowSumOf, gradPartialOf, Finset.mul_sum]
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun a _ ↦ by ring

/-- A weighted sum of `α rₐ + β` splits into `α` times the weighted sum of `r` and `β` times the
sum of the weights. -/
theorem sum_mul_mul_add (s : Finset ℕ) (w r : ℕ → ℝ) (α β : ℝ) :
    ∑ a ∈ s, w a * (α * r a + β) = α * ∑ a ∈ s, w a * r a + β * ∑ a ∈ s, w a := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun a _ ↦ by ring

/-- **The row-weighted sum of the bounds of the rows.** For any numbers `E` and `D`, the sum over
the `β` rows of `gradOmega` times `(2⁹⁴ cᵀ Rₐ c + E) / D` is `π / (606 · 2¹²⁸ D)` times
`2⁹⁴ cᵀ R c + E W`, with the summed row Gram matrix `R = gradRowSumOf` and the sum `W` of the
integer row weights. -/
theorem sum_gradOmega_mul_form_add_div_eq (lit : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ)
    (c : Fin n → ℝ) (E D : ℝ) :
    ∑ a : Fin 304, gradOmega lit a * ((2 ^ 94 * ∑ i, ∑ j, c i * c j *
        (gradRowGramOf (fun j s ↦ X j s a) G i j : ℝ) + E) / D) =
      Real.pi / (606 * 2 ^ 128 * D) *
        (2 ^ 94 * ∑ i, ∑ j, c i * c j * (gradRowSumOf lit X G i j : ℝ) +
          E * ∑ a ∈ range 302, (gradRowWeight lit (a + 1) : ℝ)) := by
  rw [sum_gradOmega_mul_eq lit (fun a ↦ (2 ^ 94 * ∑ i, ∑ j, c i * c j *
    (gradRowGramOf (fun j s ↦ X j s a) G i j : ℝ) + E) / D),
    ← sum_gradRowWeight_mul_form_eq_gradRowSumOf]
  have hsum : ∑ a ∈ range 302, (gradRowWeight lit (a + 1) : ℝ) *
      ((2 ^ 94 * ∑ i, ∑ j, c i * c j *
        (gradRowGramOf (fun j s ↦ X j s (a + 1)) G i j : ℝ) + E) / D) =
      (2 ^ 94 * ∑ a ∈ range 302, (gradRowWeight lit (a + 1) : ℝ) * ∑ i, ∑ j, c i * c j *
        (gradRowGramOf (fun j s ↦ X j s (a + 1)) G i j : ℝ) +
          E * ∑ a ∈ range 302, (gradRowWeight lit (a + 1) : ℝ)) / D := by
    rw [← sum_mul_mul_add, Finset.sum_div]
    exact sum_congr rfl fun a _ ↦ by ring
  rw [hsum]
  ring

/-- **The bound of a row has a nonnegative numerator**: for sound stored columns,
`0 ≤ 2⁹⁴ cᵀ R c + 23 · 2⁹³ (150 · 2⁶⁶)² n |c|²` for the integer row Gram matrix `R` of every
`β` row, all rows `X` and all `c`. It is above a sum of squares
(`sum_quarterSinWeight_mul_sum_sq_gradNodeV_le`). -/
theorem gradRowGramOf_form_add_nonneg {Θ G : ℕ → ℕ → ℕ}
    (hG : GradColumnsSound (gradAngularWeight 612 trigTableLiteral612) Θ G)
    (X : ℕ → ℕ → ℕ → ℕ) (c : Fin n → ℝ) (a : Fin 304) :
    0 ≤ 2 ^ 94 * ∑ i, ∑ j, c i * c j * (gradRowGramOf (fun j s ↦ X j s a) G i j : ℝ) +
      23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * n * ∑ j, c j ^ 2 := by
  have hnode := sum_quarterSinWeight_mul_sum_sq_gradNodeV_le hG (s := 1) (d := 1) one_pos
    one_pos X c a
  have h0 : 0 ≤ ∑ b : Fin 613, quarterSinWeight 612 b * ∑ p : Fin 3 × Fin 3,
      (∑ j, c j * gradNodeV 1 1 Θ X j p a b) ^ 2 :=
    sum_nonneg fun b _ ↦ mul_nonneg (quarterSinWeight_pos (by norm_num) _).le
      (sum_nonneg fun p _ ↦ sq_nonneg _)
  have hpos : (0 : ℝ) < 612 * 2 ^ 100 * (8 * 1 * 1) ^ 2 := by norm_num
  exact (div_nonneg_iff.mp (h0.trans hnode)).elim (fun h ↦ h.1)
    fun h ↦ absurd h.2 (not_le.mpr hpos)

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory CAS.Numerics CAS.Analysis Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction (angularT evenAngularRowsSound)
open NavierStokes.SpectralProfile (trigTableLiteral606 trigTableLiteral612)
open scoped Matrix

/-! ### The even inverse fields of the November data -/

/-- The error of level 8's stored angular rows of the even fields on the rule `612`, as
`evenAngularRowsSound` states it. -/
def evenAngularError (κ : ℕ) : ℝ :=
  (angularT κ : ℝ) / 2 ^ 62 + 2 * ((4 * (2 * 150) * (2 * 150 + 1) : ℕ) : ℝ) / 2 ^ 82 +
    2 * (150 + 1) * (2 ^ angularShift 400 κ - 1) / 2 ^ angularDenExp 150 κ

/-- The error of the gradient factor `v` of an even inverse field of the November data at a
node: data on the grid `2⁻¹⁰³`, first stages rounded by `2⁵⁹`. -/
def trialGradEps : ℕ → ℝ :=
  gradFactorError ((Interaction.coeffBound : ℝ) / 2 ^ 103) (fun κ ↦ (angularT κ : ℝ))
    evenAngularError 44

/-- The rounded stage `s` of field `j` at the `β` row `a` is the rounded first stage of the
gradient factors at the node `2a` of the rule `606`, by unfolding the definitions. -/
theorem trialGradRow_eq (j s a : ℕ) :
    trialGradRow j s a = gradStage 186 59 606 trigTableLiteral606 (2 * a) s (Interaction.rad j)
      (Interaction.pol j) (Interaction.sw j) :=
  rfl

/-- The check of the `β` row `a` for columns `G` is the general check of
`Exact/Trial/MassRowPrograms.lean` for the weighted row Gram matrix of the gradient, by
unfolding the definitions. -/
theorem trialGradCheckOf_eq (G : ℕ → ℕ → ℕ) (a S : ℕ) :
    trialGradCheckOf G a S = rowPartialCheckOf 18 320 (fun m ↦ signedSlot 128 m S)
      (gradPartialOf trigTableLiteral606 trialGradRow G a) :=
  rfl

/-- **The ten gradient factors of the even inverse fields at the nodes.** At every node of the
rule `304 × 613` the factor `v` of the field `j` is within `trialGradEps v` of the sum of the
rounded slots of `trialGradRow` against level 8's stored angular slots over `2⁸²`, on the grid
`2⁻⁴⁴`. It is `abs_gradientFactorValue_sub_rounded_le` for the data rows of
`Exact.Interaction.fieldRows`. -/
theorem abs_gradientFactorValue_rawInverseEven_sub_le (j : Fin 18) (a : Fin 304) (b : Fin 613)
    {v : ℕ} (hv : v < 10) :
    |gradientFactorValue (rawInverseEven j)
        (PDE.Analysis.TrigPoly2.trigModes (((a : ℕ) : ℝ) * Real.pi / (2 * ((303 : ℕ) : ℝ))))
        (PDE.Analysis.TrigPoly2.trigModes (((b : ℕ) : ℝ) * Real.pi / (2 * ((612 : ℕ) : ℝ)))) v -
      (∑ l : Fin 150, (massRounded (trialGradRow j (gradFactorStage v) a) l : ℝ) *
        ((signedSlot 233 b (EvenInteraction.thetaRow (gradFactorAngular v) l) : ℝ) / 2 ^ 82)) /
          2 ^ 44| ≤ trialGradEps v := by
  have h := abs_gradientFactorValue_sub_rounded_le (rawInverseEven j) (D := 103) (w := 186)
    (r := 59) (d := Interaction.dataBound) (C := Interaction.coeffBound) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [sum_range_gradientRho]; norm_num [Interaction.dataBound])
    (by norm_num [Interaction.coeffBound]) (Interaction.fieldRows j) (Interaction.coeffSum j)
    evenAngularRowsSound (Φ := fun κ ↦ (angularT κ : ℝ) + evenAngularError κ)
    (fun κ hκ l hl b hb ↦ evenAngularRowsSound.abs_signedSlot_le hκ hl hb) (N := 606)
    (by norm_num) wordsSound_trigTableLiteral606 (2 * a) (b := b)
    (by have := b.isLt; omega) hv
  have hβ : (((2 * (a : ℕ) : ℕ) : ℝ)) * Real.pi / (2 * ((606 : ℕ) : ℝ)) =
      ((a : ℕ) : ℝ) * Real.pi / (2 * ((303 : ℕ) : ℝ)) := by
    push_cast
    ring
  rw [hβ, show (103 : ℕ) - 59 = 44 from rfl] at h
  exact h

set_option exponentiation.threshold 700 in
/-- The squares of the node errors of the nine entries of one even inverse field add up to at
most `2.425 · 10⁻¹⁸`. -/
theorem sum_sq_gradEntryError_trialGradEps_le :
    ∑ p : Fin 3 × Fin 3, (gradEntryError trialGradEps p.1 p.2 / (8 * 22)) ^ 2 ≤
      2425 / 10 ^ 21 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, gradEntryError, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    trialGradEps, gradFactorError, evenAngularError, gradFactorAngular, angularT, angularShift,
    angularDenExp, Interaction.coeffBound]
  norm_num

/-- The coefficient `κ₁` of the stored Gram matrix in the upper matrix of the gradient form:
`(513/512) · 11 · 3.141593² / (8 · 606 · 612 · 2⁶⁶)`, written as the product that the bound
gives. -/
def trialGradKappa₁ : ℝ :=
  4 * 3.141593 * 22 ^ 3 * (513 / 512 * 3.141593 / (606 * 612 * 176 ^ 2 * 2 ^ 66))

/-- The coefficient `κ₂` of the identity in the upper matrix of the gradient form, about
`0.0233`. -/
def trialGradKappa₂ : ℝ :=
  4 * 3.141593 * 22 ^ 3 *
    (5437 * (513 / 512 * 3.141593 / (606 * 612 * 176 ^ 2 * 2 ^ 66)) +
      513 * (3.141593 / 606 * 1498449373 * (18 * (2425 / 10 ^ 21))))

/-- **The upper matrix of the gradient form of the even inverse fields**: `κ₁ S + κ₂ I`, with
the stored Gram matrix `S = storedGradOf 18 sums` of stored values `sums`. -/
def trialGradUpper (sums : ℕ → ℕ) : Matrix (Fin 18) (Fin 18) ℝ :=
  trialGradKappa₁ • Matrix.of (fun i j : Fin 18 ↦ (storedGradOf 18 sums i j : ℝ)) +
    Matrix.diagonal fun _ ↦ trialGradKappa₂

/-- The entries of the upper matrix: `κ₁ Sᵢⱼ`, plus `κ₂` on the diagonal. -/
theorem trialGradUpper_apply (sums : ℕ → ℕ) (i j : Fin 18) :
    trialGradUpper sums i j =
      trialGradKappa₁ * (storedGradOf 18 sums i j : ℝ) +
        if i = j then trialGradKappa₂ else 0 := by
  simp [trialGradUpper, Matrix.diagonal_apply]

set_option exponentiation.threshold 600 in
/-- The arithmetic of the gradient bound of the November data, for real numbers: the bound of
`sum_integral_norm_sq_sum_smul_fderiv_le_gradRowGramOf` after the sum over the rows, with the
form `R` of the summed row Gram matrix, the form `S` of the stored matrix, `N = |c|²`, the sum
`W` of the integer row weights and the sum `Δ` of the squared node errors, is at most
`κ₁ S + κ₂ N`. -/
private theorem trialGrad_bound_arith {R S N W Δ : ℝ} (hN : 0 ≤ N) (hW0 : 0 ≤ W)
    (hW : W ≤ 1498449373 * 2 ^ 128) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 18 * (2425 / 10 ^ 21))
    (hX0 : 0 ≤ 2 ^ 94 * R + 23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * 18 * N * W)
    (hform : R ≤ 2 ^ 320 * (S + 5436 * N)) :
    4 * Real.pi * 22 ^ 3 * ((1 + 1 / 512) *
        (Real.pi / (606 * 2 ^ 128 * (612 * 2 ^ 100 * (8 * 22 * (2 ^ 82 * 2 ^ 44)) ^ 2)) *
          (2 ^ 94 * R + 23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * 18 * N * W)) +
      (1 + 1 / (1 / 512)) * (Real.pi / (606 * 2 ^ 128) * W * Δ) * N) ≤
    trialGradKappa₁ * S + trialGradKappa₂ * N := by
  have hπ := Real.pi_pos
  have hE : 23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * 18 * N * W ≤ 2 ^ 414 * N := by
    have hc : (23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * 18 : ℝ) * (1498449373 * 2 ^ 128) ≤ 2 ^ 414 := by
      norm_num
    calc 23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * 18 * N * W
        = (23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * 18 * W) * N := by ring
      _ ≤ (23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * 18 * (1498449373 * 2 ^ 128)) * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) hN
      _ ≤ 2 ^ 414 * N := mul_le_mul_of_nonneg_right hc hN
  have hXY : 2 ^ 94 * R + 23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * 18 * N * W ≤
      2 ^ 414 * (S + 5437 * N) := by
    have h2 := mul_le_mul_of_nonneg_left hform (by positivity : (0 : ℝ) ≤ 2 ^ 94)
    have e : (2 : ℝ) ^ 94 * (2 ^ 320 * (S + 5436 * N)) = 2 ^ 414 * (S + 5436 * N) := by
      rw [← mul_assoc, ← pow_add]
    rw [e] at h2
    linarith
  have hA₂ : (1 + 1 / (1 / 512 : ℝ)) * (3.141593 / (606 * 2 ^ 128) * W * (18 * (2425 / 10 ^ 21))) ≤
      513 * (3.141593 / 606 * 1498449373 * (18 * (2425 / 10 ^ 21))) := by
    calc (1 + 1 / (1 / 512 : ℝ)) * (3.141593 / (606 * 2 ^ 128) * W * (18 * (2425 / 10 ^ 21)))
        ≤ (1 + 1 / (1 / 512 : ℝ)) * (3.141593 / (606 * 2 ^ 128) * (1498449373 * 2 ^ 128) *
            (18 * (2425 / 10 ^ 21))) := by
          gcongr
      _ = 513 * (3.141593 / 606 * 1498449373 * (18 * (2425 / 10 ^ 21))) := by norm_num
  refine (node_bound_arith (η := 1 / 512) (Q' := 4 * 3.141593 * 22 ^ 3) (P' := 3.141593)
    (D' := 18 * (2425 / 10 ^ 21)) (K := 2 ^ 414)
    (A₁ := 513 / 512 * 3.141593 / (606 * 612 * 176 ^ 2 * 2 ^ 66))
    (A₂ := 513 * (3.141593 / 606 * 1498449373 * (18 * (2425 / 10 ^ 21)))) (by norm_num)
    (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Real.pi_lt_d6.le (by norm_num))
      (by norm_num))
    hπ.le Real.pi_lt_d6.le (by positivity) (by positivity) hW0 hΔ0 hΔ hX0 (by positivity) hXY hN
    (by positivity) (by positivity) (by norm_num) hA₂).trans (le_of_eq ?_)
  unfold trialGradKappa₁ trialGradKappa₂
  ring

/-- **The gradient energy of a combination of the stored even inverse fields `Φ_j`.** For sound
stored columns `G`, stored values `sums` that pass the 302 checks `trialGradCheckOf G`, and the
sum of the integer row weights at most `1498449373 · 2¹²⁸`:
`∑ᵢ ∫ |∑ⱼ cⱼ ∂ᵢΦⱼ|² ≤ cᵀ (κ₁ S + κ₂ I) c` for every `c`, with `S = storedGradOf 18 sums`. The
proof is `sum_integral_norm_sq_sum_smul_fderiv_le_gradRowGramOf` for the data rows of
`Exact.Interaction.fieldRows` (grid `2⁻¹⁰³`, slots of 186 bits, rounded by `2⁵⁹`), with
`η = 1/512`, the 302 checks, and the arithmetic of the constants. Twin of
`integral_norm_sq_sum_smul_rawInverseEven_le`. -/
theorem sum_integral_norm_sq_sum_smul_fderiv_rawInverseEven_le {G : ℕ → ℕ → ℕ}
    (hG : GradColumnsSound (gradAngularWeight 612 trigTableLiteral612) EvenInteraction.thetaRow
      G) (sums : ℕ → ℕ)
    (hsums : ∀ a, 1 ≤ a → a ≤ 302 → trialGradCheckOf G a (sums a) = true)
    (hW : ∑ a ∈ range 302, gradRowWeight trigTableLiteral606 (a + 1) ≤ 1498449373 * 2 ^ 128)
    (c : Fin 18 → ℝ) :
    ∑ i : Fin 3, ∫ y, ‖∑ k, c k • fderiv ℝ (rawInverseEven k).cartesianVelocity y
        (EuclideanSpace.single i 1)‖ ^ 2 ≤ c ⬝ᵥ trialGradUpper sums *ᵥ c := by
  -- the node theorem with the errors of the ten factors
  have hδ := abs_eval_gradientTrig_sub_gradNodeV_le (F := rawInverseEven) (s := 22)
    (by norm_num) rawInverseEven_scale (q := 82) (g := 44) (Θ := EvenInteraction.thetaRow)
    (X := trialGradRow) (ε := trialGradEps)
    (fun j a b v hv ↦ abs_gradientFactorValue_rawInverseEven_sub_le j a b hv)
  have h := sum_integral_norm_sq_sum_smul_fderiv_le_gradRowGramOf (F := rawInverseEven)
    (s := 22) (by norm_num) rawInverseEven_scale (d := 2 ^ 82 * 2 ^ 44) (by positivity)
    trialGradRow (fun _ p ↦ gradEntryError trialGradEps p.1 p.2 / (8 * 22)) hδ
    wordsSound_trigTableLiteral606 hG (η := 1 / 512) (by norm_num) c
  -- the sum over the rows in the integer weights
  have hω : ∑ a : Fin 304, gradOmega trigTableLiteral606 a = Real.pi / (606 * 2 ^ 128) *
      ∑ a ∈ range 302, (gradRowWeight trigTableLiteral606 (a + 1) : ℝ) := by
    have h1 := sum_gradOmega_mul_eq trigTableLiteral606 (fun _ ↦ 1)
    simpa only [mul_one] using h1
  rw [sum_gradOmega_mul_form_add_div_eq, hω] at h
  refine h.trans ?_
  -- the numbers of the arithmetic
  have hWle : ∑ a ∈ range 302, (gradRowWeight trigTableLiteral606 (a + 1) : ℝ) ≤
      1498449373 * 2 ^ 128 := by
    have e : ((1498449373 * 2 ^ 128 : ℕ) : ℝ) = 1498449373 * 2 ^ 128 := by norm_num
    rw [← e, ← Nat.cast_sum]
    exact Nat.cast_le.mpr hW
  have hX0 : 0 ≤ 2 ^ 94 * ∑ i, ∑ j, c i * c j *
      (gradRowSumOf trigTableLiteral606 trialGradRow G i j : ℝ) +
      23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * 18 * (∑ j, c j ^ 2) *
        ∑ a ∈ range 302, (gradRowWeight trigTableLiteral606 (a + 1) : ℝ) := by
    have hrow : ∀ a : Fin 304, 0 ≤ 2 ^ 94 * ∑ i, ∑ j, c i * c j *
        (gradRowGramOf (fun j s ↦ trialGradRow j s a) G i j : ℝ) +
        23 * 2 ^ 93 * (150 * 2 ^ 66) ^ 2 * 18 * ∑ j, c j ^ 2 := fun a ↦ by
      have h := gradRowGramOf_form_add_nonneg hG trialGradRow c a
      rwa [Nat.cast_ofNat] at h
    rw [← sum_gradRowWeight_mul_form_eq_gradRowSumOf, ← sum_mul_mul_add]
    exact sum_nonneg fun a ha ↦ mul_nonneg (Nat.cast_nonneg _)
      (hrow ⟨a + 1, by have := mem_range.mp ha; omega⟩)
  have hchecks := fun a h₁ h₂ ↦ (trialGradCheckOf_eq G a (sums a)).symm.trans (hsums a h₁ h₂)
  have hform := gradRowSumOf_form_le hchecks (m := 5436) (by norm_num) c
  have key := trialGrad_bound_arith (sum_nonneg fun j _ ↦ sq_nonneg (c j))
    (sum_nonneg fun a _ ↦ Nat.cast_nonneg _) hWle
    (sum_nonneg fun (j : Fin 18) _ ↦ sum_nonneg fun (p : Fin 3 × Fin 3) _ ↦
      sq_nonneg (gradEntryError trialGradEps p.1 p.2 / (8 * 22)))
    (sum_fin_const_le (by norm_num) sum_sq_gradEntryError_trialGradEps_le) hX0 hform
  rw [trialGradUpper, dotProduct_smul_add_diagonal_mulVec]
  refine le_trans (le_of_eq ?_) key
  simp only [Nat.cast_ofNat]

/-- The gradients of the fields `φ_j = -Φ_j` of the paper and of the stored fields have the same
combinations up to the sign, so the same norms. -/
theorem norm_sum_smul_fderiv_phiEven (c : Fin 18 → ℝ) (y v : EuclideanSpace ℝ (Fin 3)) :
    ‖∑ k, c k • fderiv ℝ (phiEven k) y v‖ =
      ‖∑ k, c k • fderiv ℝ (rawInverseEven k).cartesianVelocity y v‖ := by
  have h : ∀ k, fderiv ℝ (phiEven k) y v = -fderiv ℝ (rawInverseEven k).cartesianVelocity y v :=
    fun k ↦ by
      have e : phiEven k = fun x ↦ -(rawInverseEven k).cartesianVelocity x := by
        funext x
        simp only [phiEven]
      rw [e, fderiv_fun_neg]
      rfl
  simp only [h, smul_neg, Finset.sum_neg_distrib, norm_neg]

/-- **The hypothesis `hV` of `even_grad_amplification_le_of_upper` from the 302 checks.** For sound
stored columns and stored values `sums` that pass the checks `trialGradCheckOf`, the matrix
`trialGradUpper sums` is above the Gram matrix of the gradients of the fields `φ_j` of the paper
in the order of quadratic forms: `∑ᵢ ∫ |∑ₖ cₖ ∂ᵢφₖ|² ≤ cᵀ V c` for every `c`. This is what
Remark 8 (p. 33) of arXiv:2509.25116v3 needs of the fields `φ_j` for (4.80). -/
theorem sum_integral_norm_sq_sum_smul_fderiv_phiEven_le {G : ℕ → ℕ → ℕ}
    (hG : GradColumnsSound (gradAngularWeight 612 trigTableLiteral612) EvenInteraction.thetaRow
      G) (sums : ℕ → ℕ)
    (hsums : ∀ a, 1 ≤ a → a ≤ 302 → trialGradCheckOf G a (sums a) = true)
    (hW : ∑ a ∈ range 302, gradRowWeight trigTableLiteral606 (a + 1) ≤ 1498449373 * 2 ^ 128)
    (c : Fin 18 → ℝ) :
    ∑ i : Fin 3, ∫ y, ‖∑ k, c k • fderiv ℝ (phiEven k) y (EuclideanSpace.single i 1)‖ ^ 2 ≤
      c ⬝ᵥ trialGradUpper sums *ᵥ c := by
  simp only [norm_sum_smul_fderiv_phiEven]
  exact sum_integral_norm_sq_sum_smul_fderiv_rawInverseEven_le hG sums hsums hW c

end NavierStokes.Nonuniqueness.Exact.November
