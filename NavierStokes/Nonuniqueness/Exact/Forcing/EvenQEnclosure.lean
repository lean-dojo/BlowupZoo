/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQRule
public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQBound
public import NavierStokes.Nonuniqueness.Exact.Forcing.RuleTotals
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.EvenValues

/-!
# The Gram matrix of the fields `q_j^U` from the total of the node family

## Motivation

The node family of the even sector ends in a total `T`, one natural number. From which facts
about `T`, each a check that the kernel can run, does it follow that the Gram entries of the
fields `q_j = Q ψ̄_j / λ̄_j` of (4.84) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) are
within `1.3 · 10⁻⁷` of the rational numbers read from `T`?

## The idea

Four facts are used. The flags of all nodes are `1`, so the statement of the kernel holds at
every node and the rule gives each entry `∫_Ω ⟨Q ψ̄_a, Q ψ̄_b⟩` within an error that depends on
the two diagonal entries. `T` is the weighted sum of the pair rows, so its signed slots are the
sums that the rule reads. The slots of the parts that multiply `π / 2` are `0`, so the value of
a pair is a rational number. The diagonal slots are at most `28`, which bounds the error by
`2.74 · 10⁻⁸`. Dividing by the two eigenvalues, which are exact rationals at least `0.474`,
multiplies the error by at most `(1000 / 474)²`.

## Main results

All for one example, the November data, and every number `T` with the four facts.

* `evenQ_slot`: the signed slots of `T` are the weighted pair sums of the outputs `evenQOut`.
* `evenQValue_eq_slot`: the value of a pair `a ≤ b` is its rational slot over `2 ^ 168`.
* `evenQ_error_le`: the error of an entry `∫_Ω ⟨Q ψ̄_a, Q ψ̄_b⟩` is at most `2.74 · 10⁻⁸` when
  the two diagonal values are at most `28`.
* `evenQ_gram_enclosure`: `|∫ ⟨q_a, q_b⟩ - evenQGramQ T a b| ≤ 1.3 · 10⁻⁷` for `a ≤ b`.
* `even_coefficients_le_of_total`: `EvenCoefficientsLe` from the four facts and the dense check of
  the centre `evenQCenter T` with shift `2 / 1000`.

## Relations

`abs_integral_inner_qEven_sub_le` (`Forcing/EvenQRule.lean`), `tabGramError_mono`,
`tabGramError_le_of_sq_le`, `tabGramValue_eq_of_pi_sum_eq_zero` (`Forcing/GramTableRule.lean`),
`totalSlot_eq_tabPairSum_of_panels` (`Forcing/RuleTotals.lean`),
`evenEigenTable_eigenvalue_eq`, `evenEigenTable_eigenvalue_ge`, `zero_lt_evenK6Lam`
(`ExactCert/Forcing/EvenValues.lean`), `evenQGramQ`, `even_coefficients_le_of_enclosure`
(`Forcing/EvenQBound.lean`). `ExactCert/EvenQGram/Bound.lean` applies
`even_coefficients_le_of_total` to the total `evenQTotalLit` of the family; the spectral bounds
`even_amplification_le_of_ldltCheck`, `even_grad_amplification_le_of_ldltCheck`,
`even_forcing_le_of_ldltCheck` take `evenQ_gram_enclosure` as their hypothesis `henc`.

## What stays open

The four facts are hypotheses here: they are the kernel checks of the node family and of its
total.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics MeasureTheory
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-- **The slots of a total of the even family.** If `T` is the sum of the `40` panel sums plus
the bias, its signed slot `k < 342` is the weighted sum `tabPairSum evenQOut k` of the slots `k`
of the node outputs. -/
theorem evenQ_slot {T : ℕ}
    (hT : (T : ℤ) = (∑ p ∈ range 40, evenQPanelSum p) + zBias 256 342) {k : ℕ}
    (hk : k < 342) : signedSlot 256 k T = tabPairSum evenQOut k :=
  totalSlot_eq_tabPairSum_of_panels (by norm_num) evenQOut evenQPanelSum
    (fun p _ ↦ by rw [evenQPanelSum]) hT hk

/-- **The value of a pair is its rational slot.** If the slots of the parts that multiply
`π / 2` vanish in `T`, the value of the pair `a ≤ b` is the signed slot `2 pairIdx 18 a b` of `T`
over `2 ^ 168`. -/
theorem evenQValue_eq_slot {T : ℕ}
    (hT : (T : ℤ) = (∑ p ∈ range 40, evenQPanelSum p) + zBias 256 342)
    (hP : ∀ k < 171, signedSlot 256 (2 * k + 1) T = 0) {a b : Fin 18} (hab : a ≤ b) :
    evenQValue a b = (signedSlot 256 (2 * pairIdx 18 a b) T : ℝ) / 2 ^ 168 := by
  have hlt := two_mul_pairIdx_add_one_lt (m := 18) (show (a : ℕ) ≤ b from hab) b.isLt
  have h0 : tabPairSum evenQOut (2 * pairIdx 18 a b + 1) = 0 := by
    rw [← evenQ_slot hT (by omega)]
    exact hP _ (by omega)
  unfold evenQValue
  rw [tabGramValue_eq_of_pi_sum_eq_zero h0, evenQ_slot hT (by omega)]

/-- **The error of an entry of the Gram matrix of the fields `Q ψ̄_j`.** For diagonal values at
most `28` the error of `abs_integral_ball_evenQ_sub_le` is at most `2.74 · 10⁻⁸`. -/
theorem evenQ_error_le {Va Vb : ℝ} (ha : Va ≤ 28) (hb : Vb ≤ 28) :
    tabGramError evenQRE evenQRho Va Vb + 2 * π * (4500 * 4500 / 2 ^ 63) ≤ 274 / 10 ^ 10 := by
  have h1 := tabGramError_mono evenQRE_le evenQRho_nonneg evenQRho_le ha hb
  have h2 := tabGramError_le_of_sq_le (RE := 1 / 10 ^ 12) (ρ := 5 / 10 ^ 12) (Va := 28)
    (Vb := 28) (s := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hπ := pi_lt_d2
  have h3 : 2 * π * (4500 * 4500 / 2 ^ 63 : ℝ) ≤ 2 * 3.15 * (4500 * 4500 / 2 ^ 63) := by
    nlinarith
  have h4 : ((1 : ℝ) / 10 ^ 12 + 6 * (5 / 10 ^ 12) ^ 2) * (10923 + 1280 / 2 ^ 65) +
      525 * (5 / 10 ^ 12) * 6 + 1280 * 2 ^ 24 / 2 ^ 65 + 2 * 3.15 * (4500 * 4500 / 2 ^ 63) ≤
      274 / 10 ^ 10 := by norm_num
  linarith

/-- **The Gram matrix of the fields `q_j^U` at the numbers read from a total.** Let the flag of
the kernel be `1` at all `1280` nodes, let `T` be the sum of the `40` panel sums plus the bias,
let the slots of `T` of the parts that multiply `π / 2` vanish and let its diagonal slots be at
most `28 · 2 ^ 168`. Then for `a ≤ b` the entry `∫ ⟨q_a, q_b⟩` is within `1.3 · 10⁻⁷` of the
rational number `evenQGramQ T a b`. -/
theorem evenQ_gram_enclosure {T : ℕ}
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut p i) = 1)
    (hT : (T : ℤ) = (∑ p ∈ range 40, evenQPanelSum p) + zBias 256 342)
    (hP : ∀ k < 171, signedSlot 256 (2 * k + 1) T = 0)
    (hdiag : ∀ a : Fin 18, signedSlot 256 (2 * pairIdx 18 a a) T ≤ 28 * 2 ^ 168)
    {a b : Fin 18} (hab : a ≤ b) :
    |(∫ x, ⟪qEven a x, qEven b x⟫) - (evenQGramQ T a b : ℝ)| ≤ 13 / 10 ^ 8 := by
  have hrule := abs_integral_inner_qEven_sub_le hflags hab
  -- the diagonal values
  have hV : ∀ c : Fin 18, evenQValue c c ≤ 28 := fun c ↦ by
    rw [evenQValue_eq_slot hT hP (le_refl c), div_le_iff₀ (by positivity)]
    exact_mod_cast hdiag c
  -- the eigenvalues
  have hla := evenEigenTable_eigenvalue_ge a
  have hlb := evenEigenTable_eigenvalue_ge b
  have hpa : (0 : ℝ) < evenK6Lam a := by exact_mod_cast zero_lt_evenK6Lam a
  have hpb : (0 : ℝ) < evenK6Lam b := by exact_mod_cast zero_lt_evenK6Lam b
  have hinv : |(evenEigenTable.eigenvalue a)⁻¹ * (evenEigenTable.eigenvalue b)⁻¹| ≤
      (1000 / 474) * (1000 / 474) := by
    have ha0 : (0 : ℝ) < evenEigenTable.eigenvalue a := lt_of_lt_of_le (by norm_num) hla
    have hb0 : (0 : ℝ) < evenEigenTable.eigenvalue b := lt_of_lt_of_le (by norm_num) hlb
    rw [abs_of_pos (mul_pos (inv_pos.mpr ha0) (inv_pos.mpr hb0))]
    have h1 : (evenEigenTable.eigenvalue a)⁻¹ ≤ 1000 / 474 := by
      rw [inv_le_comm₀ ha0 (by norm_num)]
      norm_num
      linarith
    have h2 : (evenEigenTable.eigenvalue b)⁻¹ ≤ 1000 / 474 := by
      rw [inv_le_comm₀ hb0 (by norm_num)]
      norm_num
      linarith
    exact mul_le_mul h1 h2 (inv_pos.mpr hb0).le (by norm_num)
  -- the centre is the rational entry
  have hcen : (evenEigenTable.eigenvalue a)⁻¹ * (evenEigenTable.eigenvalue b)⁻¹ *
      evenQValue a b = (evenQGramQ T a b : ℝ) := by
    rw [evenQValue_eq_slot hT hP hab, evenEigenTable_eigenvalue_eq a,
      evenEigenTable_eigenvalue_eq b]
    unfold evenQGramQ
    rw [min_eq_left (show (a : ℕ) ≤ b from hab), max_eq_right (show (a : ℕ) ≤ b from hab)]
    push_cast
    field_simp
  rw [hcen] at hrule
  refine hrule.trans ?_
  have herr := evenQ_error_le (hV a) (hV b)
  have hnn : 0 ≤ tabGramError evenQRE evenQRho (evenQValue a a) (evenQValue b b) +
      2 * π * (4500 * 4500 / 2 ^ 63) := (abs_nonneg _).trans
    (abs_integral_ball_evenQ_sub_le hflags hab)
  calc |(evenEigenTable.eigenvalue a)⁻¹ * (evenEigenTable.eigenvalue b)⁻¹| *
        (tabGramError evenQRE evenQRho (evenQValue a a) (evenQValue b b) +
          2 * π * (4500 * 4500 / 2 ^ 63))
      ≤ (1000 / 474) * (1000 / 474) * (274 / 10 ^ 10) :=
        mul_le_mul hinv herr hnn (by norm_num)
    _ ≤ 13 / 10 ^ 8 := by norm_num

/-- **(4.84) from a total of the node family.** Let the flag of the kernel be `1` at all `1280`
nodes, let `T` be the sum of the `40` panel sums plus the bias, with vanishing slots for the
parts that multiply `π / 2` and diagonal slots at most `28 · 2 ^ 168`, and let the dense check
of the centre `evenQCenter T` of `5.25 I` minus the Gram matrix pass with the shift `2 / 1000`.
Then `Θ_Q^U ≤ 5.25`. -/
theorem even_coefficients_le_of_total {T : ℕ}
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (evenQOut p i) = 1)
    (hT : (T : ℤ) = (∑ p ∈ range 40, evenQPanelSum p) + zBias 256 342)
    (hP : ∀ k < 171, signedSlot 256 (2 * k + 1) T = 0)
    (hdiag : ∀ a : Fin 18, signedSlot 256 (2 * pairIdx 18 a a) T ≤ 28 * 2 ^ 168)
    {L : Fin 18 → Fin 18 → ℤ} {d : Fin 18 → ℕ}
    (hldl : ldltCheck (evenQCenter T) L d 40 (2 / 1000) = true) : EvenCoefficientsLe :=
  even_coefficients_le_of_enclosure (fun _ _ hab ↦ evenQ_gram_enclosure hflags hT hP hdiag hab) hldl
    (by norm_num)

end NavierStokes.Nonuniqueness.Exact.November
