/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Interaction
public import CAS.Numerics.PairPolynomial

/-!
# The interaction tables as polynomials in the factor values

The weighted frame components of the transport `Dφ_B φ_C` (`interactionTrig B C k`) are
`(1/s)` times polynomials of degree at most five in seventeen values at the point:
`sin β`, `cos β`, `cos θ` (variables `0`, `1`, `2`), the three velocity tables of `C` and its
swirl divided by `sin θ` (variables `3` to `6`), and the velocity tables of `B`, their
`β`- and `θ`-derivatives and its swirl divided by `sin θ` (variables `7` to `16`)
(`eval_interactionTrig_eq_pairPolyValue`). Replacing the values by approximations within `e`
at values bounded by `X` changes each component by at most `pairPolyErr` of its polynomial
(`CAS.Numerics.abs_pairPolyValue_sub_le`), so the interaction energy of a family
follows from approximate factor values at the nodes (`sum_integral_interaction_le_of_vars`).
Each component is bilinear in the factor values of the two fields:
`∑ᵥ Aᵥ Wₖᵥ` with the four transporting values `A` of `C` and coefficients `W` built from `B`
(`pairPolyValue_interactionPoly` in `InteractionNodes`), the form used by the node programs.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics
open CAS.Analysis
open SpectralProfile.CompactifiedTrig MeasureTheory
open scoped BigOperators

/-- The three components of the interaction as monomial lists in the seventeen variables. -/
def interactionPoly : Fin 3 → List PairMonomial :=
  ![[⟨false, 1, [0, 1, 1, 3, 10]⟩, ⟨true, 1, [0, 0, 1, 3, 7]⟩, ⟨false, 1, [1, 4, 13]⟩,
      ⟨true, 1, [1, 4, 8]⟩, ⟨true, 1, [1, 5, 9]⟩],
    [⟨false, 1, [0, 1, 1, 3, 11]⟩, ⟨true, 1, [0, 0, 1, 3, 8]⟩, ⟨false, 1, [1, 4, 14]⟩,
      ⟨false, 1, [1, 4, 7]⟩, ⟨true, 1, [1, 2, 5, 16]⟩],
    [⟨false, 1, [0, 1, 1, 3, 12]⟩, ⟨true, 1, [0, 0, 1, 3, 9]⟩, ⟨false, 1, [1, 4, 15]⟩,
      ⟨false, 1, [1, 5, 7]⟩, ⟨false, 1, [1, 2, 6, 8]⟩]]

/-- The four transporting values of a field: its velocity tables and its swirl over `sin θ`. -/
def transportValues {M L : ℕ} (C : DecayingCoefficients M L) (β θ : ℝ) : Fin 4 → ℝ :=
  ![(C.velocityTrig 0).eval β θ, (C.velocityTrig 1).eval β θ, (C.velocityTrig 2).eval β θ,
    (divSinθ (C.velocityTrig 2)).eval β θ]

/-- The ten transported values of a field: velocity tables, their `β`- and `θ`-derivatives, the
swirl over `sin θ`. -/
def transportedValues {M L : ℕ} (B : DecayingCoefficients M L) (β θ : ℝ) : Fin 10 → ℝ :=
  ![(B.velocityTrig 0).eval β θ, (B.velocityTrig 1).eval β θ, (B.velocityTrig 2).eval β θ,
    (B.velocityTrig 0).dβ.eval β θ, (B.velocityTrig 1).dβ.eval β θ,
    (B.velocityTrig 2).dβ.eval β θ, (B.velocityTrig 0).dθ.eval β θ,
    (B.velocityTrig 1).dθ.eval β θ, (B.velocityTrig 2).dθ.eval β θ,
    (divSinθ (B.velocityTrig 2)).eval β θ]

/-- The seventeen variables from the trigonometric values `t`, the transporting values `a` and
the transported values `u`. -/
def interactionVars (t : Fin 3 → ℝ) (a : Fin 4 → ℝ) (u : Fin 10 → ℝ) (v : ℕ) : ℝ :=
  if h : v < 3 then t ⟨v, h⟩ else if h' : v < 7 then a ⟨v - 3, by omega⟩
  else if h'' : v < 17 then u ⟨v - 7, by omega⟩ else 0

variable {M L : ℕ}

/-- The interaction tables are `(1/s)` times the interaction polynomials at the exact values. -/
theorem eval_interactionTrig_eq_pairPolyValue (B C : DecayingCoefficients M L) (k : Fin 3)
    (β θ : ℝ) : (B.interactionTrig C k).eval β θ = 1 / B.scale *
      pairPolyValue (interactionPoly k) (interactionVars
        ![Real.sin β, Real.cos β, Real.cos θ] (transportValues C β θ)
        (transportedValues B β θ)) := by
  fin_cases k
  · change (convection B.scale C.velocityTrig B.velocityTrig 0 :
        TrigPoly2 (4 * M + 7) (4 * L + 1) ℝ).eval β θ = _
    rw [eval_convection_zero B.scale C.velocityTrig B.velocityTrig β θ (by omega) (by omega)]
    congr 1
    simp [pairPolyValue, interactionPoly, interactionVars, transportValues, transportedValues,
      PairMonomial.sign, DecayingCoefficients.velocityTrig]
    ring
  · change (convection B.scale C.velocityTrig B.velocityTrig 1 :
        TrigPoly2 (4 * M + 7) (4 * L + 1) ℝ).eval β θ = _
    rw [eval_convection_one B.scale C.velocityTrig B.velocityTrig β θ (by omega) (by omega)]
    congr 1
    simp [pairPolyValue, interactionPoly, interactionVars, transportValues, transportedValues,
      PairMonomial.sign, DecayingCoefficients.velocityTrig, swirlDivSinθ]
    ring
  · change (convection B.scale C.velocityTrig B.velocityTrig 2 :
        TrigPoly2 (4 * M + 7) (4 * L + 1) ℝ).eval β θ = _
    rw [eval_convection_two B.scale C.velocityTrig B.velocityTrig β θ (by omega) (by omega)]
    congr 1
    simp [pairPolyValue, interactionPoly, interactionVars, transportValues, transportedValues,
      PairMonomial.sign, DecayingCoefficients.velocityTrig, swirlDivSinθ]
    ring

/-- The interaction energy of a family of one positive scale from approximations `y'` of the
seventeen variables at the nodes: errors at most `e`, values bounded by `X`, the approximate
node sum at most `Q`, and `(1/s) pairPolyErr ≤ δ` for each component. -/
theorem sum_integral_interaction_le_of_vars {n : ℕ} (F : Fin n → DecayingCoefficients M L)
    {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {N P : ℕ} (hN : 4 * M + 7 < 2 * N)
    (hLP : 4 * L + 1 ≤ P)
    (y' : Fin n → Fin n → Fin (N + 1) → Fin (P + 1) → ℕ → ℝ) (X e : ℕ → ℝ)
    (hX : ∀ i j a b v, |y' i j a b v| ≤ X v)
    (he : ∀ i j (a : Fin (N + 1)) (b : Fin (P + 1)) v,
      |interactionVars ![Real.sin ((a : ℕ) * Real.pi / (2 * N)),
          Real.cos ((a : ℕ) * Real.pi / (2 * N)), Real.cos ((b : ℕ) * Real.pi / (2 * P))]
        (transportValues (F i) ((a : ℕ) * Real.pi / (2 * N)) ((b : ℕ) * Real.pi / (2 * P)))
        (transportedValues (F j) ((a : ℕ) * Real.pi / (2 * N)) ((b : ℕ) * Real.pi / (2 * P))) v -
        y' i j a b v| ≤ e v)
    {δ Q : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ k, 1 / s * pairPolyErr (interactionPoly k) X e ≤ δ)
    (hQ : ∑ i, ∑ j, ∑ a : Fin (N + 1), ∑ b : Fin (P + 1),
      quarterTrapezoidWeight N a * quarterSinWeight P b *
        ∑ k, (1 / s * pairPolyValue (interactionPoly k) (y' i j a b)) ^ 2 ≤ Q) :
    ∑ i, ∑ j, ∫ x, ‖fderiv ℝ (F j).cartesianVelocity x ((F i).cartesianVelocity x)‖ ^ 2 ≤
      s ^ 3 * (4 * Real.pi * (√Q + δ * √(3 * n ^ 2 * (Real.pi / 2))) ^ 2) := by
  have hP : 0 < P := by omega
  refine sum_integral_interaction_le F hs hF hN hLP
    (fun i j k a b ↦ 1 / s * pairPolyValue (interactionPoly k) (y' i j a b)) hδ0
    (fun i j k a b ↦ ?_) hQ
  rw [eval_interactionTrig_eq_pairPolyValue, hF j, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / s)]
  refine le_trans ?_ (hδ k)
  exact mul_le_mul_of_nonneg_left (abs_pairPolyValue_sub_le _ _ _ X e (hX i j a b)
    (he i j a b)) (by positivity)

end NavierStokes.Nonuniqueness.FiniteRank
