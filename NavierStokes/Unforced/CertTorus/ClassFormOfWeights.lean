/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.DecayStatements

/-!
# Weighted bounds give the decay bounds in the form of the definition of a profile

Bounds `(1 + |y|)^{j+1} |∇ʲW| ≤ Aⱼ` for `j ≤ 2` and `|∂ᵢq| ≤ B/(1 + |y|)³` for the partial
derivatives of the pressure `q` give the decay bounds `|∇ʲW| ≤ C/(1 + |y|)^{j+1}` and
`|∇q| ≤ C/(1 + |y|)³` with one constant `C`. This is `Breakdown.FarField.classFormOfWeights_holds`,
the proposition `ClassFormOfWeights`, proved for all fields `W` and `q` by dividing each bound by
its weight. `NavierStokes.Unforced.CertTorus.FarFieldDecayClosed` uses it as the last hypothesis of
`Breakdown.FarField.farFieldDecay_of_parts`.

## Motivation

The decay argument produces bounds of the form `(1 + |y|)^γ |a(s, y)| ≤ A` for `W`, `∇W`,
`∇²W`, and a bound for each partial derivative of the pressure. The definition of a profile
asks for `|∇ʲW| ≤ C/(1 + |y|)^{j+1}` and `|∇q| ≤ C/(1 + |y|)³` with one constant. This module
makes the conversion. It serves the decay of the far field, a step of the proof that a weak
profile gives a profile, which the chain from a cell system to the statement on the torus
uses (question `unforced`).

## The idea

Divide each weighted bound by its weight. The norm of a linear functional on `ℝ³` is at most
three times the largest of its values on the three basis vectors, which bounds `|∇q|` by the
bounds of its components. Take the maximum of the four constants.

## Main results

* **general lemma** `Breakdown.FarField.classFormOfWeights_holds`: the proposition
  `ClassFormOfWeights`. If `W`, `∇W` and `∇²W` have weighted bounds with the exponents `1`,
  `2`, `3` (`WeightedBound`), and `|∂ᵢq(s, y)| ≤ A/(1 + |y|)³` for each `i`, then
  `DecayBounds W q C` holds for some `C`.
* **general lemma** `Breakdown.FarField.ClassForm.Internal.norm_le_of_weightedBound`: a weighted
  bound with an exponent `γ = k`, `k` a natural number, gives `‖a s y‖ ≤ A/(1 + ‖y‖)^k`.
* **general lemma** `Breakdown.FarField.ClassForm.Internal.norm_le_three_mul_of_coords`: a
  continuous linear functional `L` on `ℝ³` with `|L eᵢ| ≤ B` for the three basis vectors has
  `‖L‖ ≤ 3B`.

There are 2 further lemmas on coordinates.

## Relations

`Breakdown.FarField.ClassFormOfWeights` is defined in
`NavierStokes.Unforced.CertTorus.DecayStatements`, and `Breakdown.FarField.DecayBounds` and
`Breakdown.FarField.WeightedBound` in `NavierStokes.Unforced.CertTorus.Defs`. The theorem is
used in `NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`, as the last hypothesis of
`Breakdown.FarField.farFieldDecay_of_parts`.

## What stays open

Nothing: the statement is proved for all fields `W` and `q`, without reference to the
equations.
-/

@[expose] public section

noncomputable section

namespace Breakdown.FarField

namespace ClassForm.Internal

/-- A weighted bound `WeightedBound a γ A` with an exponent `γ = k`, `k` a natural number, gives
`‖a s y‖ ≤ A/(1 + ‖y‖)^k`. -/
theorem norm_le_of_weightedBound {E : Type*} [Norm E] (a : ℝ → Space → E) (γ A : ℝ) (k : ℕ)
    (hγ : γ = k) (h : WeightedBound a γ A) (s : ℝ) (y : Space) :
    ‖a s y‖ ≤ A / (1 + ‖y‖) ^ k := by
  have hpos : 0 < (1 + ‖y‖) ^ k := pow_pos (by positivity) k
  have h1 := h s y
  rw [hγ, Real.rpow_natCast] at h1
  rw [le_div_iff₀ hpos]
  linarith [mul_comm ((1 + ‖y‖) ^ k) ‖a s y‖]

/-- A continuous linear functional `L` on `ℝ³` with `|L eᵢ| ≤ B` for the three basis vectors has
`‖L‖ ≤ 3B`. -/
theorem norm_le_three_mul_of_coords (L : Space →L[ℝ] ℝ) (B : ℝ)
    (hB : ∀ i, |L (unitVector i)| ≤ B) : ‖L‖ ≤ 3 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hL : L v = ∑ i, v i * L (unitVector i) := by
    have h := congrArg L (vec_expand v)
    rw [map_sum] at h
    simpa [smul_eq_mul] using h
  rw [hL, Real.norm_eq_abs]
  calc |∑ i, v i * L (unitVector i)| ≤ ∑ i, |v i * L (unitVector i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖v‖ * B := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (coord_abs_le v i) (hB i) (abs_nonneg _) (norm_nonneg _)
    _ = 3 * B * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end ClassForm.Internal

open ClassForm.Internal

/-- The proposition `ClassFormOfWeights`. If `W`, `∇W` and `∇²W` have weighted bounds with the
exponents `1`, `2`, `3` (`WeightedBound`), and `|∂ᵢq(s, y)| ≤ A/(1 + |y|)³` for each `i`, then
`DecayBounds W q C` holds for some `C`. -/
theorem classFormOfWeights_holds : ClassFormOfWeights := by
  intro W q ⟨A₀, h₀⟩ ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨B, hq⟩
  refine ⟨max A₀ (max A₁ (max A₂ (3 * B))), ?_, ?_⟩
  · intro s y j hj
    have hpos : ∀ k : ℕ, 0 < (1 + ‖y‖) ^ k := fun k => pow_pos (by positivity) k
    interval_cases j
    · rw [norm_iteratedFDeriv_zero]
      calc ‖W s y‖ ≤ A₀ / (1 + ‖y‖) ^ (0 + 1) :=
            norm_le_of_weightedBound W 1 A₀ (0 + 1) (by norm_num) h₀ s y
        _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (hpos _).le
    · rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
      calc ‖fderiv ℝ (W s) y‖ ≤ A₁ / (1 + ‖y‖) ^ (1 + 1) :=
            norm_le_of_weightedBound (fun s y => fderiv ℝ (W s) y) 2 A₁ (1 + 1) (by norm_num)
              h₁ s y
        _ ≤ _ := div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
              (hpos _).le
    · calc ‖iteratedFDeriv ℝ 2 (W s) y‖ ≤ A₂ / (1 + ‖y‖) ^ (2 + 1) :=
            norm_le_of_weightedBound (fun s y => iteratedFDeriv ℝ 2 (W s) y) 3 A₂ (2 + 1)
              (by norm_num) h₂ s y
        _ ≤ _ := div_le_div_of_nonneg_right
              (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (hpos _).le
  · intro s y
    have hpos : 0 < (1 + ‖y‖) ^ 3 := pow_pos (by positivity) 3
    have h := norm_le_three_mul_of_coords (fderiv ℝ (q s) y) (B / (1 + ‖y‖) ^ 3)
      (fun i => hq s y i)
    rw [← mul_div_assoc] at h
    exact h.trans (div_le_div_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hpos.le)

end Breakdown.FarField
