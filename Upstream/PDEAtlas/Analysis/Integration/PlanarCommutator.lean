module

public import Upstream.PDEAtlas.Analysis.Calculus.Taylor.PlanarCoefficients
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Five moment bounds for a differentiated planar commutator

## Motivation
Which cell masses bound the derivative without losing the cancellation of its active moment?

## The idea
Expand the weight along the segment to the source and combine both terms in the active
coordinate. The five absolute moment densities now dominate the derivative pointwise;
integrating once bounds its absolute integral and proves its integrability.

## Main results
* `integral_derivative_commutator_le_of_moments` (all): the cell price for any planar measure.

## Relations
Uses `abs_derivative_commutator_le_planar_taylor` and `norm_integral_le_of_norm_le`.

## What stays open
The five masses, uniform derivative bounds and the source cap require separate estimates.
-/

public noncomputable section

open MeasureTheory Set PDE.Common Filter

namespace PDE.Analysis

/-- Integrable moment densities with bounded masses control the integral of the actual
commutator derivative. The derivative of the active kernel moment is not split. -/
theorem integral_derivative_commutator_le_of_moments (μ : Measure (ℝ^2))
    (w K ω : ℝ^2 → ℝ) (x : ℝ^2) (axis : Fin 2) (G : Fin 2 → ℝ) (H : Fin 2 → Fin 2 → ℝ)
    (mass : Fin 5 → ℝ) {W : ℝ} (hW : 0 ≤ W) (hH₀ : ∀ i j, i ≤ j → 0 ≤ H i j)
    (hg : ∀ i, |partialDeriv i w x| ≤ G i) :
    let d := fun y ↦ partialDeriv axis K (x - y)
    let comm := fun y ↦ (d y * (w x - w y) + K (x - y) * partialDeriv axis w x) * ω y
    let price := fun (y : ℝ^2) ↦ ![|(if 0 = axis then K (x - y) else 0) - d y * (y - x) 0|,
      |(if 1 = axis then K (x - y) else 0) - d y * (y - x) 1|, |d y| * (y - x) 0 ^ 2,
      |d y| * |(y - x) 0| * |(y - x) 1|, |d y| * (y - x) 1 ^ 2]
    let coeff : Fin 5 → ℝ := ![G 0, G 1, H 0 0 / 2, H 0 1, H 1 1 / 2]
    AEStronglyMeasurable comm μ → (∀ i, Integrable (fun y ↦ price y i) μ) →
    (∀ i, ∫ y, price y i ∂μ ≤ mass i) → (∀ᵐ y ∂μ, |ω y| ≤ W ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 w (x + t • (y - x))) ∧
      ∀ i j, i ≤ j → ∀ t ∈ Icc (0 : ℝ) 1,
        |partialDeriv i (partialDeriv j w) (x + t • (y - x))| ≤ H i j) →
    Integrable comm μ ∧ |∫ y, comm y ∂μ| ≤ W * ∑ i, coeff i * mass i := by
  intro d comm price coeff hm hi hprice hdata
  have hcoeff i : 0 ≤ coeff i := by
    have g₀ := (abs_nonneg _).trans (hg 0); have g₁ := (abs_nonneg _).trans (hg 1)
    have h₀ := hH₀ 0 0 le_rfl; have h₁ := hH₀ 0 1 (by decide); have h₂ := hH₀ 1 1 le_rfl
    fin_cases i
    · exact g₀
    · exact g₁
    · exact div_nonneg h₀ (by norm_num)
    · exact h₁
    · exact div_nonneg h₂ (by norm_num)
  let cost (y : ℝ^2) := ∑ i, (W * coeff i) * price y i
  have hint : Integrable cost μ := integrable_finsetSum _ fun i _ ↦ (hi i).const_mul _
  have hdom : ∀ᵐ y ∂μ, ‖comm y‖ ≤ cost y := by
    filter_upwards [hdata] with y hy
    have hp := abs_derivative_commutator_le_planar_taylor axis (K (x - y)) (d y) G H
      hy.2.1 hg hy.2.2
    rw [add_sub_cancel] at hp
    rw [Real.norm_eq_abs, show comm y = _ from rfl, abs_mul]
    refine (mul_le_mul hp hy.1 (abs_nonneg _) ((abs_nonneg _).trans hp)).trans_eq ?_
    simp [cost, price, coeff, Fin.sum_univ_succ]; ring
  refine ⟨hint.mono' hm hdom, (norm_integral_le_of_norm_le hint hdom).trans ?_⟩
  change (∫ y, ∑ i, (W * coeff i) * price y i ∂μ) ≤ _
  rw [integral_finsetSum _ fun i _ ↦ (hi i).const_mul _, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_const_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hprice i) (mul_nonneg hW (hcoeff i))

end PDE.Analysis
