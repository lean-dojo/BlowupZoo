/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Algebra.Order.Star.Real
public import PDE.Analysis.Evolution.ODE.Nonautonomous.Lipschitz
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Global solutions of the scalar model equation

The ideal comparison solutions of §4.4 and §4.5 of the Euler paper solve (4.21) on the whole line.
Written as the planar system `scalarVectorField`, which is `7`-Lipschitz for `0 ≤ β ≤ 1`,
equation (4.21) has global solutions for arbitrary data and a fundamental system. Global existence
for a jointly continuous, uniformly Lipschitz field is LeanPDE's
`exists_eq_hasDerivAt_of_lipschitz`, and SymLean's `cas` differentiates the coefficient denominator.

## Main definitions

* `Euler.PacketExistence.scalarVectorField`: (4.21) as a first-order planar system.

## Main results

* `Euler.PacketExistence.scalarODE_exists_global`: global solutions of (4.21).
* `Euler.PacketExistence.scalarODE_exists_fundamental_system`: the two fundamental solutions
  with data `(1, 0)` and `(0, 1)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.4 and 4.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 4 and 5.1 to 5.3.
-/

public section

noncomputable section

section

open Function
open PDE.Analysis.Evolution (exists_eq_hasDerivAt_of_lipschitz)

namespace Euler.PacketExistence

/-- The displacement coefficient in the first-order form of equation (4.21). -/
noncomputable def scalarCoefficientA (β t : ℝ) : ℝ :=
  2 * (1 - β * (β * t ^ 2)) / (1 + (β * t ^ 2) ^ 2)

/-- The velocity coefficient in the first-order form of equation (4.21). -/
noncomputable def scalarCoefficientB (β t : ℝ) : ℝ :=
  -(4 * β ^ 2 * t ^ 3) / (1 + (β * t ^ 2) ^ 2)

/-- The scalar equation as a globally Lipschitz two-dimensional system. -/
noncomputable def scalarVectorField (β t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, scalarCoefficientA β t * x.1 + scalarCoefficientB β t * x.2)

/-- For `0 ≤ β ≤ 1` both coefficients are bounded uniformly in time. -/
private theorem scalar_coefficient_bounds
    {β t : ℝ} (hβ : 0 ≤ β) (hβupper : β ≤ 1) :
    |scalarCoefficientA β t| ≤ 3 ∧ |scalarCoefficientB β t| ≤ 4 := by
  have hD : 0 < 1 + (β * t ^ 2) ^ 2 := by positivity
  have hx : 0 ≤ β * t ^ 2 := mul_nonneg hβ (sq_nonneg t)
  have hβx : β * (β * t ^ 2) ≤ β * t ^ 2 := by nlinarith
  have hβx0 : 0 ≤ β * (β * t ^ 2) := mul_nonneg hβ hx
  constructor
  · unfold scalarCoefficientA
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    apply abs_le.mpr
    constructor <;> nlinarith only [hβx, hβx0, sq_nonneg (β * t ^ 2 - 1), sq_nonneg (β * t ^ 2)]
  · have hβ2 : β ^ 2 ≤ 1 := by nlinarith only [hβ, hβupper]
    have ht3 : β ^ 2 * |t| ^ 3 ≤ 1 + (β * t ^ 2) ^ 2 := by
      by_cases ht : |t| ≤ 1
      · have hh : |t| ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg t) ht 3
        have hm := mul_le_mul hβ2 hh (pow_nonneg (abs_nonneg t) 3) (by norm_num : (0 : ℝ) ≤ 1)
        nlinarith only [hm, sq_nonneg (β * t ^ 2)]
      · have hh : |t| ^ 3 ≤ |t| ^ 4 := pow_le_pow_right₀ (le_of_not_ge ht) (by decide)
        have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg β)
        have ht4 : |t| ^ 4 = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
        rw [ht4] at hm
        nlinarith only [hm]
    unfold scalarCoefficientB
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg (sq_nonneg β), abs_pow, abs_of_pos hD, div_le_iff₀ hD]
    nlinarith only [ht3]

/-- The planar vector field is jointly continuous. -/
private theorem continuous_scalarVectorField (β : ℝ) :
    Continuous (uncurry (scalarVectorField β)) := by
  have hden : ∀ p : ℝ × (ℝ × ℝ), 1 + (β * p.1 ^ 2) ^ 2 ≠ 0 := by intro p; positivity
  unfold scalarVectorField scalarCoefficientA scalarCoefficientB Function.uncurry
  fun_prop

/-- The planar vector field is `7`-Lipschitz in the state for
`0 ≤ β ≤ 1`. -/
private theorem lipschitz_scalarVectorField
    {β : ℝ} (hβ : 0 ≤ β) (hβupper : β ≤ 1) (t : ℝ) :
    LipschitzWith 7 (scalarVectorField β t) := by
  obtain ⟨ha, hb⟩ := scalar_coefficient_bounds (t := t) hβ hβupper
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hfst : |x.1 - y.1| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hsnd : |x.2 - y.2| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_right _ _
  change max (dist x.2 y.2)
    (dist (scalarCoefficientA β t * x.1 + scalarCoefficientB β t * x.2)
      (scalarCoefficientA β t * y.1 + scalarCoefficientB β t * y.2)) ≤ (7 : ℝ) * dist x y
  apply max_le
  · rw [Real.dist_eq]
    nlinarith only [hsnd, dist_nonneg (x := x) (y := y)]
  · rw [Real.dist_eq]
    have h₁ := mul_le_mul ha hfst (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
    have h₂ := mul_le_mul hb hsnd (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    have hh := abs_add_le (scalarCoefficientA β t * (x.1 - y.1))
      (scalarCoefficientB β t * (x.2 - y.2))
    rw [abs_mul, abs_mul] at hh
    have hid : scalarCoefficientA β t * x.1 + scalarCoefficientB β t * x.2 -
        (scalarCoefficientA β t * y.1 + scalarCoefficientB β t * y.2) =
        scalarCoefficientA β t * (x.1 - y.1) + scalarCoefficientB β t * (x.2 - y.2) := by ring
    rw [hid]
    nlinarith only [h₁, h₂, hh]

/-- Global solutions of equation (4.21) for arbitrary real initial data. -/
theorem scalarODE_exists_global
    {β : ℝ} (hβ : 0 ≤ β) (hβupper : β ≤ 1) (v₀ v₁ : ℝ) :
    ∃ V V₁ : ℝ → ℝ, V 0 = v₀ ∧ V₁ 0 = v₁ ∧
      (∀ t, HasDerivAt V (V₁ t) t) ∧
      (∀ t, HasDerivAt (fun s ↦ (1 + (β * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - β * (β * t ^ 2)) * V t) t) := by
  obtain ⟨u, hu0, hud⟩ := exists_eq_hasDerivAt_of_lipschitz (continuous_scalarVectorField β)
    (lipschitz_scalarVectorField hβ hβupper) 0 (v₀, v₁)
  let V : ℝ → ℝ := fun t ↦ (u t).1
  let V₁ : ℝ → ℝ := fun t ↦ (u t).2
  refine ⟨V, V₁, ?_, ?_, ?_, ?_⟩
  · exact congrArg Prod.fst hu0
  · exact congrArg Prod.snd hu0
  · intro t
    exact (hud t).fst
  · intro t
    have hV₁ := (hud t).snd
    have hD : HasDerivAt (fun s : ℝ ↦ 1 + (β * s ^ 2) ^ 2) (4 * β ^ 2 * t ^ 3) t := by
      cas
    apply (hD.mul hV₁).congr_deriv
    cas [scalarVectorField, scalarCoefficientA, scalarCoefficientB, V, V₁]

/-- Construction of the two exact fundamental solutions required by the
relative propagator and Duhamel estimates. -/
theorem scalarODE_exists_fundamental_system
    {β : ℝ} (hβ : 0 ≤ β) (hβupper : β ≤ 1) :
    ∃ F F₁ G G₁ : ℝ → ℝ,
      F 0 = 1 ∧ F₁ 0 = 0 ∧ G 0 = 0 ∧ G₁ 0 = 1 ∧
      (∀ t, HasDerivAt F (F₁ t) t) ∧
      (∀ t, HasDerivAt G (G₁ t) t) ∧
      (∀ t, HasDerivAt (fun s ↦ (1 + (β * s ^ 2) ^ 2) * F₁ s)
        (2 * (1 - β * (β * t ^ 2)) * F t) t) ∧
      (∀ t, HasDerivAt (fun s ↦ (1 + (β * s ^ 2) ^ 2) * G₁ s)
        (2 * (1 - β * (β * t ^ 2)) * G t) t) := by
  obtain ⟨F, F₁, hF0, hF₁0, hF, hfluxF⟩ := scalarODE_exists_global hβ hβupper 1 0
  obtain ⟨G, G₁, hG0, hG₁0, hG, hfluxG⟩ := scalarODE_exists_global hβ hβupper 0 1
  exact ⟨F, F₁, G, G₁, hF0, hF₁0, hG0, hG₁0, hF, hG, hfluxF, hfluxG⟩

end Euler.PacketExistence

end

end
