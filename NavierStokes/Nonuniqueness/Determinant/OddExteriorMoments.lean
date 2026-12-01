/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualPTable
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorMoments

/-!
# Moments of the odd tables outside the ball

The odd tables `oddPTable c` have the modes `sin ((2m+1)β) Θ_{k,l}(θ)` with
`Θ_{0,l} = cos ((2l+1)θ)`, `Θ_{1,l} = sin ((2l+1)θ)`, `Θ_{2,l} = sin ((2l+2)θ)`. Outside the ball
the `β` moments of two modes are `(J_{|m - m'|} - J_{m + m' + 1}) / 2` with the moments
`J_n = ∫_{β₁}^{π/2} cos (2nβ)` of `ballMoment` (`integral_sin_odd_mul_sin_odd_ballAngle`), and
the `θ` moments of one component are `(μ_{|l - l'|} ± μ_{l + l' + δ}) / 2` with `δ = 1` for the
first two components and `δ = 2` for the swirl
(`integral_oddThetaMode_mul_oddThetaMode_mul_sin`). The integral of `∑ₖ (table)² sin θ` is the
quadratic form of the coefficients with these moments
(`integral_integral_sum_sq_oddPTable`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis PDE.Analysis.TrigPoly2 Real intervalIntegral
open CAS.Analysis
open NavierStokes.Nonuniqueness.FiniteRank (ballAngle ballMoment thetaSign thetaKind
  cos_two_mul_sub_eq_dist)

/-- **The `β` moments of two odd sines** outside the ball. -/
theorem integral_sin_odd_mul_sin_odd_ballAngle (m m' : ℕ) :
    ∫ β in ballAngle..(π / 2), sin ((2 * (m : ℝ) + 1) * β) * sin ((2 * (m' : ℝ) + 1) * β) =
      (ballMoment (Nat.dist m m') - ballMoment (m + m' + 1)) / 2 := by
  have h : ∀ β : ℝ, sin ((2 * (m : ℝ) + 1) * β) * sin ((2 * (m' : ℝ) + 1) * β) =
      (cos (2 * (Nat.dist m m' : ℕ) * β) - cos (2 * ((m + m' + 1 : ℕ) : ℝ) * β)) / 2 := by
    intro β
    rw [← cos_two_mul_sub_eq_dist,
      show 2 * ((m : ℝ) - m') * β = (2 * m + 1) * β - (2 * m' + 1) * β by ring,
      show 2 * ((m + m' + 1 : ℕ) : ℝ) * β = (2 * m + 1) * β + (2 * m' + 1) * β by
        push_cast; ring, cos_sub, cos_add]
    ring
  simp only [h, ballMoment]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun β : ℝ ↦ cos (2 * (Nat.dist m m' : ℕ) * β)).intervalIntegrable
      _ _)
    ((by fun_prop : Continuous fun β : ℝ ↦ cos (2 * ((m + m' + 1 : ℕ) : ℝ) * β)).intervalIntegrable
      _ _)]

/-- The shift `δ` of the sum term of the `θ` moments of an odd component: `2` for the swirl,
`1` otherwise. -/
def oddThetaShift (k : Fin 3) : ℕ := if k = 2 then 2 else 1

/-- **The `θ` moments of two angular modes of one odd component.** -/
theorem integral_oddThetaMode_mul_oddThetaMode_mul_sin (k : Fin 3) (l l' : ℕ) :
    ∫ θ in (0 : ℝ)..(π / 2), oddThetaMode k l θ * oddThetaMode k l' θ * sin θ =
      (quarterSinMoment (Nat.dist l l') +
        thetaSign k * quarterSinMoment (l + l' + oddThetaShift k)) / 2 := by
  have h : ∀ θ : ℝ, oddThetaMode k l θ * oddThetaMode k l' θ * sin θ =
      (cos (2 * (Nat.dist l l' : ℕ) * θ) * sin θ +
        thetaSign k * (cos (2 * ((l + l' + oddThetaShift k : ℕ) : ℝ) * θ) * sin θ)) / 2 := by
    intro θ
    rw [← cos_two_mul_sub_eq_dist]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [oddThetaMode, thetaKind, oddThetaFreq, thetaSign, oddThetaShift]
      simp only [Fin.isValue, ↓reduceIte, trigMode_zero, Fin.reduceEq]
      rw [show 2 * ((l : ℝ) - l') * θ = ((2 * l + 1 : ℕ) : ℝ) * θ - ((2 * l' + 1 : ℕ) : ℝ) * θ by
          push_cast; ring,
        show 2 * ((l + l' + 1 : ℕ) : ℝ) * θ =
          ((2 * l + 1 : ℕ) : ℝ) * θ + ((2 * l' + 1 : ℕ) : ℝ) * θ by push_cast; ring, cos_sub,
        cos_add]
      ring
    · simp only [oddThetaMode, thetaKind, oddThetaFreq, thetaSign, oddThetaShift]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, trigMode_one]
      rw [show 2 * ((l : ℝ) - l') * θ = ((2 * l + 1 : ℕ) : ℝ) * θ - ((2 * l' + 1 : ℕ) : ℝ) * θ by
          push_cast; ring,
        show 2 * ((l + l' + 1 : ℕ) : ℝ) * θ =
          ((2 * l + 1 : ℕ) : ℝ) * θ + ((2 * l' + 1 : ℕ) : ℝ) * θ by push_cast; ring, cos_sub,
        cos_add]
      ring
    · simp only [oddThetaMode, thetaKind, oddThetaFreq, thetaSign, oddThetaShift]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, trigMode_one]
      rw [show 2 * ((l : ℝ) - l') * θ = ((2 * l + 2 : ℕ) : ℝ) * θ - ((2 * l' + 2 : ℕ) : ℝ) * θ by
          push_cast; ring,
        show 2 * ((l + l' + 2 : ℕ) : ℝ) * θ =
          ((2 * l + 2 : ℕ) : ℝ) * θ + ((2 * l' + 2 : ℕ) : ℝ) * θ by push_cast; ring, cos_sub,
        cos_add]
      ring
  simp only [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, integral_cos_two_mul_nat_mul_mul_sin_zero_to_pi_div_two,
    integral_cos_two_mul_nat_mul_mul_sin_zero_to_pi_div_two]
  · rfl
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

variable {K L : ℕ}

/-- **The quadratic form of the coefficients of an odd table.** The integral of
`∑ₖ (table)² sin θ` over `[a, b] × [0, π/2]` with the `β` moments of the odd sines and the `θ`
moments of the angular modes. -/
theorem integral_integral_sum_sq_oddPTable (c : Fin 3 → Fin (K + 1) → Fin L → ℝ) (a b : ℝ) :
    ∫ β in a..b, ∫ θ in (0 : ℝ)..(π / 2), (∑ k, (oddPTable c k).eval β θ ^ 2) * sin θ =
      ∑ k, ∑ m, ∑ l, ∑ m', ∑ l', c k m l * c k m' l' *
        ((∫ β in a..b, sin ((2 * (m : ℝ) + 1) * β) * sin ((2 * (m' : ℝ) + 1) * β)) *
          ∫ θ in (0 : ℝ)..(π / 2), oddThetaMode k l θ * oddThetaMode k l' θ * sin θ) := by
  set ι := Fin 3 × Fin (K + 1) × Fin L × Fin (K + 1) × Fin L
  set u : ι → ℝ → ℝ := fun i β ↦
    c i.1 i.2.1 i.2.2.1 * c i.1 i.2.2.2.1 i.2.2.2.2 *
      (sin ((2 * (i.2.1 : ℝ) + 1) * β) * sin ((2 * (i.2.2.2.1 : ℝ) + 1) * β))
  set v : ι → ℝ → ℝ := fun i θ ↦
    oddThetaMode i.1 i.2.2.1 θ * oddThetaMode i.1 i.2.2.2.2 θ * sin θ
  have hpt : ∀ β θ, (∑ k, (oddPTable c k).eval β θ ^ 2) * sin θ = ∑ i : ι, u i β * v i θ := by
    intro β θ
    simp only [ι, u, v, Fintype.sum_prod_type, eval_oddPTable, sq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m' _ ↦
        Finset.sum_congr rfl fun l' _ ↦ ?_
    ring
  simp only [hpt]
  have hv : ∀ i, Continuous (v i) := fun i ↦
    ((continuous_oddThetaMode i.1 i.2.2.1).mul (continuous_oddThetaMode i.1 i.2.2.2.2)).mul
      continuous_sin
  rw [FiniteRank.integral_integral_sum_mul _ u v (fun i ↦ by fun_prop) hv]
  simp only [ι, u, v, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m' _ ↦
      Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  ring

end NavierStokes.Nonuniqueness.Determinant
