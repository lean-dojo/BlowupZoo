/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateTable
public import PDE.Analysis.SpecialFunctions.Trigonometric.ArctanSeriesBounds
public import PDE.Analysis.SpecialFunctions.Trigonometric.QuarterSinModes
public import CAS.Analysis.SpecialFunctions.Trigonometric.CosineQuadrature

/-!
# The moments of the intermediate tables outside the ball

At the scale `22` the ball `B(0, 32)` is `β < β₁` with `β₁ = arctan (16/11)` (`ballAngle`), and
`e^{2iβ₁} = (-135 + 352 i) / 377`, so `cos (2nβ₁)` and `sin (2nβ₁)` are the integers
`(-135 + 352 i)^n` over `377^n` (`ballTrig`, `cos_sin_two_mul_ballAngle`). The moments
`J_n = ∫_{β₁}^{π/2} cos (2nβ)` are `-sin (2nβ₁) / (2n)` for `n ≥ 1` and
`π/2 - β₁ = π/4 - arctan (5/27)` for `n = 0` (`ballMoment_of_pos`, `ballMoment_zero`), and the
`β` moments of two cosines are `(J_{|m - m'|} + J_{m + m'}) / 2`
(`integral_cos_mul_cos_ballAngle`). The `θ` moments of two angular modes of one component are
`(μ_{|l - l'|} ± μ_{l + l' + δ}) / 2` with `μ_d = 1 / (1 - 4d²)`
(`integral_thetaMode_mul_thetaMode_mul_sin`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis Real intervalIntegral
open CAS.Analysis

/-- The compactified radius `arctan (32 / 22)` of the ball `B(0, 32)` at the scale `22`. -/
def ballAngle : ℝ := arctan (16 / 11)

/-- The radius-32 ball compactifies to `ballAngle` at spatial scale 22. -/
theorem arctan_div_ballAngle : arctan (32 / 22) = ballAngle := by
  rw [ballAngle]
  norm_num

/-- The compactified ball boundary lies strictly below `π/2`. -/
theorem ballAngle_lt : ballAngle < π / 2 := arctan_lt_pi_div_two _

/-- `β₁ = π/4 + arctan (5/27)`. -/
theorem ballAngle_eq : ballAngle = π / 4 + arctan (5 / 27) := by
  rw [ballAngle, ← arctan_one, arctan_add (by norm_num)]
  norm_num

/-- The double boundary angle has exact cosine `-135/377`. -/
theorem cos_two_mul_ballAngle : cos (2 * ballAngle) = -135 / 377 := by
  rw [cos_two_mul, ballAngle, cos_sq_arctan]
  norm_num

/-- The double boundary angle has exact sine `352/377`. -/
theorem sin_two_mul_ballAngle : sin (2 * ballAngle) = 352 / 377 := by
  rw [sin_two_mul, ballAngle, sin_arctan, cos_arctan]
  have h : (0 : ℝ) < √(1 + (16 / 11) ^ 2) := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  norm_num

/-- The integers `A_n + i B_n = (-135 + 352 i)^n`. -/
def ballTrig : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (-135 * (ballTrig n).1 - 352 * (ballTrig n).2,
      352 * (ballTrig n).1 - 135 * (ballTrig n).2)

/-- `cos (2nβ₁) = A_n / 377^n` and `sin (2nβ₁) = B_n / 377^n`. -/
theorem cos_sin_two_mul_ballAngle (n : ℕ) :
    cos (2 * n * ballAngle) = (ballTrig n).1 / 377 ^ n ∧
      sin (2 * n * ballAngle) = (ballTrig n).2 / 377 ^ n := by
  induction n with
  | zero => simp [ballTrig]
  | succ n ih =>
    have e : 2 * ((n + 1 : ℕ) : ℝ) * ballAngle = 2 * n * ballAngle + 2 * ballAngle := by
      push_cast
      ring
    rw [e, cos_add, sin_add, ih.1, ih.2, cos_two_mul_ballAngle, sin_two_mul_ballAngle]
    simp only [ballTrig]
    push_cast
    constructor <;> field_simp <;> ring

/-- The moment `J_n = ∫_{β₁}^{π/2} cos (2nβ)`. -/
def ballMoment (n : ℕ) : ℝ := ∫ β in ballAngle..(π / 2), cos (2 * n * β)

/-- The zero-frequency exterior β moment is the interval length `π/4 - arctan(5/27)`. -/
theorem ballMoment_zero : ballMoment 0 = π / 4 - arctan (5 / 27) := by
  simp only [ballMoment, Nat.cast_zero, mul_zero, zero_mul, cos_zero, integral_const, smul_eq_mul,
    mul_one]
  rw [ballAngle_eq]
  ring

/-- Every positive-frequency exterior β moment is given by the exact sine numerator `ballTrig`
divided by `-2n * 377^n`. -/
theorem ballMoment_of_pos {n : ℕ} (hn : 0 < n) :
    ballMoment n = -((ballTrig n).2 : ℝ) / (2 * n * 377 ^ n) := by
  have hc : (2 * n : ℝ) ≠ 0 := by positivity
  rw [ballMoment, intervalIntegral.integral_comp_mul_left (fun x ↦ cos x) hc, integral_cos,
    show 2 * (n : ℝ) * (π / 2) = n * π by ring, sin_nat_mul_pi,
    (cos_sin_two_mul_ballAngle n).2]
  have h377 : (377 : ℝ) ^ n ≠ 0 := by positivity
  simp only [smul_eq_mul]
  field_simp
  ring

/-- `cos (2 (m - m') β) = cos (2 |m - m'| β)` for natural numbers `m`, `m'`. -/
theorem cos_two_mul_sub_eq_dist (m m' : ℕ) (β : ℝ) :
    cos (2 * ((m : ℝ) - m') * β) = cos (2 * (Nat.dist m m' : ℕ) * β) := by
  rcases le_total m' m with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, ← cos_neg]
    ring_nf

/-- **The `β` moments of two cosines** outside the ball. -/
theorem integral_cos_mul_cos_ballAngle (m m' : ℕ) :
    ∫ β in ballAngle..(π / 2), cos (2 * m * β) * cos (2 * m' * β) =
      (ballMoment (Nat.dist m m') + ballMoment (m + m')) / 2 := by
  have h : ∀ β : ℝ, cos (2 * m * β) * cos (2 * m' * β) =
      (cos (2 * (Nat.dist m m' : ℕ) * β) + cos (2 * ((m + m' : ℕ) : ℝ) * β)) / 2 := by
    intro β
    rw [← cos_two_mul_sub_eq_dist, show 2 * ((m : ℝ) - m') * β = 2 * m * β - 2 * m' * β by ring,
      show 2 * ((m + m' : ℕ) : ℝ) * β = 2 * m * β + 2 * m' * β by push_cast; ring, cos_sub,
      cos_add]
    ring
  simp only [h, ballMoment]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun β : ℝ ↦ cos (2 * (Nat.dist m m' : ℕ) * β)).intervalIntegrable
      _ _)
    ((by fun_prop : Continuous fun β : ℝ ↦ cos (2 * ((m + m' : ℕ) : ℝ) * β)).intervalIntegrable
      _ _)]

/-- The sign `±` of the sum term of the `θ` moments: `+` for the radial cosines. -/
def thetaSign (k : Fin 3) : ℝ := if k = 0 then 1 else -1

/-- The shift `δ` of the sum term of the `θ` moments: `1` for the swirl. -/
def thetaShift (k : Fin 3) : ℕ := if k = 2 then 1 else 0

private theorem integral_cos_two_mul_mul_sin (d : ℕ) :
    ∫ θ in (0 : ℝ)..(π / 2), cos (2 * d * θ) * sin θ = quarterSinMoment d :=
  integral_cos_two_mul_nat_mul_mul_sin_zero_to_pi_div_two d

/-- **The `θ` moments of two angular modes of one component.** -/
theorem integral_thetaMode_mul_thetaMode_mul_sin (k : Fin 3) (l l' : ℕ) :
    ∫ θ in (0 : ℝ)..(π / 2), thetaMode k l θ * thetaMode k l' θ * sin θ =
      (quarterSinMoment (Nat.dist l l') +
        thetaSign k * quarterSinMoment (l + l' + thetaShift k)) / 2 := by
  have h : ∀ θ : ℝ, thetaMode k l θ * thetaMode k l' θ * sin θ =
      (cos (2 * (Nat.dist l l' : ℕ) * θ) * sin θ +
        thetaSign k * (cos (2 * ((l + l' + thetaShift k : ℕ) : ℝ) * θ) * sin θ)) / 2 := by
    intro θ
    rw [← cos_two_mul_sub_eq_dist]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [thetaMode, thetaKind, thetaFreq, thetaSign, thetaShift]
      simp only [Fin.isValue, ↓reduceIte, trigMode_zero, Fin.reduceEq, add_zero]
      rw [show 2 * ((l : ℝ) - l') * θ = 2 * l * θ - 2 * l' * θ by ring,
        show 2 * ((l + l' : ℕ) : ℝ) * θ = 2 * l * θ + 2 * l' * θ by push_cast; ring, cos_sub,
        cos_add]
      push_cast
      ring
    · simp only [thetaMode, thetaKind, thetaFreq, thetaSign, thetaShift]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, trigMode_one, add_zero]
      rw [show 2 * ((l : ℝ) - l') * θ = 2 * l * θ - 2 * l' * θ by ring,
        show 2 * ((l + l' : ℕ) : ℝ) * θ = 2 * l * θ + 2 * l' * θ by push_cast; ring, cos_sub,
        cos_add]
      push_cast
      ring
    · simp only [thetaMode, thetaKind, thetaFreq, thetaSign, thetaShift]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, trigMode_one]
      rw [show 2 * ((l : ℝ) - l') * θ = (2 * l + 1) * θ - (2 * l' + 1) * θ by ring,
        show 2 * ((l + l' + 1 : ℕ) : ℝ) * θ = (2 * l + 1) * θ + (2 * l' + 1) * θ by
          push_cast; ring, cos_sub, cos_add]
      push_cast
      ring
  simp only [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, integral_cos_two_mul_mul_sin,
    integral_cos_two_mul_mul_sin]
  · exact (by fun_prop : Continuous fun θ : ℝ ↦
      cos (2 * (Nat.dist l l' : ℕ) * θ) * sin θ).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun θ : ℝ ↦ thetaSign k *
      (cos (2 * ((l + l' + thetaShift k : ℕ) : ℝ) * θ) * sin θ)).intervalIntegrable _ _

end NavierStokes.Nonuniqueness.FiniteRank
