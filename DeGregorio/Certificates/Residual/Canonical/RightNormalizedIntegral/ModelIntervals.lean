/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.QuadraticModel
public import CAS.Continuum.Quadrature.CellRange

/-!
# Rational intervals for the quartic residual model

We expand the residual before taking interval bounds. The linear reaction
terms cancel, leaving five coefficients built from the already checked
midpoint jets. Horner evaluation then bounds the whole model on each rational
subinterval, without new Hilbert-transform samples.
-/

@[expose] public section

open CAS.Splines CAS.Continuum RationalInterval
open DeGregorio.Profiles
open DeGregorio.Certificates.Residual.Convolution
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (candidateCurvature candidateCurvature_sound candidateCenteredCoefficients_one)

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The five coefficients of the residual model, enclosed before evaluation in space. -/
def modelCoefficientIntervals (i : Fin 8000) : Fin 5 → RationalInterval :=
  let A := midpointReaction i
  let B := midpointTransport i
  let V := candidateCurvature i
  let p := fun j ↦ const (candidateCenteredCoefficients 0 i j)
  ![(A.mul (p 0)).sub (B.mul (p 1)),
    (V.mul (p 0)).sub (B.mul ((const 2).mul (p 2))),
    (((V.mul (const (1 / 2))).mul (p 1)).sub (A.mul (p 2))).sub
      (((const 3).mul B).mul (p 3)),
    ((const (-2)).mul A).mul (p 3),
    ((V.mul (const (-1 / 2))).mul (p 3))]

/-- Real coefficients of the same quartic, in the displacement from the midpoint. -/
noncomputable def modelCoefficients (i : Fin 8000) : Fin 5 → ℝ :=
  let m : ℝ := referenceMidpointQ i
  let A := candidateNormalization +
    deriv (interpolatedVelocity GlobalReplay.candidateSlopes) m
  let B := candidateNormalization * m + interpolatedVelocity GlobalReplay.candidateSlopes m
  let V := deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) m
  let p := fun j ↦ (candidateCenteredCoefficients 0 i j : ℝ)
  ![A * p 0 - B * p 1, V * p 0 - B * (2 * p 2),
    V * (1 / 2) * p 1 - A * p 2 - 3 * B * p 3,
    -2 * A * p 3, V * (-1 / 2) * p 3]

/-- Each coefficient enclosure contains the corresponding midpoint expression. -/
private theorem modelCoefficientIntervals_sound (i : Fin 8000) (j : Fin 5) :
    (modelCoefficientIntervals i j).MemReal (modelCoefficients i j) := by
  have hA := midpointReaction_sound i
  have hB := midpointTransport_sound i
  have hV := candidateCurvature_sound i
  have hp (j : Fin 4) := memReal_const (candidateCenteredCoefficients 0 i j)
  have htwo : (const 2).MemReal (2 : ℝ) := by simpa using memReal_const (2 : ℚ)
  have hthree : (const 3).MemReal (3 : ℝ) := by simpa using memReal_const (3 : ℚ)
  have hhalf : (const (1 / 2)).MemReal (1 / 2 : ℝ) := by
    simpa using memReal_const (1 / 2 : ℚ)
  have hnegTwo : (const (-2)).MemReal (-2 : ℝ) := by
    simpa using memReal_const (-2 : ℚ)
  have hnegHalf : (const (-1 / 2)).MemReal (-1 / 2 : ℝ) := by
    simpa using memReal_const (-1 / 2 : ℚ)
  fin_cases j
  · exact sub_sound (mul_sound hA (hp 0)) (mul_sound hB (hp 1))
  · exact sub_sound (mul_sound hV (hp 0)) (mul_sound hB (mul_sound htwo (hp 2)))
  · exact sub_sound
      (sub_sound (mul_sound (mul_sound hV hhalf) (hp 1)) (mul_sound hA (hp 2)))
      (mul_sound (mul_sound hthree hB) (hp 3))
  · exact mul_sound (mul_sound hnegTwo hA) (hp 3)
  · exact mul_sound (mul_sound hV hnegHalf) (hp 3)

/-- Expanding the model exposes cancellation before its interval evaluation. -/
private theorem residualModel_eq_horner (i : Fin 8000) (x : ℝ) :
    residualModel i x =
      let t := x - (referenceMidpointQ i : ℝ)
      let c := modelCoefficients i
      c 0 + t * (c 1 + t * (c 2 + t * (c 3 + t * c 4))) := by
  have hsum (p : Fin 4 → ℚ) (t : ℝ) :
      (∑ r : Fin 4, (p r : ℝ) * t ^ r.val) =
        (p 0 : ℝ) + (p 1 : ℝ) * t + (p 2 : ℝ) * t ^ 2 + (p 3 : ℝ) * t ^ 3 := by
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 by rfl, pow_zero, pow_one, mul_one]
  have hsumDeriv (p : Fin 4 → ℚ) (t : ℝ) :
      (∑ r : Fin 4, ((![p 1, 2 * p 2, 3 * p 3, 0] r : ℚ) : ℝ) * t ^ r.val) =
        (p 1 : ℝ) + 2 * (p 2 : ℝ) * t + 3 * (p 3 : ℝ) * t ^ 2 := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zero, pow_zero, pow_one,
      mul_one, zero_mul, add_zero]
  have hhorner (A B V p₀ p₁ p₂ p₃ t : ℝ) :
      (A + V * t) * (p₀ + p₁ * t + p₂ * t ^ 2 + p₃ * t ^ 3) -
        (B + A * t + V / 2 * t ^ 2) * (p₁ + 2 * p₂ * t + 3 * p₃ * t ^ 2) =
      (A * p₀ - B * p₁) + t * ((V * p₀ - B * (2 * p₂)) +
        t * ((V * (1 / 2) * p₁ - A * p₂ - 3 * B * p₃) +
          t * ((-2 * A * p₃) + t * (V * (-1 / 2) * p₃)))) := by
    cas
  have hp := candidateCenteredCoefficients_sound 0 i (x - (referenceMidpointQ i : ℝ))
  have hq := candidateCenteredCoefficients_sound 1 i (x - (referenceMidpointQ i : ℝ))
  simp only [Function.iterate_zero_apply, sub_add_cancel] at hp
  rw [hsum] at hp
  simp only [Function.iterate_one, sub_add_cancel, candidateCenteredCoefficients_one] at hq
  rw [hsumDeriv] at hq
  unfold residualModel
  rw [hp, hq]
  dsimp only [transportModel, reactionModel, modelCoefficients,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact hhorner _ _ _ _ _ _ _ _

/-- Horner evaluation of the quartic on an interval of midpoint displacements. -/
def modelRange (i : Fin 8000) (T : RationalInterval) : RationalInterval :=
  let c := modelCoefficientIntervals i
  (c 0).add (T.mul ((c 1).add (T.mul ((c 2).add (T.mul ((c 3).add (T.mul (c 4))))))))

/-- The interval contains the model everywhere in the chosen displacement interval. -/
theorem modelRange_sound (i : Fin 8000) (T : RationalInterval) {x : ℝ}
    (hx : T.MemReal (x - (referenceMidpointQ i : ℝ))) :
    (modelRange i T).MemReal (residualModel i x) := by
  rw [residualModel_eq_horner]
  have hc := modelCoefficientIntervals_sound i
  exact add_sound (hc 0) (mul_sound hx
    (add_sound (hc 1) (mul_sound hx
      (add_sound (hc 2) (mul_sound hx
        (add_sound (hc 3) (mul_sound hx (hc 4))))))))

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
