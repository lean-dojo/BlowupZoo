/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.Defs
public import NavierStokes.Unforced.FracCell.GivenProfileDefs
public import NavierStokes.Unforced.FracCell.ReductionAdjointDefs
public import NavierStokes.Unforced.FracCell.Defs
public import NavierStokes.Unforced.FracCell.StatementDefs
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.GivenFields
public import NavierStokes.Unforced.FracCert.DefsLemmas

/-!
# A field given by chart data has the symmetry of the class

## Motivation

The steady fractional certificate works in a class of fields that commute with the rotation by
`2π/m` about the axis and with the reflection in the plane `y₂ = 0`. This module proves that
every field defined from chart data lies in this class. It serves the step from a cell system
to the certificate in the analogue with fractional dissipation (question `unforced`).

## The idea

`fieldOf P D β` is a sum over modes `n` of a phase `exp(i (n m θ + n β λ(|y|)))` times
components in the frame of the radial, polar and azimuthal directions. The components depend on
the point only through `t = |y| / (|y| + L0)` and `x = y₂ / |y|`. The rotation by `2π/m` keeps
`|y|` and `x`, adds `2π/m` to the angle `θ`, so it keeps the phase, and it rotates the frame
with the point. Hence the field commutes with the rotation. The reflection sends
`x` to `-x`. The splines are extended to `x < 0` as even or odd functions, in such a way that
the radial and azimuthal components are even and the polar component is odd; the frame vectors
transform in the matching way. This gives the reflection identity at every point with `y₂ ≠ 0`,
that is almost everywhere, which is what `IsClassField` asks.

## Main results

* **all** `Breakdown.CellCert.GivenFields.fieldOf_class`: for valid chart parameters `P`, every
  field data `D` and every phase parameter `β`, `IsClassField P.m (fieldOf P D β)` holds: the
  field commutes almost everywhere with `turnStep P.m` and with `mirror`. No condition on `D`
  is needed.

The 21 private lemmas give the action of the rotation and of the reflection on the norm, the
angle, the phase, the frame and the reduced field.

## Relations

`fieldOf` and the chart data are defined in `NavierStokes.Unforced.FracCell.StatementDefs`;
`IsClassField`, `turnStep` and `mirror` are in `NavierStokes.Unforced.FracCert.Defs`.
`NavierStokes.Unforced.FracCell.GivenAuxActuator` uses the result for the actuators
(`Breakdown.CellCert.GivenFields.actuator_of_given`).

## What stays open

Nothing: the lemma is proved for all field data as stated. The identities hold almost
everywhere, which is the form of the definition of the class.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

private theorem turn_angle (m : ℕ) (y : Space) :
    ∃ j : ℤ, angleOf (turnStep m y) = angleOf y + 2 * Real.pi / m + 2 * Real.pi * j ∨
      angleOf (turnStep m y) = angleOf y := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 2 * Real.pi / m := ⟨_, rfl⟩
  have hz : (⟨turnStep m y 0, turnStep m y 1⟩ : ℂ) =
      (⟨y 0, y 1⟩ : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, SteadyCert.turn0, SteadyCert.turn1, hθ] <;> ring
  by_cases h0 : (⟨y 0, y 1⟩ : ℂ) = 0
  · refine ⟨0, Or.inr ?_⟩
    unfold angleOf
    rw [hz, h0, zero_mul]
  · have hw : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero,
        sub_zero, add_zero, mul_one, zero_add] at h1 h2
      have := Real.sin_sq_add_cos_sq θ
      rw [h1, h2] at this
      norm_num at this
    have ha := Complex.arg_mul_coe_angle h0 hw
    have hw' : (Complex.arg ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) : Real.Angle) = θ := by
      have := Complex.arg_cos_add_sin_mul_I_coe_angle (θ : Real.Angle)
      rwa [Real.Angle.cos_coe, Real.Angle.sin_coe] at this
    rw [hw', ← hz, ← Real.Angle.coe_add] at ha
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
    refine ⟨j, Or.inl ?_⟩
    unfold angleOf
    rw [← hθ]
    linarith

private theorem turn_phase (P : ChartParams) (hP : IsChartParams P) (n : ℤ) (β : ℝ) (y : Space) :
    modePhase P n β (turnStep P.m y) = modePhase P n β y := by
  have hN := SteadyCert.turnStep_norm P.m y
  have hL : logPhase P (turnStep P.m y) = logPhase P y := by simp [logPhase, hN]
  obtain ⟨j, hj | hj⟩ := turn_angle P.m y
  · unfold modePhase
    rw [hL, hj]
    have hm : (P.m : ℂ) ≠ 0 := by exact_mod_cast hP.m_pos.ne'
    have : Complex.I * ((((n * P.m : ℤ) : ℝ) * (angleOf y + 2 * Real.pi / P.m + 2 * Real.pi * j) +
        n * β * logPhase P y : ℝ) : ℂ) =
        Complex.I * ((((n * P.m : ℤ) : ℝ) * angleOf y + n * β * logPhase P y : ℝ) : ℂ) +
          ((n + n * P.m * j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
      ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · unfold modePhase
    rw [hL, hj]

private def frameCoef (P : ChartParams) (D : FieldData) (β : ℝ) (y : Space) (k : Fin 3) : ℂ :=
  (decayFactor P y : ℂ) * ∑ n ∈ D.modes, modePhase P n β y * reducedField P D n β (chartT P y) (heightRatio y) k

private theorem fieldOf_frame (P : ChartParams) (D : FieldData) (β : ℝ) (y : Space) :
    fieldOf P D β y = ofComponents (fun i => (frameCoef P D β y 0).re * radialVec y i +
      (frameCoef P D β y 1).re * polarVecQ y i + (frameCoef P D β y 2).re * azimVecQ y i) := by
  have hre : ∀ (a b c : ℂ) (r : ℝ), (a * (b * (c * (r : ℂ)))).re = (a * (b * c)).re * r := by
    intro a b c r
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  unfold fieldOf frameCoef
  congr 1
  funext i
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, Complex.add_re, Complex.re_sum, Finset.sum_mul, hre]

private theorem turn_fieldOf (P : ChartParams) (hP : IsChartParams P) (D : FieldData) (β : ℝ) (y : Space) :
    fieldOf P D β (turnStep P.m y) = turnStep P.m (fieldOf P D β y) := by
  have hN := SteadyCert.turnStep_norm P.m y
  have hH : heightRatio (turnStep P.m y) = heightRatio y := by simp only [heightRatio, SteadyCert.turn2, hN]
  have hT : chartT P (turnStep P.m y) = chartT P y := by simp only [chartT, hN]
  have hD : decayFactor P (turnStep P.m y) = decayFactor P y := by simp only [decayFactor, chartS, hT]
  have hA : ∀ k, frameCoef P D β (turnStep P.m y) k = frameCoef P D β y k := by
    intro k
    simp only [frameCoef, hT, hH, hD, turn_phase P hP]
  rw [fieldOf_frame, fieldOf_frame, hA 0, hA 1, hA 2]
  ext j
  fin_cases j <;>
    simp [ofComponents, SteadyCert.turn0, SteadyCert.turn1, SteadyCert.turn2, hN, hH, radialVec, polarVecQ, azimVecQ, qOf] <;> ring

private theorem mirror_fieldOf (P : ChartParams) (D : FieldData) (β : ℝ) (y : Space) (hy : y 2 ≠ 0) :
    fieldOf P D β (mirror y) = mirror (fieldOf P D β y) := by
  have hN := SteadyCert.mirror_norm y
  have hy0 : ‖y‖ ≠ 0 := by
    intro h
    rw [norm_eq_zero] at h
    exact hy (by rw [h]; rfl)
  have hx : heightRatio y ≠ 0 := div_ne_zero hy hy0
  have hH : heightRatio (mirror y) = -heightRatio y := by
    simp only [heightRatio, SteadyCert.mirror_two, hN, neg_div]
  have hT : chartT P (mirror y) = chartT P y := by simp only [chartT, hN]
  have hD : decayFactor P (mirror y) = decayFactor P y := by simp only [decayFactor, chartS, hT]
  have hAng : angleOf (mirror y) = angleOf y := by simp only [angleOf, SteadyCert.mir0, SteadyCert.mir1]
  have hPh : ∀ n, modePhase P n β (mirror y) = modePhase P n β y := by
    intro n
    simp only [modePhase, hAng, logPhase, hN]
  have hA0 : frameCoef P D β (mirror y) 0 = frameCoef P D β y 0 := by
    simp only [frameCoef, hT, hH, hD, hPh, (reducedField_neg P D _ β _ _ hx).1]
  have hA1 : frameCoef P D β (mirror y) 1 = -frameCoef P D β y 1 := by
    simp only [frameCoef, hT, hH, hD, hPh, (reducedField_neg P D _ β _ _ hx).2.1, mul_neg,
      Finset.sum_neg_distrib]
  have hA2 : frameCoef P D β (mirror y) 2 = frameCoef P D β y 2 := by
    simp only [frameCoef, hT, hH, hD, hPh, (reducedField_neg P D _ β _ _ hx).2.2]
  rw [fieldOf_frame, fieldOf_frame, hA0, hA1, hA2]
  ext j
  fin_cases j <;>
    simp [ofComponents, SteadyCert.mir0, SteadyCert.mir1, SteadyCert.mirror_two, hN, hH, radialVec, polarVecQ, azimVecQ, qOf] <;> ring

theorem fieldOf_class (P : ChartParams) (hP : IsChartParams P) (D : FieldData) (β : ℝ) :
    IsClassField P.m (fieldOf P D β) :=
  ⟨Filter.Eventually.of_forall (turn_fieldOf P hP D β),
    ae_coord_two_ne_zero.mono (fun y hy => mirror_fieldOf P D β y hy)⟩

end GivenFields

end CellCert

end Breakdown
