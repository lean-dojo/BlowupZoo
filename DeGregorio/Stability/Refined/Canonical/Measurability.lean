/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.EndpointBounds
public import DeGregorio.Stability.Refined.ReserveDomain

/-!
# Measurability of the canonical refined boundary data

The outgoing derivative is measurable even at spline knots. Consequently the
step cutoffs and the singular energy weights give measurable boundary numerators
and a measurable reserve on the whole line.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles
open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "φ" =>
  energyWeight 10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "A₀" => (fun x : ℝ ↦ deriv (deriv f₀) x * ψ x)
local notation "W₀" => Refined.boundaryWeight 10 A₀ refinedCoefficientRightDeriv φ
local notation "n₀" => Refined.numerators 10 A₀ refinedCoefficientRightDeriv

private theorem measurable_coefficient : Measurable A₀ :=
  (measurable_deriv (deriv f₀)).mul
    (measurable_derivativeEnergyWeight
      (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable)

/-- The refined reserve is globally measurable. -/
theorem measurable_boundaryWeight : Measurable W₀ :=
  Refined.measurable_boundaryWeight measurable_coefficient measurable_refinedCoefficientRightDeriv
    (measurable_energyWeight
      (contDiff_originCutoff (n := 0)).continuous.measurable
      (contDiff_rightCutoff (n := 0)).continuous.measurable
      (exists_lipschitzWith_interpolatedProfile exactSlopes).choose_spec.continuous.measurable
      (measurable_deriv f₀))

/-- The completed Hilbert remainder is measurable. -/
theorem measurable_hilbertRemainder : Measurable (Refined.hilbertRemainder A₀) := by
  have hA := measurable_coefficient
  unfold Refined.hilbertRemainder
  fun_prop

/-- All six distinct canonical boundary numerators are globally measurable. -/
theorem measurable_numerators (i : Fin 3 × Bool) : Measurable (n₀ i) := by
  have hA := measurable_coefficient
  have hAX := measurable_refinedCoefficientRightDeriv
  have hl := Refined.measurable_stepLeft
  have hr := Refined.measurable_stepRight
  obtain ⟨i, b⟩ := i
  change Measurable (fun x ↦ n₀ (i, b) x)
  fin_cases i <;> cases b <;>
    dsimp only [Refined.numerators, Refined.r1, Refined.r2, Refined.r3,
      VelocityMoments.gc, VelocityMoments.g0, VelocityMoments.gL] <;> fun_prop

end DeGregorio.Stability.Refined.Canonical
