/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Certificate
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.EndpointBounds
public import CAS.Continuum.Interval.Rational.Integral

/-!
# Assembling the signed Gram integrals

The endpoint estimates cover the first sixteen spline panels and the last
panel. The remaining panels fill `[1/50,7999/800]`. Adding these three integrals
retains the signs of the moment products, which matter for the fourth trace.
The normalized L² vectors supply integrability on the entire support.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory PDE.Analysis CAS.Continuum RationalInterval
open CAS.Analysis
open DeGregorio.Profiles
open _root_.DeGregorio.LinearStability VelocityMoments

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)
local notation "n₀" => numerators 10 (deriv f₀) originCutoff rightCutoff φ

/-- The global normalized L² bounds make every signed Gram density integrable. -/
private theorem integrableOn_gramDensity (i j : Fin 3 × Bool) :
    IntegrableOn (gramDensity i j) (Ioo (0 : ℝ) 10) := by
  exact integrable_mul_div_of_memLp_div_sqrt
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      mul_pos (ReserveCells.reserve_pos hx) (TimeDerivative.Coercivity.weight_pos hx))
    (memLp_normalized_numerators i) (memLp_normalized_numerators j)

/-- Any closed subinterval of the support is an integration domain for the density. -/
theorem intervalIntegrable_gramDensity (i j : Fin 3 × Bool)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (gramDensity i j) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    ((integrableOn_gramDensity i j).mono_set fun _ hx ↦
      ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩)

/-- Add the two checked collars to a signed enclosure of the regular integral. -/
def integralBox (regular : Matrix (Fin 3 × Bool) (Fin 3 × Bool) RationalInterval)
    (i j : Fin 3 × Bool) : RationalInterval :=
  ((originIntegralBox i j).add (regular i j)).add (rightIntegralBox i j)

/-- The three signed integral ranges cover the integral on the full support. -/
private theorem integralBox_sound
    {regular : Matrix (Fin 3 × Bool) (Fin 3 × Bool) RationalInterval}
    (hregular : ∀ i j, (regular i j).MemReal
      (∫ x in (1 / 50 : ℝ)..(7999 / 800 : ℝ), gramDensity i j x))
    (i j : Fin 3 × Bool) :
    (integralBox regular i j).MemReal (∫ x in Ioo (0 : ℝ) 10, gramDensity i j x) := by
  have ho := originIntegralBox_sound i j
  have hr := rightIntegralBox_sound i j
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)] at ho
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)] at hr
  have hs := add_sound (add_sound ho (hregular i j)) hr
  have hleft := intervalIntegrable_gramDensity i j (a := 0) (b := 1 / 50)
    (by norm_num) (by norm_num) (by norm_num)
  have hmiddle := intervalIntegrable_gramDensity i j (a := 1 / 50) (b := 7999 / 800)
    (by norm_num) (by norm_num) (by norm_num)
  have hright := intervalIntegrable_gramDensity i j (a := 7999 / 800) (b := 10)
    (by norm_num) (by norm_num) (by norm_num)
  rw [intervalIntegral.integral_add_adjacent_intervals hleft hmiddle,
    intervalIntegral.integral_add_adjacent_intervals (hleft.trans hmiddle) hright,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 10),
    integral_Ioc_eq_integral_Ioo] at hs
  exact hs

/-- Swap each row to obtain the interval matrix used by the nonlocal coercivity bound. -/
def pairedIntegralBox
    (regular : Matrix (Fin 3 × Bool) (Fin 3 × Bool) RationalInterval) :
    Matrix (Fin 3 × Bool) (Fin 3 × Bool) RationalInterval :=
  fun i j ↦ integralBox regular (momentPairSwap i) j

/-- The row pairing agrees with the weighted moment matrix. -/
theorem pairedIntegralBox_sound
    {regular : Matrix (Fin 3 × Bool) (Fin 3 × Bool) RationalInterval}
    (hregular : ∀ i j, (regular i j).MemReal
      (∫ x in (1 / 50 : ℝ)..(7999 / 800 : ℝ), gramDensity i j x))
    (i j : Fin 3 × Bool) :
    (pairedIntegralBox regular i j).MemReal
      (pairedMomentMatrix (volume.restrict (Ioo 0 10))
        (fun x ↦ R₀ x * φ x) n₀ momentPairSwap i j) :=
  integralBox_sound hregular (momentPairSwap i) j

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration
