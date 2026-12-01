/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.Spatial
public import DeGregorio.Profiles.EnergyWeights.Profile

/-!
# Canonical jet ranges for the refined boundary estimate

The first three ranges reuse the checked Bernstein controls, including the full
slope residual. The third polynomial derivative is constant on each panel.
Its interval retains both slope uncertainties and uses the outgoing polynomial
at a knot, as required by the canonical right derivative of `f'' ψ`.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Profiles.NonlinearWeightBounds Profiles.GlobalReplay
open CAS.Splines CAS.Continuum Set Polynomial

/-- The physical coordinate range of one closed paper panel. -/
def coordinateRange (i : ℕ) : RationalInterval :=
  (RationalInterval.const (1 / 800)).mul (integerHull i (i + 1))

/-- The canonical profile value range in physical units. -/
def valueRange (i : ℕ) : RationalInterval :=
  (RationalInterval.const (1 / (2400 * denominator))).mul (transitionValueRange i)

/-- The canonical first derivative range in physical units. -/
def firstRange (i : ℕ) : RationalInterval :=
  (RationalInterval.const (1 / (3 * denominator))).mul (transitionFirstRange i)

/-- The canonical second derivative range in physical units. -/
def secondRange (i : ℕ) : RationalInterval :=
  (RationalInterval.const (800 / (3 * denominator))).mul (transitionSecondRange i)

/-- The constant third jet, with the certified uncertainty of both endpoint slopes. -/
def thirdRange (i : ℕ) : RationalInterval :=
  let a := 1600 * (valueInteger i - valueInteger (i + 1)) +
    slopeInteger i + slopeInteger (i + 1)
  (RationalInterval.const (3840000 / denominator)).mul
    (integerHull (a - 2 * residualBudget) (a + 2 * residualBudget))

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes

/-- The existing Bernstein replay encloses the physical coordinate and first three jets. -/
theorem ranges_mem_actual (i : Fin 8000) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    (coordinateRange i.val).MemReal x ∧
      (valueRange i.val).MemReal (f₀ x) ∧
      (firstRange i.val).MemReal (deriv f₀ x) ∧
      (secondRange i.val).MemReal (deriv (deriv f₀) x) := by
  obtain ⟨hX, hP, hQ, hR⟩ := transitionRanges_mem_actual i hx hpanel
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := RationalInterval.mul_sound
      (RationalInterval.memReal_const (1 / 800)) hX
    convert h using 1
    · rfl
    · norm_num
      ring
  · have h := RationalInterval.mul_sound
      (RationalInterval.memReal_const (1 / (2400 * denominator))) hP
    convert h using 1
    · rfl
    · norm_num [denominator]
      ring
  · have h := RationalInterval.mul_sound
      (RationalInterval.memReal_const (1 / (3 * denominator))) hQ
    convert h using 1
    · rfl
    · norm_num [denominator]
      ring
  · have h := RationalInterval.mul_sound
      (RationalInterval.memReal_const (800 / (3 * denominator))) hR
    convert h using 1
    · rfl
    · norm_num [denominator]
      ring

/-- The outgoing third jet is enclosed even at the left knot of its panel. -/
theorem thirdRange_mem_actual (i : Fin 8000) (x : ℝ) :
    (thirdRange i.val).MemReal
      ((((referenceInput exactSlopes).polynomialData referenceMesh).piece i
        ).derivative.derivative.derivative.eval x) := by
  let a : ℤ := 1600 * (valueInteger i.val - valueInteger (i.val + 1)) +
    slopeInteger i.val + slopeInteger (i.val + 1)
  have hs₀ := abs_le.mp (abs_scaled_exactSlope_sub_le i.castSucc)
  have hs₁ := abs_le.mp (abs_scaled_exactSlope_sub_le i.succ)
  simp only [Fin.val_castSucc, Fin.val_succ] at hs₀ hs₁
  have hm : (integerHull (a - 2 * residualBudget) (a + 2 * residualBudget)).MemReal
      (1600 * ((valueInteger i.val : ℝ) - valueInteger (i.val + 1)) +
        denominator * exactSlopes i.castSucc + denominator * exactSlopes i.succ) := by
    simp only [integerHull, RationalInterval.MemReal, RationalInterval.hull_lo,
      RationalInterval.hull_hi, RationalInterval.const_lo, RationalInterval.const_hi,
      Rat.cast_min, Rat.cast_max, Rat.cast_intCast]
    constructor
    · apply (min_le_left _ _).trans
      dsimp only [a]
      push_cast
      linarith [hs₀.1, hs₁.1]
    · apply le_trans _ (le_max_right _ _)
      dsimp only [a]
      push_cast
      linarith [hs₀.2, hs₁.2]
  have h := RationalInterval.mul_sound
    (RationalInterval.memReal_const (3840000 / denominator)) hm
  change (thirdRange i.val).MemReal _ at h
  convert h using 1
  simp only [HermiteData.polynomialData, referenceMesh_panel_width,
    Approximation.hermitePolynomial_third_jet, referenceInput, all_values_eq]
  change 3840000 *
      (1600 * ((valueInteger i.val : ℝ) / denominator -
        (valueInteger (i.val + 1) : ℝ) / denominator) +
        exactSlopes i.castSucc + exactSlopes i.succ) = _
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
  unfold denominator
  cas

end

end DeGregorio.Stability.Refined.Canonical
