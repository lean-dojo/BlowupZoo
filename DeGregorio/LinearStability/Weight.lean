/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The singular weight in the Chen–Hou–Huang stability estimate

We define the singular weight `φ` of equation (4.6) of Chen, Hou and Huang, with the reciprocal
applied only to the cutoff-weighted profile factor. Multiplying the weight by that profile factor
then recovers the explicit singular kernel used in equation (4.18).

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, equations (4.6) and (4.18).
-/

@[expose] public section

namespace DeGregorio.LinearStability

open Asymptotics Filter

noncomputable section

/-- The explicit singular kernel in equation (4.6). -/
def singularKernel (L e f x : ℝ) : ℝ :=
  -x ^ (-3 : ℤ) - e * x ^ (-1 : ℤ) -
    f * (2 * x / (L ^ 2 - x ^ 2))

/-- The profile factor adapted to the origin. -/
def originProfileFactor (omegaBar omegaBarX : ℝ → ℝ) (x : ℝ) : ℝ :=
  omegaBar x - (1 / 5 : ℝ) * x * omegaBarX x

/-- The profile factor adapted to the right endpoint. -/
def rightProfileFactor (L : ℝ) (omegaBar omegaBarX : ℝ → ℝ) (x : ℝ) : ℝ :=
  omegaBar x - (1 / 3 : ℝ) * (x - L) * omegaBarX x

/-- The cutoff-weighted sum of the two profile factors in equation (4.6). -/
def profileCombination (L : ℝ) (chiOrigin chiRight omegaBar omegaBarX : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  chiOrigin x * originProfileFactor omegaBar omegaBarX x +
    chiRight x * rightProfileFactor L omegaBar omegaBarX x

/-- The singular energy weight from equation (4.6).

The formula is `singularKernel * profileCombination⁻¹`, not the reciprocal of their product. -/
def energyWeight (L e f : ℝ)
    (chiOrigin chiRight omegaBar omegaBarX : ℝ → ℝ) (x : ℝ) : ℝ :=
  singularKernel L e f x *
    (profileCombination L chiOrigin chiRight omegaBar omegaBarX x)⁻¹

/-- Equation (4.18)'s defining cancellation. -/
theorem profileCombination_mul_energyWeight
    {L e f x : ℝ} {chiOrigin chiRight omegaBar omegaBarX : ℝ → ℝ}
    (hprofile :
      profileCombination L chiOrigin chiRight omegaBar omegaBarX x ≠ 0) :
    profileCombination L chiOrigin chiRight omegaBar omegaBarX x *
        energyWeight L e f chiOrigin chiRight omegaBar omegaBarX x =
      singularKernel L e f x := by
  unfold energyWeight
  field_simp

/-- The weight is positive when both factors displayed in equation (4.6) are negative. -/
theorem energyWeight_pos
    {L e f x : ℝ} {chiOrigin chiRight omegaBar omegaBarX : ℝ → ℝ}
    (hkernel : singularKernel L e f x < 0)
    (hprofile :
      profileCombination L chiOrigin chiRight omegaBar omegaBarX x < 0) :
    0 < energyWeight L e f chiOrigin chiRight omegaBar omegaBarX x := by
  exact mul_pos_of_neg_of_neg hkernel (inv_neg_iff.mpr hprofile)

/-- Measurability of the explicit singular kernel. -/
private theorem measurable_singularKernel (L e f : ℝ) :
    Measurable (singularKernel L e f) := by
  unfold singularKernel
  fun_prop

/-- Measurability of the profile combination. -/
private theorem measurable_profileCombination
    {L : ℝ} {chiOrigin chiRight omegaBar omegaBarX : ℝ → ℝ}
    (hchiOrigin : Measurable chiOrigin)
    (hchiRight : Measurable chiRight)
    (homegaBar : Measurable omegaBar)
    (homegaBarX : Measurable omegaBarX) :
    Measurable (profileCombination L chiOrigin chiRight omegaBar omegaBarX) := by
  unfold profileCombination originProfileFactor rightProfileFactor
  fun_prop

/-- Measurability of the Section 4.2 energy weight. -/
theorem measurable_energyWeight
    {L e f : ℝ} {chiOrigin chiRight omegaBar omegaBarX : ℝ → ℝ}
    (hchiOrigin : Measurable chiOrigin)
    (hchiRight : Measurable chiRight)
    (homegaBar : Measurable omegaBar)
    (homegaBarX : Measurable omegaBarX) :
    Measurable (energyWeight L e f chiOrigin chiRight omegaBar omegaBarX) := by
  unfold energyWeight
  exact (measurable_singularKernel L e f).mul
    (measurable_profileCombination hchiOrigin hchiRight homegaBar homegaBarX).inv

end

end DeGregorio.LinearStability
