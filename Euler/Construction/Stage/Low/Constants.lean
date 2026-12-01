/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Base.Packet.Setup
public import Euler.Construction.Stage.First.LowBounds

/-!
# The low-order constants

The constants `C_M` and `C_H` of (5.4) and the frame constant are fixed before the stage and the
base scale (§5.2). Each is the least value satisfying its propagation guards, and the frame
constant satisfies `C_F² = C_M² + C_H`. `initial_bounds` checks the bounds at the first stage.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 15.1.
-/

public section

noncomputable section

namespace Euler.PacketLowConstants

open Euler.BaseDatum Euler.PacketFirstLowBounds Euler.PacketGeometryLowBounds

/-- The gradient constant `C_M`: the least value above `4` and the two lower bounds needed by the
initial and successor gradient estimates. -/
def gradientConstant : ℝ :=
  max 4 (max (initialCoefficientCost + firstRatio + 1) (4 * goodRatio))

/-- The Hessian constant `C_H`: the least value above `4`, the initial Hessian estimate and the
good-time contribution `8 C_M goodRatio`. -/
def hessianConstant : ℝ :=
  max 4 (max (initialCoefficientCost + 2 * initialCoefficientCost * firstRatio + 1)
    (8 * gradientConstant * goodRatio))

/-- The frame constant `C_F = √(C_M² + C_H)`. -/
def frameConstant : ℝ := Real.sqrt (gradientConstant ^ 2 + hessianConstant)

/-- A constant satisfies the gradient guards exactly when it is at least `gradientConstant`. -/
private theorem gradient_le_iff {C : ℝ} :
    gradientConstant ≤ C ↔ 4 ≤ C ∧
      initialCoefficientCost + firstRatio + 1 ≤ C ∧ 4 * goodRatio ≤ C := by
  simp only [gradientConstant, max_le_iff]

/-- The gradient constant is at least four and satisfies its guards. -/
theorem gradient_properties : 4 ≤ gradientConstant ∧
    initialCoefficientCost + firstRatio + 1 ≤ gradientConstant ∧
    4 * goodRatio ≤ gradientConstant :=
  gradient_le_iff.mp le_rfl

/-- The gradient constant is nonnegative. -/
theorem gradient_nonneg : 0 ≤ gradientConstant :=
  (by norm_num : (0 : ℝ) ≤ 4).trans gradient_properties.1

/-- A constant satisfies the Hessian guards exactly when it is at least `hessianConstant`. -/
private theorem hessian_le_iff {C : ℝ} :
    hessianConstant ≤ C ↔ 4 ≤ C ∧
      initialCoefficientCost + 2 * initialCoefficientCost * firstRatio + 1 ≤ C ∧
      8 * gradientConstant * goodRatio ≤ C := by
  simp only [hessianConstant, max_le_iff]

/-- The Hessian constant is at least four and satisfies its guards. -/
theorem hessian_properties : 4 ≤ hessianConstant ∧
    initialCoefficientCost + 2 * initialCoefficientCost * firstRatio + 1 ≤ hessianConstant ∧
    8 * gradientConstant * goodRatio ≤ hessianConstant :=
  hessian_le_iff.mp le_rfl

/-- The Hessian constant is nonnegative. -/
theorem hessian_nonneg : 0 ≤ hessianConstant :=
  (by norm_num : (0 : ℝ) ≤ 4).trans hessian_properties.1

/-- `frameConstant² = gradientConstant² + hessianConstant`. -/
private theorem frame_sq : frameConstant ^ 2 = gradientConstant ^ 2 + hessianConstant :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) hessian_nonneg)

/-- The frame constant is at least one and dominates the gradient constant. -/
theorem frame_properties : 1 ≤ frameConstant ∧ gradientConstant ≤ frameConstant ∧
    gradientConstant ^ 2 + hessianConstant ≤ frameConstant ^ 2 := by
  have hgradient : gradientConstant ≤ frameConstant :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hessian_nonneg)
  exact ⟨(by linarith [gradient_properties.1] : 1 ≤ gradientConstant).trans hgradient,
    hgradient, frame_sq.ge⟩

/-- The constants satisfy the gradient and Hessian bounds at the first stage. -/
theorem initial_bounds (h e : ℝ) (hh : 1 ≤ h) (he : e ≤ 1) :
    initialCoefficientCost + h * firstRatio + e ≤ gradientConstant * h ∧
    initialCoefficientCost + 2 * initialCoefficientCost * (h * firstRatio) + e ≤
      hessianConstant * h := by
  have hc := mul_le_mul_of_nonneg_left hh initialCoefficientCost_nonneg
  have hm := mul_le_mul_of_nonneg_right gradient_properties.2.1 (zero_le_one.trans hh)
  have hH := mul_le_mul_of_nonneg_right hessian_properties.2.1 (zero_le_one.trans hh)
  constructor <;> nlinarith only [hc, hm, hH, hh, he]

end Euler.PacketLowConstants
