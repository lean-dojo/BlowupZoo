/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.Numerics.Generic

public import AffineCore.Skeleton.Framework.StageAux.SteerBoxesState

/-!
# Linear bounds on the steer tolerances

Small-argument bounds that make the tolerances of `SteerBoxesState` linear in the box constants:
`dKap ≤ 2 rhoDriftPrevA`, `dC1 ≤ dKap + θ^2`, `dC2 ≤ aPrevTolA + 2 dKap` and a linear floor for
`c2Lo`. `d2_shape_le` and `Zhi_div_le` reshape the bound on the remainder `d₂` into the form used by
the letters.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.SteerLetterLin

open BoxesGeneric SteerBoxesState StageAnalysis

/-- `e^x - 1 ≤ 2x` for `0 ≤ x ≤ 1/2`. -/
private theorem exp_sub_one_le_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by linarith [Numerics.exp_le_one_add_two_mul h0 (by linarith)]

/-- If `0 ≤ rhoDriftPrevA ≤ 1/2`, then `0 ≤ dKap ≤ 2 rhoDriftPrevA`. -/
theorem dKap_window (c : SteerBoxConsts) (h0 : 0 ≤ c.carried.rhoDriftPrevA)
    (h1 : c.carried.rhoDriftPrevA ≤ 1 / 2) : 0 ≤ dKap c ∧ dKap c ≤ 2 * c.carried.rhoDriftPrevA := by
  unfold dKap
  exact ⟨by linarith [Real.add_one_le_exp c.carried.rhoDriftPrevA], exp_sub_one_le_two_mul h0 h1⟩

/-- If `aPrevTolA ≤ 1` and `dKap ≥ 0`, then `dC2 ≤ aPrevTolA + 2 dKap`. -/
theorem dC2_le (c : SteerBoxConsts) (ha1 : c.carried.aPrevTolA ≤ 1) (hk0 : 0 ≤ dKap c) :
    dC2 c ≤ c.carried.aPrevTolA + 2 * dKap c := by
  unfold dC2; nlinarith

/-- If `dKap ≤ 1`, then `dC1 ≤ dKap + thetaA^2`. -/
theorem dC1_le (c : SteerBoxConsts) (pd : Protocol.ProtocolData) (j : ℕ) (hk1 : dKap c ≤ 1) :
    dC1 c pd j ≤ dKap c + thetaA c pd j ^ 2 := by
  unfold dC1; nlinarith [sq_nonneg (thetaA c pd j)]

/-- If `aPrevTolA ≤ 1`, the floor of `c₂` is at least `(1 - aPrevTolA)(1 - rhoDriftPrevA)`. -/
theorem c2Lo_ge (c : SteerBoxConsts) (ha1 : c.carried.aPrevTolA ≤ 1) :
    (1 - c.carried.aPrevTolA) * (1 - c.carried.rhoDriftPrevA) ≤ c2Lo c := by
  unfold c2Lo
  have := Real.add_one_le_exp (-c.carried.rhoDriftPrevA)
  nlinarith

/-- The unfolded form of `thetaA`. -/
theorem thetaA_eq (c : SteerBoxConsts) (pd : Protocol.ProtocolData) (j : ℕ) :
    thetaA c pd j = (|c.vthTopLoA| + |c.vthTopHiA|) * |tiltScaleAt pd j| := by rfl

/-- Reshaping of the remainder bound: if `Z / κ₀ ≤ M` and `0 ≤ θ ≤ θhi`, then
`(1 + a)(Z θ^2/2 + (1 + κt) κ₀ φ^2/2) / (κ₀ χ) ≤ (1 + a)(M θhi^2/2 + (1 + κt) φ^2/2) / χ`. -/
theorem d2_shape_le {a Z κ₀ θ θhi κt φ χ M : ℝ} (ha : 0 ≤ 1 + a) (hκ₀ : 0 < κ₀) (hχ : 0 < χ)
    (hM : Z / κ₀ ≤ M) (hM0 : 0 ≤ M) (hθ0 : 0 ≤ θ) (hθ : θ ≤ θhi) :
    (1 + a) * (Z * (θ ^ 2 / 2) + (1 + κt) * κ₀ * (φ ^ 2 / 2)) / (κ₀ * χ) ≤
      (1 + a) * (M * (θhi ^ 2 / 2) + (1 + κt) * (φ ^ 2 / 2)) / χ := by
  have hZ : Z ≤ M * κ₀ := by rwa [div_le_iff₀ hκ₀] at hM
  have hθ2 : θ ^ 2 ≤ θhi ^ 2 := pow_le_pow_left₀ hθ0 hθ 2
  have h1 : Z * (θ ^ 2 / 2) ≤ M * κ₀ * (θhi ^ 2 / 2) := by
    calc Z * (θ ^ 2 / 2) ≤ M * κ₀ * (θ ^ 2 / 2) := mul_le_mul_of_nonneg_right hZ (by positivity)
      _ ≤ M * κ₀ * (θhi ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hnum : (1 + a) * (Z * (θ ^ 2 / 2) + (1 + κt) * κ₀ * (φ ^ 2 / 2)) ≤
      (1 + a) * (κ₀ * (M * (θhi ^ 2 / 2) + (1 + κt) * (φ ^ 2 / 2))) := by nlinarith
  calc (1 + a) * (Z * (θ ^ 2 / 2) + (1 + κt) * κ₀ * (φ ^ 2 / 2)) / (κ₀ * χ)
      ≤ (1 + a) * (κ₀ * (M * (θhi ^ 2 / 2) + (1 + κt) * (φ ^ 2 / 2))) / (κ₀ * χ) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (1 + a) * (M * (θhi ^ 2 / 2) + (1 + κt) * (φ ^ 2 / 2)) / χ := by grind

/-- If `|z₁ / κ₀ - 1| ≤ a₁` and `lamMax = c κ₀` with `c ≥ 0`, then
`max(|z₁|, |lamMax| |χ₁| H2) / κ₀ ≤ max(1 + a₁, c |χ₁| H2)`. -/
theorem Zhi_div_le {z₁ κ₀ a₁ lamMax c χ₁ H2 : ℝ} (hκ₀ : 0 < κ₀) (hz : |z₁ / κ₀ - 1| ≤ a₁)
    (hlam : lamMax = c * κ₀) (hc : 0 ≤ c) :
    max |z₁| (|lamMax| * |χ₁| * H2) / κ₀ ≤ max (1 + a₁) (c * |χ₁| * H2) := by
  rw [div_le_iff₀ hκ₀, max_le_iff]
  constructor
  · have h1 : |z₁ / κ₀| ≤ 1 + a₁ := by
      have := abs_sub_abs_le_abs_sub (z₁ / κ₀) 1
      rw [abs_one] at this; linarith
    rw [abs_div, abs_of_pos hκ₀, div_le_iff₀ hκ₀] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hκ₀.le)
  · rw [hlam, abs_mul, abs_of_nonneg hc, abs_of_pos hκ₀]
    have : c * κ₀ * |χ₁| * H2 = (c * |χ₁| * H2) * κ₀ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hκ₀.le

end AffineCore.Skeleton.StageAux.SteerLetterLin
