/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Amplification.NextFrame.Quantitative

public import Euler.Original.Amplification.Statement

/-!
# Consequences of the guards of §4.1

The hypotheses of §4.1 (iii) enter `PhysicalGeometryData` as numerical guards. In place of the
smallness condition (4.5) the record has the field `PhysicalGeometryData.small`,
`10⁶ K e Θ⁴⁰ ≤ 1`, where `e = 16 (ε Θ (4G)² + d)` is the stage error and
`K = neighborStabilityConstant ≈ 6.4·10⁸`. The guards imply the elementary facts used in
the proof of Proposition 4.1: positivity of the scales, `1 ≤ τ_tar ≤ H ≤ Θ` for the scaled target
`τ_tar = x_tar/σ`, `ε ≤ e ≤ 1/2`, and the separate smallness conditions of the ray, velocity and
propagator estimates.

Its key lemma is `PhysicalGeometryData.action_error`, the coefficient bound of §4.3. At every
label and every scaled time in `[0, H]`, the matrix of `M ξ` in the scaled frame (4.16) is within
`3e` of the ideal matrix whose only nonzero entries are the leading coefficients `B_pq/a = 1`,
`ε²h/a = 1` and `B_nq/a = β` of (4.19). The pressure sign (4.9) and the frame transfer (4.10)
use it at the labels and at the target.

## Main results

* `PhysicalGeometryData.target_one`, `PhysicalGeometryData.target_le_Theta`: `1 ≤ τ_tar ≤ Θ`.
* `PhysicalGeometryData.epsilon_le_error`, `PhysicalGeometryData.error_le_half`: `ε ≤ e ≤ 1/2`.
* `PhysicalGeometryData.ray_error_small`, `PhysicalGeometryData.relative_error_small`,
  `PhysicalGeometryData.propagator_small`: the smallness conditions of the ray, velocity and
  propagator estimates.
* `PhysicalGeometryData.action_error`: the coefficient bound of §4.3.
* `PhysicalGeometryData.target_shear_lower`: the shear at the target time is at least
  `a / (2ε²)`, half of its activation value.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.1 and 4.3; Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.PacketMovingFrame.PhysicalGeometryData

open Set Real Euler.PacketRay Euler.PacketFrameQuantitative

variable {α : Type*} (D : PhysicalGeometryData α)

/-- The frozen coupling `a ≥ 1/2` is positive. -/
theorem a_pos : 0 < D.a := by linarith only [D.a_lower]
/-- The stage horizon bound `Θ ≥ 1` is positive. -/
theorem Theta_pos : 0 < D.Θ := by linarith only [D.one_le_Theta]
/-- The stage error `e = 16 (ε Θ (4G)² + d)` is nonnegative. -/
theorem error_nonneg : 0 ≤ D.error :=
    by unfold error; positivity [D.epsilon_pos, D.Theta_pos, D.d_nonneg]

/-- The scaled target satisfies `τ_tar = 1/(yσ) ≥ 1/σ`, since `y ≤ 1/2 ≤ 1`. -/
theorem target_from_sigma : 1/D.σ ≤ D.target := by
  have hy : 1 ≤ D.y⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ D.y_pos).mpr
    linarith only [D.y_small]
  exact div_le_div_of_nonneg_right hy D.sigma_pos.le

/-- The target time is at least one. -/
theorem target_one : 1 ≤ D.target := by
  have hs : 1 ≤ 1/D.σ := (le_div_iff₀ D.sigma_pos).mpr (by linarith only [D.sigma_small])
  exact hs.trans D.target_from_sigma

/-- The target time is positive. -/
theorem target_pos : 0 < D.target := lt_of_lt_of_le zero_lt_one D.target_one
/-- The stage horizon is at least one. -/
theorem horizon_one : 1 ≤ D.H := D.target_one.trans D.target_le_horizon
/-- The stage horizon is positive. -/
theorem horizon_pos : 0 < D.H := lt_of_lt_of_le zero_lt_one D.horizon_one
/-- The target time lies below `Θ`. -/
theorem target_le_Theta : D.target ≤ D.Θ := D.target_le_horizon.trans D.horizon_le_Theta

/-- `σ Θ ≥ 1`, from `1/σ ≤ τ_tar ≤ Θ`. -/
theorem one_le_sigma_mul_Theta : 1 ≤ D.σ*D.Θ := by
  have h := (div_le_iff₀ D.sigma_pos).mp (D.target_from_sigma.trans D.target_le_Theta)
  nlinarith only [h]

/-- `σ² τ_tar² ≥ 1`, from `σ τ_tar = x_tar ≥ 1`. -/
theorem target_scale : 1 ≤ D.σ^2*D.target^2 := by
  have h : 1 ≤ D.σ*D.target := by
    have hh := (div_le_iff₀ D.sigma_pos).mp D.target_from_sigma
    nlinarith only [hh]
  have hh := mul_le_mul h h (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ D.σ*D.target)
  nlinarith only [hh]

/-- Rescaled times in `[0, H]` correspond to physical times in the coefficient interval `S`. -/
theorem time_mem {τ : ℝ} (hτ : τ ∈ Icc 0 D.H) : D.time τ ∈ D.S :=
  D.time_maps ⟨hτ.1, hτ.2.trans D.horizon_le_Theta⟩

/-- The physical target time lies in `S`. -/
theorem target_time_mem : D.targetTime ∈ D.S :=
  D.time_mem ⟨D.target_pos.le, D.target_le_horizon⟩

/-- The guard forces `e ≤ 1/2`. -/
private theorem error_le_half : D.error ≤ 1/2 := by
  have hp := scaled_power_le D.one_le_Theta
    ((by norm_num : (1:ℝ) ≤ 600000000).trans neighborStabilityConstant_ge) D.error_nonneg
    (by decide : 0 ≤ 40)
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  norm_num only [pow_zero, mul_one] at hp
  nlinarith only [hp, hs]

/-- The stage error is at most one. -/
theorem error_le_one : D.error ≤ 1 := D.error_le_half.trans (by norm_num)

/-- `ε ≤ e`, because `Θ (4G)² ≥ 1`. -/
theorem epsilon_le_error : D.ε ≤ D.error := by
  have hg : 1 ≤ (4*D.G)^2 := by nlinarith only [D.G_lower, sq_nonneg (D.G-1)]
  have hc : 1 ≤ D.Θ*(4*D.G)^2 := by
    simpa only [one_mul] using mul_le_mul D.one_le_Theta hg
      (by norm_num : (0:ℝ) ≤ 1) D.Theta_pos.le
  have hh := mul_le_mul_of_nonneg_left hc D.epsilon_pos.le
  unfold error
  nlinarith only [hh, D.d_nonneg, D.epsilon_pos]

/-- The small parameter `ε` is at most one. -/
theorem epsilon_le_one : D.ε ≤ 1 := D.epsilon_le_error.trans D.error_le_one

/-- Ray smallness: `800 e Θ⁵ ≤ 1/2`. -/
theorem ray_error_small : 800*D.error*D.Θ^5 ≤ 1/2 := by
  have hp := scaled_power_le D.one_le_Theta
    ((by norm_num : (1:ℝ) ≤ 600000000).trans neighborStabilityConstant_ge) D.error_nonneg
    (by decide : 5 ≤ 40)
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  nlinarith only [hp, hs]

/-- Relative-state smallness: `K e Θ²⁹ ≤ 1/2`. -/
theorem relative_error_small : neighborStabilityConstant*D.error*D.Θ^29 ≤ 1/2 := by
  have hK := neighborStabilityConstant_pos.le
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ D.one_le_Theta (by decide : 29 ≤ 40))
    (mul_nonneg hK D.error_nonneg)
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  nlinarith only [hp, hs]

/-- Scalar-error smallness in the form required by the relative-state estimate:
`2 (10⁶/625739) · 4·10⁸ e Θ²⁹ ≤ 1`, that is `2 K e Θ²⁹ ≤ 1`. -/
theorem scalar_error_small :
    2 * (1000000 / 625739) * (400000000 * D.error * D.Θ ^ 29) ≤ 1 := by
  have hp := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ D.one_le_Theta (by decide : 29 ≤ 40))
    (mul_nonneg neighborStabilityConstant_pos.le D.error_nonneg)
  have hs := D.small
  change 1000000 * neighborStabilityConstant * D.error * D.Θ ^ 40 ≤ 1 at hs
  unfold neighborStabilityConstant at hp hs
  nlinarith only [hp, hs]

/-- Propagator smallness: `8·10⁶ e Θ²¹ ≤ 1`. -/
theorem propagator_small : 8000000*D.error*D.Θ^21 ≤ 1 := by
  have hp :=
      mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ D.one_le_Theta (by decide : 21 ≤ 40)) D.error_nonneg
  have hk : 0 ≤ neighborStabilityConstant-8 := by linarith only [neighborStabilityConstant_ge]
  have hmul := mul_nonneg hk (mul_nonneg D.error_nonneg (pow_nonneg D.Theta_pos.le 40))
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  nlinarith only [hp, hmul, hs]

/-- The coefficient bound of §4.3. At every label `ξ` and scaled time `τ ∈ [0, H]`, the matrix
of `M ξ` in the scaled frame (4.16) is within `3e` of the ideal velocity matrix entry by entry.
The ideal matrix has the entries `B_pq/a = 1`, `ε²h/a = 1` and `B_nq/a = β` of the three leading
terms of `J` in (4.19), and zeros elsewhere. -/
theorem action_error (ξ : α) {τ : ℝ} (hτ : τ ∈ Icc 0 D.H) :
    ∀ i j, |scaledAction (D.M ξ (D.time τ)) D.m D.v D.a D.ε (D.time τ) i j-
      idealVelocityEntry (D.σ^2) i j| ≤ 3*D.error := by
  have h := physical_matrix_errors D.a_lower D.epsilon_pos D.one_le_Theta D.G_lower D.d_nonneg
    D.error_le_one D.time_maps D.B_derivative D.old_ray_equation D.old_velocity_equation
    D.old_ray_nonzero D.old_velocity_nonzero D.old_tangent D.B_bound D.B_derivative_bound
    (D.E_bound ξ) (D.parent_decomposition ξ) D.initial_coupling D.initial_tilt D.initial_shear
  exact (h.2 τ ⟨hτ.1, hτ.2.trans D.horizon_le_Theta⟩).2.1

/-- The shear `h = c|m||v|` at the target time is at least `a / (2ε²)`, half of its activation
value `h∗ = a/ε²`. -/
theorem target_shear_lower : D.a/(2*D.ε^2) ≤ D.targetShear := by
  have hh := physical_motion_errors D.a_lower D.epsilon_pos D.one_le_Theta D.G_lower D.d_nonneg
    D.error_le_one D.time_maps D.B_derivative D.old_ray_equation D.old_velocity_equation
    D.old_ray_nonzero D.old_velocity_nonzero D.old_tangent D.B_bound D.B_derivative_bound
    (D.E_bound D.center) D.initial_coupling D.initial_tilt D.initial_shear
  have hb := (abs_le.mp (hh.2 D.target ⟨D.target_pos.le, D.target_le_Theta⟩).2.2.1).1
  have hratio : 1/2 ≤ D.ε^2*D.targetShear/D.a := by
    change -D.error ≤ D.ε^2*D.targetShear/D.a-1 at hb
    linarith only [hb, D.error_le_half]
  have hmul := (le_div_iff₀ D.a_pos).mp hratio
  apply (div_le_iff₀ (show 0 < 2*D.ε^2 by positivity [D.epsilon_pos])).mpr
  nlinarith only [hmul]

/-- The target shear is positive. -/
theorem target_shear_pos : 0 < D.targetShear :=
  lt_of_lt_of_le (by positivity [D.a_pos, D.epsilon_pos]) D.target_shear_lower

end Euler.PacketMovingFrame.PhysicalGeometryData
