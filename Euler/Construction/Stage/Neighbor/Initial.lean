/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Amplification.Activation.Scaled
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Initial error of neighbor data

The fixed-terminal history estimate of §3.2 controls the scaled initial velocity of a neighbor.
The loss `ε⁻¹` comes from the coordinate rescaling of §4.3 and does not depend on the frequency.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 4.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2, 2, 3.2 and 13.1.
-/

public section

noncomputable section


namespace Euler.PacketMovingFrame

open Set Euler.PacketNormalizedPrimary Euler.PacketRay InnerProductSpace ContinuousLinearMap

/-- The difference of two frame pairs is bounded by the differences of their vectors. -/
private theorem frame_pair_difference_le {p q x y : ℝ^3} {ε D : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hxy : ‖x - y‖ ≤ D) :
    |⟪p, x⟫_ℝ/ε-⟪p, y⟫_ℝ/ε|+|⟪q, x⟫_ℝ-⟪q, y⟫_ℝ| ≤ 2*D/ε := by
  have hp' : |⟪p, x-y⟫_ℝ| ≤ ‖x-y‖ := by
    simpa only [hp, one_mul] using abs_real_inner_le_norm p (x-y)
  have hq' : |⟪q, x-y⟫_ℝ| ≤ ‖x-y‖ := by
    simpa only [hq, one_mul] using abs_real_inner_le_norm q (x-y)
  have hU : |⟪p, x⟫_ℝ/ε-⟪p, y⟫_ℝ/ε| ≤ ‖x-y‖/ε := by
    rw [← sub_div, ← inner_sub_right, abs_div, abs_of_pos hε]
    exact div_le_div_of_nonneg_right hp' hε.le
  have hV : |⟪q, x⟫_ℝ-⟪q, y⟫_ℝ| ≤ ‖x-y‖/ε := by
    rw [← inner_sub_right]
    apply hq'.trans
    apply (le_div_iff₀ hε).mpr
    exact mul_le_of_le_one_right (norm_nonneg _) hε1
  have hD := div_le_div_of_nonneg_right hxy hε.le
  calc
    _ ≤ D/ε+D/ε := add_le_add (hU.trans hD) (hV.trans hD)
    _ = 2*D/ε := by ring

/-- The initial difference of the scaled velocities. -/
theorem scaledVelocity_initial_difference_le {m v x y : ℝ → ℝ^3}
    {t₀ a ε D : ℝ} (hm0 : m t₀ ≠ 0) (hv0 : v t₀ ≠ 0)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hxy : ‖x t₀ - y t₀‖ ≤ D) :
    |scaledVelocity m v x t₀ a ε 0 0-scaledVelocity m v y t₀ a ε 0 0|+
      |scaledVelocity m v x t₀ a ε 0 1-scaledVelocity m v y t₀ a ε 0 1| ≤ 2*D/ε := by
  simpa [scaledVelocity, movingVelocity, physicalTime, normalizedFrame, frame,
    velocityScale, Fin.ext_iff] using
      frame_pair_difference_le (unit_norm hm0) (unit_norm hv0) hε hε1 hxy

/-- The initial difference of the scaled rays. -/
private theorem scaledRay_initial_difference_le {m v x y : ℝ → ℝ^3} {s₀ t₀ a ε D : ℝ}
    (hs₀ : 0 < s₀) (hε : 0 < ε) (hε1 : ε ≤ 1) (hxy : ‖x t₀ - y t₀‖ ≤ D) :
    norm3 (scaledRay m v x s₀ t₀ a ε 0 0-scaledRay m v y s₀ t₀ a ε 0 0)
      (scaledRay m v x s₀ t₀ a ε 0 1-scaledRay m v y s₀ t₀ a ε 0 1)
      (scaledRay m v x s₀ t₀ a ε 0 2-scaledRay m v y s₀ t₀ a ε 0 2) ≤
        3*D/(s₀*ε) := by
  have hu (z : ℝ^3) : ‖unit z‖ ≤ 1 := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [unit]
    · exact (unit_norm hz).le
  have hsc {p : ℝ^3} {b : ℝ} (hp : ‖p‖ ≤ 1) (hb : 0 < b) :
      |⟪p, x t₀⟫_ℝ/b-⟪p, y t₀⟫_ℝ/b| ≤ D/b := by
    rw [← sub_div, ← inner_sub_right, abs_div, abs_of_pos hb]
    apply div_le_div_of_nonneg_right _ hb.le
    exact ((abs_real_inner_le_norm p _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)).trans hxy
  have hn : ‖frame (unit (m t₀)) (unit (v t₀)) 2‖ ≤ 1 := by
    rw [show frame (unit (m t₀)) (unit (v t₀)) 2 =
      Euler.PacketCrossProduct.cross (unit (m t₀)) (unit (v t₀)) from rfl]
    exact (Euler.PacketCrossProduct.cross_norm_le _ _).trans
      ((mul_le_mul (hu _) (hu _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hpn := hsc (hu (m t₀)) hs₀
  have hqn := hsc (hu (v t₀)) (mul_pos hs₀ hε)
  have hnn := hsc hn hs₀
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hxy
  have hden : D/s₀ ≤ D/(s₀*ε) := div_le_div_of_nonneg_left hD0 (mul_pos hs₀ hε)
    (mul_le_of_le_one_right hs₀.le hε1)
  have hall := add_le_add (add_le_add (hpn.trans hden) hqn) (hnn.trans hden)
  have hthree : D/(s₀*ε)+D/(s₀*ε)+D/(s₀*ε) = 3*D/(s₀*ε) := by ring
  rw [hthree] at hall
  simpa [norm3, scaledRay, movingRay, physicalTime, normalizedFrame, frame, rayScale,
    Fin.ext_iff] using hall

/-- A physical initial-ray error around the chosen normal becomes the
source's scaled ray error with the fixed factor `(s₀ ε)⁻¹`. -/
theorem scaledRay_initial_error {m v r : ℝ → ℝ^3} {s₀ t₀ a ε D : ℝ}
    (hs₀ : 0 < s₀) (hm0 : m t₀ ≠ 0) (hv0 : v t₀ ≠ 0) (hmv : ⟪m t₀, v t₀⟫_ℝ = 0)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hr : ‖r t₀ - s₀ • Euler.PacketCrossProduct.cross (unit (m t₀)) (unit (v t₀))‖ ≤ D) :
    norm3 (scaledRay m v r s₀ t₀ a ε 0 0) (scaledRay m v r s₀ t₀ a ε 0 1)
      (scaledRay m v r s₀ t₀ a ε 0 2-1) ≤ 3*D/(s₀*ε) := by
  let r₀ : ℝ → ℝ^3 := fun _ ↦ s₀ • Euler.PacketCrossProduct.cross (unit (m t₀)) (unit (v t₀))
  have hi : scaledRay m v r₀ s₀ t₀ a ε 0 = ![0, 0, 1] :=
    scaledRay_initial (ne_of_gt hs₀) hm0 hv0 hmv rfl
  have h := scaledRay_initial_difference_le (m := m) (v := v) (a := a) hs₀ hε hε1 (y := r₀) hr
  simpa [hi] using h


end Euler.PacketMovingFrame
