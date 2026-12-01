/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Amplification.Frame.Scaled.Velocity.Basic

/-!
# Scaled initial conditions at activation

At the activation time the ray is `r = s₀ p × q`, so in the scaled coordinates (4.16) it starts at
`(0,0,1)` (`scaledRay_initial`). The activation velocity of §4.2 has `p` component `γ ≤ 0` and
`q` component `1`. In scaled variables this is the initial slope `λ = −γ/ε ≥ 0` of the scalar
equation (4.21) (`activation_scaled_velocity`).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.
-/

public section

noncomputable section


namespace Euler.PacketMovingFrame

open Euler.PacketNormalizedPrimary Euler.PacketCrossProduct Euler.PacketRay InnerProductSpace

/-- The scaled ray starts at `(0,0,1)`. -/
theorem scaledRay_initial {m v r : ℝ → ℝ^3} {s₀ t₀ a ε : ℝ}
    (hs₀ : s₀ ≠ 0) (hm0 : m t₀ ≠ 0) (hv0 : v t₀ ≠ 0) (hmv : ⟪m t₀, v t₀⟫_ℝ = 0)
    (hr : r t₀ = s₀ • cross (unit (m t₀)) (unit (v t₀))) :
    scaledRay m v r s₀ t₀ a ε 0 = ![0, 0, 1] := by
  have horth := orthonormal_iff_ite.mp (frame_orthonormal (unit (m t₀)) (unit (v t₀))
    (unit_inner_self hm0) (unit_inner_self hv0) (unit_inner_zero hmv))
  have hc (i : Fin 3) : movingRay m v r t₀ i = s₀*(if i = 2 then 1 else 0) := by
    change ⟪frame (unit (m t₀)) (unit (v t₀)) i, r t₀⟫_ℝ = _
    rw [hr]
    change ⟪frame (unit (m t₀)) (unit (v t₀)) i,
      s₀ • frame (unit (m t₀)) (unit (v t₀)) 2⟫_ℝ = _
    rw [real_inner_smul_right, horth]
  funext i
  fin_cases i <;> norm_num [scaledRay, physicalTime, hc, rayScale, Fin.ext_iff, hs₀]

/-- The activation velocity with `p` component `γ ∈ [−C,0]` and `q` component `1` has scaled initial
state `U = −λ`, `V = 1`, with `λ = −γ/ε ∈ [0, C/ε]`. -/
theorem activation_scaled_velocity {m v w : ℝ → ℝ^3} {t₀ a ε C γ : ℝ}
    (hε : 0 < ε) (hγlo : -C ≤ γ) (hγhi : γ ≤ 0)
    (hp : ⟪unit (m t₀), w t₀⟫_ℝ = γ) (hq : ⟪unit (v t₀), w t₀⟫_ℝ = 1) :
    0 ≤ -γ/ε ∧ -γ/ε ≤ C/ε ∧
      scaledVelocity m v w t₀ a ε 0 0 = -(-γ/ε) ∧
      scaledVelocity m v w t₀ a ε 0 1 = 1 := by
  have hu : scaledVelocity m v w t₀ a ε 0 0 = γ/ε := by
    norm_num [scaledVelocity, movingVelocity, physicalTime, normalizedFrame, frame,
      velocityScale, Fin.ext_iff, hp]
  have hv : scaledVelocity m v w t₀ a ε 0 1 = 1 := by
    norm_num [scaledVelocity, movingVelocity, physicalTime, normalizedFrame, frame,
      velocityScale, Fin.ext_iff, hq]
  refine ⟨div_nonneg (neg_nonneg.mpr hγhi) hε.le,
    div_le_div_of_nonneg_right (by linarith only [hγlo]) hε.le, ?_, hv⟩
  rw [hu]
  ring

end Euler.PacketMovingFrame
