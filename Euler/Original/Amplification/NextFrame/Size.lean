/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Amplification.Frame.Scaled.Velocity.Basic
import CAS.ExactTactic

/-!
# Physical size and next-frame coupling in scaled coordinates

In the scaled coordinates (4.16) the physical sizes of the ray and the velocity are explicit:
`|m|² = s₀²(P²+ε²Q²+N²)` (`scaledRay_norm_sq`) and `|v|² = ε²U²+V²+ε²W²`
(`scaledVelocity_norm_sq`). `physical_primary_size` combines them into a closed formula for
`|m||v|`, the size `A_tar` of Claim 3 of Proposition 4.1. `normalizedCoupling` and
`normalizedTilt` are the next-frame quantities `a₂ = p₂·Mq₂` and `β₂ = (n₂·Mq₂)/a₂` of Claim 2,
written through `m` and `v` by `normalizedCoupling_eq` and `normalizedTilt_eq`. SymLean's `cas`
clears the denominators in the norm ratio.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.3 and Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section


namespace Euler.PacketMovingFrame

open Euler.PacketNormalizedPrimary Euler.PacketRay Euler.PacketCrossProduct InnerProductSpace
  ContinuousLinearMap

/-- The factor `1+ε²(r²+w₃²)` with `|v|² = V²·velocityDenominator ε (U/V) (W/V)`. -/
@[expose] def velocityDenominator (ε r w₃ : ℝ) : ℝ := 1+ε^2*(r^2+w₃^2)

/-- `velocityDenominator` is positive. -/
theorem velocityDenominator_pos (ε r w₃ : ℝ) : 0 < velocityDenominator ε r w₃ := by cas

/-- The next-frame coupling `a₂ = p₂·M q₂` with `p₂ = r/|r|`, `q₂ = w/|w|`. -/
@[expose] def normalizedCoupling (M : ℝ^3 →L[ℝ] ℝ^3) (r w : ℝ^3) : ℝ :=
  ⟪unit r, M (unit w)⟫_ℝ

/-- The next-frame tilt `β₂ = (n₂·M q₂)/a₂` with `n₂ = p₂ × q₂`. -/
@[expose] def normalizedTilt (M : ℝ^3 →L[ℝ] ℝ^3) (r w : ℝ^3) : ℝ :=
  ⟪cross (unit r) (unit w), M (unit w)⟫_ℝ/normalizedCoupling M r w

/-- `a₂ = ⟪r, M w⟫/(|r|·|w|)`. -/
theorem normalizedCoupling_eq (M : ℝ^3 →L[ℝ] ℝ^3) (r w : ℝ^3) :
    normalizedCoupling M r w = ⟪r, M w⟫_ℝ/(‖r‖*‖w‖) := by
  simp only [normalizedCoupling, unit, map_smul, real_inner_smul_left,
    real_inner_smul_right, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The cross product is bilinear: `(a r) × (b w) = (ab)(r × w)`. -/
private theorem cross_smul_smul (a b : ℝ) (r w : ℝ^3) :
    cross (a • r) (b • w) = (a*b) • cross r w := by
  change crossOperator (a • r) (b • w) = (a*b) • crossOperator r w
  simp only [map_smul, smul_apply, smul_smul]
  rw [mul_comm b a]

/-- For nonzero `r`, `w` and nonzero flux, `β₂ = ⟪r × w, M w⟫/(|w|·⟪r, M w⟫)`. -/
theorem normalizedTilt_eq (M : ℝ^3 →L[ℝ] ℝ^3) (r w : ℝ^3)
    (hflux : ⟪r, M w⟫_ℝ ≠ 0) :
    normalizedTilt M r w = ⟪cross r w, M w⟫_ℝ/(‖w‖*⟪r, M w⟫_ℝ) := by
  have hw : w ≠ 0 := by aesop
  have hr : r ≠ 0 := by aesop
  rw [normalizedTilt, normalizedCoupling_eq]
  simp only [unit, cross_smul_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
  have hrn := norm_ne_zero_iff.mpr hr
  have hwn := norm_ne_zero_iff.mpr hw
  field_simp

/-- `|r|² = s₀²·(P²+ε²Q²+N²)` in the scaled ray components. -/
theorem scaledRay_norm_sq (m v r : ℝ → ℝ^3) {s₀ t₀ a ε τ : ℝ}
    (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0) :
    ‖r (physicalTime t₀ a ε τ)‖^2 = s₀^2*
      rayDenominator ε (scaledRay m v r s₀ t₀ a ε τ 0)
        (scaledRay m v r s₀ t₀ a ε τ 1) (scaledRay m v r s₀ t₀ a ε τ 2) := by
  rw [← movingDenominator_eq m v r _ hm hv hmv]
  exact movingDenominator_scaling m v r hs₀ hε

/-- `|r| = |s₀|·√(P²+ε²Q²+N²)`. -/
theorem scaledRay_norm (m v r : ℝ → ℝ^3) {s₀ t₀ a ε τ : ℝ}
    (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0) :
    ‖r (physicalTime t₀ a ε τ)‖ = |s₀| *
      Real.sqrt (rayDenominator ε (scaledRay m v r s₀ t₀ a ε τ 0)
        (scaledRay m v r s₀ t₀ a ε τ 1) (scaledRay m v r s₀ t₀ a ε τ 2)) := by
  calc
    _ = Real.sqrt (‖r (physicalTime t₀ a ε τ)‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [scaledRay_norm_sq m v r hs₀ hε hm hv hmv,
      Real.sqrt_mul (sq_nonneg s₀), Real.sqrt_sq_eq_abs]

/-- `|w|² = ε²U²+V²+ε²W²` in the scaled velocity components. -/
private theorem scaledVelocity_norm_sq (m v w : ℝ → ℝ^3) {t₀ a ε τ : ℝ}
    (hε : ε ≠ 0) (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0) :
    ‖w (physicalTime t₀ a ε τ)‖^2 = ε^2*(scaledVelocity m v w t₀ a ε τ 0)^2+
      (scaledVelocity m v w t₀ a ε τ 1)^2+ε^2*(scaledVelocity m v w t₀ a ε τ 2)^2 := by
  have h := frame_norm_sq (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ)))
    (w (physicalTime t₀ a ε τ)) (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv)
  change (∑ j : Fin 3, (movingVelocity m v w (physicalTime t₀ a ε τ) j)^2) = _ at h
  simp_rw [← scaledVelocity_restore m v w hε] at h
  norm_num [Fin.sum_univ_three, velocityScale, Fin.ext_iff] at h
  nlinarith only [h]

/-- For `V ≠ 0`, `|w|² = V²·(1+ε²((U/V)²+(W/V)²))`. -/
private theorem scaledVelocity_norm_ratio_sq (m v w : ℝ → ℝ^3) {t₀ a ε τ : ℝ}
    (hε : ε ≠ 0) (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : scaledVelocity m v w t₀ a ε τ 1 ≠ 0) :
    ‖w (physicalTime t₀ a ε τ)‖^2 = (scaledVelocity m v w t₀ a ε τ 1)^2*
      velocityDenominator ε (scaledVelocity m v w t₀ a ε τ 0/scaledVelocity m v w t₀ a ε τ 1)
        (scaledVelocity m v w t₀ a ε τ 2/scaledVelocity m v w t₀ a ε τ 1) := by
  rw [scaledVelocity_norm_sq m v w hε hm hv hmv]
  cas [velocityDenominator]

/-- For `V ≠ 0`, `|w| = |V|·√(1+ε²((U/V)²+(W/V)²))`. -/
theorem scaledVelocity_norm_ratio (m v w : ℝ → ℝ^3) {t₀ a ε τ : ℝ}
    (hε : ε ≠ 0) (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : scaledVelocity m v w t₀ a ε τ 1 ≠ 0) :
    ‖w (physicalTime t₀ a ε τ)‖ = |scaledVelocity m v w t₀ a ε τ 1| *
      Real.sqrt (velocityDenominator ε
        (scaledVelocity m v w t₀ a ε τ 0/scaledVelocity m v w t₀ a ε τ 1)
        (scaledVelocity m v w t₀ a ε τ 2/scaledVelocity m v w t₀ a ε τ 1)) := by
  calc
    _ = Real.sqrt (‖w (physicalTime t₀ a ε τ)‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [scaledVelocity_norm_ratio_sq m v w hε hm hv hmv hV,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The physical size `|m||v|` in scaled coordinates:
`s₀·√(P²+ε²Q²+N²)·V·√(1+ε²((U/V)²+(W/V)²))` for `V > 0`. -/
theorem physical_primary_size (m v r w : ℝ → ℝ^3) {s₀ t₀ a ε τ : ℝ}
    (hs₀ : 0 < s₀) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : 0 < scaledVelocity m v w t₀ a ε τ 1) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    ‖r (physicalTime t₀ a ε τ)‖*‖w (physicalTime t₀ a ε τ)‖ =
      s₀*Real.sqrt (rayDenominator ε (R 0) (R 1) (R 2))*V 1*
        Real.sqrt (velocityDenominator ε (V 0/V 1) (V 2/V 1)) := by
  rw [scaledRay_norm m v r (ne_of_gt hs₀) hε hm hv hmv,
    scaledVelocity_norm_ratio m v w hε hm hv hmv (ne_of_gt hV), abs_of_pos hs₀, abs_of_pos hV]
  dsimp
  ring

end Euler.PacketMovingFrame
