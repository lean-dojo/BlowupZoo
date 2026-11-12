/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Initial.Data.Fields
public import Euler.Analysis.Physical.L2Scaling

/-!
# Support of the physical initial increments

After the dilation by `ℓ`, the oscillatory increment is supported where the transverse support
lands, inside `|a| ≤ ℓ/2`, and the mean increment in `|a| ≤ 2` by (3.25) (§3.9).
`scale_support` carries a ball support through the dilation, and `high_scaled_support` and
`mean_scaled_support` carry the supports of the two increments through the graph restriction.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.9.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 12 and 13.2.
-/

public section

noncomputable section

namespace Euler.PhysicalL2Scaling

open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- A function vanishing outside the ball of radius `R` has topological support in the closed
ball. -/
private theorem support_in_ball_of_zero (f : ℝ^3 → V) (R : ℝ)
    (hz : ∀ x, R < ‖x‖ → f x = 0) : tsupport f ⊆ Metric.closedBall 0 R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (hz x (lt_of_not_ge h))

/-- Dilation by `ℓ` maps support in the ball of radius `R` to support in the ball of radius `ℓR`. -/
private theorem scale_support (ell : ℝ) (hell : 0 < ell) (f : ℝ^3 → V) (R : ℝ)
    (hs : tsupport f ⊆ Metric.closedBall 0 R) :
    tsupport (scale ell f) ⊆ Metric.closedBall 0 (ell*R) := by
  apply support_in_ball_of_zero
  intro x hx
  have hn : ell⁻¹ • x ∉ tsupport f := by
    intro hm
    have hb := hs hm
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hell)] at hb
    have h := mul_le_mul_of_nonneg_left hb hell.le
    rw [← mul_assoc, mul_inv_cancel₀ hell.ne', one_mul] at h
    linarith
  exact congrArg (ell • ·) (image_eq_zero_of_notMem_tsupport hn) |>.trans (smul_zero ell)

end Euler.PhysicalL2Scaling

namespace Euler.PacketInitial

open Set Euler.PacketProfileRecursion Euler.PacketCylinderField Euler.PhysicalL2Scaling

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {N : ℕ}
  {a : ℕ → Profile} {support : Set ℝ^3}

/-- The physical oscillatory increment is supported in the dilated transverse support. -/
theorem high_scaled_support
    (G : ∀ i, i ≤ N → ProfileRegularity P T hT support (a i))
    (t : Icc (0 : ℝ) T) (κ k : ℝ) (m : ℝ^3)
    (ell : ℝ) (hell : 0 < ell) (R : ℝ) (hs : support ⊆ Metric.closedBall 0 R) :
    tsupport (scale ell (fun x ↦ high N κ t a (t, (x, k*inner ℝ m x)))) ⊆
      Metric.closedBall 0 (ell*R) := by
  apply scale_support ell hell
  apply support_in_ball_of_zero
  intro x hx
  apply high_zero_outside G t κ t x _ (k*inner ℝ m x)
  intro hm
  have hb := hs hm
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  linarith

/-- The physical mean increment is supported in `|x| ≤ 2` when every `Bₚ(0)` is. -/
theorem mean_scaled_support (κ k : ℝ) (m : ℝ^3) (ell : ℝ) (hell : 0 < ell)
    (a : ℕ → Profile)
    (hs : ∀ i, i ≤ N → ∀ θ, tsupport (fun x ↦ (a i).mean (0, (x, θ))) ⊆
      {x : ℝ^3 | ‖ell • x‖ ≤ 2}) :
    tsupport (scale ell (fun x ↦ mean N κ 0 a (0, (x, k*inner ℝ m x)))) ⊆
      Metric.closedBall 0 2 := by
  apply support_in_ball_of_zero
  intro x hx
  have hz : mean N κ 0 a (0, (ell⁻¹ • x, k*inner ℝ m (ell⁻¹ • x))) = 0 := by
    apply mean_zero_outside 0 κ 0 a {y : ℝ^3 | ‖ell • y‖ ≤ 2}
    · intro i hi y hy θ
      exact image_eq_zero_of_notMem_tsupport
        (f := fun x : ℝ^3 ↦ (a i).mean (0, (x, θ))) (fun hm ↦ hy (hs i hi θ hm))
    · change ¬‖ell • (ell⁻¹ • x)‖ ≤ 2
      rw [smul_smul, mul_inv_cancel₀ hell.ne', one_smul]
      exact not_le.mpr hx
  change ell • mean N κ 0 a (0, (ell⁻¹ • x, k*inner ℝ m (ell⁻¹ • x))) = 0
  rw [hz, smul_zero]

end Euler.PacketInitial
