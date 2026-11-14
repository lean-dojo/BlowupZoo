/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul

public import Euler.Original.Amplification.Frame.RaySystem
public import Euler.Packets.Potential.Multiplier
public import Euler.Packets.Primary.Construction.NormalizedPrimary

/-!
# The moving orthonormal frame

The ray `m` and transverse velocity `v` of §4.1 of the Euler paper solve `ṁ = -Mᵀm` and (4.1). Their
normalizations `p = m/|m|`, `q = v/|v|` and `n = p × q` form an oriented orthonormal frame, and the
normalization equations (4.2) give its derivative. All nine entries of that derivative in the frame,
with signs, are the entries of the skew matrix `frameSkew` of (4.15). The cross-product identities
this computation needs come first.

## Main definitions

* `frame`: the frame `(p, q, p × q)`.
* `frameRate`: the derivative of the frame given by (4.2).
* `frameMatrix`: the matrix of an operator in the frame.
* `normalizedFrame`: the frame of the normalized ray and velocity.

## Main results

* `inner_cross_cross`: the Binet–Cauchy identity.
* `frame_orthonormal`: the frame of orthonormal `p`, `q` is orthonormal.
* `frameRate_skew`: the entries of the frame rate are those of `frameSkew`.
* `normalizedFrame_hasDerivWithinAt`: the normalized frame has derivative `frameRate`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2.1 and 3.1.
-/

public section

noncomputable section


namespace Euler.PacketMovingFrame

open Euler.PacketCrossProduct Euler.PacketNormalizedPrimary
  InnerProductSpace ContinuousLinearMap Matrix WithLp

/-- Product rule for the cross product within a set. -/
private theorem cross_hasDerivWithinAt {p q : ℝ → ℝ^3} {p' q' : ℝ^3} {t : ℝ} {S : Set ℝ}
    (hp : HasDerivWithinAt p p' S t) (hq : HasDerivWithinAt q q' S t) :
    HasDerivWithinAt (fun s ↦ cross (p s) (q s)) (cross p' (q t) + cross (p t) q') S t := by
  have h := (crossOperator.hasFDerivAt.comp_hasDerivWithinAt t hp).clm_apply hq
  simpa only [Function.comp_def, crossOperator_apply, crossLeft_apply] using h

/-- `p × q` is orthogonal to `p`. -/
theorem inner_cross_first (p q : ℝ^3) : ⟪p, cross p q⟫_ℝ = 0 := by
  rw [← dot_eq_inner]
  exact dot_self_cross (ofLp p) (ofLp q)

/-- `p × q` is orthogonal to `q`. -/
theorem inner_cross_second (p q : ℝ^3) : ⟪q, cross p q⟫_ℝ = 0 := by
  rw [← dot_eq_inner]
  exact dot_cross_self (ofLp p) (ofLp q)

/-- The Binet–Cauchy identity `⟨p × q, r × s⟩ = ⟨p,r⟩⟨q,s⟩ - ⟨p,s⟩⟨q,r⟩`. -/
private theorem inner_cross_cross (p q r s : ℝ^3) :
    ⟪cross p q, cross r s⟫_ℝ = ⟪p, r⟫_ℝ*⟪q, s⟫_ℝ - ⟪p, s⟫_ℝ*⟪q, r⟫_ℝ := by
  simp only [← dot_eq_inner, cross]
  exact cross_dot_cross (ofLp p) (ofLp q) (ofLp r) (ofLp s)

/-- Exchanging the first two slots of the triple product changes its sign. -/
private theorem inner_cross_exchange_first (p q r : ℝ^3) :
    ⟪p, cross q r⟫_ℝ = -⟪q, cross p r⟫_ℝ := by
  simp only [← dot_eq_inner, cross]
  rw [triple_product_permutation, ← cross_anticomm (ofLp p) (ofLp r), dotProduct_neg]

/-- Exchanging the outer slots of the triple product changes its sign. -/
private theorem inner_cross_exchange_last (p q r : ℝ^3) :
    ⟪p, cross q r⟫_ℝ = -⟪r, cross q p⟫_ℝ := by
  simp only [← dot_eq_inner, cross]
  rw [triple_product_permutation, triple_product_permutation (ofLp q) (ofLp r) (ofLp p),
    ← cross_anticomm (ofLp q) (ofLp p), dotProduct_neg]

/-- The frame `(p, q, p × q)`. -/
@[expose] def frame (p q : ℝ^3) : Fin 3 → ℝ^3 := ![p, q, cross p q]

/-- The derivative of the frame given by the normalization equations (4.2)
for the gradient `B`. -/
@[expose] def frameRate (B : ℝ^3 →L[ℝ] ℝ^3) (p q : ℝ^3) : Fin 3 → ℝ^3 :=
  ![rayRate B p, velocityRate B p q,
    cross (rayRate B p) q + cross p (velocityRate B p q)]

/-- The matrix of `B` in the frame, `B_ij = ⟨f_i, B f_j⟩`. -/
@[expose] def frameMatrix (B : ℝ^3 →L[ℝ] ℝ^3) (p q : ℝ^3) (i j : Fin 3) : ℝ :=
  ⟪frame p q i, B (frame p q j)⟫_ℝ

/-- For orthonormal `p`, `q` the frame `(p, q, p × q)` is orthonormal. -/
theorem frame_orthonormal (p q : ℝ^3)
    (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hpq : ⟪p, q⟫_ℝ = 0) :
    Orthonormal ℝ (frame p q) := by
  have hqp : ⟪q, p⟫_ℝ = 0 := (real_inner_comm _ _).trans hpq
  have hnp : ⟪cross p q, p⟫_ℝ = 0 := (real_inner_comm _ _).trans (inner_cross_first p q)
  have hnq : ⟪cross p q, q⟫_ℝ = 0 := (real_inner_comm _ _).trans (inner_cross_second p q)
  have hnn : ⟪cross p q, cross p q⟫_ℝ = 1 := by
    rw [inner_cross_cross, hp, hq, hpq, hqp]
    norm_num
  apply orthonormal_iff_ite.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp [frame]
  · exact hp
  · exact hpq
  · exact inner_cross_first p q
  · exact hqp
  · exact hq
  · exact inner_cross_second p q
  · exact hnp
  · exact hnq
  · exact hnn

/-- The frame as an orthonormal basis of `ℝ³`. -/
def frameBasis (p q : ℝ^3)
    (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hpq : ⟪p, q⟫_ℝ = 0) :
    OrthonormalBasis (Fin 3) ℝ ℝ^3 :=
  OrthonormalBasis.mk (frame_orthonormal p q hp hq hpq)
    ((frame_orthonormal p q hp hq hpq).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge

/-- The orthonormal basis evaluates to the frame vectors. -/
theorem frameBasis_apply (p q : ℝ^3)
    (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hpq : ⟪p, q⟫_ℝ = 0) (i : Fin 3) :
    frameBasis p q hp hq hpq i = frame p q i := by
  simp only [frameBasis, OrthonormalBasis.coe_mk]

/-- All nine entries of the frame rate, including their signs, are those
of the skew matrix `frameSkew`. -/
theorem frameRate_skew (B : ℝ^3 →L[ℝ] ℝ^3) (p q : ℝ^3)
    (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hpq : ⟪p, q⟫_ℝ = 0) :
    ∀ i j, ⟪frame p q i, frameRate B p q j⟫_ℝ =
      Euler.PacketRay.frameSkew (frameMatrix B p q) i j := by
  let n := cross p q
  have hqp : ⟪q, p⟫_ℝ = 0 := (real_inner_comm _ _).trans hpq
  have hpn : ⟪p, n⟫_ℝ = 0 := inner_cross_first p q
  have hqn : ⟪q, n⟫_ℝ = 0 := inner_cross_second p q
  have hnp : ⟪n, p⟫_ℝ = 0 := (real_inner_comm _ _).trans hpn
  have hnq : ⟪n, q⟫_ℝ = 0 := (real_inner_comm _ _).trans hqn
  have hpp : ⟪p, rayRate B p⟫_ℝ = 0 := by
    simp only [rayRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      adjoint_inner_right, hp, mul_one]
    rw [real_inner_comm p (B p)]
    ring
  have hqp' : ⟪q, rayRate B p⟫_ℝ = -⟪p, B q⟫_ℝ := by
    simp only [rayRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      adjoint_inner_right, hqp, mul_zero, add_zero]
    rw [real_inner_comm p (B q)]
  have hnp' : ⟪n, rayRate B p⟫_ℝ = -⟪p, B n⟫_ℝ := by
    simp only [rayRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      adjoint_inner_right, hnp, mul_zero, add_zero]
    rw [real_inner_comm p (B n)]
  have hpq' : ⟪p, velocityRate B p q⟫_ℝ = ⟪p, B q⟫_ℝ := by
    simp only [velocityRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      hp, hpq, mul_one, mul_zero, add_zero]
    ring
  have hqq : ⟪q, velocityRate B p q⟫_ℝ = 0 := by
    simp only [velocityRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      hq, hqp, mul_one, mul_zero, add_zero]
    ring
  have hnq' : ⟪n, velocityRate B p q⟫_ℝ = -⟪n, B q⟫_ℝ := by
    simp only [velocityRate, inner_add_right, inner_neg_right, real_inner_smul_right,
      hnp, hnq, mul_zero, add_zero]
  have hpn' : ⟪p, cross (rayRate B p) q + cross p (velocityRate B p q)⟫_ℝ = ⟪p, B n⟫_ℝ := by
    rw [inner_add_right, inner_cross_first, add_zero, inner_cross_exchange_first]
    rw [real_inner_comm n (rayRate B p), hnp', neg_neg]
  have hqn' : ⟪q, cross (rayRate B p) q + cross p (velocityRate B p q)⟫_ℝ = ⟪n, B q⟫_ℝ := by
    rw [inner_add_right, inner_cross_second, zero_add, inner_cross_exchange_last]
    rw [real_inner_comm n (velocityRate B p q), hnq', neg_neg]
  have hnn : ⟪n, cross (rayRate B p) q + cross p (velocityRate B p q)⟫_ℝ = 0 := by
    change ⟪cross p q, cross (rayRate B p) q + cross p (velocityRate B p q)⟫_ℝ = _
    rw [inner_add_right, inner_cross_cross, inner_cross_cross, hpp, hqq, hpq, hqp]
    ring
  intro i j
  fin_cases i <;> fin_cases j <;>
    dsimp [frame, frameRate, frameMatrix, Euler.PacketRay.frameSkew]
  · exact hpp
  · exact hpq'
  · exact hpn'
  · exact hqp'
  · exact hqq
  · exact hqn'
  · exact hnp'
  · exact hnq'
  · exact hnn

/-- The frame built from the normalized ray and velocity at time `t`. -/
@[expose]
def normalizedFrame (m v : ℝ → ℝ^3) (t : ℝ) : Fin 3 → ℝ^3 := frame (unit (m t)) (unit (v t))

/-- The normalized frame has derivative `frameRate` within a set. -/
theorem normalizedFrame_hasDerivWithinAt (B : ℝ^3 →L[ℝ] ℝ^3)
    {m v : ℝ → ℝ^3} {t : ℝ} {S : Set ℝ}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t)
    (hv : HasDerivWithinAt v (-B (v t) + (2 * ⟪m t, B (v t)⟫_ℝ / ‖m t‖ ^ 2) • m t) S t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t, v t⟫_ℝ = 0) (i : Fin 3) :
    HasDerivWithinAt (fun s ↦ normalizedFrame m v s i)
      (frameRate B (unit (m t)) (unit (v t)) i) S t := by
  have hp := normalized_ray_hasDerivWithinAt B hm hm0
  have hq := normalized_velocity_hasDerivWithinAt B hv hv0 hmv
  fin_cases i
  · exact hp
  · exact hq
  · exact cross_hasDerivWithinAt hp hq

end Euler.PacketMovingFrame
