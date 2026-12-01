/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Amplification.Frame.Moving.Velocity

/-!
# Cross products in an oriented orthonormal frame

Given orthonormal `p, q`, the triple `p, q, p × q` is a positively oriented orthonormal basis of
`ℝ^3`. Coordinates in this frame turn the cross product on `ℝ^3` into Mathlib's
`crossProduct` on `Fin 3 → ℝ`, and the triple product `⟨x × y, z⟩` into the coordinate
determinant formula.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 and 3.2.
-/

public section

noncomputable section

namespace Euler.PacketMovingFrame

open Euler.PacketCrossProduct InnerProductSpace ContinuousLinearMap WithLp

/-- The coordinates of `x` in the frame `p, q, p × q`. -/
@[expose] def frameCoordinates (p q x : ℝ^3) (i : Fin 3) : ℝ := ⟪frame p q i, x⟫_ℝ

/-- The vector with coordinates `X` in the frame `p, q, p × q`. -/
def frameVector (p q : ℝ^3) (X : Fin 3 → ℝ) : ℝ^3 :=
  X 0 • p+X 1 • q+X 2 • cross p q

/-- Reconstruction of a vector from its frame coordinates. -/
private theorem frameVector_coordinates (p q x : ℝ^3)
    (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hpq : ⟪p, q⟫_ℝ = 0) :
    frameVector p q (frameCoordinates p q x) = x := by
  have h := (frameBasis p q hp hq hpq).sum_repr' x
  simp only [frameBasis_apply, Fin.sum_univ_three] at h
  dsimp [frame] at h
  exact h

/-- The cross product is additive in its first argument. -/
private theorem cross_add_left (x y z : ℝ^3) : cross (x+y) z = cross x z+cross y z := by
  change crossOperator (x+y) z = crossOperator x z+crossOperator y z
  simp only [map_add, add_apply]

/-- The cross product is additive in its second argument. -/
private theorem cross_add_right (x y z : ℝ^3) : cross x (y+z) = cross x y+cross x z := by
  exact (crossOperator x).map_add y z

/-- The cross product is homogeneous in its first argument. -/
private theorem cross_smul_left (a : ℝ) (x y : ℝ^3) : cross (a • x) y = a • cross x y := by
  change crossOperator (a • x) y = a • crossOperator x y
  simp only [map_smul, smul_apply]

/-- The cross product is homogeneous in its second argument. -/
private theorem cross_smul_right (a : ℝ) (x y : ℝ^3) : cross x (a • y) = a • cross x y := by
  exact (crossOperator x).map_smul a y

/-- `x × x = 0`. -/
private theorem cross_same (x : ℝ^3) : cross x x = 0 := by
  simp only [cross, _root_.cross_self, toLp_zero]

/-- The cross product is antisymmetric. -/
private theorem cross_swap (x y : ℝ^3) : cross y x = -cross x y := by
  simp only [cross, ← _root_.cross_anticomm (ofLp x) (ofLp y), toLp_neg]

/-- In an oriented orthonormal frame the cross product is the coordinate cross product. -/
private theorem cross_frameVector (p q : ℝ^3) (X Y : Fin 3 → ℝ)
    (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hpq : ⟪p, q⟫_ℝ = 0) :
    cross (frameVector p q X) (frameVector p q Y) = frameVector p q (_root_.crossProduct X Y) := by
  have hp2 : ‖p‖^2 = 1 := by simpa only [real_inner_self_eq_norm_sq] using hp
  have hq2 : ‖q‖^2 = 1 := by simpa only [real_inner_self_eq_norm_sq] using hq
  have hqp : ⟪q, p⟫_ℝ = 0 := (real_inner_comm _ _).trans hpq
  have hpn : cross p (cross p q) = -q := by
    rw [Euler.PacketCrossProduct.cross_cross, hpq, hp2, zero_smul, one_smul, zero_sub]
  have hqn : cross q (cross p q) = p := by
    rw [cross_swap q p]
    change (crossOperator q) (-(cross q p)) = p
    rw [map_neg]
    change -(cross q (cross q p)) = p
    rw [Euler.PacketCrossProduct.cross_cross, hqp, hq2, zero_smul, one_smul, zero_sub, neg_neg]
  have hnp : cross (cross p q) p = q := by rw [cross_swap p (cross p q), hpn, neg_neg]
  have hnq : cross (cross p q) q = -p := by rw [cross_swap q (cross p q), hqn]
  simp [frameVector, _root_.cross_apply, cross_add_left, cross_add_right, cross_smul_left,
    cross_smul_right, cross_same, hpn, hqn, hnp, hnq, cross_swap p q]
  module

/-- Inner product of a frame vector with `z` in frame coordinates. -/
private theorem frameVector_inner (p q z : ℝ^3) (X : Fin 3 → ℝ) :
    ⟪frameVector p q X, z⟫_ℝ =
      X 0*frameCoordinates p q z 0+X 1*frameCoordinates p q z 1+X 2*frameCoordinates p q z 2 := by
  dsimp [frameVector, frameCoordinates, frame]
  simp only [inner_add_left, real_inner_smul_left]

/-- The triple product `⟨x × y, z⟩` in the coordinates of the oriented frame `p, q, p × q`. -/
theorem cross_inner_coordinates (p q x y z : ℝ^3)
    (hp : ⟪p, p⟫_ℝ = 1) (hq : ⟪q, q⟫_ℝ = 1) (hpq : ⟪p, q⟫_ℝ = 0) :
    ⟪cross x y, z⟫_ℝ =
      (_root_.crossProduct (frameCoordinates p q x) (frameCoordinates p q y)) 0*
          frameCoordinates p q z 0+
        (_root_.crossProduct (frameCoordinates p q x) (frameCoordinates p q y)) 1*
          frameCoordinates p q z 1+
        (_root_.crossProduct (frameCoordinates p q x) (frameCoordinates p q y)) 2*
          frameCoordinates p q z 2 := by
  calc
    _ = ⟪cross (frameVector p q (frameCoordinates p q x))
        (frameVector p q (frameCoordinates p q y)), z⟫_ℝ := by
      rw [frameVector_coordinates p q x hp hq hpq, frameVector_coordinates p q y hp hq hpq]
    _ = _ := by rw [cross_frameVector p q _ _ hp hq hpq, frameVector_inner]

end Euler.PacketMovingFrame
