/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Tactic.Positivity.Finset

/-!
# The cross product on `ℝ^3`

Mathlib's `crossProduct` acts on `Fin 3 → ℝ`. Transported to the Euclidean space `ℝ^3`, it
becomes the bounded operator `crossLeft a` of norm at most `‖a‖`. The identity
`m × (m × a) = ⟨m, a⟩ m - ‖m‖² a` inverts the cross product on the plane orthogonal to `m`, which
gives the multiplier used by the angular primitive of the pressure potential.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCrossProduct

open InnerProductSpace Matrix WithLp

/-- The cross product on `ℝ^3`, through the coordinates `WithLp.ofLp`. -/
@[expose] def cross (a b : ℝ^3) : ℝ^3 := toLp 2 (crossProduct (ofLp a) (ofLp b))

/-- `‖a × b‖ ≤ ‖a‖ ‖b‖`. -/
theorem cross_norm_le (a b : ℝ^3) : ‖cross a b‖ ≤ ‖a‖*‖b‖ := by
  rw [cross, InnerProductGeometry.norm_ofLp_crossProduct]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Real.sin_le_one _)

/-- The cross product with `a` as a linear map. -/
@[expose] def crossLinear (a : ℝ^3) : ℝ^3 →ₗ[ℝ] ℝ^3 where
  toFun := cross a
  map_add' b c := by simp [cross, map_add]
  map_smul' c b := by simp [cross, map_smul]

/-- The cross product with `a` as a bounded operator. -/
@[expose] def crossLeft (a : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  (crossLinear a).mkContinuous ‖a‖ (cross_norm_le a)

/-- Evaluation of `crossLeft`. -/
theorem crossLeft_apply (a b : ℝ^3) : crossLeft a b=cross a b := by rfl

/-- The operator `crossLeft a` has norm at most `‖a‖`. -/
theorem crossLeft_norm_le (a : ℝ^3) : ‖crossLeft a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (cross_norm_le a)

/-- The coordinate dot product is the inner product. -/
theorem dot_eq_inner (a b : ℝ^3) : ofLp a ⬝ᵥ ofLp b=⟪a, b⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact dotProduct_comm _ _

/-- `m × (m × a) = ⟨m, a⟩ m - ‖m‖² a`. -/
theorem cross_cross (m a : ℝ^3) :
    cross m (cross m a)=⟪m, a⟫_ℝ • m-‖m‖^2 • a := by
  simp only [cross, ofLp_toLp, cross_cross_eq_smul_sub_smul', toLp_sub, toLp_smul,
    toLp_ofLp, dot_eq_inner, real_inner_self_eq_norm_sq]

/-- On vectors orthogonal to `m ≠ 0`, `a ↦ -‖m‖⁻² (m × a)` is a right inverse of the cross product
with `m`. -/
private theorem cross_negative_normalized (m a : ℝ^3) (hm : m ≠ 0)
    (ha : ⟪m, a⟫_ℝ = 0) : cross m (-((‖m‖^2)⁻¹) • cross m a)=a := by
  change crossLeft m (-((‖m‖^2)⁻¹) • cross m a)=a
  rw [map_smul, crossLeft_apply, cross_cross, ha, zero_smul, zero_sub, smul_neg,
    smul_smul]
  have hnorm : ‖m‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  simp only [neg_mul, inv_mul_cancel₀ hnorm, neg_smul, one_smul, neg_neg]

/-- The multiplier `-‖m‖⁻² (m × ·)` used inside the angular primitive of the pressure potential. -/
@[expose] def potentialMultiplier (m : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  (-((‖m‖^2)⁻¹)) • crossLeft m

/-- The potential multiplier inverts the cross product with `m` on the plane orthogonal to `m`. -/
theorem cross_potentialMultiplier (m a : ℝ^3) (hm : m ≠ 0)
    (ha : ⟪m, a⟫_ℝ = 0) : cross m (potentialMultiplier m a)=a :=
  cross_negative_normalized m a hm ha

end Euler.PacketCrossProduct
