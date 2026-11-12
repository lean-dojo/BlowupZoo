/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Mul


public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PDE.Analysis.InnerProductSpace.Calculus.Norm

/-!
# Derivatives of the normalized ray and velocity

The rotating frame of §4.1 uses the normalized ray `p = m/|m|` and the normalized primary velocity
`q = v/|v|`. Their rates (4.2), `ṗ = -Bᵀp + B_pp p` and `q̇ = -Bq + 2B_pq p + B_qq q`, are derived
here from the physical equations `m_t = -Mᵀm` and (3.9) by differentiating the unit map. No
equation for the normalized frame is assumed.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2.1 and 3.1.
-/

public section

noncomputable section


namespace Euler.PacketNormalizedPrimary

open InnerProductSpace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit vector `‖x‖⁻¹ x`. -/
@[expose] def unit (x : E) : E := ‖x‖⁻¹ • x

/-- A nonzero vector has unit normalization of norm one. -/
theorem unit_norm {x : E} (hx : x ≠ 0) : ‖unit x‖ = 1 := by
  rw [unit, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀]
  exact norm_ne_zero_iff.mpr hx

/-- A normalized nonzero vector has inner product one with itself. -/
theorem unit_inner_self {x : E} (hx : x ≠ 0) : ⟪unit x, unit x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, unit_norm hx]
  norm_num

/-- Normalization preserves orthogonality. -/
theorem unit_inner_zero {x y : E} (hxy : ⟪x, y⟫_ℝ = 0) : ⟪unit x, unit y⟫_ℝ = 0 := by
  simp only [unit, real_inner_smul_left, real_inner_smul_right, hxy, mul_zero]

/-- Derivative of the unit map along a nonvanishing path, within a set. -/
private theorem unit_hasDerivWithinAt {f : ℝ → E} {f' : E} {t : ℝ} {S : Set ℝ}
    (hf : HasDerivWithinAt f f' S t) (hft : f t ≠ 0) :
    HasDerivWithinAt (fun s ↦ unit (f s))
      (‖f t‖⁻¹ • f' - (⟪f t, f'⟫_ℝ / ‖f t‖^3) • f t) S t := by
  have hn := norm_ne_zero_iff.mpr hft
  have h := ((PDE.Analysis.hasDerivWithinAt_norm_of_ne_zero hf hft).inv hn).smul hf
  have he : -(⟪f t, f'⟫_ℝ / ‖f t‖) / ‖f t‖^2 = -(⟪f t, f'⟫_ℝ / ‖f t‖^3) := by ring
  change HasDerivWithinAt (fun s ↦ unit (f s))
    (‖f t‖⁻¹ • f' + (-(⟪f t, f'⟫_ℝ / ‖f t‖) / ‖f t‖^2) • f t) S t at h
  rw [he] at h
  simpa only [neg_smul, sub_eq_add_neg, add_comm] using h

variable [CompleteSpace E]

/-- The ray rate `-Bᵀp + ⟪p,Bp⟫p` of (4.2). -/
@[expose] def rayRate (B : E →L[ℝ] E) (p : E) : E := -B.adjoint p + ⟪p, B p⟫_ℝ • p

/-- The velocity rate `-Bq + 2⟪p,Bq⟫p + ⟪q,Bq⟫q` of (4.2). -/
@[expose] def velocityRate (B : E →L[ℝ] E) (p q : E) : E :=
  -B q + (2*⟪p, B q⟫_ℝ) • p + ⟪q, B q⟫_ℝ • q

/-- The normalized ray moves with the ray rate, within a set. -/
theorem normalized_ray_hasDerivWithinAt (B : E →L[ℝ] E) {m : ℝ → E} {t : ℝ} {S : Set ℝ}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t) (hm0 : m t ≠ 0) :
    HasDerivWithinAt (fun s ↦ unit (m s)) (rayRate B (unit (m t))) S t := by
  have h := unit_hasDerivWithinAt hm hm0
  convert h using 1
  unfold rayRate unit
  rw [inner_neg_right, adjoint_inner_right, real_inner_comm (m t) (B (m t))]
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, smul_smul,
    div_eq_mul_inv, neg_mul, neg_smul, smul_neg]
  module

omit [CompleteSpace E] in
/-- The normalized tangent velocity moves with the velocity rate, within a set. -/
theorem normalized_velocity_hasDerivWithinAt (B : E →L[ℝ] E)
    {m v : ℝ → E} {t : ℝ} {S : Set ℝ}
    (hv : HasDerivWithinAt v (-B (v t) + (2 * ⟪m t, B (v t)⟫_ℝ / ‖m t‖ ^ 2) • m t) S t)
    (hv0 : v t ≠ 0) (hmv : ⟪m t, v t⟫_ℝ = 0) :
    HasDerivWithinAt (fun s ↦ unit (v s)) (velocityRate B (unit (m t)) (unit (v t))) S t := by
  have h := unit_hasDerivWithinAt hv hv0
  have hvm : ⟪v t, m t⟫_ℝ = 0 := (real_inner_comm _ _).trans hmv
  convert h using 1
  unfold velocityRate unit
  simp only [inner_add_right, inner_neg_right, real_inner_smul_right, hvm, mul_zero,
    add_zero, map_smul, real_inner_smul_left, smul_smul, smul_add, div_eq_mul_inv,
    neg_mul, neg_smul, smul_neg]
  module

end Euler.PacketNormalizedPrimary
