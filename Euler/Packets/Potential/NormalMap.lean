/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Potential.Multiplier
public import Euler.Transverse.Frame.Gram.Inverse

/-!
# The potential multiplier from the normal functional

The vector-potential multiplier `-(m ×)/‖m‖²` can be read off the normal
functional `N v = ⟨m, v⟩/‖m‖²` by a fixed linear map of norm at most one:
take the Riesz vector of `N` and cross with it. Bounds on the normal
functional therefore pass to the multiplier with no further inverse or
derivative estimate.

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

open Euler.TransverseGramInverse InnerProductSpace

/-- The Riesz vector `N* 1` of a linear functional `N`, as a bounded linear
map. -/
@[expose] def normalVector : (ℝ^3 →L[ℝ] ℝ) →L[ℝ] ℝ^3 :=
  (ContinuousLinearMap.apply ℝ ℝ^3 (1 : ℝ)).comp (realAdjoint (U := ℝ^3) (E := ℝ))

/-- The normal vector of `N` is `N* 1`. -/
@[simp] theorem normalVector_apply (N : ℝ^3 →L[ℝ] ℝ) : normalVector N = N.adjoint 1 := by rfl

/-- The map `N ↦ -(N* 1) ×`, which turns the normal functional into the
vector-potential multiplier. -/
@[expose] def normalPotentialMap : (ℝ^3 →L[ℝ] ℝ) →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3) :=
  -(crossOperator.comp normalVector)

/-- The normal potential map sends `N` to `-crossLeft (N* 1)`. -/
@[simp] theorem normalPotentialMap_apply (N : ℝ^3 →L[ℝ] ℝ) :
    normalPotentialMap N = -crossLeft (N.adjoint 1) := by rfl

/-- The normal potential map has norm at most one. -/
theorem normalPotentialMap_norm : ‖normalPotentialMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro N
  simp only [normalPotentialMap_apply, norm_neg, one_mul]
  apply (crossLeft_norm_le (N.adjoint 1)).trans
  simpa only [norm_one, mul_one, LinearIsometryEquiv.norm_map] using N.adjoint.le_opNorm 1

/-- For the normal functional `N v = ⟨m, v⟩/‖m‖²`, the Riesz vector is
`m/‖m‖²`. -/
theorem normalVector_eq (m : ℝ^3) (N : ℝ^3 →L[ℝ] ℝ)
    (hN : ∀ v, N v = ⟪m, v⟫_ℝ / (‖m‖ ^ 2)) : N.adjoint 1 = ((‖m‖^2)⁻¹) • m := by
  apply ext_inner_right ℝ
  intro v
  rw [N.adjoint_inner_left, real_inner_smul_left]
  rw [Real.inner_apply, one_mul, hN, div_eq_mul_inv, mul_comm]

/-- The normal potential map sends the normal functional of `m` to the potential multiplier of
`m`. -/
theorem normalPotentialMap_eq (m : ℝ^3) (N : ℝ^3 →L[ℝ] ℝ)
    (hN : ∀ v, N v = ⟪m, v⟫_ℝ / (‖m‖ ^ 2)) : normalPotentialMap N = potentialMultiplier m := by
  change -(crossOperator (N.adjoint 1)) = potentialMultiplier m
  rw [normalVector_eq m N hN, map_smul, crossOperator_apply]
  apply ContinuousLinearMap.ext
  intro v
  change -(((‖m‖^2)⁻¹) • crossLeft m v) = (-((‖m‖^2)⁻¹)) • crossLeft m v
  exact (neg_smul _ _).symm

end Euler.PacketCrossProduct
