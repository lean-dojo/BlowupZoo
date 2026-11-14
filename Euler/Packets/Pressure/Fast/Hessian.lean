/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Graph.Hessian

/-!
# The rank-one leading pressure Hessian

The leading angular pressure force `k⁻¹ a (Y, k ⟨m, Y⟩) n` has the Hessian `a_θ m ⊗ n` of §3.7,
where both derivatives fall on the phase. The remainder `fastHessianRemainder` contains only
first slow derivatives and carries one factor `k⁻¹`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 10.7 and 10.8.
-/

public section

noncomputable section

namespace Euler.PacketGraphHessian

open Set InnerProductSpace ContinuousLinearMap Euler.GraphPullback Euler.LiftedGradientSpace
open scoped ContDiff

/-- The leading angular pressure force `k⁻¹ a n` along the transported normal `n`. -/
@[expose] def fastForce (a : LiftTangent → ℝ) (k : ℝ) (m : ℝ^3) (Y : ℝ^3 → ℝ^3)
    (J : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (x : ℝ^3) : ℝ^3 :=
  k⁻¹ • (a (graphMap k m (Y x)) • transportedNormal m J x)

/-- The remainder of the Hessian of `fastForce` after the rank-one phase term. -/
@[expose] def fastHessianRemainder (a : LiftTangent → ℝ) (k : ℝ) (m : ℝ^3) (Y : ℝ^3 → ℝ^3)
    (J : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (x : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  k⁻¹ • (a (graphMap k m (Y x)) • fderiv ℝ (transportedNormal m J) x +
    (((fderiv ℝ a (graphMap k m (Y x))).comp (inl ℝ ℝ^3 ℝ)).comp (J x)).smulRight
      (transportedNormal m J x))

/-- The derivative of `fastForce` is the rank-one phase term plus `fastHessianRemainder`. -/
theorem fastForce_hasFDerivAt (a : LiftTangent → ℝ) (k : ℝ) (hk : k ≠ 0)
    (m : ℝ^3) (Y : ℝ^3 → ℝ^3) (J : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)
    (x : ℝ^3) (hY : HasFDerivAt Y (J x) x) (hJ : DifferentiableAt ℝ J x)
    (ha : DifferentiableAt ℝ a (graphMap k m (Y x))) :
    HasFDerivAt (fastForce a k m Y J)
      (angularDerivative a (graphMap k m (Y x)) •
        rankOne ℝ (transportedNormal m J x) (transportedNormal m J x)+
          fastHessianRemainder a k m Y J x) x := by
  have hgraph : HasFDerivAt (fun y ↦ graphMap k m (Y y)) ((graphMap k m).comp (J x)) x :=
    (graphMap k m).hasFDerivAt.comp x hY
  have hcomp := ha.hasFDerivAt.comp x hgraph
  have hn : DifferentiableAt ℝ (transportedNormal m J) x :=
    (adjoint.differentiableAt.comp x hJ).clm_apply (differentiableAt_const m)
  convert! (hcomp.smul hn.hasFDerivAt).const_smul k⁻¹ using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [fastHessianRemainder, angularDerivative, add_apply, smul_apply, comp_apply,
    smulRight_apply, rankOne_apply, graph_decomposition, map_add, map_smul, smul_eq_mul, inl_apply,
    Function.comp_apply]
  rw [← (J x).adjoint_inner_left v m]
  dsimp only [transportedNormal]
  match_scalars <;> field_simp
  all_goals ring

/-- Norm bound on the Hessian remainder with one factor `|k⁻¹|`. -/
theorem fastHessianRemainder_norm_le (a : LiftTangent → ℝ) (k : ℝ) (m : ℝ^3)
    (Y : ℝ^3 → ℝ^3) (J : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (x : ℝ^3) :
    ‖fastHessianRemainder a k m Y J x‖ ≤
      |k⁻¹| * (|a (graphMap k m (Y x))| * ‖fderiv ℝ (transportedNormal m J) x‖ +
        ‖fderiv ℝ a (graphMap k m (Y x))‖ * ‖J x‖ * ‖transportedNormal m J x‖) := by
  unfold fastHessianRemainder
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, norm_smulRight_apply]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (opNorm_comp_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [norm_inl, mul_one] using
    opNorm_comp_le (fderiv ℝ a (graphMap k m (Y x))) (inl ℝ ℝ^3 ℝ)

/-- Multiplying a scalar function by a unit vector preserves the norm of its derivative. -/
theorem norm_fderiv_smul_unit (a : LiftTangent → ℝ) (m : ℝ^3) (hm : ‖m‖ = 1)
    (z : LiftTangent) (ha : DifferentiableAt ℝ a z) :
    ‖fderiv ℝ (fun y ↦ a y • m) z‖ = ‖fderiv ℝ a z‖ := by
  rw [(ha.hasFDerivAt.smul_const m).fderiv, norm_smulRight_apply, hm, mul_one]

end Euler.PacketGraphHessian
