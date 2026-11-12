/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Amplification.Activation.Ray

/-!
# Activation data from the source deformation

A new packet is activated at a time `t₀` with a spatial normal `n`. The
deformation data of the source are kept, and only the reference covector
changes: it becomes the unit covector `Fᵀn/‖Fᵀn‖` for the deformation `F` at
`t₀` and the origin, with its orthogonal complement as the reference plane.
The history hypotheses carry over unchanged. The ray scale `‖Fᵀn‖⁻¹` is
bounded above and below by the inverse and frame bounds of the data.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.4 and 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14, 17.1 and 17.2.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider

open Set InnerProductSpace ContinuousLinearMap Euler.PacketMovingFrame

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- For a unit `n`, the ray scale `‖Fᵀn‖⁻¹` is positive, at most the inverse
bound, and its inverse is at most the frame bound. -/
theorem Data.activationRayScale_bounds (D : Data U) (t₀ : Icc (0 : ℝ) D.T) (n : ℝ^3)
    (hn : ‖n‖ = 1) :
    0 < activationRayScale (D.deformationEquiv t₀ 0) n ∧
      activationRayScale (D.deformationEquiv t₀ 0) n ≤ D.inverseBound ∧
      (activationRayScale (D.deformationEquiv t₀ 0) n)⁻¹ ≤ D.frameBound := by
  have hn0 : n ≠ 0 := by intro hz; rw [hz, norm_zero] at hn; norm_num at hn
  let F := D.deformationEquiv t₀ 0
  have hpos : 0 < ‖F.toContinuousLinearMap.adjoint n‖ :=
    norm_pos_iff.mpr (forward_adjoint_ne_zero F hn0)
  have hlo : 1 ≤ D.inverseBound*‖F.toContinuousLinearMap.adjoint n‖ := by
    calc
      1 = ‖F.symm.toContinuousLinearMap.adjoint (F.toContinuousLinearMap.adjoint n)‖ := by
        rw [inverse_adjoint_forward_adjoint, hn]
      _ ≤ D.inverseBound*‖F.toContinuousLinearMap.adjoint n‖ := le_of_opNorm_le _
        (by rw [LinearIsometryEquiv.norm_map]; exact D.inverse_norm t₀ 0) _
  have hhi : ‖F.toContinuousLinearMap.adjoint n‖ ≤ D.frameBound := by
    calc
      _ ≤ ‖F.toContinuousLinearMap.adjoint‖*‖n‖ := F.toContinuousLinearMap.adjoint.le_opNorm n
      _ = ‖D.F.field t₀ 0‖ := by rw [LinearIsometryEquiv.norm_map, hn, mul_one]; rfl
      _ ≤ D.frameBound := D.frame_norm t₀ 0
  refine ⟨activationRayScale_pos F hn0, ?_, ?_⟩
  · simpa only [activationRayScale, one_div] using (div_le_iff₀ hpos).mpr hlo
  · simpa only [activationRayScale, inv_inv] using hhi

end Euler.TransversePacketProvider
