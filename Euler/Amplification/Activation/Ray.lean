/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Amplification.Activation.Scaled
public import Euler.Transverse.Packets.Data.Piola

/-!
# Choosing the phase covector at activation

At the activation time of §4.2 the new packet needs an initial phase
covector whose transport by the parent flow points along a prescribed
direction `n`, here the cross product `p × q` of the old frame. The
transport of a covector by `F` is `F⁻ᵀ`, so the choice is `Fᵀn`
normalized to unit length. Its transport is then `s₀ n` with the positive
scale `s₀ = ‖Fᵀn‖⁻¹`, and in scaled coordinates the ray starts at
`(P, Q, N) = (0, 0, 1)`, the initial value used in §4.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.2 and 4.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2, 3.2 and 6.
-/

public section

noncomputable section

namespace Euler.PacketMovingFrame

open Set InnerProductSpace ContinuousLinearMap Euler.PacketNormalizedPrimary
  Euler.PacketCrossProduct Euler.TransversePacketProvider

/-- The initial phase covector `Fᵀn / ‖Fᵀn‖`. -/
@[expose] def activationDirection (F : ℝ^3 ≃L[ℝ] ℝ^3) (n : ℝ^3) : ℝ^3 :=
  unit (F.toContinuousLinearMap.adjoint n)

/-- The scale `‖Fᵀn‖⁻¹` of the transported covector. -/
@[expose] def activationRayScale (F : ℝ^3 ≃L[ℝ] ℝ^3) (n : ℝ^3) : ℝ :=
  ‖F.toContinuousLinearMap.adjoint n‖⁻¹

/-- `F⁻ᵀ Fᵀ n = n`. -/
theorem inverse_adjoint_forward_adjoint (F : ℝ^3 ≃L[ℝ] ℝ^3) (n : ℝ^3) :
    F.symm.toContinuousLinearMap.adjoint (F.toContinuousLinearMap.adjoint n)=n := by
  have hi : F.toContinuousLinearMap.comp F.symm.toContinuousLinearMap=ContinuousLinearMap.id ℝ
      ℝ^3 := by norm_num
  change (F.symm.toContinuousLinearMap.adjoint.comp F.toContinuousLinearMap.adjoint) n=n
  rw [← adjoint_comp, hi, adjoint_id]
  rfl

/-- `Fᵀ n ≠ 0` for `n ≠ 0`. -/
theorem forward_adjoint_ne_zero (F : ℝ^3 ≃L[ℝ] ℝ^3) {n : ℝ^3} (hn : n ≠ 0) :
    F.toContinuousLinearMap.adjoint n ≠ 0 := by
  intro hz
  have h := inverse_adjoint_forward_adjoint F n
  rw [hz, map_zero] at h
  exact hn h.symm

/-- The initial phase covector has unit length. -/
theorem activationDirection_unit (F : ℝ^3 ≃L[ℝ] ℝ^3) {n : ℝ^3} (hn : n ≠ 0) :
    ‖activationDirection F n‖=1 := unit_norm (forward_adjoint_ne_zero F hn)

/-- The transport scale is positive. -/
theorem activationRayScale_pos (F : ℝ^3 ≃L[ℝ] ℝ^3) {n : ℝ^3} (hn : n ≠ 0) :
    0 < activationRayScale F n := inv_pos.mpr (norm_pos_iff.mpr (forward_adjoint_ne_zero F hn))

/-- The initial covector is transported to `s₀ n`. -/
private theorem activationDirection_transport (F : ℝ^3 ≃L[ℝ] ℝ^3) (n : ℝ^3) :
    F.symm.toContinuousLinearMap.adjoint (activationDirection F n)=activationRayScale F n • n := by
  simp only [activationDirection, activationRayScale, unit, map_smul,
      inverse_adjoint_forward_adjoint]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U)

/-- With this choice of `m₀`, the transported normal at `(t, x)` is `s₀ n`.
-/
theorem normal_of_activation_choice (t : Icc (0 : ℝ) D.T) (x n : ℝ^3)
    (hchoice : D.m₀ = activationDirection (D.deformationEquiv t x) n) :
    D.normal.field t x=activationRayScale (D.deformationEquiv t x) n • n := by
  change (D.FInv.field t x).adjoint D.m₀=_
  rw [hchoice]
  exact activationDirection_transport (D.deformationEquiv t x) n

/-- With the cross product choice at activation, the scaled ray starts at
`(0, 0, 1)` with a positive scale. -/
theorem activation_scaled_ray (m v : ℝ → ℝ^3) (t₀ : Icc (0 : ℝ) D.T) (a ε : ℝ)
    (hm : m t₀ ≠ 0) (hv : v t₀ ≠ 0) (hmv : ⟪m t₀, v t₀⟫_ℝ = 0)
    (hchoice : D.m₀ = activationDirection (D.deformationEquiv t₀ 0)
      (cross (unit (m t₀)) (unit (v t₀)))) :
    let s₀ := activationRayScale (D.deformationEquiv t₀ 0) (cross (unit (m t₀)) (unit (v t₀)))
    0 < s₀ ∧ scaledRay m v (fun s ↦ D.normal.field (D.clamp s) 0) s₀ t₀ a ε 0 = ![0, 0, 1] := by
  dsimp only
  have hc : cross (unit (m t₀)) (unit (v t₀)) ≠ 0 := by
    have hn := (frame_orthonormal (unit (m t₀)) (unit (v t₀))
      (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv)).norm_eq_one 2
    have hn' : ‖cross (unit (m t₀)) (unit (v t₀))‖=1 := hn
    intro hz
    rw [hz, norm_zero] at hn'
    norm_num at hn'
  have hpos := activationRayScale_pos (D.deformationEquiv t₀ 0) hc
  refine ⟨hpos, scaledRay_initial hpos.ne' hm hv hmv ?_⟩
  rw [Data.clamp_coe]
  exact normal_of_activation_choice D t₀ 0 _ hchoice

end Euler.PacketMovingFrame
