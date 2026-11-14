/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.Packets.Data.Time

public import Euler.Amplification.Activation.History
public import Euler.Transverse.Activation.Selection

/-!
# Activation data for the stationary history

The packet's own stationary history supplies the activation data: a
terminal coordinate whose label velocity has prescribed signed
components in a plane orthogonal to the terminal normal. The selection
runs through the source Dirichlet-to-Neumann argument, applied to the
compressed terminal strain error.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.
-/

public section

noncomputable section

namespace Euler.PacketActivationHistory

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.InitialTimePrimitive Euler.VolterraConvolution Euler.TransverseSourceCoefficientPath
  Euler.TransverseActivationSelection Euler.TransverseActivationTrial

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {D : Data U} (B : HistoryData D)

/-- In a plane `R` orthogonal to the terminal normal, select a nonzero `ξ`
whose terminal label velocity has `R q`-component one and `R p`-component in
`[-8(K+1), 0]`, with `‖ξ‖ ≤ 8(K+1) inverseBound / h` and `K` the activation
constant. The hypotheses bound the strain by `CM h`, the label Hessian by
`CH h²` and the compressed terminal perturbation by `ε h`. -/
theorem select_history_coordinate
    (R : V →ₗᵢ[ℝ] ℝ^3)
    (hR : ∀ Y, ⟪D.normal.field ⟨D.T, D.T_pos.le, le_rfl⟩ 0, R Y⟫_ℝ = 0)
    (hHs : ∀ t, (B.H.field t 0).IsSymmetric)
    (h CM CH ε : ℝ) (hh : 0 < h) (hLayer : 1 ≤ h * D.T)
    (hCM : 0 ≤ CM) (hCH : 0 ≤ CH) (hε : 0 ≤ ε)
    (hM : ∀ t, ‖D.M.field t 0‖ ≤ CM * h)
    (hHnorm : ‖B.coefficients.labelHessian 0‖ ≤ CH * h ^ 2)
    (p q : V) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫_ℝ = 0)
    (hεsmall : 16 * (activationConstant CM CH + 1) * ε ≤ 1)
    (hB : ‖terminalPerturbation D.T D.T_pos.le R (pathEvaluation 0 D.M.field) p q h‖ ≤ ε * h)
    (hBpp : ⟪terminalPerturbation D.T D.T_pos.le R (pathEvaluation 0 D.M.field) p q h p, p⟫_ℝ < 0) :
    ∃ ξ : U, ξ ≠ 0 ∧
      ⟪B.coefficients.labelVelocity 0 ξ ⟨D.T, D.T_pos.le, le_rfl⟩, R q⟫_ℝ=1 ∧
      -8*(activationConstant CM CH+1) ≤
        ⟪B.coefficients.labelVelocity 0 ξ ⟨D.T, D.T_pos.le, le_rfl⟩, R p⟫_ℝ ∧
      ⟪B.coefficients.labelVelocity 0 ξ ⟨D.T, D.T_pos.le, le_rfl⟩, R p⟫_ℝ ≤ 0 ∧
      ‖ξ‖ ≤ (8*(activationConstant CM CH+1)*D.inverseBound)/h := by
  let C := B.coefficients
  let m : C(Icc (0 : ℝ) D.T, ℝ^3) := pathEvaluation 0 D.normal.field
  let m₁ : C(Icc (0 : ℝ) D.T, ℝ^3) := pathEvaluation 0 D.normalDerivative
  let M : C(Icc (0 : ℝ) D.T, ℝ^3 →L[ℝ] ℝ^3) := pathEvaluation 0 D.M.field
  have hne : ∀ t, m t ≠ 0 := fun t ↦ HistoryData.normal_ne_zero t 0
  have hdm : ∀ t : Icc (0 : ℝ) D.T,
      HasDerivWithinAt (extendPath D.T D.T_pos.le m) (m₁ t) (Icc (0 : ℝ) D.T) t := by
    intro t
    have hd := D.normal_hasDerivWithinAt t t.property 0
    convert! hd using 1
    simp only [extendPath, projIcc_of_mem D.T_pos.le t.property]
    rfl
  have hRay : ∀ t, m₁ t = -(M t).adjoint (m t) := fun t ↦ D.normalDerivative_apply t 0
  have hm : ∀ t v, ⟪m t, C.labelFrame 0 t v⟫_ℝ=0 := fun t v ↦ D.frame_tangent t 0 v
  have hRange : ∀ t η, ⟪m t, η⟫_ℝ=0 → ∃ v : U, C.labelFrame 0 t v=η :=
    fun t η ht ↦ D.frame_range t 0 η ht
  obtain ⟨Y, hY⟩ := exists_activation_endpoint D.T D.T_pos (C.labelFrame 0)
      (C.labelFrameDerivative 0)
    C.lower C.lower_pos (C.labelFrame_lower 0) (C.labelFrame_derivative 0)
    m m₁ hne hdm hm hRange R hR (C.labelHessian 0) hHs
    B.potential B.potential_nonneg (C.labelHessian_upper 0) B.small M hRay
    h CM CH ε hh hLayer hCM hCH hε hM hHnorm p q hp hq hpq hεsmall hB hBpp
  let L := activationTrial D.T D.T_pos.le m m₁ hne R.toContinuousLinearMap h
  have hL : ∀ Z t, ⟪D.normal.field t 0, initialPrimitive D.T D.T_pos.le (L Z) t⟫_ℝ=0 :=
    activationTrial_tangent D.T D.T_pos.le m m₁ hne R.toContinuousLinearMap hdm h
  have hLT : ∀ Z, initialPrimitive D.T D.T_pos.le (L Z) ⟨D.T, D.T_pos.le, le_rfl⟩=R Z :=
    activationTrial_terminal D.T D.T_pos.le m m₁ hne R.toContinuousLinearMap hdm h hLayer hR
  obtain ⟨ξ, hξ⟩ := D.frame_range ⟨D.T, D.T_pos.le, le_rfl⟩ 0 (R Y) (hR Y)
  have ht : initialRealPrimitive D.T (L Y) D.T =
      D.frame.field ⟨D.T, D.T_pos.le, le_rfl⟩ 0 ξ := (hLT Y).trans hξ.symm
  have hw := history_eq_stationary_of_terminal B 0 L hL Y ξ ht ⟨D.T, D.T_pos.le, le_rfl⟩
  rcases hY with ⟨_, _, _, _, _, hwq, hwpl, hwpu, hsize⟩
  have hqv : ⟪B.coefficients.labelVelocity 0 ξ ⟨D.T, D.T_pos.le, le_rfl⟩, R q⟫_ℝ=1 := by
    rw [hw]
    convert! hwq using 1
    simp only [stationaryCorrectedVelocity, stationaryDerivative, L, C, m, M,
      extendPath, projIcc_of_mem D.T_pos.le (show D.T ∈ Icc (0 : ℝ) D.T from ⟨D.T_pos.le, le_rfl⟩)]
    rfl
  have hpl : -8*(activationConstant CM CH+1) ≤
      ⟪B.coefficients.labelVelocity 0 ξ ⟨D.T, D.T_pos.le, le_rfl⟩, R p⟫_ℝ := by
    rw [hw]
    convert! hwpl using 1
    simp only [stationaryCorrectedVelocity, stationaryDerivative, L, C, m, M,
      extendPath, projIcc_of_mem D.T_pos.le (show D.T ∈ Icc (0 : ℝ) D.T from ⟨D.T_pos.le, le_rfl⟩)]
    rfl
  have hpu : ⟪B.coefficients.labelVelocity 0 ξ ⟨D.T, D.T_pos.le, le_rfl⟩, R p⟫_ℝ ≤ 0 := by
    rw [hw]
    convert! hwpu using 1
    simp only [stationaryCorrectedVelocity, stationaryDerivative, L, C, m, M,
      extendPath, projIcc_of_mem D.T_pos.le (show D.T ∈ Icc (0 : ℝ) D.T from ⟨D.T_pos.le, le_rfl⟩)]
    rfl
  have hnonzero : ξ ≠ 0 := by
    intro hz
    rw [hz, map_zero, ContinuousMap.zero_apply, inner_zero_left] at hqv
    norm_num at hqv
  have hleft : (D.R ξ : ℝ^3) = D.FInv.field ⟨D.T, D.T_pos.le, le_rfl⟩ 0 (R Y) := by
    have hv := congrArg (D.FInv.field ⟨D.T, D.T_pos.le, le_rfl⟩ 0) hξ
    change D.FInv.field ⟨D.T, D.T_pos.le, le_rfl⟩ 0
      (D.F.field ⟨D.T, D.T_pos.le, le_rfl⟩ 0 (D.R ξ : ℝ^3)) = _ at hv
    rwa [D.inverse_left] at hv
  have hnorm : ‖ξ‖ ≤ D.inverseBound*‖Y‖ := by
    calc
      _ = ‖(D.R ξ : ℝ^3)‖ := (D.R.norm_map ξ).symm
      _ = ‖D.FInv.field ⟨D.T, D.T_pos.le, le_rfl⟩ 0 (R Y)‖ := congrArg norm hleft
      _ ≤ D.inverseBound*‖R Y‖ := le_of_opNorm_le _ (D.inverse_norm _ _) _
      _ = D.inverseBound*‖Y‖ := by rw [R.norm_map]
  refine ⟨ξ, hnonzero, hqv, hpl, hpu, hnorm.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hsize D.inverseBound_pos.le).trans_eq (by ring)

end Euler.PacketActivationHistory
