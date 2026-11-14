/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Amplification.Activation.Frame
public import Euler.Amplification.Activation.Ray

/-!
# The activation velocity

§4.2 of the paper: the activation-data part of Claim 1 of Proposition 4.1. At an
activation time `τ > 0` the new packet needs a phase covector and a velocity at the central
label. The covector is chosen so that the transported ray is `s₀ n`, with `n = p × q` the third
vector of the old frame (`Euler.Amplification.Activation.Ray`). The velocity is the terminal
velocity of a stationary history displacement. Its endpoint is chosen through the endpoint map
`Λ` of §4.2 so that the terminal velocity has `p` component at most zero and `q` component one
(`Euler.Amplification.Activation.Basic`). This is (4.8): `v_q(t₀, 0) = 1` and
`-C ≤ v_p(t₀, 0) ≤ 0`.

The key lemma is `exists_activated_primary`. Under the history bounds (4.6) and the activation
conditions (4.7), it gives a positive ray scale `s₀`, the scaled ray `(P, Q, N) = (0, 0, 1)` of
(4.16), and a nonzero history coordinate `ξ` whose velocity has scaled components
`(U, V) = (-λ, 1)` with `0 ≤ λ ≤ C/ε`. These are the activation data that `PhysicalGeometryData`
takes as hypotheses (`initial_ray_error`, `initial_velocity_error`, `slope_nonneg`); the
geometric data of each new packet obtain them from this lemma in
`Euler.Construction.Stage.Geometry.Source.Data`.

## Main results

* `exists_activated_primary`: the activation data (4.8), in the scaled coordinates (4.16).

## Layout

* `Euler.Amplification.Activation.Basic`: the choice of the endpoint through the endpoint map
  `Λ`, in a plane orthogonal to the terminal normal (`select_history_coordinate`).
* `Euler.Amplification.Activation.Frame`: the same choice in physical coordinates, from the
  bounds (4.7) on the terminal gradient (`select_physical_history_coordinate`).
* `Euler.Amplification.Activation.History`: the stationary history with the chosen endpoint is
  the history used by the packet.
* `Euler.Amplification.Activation.Ray`: the phase covector `Fᵀn/|Fᵀn|` and the ray scale `s₀`.
* `Euler.Amplification.Activation.Scaled`: the activation data in the scaled coordinates (4.16).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.2 and Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.PacketActivationHistory

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.TransverseActivationSelection Euler.PacketMovingFrame Euler.PacketNormalizedPrimary
  Euler.PacketCrossProduct Euler.PacketPrimaryFactorization

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))

/-- The activation data (4.8) of Claim 1 of Proposition 4.1 (§4.2). Choose the phase covector at
the activation time `τ > 0` so that the transported ray is a positive multiple `s₀ n` of
`n = p × q`. Assume the history bounds `‖M‖ ≤ C_M h` on `[0, τ]`, `‖H‖ ≤ C_H h²` and `hτ ≥ 1`
of (4.6), and the activation conditions (4.7): the terminal gradient is within `ζh` of the shear
`h q pᵀ`, with `ζ` small, and `p · M p < 0`. Then `s₀ > 0`, the scaled ray (4.16) at activation
is `(0, 0, 1)`, and some nonzero history coordinate `ξ` with `‖ξ‖ ≤ 8(K+1) inverseBound / h` has
a velocity with scaled components `(U, V) = (-λ, 1)`, where `0 ≤ λ ≤ 8(K+1)/ε` and
`K = activationConstant C_M C_H`. -/
theorem exists_activated_primary
    (m v : ℝ → ℝ^3) (hm : m τ ≠ 0) (hv : v τ ≠ 0) (hmv : ⟪m τ, v τ⟫_ℝ = 0)
    (hchoice : D.m₀ = activationDirection (D.deformationEquiv ⟨τ, hτ.le, hτT.le⟩ 0)
      (cross (unit (m τ)) (unit (v τ))))
    (hHs : ∀ t, (B.H.field t 0).IsSymmetric)
    (h CM CH ζ a ε : ℝ) (hh : 0 < h) (hLayer : 1 ≤ h * τ)
    (hCM : 0 ≤ CM) (hCH : 0 ≤ CH) (hζ : 0 ≤ ζ) (hε : 0 < ε)
    (hM : ∀ t : Icc (0 : ℝ) τ, ‖(D.initial τ hτ hτT.le).M.field t 0‖ ≤ CM*h)
    (hHnorm : ‖B.coefficients.labelHessian 0‖ ≤ CH*h^2)
    (hζsmall : 16*(activationConstant CM CH+1)*ζ ≤ 1)
    (hB : ‖D.M.field ⟨τ, hτ.le, hτT.le⟩ 0-
      h • rankOne ℝ (unit (v τ)) (unit (m τ))‖ ≤ ζ*h)
    (hBpp : ⟪D.M.field ⟨τ, hτ.le, hτT.le⟩ 0 (unit (m τ)), unit (m τ)⟫_ℝ < 0) :
    let s₀ := activationRayScale (D.deformationEquiv ⟨τ, hτ.le, hτT.le⟩ 0)
      (cross (unit (m τ)) (unit (v τ)))
    0 < s₀ ∧
      scaledRay m v (fun s ↦ D.normal.field (D.clamp s) 0) s₀ τ a ε 0 = ![0, 0, 1] ∧
      ∃ ξ : U, ∃ lam : ℝ, ξ ≠ 0 ∧ 0 ≤ lam ∧
        lam ≤ 8*(activationConstant CM CH+1)/ε ∧
        ‖ξ‖ ≤ (8*(activationConstant CM CH+1)*D.inverseBound)/h ∧
        scaledVelocity m v (fun s ↦ uncutVelocity τ hτ hτT B ξ s 0) τ a ε 0 0 = -lam ∧
        scaledVelocity m v (fun s ↦ uncutVelocity τ hτ hτT B ξ s 0) τ a ε 0 1 = 1 := by
  dsimp only
  have hnormal := normal_of_activation_choice D ⟨τ, hτ.le, hτT.le⟩ 0 _ hchoice
  have hp : ⟪(D.initial τ hτ hτT.le).normal.field ⟨τ, hτ.le, le_rfl⟩ 0, unit (m τ)⟫_ℝ=0 := by
    change ⟪D.normal.field ⟨τ, hτ.le, hτT.le⟩ 0, unit (m τ)⟫_ℝ=0
    rw [hnormal, real_inner_smul_left, real_inner_comm, inner_cross_first, mul_zero]
  have hq : ⟪(D.initial τ hτ hτT.le).normal.field ⟨τ, hτ.le, le_rfl⟩ 0, unit (v τ)⟫_ℝ=0 := by
    change ⟪D.normal.field ⟨τ, hτ.le, hτT.le⟩ 0, unit (v τ)⟫_ℝ=0
    rw [hnormal, real_inner_smul_left, real_inner_comm, inner_cross_second, mul_zero]
  obtain ⟨ξ, hξ, hqξ, hplo, hphi, hξnorm⟩ := select_physical_history_coordinate B hHs
    h CM CH ζ hh hLayer hCM hCH hζ hM hHnorm
    (unit (m τ)) (unit (v τ)) (unit_norm hm) (unit_norm hv) (unit_inner_zero hmv)
    hp hq hζsmall hB hBpp
  have hs := activation_scaled_ray D m v ⟨τ, hτ.le, hτT.le⟩ a ε hm hv hmv hchoice
  refine ⟨hs.1, hs.2, ξ, -⟪B.coefficients.labelVelocity 0 ξ ⟨τ, hτ.le, le_rfl⟩, unit (m τ)⟫_ℝ/ε,
    hξ, ?_⟩
  have hw : uncutVelocity τ hτ hτT B ξ τ 0 = B.coefficients.labelVelocity 0 ξ ⟨τ, hτ.le, le_rfl⟩ :=
    uncutVelocity_history τ hτ hτT B ξ ⟨τ, hτ.le, le_rfl⟩ 0
  have hpw : ⟪unit (m τ), uncutVelocity τ hτ hτT B ξ τ 0⟫_ℝ =
      ⟪B.coefficients.labelVelocity 0 ξ ⟨τ, hτ.le, le_rfl⟩, unit (m τ)⟫_ℝ := by
    rw [hw, real_inner_comm]
  have hqw : ⟪unit (v τ), uncutVelocity τ hτ hτT B ξ τ 0⟫_ℝ=1 := by
    rw [hw, real_inner_comm]
    exact hqξ
  have hplo' : -(8*(activationConstant CM CH+1)) ≤
      ⟪B.coefficients.labelVelocity 0 ξ ⟨τ, hτ.le, le_rfl⟩, unit (m τ)⟫_ℝ := by
    convert! hplo using 1
    ring
  have hvinit := activation_scaled_velocity (a := a) hε hplo' hphi hpw hqw
  refine ⟨hvinit.1, hvinit.2.1, ?_, hvinit.2.2.1, hvinit.2.2.2⟩
  apply hξnorm.trans
  apply div_le_div_of_nonneg_right _ hh.le
  exact mul_le_mul_of_nonneg_left (D.initial_inverseBound_le τ hτ hτT.le) (by linarith)

end Euler.PacketActivationHistory
