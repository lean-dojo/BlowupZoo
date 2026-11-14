/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Transverse.Packets.Primary.Fields.Pressure

public import Euler.Packets.Primary.Construction.Scaling

/-!
# The leading pressure tensor of the primary

The primary pressure is `π₁ = -2∂_θ^{-1}((m · MA₁)/D_m)` (§3.5). Its first two angular derivatives
are `coefficient · f_δ` and `coefficient · f_δ'`, computed from the constructed scalar pressure
and the factorization of the primary. In physical variables they give the leading term of the
Hessian of `k⁻² π₁` along the normal tensor `m ⊗ m`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketPrimaryPressure

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.TransversePacketPrimary Euler.PacketTerminalDatum Euler.PacketPrimaryFactorization
  Euler.PacketPrimaryShear Euler.SpatialCutoffs Euler.PeriodicProfile
open scoped ContDiff

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support)

/-- The scalar `-2a⟪m,Mw⟫/|m|²` multiplying the profile in `∂_θ π₁`. -/
@[expose] def coefficient (a : ℝ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) : ℝ :=
  -(2*a*⟪D.normal.field t x,
    D.M.field t x (canonicalVelocity τ hτ hτT B ξ hs t x)⟫_ℝ)/‖D.normal.field t x‖^2

/-- The angular derivative of the pressure is `coefficient · f_δ(θ)`. -/
theorem scalar_hasDerivAt (a : ℝ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    HasDerivAt (fun s ↦ scalar τ hτ hτT B (initialData D δ hδ (a • ξ) hs) (t, (x, s)))
      (coefficient τ hτ hτT B ξ hs a t x * profile δ θ) θ := by
  have he : (fun s ↦ scalar τ hτ hτT B (initialData D δ hδ (a • ξ) hs) (t, (x, s))) =
      fun s : ℝ ↦ pressureField τ hτ hτT B (initialData D δ hδ (a • ξ) hs) t
        (x, (s : AddCircle period)) :=
    funext (scalar_eq_pressureField τ hτ hτT B _ t x)
  rw [he]
  have ha := pressureField_angle τ hτ hτT B (initialData D δ hδ (a • ξ) hs) t x θ
  have hv := vector_terminal_smul τ hτ hτT B δ hδ ξ hs a t x θ
  rw [vector_factorization_canonical τ hτ hτT B δ hδ ξ hs t x θ] at hv
  simp only [vector, Data.clamp_coe] at hv
  have hr : normalResidual τ hτ hτT B (initialData D δ hδ (a • ξ) hs) t
      (x, (θ : AddCircle period)) = coefficient τ hτ hτT B ξ hs a t x * profile δ θ := by
    unfold normalResidual
    rw [hv]
    simp only [coefficient, map_smul, inner_smul_right]
    ring
  exact hr ▸ ha

/-- The angular derivative of the pressure, as `deriv`. -/
theorem scalar_deriv (a : ℝ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    deriv (fun s ↦ scalar τ hτ hτT B (initialData D δ hδ (a • ξ) hs) (t, (x, s))) θ =
      coefficient τ hτ hτT B ξ hs a t x * profile δ θ :=
  (scalar_hasDerivAt τ hτ hτT B δ hδ ξ hs a t x θ).deriv

/-- The second angular derivative of the pressure is `coefficient · f_δ'(θ)`. -/
theorem scalar_deriv_hasDerivAt (a : ℝ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    HasDerivAt
      (deriv (fun s ↦ scalar τ hτ hτT B (initialData D δ hδ (a • ξ) hs) (t, (x, s))))
      (coefficient τ hτ hτT B ξ hs a t x * deriv (profile δ) θ) θ := by
  have he := funext (scalar_deriv τ hτ hτT B δ hδ ξ hs a t x)
  rw [he]
  exact ((profile_contDiff δ hδ).differentiable (by simp) θ).hasDerivAt.const_mul _

/-- The second angular derivative of the pressure, as `deriv`. -/
theorem scalar_second_deriv (a : ℝ) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    deriv (deriv (fun s ↦ scalar τ hτ hτT B
      (initialData D δ hδ (a • ξ) hs) (t, (x, s)))) θ =
      coefficient τ hτ hτT B ξ hs a t x * deriv (profile δ) θ :=
  (scalar_deriv_hasDerivAt τ hτ hτT B δ hδ ξ hs a t x θ).deriv

end Euler.PacketPrimaryPressure
