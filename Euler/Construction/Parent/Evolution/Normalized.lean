/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.Normalized
public import Euler.Scaling.EulerSpatialRescaling

/-!
# Normalized Euler velocity and pressure

The packet estimate works in rescaled labels `y = a/ℓ` (§2.4 and §3.2 of the paper). Rescaling an
Eulerian velocity and pressure by `ℓ⁻¹`, `u ↦ ℓ⁻¹ u(t, ℓ y)` and `p ↦ ℓ⁻² p(t, ℓ y)`, preserves the
Euler momentum equation and differentiability. When the parent velocity is the pullback of `u`, the
time derivative of the normalized particle map is the normalized velocity near every interior point.

## Main definitions

* `Euler.ParentPacketFrames.Parent.normalizedVelocity`,
  `Euler.ParentPacketFrames.Parent.normalizedPressure`: the rescaled velocity and pressure.

## Main results

* `Euler.ParentPacketFrames.Parent.normalizedMomentum_zero`: the rescaled pair solves the momentum
  equation.
* `Euler.ParentPacketFrames.Parent.packetPosition_velocity_eventually`: the normalized particle map
  moves with the normalized velocity.
* `Euler.ParentPacketFrames.Parent.normalizedVelocity_restore`,
  `Euler.ParentPacketFrames.Parent.normalizedVelocity_add_restore`: rescaling back recovers the
  velocity, alone and after adding a correction.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 2.4 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.Parent

open Set Filter Euler.Lagrangian
open scoped Topology

variable (A : Euler.ParentPacketFrames.Parent)

/-- The rescaled velocity `(t,y) ↦ ℓ⁻¹ u(t, ℓ y)`. -/
@[expose] def normalizedVelocity (u : ℝ × ℝ^3 → ℝ^3) : ℝ × ℝ^3 → ℝ^3 :=
  Euler.SpatialRescaling.velocity A.ell⁻¹ u

/-- The rescaled pressure `(t,y) ↦ ℓ⁻² p(t, ℓ y)`. -/
@[expose] def normalizedPressure (p : ℝ × ℝ^3 → ℝ) : ℝ × ℝ^3 → ℝ :=
  Euler.SpatialRescaling.pressure A.ell⁻¹ p

@[simp] private theorem normalizedVelocity_apply (u : ℝ × ℝ^3 → ℝ^3) (q : ℝ × ℝ^3) :
    A.normalizedVelocity u q=A.ell⁻¹ • u (q.1,A.ell • q.2) := by
  simp only [normalizedVelocity, Euler.SpatialRescaling.velocity,
      Euler.SpatialRescaling.coordinates_apply, inv_inv]

/-- The normalized pressure at `(t, y)` is `ℓ⁻² p(t, ℓ y)`. -/
@[simp] theorem normalizedPressure_apply (p : ℝ × ℝ^3 → ℝ) (q : ℝ × ℝ^3) :
    A.normalizedPressure p q=(A.ell⁻¹)^2*p (q.1,A.ell • q.2) := by
  simp only [normalizedPressure, Euler.SpatialRescaling.pressure,
      Euler.SpatialRescaling.coordinates_apply, inv_inv]

/-- The rescaled velocity is differentiable at `(t,x)` when `u` is differentiable at `(t, ℓ x)`. -/
theorem normalizedVelocity_differentiableAt (u : ℝ × ℝ^3 → ℝ^3) (t : ℝ) (x : ℝ^3)
    (hu : DifferentiableAt ℝ u (t, A.ell • x)) :
    DifferentiableAt ℝ (A.normalizedVelocity u) (t,x) := by
  apply (Euler.SpatialRescaling.velocity_hasFDerivAt A.ell⁻¹ u (t,x) ?_).differentiableAt
  simpa only [Euler.SpatialRescaling.coordinates_apply,inv_inv] using hu

/-- The rescaled pressure slice is differentiable at `x` when the pressure slice is
differentiable at `ℓ x`. -/
theorem normalizedPressure_differentiableAt (p : ℝ × ℝ^3 → ℝ) (t : ℝ) (x : ℝ^3)
    (hp : DifferentiableAt ℝ (fun y ↦ p (t, y)) (A.ell • x)) :
    DifferentiableAt ℝ (fun y ↦ A.normalizedPressure p (t,y)) x := by
  have hc : DifferentiableAt ℝ (fun y ↦ p (t,A.ell • y)) x :=
    hp.comp x (A.ell • ContinuousLinearMap.id ℝ ℝ^3).differentiableAt
  have he : (fun y ↦ A.normalizedPressure p (t,y)) = (fun y ↦ (A.ell⁻¹)^2*p (t,A.ell • y)) :=
    funext (fun y ↦ A.normalizedPressure_apply p (t,y))
  rw [he]
  exact hc.const_mul ((A.ell⁻¹)^2)

/-- If `(u,p)` solves the Euler momentum equation at `(t, ℓ x)`, the rescaled pair solves it at
`(t,x)`. -/
theorem normalizedMomentum_zero (u : ℝ × ℝ^3 → ℝ^3) (p : ℝ × ℝ^3 → ℝ)
    (t : ℝ) (x : ℝ^3)
    (hu : DifferentiableAt ℝ u (t, A.ell • x))
    (hp : DifferentiableAt ℝ (fun y ↦ p (t, y)) (A.ell • x))
    (he : momentumResidual u p (t, A.ell • x) = 0) :
    momentumResidual (A.normalizedVelocity u) (A.normalizedPressure p) (t,x)=0 := by
  apply Euler.SpatialRescaling.momentumResidual_zero A.ell⁻¹ (inv_ne_zero A.ell_pos.ne') u p (t,x)
  · simpa only [Euler.SpatialRescaling.coordinates_apply,inv_inv] using hu
  · simpa only [inv_inv] using hp
  · simpa only [Euler.SpatialRescaling.coordinates_apply,inv_inv] using he

/-- If the parent velocity is `u(t, X(t,x))`, then near every interior point the time derivative
of the normalized particle map equals the normalized velocity evaluated along it. -/
theorem packetPosition_velocity_eventually (u : ℝ × ℝ^3 → ℝ^3)
    (hvelocity : ∀ (t : Icc (0 : ℝ) A.T) x, A.velocity.field t x = u (t, A.position t x))
    (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : ℝ^3) :
    (fun q ↦ fderiv ℝ A.packetPosition q (1,0)) =ᶠ[𝓝 (t,x)]
      fun q ↦ A.normalizedVelocity u (q.1,A.packetPosition q) := by
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)] with q hq
  rw [A.packetPosition_time q.1 hq q.2,A.normalizedVelocity_apply]
  have hp : A.ell • A.packetPosition q =
      A.position ⟨q.1,hq.1.le,hq.2.le⟩ (A.ell • q.2) := by
    rw [A.packetPosition_apply ⟨q.1,hq.1.le,hq.2.le⟩ q.2,
      smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul]
  rw [hp,hvelocity]

/-- Rescaling back by `ℓ` recovers the original velocity. -/
private theorem normalizedVelocity_restore (u : ℝ × ℝ^3 → ℝ^3) (q : ℝ × ℝ^3) :
    Euler.SpatialRescaling.velocity A.ell (A.normalizedVelocity u) q=u q := by
  simp only [Euler.SpatialRescaling.velocity,Euler.SpatialRescaling.coordinates_apply,
    normalizedVelocity_apply,smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul,Prod.mk.eta]

/-- Rescaling back a normalized velocity plus a correction `w` gives `u + ℓ w(t, ℓ⁻¹ x)`. -/
theorem normalizedVelocity_add_restore (u w : ℝ × ℝ^3 → ℝ^3) (q : ℝ × ℝ^3) :
    Euler.SpatialRescaling.velocity A.ell (fun r ↦ A.normalizedVelocity u r+w r) q =
      u q + A.ell • w (q.1,A.ell⁻¹ • q.2) := by
  change A.ell • (A.normalizedVelocity u (q.1,A.ell⁻¹ • q.2)+w (q.1,A.ell⁻¹ • q.2))=_
  rw [smul_add]
  change Euler.SpatialRescaling.velocity A.ell (A.normalizedVelocity u) q+_=_
  rw [A.normalizedVelocity_restore]

end Euler.ParentPacketFrames.Parent
