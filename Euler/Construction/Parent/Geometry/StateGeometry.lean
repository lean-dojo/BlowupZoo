/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.State
public import Euler.Construction.Parent.Geometry.PrimaryCenter

/-!
# Frame renewal between two smooth states

Given a smooth state `S` over the parent `A` and a smooth state `T` over a parent `N` with the same
time interval, the next velocity is the old Eulerian velocity plus the increment
`velocityIncrement`, both read along the particles of `N`. The smoothness of the increment, the
velocity law `next_velocity` and the fixed origin of the normalized inverse all come from the two
states. The only remaining input of `forwardRenewal` and `joinedRenewal` is the bound `hsource`
comparing the gradient of the increment at the origin with the rank-one packet term; from it they
build the new `ParentFrame` over the transverse data of `N`. This is the frame transfer of Claim 2
of Proposition 4.1 (§4.6 of the paper).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.6 and Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.SmoothState

open Set InnerProductSpace ContinuousLinearMap Euler.TransverseFrameCoordinates
  Euler.TransversePacketProvider Euler.PacketSourceGeometry Euler.SpatialCutoffs
  Euler.PeriodicProfile
open scoped ContDiff

variable {A N : Parent} (S : SmoothState A) (T : SmoothState N) (hTime : N.T = A.T)

/-- The difference `u_T - u_S` of the Eulerian velocities of the two states. -/
@[expose] def velocityIncrement (t : ℝ) (x : ℝ^3) : ℝ^3 :=
  T.evolution.velocity (t,x)-S.evolution.velocity (t,x)

include hTime in
/-- The velocity increment is smooth in space at every time. -/
private theorem velocityIncrement_smooth (t : Icc (0 : ℝ) N.T) :
    ContDiff ℝ ∞ (S.velocityIncrement T t) := by
  let ta : Icc (0 : ℝ) A.T := ⟨t,by simpa only [hTime] using t.property⟩
  exact (T.evolution.velocity_smooth t).sub (S.evolution.velocity_smooth ta)

/-- The velocity of `N` along its particles is the velocity of `S` plus the increment, both
evaluated at the particle position. -/
theorem next_velocity (t : Icc (0 : ℝ) N.T) (x : ℝ^3) :
    N.velocity.field t x=S.evolution.velocity (t,N.position t x)+
      S.velocityIncrement T t (N.position t x) := by
  rw [T.evolution.velocity_match]
  unfold velocityIncrement
  module

/-- The normalized inverse particle map fixes the origin. -/
theorem normalized_inverse_zero (t : Icc (0 : ℝ) A.T) :
    S.evolution.inverse.normalized t 0=0 := by
  simp only [ParticleInverse.normalized,Parent.packetInverse,
    projIcc_of_mem A.T_pos.le t.property,smul_zero,S.evolution.inverse.field_zero S.odd t]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (mNext : ℝ^3) (hmNext : ‖mNext‖ = 1) (JNext : V ≃ₗᵢ[ℝ] referencePlane mNext)
  (supportNext : Set ℝ^3) (hSupportNext : IsCompact supportNext)
  (τ : ℝ) (hτ : 0 ≤ τ) (CM CH K error : ℝ)
  (hCM : 0 ≤ CM) (hK : 1 ≤ K) (he : 0 ≤ error)
  (hMK : CM ≤ K) (hHK : CM ^ 2 + CH ≤ K ^ 2)
  (hM : ∀ t ∈ Icc τ N.T, ‖A.centerStrain t‖ ≤ CM)
  (hH : ∀ t ∈ Icc τ N.T, ‖A.centerCurvature t‖ ≤ CH)
  (δ : ℝ) (hδ : 0 < δ) (α k : ℝ)

/-- The new frame over `N` on the forward branch, built from the packet expansion bound
`hsource`. -/
@[expose] def forwardRenewal (ξ : U) (hξ : ξ ≠ 0)
    (hsource : ∀ t : Icc (0 : ℝ) A.T, τ ≤ (t : ℝ) →
      ‖fderiv ℝ (S.velocityIncrement T t) 0-
        (α*deriv (profile δ) (k*⟪m,S.evolution.inverse.normalized t 0⟫_ℝ)) •
          rankOne ℝ (Euler.PacketForwardFactorization.canonicalVelocity
            (A.transverseData m hm J support hSupport) ξ t (S.evolution.inverse.normalized t 0))
            ((A.transverseData m hm J support hSupport).normal.field t
              (S.evolution.inverse.normalized t 0))‖ ≤ error) :
    ParentFrame (N.transverseData mNext hmNext JNext supportNext hSupportNext) τ :=
  A.forwardGeometryFrame m hm J support hSupport N hTime
    (fun t x ↦ S.evolution.velocity (t,x)) (S.velocityIncrement T)
    (fun t x ↦ (S.evolution.velocity_smooth t).differentiable (by simp) x)
    (fun t x ↦ by exact (S.velocityIncrement_smooth T hTime t).differentiable (by simp) x)
    S.evolution.velocity_match (S.next_velocity T) S.odd T.odd
    mNext hmNext JNext supportNext hSupportNext τ hτ CM CH K error hCM hK he hMK hHK hM hH
    S.evolution.inverse.normalized S.normalized_inverse_zero δ hδ α k ξ hξ hsource

/-- The new frame over `N` on the joined branch, where the packet velocity is the
history-dependent canonical velocity. -/
@[expose] def joinedRenewal (s : ℝ) (hs : 0 < s) (hsT : s < A.T)
    (H : HistoryData ((A.transverseData m hm J support hSupport).initial s hs hsT.le))
    (ξ : U) (hξ : ξ ≠ 0) (hcut : tsupport innerCutoff ⊆ support)
    (hsource : ∀ t : Icc (0 : ℝ) A.T, τ ≤ (t : ℝ) →
      ‖fderiv ℝ (S.velocityIncrement T t) 0-
        (α*deriv (profile δ) (k*⟪m,S.evolution.inverse.normalized t 0⟫_ℝ)) •
          rankOne ℝ (Euler.PacketPrimaryFactorization.canonicalVelocity s hs hsT H ξ hcut t
            (S.evolution.inverse.normalized t 0))
            ((A.transverseData m hm J support hSupport).normal.field t
              (S.evolution.inverse.normalized t 0))‖ ≤ error) :
    ParentFrame (N.transverseData mNext hmNext JNext supportNext hSupportNext) τ :=
  A.joinedGeometryFrame m hm J support hSupport N hTime
    (fun t x ↦ S.evolution.velocity (t,x)) (S.velocityIncrement T)
    (fun t x ↦ (S.evolution.velocity_smooth t).differentiable (by simp) x)
    (fun t x ↦ by exact (S.velocityIncrement_smooth T hTime t).differentiable (by simp) x)
    S.evolution.velocity_match (S.next_velocity T) S.odd T.odd
    mNext hmNext JNext supportNext hSupportNext τ hτ CM CH K error hCM hK he hMK hHK hM hH
    S.evolution.inverse.normalized S.normalized_inverse_zero δ hδ α k s hs hsT H ξ hξ hcut hsource

end Euler.ParentPacketFrames.SmoothState
