/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Packets.Physical.Frame

/-!
# Primary center terms

At the origin the gradient of the new velocity increment is compared with a rank-one primary term
`α ψ'_δ(k⟨m, Y 0⟩) v ⊗ n`. Since the normalized inverse `Y` fixes the origin, this term equals
`(α/δ) sourceVelocity ⊗ sourceNormal`, the leading gradient increment (4.14) of the paper. On the
forward branch the transverse coordinate `η` is prescribed; on the joined branch it is the label
coordinate of the stationary history at time zero, and `joined_initialCoordinate_ne_zero` shows it
is nonzero. `forwardGeometryFrame` and `joinedGeometryFrame` then feed the resulting bound into
`geometryFrameOfPhysicalUpdate` to build the next parent frame.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2.1 and 3.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.TransverseFrameCoordinates Euler.PacketSourceGeometry Euler.PeriodicProfile
open scoped ContDiff

namespace Parent

variable (G : Parent)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S)

/-- On the forward branch the primary term at the origin is
`(α/δ) sourceVelocity η ⊗ sourceNormal`. -/
private theorem forward_primary_center_term (η : U) (δ : ℝ) (hδ : 0 < δ) (α k : ℝ)
    (t : Icc (0 : ℝ) G.T) (Y : ℝ^3 → ℝ^3) (hY : Y 0 = 0) :
    (α*deriv (profile δ) (k*⟪m,Y 0⟫_ℝ)) •
      rankOne ℝ (Euler.PacketForwardFactorization.canonicalVelocity
        (G.transverseData m hm R S hS) η t (Y 0))
        ((G.transverseData m hm R S hS).normal.field t (Y 0)) =
      (α/δ) • rankOne ℝ (G.sourceVelocity m hm R S hS η t) (G.sourceNormal m t) := by
  rw [hY]
  simp only [inner_zero_right,mul_zero,profile_deriv_zero δ hδ,
    Euler.PacketForwardFactorization.canonicalVelocity,innerCutoff_zero,one_smul,div_eq_mul_inv]
  rw [G.source_normal_eq m hm R S hS]
  rfl

/-- On the joined branch the primary term at the origin is `(α/δ) sourceVelocity ⊗ sourceNormal`,
with the history label coordinate at time zero as transverse coordinate. -/
private theorem joined_primary_center_term
    (s : ℝ) (hs : 0 < s) (hsT : s < G.T)
    (B : HistoryData ((G.transverseData m hm R S hS).initial s hs hsT.le))
    (ξ : U) (hcut : tsupport innerCutoff ⊆ S)
    (δ : ℝ) (hδ : 0 < δ) (α k : ℝ)
    (t : Icc (0 : ℝ) G.T) (Y : ℝ^3 → ℝ^3) (hY : Y 0 = 0) :
    (α*deriv (profile δ) (k*⟪m,Y 0⟫_ℝ)) •
      rankOne ℝ (Euler.PacketPrimaryFactorization.canonicalVelocity s hs hsT B ξ hcut t (Y 0))
        ((G.transverseData m hm R S hS).normal.field t (Y 0)) =
      (α/δ) • rankOne ℝ
        (G.sourceVelocity m hm R S hS (B.coefficients.labelCoordinate 0 ξ ⟨0,le_rfl,hs.le⟩) t)
        (G.sourceNormal m t) := by
  rw [hY]
  simp only [inner_zero_right,mul_zero,profile_deriv_zero δ hδ,div_eq_mul_inv]
  erw [Euler.PacketPrimaryFactorization.canonicalVelocity_eq_cutoff_uncut,
    innerCutoff_zero,one_smul,G.source_normal_eq m hm R S hS,
    G.joined_sourceVelocity m hm R S hS]

variable (N : Parent) (hTime : N.T = G.T)
  (u w : ℝ → ℝ^3 → ℝ^3)
  (hu : ∀ (t : Icc (0 : ℝ) G.T) x, DifferentiableAt ℝ (u t) x)
  (hw : ∀ (t : Icc (0 : ℝ) N.T) x, DifferentiableAt ℝ (w t) x)
  (hGvelocity : ∀ t x, G.velocity.field t x = u t (G.position t x))
  (hNvelocity : ∀ t x, N.velocity.field t x = u t (N.position t x) + w t (N.position t x))
  (hGodd : ∀ t, Function.Odd (G.displacement.field t : ℝ^3 → ℝ^3))
  (hNodd : ∀ t, Function.Odd (N.displacement.field t : ℝ^3 → ℝ^3))
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (mNew : ℝ^3) (hmNew : ‖mNew‖ = 1) (RNew : V ≃ₗᵢ[ℝ] referencePlane mNew)
  (SNew : Set ℝ^3) (hSNew : IsCompact SNew)
  (τ : ℝ) (hτ : 0 ≤ τ)
  (CM CH K error : ℝ) (hCM : 0 ≤ CM) (hK : 1 ≤ K) (he : 0 ≤ error)
  (hMK : CM ≤ K) (hHK : CM ^ 2 + CH ≤ K ^ 2)
  (hM : ∀ t ∈ Icc τ N.T, ‖G.centerStrain t‖ ≤ CM)
  (hH : ∀ t ∈ Icc τ N.T, ‖G.centerCurvature t‖ ≤ CH)
  (Y : Icc (0 : ℝ) G.T → ℝ^3 → ℝ^3) (hY : ∀ t, Y t 0 = 0)
  (δ : ℝ) (hδ : 0 < δ) (α k : ℝ)

/-- The next parent frame over `N` on the forward branch, from the bound `hsource` on the
gradient of the velocity increment at the origin. -/
@[expose] def forwardGeometryFrame (η : U) (hη : η ≠ 0)
    (hsource : ∀ t : Icc (0 : ℝ) G.T, τ ≤ (t : ℝ) →
      ‖fderiv ℝ (w t) 0-(α*deriv (profile δ) (k*⟪m,Y t 0⟫_ℝ)) •
        rankOne ℝ (Euler.PacketForwardFactorization.canonicalVelocity
          (G.transverseData m hm R S hS) η t (Y t 0))
          ((G.transverseData m hm R S hS).normal.field t (Y t 0))‖ ≤ error) :
    ParentFrame (N.transverseData mNew hmNew RNew SNew hSNew) τ := by
  exact G.geometryFrameOfPhysicalUpdate N hTime u w hu hw hGvelocity hNvelocity hGodd hNodd
    m hm R S hS mNew hmNew RNew SNew hSNew τ hτ η hη (α/δ) CM CH K error
    hCM hK he hMK hHK hM hH (by
      intro t ht
      have htG : t ∈ Icc (0 : ℝ) G.T := ⟨hτ.trans ht.1,by simpa only [hTime] using ht.2⟩
      have h := hsource ⟨t,htG⟩ ht.1
      rw [G.forward_primary_center_term m hm R S hS η δ hδ α k ⟨t,htG⟩ (Y ⟨t,htG⟩) (hY _)] at h
      exact h)

/-- The next parent frame over `N` on the joined branch, from the bound `hsource` with the
history-dependent canonical velocity. -/
@[expose] def joinedGeometryFrame
    (s : ℝ) (hs : 0 < s) (hsT : s < G.T)
    (B : HistoryData ((G.transverseData m hm R S hS).initial s hs hsT.le))
    (ξ : U) (hξ : ξ ≠ 0) (hcut : tsupport innerCutoff ⊆ S)
    (hsource : ∀ t : Icc (0 : ℝ) G.T, τ ≤ (t : ℝ) →
      ‖fderiv ℝ (w t) 0-(α*deriv (profile δ) (k*⟪m,Y t 0⟫_ℝ)) •
        rankOne ℝ (Euler.PacketPrimaryFactorization.canonicalVelocity s hs hsT B ξ hcut t (Y t 0))
          ((G.transverseData m hm R S hS).normal.field t (Y t 0))‖ ≤ error) :
    ParentFrame (N.transverseData mNew hmNew RNew SNew hSNew) τ := by
  exact G.geometryFrameOfPhysicalUpdate N hTime u w hu hw hGvelocity hNvelocity hGodd hNodd
    m hm R S hS mNew hmNew RNew SNew hSNew τ hτ
    (B.coefficients.labelCoordinate 0 ξ ⟨0,le_rfl,hs.le⟩)
    (G.joined_initialCoordinate_ne_zero m hm R S hS s hs hsT B ξ hξ) (α/δ) CM CH K error
    hCM hK he hMK hHK hM hH (by
      intro t ht
      have htG : t ∈ Icc (0 : ℝ) G.T := ⟨hτ.trans ht.1,by simpa only [hTime] using ht.2⟩
      have h := hsource ⟨t,htG⟩ ht.1
      rw [G.joined_primary_center_term m hm R S hS s hs hsT B ξ hcut δ hδ α k
        ⟨t,htG⟩ (Y ⟨t,htG⟩) (hY _)] at h
      exact h)

end Parent
end Euler.ParentPacketFrames
