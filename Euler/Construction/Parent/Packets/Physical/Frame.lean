/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Geometry.Packet.Frame

/-!
# Center expansion of the next parent

An old parent `G` and a new parent `N` on the same lifetime are compared through their velocity
laws: `N` moves by the velocity of `G` plus an update `w`. Odd displacements make both flow maps fix
the origin, so at the center the strain of `N` is the center strain of `G` plus the gradient of `w`
at zero. `geometryFrameOfPhysicalUpdate` feeds this center expansion, the form (4.3) of the paper,
to the parent frame factory. The remaining quantitative inputs are the center shear error of the
preceding packet and the low-order norm bounds of the old parent, as used by the geometric
induction.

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

open Set InnerProductSpace ContinuousLinearMap Euler.TransverseFrameCoordinates
  Euler.PacketSourceGeometry
open scoped ContDiff

namespace Parent

variable (G : Parent)

/-- An odd displacement makes the flow map fix the origin. -/
private theorem position_zero_of_odd
    (hodd : ∀ t, Function.Odd (G.displacement.field t : ℝ^3 → ℝ^3))
    (t : Icc (0 : ℝ) G.T) : G.position t 0=0 := by
  have hz : G.displacement.field t 0 = 0 := by
    ext i
    have h := congrArg (fun v : ℝ^3 ↦ v i) (hodd t 0)
    simp only [neg_zero] at h
    change (G.displacement.field t 0) i = -(G.displacement.field t 0) i at h
    change (G.displacement.field t 0) i = 0
    linarith
  simp only [position,hz,zero_add]

variable (N : Parent) (hTime : N.T = G.T)
  (u w : ℝ → ℝ^3 → ℝ^3)
  (hu : ∀ (t : Icc (0 : ℝ) G.T) x, DifferentiableAt ℝ (u t) x)
  (hw : ∀ (t : Icc (0 : ℝ) N.T) x, DifferentiableAt ℝ (w t) x)
  (hGvelocity : ∀ t x, G.velocity.field t x = u t (G.position t x))
  (hNvelocity : ∀ t x, N.velocity.field t x = u t (N.position t x) + w t (N.position t x))
  (hGodd : ∀ t, Function.Odd (G.displacement.field t : ℝ^3 → ℝ^3))
  (hNodd : ∀ t, Function.Odd (N.displacement.field t : ℝ^3 → ℝ^3))

include hTime hu hw hGvelocity hNvelocity hGodd hNodd

/-- At the center the new strain is the old center strain plus the gradient of the update. -/
theorem center_update_of_odd (t : Icc (0 : ℝ) N.T) :
    N.strain.field t 0 = G.centerStrain t+fderiv ℝ (w t) 0 := by
  let tg : Icc (0 : ℝ) G.T := ⟨t,by simpa only [hTime] using t.property⟩
  have hsum : ∀ (s : Icc (0 : ℝ) N.T) x, DifferentiableAt ℝ (fun y ↦ u s y+w s y) x := by
    intro s x
    exact (hu ⟨s,by simpa only [hTime] using s.property⟩ x).add (hw s x)
  have hn := N.strain_physical (fun s y ↦ u s y+w s y) hsum hNvelocity t 0
  rw [smul_zero,N.position_zero_of_odd hNodd] at hn
  have hg := G.strain_physical (fun s ↦ u s) hu hGvelocity tg 0
  rw [smul_zero,G.position_zero_of_odd hGodd] at hg
  have hb : G.centerStrain t=G.strain.field tg 0 := by
    change G.strain.realField G.T G.T_pos.le (tg : ℝ) 0 = G.strain.field tg 0
    exact G.strain.realField_apply G.T G.T_pos.le tg 0
  rw [hn,hb,hg]
  exact fderiv_fun_add (hu tg 0) (hw t 0)

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (mNew : ℝ^3) (hmNew : ‖mNew‖ = 1) (RNew : V ≃ₗᵢ[ℝ] referencePlane mNew)
  (SNew : Set ℝ^3) (hSNew : IsCompact SNew)

/-- A parent frame for the new parent from the physical velocity update. The source matrix split
is derived from the two velocity laws. -/
@[expose] def geometryFrameOfPhysicalUpdate (τ : ℝ) (hτ : 0 ≤ τ)
    (η : U) (hη : η ≠ 0) (c CM CH K error : ℝ)
    (hCM : 0 ≤ CM) (hK : 1 ≤ K) (he : 0 ≤ error)
    (hMK : CM ≤ K) (hHK : CM ^ 2 + CH ≤ K ^ 2)
    (hM : ∀ t ∈ Icc τ N.T, ‖G.centerStrain t‖ ≤ CM)
    (hH : ∀ t ∈ Icc τ N.T, ‖G.centerCurvature t‖ ≤ CH)
    (hpacket : ∀ t ∈ Icc τ N.T,
      ‖fderiv ℝ (w t) 0 - c • rankOne ℝ (G.sourceVelocity m hm R S hS η t) (G.sourceNormal m t)‖ ≤
        error) :
    ParentFrame (N.transverseData mNew hmNew RNew SNew hSNew) τ :=
  G.geometryFrameOfCenterExpansion m hm R S hS
    (N.transverseData mNew hmNew RNew SNew hSNew) hTime τ hτ η hη w c CM CH K error
    hCM hK he hMK hHK hM hH
    (G.center_update_of_odd N hTime u w hu hw hGvelocity hNvelocity hGodd hNodd) hpacket

end Parent
end Euler.ParentPacketFrames
