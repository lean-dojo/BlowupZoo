/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Base.Euler.Guards
import Euler.Construction.Parent.Packets.Geometry.StrainEvolution

/-!
# The first pressure numerator for the base parent

For a parent with label data, take the transverse data built from a unit normal `m`, a frame `R` of
the plane orthogonal to `m`, and a compact support set. If the initial strain satisfies
`⟨m, M(x) R ξ⟩ = 1` at a point, then the numerator `⟨n(t,x), M(t,x) v(t,x)⟩` of the first pressure
sign stays at least `1/2` on `[0,T]`, as long as `coefficientCost K·T ≤ 1/2` and
`firstSignRate·T ≤ 1/2`. Here `n` is the evolving normal and `v` the uncut transverse velocity; both
are constructed from their time equations, and only the initial values enter as hypotheses. This is
the lower bound `m·M_B v ≥ 1/2` of the first packet in §5.6 of the paper.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.2 and 16.3.
-/

public section

noncomputable section

namespace Euler.BaseGuards

open Set InnerProductSpace ContinuousLinearMap Euler.ParentPacketFrames
  Euler.TransverseFrameCoordinates Euler.PacketFirstPressureSign

variable {G : Parent} (L : LabelData G)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S)

omit [CompleteSpace U] in
/-- At time zero the evolving normal equals `m`. -/
theorem source_normal_initial (x : ℝ^3) :
    (G.transverseData m hm R S hS).normal.field G.zeroTime x=m := by
  change (G.inverse.field G.zeroTime x).adjoint m=m
  have hi : G.inverse.field G.zeroTime x=ContinuousLinearMap.id ℝ ℝ^3 := by
    apply ContinuousLinearMap.ext
    exact G.inverse_initial x
  rw [hi,adjoint_id,id_apply]

omit [CompleteSpace U] in
/-- At time zero the evolving frame equals the reference frame `R`. -/
theorem source_frame_initial (ξ : U) (x : ℝ^3) :
    (G.transverseData m hm R S hS).frame.field G.zeroTime x ξ=(R ξ : ℝ^3) := by
  change G.frame.field G.zeroTime x (R ξ : ℝ^3)=_
  rw [G.frame_initial,id_apply]

/-- The first pressure numerator stays at least `1/2` on `[0,T]` when it equals `1` at time zero
and the two short-time conditions hold. -/
theorem source_numerator_pos (ξ : U) (hξ : ‖ξ‖ = 1) (x : ℝ^3)
    (h0 : ⟪m, G.initialStrain.field x (R ξ : ℝ^3)⟫_ℝ = 1)
    (hshort : coefficientCost L.K * G.T ≤ 1 / 2)
    (hsmall : firstSignRate (coefficientCost L.K) (coefficientCost L.K) * G.T ≤ 1 / 2)
    (t : Icc (0 : ℝ) G.T) :
    1/2 ≤ ⟪(G.transverseData m hm R S hS).normal.field t x,
      G.strain.field t x (Euler.PacketForwardFactorization.uncutVelocity
        (G.transverseData m hm R S hS) ξ t x)⟫_ℝ := by
  apply uncut_numerator_pos (G.transverseData m hm R S hS) ξ x
    (fun s ↦ G.curvature.field s x) (coefficientCost L.K) (coefficientCost L.K)
    (coefficientCost_nonneg L.K) (coefficientCost_nonneg L.K)
    (fun s ↦ strain_norm L s x) (fun s ↦ curvature_norm L s x)
    (fun s ↦ G.strain_within s x) _ _ _ hshort hsmall t
  · change ‖(G.transverseData m hm R S hS).normal.field G.zeroTime x‖=1
    rw [source_normal_initial m hm R S hS]
    exact hm
  · change ‖(G.transverseData m hm R S hS).frame.field G.zeroTime x ξ‖=1
    rw [source_frame_initial m hm R S hS]
    exact (R.norm_map ξ).trans hξ
  · change ⟪(G.transverseData m hm R S hS).normal.field G.zeroTime x,
      G.strain.field G.zeroTime x ((G.transverseData m hm R S hS).frame.field G.zeroTime x ξ)⟫_ℝ=1
    rw [source_normal_initial m hm R S hS,source_frame_initial m hm R S hS]
    rw [G.strain_apply,comp_apply,G.inverse_initial]
    exact h0

end Euler.BaseGuards
