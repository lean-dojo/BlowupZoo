/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Base.Packet.FrameValues

public import Euler.Construction.Base.FirstPacket.Evolution

/-!
# The initial frame of the first child

For a first-packet choice, forward renewal over the base state gives the parent frame at activation
time `0` that the first normal stage inherits. Its parameters are `a = 1`, `σ = √β` and shear
`hchild`, as in §5.6 of the paper. Its growth constant is `1 + initialCoefficientCost` and its error
is `k^{−1/4}`.

## Main definitions

* `initialFrame`: the parent frame of the first child at time zero, obtained by forward renewal over
  the base state

## Main results

* `initialFrame_parameters`: the initial frame has `a = 1`, `σ = √β` and shear `hchild`
* `initialFrame_costs`: the initial frame has growth constant `1 + initialCoefficientCost` and error
  `k^{−1/4}`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.2 and 16.3.
-/

public section

noncomputable section

namespace Euler.BaseDatum.FirstPacketChoice

open Set InnerProductSpace Euler.ParentPacketFrames Euler.PacketSupport Euler.PacketSourceFrequency
  Euler.PacketSourceGeometry Euler.TransverseFrameCoordinates

variable {β : ℝ} {hβ : |β| ≤ 1} {ell : ℝ} {hell : 0 < ell} {hell1 : ell ≤ 1}
  {T : ℝ} {hT : 0 < T} {hTB : T ≤ initialTime}
  {δ : ℝ} {hδ : 0 < δ} {hchild k : ℝ} {hk : UniversalFrequency k}
  {nextEll : ℝ} {hnext : 0 < nextEll} {hnext1 : nextEll ≤ 1}
  (F : FirstPacketChoice β hβ ell hell hell1 T hT hTB δ hδ hchild k hk nextEll hnext hnext1)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S)

/-- The parent frame of the first child at time zero, obtained by forward renewal over the base
state. -/
@[expose] def initialFrame : ParentFrame (F.parent.transverseData m hm R S hS) 0 := by
  let B := packetBaseState β hβ ell hell hell1 T hT hTB
  have h0 := initialCoefficientCost_nonneg
  exact B.forwardRenewal F.state rfl firstNormal firstNormal_unit firstFrame support compact
    m hm R S hS 0 le_rfl initialCoefficientCost initialCoefficientCost (1+initialCoefficientCost)
    (k^(-(1/4 : ℝ))) h0 (le_add_of_nonneg_right h0) (Real.rpow_nonneg hk.pos.le _)
    (le_add_of_nonneg_left zero_le_one) (by nlinarith only [h0])
    (fun t _ ↦ packetBase_strain_bound β hβ ell hell hell1 T hT hTB (projIcc 0 T hT.le t) 0)
    (fun t _ ↦ packetBase_curvature_bound β hβ ell hell hell1 T hT hTB (projIcc 0 T hT.le t) 0)
    δ hδ (δ*hchild) k firstCoordinate
    (by intro h; have he := firstCoordinate_norm; rw [h,norm_zero] at he; norm_num at he)
    (fun t _ ↦ F.center_error t)

/-- The initial frame has `a = 1`, `σ = √β` and shear `hchild`. -/
theorem initialFrame_parameters :
    (F.initialFrame m hm R S hS).a=1 ∧
    (F.initialFrame m hm R S hS).sigma=Real.sqrt β ∧
    (F.initialFrame m hm R S hS).shear=hchild := by
  apply first_frame_parameters β hβ ell hell hell1 T hT hTB (F.initialFrame m hm R S hS) hchild
  · rfl
  · rfl
  · rfl
  · change (δ*hchild)/δ=hchild
    field_simp

/-- The initial frame has growth constant `1 + initialCoefficientCost` and error `k^{−1/4}`. -/
theorem initialFrame_costs :
    (F.initialFrame m hm R S hS).G=1+initialCoefficientCost ∧
    (F.initialFrame m hm R S hS).error=k^(-(1/4 : ℝ)) := ⟨rfl,rfl⟩

end Euler.BaseDatum.FirstPacketChoice
