/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cutoffs.Spatial
public import Euler.Construction.Base.Packet.Setup
public import Euler.Construction.Parent.Geometry.StateGeometry
import Euler.Construction.Parent.Evolution.LowBounds

/-!
# Initial frame parameters of the first packet

At time zero the first packet sees the base strain `linear β`, the normal `e₀` and the velocity
`e₁`. With `e₀ × e₁ = e₂`, the normalized coupling of `linear β` is `1` and the normalized tilt is
`β`. Any parent frame built from these initial values therefore has `a = 1`, `σ = √β` and prescribed
shear. This is the identity `a = 1`, `β = x₀⁻²` at the activation time `t_{J−1} = 0` in §5.6 of the
paper.

## Main results

* `first_basis_cross`: the cross product `e₀ × e₁ = e₂`
* `first_normalizedCoupling`: the normalized coupling of `linear β` in the frame `(e₀, e₁)` is `1`
* `first_normalizedTilt`: the normalized tilt of `linear β` in the frame `(e₀, e₁)` is `β`
* `packetBase_centerStrain_initial`: the initial center strain of the restricted base parent is
  `linear β`
* `packetBase_sourceNormal_initial`: the initial source normal is `e₀`
* `packetBase_sourceVelocity_initial`: the initial source velocity is `e₁`
* `first_frame_parameters`: a parent frame with the initial strain, normal and velocity of the first
  packet and child shear `hchild` has `a = 1`, `σ = √β` and shear `hchild`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.2 and 16.3.
-/

public section

noncomputable section

namespace Euler.BaseDatum

open Set InnerProductSpace ContinuousLinearMap Euler.ParentPacketFrames Euler.PacketSupport
  Euler.BaseGuards Euler.PacketMovingFrame Euler.PacketNormalizedPrimary Euler.PacketCrossProduct
  Euler.PacketSourceGeometry

/-- The cross product `e₀ × e₁ = e₂`. -/
private theorem first_basis_cross :
    cross firstNormal (EuclideanSpace.single 1 1)=EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [cross,firstNormal,cross_apply]

/-- The normalized coupling of `linear β` in the frame `(e₀, e₁)` is `1`. -/
private theorem first_normalizedCoupling (β : ℝ) :
    normalizedCoupling (linear β) firstNormal (EuclideanSpace.single 1 1)=1 := by
  simp [normalizedCoupling,unit,firstNormal,linear_q,EuclideanSpace.inner_single_left,
    PiLp.add_apply,PiLp.smul_apply]

/-- The normalized tilt of `linear β` in the frame `(e₀, e₁)` is `β`. -/
private theorem first_normalizedTilt (β : ℝ) :
    normalizedTilt (linear β) firstNormal (EuclideanSpace.single 1 1)=β := by
  rw [normalizedTilt,first_normalizedCoupling]
  have hp : unit firstNormal=firstNormal := by rw [unit,firstNormal_unit,inv_one,one_smul]
  have hq : unit (EuclideanSpace.single 1 1 : ℝ^3)=EuclideanSpace.single 1 1 := by simp [unit]
  rw [hp,hq,first_basis_cross,linear_q]
  simp [EuclideanSpace.inner_single_left,PiLp.add_apply,PiLp.smul_apply]

variable (β : ℝ) (hβ : |β| ≤ 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
  (T : ℝ) (hT : 0 < T) (hTB : T ≤ initialTime)

/-- The initial center strain of the restricted base parent is `linear β`. -/
private theorem packetBase_centerStrain_initial :
    (packetBaseParent β hβ ell hell hell1 T hT hTB).centerStrain 0=linear β := by
  let A := packetBaseParent β hβ ell hell hell1 T hT hTB
  let S := packetBaseState β hβ ell hell hell1 T hT hTB
  change A.centerStrain 0=linear β
  have h0 : (0 : ℝ^3) ∈ support := subset_tsupport _ (by
    simp [Function.mem_support,Euler.SpatialCutoffs.innerCutoff_zero])
  calc
    _ = A.strain.field A.zeroTime 0 := by
      change A.strain.field (projIcc 0 A.T A.T_pos.le 0) 0=A.strain.field A.zeroTime 0
      rw [projIcc_of_mem A.T_pos.le (show (0 : ℝ) ∈ Icc 0 A.T from ⟨le_rfl,A.T_pos.le⟩)]
      rfl
    _ = A.initialStrain.field 0 := by
      rw [S.evolution.strain_origin S.odd,S.evolution.initialStrain_eq,smul_zero]
      rfl
    _ = linear β := packetBase_initialStrain β hβ ell hell hell1 T hT hTB 0 h0

/-- The initial source normal is `e₀`. -/
private theorem packetBase_sourceNormal_initial :
    (packetBaseParent β hβ ell hell hell1 T hT hTB).sourceNormal firstNormal 0=firstNormal := by
  let A := packetBaseParent β hβ ell hell hell1 T hT hTB
  calc
    _ = (A.transverseData firstNormal firstNormal_unit firstFrame support compact).normal.field
        A.zeroTime 0 :=
            (A.source_normal_eq firstNormal firstNormal_unit firstFrame support compact
                A.zeroTime).symm
    _ = _ := source_normal_initial firstNormal firstNormal_unit firstFrame support compact 0

/-- The initial source velocity is `e₁`. -/
private theorem packetBase_sourceVelocity_initial :
    (packetBaseParent β hβ ell hell hell1 T hT hTB).sourceVelocity
      firstNormal firstNormal_unit firstFrame support compact firstCoordinate
        0=EuclideanSpace.single 1 1 := by
  change Euler.PacketForwardFactorization.uncutVelocity
    ((packetBaseParent β hβ ell hell hell1 T hT hTB).transverseData
      firstNormal firstNormal_unit firstFrame support compact) firstCoordinate 0 0=_
  rw [Euler.PacketForwardFactorization.uncutVelocity_initial]
  exact (source_frame_initial (G := packetBaseParent β hβ ell hell hell1 T hT hTB)
    firstNormal firstNormal_unit firstFrame support compact firstCoordinate 0).trans
        firstCoordinate_map

/-- A parent frame with the initial strain, normal and velocity of the first packet and child
shear `hchild` has `a = 1`, `σ = √β` and shear `hchild`. -/
theorem first_frame_parameters {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {D : Euler.TransversePacketProvider.Data U} (P : ParentFrame D 0) (hchild : ℝ)
    (hB : P.B 0 = (packetBaseParent β hβ ell hell hell1 T hT hTB).centerStrain 0)
    (hm : P.m 0 = (packetBaseParent β hβ ell hell hell1 T hT hTB).sourceNormal firstNormal 0)
    (hv : P.v 0 = (packetBaseParent β hβ ell hell hell1 T hT hTB).sourceVelocity
      firstNormal firstNormal_unit firstFrame support compact firstCoordinate 0)
    (hc : P.c = hchild) : P.a=1 ∧ P.sigma=Real.sqrt β ∧ P.shear=hchild := by
  have hB' := hB.trans (packetBase_centerStrain_initial β hβ ell hell hell1 T hT hTB)
  have hm' := hm.trans (packetBase_sourceNormal_initial β hβ ell hell hell1 T hT hTB)
  have hv' := hv.trans (packetBase_sourceVelocity_initial β hβ ell hell hell1 T hT hTB)
  refine ⟨?_,?_,?_⟩
  · rw [ParentFrame.a,hB',hm',hv',first_normalizedCoupling]
  · rw [ParentFrame.sigma,hB',hm',hv',first_normalizedTilt]
  · rw [ParentFrame.shear,primaryShear,hc,hm',hv',firstNormal_unit]
    simp

end Euler.BaseDatum
