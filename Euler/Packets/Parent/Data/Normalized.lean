/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Smooth.ImplicitLift

public import Euler.Packets.Parent.Data.Lagrangian
public import Euler.Packets.Child.Physical.PacketMatch
import Euler.Analysis.Smooth.TimeField.Paths.SecondJoint

/-!
# Normalized parent coordinates

The packet works in coordinates rescaled by the parent scale ℓ: `packetPosition (t, x)` is
`ℓ⁻¹ X(t, ℓx)`, the parent particle map read in the normalized labels `y = a/ℓ` of §2.4 of the
paper. This map is `C²` jointly in time and space on the open time interval; its derivative is the
parent velocity in the time direction and the frame in the spatial directions. The time-lifted maps
`packetLift` and `packetInverseLift` add the time coordinate, and the inverse lift is `C²` because
it inverts the `C²` map `packetLift`, whose derivative is invertible.

## Implementation notes

The four `private local instance` declarations pin the normed structures on `ℝ^3` and `ℝ × ℝ^3`
so that elaboration of the joint derivatives stays fast.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 2.4.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.Parent

open Set Filter ContinuousLinearMap Euler.SmoothBanachFlow
open scoped ContDiff Topology

variable (A : Euler.ParentPacketFrames.Parent)

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance
private local instance : NormedAddCommGroup (ℝ × ℝ^3) := inferInstance
private local instance : NormedSpace ℝ (ℝ × ℝ^3) := inferInstance

/-- The parent particle map in normalized coordinates, `(t, x) ↦ ℓ⁻¹ X(t, ℓx)`. -/
@[expose] def packetPosition (q : ℝ × ℝ^3) : ℝ^3 :=
  A.ell⁻¹ • A.realPosition q.1 (A.ell • q.2)

/-- On the closed time interval, `packetPosition` is the rescaled parent position. -/
@[simp] theorem packetPosition_apply (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.packetPosition (t,x)=A.ell⁻¹ • A.position t (A.ell • x) := by
  rw [packetPosition,A.realPosition_apply]

/-- The parent particle map, extended to all real times, is jointly `C²` at interior times. -/
private theorem realPosition_contDiffAt_two (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : ℝ^3) :
    ContDiffAt ℝ 2 (Function.uncurry A.realPosition) (t,x) :=
  contDiffAt_snd.add
    (SmoothTimeField.realField_contDiffAt_two A.T A.T_pos.le
      A.displacement A.velocity A.acceleration A.displacement_time A.velocity_time t ht x)

/-- The normalized particle map is jointly `C²` at interior times. -/
theorem packetPosition_contDiffAt_two (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : ℝ^3) :
    ContDiffAt ℝ 2 A.packetPosition (t,x) :=
  ((A.realPosition_contDiffAt_two t ht (A.ell • x)).comp (t,x)
    (contDiffAt_fst.prodMk (contDiffAt_snd.const_smul A.ell))).const_smul A.ell⁻¹

/-- Joint derivative of the parent particle map: the velocity in the time direction and
`1 + D(displacement)` in the spatial directions. -/
private theorem realPosition_hasFDerivAt (t : Icc (0 : ℝ) A.T) (ht : (t : ℝ) ∈ Ioo 0 A.T)
    (x : ℝ^3) :
    HasFDerivAt (Function.uncurry A.realPosition)
      ((toSpanSingleton ℝ (A.velocity.field t x)).coprod
        (ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ (A.displacement.field t : ℝ^3 → ℝ^3) x))
          (t,x) := by
  have h := hasFDerivAt_snd.add
    (SmoothTimeField.realField_hasFDerivAt A.T A.T_pos.le
      A.displacement A.velocity A.displacement_time t ht x)
  have he : snd ℝ ℝ ℝ^3 + SmoothTimeField.jointDerivative A.T A.T_pos.le
        A.displacement A.velocity t x =
      (toSpanSingleton ℝ (A.velocity.field t x)).coprod
        (ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ (A.displacement.field t : ℝ^3 → ℝ^3) x) := by
    apply ContinuousLinearMap.ext
    intro v
    change v.2+(v.1 • A.velocity.realField A.T A.T_pos.le t x+
      A.displacement.derivative.realField A.T A.T_pos.le t x v.2) =
      v.1 • A.velocity.field t x+(v.2+fderiv ℝ (A.displacement.field t : ℝ^3 → ℝ^3) x v.2)
    rw [SmoothTimeField.realField_apply,SmoothTimeField.realField_apply]
    change v.2+(v.1 • A.velocity.field t x+A.displacement.derivativeField t x v.2) = _
    rw [A.displacement.derivativeField_eq]
    abel
  rw [he] at h
  exact h

/-- The joint derivative of `packetPosition`: rescaled velocity in time, the frame in space. -/
def packetPositionDerivative (t : Icc (0 : ℝ) A.T) (x : ℝ^3) : (ℝ × ℝ^3) →L[ℝ] ℝ^3 :=
  (toSpanSingleton ℝ (A.ell⁻¹ • A.velocity.field t (A.ell • x))).coprod (A.frame.field t x)

/-- `packetPosition` has joint derivative `packetPositionDerivative` at interior times. -/
private theorem packetPosition_hasFDerivAt (t : Icc (0 : ℝ) A.T) (ht : (t : ℝ) ∈ Ioo 0 A.T)
    (x : ℝ^3) :
    HasFDerivAt A.packetPosition (A.packetPositionDerivative t x) (t,x) := by
  let L : (ℝ × ℝ^3) →L[ℝ] (ℝ × ℝ^3) :=
    (fst ℝ ℝ ℝ^3).prod ((A.ell • ContinuousLinearMap.id ℝ ℝ^3).comp (snd ℝ ℝ ℝ^3))
  let J : (ℝ × ℝ^3) →L[ℝ] ℝ^3 :=
    (toSpanSingleton ℝ (A.velocity.field t (A.ell • x))).coprod
      (ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ (A.displacement.field t : ℝ^3 → ℝ^3) (A.ell • x))
  have hp : HasFDerivAt (Function.uncurry A.realPosition) J (L (t,x)) :=
    A.realPosition_hasFDerivAt t ht (A.ell • x)
  have h := (hp.comp ((t : ℝ),x) L.hasFDerivAt).const_smul A.ell⁻¹
  have he : A.ell⁻¹ • J.comp L = A.packetPositionDerivative t x := by
    apply ContinuousLinearMap.ext
    intro v
    change A.ell⁻¹ • (v.1 • A.velocity.field t (A.ell • x)+
      (ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ (A.displacement.field t : ℝ^3 → ℝ^3) (A.ell • x))
        (A.ell • v.2)) = v.1 • (A.ell⁻¹ • A.velocity.field t (A.ell • x))+A.frame.field t x v.2
    rw [smul_add]
    apply congrArg₂ (fun a b : ℝ^3 ↦ a+b)
    · exact smul_comm A.ell⁻¹ v.1 _
    · rw [map_smul,smul_smul,inv_mul_cancel₀ A.ell_pos.ne',one_smul,A.frame_apply]
  rw [he] at h
  exact h

/-- The spatial derivative of `packetPosition` at a fixed time is the frame. -/
theorem packetPosition_spatial (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    HasFDerivAt (fun y ↦ A.packetPosition (t,y)) (A.frame.field t x) x := by
  have h := ((A.position_hasFDerivAt t (A.ell • x)).comp x
    (A.ell • ContinuousLinearMap.id ℝ ℝ^3).hasFDerivAt).const_smul A.ell⁻¹
  have he : A.ell⁻¹ •
      (ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ (A.displacement.field t : ℝ^3 → ℝ^3)
        (A.ell • x)).comp
        (A.ell • ContinuousLinearMap.id ℝ ℝ^3) = A.frame.field t x := by
    apply ContinuousLinearMap.ext
    intro v
    change A.ell⁻¹ •
      (ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ (A.displacement.field t : ℝ^3 → ℝ^3) (A.ell • x))
        (A.ell • v)=A.frame.field t x v
    rw [map_smul,smul_smul,inv_mul_cancel₀ A.ell_pos.ne',one_smul,A.frame_apply]
  rw [he] at h
  have hf : (fun y ↦ A.packetPosition (t,y)) = (fun y ↦ A.ell⁻¹ • A.position t (A.ell • y)) :=
    funext (A.packetPosition_apply t)
  rw [hf]
  exact h

/-- At interior times the frame is the spatial part of the joint derivative of `packetPosition`. -/
private theorem packetPosition_frame (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : ℝ^3) :
    A.frame.realField A.T A.T_pos.le t x =
      (fderiv ℝ A.packetPosition (t,x)).comp (inr ℝ ℝ ℝ^3) := by
  rw [(A.packetPosition_hasFDerivAt ⟨t,ht.1.le,ht.2.le⟩ ht x).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp only [packetPositionDerivative, comp_apply, inr_apply, coprod_apply, toSpanSingleton_apply,
      zero_smul, zero_add]
  simp only [SmoothTimeField.realField,Euler.VolterraConvolution.extendPath,
    projIcc_of_mem A.T_pos.le ⟨ht.1.le,ht.2.le⟩]

/-- The identity `packetPosition_frame` holds on a neighbourhood of every interior point. -/
theorem packetPosition_frame_eventually (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : ℝ^3) :
    (fun q : ℝ × ℝ^3 ↦ A.frame.realField A.T A.T_pos.le q.1 q.2) =ᶠ[𝓝 (t,x)]
      fun q ↦ (fderiv ℝ A.packetPosition q).comp (inr ℝ ℝ ℝ^3) := by
  filter_upwards [(continuous_fst.tendsto (t,x)).eventually (Ioo_mem_nhds ht.1 ht.2)] with q hq
  exact A.packetPosition_frame q.1 hq q.2

/-- The time derivative of `packetPosition` is the rescaled parent velocity. -/
theorem packetPosition_time (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : ℝ^3) :
    fderiv ℝ A.packetPosition (t,x) (1,0) =
      A.ell⁻¹ • A.velocity.field ⟨t,ht.1.le,ht.2.le⟩ (A.ell • x) := by
  rw [(A.packetPosition_hasFDerivAt ⟨t,ht.1.le,ht.2.le⟩ ht x).fderiv]
  simp only [packetPositionDerivative,coprod_apply,toSpanSingleton_apply,one_smul,map_zero,add_zero]

/-- `packetInverse Y` is a left inverse of `packetPosition` when `Y` inverts the parent map on
the left. -/
theorem packetInverse_left (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hYX : ∀ t x, Y t (A.position t x) = x) (q : ℝ × ℝ^3) :
    A.packetInverse Y (q.1,A.packetPosition q)=q.2 := by
  change A.ell⁻¹ • Y (projIcc 0 A.T A.T_pos.le q.1)
    (A.ell • (A.ell⁻¹ • A.position (projIcc 0 A.T A.T_pos.le q.1) (A.ell • q.2)))=q.2
  rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul,hYX,
    smul_smul,inv_mul_cancel₀ A.ell_pos.ne',one_smul]

/-- `packetInverse Y` is a right inverse of `packetPosition` when `Y` inverts the parent map on
the right. -/
theorem packetInverse_right (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hXY : ∀ t x, A.position t (Y t x) = x) (q : ℝ × ℝ^3) :
    A.packetPosition (q.1,A.packetInverse Y q)=q.2 := by
  change A.ell⁻¹ • A.position (projIcc 0 A.T A.T_pos.le q.1)
    (A.ell • (A.ell⁻¹ • Y (projIcc 0 A.T A.T_pos.le q.1) (A.ell • q.2)))=q.2
  rw [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul,hXY,
    smul_smul,inv_mul_cancel₀ A.ell_pos.ne',one_smul]

/-- `packetInverse Y` is jointly continuous when `Y` is. -/
theorem packetInverse_joint_continuous (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hY : Continuous (Function.uncurry Y)) : Continuous (A.packetInverse Y) :=
  (hY.comp
    (((show Continuous (projIcc 0 A.T A.T_pos.le) from continuous_projIcc).comp
        continuous_fst).prodMk
    (continuous_snd.const_smul A.ell))).const_smul A.ell⁻¹

/-- The frame at `(t, x)` as a continuous linear equivalence, with the inverse frame as inverse. -/
def frameEquiv (t : Icc (0 : ℝ) A.T) (x : ℝ^3) : ℝ^3 ≃L[ℝ] ℝ^3 :=
  ContinuousLinearEquiv.ofContinuousLinearMap (A.frame.field t x) (A.inverse.field t x)
    (ContinuousLinearMap.ext (A.inverse_right t x)) (ContinuousLinearMap.ext (A.inverse_left t x))

/-- The time-lifted normalized particle map `(t, x) ↦ (t, packetPosition (t, x))`. -/
def packetLift (q : ℝ × ℝ^3) : ℝ × ℝ^3 := (q.1,A.packetPosition q)
/-- The time-lifted inverse `(t, x) ↦ (t, packetInverse Y (t, x))`. -/
@[expose] def packetInverseLift (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3) (q : ℝ × ℝ^3) : ℝ × ℝ^3 :=
  (q.1,A.packetInverse Y q)

/-- The derivative of `packetLift` is the invertible time-lift of the frame and the velocity. -/
private theorem packetLift_hasFDerivAt (t : Icc (0 : ℝ) A.T) (ht : (t : ℝ) ∈ Ioo 0 A.T) (x : ℝ^3) :
    HasFDerivAt A.packetLift
      (timeLiftEquiv (A.frameEquiv t x)
        (A.ell⁻¹ • A.velocity.field t (A.ell • x))).toContinuousLinearMap
      (t,x) := by
  have h := hasFDerivAt_fst.prodMk (A.packetPosition_hasFDerivAt t ht x)
  have he : (fst ℝ ℝ ℝ^3).prod (A.packetPositionDerivative t x) =
      (timeLiftEquiv (A.frameEquiv t x)
          (A.ell⁻¹ • A.velocity.field t (A.ell • x))).toContinuousLinearMap := by rfl
  rw [he] at h
  exact h

/-- The time-lifted inverse is `C²` at interior times, because it inverts `packetLift`, whose
derivative is invertible there. -/
theorem packetInverseLift_contDiffAt_two (Y : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hXY : ∀ t x, A.position t (Y t x) = x)
    (hY : Continuous (Function.uncurry Y))
    (t : ℝ) (ht : t ∈ Ioo 0 A.T) (x : ℝ^3) :
    ContDiffAt ℝ 2 (A.packetInverseLift Y) (t,x) := by
  let y := A.packetInverse Y (t,x)
  apply Euler.SmoothImplicitLift.contDiffAt_of_identity
    (A.packetInverseLift Y) A.packetLift id (t,x) 2 (by norm_num)
    ((continuous_fst.prodMk (A.packetInverse_joint_continuous Y hY)).continuousAt)
    (contDiffAt_fst.prodMk (A.packetPosition_contDiffAt_two t ht y))
    contDiff_id.contDiffAt
    (timeLiftEquiv (A.frameEquiv ⟨t,ht.1.le,ht.2.le⟩ y)
      (A.ell⁻¹ • A.velocity.field ⟨t,ht.1.le,ht.2.le⟩ (A.ell • y)))
  · exact A.packetLift_hasFDerivAt ⟨t,ht.1.le,ht.2.le⟩ ht y
  · intro q
    change (q.1,A.packetPosition (q.1,A.packetInverse Y q))=q
    apply Prod.ext
    · rfl
    · exact A.packetInverse_right Y hXY q

end Euler.ParentPacketFrames.Parent
