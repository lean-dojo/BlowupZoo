/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import Euler.Packets.Parent.Data.PhysicalCoefficients
public import Euler.Packets.Physical.Fields.EulerTransform

/-!
# Particle acceleration from the Euler equation

A parent stores a particle map `X(t,a) = a + displacement(t,a)` together with its velocity and
acceleration as smooth time fields. If the stored velocity is the pullback `u(t, X(t,a))` of an
Eulerian velocity `u` that solves the momentum equation with pressure `p`, then the stored
acceleration is `-∇p(t, X(t,a))`. This is the Lagrangian form `X_tt = -∇p ∘ X` of the Euler
equation, which lets the particle-map bound (3.15) of the paper control the pressure gradient. The
identity is first proved on the open interval, where the momentum equation holds, and then
extended to both endpoints by continuity once `∇p` is given by a jointly continuous force field.

## Main definitions

* `Euler.ParentPacketFrames.Parent.realPosition`: the particle map for all real times.

## Main results

* `Euler.ParentPacketFrames.Parent.position_time`: the time derivative of the particle map is the
  stored velocity.
* `Euler.ParentPacketFrames.Parent.acceleration_eq_neg_gradient`: at interior times the stored
  acceleration is `-∇p(t, X(t,x))`.
* `Euler.ParentPacketFrames.Parent.acceleration_physical_of_euler`: the same identity on all of
  `[0,T]`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.Parent

open Set Filter
open scoped Topology Gradient

variable (A : Euler.ParentPacketFrames.Parent)

/-- The particle map `x ↦ x + displacement(t,x)` for all real `t`, using the extension of the
displacement off `[0,T]`. -/
@[expose] def realPosition (t : ℝ) (x : ℝ^3) : ℝ^3 :=
  x+A.displacement.realField A.T A.T_pos.le t x

/-- On `[0,T]` the extended particle map agrees with `A.position`. -/
@[simp] theorem realPosition_apply (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.realPosition t x=A.position t x := by
  simp only [realPosition,SmoothTimeField.realField_apply,position]

/-- The extended particle map is jointly continuous in `(t,x)`. -/
private theorem realPosition_joint_continuous : Continuous (Function.uncurry A.realPosition) :=
  continuous_snd.add (A.displacement.realField_joint_continuous A.T A.T_pos.le)

/-- The time derivative of `t ↦ X(t,x)` within `[0,T]` is the stored particle velocity. -/
private theorem position_time (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    HasDerivWithinAt (fun s ↦ A.realPosition s x) (A.velocity.field t x) (Icc (0 : ℝ) A.T) t :=
  (A.displacement_time t x).const_add x

/-- At interior times, if the stored velocity is `u(t, X(t,x))`, `u` is differentiable and the
Euler momentum residual of `(u,p)` vanishes, then the stored acceleration equals
`-∇p(t, X(t,x))`. -/
private theorem acceleration_eq_neg_gradient
    (u : ℝ × ℝ^3 → ℝ^3) (p : ℝ × ℝ^3 → ℝ)
    (hvelocity : ∀ (t : Icc (0 : ℝ) A.T) x, A.velocity.field t x = u (t, A.position t x))
    (hdiff : ∀ t ∈ Ioo 0 A.T, ∀ x, DifferentiableAt ℝ u (t, x))
    (heuler : ∀ t ∈ Ioo 0 A.T, ∀ x, Euler.Lagrangian.momentumResidual u p (t, x) = 0)
    (t : Icc (0 : ℝ) A.T) (ht : (t : ℝ) ∈ Ioo 0 A.T) (x : ℝ^3) :
    A.acceleration.field t x= -∇ (fun y ↦ p (t,y)) (A.position t x) := by
  have hp := (A.position_time t x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hi := (hasDerivAt_id (t : ℝ)).prodMk hp
  have ho : HasFDerivAt u (fderiv ℝ u (t,A.position t x)) (id (t : ℝ),A.realPosition t x) := by
    simpa only [id_eq,A.realPosition_apply] using (hdiff t ht (A.position t x)).hasFDerivAt
  have hc := ho.comp_hasDerivAt (t : ℝ) hi
  have hc' : HasDerivAt (fun s ↦ u (s,A.realPosition s x))
      (fderiv ℝ u (t,A.position t x) (1,A.velocity.field t x)) t := by
    simpa only [Function.comp_def,id_eq,A.realPosition_apply] using hc
  have he : (fun s ↦ u (s,A.realPosition s x)) =ᶠ[𝓝 (t : ℝ)]
      (fun s ↦ A.velocity.realField A.T A.T_pos.le s x) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hm := hvelocity ⟨s,hs.1.le,hs.2.le⟩ x
    simpa only [realPosition,SmoothTimeField.realField,Euler.VolterraConvolution.extendPath,
      projIcc_of_mem A.T_pos.le ⟨hs.1.le,hs.2.le⟩,position] using hm.symm
  have hv := ((A.velocity_time t x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq he
  have ha := hv.unique hc'
  have hh := heuler t ht (A.position t x)
  change fderiv ℝ u (t,A.position t x) (1,u (t,A.position t x)) +
    ∇ (fun y ↦ p (t,y)) (A.position t x)=0 at hh
  rw [← hvelocity t x,← ha] at hh
  exact eq_neg_of_add_eq_zero_left hh

/-- Under the hypotheses of `acceleration_eq_neg_gradient`, and if `∇p(t,·)` equals a jointly
continuous `force t`, then the stored acceleration equals `-force t (X(t,x))` at every time
of `[0,T]`, endpoints included. -/
theorem acceleration_physical_of_euler
    (u : ℝ × ℝ^3 → ℝ^3) (p : ℝ × ℝ^3 → ℝ)
    (force : Icc (0 : ℝ) A.T → ℝ^3 → ℝ^3)
    (hforce : Continuous (Function.uncurry force))
    (hgradient : ∀ (t : Icc (0 : ℝ) A.T) x, ∇ (fun y ↦ p (t, y)) x = force t x)
    (hvelocity : ∀ (t : Icc (0 : ℝ) A.T) x, A.velocity.field t x = u (t, A.position t x))
    (hdiff : ∀ t ∈ Ioo 0 A.T, ∀ x, DifferentiableAt ℝ u (t, x))
    (heuler : ∀ t ∈ Ioo 0 A.T, ∀ x, Euler.Lagrangian.momentumResidual u p (t, x) = 0)
    (t : Icc (0 : ℝ) A.T) (x : ℝ^3) :
    A.acceleration.field t x= -force t (A.position t x) := by
  let f : ℝ → ℝ^3 := fun s ↦ A.acceleration.realField A.T A.T_pos.le s x
  let g : ℝ → ℝ^3 := fun s ↦ -force (projIcc 0 A.T A.T_pos.le s) (A.realPosition s x)
  have hf : Continuous f :=
    (A.acceleration.realField_joint_continuous A.T A.T_pos.le).comp
      (continuous_id.prodMk continuous_const)
  have hg : Continuous g :=
    (hforce.comp ((show Continuous (projIcc 0 A.T A.T_pos.le) from continuous_projIcc).prodMk
      (A.realPosition_joint_continuous.comp (continuous_id.prodMk continuous_const)))).neg
  have he : EqOn f g (Ioo 0 A.T) := by
    intro s hs
    have hh := A.acceleration_eq_neg_gradient u p hvelocity hdiff heuler ⟨s,hs.1.le,hs.2.le⟩ hs x
    rw [hgradient] at hh
    simpa only [f,g,realPosition,SmoothTimeField.realField,Euler.VolterraConvolution.extendPath,
      projIcc_of_mem A.T_pos.le ⟨hs.1.le,hs.2.le⟩,position] using hh
  have htc : (t : ℝ) ∈ closure (Ioo (0 : ℝ) A.T) := by
    rw [closure_Ioo A.T_pos.ne]
    exact t.property
  have hh := he.closure hf hg htc
  simpa only [f,g,SmoothTimeField.realField_apply,A.realPosition_apply,
    projIcc_of_mem A.T_pos.le t.property] using hh

end Euler.ParentPacketFrames.Parent
