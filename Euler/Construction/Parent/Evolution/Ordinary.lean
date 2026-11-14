/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Energy.PressureCancellation

public import Euler.Construction.Parent.Evolution.Sobolev.Basic
public import Euler.LocalTheory.Evolution.Difference

/-!
# The parent evolution as an ordinary Sobolev evolution

The H³ stability estimate is stated for an `EulerOrdinarySobolev.Evolution`, a continuous path of
solenoidal L² fields with a gradient pressure force and a pointwise time law. The Sobolev data of a
parent evolution give such an evolution. The divergence of the velocity vanishes on the open
interval by hypothesis; membership in the solenoidal subspace at the endpoints follows because that
subspace is closed and the L² path is continuous.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.4 and 6.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 17.1 and 19.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.SobolevData

open Set MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal
  EulerOrdinarySobolev
open scoped ContDiff Gradient

variable {A : Parent} {E : Euler.ParentPacketFrames.Evolution A} (S : SobolevData E)

/-- At every time of `[0,T]`, endpoints included, the L² velocity lies in the solenoidal
subspace. -/
theorem velocity_solenoidal (t : Icc (0 : ℝ) A.T) : (S.velocity t).toLp ∈ solenoidalSpace := by
  let f : ℝ → EulerMeanSolenoidal.L2 := fun r ↦ (S.velocity (projIcc 0 A.T A.T_pos.le r)).toLp
  have hc : Continuous f := (continuous_toLp S.velocity (S.velocity_continuous 0)).comp
    continuous_projIcc
  have hclosed : IsClosed (solenoidalSpace : Set EulerMeanSolenoidal.L2) :=
    gradientSpace.isClosed_orthogonal
  have hi : Ioo (0 : ℝ) A.T ⊆ f ⁻¹' (solenoidalSpace : Set EulerMeanSolenoidal.L2) := by
    intro r hr
    change (S.velocity (projIcc 0 A.T A.T_pos.le r)).toLp ∈ solenoidalSpace
    rw [projIcc_of_mem A.T_pos.le ⟨hr.1.le,hr.2.le⟩]
    apply smooth_mem_solenoidal _ (S.velocity _).smooth (S.velocity _).memLp
    intro x
    have he : (S.velocity ⟨r,hr.1.le,hr.2.le⟩).field=(fun y ↦ E.velocity (r,y)) :=
      funext (fun y ↦ (S.velocity_match ⟨r,hr.1.le,hr.2.le⟩ y).symm)
    rw [he]
    exact E.divergence_zero r hr x
  have hh := closure_minimal hi (hclosed.preimage hc)
  have ht : (t : ℝ) ∈ closure (Ioo (0 : ℝ) A.T) := by
    rw [closure_Ioo A.T_pos.ne]
    exact t.property
  have hm := hh ht
  change (S.velocity (projIcc 0 A.T A.T_pos.le (t : ℝ))).toLp ∈ solenoidalSpace at hm
  simpa only [projIcc_of_mem A.T_pos.le t.property] using hm

/-- The Sobolev data of a parent evolution, viewed as an ordinary Sobolev Euler evolution:
velocity, pressure force, continuity, solenoidality, the gradient form of the force and the
time law. -/
@[expose] def ordinaryEvolution : EulerOrdinarySobolev.Evolution A.T A.T_pos.le where
  velocity := S.velocity
  pressureForce := S.force
  velocity_continuous := S.velocity_continuous
  pressure_continuous := S.force_continuous
  solenoidal := S.velocity_solenoidal
  gradient t := by
    have hg : ∀ x, (S.force t).field x=∇ (fun y ↦ E.pressure (t,y)) x :=
      fun x ↦ ((E.pressure_gradient t x).trans (S.force_match t x)).symm
    exact gradient_mem (S.force t) _
      (potential_smooth (S.force t) _ (E.pressure_differentiable t) hg) hg
  time_law := Euler.SmoothEvolution.pointwise_time_derivative_of_classical A.T A.T_pos.le
    S.velocity S.force E.velocity E.pressure S.velocity_match
    (fun t x ↦ (E.pressure_gradient t x).trans (S.force_match t x))
    E.velocity_differentiable E.momentum_zero

end Euler.ParentPacketFrames.SobolevData
