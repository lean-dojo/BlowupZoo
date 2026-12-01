/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Calculus.Inverse.MapJetContinuity
public import Euler.Packets.Flow.Inverse.Gevrey

/-!
# Joint spatial-jet continuity for the prescribed inverse parent flow

A smooth time field carries continuous spatial jets, so its jets are jointly
continuous in time and space. Applied to the inverse deformation `F⁻¹`, together
with the inverse identity `X t (Y t x) = x`, this makes every spatial jet of the
inverse flow `Y` jointly continuous, which is the continuity Sobolev transport
needs.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace SmoothTimeField



/-- The spatial jet of order `n` of a smooth time field is jointly
continuous in time and space. -/
private theorem jet_joint_continuous {K V : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : SmoothTimeField K ℝ^3 V) (n : ℕ) :
    Continuous (fun p : K × ℝ^3 ↦
      iteratedFDeriv ℝ n (A.field p.1 : ℝ^3 → V) p.2) := by
  have heq : (fun p : K × ℝ^3 ↦
      iteratedFDeriv ℝ n (A.field p.1 : ℝ^3 → V) p.2) =
      fun p ↦ A.jet n p.1 p.2 := by
    funext p
    exact (A.jet_eq n p.1 p.2).symm
  rw [heq]
  fun_prop

end SmoothTimeField

namespace Euler.PacketInverseFlowGevrey

open Set Euler.GevreyComposition

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)
  (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hY : ∀ t, Differentiable ℝ (Y t))
  (hXY : ∀ t x, X t (Y t x) = x)
  (hYjoint : Continuous (Function.uncurry Y))

include hX hY hXY hYjoint in
/-- Every spatial jet of the inverse flow is jointly continuous in time and space, given a jointly
continuous inverse `Y` of a flow `X` with derivative `F`. -/
theorem inverseFlow_jet_continuous (n : ℕ) :
    Continuous (fun p : Icc (0 : ℝ) D.T × ℝ^3 ↦
      iteratedFDeriv ℝ n (Y p.1) p.2) := by
  exact continuous_iteratedFDeriv_of_fderiv_eq_comp Y
    (fun t ↦ (D.FInv.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3)) hYjoint hY
    D.FInv.smooth D.FInv.jet_joint_continuous
    (inverseFlow_fderiv D X Y hX hY hXY) n

end Euler.PacketInverseFlowGevrey
