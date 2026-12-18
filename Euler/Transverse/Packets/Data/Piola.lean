/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Corrector.Operator
public import Euler.Packets.Potential.ConstructedPiola

/-!
# Piola equivalences from the deformation data

The deformation and its given inverse define the continuous linear equivalences used by the
Piola packet construction.

## Main definitions

* `Euler.TransversePacketProvider.Data.deformationEquiv`: the deformation as a continuous linear
  equivalence.

## Main results

* `Euler.TransversePacketProvider.Data.deformationEquiv_normal`: its Piola normal is the moving
  normal.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.Data

open Set Euler.PacketConstructedPiola

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Data U)

/-- The deformation at `(t, x)` as a continuous linear equivalence. -/
@[expose] def deformationEquiv (t : Icc (0 : ℝ) D.T) (x : ℝ^3) : ℝ^3 ≃L[ℝ] ℝ^3 :=
  .ofContinuousLinearMap (D.F.field t x) (D.FInv.field t x)
    (ContinuousLinearMap.ext (D.inverse_right t x)) (ContinuousLinearMap.ext (D.inverse_left t x))

/-- The underlying map of `deformationEquiv` is the deformation. -/
@[simp] theorem deformationEquiv_coe (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (D.deformationEquiv t x).toContinuousLinearMap = D.F.field t x := by rfl

/-- The inverse of `deformationEquiv` is the given inverse deformation. -/
@[simp] theorem deformationEquiv_symm_coe (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (D.deformationEquiv t x).symm.toContinuousLinearMap = D.FInv.field t x := by rfl

/-- The Piola normal of `deformationEquiv` is the moving normal. -/
@[simp] theorem deformationEquiv_normal (t : Icc (0 : ℝ) D.T) :
    Euler.PacketConstructedPiola.normal (D.deformationEquiv t) D.m₀ = D.normal.field t := by rfl

/-- The reference normal `m₀` is nonzero. -/
theorem initialNormal_ne_zero : D.m₀ ≠ 0 := by
  intro h
  have hn := D.m₀_unit
  rw [h,norm_zero] at hn
  exact zero_ne_one hn

end Euler.TransversePacketProvider.Data
