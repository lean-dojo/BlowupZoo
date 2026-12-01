/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Budgets.Term
public import Euler.Packets.Source.Coefficients.Operators
public import Euler.Transverse.Packets.Budgets.Normal

/-!
# Coefficient budget of the source packet

The packet recursion of §3.5 uses Gevrey bounds (3.1) on three coefficients: the inverse deformation
`F⁻¹`, the strain `M` and the transported normal `m = F⁻ᵀm₀` of (3.7). The coefficient budget comes
from the bounds on `F⁻¹` and `M` in the normal budget. The normal is controlled by the `F⁻¹` bound
with the same radius and amplitude, so it needs no separate hypothesis. The budget does not depend
on the transverse solver.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.Gevrey Euler.TransverseBoundedFrame
open scoped ContDiff BoundedContinuousFunction

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Euler.TransversePacketProvider.Data U} (S : Euler.TransversePacketProvider.Solver P D)
  (hT : M.T = D.T)

/-- The coefficient budget of the source packet at the radius and amplitude of the normal budget
`NB`. Only the Gevrey bounds on `F⁻¹` and `M` are used; the normal bound follows from the `F⁻¹`
bound with no loss in radius or amplitude. -/
@[expose] def sourceCoefficientBudget {R : ℝ} (NB : Euler.TransversePacketJoin.NormalBudget D 6 R) :
    CoefficientBudget (sourceCoefficientData M S hT) where
  Rc := NB.Rc
  amplitude := NB.C
  Rc_nonneg := NB.Rc_nonneg
  amplitude_nonneg := NB.C_nonneg
  inverse_bound n a := by
    apply Coefficient.changeTime_translation_bound
    exact D.FInv.norm_iteratedFDeriv_translation_le n (NB.C*majorant NB.Rc 0 n)
      (mul_nonneg NB.C_nonneg (majorant_nonneg NB.Rc NB.Rc_nonneg 0 n)) (NB.inverse_bound n) a
  strain_bound n a := by
    apply Coefficient.changeTime_translation_bound
    exact D.M.norm_iteratedFDeriv_translation_le n (NB.C*majorant NB.Rc 0 n)
      (mul_nonneg NB.C_nonneg (majorant_nonneg NB.Rc NB.Rc_nonneg 0 n)) (NB.strain_bound n) a
  normal_bound n a := by
    apply Coefficient.changeTime_translation_bound
    exact D.normal.norm_iteratedFDeriv_translation_le n (NB.C*majorant NB.Rc 0 n)
      (mul_nonneg NB.C_nonneg (majorant_nonneg NB.Rc NB.Rc_nonneg 0 n))
      (fun t x ↦ normalCoefficient_derivative_bound D.m₀ D.FInv D.m₀_unit n
        (NB.C*majorant NB.Rc 0 n) (NB.inverse_bound n) t x) a

end Euler.PacketCylinderField
