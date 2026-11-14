/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Continuous.InverseDerivative
public import Euler.Packets.Flow.Inverse.Continuity

/-!
# Regularity of a continuous inverse flow

The inverse parent flow is assumed only jointly continuous. The inverse
function theorem, with the prescribed Jacobian `F` and its inverse `F⁻¹`,
then makes it differentiable with derivative `F⁻¹` along the flow. Smooth
spatial slices and jointly continuous spatial jets follow from
`Flow/Inverse/Gevrey` and `Flow/Inverse/Continuity`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

open scoped ContDiff

namespace Euler.PacketInverseFlowGevrey

open Set Euler.ContinuousInverseDerivative

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)
  (X Y : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3)
  (hX : ∀ t x, HasFDerivAt (X t) (D.F.field t x) x)
  (hXY : ∀ t x, X t (Y t x) = x)
  (hY : Continuous (Function.uncurry Y))

include hX hXY hY in
/-- A jointly continuous right inverse of the parent flow has derivative
`F⁻¹` along itself. -/
theorem continuousInverse_hasFDerivAt (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    HasFDerivAt (Y t) (D.FInv.field t (Y t x)) x :=
  hasFDerivAt_inverse (X t) (Y t) x (D.F.field t (Y t x)) (D.FInv.field t (Y t x))
    (hY.uncurry_left t).continuousAt (hX t (Y t x))
    (Filter.Eventually.of_forall (hXY t)) (D.inverse_left t (Y t x))

include hX hXY hY in
/-- A jointly continuous inverse flow is differentiable at each time. -/
theorem continuousInverse_differentiable (t : Icc (0 : ℝ) D.T) :
    Differentiable ℝ (Y t) :=
  fun x ↦ (continuousInverse_hasFDerivAt D X Y hX hXY hY t x).differentiableAt

include hX hXY hY in
/-- A jointly continuous inverse flow is smooth at each time. -/
theorem continuousInverse_contDiff (t : Icc (0 : ℝ) D.T) : ContDiff ℝ ∞ (Y t) :=
  inverseFlow_contDiff D X Y hX (continuousInverse_differentiable D X Y hX hXY hY) hXY t

include hX hXY hY in
/-- The spatial jets of a jointly continuous inverse flow are jointly
continuous in time and space. -/
theorem continuousInverse_jet_continuous (n : ℕ) :
    Continuous (fun p : Icc (0 : ℝ) D.T × ℝ^3 ↦
      iteratedFDeriv ℝ n (Y p.1) p.2) :=
  inverseFlow_jet_continuous D X Y hX
    (continuousInverse_differentiable D X Y hX hXY hY) hXY hY n

end Euler.PacketInverseFlowGevrey
