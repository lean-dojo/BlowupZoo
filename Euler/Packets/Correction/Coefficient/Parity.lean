/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Correction.SourceData
import Euler.Transverse.Packets.Parity

/-!
# Parity of the correction coefficients

The packet data are odd under `x ↦ -x`, and the deformation and its time derivative are even. The
metric and linear coefficients of the correction are therefore even. The quadratic coefficient,
which carries one derivative, is odd. This keeps the correction inside the odd class needed for
Proposition 3.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Proposition 3.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 13.1.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionCoefficients

open Set ContinuousLinearMap Euler.LiftedGradientSpace
open scoped ContDiff

/-- The derivative of an even function is odd. -/
private theorem fderiv_neg_of_even {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : ContDiff ℝ ∞ f)
    (he : ∀ x, f (-x) = f x) (x : E) : fderiv ℝ f (-x) = -fderiv ℝ f x := by
  have hfun : (fun y ↦ f (-y)) = f := funext he
  have hd := ((hf.differentiable (by simp) (-x)).hasFDerivAt).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).neg)
  have hh : fderiv ℝ f x = -fderiv ℝ f (-x) := by
    simpa only [Function.comp_def, hfun, comp_neg, comp_id] using hd.fderiv
  simpa only [neg_neg] using (congrArg Neg.neg hh).symm

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x)
  (hM : ∀ t x, D.M.field t (-x) = D.M.field t x)

include hF hM in
/-- The time derivative of the deformation is even. -/
private theorem frameTime_even (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    D.F₁.field t (-x) = D.F₁.field t x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [D.strain_equation, D.strain_equation, hM, hF]

variable (P : ℝ) [Fact (0 < P)]

include hF in
/-- The metric coefficient is even. -/
theorem metricTower_even (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ((metricTower D P).coefficient t).coefficient (-x) =
      ((metricTower D P).coefficient t).coefficient x := by
  simp only [metricTower_apply, Prod.fst_neg, D.inverse_even hF]

include hF hM in
/-- The linear coefficient is even. -/
theorem linearTower_even (t : Icc (0 : ℝ) D.T) (x : LiftDomain P) :
    ((linearTower D P).coefficient t).coefficient (-x) =
      ((linearTower D P).coefficient t).coefficient x := by
  simp only [linearTower_apply, Prod.fst_neg, D.inverse_even hF, frameTime_even D hF hM]

include hF in
/-- The quadratic coefficient is odd. -/
theorem quadraticTower_odd (κ : ℝ) (t : Icc (0 : ℝ) D.T) (i : Fin 3) (x : LiftDomain P) :
    ((quadraticTower D P κ i).coefficient t).coefficient (-x) =
      -((quadraticTower D P κ i).coefficient t).coefficient x := by
  rw [quadraticTower_apply, quadraticTower_apply]
  simp only [Prod.fst_neg, D.inverse_even hF,
    fderiv_neg_of_even (D.F.field t : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3) (D.F.smooth t) (hF t),
    neg_apply, comp_neg, smul_neg]

end Euler.PacketCorrectionCoefficients
