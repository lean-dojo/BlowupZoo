/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Small.Residual
import Euler.Packets.Field.Geometry.ParityAlgebra
import Euler.Packets.Cylinder.Parity.Jet

/-!
# Parity of a small static correction

Odd static data give the parity hypotheses of the correction: the constant metric and zero
coefficients are even, and the approximation is odd. The convection residual is odd, which is proved
from its derivative formula.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.6 and 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5, 10 and 16.1.
-/

public section

noncomputable section

namespace Euler.SmallCorrection

open Set ContinuousLinearMap Euler.PacketCylinderField Euler.PacketProfileRecursion
  Euler.CorrectionAssembly

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}
  (G : Field P T raw) (hodd : JointOdd T raw)

include G hodd in
/-- The convection residual of an odd field is odd. -/
private theorem residual_odd (ε : ℝ) :
    JointOdd T (fun z ↦ fderiv ℝ (fun y ↦ (ε • raw) (z.1,y)) z.2 ((ε • raw) z,0)) := by
  have hs := hodd.smul ε
  intro t x θ
  change (fderiv ℝ (fun y ↦ (ε • raw) (t,y)) (-x,-θ)) ((ε • raw) (t,(-x,-θ)),0) =
    -((fderiv ℝ (fun y ↦ (ε • raw) (t,y)) (x,θ)) ((ε • raw) (t,(x,θ)),0))
  rw [(G.smul ε).raw_fderiv_even_of_odd hs t x θ,hs t x θ]
  have he : (-(ε • raw) (t,(x,θ)),(0 : ℝ)) = -((ε • raw) (t,(x,θ)),(0 : ℝ)) := by simp
  rw [he,map_neg]

include hodd in
/-- The parity data of a small static correction with odd datum. -/
theorem parityData (ε : ℝ) : ParityData P (input G ε) where
  metric _ _ := rfl
  linear _ _ := rfl
  quadratic _ _ _ := by
    change (0 : ℝ^3 →L[ℝ] ℝ^3)= -0
    simp only [neg_zero]
  approximation t := by
    have h := ((G.smul ε).reflectionOdd_of_raw (hodd.smul ε)) t
    change -Euler.CylinderFieldReflection.reflection P ((G.smul ε).path t)=(G.smul ε).path t
    rw [h,neg_neg]
  residual t := by
    have h := ((residual G ε).reflectionOdd_of_raw (residual_odd G hodd ε)) t
    change -Euler.CylinderFieldReflection.reflection P ((residual G ε).path t)=(residual G ε).path t
    rw [h,neg_neg]

end Euler.SmallCorrection
