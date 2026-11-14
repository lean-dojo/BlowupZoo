/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Field.Algebra.Average

public import Euler.Packets.Cylinder.High.Mean
import Euler.Mean.Packets.CylinderFields
public import Euler.Mean.Packets.Data.Contract

/-!
# The mean step of the recursion

The mean forcing is passed to the source mean inverse (3.37), and the result returns as an
angle-independent field witness. With this mean the high forcing has zero angle mean.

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

open Set MeasureTheory Euler.PacketProfileRecursion

variable {P : ℝ} [Fact (0 < P)] (D : Euler.MeanPacketProvider.Data)
  {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- The mean forcing as an input of the source mean inverse. -/
def PrefixFields.meanForcing (F : PrefixFields P D.T p a) (C : CoefficientData P D.T O)
    (hp : 1 ≤ p) {corrector_t : VectorField} (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le
      (F.corrector (p - 1)
        (Nat.sub_lt (Nat.lt_of_succ_le hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P D.T (pressureGradient (a (p - 1)).highPressure)) :
    Euler.MeanPacketProvider.Forcing D (Euler.PacketProfileRecursion.meanForce O p a) := by
  simpa only [Euler.PacketProfileRecursion.meanForce, C.period_eq] using
    (F.knownForce C hp D.T_pos Ct hCt pressure).meanForcing D

/-- The solved mean as a field witness. -/
def PrefixFields.meanResultField (F : PrefixFields P D.T p a) (C : CoefficientData P D.T O)
    (hp : 1 ≤ p) {corrector_t : VectorField} (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le
      (F.corrector (p - 1)
        (Nat.sub_lt (Nat.lt_of_succ_le hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P D.T (pressureGradient (a (p - 1)).highPressure))
    (hmean : O.meanSolve = Euler.MeanPacketProvider.meanSolve D) :
    Field P D.T (meanResult O p a).1 :=
  (Euler.MeanPacketProvider.meanSolveCylinderField P D
      (Euler.PacketProfileRecursion.meanForce O p a)
    ⟨F.meanForcing D C hp Ct hCt pressure⟩).congr (fun _ _ _ ↦ by rw [meanResult, hmean])

/-- The solved mean is angle independent. -/
private theorem PrefixFields.meanResult_angleIndependent (F : PrefixFields P D.T p a)
    (C : CoefficientData P D.T O) (hp : 1 ≤ p) {corrector_t : VectorField}
    (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le (F.corrector (p - 1) (by omega)) Ct)
    (pressure : Field P D.T (pressureGradient (a (p - 1)).highPressure))
    (hmean : O.meanSolve = Euler.MeanPacketProvider.meanSolve D)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    (meanResult O p a).1 (t, (x, θ)) = (meanResult O p a).1 (t, (x, 0)) := by
  rw [meanResult, hmean]
  exact (Euler.MeanPacketProvider.meanSolve_angle_independent D
    (Euler.PacketProfileRecursion.meanForce O p a) ⟨F.meanForcing D C hp Ct hCt pressure⟩ t x θ 0).1

/-- The high forcing with the solved mean from the source mean inverse. -/
def PrefixFields.solvedHighForce (F : PrefixFields P D.T p a) (C : CoefficientData P D.T O)
    (hp : 2 ≤ p) {corrector_t : VectorField} (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le
      (F.corrector (p - 1)
        (Nat.sub_lt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P D.T (pressureGradient (a (p - 1)).highPressure))
    (hmean : O.meanSolve = Euler.MeanPacketProvider.meanSolve D) :
    Field P D.T (Euler.PacketProfileRecursion.highForce O p a) :=
  F.highForce C hp D.T_pos Ct hCt pressure
    (F.meanResultField D C (by omega) Ct hCt pressure hmean)

/-- The high forcing with the solved mean has zero angle mean. -/
theorem PrefixFields.solvedHighForce_mean_zero (F : PrefixFields P D.T p a)
    (C : CoefficientData P D.T O) (hp : 2 ≤ p) {corrector_t : VectorField}
    (Ct : Field P D.T corrector_t)
    (hCt : TimeDerivative D.T_pos.le
      (F.corrector (p - 1)
        (Nat.sub_lt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P D.T (pressureGradient (a (p - 1)).highPressure))
    (hmean : O.meanSolve = Euler.MeanPacketProvider.meanSolve D)
    (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    (∫ θ in (0 : ℝ)..P, Euler.PacketProfileRecursion.highForce O p a (t, (x, θ))) = 0 :=
  F.highForce_mean_zero C hp D.T_pos Ct hCt pressure
    (F.meanResultField D C (by omega) Ct hCt pressure hmean)
    (F.meanResult_angleIndependent D C (by omega) Ct hCt pressure hmean) t x

end Euler.PacketCylinderField
