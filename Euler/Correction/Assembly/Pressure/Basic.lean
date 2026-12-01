/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Assembly.Common
import Euler.Correction.Restriction.Source

/-!
# The pressure of a finite correction family

The raw source and the signed coercive pressure of each finite correction restrict across adjacent
orders, by compatibility of the corrections. They define one common signed pressure in the closed
lifted gradient space, with strong jets of every order, and the common correction satisfies its
equation with this reconstructed pressure.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionAssembly

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.CorrectionOperators Euler.CorrectionLowerData
  Euler.CorrectionSourceRestriction Euler.AllOrderCorrectionData Euler.SobolevCoefficientPressure

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The continuous nonlinear raw source of each finite correction. -/
@[expose] def FiniteFamily.rawSourcePath (F : FiniteFamily period hT A) (q : ℕ) (hq : 6 ≤ q) :
    C(Icc (0 : ℝ) T, SobolevSpace period q) :=
  rawPath period hq (A.atOrder period q) (F.solution q hq)

/-- The signed coercive pressure of each finite correction. -/
@[expose] def FiniteFamily.signedPressurePath (F : FiniteFamily period hT A) (q : ℕ) (hq : 6 ≤ q) :
    C(Icc (0 : ℝ) T, SobolevSpace period q) :=
  pressurePath period hq (A.atOrder period q) (F.solution q hq)

/-- Compatibility of the corrections gives the restriction of the nonlinear sources. -/
private theorem FiniteFamily.rawSourcePath_truncate (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    truncateOperator period q (F.rawSourcePath period (q+1) (hq.trans (Nat.le_succ q)) t) =
      F.rawSourcePath period q hq t := by
  have h := truncate_rawSource period hq (A.atOrder period (q+1))
    (A.metric.jet q) (A.linear.jet q) (fun i ↦ (A.quadratic i).jet q)
    (A.metric.continuous q) (A.linear.continuous q) (fun i ↦ (A.quadratic i).continuous q)
    t (F.solution (q+1) (hq.trans (Nat.le_succ q)) t)
  rw [A.lower_atOrder period q] at h
  have he := congrArg (fun f ↦ f t) (F.compatible period C q hq)
  change truncateOperator period (q+1) (F.solution (q+1) (hq.trans (Nat.le_succ q)) t) =
    F.solution q hq t at he
  rw [he] at h
  exact h

/-- Adjacent nonlinear source realizations have the same L² value. -/
theorem FiniteFamily.rawSourcePath_value_succ (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.rawSourcePath period (q+1) (hq.trans (Nat.le_succ q)) t) =
      value period (F.rawSourcePath period q hq t) :=
  congrArg (value period (q := q)) (F.rawSourcePath_truncate period C q hq t)

/-- The signed coercive pressures agree at adjacent Sobolev orders. -/
private theorem FiniteFamily.signedPressurePath_value_succ (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.signedPressurePath period (q+1) (hq.trans (Nat.le_succ q)) t) =
      value period (F.signedPressurePath period q hq t) := by
  change -value period (pressureSobolevOperator period (A.metric.jet (q+1) t) A.κ A.direction
    A.coercivity A.coercivity_pos (A.metric_pos t)
    (F.rawSourcePath period (q+1) (hq.trans (Nat.le_succ q)) t)) =
      -value period (pressureSobolevOperator period (A.metric.jet q t) A.κ A.direction
        A.coercivity A.coercivity_pos (A.metric_pos t) (F.rawSourcePath period q hq t))
  rw [pressureSobolevOperator_value, pressureSobolevOperator_value,
        F.rawSourcePath_value_succ period C]

/-- Every finite signed pressure is a realization of the same base pressure. -/
private theorem FiniteFamily.signedPressurePath_value_base (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.signedPressurePath period q hq t) =
      value period (F.signedPressurePath period 6 le_rfl t) := by
  exact Nat.le_induction (motive := fun n hn ↦ value period (F.signedPressurePath period n hn t) =
      value period (F.signedPressurePath period 6 le_rfl t)) rfl
    (fun n hn ih ↦ (F.signedPressurePath_value_succ period C n hn t).trans ih) q hq

/-- The common signed correction pressure is a continuous L² path. -/
@[expose]
def FiniteFamily.commonPressure (F : FiniteFamily period hT A) : C(Icc (0 : ℝ) T, LiftL2 period) :=
  (valueOperator period 6).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (F.signedPressurePath period 6 le_rfl)

/-- Each finite pressure realizes the common signed pressure field. -/
theorem FiniteFamily.signedPressurePath_value_common (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.signedPressurePath period q hq t) = F.commonPressure period t :=
  F.signedPressurePath_value_base period C q hq t

/-- The common pressure lies in the closed lifted gradient space. -/
theorem FiniteFamily.commonPressure_gradient (F : FiniteFamily period hT A) (t : Icc (0 : ℝ) T) :
    F.commonPressure period t ∈ gradientSpace period A.κ A.direction :=
  (A.atOrder period 6).pressure_mem_gradient period le_rfl t (F.solution 6 le_rfl t)

/-- The common pressure has strong spatial jets of every order. -/
def FiniteFamily.pressureJet (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (n : ℕ)
    (t : Icc (0 : ℝ) T) : SpatialJet period standardDirection n (F.commonPressure period t) := by
  rw [← F.signedPressurePath_value_common period C (n+6) (by omega) t]
  exact Euler.H6Pressure.SpatialJet.restrict
    (toJet period (F.signedPressurePath period (n+6) (by omega) t)) n (by omega)

end Euler.CorrectionAssembly
