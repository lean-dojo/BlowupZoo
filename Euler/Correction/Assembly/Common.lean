/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Correction.Inviscid.Correction.Compatibility

public import Euler.Correction.Assembly.Data
import Euler.Analysis.Pressure.Representatives.SmoothRepresentative
public import Euler.Analysis.Sobolev.Embedding.JointEvaluation

/-!
# The common correction of a finite family

Inviscid uniqueness shows that adjacent members of a finite family agree after restriction. All of
them therefore represent one continuous L² path with zero initial trace, the closed divergence
constraint, strong jets of every order and the nonlinear inviscid equation. Bounded H³ evaluation
fixes a representative that is jointly continuous, spatially smooth and pointwise divergence free.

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

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CorrectionLowerData Euler.AllOrderCorrectionData Euler.CorrectionStabilityBudget
  Euler.InviscidCorrectionCompatibility

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- Adjacent supplied finite corrections coincide after restriction, by inviscid uniqueness.
-/
theorem FiniteFamily.compatible (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) :
    (truncateOperator period (q+1)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (F.solution (q+1) (hq.trans (Nat.le_succ q))) = F.solution q hq := by
  have hs : StabilityBudget period hT.le
      (lowerData period (A.atOrder period (q+1)) (A.metric.jet q) (A.linear.jet q)
        (fun i ↦ (A.quadratic i).jet q) (A.metric.continuous q) (A.linear.continuous q)
        (fun i ↦ (A.quadratic i).continuous q)) := by
    rw [A.lower_atOrder period q]
    exact C.stabilityBudget period q
  apply inviscid_corrections_compatible period hq T hT.le (A.atOrder period (q+1))
    (A.metric.jet q) (A.linear.jet q) (fun i ↦ (A.quadratic i).jet q)
    (A.metric.continuous q) (A.linear.continuous q) (fun i ↦ (A.quadratic i).continuous q)
    (F.solution (q+1) (hq.trans (Nat.le_succ q)))
    (F.equation (q+1) (hq.trans (Nat.le_succ q))) hs (F.solution q hq)
  · simpa only [A.lower_atOrder period q] using F.equation q hq
  · rw [F.initial, F.initial, map_zero]
  · intro t
    change value period (A.approximation.realization ((q+1)+1) t) ∈ _
    rw [A.approximation.value_eq]
    exact C.divergence t
  · exact F.divergence (q+1) (hq.trans (Nat.le_succ q))
  · exact F.divergence q hq

/-- Adjacent finite corrections have the same underlying L² field. -/
private theorem FiniteFamily.value_succ (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.solution (q+1) (hq.trans (Nat.le_succ q)) t) =
      value period (F.solution q hq t) :=
  congrArg (fun f ↦ value period (f t)) (F.compatible period C q hq)

/-- All supplied finite corrections have the same base L² field. -/
private theorem FiniteFamily.value_base (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.solution q hq t) = value period (F.solution 6 le_rfl t) := by
  exact Nat.le_induction (motive := fun n hn ↦ value period (F.solution n hn t) =
      value period (F.solution 6 le_rfl t)) rfl
    (fun n hn ih ↦ (F.value_succ period C n hn t).trans ih) q hq

end Euler.CorrectionAssembly

/-! ### The common smooth correction -/

namespace Euler.CorrectionAssembly

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.AllOrderCorrectionData Euler.MetricTransport
  Euler.SmoothPressureRepresentative Euler.SobolevPointEvaluation Euler.SobolevJointEvaluation
open scoped ContDiff

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- The common continuous L² path, defined from the base finite correction. -/
@[expose]
def FiniteFamily.commonPath (F : FiniteFamily period hT A) : C(Icc (0 : ℝ) T, LiftL2 period) :=
  (valueOperator period 7).compLeftContinuous ℝ (Icc (0 : ℝ) T) (F.solution 6 le_rfl)

/-- Every supplied finite correction realizes the common L² path. -/
theorem FiniteFamily.value_common (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (q : ℕ) (hq : 6 ≤ q) (t : Icc (0 : ℝ) T) :
    value period (F.solution q hq t) = F.commonPath period t :=
  F.value_base period C q hq t

/-- The common correction has zero initial trace. -/
theorem FiniteFamily.commonPath_initial (F : FiniteFamily period hT A) :
    F.commonPath period ⟨0, le_rfl, hT.le⟩ = 0 := by
  change value period (F.solution 6 le_rfl ⟨0, le_rfl, hT.le⟩) = 0
  rw [F.initial]
  rfl

/-- The common correction satisfies the closed lifted divergence constraint. -/
theorem FiniteFamily.commonPath_divergence (F : FiniteFamily period hT A) (t : Icc (0 : ℝ) T) :
    F.commonPath period t ∈ divergenceFreeSpace period A.κ A.direction :=
  F.divergence 6 le_rfl t

/-- The common correction has a strong spatial jet at every derivative order. -/
private def FiniteFamily.commonJet (F : FiniteFamily period hT A) (C : ComparisonData period hT A)
    (n : ℕ) (t : Icc (0 : ℝ) T) : SpatialJet period standardDirection n (F.commonPath period t) :=
    by
  rw [← F.value_common period C (n+6) (by omega) t]
  exact Euler.H6Pressure.SpatialJet.restrict
    (toJet period (F.solution (n+6) (by omega) t)) n (by omega)

/-- Bounded H3 evaluation fixes a canonical pointwise representative of the common
correction. -/
@[expose] def FiniteFamily.pointField (F : FiniteFamily period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) : ℝ^3 :=
  pointEvaluation period x (restrictOperator period (by omega : 3 ≤ 7) (F.solution 6 le_rfl t))

/-- The canonical common field is a representative of its L² path. -/
theorem FiniteFamily.pointField_ae (F : FiniteFamily period hT A) (t : Icc (0 : ℝ) T) :
    (F.commonPath period t : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      F.pointField period t :=
  representative_ae period (restrictOperator period (by omega : 3 ≤ 7) (F.solution 6 le_rfl t))

/-- The canonical common field is jointly continuous in time and the cylinder point. -/
theorem FiniteFamily.pointField_joint_continuous (F : FiniteFamily period hT A) :
    Continuous (F.pointField period).uncurry :=
  path_representative_joint_continuous period
    ((restrictOperator period (by omega : 3 ≤ 7)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (F.solution 6 le_rfl))

/-- Proved compatibility and all finite jets make the canonical common field spatially
smooth. -/
theorem FiniteFamily.pointField_smooth (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (F.pointField period t) x) := by
  obtain ⟨g, hg, ha⟩ := exists_smooth_representative period (F.commonPath period t)
    (fun n ↦ F.commonJet period C n t)
  have he : F.pointField period t = g :=
    representative_eq period _ g (smoothField_continuous period g hg) ha
  rw [he]
  exact hg x

end Euler.CorrectionAssembly
