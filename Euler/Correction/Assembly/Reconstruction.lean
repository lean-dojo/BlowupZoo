/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Pressure.Representatives.SmoothRepresentative
public import Euler.Correction.Assembly.Pressure.Basic
public import Euler.Analysis.Cylinder.Graph.Potential.CanonicalPotential

/-!
# Smooth reconstruction of the assembled pressure

Bounded evaluation fixes a canonical representative of the common pressure that is jointly
continuous and spatially smooth. On each physical graph the signed pressure gradient has a smooth
scalar potential, reconstructed by a radial integral based at the origin. The potential vanishes at
the origin, is jointly continuous and spatially smooth, and has the graph pressure as its gradient.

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
  Euler.AllOrderCorrectionData
  Euler.MetricTransport Euler.SmoothPressureRepresentative Euler.SobolevPointEvaluation
  Euler.SobolevJointEvaluation Euler.GraphPressurePotential Euler.CanonicalGraphPotential

open scoped ContDiff Gradient

variable (period : ℝ) [Fact (0 < period)]
variable {T : ℝ} {hT : 0 < T} {A : Data period T}

/-- Bounded evaluation of the finite pressure fixes a canonical common pressure
representative. -/
@[expose] def FiniteFamily.pointPressure (F : FiniteFamily period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) : ℝ^3 :=
  pointEvaluation period x (restrictOperator period (by omega : 3 ≤ 6)
    (F.signedPressurePath period 6 le_rfl t))

/-- The canonical pressure represents the common signed L² pressure. -/
theorem FiniteFamily.pointPressure_ae (F : FiniteFamily period hT A) (t : Icc (0 : ℝ) T) :
    (F.commonPressure period t : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      F.pointPressure period t :=
  representative_ae period (restrictOperator period (by omega : 3 ≤ 6)
    (F.signedPressurePath period 6 le_rfl t))

/-- The canonical pressure is jointly continuous in time and the cylinder point. -/
theorem FiniteFamily.pointPressure_joint_continuous (F : FiniteFamily period hT A) :
    Continuous (F.pointPressure period).uncurry :=
  path_representative_joint_continuous period
    ((restrictOperator period (by omega : 3 ≤ 6)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (F.signedPressurePath period 6 le_rfl))

/-- Proved pressure coherence supplies spatial smoothness of the canonical pressure representative.
-/
theorem FiniteFamily.pointPressure_smooth (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A)
    (t : Icc (0 : ℝ) T) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (F.pointPressure period t) x) := by
  obtain ⟨g, hg, ha⟩ := exists_smooth_representative period (F.commonPressure period t)
    (fun n ↦ F.pressureJet period C n t)
  have he : F.pointPressure period t = g :=
    representative_eq period _ g (smoothField_continuous period g hg) ha
  rw [he]
  exact hg x

/-- The signed pressure-gradient vector field on the oscillatory physical graph. -/
def FiniteFamily.graphPressure (F : FiniteFamily period hT A) (k : ℝ)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) : ℝ^3 :=
  A.κ • F.pointPressure period t (cylinderGraph period k A.direction x)

/-- The graph pressure-gradient field is jointly continuous. -/
theorem FiniteFamily.graphPressure_joint_continuous (F : FiniteFamily period hT A) (k : ℝ) :
    Continuous (F.graphPressure period k).uncurry :=
  ((F.pointPressure_joint_continuous period).comp
    (continuous_fst.prodMk
      ((Euler.GraphPressurePotential.cylinderGraph_continuous period k A.direction).comp
              continuous_snd))).const_smul A.κ

/-- The common pressure has a smooth scalar potential on each reciprocal-frequency
graph. -/
private theorem FiniteFamily.exists_potential_graphPressure (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (k : ℝ) (hk : k * A.κ = 1) (t : Icc (0 : ℝ) T) :
    ∃ q : ℝ^3 → ℝ, ContDiff ℝ ∞ q ∧
      ∀ x, ∇ q x = F.graphPressure period k t x :=
  gradientSpace_has_graph_potential period A.κ k hk A.direction
    (F.commonPressure period t) (F.commonPressure_gradient period t)
    (F.pointPressure period t) (F.pointPressure_ae period t) (F.pointPressure_smooth period C t)

/-- The graph pressure reconstructed by a canonical radial integral based at the origin. -/
@[expose] def FiniteFamily.normalizedGraphPotential (F : FiniteFamily period hT A) (k : ℝ)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) : ℝ :=
  radialPotential (F.graphPressure period k t) x

/-- The normalized scalar pressure is spatially smooth at every time. -/
theorem FiniteFamily.normalizedGraphPotential_smooth (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (k : ℝ) (hk : k * A.κ = 1) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (F.normalizedGraphPotential period k t) := by
  obtain ⟨q, hq, hg⟩ := F.exists_potential_graphPressure period C k hk t
  exact radialPotential_smooth _
    (Continuous.uncurry_left t (F.graphPressure_joint_continuous period k)) q hq hg

/-- The canonical scalar pressure has the signed graph pressure as its gradient. -/
theorem FiniteFamily.normalizedGraphPotential_gradient (F : FiniteFamily period hT A)
    (C : ComparisonData period hT A) (k : ℝ) (hk : k * A.κ = 1)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ∇ (F.normalizedGraphPotential period k t) x =
      A.κ • F.pointPressure period t (cylinderGraph period k A.direction x) := by
  obtain ⟨q, hq, hg⟩ := F.exists_potential_graphPressure period C k hk t
  exact radialPotential_gradient _
    (Continuous.uncurry_left t (F.graphPressure_joint_continuous period k)) q hq hg x

end Euler.CorrectionAssembly
