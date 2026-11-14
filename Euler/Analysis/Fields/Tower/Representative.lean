/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.PressureCurl
import Euler.Analysis.Pressure.Representatives.SmoothRepresentative
public import Euler.Correction.AllOrder.Correction.Data
public import Euler.Analysis.Sobolev.Embedding.JointEvaluation

/-!
# Smooth representatives of field towers

A `FieldTower P T` is a continuous path `t ↦ f(t)` in `L²` of the lifted cylinder `ℝ³ × ℝ/Pℤ`,
together with continuous `Hᵠ` realizations of the same path for every order `q`. These towers carry
the corrector fields of the all-order correction (paper §3.6). The pointwise representative
`pointField t x`, defined by Sobolev point evaluation of the `H³` realization, is jointly continuous
in `(t, x)`, agrees almost everywhere with `f(t)`, is the unique continuous representative, and is
smooth in `x` because every `Hᵠ` jet is available.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.AllOrderCorrectionData.FieldTower

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.SobolevPointEvaluation Euler.SobolevJointEvaluation
  Euler.SmoothPressureRepresentative Euler.MetricTransport
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : Euler.AllOrderCorrectionData.FieldTower P T)

/-- The spatial jet of order `q` of `f(t)`, read off from the `Hᵠ` realization. -/
def spatialJet (q : ℕ) (t : Icc (0 : ℝ) T) :
    SpatialJet P standardDirection q (A.field t) :=
  A.value_eq q t ▸ toJet P (A.realization q t)

/-- The pointwise representative of `f(t)`, obtained by evaluating the `H³` realization at `x`. -/
@[expose] def pointField (t : Icc (0 : ℝ) T) (x : LiftDomain P) : ℝ^3 :=
  pointEvaluation P x (A.realization 3 t)

/-- The pointwise representative agrees with the `L²` field almost everywhere. -/
theorem pointField_ae (t : Icc (0 : ℝ) T) :
    (A.field t : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] A.pointField t := by
  have h := representative_ae P (A.realization 3 t)
  rw [A.value_eq] at h
  exact h

/-- The pointwise representative is jointly continuous in time and space. -/
theorem pointField_joint_continuous : Continuous A.pointField.uncurry :=
  path_representative_joint_continuous P (A.realization 3)

/-- Any continuous function almost everywhere equal to `f(t)` is the pointwise representative. -/
theorem pointField_unique (t : Icc (0 : ℝ) T) (g : LiftDomain P → ℝ^3)
    (hg : Continuous g)
    (ha : (A.field t : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] g) :
    A.pointField t = g :=
  Measure.eq_of_ae_eq ((A.pointField_ae t).symm.trans ha)
    (Continuous.uncurry_left t A.pointField_joint_continuous) hg

/-- The pointwise representative is smooth in space (in local coordinates around each point). -/
theorem pointField_smooth (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (A.pointField t) x) := by
  obtain ⟨g,hg,ha⟩ := exists_smooth_representative P (A.field t) (fun q ↦ A.spatialJet q t)
  rw [A.pointField_unique t g (smoothField_continuous P g hg) ha]
  exact hg x

/-- Restricting the `Hᵖ` realization to order `q ≤ p` gives the `Hᵠ` realization. -/
theorem restrict_realization {p q : ℕ} (h : q ≤ p) (t : Icc (0 : ℝ) T) :
    restrictOperator P h (A.realization p t) = A.realization q t := by
  apply value_injective P
  simp only [value_restrictOperator,A.value_eq]

/-- The pointwise representative can be computed from any realization of order at least three. -/
theorem pointField_eq_high (q : ℕ) (hq : 3 ≤ q) (t : Icc (0 : ℝ) T)
    (x : LiftDomain P) :
    A.pointField t x = pointEvaluation P x (restrictOperator P hq (A.realization q t)) :=
  congrArg (pointEvaluation P x) (A.restrict_realization hq t).symm

end Euler.AllOrderCorrectionData.FieldTower
