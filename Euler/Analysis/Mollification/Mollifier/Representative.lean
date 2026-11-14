/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Cover.Geometry.Coordinates
import Euler.Analysis.Cylinder.Lifted.GradientSpace
public import Euler.Analysis.Cylinder.Sobolev.Basic
public import Euler.Analysis.Mollification.Cover.Basic
import Euler.Analysis.Mollification.Cover.Fubini
import Euler.Analysis.Mollification.Cylinder.Basic
import Euler.Analysis.Mollification.Cylinder.SetIntegralL2
import Euler.Analysis.Sobolev.Basic
import Euler.Analysis.Sobolev.Pressure.SpatialInverse
import Euler.Analysis.Sobolev.Embedding.StrongSmoothJet
import Euler.Analysis.Transport.L2.Metric
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Smooth representatives of the L² mollifiers

Each L² mollification of a cylinder field has a smooth classical representative, the cylinder
convolution with the same bump. This representative agrees with the mollifier almost
everywhere, is smooth, and has derivative words that represent the mollified Sobolev words.

## Main definitions

* `Euler.MollifierRepresentative.smoothMollifier`

## Main results

* `Euler.MollifierRepresentative.mollify_ae_smoothMollifier`
* `Euler.MollifierRepresentative.smoothMollifier_smooth`
* `Euler.MollifierRepresentative.smoothMollifier_word_ae`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.MollifierRepresentative

open MeasureTheory Euler.CylinderSobolev
open Euler.LiftedGradientSpace Euler.MetricTransport Euler.CoverMollification
open Euler.CoverMollificationFubini Euler.CylinderMollifier Euler.SpatialSobolevInverse
  Euler.StrongSmoothJet
open scoped ContDiff ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The classical convolution representing the Bochner L² mollifier. -/
@[expose] noncomputable def smoothMollifier (n : ℕ) (U : LiftL2 period) : LiftDomain period → ℝ^3 :=
  cylinderConvolution period (mollifierBump n) U

/-- The smooth convolution and the Bochner convolution are the same almost everywhere. -/
theorem mollify_ae_smoothMollifier (n : ℕ) (U : LiftL2 period) :
    (mollify period n U : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      smoothMollifier period n U := by
  apply ae_eq_cylinderConvolution_of_setIntegrals period (mollifierBump n) U (mollify period n U)
  intro K hK hfin
  simpa only [mollifierKernel, integral_smul] using
    Euler.SetIntegralL2.mollify_setIntegral period n U K hK hfin.ne

/-- Every strong L² mollifier has a C∞ representative on the cylinder. -/
theorem smoothMollifier_smooth (n : ℕ) (U : LiftL2 period) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (smoothMollifier period n U) x) :=
  cylinderConvolution_smooth period (mollifierBump n) U (Lp.memLp U)

/-- Strong mollified jets are precisely the classical derivatives of the smooth convolution. -/
theorem smoothMollifier_word_ae {s k : ℕ} (hk : k ≤ s) (U : LiftL2 period)
    (J : SpatialJet period standardDirection s U) (n : ℕ) (w : Fin k → Fin 4) :
    (mollify period n (J.word w) : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period]
      iteratedFieldDerivative period w (smoothMollifier period n U) := by
  rw [← mollifyJet_word period J n w]
  exact jet_word_ae period hk _ (mollifyJet period J n) w _
    (mollify_ae_smoothMollifier period n U) (smoothMollifier_smooth period n U)

end Euler.MollifierRepresentative

end
