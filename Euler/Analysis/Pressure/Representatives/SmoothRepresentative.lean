/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Lifted.GradientSpace
import Euler.Analysis.Cylinder.Sobolev.Basic
public import Euler.Analysis.Mollification.Mollifier.Representative
import Euler.Analysis.Mollification.Mollifier.Uniform
import Euler.Analysis.Mollification.Tensor.SmoothLimit
import Euler.Analysis.Sobolev.Pressure.SpatialInverse
import Euler.Analysis.Transport.L2.Metric
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Smooth representatives of all-order Sobolev fields

An L² field on the lifted cylinder with strong derivative jets of every order has a `C^∞`
representative.

## Main results

* `Euler.SmoothPressureRepresentative.exists_smooth_representative`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.SmoothPressureRepresentative

open MeasureTheory Euler.LiftedGradientSpace Euler.MetricTransport Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.MollifierRepresentative Euler.MollifierUniform
open scoped ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- All-order strong cylinder jets produce a C∞ representative of the L² field. -/
theorem exists_smooth_representative (U : LiftL2 period)
    (J : ∀ s : ℕ, SpatialJet period standardDirection s U) :
    ∃ g : LiftDomain period → ℝ^3,
      (∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) ∧
      (U : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g := by
  let w : Fin 0 → Fin 4 := Fin.elim0
  obtain ⟨g, hg⟩ := exists_smoothMollifier_word_uniform_limit period U (J 3) w
  have hpoint : ∀ x, Filter.Tendsto (fun n ↦ smoothMollifier period n U x)
      Filter.atTop (𝓝 (g x)) := fun x ↦ hg.tendsto_at x
  have hC : ∀ m (v : Fin m → Fin 4), UniformCauchySeqOn
      (fun n ↦ iteratedFieldDerivative period v (smoothMollifier period n U))
          Filter.atTop Set.univ :=
    fun m v ↦ smoothMollifier_word_uniformCauchy period U (J (m + 3)) v
  refine ⟨g, ?_, ?_⟩
  · exact Euler.SmoothTensorLimit.cylinder_smooth_of_uniformCauchy_words period
      (fun n ↦ smoothMollifier period n U) (fun n ↦ smoothMollifier_smooth period n U) hC g hpoint
  · simpa only [SpatialJet.word_zero] using smoothMollifier_word_limit_ae period U (J 3) w g hg

end Euler.SmoothPressureRepresentative

end
