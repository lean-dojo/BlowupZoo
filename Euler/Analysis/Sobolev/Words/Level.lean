/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Embedding.StrongSmoothJet
public import Euler.Analysis.Sobolev.Words.Blocks
public import Euler.Analysis.Sobolev.Gevrey.Operators

/-!
# Derivative words at a lower level

For a word `w` and a target order `r`, `wordAtLevel` takes `∂^w u` and restricts it to `H^r`. Its
underlying field is the derivative coordinate of `u`, smooth representatives have the classical
word, and its Sobolev norm is the corresponding derivative-jet norm.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.SobolevWordLevel

open MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.MetricTransport Euler.SobolevWordBlocks Euler.H6Pressure
  Euler.StrongSmoothJet
open scoped ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A derivative word followed by restriction to its prescribed target Sobolev level. -/
@[expose] def wordAtLevel {s : ℕ} (q n : ℕ) (w : Fin n → Fin 4) (h : n + q ≤ s) :
    SobolevSpace period s →L[ℝ] SobolevSpace period q :=
  (wordBlock period q n w).comp (restrictOperator period (by omega : q+n ≤ s))

/-- The underlying L² value is the strong derivative coordinate of the original field. -/
theorem wordAtLevel_value {s : ℕ} (q n : ℕ) (w : Fin n → Fin 4) (h : n + q ≤ s)
    (u : SobolevSpace period s) :
    value period (wordAtLevel period q n w h u) = (toJet period u).word w := by
  change value period (wordBlock period q n w (restrictOperator period (by omega : q+n ≤ s) u)) = _
  rw [wordBlock_value, toJet_word period u (by omega)]
  rfl

/-- Every smooth representative has the expected classical word after this operation. -/
theorem wordAtLevel_ae {s : ℕ} (q n : ℕ) (w : Fin n → Fin 4) (h : n + q ≤ s)
    (u : SobolevSpace period s) (f : LiftDomain period → ℝ^3)
    (hu : (value period u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    (value period (wordAtLevel period q n w h u) : LiftDomain period → ℝ^3)
      =ᵐ[liftMeasure period]
      iteratedFieldDerivative period w f := by
  rw [wordAtLevel_value]
  exact jet_word_ae period (by omega) (value period u) (toJet period u) w f hu hf

/-- The derivative-sum Sobolev norm is continuous on its complete finite-array space. -/
theorem continuous_sumNorm (q : ℕ) : Continuous (sumNorm period (q := q)) := by
  apply continuous_finsetSum
  intro w _
  exact (wordOperator period w).continuous.norm

/-- The word-at-level norm equals the corresponding derivative-jet norm. -/
theorem sumNorm_wordAtLevel {s q n : ℕ} (w : Fin n → Fin 4) (h : n + q ≤ s)
    (u : SobolevSpace period s) :
    sumNorm period (wordAtLevel period q n w h u) =
      (Euler.H6Pressure.SpatialJet.derivativeJet (toJet period u) w h).sobolevNorm := by
  rw [sumNorm_eq_jet]
  exact Euler.H6Pressure.SpatialJet.sobolevNorm_eq_of_eq _ _ (wordAtLevel_value period q n w h u)

end Euler.SobolevWordLevel
