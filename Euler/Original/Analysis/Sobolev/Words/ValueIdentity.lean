/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Sobolev.Heat.MaximalRegularity

/-!
# Reindexing Sobolev orders

Sobolev spaces `H^{2+q}` and `H^{(q+1)+1}` are equal only up to rewriting the index, and Lean does
not identify them definitionally. Strong derivative words and bounded word blocks depend only on the
underlying `L²` field. The maximal-regularity time field moves between the two indexings without
changing its values or its restriction to the original solution.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.SobolevWordValueIdentity

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.MildTopWord Euler.TimeLp
  Euler.VolterraConvolution Euler.RegularizedTopBlocks Euler.SobolevMaximalRegularity

variable (period : ℝ) [Fact (0 < period)]

/-- Equal `L²` fields have the same strong derivative words at every shared Sobolev order. -/
theorem word_of_value_eq {p q n : ℕ} (u : SobolevSpace period p) (v : SobolevSpace period q)
    (huv : value period u = value period v) (hp : n ≤ p) (hq : n ≤ q) (w : Fin n → Fin 4) :
    word period u hp w = word period v hq w := by
  rw [← toJet_word period u hp w, ← toJet_word period v hq w]
  exact Euler.PressureJetIdentities.SpatialJet.word_eq_of_eq _ _ huv hp hq w

/-- Every bounded derivative block depends only on its underlying field when the required
derivatives exist. -/
theorem boundedWordBlock_of_value_eq {p q r n : ℕ} (u : SobolevSpace period p)
    (v : SobolevSpace period q)
    (huv : value period u = value period v) (hp : r + n ≤ p) (hq : r + n ≤ q) (w : Fin n → Fin 4) :
    boundedWordBlock period r n hp w u = boundedWordBlock period r n hq w v := by
  apply value_injective period
  rw [boundedWordBlock_value, boundedWordBlock_value]
  exact word_of_value_eq period u v huv (by omega) (by omega) w

/-- The maximal-regularity time field reindexed from H^(2+q) to H^((q+1)+1). -/
@[expose] def reindexMaximalTime (q : ℕ) (T : ℝ) (U : TimeLp T (SobolevSpace period (2 + q))) :
    TimeLp T (SobolevSpace period ((q+1)+1)) :=
  (restrictOperator period (by omega : (q+1)+1 ≤ 2+q)).compLpL 2 (timeMeasure T) U

/-- This reindexing preserves the represented L² field almost everywhere in time. -/
theorem reindexMaximalTime_value (q : ℕ) (T : ℝ) (U : TimeLp T (SobolevSpace period (2 + q))) :
    (fun t ↦ value period (reindexMaximalTime period q T U t)) =ᵐ[timeMeasure T]
      fun t ↦ value period (U t) := by
  filter_upwards [(restrictOperator period (by omega : (q+1)+1 ≤ 2+q)).coeFn_compLpL U] with t ht
  exact congrArg (value period) ht

/-- The reindexed maximal-regularity field restricts to the original continuous solution. -/
theorem reindexMaximalTime_restriction {q : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1))) (U : TimeLp T (SobolevSpace period (2 + q)))
    (hU : Filter.Tendsto (fun n ↦ pathLp T hT (maximalApproximation period q T n u))
      Filter.atTop (nhds U)) :
    (fun t ↦ truncateOperator period (q+1) (reindexMaximalTime period q T U t)) =ᵐ[timeMeasure T]
      extendPath T hT u := by
  filter_upwards [reindexMaximalTime_value period q T U,
    maximal_limit_restriction period T hT u U hU] with t hv hu
  apply value_injective period
  exact hv.trans (congrArg (value period) hu)

end Euler.SobolevWordValueIdentity
