/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Pressure.Resolvent
import Euler.Analysis.Calculus.Linear.Resolvent

/-!
# Time continuity of the pressure inverse

If the coefficient multiplier depends continuously on time, then so does the Sobolev
pressure inverse `T(t)`, by the resolvent identity. Hence the pressure-corrected source is
continuous as well. This is the continuity of `T(t)` at a fixed Sobolev index used at the
end of the proof of Lemma 3.3 (§3.6).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevCoefficientPressure

open InnerProductSpace Euler.SpatialSobolevInverse Euler.CylinderSobolev
  Euler.CylinderSobolevSpace Euler.ResolventCalculus
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Coefficient-multiplier continuity implies continuity of the pressure operator in `H^q` norm. -/
theorem pressureSobolev_continuousAt {α : Type*} [TopologicalSpace α] {q : ℕ}
    (A : α → SmoothCoefficient period) (K : ∀ s, CoefficientJet period standardDirection q (A s))
    (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ s x v, c * ‖v‖ ^ 2 ≤ ⟪(A s).coefficient x v, v⟫_ℝ) (t : α)
    (hM : ContinuousAt (fun s ↦ coefficientSobolevOperator period (K s)) t) :
    ContinuousAt (fun s ↦ pressureSobolevOperator period (K s) κ m c hc (hpos s)) t := by
  apply continuousAt_of_resolvent
    (fun s ↦ pressureSobolevOperator period (K s) κ m c hc (hpos s))
    (fun s ↦ coefficientSobolevOperator period (K s)) _ t hM
  intro s r
  exact pressure_resolvent period (K s) (K r) κ m c c hc hc (hpos s) (hpos r)

/-- The pressure-corrected source operator is continuous whenever the coefficient multiplier
is continuous. -/
theorem projectedSource_continuousAt {α : Type*} [TopologicalSpace α] {q : ℕ}
    (A : α → SmoothCoefficient period) (K : ∀ s, CoefficientJet period standardDirection q (A s))
    (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ s x v, c * ‖v‖ ^ 2 ≤ ⟪(A s).coefficient x v, v⟫_ℝ) (t : α)
    (hM : ContinuousAt (fun s ↦ coefficientSobolevOperator period (K s)) t) :
    ContinuousAt (fun s ↦ projectedSourceOperator period (K s) κ m c hc (hpos s)) t := by
  have hP := pressureSobolev_continuousAt period A K κ m c hc hpos t hM
  have hMP := hM.clm_comp hP
  exact hMP.const_sub (ContinuousLinearMap.id ℝ (SobolevSpace period q))

end Euler.SobolevCoefficientPressure
