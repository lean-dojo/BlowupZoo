/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Energy.Weighted.ForcingAlgebra

import Euler.Analysis.Gevrey.Weights
public import Euler.Original.Analysis.Gevrey.Correction.ForcingComponents

/-!
# The differentiated correction forcing

Differentiating the regularized correction equation (3.51) by an external word and a base word
produces seven commutator and source terms: external and base transport commutators, external and
base pressure commutators for both parts `p₀` and `p₁` of the pressure, and the order-zero source.
Together they form `correctionForcing`, which is bounded by the finite weighted norms of the error,
with every velocity derivative at or below the chosen cutoff. It is the spatial part of the energy
estimate in the proof of Lemma 3.3 of §3.6.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.GevreyCorrectionForcing

open MeasureTheory InnerProductSpace Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSobolev Euler.SpatialSobolevInverse Euler.BaseWordMetric
  Euler.WeightedCylinderEnergy Euler.GevreyMetricComparison Euler.GevreyBaseTransport
  Euler.GevreyForcingComponents Euler.WeightedForcingAlgebra

variable (period : ℝ) [Fact (0 < period)]

/-- The seven commutator/source terms after external and base differentiation of the correction
equation (3.51). The two pressure arguments are the positive projected inverses; the PDE pressure
has the opposite sign. -/
@[expose] def correctionForcing {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : Euler.SpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (K0 : Euler.SpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N + 6 ≤ s) (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s + 1)) (f p0 p1 : SobolevSpace period s) :
      SobolevWord N → BaseWord 6 → LiftL2 period :=
  -energyValues period 6 N hN f + -externalTransportForcing period hs N hN L hL u v +
    -baseTransportForcing period N hN L hL u v + externalPressureForcing period K N hN p0 +
    basePressureForcing period K0 N hN p0 + externalPressureForcing period K N hN p1 +
    basePressureForcing period K0 N hN p1

/-- The triangle inequality for seven forcing arrays has coefficient one. -/
theorem forcing_seven_le {α β H : Type*} [Fintype α] [Fintype β] [NormedAddCommGroup H]
    (ρ : ℝ) (hρ : 0 < ρ) (order : α → ℕ) (a b c d e f g : α → β → H) :
    weightedForcingSum ρ order (a + b + c + d + e + f + g) ≤
      weightedForcingSum ρ order a + weightedForcingSum ρ order b +
      weightedForcingSum ρ order c + weightedForcingSum ρ order d + weightedForcingSum ρ order e +
      weightedForcingSum ρ order f + weightedForcingSum ρ order g := by
  have h1 := weightedForcingSum_add_le ρ hρ order a b
  have h2 := weightedForcingSum_add_le ρ hρ order (a + b) c
  have h3 := weightedForcingSum_add_le ρ hρ order (a + b + c) d
  have h4 := weightedForcingSum_add_le ρ hρ order (a + b + c + d) e
  have h5 := weightedForcingSum_add_le ρ hρ order (a + b + c + d + e) f
  have h6 := weightedForcingSum_add_le ρ hρ order (a + b + c + d + e + f) g
  linarith

end Euler.GevreyCorrectionForcing
