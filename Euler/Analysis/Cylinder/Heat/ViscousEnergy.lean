/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Pressure.SpatialInverse

/-! # Viscous energy for the lifted transport equation

For a finite family of cylinder word energies driven by lifted transport, the projected-pressure
term and viscous heat, the regularized square root of the total energy satisfies the viscous energy
estimate. The transport contribution enters through `transportEnergyConstant`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderViscousEnergy

open MeasureTheory InnerProductSpace Euler.SpatialSobolevInverse
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The exact coefficient left after absorbing half the variable-metric heat dissipation. -/
@[expose] def heatEnergyConstant (K : SmoothCoefficient period) (c : ℝ) : ℝ :=
  2 * (K.firstBound : ℝ) ^ 2 / c ^ 2

/-- The transport metric correction `(1/2) K₁ (|κ| + ‖m‖) B` for a lifted velocity bounded by `B`.
-/
@[expose]
def transportEnergyConstant (K : SmoothCoefficient period) (κ : ℝ) (m : ℝ^3) (B : ℝ≥0) : ℝ :=
  (1 / 2 : ℝ) * K.firstBound * ((|κ| + ‖m‖) * B)

end Euler.CylinderViscousEnergy
