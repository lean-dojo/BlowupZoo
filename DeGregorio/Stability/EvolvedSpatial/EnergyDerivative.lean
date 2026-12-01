/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.EvolvedSpatial.NonlinearEnergy
public import PDE.Analysis.MeasureTheory.Lp.IntegralEnergy.Weighted

/-!
# The evolved fields and their residual pairing

The velocity is the Hilbert PV primitive of the evolving vorticity, and
the common rescaling rate is its endpoint normalization. `actualResidualPairing`
is the residual pairing before spatial integration by parts or the weighted
Hilbert cancellation; `Dynamics.LocalInitialization.hasDerivAt_weightedEnergySquared`
identifies twice this pairing as the time derivative of the squared paper energy
along the constructed local solution.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, the weighted `L²` identity (4.7); Section 4.4, the weighted `H¹` identity (4.38) and
  the energy `E(t)² = ⟨ω², φ⟩ + µ ⟨ω_x², ψ⟩` defined before (4.45); Section 4.4.1, the choice
  `µ = 0.02`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set PDE.Analysis
open scoped Topology

namespace DeGregorio.Stability.EvolvedSpatial

open _root_.DeGregorio _root_.DeGregorio.LinearStability Profiles Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "φ" =>
  _root_.DeGregorio.LinearStability.energyWeight
    10 (1 / 200) (1 / 250) originCutoff rightCutoff f₀ (deriv f₀)
local notation "ψ" => derivativeEnergyWeight 10 f₀
local notation "ν" => volume.restrict (Ioo (0 : ℝ) 10)

/-- Evolving vorticity with the Hilbert primitive as velocity. In the `actual*` names,
"actual" means exactly this choice: the velocity is `hilbertPVVelocity` of the vorticity and
the rate is `actualRate`, rather than a free velocity or rate. -/
def actualFields (g : ℝ → ℝ → ℝ) : Fields where
  vorticity := g
  velocity := fun x t ↦ hilbertPVVelocity (fun y ↦ g y t) x

/-- The common endpoint-normalized rate of the evolving velocity. -/
def actualRate (g : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -(actualFields g).velocity 10 t / 10

/-- The current model residual, evaluated on the evolving fields. -/
def actualResidual (g : ℝ → ℝ → ℝ) (t : ℝ) : ℝ → ℝ :=
  stationaryResidual 1 (actualRate g t) (actualRate g t)
    (fun x ↦ g x t) (fun x ↦ (actualFields g).velocity x t)

/-- The raw residual pairing obtained by differentiating the squared energy.
Spatial integration by parts and cancellation have not been applied. -/
def actualResidualPairing (g : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in Ioo (0 : ℝ) 10, (g x t - f₀ x) * actualResidual g t x * φ x) +
    energyMix * ∫ x in Ioo (0 : ℝ) 10,
      deriv (fun y ↦ g y t - f₀ y) x * deriv (actualResidual g t) x * ψ x

end DeGregorio.Stability.EvolvedSpatial
