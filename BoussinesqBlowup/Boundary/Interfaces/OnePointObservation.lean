module

public import BoussinesqBlowup.Boundary.Interfaces.HolderFarFieldCertificates
public import Upstream.PDEAtlas.Analysis.Scalar.WeightedJointAllowance

/-!
# The three one-point tests of Appendix D

## Motivation
Which physical quantities share the signed budget at one point?

## The idea
Read damping, linear forcing and nonlinear forcing at the same point in the same weight.
The axis row uses its own radial weight, and the growing nonlinear price must first be put in
unscaled units. The raw entries are guesses for allocation, not certified individual prices.

## Main results
* `SupWeight.observation` (family): the physical row and its raw table entries.
* `SupWeight.margin` (family): the signed physical test, independent of the raw entries.

## Relations
Uses `WeightedAllowance.Paid`, `FrozenProfile.dampingCoefficient` and the three weight links.

## What stays open
The rounded code row must still imply the physical test on its actual cell.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- The weights of the sup norms: the decaying weights `φᵢ`, the growing weights `φ_{g,i}` and
the axis weight `φ₄`. -/
inductive SupWeight
  /-- The decaying weight `φᵢ`. -/
  | decay (i : Fin 3)
  /-- The growing weight `φ_{g,i}`. -/
  | grow (i : Fin 3)
  /-- The axis weight `φ₄`. -/
  | axis

namespace SupWeight

/-- The weight as a function. -/
def weight : SupWeight → ℝ^2 → ℝ
  | decay i => decayWeight i
  | grow i => growWeight i
  | axis => axisWeight

instance : Finite SupWeight := by
  let tag : Fin 3 ⊕ Option (Fin 3) → SupWeight
    | .inl i => .decay i
    | .inr (some i) => .grow i
    | .inr none => .axis
  exact Finite.of_surjective tag fun
    | .decay i => ⟨.inl i, rfl⟩
    | .grow i => ⟨.inr (some i), rfl⟩
    | .axis => ⟨.inr none, rfl⟩

/-- Physical component of a one-point test. -/
def component : SupWeight → Fin 3
  | decay i | grow i => i
  | axis => 0

/-- Conversion from the forcing entries of the tables to the units of the stability row. -/
def forcingScale : SupWeight → ℝ
  | decay _ => 1
  | grow i => growScale i
  | axis => √2 / holderCoupling

/-- The two forcing terms of the physical test, in the same units. -/
def forcingCosts (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget) (x : ℝ^2) :
    SupWeight → ℝ × ℝ
  | decay i => ⟨P.decayLinearBound bf energyThreshold i x,
      decayNonlinearBound br bf P.strainBound energyThreshold i x⟩
  | grow i => ⟨P.growLinearBound bf energyThreshold i x,
      growNonlinearBound br bf P.strainBound energyThreshold i x / growScale i⟩
  | axis => ⟨P.axisLinearBound bf energyThreshold x,
      axisNonlinearBound br bf P.strainBound energyThreshold x⟩

/-- Price and raw guess for the one-point damping and forcing entries. -/
def observation (kind : SupWeight) (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget)
    (b : StabilityTables) (x : ℝ^2) : PDE.Analysis.WeightedAllowance :=
  let costs := forcingCosts P br bf x kind
  let raw : ℝ × ℝ × ℝ := match kind with
    | decay i => ⟨b.dampDecay i x, b.linearDecay i x, b.nonlinearDecay i x⟩
    | grow i => ⟨b.dampGrow i x, b.linearGrow i x, b.nonlinearGrow i x⟩
    | axis => ⟨b.dampAxis x, b.linearAxis x, b.nonlinearAxis x⟩
  ⟨P.dampingCoefficient kind.component kind.weight x, costs.1, costs.2, raw.1, raw.2.1, raw.2.2⟩

/-- The physical signed margin uses no guess from a damping or a forcing table. -/
def margin (kind : SupWeight) (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget)
    (rate : ℝ) (x : ℝ^2) : Prop :=
  let costs := forcingCosts P br bf x kind
  (costs.1 + costs.2) * kind.forcingScale +
    P.dampingCoefficient kind.component kind.weight x * energyThreshold ≤ -rate * energyThreshold

end SupWeight
end Boussinesq.BoundaryBlowup
