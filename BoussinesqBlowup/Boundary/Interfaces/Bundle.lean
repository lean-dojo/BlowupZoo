/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.Evolution
public import BoussinesqBlowup.Boundary.Analysis.HolderGap
public import BoussinesqBlowup.Boundary.Interfaces.BoxCertificates
public import BoussinesqBlowup.Boundary.Interfaces.StoppedBracket
public import BoussinesqBlowup.Boundary.Interfaces.NominalFiniteRankPrice
public import BoussinesqBlowup.Boundary.Interfaces.NonlinearTables
public import BoussinesqBlowup.Boundary.Interfaces.PoissonErrorCertificates
public import BoussinesqBlowup.Boundary.Interfaces.PhysicalRemainderPrice
public import BoussinesqBlowup.Boundary.Interfaces.SeparatedModes
public import BoussinesqBlowup.Boundary.Interfaces.StrainBudget
public import Upstream.PDEAtlas.Analysis.Approximation.TwoPathBound
import BoussinesqBlowup.Boundary.Analysis.EnergyControl

/-!
# The hypotheses of the boundary blowup theorems

## Motivation

What exactly do the theorems of this folder assume about the approximate profile, about the
finite-rank data and about the numbers that Chen and Hou compute? (question `bb-assumed`)

## The idea

The hypotheses are four structures. `FrozenProfile.Spec` (`Interfaces/ProfileSpec.lean`) has the
qualitative properties of the profile `P`. `FiniteRankData.Spec` has the qualitative properties of
the finite-rank data `D` and of the tables. `VelocityEstimates` has Part II, Lemma 2.3: bounds,
with tables as constants, for every vorticity of a class. `NumericalBounds` has the inequalities
of Part I, Appendix D and of Part II: each field is
an inequality between numbers or an inequality between tables at every point or pair of points.
The numbers and tables are the fields of `Budgets D`. They are parameters: a theorem holds for
every choice of them that satisfies the hypotheses.

The fields of `NumericalBounds` are of five kinds.

* The families of Part II and of Part I, Appendix D: the scalar inequalities (`scalar`), the
  axis and Poisson bounds of the fixed profile (`residualInputs`) and the bounds of
  the approximate space-time solutions of the modes (`spaceTimeBounds`), with the relation
  `coefficient_ge` between the coefficient budgets.
* The final inequalities (D.4), (D.6), (D.10), (D.16) and the links (D.2), (D.3), (D.5), (D.7),
  (D.9), (D.12), (D.13) and the first line of (D.15) between their tables and the operators of
  Part I, Section 5, on the box `[0, Y]²` and on its pairs at distance below the separation
  (`box`), with the far-field inequalities of the points beyond the box (`farField`), of the
  separated pairs (`separatedPair`) and of the pairs beyond the inner box `[0, Y₂]²` (`farPair`),
  Supplementary material I, Section 8. Here `Y = B.boxEdge` and `Y₂ = B.innerEdge`. The bounds
  of the profile velocity that these far-field inequalities use are proved from stored data of
  the numerical stream and comparisons of numbers (`profileVelocity`): its polar form (8.51)
  outside the inner box and the angular comparisons that imply (8.52). The separated-pair rate
  uses the nominal damping at the ordered pair itself, not a separate velocity secant.
* The other links: the finite-rank nonlinearity (D.3, lines 5-7) and the pieces of the nonlinear
  Hölder forcing (D.14) on the box pairs, the separated pairs and the far pairs; the strain
  budgets of (D.17) and
  (5.82); the localized norms of the Poisson error (Part II, Section 4.7); the local residuals of
  the modes (Part I (5.87), Part II, Section 3.6).
* The nonlinear tables as formulas (`nonlinearTables`): the time integrals of the velocity
  quantities and of the strain flow of the modes, segment maxima of tables, and the comparisons of
  the tables of the ratios, the gradient and the strain-free velocity of the combined velocity and
  of the pieces of the nonlinear Hölder forcing with the formulas of Supplementary material I,
  Sections 8.1-8.5.
* Comparisons between tables: the localized Poisson-error bounds against
  the forcing table of `u_A(ε̄₁)`; the coefficient-weighted budgets of the initial mismatches,
  local residuals and jumps of the modes against the tables of the local residual operator,
  pointwise in the decaying
  weights and on every pair in the Hölder weights; the Hölder budget of the local residual
  against its piece of the nonlinear Hölder forcing; and the coefficient-weighted derivative
  budgets of the modes against the tables of `Ŵ₂` and of its partial derivatives.
  `ScalarInequalities.vorticityRate_add_lt` bounds the physical lifetime. The positive vorticity
  observation used at that time follows from the profile jet and the finite-rank split.

## Main results

* `Budgets`: the numbers and tables that the inequalities compare (definition).
* `FiniteRankData.Spec`: the qualitative hypotheses on the finite-rank data and the tables: the
  tables of the whole quadrant are the glued tables (`stability_eq`), the regularity of the
  velocity approximation at the origin, the separated representation and the structure of the
  approximate space-time solutions, and measurability and boundedness of some tables (definition).
* `VelocityEstimates`: the velocity remainder bounds of Part II, Lemma 2.3 (`velocity`)
  (definition).
* `NumericalBounds`: the numerical inequalities (definition).
* `Certificates`: the three together. The analysis takes its inputs beyond `P.Spec` from it, for
  **all** profiles, data and budgets.
* `Certificates.spaceTime`, `Certificates.strain`: the qualitative
  part and the bounds of a family, put together.

## Relations

`Certificates.inequality`, `Certificates.decayingWeight`, `Certificates.growingWeight`,
`Certificates.holderLinear` and `Certificates.nonlinearHolder` (`Stability/FarFieldGlue.lean`)
derive the final inequalities and the links on the whole quadrant from the box and the far-field
fields. The far-field limits (D.11) are not fields: they follow from (D.4), (D.10), the links and
the decay of the profile (`FarFieldCertificates.farField_grow`). The coefficient budgets are
nonnegative by `coefficient_ge` and the scalar inequalities (`Certificates.coefficient_nonneg`).
With the nonlinear tables the nonlinear bounds of the bootstrap are a theorem
(`SplitHistory.IsSplit.nonlinearBounded`). The headline statements
(`BoussinesqBlowup/Boundary/Statement.lean`, `EulerBlowup/Boundary/Statement.lean`) take `P.Spec`,
`D.Spec P B`, `VelocityEstimates P D B` and `NumericalBounds P D B` as their hypotheses.

## What stays open

No field of `VelocityEstimates` or `NumericalBounds` is proved here for a profile: the theorems of
the folder are implications. The proof of the velocity estimates in Part II, Section 4, with the
sharp Hölder estimates of Part I, Section 3, is not formalized.
`Interfaces/ScalarConsistency.lean` proves that the scalar inequalities can hold together, for the
printed rates.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open scoped ENNReal

set_option linter.missingDocs true

/-- The budgets of all certificate families and links, the stability rate `λ` and the strain
damping `λ̄_{c_ω}`. -/
structure Budgets (D : FiniteRankData) where
  /-- The stability rate `λ > 0` of the final inequalities. -/
  rate : ℝ
  /-- The damping `λ̄_{c_ω}` of the strain of the strain mode, Part I, Appendix D.1. -/
  strainDamping : ℝ
  /-- The scalar budgets. -/
  scalar : ScalarBudget
  /-- The frozen vorticity price at the axis weight. -/
  residualAxis : ℝ^2 → ℝ
  /-- The elliptic-weighted sup norm budget of the frozen Poisson error. -/
  residualPoissonNorm : ℝ
  /-- The velocity budgets. -/
  velocity : VelocityBudget D.approx
  /-- The space-time budgets. -/
  spaceTime : SpaceTimeBudget D
  /-- The coefficient tables of the final inequalities on the whole quadrant. -/
  stability : StabilityTables
  /-- The coefficient tables of the final inequalities on the box `[0, Y]²`, `Y = boxEdge`, and on
  its pairs at distance below the separation of `separatedPair`. -/
  boxInput : StabilityTables
  /-- The numbers of the far-field certificate of the points beyond the box. -/
  farField : FarFieldBudget
  /-- The numbers and tables of the separated pairs, Supplementary material I, Section 8.8. -/
  separatedPair : SeparatedPairBudget
  /-- The numbers of the pairs beyond the inner box `[0, Y₂]²`, `Y₂ = innerEdge`, Supplementary
  material I, Section 8.7. -/
  farPairInput : FarPairBudget
  /-- The tables of the forcing of the modified system (5.104), shared by the decaying-weight,
  growing-weight and strain links. -/
  forcingInput : ForcingBudget
  /-- The localized norms of the Poisson error for the regions of the velocity budget. -/
  poissonError : PoissonErrorBudget velocity
  /-- The budgets of the local residuals of the modes. -/
  localEvolution : LocalEvolutionBudget D
  /-- The tables of the inputs of the finite-rank nonlinearity `N_{Ŵ₂}`. -/
  finiteRankInput : FiniteRankNonlinearBudget
  /-- The allowance for the combined residual edge in the nonlinear Hölder forcing. -/
  holderResidualPair : Fin 3 → ℝ^2 → ℝ^2 → ℝ
  /-- The tables of the finite-mode velocity and the segment maxima of the nonlinear tables. -/
  nonlinearInputs : NonlinearTableInput
  /-- The edge `Y` of the box `[0, Y]²` on which the final inequalities are checked cell by cell;
  beyond it the far-field inequalities apply. For the mesh of the paper it is the last knot
  `y_{N-1} > 10^{15}`, Supplementary material I, Section 8. The analysis uses no property of this
  number. -/
  boxEdge : ℝ
  /-- The edge `Y₂` of the inner box `[0, Y₂]²` of the separated pairs, Supplementary material I,
  Sections 8.7 and 8.8. For the mesh of the paper it is the knot `y_{N₂-1} > 10^{12}` with
  `N₂ = 730`, (8.4). The analysis uses no property of this number. -/
  innerEdge : ℝ
  /-- The angular profile of the numerical stream outside the inner box, the stored bounds of it
  and of its two derivatives, and the numbers of the bounds of the profile velocity outside and
  on the inner box, Supplementary material I (8.51), (8.52) and (8.68). -/
  profileVelocity : ProfileVelocityBudget

/-- The ordinary residual terms use their physical weights; only the axis price and elliptic
norm are free inputs. -/
def Budgets.residual {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile) : ResidualBudget :=
  .ofFrozen P D.approx B.residualAxis B.residualPoissonNorm

/-- Complete the nonlinear tables with the time-integrated strain increment of the stored modes.
The strain heights and the decay of the stopped jet ensure finiteness. -/
def Budgets.nonlinearTables {D : FiniteRankData} (B : Budgets D) : NonlinearTableBudget where
  toNonlinearTableInput := B.nonlinearInputs
  finiteVelocity f x := (D.streamObservationCost
    (fun m ↦ ENNReal.ofReal (B.spaceTime.coefficient m * energyThreshold))
    (fun ψ ↦ strainFreeVelocity ψ f x)).toReal
  finiteVelocityIncrement f x z := (D.streamObservationCost
    (fun m ↦ ENNReal.ofReal (B.spaceTime.coefficient m * energyThreshold))
    (fun ψ ↦ strainFreeVelocity ψ f x - strainFreeVelocity ψ f z)).toReal
  strainFlowIncrement j x z := (D.strainPairCost
    (fun m ↦ ENNReal.ofReal (B.spaceTime.coefficient m * energyThreshold)) j x z).toReal

/-- Complete the physical remainder and gradient prices before any regional comparison. -/
def Budgets.gradientForcing {D : FiniteRankData} (B : Budgets D) : ForcingBudget :=
  B.nonlinearTables.withGradientFloor B.velocity B.poissonError
    (B.forcingInput.withPhysicalRemainder D.approx)

/-- Complete the planar velocity for the same physical envelope at the same point. -/
def Budgets.finiteRankNonlinear {D : FiniteRankData} (B : Budgets D) : FiniteRankNonlinearBudget :=
  B.nonlinearTables.withVelocityFloor B.velocity B.poissonError B.gradientForcing B.finiteRankInput

/-- Insert the stopped quotient after constructing both its independent input prices. -/
def Budgets.forcing {D : FiniteRankData} (B : Budgets D) : ForcingBudget :=
  B.gradientForcing.withRayPrice B.finiteRankNonlinear

open PDE.Analysis.Approximation in
open Classical in
/-- Insert the full stopped price for this profile, retaining its independent raw entry. -/
def Budgets.withFullTransport {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile) :
    Budgets D :=
  let entry (axis : Fin 2) (x : ℝ^2) :=
    if x ∈ quadrant then
      P.strainBound + closedPrice (B.forcingInput.transportRatio axis x - P.strainBound)
        (insert (B.finiteRankNonlinear.velocity axis x / x axis)
          {p | RayAverageBound (fun t ↦ B.gradientForcing.strainFreeGradient 0
            (PDE.coordinateLine axis x t)) (x axis) p})
    else B.forcingInput.transportRatio axis x
  { B with forcingInput := { B.forcingInput with transportRatio := entry } }

open PDE.Analysis.Approximation in
/-- Every physical lower bound of the direct and stopped prices fits the effective full entry. -/
theorem Budgets.closedFullTransport {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile)
    (axis : Fin 2) {x : ℝ^2} (hx : x ∈ quadrant) : ClosedRayBound
      (fun t ↦ P.strainBound + B.forcing.strainFreeGradient 0 (PDE.coordinateLine axis x t))
      (x axis) (P.strainBound + B.finiteRankNonlinear.velocity axis x / x axis)
      ((B.withFullTransport P).forcing.transportRatio axis x) := by
  classical
  change ClosedRayBound _ _ _ (if x ∈ quadrant then _ else _)
  rw [ite_eq_left hx, ← closedPrice_fullRay]
  exact closedRayBound_closedPrice _ _ _ _

open PDE.Analysis.Approximation in
/-- A previously valid full table yields the identical budget for all the regional tests. -/
theorem Budgets.withFullTransport_eq {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile)
    (paid : ∀ x ∈ quadrant, ∀ axis : Fin 2,
      P.strainBound + B.finiteRankNonlinear.velocity axis x / x axis ≤
        B.forcing.transportRatio axis x ∨ RayAverageBound
        (fun t ↦ P.strainBound + B.forcing.strainFreeGradient 0 (PDE.coordinateLine axis x t))
        (x axis) (B.forcing.transportRatio axis x)) : B.withFullTransport P = B := by
  classical
  have same : (B.withFullTransport P).forcingInput.transportRatio =
      B.forcingInput.transportRatio := by
    funext axis x
    by_cases hx : x ∈ quadrant
    · change (if x ∈ quadrant then _ else _) = _
      rw [ite_eq_left hx, ← closedPrice_fullRay]
      apply closedPrice_eq
      intro value lower
      apply ClosedRayBound.of_test (paid x hx axis) value
      · exact lower (Set.mem_insert _ _)
      · exact fun p hp ↦ lower (Set.mem_insert_of_mem _ hp)
    · change (if x ∈ quadrant then _ else _) = _
      rw [ite_eq_right hx]
  change { B with forcingInput := { B.forcingInput with
    transportRatio := (B.withFullTransport P).forcingInput.transportRatio } } = B
  rw [same]


/-- Complete the frozen Poisson velocity before forming the gradient and stopped quotient.
The point price uses the sup weight, not the directional seminorm weight. -/
def Budgets.withFrozenPoisson {D : FiniteRankData} (raw : Budgets D) (P : FrozenProfile) :
    Budgets D :=
  let price (f : VelocityComponent) (x : ℝ^2) :=
    |f.supWeight x * D.approx.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x|
  { raw with forcingInput := { raw.forcingInput with
      poissonVelocity := NonlinearTableBudget.pointFloor raw.forcingInput.poissonVelocity price } }

/-- All checks on the profile read one budget: charge its fixed velocity first and form every
dependent quotient from that charge. -/
def Budgets.forProfile {D : FiniteRankData} (raw : Budgets D) (P : FrozenProfile) : Budgets D :=
  (raw.withFrozenPoisson P).withFullTransport P

/-- The common budget covers the weighted, fixed Poisson velocity at the observation itself. -/
theorem Budgets.poissonVelocity_le_forProfile {D : FiniteRankData} (raw : Budgets D)
    (P : FrozenProfile) (f : VelocityComponent) {x : ℝ^2} (hx : x ∈ quadrant) :
    |f.supWeight x * D.approx.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| ≤
      (raw.forProfile P).forcing.poissonVelocity f x :=
  NonlinearTableBudget.le_pointFloor raw.forcingInput.poissonVelocity (fun g y ↦
    |g.supWeight y * D.approx.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream g y|)
    f hx

/-- If the previous effective budget already paid the physical observation, all its entries
survive, including the transport quotient, the gradient and the values off the quadrant. -/
theorem Budgets.forProfile_eq {D : FiniteRankData} (raw : Budgets D) (P : FrozenProfile)
    (paid : ∀ f : VelocityComponent, ∀ x ∈ quadrant,
      |f.supWeight x *
        D.approx.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| ≤
        (raw.withFullTransport P).forcing.poissonVelocity f x) :
    raw.forProfile P = raw.withFullTransport P := by
  change ∀ f : VelocityComponent, ∀ x ∈ quadrant,
    |f.supWeight x * D.approx.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| ≤
      raw.forcingInput.poissonVelocity f x at paid
  have fixed : raw.withFrozenPoisson P = raw := by
    simp only [withFrozenPoisson, NonlinearTableBudget.pointFloor_eq paid]
  exact congrArg (fun budget ↦ Budgets.withFullTransport budget P) fixed

/-- At a single site the exact price is the decay weight times the two atoms and density mass. -/
def Budgets.residualPointMass {D : FiniteRankData} (raw : Budgets D) (P : FrozenProfile)
    (j : Fin 3) (x : ℝ^2) : ℝ :=
  decayWeight j x * D.residualObservationMass P (fun m ↦ raw.spaceTime.coefficient m *
    energyThreshold) (fun W ↦ W.component j x)

/-- Charge the fixed offset once and observe both corners before taking total variation. -/
def Budgets.residualEdgeMass {D : FiniteRankData} (raw : Budgets D) (P : FrozenProfile)
    (j : Fin 3) (x z : ℝ^2) : ℝ :=
  let edge (W : PerturbationState) := W.component j x * holderWeight j x -
    W.component j z * holderWeight j z
  (holderScale j : ℝ) * holderGap j (x - z) * (|edge (P.localResidual D.approx)| +
    D.residualObservationMass P (fun m ↦ raw.spaceTime.coefficient m * energyThreshold) edge)

/-- Insert the physical residual prices on precisely the domains where the analysis uses them. -/
def Budgets.withResidualMass {D : FiniteRankData} (raw : Budgets D) (P : FrozenProfile) :
    Budgets D :=
  { raw with
    forcingInput := { raw.forcingInput with
      residualOperator := NonlinearTableBudget.pointFloor raw.forcingInput.residualOperator
        (raw.residualPointMass P) }
    holderResidualPair := chargeOnOrderedPairs (fun x z ↦ x ∈ quadrant ∧ z ∈ quadrant)
      raw.holderResidualPair (raw.residualEdgeMass P) }

/-- Complete the residual first: every signed regional margin then reads the same charges. -/
def Budgets.forStoppedProfile {D : FiniteRankData} (raw : Budgets D) (P : FrozenProfile) :
    Budgets D := (raw.withResidualMass P).forProfile P

/-- Recover the entire previous budget if both exact residual prices were already covered. -/
theorem Budgets.forStoppedProfile_eq {D : FiniteRankData} (raw : Budgets D) (P : FrozenProfile)
    (point : ∀ j, ∀ x ∈ quadrant,
      raw.residualPointMass P j x ≤ raw.forcingInput.residualOperator j x)
    (edge : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
      raw.residualEdgeMass P j x z ≤ raw.holderResidualPair j x z) :
    raw.forStoppedProfile P = raw.forProfile P := by
  have edges := chargeOnOrderedPairs_eq (region := fun x z ↦ x ∈ quadrant ∧ z ∈ quadrant)
    raw.holderResidualPair (raw.residualEdgeMass P) (fun j x z h ↦ edge j x h.1 z h.2)
  have fixed : raw.withResidualMass P = raw := by
    simp only [withResidualMass, NonlinearTableBudget.pointFloor_eq point, edges]
  exact congrArg (fun budget ↦ Budgets.forProfile budget P) fixed

/-- Price the nonlinear pieces at the observed pair before testing a regional allowance. -/
def Budgets.nonlinearHolder {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile) :
    NonlinearHolderBudget := B.nonlinearTables.holderPieces B.velocity B.poissonError P B.forcing
  B.finiteRankNonlinear B.holderResidualPair

/-- The compact margin includes the nonlinear charge at the same pair as the linear observation. -/
def Budgets.box {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile) : StabilityTables :=
  B.boxInput.withCompactCharge B.boxEdge B.separatedPair.separation (B.nonlinearHolder P).bound

/-- The separated margin retains the assembled nonlinear charge at its actual pair. -/
def Budgets.pricedSeparatedPair {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile) :
    SeparatedPairBudget :=
  { B.separatedPair with
    nonlinear := chargeOnOrderedPairs
      (IsSeparatedPair B.separatedPair.separation B.innerEdge) B.separatedPair.nonlinear
      (B.nonlinearHolder P).bound }

/-- An already paid separated allocation gives exactly the original table everywhere. -/
theorem Budgets.pricedSeparatedPair_eq {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile)
    (paid : ∀ j x z, IsSeparatedPair B.separatedPair.separation B.innerEdge x z →
      x 0 ≤ z 0 → x ≠ z → (B.nonlinearHolder P).bound j x z ≤ B.separatedPair.nonlinear j x z) :
    B.pricedSeparatedPair P = B.separatedPair := by
  unfold pricedSeparatedPair
  rw [chargeOnOrderedPairs_eq _ _ paid]


/-- The exterior margin retains the assembled nonlinear price at its own ordered pair. -/
def Budgets.farPair {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile) : FarPairBudget :=
  { B.farPairInput with
    nonlinear := chargeOnOrderedPairs
      (fun x z ↦ x ∈ farRegion B.innerEdge ∧ z ∈ farRegion B.innerEdge)
      B.farPairInput.nonlinear (B.nonlinearHolder P).bound }

/-- A previously paid allocation preserves the entire raw exterior budget. -/
theorem Budgets.farPair_eq {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile)
    (paid : ∀ j x z, x ∈ farRegion B.innerEdge ∧ z ∈ farRegion B.innerEdge →
      x 0 ≤ z 0 → x ≠ z → (B.nonlinearHolder P).bound j x z ≤ B.farPairInput.nonlinear j x z) :
    B.farPair P = B.farPairInput := by
  unfold farPair
  rw [chargeOnOrderedPairs_eq _ _ paid]

/-- The pointwise coefficient-weighted budget
`∑_m c_m E_* (|F̂_m(0) - F̄_m|(x) + ∫₀^∞ |R^p_m(t)|(x) dt + |J_m|(x))` of the component `j` of the
sum `S` of the contributions of the modes with the densities `R^p_m` of (5.87) at the point `x`,
the envelope of the order zero of the local evolution budget at the coefficient bounds `c_m E_*`:
the bound of `FiniteRankData.enorm_iteratedFDeriv_sum_localResidualTerm_le_of_certificates` of
order zero at the bootstrap threshold, Part I (5.90) with the point kept. The local residual
operator is `R_loc = S - V`, bounded by this and the bound of `V`
(`FiniteRankData.SeparatedSolution.abs_localResidualOperator_mul_le`,
`Stability/ModeErrors.lean`). -/
def Budgets.residualOperatorEnvelope {D : FiniteRankData} (B : Budgets D) (j : Fin 3)
    (x : ℝ^2) : ℝ≥0∞ :=
  B.localEvolution.envelope (fun m ↦ B.spaceTime.coefficient m * energyThreshold) 0 j x

/-- The two-point budget of `S_j ψⱼ` at the pair `x, z`, for the sum `S` of the contributions of the
modes with the densities `R^p_m`: the increment of the local evolution budget at the coefficient
bounds `c_m E_*` with the Hölder weight `ψⱼ`, the smaller of the bound by the values at the two
points and the bound by the mean value theorem on the segment, from the envelopes of the orders
zero and one. It is the bound of `FiniteRankData.enorm_sub_sum_localResidualTerm_mul_le` at the
bootstrap threshold, the form of the weighted `L∞` and `C¹` bounds from which Part I,
Section 5.8 derives the Hölder estimate of `R_loc,i ψᵢ`. With the two-point bound of the velocity
part `V` it bounds `R_loc = S - V`
(`FiniteRankData.SeparatedSolution.enorm_sub_localResidualOperator_mul_le`). This gives an
alternative sufficient check for the assembled edge (`Budgets.PaysResidualPrice`). -/
def Budgets.residualOperatorIncrement {D : FiniteRankData} (B : Budgets D) (j : Fin 3)
    (x z : ℝ^2) : ℝ≥0∞ :=
  B.localEvolution.increment (fun m ↦ B.spaceTime.coefficient m * energyThreshold)
    (holderWeight j) j x z

/-- The (D.14a) residual envelope, including the Poisson term on each leg. Use either rectangular
path or the old direct bound, whichever costs least. -/
def Budgets.residualPairBound {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile) (j : Fin 3)
    (x z : ℝ^2) : ℝ≥0∞ :=
  PDE.Analysis.twoPathBound (fun a b ↦ B.residualOperatorIncrement j a b + ENNReal.ofReal
    (P.remainderHolderBound D.approx B.velocity 2 j a b B.localEvolution.modeErrorBound))
    x z !₂[z 0, x 1] !₂[x 0, z 1]

/-- Price an observed edge at a fixed time using the initial mismatch, stopping jump and
exact spatial difference of the evolution density, independently of coefficient history. -/
noncomputable def FiniteRankData.prefixEdgePrice (D : FiniteRankData) (P : FrozenProfile)
    (c : D.Mode → ℝ) (t : ℝ) (j : Fin 3) (x z : ℝ^2)
    (flow : D.Mode → ℝ → PerturbationState :=
      fun m ↦ P.localEvolutionResidual (D.solution m) (D.solutionStream m)) : ℝ :=
  let edge := fun H : PerturbationState ↦ H.component j x * holderWeight j x -
    H.component j z * holderWeight j z
  ∑ m, c m * (|edge (D.solution m 0 - D.range P m)| + |edge (D.jump m)| +
    ∫ s in 0..t, |edge (flow m s)|)

/-- Choose between the derivative/Poisson price and the uniform stopped-edge price. Each
rectangular alternative uses two legs from the same path at the same time. -/
noncomputable def Budgets.assembledResidualPairBound {D : FiniteRankData} (B : Budgets D)
    (P : FrozenProfile) (j : Fin 3) (x z : ℝ^2) : ℝ≥0∞ :=
  min (B.residualPairBound P j x z) (⨆ t : Set.Ici (0 : ℝ), PDE.Analysis.twoPathBound
    (fun u v ↦ ENNReal.ofReal (D.prefixEdgePrice P
      (fun m ↦ B.spaceTime.coefficient m * energyThreshold) t j u v)) x z !₂[z 0, x 1] !₂[x 0, z 1])

/-- The derivative/Poisson and stopped path prices give an alternative sufficient test for
the assembled edge. The sign of the cap is separate because `ENNReal.ofReal` clips it. -/
def Budgets.PaysResidualPrice {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile)
    (j : Fin 3) (x z : ℝ^2) (cap : ℝ) : Prop :=
  ENNReal.ofReal (holderScale j * holderGap j (x - z)) *
      (ENNReal.ofReal |(P.localResidual D.approx).component j x * holderWeight j x -
        (P.localResidual D.approx).component j z * holderWeight j z| +
        B.assembledResidualPairBound P j x z) ≤ ENNReal.ofReal cap ∧ 0 ≤ cap

/-- Normalized edge of the assembled field in (D.14a), with the two weighted values subtracted
before taking the absolute value. Only continuous tests observed after every stop are needed. -/
def Budgets.TestsResidualEdge {D : FiniteRankData} (B : Budgets D) (P : FrozenProfile)
    (j : Fin 3) (x z : ℝ^2) (cap : ℝ)
    (response : (D.Mode → ℝ → ℝ) → ℝ → PerturbationState :=
      fun a t ↦ P.localResidualOperator (residualOperator P D a t) (D.duhamelSum a t)) : Prop :=
  let edge := fun H : PerturbationState ↦ H.component j x * holderWeight j x -
    H.component j z * holderWeight j z
  ∀ t, 0 ≤ t → (∀ m, D.stoppingTime m ≤ t) → ∀ a : D.Mode → ℝ → ℝ,
    (∀ m, Continuous (a m)) → (∀ m s, |a m s| ≤ B.spaceTime.coefficient m * energyThreshold) →
    (holderScale j : ℝ) * holderGap j (x - z) * |edge (P.localResidual D.approx) -
      edge (response a t)| ≤ cap

/-- The zero history is an admissible test at the sum of the absolute stopping times. -/
theorem Budgets.TestsResidualEdge.nonneg {D : FiniteRankData} {B : Budgets D} {P : FrozenProfile}
    {j : Fin 3} {x z : ℝ^2} {cap : ℝ} {response : (D.Mode → ℝ → ℝ) → ℝ → PerturbationState}
    (h : B.TestsResidualEdge P j x z cap response)
    (hc : ∀ m, 0 ≤ B.spaceTime.coefficient m) : 0 ≤ cap := by
  let t := ∑ m, |D.stoppingTime m|
  have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs m : D.stoppingTime m ≤ t := (le_abs_self _).trans (Finset.single_le_sum
    (fun i _ ↦ abs_nonneg (D.stoppingTime i)) (Finset.mem_univ m))
  exact (mul_nonneg (mul_nonneg (holderScale_nonneg j) (holderGap_nonneg j _)) (abs_nonneg _)).trans
    (h t ht hs (fun _ _ ↦ 0) (fun _ ↦ continuous_const) (fun m _ ↦ by
      simpa only [abs_zero] using mul_nonneg (hc m) energyThreshold_nonneg))

/-- Both rectangular paths stay in the quadrant. Bounds on their weighted residual increments
therefore give the joint mode and Poisson cost, also for the relaxed cylinder coefficients. -/
theorem Budgets.enorm_sub_le_residualPairBound {D : FiniteRankData} {B : Budgets D}
    {P : FrozenProfile} {j : Fin 3} {G : ℝ^2 → ℝ} {c : ℝ≥0∞}
    (h : ∀ a ∈ quadrant, ∀ b ∈ quadrant, ‖G a - G b‖ₑ ≤ c * (B.residualOperatorIncrement j a b +
      ENNReal.ofReal (P.remainderHolderBound D.approx B.velocity 2 j a b
        B.localEvolution.modeErrorBound))) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) :
    ‖G x - G z‖ₑ ≤ c * B.residualPairBound P j x z := by
  simp only [← eDist_eq_eNorm_sub] at h ⊢
  exact PDE.Analysis.edist_le_twoPathBound h hx hz
    (show !₂[z 0, x 1] ∈ quadrant from ⟨by simpa using hz.1, by simpa using hx.2⟩)
    (show !₂[x 0, z 1] ∈ quadrant from ⟨by simpa using hx.1, by simpa using hz.2⟩)

/-- **The structural hypotheses on the finite-rank data**: what the analysis needs of the velocity
approximation, of the approximate space-time solutions and of the tables, beyond numerical
inequalities. They are qualitative properties of the chosen data, as `FrozenProfile.Spec` is for
the profile: the modes of the velocity approximation, asked to be the fields of Part I,
Section 4.3 of stored parameters, and the order of their radii, from which its regularity at
the origin is proved (`FiniteRankData.Spec.approximation`), the separated representation of the
approximate space-time solutions, and the definition of the tables of the whole quadrant as the
glued tables. Apart from the order of the radii, the support bound `L₂ < 10¹⁶` of (4.22c) in
the structure of the approximate space-time solutions and the boundedness of the strain-free
gradient tables on the box, no field compares numbers. -/
structure FiniteRankData.Spec (D : FiniteRankData) (P : FrozenProfile) (B : Budgets D) :
    Prop where
  /-- The coefficient tables of the final inequalities on the whole quadrant are the tables of the
  box glued with the bound formulas beyond the box and beyond its close pairs. This is a definition,
  not an inequality: it records how the verification of Supplementary material I, Section 8 covers
  the quadrant. -/
  stability_eq : B.stability = (B.box P).glue P (B.residual P) B.forcing D.approx B.velocity
    B.rate B.boxEdge B.innerEdge (B.pricedSeparatedPair P) (B.farPair P)
  /-- The radii of the far field of the velocity approximation are positive and increasing,
  Part I (4.39a) and (C.11). -/
  radii : D.velocityModes.HasIncreasingRadii
  /-- The modes of the velocity approximation are the fields of Part I, Section 4.3 of the stored
  parameters, (4.44)-(4.45) with the cutoffs (4.30), (4.33) and (4.39a), in the order of the
  labels of Appendix C.2.1, and the kernels of its functionals are those of (4.26), (4.32),
  (4.35), (4.44) and (4.45) of the same parameters. This is a definition, not an inequality: it
  records which fields the computation of Part I multiplies by which functionals. -/
  modes : D.approx.HasModes D.velocityModes
  /-- The approximate space-time solutions have a separated representation with `C³` spatial
  states and coefficients with one jump at the stopping time. -/
  separated : D.HasSeparatedModes
  /-- The structure of the approximate space-time solutions: vanishing orders, symmetry,
  regularity and support as in Part I (4.22), and the stream functions and the dependence on time
  that the proof uses and (4.22) does not state. -/
  spaceTimeSpec : SpaceTimeSpec P D B.spaceTime
  /-- The local residuals of the modes are separated in time, and the initial mismatches and the
  jumps are twice continuously differentiable on the quadrant. -/
  localEvolutionSpec : LocalEvolutionSpec P D
  /-- The tables of the strain-free gradient `(|U_x - U_x(0)|, |V_x|, |U_y|)` of the combined
  velocity, the quantities of Part I (5.108), are bounded on the box `[0, Y]²` of the quadrant.
  With the far-field inequalities, which bound them by numbers beyond the box, the velocity gradient
  stays bounded while `E₄ < E_*`: the velocity part of the continuation criterion of local
  well-posedness, Part I (4.60), which asks the time integrability of the gradients of both the
  velocity and the temperature. The papers do not state this boundedness. -/
  strainFreeGradient_bounded : ∃ M : ℝ, ∀ j, ∀ x ∈ quadrant, x 0 ≤ B.boxEdge →
    x 1 ≤ B.boxEdge → B.forcing.strainFreeGradient j x ≤ M

/-- **The velocity estimates**: Part II, Lemma 2.3 for the velocity approximation of `D` with the
tables of `B`. This hypothesis is not an inequality between numbers or tables: it is a family of
bounds, with tables as constants, for every vorticity of a class. In the papers it is proved in
Part II, Section 4, from computed integrals of the kernels and the sharp Hölder estimates of
Part I, Section 3. That proof is not part of this library, so the estimates are a hypothesis of
their own, apart from the numerical bounds. The bounds of Part I that rest on them, the
coefficient table of the velocity remainder under `E₃` (5.60)-(5.61) and the term-by-term bound
of the nonlocal terms of (D.2), are theorems (`Certificates.velocityRemainder`,
`Stability/RemainderTables.lean`). -/
structure VelocityEstimates (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D) : Prop where
  /-- The velocity remainder bounds of Part II, Lemma 2.3, with the bounds of the functionals,
  Part I (5.65)-(5.66). -/
  velocity : VelocityCertificates D.approx B.velocity

/-- The decaying-weight estimate gives a finite reference price for any directional parameters.
The completed forcing table dominates the least such price, not necessarily the raw table. -/
theorem VelocityEstimates.velocityRemainder {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (h : VelocityEstimates P D B) : D.approx.IsRemainderBound B.forcing.vorticityVelocity := by
  let factor := controlFactor B.velocity.gamma
  have hone : 1 ≤ factor := le_max_left ..
  have reference : D.approx.IsRemainderBound (fun f x ↦ max (B.velocity.sup f 0 x) 0 * factor) := by
    intro state stream energy he ho hs hE x hx f
    have bound := velocityControl_decayWeight_le_controlFactor_mul (γ := B.velocity.gamma) ho hE f
    have est := h.velocity.sup_le_of_control f 0 ho hs hx (mul_nonneg (zero_le_one.trans hone) he)
      bound
    simpa only [mul_assoc] using est
  exact reference.physical.mono fun _ hx f ↦ B.forcingInput.physicalRemainderPrice_le D.approx hx f

/-- **The numerical bounds** of Chen and Hou's proof for the profile `P`, the finite-rank data `D`
and the budgets `B`: one field per family of inequalities of Part I, Appendix D and of Part II,
the relation between the coefficient budgets of the velocity and space-time families, and the
comparisons between tables. The assembled residual edge of (D.14a) is tested on independent
capped continuous histories; a compatible rectangular allowance suffices. The other rows
compare numbers or tables; (D.18) uses only the order-zero integrals of the fixed modes. The
edge of the box of the mesh is `B.boxEdge` and the edge of the inner box of the separated pairs is
`B.innerEdge`. -/
structure NumericalBounds (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D) : Prop where
  /-- The scalar inequalities of Part I, Appendix D.1. -/
  scalar : ScalarCertificates P B.rate B.strainDamping B.scalar
  /-- The corrected axis comparison and the elliptic norm of the frozen Poisson error. -/
  residualInputs : FrozenResidualChecks P D.approx (B.residual P)
  /-- The bounds of the approximate space-time solutions, Part I (4.20) and Part II, Section 3. -/
  spaceTimeBounds : SpaceTimeBounds P D B.strainDamping B.spaceTime
  /-- The coefficient budgets `c_m` of the modes dominate the constants that the analysis proves for
  the coefficients under `E₄ < E_*`: for a functional of the velocity approximation the constant
  `cᵢ` of `VelocityCertificates.kernel_le`, which is nonnegative; for the strain mode `μ₅`; for
  the nonlinear modes the coefficients `γ_k` of the scalar inequalities. The `c_m` are the constants
  of `|b_m| ≤ c_m E_*`, Part I (5.89), and enter (D.18) (`SpaceTimeBounds.orderZero_lt`).
  The paper prints `μ₅ = 76`, Part I (5.82). For the nonlinear modes (5.84) gives `c = 400 E_*`
  and `800 E_*` in (5.89), and (5.83) the larger `5 μ₆`, `10 μ₆`; here the budgets of the
  nonlinear modes are at least the coefficients `γ_k` of the budget, whatever these are. Of the
  choices that the printed upper bounds of (5.84) alone guarantee, `γ = (400 E_*, 800 E_*)`, for
  which the scalar rows are these bounds (`nonlinearModes_iff_printed`), asks the least of them;
  for a given profile smaller coefficients may meet the rows. -/
  coefficient_ge : (∀ i, 0 ≤ B.velocity.functional i ∧
      B.velocity.functional i ≤ B.spaceTime.coefficient (.inl (some i))) ∧
    (vorticityStrainScale : ℝ) ≤ B.spaceTime.coefficient (.inl none) ∧
    ∀ k, B.scalar.nonlinearMode k ≤ B.spaceTime.coefficient (.inr k)
  /-- The final inequalities (D.4), (D.6), (D.10), (D.16) and the links (D.2), (D.3), (D.5), (D.7),
  (D.9), (D.12), (D.13), (D.15) of their tables, on the box `[0, Y]²` and on its ordered pairs at
  distance below the separation `ρ`. Part I, Appendix D.1. For the mesh of the paper `Y` is the last
  knot `y_{N-1} > 10^{15}` and `ρ = R₁ = 5000`, Supplementary material I (8.4). -/
  box : BoxCertificates P (B.residual P) B.forcing D.approx B.velocity B.rate (B.box P) B.boxEdge
    B.separatedPair.separation
  /-- The one-point final inequalities (D.4), (D.6), (D.10) beyond the box, from finitely many
  far-field numbers. Supplementary material I, Section 8.6. The paper prints their limits (D.11) and
  no values. -/
  farField : FarFieldCertificates P (B.residual P) B.forcing B.farField B.rate B.boxEdge
  /-- The two-point final inequality (D.16) on the pairs at distance at least `ρ` with one point in
  the inner box `[0, Y₂]²`. Supplementary material I, Section 8.8. The paper takes `ρ = R₁ = 5000`
  and `Y₂ = y_{N₂-1}` with `N₂ = 730`, (8.4). -/
  separatedPair : SeparatedPairCertificates P D.approx B.velocity (B.pricedSeparatedPair P) B.rate
    B.boxEdge B.innerEdge
  /-- The two-point final inequality (D.16) on the pairs with both points outside the inner box
  `[0, Y₂]²`. Supplementary material I, Section 8.7. The paper prints `y_{N₂-1} > 10^{12}`,
  Section 8, case (b). -/
  farPair : FarPairCertificates P D.approx B.velocity (B.farPair P) B.rate B.innerEdge
  /-- The polar form (8.51), angular enclosures and comparisons at the outer edge for the
  one-point velocity and strain. The mesh witnesses for (8.68) are optional. -/
  profileVelocity : ProfileVelocityBounds P B.profileVelocity B.farField
    B.boxEdge B.innerEdge
  /-- The remaining forcing prices (strain-free gradient, finite-rank nonlinearity and residual
  operator) are nonnegative. The velocity and transport prices have sign proofs from their
  bounding properties; `Certificates.forcing_nonneg` assembles these conclusions. -/
  forcingTables_nonneg : ∀ x ∈ quadrant, (∀ j, 0 ≤ B.forcing.strainFreeGradient j x) ∧
    ∀ i, 0 ≤ B.forcing.finiteRankNonlinear i x ∧ 0 ≤ B.forcing.residualOperator i x
  /-- The parameters `γ₁`, `γ₂` of the velocity control are at most `1/τ₁` and `g₁(0, 1)/τ₁`. Then
  the control of Part II, Lemma 2.3 with the weight `φ₁` is at most `E₁`, by
  `[ω₁ ψ₁]_{C_x^{1/2}} ≤ τ₁ E₁` and `[ω₁ ψ₁]_{C_y^{1/2}} ≤ τ₁ g₁(0, 1)⁻¹ E₁`, Part I (5.26). The
  paper prints `τ₁ = 5`, Part I (C.5). -/
  velocityGamma_le : B.velocity.gamma 0 ≤ 1 / holderCoupling ∧
    B.velocity.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling
  /-- Price the physical finite-rank nonlinearity on all nominal test histories. The comparison
  envelope in the premise is a theorem of the sibling input tables, not an extra numerical input.
  An unconditional physical price discharges the field without using that premise. -/
  finiteRankNonlinear :
    P.HasNominalFiniteRankPrice D (fun m ↦ B.spaceTime.coefficient m * energyThreshold)
      (B.finiteRankNonlinear.nominalEnvelope P B.forcing) →
    P.HasNominalFiniteRankPrice D (fun m ↦ B.spaceTime.coefficient m * energyThreshold)
      B.forcing.finiteRankNonlinear
  /-- The budgets `Γ_k`, `N_k` and `N_{Ŵ₂,ode}` of the four strain inequalities dominate the
  integrals that bound the forcing of the strain functionals, and the part of `c_ω(ω₁)` near the
  origin is at most `(μ₅ - μ₅₁) E₄`. Part I, Appendix D.1.3 with (D.17), and (5.82). The paper
  prints `μ₅ = 76` and `μ₅₁ = 61.6`, Part I (C.5). -/
  strain : StrainBounds P D B.strainDamping B.scalar (B.residual P) B.spaceTime B.forcing
  /-- The localized norms of the remainder `ε̄₁` of the Poisson error of the profile that the
  velocity estimates read: sup norms on the regions, Hölder seminorms on the singular regions and on
  the half-plane, the functionals of the velocity approximation, the strain `u_x(ε̄)(0)` and
  `ε̄_xy(0)`. Part II, Lemma 2.3 and Section 4.7; Part I (5.95). The paper prints no values. -/
  poissonError : PoissonErrorCertificates P D.approx B.velocity B.poissonError
  /-- At every point of the quadrant the tables of `|Ŵ₂ⱼ|` and of `|∂ₗŴ₂ⱼ|` dominate `E_* ∑_m c_m`
  times the time-integrated budgets of the modes (order `0`) and of the same coordinate derivative.
  Part I (5.90), second line. The paper states the bound for `k + ℓ ≤ 5` and verifies
  `|Ŵ_{2,i}| < 100 E_*`, (D.18); it prints no table. The table of `|∂ₗŴ₂ⱼ|` is compared with the
  budget of the same coordinate derivative, not of the full gradient: in (D.3) it is multiplied by
  the velocity table and the decaying weight `φⱼ`, which grows like `|x₁|^{-1/2}` at the axis, where
  `∂ᵧF̂_{m,j}` vanishes and the full gradient does not. A gradient floor there would make the
  finite-rank nonlinear table unbounded near the axis. Since the modes are supported in `[0, L₂]²`,
  the tables can be chosen zero beyond that square, and the directional tables can be chosen to
  vanish at the axis where the derivative does. -/
  range_ge : ∀ j, ∀ x ∈ quadrant,
    energyThreshold * ∑ m, B.spaceTime.coefficient m * B.spaceTime.derivative m j 0 x ≤
        B.finiteRankNonlinear.range j x ∧
      ∀ l, energyThreshold *
          ∑ m, B.spaceTime.coefficient m * B.spaceTime.partialDerivative m j l x ≤
        B.finiteRankNonlinear.rangeDeriv j l x
  /-- Each table of the nonlinear terms is bounded by a formula of the paper in certified
  quantities: time integrals over the approximate space-time solutions, maxima of tables on
  segments, and comparisons of the tables of the combined velocity and of the pieces of the
  two-point forcing (D.14) with the formulas. Part I (5.93), (5.96), (5.110) and (D.14);
  Supplementary material I, Sections 8.1, 8.2 and 8.5. The paper prints no tables. -/
  nonlinearPointInputs : NonlinearPointInputs D B.spaceTime
    B.forcing B.finiteRankNonlinear B.nonlinearTables

/-- **The certificate bundle**: the structural hypotheses `D.Spec P B` on the finite-rank data, the
velocity estimates `VelocityEstimates P D B` and the numerical bounds `NumericalBounds P D B`. The
analysis takes all its inputs beyond `P.Spec` from this bundle; its fields are the fields of the
three parts. -/
structure Certificates (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D) : Prop
    extends D.Spec P B, VelocityEstimates P D B, NumericalBounds P D B where
  /-- The transport comparison in the analysis budget, supplied by `ofProfile`. -/
  fullTransport : ∀ x ∈ quadrant, ∀ axis : Fin 2, PDE.Analysis.Approximation.ClosedRayBound
    (fun t ↦ P.strainBound + B.forcing.strainFreeGradient 0 (PDE.coordinateLine axis x t))
    (x axis) (P.strainBound + B.finiteRankNonlinear.velocity axis x / x axis)
    (B.forcing.transportRatio axis x)
  /-- The fixed Poisson price is covered by construction at the effective budget. -/
  poissonVelocity_ge : ∀ f : VelocityComponent, ∀ x ∈ quadrant,
    |f.supWeight x * D.approx.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| ≤
      B.forcing.poissonVelocity f x
  /-- At every site the decaying table pays the stopped numerical brackets less their single
  assembled Poisson velocity action. Test continuous nominal histories after all mode stops;
  the prefix comparison gives all earlier times and all relaxation scales. Part I (5.86)–(5.90)
  groups the velocity error into `U_A`. The effective allowance includes the exact mass. -/
  residualOperator_ge : ∀ j, ∀ x ∈ quadrant, ∀ t, 0 ≤ t → (∀ m, D.stoppingTime m ≤ t) →
    ∀ a : D.Mode → ℝ → ℝ, (∀ m, Continuous (a m)) →
      (∀ m s, |a m s| ≤ B.spaceTime.coefficient m * energyThreshold) →
      |(D.tabulatedResidual P a t).component j x| * decayWeight j x ≤ B.forcing.residualOperator j x
  /-- Part I (D.14a): one allowance for the signed assembled edge, tested on independently
  capped continuous histories after all stops. Subtract the assembled Poisson velocity once
  from the numerical brackets; this gives the physical residual on the open quadrant. -/
  holderResidualEdge : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    B.TestsResidualEdge P j x z (B.holderResidualPair j x z) (D.tabulatedResidual P)

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- The nominal local tables pay for both velocity envelopes by construction. -/
theorem Certificates.nonlinearEnvelopeInputs (C : Certificates P D B) :
    NonlinearEnvelopeInputs P D B.velocity B.poissonError B.spaceTime B.forcing
      B.finiteRankNonlinear B.nonlinearTables where
  toNonlinearPointInputs := C.nonlinearPointInputs
  transportRatio_ge := C.fullTransport
  strainFreeRatio_ge _x hx axis :=
    B.gradientForcing.closedRay_withRayPrice B.finiteRankNonlinear axis hx
  strainFreeGradient_ge k _x hx := NonlinearTableBudget.le_pointFloor
    (B.forcingInput.withPhysicalRemainder D.approx).strainFreeGradient
    (fun i ↦ B.nonlinearTables.velocityEnvelope B.velocity B.poissonError
      (B.forcingInput.withPhysicalRemainder D.approx) (gradientComponent i)) k hx
  velocity_ge l _x hx := NonlinearTableBudget.le_pointFloor B.finiteRankInput.velocity
    (fun i ↦ B.nonlinearTables.velocityEnvelope B.velocity B.poissonError B.forcing
      (planarComponent i)) l hx

/-- Complete the nominal velocity and pair comparisons from the remaining observations. -/
theorem Certificates.nonlinearTables (C : Certificates P D B) :
    NonlinearTableCertificates P D B.velocity B.poissonError B.spaceTime B.forcing
      B.finiteRankNonlinear (B.nonlinearHolder P) B.nonlinearTables :=
  C.nonlinearEnvelopeInputs.holderPieces B.holderResidualPair

/-- The fixed profile's weighted decay and growth prices are exact. Only the undivided axis
comparison and the Poisson norm are needed to recover the full residual certificate. -/
theorem Certificates.residual (C : Certificates P D B) :
    ResidualCertificates P D.approx (B.residual P) where
  toFrozenResidualChecks := C.residualInputs
  decay _ _ _ := le_rfl
  grow _ _ _ := le_rfl

/-- The least physical price is nonnegative, so the completed coefficient is nonnegative
throughout the quadrant, independently of the supplied allowance. -/
theorem Budgets.vorticityVelocity_nonneg {D : FiniteRankData} (B : Budgets D) {x : ℝ^2}
    (hx : x ∈ quadrant) (f : VelocityComponent) : 0 ≤ B.forcing.vorticityVelocity f x :=
  (le_max_left _ _).trans (B.forcingInput.physicalRemainderPrice_le D.approx hx f)

/-- The sup weights `ρ_f` are nonnegative: sums of powers of `|x|` with nonnegative
coefficients. -/
private theorem supWeight_nonneg (f : VelocityComponent) (x : ℝ^2) : 0 ≤ f.supWeight x := by
  have hv : 0 ≤ velocityWeight x :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (Real.rpow_nonneg (norm_nonneg x) _)
  have hh : 0 ≤ holderWeight 0 x := Finset.sum_nonneg fun k _ ↦ mul_nonneg
    (by fin_cases k <;> norm_num [holderWeightCoeff]) (Real.rpow_nonneg (norm_nonneg x) _)
  cases f <;> first | exact hv | exact hh

namespace Certificates

/-- The bound `|U_{FM,f}(y)|` of the finite-mode velocity is nonnegative. -/
theorem finiteModeValue_nonneg (C : Certificates P D B) (f : VelocityComponent) {y : ℝ^2}
    (_hy : y ∈ quadrant) :
    0 ≤ B.nonlinearTables.finiteModeValue B.velocity B.poissonError f y := by
  unfold NonlinearTableBudget.finiteModeValue NonlinearTableBudget.functionalBound
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg (C.coefficient_ge.1 i).1 energyThreshold_nonneg)
      ((abs_nonneg _).trans (C.poissonError.functional i))) (abs_nonneg _))
    (mul_nonneg ((abs_nonneg _).trans C.poissonError.mixed) (abs_nonneg _)))
    ENNReal.toReal_nonneg

/-- The tables of the strain-free velocity are nonnegative: they dominate the velocity envelope,
whose parts are nonnegative. -/
theorem finiteRankVelocity_nonneg (C : Certificates P D B) (l : Fin 2) {y : ℝ^2}
    (hy : y ∈ quadrant) : 0 ≤ B.finiteRankNonlinear.velocity l y := by
  refine le_trans ?_ (C.nonlinearTables.velocity_ge l y hy)
  unfold NonlinearTableBudget.velocityEnvelope
  exact add_nonneg (div_nonneg (add_nonneg (mul_nonneg (B.vorticityVelocity_nonneg hy _)
    energyThreshold_nonneg) ((abs_nonneg _).trans (C.poissonVelocity_ge _ y hy)))
    (supWeight_nonneg _ _)) (C.finiteModeValue_nonneg _ hy)

/-- The tables of the forcing budget are nonnegative at every point of the quadrant: the
coefficient table of the velocity remainder by `vorticityVelocity_nonneg`; the tables of the
transport ratios `|U/x₁|` and `|V/x₂|` because they dominate the nonnegative strain bound
`a = μ₆ E_* + |u_x(ε̄)(0)|` plus a nonnegative table of `|Ũ|` divided by a positive coordinate or
a prefix average of nonnegative gradient costs on the segment to the axis or to the boundary
(`NonlinearTableCertificates.transportRatio_ge`); the frozen Poisson price by `poissonVelocity_ge`;
and the other tables by `forcingTables_nonneg`. -/
theorem forcing_nonneg (C : Certificates P D B) : B.forcing.Nonneg := by
  intro x hx
  obtain ⟨h3, h4⟩ := C.forcingTables_nonneg x hx
  refine ⟨B.vorticityVelocity_nonneg hx, fun f ↦ (abs_nonneg _).trans
    (C.poissonVelocity_ge f x hx), ?_, h3, h4⟩
  have ha : 0 ≤ P.strainBound := by
    unfold FrozenProfile.strainBound
    have : (0 : ℝ) ≤ scalarScale 2 := by norm_num [scalarScale]
    have := energyThreshold_nonneg
    positivity
  intro axis
  have pos : 0 < x axis := by
    fin_cases axis
    · exact hx.1
    · exact hx.2
  apply C.nonlinearTables.transportRatio_ge x hx axis
  · exact add_nonneg ha (div_nonneg (C.finiteRankVelocity_nonneg axis hx) pos.le)
  · intro price paid
    exact paid.nonneg pos (fun _ ht ↦
      add_nonneg ha ((C.forcingTables_nonneg _ (coordinateLine_mem_quadrant axis hx ht)).1 0))

end Certificates

/-- The space-time family of the bundle: its structural part and its bounds. -/
theorem Certificates.spaceTime (C : Certificates P D B) :
    SpaceTimeCertificates P D B.strainDamping B.spaceTime :=
  ⟨C.spaceTimeSpec, C.spaceTimeBounds⟩

end Boussinesq.BoundaryBlowup
