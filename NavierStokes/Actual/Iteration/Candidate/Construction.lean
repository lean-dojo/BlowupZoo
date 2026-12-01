/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Cycle.Parameters
import NavierStokes.Iteration.Cycle.PhysicalPrefixes
import NavierStokes.Iteration.Cycle.State.Coherence
import NavierStokes.Actual.Initial.Mean.Equation
import NavierStokes.Actual.Iteration.Ledger
import NavierStokes.Actual.Carrier.Geometry
import NavierStokes.Actual.Mean.PhysicalData
import NavierStokes.Actual.Mean.StageData
import NavierStokes.Iteration.Mixed.CandidateAssembly
import NavierStokes.Actual.Cycle.ResidualBounds
import CAS.ExactTactic
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# The cycle iteration and its chart fields

The correction iteration `cycle B N0` starts from the initialized primary choice at slow-base
budget `B` and band threshold `N0` and applies the fixed cycle parameters once per cycle
(Definition 9.4 and Proposition 9.6). The phase carriers stay the same along the iteration,
so every cycle state is represented by its coefficients (`cycle_representation`). The common
threshold `qbig = Q(firstBand)` plays the role of Lemma 9.7, and `selectedBudget`,
`selectedThreshold` fix the parameters used by the final candidate.

Each stage is then expressed in the polar charts `(a, i)` at band `n`: the base, the waves,
the mean stream `Ψ_j eθ`, the direct angular mean and the mean pressure. The physical mean
fields are read through one atlas, so sums and differences of stages keep the absolute mean
and pressure. `SelectedCandidateAssembly` compares these chart expressions with the physical
stage sequences. The power identities of `Q n` are closed by SymLean's `cas` tactic.

## Main definitions

* `cycle`: the correction iteration.
* `qbig`: the common threshold of Lemma 9.7.
* `selectedBudget`, `selectedThreshold`: the parameters of the final candidate.
* `streamMeanStages`, `angularMeanStages`, `pressureMeanStages`: the mean stages.
* `chartPotentialParts`, `chartPressureStages`: the stages in the polar charts.

## Main results

* `cycle_representation`: every cycle state is represented by its coefficients.
* `streamMeanStages_curl_on_chart`: the curl of the mean stream stage in a chart.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.6: every stage uses the same base, primary amplitudes, supports and inverse
  operators; Lemma 9.7: one threshold `qbig` for every stage.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.SelectedCandidateConstruction

open Set Function Filter ProblemStatement
open CorrectionState CorrectionStep
open CorrectionInitialization.SelectedPrimary
open scoped ContDiff Topology BigOperators

universe u

/-- A slow point together with the time-like coordinate. -/
abbrev Full := Point × ℝ

/-- The cycle parameters used in every cycle, the fixed parameters of `SelectedCycleParameters`. -/
noncomputable def parameters (B N0 : ℕ) : CycleParameters (Index B N0) :=
  SelectedCycleParameters.fixedParameters B N0

/-- The constant sequence of cycle parameters. -/
noncomputable def parameterSequence (B N0 : ℕ) : ℕ → CycleParameters (Index B N0) :=
  fun _ ↦ parameters B N0

/-- The cycle states of the correction iteration, starting from the initialized cycle state and
applying the fixed parameters once per cycle. -/
noncomputable def cycle (B N0 : ℕ) : ℕ → CycleState (Index B N0) :=
  CycleState.iterate (parameterSequence B N0) (commonContext B)
    (SelectedInitialization.initialCycleState B N0)

/-- Every cycle state is represented by its coefficients and its axisymmetric alias: each
cycle keeps the carrier of the primary tangent block of each label, so the signed block
has the carrier of the current block. -/
theorem cycle_representation (B N0 j : ℕ) :
    CycleRepresentation (cycle B N0 j).coefficients (cycle B N0 j).state
      (cycle B N0 j).axisymmetricAlias := by
  have hcarrier (j : ℕ) (l : Index B N0) : LabelSumBounds.SameCarrier
      ((cycle B N0 j).coefficients.blocks l) (SelectedInitialization.tangentBlock l) := by
    induction j with
    | zero => exact SelectedInitialization.primary_tangent_carrier l
    | succ j ih => exact ⟨ih.frequency, ih.phase, ih.angular⟩
  exact CycleState.iterate_representation (parameterSequence B N0) (commonContext B)
    (SelectedInitialization.initialCycleState B N0)
      (SelectedInitialization.initialCycleState_represents B N0)
    (fun j l ↦ SelectedCycleParameters.fixedParameters_signed_carrier _ _ l (hcarrier j l)) j

/-- The first band of every physical stage: at least `4` and at least the band floor of the
primary choice. -/
noncomputable def firstBand (B N0 : ℕ) : ℕ := max 4 (SelectedCycleParameters.bandFloor B N0)

/-- The first band is at least `4`. -/
theorem four_le_firstBand (B N0 : ℕ) : 4 ≤ firstBand B N0 := le_max_left _ _

/-- The common threshold `qbig = Q(firstBand)` of Lemma 9.7: every finite stage is defined on
`0 < q < qbig`. -/
noncomputable def qbig (B N0 : ℕ) : ℝ := ChartScales.Q (firstBand B N0)

/-- The threshold `qbig` is positive. -/
theorem qbig_pos (B N0 : ℕ) : 0 < qbig B N0 := ChartScales.Q_pos _

/-- One extra comparison band keeps every native point with `q/Q < 2`
inside the original raw field's validity domain. -/
noncomputable def residualBand (B N0 : ℕ) : ℕ := firstBand B N0 + 1

/-- The first band is at most the residual band. -/
theorem firstBand_le_residualBand (B N0 : ℕ) : firstBand B N0 ≤ residualBand B N0 := Nat.le_succ _

/-- `2 Q(residualBand) = qbig`, since `Q n = 2⁻ⁿ`. -/
theorem two_mul_Q_residualBand (B N0 : ℕ) :
    2 * ChartScales.Q (residualBand B N0) = qbig B N0 := by
  change 2 * (2 : ℝ) ^ (-((firstBand B N0 + 1 : ℕ) : ℝ)) =
    (2 : ℝ) ^ (-(firstBand B N0 : ℝ))
  cas

/-- The physical domain `0 < q < qbig` before the singular time, on which every stage is smooth. -/
noncomputable def physicalDomain (B N0 : ℕ) : Set SpaceTime :=
  CutStageEstimates.physicalSublevel h (qbig B N0)

/-! ## The selected parameters -/

/-- The selected slow-base budget. The budget `B` is a lower bound for the first cutoff scale of the
slow base, and `0` imposes none. -/
noncomputable def selectedBudget : ℕ := 0

/-- The selected band threshold, the starting threshold for the request `0`, which is the geometric
threshold. -/
noncomputable def selectedThreshold : ℕ := SelectedCarrierGeometry.startingThreshold 0

/-- The selected threshold is at least the geometric threshold. -/
theorem selectedThreshold_geometry :
    SelectedCarrierGeometry.geometricThreshold ≤ selectedThreshold :=
  SelectedCarrierGeometry.geometricThreshold_le_startingThreshold 0

/-- The common threshold `qbig` at the selected budget and threshold. -/
noncomputable def selectedQbig : ℝ := qbig selectedBudget selectedThreshold

/-! ## Stages in a polar chart -/

/-- The slow-base pressure on the chart of band `n`. -/
noncomputable def basePressure (B n : ℕ) : Full → ℝ :=
  SelectedBaseResidual.basePressure certificate modulation upper B n

/-- The pressure stages of the cycle states in the polar chart `(a, i)` at band `n`, base included
at stage zero. -/
noncomputable def chartPressureStages (B N0 : ℕ) (a : ℝ) (i : PolarCharts.Index) (n : ℕ) :
    ℕ → PressureField :=
  CyclePhysicalPrefixes.pressureStages (parameterSequence B N0) (commonContext B)
    (SelectedInitialization.initialCycleState B N0) a i (graph n) n (basePressure B n)

/-- The potential velocity parts of the cycle stages in the polar chart `(a, i)` at band `n`: base,
waves and mean stream. -/
noncomputable def chartPotentialParts (B N0 : ℕ) (a : ℝ) (i : PolarCharts.Index) (n : ℕ) :
    ℕ → VelocityField :=
  CyclePhysicalPrefixes.potentialParts (parameterSequence B N0) (commonContext B)
    (SelectedInitialization.initialCycleState B N0) a i (graph n) n

/-- The direct azimuthal velocity stages of the cycle states in the polar chart `(a, i)` at band
`n`. -/
noncomputable def chartDirectStages (B N0 : ℕ) (a : ℝ) (i : PolarCharts.Index) (n : ℕ) :
    ℕ → VelocityField :=
  CyclePhysicalPrefixes.directStages (parameterSequence B N0) (commonContext B)
    (SelectedInitialization.initialCycleState B N0) a i (graph n) n

/-! ## Mean fields through one physical atlas

The selector defining this atlas depends on the physical point and the fixed validity strip,
not on the scalar being represented. Sums and differences therefore keep the original
absolute mean and pressure, and no integration constant enters a later stage. -/

/-- The physical atlas representing the mean fields, fixed by the first band. -/
noncomputable def meanAtlas (B N0 : ℕ) :=
  SelectedMeanPhysicalData.initialAtlas (firstBand B N0)

/-- The physical representative of a mean scalar of the given degree, read through `meanAtlas`. -/
noncomputable def meanField (B N0 : ℕ) (degree : ℝ)
    (f : SelectedMeanPhysicalData.Scalar) : PressureField :=
  (meanAtlas B N0).physical standardRegion.carrier degree f ∘
    PhysicalMeanJetBounds.physicalPoint h

/-- The azimuthal vector field `f eθ` of a mean scalar `f` of the given degree. -/
noncomputable def meanAngularField (B N0 : ℕ) (degree : ℝ)
    (f : SelectedMeanPhysicalData.Scalar) : VelocityField :=
  fun w ↦ meanField B N0 degree f w •
    PhysicalMeanJetBounds.angularVector (PhysicalGraphBounds.radialProjection w)

/-- The stage increments of the angular mean: the initial angular mean at stage zero, then the
difference between consecutive cycles. -/
noncomputable def angularNativeStages (B N0 : ℕ) : ℕ → SelectedMeanPhysicalData.Scalar :=
  fun k ↦ Nat.casesOn k (cycle B N0 0).state.mean.angular
    (fun j ↦ (cycle B N0 (j + 1)).state.mean.angular - (cycle B N0 j).state.mean.angular)

/-- The stage increments of the mean pressure, in the same pattern as `angularNativeStages`. -/
noncomputable def pressureNativeStages (B N0 : ℕ) : ℕ → SelectedMeanPhysicalData.Scalar :=
  fun k ↦ Nat.casesOn k (cycle B N0 0).state.pressure
    (fun j ↦ (cycle B N0 (j + 1)).state.pressure - (cycle B N0 j).state.pressure)

/-- The physical direct angular velocity stages, of degree `A h`. -/
noncomputable def angularMeanStages (B N0 : ℕ) : ℕ → VelocityField :=
  fun j ↦ meanAngularField B N0 (CoordinateAlgebra.A h) (angularNativeStages B N0 j)

/-- The physical mean pressure stages, of degree `2 A h`. -/
noncomputable def pressureMeanStages (B N0 : ℕ) : ℕ → PressureField :=
  fun j ↦ meanField B N0 (2 * CoordinateAlgebra.A h) (pressureNativeStages B N0 j)

/-- The temporal mean potential of cycle `j`, taken after the signed correction. -/
noncomputable def temporalNative (B N0 j : ℕ) : SelectedMeanPhysicalData.Scalar :=
  VariableGaugeMean.temporalPotential (parameters B N0).gauge (parameters B N0).timeExponent
    (parameters B N0).commonIndex (commonContext B)
    ((parameters B N0).afterSigned (cycle B N0 j).coefficients
      (commonContext B) (cycle B N0 j).state)

/-- The rank mean potential of cycle `j`, taken after the temporal correction. -/
noncomputable def rankNative (B N0 j : ℕ) : SelectedMeanPhysicalData.Scalar :=
  VariableGaugeMean.rankPotential (parameters B N0).gauge (parameters B N0).rank (commonContext B)
    ((parameters B N0).afterTemporal (cycle B N0 j).coefficients
      (commonContext B) (cycle B N0 j).state)

/-- The mean stream scalar of each stage: the initial temporal and rank scalars at stage zero, then
the temporal plus rank potential of each cycle. -/
noncomputable def streamNativeStages (B N0 : ℕ) : ℕ → SelectedMeanPhysicalData.Scalar :=
  fun k ↦ Nat.casesOn k
    (SelectedMeanPhysicalData.initialTemporalScalar B N0 +
      SelectedMeanPhysicalData.initialRankScalar B N0)
    (fun j ↦ temporalNative B N0 j + rankNative B N0 j)

/-- The physical mean stream potentials `Ψ_j eθ`, of degree `A h - 1/2`. -/
noncomputable def streamMeanStages (B N0 : ℕ) : ℕ → VelocityField :=
  fun j ↦ meanAngularField B N0 (CoordinateAlgebra.A h - 1 / 2) (streamNativeStages B N0 j)

/-- Stage zero of the mean stream field is the initial stream family. -/
theorem streamMeanStages_zero (B N0 : ℕ) :
    streamMeanStages B N0 0 =
      (SelectedMeanPhysicalData.initialStreamFamily B N0 (firstBand B N0)).angularField := rfl

/-- Stage zero of the angular mean is the initial angular family. -/
theorem angularMeanStages_zero (B N0 : ℕ) :
    angularMeanStages B N0 0 =
      (SelectedMeanPhysicalData.initialAngularFamily B N0 (firstBand B N0)).angularField := rfl

/-- Stage zero of the mean pressure is the initial pressure family. -/
theorem pressureMeanStages_zero (B N0 : ℕ) :
    pressureMeanStages B N0 0 =
      (SelectedMeanPhysicalData.initialPressureFamily B N0 (firstBand B N0)).field := rfl

/-- The input needed to run the mean data through all cycles at the first band. -/
abbrev MeanCycleInput (B N0 : ℕ) :=
  SelectedMeanPhysicalData.InitialCycleInput B N0 (firstBand B N0) (parameterSequence B N0)

/-- Stage `j + 1` of the mean stream field is the stream family of cycle `j`. -/
theorem streamMeanStages_succ {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ) :
    streamMeanStages B N0 (j + 1) =
      ((SelectedMeanPhysicalData.initialCycleData H).streamFamily j).angularField := rfl

/-- Stage `j + 1` of the angular mean is the angular increment of cycle `j`. -/
theorem angularMeanStages_succ {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ) :
    angularMeanStages B N0 (j + 1) =
      ((SelectedMeanPhysicalData.initialCycleData H).angularIncrementFamily j).angularField := rfl

/-- Stage `j + 1` of the mean pressure is the pressure increment of cycle `j`. -/
theorem pressureMeanStages_succ {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ) :
    pressureMeanStages B N0 (j + 1) =
      ((SelectedMeanPhysicalData.initialCycleData H).pressureIncrementFamily j).field := rfl

/-- The mean pressure increment of stage `j` in the polar chart `(a, i)` at band `n`. -/
noncomputable def chartMeanPressureParts (B N0 : ℕ) (a : ℝ) (i : PolarCharts.Index)
    (n j : ℕ) : PressureField :=
  CyclePhysicalPrefixes.polarPressureMap a i (CyclePhysicalPrefixes.pressureMap (graph n)
    (fun x ↦ pressureNativeStages B N0 j n x.1))

/-- The meridional mean velocity of each stage in the polar chart `(a, i)` at band `n`. -/
noncomputable def chartStreamParts (B N0 : ℕ) (a : ℝ) (i : PolarCharts.Index)
    (n : ℕ) : ℕ → VelocityField :=
  fun k ↦ Nat.casesOn k
    (CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap (graph n)
      (CyclePhysicalPrefixes.meridionalComponents (cycle B N0 0).state.mean n)))
    (fun j ↦ CyclePhysicalPrefixes.polarVelocityMap a i
      (CyclePhysicalPrefixes.velocityMap (graph n)
      (CyclePhysicalPrefixes.meridionalComponents
        ((parameters B N0).temporalIncrement (cycle B N0 j).coefficients
          (commonContext B) (cycle B N0 j).state) n +
       CyclePhysicalPrefixes.meridionalComponents
        ((parameters B N0).rankIncrement (cycle B N0 j).coefficients
          (commonContext B) (cycle B N0 j).state) n)))

/-- On a Cartesian chart domain inside the slow region, at bands `n ≥ firstBand`, the angular mean
stage equals the direct chart stage. -/
theorem angularMeanStages_on_chart {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) (n : ℕ) (hn : firstBand B N0 ≤ n)
    {w : SpaceTime} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n ((meanAtlas B N0).gap n) w).2.1 ∈ standardRegion.carrier)
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    angularMeanStages B N0 j w = chartDirectStages B N0 a i n j w := by
  have hov : (meanAtlas B N0).OverlapLaw standardRegion.carrier (CoordinateAlgebra.A h)
      (angularNativeStages B N0 j) := by
    cases j with
    | zero => exact (SelectedMeanPhysicalData.initialized_overlap B N0 (firstBand B N0)).angular
    | succ j =>
        exact (((SelectedMeanPhysicalData.initialCycleData H).state_overlap (j + 1)).angular).sub
          (((SelectedMeanPhysicalData.initialCycleData H).state_overlap j).angular)
  have he := (meanAtlas B N0).angular_field hov ha i n hn ht hu hw
  change angularMeanStages B N0 j w =
    CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap (graph n)
      (fun x ↦ ![0, angularNativeStages B N0 j n x.1, 0])) w at he
  -- In the polar chart, the azimuthal vector with component `angularNativeStages j` is the
  -- direct chart stage `j`.
  have hc : CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap (graph n)
      (fun x ↦ ![0, angularNativeStages B N0 j n x.1, 0])) = chartDirectStages B N0 a i n j := by
    cases j with
    | zero => rfl
    | succ j =>
        change CyclePhysicalPrefixes.polarVelocityMap a i
          (CyclePhysicalPrefixes.velocityMap (graph n)
          (fun x ↦ ![0, angularNativeStages B N0 (j + 1) n x.1, 0])) =
          CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap (graph n)
            (CyclePhysicalPrefixes.angularComponents
              ((parameters B N0).temporalIncrement (cycle B N0 j).coefficients
                (commonContext B) (cycle B N0 j).state) n +
             CyclePhysicalPrefixes.angularComponents
              ((parameters B N0).rankIncrement (cycle B N0 j).coefficients
                (commonContext B) (cycle B N0 j).state) n))
        -- The angular increment of cycle `j` is the sum of the temporal and rank increments.
        have hs : angularNativeStages B N0 (j + 1) =
            ((parameters B N0).temporalIncrement (cycle B N0 j).coefficients
              (commonContext B) (cycle B N0 j).state).angular +
            ((parameters B N0).rankIncrement (cycle B N0 j).coefficients
              (commonContext B) (cycle B N0 j).state).angular := by
          change ((parameters B N0).next (cycle B N0 j).coefficients
            (commonContext B) (cycle B N0 j).state).mean.angular -
              (cycle B N0 j).state.mean.angular = _
          rw [CycleParameters.next_mean]
          change (_ + _) + _ - _ = _
          abel
        congr 2
        rw [hs]
        funext x q
        fin_cases q <;> simp [CyclePhysicalPrefixes.angularComponents]
  rw [hc] at he
  exact he

/-- On a Cartesian chart domain inside the slow region, at bands `n ≥ firstBand`, the mean pressure
stage equals the chart mean pressure. -/
theorem pressureMeanStages_on_chart {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) (n : ℕ) (hn : firstBand B N0 ≤ n)
    {w : SpaceTime} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n ((meanAtlas B N0).gap n) w).2.1 ∈ standardRegion.carrier)
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    pressureMeanStages B N0 j w = chartMeanPressureParts B N0 a i n j w := by
  refine (meanAtlas B N0).pressure_field ?_ ha i n hn ht hu hw
  cases j with
  | zero => exact (SelectedMeanPhysicalData.initialized_overlap B N0 (firstBand B N0)).pressure
  | succ j =>
      exact (((SelectedMeanPhysicalData.initialCycleData H).state_overlap (j + 1)).pressure).sub
        (((SelectedMeanPhysicalData.initialCycleData H).state_overlap j).pressure)

/-- On a Cartesian chart domain inside the slow region, at bands `n ≥ firstBand`, the curl of the
mean stream stage equals the chart stream velocity. -/
theorem streamMeanStages_curl_on_chart {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) (n : ℕ) (hn : firstBand B N0 ≤ n)
    {w : SpaceTime} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hu : (PhysicalMeanJetBounds.graph h n ((meanAtlas B N0).gap n) w).2.1 ∈ standardRegion.carrier)
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    SpatialCurl.spatialCurl (streamMeanStages B N0 j) w = chartStreamParts B N0 a i n j w := by
  cases j with
  | zero =>
    exact SelectedMeanPhysicalData.initialStream_curl B N0 (firstBand B N0) n hn ha i ht hu hw
  | succ j => exact SelectedMeanPhysicalData.cycleStream_curl H j n hn ha i ht hu hw

/-- The slow-base velocity in the polar chart `(a, i)` at band `n`. -/
noncomputable def chartBaseVelocity (B : ℕ) (a : ℝ) (i : PolarCharts.Index) (n : ℕ) :
    VelocityField :=
  CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap (graph n)
    (PhysicalResidualBridge.baseComponents (commonContext B) n))

/-- The slow-base pressure in the polar chart `(a, i)` at band `n`. -/
noncomputable def chartBasePressure (B : ℕ) (a : ℝ) (i : PolarCharts.Index) (n : ℕ) :
    PressureField :=
  CyclePhysicalPrefixes.polarPressureMap a i (CyclePhysicalPrefixes.pressureMap (graph n)
    (basePressure B n))

/-- The wave velocity of each stage in the polar chart `(a, i)` at band `n`: the primary oscillation
at stage zero, then particular plus signed. -/
noncomputable def chartWaveParts (B N0 : ℕ) (a : ℝ) (i : PolarCharts.Index)
    (n : ℕ) : ℕ → VelocityField :=
  fun k ↦ Nat.casesOn k
    (CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap (graph n)
      ((cycle B N0 0).state.oscillation n)))
    (fun j ↦ CyclePhysicalPrefixes.polarVelocityMap a i
      (CyclePhysicalPrefixes.velocityMap (graph n)
      ((parameters B N0).particularVelocity (cycle B N0 j).coefficients
          (commonContext B) (cycle B N0 j).state n +
        (parameters B N0).signedVelocity (cycle B N0 j).coefficients
          (commonContext B) (cycle B N0 j).state n)))

/-- The wave pressure of each stage in the polar chart `(a, i)` at band `n`. -/
noncomputable def chartWavePressureParts (B N0 : ℕ) (a : ℝ) (i : PolarCharts.Index)
    (n : ℕ) : ℕ → PressureField :=
  fun k ↦ Nat.casesOn k
    (CyclePhysicalPrefixes.polarPressureMap a i (CyclePhysicalPrefixes.pressureMap (graph n)
      ((cycle B N0 0).state.oscillatoryPressure n)))
    (fun j ↦ CyclePhysicalPrefixes.polarPressureMap a i
      (CyclePhysicalPrefixes.pressureMap (graph n)
      ((parameters B N0).particularPressure (cycle B N0 j).coefficients
          (commonContext B) (cycle B N0 j).state n +
        (parameters B N0).signedPressure (cycle B N0 j).coefficients
          (commonContext B) (cycle B N0 j).state n)))

/-- Stage zero of the chart potential velocity is base plus waves plus mean stream. -/
theorem chartPotentialParts_zero (B N0 : ℕ) (a : ℝ) (i : PolarCharts.Index) (n : ℕ) :
    chartPotentialParts B N0 a i n 0 = chartBaseVelocity B a i n +
      chartWaveParts B N0 a i n 0 + chartStreamParts B N0 a i n 0 := by
  change CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap (graph n)
    (PhysicalResidualBridge.baseComponents (commonContext B) n +
      CyclePhysicalPrefixes.meridionalComponents (cycle B N0 0).state.mean n +
        (cycle B N0 0).state.oscillation n)) =
    CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap (graph n)
      (PhysicalResidualBridge.baseComponents (commonContext B) n)) +
    CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap (graph n)
      ((cycle B N0 0).state.oscillation n)) +
    CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap (graph n)
      (CyclePhysicalPrefixes.meridionalComponents (cycle B N0 0).state.mean n))
  simp only [map_add]
  abel

/-- Stage `j+1` of the chart potential velocity is waves plus mean stream. -/
theorem chartPotentialParts_succ (B N0 j : ℕ) (a : ℝ) (i : PolarCharts.Index) (n : ℕ) :
    chartPotentialParts B N0 a i n (j + 1) =
      chartWaveParts B N0 a i n (j + 1) + chartStreamParts B N0 a i n (j + 1) := by
  change CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap (graph n)
    (((parameters B N0).particularVelocity (cycle B N0 j).coefficients
        (commonContext B) (cycle B N0 j).state n +
      (parameters B N0).signedVelocity (cycle B N0 j).coefficients
        (commonContext B) (cycle B N0 j).state n) +
      CyclePhysicalPrefixes.meridionalComponents
        ((parameters B N0).temporalIncrement (cycle B N0 j).coefficients
          (commonContext B) (cycle B N0 j).state) n +
      CyclePhysicalPrefixes.meridionalComponents
        ((parameters B N0).rankIncrement (cycle B N0 j).coefficients
          (commonContext B) (cycle B N0 j).state) n)) = _
  simp only [chartWaveParts, chartStreamParts, map_add]
  abel

/-- Stage zero of the chart pressure is base plus wave pressure plus mean pressure. -/
theorem chartPressureParts_zero (B N0 : ℕ) (a : ℝ) (i : PolarCharts.Index) (n : ℕ) :
    chartPressureStages B N0 a i n 0 = chartBasePressure B a i n +
      chartWavePressureParts B N0 a i n 0 + chartMeanPressureParts B N0 a i n 0 := by
  change CyclePhysicalPrefixes.polarPressureMap a i (CyclePhysicalPrefixes.pressureMap (graph n)
    (basePressure B n + (cycle B N0 0).state.totalPressureIncrement n)) =
    CyclePhysicalPrefixes.polarPressureMap a i (CyclePhysicalPrefixes.pressureMap (graph n)
      (basePressure B n)) +
    CyclePhysicalPrefixes.polarPressureMap a i (CyclePhysicalPrefixes.pressureMap (graph n)
      ((cycle B N0 0).state.oscillatoryPressure n)) +
    CyclePhysicalPrefixes.polarPressureMap a i (CyclePhysicalPrefixes.pressureMap (graph n)
      (fun x ↦ (cycle B N0 0).state.pressure n x.1))
  have he : (cycle B N0 0).state.totalPressureIncrement n =
      (fun x ↦ (cycle B N0 0).state.pressure n x.1) +
        (cycle B N0 0).state.oscillatoryPressure n := rfl
  rw [he]
  simp only [map_add]
  abel

/-- Stage `j+1` of the chart pressure is wave pressure plus mean pressure. -/
theorem chartPressureParts_succ (B N0 j : ℕ) (a : ℝ) (i : PolarCharts.Index) (n : ℕ) :
    chartPressureStages B N0 a i n (j + 1) = chartWavePressureParts B N0 a i n (j + 1) +
      chartMeanPressureParts B N0 a i n (j + 1) := by
  have he : CyclePhysicalPrefixes.stepPressureComponents (parameters B N0)
      (cycle B N0 j).coefficients (commonContext B) (cycle B N0 j).state n =
      ((parameters B N0).particularPressure (cycle B N0 j).coefficients
        (commonContext B) (cycle B N0 j).state n +
       (parameters B N0).signedPressure (cycle B N0 j).coefficients
        (commonContext B) (cycle B N0 j).state n) +
      (fun x ↦ pressureNativeStages B N0 (j + 1) n x.1) := by
    funext x
    unfold CyclePhysicalPrefixes.stepPressureComponents pressureNativeStages
    change _ = _ + _ +
      (((parameters B N0).afterRank (cycle B N0 j).coefficients
        (commonContext B) (cycle B N0 j).state).pressure n x.1 -
        (cycle B N0 j).state.pressure n x.1)
    ring
  change CyclePhysicalPrefixes.polarPressureMap a i (CyclePhysicalPrefixes.pressureMap (graph n)
    (CyclePhysicalPrefixes.stepPressureComponents (parameters B N0)
      (cycle B N0 j).coefficients (commonContext B) (cycle B N0 j).state n)) = _
  rw [he]
  simp only [chartWavePressureParts, chartMeanPressureParts, map_add]

/-! ## The slow base in the same chart

Both normalizations below are computed from the graph map, and the pressure factor is the
square of the velocity factor. -/

/-- The base-residual physical point of the graph image of `z` is `z` in Cartesian coordinates. -/
private theorem graph_physicalPoint (n : ℕ) (z : SpaceTime) :
    SelectedBaseResidual.physicalPoint h (ChartScales.Q n)
      (PhysicalResidualTZ.graphMapTZ (graph n) z) = (z.1, CylindricalResidual.chart z.2) := by
  unfold SelectedBaseResidual.physicalPoint
  -- The graph scalings undo each other, so the base-residual cylinder point is `z` itself.
  suffices hz : SelectedBaseResidual.cylinderPoint h (ChartScales.Q n)
      (PhysicalResidualTZ.graphMapTZ (graph n) z) = z by rw [hz]
  have hQ := ChartScales.Q_pos n
  have hs : Real.sqrt (ChartScales.Q n) * ChartScales.Q n ^ (-(1 / 2 : ℝ)) = 1 := by
    cas using hQ
  have hd : ChartScales.Q n ^ CoordinateAlgebra.D h * ChartScales.Q n ^
      (-CoordinateAlgebra.D h) = 1 := by
    cas using hQ
  have ht : ChartScales.Q n * ChartScales.Q n ^ (-1 : ℝ) = 1 := by
    cas using hQ
  have htime : (graph n).velocityScale * (graph n).radialScale * (graph n).epsilon =
      ChartScales.Q n ^ (-1 : ℝ) :=
    PhysicalResidualBridge.commonGraph_slowTimeScale hQ h _
  have haxial : (graph n).radialScale * (graph n).epsilon =
      ChartScales.Q n ^ (-CoordinateAlgebra.D h) :=
    PhysicalResidualBridge.commonGraph_axialScale hQ h _
  apply Prod.ext
  · change 1 - ChartScales.Q n *
      ((graph n).velocityScale * (graph n).radialScale * (graph n).epsilon * (1 - z.1)) = z.1
    rw [htime, ← mul_assoc, ht]
    ring
  · ext j
    fin_cases j
    · simp only [SelectedBaseResidual.cylinderPoint]
      simp only [AxisymmetricResidual.pack, ProblemStatement.coordinateVector,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      norm_num
      change Real.sqrt (ChartScales.Q n) * (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * z.2 0) = z.2 0
      rw [← mul_assoc, hs, one_mul]
    · simp [SelectedBaseResidual.cylinderPoint, AxisymmetricResidual.pack,
        ProblemStatement.coordinateVector, PhysicalResidualTZ.graphMapTZ,
        PhysicalResidualBridge.ScaledGraph.map,
        PhysicalResidualTZ.swapCylinder_apply]
    · simp only [SelectedBaseResidual.cylinderPoint]
      simp only [AxisymmetricResidual.pack, ProblemStatement.coordinateVector,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      norm_num
      change ChartScales.Q n ^ CoordinateAlgebra.D h *
        ((graph n).radialScale * (graph n).epsilon * z.2 2) = z.2 2
      rw [haxial, ← mul_assoc, hd, one_mul]

/-- On a Cartesian chart domain before time one, the chart base velocity is the slow-base
velocity. -/
private theorem chartBaseVelocity_eq (B : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) (n : ℕ)
    {w : SpaceTime} (ht : w.1 < 1) (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    chartBaseVelocity B a i n w = AnnularSlowBase.velocity certificate modulation upper B w := by
  let z := PhysicalCurlCovariance.polarCoordinates a i w
  have hr : 0 < z.2 0 := (SelectedMeanPotentialRealization.polarCoordinates_valid ha i hw).1
  have hangle : z.2 1 = (PhysicalCurlCovariance.polarInput a i w).2 := by
    simp only [z, PhysicalCurlCovariance.polarCoordinates, AxisymmetricResidual.pack_one]
  unfold chartBaseVelocity
  simp only [CyclePhysicalPrefixes.polarVelocityMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hangle]
  change CylindricalResidual.frame (z.2 1)
    (CyclePhysicalPrefixes.velocityMap (graph n)
      (PhysicalResidualBridge.baseComponents (commonContext B) n) z) = _
  -- Mapped back by the graph, the base components are the slow-base velocity in the
  -- cylindrical frame.
  have hv : CyclePhysicalPrefixes.velocityMap (graph n)
      (PhysicalResidualBridge.baseComponents (commonContext B) n) z =
      CylindricalResidual.frame (-(z.2 1)) (AnnularSlowBase.velocity certificate modulation upper B
        (z.1, CylindricalResidual.chart z.2)) := by
    have hb := SelectedBaseResidual.velocityAtScale_eq_baseComponents certificate modulation upper B
      (CorrectionInitialization.CommonWindow.index h) n
        (show PhysicalResidualTZ.graphMapTZ (graph n) z ∈
      SelectedBaseResidual.domain by
      constructor
      · change 0 < ChartScales.Q n ^ (-(1 / 2 : ℝ)) * z.2 0
        exact mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) hr
      · change 0 < (graph n).velocityScale * (graph n).radialScale * (graph n).epsilon * (1 - z.1)
        have htime : (graph n).velocityScale * (graph n).radialScale * (graph n).epsilon =
            ChartScales.Q n ^ (-1 : ℝ) :=
          PhysicalResidualBridge.commonGraph_slowTimeScale (ChartScales.Q_pos n) h _
        rw [htime]
        exact mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) (sub_pos.mpr ht))
    change SelectedBaseResidual.velocityAtScale certificate modulation upper B (ChartScales.Q n)
      (PhysicalResidualTZ.graphMapTZ (graph n) z) =
      PhysicalResidualBridge.baseComponents (commonContext B) n
        (PhysicalResidualTZ.graphMapTZ (graph n) z) at hb
    ext j
    simp only [CyclePhysicalPrefixes.velocityMap, LinearMap.coe_mk, AddHom.coe_mk,
      PhysicalResidualTZ.velocityTZ, PhysicalResidualBridge.ScaledGraph.velocity_apply]
    change ChartScales.Q n ^ (-CoordinateAlgebra.A h) *
      PhysicalResidualBridge.baseComponents (commonContext B) n
        (PhysicalResidualTZ.graphMapTZ (graph n) z) j = _
    rw [← hb]
    change ChartScales.Q n ^ (-CoordinateAlgebra.A h) * (ChartScales.Q n ^ CoordinateAlgebra.A h *
      (CylindricalResidual.frame (-(z.2 1))
        (AnnularSlowBase.velocity certificate modulation upper B
          (SelectedBaseResidual.physicalPoint h (ChartScales.Q n)
            (PhysicalResidualTZ.graphMapTZ (graph n) z)))) j) = _
    rw [graph_physicalPoint, ← mul_assoc, ← Real.rpow_add (ChartScales.Q_pos n)]
    simp
  rw [hv, CylindricalResidual.frame_inverse']
  exact congrArg (AnnularSlowBase.velocity certificate modulation upper B)
    (SelectedMeanPotentialRealization.polarCoordinates_back ha i hw)

/-- On a Cartesian chart domain, the chart base pressure is the slow-base pressure: the
pressure factor `Q^{-2A}` cancels `Q^{2A}`. -/
theorem chartBasePressure_eq (B : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) (n : ℕ)
    {w : SpaceTime} (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    chartBasePressure B a i n w = AnnularSlowBase.pressure certificate modulation upper B w := by
  let z := PhysicalCurlCovariance.polarCoordinates a i w
  change (ChartScales.Q n ^ (-CoordinateAlgebra.A h)) ^ 2 *
    (ChartScales.Q n ^ (2 * CoordinateAlgebra.A h) *
      AnnularSlowBase.pressure certificate modulation upper B
        (SelectedBaseResidual.physicalPoint h (ChartScales.Q n)
          (PhysicalResidualTZ.graphMapTZ (graph n) z))) = _
  have he : (ChartScales.Q n ^ (-CoordinateAlgebra.A h)) ^ 2 *
      ChartScales.Q n ^ (2 * CoordinateAlgebra.A h) = 1 := by
    cas using ChartScales.Q_pos n
  rw [graph_physicalPoint, ← mul_assoc, he, one_mul]
  exact congrArg (AnnularSlowBase.pressure certificate modulation upper B)
    (SelectedMeanPotentialRealization.polarCoordinates_back ha i hw)

/-- On a Cartesian chart domain before time one, the curl of the final base potential is the chart
base velocity. -/
theorem basePotential_curl_on_chart (B : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) (n : ℕ)
    {w : SpaceTime} (ht : w.1 < 1) (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    SpatialCurl.spatialCurl
        (TailGaugePotential.entranceAlignedPotential certificate modulation upper B) w =
      chartBaseVelocity B a i n w :=
  (TailGaugePotential.entranceAlignedPotential_sameCurl certificate modulation upper B ht).trans
    (chartBaseVelocity_eq B ha i n ht hw).symm

/-! ## Direct angular and mean-stream stage data -/

/-- The direct angular data of every stage on the slow domain `q < qbig`. -/
noncomputable def directData {B N0 : ℕ} (H : MeanCycleInput B N0) :
    ℕ → DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain h (qbig B N0)) :=
  fun k ↦ Nat.casesOn k
    (SelectedMeanStageData.initialAngularData B N0 (firstBand B N0) (qbig B N0) le_rfl)
    (fun j ↦ SelectedMeanStageData.cycleAngularData H j (qbig B N0) le_rfl)

/-- The mean stream data of every stage on the slow domain `q < qbig`. -/
noncomputable def streamData {B N0 : ℕ} (H : MeanCycleInput B N0) :
    ℕ → DirectAngularDiagonal.AngularData (LocalAngularDiagonal.localSlowDomain h (qbig B N0)) :=
  fun k ↦ Nat.casesOn k
    (SelectedMeanStageData.initialStreamData B N0 (firstBand B N0) (qbig B N0) le_rfl)
    (fun j ↦ SelectedMeanStageData.cycleStreamData H j (qbig B N0) le_rfl)

/-- The mean stream of stage `j` as an angular support record. -/
noncomputable def meanStreamSupport {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ) :
    MixedAxisPreservation.AngularSupport (MixedAxisPreservation.localDomain h (qbig B N0)) :=
  MixedAxisPreservation.AngularSupport.ofAngularData (streamData H j) (fun _ hw ↦ hw)

/-- The raw direct series is the angular mean stage. -/
theorem directData_field {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ) :
    LocalAngularDiagonal.rawSeries (directData H) j = angularMeanStages B N0 j := by
  cases j with
  | zero =>
      exact (SelectedMeanStageData.initialAngularData_field B N0 (firstBand B N0)
        (qbig B N0) le_rfl).trans
        (angularMeanStages_zero B N0).symm
  | succ j =>
      exact (SelectedMeanStageData.cycleAngularData_field H j (qbig B N0) le_rfl).trans
        (angularMeanStages_succ H j).symm

/-- The field of the stream data is the mean stream stage. -/
private theorem streamData_field {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ) :
    DirectAngularDiagonal.angularField (streamData H j).scalar = streamMeanStages B N0 j := by
  cases j with
  | zero =>
      exact (SelectedMeanStageData.initialStreamData_field B N0 (firstBand B N0)
        (qbig B N0) le_rfl).trans
        (streamMeanStages_zero B N0).symm
  | succ j =>
      exact (SelectedMeanStageData.cycleStreamData_field H j (qbig B N0) le_rfl).trans
        (streamMeanStages_succ H j).symm

/-- The field of the mean stream support record is the mean stream stage. -/
theorem meanStreamSupport_field {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ) :
    (meanStreamSupport H j).field = streamMeanStages B N0 j := streamData_field H j

/-- Every mean stream stage is smooth on the physical domain. -/
theorem streamMeanStages_smooth {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ) :
    ContDiffOn ℝ ∞ (streamMeanStages B N0 j) (physicalDomain B N0) := by
  rw [← streamData_field H j]
  exact fun _ hw ↦ ((streamData H j).field_smoothAt (LocalAngularDiagonal.localSlowDomain_open
    _) hw).contDiffWithinAt

/-- Every angular mean stage has shrinking support. -/
theorem angularMeanStages_shrinkingSupport {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
      (qbig B N0) (angularMeanStages B N0 j) := by
  cases j with
  | zero =>
      have hh :=
        (SelectedMeanStageData.initial_shrinkingSupport B N0 (firstBand B N0) (qbig B N0) le_rfl).1
      erw [SelectedMeanStageData.initialAngularSupport_field] at hh
      simp only [angularMeanStages_zero]
      exact hh
  | succ j =>
      have hh := (SelectedMeanStageData.cycle_shrinkingSupport H j (qbig B N0) le_rfl).1
      erw [SelectedMeanStageData.cycleAngularSupport_field] at hh
      simp only [angularMeanStages_succ H]
      exact hh

/-- Every mean stream stage has shrinking support. -/
theorem streamMeanStages_shrinkingSupport {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
      (qbig B N0) (streamMeanStages B N0 j) := by
  cases j with
  | zero =>
      have hh :=
        (SelectedMeanStageData.initial_shrinkingSupport B N0 (firstBand B N0)
          (qbig B N0) le_rfl).2.2.2
      erw [SelectedMeanStageData.initialStreamSupport_field] at hh
      simp only [streamMeanStages_zero]
      exact hh
  | succ j =>
      have hh := (SelectedMeanStageData.cycle_shrinkingSupport H j (qbig B N0) le_rfl).2.2.2
      erw [SelectedMeanStageData.cycleStreamSupport_field] at hh
      simp only [streamMeanStages_succ H]
      exact hh

/-- Every mean pressure stage has shrinking support. -/
theorem pressureMeanStages_shrinkingSupport {B N0 : ℕ} (H : MeanCycleInput B N0) (j : ℕ) :
    MixedDiagonalExtensions.SublevelShrinkingSupport h PhysicalStageSupport.patchOuterConstant
      (qbig B N0) (pressureMeanStages B N0 j) := by
  cases j with
  | zero =>
      rw [pressureMeanStages_zero]
      exact (PhysicalStageSupport.coherent_support
        (SelectedMeanPhysicalData.initialPressureFamily B N0 (firstBand B N0))
        (SelectedMeanStageData.nativeSupport_of_moving _
          (SelectedMeanPhysicalData.initial_pressure_moving B N0)) le_rfl).1
  | succ j =>
      rw [pressureMeanStages_succ H]
      have hs : (VariableGaugeMean.reconstructState SelectedMeanPhysicalData.initialGeometry.gauge
          (commonContext B) (SelectedInitialization.initialCycleState B N0).state).pressure =
          (SelectedInitialization.initialCycleState B N0).state.pressure := by
        rw [SelectedMeanPhysicalData.initialGeometry_gauge]
        rfl
      exact (PhysicalStageSupport.coherent_support
        ((SelectedMeanPhysicalData.initialCycleData H).pressureIncrementFamily j)
        (SelectedMeanStageData.nativeSupport_of_moving _
          ((SelectedMeanPhysicalData.initialCycleData H).pressureIncrement_moving hs j)) le_rfl).1

/-! ## The stage-zero potential stage

The wave producers supply the copy potential; the mean stream is fixed by the cycle above. -/

/-- The stage-zero potential stage: one wave potential and the initial mean stream. -/
noncomputable def initialPotentialStage (B N0 : ℕ)
    (wave : MixedAxisPreservation.CopyPotential.{u} h) :
    MixedAxisPreservation.PotentialStage.{u} h
    (MixedAxisPreservation.localDomain h (qbig B N0)) where
  waveCount := 1
  waves _ := wave
  streamCount := 1
  streams _ := SelectedMeanStageData.initialStreamSupport B N0 (firstBand B N0) (qbig B N0) le_rfl

/-- The field of the stage-zero potential stage is the wave potential plus the initial mean
stream. -/
theorem initialPotentialStage_field (B N0 : ℕ)
    (wave : MixedAxisPreservation.CopyPotential.{u} h) :
    (initialPotentialStage B N0 wave).field = wave.field + streamMeanStages B N0 0 := by
  funext w
  change (∑ _ : Fin 1, wave.field w) +
    (∑ _ : Fin 1, (SelectedMeanStageData.initialStreamSupport B N0 (firstBand B N0)
      (qbig B N0) le_rfl).field w) = _
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_const,
    Finset.card_singleton, one_smul, streamMeanStages_zero, Pi.add_apply, add_right_inj]
  erw [SelectedMeanStageData.initialStreamSupport_field]

end NavierStokes.SelectedCandidateConstruction
