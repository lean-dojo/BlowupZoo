/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Mean.StageData
import NavierStokes.Actual.Carrier.PolarCoverage

/-!
# Exterior vanishing of the mean fields

The native moving support of a coherent mean family is the nominal profile interval. Squaring the
normalized-radius identity places the physical support in the closed nominal active annulus,
without enlarging either edge. Outside that annulus, the scalar coefficient and its Cartesian
angular realization vanish as germs. The same holds for the initialized mean fields and for every
mean stage of the same coherent cycle. This is the compact support of the mean corrections in
Section 8 of the paper.

## Main results

* `active_of_mem_tsupport`: the topological support lies in the closed nominal active annulus.
* `exterior_zero`: the scalar coefficient and its angular realization vanish outside the annulus.
* `initialAngular_exterior`, `cycleAngularIncrement_exterior`, `cycleStream_exterior`: the
  initialized fields and the cycle increments vanish outside the annulus.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The opening of Section 8: mean corrections supported inside the active annulus (Proposition 8.3
  and Corollary 8.5).
-/

noncomputable section

namespace NavierStokes.SelectedMeanExterior

open Set Function Filter ProblemStatement
open PhysicalWaveSum PhysicalMeanJetBounds
open CorrectionInitialization.SelectedPrimary SelectedMeanPhysicalData
open scoped Topology

section Support

variable {degree : ℝ} {N Δ : ℕ}

/-- Every point of the topological support of a coherent mean family, with a comparable band, lies
in the closed nominal active annulus. -/
private theorem active_of_mem_tsupport
    (D : CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    (Hm : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer D.native)
    {w : SpaceTime} (ht : w ∈ preterminal)
    (hq : physicalQ h w ≤ ChartScales.Q N) (hs : w ∈ tsupport D.field) :
    w ∈ SelectedPolarCoverage.active := by
  have hqpos := physicalQ_pos outgoing.data.h_pos outgoing.data.h_lt_half ht
  obtain ⟨n, hn, hqn, hnq⟩ := exists_comparable_band N hqpos hq
  have hu : (graph h n (D.gap n) w).2.1 ∈ standardRegion.carrier :=
    PhysicalStageSupport.comparable_graph_mem outgoing.data.h_pos
      outgoing.data.h_lt_half n (D.gap n) ht hqn hnq
  have hr := D.native_ratio_on_tsupport outgoing.data.h_pos outgoing.data.h_lt_half
    standardRegion.isOpen (SelectedMeanStageData.nativeSupport_of_moving D Hm)
    n hn ht hu hs
  change (graph h n (D.gap n) w).1 /
      VariableGaugeMean.qLength (2 * h) (graph h n (D.gap n) w).2.1 ∈
    Icc (PrimaryTargetBounds.leftRadius nominal)
      (PrimaryTargetBounds.rightRadius nominal) at hr
  have ha := PrimaryTargetBounds.leftRadius_pos nominal
  have hb := PrimaryTargetBounds.rightRadius_pos nominal
  have hnonneg := ha.le.trans hr.1
  have hlower := (sq_le_sq₀ ha.le hnonneg).mpr hr.1
  have hupper := (sq_le_sq₀ hnonneg hb.le).mpr hr.2
  have hsq := SelectedPolarCoverage.graph_profileRadius_sq outgoing.data.h_pos
    outgoing.data.h_lt_half n (D.gap n) ht
  have hasq : PrimaryTargetBounds.leftRadius nominal ^ 2 =
      2 * NominalConeAssembly.activeLeft nominal :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (NominalConeAssembly.activeLeft_pos nominal).le)
  have hbsq : PrimaryTargetBounds.rightRadius nominal ^ 2 =
      2 * NominalConeAssembly.activeRight nominal :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (LeadingStressWeights.activeRight_pos nominal).le)
  change (SlowBorelBase.cartesianChart h w).2.1 ∈
    Icc (NominalConeAssembly.activeLeft nominal) (NominalConeAssembly.activeRight nominal)
  constructor <;> nlinarith

/-- The scalar coefficient and its Cartesian angular realization vanish outside the active
annulus. -/
private theorem exterior_zero
    (D : CoherentFamily h degree N Δ standardRegion.carrier ℝ)
    (Hm : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
      commonGauge.radial.outer D.native)
    {w : SpaceTime} (ht : w ∈ preterminal)
    (hq : physicalQ h w ≤ ChartScales.Q N) (he : w ∉ SelectedPolarCoverage.active) :
    D.field w = 0 ∧ D.angularField w = 0 := by
  have not_mem_tsupport_of_exterior
      (D : CoherentFamily h degree N Δ standardRegion.carrier ℝ)
      (Hm : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
        commonGauge.radial.outer D.native)
      {w : SpaceTime} (ht : w ∈ preterminal)
      (hq : physicalQ h w ≤ ChartScales.Q N) (he : w ∉ SelectedPolarCoverage.active) :
      w ∉ tsupport D.field :=
    fun hs ↦ he (active_of_mem_tsupport D Hm ht hq hs)
  have exterior_zero_germs
      (D : CoherentFamily h degree N Δ standardRegion.carrier ℝ)
      (Hm : GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
        commonGauge.radial.outer D.native)
      {w : SpaceTime} (ht : w ∈ preterminal)
      (hq : physicalQ h w ≤ ChartScales.Q N) (he : w ∉ SelectedPolarCoverage.active) :
      (D.field =ᶠ[𝓝 w] fun _ ↦ 0) ∧ (D.angularField =ᶠ[𝓝 w] fun _ ↦ 0) := by
    have hs := not_mem_tsupport_of_exterior D Hm ht hq he
    exact ⟨notMem_tsupport_iff_eventuallyEq.mp hs, D.angularField_zero_germ hs⟩
  have hg := exterior_zero_germs D Hm ht hq he
  exact ⟨hg.1.eq_of_nhds, hg.2.eq_of_nhds⟩

end Support

/-! ## The same initialized fields -/

section Initial

variable (B N0 N : ℕ) {w : SpaceTime}
    (ht : w ∈ preterminal) (hq : physicalQ h w ≤ ChartScales.Q N)
    (he : w ∉ SelectedPolarCoverage.active)

include ht hq he

/-- The initialized angular family vanishes outside the active annulus. -/
theorem initialAngular_exterior :
    (initialAngularFamily B N0 N).field w = 0 ∧
      (initialAngularFamily B N0 N).angularField w = 0 :=
  exterior_zero (initialAngularFamily B N0 N) (initial_mean_moving B N0).angular ht hq he

/-- The initialized pressure family vanishes outside the active annulus. -/
theorem initialPressure_exterior :
    (initialPressureFamily B N0 N).field w = 0 ∧
      (initialPressureFamily B N0 N).angularField w = 0 :=
  exterior_zero (initialPressureFamily B N0 N) (initial_pressure_moving B N0) ht hq he

/-- The initialized stream, the sum of the temporal and rank streams, vanishes outside the active
annulus. -/
theorem initialStream_exterior :
    (initialStreamFamily B N0 N).field w = 0 ∧
      (initialStreamFamily B N0 N).angularField w = 0 :=
  exterior_zero (initialStreamFamily B N0 N) (initialStream_moving B N0) ht hq he

end Initial

/-! ## Every stage of the same coherent cycle -/

section Cycles

open CorrectionStep CorrectionState

variable {B N0 N : ℕ} {p : ℕ → CycleParameters (SelectedInitialization.Index B N0)}
    (H : InitialCycleInput B N0 N p) (j : ℕ) {w : SpaceTime}
    (ht : w ∈ preterminal) (hq : physicalQ h w ≤ ChartScales.Q N)
    (he : w ∉ SelectedPolarCoverage.active)

include ht hq he

/-- Every angular increment of the cycle vanishes outside the active annulus. -/
theorem cycleAngularIncrement_exterior :
    ((initialCycleData H).angularIncrementFamily j).field w = 0 ∧
      ((initialCycleData H).angularIncrementFamily j).angularField w = 0 :=
  exterior_zero ((initialCycleData H).angularIncrementFamily j)
    ((initialCycleData H).angularIncrement_moving j) ht hq he

/-- Every pressure increment of the cycle vanishes outside the active annulus. -/
theorem cyclePressureIncrement_exterior :
    ((initialCycleData H).pressureIncrementFamily j).field w = 0 ∧
      ((initialCycleData H).pressureIncrementFamily j).angularField w = 0 := by
  have seed_reconstructed :
      (VariableGaugeMean.reconstructState initialGeometry.gauge (commonContext B)
        (SelectedInitialization.initialCycleState B N0).state).pressure =
        (SelectedInitialization.initialCycleState B N0).state.pressure := by
    rw [initialGeometry_gauge]
    rfl
  exact exterior_zero ((initialCycleData H).pressureIncrementFamily j)
    ((initialCycleData H).pressureIncrement_moving seed_reconstructed j) ht hq he

/-- Every stream of the cycle vanishes outside the active annulus. -/
theorem cycleStream_exterior :
    ((initialCycleData H).streamFamily j).field w = 0 ∧
      ((initialCycleData H).streamFamily j).angularField w = 0 :=
  exterior_zero ((initialCycleData H).streamFamily j)
    ((initialCycleData H).stream_moving j) ht hq he

end Cycles

end NavierStokes.SelectedMeanExterior
