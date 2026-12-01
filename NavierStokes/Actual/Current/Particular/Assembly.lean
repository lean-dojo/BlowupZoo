/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Current.Particular.Physical
import NavierStokes.Actual.Iteration.Physical.PrefixFields

/-!
# The Cartesian curl of the particular-wave sum

The potential `localPotential` and pressure `localPressure` of
`SelectedCurrentParticularPhysical` are finite sums over the current labels and harmonic modes.
The particular velocity and pressure increments of the correction cycle are the same sums,
because both are built from the canonical particular solver. Pulling back through the band graph
and the polar chart, the curl of the potential equals the particular velocity increment with its
scale `Q n ^ (-A)` and moving frame, and the pressure matches with the squared scale.

## Main results

* `localPotential_curl_eqOn`: the curl of the potential is the particular velocity increment.
* `localPressure_eqOn`: the pressure is the particular pressure increment.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6, Step 1: the increments `Δwm` as curls of potentials, assembled with
  their physical rescalings over all labels and harmonics.
-/

noncomputable section

namespace NavierStokes.SelectedCurrentParticularAssembly

open Set Function Filter ProblemStatement CorrectionState CorrectionStep CorrectionInitialization
open SelectedCurrentParticularPhysical
open scoped ContDiff Topology BigOperators


variable {B N0 : ℕ}

/-- On each current chart domain, the curl of the potential is the particular velocity
increment of the correction cycle, mapped through the band graph and the polar chart. -/
theorem localPotential_curl_eqOn
    {x : CycleState (SelectedInitialization.Index B N0)} {σ : ℝ}
    (H : SelectedParticularCycleData.Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (qbig : ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (SpatialCurl.spatialCurl (localPotential (SelectedCycleParameters.particularState x) n))
      (CyclePhysicalPrefixes.polarVelocityMap a i
        (CyclePhysicalPrefixes.velocityMap (SelectedCandidateConstruction.graph n)
          ((SelectedCycleParameters.fixedParameters B N0).particularVelocity x.coefficients
            (SelectedPrimary.commonContext B) x.state n)))
      (SelectedPhysicalPrefixFields.cartesianChartDomain qbig n a i) := by
  classical
  intro w hw
  have hw' := hw.2.1
  have hm : nativePoint n w ∈ nativeDomain := by
    apply (nativeMap_polar_mem_iff n a i w).mp
    change _ ∈ SelectedPrimary.standardRegion.carrier ∧ True
    exact ⟨hw.2.2.2.1.1, trivial⟩
  have hz := SelectedMeanPotentialRealization.polarCoordinates_valid ha i hw'
  have hmz := (nativeMap_polar_mem_iff n a i w).mpr hm
  have hback := SelectedMeanPotentialRealization.polarCoordinates_back ha i hw'
  -- The curl of the potential is the double sum of the mode curls.
  have hd (l : SelectedInitialization.Index B N0) (j : ℤ)
      (hj : j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand) :
      DifferentiableAt ℝ
        (localPotentialMode (SelectedCycleParameters.particularState x) (l.2, l.1) j n) w :=
    ((localModes_contDiffAt_of_invariant H hN l j
      ((ParticularWaveAssembly.mem_modes _ _).mp hj).1 n ha i hw' hm).1).differentiableAt (by simp)
  have hpot : localPotential (SelectedCycleParameters.particularState x) n = fun w ↦
      ∑ l ∈ x.coefficients.labels n, ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
        localPotentialMode (SelectedCycleParameters.particularState x) (l.2, l.1) j n w := by
    funext w
    simp only [localPotential, SelectedCycleParameters.particularState,
      SelectedCycleParameters.reindexState, SelectedCycleParameters.reindexCoefficients,
      Equiv.symm_symm, Finset.sum_map, Equiv.toEmbedding_apply,
      SelectedCycleParameters.swap_apply]
  have hsum : SpatialCurl.spatialCurl
      (localPotential (SelectedCycleParameters.particularState x) n) w =
      ∑ l ∈ x.coefficients.labels n, ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
        SpatialCurl.spatialCurl
          (localPotentialMode (SelectedCycleParameters.particularState x) (l.2, l.1) j n) w := by
    rw [hpot, PhysicalParticularWave.spatialCurl_finset_sum _ _ (fun l _ ↦
      DifferentiableAt.fun_sum (fun j hj ↦ hd l j hj))]
    exact Finset.sum_congr rfl (fun l _ ↦
      PhysicalParticularWave.spatialCurl_finset_sum _ _ (hd l))
  -- The particular velocity increment is the same double sum of native mode velocities.
  have hvel (z : PhysicalResidualBridge.Cylinder) (k : Fin 3) :
      (SelectedCycleParameters.fixedParameters B N0).particularVelocity x.coefficients
          (SelectedPrimary.commonContext B) x.state n z k =
        ∑ l ∈ x.coefficients.labels n,
          ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
          (nativeVelocity (SelectedCycleParameters.particularState x) (l.2, l.1) j n
            (SelectedWaveRegularity.particularChart z) k).re := by
    change (∑ l ∈ x.coefficients.labels n,
      (SelectedParticularCycleData.block x l).oscillation n z k) = _
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [SelectedParticularCycleData.block_eq_modes H l]
    rfl
  have he : CylindricalResidual.frame (-((PhysicalCurlCovariance.polarCoordinates a i w).2 1))
      (SpatialCurl.spatialCurl
        (localPotential (SelectedCycleParameters.particularState x) n) w) =
      CyclePhysicalPrefixes.velocityMap (SelectedCandidateConstruction.graph n)
        ((SelectedCycleParameters.fixedParameters B N0).particularVelocity x.coefficients
          (SelectedPrimary.commonContext B) x.state n)
        (PhysicalCurlCovariance.polarCoordinates a i w) := by
    ext k
    change _ = (SelectedCandidateConstruction.graph n).velocity
      (fun z ↦ (SelectedCycleParameters.fixedParameters B N0).particularVelocity x.coefficients
        (SelectedPrimary.commonContext B) x.state n (PhysicalResidualTZ.swapCylinder z)) _ k
    rw [PhysicalResidualBridge.ScaledGraph.velocity_apply]
    change _ = (ChartScales.Q n) ^ (-CoordinateAlgebra.A SelectedPrimary.h) * _
    have hcomp {ι : Type} (s : Finset ι) (v : ι → ℝ^3) : (∑ b ∈ s, v b) k = ∑ b ∈ s, v b k :=
      map_sum (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k : ℝ^3 →L[ℝ] ℝ) v s
    rw [hsum, hvel]
    simp only [map_sum, hcomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hc := localPotentialMode_curl_of_invariant H hN l j
      ((ParticularWaveAssembly.mem_modes _ _).mp hj).1 n ha i hz hmz k
    simp only [hback] at hc
    exact hc
  rw [← hback, SelectedMeanPotentialRealization.polar_forward ha i _ hz, hback]
  simpa only [CylindricalResidual.frame_inverse'] using
    congrArg (CylindricalResidual.frame ((PhysicalCurlCovariance.polarCoordinates a i w).2 1)) he

/-- On each current chart domain, the pressure is the particular pressure increment,
mapped through the band graph with the squared velocity scale. -/
theorem localPressure_eqOn
    {x : CycleState (SelectedInitialization.Index B N0)} {σ : ℝ}
    (H : SelectedParticularCycleData.Invariant σ x) (qbig : ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) :
    EqOn (localPressure (SelectedCycleParameters.particularState x) n)
      (CyclePhysicalPrefixes.polarPressureMap a i
        (CyclePhysicalPrefixes.pressureMap (SelectedCandidateConstruction.graph n)
          ((SelectedCycleParameters.fixedParameters B N0).particularPressure x.coefficients
            (SelectedPrimary.commonContext B) x.state n)))
      (SelectedPhysicalPrefixFields.cartesianChartDomain qbig n a i) := by
  classical
  intro w hw
  have hpre : localPressure (SelectedCycleParameters.particularState x) n w =
      ∑ l ∈ x.coefficients.labels n, ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
        localPressureMode (SelectedCycleParameters.particularState x) (l.2, l.1) j n w := by
    simp only [localPressure, SelectedCycleParameters.particularState,
      SelectedCycleParameters.reindexState, SelectedCycleParameters.reindexCoefficients,
      Equiv.symm_symm, Finset.sum_map, Equiv.toEmbedding_apply,
      SelectedCycleParameters.swap_apply]
  have hmap (p : PhysicalResidualBridge.Cylinder → ℝ) (z : SpaceTime) :
      CyclePhysicalPrefixes.pressureMap (SelectedCandidateConstruction.graph n) p z =
        (ChartScales.Q n) ^ (-2 * CoordinateAlgebra.A SelectedPrimary.h) *
          p (PhysicalResidualTZ.graphMapTZ (SelectedCandidateConstruction.graph n) z) := by
    change ((ChartScales.Q n) ^ (-CoordinateAlgebra.A SelectedPrimary.h)) ^ 2 * _ = _
    rw [← Real.rpow_mul_natCast (ChartScales.Q_pos n).le]
    congr 2
    ring
  have hpress (z : PhysicalResidualBridge.Cylinder) :
      (SelectedCycleParameters.fixedParameters B N0).particularPressure x.coefficients
          (SelectedPrimary.commonContext B) x.state n z =
        ∑ l ∈ x.coefficients.labels n,
          ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
          (nativePressure (SelectedCycleParameters.particularState x) (l.2, l.1) j n
            (SelectedWaveRegularity.particularChart z)).re := by
    change (∑ l ∈ x.coefficients.labels n,
      (SelectedParticularCycleData.block x l).oscillatoryPressure n z) = _
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [SelectedParticularCycleData.particularBlock_pressure_eq_modes _ _ _ _ _ (H.frequency l)]
    rfl
  rw [hpre]
  change _ = CyclePhysicalPrefixes.pressureMap (SelectedCandidateConstruction.graph n) _
      (PhysicalCurlCovariance.polarCoordinates a i w)
  rw [hmap, hpress]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [localPressureMode_eq_chart _ _ _
    (SelectedParticularDynamics.preserves_frequency
      (SelectedParticularCycleData.preservesCarriers H) (l.2, l.1))
    n ha i hw.2.1]
  rfl

end NavierStokes.SelectedCurrentParticularAssembly
