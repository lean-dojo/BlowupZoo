/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Carrier.ReferenceRebase
import NavierStokes.Original.Actual.Particular.Realization
import NavierStokes.Original.Iteration.Correction.ErrorNaturality
import NavierStokes.Original.Iteration.Cycle.State.Coherence
import NavierStokes.Waves.Particular.Scaled.IntervalCopyTransport
import NavierStokes.Original.Actual.Carrier.CopySliceRegularity

/-!
# Band coherence of the particular increment

The band charts of Section 6.1 must agree on their overlaps after the particular update of step (i)
of Proposition 9.6. The source of that update is the residual of the current state; its reference
value is rebased to the native cover and solved along the common-cover graph (Proposition 7.2). For
two bands `n` and `m` with `index n + k = index m`, the copy geometry, clock length, cutoff and
tangent data of the solve compose correctly under the band map, and so the copy amplitudes, the
common velocity and pressure, and the Gaussian error match with the velocity weight. Full auxiliary
fibers and the differentiated copy cutoffs are kept. A zero source fiber needs no path regularity.

## Main definitions

* `bandMap`: the map between the absolute coordinates of two bands.
* `PathRegular`: continuity of the transport coefficient and forcings along the clock path.
* `SourceInputs`: the source hypotheses of the band comparison.

## Main results

* `raw_outputs`: the raw amplitude, pressure and Gaussian error transform between bands, since
  the copy amplitudes and the common velocity and pressure do, and the Gaussian error transforms
  with the velocity weight.
* `corrected_amplitude_on`: the corrected amplitude transforms on the wave domain.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6, Step 1: Proposition 7.2 for each grouped source on the common
  auxiliary torus; Section 8.7: the agreement between charts.
-/

open NavierStokes.SelectedParticularStageControls (Label)

noncomputable section

namespace NavierStokes.SelectedParticularCoherence

open Set Function Filter WeightedClasses CorrectionState HarmonicCalculus
open CommonCoverSolve TorusInverse PhysicalParticularWave
open CorrectionInitialization
open CorrectionInitialization.SelectedPrimary hiding Label
open scoped ContDiff Topology BigOperators

variable {B N0 : ℕ}

/-- The copy construction of the particular update at the current state. -/
noncomputable def copyData (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) : PeriodizedWaveBounds.CopyData WaveSpace Frequency :=
  (SelectedParticularStageControls.parameters x l).copyData
    (SelectedParticularStageControls.assembly x l).context
    (SelectedParticularStageControls.assembly x l).state
    (SelectedParticularStageControls.assembly x l).carrierBlock
    (SelectedParticularStageControls.assembly x l).gaussianInput
    (SelectedParticularStageControls.assembly x l).aliasInput j

/-- The corrected coefficients of harmonic `j` of the particular update. -/
noncomputable def corrected (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) : LinearWaveBounds.WaveCoefficients WaveSpace :=
  SelectedParticularRealization.corrected (SelectedParticularStageControls.assembly x l)
    SelectedParticularStageControls.associatedStrip h (SelectedParticularStageControls.gap l) j

/-- The target operator is the common-cover graph at the target band. This does not depend on the
source. -/
theorem targetChart (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (n : ℕ) :
    SelectedParticularRealization.TargetChart (SelectedParticularStageControls.assembly x l)
      SelectedParticularStageControls.associatedStrip h n (CommonWindow.index h n) := by
  constructor
  · rfl
  · funext z
    apply waveEquiv.injective
    change (SelectedParticularStageControls.directions (B := B)).radialField n (waveEquiv z) = _
    rw [SelectedReferenceRebase.associatedDirections_radial,
      SelectedReferenceRebase.associatedContext_frame]
    rfl
  · rfl
  · funext z
    apply waveEquiv.injective
    change (SelectedParticularStageControls.directions (B := B)).axialField
      (UniformBlockBounds.nativeStrip
        SelectedParticularStageControls.associatedStrip) n (waveEquiv z) = _
    rw [SelectedReferenceRebase.associatedDirections_axial,
      SelectedReferenceRebase.associatedContext_frame]
    rfl

/-! ## Composition of the primitive copy data

These identities allow two current bands to be compared directly.  In
particular, they do not require extending a current reference-band state
outside the slow overlap on which state coherence was proved.
-/

/-- Ratio powers compose: `(Q/Q_m)^a (Q_m/Q_r)^a = (Q/Q_r)^a`. -/
private theorem ratioPower_comp {Q Qm Qr : ℝ} (hQm : 0 < Qm) (a : ℝ) :
    ratioPower Q Qm a * ratioPower Qm Qr a = ratioPower Q Qr a := by
  unfold ratioPower
  exact div_mul_div_cancel₀ (Real.rpow_pos_of_pos hQm a).ne'

/-- Parameter changes compose. -/
private theorem parameterChange_comp (h Q Qm Qr : ℝ) (hQm : 0 < Qm) (p : Parameter) :
    parameterChange h Qm Qr (parameterChange h Q Qm p) = parameterChange h Q Qr p := by
  ext <;> simp only [parameterChange, ← mul_assoc]
  all_goals rw [mul_comm (ratioPower Qm Qr _), ratioPower_comp hQm]

/-- Normal weights compose. -/
private theorem normalWeight_comp {Q Qm Qr K Km Kr : ℝ} (hQm : 0 < Qm) (hKm : Km ≠ 0) :
    normalWeight Q Qm K Km * normalWeight Qm Qr Km Kr = normalWeight Q Qr K Kr := by
  by_cases hK : K = 0
  · simp [normalWeight, hK]
  unfold normalWeight
  calc
    _ = ((Km / K) * (Kr / Km)) *
        (ratioPower Q Qm (1/2) * ratioPower Qm Qr (1/2)) := by ring
    _ = _ := by rw [ratioPower_comp hQm]; field_simp [hKm, hK]

/-- Native time maps compose by multiplying the scales. -/
private theorem nativeTimeMap_comp (r s : ℝ) (z : Plane) :
    CopySolveCompatibility.nativeTimeMap 0 r (CopySolveCompatibility.nativeTimeMap 0 s z) =
      CopySolveCompatibility.nativeTimeMap 0 (r*s) z := by
  ext <;> simp [CopySolveCompatibility.nativeTimeMap, mul_assoc]

/-- Scaled bases compose by multiplying the scales. -/
private theorem scaledBasis_comp (e : Plane ≃L[ℝ] Plane) (r s : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    CommonCoverClass.scaledBasis (CommonCoverClass.scaledBasis e r hr) s hs =
      CommonCoverClass.scaledBasis e (r*s) (mul_ne_zero hr hs) := by
  apply ContinuousLinearEquiv.ext
  funext z
  simp only [CommonCoverClass.scaledBasis_apply, mul_assoc]

/-- Transported copy geometries compose. -/
private theorem transportGeometry_comp (g : Geometry) (k d : ℕ) (r s : ℝ)
    (hr : r ≠ 0) (hs : s ≠ 0) :
    CopySolveCompatibility.transportGeometry
      (CopySolveCompatibility.transportGeometry g k 0 r hr) d 0 s hs =
      CopySolveCompatibility.transportGeometry g (k+d) 0 (r*s) (mul_ne_zero hr hs) := by
  simp only [CopySolveCompatibility.transportGeometry, CopySolveCompatibility.refineGeometry,
    CopySolveCompatibility.timeGeometry, scaledBasis_comp, Nat.add_assoc]
  simp

/-- Transported tangent data compose. -/
private theorem transportTangent_comp (t : TangentData Parameter ℝ^3)
    (f g : Parameter → Parameter) (k d : ℕ) (r s a b v w : ℝ) :
    ScaledTangentTransport.transportTangent
      (ScaledTangentTransport.transportTangent t f k 0 r a v) g d 0 s b w =
      ScaledTangentTransport.transportTangent t (fun p ↦ f (g p)) (k+d) 0
        (r*s) (a*b) (v*w) := by
  unfold ScaledTangentTransport.transportTangent
  congr 1 <;> funext z <;>
    simp [nativeTimeMap_comp, CopySolveCompatibility.coverPower_add,
      smul_smul, mul_assoc, mul_left_comm, mul_comm]

/-- If `index n + k = index m`, the gap of band `n` is the gap of band `m` plus `k`. -/
private theorem gap_comp (l : Label B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (hm : CommonWindow.index h m ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand l.2)) :
    SelectedParticularStageControls.gap l m + k = SelectedParticularStageControls.gap l n := by
  unfold SelectedParticularStageControls.gap
  omega

/-- The copy geometry of band `n` is the geometry of band `m` transported by `k` levels and the
clock weight. -/
private theorem parameters_geometry (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (hm : CommonWindow.index h m ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand l.2)) :
    CopySolveCompatibility.transportGeometry
      ((SelectedParticularStageControls.parameters x l).geometry m)
      k 0 (clockWeight h (ChartScales.Q n) (ChartScales.Q m))
        (ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m) _).ne' =
      (SelectedParticularStageControls.parameters x l).geometry n := by
  change CopySolveCompatibility.transportGeometry
    (CopySolveCompatibility.transportGeometry (SelectedParticularStageControls.reference l).geometry
      (SelectedParticularStageControls.gap l m) 0
      (clockWeight h (ChartScales.Q m) (ChartScales.Q (BaseChartJets.cellBand l.2))) _)
    k 0 (clockWeight h (ChartScales.Q n) (ChartScales.Q m)) _ = _
  erw [transportGeometry_comp, gap_comp l n m k hi hm]
  have hr : clockWeight h (ChartScales.Q m) (ChartScales.Q (BaseChartJets.cellBand l.2)) *
      clockWeight h (ChartScales.Q n) (ChartScales.Q m) =
      clockWeight h (ChartScales.Q n) (ChartScales.Q (BaseChartJets.cellBand l.2)) := by
    rw [mul_comm]
    exact ratioPower_comp (ChartScales.Q_pos m) _
  simp only [hr]
  rfl

/-- The clock length of band `n` is the length of band `m` divided by the clock weight. -/
private theorem parameters_length (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (n m : ℕ) :
    (SelectedParticularStageControls.parameters x l).length m /
      clockWeight h (ChartScales.Q n) (ChartScales.Q m) =
      (SelectedParticularStageControls.parameters x l).length n := by
  change (_ / clockWeight h (ChartScales.Q m) (ChartScales.Q (BaseChartJets.cellBand l.2))) /
    clockWeight h (ChartScales.Q n) (ChartScales.Q m) = _
  rw [div_div, mul_comm]
  change _ / (ratioPower _ _ _ * ratioPower _ _ _) = _
  rw [ratioPower_comp (ChartScales.Q_pos m)]
  rfl

/-- The cutoff of band `n` is the cutoff of band `m` after the native time map. -/
private theorem parameters_cutoff (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (n m : ℕ) :
    (SelectedParticularStageControls.parameters x l).cutoff m ∘
      CopySolveCompatibility.nativeTimeMap 0 (clockWeight h (ChartScales.Q n) (ChartScales.Q m)) =
      (SelectedParticularStageControls.parameters x l).cutoff n := by
  funext z
  change (SelectedParticularStageControls.reference l).cutoff
    (CopySolveCompatibility.nativeTimeMap 0
      (clockWeight h (ChartScales.Q m) (ChartScales.Q (BaseChartJets.cellBand l.2)))
      (CopySolveCompatibility.nativeTimeMap 0
        (clockWeight h (ChartScales.Q n) (ChartScales.Q m)) z)) = _
  rw [nativeTimeMap_comp, mul_comm]
  change (SelectedParticularStageControls.reference l).cutoff
    (CopySolveCompatibility.nativeTimeMap 0 (ratioPower _ _ _ * ratioPower _ _ _) z) = _
  rw [ratioPower_comp (ChartScales.Q_pos m)]
  rfl

/-- The tangent data of band `n` is the tangent data of band `m` transported along the parameter
change. -/
private theorem parameters_tangent (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (hm : CommonWindow.index h m ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand l.2))
    (hKm : (j : ℝ) * (x.coefficients.blocks l).frequency m ≠ 0) :
    ScaledTangentTransport.transportTangent
      ((SelectedParticularStageControls.parameters x l).tangent j m)
      (parameterChange h (ChartScales.Q n) (ChartScales.Q m)) k 0
      (clockWeight h (ChartScales.Q n) (ChartScales.Q m))
      (velocityWeight h (ChartScales.Q n) (ChartScales.Q m))
      (normalWeight (ChartScales.Q n) (ChartScales.Q m)
        ((j : ℝ) * (x.coefficients.blocks l).frequency n)
        ((j : ℝ) * (x.coefficients.blocks l).frequency m)) =
      (SelectedParticularStageControls.parameters x l).tangent j n := by
  change ScaledTangentTransport.transportTangent
    (ScaledTangentTransport.transportTangent
      (SelectedParticularStageControls.reference l |>.tangent j)
      (parameterChange h (ChartScales.Q m) (ChartScales.Q (BaseChartJets.cellBand l.2)))
      (SelectedParticularStageControls.gap l m) 0
      (clockWeight h (ChartScales.Q m) (ChartScales.Q (BaseChartJets.cellBand l.2)))
      (velocityWeight h (ChartScales.Q m) (ChartScales.Q (BaseChartJets.cellBand l.2)))
      (normalWeight (ChartScales.Q m) (ChartScales.Q (BaseChartJets.cellBand l.2))
        ((j : ℝ) * (x.coefficients.blocks l).frequency m)
        ((j : ℝ) * (x.coefficients.blocks l).frequency (BaseChartJets.cellBand l.2))))
          _ _ _ _ _ _ = _
  rw [transportTangent_comp, gap_comp l n m k hi hm]
  have hp := funext (parameterChange_comp h (ChartScales.Q n) (ChartScales.Q m)
    (ChartScales.Q (BaseChartJets.cellBand l.2)) (ChartScales.Q_pos m))
  rw [hp]
  have hr : clockWeight h (ChartScales.Q m) (ChartScales.Q (BaseChartJets.cellBand l.2)) *
      clockWeight h (ChartScales.Q n) (ChartScales.Q m) =
      clockWeight h (ChartScales.Q n) (ChartScales.Q (BaseChartJets.cellBand l.2)) := by
    rw [mul_comm]; exact ratioPower_comp (ChartScales.Q_pos m) _
  have ha : velocityWeight h (ChartScales.Q m) (ChartScales.Q (BaseChartJets.cellBand l.2)) *
      velocityWeight h (ChartScales.Q n) (ChartScales.Q m) =
      velocityWeight h (ChartScales.Q n) (ChartScales.Q (BaseChartJets.cellBand l.2)) := by
    rw [mul_comm]; exact ratioPower_comp (ChartScales.Q_pos m) _
  rw [hr, ha, mul_comm (normalWeight _ _ _ _), normalWeight_comp (ChartScales.Q_pos m) hKm]
  rfl

/-- On the overlap of two bands, the source of band `n` is the transported source of band `m`. The
fast variables stay free and every excluded residual term is kept. -/
private theorem source_band (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    {V : Set Plane} (hV : IsOpen V) (htime : ∀ s ∈ V, 0 < s.1)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (HS : SelectedReferenceRebase.StateComparison x V n m k)
    (HB : SelectedReferenceRebase.BlockComparison x l V n m k)
    (j : ℤ) (p : Parameter) (hp : p.2 ∈ V) (Y : Plane) :
    ParticularWaveAssembly.residualSource (SelectedParticularStageControls.assembly x l).context
      (SelectedParticularStageControls.assembly x l).state
      (SelectedParticularStageControls.assembly x l).carrierBlock
      (SelectedParticularStageControls.assembly x l).gaussianInput
      (SelectedParticularStageControls.assembly x l).aliasInput j n (p,Y) =
    ScaledTangentTransport.transportSource
      (ParticularWaveAssembly.residualSource (SelectedParticularStageControls.assembly x l).context
        (SelectedParticularStageControls.assembly x l).state
        (SelectedParticularStageControls.assembly x l).carrierBlock
        (SelectedParticularStageControls.assembly x l).gaussianInput
        (SelectedParticularStageControls.assembly x l).aliasInput j m)
      (parameterChange h (ChartScales.Q n) (ChartScales.Q m)) k
      (clockWeight h (ChartScales.Q n) (ChartScales.Q m))
      (velocityWeight h (ChartScales.Q n) (ChartScales.Q m)) (p,Y) := by
  have he := HS.source (SelectedInitialCoherence.context_band B htime n m k hi)
    (PhysicalMeanDomain.slowDomain_open hV) (GaugeStateCoherence.bandScale_pos n m).ne'
      HB j (x := CorrectionStep.cycleAssoc.symm (p,Y)) hp
  rw [SelectedReferenceRebase.state_sourceWeight] at he
  rw [SelectedReferenceRebase.assembly_source]
  change _ = (clockWeight _ _ _ * velocityWeight _ _ _) • _
  rw [clock_mul_velocity (ChartScales.Q_pos n) (ChartScales.Q_pos m),
    SelectedReferenceRebase.assembly_source]
  simpa only [← SelectedReferenceRebase.associatedChart_stateChart,
    PhysicalResidualNaturality.associatedChart_apply] using he

/-! ## The global linear map and its spatial directions -/

/-- The linear chart from wave space to absolute coordinates in band `n`. -/
noncomputable def absoluteMap (n : ℕ) : WaveSpace ≃L[ℝ] SelectedPrimaryCoherence.Absolute :=
  SelectedParticularStageControls.nativeToFull.toContinuousLinearEquiv.trans
    (SelectedPrimaryCoherence.absoluteChart n)

/-- The linear map from band `n` coordinates to band `m` coordinates. -/
noncomputable def bandMap (n m : ℕ) : WaveSpace ≃L[ℝ] WaveSpace :=
  (absoluteMap n).trans (absoluteMap m).symm

/-- The band map commutes with the absolute charts. -/
private theorem absoluteMap_band (n m : ℕ) (z : WaveSpace) :
    absoluteMap m (bandMap n m z) = absoluteMap n z :=
  (absoluteMap m).apply_symm_apply _

/-- If `index n + k = index m`, the band map is the parameter change on the slow variables and the
cover power `k` on the plane. -/
theorem bandMap_apply (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (z : WaveSpace) :
    bandMap n m z = ((parameterChange h (ChartScales.Q n) (ChartScales.Q m) z.1.1,z.1.2),
      coverPower k z.2) := by
  apply (absoluteMap m).injective
  rw [absoluteMap_band]
  change (SelectedPrimaryCoherence.absoluteChart n)
    (SelectedParticularStageControls.nativeToFull z) = (SelectedPrimaryCoherence.absoluteChart m) _
  rw [SelectedPrimaryCoherence.absoluteChart_apply, SelectedPrimaryCoherence.absoluteChart_apply]
  apply Prod.ext
  · symm
    change toAbsolute m (CorrectionStep.cycleAssoc.symm
      (PhysicalResidualNaturality.associatedChart h (ChartScales.Q_pos n) (ChartScales.Q_pos m)
        k (z.1.1,z.2))) = _
    rw [SelectedReferenceRebase.associatedChart_stateChart]
    exact SelectedPrimaryCoherence.toAbsolute_bandChart n m k hi _
  · rfl

/-- The absolute radius is `sqrt(Q_n)` times the native radius. -/
private theorem absoluteMap_radius (n : ℕ) (z : WaveSpace) :
    SelectedPrimaryCoherence.absoluteRadius (absoluteMap n z) =
      Real.sqrt (ChartScales.Q n) * z.1.1.1 :=
  SelectedPrimaryCoherence.absoluteChart_radius n (SelectedParticularStageControls.nativeToFull z)

/-- The absolute chart sends the radial field to `sqrt(Q_n)` times the absolute radial field. -/
private theorem absoluteMap_radial (B n : ℕ) (z : WaveSpace) :
    absoluteMap n ((SelectedParticularStageControls.directions (B := B)).radialField n z) =
      Real.sqrt (ChartScales.Q n) • SelectedPrimaryCoherence.absoluteRadial (absoluteMap n z) := by
  simp only [absoluteMap, SelectedParticularStageControls.directions,
    ParticularWaveBounds.reindex_radialField, ParticularWaveBounds.reindexVector,
    ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply]
  exact SelectedPrimaryCoherence.absoluteChart_radial B n _

/-- The absolute chart sends the fast field to `Q_n^{1+h}` times the absolute fast field. -/
private theorem absoluteMap_fast (B n : ℕ) (z : WaveSpace) :
    absoluteMap n ((SelectedParticularStageControls.directions (B := B)).fastField n z) =
      ChartScales.Q n ^ (1+h) • SelectedPrimaryCoherence.absoluteFast (absoluteMap n z) := by
  simp only [absoluteMap, SelectedParticularStageControls.directions,
    ParticularWaveBounds.reindex_fastField, ParticularWaveBounds.reindexVector,
    ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply]
  exact SelectedPrimaryCoherence.absoluteChart_fast B n _

/-- If two charts scale fields `U` and `V` to a common field `W` by `a` and `b`, the transition map
sends `U` to `a/b` times `V`. -/
private theorem between_direction {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e f : E ≃L[ℝ] F) (a b : ℝ) (hb : b ≠ 0) (U V : E → E) (W : F → F)
    (he : ∀ z, e (U z) = a • W (e z)) (hf : ∀ z, f (V z) = b • W (f z)) (z : E) :
    (e.trans f.symm) (U z) = (a/b) • V ((e.trans f.symm) z) := by
  apply f.injective
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply,
    map_smul, hf, he, smul_smul, div_mul_cancel₀ _ hb]

/-- The band map sends the fast field of band `n` to a multiple of the fast field of band `m`. -/
private theorem bandMap_fast (B n m : ℕ) (z : WaveSpace) :
    bandMap n m ((SelectedParticularStageControls.directions (B := B)).fastField n z) =
      clockWeight h (ChartScales.Q n) (ChartScales.Q m) •
        (SelectedParticularStageControls.directions (B := B)).fastField m (bandMap n m z) := by
  have he := between_direction (absoluteMap n) (absoluteMap m) _ _
    (Real.rpow_pos_of_pos (ChartScales.Q_pos m) (1+h)).ne' _ _ _
    (absoluteMap_fast B n) (absoluteMap_fast B m) z
  change _ = (ChartScales.Q n ^ (1+h) / ChartScales.Q m ^ (1+h)) • _ at he
  simp only [clockWeight, ratioPower, CoordinateAlgebra.A,
    show (1/2 : ℝ) + h + 1/2 = 1+h by ring] at he ⊢
  exact he

/-- The absolute chart sends the axial field to a multiple of the absolute axial field. -/
private theorem absoluteMap_axial (B n : ℕ) (z : WaveSpace) :
    absoluteMap n ((SelectedParticularStageControls.directions (B := B)).axialField
      (UniformBlockBounds.nativeStrip
        SelectedParticularStageControls.associatedStrip) n z) =
      Real.sqrt (ChartScales.Q n) • SelectedPrimaryCoherence.absoluteAxial (absoluteMap n z) := by
  change (SelectedPrimaryCoherence.absoluteChart n)
    (SelectedParticularStageControls.nativeToFull
      (SelectedParticularStageControls.nativeToFull.symm
        ((PrimaryResidualClass.directions (commonContext B)).axialField
          (HarmonicWaveInteraction.productStrip
            (BaseContextAssembly.nativeStrip nominal standardRegion)) n
          (SelectedParticularStageControls.nativeToFull z)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact SelectedPrimaryCoherence.absoluteChart_axial B n standardRegion _

/-- The absolute chart sends the angular direction to the absolute angular direction. -/
private theorem absoluteMap_angular (B n : ℕ) (z : WaveSpace) :
    absoluteMap n (SelectedParticularStageControls.directions (B := B)).angular =
      SelectedPrimaryCoherence.absoluteAngular (absoluteMap n z) := by
  change (SelectedPrimaryCoherence.absoluteChart n)
    (SelectedParticularStageControls.nativeToFull
      (SelectedParticularStageControls.nativeToFull.symm
        (PrimaryResidualClass.directions (commonContext B)).angular)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact SelectedPrimaryCoherence.absoluteChart_angular B n _

/-- The band map sends the radial field of band `n` to a multiple of the radial field of band `m`.
-/
theorem bandMap_radial (B n m : ℕ) (z : WaveSpace) :
    bandMap n m ((SelectedParticularStageControls.directions (B := B)).radialField n z) =
      ratioPower (ChartScales.Q n) (ChartScales.Q m) (1/2) •
        (SelectedParticularStageControls.directions (B := B)).radialField m (bandMap n m z) := by
  have he := between_direction (absoluteMap n) (absoluteMap m) _ _
    (Real.sqrt_pos.mpr (ChartScales.Q_pos m)).ne' _ _ _
    (absoluteMap_radial B n) (absoluteMap_radial B m) z
  simp only [Real.sqrt_eq_rpow, ratioPower] at he ⊢
  exact he

/-- The band map sends the axial field of band `n` to a multiple of the axial field of band `m`. -/
theorem bandMap_axial (B n m : ℕ) (z : WaveSpace) :
    bandMap n m ((SelectedParticularStageControls.directions (B := B)).axialField
      (UniformBlockBounds.nativeStrip
        SelectedParticularStageControls.associatedStrip) n z) =
      ratioPower (ChartScales.Q n) (ChartScales.Q m) (1/2) •
        (SelectedParticularStageControls.directions (B := B)).axialField
          (UniformBlockBounds.nativeStrip
            SelectedParticularStageControls.associatedStrip) m (bandMap n m z) := by
  have he := between_direction (absoluteMap n) (absoluteMap m) _ _
    (Real.sqrt_pos.mpr (ChartScales.Q_pos m)).ne' _ _ _
    (absoluteMap_axial B n) (absoluteMap_axial B m) z
  simp only [Real.sqrt_eq_rpow, ratioPower] at he ⊢
  exact he

/-- The band map fixes the angular direction. -/
theorem bandMap_angular (B n m : ℕ) (z : WaveSpace) :
    bandMap n m (SelectedParticularStageControls.directions (B := B)).angular =
      (SelectedParticularStageControls.directions (B := B)).angular := by
  have he := between_direction (absoluteMap n) (absoluteMap m) 1 1 one_ne_zero
    (fun _ ↦ (SelectedParticularStageControls.directions (B := B)).angular)
    (fun _ ↦ (SelectedParticularStageControls.directions (B := B)).angular)
    SelectedPrimaryCoherence.absoluteAngular
    (by simpa only [one_smul] using absoluteMap_angular B n)
    (by simpa only [one_smul] using absoluteMap_angular B m) z
  simp only [div_self one_ne_zero, one_smul] at he
  exact he

/-- The band map scales the radius by `(Q_n/Q_m)^{1/2}`. -/
theorem bandMap_radius (n m : ℕ) (z : WaveSpace) :
    (bandMap n m z).1.1.1 =
      ratioPower (ChartScales.Q n) (ChartScales.Q m) (1/2) * z.1.1.1 := by
  have he := absoluteMap_radius m (bandMap n m z)
  rw [absoluteMap_band, absoluteMap_radius] at he
  have hm := (Real.sqrt_pos.mpr (ChartScales.Q_pos m)).ne'
  calc
    _ = (Real.sqrt (ChartScales.Q n) * z.1.1.1) / Real.sqrt (ChartScales.Q m) :=
      (eq_div_iff hm).2 (by simpa only [mul_comm] using he.symm)
    _ = _ := by
      unfold ratioPower
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      ring

/-- The cutoff of each band is supported in its clock interval. -/
private theorem parameter_cutoff_support (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (n : ℕ) :
    support ((SelectedParticularStageControls.parameters x l).cutoff n) ⊆
      univ ×ˢ Icc 0 ((SelectedParticularStageControls.parameters x l).length n) := by
  intro z hz
  have hr : 0 < clockWeight h (ChartScales.Q n) (ChartScales.Q (BaseChartJets.cellBand l.2)) :=
    ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos (BaseChartJets.cellBand l.2)) _
  have hb : 0 + clockWeight h (ChartScales.Q n) (ChartScales.Q (BaseChartJets.cellBand l.2)) * z.2 ∈
      Icc 0 (SelectedParticularStageControls.reference l).length := by
    by_contra hn
    exact hz (mul_eq_zero_of_right _ (PrimaryPulseBounds.slotCutoff_eq_zero_of_notMem_Icc
      (SelectedParticularStageControls.reference l).length_pos hn))
  refine ⟨mem_univ _, ?_, ?_⟩
  · exact nonneg_of_mul_nonneg_right (by simpa using hb.1) hr
  · apply (le_div_iff₀ hr).2
    have hh := hb.2
    simp only [zero_add, mul_comm] at hh ⊢
    exact hh

/-- The residual source of harmonic `j` in band `n`. -/
noncomputable def source (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n : ℕ) : Parameter × Plane → ComplexVector :=
  ParticularWaveAssembly.residualSource (SelectedParticularStageControls.assembly x l).context
    (SelectedParticularStageControls.assembly x l).state
      (SelectedParticularStageControls.assembly x l).carrierBlock
    (SelectedParticularStageControls.assembly x l).gaussianInput
    (SelectedParticularStageControls.assembly x l).aliasInput j n

/-- Continuity along the finite clock path of the coefficient and of the real and imaginary
forcings. No continuation in the clock variable is required. -/
structure PathRegular (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (p : Parameter) (Y : Plane) (copy : Frequency) : Prop where
  /-- The transport coefficient is continuous along the path. -/
  coefficient :
    Continuous (fun s : Icc 0 ((SelectedParticularStageControls.parameters x l).length n) ↦
      ((SelectedParticularStageControls.parameters x l).tangent j n).linearData.coefficientAlong
        ((SelectedParticularStageControls.parameters x l).geometry n) copy ((p, Y), s))
  /-- The real forcing is continuous along the path. -/
  realForcing :
    Continuous (fun s : Icc 0 ((SelectedParticularStageControls.parameters x l).length n) ↦
      (ParticularWaveBounds.realData ((SelectedParticularStageControls.parameters x l).tangent j n)
        (source x l j n)).linearData.forcingAlong
        ((SelectedParticularStageControls.parameters x l).geometry n) copy ((p, Y), s))
  /-- The imaginary forcing is continuous along the path. -/
  imagForcing :
    Continuous (fun s : Icc 0 ((SelectedParticularStageControls.parameters x l).length n) ↦
      (ParticularWaveBounds.imagData ((SelectedParticularStageControls.parameters x l).tangent j n)
        (source x l j n)).linearData.forcingAlong
        ((SelectedParticularStageControls.parameters x l).geometry n) copy ((p, Y), s))

section CopyComparison

variable (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
  {V : Set Plane} (hV : IsOpen V) (htime : ∀ s ∈ V, 0 < s.1)
  (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
  (hm : CommonWindow.index h m ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand l.2))
  (HS : SelectedReferenceRebase.StateComparison x V n m k)
  (HB : SelectedReferenceRebase.BlockComparison x l V n m k)
  (j : ℤ) (hKn : (j : ℝ) * (x.coefficients.blocks l).frequency n ≠ 0)
  (hKm : (j : ℝ) * (x.coefficients.blocks l).frequency m ≠ 0)
  (p : Parameter) (hp : p.2 ∈ V) (Y : Plane)

include hV htime hi hm HS HB hKn hKm hp in
/-- Under path regularity in band `m`, the copy velocity of band `n` is the weighted copy velocity
of band `m` along the band map. -/
private theorem copy_amplitude_band (copy : Frequency)
    (H : PathRegular x l j m (parameterChange h (ChartScales.Q n) (ChartScales.Q m) p)
      (coverPower k Y) copy)
    (hslot : (((SelectedParticularStageControls.parameters x l).geometry n).coordinates copy Y).2 ∈
      Icc 0 ((SelectedParticularStageControls.parameters x l).length n)) :
    ParticularWaveBounds.complexCopyVelocity
      ((SelectedParticularStageControls.parameters x l).tangent j n)
      (source x l j n) ((SelectedParticularStageControls.parameters x l).geometry n)
      ((SelectedParticularStageControls.parameters x l).length_pos n).le copy (p,Y) =
      velocityWeight h (ChartScales.Q n) (ChartScales.Q m) •
        ParticularWaveBounds.complexCopyVelocity
          ((SelectedParticularStageControls.parameters x l).tangent j m)
          (source x l j m) ((SelectedParticularStageControls.parameters x l).geometry m)
          ((SelectedParticularStageControls.parameters x l).length_pos m).le copy
          (parameterChange h (ChartScales.Q n) (ChartScales.Q m) p,coverPower k Y) := by
  let r := clockWeight h (ChartScales.Q n) (ChartScales.Q m)
  let c := velocityWeight h (ChartScales.Q n) (ChartScales.Q m)
  let s := normalWeight (ChartScales.Q n) (ChartScales.Q m)
    ((j : ℝ) * (x.coefficients.blocks l).frequency n)
      ((j : ℝ) * (x.coefficients.blocks l).frequency m)
  have hr : 0 < r := ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m) _
  have hsn : s ≠ 0 := normalWeight_ne (ChartScales.Q_pos n) (ChartScales.Q_pos m) hKn hKm
  have hz : ((CopySolveCompatibility.transportGeometry
      ((SelectedParticularStageControls.parameters x l).geometry m) k 0 r hr.ne').coordinates copy
        Y).2 ∈
      Icc 0 ((SelectedParticularStageControls.parameters x l).length m / r) := by
    simpa only [r, parameters_geometry x l n m k hi hm, parameters_length x l n m] using hslot
  have he := IntervalCopyTransport.complexCopyVelocity_zeroEntry
    ((SelectedParticularStageControls.parameters x l).tangent j m) (source x l j m)
    (parameterChange h (ChartScales.Q n) (ChartScales.Q m))
    ((SelectedParticularStageControls.parameters x l).geometry m) k
    ((SelectedParticularStageControls.parameters x l).length m) r c s
    ((SelectedParticularStageControls.parameters x l).length_pos m) hr hsn p copy Y
    H.coefficient H.realForcing H.imagForcing hz
  have hs := SelectedReferenceRebase.copyVelocity_source_congr
    ((SelectedParticularStageControls.parameters x l).tangent j n) (source x l j n)
    (ScaledTangentTransport.transportSource (source x l j m)
      (parameterChange h (ChartScales.Q n) (ChartScales.Q m)) k r c)
    ((SelectedParticularStageControls.parameters x l).geometry n)
    ((SelectedParticularStageControls.parameters x l).length_pos n).le p
    (source_band x l hV htime n m k hi HS HB j p hp) copy Y
  apply hs.trans
  dsimp only [r, c, s] at he
  simp only [parameters_tangent x l j n m k hi hm hKm,
    parameters_geometry x l n m k hi hm] at he
  refine Eq.trans ?_ he
  exact ParticularWaveBounds.interval_congr
    (fun a b hab ↦ ParticularWaveBounds.complexCopyVelocity _ _ _ hab copy (p,Y))
    _ _ rfl (parameters_length x l n m).symm

include hV htime hi hm HS HB hKn hKm hp in
/-- Under path regularity for every copy, the common velocity of band `n` is the velocity weight
times the common velocity of band `m` along the band map. -/
private theorem common_amplitude_band
    (H : ∀ copy, PathRegular x l j m (parameterChange h (ChartScales.Q n) (ChartScales.Q m) p)
      (coverPower k Y) copy) :
    ParticularWaveBounds.commonVelocity
      ((SelectedParticularStageControls.parameters x l).tangent j n)
      (source x l j n) ((SelectedParticularStageControls.parameters x l).geometry n)
      ((SelectedParticularStageControls.parameters x l).length_pos n).le
      ((SelectedParticularStageControls.parameters x l).cutoff n) (p,Y) =
      velocityWeight h (ChartScales.Q n) (ChartScales.Q m) •
        ParticularWaveBounds.commonVelocity
          ((SelectedParticularStageControls.parameters x l).tangent j m)
          (source x l j m) ((SelectedParticularStageControls.parameters x l).geometry m)
          ((SelectedParticularStageControls.parameters x l).length_pos m).le
          ((SelectedParticularStageControls.parameters x l).cutoff m)
          (parameterChange h (ChartScales.Q n) (ChartScales.Q m) p,coverPower k Y) := by
  let r := clockWeight h (ChartScales.Q n) (ChartScales.Q m)
  let c := velocityWeight h (ChartScales.Q n) (ChartScales.Q m)
  let s := normalWeight (ChartScales.Q n) (ChartScales.Q m)
    ((j : ℝ) * (x.coefficients.blocks l).frequency n)
      ((j : ℝ) * (x.coefficients.blocks l).frequency m)
  have hr : 0 < r := ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m) _
  have hsn : s ≠ 0 := normalWeight_ne (ChartScales.Q_pos n) (ChartScales.Q_pos m) hKn hKm
  have he := IntervalCopyTransport.commonVelocity_zeroEntry
    ((SelectedParticularStageControls.parameters x l).tangent j m) (source x l j m)
    (parameterChange h (ChartScales.Q n) (ChartScales.Q m))
    ((SelectedParticularStageControls.parameters x l).geometry m) k
    ((SelectedParticularStageControls.parameters x l).length m) r c s
    ((SelectedParticularStageControls.parameters x l).length_pos m) hr hsn
    ((SelectedParticularStageControls.parameters x l).cutoff m) (parameter_cutoff_support x l m) p Y
    (fun copy _ ↦ (H copy).coefficient) (fun copy _ ↦ (H copy).realForcing)
    (fun copy _ ↦ (H copy).imagForcing)
  have hs := SelectedReferenceRebase.commonVelocity_source_congr
    ((SelectedParticularStageControls.parameters x l).tangent j n) (source x l j n)
    (ScaledTangentTransport.transportSource (source x l j m)
      (parameterChange h (ChartScales.Q n) (ChartScales.Q m)) k r c)
    ((SelectedParticularStageControls.parameters x l).geometry n)
    ((SelectedParticularStageControls.parameters x l).length_pos n).le
    ((SelectedParticularStageControls.parameters x l).cutoff n) p
    (source_band x l hV htime n m k hi HS HB j p hp) Y
  apply hs.trans
  dsimp only [r, c, s] at he
  simp only [parameters_tangent x l j n m k hi hm hKm,
    parameters_geometry x l n m k hi hm, parameters_cutoff x l n m] at he
  refine Eq.trans ?_ he
  exact ParticularWaveBounds.interval_congr
    (fun a b hab ↦ ParticularWaveBounds.commonVelocity _ _ _ hab _ (p,Y))
    _ _ rfl (parameters_length x l n m).symm

include hV htime hi hm HS HB hKn hKm hp in
/-- Under path regularity for every copy, the common pressure of band `n` is the pressure weight
times the common pressure of band `m` along the band map. -/
private theorem common_pressure_band
    (H : ∀ copy, PathRegular x l j m (parameterChange h (ChartScales.Q n) (ChartScales.Q m) p)
      (coverPower k Y) copy) :
    ParticularWaveBounds.commonPressure
      ((SelectedParticularStageControls.parameters x l).tangent j n)
      (source x l j n) ((SelectedParticularStageControls.parameters x l).geometry n)
      ((SelectedParticularStageControls.parameters x l).length_pos n).le
      ((SelectedParticularStageControls.parameters x l).cutoff n)
      ((j : ℝ) * (x.coefficients.blocks l).frequency n) (p,Y) =
      pressureWeight h (ChartScales.Q n) (ChartScales.Q m) •
        ParticularWaveBounds.commonPressure
          ((SelectedParticularStageControls.parameters x l).tangent j m)
          (source x l j m) ((SelectedParticularStageControls.parameters x l).geometry m)
          ((SelectedParticularStageControls.parameters x l).length_pos m).le
          ((SelectedParticularStageControls.parameters x l).cutoff m)
          ((j : ℝ) * (x.coefficients.blocks l).frequency m)
          (parameterChange h (ChartScales.Q n) (ChartScales.Q m) p,coverPower k Y) := by
  let r := clockWeight h (ChartScales.Q n) (ChartScales.Q m)
  let c := velocityWeight h (ChartScales.Q n) (ChartScales.Q m)
  let s := normalWeight (ChartScales.Q n) (ChartScales.Q m)
    ((j : ℝ) * (x.coefficients.blocks l).frequency n)
      ((j : ℝ) * (x.coefficients.blocks l).frequency m)
  have hr : 0 < r := ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m) _
  have hsn : s ≠ 0 := normalWeight_ne (ChartScales.Q_pos n) (ChartScales.Q_pos m) hKn hKm
  have he := IntervalCopyTransport.commonPressure_zeroEntry
    ((SelectedParticularStageControls.parameters x l).tangent j m) (source x l j m)
    (parameterChange h (ChartScales.Q n) (ChartScales.Q m))
    ((SelectedParticularStageControls.parameters x l).geometry m) k
    ((SelectedParticularStageControls.parameters x l).length m) r c s
    ((j : ℝ) * (x.coefficients.blocks l).frequency m)
      ((j : ℝ) * (x.coefficients.blocks l).frequency n)
    ((SelectedParticularStageControls.parameters x l).length_pos m) hr hsn hKm hKn
    ((SelectedParticularStageControls.parameters x l).cutoff m) (parameter_cutoff_support x l m) p Y
    (fun copy _ ↦ (H copy).coefficient) (fun copy _ ↦ (H copy).realForcing)
    (fun copy _ ↦ (H copy).imagForcing)
  dsimp only [r, c, s] at he
  rw [pressure_scaling (ChartScales.Q_pos n) (ChartScales.Q_pos m) hKn hKm] at he
  have hs := SelectedReferenceRebase.commonPressure_source_congr
    ((SelectedParticularStageControls.parameters x l).tangent j n) (source x l j n)
    (ScaledTangentTransport.transportSource (source x l j m)
      (parameterChange h (ChartScales.Q n) (ChartScales.Q m)) k r c)
    ((SelectedParticularStageControls.parameters x l).geometry n)
    ((SelectedParticularStageControls.parameters x l).length_pos n).le
    ((SelectedParticularStageControls.parameters x l).cutoff n)
    ((j : ℝ) * (x.coefficients.blocks l).frequency n) p
    (source_band x l hV htime n m k hi HS HB j p hp) Y
  exact hs.trans (by simpa only [r, c, parameters_tangent x l j n m k hi hm hKm,
    parameters_geometry x l n m k hi hm, parameters_length x l n m,
      parameters_cutoff x l n m] using he)

end CopyComparison

/-- The copy cutoff of band `n` is the copy cutoff of band `m` along the band map. -/
private theorem copy_cutoff_band (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (hm : CommonWindow.index h m ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand l.2))
    (copy : Frequency) :
    (copyData x l j).cutoff n copy = fun z ↦ (copyData x l j).cutoff m copy (bandMap n m z) := by
  funext z
  rw [bandMap_apply n m k hi]
  change (SelectedParticularStageControls.parameters x l).cutoff n
    (((SelectedParticularStageControls.parameters x l).geometry n).coordinates copy z.2) =
    (SelectedParticularStageControls.parameters x l).cutoff m
      (((SelectedParticularStageControls.parameters x l).geometry m).coordinates copy
        (coverPower k z.2))
  rw [← parameters_geometry x l n m k hi hm, ← parameters_cutoff x l n m]
  exact congrArg ((SelectedParticularStageControls.parameters x l).cutoff m)
    (ScaledTangentTransport.coordinates_transport _ k 0 _ _ copy z.2)

/-- Each copy cutoff is smooth. -/
private theorem copy_cutoff_smooth (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (copy : Frequency) :
    ContDiff ℝ ∞ ((copyData x l j).cutoff n copy) := by
  have hr : ContDiff ℝ ∞ (SelectedParticularStageControls.reference l).cutoff :=
    (clockWindow l.2).cutoff_contDiff.mul
      ((GaussianTailFlat.slotCutoff_contDiff _).comp contDiff_snd)
  exact ((hr.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd)))).comp
    (((SelectedParticularStageControls.parameters x l).geometry n).coordinates_contDiff copy)).comp
      contDiff_snd

/-- Where the fast derivative of a copy cutoff is nonzero, the clock coordinate lies in the clock
interval. -/
private theorem copy_derivative_slot (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (copy : Frequency) {z : WaveSpace}
    (hz : (SelectedParticularStageControls.directions (B := B)).fastDerivative
      (fun n ↦ (copyData x l j).cutoff n copy) n z ≠ 0) :
    (((SelectedParticularStageControls.parameters x l).geometry n).coordinates copy z.2).2 ∈
      Icc 0 ((SelectedParticularStageControls.parameters x l).length n) := by
  apply GaussianErrorNaturality.along_ne_zero_mem_closed
    (isClosed_Icc.preimage
      ((((SelectedParticularStageControls.parameters x l).geometry n).coordinates_contDiff
        copy).continuous.comp continuous_snd).snd) _
    ((SelectedParticularStageControls.directions (B := B)).fastField n) hz
  intro y hy
  exact (parameter_cutoff_support x l n hy).2

/-- On the overlap of two bands, the Gaussian errors match with the velocity weight along the band
map. -/
private theorem gaussian_band (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    {V : Set Plane} (hV : IsOpen V) (htime : ∀ s ∈ V, 0 < s.1)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (hm : CommonWindow.index h m ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand l.2))
    (HS : SelectedReferenceRebase.StateComparison x V n m k)
    (HB : SelectedReferenceRebase.BlockComparison x l V n m k)
    (j : ℤ) (hKn : (j : ℝ) * (x.coefficients.blocks l).frequency n ≠ 0)
    (hKm : (j : ℝ) * (x.coefficients.blocks l).frequency m ≠ 0)
    (z : WaveSpace) (hz : z.1.1.2 ∈ V)
    (H : ∀ copy, PathRegular x l j m
      (parameterChange h (ChartScales.Q n) (ChartScales.Q m) z.1.1) (coverPower k z.2) copy) :
    (copyData x l j).globalGaussian (SelectedParticularStageControls.directions (B := B)) n z =
      sourceWeight h (ChartScales.Q n) (ChartScales.Q m) •
        (copyData x l j).globalGaussian (SelectedParticularStageControls.directions (B := B))
          m (bandMap n m z) := by
  rw [← clock_mul_velocity (ChartScales.Q_pos n) (ChartScales.Q_pos m)]
  apply GaussianErrorNaturality.globalGaussian_transport (bandMap n m).toContinuousLinearMap
    (SelectedParticularStageControls.directions (B := B))
      (SelectedParticularStageControls.directions (B := B))
    (copyData x l j) (copyData x l j) n m
  · exact copy_cutoff_band x l j n m k hi hm
  · exact bandMap_fast B n m z
  · intro copy
    exact (copy_cutoff_smooth x l j m copy).contDiffAt.differentiableAt (by simp)
  · intro copy hne
    have hd := GaussianErrorNaturality.fast_cutoff_transport (bandMap n m).toContinuousLinearMap
      (SelectedParticularStageControls.directions (B := B))
        (SelectedParticularStageControls.directions (B := B))
      (copyData x l j) (copyData x l j) n m
      (clockWeight h (ChartScales.Q n) (ChartScales.Q m)) copy z
      (copy_cutoff_band x l j n m k hi hm copy) (bandMap_fast B n m z)
      ((copy_cutoff_smooth x l j m copy).contDiffAt.differentiableAt (by simp))
    have hdn : (SelectedParticularStageControls.directions (B := B)).fastDerivative
        (fun n ↦ (copyData x l j).cutoff n copy) n z ≠ 0 := by
      rw [hd]
      exact mul_ne_zero (ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m) _).ne' hne
    have hs := copy_derivative_slot x l j n copy hdn
    change (copyData x l j).amplitude n copy z =
      velocityWeight h (ChartScales.Q n) (ChartScales.Q m) •
        (copyData x l j).amplitude m copy (bandMap n m z)
    rw [bandMap_apply n m k hi]
    simp only [copyData, GaussianErrorNaturality.copyData_amplitude]
    exact copy_amplitude_band x l hV htime n m k hi hm HS HB j hKn hKm z.1.1 hz z.2 copy (H copy) hs
  · change (copyData x l j).source n z =
      (clockWeight h (ChartScales.Q n) (ChartScales.Q m) *
        velocityWeight h (ChartScales.Q n) (ChartScales.Q m)) •
        (copyData x l j).source m (bandMap n m z)
    rw [bandMap_apply n m k hi]
    exact source_band x l hV htime n m k hi HS HB j z.1.1 hz z.2

/-! ## Finite-path inputs and zero source fibers -/

/-- Continuity, support and ordering of the source: in the carrier, the source is continuous in the
plane variable, its support lies in the refined carrier of the label, and it vanishes unless the
band index is at most the native index of the cell. -/
structure SourceInputs (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0) : Prop where
  /-- The source is continuous in the plane variable. -/
  continuous : ∀ j n p, p.2 ∈ standardRegion.carrier →
    Continuous (fun Y : Plane ↦ source x l j n (p,Y))
  /-- The source is supported in the refined carrier of the label. -/
  supported : ∀ j n p, p.2 ∈ standardRegion.carrier → ∀ Y,
    source x l j n (p,Y) ≠ 0 →
      (p.1,(p.2,Y)) ∈ SelectedCoreSupport.refinedCarrier (l.2,l.1) n
  /-- The source vanishes unless the band index is at most the native index of the cell. -/
  ordered : ∀ j n p, p.2 ∈ standardRegion.carrier → ∀ Y,
    source x l j n (p,Y) ≠ 0 →
      CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand l.2)

/-- Source inputs give path regularity on nonzero source fibers. -/
private theorem SourceInputs.pathRegular {x : CorrectionStep.CycleState (Label B N0)}
    {l : Label B N0} (I : SourceInputs x l)
    (hfrequency : ∀ n, (x.coefficients.blocks l).frequency n = ChartScales.carrier h n)
    (j : ℤ) (hj : j ≠ 0) (n : ℕ) (p : Parameter) (hp : p.2 ∈ standardRegion.carrier)
    (hne : ∃ Y, source x l j n (p, Y) ≠ 0) (Y : Plane) (copy : Frequency) :
    PathRegular x l j n p Y copy := by
  have hs : ∃ Z : Plane, (p.1,(p.2,Z)) ∈ SelectedCoreSupport.refinedCarrier (l.2,l.1) n := by
    obtain ⟨Z,hZ⟩ := hne
    exact ⟨Z,I.supported j n p hp Z hZ⟩
  have ha := SelectedCopySliceRegularity.copy_slices_of_refinedFiber x l hfrequency j hj n p
    (standardRegion.time_pos p.2 hp) hs Y copy
  let G : Geometry := (SelectedParticularStageControls.parameters x l).geometry n
  let L : ℝ := (SelectedParticularStageControls.parameters x l).length n
  have ht : Continuous (fun s : Icc (0 : ℝ) L ↦ (Y,(s : ℝ))) :=
    continuous_const.prodMk continuous_subtype_val
  have hpath := (G.path_contDiff copy).continuous.comp ht
  have hf := (I.continuous j n p hp).comp hpath
  dsimp only [Function.comp_def] at hf
  exact ⟨ha.1, IntervalCopyTransport.real_forcingAlong_continuous _ _ _ _ _ _ ha.2 hf,
    IntervalCopyTransport.imag_forcingAlong_continuous _ _ _ _ _ _ ha.2 hf⟩

/-- On a zero source fiber, the copy amplitude vanishes. -/
private theorem copy_amplitude_zero (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (p : Parameter) (hz : ∀ Y, source x l j n (p, Y) = 0)
    (theta : ℝ) (Y : Plane) (copy : Frequency) :
    (copyData x l j).amplitude n copy ((p,theta),Y) = 0 := by
  rw [copyData, GaussianErrorNaturality.copyData_amplitude]
  exact ParticularWaveBounds.complexCopyVelocity_zero_of_path _ _ _ _ copy p Y (fun _ _ ↦ hz _)

/-- On a zero source fiber, the raw amplitude vanishes. -/
private theorem raw_amplitude_zero (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (p : Parameter) (hz : ∀ Y, source x l j n (p, Y) = 0)
    (theta : ℝ) (Y : Plane) :
    (SelectedReferenceRebase.currentCoefficients x l j).amplitude n ((p,theta),Y) = 0 := by
  change (∑' copy, (copyData x l j).cutoff n copy ((p,theta),Y) •
    (copyData x l j).amplitude n copy ((p,theta),Y)) = 0
  simp only [copy_amplitude_zero x l j n p hz, smul_zero, tsum_zero]

/-- On a zero source fiber, the raw pressure vanishes. -/
private theorem raw_pressure_zero (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ)
    (p : Parameter) (hz : ∀ Y, source x l j n (p, Y) = 0) (theta : ℝ) (Y : Plane) :
    (SelectedReferenceRebase.currentCoefficients x l j).pressure n ((p,theta),Y) = 0 := by
  rw [SelectedReferenceRebase.currentCoefficients,
    CorrectionStep.ParticularParameters.common_pressure]
  change (∑' copy, ((SelectedParticularStageControls.parameters x l).cutoff n
    (((SelectedParticularStageControls.parameters x l).geometry n).coordinates copy Y) : ℂ) *
      ParticularWaveBounds.complexCopyPressure _ _ _ _ copy _ (p,Y)) = 0
  trans ∑' _ : Frequency, (0 : ℂ)
  · apply tsum_congr
    intro copy
    by_cases hc : (SelectedParticularStageControls.parameters x l).cutoff n
        (((SelectedParticularStageControls.parameters x l).geometry n).coordinates copy Y) = 0
    · simp only [hc, Complex.ofReal_zero, zero_mul]
    · change (_ : ℂ) * ParticularWaveBounds.complexCopyPressure
        ((SelectedParticularStageControls.parameters x l).tangent j n) (source x l j n)
        ((SelectedParticularStageControls.parameters x l).geometry n)
        ((SelectedParticularStageControls.parameters x l).length_pos n).le copy
        ((j : ℝ) * (x.coefficients.blocks l).frequency n) (p,Y) = 0
      rw [ParticularWaveBounds.complexCopyPressure_zero_of_path _ _ _ _ copy _ p Y
        (fun _ _ ↦ hz _) (parameter_cutoff_support x l n hc).2, mul_zero]
  · exact tsum_zero

/-- On a zero source fiber, the Gaussian error vanishes. -/
private theorem gaussian_zero (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (p : Parameter) (hz : ∀ Y, source x l j n (p, Y) = 0)
    (theta : ℝ) (Y : Plane) :
    (copyData x l j).globalGaussian (SelectedParticularStageControls.directions (B := B))
      n ((p,theta),Y) = 0 := by
  have hs : (copyData x l j).source n ((p,theta),Y) = 0 := hz Y
  simp only [PeriodizedWaveBounds.CopyData.globalGaussian, PeriodizedWaveBounds.CopyData.globalTail,
    PeriodizedWaveBounds.copySum, PeriodizedWaveBounds.CopyData.localTail,
      copy_amplitude_zero x l j n p hz,
    smul_zero, tsum_zero, hs, add_zero]

/-- The three raw output identities (amplitude, pressure and Gaussian error) follow from the source.
A zero source fiber needs no regularity or ordering. -/
theorem raw_outputs (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (I : SourceInputs x l)
    (hfrequency : ∀ n, (x.coefficients.blocks l).frequency n = ChartScales.carrier h n)
    {V : Set Plane} (hV : IsOpen V) (htime : ∀ s ∈ V, 0 < s.1)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (HS : SelectedReferenceRebase.StateComparison x V n m k)
    (HB : SelectedReferenceRebase.BlockComparison x l V n m k)
    (j : ℤ) (hj : j ≠ 0) (z : WaveSpace) (hz : z.1.1.2 ∈ V)
    (hmap : (parameterChange h (ChartScales.Q n) (ChartScales.Q m) z.1.1).2 ∈
      standardRegion.carrier) :
    (SelectedReferenceRebase.currentCoefficients x l j).amplitude n z =
        velocityWeight h (ChartScales.Q n) (ChartScales.Q m) •
          (SelectedReferenceRebase.currentCoefficients x l j).amplitude m (bandMap n m z) ∧
    (SelectedReferenceRebase.currentCoefficients x l j).pressure n z =
        pressureWeight h (ChartScales.Q n) (ChartScales.Q m) •
          (SelectedReferenceRebase.currentCoefficients x l j).pressure m (bandMap n m z) ∧
    (copyData x l j).globalGaussian (SelectedParticularStageControls.directions (B := B)) n z =
        sourceWeight h (ChartScales.Q n) (ChartScales.Q m) •
          (copyData x l j).globalGaussian (SelectedParticularStageControls.directions (B := B)) m
            (bandMap n m z) := by
  classical
  have hk (a : ℕ) : (j : ℝ) * (x.coefficients.blocks l).frequency a ≠ 0 := by
    rw [hfrequency]
    exact mul_ne_zero (by exact_mod_cast hj)
      (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h a)).ne'
  by_cases hne : ∃ Y, source x l j m
      (parameterChange h (ChartScales.Q n) (ChartScales.Q m) z.1.1,Y) ≠ 0
  · have hm := let ⟨Y,hY⟩ := hne; I.ordered j m _ hmap Y hY
    have H := I.pathRegular hfrequency j hj m _ hmap hne
    refine ⟨?_, ?_, gaussian_band x l hV htime n m k hi hm HS HB j (hk n) (hk m) z hz (H _)⟩ <;>
      rw [bandMap_apply n m k hi, SelectedReferenceRebase.currentCoefficients]
    · rw [CorrectionStep.ParticularParameters.common_amplitude,
        CorrectionStep.ParticularParameters.common_amplitude]
      exact common_amplitude_band x l hV htime n m k hi hm HS HB j (hk n) (hk m) z.1.1 hz z.2 (H _)
    · rw [CorrectionStep.ParticularParameters.common_pressure,
        CorrectionStep.ParticularParameters.common_pressure]
      exact common_pressure_band x l hV htime n m k hi hm HS HB j (hk n) (hk m) z.1.1 hz z.2 (H _)
  · have hm : ∀ Y, source x l j m
        (parameterChange h (ChartScales.Q n) (ChartScales.Q m) z.1.1,Y) = 0 := by grind
    have hn : ∀ Y, source x l j n (z.1.1,Y) = 0 := by
      intro Y
      rw [show source x l j n (z.1.1,Y) = _ from source_band x l hV htime n m k hi HS HB j _ hz Y]
      change (_ : ℝ) • source x l j m (_,_) = 0
      rw [hm, smul_zero]
    rw [bandMap_apply n m k hi]
    simp only [raw_amplitude_zero x l j n z.1.1 hn, raw_amplitude_zero x l j m _ hm,
      raw_pressure_zero x l j n z.1.1 hn, raw_pressure_zero x l j m _ hm,
      gaussian_zero x l j n z.1.1 hn, gaussian_zero x l j m _ hm, smul_zero, and_self]

/-- Wave space points whose slow plane coordinate lies in `V`. -/
noncomputable def waveDomain (V : Set Plane) : Set WaveSpace := {z | z.1.1.2 ∈ V}

/-- The wave domain of an open set is open. -/
theorem waveDomain_open {V : Set Plane} (hV : IsOpen V) : IsOpen (waveDomain V) :=
  hV.preimage continuous_fst.fst.snd

/-- The slow part of the parameter change is the band slow equivalence. -/
theorem parameterChange_slow (n m : ℕ) (p : Parameter) :
    (parameterChange h (ChartScales.Q n) (ChartScales.Q m) p).2 =
      GaugeStateCoherence.bandSlowEquiv h n m p.2 :=
  congrArg (fun z : CorrectionStep.CyclePoint ↦ z.2.1)
    (SelectedReferenceRebase.associatedChart_stateChart n m 0 (p,0))

/-- On the wave domain, the phase of band `n` is the frequency ratio times the phase of band `m`
along the band map. -/
theorem phase_band (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    {V : Set Plane} (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (HB : SelectedReferenceRebase.BlockComparison x l V n m k) (j : ℤ) (hj : j ≠ 0)
    (hn : (x.coefficients.blocks l).frequency n ≠ 0)
    (hm : (x.coefficients.blocks l).frequency m ≠ 0) (z : WaveSpace) (hz : z ∈ waveDomain V) :
    (SelectedReferenceRebase.currentCoefficients x l j).phase n z =
      (((j : ℝ) * (x.coefficients.blocks l).frequency m) /
        ((j : ℝ) * (x.coefficients.blocks l).frequency n)) *
          (SelectedReferenceRebase.currentCoefficients x l j).phase m (bandMap n m z) := by
  have hp := HB.phase (x := CorrectionStep.cycleAssoc.symm (z.1.1,z.2)) hz
  dsimp only at hp
  rw [← SelectedReferenceRebase.associatedChart_stateChart,
    PhysicalResidualNaturality.associatedChart_apply] at hp
  rw [bandMap_apply n m k hi]
  change (x.coefficients.blocks l).phase n (CorrectionStep.cycleAssoc.symm (z.1.1,z.2)) +
      ((x.coefficients.blocks l).angularFrequency n : ℝ) /
        (x.coefficients.blocks l).frequency n * z.1.2 = _
  rw [HB.angular]
  exact (SelectedReferenceRebase.carrier_phase_rebase hn hm (by exact_mod_cast hj) hp).symm

/-- If the raw amplitudes and phases of two bands match near `z`, the corrected amplitudes match
with the velocity weight at `z`. -/
private theorem corrected_amplitude_of_germs (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n m : ℕ) (hKn : (j : ℝ) * (x.coefficients.blocks l).frequency n ≠ 0)
    (hKm : (j : ℝ) * (x.coefficients.blocks l).frequency m ≠ 0) (z : WaveSpace)
    (ha : (SelectedReferenceRebase.currentCoefficients x l j).amplitude n =ᶠ[𝓝 z]
      fun y ↦ velocityWeight h (ChartScales.Q n) (ChartScales.Q m) •
        (SelectedReferenceRebase.currentCoefficients x l j).amplitude m (bandMap n m y))
    (hp : (SelectedReferenceRebase.currentCoefficients x l j).phase n =ᶠ[𝓝 z]
      fun y ↦ (((j : ℝ) * (x.coefficients.blocks l).frequency m) /
        ((j : ℝ) * (x.coefficients.blocks l).frequency n)) *
          (SelectedReferenceRebase.currentCoefficients x l j).phase m (bandMap n m y)) :
    (corrected x l j).amplitude n z =
      velocityWeight h (ChartScales.Q n) (ChartScales.Q m) •
        (corrected x l j).amplitude m (bandMap n m z) := by
  let d := SelectedParticularStageControls.directions (B := B)
  let s := UniformBlockBounds.nativeStrip
    SelectedParticularStageControls.associatedStrip
  have h1 := ParticularWaveAssembly.realizedCoefficient_germ ha
    ((j : ℝ) * (x.coefficients.blocks l).frequency n) (fun y : WaveSpace ↦ y.1.1.1)
    (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
    ((SelectedReferenceRebase.currentCoefficients x l j).phase n)
  have h2 := SelectedParticularRealization.realizedCoefficient_phase_germ hp
    ((j : ℝ) * (x.coefficients.blocks l).frequency n) (fun y : WaveSpace ↦ y.1.1.1)
    (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
    (fun y ↦ velocityWeight h (ChartScales.Q n) (ChartScales.Q m) •
      (SelectedReferenceRebase.currentCoefficients x l j).amplitude m (bandMap n m y))
  change CurlClassBounds.realizedCoefficient ((j : ℝ) * (x.coefficients.blocks l).frequency n)
    (fun y : WaveSpace ↦ y.1.1.1) (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
    ((SelectedReferenceRebase.currentCoefficients x l j).phase n)
    ((SelectedReferenceRebase.currentCoefficients x l j).amplitude n) z = _
  rw [(h1.trans h2).eq_of_nhds]
  exact SelectedPrimaryCoherence.realizedCoefficient_equiv (bandMap n m)
    (L := (j : ℝ) * (x.coefficients.blocks l).frequency m)
    (ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m) _).ne'
    (div_ne_zero hKm hKn) hKn (by field_simp [hKn, (mul_ne_zero_iff.mp hKn).2])
    (fun y ↦ y.1.1.1) (fun y ↦ y.1.1.1)
    (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
    (d.radialField m) (fun _ ↦ d.angular) (d.axialField s m)
    (bandMap_radius n m) (bandMap_radial B n m) (bandMap_angular B n m) (bandMap_axial B n m)
    (velocityWeight h (ChartScales.Q n) (ChartScales.Q m))
    ((SelectedReferenceRebase.currentCoefficients x l j).phase m)
    ((SelectedReferenceRebase.currentCoefficients x l j).amplitude m) z

/-- On the overlap of two bands, the corrected amplitudes match with the velocity weight. -/
theorem corrected_amplitude_on (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (I : SourceInputs x l)
    (hfrequency : ∀ n, (x.coefficients.blocks l).frequency n = ChartScales.carrier h n)
    {V : Set Plane} (hV : IsOpen V) (htime : ∀ s ∈ V, 0 < s.1)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (hmap : MapsTo (GaugeStateCoherence.bandSlowEquiv h n m) V standardRegion.carrier)
    (HS : SelectedReferenceRebase.StateComparison x V n m k)
    (HB : SelectedReferenceRebase.BlockComparison x l V n m k)
    (j : ℤ) (hj : j ≠ 0) (z : WaveSpace) (hz : z ∈ waveDomain V) :
    (corrected x l j).amplitude n z =
      velocityWeight h (ChartScales.Q n) (ChartScales.Q m) •
        (corrected x l j).amplitude m (bandMap n m z) := by
  have hf (a : ℕ) : (x.coefficients.blocks l).frequency a ≠ 0 := by
    rw [hfrequency]
    exact (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h a)).ne'
  apply corrected_amplitude_of_germs x l j n m
    (mul_ne_zero (by exact_mod_cast hj) (hf n)) (mul_ne_zero (by exact_mod_cast hj) (hf m)) z
  · filter_upwards [(waveDomain_open hV).mem_nhds hz] with y hy
    exact (raw_outputs x l I hfrequency hV htime n m k hi HS HB j hj y hy
      (by rw [parameterChange_slow]; exact hmap hy)).1
  · filter_upwards [(waveDomain_open hV).mem_nhds hz] with y hy
    exact phase_band x l n m k hi HB j hj (hf n) (hf m) y hy

end NavierStokes.SelectedParticularCoherence
