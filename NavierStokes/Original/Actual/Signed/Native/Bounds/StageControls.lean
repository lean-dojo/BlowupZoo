/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Initialization
import NavierStokes.Original.Iteration.Correction.Construction
import NavierStokes.Original.Waves.Signed.ReferenceControls
import NavierStokes.Original.Iteration.Context.PreparedChartGeometry
import NavierStokes.Original.Actual.Primary.PhaseDefect
import NavierStokes.Original.Actual.Primary.Dynamics
import NavierStokes.Original.Actual.Primary.Bounds
import NavierStokes.Original.Actual.Signed.Native.Dynamics

/-!
# Native controls for the signed correction stage

The fixed physical primary labels and their selected frames feed the periodized signed
correction stage of Section 7. The raw signed mask carries only the slow spatial factor, and
both compact native factors sit in the cutoff, so no time cutoff has to be frozen along the fast
field. The matrix, target, mask and request are frozen along the fast direction, and the request
jets come from the current residuals. On the phase cells, where the native time lies in
`[1/10, 9/10]`, every raw input has jets that are uniform in the label, the band and the copy.
The covariance margins give the uniform covariance record, and the selected column of
Proposition 7.6 is then estimated uniformly. The last section proves the unit transport
equation, the tangency germ and the homogeneous principal equation of the signed quotient of
Lemma 7.4.

## Main definitions

* `parameters`: the raw data of the signed correction stage for a signed label.
* `cells`: the copy cells, built from the fixed absolute primary geometry.
* `phaseCell`: the part of a copy cell where the native time lies in `[1/10, 9/10]`.
* `nativeCovariance`: the uniform covariance record of the selected matrix and leading target.

## Main results

* `fullRequest_jets_from_residuals`: the request jets are bounded by the mean class of the
  angular and axial residuals.
* `raw_coefficients_jets`: uniform jets of the raw signed amplitude and pressure coefficients.
* `raw_tangent_germ`, `raw_principal_zero`: the tangency germ and the homogeneous principal
  equation of the signed quotient.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.4: the homogeneous pulses and their pressure (7.13) at `f = 0`; Proposition 7.6: the
  signed amplitudes (7.31), with bounds of `W_{α−1/2}`.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedSignedGeometry (Native)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.SelectedSignedStageControls

open Set Function Filter
open scoped ContDiff Topology BigOperators
open WeightedClasses

open CorrectionInitialization

/-- Points of the lifted domain together with the auxiliary coordinate. -/
abbrev FullPoint := Point × ℝ
/-- A signed label: a primary label and a column index in `Fin 2`. -/
abbrev SignedLabel (B N0 : ℕ) := SelectedPrimary.Label B N0 × Fin 2

variable {B N0 : ℕ}

/-- The slow, fast and radial directions of the common primary context. -/
noncomputable def directions (B : ℕ) :=
    PrimaryResidualClass.directions (SelectedPrimary.commonContext B)

/-- The native point of a physical point: the native slow coordinate and the slot coordinates of
copy `k` in band `n`. -/
noncomputable def nativePoint (l : SignedLabel B N0) (n : ℕ) (k : Frequency)
    (x : FullPoint) : Native :=
  (SelectedPrimary.nativeSlow l.1 (SelectedPrimary.toAbsolute n x.1),
    (SelectedPrimary.geometry l.2 l.1).coordinates k (SelectedPrimary.toAbsolute n x.1).2)

/-- The coefficient scale of the signed wave between band `n` and the cell band of the label. -/
noncomputable def coefficientScale (l : SignedLabel B N0) (n : ℕ) : ℝ :=
  PhysicalSignedWave.coefficientScale (ChartScales.epsilon SelectedPrimary.h n)
    (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.1))
    (PhysicalParticularWave.velocityWeight SelectedPrimary.h (ChartScales.Q n)
      (ChartScales.Q (BaseChartJets.cellBand l.1)))

/-- The normal weight between band `n` and the cell band of the label. -/
noncomputable def normalScale (l : SignedLabel B N0) (n : ℕ) : ℝ :=
  PhysicalParticularWave.normalWeight (ChartScales.Q n)
    (ChartScales.Q (BaseChartJets.cellBand l.1)) (ChartScales.carrier SelectedPrimary.h n)
    (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand l.1))

/-- The clock weight between band `n` and the cell band of the label. -/
noncomputable def clockScale (l : SignedLabel B N0) (n : ℕ) : ℝ :=
  PhysicalParticularWave.clockWeight SelectedPrimary.h (ChartScales.Q n)
    (ChartScales.Q (BaseChartJets.cellBand l.1))

/-- The selected primary covariance at the native slow point. -/
noncomputable def matrix (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : FullPoint) : Mat2 :=
  SelectedPrimary.covariance B N0 l.1 (nativePoint l n k x).1

/-- The leading target, scaled by the square of the coefficient scale. -/
noncomputable def target (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : FullPoint) : Vec2 :=
  coefficientScale l n ^ 2 •
    (fun q ↦
      PrimaryTargetBounds.leadingTarget SelectedPrimary.modulation (nativePoint l n k x).1 q)

/-- The slow spatial mask of the primary label at the native slow point. -/
noncomputable def mask (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : FullPoint) : ℝ := SelectedPrimary.spatialMask l.1 (nativePoint l n k x).1

/-- The normalized primary pulse at the pulse coordinates of the native point. -/
noncomputable def fundamental (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : FullPoint) : ℝ^3 :=
  PrimaryPulseBounds.normalizedPulse ((SelectedPrimary.phases B N0 l.2).frame l.1)
    ((SelectedPrimary.phases B N0 l.2).lam l.1) ((SelectedPrimary.phases B N0 l.2).u l.1)
    ((SelectedPrimary.phases B N0 l.2).L l.1)
      (SelectedPrimary.pulseCoordinates l.1 (nativePoint l n k x))

/-- The normal motion: the primary phase velocity scaled by the normal and clock weights. -/
noncomputable def normalMotion (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : FullPoint) : ℝ^3 :=
  (normalScale l n * clockScale l n) • (SelectedPrimary.phases B N0 l.2).phase.velocity l.1
    (SelectedPrimary.phasePoint l.1 (nativePoint l n k x))

/-- The linear action: the base operator of the primary phase, scaled by the clock weight. -/
noncomputable def action (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : FullPoint) : ℝ^3 →L[ℝ] ℝ^3 :=
  clockScale l n • PrimaryCopyBridge.baseOperator
    ((SelectedPrimary.phases B N0 l.2).phase.F l.1 (nativePoint l n k x).1)
    ((SelectedPrimary.phases B N0 l.2).phase.shear l.1
      (SelectedPrimary.phasePoint l.1 (nativePoint l n k x)))

/-- The compact cutoff: the radial slot cutoff times the primary gaussian in time. -/
noncomputable def cutoff (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : FullPoint) : ℝ :=
  PartitionedCovariance.cutoff SelectedPrimary.slots.radius (nativePoint l n k x).2.1 *
    SelectedPrimary.gaussian l.1 (nativePoint l n k x)

/-- The raw data accepted by the correction stage. The same selected primary frame is used for the
matrix, the unit pulse and the pressure. -/
noncomputable def parameters (l : SignedLabel B N0) :
    CorrectionStep.PeriodizedSignedParameters Point Frequency where
  base := SelectedPrimary.chartCoefficients l.2 l.1
  directions := directions B
  matrix := matrix l
  target := target l
  mask := mask l
  fundamental := fundamental l
  normalMotion := normalMotion l
  action := action l
  cutoff := cutoff l
  angularFrequency _ :=
    PrimaryGeometryAssembly.angularMode SelectedPrimary.certificate SelectedPrimary.modulation
      (SelectedPrimary.choice B N0).prepared l.2 l.1
  column := l.2

/-- The raw coefficients of the parameters are the signed wave coefficients of the fixed inputs. -/
theorem parameters_raw (l : SignedLabel B N0) (s : StripData Point)
    (request : ℕ → FullPoint → Vec2) (k : Frequency) :
    ((parameters l).copyData s request).raw k = SignedWaveUpdate.coefficients
      (SelectedPrimary.chartCoefficients l.2 l.1) (HarmonicWaveInteraction.productStrip s)
      (directions B) (matrix l k) (target l k) request (mask l k) (fundamental l k)
      (normalMotion l k) (action l k) l.2 := rfl

/-- The periodized copy data of the signed label `l` on the primary strip, for a given request. -/
noncomputable def copies (request : ℕ → FullPoint → Vec2)
    (l : SignedLabel B N0) : PeriodizedWaveBounds.CopyData FullPoint Frequency :=
  (parameters l).copyData SelectedPrimaryBounds.strip request

/-- The coefficient scale is positive. -/
theorem coefficientScale_pos (l : SignedLabel B N0) (n : ℕ) :
    0 < coefficientScale l n :=
  PhysicalSignedWave.coefficientScale_pos (ChartScales.epsilon_pos SelectedPrimary.h n)
    (ChartScales.epsilon_pos SelectedPrimary.h (BaseChartJets.cellBand l.1))
    (PhysicalParticularWave.ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos _) _)

/-- Moving in the angle leaves the native point fixed. -/
theorem nativePoint_angle (l : SignedLabel B N0) (n : ℕ) (k : Frequency)
    (x : FullPoint) (t : ℝ) :
    nativePoint l n k (x + t • ((0 : Point), (1 : ℝ))) = nativePoint l n k x := by
  simp only [nativePoint, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]

/-- The fast direction is the temporal vector in the plane slot. -/
private theorem directions_fast (B : ℕ) : (directions B).fast =
    ((0, (0, SelectedPrimary.temporalVector)), 0) := rfl

/-- Every function of the native slow point, such as the matrix, the target and the mask, is
frozen along the fast direction. -/
private theorem slow_frozen {E : Type} (l : SignedLabel B N0) (k : Frequency)
    (g : ℕ → PhaseCalculus.Slow → E) :
    SignedWaveUpdate.FrozenAlong (directions B).fast (fun n x ↦ g n (nativePoint l n k x).1) := by
  intro n x t
  rw [directions_fast]
  simp [nativePoint, SelectedPrimary.nativeSlow, SelectedPrimary.toAbsolute]

/-- The signed request is frozen along the fast direction. -/
theorem request_frozen (s : StripData Point) (P : SignedStressPrimitive.Patch) (coord : ℝ)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point) :
    SignedWaveUpdate.FrozenAlong (directions B).fast
        (LocalSignedRequest.fullRequest s P coord c u) := by
  rw [directions_fast]
  exact LocalSignedRequest.fullRequest_torus_frozen s P coord c u SelectedPrimary.temporalVector

/-! ## Request jets from the current residuals -/

/-- The request jets are bounded with weight `zeta` and exponent `alpha - 1` whenever the angular
and axial residuals are in the mean class of order `alpha`. -/
theorem fullRequest_jets_from_residuals (G : SignedMeanGain.Geometry)
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point) (alpha : ℝ)
    (H : MeanStateRegularity.PrimitiveData G.region G.patch.a G.patch.b c u)
    (hfixed : VariableGaugeMean.reconstructState G.gauge c u = u)
    (hθ : MeanClass G.strip alpha (u.thetaResidual c))
    (hz : MeanClass G.strip alpha (u.axialResidual c))
    {Λ I : Type} (K : Λ → ℕ → I → Set FullPoint) :
    ∀ q, PeriodizedWaveBounds.UniformLocalJets (HarmonicWaveInteraction.productStrip G.strip)
      (fun _ _ x ↦ G.strip.zeta x.1) (alpha - 1) K
      (fun _ n _ x ↦ LocalSignedRequest.fullRequest G.strip G.patch G.coord c u n x q) := by
  have H' : MeanStateRegularity.PrimitiveData G.region G.gauge.radial.inner
      G.gauge.radial.outer c u := by simpa only [G.inner_eq, G.outer_eq] using H
  have htheta := H.theta G.patch.a_pos G.patch.a_lt_b
  have haxial := H'.axial_reconstructed G.inner_pos G.exponent_pos G.length_eq
    (congrArg CorrectionState.State.pressure hfixed)
  have haxial' : GaugeMomentBalances.MovingField G.region G.patch.a G.patch.b
      (u.axialResidual c) := by simpa only [G.inner_eq, G.outer_eq] using haxial
  exact SelectedSignedControl.physical_fullRequest_localJets G.region G.patch G.left_pos G.right_pos
    G.epsilon G.slow G.epsilon_pos G.epsilon_le_one G.slow_ge_one c u alpha
    htheta.smooth haxial'.smooth (MeanStateRegularity.MovingField.movingSupport htheta)
    (MeanStateRegularity.MovingField.movingSupport haxial') hθ hz K

/-! ## Native input jets on a neighborhood of the closed band -/

open PhaseJetBounds PrimaryCopyBounds

/-- A pulse label: a column index and a primary label, the order used by the primary phases. -/
abbrev PulseLabel (B N0 : ℕ) := Fin 2 × SelectedPrimary.Label B N0

/-- The slow jet domain on the reduced slow region, with the growth of the native strip at the cell
band of the label. -/
noncomputable def slowJetDomain (U : LocalSignedRequest.SlowRegion (2 * SelectedPrimary.h)) :
    JetDomain (PulseLabel B N0) PhaseCalculus.Slow where
  toDomain := SelectedPhaseDefect.reducedSlowDomain U
  growth l p := (BaseContextAssembly.nativeStrip SelectedPrimary.nominal U).growth
    (BaseChartJets.cellBand l.2) (BaseContextAssembly.insertSlow p)
  scale_le_growth l _ _ := (le_max_right 1 (ChartScales.S (BaseChartJets.cellBand l.2))).trans
    ((BaseContextAssembly.nativeStrip SelectedPrimary.nominal U).slow_le_growth _ _)

/-- The slow jet domain satisfies the base chart geometry bounds. -/
private theorem slow_geometry (U : LocalSignedRequest.SlowRegion (2 * SelectedPrimary.h)) :
    BaseChartJets.GeometryBounds (slowJetDomain (B := B) (N0 := N0) U).toDomain SelectedPrimary.h
      (BaseContextAssembly.geometryRadius SelectedPrimary.nominal U)
      (BaseContextAssembly.geometryBound SelectedPrimary.nominal U)
      (U.qlo / 2) (BaseContextAssembly.geometryUpper U)
      (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
      (NominalConeAssembly.activeRight SelectedPrimary.nominal) := by
  have h := BaseContextAssembly.native_geometry SelectedPrimary.nominal U (PulseLabel B N0)
  exact ⟨fun l p hp ↦ h.time l p hp.2, fun l p hp ↦ h.radius l p hp.2,
    fun l p hp ↦ h.bounded l p hp.2, fun l p hp ↦ h.q_range l p hp.2,
    fun l p hp ↦ h.x_range l p hp.2⟩

/-- On the slow jet domain the inverse edge distance is bounded by the growth. -/
private theorem slow_inverse_edge (U : LocalSignedRequest.SlowRegion (2 * SelectedPrimary.h))
    (l : PulseLabel B N0) {p : PhaseCalculus.Slow}
    (hp : p ∈ (slowJetDomain U).carrier l) :
    (AnnularSlowBase.edgeDistance SelectedPrimary.nominal
      (BaseChartJets.normalizedCoordinates SelectedPrimary.h p).2)⁻¹ ≤
          (slowJetDomain U).growth l p := by
  let st := BaseContextAssembly.nativeStrip SelectedPrimary.nominal U
  have hm := (BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal U _).mp hp.2
  have ht : 0 < p.2.2 := U.time_pos _ hm.1
  have hδ := st.delta_pos _ hp.2
  have hle := SelectedSignedGeometry.radialDelta_le_edge (W := SelectedPrimary.nominal) hm.2
    (BaseChartJets.normalizedCoordinates SelectedPrimary.h p).2.2
  simp only [BaseContextAssembly.slowCoordinates_insertSlow] at hle
  rw [PrimaryTargetBounds.profileRadius_sq (F := SelectedPrimary.outgoing) ht] at hle
  have heq : PrimaryTargetBounds.profileRadius SelectedPrimary.h p =
      (LocalSignedRequest.profileMap (2 * SelectedPrimary.h)
          (BaseContextAssembly.insertSlow p)).1 := by
    unfold PrimaryTargetBounds.profileRadius
    rw [BaseChartJets.normalizedCoordinates_eq]
    rfl
  rw [heq] at hle
  have hi : (AnnularSlowBase.edgeDistance SelectedPrimary.nominal
      (BaseChartJets.normalizedCoordinates SelectedPrimary.h p).2)⁻¹ ≤
      (st.delta (BaseContextAssembly.insertSlow p))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hδ hle
  exact hi.trans ((le_max_right 1 _).trans
    (le_mul_of_one_le_left (le_trans zero_le_one (le_max_left 1 _)) (st.one_le_slow _)))

/-- The native target has jets on the slow jet domain. -/
private theorem native_target_jets (U : LocalSignedRequest.SlowRegion (2 * SelectedPrimary.h)) :
    NativeJets (slowJetDomain (B := B) (N0 := N0) U)
      (fun _ ↦ PrimaryTargetBounds.movingWeight SelectedPrimary.nominal)
      (fun _ ↦ PrimaryTargetBounds.leadingTarget SelectedPrimary.modulation) :=
  PrimaryCopyBounds.leadingTarget_jets SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone
    (slowJetDomain U) (BaseContextAssembly.geometryRadius_pos SelectedPrimary.nominal U)
    (div_pos U.qlo_pos (by norm_num)) (slow_geometry U) (slow_inverse_edge U)

/-- Every covariance entry has polynomial jets on the reduced slow domain. -/
private theorem native_matrix_slot_jets (U : LocalSignedRequest.SlowRegion (2 * SelectedPrimary.h))
    (r c : Fin 2) :
    PolynomialJets (SelectedPhaseDefect.reducedJetDomain (B := B) (N0 := N0) U)
      (fun l z ↦ SelectedPrimary.covariance B N0 l.2 z.1 r c) := by
  have h : PolynomialJets (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N)
          (fun l p ↦ SelectedPrimary.covariance B N0 l p r c) := by
    rw [SelectedPrimary.covariance_eq_integral]
    exact PrimaryPulseBounds.primaryCovariance_entry_polynomial _ SelectedPrimary.prefactor
      (fun j ↦ (SelectedPrimary.phases B N0 j).frame)
      (fun j ↦ (SelectedPrimary.phases B N0 j).lam)
      (fun j ↦ (SelectedPrimary.phases B N0 j).u)
      (fun j ↦ (SelectedPrimary.phases B N0 j).L)
      (SelectedPrimary.nativeReferenceBounds B N0).prefactor_jets
      (fun j ↦ (SelectedPrimary.phases B N0 j).pulse_jets)
      (fun j ↦ (SelectedPrimary.phases B N0 j).lam_pos)
      (fun j ↦ (SelectedPrimary.phases B N0 j).L_pos) r c
  exact (PrimaryGeometryAssembly.polynomial_restrict_reindex
    (D' := (slowJetDomain (B := B) (N0 := N0) U).toDomain)
    h Prod.snd (fun _ ↦ rfl) (fun _ _ hp ↦ hp.1)).lift_slot _ _

/-- The spatial mask has polynomial jets on the slow jet domain. -/
private theorem native_mask_jets (U : LocalSignedRequest.SlowRegion (2 * SelectedPrimary.h)) :
    PolynomialJets (slowJetDomain (B := B) (N0 := N0) U).toDomain
      (fun l ↦ SelectedPrimary.spatialMask l.2) := by
  have hcoord := BaseChartJets.polynomial_of_unit (BaseChartJets.normalizedCoordinates_polynomial
    SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half
    (div_pos U.qlo_pos (by norm_num)) (slow_geometry (B := B) (N0 := N0) U))
  have hq := hcoord.clm (ContinuousLinearMap.fst ℝ ℝ SlowBorelBase.Inner)
  have hdy : PolynomialJets (slowJetDomain (B := B) (N0 := N0) U).toDomain
      (fun _ p ↦
          SquaredPartition.dyadicProfile
          (BaseChartJets.normalizedCoordinates SelectedPrimary.h p).1) := by
    apply hq.compact_comp isOpen_univ SquaredPartition.dyadicProfile_smooth.contDiffOn
      (isCompact_Icc : IsCompact (Icc (U.qlo / 2) (BaseContextAssembly.geometryUpper U)))
        (subset_univ _)
    intro l p hp
    exact ⟨((slow_geometry U).q_range l p hp).1.le, ((slow_geometry U).q_range l p hp).2.le⟩
  have hm := nativeMask_jets (slowJetDomain (B := B) (N0 := N0) U).toDomain
    (fun l ↦ BaseChartJets.cellBand l.2)
      (fun l ↦ (PrimaryGeometryAssembly.label SelectedPrimary.nominal l.2).2)
    (fun l ↦ l.2.val.property.1) (fun _ ↦ rfl)
  apply (hdy.mul hm).congr
  intro l p _
  have he := (SelectedPrimary.spatialMask_eq l.2 p).symm
  simp only [BaseChartJets.normalizedCoordinates_eq]
  exact he

/-- The unit domain: the primary geometry domain times the unit time interval `(0, 1)`, with growth
`S` at the cell band. -/
noncomputable def unitDomain : JetDomain (SelectedPrimary.Label B N0) (PhaseCalculus.Slow × ℝ) where
  toDomain := PrimaryPulseBounds.productDomain
    (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N)
    (fun _ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ isOpen_Ioo)
  growth l _ := ChartScales.S (BaseChartJets.cellBand l)
  scale_le_growth _ _ _ := le_rfl

/-- The normalized unit pulse of a pulse label in slow and unit time coordinates. -/
noncomputable def nativeUnit (l : PulseLabel B N0) : PhaseCalculus.Slow × ℝ → ℝ^3 :=
  PrimaryPulseBounds.normalizedPulse ((SelectedPrimary.phases B N0 l.1).frame l.2)
    ((SelectedPrimary.phases B N0 l.1).lam l.2) ((SelectedPrimary.phases B N0 l.1).u l.2)
    ((SelectedPrimary.phases B N0 l.1).L l.2)

/-- The reference envelope of the unit pulse. -/
noncomputable def nativeEnvelope (l : PulseLabel B N0) (z : PhaseCalculus.Slow × ℝ) : ℝ :=
  PrimaryPulseBounds.referenceP ((SelectedPrimary.phases B N0 l.1).lam l.2)
    ((SelectedPrimary.phases B N0 l.1).u l.2) ((SelectedPrimary.phases B N0 l.1).L l.2)
    ((SelectedPrimary.phases B N0 l.1).L l.2 * z.2)

/-- The unit pulse has native jets with the reference envelope for both signs. -/
private theorem native_unit_jets : NativeJets (signDomain (unitDomain (B := B) (N0 := N0)))
    nativeEnvelope nativeUnit :=
  NativeJets.both_signs (V := unitDomain)
    (w := fun j l z ↦ PrimaryPulseBounds.referenceP ((SelectedPrimary.phases B N0 j).lam l)
      ((SelectedPrimary.phases B N0 j).u l) ((SelectedPrimary.phases B N0 j).L l)
      ((SelectedPrimary.phases B N0 j).L l * z.2))
    (f := fun j l ↦ PrimaryPulseBounds.normalizedPulse ((SelectedPrimary.phases B N0 j).frame l)
      ((SelectedPrimary.phases B N0 j).lam l) ((SelectedPrimary.phases B N0 j).u l)
      ((SelectedPrimary.phases B N0 j).L l))
    (fun j ↦ NativeJets.of_envelope (SelectedPrimary.phases B N0 j).pulse_jets)

/-- The base operator of the phase has polynomial jets on the reduced slow domain. -/
private theorem native_action_jets (U : LocalSignedRequest.SlowRegion (2 * SelectedPrimary.h)) :
    PolynomialJets (SelectedPhaseDefect.reducedJetDomain (B := B) (N0 := N0) U)
      (fun l z ↦ PrimaryCopyBridge.baseOperator
        ((SelectedPrimaryBounds.jointPhase (B := B) (N0 := N0)).F l z.1)
        ((SelectedPrimaryBounds.jointPhase (B := B) (N0 := N0)).shear l z)) :=
  (((PrimaryGeometryAssembly.polynomial_restrict_reindex
    (D' := SelectedPhaseDefect.reducedSlowDomain U)
    (SelectedPrimary.phases B N0 0).baseF Prod.snd (fun _ ↦ rfl)
      (fun _ _ hx ↦ hx.1)).lift_slot _ _).pair
      (SelectedPrimaryBounds.jointPhase_jets U).2.2).clm PrimaryCopyBridge.baseOperatorFamily

/-! ## Band scalars -/

/-- The lower bound `1 / (powerBound A · powerBound (-h/2))` of the coefficient scale in the
four-level window. -/
noncomputable def coefficientLower : ℝ :=
  (1 / SelectedSignedGeometry.powerBound (CoordinateAlgebra.A SelectedPrimary.h)) *
    (1 / SelectedSignedGeometry.powerBound (-(SelectedPrimary.h / 2)))

/-- The upper bound `powerBound A · powerBound (-h/2)` of the coefficient scale in the four-level
window. -/
noncomputable def coefficientUpper : ℝ :=
  SelectedSignedGeometry.powerBound (CoordinateAlgebra.A SelectedPrimary.h) *
    SelectedSignedGeometry.powerBound (-(SelectedPrimary.h / 2))

/-- The lower coefficient bound is positive. -/
private theorem coefficientLower_pos : 0 < coefficientLower := by
  have h₁ := SelectedSignedGeometry.powerBound_one (CoordinateAlgebra.A SelectedPrimary.h)
  have h₂ := SelectedSignedGeometry.powerBound_one (-(SelectedPrimary.h / 2))
  unfold coefficientLower
  positivity

/-- Within four levels of the cell band the coefficient scale lies between the two bounds. -/
private theorem coefficientScale_bounds (l : SignedLabel B N0) {n : ℕ}
    (hnm : n ≤ BaseChartJets.cellBand l.1 + 4) (hmn : BaseChartJets.cellBand l.1 ≤ n + 4) :
    coefficientLower ≤ coefficientScale l n ∧ coefficientScale l n ≤ coefficientUpper := by
  let hnear : ∀ (_ : Unit) (_ : ℕ), n ≤ BaseChartJets.cellBand l.1 + 4 ∧
      BaseChartJets.cellBand l.1 ≤ n + 4 := fun _ _ ↦ ⟨hnm, hmn⟩
  have h := (SelectedSignedGeometry.coefficientScale (fun _ ↦ n)
    (fun (_ : Unit) _ ↦ BaseChartJets.cellBand l.1) hnear SelectedPrimary.h).bounds () 0
  rw [SelectedSignedGeometry.coefficientScale_value] at h
  exact h

/-- The clock scale agrees with the clock scale of the primary dynamics. -/
private theorem clockScale_eq_dynamics (l : SignedLabel B N0) (n : ℕ) :
    clockScale l n = SelectedPrimaryDynamics.clockScale l.1 n := by
  change ChartScales.Q n ^ (CoordinateAlgebra.A SelectedPrimary.h + 1 / 2) /
    ChartScales.Q (BaseChartJets.cellBand l.1) ^ (CoordinateAlgebra.A SelectedPrimary.h + 1 / 2) = _
  rw [show CoordinateAlgebra.A SelectedPrimary.h + 1 / 2 = 1 + SelectedPrimary.h by
    unfold CoordinateAlgebra.A
    ring]
  rfl

/-- The normal scale agrees with the normal scale of the primary dynamics. -/
private theorem normalScale_eq_dynamics (l : SignedLabel B N0) (n : ℕ) :
    normalScale l n = SelectedPrimaryDynamics.normalScale l.1 n := by
  simp only [normalScale, PhysicalParticularWave.normalWeight, PhysicalParticularWave.ratioPower,
    ← Real.sqrt_eq_rpow, SelectedPrimaryDynamics.normalScale, SelectedPrimaryDynamics.radialScale]

/-! ## One family of support cells in every band -/

/-- The absolute native point: the native slow coordinate and the absolute slot coordinate. -/
noncomputable def absoluteNative (l : SignedLabel B N0) (n : ℕ) (x : FullPoint) : Native :=
  (SelectedPrimary.nativeSlow l.1 (SelectedPrimary.toAbsolute n x.1),
    (SelectedPrimary.toAbsolute n x.1).2)

/-- The absolute native point is smooth. -/
private theorem absoluteNative_smooth (l : SignedLabel B N0) (n : ℕ) :
    ContDiff ℝ ∞ (absoluteNative l n) :=
  ((SelectedPrimary.nativeSlow_smooth l.1).comp
    ((SelectedPrimary.toAbsolute_smooth n).comp contDiff_fst)).prodMk
    (((SelectedPrimary.toAbsolute_smooth n).comp contDiff_fst).snd)

/-- The native cells of the fixed absolute primary geometry over the clock core. -/
noncomputable def absoluteCells (l : SignedLabel B N0) :
    PeriodizedWaveBounds.Cells Native Frequency :=
  PeriodizedWaveBounds.nativeCells (fun _ ↦ SelectedPrimary.geometry l.2 l.1)
    (fun _ ↦ (SelectedPrimary.clockWindow l.1).core)
    (fun _ ↦ (SelectedPrimary.clockWindow l.1).core_compact)
    (fun _ ↦ by
      have hg : SelectedPrimary.geometry l.2 l.1 = SelectedSignedGeometry.slotGeometry
          SelectedPrimary.slots SelectedPrimary.vectors_det
          (PartitionedCovariance.signedLabel
            (PrimaryGeometryAssembly.label SelectedPrimary.nominal l.1) l.2)
          (ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.1)) := rfl
      have hc : SelectedPrimary.clockWindow l.1 = SelectedSignedGeometry.clockWindow
          SelectedPrimary.slots (BaseChartJets.cellBand l.1) := rfl
      rw [hg, hc]
      exact (SelectedSignedGeometry.clockWindow_injective SelectedPrimary.slots
        SelectedPrimary.vectors_det
        SelectedPrimary.outgoing.data.h_pos.le
        (l := PartitionedCovariance.signedLabel
          (PrimaryGeometryAssembly.label SelectedPrimary.nominal l.1) l.2)
        ((SelectedPrimary.choice B N0).prepared.large _ l.1.property).four_le
        (ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.1))).mono
          (Set.image_mono
            (SelectedSignedGeometry.clockWindow SelectedPrimary.slots _).core_subset_outer))

/-- The copy cells use the fixed absolute primary geometry, even in bands where the label is
inactive. No truncated negative cover gap occurs. -/
noncomputable def cells (l : SignedLabel B N0) :
    PeriodizedWaveBounds.Cells FullPoint Frequency where
  carrier n k := absoluteNative l n ⁻¹' (absoluteCells l).carrier n k
  closed n k := ((absoluteCells l).closed n k).preimage (absoluteNative_smooth l n).continuous
  locallyFinite n := by
    intro x
    obtain ⟨V, hV, hfinite⟩ := (absoluteCells l).locallyFinite n (absoluteNative l n x)
    refine ⟨absoluteNative l n ⁻¹' V, (absoluteNative_smooth l n).continuous.continuousAt hV, ?_⟩
    apply hfinite.subset
    rintro k ⟨y, hy, hyV⟩
    exact ⟨absoluteNative l n y, hy, hyV⟩
  unique n i j x hi hj := (absoluteCells l).unique n i j (absoluteNative l n x) hi hj

/-- Membership in a copy cell means the native slot coordinate lies in the clock core. -/
theorem cells_mem (l : SignedLabel B N0) (n : ℕ) (k : Frequency) (x : FullPoint) :
    x ∈ (cells l).carrier n k ↔ (nativePoint l n k x).2 ∈ (SelectedPrimary.clockWindow l.1).core :=
      Iff.rfl

/-- The native point is smooth. -/
theorem nativePoint_smooth (l : SignedLabel B N0) (n : ℕ) (k : Frequency) :
    ContDiff ℝ ∞ (nativePoint l n k) := SelectedPrimaryDynamics.copyPoint_smooth l.2 l.1 n k

/-- The native time: the time coordinate of the pulse coordinates. -/
noncomputable def nativeTime (l : SignedLabel B N0) (n : ℕ) (k : Frequency) (x : FullPoint) : ℝ :=
  (SelectedPrimary.pulseCoordinates l.1 (nativePoint l n k x)).2

/-- The native time is smooth. -/
theorem nativeTime_smooth (l : SignedLabel B N0) (n : ℕ) (k : Frequency) :
    ContDiff ℝ ∞ (nativeTime l n k) := (nativePoint_smooth l n k).snd.snd.div_const _

/-- The cutoff is smooth. -/
theorem cutoff_smooth (l : SignedLabel B N0) (n : ℕ) (k : Frequency) :
    ContDiff ℝ ∞ (cutoff l k n) :=
  ((SquaredPartition.gridMask_smooth SelectedPrimary.slots.radius 0).comp
    (nativePoint_smooth l n k).snd.fst).mul
      (GaussianTailFlat.profile_contDiff.comp (nativeTime_smooth l n k))

/-- The cutoff is supported in the copy cells. -/
theorem cutoff_support (l : SignedLabel B N0) (n : ℕ) (k : Frequency) :
    support (cutoff l k n) ⊆ (cells l).carrier n k := by
  intro x hx
  have hu :
      PartitionedCovariance.cutoff SelectedPrimary.slots.radius (nativePoint l n k x).2.1 ≠ 0 :=
    fun hz ↦ hx (by simp only [cutoff, hz, zero_mul])
  have hg : GaussianTailFlat.profile (nativeTime l n k x) ≠ 0 := fun hz ↦ hx (by
    simp only [cutoff, SelectedPrimary.gaussian, nativeTime] at hz ⊢; rw [hz, mul_zero])
  have hdist : |nativeTime l n k x - 1 / 2| < 1 / 3 :=
    lt_of_not_ge fun hn ↦ hg (GaussianTailFlat.profile_zero hn)
  obtain ⟨htlo, hthi⟩ := abs_lt.mp hdist
  have htime : nativeTime l n k x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hL := (SelectedPrimary.phases B N0 0).L_pos l.1
  apply (cells_mem l n k x).mpr
  have hu' : (nativePoint l n k x).2.1 ∈
      support (PartitionedCovariance.cutoff SelectedPrimary.slots.radius) := hu
  rw [PartitionedCovariance.cutoff_support SelectedPrimary.slots.radius_pos] at hu'
  refine ⟨⟨hu'.1.le, hu'.2.le⟩, ?_⟩
  change (nativePoint l n k x).2.2 ∈ Icc 0 ((SelectedPrimary.phases B N0 0).L l.1)
  exact ⟨((div_pos_iff_of_pos_right hL).mp htime.1).le, ((div_lt_one hL).mp htime.2).le⟩

/-- Outside native time `[1/10, 9/10]` the cutoff vanishes near the point, since the gaussian
profile is flat there. -/
theorem cutoff_zero_germ_outside_time (l : SignedLabel B N0) (n : ℕ) (k : Frequency)
    {x : FullPoint} (hx : nativeTime l n k x ∉ Icc (1 / 10 : ℝ) (9 / 10)) :
    cutoff l k n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hdist : 1 / 3 < |nativeTime l n k x - 1 / 2| := by grind
  have hg := (GaussianTailFlat.profile_eventually_zero hdist).comp_tendsto
    (nativeTime_smooth l n k).continuous.continuousAt
  filter_upwards [hg] with y hy
  change GaussianTailFlat.profile (nativeTime l n k y) = 0 at hy
  change PartitionedCovariance.cutoff _ _ * GaussianTailFlat.profile (nativeTime l n k y) = 0
  rw [hy, mul_zero]

/-! ## Uniform jets on the closed phase cells -/

/-- The full strip of the primary bounds. -/
noncomputable def fullStrip : StripData FullPoint := SelectedPrimaryBounds.fullStrip

/-- The full envelope of the label. -/
noncomputable def envelope (l : SignedLabel B N0) : ℕ → FullPoint → ℝ :=
  SelectedPrimaryBounds.fullEnvelope (l.2, l.1)

/-- The phase cell: the control cell of the copy where the native time lies in `[1/10, 9/10]`. -/
noncomputable def phaseCell (l : SignedLabel B N0) (n : ℕ) (k : Frequency) : Set FullPoint :=
  {x | x ∈ SelectedPrimaryBounds.controlCell n ((l.2, l.1), k) ∧
    nativeTime l n k x ∈ Icc (1 / 10 : ℝ) (9 / 10)}

/-- Near the cell band the native point is the full copy of the primary bounds. -/
theorem nativePoint_eq_fullCopy (l : SignedLabel B N0) (n : ℕ) (k : Frequency)
    (hn : SelectedPrimaryBounds.Near (l.2, l.1) n) :
    nativePoint l n k = SelectedPrimaryBounds.fullCopy (l.2, l.1) n k := by
  funext x
  apply Prod.ext
  · exact SelectedPrimary.nativeSlow_toAbsolute_eq_slowChange l.1 n x.1
  · simp only [nativePoint, SelectedPrimaryBounds.fullCopy, SelectedPrimaryBounds.copyPoint,
      SelectedSignedGeometry.copyPoint]
    exact SelectedPrimary.chartGeometry_coordinates_active n l.2 l.1 hn.2 k _

/-- On a phase cell the native time lies in `(0, 1)`. -/
private theorem phaseCell_time {l : SignedLabel B N0} {n : ℕ} {k : Frequency} {x : FullPoint}
    (hc : x ∈ phaseCell l n k) : nativeTime l n k x ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hc.2.1], by linarith [hc.2.2]⟩

/-- Local jets on the primary control cells give uniform jets on the phase cells. -/
theorem uniform_of_primary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : PulseLabel B N0 → ℕ → FullPoint → ℝ} {α : ℝ}
    {f : ℕ → SelectedPrimaryBounds.CopyIndex B N0 → FullPoint → E}
    (hf : LocalizedWaveBounds.LocalClass fullStrip SelectedPrimaryBounds.controlCell
      (fun n i ↦ w i.1 n) α f) :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun l ↦ w (l.2, l.1)) α phaseCell
      (fun l n k ↦ f n ((l.2, l.1), k)) := by
  refine ⟨fun l n k x hx hc ↦ hf.smooth n ((l.2, l.1), k) x hx hc.1, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  exact ⟨C, hC, p, fun l n k x hx hc j hj ↦ hb n ((l.2, l.1), k) x hx hc.1 j hj⟩

/-- The affine derivative bound is required only on active cells. The single derivative constant
still precedes every label, band and copy. -/
private theorem native_jets_on_phaseCell {J D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : JetDomain J D} {w : J → D → ℝ} {f : J → D → E} (hf : NativeJets V w f)
    (index : SignedLabel B N0 → ℕ → J)
    (L : SignedLabel B N0 → ℕ → Frequency → FullPoint →L[ℝ] D)
    (c : SignedLabel B N0 → ℕ → Frequency → D)
    (W : SignedLabel B N0 → ℕ → FullPoint → ℝ)
    {A H : ℝ} (hA : 1 ≤ A) (hH : 1 ≤ H)
    (hmap : ∀ l n k x, x ∈ fullStrip.domain → x ∈ phaseCell l n k →
      L l n k x + c l n k ∈ V.carrier (index l n))
    (hgrowth : ∀ l n k x, x ∈ fullStrip.domain → x ∈ phaseCell l n k →
      V.growth (index l n) (L l n k x + c l n k) ≤ A * fullStrip.growth n x)
    (hlinear : ∀ l n k x, x ∈ fullStrip.domain → x ∈ phaseCell l n k →
      ‖L l n k‖ ≤ H * fullStrip.slow n)
    (hweight : ∀ l n k x, x ∈ fullStrip.domain → x ∈ phaseCell l n k →
      w (index l n) (L l n k x + c l n k) ≤ W l n x) :
    PeriodizedWaveBounds.UniformLocalJets fullStrip W 0 phaseCell
      (fun l n k x ↦ f (index l n) (L l n k x + c l n k)) := by
  refine ⟨?_, ?_⟩
  · intro l n k x hx hc
    exact ((hf.smooth (index l n)).contDiffAt
      ((V.isOpen (index l n)).mem_nhds (hmap l n k x hx hc))).comp x
        (((L l n k).contDiff.add contDiff_const).contDiffAt)
  · intro m
    obtain ⟨C, hC, p, hb⟩ := hf.bound m
    refine ⟨C * A ^ p * H ^ m, by positivity, p + m, ?_⟩
    intro l n k x hx hc j hj
    have hm := hmap l n k x hx hc
    have hG := fullStrip.one_le_growth n x
    have hGN := V.one_le_growth (index l n) hm
    have hw := hf.nonneg (index l n) _ hm
    have hlin : ‖L l n k‖ ^ j ≤ H ^ m * fullStrip.growth n x ^ m := by
      rw [← mul_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) ((hlinear l n k x hx hc).trans ?_) j).trans
        (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hH hG) hj)
      gcongr
      exact fullStrip.slow_le_growth n x
    have hu := norm_jet_comp_affine (V.isOpen (index l n)) (hf.smooth (index l n))
      (L l n k) (c l n k) hm j
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (f (index l n)) (L l n k x + c l n k)‖ * ‖L l n k‖ ^ j := hu
      _ ≤ (C * V.growth (index l n) (L l n k x + c l n k) ^ p *
          w (index l n) (L l n k x + c l n k)) * (H ^ m * fullStrip.growth n x ^ m) :=
        mul_le_mul (hb _ _ hm j hj) hlin (by positivity)
          (mul_nonneg (mul_nonneg (zero_le_one.trans hC)
            (pow_nonneg (zero_le_one.trans hGN) _)) hw)
      _ ≤ (C * (A * fullStrip.growth n x) ^ p * W l n x) *
          (H ^ m * fullStrip.growth n x ^ m) := by
        gcongr
        · exact hgrowth l n k x hx hc
        · exact hweight l n k x hx hc
      _ = majorant fullStrip (W l) 0 (C * A ^ p * H ^ m) (p + m) n x := by
        rw [majorant, Real.rpow_zero, mul_pow, pow_add]
        ring

/-- The matrix entries have uniform jets on the phase cells. -/
theorem matrix_local_jets (r c : Fin 2) :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun _ _ _ ↦ 1) 0
      (phaseCell (B := B) (N0 := N0))
      (fun l n k x ↦ matrix l k n x r c) := by
  have hp := uniform_of_primary (w := fun _ _ _ ↦ 1) (SelectedPrimaryBounds.polynomial_on_control
    (native_matrix_slot_jets (B := B) (N0 := N0) SelectedPhaseDefect.paddedRegion r c))
  apply SelectedSignedControl.uniform_local_congr hp
  intro l n k x _ hc
  dsimp only [matrix]
  rw [nativePoint_eq_fullCopy l n k hc.1.1]

/-- The slow part of the linear slot map. -/
noncomputable def slowLinear (l : SignedLabel B N0) (n : ℕ) : FullPoint →L[ℝ] PhaseCalculus.Slow :=
  (ContinuousLinearMap.fst ℝ PhaseCalculus.Slow ℝ).comp
    (SelectedPrimaryBounds.slotLinear (l.2, l.1) n)

/-- Near the cell band the slow linear map is bounded by the copy cost times the slow scale. -/
private theorem slowLinear_bound {l : SignedLabel B N0} {n : ℕ}
    (hn : SelectedPrimaryBounds.Near (l.2, l.1) n) :
    ‖slowLinear l n‖ ≤ SelectedPrimaryBounds.copyCost * fullStrip.slow n :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_of_le_one_left (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le ..)).trans (SelectedPrimaryBounds.slotLinear_bound hn)

/-- The slow part of the full copy is affine. -/
private theorem slowCopy_affine (l : SignedLabel B N0) (n : ℕ) (k : Frequency) (x : FullPoint) :
    (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k x).1 =
      slowLinear l n x + (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k 0).1 :=
  congrArg Prod.fst (SelectedPrimaryBounds.slotCopy_affine (l.2, l.1) n k x)

/-- The slow growth equals the growth of the radial domain. -/
private theorem slow_growth_eq (U : LocalSignedRequest.SlowRegion (2 * SelectedPrimary.h))
    (l : PulseLabel B N0) (x : Native) :
    (slowJetDomain U).growth l x.1 =
      (NativeBandExtension.radialDomain SelectedPrimary.certificate SelectedPrimary.modulation
        (SelectedPrimary.choice B N0).prepared).growth l.2 x := rfl

/-- The copied target has uniform jets with weight `zeta` on the phase cells. -/
private theorem copied_target_jets :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun _ _ x ↦ fullStrip.zeta x) 0
      (phaseCell (B := B) (N0 := N0))
      (fun l n k x ↦
        PrimaryTargetBounds.leadingTarget SelectedPrimary.modulation (nativePoint l n k x).1) := by
  have hh :=
    native_jets_on_phaseCell
    (native_target_jets (B := B) (N0 := N0) SelectedPhaseDefect.paddedRegion)
    (fun l _ ↦ (l.2, l.1)) (fun l n _ ↦ slowLinear l n)
    (fun l n k ↦ (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k 0).1)
    (fun _ _ x ↦ fullStrip.zeta x) (A := 25) (H := SelectedPrimaryBounds.copyCost)
    (by norm_num) SelectedPrimaryBounds.copyCost_one
    (fun l n k x hx hc ↦ by
      rw [← slowCopy_affine]
      exact (SelectedPrimaryBounds.control_maps hx hc.1).1)
    (fun l n k x hx hc ↦ by
      rw [← slowCopy_affine, slow_growth_eq]
      exact SelectedPrimaryBounds.copyPoint_growth hc.1.1 k hx)
    (fun _ _ _ _ _ hc ↦ slowLinear_bound hc.1.1)
    (fun l n k x hx _ ↦ by
      rw [← slowCopy_affine]
      exact le_of_eq (SelectedPrimaryBounds.copyPoint_weight (l.2, l.1) n k hx))
  apply SelectedSignedControl.uniform_local_congr hh
  intro l n k x _ hc
  rw [nativePoint_eq_fullCopy l n k hc.1.1]
  exact Filter.Eventually.of_forall (fun y ↦ by dsimp only; rw [← slowCopy_affine])

/-- Uniform jets are preserved by a continuous linear map. -/
private theorem uniform_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : SignedLabel B N0 → ℕ → FullPoint → ℝ} {α : ℝ}
    {f : SignedLabel B N0 → ℕ → Frequency → FullPoint → E}
    (hf : PeriodizedWaveBounds.UniformLocalJets fullStrip w α phaseCell f)
    (hw : ∀ l n x, x ∈ fullStrip.domain → 0 ≤ w l n x) (L : E →L[ℝ] F) :
    PeriodizedWaveBounds.UniformLocalJets fullStrip w α phaseCell (fun l n k x ↦ L (f l n k x)) :=
  ((LocalizedWaveBounds.LocalClass.of_uniformLocalJets hw hf).map L).to_uniformLocalJets

/-- The squared coefficient scale has uniform jets of order zero. -/
private theorem coefficientSquare_local_jets :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun _ _ _ ↦ 1) 0
      (phaseCell (B := B) (N0 := N0)) (fun l n _ (_ : FullPoint) ↦ coefficientScale l n ^ 2) := by
  have hh : LocalizedWaveBounds.LocalUnweighted fullStrip SelectedPrimaryBounds.controlCell 0
      (fun n (i : SelectedPrimaryBounds.CopyIndex B N0) (_ : FullPoint) ↦
          coefficientScale (i.1.2, i.1.1) n ^ 2) := by
    apply SelectedPrimaryBounds.localUnweighted_const (sq_nonneg coefficientUpper)
    intro n i x _ hx
    have hh := coefficientScale_bounds (i.1.2, i.1.1)
      (SelectedPrimaryBounds.near_distance hx.1).1 (SelectedPrimaryBounds.near_distance hx.1).2
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (coefficientScale_pos _ _).le hh.2 2
  exact uniform_of_primary (w := fun _ _ _ ↦ 1) hh

/-- The target has uniform jets with weight `zeta` on the phase cells. -/
theorem target_local_jets (q : Fin 2) :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun _ _ x ↦ fullStrip.zeta x) 0
      (phaseCell (B := B) (N0 := N0)) (fun l n k x ↦ target l k n x q) :=
  SignedCopyBounds.uniform_smul coefficientSquare_local_jets
    (uniform_map copied_target_jets (fun _ _ x hx ↦ fullStrip.zeta_nonneg x hx)
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) q))

/-- The mask has uniform jets on the phase cells. -/
private theorem mask_local_jets :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun _ _ _ ↦ 1) 0
      (phaseCell (B := B) (N0 := N0)) (fun l n k ↦ mask l k n) := by
  have hm := (native_mask_jets (B := B) (N0 := N0) SelectedPhaseDefect.paddedRegion).lift_slot
    (fun i ↦ (SelectedPrimary.phases B N0 i.1).V i.2)
    (fun i ↦ (SelectedPrimary.phases B N0 i.1).openV i.2)
  have hp :=
    uniform_of_primary (w := fun _ _ _ ↦ 1) (SelectedPrimaryBounds.polynomial_on_control hm)
  apply SelectedSignedControl.uniform_local_congr hp
  intro l n k x _ hc
  apply Filter.Eventually.of_forall
  intro y
  change SelectedPrimary.spatialMask l.1 (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k y).1 =
    SelectedPrimary.spatialMask l.1 (nativePoint l n k y).1
  rw [nativePoint_eq_fullCopy l n k hc.1.1]

/-- The weight `zeta` of the full strip is positive on its domain. -/
theorem fullStrip_zeta_pos {x : FullPoint} (hx : x ∈ fullStrip.domain) : 0 < fullStrip.zeta x := by
  have hr :=
    (BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal SelectedPrimaryBounds.region
      x.1).mp hx
  have hT :=
    BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal SelectedPrimaryBounds.region hx
  have hi : (SelectedSignedGeometry.meanEquiv.symm x.1) ∈
      NativeBandExtension.radialInterior SelectedPrimary.nominal := ⟨hT, hr.2⟩
  have hp := (NativeBandExtension.radialInterior_spec SelectedPrimary.nominal hi).2.2.2
  have he :=
    SelectedSignedGeometry.viewStrip_zeta SelectedPrimary.nominal SelectedPrimaryBounds.region id
    (SelectedSignedGeometry.meanEquiv.symm x.1)
  change fullStrip.zeta x = PrimaryTargetBounds.movingWeight SelectedPrimary.nominal
    (SelectedSignedGeometry.meanEquiv.symm x.1).1 at he
  rw [he]
  exact hp

/-- On a phase cell the normalized covariance has determinant gap at least `(1/5)^2` times the
selected gap, the scaled entries are at most `5` times the entry bound, and the weights are bounded
below by `coefficientLower^2` times the inverse lower bound times `zeta`. -/
private theorem covariance_margins {l : SignedLabel B N0} {n : ℕ} {k : Frequency} {x : FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∈ phaseCell l n k) :
    (1 / 5 : ℝ) ^ 2 * (SelectedPrimary.choice B N0).detGap ≤
      |(PrimaryPulseBounds.normalizedMatrix (Real.sqrt (fullStrip.slow n)) (matrix l k n x)).det| ∧
    (∀ r c, |Real.sqrt (fullStrip.slow n) * matrix l k n x r c| ≤
      5 * (SelectedPrimary.choice B N0).entryBound) ∧
    (∀ j, (coefficientLower ^ 2 * (SelectedPrimary.choice B N0).inverseLower) * fullStrip.zeta x ≤
      SmoothCovariance.weights (matrix l k n x) (target l k n x) j) := by
  have hrad := SelectedPrimaryBounds.copyPoint_radial (l.2, l.1) n k
    (x := SelectedSignedGeometry.meanEquiv.symm x.1) hx
  have hi : SelectedPrimaryBounds.fullCopy (l.2, l.1) n k x ∈
      NativeBandExtension.radialInterior SelectedPrimary.nominal := ⟨hrad.1, hrad.2⟩
  have hq : NativeBandExtension.nativeQ SelectedPrimary.h
    (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k x) ∈
      Icc (1 / 2 : ℝ) 2 := hc.1.2.2.2
  have hz := SelectedPrimary.covariance_bounds B N0 l.1 _
    (NativeBandExtension.reference_of_closed_band SelectedPrimary.nominal hi hq) hc.1.2.1
  have hw : PrimaryTargetBounds.movingWeight SelectedPrimary.nominal
      (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k x).1 = fullStrip.zeta x :=
    SelectedPrimaryBounds.copyPoint_weight (l.2, l.1) n k hx
  rw [hw] at hz
  have hn := hc.1.1
  have hband : 1 ≤ BaseChartJets.cellBand l.1 :=
    le_trans (by norm_num) (SelectedPrimaryBounds.label_large (l.2, l.1))
  have hS : fullStrip.slow n = ChartScales.S n :=
    max_eq_right (PhysicalGraphBounds.S_ge_one hn.1)
  have hrat := SelectedSignedGeometry.sqrt_S_window hn.1 hband
    (SelectedPrimaryBounds.near_distance hn).1 (SelectedPrimaryBounds.near_distance hn).2
  rw [← hS] at hrat
  have hs := coefficientScale_bounds l (SelectedPrimaryBounds.near_distance hn).1
    (SelectedPrimaryBounds.near_distance hn).2
  have hh := SelectedSignedControl.rescale_margins (R := Real.sqrt (fullStrip.slow n))
    (c := coefficientScale l n) (clo := coefficientLower) (rlo := 1 / 5) (rhi := 5) hz
    (Real.one_le_sqrt.mpr (PhysicalGraphBounds.S_ge_one hband))
    (SelectedPrimary.choice B N0).detGap_pos.le (SelectedPrimary.choice B N0).inverseLower_pos.le
    (fullStrip.zeta_nonneg x hx) coefficientLower_pos hs.1 (by norm_num) hrat.1 hrat.2
  simpa only [matrix, target, nativePoint_eq_fullCopy l n k hn] using hh

/-- The uniform covariance record built from the selected matrix and the leading target, including
both closed dyadic endpoints. -/
noncomputable def nativeCovariance (B N0 : ℕ) :
    SignedCopyBounds.UniformNativeCovariance fullStrip (phaseCell (B := B) (N0 := N0)) matrix
      target where
  matrix_jets := matrix_local_jets
  target_jets := target_local_jets
  zeta_pos := fun _ hx ↦ fullStrip_zeta_pos hx
  determinantGap := (1 / 5 : ℝ) ^ 2 * (SelectedPrimary.choice B N0).detGap
  entryBound := 5 * (SelectedPrimary.choice B N0).entryBound
  primaryLower := coefficientLower ^ 2 * (SelectedPrimary.choice B N0).inverseLower
  gap_pos := mul_pos (by norm_num) (SelectedPrimary.choice B N0).detGap_pos
  entry_one :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (SelectedPrimary.choice B N0).entryBound_ge_one
  lower_pos :=
    mul_pos (sq_pos_of_pos coefficientLower_pos) (SelectedPrimary.choice B N0).inverseLower_pos
  determinant := fun _ _ _ _ hx hc ↦ (covariance_margins hx hc).1
  entries := fun _ _ _ _ hx hc ↦ (covariance_margins hx hc).2.1
  lower := fun _ _ _ _ hx hc ↦ (covariance_margins hx hc).2.2

/-- The linear part of the full copy. -/
noncomputable def fullCopyLinear (l : SignedLabel B N0) (n : ℕ) : FullPoint →L[ℝ] Native :=
  (SelectedPrimaryBounds.copyLinear (l.2, l.1) n).comp SelectedPrimaryBounds.nativeOfFull

/-- Near the cell band the linear part of the full copy is bounded by the copy cost times the slow
scale. -/
private theorem fullCopyLinear_bound {l : SignedLabel B N0} {n : ℕ}
    (hn : SelectedPrimaryBounds.Near (l.2, l.1) n) :
    ‖fullCopyLinear l n‖ ≤ SelectedPrimaryBounds.copyCost * fullStrip.slow n :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_of_le_one_right (norm_nonneg _)
    SelectedPrimaryBounds.nativeOfFull_norm).trans (SelectedPrimaryBounds.copyLinear_bound hn)

/-- The full copy is affine. -/
private theorem fullCopy_affine (l : SignedLabel B N0) (n : ℕ) (k : Frequency) (x : FullPoint) :
    SelectedPrimaryBounds.fullCopy (l.2, l.1) n k x = fullCopyLinear l n x +
      SelectedPrimaryBounds.fullCopy (l.2, l.1) n k 0 := by
  rw [SelectedPrimaryBounds.fullCopy, SelectedPrimaryBounds.fullCopy, Prod.fst_zero, map_zero,
    SelectedPrimaryBounds.copyPoint_affine]
  congr 1

/-- The linear map from native points to slow and time pulse coordinates. -/
noncomputable def normalizeNative (L : SelectedPrimary.Label B N0) :
    Native →L[ℝ] (PhaseCalculus.Slow × ℝ) :=
  (ContinuousLinearMap.fst ℝ PhaseCalculus.Slow Plane).prod
    (SelectedPrimaryBounds.timeProjection L)

/-- The normalizing map computes the pulse coordinates. -/
private theorem normalizeNative_apply (L : SelectedPrimary.Label B N0) (x : Native) :
    normalizeNative L x = SelectedPrimary.pulseCoordinates L x := by
  change (x.1, ((SelectedPrimary.phases B N0 0).L L)⁻¹ * x.2.2) =
    (x.1, x.2.2 / (SelectedPrimary.phases B N0 0).L L)
  rw [div_eq_mul_inv, mul_comm]

/-- The normalizing map is bounded by the prepared constant `M`. -/
private theorem normalizeNative_norm (L : SelectedPrimary.Label B N0) :
    ‖normalizeNative L‖ ≤ (SelectedPrimary.choice B N0).prepared.M := by
  have hM := (SelectedPrimary.choice B N0).prepared.one_le_M
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hM)
  intro x
  change max ‖x.1‖ ‖SelectedPrimaryBounds.timeProjection L x‖ ≤ _
  apply max_le
  · exact (norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg x) hM)
  · exact (ContinuousLinearMap.le_opNorm _ x).trans
      (mul_le_mul_of_nonneg_right (SelectedPrimaryBounds.timeProjection_norm L) (norm_nonneg x))

/-- The linear part of the pulse coordinates of the full copy. -/
noncomputable def pulseLinear (l : SignedLabel B N0) (n : ℕ) :
    FullPoint →L[ℝ] (PhaseCalculus.Slow × ℝ) :=
  (normalizeNative l.1).comp (fullCopyLinear l n)

/-- Near the cell band the pulse linear map is bounded by `M` times the copy cost times the slow
scale. -/
private theorem pulseLinear_bound {l : SignedLabel B N0} {n : ℕ}
    (hn : SelectedPrimaryBounds.Near (l.2, l.1) n) :
    ‖pulseLinear l n‖ ≤
      ((SelectedPrimary.choice B N0).prepared.M * SelectedPrimaryBounds.copyCost) *
          fullStrip.slow n :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_mul (normalizeNative_norm l.1)
    (fullCopyLinear_bound hn) (norm_nonneg _)
    (zero_le_one.trans (SelectedPrimary.choice B N0).prepared.one_le_M)).trans_eq
      (mul_assoc ..).symm

/-- The pulse coordinates of the full copy are affine. -/
private theorem pulseCopy_affine (l : SignedLabel B N0) (n : ℕ) (k : Frequency) (x : FullPoint) :
    SelectedPrimary.pulseCoordinates l.1 (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k x) =
      pulseLinear l n x +
        SelectedPrimary.pulseCoordinates l.1 (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k 0) := by
  rw [← normalizeNative_apply, ← normalizeNative_apply, fullCopy_affine, map_add]
  rfl

/-- The native envelope of the copy is the pulse envelope of the primary bounds. -/
private theorem nativeEnvelope_copy (l : SignedLabel B N0) (n : ℕ) (k : Frequency) (x : FullPoint) :
    nativeEnvelope (l.2, l.1)
      (SelectedPrimary.pulseCoordinates l.1 (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k x)) =
      SelectedPrimaryBounds.pulseEnvelope (l.2, l.1)
          (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k x).2.2 := by
  change PrimaryPulseBounds.referenceP _ _ _
    (((SelectedPrimary.phases B N0 l.2).L l.1) *
      ((SelectedPrimaryBounds.fullCopy (l.2, l.1) n k x).2.2 /
        (SelectedPrimary.phases B N0 0).L l.1)) =
    PrimaryPulseBounds.referenceP _ _ _ (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k x).2.2
  congr 1
  rw [SelectedPrimary.length_sign l.2 l.1,
    mul_div_cancel₀ _ ((SelectedPrimary.phases B N0 0).L_pos l.1).ne']

/-- The fundamental pulse has uniform jets with the full envelope on the phase cells. -/
theorem fundamental_local_jets :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (envelope (B := B) (N0 := N0)) 0 phaseCell
      (fun l n k ↦ fundamental l k n) := by
  have hh := native_jets_on_phaseCell (native_unit_jets (B := B) (N0 := N0))
    (fun l _ ↦ (l.2, l.1)) (fun l n _ ↦ pulseLinear l n)
    (fun l n k ↦
      SelectedPrimary.pulseCoordinates l.1 (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k 0))
    envelope (A := 25)
      (H := (SelectedPrimary.choice B N0).prepared.M * SelectedPrimaryBounds.copyCost)
    (by norm_num) (one_le_mul_of_one_le_of_one_le (SelectedPrimary.choice B N0).prepared.one_le_M
      SelectedPrimaryBounds.copyCost_one)
    (fun l n k x _ hc ↦ by
      rw [← pulseCopy_affine]
      refine ⟨hc.1.2.1, ?_⟩
      have ht := phaseCell_time hc
      simpa only [nativeTime, nativePoint_eq_fullCopy l n k hc.1.1] using ht)
    (fun l n k x _ hc ↦ by
      change ChartScales.S (BaseChartJets.cellBand l.1) ≤ _
      exact (SelectedSignedGeometry.S_window_le hc.1.1.1
        (SelectedPrimaryBounds.near_distance hc.1.1).2).trans
        (mul_le_mul_of_nonneg_left ((le_max_right 1 (ChartScales.S n)).trans
          (fullStrip.slow_le_growth n x)) (by norm_num)))
    (fun _ _ _ _ _ hc ↦ pulseLinear_bound hc.1.1)
    (fun l n k x _ hc ↦ by
      rw [← pulseCopy_affine, nativeEnvelope_copy]
      exact le_of_eq (SelectedPrimaryBounds.envelope_copy (l.2, l.1) n k hc.1.2.2.1).symm)
  apply SelectedSignedControl.uniform_local_congr hh
  intro l n k x _ hc
  apply Filter.Eventually.of_forall
  intro y
  change nativeUnit (l.2, l.1) (pulseLinear l n y + _) =
    nativeUnit (l.2, l.1) (SelectedPrimary.pulseCoordinates l.1 (nativePoint l n k y))
  rw [← pulseCopy_affine, nativePoint_eq_fullCopy l n k hc.1.1]

/-- The normal scale has uniform jets of order zero. -/
private theorem normalScale_local_jets :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun _ _ _ ↦ 1) 0
      (phaseCell (B := B) (N0 := N0)) (fun l n _ (_ : FullPoint) ↦ normalScale l n) :=
  uniform_of_primary (w := fun _ _ _ ↦ 1) SelectedPrimaryBounds.normalScale_local

/-- The clock scale has uniform jets of order zero. -/
private theorem clockScale_local_jets :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun _ _ _ ↦ 1) 0
      (phaseCell (B := B) (N0 := N0)) (fun l n _ (_ : FullPoint) ↦ clockScale l n) := by
  have hh : LocalizedWaveBounds.LocalUnweighted fullStrip SelectedPrimaryBounds.controlCell 0
      (fun n (i : SelectedPrimaryBounds.CopyIndex B N0) (_ : FullPoint) ↦
          clockScale (i.1.2, i.1.1) n) := by
    apply SelectedPrimaryBounds.localUnweighted_const
      (zero_le_one.trans
        (SelectedSignedGeometry.powerBound_one (CoordinateAlgebra.A SelectedPrimary.h + 1 / 2)))
    intro n i x _ hc
    change |PhysicalParticularWave.ratioPower (ChartScales.Q n)
      (ChartScales.Q (BaseChartJets.cellBand i.1.2))
        (CoordinateAlgebra.A SelectedPrimary.h + 1 / 2)| ≤ _
    rw [abs_of_pos (PhysicalParticularWave.ratioPower_pos
      (ChartScales.Q_pos n) (ChartScales.Q_pos _) _)]
    exact SelectedSignedGeometry.dyadic_ratioPower_le
      (SelectedPrimaryBounds.near_distance hc.1).1 (SelectedPrimaryBounds.near_distance hc.1).2 _
  exact uniform_of_primary (w := fun _ _ _ ↦ 1) hh

/-- The chart normal has uniform jets of order zero. -/
theorem normal_local_jets :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun _ _ _ ↦ 1) 0
      (phaseCell (B := B) (N0 := N0))
      (fun l n _ ↦
          (SelectedPrimary.chartCoefficients l.2 l.1).normal fullStrip (directions B) n) :=
  uniform_of_primary (w := fun _ _ _ ↦ 1) SelectedPrimaryBounds.chart_normal_local

/-- On a phase cell the chart normal lies between the normal floor and the normal ceiling. -/
theorem normal_range {l : SignedLabel B N0} {n : ℕ} {k : Frequency} {x : FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∈ phaseCell l n k) :
    SelectedPrimaryBounds.normalFloor B N0 ≤
        ‖(SelectedPrimary.chartCoefficients l.2 l.1).normal fullStrip (directions B) n x‖ ∧
      ‖(SelectedPrimary.chartCoefficients l.2 l.1).normal fullStrip (directions B) n x‖ ≤
        SelectedPrimaryBounds.normalCeiling B N0 :=
  SelectedPrimaryBounds.chart_normal_range (i := ((l.2, l.1), k)) (n := n) (x := x) hx
    (SelectedPrimaryBounds.controlCell_subset_paddedCell _ _ hc.1)

/-- The normal motion has uniform jets of order zero. -/
theorem normalMotion_local_jets :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun _ _ _ ↦ 1) 0
      (phaseCell (B := B) (N0 := N0)) (fun l n k ↦ normalMotion l k n) := by
  have hs := SignedCopyBounds.uniform_smul (normalScale_local_jets (B := B) (N0 := N0))
    clockScale_local_jets
  have hv := uniform_of_primary (w := fun _ _ _ ↦ 1) (SelectedPrimaryBounds.polynomial_on_control
    (SelectedPrimaryBounds.jointPhase_jets (B := B) (N0 := N0)
      SelectedPhaseDefect.paddedRegion).2.1)
  have hh := SignedCopyBounds.uniform_smul hs hv
  apply SelectedSignedControl.uniform_local_congr hh
  intro l n k x _ hc
  apply Filter.Eventually.of_forall
  intro y
  change (normalScale l n * clockScale l n) •
      (SelectedPrimaryBounds.jointPhase (B := B) (N0 := N0)).velocity (l.2, l.1)
        ((SelectedPrimaryBounds.fullCopy (l.2, l.1) n k y).1,
          (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k y).2.2) =
    (normalScale l n * clockScale l n) • (SelectedPrimary.phases B N0 l.2).phase.velocity l.1
      (SelectedPrimary.phasePoint l.1 (nativePoint l n k y))
  rw [nativePoint_eq_fullCopy l n k hc.1.1]
  rfl

/-- The linear action has uniform jets of order zero. -/
theorem action_local_jets :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun _ _ _ ↦ 1) 0
      (phaseCell (B := B) (N0 := N0)) (fun l n k ↦ action l k n) := by
  have hv := uniform_of_primary (w := fun _ _ _ ↦ 1) (SelectedPrimaryBounds.polynomial_on_control
    (native_action_jets (B := B) (N0 := N0) SelectedPhaseDefect.paddedRegion))
  have hh := SignedCopyBounds.uniform_smul clockScale_local_jets hv
  apply SelectedSignedControl.uniform_local_congr hh
  intro l n k x _ hc
  apply Filter.Eventually.of_forall
  intro y
  change clockScale l n •
      PrimaryCopyBridge.baseOperator
        ((SelectedPrimaryBounds.jointPhase (B := B) (N0 := N0)).F (l.2, l.1)
          (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k y).1)
        ((SelectedPrimaryBounds.jointPhase (B := B) (N0 := N0)).shear (l.2, l.1)
          ((SelectedPrimaryBounds.fullCopy (l.2, l.1) n k y).1,
            (SelectedPrimaryBounds.fullCopy (l.2, l.1) n k y).2.2)) = action l k n y
  unfold action
  rw [nativePoint_eq_fullCopy l n k hc.1.1]
  rfl

/-- The projection of a native point to its transverse slot coordinate. -/
noncomputable def transverseProjection : Native →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ PhaseCalculus.Slow Plane)

/-- The transverse projection has norm at most one. -/
private theorem transverseProjection_norm : ‖transverseProjection‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul (ContinuousLinearMap.norm_fst_le ..) (ContinuousLinearMap.norm_snd_le ..)
      (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)

/-- The native cutoff has native jets on the radial domain for both signs. -/
private theorem native_cutoff_jets :
    NativeJets (signDomain (NativeBandExtension.radialDomain SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)) (fun _ _ ↦ 1)
      (fun l : PulseLabel B N0 ↦ fun x : Native ↦
        PartitionedCovariance.cutoff SelectedPrimary.slots.radius x.2.1 *
            SelectedPrimary.gaussian l.2 x) := by
  have ht := affine_profile_jets
    (signDomain (NativeBandExtension.radialDomain SelectedPrimary.certificate
      SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)).toDomain
    (PartitionedCovariance.cutoff SelectedPrimary.slots.radius)
    (SquaredPartition.gridMask_smooth SelectedPrimary.slots.radius 0)
    (fun m ↦ by
      obtain ⟨C, hC, hb⟩ := SquaredPartition.exists_uniform_jet_bound
        (SquaredPartition.gridMask_smooth SelectedPrimary.slots.radius 0)
        (SquaredPartition.gridMask_compactSupport SelectedPrimary.slots.radius
          SelectedPrimary.slots.radius_pos 0) m
      exact ⟨C, hC.le, hb⟩)
    (fun _ : PulseLabel B N0 ↦ transverseProjection) (fun _ ↦ 0) (K := 1) le_rfl 0
    (fun _ ↦ by simpa only [pow_zero, mul_one] using transverseProjection_norm)
  have ht' : PolynomialJets
      (signDomain (NativeBandExtension.radialDomain SelectedPrimary.certificate
        SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared)).toDomain
      (fun _ : PulseLabel B N0 ↦ fun x : Native ↦
          PartitionedCovariance.cutoff SelectedPrimary.slots.radius x.2.1) := by
    simpa only [transverseProjection, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_zero] using ht
  exact NativeJets.of_polynomial (ht'.mul SelectedPrimaryBounds.gaussian_polynomial)

/-- The cutoff has uniform jets of order zero on the phase cells. -/
theorem cutoff_local_jets :
    PeriodizedWaveBounds.UniformLocalJets fullStrip (fun _ _ _ ↦ 1) 0
      (phaseCell (B := B) (N0 := N0)) (fun l n k ↦ cutoff l k n) := by
  have hh := native_jets_on_phaseCell (native_cutoff_jets (B := B) (N0 := N0))
    (fun l _ ↦ (l.2, l.1)) (fun l n _ ↦ fullCopyLinear l n)
    (fun l n k ↦ SelectedPrimaryBounds.fullCopy (l.2, l.1) n k 0)
    (fun _ _ _ ↦ 1) (A := 25) (H := SelectedPrimaryBounds.copyCost)
    (by norm_num) SelectedPrimaryBounds.copyCost_one
    (fun l n k x hx _ ↦ by
      rw [← fullCopy_affine]
      exact SelectedPrimaryBounds.copyPoint_radial (l.2, l.1) n k hx)
    (fun l n k x hx hc ↦ by
      rw [← fullCopy_affine]
      exact SelectedPrimaryBounds.copyPoint_growth hc.1.1 k hx)
    (fun _ _ _ _ _ hc ↦ fullCopyLinear_bound hc.1.1)
    (fun _ _ _ _ _ _ ↦ le_rfl)
  apply SelectedSignedControl.uniform_local_congr hh
  intro l n k x _ hc
  apply Filter.Eventually.of_forall
  intro y
  change PartitionedCovariance.cutoff _ (fullCopyLinear l n y + _).2.1 *
    SelectedPrimary.gaussian l.1 (fullCopyLinear l n y + _) = cutoff l k n y
  unfold cutoff
  rw [← fullCopy_affine, nativePoint_eq_fullCopy l n k hc.1.1]

/-- Uniform jets for both signs give uniform jets for the sign-selected family. -/
theorem uniform_select_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : SignedLabel B N0 → ℕ → FullPoint → ℝ} {α : ℝ}
    {f : Fin 2 → SignedLabel B N0 → ℕ → Frequency → FullPoint → E}
    (hf : ∀ j, PeriodizedWaveBounds.UniformLocalJets fullStrip w α phaseCell (f j))
    (hw : ∀ l n x, x ∈ fullStrip.domain → 0 ≤ w l n x) :
    PeriodizedWaveBounds.UniformLocalJets fullStrip w α phaseCell
      (fun l ↦ f l.2 l) := by
  refine ⟨fun l ↦ (hf l.2).smooth l, ?_⟩
  intro m
  obtain ⟨C, hC, p, h0⟩ := (hf 0).bounds m
  obtain ⟨D, hD, q, h1⟩ := (hf 1).bounds m
  refine ⟨C + D, add_nonneg hC hD, p + q, ?_⟩
  intro l n k x hx hc j hj
  have hs : l.2 = 0 ∨ l.2 = 1 := by omega
  rcases hs with hs | hs
  · rw [hs]
    exact (h0 l n k x hx hc j hj).trans
      ((majorant_mono_degree fullStrip (w l) α hC (Nat.le_add_right p q) n x (hw l n x hx)).trans
        (PeriodizedWaveBounds.majorant_mono_constant fullStrip (w l) α (le_add_of_nonneg_right hD)
          (p + q) n x (hw l n x hx)))
  · rw [hs]
    exact (h1 l n k x hx hc j hj).trans
      ((majorant_mono_degree fullStrip (w l) α hD (Nat.le_add_left q p) n x (hw l n x hx)).trans
        (PeriodizedWaveBounds.majorant_mono_constant fullStrip (w l) α (le_add_of_nonneg_left hC)
          (p + q) n x (hw l n x hx)))

/-- The inverse chart frequency is bounded uniformly with exponent `1/2`. -/
theorem inverse_frequency_uniform :
    UniformPrimaryWeights.UniformBandBound fullStrip (1 / 2)
      (fun i : SignedLabel B N0 × Frequency ↦ fun n ↦
        1 / (SelectedPrimary.chartCoefficients i.1.2 i.1.1).frequency n) := by
  obtain ⟨C, hC, p, hb⟩ := SelectedPrimaryBounds.inverse_carrier_band
  exact ⟨C, hC, p, fun _ n ↦ hb n⟩

/-- The selected column is estimated uniformly before the physical label, band and copy. Every
matrix and unit here is the fixed primary construction, and only the signed request varies. -/
theorem raw_coefficients_jets {β : ℝ} {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) β (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q)) :
    PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun (l : SignedLabel B N0) n x ↦ Real.sqrt (fullStrip.zeta x) * envelope l n x)
      (β + 1 / 2) phaseCell
      (fun l n k ↦
        (((parameters l).copyData SelectedPrimaryBounds.strip request).raw k).amplitude n) ∧
    PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun (l : SignedLabel B N0) n x ↦ Real.sqrt (fullStrip.zeta x) * envelope l n x)
      (β + 1) phaseCell
      (fun l n k ↦
        (((parameters l).copyData SelectedPrimaryBounds.strip request).raw k).pressure n) := by
  have hw : ∀ l n x, x ∈ fullStrip.domain → 0 ≤ envelope (B := B) (N0 := N0) l n x :=
    fun l n x _ ↦ SelectedPrimaryBounds.fullEnvelope_nonneg (l.2, l.1) n x
  have hh (j : Fin 2) := SignedCopyBounds.uniform_coefficients_jets
    (a := fun (l : SignedLabel B N0) (_ : Frequency) ↦ SelectedPrimary.chartCoefficients l.2 l.1)
    (d := fun (_ : SignedLabel B N0) (_ : Frequency) ↦ directions B)
    (R := fun (_ : SignedLabel B N0) (_ : Frequency) ↦ request)
    (H := matrix) (T := target) (mask := mask) (v := fundamental)
    (Ndot := normalMotion) (A := action) (W := envelope)
    (nativeCovariance B N0) hR mask_local_jets fundamental_local_jets hw
    normal_local_jets normalMotion_local_jets action_local_jets
    (SelectedPrimaryBounds.normalFloor_pos B N0)
    (fun l n k x hx hc ↦ (normal_range (l := l) (n := n) (k := k) (x := x) hx hc).1)
    (fun l n k x hx hc ↦ (normal_range (l := l) (n := n) (k := k) (x := x) hx hc).2)
    inverse_frequency_uniform j
  have hweight l n x hx := mul_nonneg (Real.sqrt_nonneg (fullStrip.zeta x)) (hw l n x hx)
  exact ⟨uniform_select_two (fun j ↦ (hh j).1) hweight,
    uniform_select_two (fun j ↦ (hh j).2) hweight⟩

/-- The covariance record of a single label, restricted from the uniform record. -/
private noncomputable def covarianceAtLabel (l : SignedLabel B N0) :
    SignedCopyBounds.NativeCovariance fullStrip (phaseCell l) (matrix l) (target l) where
  matrix_jets a b := ((nativeCovariance B N0).matrix_jets a b).each l
  target_jets a := ((nativeCovariance B N0).target_jets a).each l
  zeta_pos := (nativeCovariance B N0).zeta_pos
  determinantGap := (nativeCovariance B N0).determinantGap
  entryBound := (nativeCovariance B N0).entryBound
  primaryLower := (nativeCovariance B N0).primaryLower
  gap_pos := (nativeCovariance B N0).gap_pos
  entry_one := (nativeCovariance B N0).entry_one
  lower_pos := (nativeCovariance B N0).lower_pos
  determinant := (nativeCovariance B N0).determinant l
  entries := (nativeCovariance B N0).entries l
  lower := (nativeCovariance B N0).lower l

open scoped InnerProductSpace
open HarmonicCalculus

/-- The fundamental pulse is the unit pulse of the signed dynamics. -/
private theorem fundamental_eq_unitPulse (l : SignedLabel B N0) (n : ℕ) (k : Frequency) :
    fundamental l k n = SelectedSignedDynamics.unitPulse l.2 l.1 n k := rfl

/-- The normal motion is the unit motion of the signed dynamics. -/
private theorem normalMotion_eq_unitMotion (l : SignedLabel B N0) (n : ℕ) (k : Frequency) :
    normalMotion l k n = SelectedPrimaryDynamics.copyMotion l.2 l.1 n k := by
  funext x
  unfold normalMotion SelectedPrimaryDynamics.copyMotion
  rw [normalScale_eq_dynamics, clockScale_eq_dynamics]
  rfl

/-- The linear action is the unit action of the signed dynamics. -/
private theorem action_eq_unitAction (l : SignedLabel B N0) (n : ℕ) (k : Frequency) :
    action l k n = SelectedSignedDynamics.unitAction l.2 l.1 n k := by
  funext x
  unfold action SelectedSignedDynamics.unitAction
  rw [clockScale_eq_dynamics]
  rfl

/-- On a phase cell the native slow point lies in the primary geometry domain. -/
private theorem phaseCell_slow {l : SignedLabel B N0} {n : ℕ} {k : Frequency} {x : FullPoint}
    (hc : x ∈ phaseCell l n k) :
    (nativePoint l n k x).1 ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
          (SelectedPrimary.choice B N0).prepared.N).carrier l.1 := by
  rw [nativePoint_eq_fullCopy l n k hc.1.1]
  exact hc.1.2.1

/-- On a phase cell the native slot coordinate lies in the clock core. -/
private theorem phaseCell_slot {l : SignedLabel B N0} {n : ℕ} {k : Frequency} {x : FullPoint}
    (hc : x ∈ phaseCell l n k) :
    (nativePoint l n k x).2 ∈ (SelectedPrimary.clockWindow l.1).core := by
  rw [nativePoint_eq_fullCopy l n k hc.1.1]
  exact hc.1.2.2.1

/-- On a phase cell the unit time lies in `(0, 1)`. -/
private theorem phaseCell_unitTime {l : SignedLabel B N0} {n : ℕ} {k : Frequency} {x : FullPoint}
    (hc : x ∈ phaseCell l n k) :
    (nativePoint l n k x).2.2 / (SelectedPrimary.phases B N0 l.2).L l.1 ∈ Ioo (0 : ℝ) 1 := by
  simpa only [nativeTime, SelectedPrimary.pulseCoordinates, SelectedPrimary.length_sign] using
    phaseCell_time hc

/-- On a phase cell the fundamental pulse solves the projected transport equation along the fast
field. -/
private theorem unit_ode {l : SignedLabel B N0} {n : ℕ} {k : Frequency} {x : FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∈ phaseCell l n k) :
    along ((directions B).fastField n) (fundamental l k n) x =
      TangentProjection.projectedRhs
        ((SelectedPrimary.chartCoefficients l.2 l.1).normal fullStrip (directions B) n x)
        (normalMotion l k n x) (fundamental l k n x)
        (action l k n x (fundamental l k n x)) 0
        (fullStrip.epsilon n * (SelectedPrimary.chartCoefficients l.2 l.1).frequency n ^ 2 *
          ‖(SelectedPrimary.chartCoefficients l.2 l.1).normal fullStrip
            (directions B) n x‖ ^ 2) := by
  rw [fundamental_eq_unitPulse, normalMotion_eq_unitMotion, action_eq_unitAction]
  exact SelectedSignedDynamics.unitPulse_ode l.2 l.1 n SelectedPrimaryBounds.region k
    (BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal SelectedPrimaryBounds.region hx)
    (BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal SelectedPrimaryBounds.region hx)
    (phaseCell_slow hc) (phaseCell_unitTime hc) (phaseCell_slot hc)

/-- The complexified action on the pulse is the linear shear of the complexified pulse. -/
private theorem unit_action {l : SignedLabel B N0} {n : ℕ} {k : Frequency} {x : FullPoint}
    (hx : x ∈ fullStrip.domain) :
    CurlClassBounds.complexify (action l k n x (fundamental l k n x)) =
      LinearWaveResidual.shear ((SelectedPrimary.chartCoefficients l.2 l.1).radius n)
        ((SelectedPrimary.chartCoefficients l.2 l.1).frequencyBase n)
        ((SelectedPrimary.chartCoefficients l.2 l.1).axialBase n)
        ((directions B).radialField n)
        (fun y ↦ CurlClassBounds.complexify (fundamental l k n y)) x := by
  rw [fundamental_eq_unitPulse, action_eq_unitAction]
  exact SelectedSignedDynamics.unitPulse_action l.2 l.1 n k
    (BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal SelectedPrimaryBounds.region hx)
    (BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal SelectedPrimaryBounds.region hx)

/-- On a phase cell the pulse is tangent to the chart normal near the point. -/
private theorem unit_tangent_germ {l : SignedLabel B N0} {n : ℕ} {k : Frequency} {x : FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∈ phaseCell l n k) :
    (fun y ↦ ⟪(SelectedPrimary.chartCoefficients l.2 l.1).normal fullStrip (directions B) n y,
      fundamental l k n y⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  rw [fundamental_eq_unitPulse]
  exact SelectedSignedDynamics.unitPulse_tangent_germ l.2 l.1 n SelectedPrimaryBounds.region k
    (BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal SelectedPrimaryBounds.region hx)
    (BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal SelectedPrimaryBounds.region hx)
    (phaseCell_slow hc) (phaseCell_unitTime hc) (phaseCell_slot hc)

/-- The raw signed amplitude is tangent to the chart normal near every point of a phase cell,
including the closed transverse and dyadic boundaries. -/
theorem raw_tangent_germ (request : ℕ → FullPoint → Vec2)
    {l : SignedLabel B N0} {n : ℕ} {k : Frequency} {x : FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∈ phaseCell l n k) :
    (fun y ↦
      normalDot ((SelectedPrimary.chartCoefficients l.2 l.1).normal fullStrip (directions B) n y)
      ((((parameters l).copyData SelectedPrimaryBounds.strip request).raw k).amplitude n y))
      =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [unit_tangent_germ hx hc] with y hy
  change normalDot _ (CurlClassBounds.complexify
    (SignedWaveUpdate.signedScalar fullStrip (matrix l k) (target l k) request (mask l k) l.2 n y •
      fundamental l k n y)) = 0
  rw [ParticularWaveBounds.normalDot_complexify, inner_smul_right, hy, mul_zero,
    Complex.ofReal_zero]

/-- The signed quotient satisfies its homogeneous principal equation, with no global
covariance-control premise. -/
theorem raw_principal_zero {β : ℝ} {request : ℕ → FullPoint → Vec2}
    (hR : ∀ q, PeriodizedWaveBounds.UniformLocalJets fullStrip
      (fun _ _ x ↦ fullStrip.zeta x) β (phaseCell (B := B) (N0 := N0))
      (fun _ n _ x ↦ request n x q))
    (hfrozen : SignedWaveUpdate.FrozenAlong (directions B).fast request)
    {l : SignedLabel B N0} {n : ℕ} {k : Frequency} {x : FullPoint}
    (hx : x ∈ fullStrip.domain) (hc : x ∈ phaseCell l n k) :
    (((parameters l).copyData SelectedPrimaryBounds.strip request).raw k).principal
      fullStrip (directions B) n x = 0 :=
  NativePrincipalEquations.signed_coefficients_principal_at
    (a := fun _ : Frequency ↦ SelectedPrimary.chartCoefficients l.2 l.1)
    (dirs := fun _ : Frequency ↦ directions B)
    (R := fun _ : Frequency ↦ request) (v := fundamental l)
    (Ndot := normalMotion l) (A := action l)
    (covarianceAtLabel l) (fun q ↦ (hR q).each l) (mask_local_jets.each l)
    (fundamental_local_jets.each l) l.2 n k hx hc
    (slow_frozen l k _)
    (slow_frozen l k fun n p ↦ coefficientScale l n ^ 2 • fun q ↦
      PrimaryTargetBounds.leadingTarget SelectedPrimary.modulation p q) hfrozen (slow_frozen l k _)
    (Scaling.carrier_frequency_pos (fullStrip.epsilon_pos n)).ne'
    (unit_ode hx hc) (unit_action hx)

end NavierStokes.SelectedSignedStageControls
