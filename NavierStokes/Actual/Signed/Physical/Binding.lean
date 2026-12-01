/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Physical.Data
import NavierStokes.Actual.Signed.Native.Bounds.StageControls
import NavierStokes.Actual.Carrier.ReferenceRebase
import NavierStokes.Mean.Stage.MeanRequestRebase
import NavierStokes.Actual.Cycle.Parameters
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# The signed family at its native reference bands

Each primary label keeps its own prepared slow domain, and the band index of a physical reference is
frozen at that label's reference band. No global ordering of a fixed native cover above all common
covers is asserted. The request uses the current common-reference state and its torus average. Only
the wave geometry is put in native coordinates, since inverse-cover pullback of the whole state
would in general have only subcover periodicity. The native primary data, clock, cutoff, normal
motion and action agree with those of the frozen signed stage along `toCommonCylinder`, so the
native copies of a label are the stage copies of Lemma 7.4 read in native coordinates.

## Main definitions

* `reference`: the reference band of a label.
* `toCommonCylinder`: the map from native to common cylinder coordinates.
* `referenceCopies`, `commonCopies`: the native and common copy families.

## Main results

* `common_amplitude_reference`, `common_pressure_reference`: at the reference band the common
  stage fields are the native ones.
* `curlPotential_reference`: the same identification for the curl potential.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.PhaseCalculus (Slow)
open NavierStokes.PhysicalResidualBridge (Cylinder)

noncomputable section

namespace NavierStokes.SelectedSignedPhysicalBinding

open Set Function Filter WeightedClasses CorrectionState TorusMeanRequestRebase
open scoped ContDiff Topology BigOperators

/-- A signed label: a primary label together with an orientation in `Fin 2`. -/
abbrev Label (B N0 : ℕ) := SelectedSignedStageControls.SignedLabel B N0

open CorrectionInitialization CorrectionInitialization.SelectedPrimary

variable {B N0 : ℕ}

/-- The reference band of a label. -/
noncomputable def reference (l : Label B N0) : ℕ := BaseChartJets.cellBand l.1

/-- The prepared slow domain of a label, constant in the band index. -/
noncomputable def domain (l : Label B N0) : PhaseJetBounds.Domain ℕ Slow :=
  SelectedParticularStageControls.reindexDomain
    (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N) (fun _ ↦ l.1)

/-- The phase construction of a label, constant in the band index. -/
noncomputable def pulse (l : Label B N0) (j : Fin 2) :
    PrimaryPulseBounds.PhaseConstruction (domain l) :=
  SelectedParticularStageControls.reindexConstruction (phases B N0 j) (fun _ ↦ l.1)

/-- The slot label of a primary label and a sign. -/
noncomputable def spatialLabel (l : Label B N0) : SlotColoring.Label :=
  PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label nominal l.1) l.2

/-- The slot geometry of the slot label. -/
noncomputable def geometry (l : Label B N0) : CommonCoverSolve.Geometry :=
  SelectedSignedGeometry.slotGeometry slots vectors_det (spatialLabel l) 0

/-- The periodic clock of a label on the free plane. -/
noncomputable def nativeClock (l : Label B N0) (Y : Plane) : ℝ :=
  PeriodicPhaseAssembly.periodicClock (geometry l) (clockWindow l.1).cutoff Y

/-- Native free coordinates mapped to the common reference lift. -/
noncomputable def toCommon (l : Label B N0) : Point ≃L[ℝ] Point :=
  (CorrectionStep.cycleAssoc.toContinuousLinearEquiv.trans
    (SelectedReferenceRebase.inverseCover
      (ChartScales.nativeIndex h (reference l) - CommonWindow.index h (reference l)))).trans
        CorrectionStep.cycleAssoc.symm.toContinuousLinearEquiv

/-- `toCommon` on cylinder points, after swapping the time and slow coordinates. -/
noncomputable def toCommonCylinder (l : Label B N0) : Cylinder ≃L[ℝ] Cylinder :=
  PhysicalResidualTZ.swapCylinder.toContinuousLinearEquiv.trans
    ((toCommon l).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))

/-- Coordinate form of `toCommonCylinder`. -/
@[simp] theorem toCommonCylinder_apply (l : Label B N0) (x : Cylinder) :
    toCommonCylinder l x = ((x.1.1, ((x.1.2.1.2, x.1.2.1.1),
      (CommonCoverSolve.coverPower (ChartScales.nativeIndex h (reference l) -
        CommonWindow.index h (reference l))).symm x.1.2.2)), x.2) := by
  simp [toCommonCylinder, toCommon, CorrectionStep.cycleAssoc, ParticularWaveBounds.liftAssoc]

/-- Coordinate form of the inverse of `toCommonCylinder`. -/
@[simp] private theorem toCommonCylinder_symm_apply (l : Label B N0) (x : Cylinder) :
    (toCommonCylinder l).symm x = ((x.1.1, ((x.1.2.1.2, x.1.2.1.1),
      CommonCoverSolve.coverPower (ChartScales.nativeIndex h (reference l) -
        CommonWindow.index h (reference l)) x.1.2.2)), x.2) := by
  apply (toCommonCylinder l).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, toCommonCylinder_apply]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- The native strip of a label, frozen at its reference band. -/
noncomputable def strip (l : Label B N0) : StripData Cylinder :=
  freezeStrip (ParticularWaveBounds.reindexStrip PhysicalResidualTZ.swapCylinder
    (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal standardRegion)))
      (reference l)

/-- The chart coefficients pulled back to native coordinates and frozen at the reference band. -/
noncomputable def base (l : Label B N0) : LinearWaveBounds.WaveCoefficients Cylinder :=
  freezeWave (SelectedReferenceRebase.pullWave (toCommonCylinder l)
    (chartCoefficients l.2 l.1)) (reference l)

/-- The residual graph directions pulled back to native coordinates and frozen at the reference
band. -/
noncomputable def directions (l : Label B N0) : LinearWaveBounds.GraphDirections Cylinder :=
  freezeDirections (SelectedReferenceRebase.pullDirections (toCommonCylinder l)
    (PrimaryResidualClass.directions (commonContext B))) (reference l)

/-- The selected primary data of a label. Only the dummy band index is repeated. -/
noncomputable def primary (l : Label B N0) : PhysicalSignedWave.PrimaryData (domain l) where
  strip := strip l
  base := base l
  directions := directions l
  pulse := pulse l
  prefactor j _ := prefactor j l.1
  coordinate _ x := ((x.1.1, x.1.2.1), nativeClock l x.1.2.2 / (phases B N0 0).L l.1)
  target _ x := fun q ↦ PrimaryTargetBounds.leadingTarget modulation (x.1.1, x.1.2.1) q
  mask _ x := spatialMask l.1 (x.1.1, x.1.2.1)
  normalMotion _ x := (phases B N0 l.2).phase.velocity l.1
    ((x.1.1, x.1.2.1), nativeClock l x.1.2.2)
  action _ x := PrimaryCopyBridge.baseOperator
    ((phases B N0 l.2).phase.F l.1 (x.1.1, x.1.2.1))
    ((phases B N0 l.2).phase.shear l.1 ((x.1.1, x.1.2.1), nativeClock l x.1.2.2))

/-- All dummy bands describe this one native physical reference. -/
noncomputable def nativeViews (l : Label B N0) : (primary l).Views (reference l) :=
  identityViews (primary l) (reference l) h (ChartScales.Q (reference l))
    (ChartScales.nativeIndex h (reference l)) (ChartScales.Q_pos _)
      (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h _)).ne'

/-- The native views do not move points. -/
@[simp] theorem nativeViews_map (l : Label B N0) (n : ℕ) (x : Cylinder) :
    (nativeViews l).map n x = x := by
  simp [PhysicalSignedWave.PrimaryData.Views.map, nativeViews, identityViews,
    PhysicalParticularWave.cylinderChange,
      PhysicalParticularWave.ratioPower_self (ChartScales.Q_pos _),
    CommonCoverSolve.coverPower]

/-- The native views have unit velocity scale. -/
@[simp] private theorem nativeViews_velocity (l : Label B N0) (n : ℕ) :
    (nativeViews l).velocity n = 1 :=
  PhysicalParticularWave.ratioPower_self (ChartScales.Q_pos _) _

/-- The primary frequency is the carrier of the reference band. -/
@[simp] theorem primary_frequency (l : Label B N0) (n : ℕ) :
    (primary l).base.frequency n = (ChartScales.carrier h (reference l) : ℝ) := rfl

/-- The primary strip parameter is the epsilon of the reference band. -/
@[simp] theorem primary_epsilon (l : Label B N0) (n : ℕ) :
    (primary l).strip.epsilon n = ChartScales.epsilon h (reference l) := rfl

/-- The primary matrix is the covariance of the label at the slow point. -/
private theorem primary_matrix (l : Label B N0) (n : ℕ) (x : Cylinder) :
    (primary l).matrix n x = covariance B N0 l.1 (x.1.1, x.1.2.1) := by rfl

/-- The cylinder change between native and common window cancels `toCommonCylinder`. -/
private theorem native_change_cancel (l : Label B N0) (x : Cylinder) :
    PhysicalParticularWave.cylinderChange h (ChartScales.Q (reference l))
      (ChartScales.Q (reference l))
      (ChartScales.nativeIndex h (reference l) - CommonWindow.index h (reference l))
      (PhysicalResidualTZ.swapCylinder (toCommonCylinder l x)) = x := by
  simp [PhysicalParticularWave.cylinderChange_apply, PhysicalParticularWave.chartChange_apply,
    toCommonCylinder, toCommon, PhysicalResidualTZ.swapCylinder_apply,
    PhysicalResidualTZ.swapSlow_apply, PhysicalParticularWave.ratioPower_self (ChartScales.Q_pos _),
    CorrectionStep.cycleAssoc, SelectedReferenceRebase.inverseCover, ParticularWaveBounds.liftAssoc]

/-- The primary phase is the periodic phase of the slot label at the reference band. -/
theorem primary_phase (l : Label B N0) (n : ℕ) :
    (primary l).base.phase n =
      SelectedSignedGeometry.periodicPhase slots (spatialLabel l) 0
        (ChartScales.epsilon h (reference l)) ((pulse l l.2).phase.p (reference l))
        ((pulse l l.2).phase.pz (reference l)) ((pulse l l.2).phase.x0 (reference l))
        ((pulse l l.2).phase.F (reference l)) ((pulse l l.2).phase.G (reference l)) := by
  have hK : (ChartScales.carrier h (reference l) : ℝ) ≠ 0 :=
    (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h _)).ne'
  funext x
  simp only [primary, base, freezeWave, SelectedReferenceRebase.pullWave]
  rw [chartCoefficients_phase_view l.2 l.1 (reference l) (CommonWindow.index_le_native h _)]
  unfold SelectedSignedGeometry.preparedViewPhase
  rw [show BaseChartJets.cellBand l.1 = reference l from rfl, native_change_cancel l x, div_self hK,
    one_mul]
  rfl

/-- Points of the primary strip domain have slow coordinates in the standard region. -/
theorem primary_slow_mem (l : Label B N0) {x : Cylinder}
    (hx : x ∈ (primary l).strip.domain) : (x.1.2.1.2, x.1.2.1.1) ∈ standardRegion.carrier :=
  ((BaseContextAssembly.nativeStrip_mem nominal standardRegion
    (PhysicalResidualTZ.swapSlow x.1)).mp hx).1

/-- The primary radial field is the radial field of the common graph at the native index. -/
private theorem primary_radial (l : Label B N0) (n : ℕ) :
    (primary l).directions.radialField n =
      (PhysicalResidualBridge.commonGraph (ChartScales.Q (reference l)) h
        (ChartScales.nativeIndex h (reference l))).radial := by
  funext x
  simp only [primary, directions, freezeDirections,
    LinearWaveBounds.GraphDirections.radialField, SelectedReferenceRebase.pullDirections,
    ← map_smul, ← map_add]
  change (toCommonCylinder l).symm
    ((PrimaryResidualClass.directions (commonContext B)).radialField (reference l)
      (toCommonCylinder l x)) = _
  have hr := SelectedPrimaryCoherence.chart_radial_swap B (reference l) (toCommonCylinder l x)
  apply (toCommonCylinder l).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply PhysicalResidualTZ.swapCylinder.injective
  rw [hr]
  simp only [PhysicalResidualBridge.ScaledGraph.radial, PhysicalResidualBridge.commonGraph, one_div,
    toCommonCylinder, toCommon, CorrectionStep.cycleAssoc, ParticularWaveBounds.liftAssoc,
    LinearIsometryEquiv.toContinuousLinearEquiv_symm, SelectedReferenceRebase.inverseCover,
    LinearIsometryEquiv.symm_symm, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, PhysicalResidualTZ.swapCylinder_apply,
    PhysicalResidualTZ.swapSlow_apply, ContinuousLinearEquiv.prodCongr_apply,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, LinearIsometryEquiv.coe_prodAssoc_symm,
    Equiv.prodAssoc_symm_apply, ContinuousLinearEquiv.refl_apply,
    LinearIsometryEquiv.coe_prodAssoc, Equiv.prodAssoc_apply, Prod.mk.eta, map_smul,
    Prod.mk.injEq, true_and, and_true]
  apply (CommonCoverSolve.coverPower (ChartScales.nativeIndex h (reference l) -
    CommonWindow.index h (reference l))).injective
  simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  rw [show CommonCoverSolve.coverPower _ PhysicalGraphBounds.radialDirection = _ from
    CommonBaseContext.coverPower_radial _, smul_smul]
  congr 1
  have hi := Nat.add_sub_of_le (CommonWindow.index_le_native h (reference l))
  conv_rhs => rw [← hi, pow_add]
  ring

/-- The primary axial field is the axial field of the common graph at the native index. -/
private theorem primary_axial (l : Label B N0) (n : ℕ) :
    (primary l).directions.axialField (primary l).strip n =
      (PhysicalResidualBridge.commonGraph (ChartScales.Q (reference l)) h
        (ChartScales.nativeIndex h (reference l))).axial := by
  funext x
  simp only [LinearWaveBounds.GraphDirections.axialField, primary_epsilon]
  simp only [primary, directions, freezeDirections, SelectedReferenceRebase.pullDirections,
    PrimaryResidualClass.directions, show (commonContext B).operators.eZ =
      (0, ((0, 1), 0)) from rfl,
    toCommonCylinder_symm_apply]
  simp [PhysicalResidualBridge.ScaledGraph.axial, PhysicalResidualBridge.commonGraph,
    ChartScales.epsilon]

/-- The primary coefficients satisfy the chart geometry of the common graph at the native index. -/
theorem primary_chart (l : Label B N0) (n : ℕ) :
    PhysicalSignedWave.ChartGeometry (primary l).base (primary l).strip (primary l).directions n
      h (ChartScales.Q (reference l)) (ChartScales.nativeIndex h (reference l)) := by
  refine ⟨rfl, primary_radial l n, funext fun _ ↦ ?_, primary_axial l n⟩
  change (toCommonCylinder l).symm (0, 1) = _
  simp only [toCommonCylinder_symm_apply, Prod.fst_zero, Prod.snd_zero, map_zero]
  rfl

/-- The current common state supplies the torus-mean request. The primitive hypotheses concern only
the local incoming fields. -/
noncomputable def nativeStateData (l : Label B N0) (P : SignedStressPrimitive.Patch)
    (u : State Point)
    (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
    (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure) :
    (nativeViews l).StateData :=
  TorusMeanRequestRebase.stateData (primary l) (reference l) h (ChartScales.Q (reference l))
    (ChartScales.nativeIndex h (reference l)) (ChartScales.Q_pos _)
    (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h _)).ne'
    outgoing.data.h_pos outgoing.data.h_lt_half standardRegion P (commonContext B) u H hp
    (fun _ hx ↦ primary_slow_mem l hx)

/-- The reference request of the native state data is the full request at the common cylinder
point. -/
private theorem nativeStateData_referenceRequest (l : Label B N0) (P : SignedStressPrimitive.Patch)
    (u : State Point)
    (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
    (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure) (x : Cylinder) :
    (nativeStateData l P u H hp).referenceRequest (reference l) x =
      LocalSignedRequest.fullRequest (BaseContextAssembly.nativeStrip nominal standardRegion)
        P (2 * h) (commonContext B) u (reference l) (toCommonCylinder l x) := by
  rw [toCommonCylinder_apply]
  exact TorusMeanRequestRebase.stateData_referenceRequest_fast (primary l) (reference l) h
    (ChartScales.Q (reference l)) (ChartScales.nativeIndex h (reference l)) (ChartScales.Q_pos _)
    (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h _)).ne'
    outgoing.data.h_pos outgoing.data.h_lt_half standardRegion P (commonContext B) u H hp
    (fun _ hx ↦ primary_slow_mem l hx)
    (BaseContextAssembly.nativeStrip nominal standardRegion) rfl _ x

/-- The primary phase is affine in the angular variable with the prepared angular mode. -/
private theorem primary_phase_affine (l : Label B N0) (n : ℕ) :
    CopyAngularInvariance.AffinePhase (0, 1)
      ((PrimaryGeometryAssembly.angularMode certificate modulation
        (choice B N0).prepared l.2 l.1 : ℤ) /
        (primary l).base.frequency n) ((primary l).base.phase n) := by
  have hK : (ChartScales.carrier h (reference l) : ℝ) ≠ 0 :=
    (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h _)).ne'
  have he := PrimaryGeometryAssembly.carrier_mul_phase_p certificate modulation
    (choice B N0).prepared slots.radius_pos l.2 l.1
  have hp : (pulse l l.2).phase.p (reference l) =
      (PrimaryGeometryAssembly.angularMode certificate modulation
        (choice B N0).prepared l.2 l.1 : ℝ) /
        (ChartScales.carrier h (reference l) : ℝ) :=
    (eq_div_iff hK).mpr ((mul_comm _ _).trans he)
  rw [primary_phase, primary_frequency]
  intro x t
  simp only [SelectedSignedGeometry.periodicPhase, PhaseCalculus.phase,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, smul_eq_mul, mul_one, hp]
  ring

/-- The angular invariance data of the primary at the reference band. -/
noncomputable def primaryAngular (l : Label B N0) (P : SignedStressPrimitive.Patch)
    (u : State Point)
    (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
    (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure) :
    (primary l).Angular (nativeStateData l P u H hp).referenceRequest (reference l) where
  mode := PrimaryGeometryAssembly.angularMode certificate modulation (choice B N0).prepared l.2 l.1
  phase := primary_phase_affine l (reference l)
  coordinate := by intro x t; simp [primary]
  target := by intro x t; simp [primary]
  request := PhysicalSignedWave.stateRequest_invariant _ _ _ _ _ _
  mask := by intro x t; simp [primary]
  normalMotion := by intro x t; simp [primary]
  action := by intro x t; simp [primary]

/-! The same individual native copy as the frozen signed stage. -/

/-- Slot labels of primary labels are at least `4`. -/
theorem four_le_spatialLabel (l : Label B N0) : 4 ≤ (spatialLabel l).1 :=
  SelectedPrimaryBounds.label_large (l.2, l.1)

/-- The periodized layout of a label. -/
noncomputable def layout (l : Label B N0) : SelectedPeriodizedSignedRealization.Layout :=
  SelectedSignedPhysicalData.layout slots outgoing.data.h_pos.le (spatialLabel l)
      (four_le_spatialLabel l) 0

/-- The native copy point: the slow point with the copy coordinates of the free plane point. -/
noncomputable def nativeCopyPoint (l : Label B N0) (k : TorusInverse.Frequency)
    (x : Cylinder) : SelectedSignedGeometry.Native :=
  ((x.1.1, x.1.2.1), (geometry l).coordinates k x.1.2.2)

/-- The stage native point at the reference band is the native copy point. -/
private theorem nativePoint_reference (l : Label B N0) (k : TorusInverse.Frequency) (x : Cylinder) :
    SelectedSignedStageControls.nativePoint l (reference l) k (toCommonCylinder l x) =
      nativeCopyPoint l k x := by
  rw [toCommonCylinder_apply]
  refine Prod.ext (nativeSlow_toAbsolute l.1 _) ?_
  simp only [SelectedSignedStageControls.nativePoint, toAbsolute]
  rw [chartGeometry_coordinates (reference l) l.2 l.1 (CommonWindow.index_le_native h _),
    ← SelectedCarrierTransportBase.reference_refine l (reference l),
    CopySolveCompatibility.coordinates_refine]
  dsimp only [SelectedCarrierTransportBase.gap, reference]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The stage coefficient scale is `1` at the reference band. -/
@[simp] private theorem signed_coefficientScale_reference (l : Label B N0) :
    SelectedSignedStageControls.coefficientScale l (reference l) = 1 := by
  unfold SelectedSignedStageControls.coefficientScale
  change PhysicalSignedWave.coefficientScale (ChartScales.epsilon h (reference l))
    (ChartScales.epsilon h (reference l))
    (PhysicalParticularWave.velocityWeight h (ChartScales.Q (reference l))
      (ChartScales.Q (reference l))) = 1
  rw [show PhysicalParticularWave.velocityWeight h (ChartScales.Q (reference l))
      (ChartScales.Q (reference l)) = 1 from
        PhysicalParticularWave.ratioPower_self (ChartScales.Q_pos _) _]
  simp [PhysicalSignedWave.coefficientScale, (Real.sqrt_pos.mpr (ChartScales.epsilon_pos h _)).ne']

/-- The stage clock scale is `1` at the reference band. -/
@[simp] private theorem signed_clockScale_reference (l : Label B N0) :
    SelectedSignedStageControls.clockScale l (reference l) = 1 :=
  PhysicalParticularWave.ratioPower_self (ChartScales.Q_pos _) _

/-- The stage normal scale is `1` at the reference band. -/
@[simp] private theorem signed_normalScale_reference (l : Label B N0) :
    SelectedSignedStageControls.normalScale l (reference l) = 1 := by
  unfold SelectedSignedStageControls.normalScale PhysicalParticularWave.normalWeight
  change ((ChartScales.carrier h (reference l) : ℝ) / ChartScales.carrier h (reference l)) *
    PhysicalParticularWave.ratioPower (ChartScales.Q (reference l))
      (ChartScales.Q (reference l)) (1 / 2) = 1
  rw [PhysicalParticularWave.ratioPower_self (ChartScales.Q_pos _) _]
  have hK : (ChartScales.carrier h (reference l) : ℝ) ≠ 0 :=
    (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h _)).ne'
  simp [hK]

/-- On the clock core the native clock is the second copy coordinate. -/
private theorem nativeClock_on_core (l : Label B N0) (k : TorusInverse.Frequency) {x : Cylinder}
    (hx : (geometry l).coordinates k x.1.2.2 ∈ (clockWindow l.1).core) :
    nativeClock l x.1.2.2 = ((geometry l).coordinates k x.1.2.2).2 :=
  (PeriodicPhaseAssembly.periodicClock_germ (P := Slow) (geometry l) (clockWindow l.1)
    (SelectedSignedGeometry.clockWindow_injective slots vectors_det outgoing.data.h_pos.le
      (four_le_spatialLabel l) 0) k (z := ((x.1.1, x.1.2.1), x.1.2.2)) hx).self_of_nhds

/-- On the clock core the stage normal motion at the reference band is the primary normal motion. -/
private theorem signed_normalMotion_reference (l : Label B N0) (k : TorusInverse.Frequency)
    {x : Cylinder} (hx : (geometry l).coordinates k x.1.2.2 ∈ (clockWindow l.1).core) :
    SelectedSignedStageControls.normalMotion l k (reference l) (toCommonCylinder l x) =
      (primary l).normalMotion (reference l) x := by
  rw [SelectedSignedStageControls.normalMotion, signed_normalScale_reference,
    signed_clockScale_reference, nativePoint_reference]
  simp only [one_mul, one_smul]
  change _ = (phases B N0 l.2).phase.velocity l.1
    ((x.1.1, x.1.2.1), nativeClock l x.1.2.2)
  rw [nativeClock_on_core l k hx]
  rfl

/-- On the clock core the stage action at the reference band is the primary action. -/
private theorem signed_action_reference (l : Label B N0) (k : TorusInverse.Frequency) {x : Cylinder}
    (hx : (geometry l).coordinates k x.1.2.2 ∈ (clockWindow l.1).core) :
    SelectedSignedStageControls.action l k (reference l) (toCommonCylinder l x) =
      (primary l).action (reference l) x := by
  rw [SelectedSignedStageControls.action, signed_clockScale_reference, nativePoint_reference]
  simp only [one_smul]
  change _ = PrimaryCopyBridge.baseOperator _
    ((phases B N0 l.2).phase.shear l.1 ((x.1.1, x.1.2.1), nativeClock l x.1.2.2))
  rw [nativeClock_on_core l k hx]
  rfl

/-- The primary radial field is the pullback of the residual radial field. -/
private theorem primary_radial_pull (l : Label B N0) (n : ℕ) (x : Cylinder) :
    (primary l).directions.radialField n x =
      (toCommonCylinder l).symm ((PrimaryResidualClass.directions (commonContext B)).radialField
        (reference l) (toCommonCylinder l x)) := by
  simp only [primary, directions, freezeDirections, SelectedReferenceRebase.pullDirections,
    LinearWaveBounds.GraphDirections.radialField, map_add, map_smul]

/-- The primary axial field is the pullback of the residual axial field. -/
private theorem primary_axial_pull (l : Label B N0) (n : ℕ) (x : Cylinder) :
    (primary l).directions.axialField (primary l).strip n x =
      (toCommonCylinder l).symm ((PrimaryResidualClass.directions (commonContext B)).axialField
        (HarmonicWaveInteraction.productStrip
          (BaseContextAssembly.nativeStrip nominal standardRegion))
          (reference l) (toCommonCylinder l x)) := by
  simp only [primary, directions, freezeDirections, SelectedReferenceRebase.pullDirections,
    LinearWaveBounds.GraphDirections.axialField, map_smul]
  rfl

/-- Fréchet derivatives of the phase transform with the native frame. No smoothness of the raw phase
outside its active domain is used. -/
theorem primary_normal_reference (l : Label B N0) (n : ℕ) (x : Cylinder) :
    (primary l).base.normal (primary l).strip (primary l).directions n x =
      (chartCoefficients l.2 l.1).normal
        (HarmonicWaveInteraction.productStrip
          (BaseContextAssembly.nativeStrip nominal standardRegion))
        (PrimaryResidualClass.directions (commonContext B)) (reference l)
          (toCommonCylinder l x) := by
  unfold LinearWaveBounds.WaveCoefficients.normal
  have he := SelectedPrimaryCoherence.phaseNormal_equiv (toCommonCylinder l) one_ne_zero
    ((primary l).base.radius n) ((chartCoefficients l.2 l.1).radius (reference l))
    ((primary l).directions.radialField n) (fun _ ↦ (primary l).directions.angular)
    ((primary l).directions.axialField (primary l).strip n)
    ((PrimaryResidualClass.directions (commonContext B)).radialField (reference l))
    (fun _ ↦ (PrimaryResidualClass.directions (commonContext B)).angular)
    ((PrimaryResidualClass.directions (commonContext B)).axialField
      (HarmonicWaveInteraction.productStrip
        (BaseContextAssembly.nativeStrip nominal standardRegion))
        (reference l))
    (fun _ ↦ by simp only [one_mul]; rfl)
    (fun y ↦ by rw [primary_radial_pull, ContinuousLinearEquiv.apply_symm_apply, one_smul])
    (fun _ ↦ by
      change (toCommonCylinder l) ((toCommonCylinder l).symm _) = _
      exact (toCommonCylinder l).apply_symm_apply _)
    (fun y ↦ by rw [primary_axial_pull, ContinuousLinearEquiv.apply_symm_apply, one_smul])
    1 ((chartCoefficients l.2 l.1).phase (reference l)) x
  simp only [one_mul, one_smul] at he
  exact he

/-- The view base of the periodized primary is the primary base. -/
private theorem nativeView_base (l : Label B N0) :
    (SelectedPeriodizedSignedRealization.periodizedPrimary (primary l) (layout l)).viewBase
      (nativeViews l).background (nativeViews l).frequency
      (fun n ↦ (nativeViews l).map n) (reference l) = (primary l).base := by
  have hK : (primary l).base.frequency (reference l) ≠ 0 :=
    (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h _)).ne'
  have hphase : (fun n x ↦ ((primary l).base.frequency (reference l) /
      (nativeViews l).frequency n) * (primary l).base.phase (reference l)
        ((nativeViews l).map n x)) =
      (primary l).base.phase := by
    funext n x
    rw [nativeViews_map]
    change ((primary l).base.frequency (reference l) /
      (primary l).base.frequency (reference l)) * _ = _
    rw [div_self hK, one_mul]
    rfl
  change { (primary l).base with
      frequency := (nativeViews l).frequency
      phase := fun n x ↦ ((primary l).base.frequency (reference l) / (nativeViews l).frequency n) *
        (primary l).base.phase (reference l) ((nativeViews l).map n x) } = _
  rw [hphase]
  rfl

/-- The native views have unit clock scale. -/
private theorem nativeViews_clock (l : Label B N0) (n : ℕ) : (nativeViews l).clock n = 1 :=
  PhysicalParticularWave.ratioPower_self (ChartScales.Q_pos _) _

/-- The native views have unit normal scale. -/
private theorem nativeViews_normal (l : Label B N0) (n : ℕ) : (nativeViews l).normal n = 1 := by
  change SelectedSignedStageControls.normalScale l (reference l) = 1
  exact signed_normalScale_reference l

/-- The view target of the periodized primary is the primary target. -/
private theorem nativeView_target (l : Label B N0) :
    (SelectedPeriodizedSignedRealization.periodizedPrimary (primary l) (layout l)).viewTarget
      (nativeViews l).strip (nativeViews l).velocity (fun n ↦ (nativeViews l).map n)
        (reference l) =
      (primary l).target := by
  funext n x
  simp only [PhysicalSignedWave.PrimaryData.viewTarget, nativeViews_velocity, nativeViews_map]
  change PhysicalSignedWave.coefficientScale (ChartScales.epsilon h (reference l))
    (ChartScales.epsilon h (reference l)) 1 ^ 2 • (primary l).target (reference l) x = _
  have he : PhysicalSignedWave.coefficientScale (ChartScales.epsilon h (reference l))
      (ChartScales.epsilon h (reference l)) 1 = 1 := by
    unfold PhysicalSignedWave.coefficientScale
    simp [(Real.sqrt_pos.mpr (ChartScales.epsilon_pos h (reference l))).ne']
  rw [he]
  simp only [one_pow, one_smul]
  rfl

/-- The signed wave coefficients of a label at copy `k` for a request `R`. -/
noncomputable def nativeCoefficients (l : Label B N0)
    (R : ℕ → Cylinder → Vec2) (k : TorusInverse.Frequency) :
    LinearWaveBounds.WaveCoefficients Cylinder :=
  SignedWaveUpdate.coefficients (primary l).base (primary l).strip (primary l).directions
    (primary l).matrix (primary l).target R (primary l).mask
    (SelectedPeriodizedSignedRealization.nativeUnit (primary l) (layout l) (nativeViews l) l.2 k)
    (primary l).normalMotion (primary l).action l.2

/-- The native request of a label. It is defined before any regularity proof, and no proof or
separately chosen request is stored. -/
noncomputable def nativeRequest (l : Label B N0) (P : SignedStressPrimitive.Patch)
    (u : State Point) : ℕ → Cylinder → Vec2 :=
  PhysicalSignedWave.stateRequest (primary l).strip P h
    (freezeContext (commonContext B) (reference l)) (freezeState u (reference l))

/-- The native copy data of a label for the native request. -/
noncomputable def nativeCopies (l : Label B N0) (P : SignedStressPrimitive.Patch)
    (u : State Point) : PeriodizedWaveBounds.CopyData Cylinder TorusInverse.Frequency :=
  SelectedSignedPhysicalData.dynamicCopyData slots outgoing.data.h_pos.le (spatialLabel l)
    (four_le_spatialLabel l) 0 (primary l) (nativeViews l) (nativeRequest l P u) l.2

/-- The reference request of the native state data is the native request. -/
theorem nativeStateData_request_eq (l : Label B N0) (P : SignedStressPrimitive.Patch)
    (u : State Point)
    (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
    (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure) :
    (nativeStateData l P u H hp).referenceRequest = nativeRequest l P u := rfl

/-- The dynamic coefficients of the physical data are the native coefficients. -/
theorem dynamicCoefficients_eq (l : Label B N0)
    (R : ℕ → Cylinder → Vec2) (k : TorusInverse.Frequency) :
    SelectedSignedPhysicalData.dynamicCoefficients slots outgoing.data.h_pos.le
      (spatialLabel l) (four_le_spatialLabel l) 0 (primary l) (nativeViews l) R l.2 k =
      nativeCoefficients l R k := by
  change SelectedPeriodizedSignedRealization.coefficientsWith (primary l) (layout l) (nativeViews l)
    R l.2 (SelectedPeriodizedSignedRealization.sharedMask (primary l) (nativeViews l))
    (SelectedPeriodizedSignedRealization.nativeUnit (primary l) (layout l)
      (nativeViews l) l.2 k) = _
  unfold SelectedPeriodizedSignedRealization.coefficientsWith nativeCoefficients
  rw [nativeView_base, nativeView_target]
  congr 1
  · funext n x
    simp only [nativeViews_map]
    rfl
  · funext n x
    simp only [SelectedPeriodizedSignedRealization.sharedMask, nativeViews_map]
    rfl
  · funext n x
    simp only [nativeViews_normal, nativeViews_clock, nativeViews_map, one_mul, one_smul]
    rfl
  · funext n x
    simp only [nativeViews_clock, nativeViews_map, one_smul]
    rfl

section LocalizedComparison

variable (l : Label B N0) (P : SignedStressPrimitive.Patch) (u : State Point)
    (H : MeanStateRegularity.PrimitiveData standardRegion P.a P.b (commonContext B) u)
    (hp : GaugeMomentBalances.MovingField standardRegion P.a P.b u.pressure)

/-- The native copy data for the reference request of the state data. -/
noncomputable def referenceCopies : PeriodizedWaveBounds.CopyData Cylinder TorusInverse.Frequency :=
  SelectedSignedPhysicalData.dynamicCopyData slots outgoing.data.h_pos.le (spatialLabel l)
    (four_le_spatialLabel l) 0 (primary l) (nativeViews l)
        (nativeStateData l P u H hp).referenceRequest l.2

/-- The stage copy data of a label for the full request. -/
noncomputable def commonCopies : PeriodizedWaveBounds.CopyData Cylinder TorusInverse.Frequency :=
  (SelectedSignedStageControls.parameters l).copyData
    (BaseContextAssembly.nativeStrip nominal standardRegion)
    (LocalSignedRequest.fullRequest (BaseContextAssembly.nativeStrip nominal standardRegion)
      P (2 * h) (commonContext B) u)

/-- The stage signed vector at the reference band is the native signed vector. -/
private theorem signedVector_reference (k : TorusInverse.Frequency) (x : Cylinder) :
    SignedWaveUpdate.signedVector
      (HarmonicWaveInteraction.productStrip
        (BaseContextAssembly.nativeStrip nominal standardRegion))
      (SelectedSignedStageControls.matrix l k) (SelectedSignedStageControls.target l k)
      (LocalSignedRequest.fullRequest (BaseContextAssembly.nativeStrip nominal standardRegion)
        P (2 * h) (commonContext B) u)
      (SelectedSignedStageControls.mask l k) (SelectedSignedStageControls.fundamental l k)
      l.2 (reference l) (toCommonCylinder l x) =
    SignedWaveUpdate.signedVector (primary l).strip (primary l).matrix (primary l).target
      (nativeStateData l P u H hp).referenceRequest (primary l).mask
      (SelectedPeriodizedSignedRealization.nativeUnit (primary l) (layout l) (nativeViews l) l.2 k)
      l.2 (reference l) x := by
  unfold SignedWaveUpdate.signedVector SignedWaveUpdate.signedScalar
  rw [SelectedSignedStageControls.matrix, SelectedSignedStageControls.target,
    SelectedSignedStageControls.mask, SelectedSignedStageControls.fundamental,
    signed_coefficientScale_reference, nativePoint_reference, primary_matrix,
    nativeStateData_referenceRequest]
  simp only [one_pow, one_smul, SelectedPeriodizedSignedRealization.nativeUnit, nativeViews_map]
  rfl

/-- The stage amplitude at the reference band is the native amplitude. -/
private theorem raw_amplitude_reference (k : TorusInverse.Frequency) (x : Cylinder) :
    (commonCopies l P u).amplitude (reference l) k (toCommonCylinder l x) =
      (referenceCopies l P u H hp).amplitude (reference l) k x := by
  change CurlClassBounds.complexify _ =
    (SelectedSignedPhysicalData.dynamicCoefficients slots outgoing.data.h_pos.le
      (spatialLabel l) (four_le_spatialLabel l) 0 (primary l) (nativeViews l)
      (nativeStateData l P u H hp).referenceRequest l.2 k).amplitude (reference l) x
  rw [dynamicCoefficients_eq]
  exact congrArg CurlClassBounds.complexify (signedVector_reference l P u H hp k x)

/-- On the clock core the stage pressure at the reference band is the native pressure. -/
private theorem raw_pressure_reference (k : TorusInverse.Frequency) {x : Cylinder}
    (hx : (geometry l).coordinates k x.1.2.2 ∈ (clockWindow l.1).core) :
    (commonCopies l P u).pressure (reference l) k (toCommonCylinder l x) =
      (referenceCopies l P u H hp).pressure (reference l) k x := by
  change _ = (SelectedSignedPhysicalData.dynamicCoefficients slots outgoing.data.h_pos.le
    (spatialLabel l) (four_le_spatialLabel l) 0 (primary l) (nativeViews l)
    (nativeStateData l P u H hp).referenceRequest l.2 k).pressure (reference l) x
  rw [dynamicCoefficients_eq]
  dsimp only [commonCopies, CorrectionStep.PeriodizedSignedParameters.copyData,
    CorrectionStep.PeriodizedSignedParameters.coefficients,
    SelectedSignedStageControls.parameters, nativeCoefficients, SignedWaveUpdate.coefficients,
    SignedWaveUpdate.homogeneousCoefficients, ParticularWaveBounds.projectedPressure,
    SelectedSignedStageControls.directions]
  rw [signedVector_reference l P u H hp k x, signed_normalMotion_reference l k hx,
    signed_action_reference l k hx, ← primary_normal_reference l (reference l) x]
  rfl

/-- The stage cutoff at the reference band is the native cutoff. -/
private theorem cutoff_reference (k : TorusInverse.Frequency) (x : Cylinder) :
    (commonCopies l P u).cutoff (reference l) k (toCommonCylinder l x) =
      (referenceCopies l P u H hp).cutoff (reference l) k x := by
  change SelectedSignedStageControls.cutoff l k (reference l) (toCommonCylinder l x) = _
  rw [SelectedSignedStageControls.cutoff, nativePoint_reference]
  simp only [referenceCopies, SelectedSignedPhysicalData.dynamicCopyData, nativeViews_map]
  rfl

/-- A nonzero native cutoff forces the copy coordinates into the clock core. -/
private theorem reference_cutoff_core (k : TorusInverse.Frequency) {x : Cylinder}
    (hx : (referenceCopies l P u H hp).cutoff (reference l) k x ≠ 0) :
    (geometry l).coordinates k x.1.2.2 ∈ (clockWindow l.1).core := by
  have he := PrimaryCopyBounds.profile_mul_pulseCutoff
    (((geometry l).coordinates k x.1.2.2).2 / ChartScales.slotLength slots.radius h (reference l))
  have hm : SelectedSignedPhysicalData.nativeMask slots (spatialLabel l)
      ((geometry l).coordinates k x.1.2.2) ≠ 0 := by
    intro hm
    apply hx
    change PartitionedCovariance.cutoff slots.radius
      ((geometry l).coordinates k ((nativeViews l).map (reference l) x).1.2.2).1 *
        (layout l).nativeGaussian (reference l) k ((nativeViews l).map (reference l) x).1.2.2 = 0
    rw [nativeViews_map]
    change PartitionedCovariance.cutoff slots.radius ((geometry l).coordinates k x.1.2.2).1 *
      GaussianTailFlat.profile (((geometry l).coordinates k x.1.2.2).2 /
        ChartScales.slotLength slots.radius h (reference l)) = 0
    rw [← he, mul_comm (GaussianTailFlat.profile _), ← mul_assoc]
    change SelectedSignedPhysicalData.nativeMask slots (spatialLabel l)
      ((geometry l).coordinates k x.1.2.2) * GaussianTailFlat.profile _ = 0
    rw [hm, zero_mul]
  exact SelectedSignedPhysicalData.nativeMask_support slots (spatialLabel l) hm

/-- The localized stage amplitude at the reference band is the localized native amplitude. -/
theorem localized_amplitude_reference (k : TorusInverse.Frequency) (x : Cylinder) :
    ((commonCopies l P u).localized k).amplitude (reference l) (toCommonCylinder l x) =
      ((referenceCopies l P u H hp).localized k).amplitude (reference l) x := by
  change (commonCopies l P u).cutoff _ _ _ • (commonCopies l P u).amplitude _ _ _ =
    (referenceCopies l P u H hp).cutoff _ _ _ • (referenceCopies l P u H hp).amplitude _ _ _
  rw [cutoff_reference, raw_amplitude_reference]

/-- The localized stage pressure at the reference band is the localized native pressure. -/
theorem localized_pressure_reference (k : TorusInverse.Frequency) (x : Cylinder) :
    ((commonCopies l P u).localized k).pressure (reference l) (toCommonCylinder l x) =
      ((referenceCopies l P u H hp).localized k).pressure (reference l) x := by
  change ((commonCopies l P u).cutoff _ _ _ : ℂ) * (commonCopies l P u).pressure _ _ _ =
    ((referenceCopies l P u H hp).cutoff _ _ _ : ℂ) * (referenceCopies l P u H hp).pressure _ _ _
  rw [cutoff_reference l P u H hp]
  by_cases hc : (referenceCopies l P u H hp).cutoff (reference l) k x = 0
  · simp only [hc, Complex.ofReal_zero, zero_mul]
  · rw [raw_pressure_reference l P u H hp k (reference_cutoff_core l P u H hp k hc)]

/-- The common stage amplitude at the reference band is the common native amplitude. -/
private theorem common_amplitude_reference (x : Cylinder) :
    (commonCopies l P u).common.amplitude (reference l) (toCommonCylinder l x) =
      (referenceCopies l P u H hp).common.amplitude (reference l) x := by
  change (∑' k, ((commonCopies l P u).localized k).amplitude (reference l) (toCommonCylinder l x)) =
    ∑' k, ((referenceCopies l P u H hp).localized k).amplitude (reference l) x
  exact tsum_congr (fun k ↦ localized_amplitude_reference l P u H hp k x)

/-- The common stage pressure at the reference band is the common native pressure. -/
theorem common_pressure_reference (x : Cylinder) :
    (commonCopies l P u).common.pressure (reference l) (toCommonCylinder l x) =
      (referenceCopies l P u H hp).common.pressure (reference l) x := by
  change (∑' k, ((commonCopies l P u).localized k).pressure (reference l) (toCommonCylinder l x)) =
    ∑' k, ((referenceCopies l P u H hp).localized k).pressure (reference l) x
  exact tsum_congr (fun k ↦ localized_pressure_reference l P u H hp k x)

/-- The background of the native copies is the primary base. -/
theorem reference_background : (referenceCopies l P u H hp).background = (primary l).base :=
  nativeView_base l

/-- The common normal of the native copies is the primary normal. -/
theorem reference_common_normal :
    (referenceCopies l P u H hp).common.normal (primary l).strip (primary l).directions
    (reference l) =
      (primary l).base.normal (primary l).strip (primary l).directions (reference l) := by
  simp only [LinearWaveBounds.WaveCoefficients.normal, PeriodizedWaveBounds.CopyData.common,
    reference_background]

/-- The curl coefficient of the native copies is the curl coefficient of the stage copies at the
common cylinder point. -/
private theorem curlCoefficient_reference (x : Cylinder) :
    CurlClassBounds.inverseCarrier ((referenceCopies l P u H hp).common.frequency (reference l)) •
      CurlClassBounds.coefficient ((referenceCopies l P u H hp).common.radius (reference l))
        ((primary l).directions.radialField (reference l)) (fun _ ↦ (primary l).directions.angular)
        ((primary l).directions.axialField (primary l).strip (reference l))
        ((referenceCopies l P u H hp).common.phase (reference l))
        ((referenceCopies l P u H hp).common.amplitude (reference l)) x =
    CurlClassBounds.inverseCarrier ((commonCopies l P u).common.frequency (reference l)) •
      CurlClassBounds.coefficient ((commonCopies l P u).common.radius (reference l))
        ((PrimaryResidualClass.directions (commonContext B)).radialField (reference l))
        (fun _ ↦ (PrimaryResidualClass.directions (commonContext B)).angular)
        ((PrimaryResidualClass.directions (commonContext B)).axialField
          (HarmonicWaveInteraction.productStrip
            (BaseContextAssembly.nativeStrip nominal standardRegion))
            (reference l)) ((commonCopies l P u).common.phase (reference l))
        ((commonCopies l P u).common.amplitude (reference l)) (toCommonCylinder l x) := by
  unfold CurlClassBounds.coefficient
  change CurlClassBounds.inverseCarrier _ • CurlClassBounds.normalCoefficient
    ((referenceCopies l P u H hp).common.normal (primary l).strip (primary l).directions
      (reference l) x) ((referenceCopies l P u H hp).common.amplitude (reference l) x) = _
  rw [reference_common_normal, primary_normal_reference, ← common_amplitude_reference]
  rfl

/-- The native common phase is the stage common phase at the common cylinder point. -/
theorem reference_phase (x : Cylinder) :
    (referenceCopies l P u H hp).common.phase (reference l) x =
      (commonCopies l P u).common.phase (reference l) (toCommonCylinder l x) := by
  change (referenceCopies l P u H hp).background.phase (reference l) x = _
  rw [reference_background]
  rfl

/-- The oscillatory curl potential, carrier included, is the same at the native reference. -/
theorem curlPotential_reference (x : Cylinder) :
    (referenceCopies l P u H hp).common.curlPotential (primary l).strip (primary l).directions
      (reference l) x =
    (commonCopies l P u).common.curlPotential
      (HarmonicWaveInteraction.productStrip
        (BaseContextAssembly.nativeStrip nominal standardRegion))
      (PrimaryResidualClass.directions (commonContext B)) (reference l) (toCommonCylinder l x) := by
  funext i
  simp only [LinearWaveBounds.WaveCoefficients.curlPotential, CurlClassBounds.vectorPotential,
    HarmonicCalculus.vectorMode, HarmonicCalculus.mode]
  rw [curlCoefficient_reference]
  unfold HarmonicCalculus.carrier
  rw [reference_phase]
  rfl

end LocalizedComparison

/-! Bind to the request after the particular update. -/

/-- The state after the particular update of a cycle state. -/
noncomputable def afterParticular (x : CorrectionStep.CycleState (Label B N0)) : State Point :=
  (SelectedCycleParameters.fixedParameters B N0).afterParticular x.coefficients
    (commonContext B) x.state

/-- The moving pressure of the state after the particular update. -/
theorem afterParticular_pressure (x : CorrectionStep.CycleState (Label B N0))
    (H : MeanStateRegularity.PrimitiveData standardRegion SelectedInitialization.patch.a
      SelectedInitialization.patch.b (commonContext B) (afterParticular x)) :
    GaugeMomentBalances.MovingField standardRegion SelectedInitialization.patch.a
      SelectedInitialization.patch.b (afterParticular x).pressure :=
  H.pressure (g := SelectedInitialization.geometry.gauge) SelectedInitialization.geometry.inner_pos
    SelectedInitialization.geometry.exponent_pos SelectedInitialization.geometry.length_eq rfl

end NavierStokes.SelectedSignedPhysicalBinding
