/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Primary.Coherence
import NavierStokes.Original.Actual.Primary.Covariance
import NavierStokes.Original.Actual.Base.Residual
import NavierStokes.Original.Mean.Stage.Regularity
import NavierStokes.Original.Mean.Stage.CovarianceRegularity
import NavierStokes.Original.Iteration.Cycle.Rank.StateCoherence
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Chart coherence of the initialized state

The stage-zero state of Proposition 9.5 is built in four steps: the seed (fixed base plus the curls
of the primary potentials), the primary state with its pressure reconstructed by (8.12), the
temporal mean update (8.20), and the five-equation rank correction (8.25). These states are defined
from the active primary labels, the physical base error, the common gauge and the rank data of
`CorrectionInitialization.SelectedPrimary`, and each of them is coherent between overlapping dyadic
charts (Section 6.1): on the overlap of bands `n` and `m`, every field in chart `n` is the rescaled
field in chart `m`. Every stage also has primitive regularity, and the seed covariance is torus
periodic. The initialization consumer uses these same states, so the estimates proved elsewhere
apply to them directly.

## Main definitions

* `seed`, `primary`, `temporal`, `ranked`: the four stages of the construction.
* `initialized`: the initialized state of Proposition 9.5.

## Main results

* `initialized_band`, `initialized_on_overlap`: the initialized state is coherent between
  bands `n` and `m`.
* `initialized_primitive`: the initialized state has primitive regularity.
* `seed_covariance_periodic`: each seed covariance entry is torus periodic.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 9.5: the stage-zero state from the fixed base and the curls of the primary potentials,
  with the pressure (8.12), the temporal update (8.20) and the correction (8.25); Section 8.7: the
  agreement between charts.
-/

namespace NavierStokes.SelectedInitialCoherence

noncomputable section

open Set Function Filter
open scoped ContDiff Topology BigOperators
open CorrectionState MeanIncrementBounds MeanStateRegularity PhysicalResidualNaturality

/-- Points of the lifted slow plane: radius, slow point and auxiliary torus variable. -/
abbrev Point := PressureStream.Lift Plane

/-- The primary piece of each signed label on the standard region. -/
noncomputable def pieces (B N0 : ℕ) :
    CorrectionInitialization.SelectedPrimary.Label B N0 × Fin 2 →
        CorrectionInitialization.PrimaryPiece (Point × ℝ) :=
  fun l ↦ CorrectionInitialization.SelectedPrimary.piece
    CorrectionInitialization.SelectedPrimary.standardRegion l.2 l.1

/-- The residual of the fixed base, kept as the base error of every stage. -/
noncomputable def baseError (B : ℕ) : Oscillation Point :=
  SelectedBaseResidual.baseError CorrectionInitialization.SelectedPrimary.certificate
    CorrectionInitialization.SelectedPrimary.modulation
    CorrectionInitialization.SelectedPrimary.upper B

/-- The seed state: the fixed base plus the sum of the primary pieces over the active labels. -/
noncomputable def seed (B N0 : ℕ) : State Point :=
  CorrectionInitialization.bandSeed
    (CorrectionInitialization.SelectedPrimary.activeLabels
      CorrectionInitialization.SelectedPrimary.standardRegion B N0) (pieces B N0) (baseError B)

/-- The primary state: the seed with its mean pressure reconstructed in the common gauge. -/
noncomputable def primary (B N0 : ℕ) : State Point :=
  CorrectionInitialization.GaugeInitialization.primaryBands
    CorrectionInitialization.SelectedPrimary.commonGauge
    (CorrectionInitialization.SelectedPrimary.commonContext B)
    (CorrectionInitialization.SelectedPrimary.activeLabels
      CorrectionInitialization.SelectedPrimary.standardRegion B N0) (pieces B N0) (baseError B)

/-- The state after the temporal mean update (8.20) in the axial direction. -/
noncomputable def temporal (B N0 : ℕ) : State Point :=
  CorrectionInitialization.GaugeInitialization.temporalBands
    CorrectionInitialization.SelectedPrimary.commonGauge CorrectionInitialization.SelectedPrimary.h
    (CorrectionInitialization.CommonWindow.index CorrectionInitialization.SelectedPrimary.h)
    ((0,1),0) (CorrectionInitialization.SelectedPrimary.commonContext B)
    (CorrectionInitialization.SelectedPrimary.activeLabels
      CorrectionInitialization.SelectedPrimary.standardRegion B N0) (pieces B N0) (baseError B)

/-- The state after the five-equation rank correction (8.25). -/
noncomputable def ranked (B N0 : ℕ) : State Point :=
  CorrectionInitialization.GaugeInitialization.rankBands
    CorrectionInitialization.SelectedPrimary.commonGauge
    CorrectionInitialization.SelectedPrimary.rankData CorrectionInitialization.SelectedPrimary.h
    (CorrectionInitialization.CommonWindow.index CorrectionInitialization.SelectedPrimary.h)
    ((0,1),0) (CorrectionInitialization.SelectedPrimary.commonContext B)
    (CorrectionInitialization.SelectedPrimary.activeLabels
      CorrectionInitialization.SelectedPrimary.standardRegion B N0) (pieces B N0) (baseError B)

/-- The initialized state of Proposition 9.5, with pressure reconstructed after the last update. -/
noncomputable def initialized (B N0 : ℕ) : State Point :=
  CorrectionInitialization.GaugeInitialization.initializedBands
    CorrectionInitialization.SelectedPrimary.commonGauge
    CorrectionInitialization.SelectedPrimary.rankData CorrectionInitialization.SelectedPrimary.h
    (CorrectionInitialization.CommonWindow.index CorrectionInitialization.SelectedPrimary.h)
    ((0,1),0) (CorrectionInitialization.SelectedPrimary.commonContext B)
    (CorrectionInitialization.SelectedPrimary.activeLabels
      CorrectionInitialization.SelectedPrimary.standardRegion B N0) (pieces B N0) (baseError B)

/-- The common gauge is the similarity gauge with exponent `2h`, the target radial interval and the
common window index. -/
theorem commonGauge_eq_similarity :
    CorrectionInitialization.SelectedPrimary.commonGauge =
      VariableGaugeMean.similarityGauge CorrectionInitialization.SelectedPrimary.h
        (ChartScales.radialExponent CorrectionInitialization.SelectedPrimary.h)
        (PrimaryTargetBounds.leftRadius CorrectionInitialization.SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius CorrectionInitialization.SelectedPrimary.nominal)
        1 (PrimaryTargetBounds.radii_ordered CorrectionInitialization.SelectedPrimary.nominal)
        (CorrectionInitialization.CommonWindow.index
          CorrectionInitialization.SelectedPrimary.h) := by
  simp only [CorrectionInitialization.SelectedPrimary.commonGauge,
    VariableGaugeMean.similarityGauge, CommonBaseContext.reconstruction,
    MeanChartCompatibility.radialFrequency, one_mul]
  rfl

/-- At positive time, the band chart map rescales the normalized coordinates by `Q_n / Q_m`. -/
private theorem normalizedCoordinates_band (n m k : ℕ) {x : Point} (hT : 0 < x.2.1.1) :
    BaseChartJets.normalizedCoordinates CorrectionInitialization.SelectedPrimary.h
      (BaseContextAssembly.slowCoordinates
        (GaugeStateCoherence.bandChartEquiv CorrectionInitialization.SelectedPrimary.h n m k x)) =
      SlowBorelBase.scaleMap (ChartScales.Q n / ChartScales.Q m)
        (BaseChartJets.normalizedCoordinates CorrectionInitialization.SelectedPrimary.h
            (BaseContextAssembly.slowCoordinates x)) := by
  have slowCoordinates_band (n m k : ℕ) (x : Point) :
      BaseContextAssembly.slowCoordinates
        (GaugeStateCoherence.bandChartEquiv CorrectionInitialization.SelectedPrimary.h n m k x) =
        SimilarityHomogeneity.chartTransition CorrectionInitialization.SelectedPrimary.h
          (ChartScales.Q n) (ChartScales.Q m) (BaseContextAssembly.slowCoordinates x) := rfl
  rw [slowCoordinates_band, BaseChartJets.normalizedCoordinates_eq,
    BaseChartJets.normalizedCoordinates_eq,
    SimilarityHomogeneity.chartQ_transition
      CorrectionInitialization.SelectedPrimary.outgoing.data.h_pos
      CorrectionInitialization.SelectedPrimary.outgoing.data.h_lt_half
      (ChartScales.Q_pos n) (ChartScales.Q_pos m) hT,
    SimilarityHomogeneity.chartX_transition
      CorrectionInitialization.SelectedPrimary.outgoing.data.h_pos
      CorrectionInitialization.SelectedPrimary.outgoing.data.h_lt_half
      (ChartScales.Q_pos n) (ChartScales.Q_pos m) hT,
    SimilarityHomogeneity.chartEta_transition
      CorrectionInitialization.SelectedPrimary.outgoing.data.h_pos
      CorrectionInitialization.SelectedPrimary.outgoing.data.h_lt_half
      (ChartScales.Q_pos n) (ChartScales.Q_pos m) hT]
  rfl

section CommonContext

open CorrectionInitialization.SelectedPrimary GaugeStateCoherence

/-- When the window indices differ by `k`, the common gauge in band `n` agrees with the common gauge
in band `m` under the slow band map. -/
theorem commonGauge_on {V : Set Plane} (htime : ∀ s ∈ V, 0 < s.1)
    (n m k : ℕ) (hi : CorrectionInitialization.CommonWindow.index h n + k =
      CorrectionInitialization.CommonWindow.index h m) :
    GaugeOn V (bandScale n m) (bandSlowEquiv h n m).toContinuousLinearMap k
      commonGauge commonGauge n m := by
  rw [commonGauge_eq_similarity]
  exact similarityGaugeOn outgoing.data.h_pos outgoing.data.h_lt_half _ _ _ _ _ _ n m k hi htime

/-- On a positive-time slow set, the context frames of bands `n` and `m` agree under the band chart
map with the band scales. -/
private theorem context_frame_band (B : ℕ) {V : Set Plane} (htime : ∀ s ∈ V, 0 < s.1)
    (n m k : ℕ) (hi : CorrectionInitialization.CommonWindow.index h n + k =
      CorrectionInitialization.CommonWindow.index h m) :
    FrameOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv h n m k)
      (bandVelocityScale h n m) (bandScale n m)
      (HarmonicResidual.contextFrame (commonContext B) n)
      (HarmonicResidual.contextFrame (commonContext B) m) := by
  have viscosity_scale (n m : ℕ) :
      ChartScales.epsilon h n * bandScale n m =
          bandVelocityScale h n m * ChartScales.epsilon h m := by
    rw [bandScale_eq_ratioPower, bandVelocityScale_eq_ratioPower]
    exact PhysicalResidualNaturality.weight_viscosity (ChartScales.Q_pos n) (ChartScales.Q_pos m) h
  have slowTime_scalar (n m : ℕ) :
      (ChartScales.Q n / ChartScales.Q m) * ChartScales.epsilon h n =
        (bandVelocityScale h n m * bandScale n m) * ChartScales.epsilon h m := by
    have hsq : bandScale n m * bandScale n m = ChartScales.Q n / ChartScales.Q m := by
      unfold bandScale
      rw [← Real.rpow_add (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m))]
      norm_num
    calc
      _ = bandScale n m * (ChartScales.epsilon h n * bandScale n m) := by rw [← hsq]; ring
      _ = _ := by rw [viscosity_scale]; ring
  have slowTime_vector (n m k : ℕ) :
      bandChartEquiv h n m k (ChartScales.epsilon h n • ((0, ((1,0),0)) : Point)) =
        (bandVelocityScale h n m * bandScale n m) •
          (ChartScales.epsilon h m • ((0, ((1,0),0)) : Point)) := by cas
  have frame_radial (B n : ℕ) (x : Point) :
      (HarmonicResidual.contextFrame (commonContext B) n).radial x =
        PressureStream.radialVector
          (PressureStream.physicalSpeed commonGauge.radial.exponent
            (commonGauge.radial.frequency n))
          ((0 : Plane), commonGauge.radial.radialDirection) x := by
    change (1, ((0 : Plane), (0 : Plane))) +
        (commonGauge.radial.frequency n *
          RadialPullback.radialJacobian commonGauge.radial.exponent x.1) •
          (0, ((0 : Plane), commonGauge.radial.radialDirection)) =
      (1, (RadialPullback.radialJacobian commonGauge.radial.exponent x.1 *
        commonGauge.radial.frequency n) •
        ((0 : Plane), commonGauge.radial.radialDirection))
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, mul_comm]
  have hg := commonGauge_on htime n m k hi
  refine ⟨?_, ?_, ?_, fun _ _ ↦ rfl, viscosity_scale n m⟩
  · intro x _
    rw [frame_radial, frame_radial, bandChartEquiv_apply]
    apply Prod.ext
    · simp [PressureStream.radialVector]
    · change ((bandSlowEquiv h n m).toContinuousLinearMap.prodMap (TemporalMeanUpdate.coverMap k))
        (PressureStream.physicalSpeed commonGauge.radial.exponent (commonGauge.radial.frequency n)
          x.1 • ((0 : Plane), commonGauge.radial.radialDirection)) =
        bandScale n m • (PressureStream.physicalSpeed commonGauge.radial.exponent
          (commonGauge.radial.frequency m) (bandScale n m * x.1) •
            ((0 : Plane), commonGauge.radial.radialDirection))
      apply TemporalStateCoherence.physicalSpeed_vector_all (bandScale_pos n m)
      apply Prod.ext
      · simp
      · exact hg.frequency
  · intro x _
    change bandChartEquiv h n m k
      (ChartScales.epsilon h n • ((0, ((0,1),0)) : Point)) =
        bandScale n m • (ChartScales.epsilon h m • ((0, ((0,1),0)) : Point))
    apply Prod.ext
    · simp [bandChartEquiv_apply]
    · have he := TemporalStateCoherence.band_axial_transport h n m k
      simp only [bandChartEquiv_apply, Prod.smul_mk] at he ⊢
      exact he
  · intro x _
    change bandChartEquiv h n m k
      ((commonContext B).operators.fastCoefficient n • (commonContext B).operators.vT -
        ChartScales.epsilon h n • ((0, ((1,0),0)) : Point)) =
      (bandVelocityScale h n m * bandScale n m) •
        ((commonContext B).operators.fastCoefficient m • (commonContext B).operators.vT -
          ChartScales.epsilon h m • ((0, ((1,0),0)) : Point))
    rw [map_sub, smul_sub, slowTime_vector]
    congr 1
    exact TemporalStateCoherence.common_fast_transport h
      (CorrectionInitialization.CommonWindow.index h)
      _ _ (PrimaryTargetBounds.radii_ordered nominal) n m k hi

/-- On a positive-time slow set, the common context in band `n` agrees with the common context in
band `m` under the band chart map. -/
theorem context_band (B : ℕ) {V : Set Plane} (htime : ∀ s ∈ V, 0 < s.1)
    (n m k : ℕ) (hi : CorrectionInitialization.CommonWindow.index h n + k =
      CorrectionInitialization.CommonWindow.index h m) :
    ContextOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv h n m k)
      (bandVelocityScale h n m) (bandScale n m) (commonContext B) (commonContext B) n m := by
  have axialFactor_band (n m k : ℕ) {x : Point} (hT : 0 < x.2.1.1) :
      GaugeStateCoherence.bandVelocityScale CorrectionInitialization.SelectedPrimary.h n m *
          BaseChartJets.axialFactor CorrectionInitialization.SelectedPrimary.h
            (BaseContextAssembly.slowCoordinates
              (GaugeStateCoherence.bandChartEquiv CorrectionInitialization.SelectedPrimary.h n m
                k x)) =
        BaseChartJets.axialFactor CorrectionInitialization.SelectedPrimary.h
            (BaseContextAssembly.slowCoordinates x) := by
    have hr := div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)
    have hq :=
      BaseChartJets.normalizedCoordinates_q_pos
        CorrectionInitialization.SelectedPrimary.outgoing.data.h_pos
        CorrectionInitialization.SelectedPrimary.outgoing.data.h_lt_half
        (p := BaseContextAssembly.slowCoordinates x) hT
    simp only [BaseChartJets.axialFactor, normalizedCoordinates_band n m k hT,
      SlowBorelBase.scaleMap_apply, Real.mul_rpow hr.le hq.le,
      GaugeStateCoherence.bandVelocityScale]
    rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
  have scaledCoordinates_band (n m k : ℕ) {x : Point} (hT : 0 < x.2.1.1) :
      SlowBorelBase.scaleMap (ChartScales.Q m)
          (BaseChartJets.normalizedCoordinates CorrectionInitialization.SelectedPrimary.h
            (BaseContextAssembly.slowCoordinates
              (GaugeStateCoherence.bandChartEquiv CorrectionInitialization.SelectedPrimary.h n m
                k x))) =
        SlowBorelBase.scaleMap (ChartScales.Q n)
            (BaseChartJets.normalizedCoordinates CorrectionInitialization.SelectedPrimary.h
              (BaseContextAssembly.slowCoordinates x)) := by
    rw [normalizedCoordinates_band n m k hT]
    apply Prod.ext
    · change ChartScales.Q m * ((ChartScales.Q n / ChartScales.Q m) * _) = ChartScales.Q n * _
      field_simp [(ChartScales.Q_pos m).ne']
    · rfl
  have physicalPoint_band (x : Point) :
      BaseContextAssembly.physicalPoint h m (bandChartEquiv h n m k x) =
        BaseContextAssembly.physicalPoint h n x := by
    rw [← SelectedBaseResidual.physicalPoint_zero_angle,
      ← SelectedBaseResidual.physicalPoint_zero_angle,
      SelectedBaseResidual.physicalPoint_bandChart]
  have hstress (x : Point) :
      BaseContextAssembly.virtualStress certificate modulation upper B n x =
        (bandVelocityScale h n m * bandVelocityScale h n m) •
          BaseContextAssembly.virtualStress certificate modulation upper B m
              (bandChartEquiv h n m k x) := by
    by_cases hR : 0 < x.1
    · have hR' : 0 < (bandChartEquiv h n m k x).1 := mul_pos (bandScale_pos n m) hR
      rw [BaseContextAssembly.virtualStress_eq_raw _ _ _ _ _ hR,
        BaseContextAssembly.virtualStress_eq_raw _ _ _ _ _ hR']
      simp only [BaseContextAssembly.rawStress, physicalPoint_band, smul_smul,
        SelectedPrimaryCoherence.band_pressure_cancel]
    · have hR' : (bandChartEquiv h n m k x).1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (bandScale_pos n m).le (le_of_not_gt hR)
      rw [BaseContextAssembly.virtualStress_eq_zero _ _ _ _ _ (le_of_not_gt hR),
        BaseContextAssembly.virtualStress_eq_zero _ _ _ _ _ hR', smul_zero]
  refine ⟨context_frame_band B htime n m k hi, ⟨fun x _ ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
    fun x _ ↦ congrArg Prod.fst (hstress x), fun x _ ↦ congrArg Prod.snd (hstress x)⟩
  · change ChartScales.Q n ^ CoordinateAlgebra.A h * _ =
      bandVelocityScale h n m * (ChartScales.Q m ^ CoordinateAlgebra.A h * _)
    rw [physicalPoint_band, ← mul_assoc, mul_comm (bandVelocityScale h n m)]
    simp only [bandVelocityScale, ChartScales.Q_rpow_mul_div_rpow]
  · have hT := htime _ hx
    change x.1 * BaseChartJets.frequency _ _ _ _ _ _ = bandVelocityScale h n m *
      ((bandChartEquiv h n m k x).1 * BaseChartJets.frequency _ _ _ _ _ _)
    simp only [BaseChartJets.frequency, BaseChartJets.frequencyFactor]
    rw [scaledCoordinates_band n m k hT]
    by_cases hR : x.1 = 0
    · simp only [bandChartEquiv_apply, hR, mul_zero, zero_mul,
        BaseContextAssembly.slowCoordinates_apply, div_zero]
    · have hR' : (bandChartEquiv h n m k x).1 ≠ 0 := mul_ne_zero (bandScale_pos n m).ne' hR
      change x.1 * (_ / x.1 * _) = _ * ((bandChartEquiv h n m k x).1 *
        (_ / (bandChartEquiv h n m k x).1 * _))
      have cancel (R F A : ℝ) (hR : R ≠ 0) : R * (F / R * A) = F * A := by field_simp
      rw [cancel _ _ _ hR, cancel _ _ _ hR', ← mul_assoc, axialFactor_band n m k hT]
  · change BaseChartJets.axial _ _ _ _ _ = bandVelocityScale h n m * BaseChartJets.axial _ _ _ _ _
    simp only [BaseChartJets.axial]
    rw [scaledCoordinates_band n m k (htime _ hx), ← mul_assoc, axialFactor_band n m k (htime _ hx)]

end CommonContext

section PrimitiveStages

open CorrectionInitialization.SelectedPrimary GaugeStateCoherence

/-- Primitive regularity of the seed passes to the primary state. -/
private theorem primary_primitive_of_seed (B N0 : ℕ)
    (H : PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) (seed B N0)) :
    PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) (primary B N0) :=
  ⟨H.operators, H.base, H.mean, H.covariance, H.virtualTheta, H.virtualAxial⟩

/-- Primitive regularity of the seed passes to the temporal state. -/
private theorem temporal_primitive_of_seed (B N0 : ℕ)
    (H : PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) (seed B N0)) :
    PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) (temporal B N0) :=
  MeanStageRegularity.temporalStage_primitive (primary_primitive_of_seed B N0 H)
    (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le)
    commonGauge_length rfl h (CorrectionInitialization.CommonWindow.index h) ((0,1),0)

/-- Primitive regularity of a state gives the geometry needed by the rank correction. -/
theorem rank_geometry_of_primitive (B : ℕ) (u : State Point)
    (H : PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) u) :
    LocalRankDefect.RankGeometry commonGauge rankData standardRegion.carrier (commonContext B) u :=
  rank_geometry standardRegion B u (MeanStageRegularity.debt_smooth H
    (PrimaryTargetBounds.leftRadius_pos nominal) (PrimaryTargetBounds.radii_ordered nominal))

/-- Primitive regularity of the seed passes to the ranked state. -/
private theorem ranked_primitive_of_seed (B N0 : ℕ)
    (H : PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) (seed B N0)) :
    PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) (ranked B N0) :=
  MeanStageRegularity.rankStage_primitive (temporal_primitive_of_seed B N0 H)
    (rank_geometry_of_primitive B (temporal B N0) (temporal_primitive_of_seed B N0 H))
    commonGauge_length ((0,1),0)

/-- Reconstructing the pressure of the initialized state does not change it. -/
theorem initialized_reconstructed (B N0 : ℕ) :
    VariableGaugeMean.reconstructState commonGauge (commonContext B) (initialized B N0) =
      initialized B N0 := rfl

/-- Primitive regularity of a state gives regularity of its defects in each band. -/
theorem debtRegular_of_primitive (B : ℕ) (u : State Point)
    (H : PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) u)
    (n : ℕ) : RankStateCoherence.DebtRegular standardRegion.carrier (commonContext B) u n := by
  have hr := H.source (PrimaryTargetBounds.leftRadius_pos nominal)
    (PrimaryTargetBounds.radii_ordered nominal)
  have ht := (H.angular_flux (PrimaryTargetBounds.leftRadius_pos nominal)
    (PrimaryTargetBounds.radii_ordered nominal)).axial
  have hz := (H.axial_flux (PrimaryTargetBounds.leftRadius_pos nominal)
    (PrimaryTargetBounds.radii_ordered nominal)).axial
  exact ⟨hr.smooth n, ht.smooth n, hz.smooth n, hr.periodic n, ht.periodic n, hz.periodic n⟩

end PrimitiveStages

section TransportStages

open CorrectionInitialization.SelectedPrimary GaugeStateCoherence

variable (B N0 n m k : ℕ)
    (hi : CorrectionInitialization.CommonWindow.index h n + k =
      CorrectionInitialization.CommonWindow.index h m)
    {V : Set Plane} (hV : IsOpen V) (hsub : V ⊆ standardRegion.carrier)
    (hmap : MapsTo (bandSlowEquiv h n m) V standardRegion.carrier)
    (HP : PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) (seed B N0))
    (HS : StateOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv h n m k)
      (bandVelocityScale h n m) (bandScale n m) (seed B N0) (seed B N0) n m)

include hi hV hsub hmap HP HS

/-- If the seed is coherent between bands `n` and `m`, so is the primary state. -/
theorem primary_band_of_seed :
    StateOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv h n m k)
      (bandVelocityScale h n m) (bandScale n m) (primary B N0) (primary B N0) n m := by
  have ht : ∀ s ∈ V, 0 < s.1 := fun s hs ↦ standardRegion.time_pos s (hsub hs)
  have hr := HP.source (PrimaryTargetBounds.leftRadius_pos nominal)
    (PrimaryTargetBounds.radii_ordered nominal)
  exact reconstructState_on (bandScale_pos n m) (bandSlowEquiv h n m) k
    hV standardRegion.isOpen hmap commonGauge commonGauge (commonContext B) (commonContext B)
    (seed B N0) (seed B N0) n m (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) (commonGauge_on ht n m k hi)
    HS (context_band B ht n m k hi) (hr.smooth m) (hr.periodic m) (hr.supported m)

/-- If the seed is coherent between bands `n` and `m`, so is the temporal state. -/
theorem temporal_band_of_seed :
    StateOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv h n m k)
      (bandVelocityScale h n m) (bandScale n m) (temporal B N0) (temporal B N0) n m := by
  have ht : ∀ s ∈ V, 0 < s.1 := fun s hs ↦ standardRegion.time_pos s (hsub hs)
  have hP := primary_primitive_of_seed B N0 HP
  have hθ := hP.theta (PrimaryTargetBounds.leftRadius_pos nominal)
    (PrimaryTargetBounds.radii_ordered nominal)
  have hz := hP.axial_reconstructed (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) commonGauge_length rfl
  have hpost := (temporal_primitive_of_seed B N0 HP).source
    (PrimaryTargetBounds.leftRadius_pos nominal) (PrimaryTargetBounds.radii_ordered nominal)
  exact TemporalStateCoherence.temporalStage_on (bandScale_pos n m) (bandSlowEquiv h n m) k
    hV standardRegion.isOpen hmap commonGauge commonGauge (commonContext B) (commonContext B)
    (primary B N0) (primary B N0) h (CorrectionInitialization.CommonWindow.index h)
    (CorrectionInitialization.CommonWindow.index h) n m (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) (commonGauge_on ht n m k hi)
    (primary_band_of_seed B N0 n m k hi hV hsub hmap HP HS) (context_band B ht n m k hi)
    (TemporalStateCoherence.clock_band_transport h n m _ _ k hi)
    (hz.smooth m) (hz.periodic m) (hz.supported m) ((0,1),0) ((0,1),0)
    (TemporalStateCoherence.band_axial_transport h n m k) (hθ.smooth m) (hθ.periodic m)
    (TemporalStateCoherence.common_fast_transport h (CorrectionInitialization.CommonWindow.index h)
      _ _ (PrimaryTargetBounds.radii_ordered nominal) n m k hi)
    (hpost.smooth m) (hpost.periodic m) (hpost.supported m)

/-- If the seed is coherent between bands `n` and `m`, so is the ranked state. -/
private theorem ranked_band_of_seed :
    StateOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv h n m k)
      (bandVelocityScale h n m) (bandScale n m) (ranked B N0) (ranked B N0) n m := by
  have ht : ∀ s ∈ V, 0 < s.1 := fun s hs ↦ standardRegion.time_pos s (hsub hs)
  have hT := temporal_primitive_of_seed B N0 HP
  have hpost := (ranked_primitive_of_seed B N0 HP).source
    (PrimaryTargetBounds.leftRadius_pos nominal) (PrimaryTargetBounds.radii_ordered nominal)
  exact RankStateCoherence.rankStageState_on (bandScale_pos n m)
    (Real.rpow_pos_of_pos (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)) _).ne'
    (bandSlowEquiv h n m) k hV standardRegion.isOpen hmap
    (temporal_band_of_seed B N0 n m k hi hV hsub hmap HP HS) (context_band B ht n m k hi)
    (debtRegular_of_primitive B (temporal B N0) hT m)
    (RankStateCoherence.normalized_rank_on outgoing.data.h_pos outgoing.data.h_lt_half
      rankAmplitude outgoing.data.core.lam rankInner rankOuter n m ht)
    (commonGauge_on ht n m k hi) (rank_geometry_of_primitive B (temporal B N0) hT)
    ((0,1),0) ((0,1),0) (TemporalStateCoherence.band_axial_transport h n m k)
    (hpost.smooth m) (hpost.periodic m) (hpost.supported m)

/-- If the seed is coherent between bands `n` and `m`, so is the initialized state. -/
private theorem initialized_band_of_seed :
    StateOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv h n m k)
      (bandVelocityScale h n m) (bandScale n m) (initialized B N0) (initialized B N0) n m := by
  have ht : ∀ s ∈ V, 0 < s.1 := fun s hs ↦ standardRegion.time_pos s (hsub hs)
  have hR := ranked_band_of_seed B N0 n m k hi hV hsub hmap HP HS
  have hpost := (ranked_primitive_of_seed B N0 HP).source
    (PrimaryTargetBounds.leftRadius_pos nominal) (PrimaryTargetBounds.radii_ordered nominal)
  have halias := pressureAliasState_on (bandScale_pos n m) (bandSlowEquiv h n m) k
    hV standardRegion.isOpen hmap commonGauge commonGauge (commonContext B) (commonContext B)
    (ranked B N0) (ranked B N0) n m (PrimaryTargetBounds.leftRadius_pos nominal)
    (ChartScales.radialExponent_pos h outgoing.data.h_pos.le) (commonGauge_on ht n m k hi)
    hR (context_band B ht n m k hi) (hpost.smooth m) (hpost.periodic m) (hpost.supported m)
  refine ⟨hR.mean, hR.pressure, hR.oscillation, hR.oscillatoryPressure, hR.baseError,
    hR.gaussian, ?_⟩
  intro x hx θ i
  change (ranked B N0).errors.aliasError n (x,θ) i +
    VariableGaugeMean.pressureAliasState commonGauge (commonContext B) (ranked B N0) n (x,θ) i =
      (bandVelocityScale h n m * bandVelocityScale h n m * bandScale n m) *
        ((ranked B N0).errors.aliasError m (bandChartEquiv h n m k x,θ) i +
          VariableGaugeMean.pressureAliasState commonGauge (commonContext B) (ranked B N0) m
            (bandChartEquiv h n m k x,θ) i)
  rw [hR.aliasError x hx θ i, halias x hx θ i, mul_add]
  rfl

end TransportStages

section SeedRegularity

open CorrectionInitialization.SelectedPrimary GaugeStateCoherence

/-- The base fields of the common context are regular on the standard region carrier. -/
theorem common_base_data (B : ℕ) :
    BaseData standardRegion.carrier (commonContext B).base := by
  have hh := CommonBaseContext.context_isSlow certificate modulation upper B
    standardRegion.carrier (CorrectionInitialization.CommonWindow.index h)
  refine ⟨CommonBaseContext.context_base_smooth certificate modulation upper B
    standardRegion (CorrectionInitialization.CommonWindow.index h), ?_, ?_, ?_⟩
  · exact fun n R _ s hs Y k ↦ (hh.1 n R s hs _).trans (hh.1 n R s hs Y).symm
  · exact fun n R _ s hs Y k ↦ (hh.2.1 n R s hs _).trans (hh.2.1 n R s hs Y).symm
  · exact fun n R _ s hs Y k ↦ (hh.2.2 n R s hs _).trans (hh.2.2 n R s hs Y).symm

/-- The oscillating seed velocity is smooth in all variables on the slow domain. -/
theorem seed_smooth (B N0 : ℕ) :
    WaveStateRegularity.AngularSmooth (PhysicalMeanDomain.slowDomain standardRegion.carrier)
      (seed B N0).oscillation := by
  intro n i
  apply ContDiffOn.sum
  intro l _
  exact (contDiffOn_pi.mp
    (SelectedPrimaryCoherence.piece_velocity_smooth standardRegion l.2 l.1 n) i).mono
    (fun x hx ↦ standardRegion.time_pos _ hx.1)

/-- The oscillating seed velocity is supported in the gauge window of the standard region. -/
theorem seed_support (B N0 : ℕ) :
    WaveStateRegularity.WaveSupport standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (seed B N0).oscillation := by
  change WaveStateRegularity.WaveSupport standardRegion
    (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal)
    (LabelSumBounds.fieldSum (activeLabels standardRegion B N0)
      (fun l ↦ (piece standardRegion l.2 l.1).velocity))
  refine WaveStateRegularity.fieldSum_support
    (labels := activeLabels standardRegion B N0)
    (u := fun l : Label B N0 × Fin 2 ↦ (piece standardRegion l.2 l.1).velocity) ?_
  intro n l _ θ i x hx hn
  exact SelectedPrimaryCoherence.piece_velocity_support standardRegion l.2 l.1 n
    (x := (x, θ)) (standardRegion.time_pos _ hx) (fun hz ↦ hn (congrFun hz i))

/-- Each seed covariance entry is gauge regular on the standard region. -/
theorem seed_covariance_regular (B N0 : ℕ) (i j : Fin 3) :
    GaugeDebtIncrement.Regular standardRegion commonGauge.radial.inner commonGauge.radial.outer
      ((seed B N0).covariance i j) :=
  WaveStateRegularity.bilinearCovariance_regular standardRegion (seed_smooth B N0)
    (seed_smooth B N0) (seed_support B N0) i j

/-- For an active label in band `n`, the common window index of `n` is at most the native index of
the label's cell band. -/
private theorem active_index_le {B N0 n : ℕ} {l : Label B N0 × Fin 2}
    (hl : l ∈ activeLabels standardRegion B N0 n) :
    CorrectionInitialization.CommonWindow.index h n ≤
      ChartScales.nativeIndex h (BaseChartJets.cellBand l.1) := by
  have hm := (mem_activeLabels standardRegion n l.1 l.2).mp hl
  obtain ⟨m, hm, hgrid⟩ := Finset.mem_biUnion.mp hm
  obtain ⟨g, _, he⟩ := Finset.mem_image.mp hgrid
  apply CorrectionInitialization.CommonWindow.index_le
  have he' := congrArg Prod.fst he
  change m = BaseChartJets.cellBand l.1 at he'
  exact he' ▸ hm

end SeedRegularity

section IndividualBlocks

open CorrectionInitialization CorrectionInitialization.SelectedPrimary GaugeStateCoherence

variable {B N0 : ℕ}

/-- The phase of a primary piece on the slice `θ = 0`. -/
noncomputable def phase (l : Label B N0 × Fin 2) (n : ℕ) (x : Point) : ℝ :=
  (pieces B N0 l).coefficients.phase n (x, 0)

/-- The angular mode of a primary label, independent of the band. -/
noncomputable def angularMode (l : Label B N0 × Fin 2) (_n : ℕ) : ℤ :=
  PrimaryGeometryAssembly.angularMode certificate modulation (choice B N0).prepared l.2 l.1

/-- The harmonic block of the exact-curl velocity and pressure of a primary piece. -/
noncomputable def primaryBlock (l : Label B N0 × Fin 2) : HarmonicBlock Point :=
  (pieces B N0 l).harmonicBlock (phase l) (angularMode l)

/-- The harmonic block of the retained Gaussian error of a primary piece. -/
noncomputable def gaussianBlock (l : Label B N0 × Fin 2) : HarmonicBlock Point :=
  (pieces B N0 l).excludedBlock (phase l) (angularMode l)

/-- The angular mode of every primary label is nonzero. -/
theorem angularMode_ne_zero (l : Label B N0 × Fin 2) (n : ℕ) : angularMode l n ≠ 0 :=
  PrimaryGeometryAssembly.angularMode_ne_zero certificate modulation (choice B N0).prepared l.2 l.1

/-- The full phase of a primary piece splits as `k φ(x) + m θ`: the frequency times the phase on `θ
= 0` plus the angular mode times the angle. -/
theorem phase_split (l : Label B N0 × Fin 2) (n : ℕ) (x : Point) (θ : ℝ) :
    (pieces B N0 l).coefficients.frequency n * (pieces B N0 l).coefficients.phase n (x, θ) =
      (pieces B N0 l).coefficients.frequency n * phase l n x + (angularMode l n : ℝ) * θ := by
  change (chartCoefficients l.2 l.1).frequency n * (chartCoefficients l.2 l.1).phase n (x, θ) =
    (chartCoefficients l.2 l.1).frequency n * (chartCoefficients l.2 l.1).phase n (x, 0) + _
  rw [chartCoefficients_phase, chartCoefficients_phase]
  simp only [CorrectionInitialization.SelectedPrimary.absolutePhase, angularMode, mul_zero,
    zero_add]
  ring

/-- The exact-curl amplitude does not depend on the angle. -/
theorem exact_amplitude_angle (l : Label B N0 × Fin 2) :
    ErrorHarmonics.AngleIndependent (pieces B N0 l).exactCoefficients.amplitude :=
  fun n x θ ↦ CopyAngularInvariance.invariant_eq_zeroSlice
    ((chartCoefficients_angular l.2 l.1).corrected_amplitude
      (BaseContextAssembly.nativeStrip nominal standardRegion) (commonContext B) n) x θ

/-- The exact-curl pressure coefficient does not depend on the angle. -/
theorem exact_pressure_angle (l : Label B N0 × Fin 2) :
    ErrorHarmonics.AngleIndependent (pieces B N0 l).exactCoefficients.pressure :=
  fun n x θ ↦ CopyAngularInvariance.invariant_eq_zeroSlice
    ((chartCoefficients_angular l.2 l.1).corrected_pressure
      (BaseContextAssembly.nativeStrip nominal standardRegion) (commonContext B) n) x θ

/-- The primary block synthesizes the velocity and pressure of the primary piece. -/
theorem primaryBlock_represents (l : Label B N0 × Fin 2) :
    (primaryBlock l).oscillation = (pieces B N0 l).velocity ∧
      (primaryBlock l).oscillatoryPressure = (pieces B N0 l).pressure :=
  (pieces B N0 l).harmonicBlock_represents (phase l) (angularMode l)
    (exact_amplitude_angle l) (exact_pressure_angle l) (phase_split l)

/-- The Gaussian block synthesizes the retained Gaussian error of the primary piece. -/
theorem gaussianBlock_represents (l : Label B N0 × Fin 2) :
    (gaussianBlock l).oscillation = (pieces B N0 l).excluded :=
  (pieces B N0 l).excludedBlock_represents (phase l) (angularMode l)
    (fun n ↦ (periodicGaussian_smooth l.2 l.1).comp
      ((toAbsolute_smooth n).snd.comp contDiff_fst))
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (phase_split l)

/-- When the window indices differ by `k`, the frequency times phase of a primary block in band `n`
equals the frequency times phase in band `m` at the band chart image. Exact carrier equality comes
from the inverse-cover chart map; torus periodicity, when needed, uses `active_index_le`. -/
theorem block_phase_band (l : Label B N0 × Fin 2) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x : Point) :
    (primaryBlock l).frequency n * (primaryBlock l).phase n x =
      (primaryBlock l).frequency m * (primaryBlock l).phase m (bandChartEquiv h n m k x) := by
  change (chartCoefficients l.2 l.1).frequency n * (chartCoefficients l.2 l.1).phase n (x, 0) =
    (chartCoefficients l.2 l.1).frequency m * (chartCoefficients l.2 l.1).phase m
      (bandChartEquiv h n m k x, 0)
  rw [chartCoefficients_phase, chartCoefficients_phase,
    SelectedPrimaryCoherence.toAbsolute_bandChart n m k hi]

/-- The primary and Gaussian blocks are coherent between bands `n` and `m` under the band chart
map. -/
theorem blockFields_band (l : Label B N0 × Fin 2) (U : Set Point) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) :
    BlockFieldsOn U (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m)
      (primaryBlock l) (primaryBlock l) (gaussianBlock l).velocity 0
      (gaussianBlock l).velocity 0 n m := by
  refine ⟨fun x _ ↦ block_phase_band l n m k hi x, rfl, angularMode_ne_zero l n, ?_, ?_, ?_, ?_⟩
  · intro x _ θ i
    rw [(primaryBlock_represents l).1]
    exact congrFun
      (SelectedPrimaryCoherence.piece_velocity_band standardRegion l.2 l.1 n m k hi (x, θ)) i
  · intro x _ θ
    rw [(primaryBlock_represents l).2]
    exact SelectedPrimaryCoherence.piece_pressure_band standardRegion l.2 l.1 n m k hi (x, θ)
  · intro x _ θ i
    change (gaussianBlock l).oscillation n (x, θ) i =
      _ * (gaussianBlock l).oscillation m (bandChartEquiv h n m k x, θ) i
    rw [gaussianBlock_represents]
    exact congrFun
      (SelectedPrimaryCoherence.piece_excluded_band standardRegion l.2 l.1 n m k hi (x, θ)) i
  · intro x _ θ i
    simp [HarmonicFields.field]

end IndividualBlocks

section Seed

open CorrectionInitialization.SelectedPrimary GaugeStateCoherence

/-- The oscillating seed velocity is periodic in the auxiliary torus variable. -/
theorem seed_velocity_periodic (B N0 n : ℕ) (R : ℝ) (s : Plane) (θ : ℝ) :
    FourierAlias.TorusPeriodic (fun Y ↦ (seed B N0).oscillation n ((R, (s, Y)), θ)) := by
  intro Y k
  funext i
  apply Finset.sum_congr rfl
  intro l hl
  have he := congrFun (SelectedPrimaryCoherence.piece_velocity_periodic standardRegion l.2 l.1 n
    (active_index_le hl) k ((R, (s, Y)), θ)) i
  simp only [SelectedPrimaryCoherence.chartDeck, TorusAverages.latticePoint,
    Prod.add_def, add_zero] at he
  exact he

/-- The angular average of the product of two torus-periodic fields is torus periodic. -/
private theorem bilinearCovariance_periodic {U : Set Plane} {u v : Oscillation Point}
    (hu : ∀ n θ i, PhysicalMeanDomain.PeriodicOn U (fun x ↦ u n (x, θ) i))
    (hv : ∀ n θ i, PhysicalMeanDomain.PeriodicOn U (fun x ↦ v n (x, θ) i))
    (i j : Fin 3) : Periodic U (bilinearCovariance u v i j) := by
  intro n R s hs Y k
  change (∫ θ in (0 : ℝ)..2 * Real.pi,
    u n ((R, (s, Y + ((k.1 : ℝ), (k.2 : ℝ)))), θ) i *
      v n ((R, (s, Y + ((k.1 : ℝ), (k.2 : ℝ)))), θ) j) / (2 * Real.pi) =
    (∫ θ in (0 : ℝ)..2 * Real.pi, u n ((R, (s, Y)), θ) i *
      v n ((R, (s, Y)), θ) j) / (2 * Real.pi)
  apply congrArg (fun a : ℝ ↦ a / (2 * Real.pi))
  apply intervalIntegral.integral_congr
  exact fun θ _ ↦ congrArg₂ (· * ·) (hu n θ i R s hs Y k) (hv n θ j R s hs Y k)

/-- Each seed covariance entry is torus periodic on the standard region. -/
theorem seed_covariance_periodic (B N0 : ℕ) (i j : Fin 3) :
    Periodic standardRegion.carrier ((seed B N0).covariance i j) := by
  have hu : ∀ n θ i, PhysicalMeanDomain.PeriodicOn standardRegion.carrier
      (fun x ↦ (seed B N0).oscillation n (x, θ) i) :=
    fun n θ i R s _ Y k ↦ congrFun (seed_velocity_periodic B N0 n R s θ Y k) i
  exact bilinearCovariance_periodic hu hu i j

/-- The seed has primitive regularity on the standard region. -/
theorem seed_primitive (B N0 : ℕ) :
    PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) (seed B N0) := by
  have supportedGauge_of_movingSupport {coord a b : ℝ}
      {U : LocalSignedRequest.SlowRegion coord} {f : Point → ℝ}
      (hf : LocalSignedRequest.MovingSupport a b coord U.carrier f) :
      VariableGaugeMean.SupportedGauge a b (VariableGaugeMean.qLength coord) U.carrier f := by
    intro x hx hn
    have he := hf x hx hn
    have hq := VariableGaugeMean.qLength_pos U.coord_pos U.coord_lt_one (U.time_pos _ hx)
    change x.1 / VariableGaugeMean.qLength coord x.2.1 ∈ Icc a b at he
    exact ⟨by simpa only [mul_comm] using (le_div_iff₀ hq).mp he.1,
      by simpa only [mul_comm] using (div_le_iff₀ hq).mp he.2⟩
  have common_virtual_moving (B : ℕ) :
      GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
        commonGauge.radial.outer
        (commonContext B).virtualTheta ∧
      GaugeMomentBalances.MovingField standardRegion commonGauge.radial.inner
        commonGauge.radial.outer
        (commonContext B).virtualAxial := by
    have hh := CommonBaseContext.context_stress_properties certificate modulation upper B
      standardRegion (CorrectionInitialization.CommonWindow.index h)
    exact ⟨⟨fun n ↦ (hh n).1.fst, fun n ↦ supportedGauge_of_movingSupport (hh n).2.2.2.1,
        fun n ↦ (hh n).2.1⟩,
      ⟨fun n ↦ (hh n).1.snd, fun n ↦ supportedGauge_of_movingSupport (hh n).2.2.2.2,
        fun n ↦ (hh n).2.2.1⟩⟩
  have common_operator_data (B : ℕ) :
      OperatorData standardRegion.carrier (commonContext B).operators := by
    refine ⟨CommonBaseContext.context_operators_local certificate modulation upper B
      standardRegion.carrier (CorrectionInitialization.CommonWindow.index h), ?_⟩
    intro n R _ s _ Y k
    rfl
  refine ⟨common_operator_data B, common_base_data B, ?_, ?_,
    (common_virtual_moving B).1, (common_virtual_moving B).2⟩
  · exact ⟨MovingField.zero, MovingField.zero, MovingField.zero⟩
  · intro i j
    exact MovingField.of_regular (seed_covariance_regular B N0 i j)
      (seed_covariance_periodic B N0 i j)

/-- The seed is coherent between bands `n` and `m` on every slow set mapped into the standard
region. -/
theorem seed_band (B N0 n m k : ℕ)
    (hi : CorrectionInitialization.CommonWindow.index h n + k =
      CorrectionInitialization.CommonWindow.index h m)
    {V : Set Plane} (hsub : V ⊆ standardRegion.carrier)
    (hmap : MapsTo (bandSlowEquiv h n m) V standardRegion.carrier) :
    StateOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv h n m k)
      (bandVelocityScale h n m) (bandScale n m) (seed B N0) (seed B N0) n m := by
  have sum_eq_mul_sum_of_support {ι : Type} [DecidableEq ι]
      (s t : Finset ι) (f g : ι → ℝ) (a : ℝ)
      (hf : ∀ i, i ∉ s → f i = 0) (hg : ∀ i, i ∉ t → g i = 0)
      (he : ∀ i, f i = a * g i) :
      ∑ i ∈ s, f i = a * ∑ i ∈ t, g i := by
    have hs : ∑ i ∈ s, f i = ∑ i ∈ s ∪ t, f i :=
      Finset.sum_subset Finset.subset_union_left (fun i _ hi ↦ hf i hi)
    have ht : ∑ i ∈ t, g i = ∑ i ∈ s ∪ t, g i :=
      Finset.sum_subset Finset.subset_union_right (fun i _ hi ↦ hg i hi)
    rw [hs, ht, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ he i)
  classical
  have hb := SelectedBaseResidual.errorState_band certificate modulation upper B
    (PhysicalMeanDomain.slowDomain V) n m k
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hb.baseError, ?_, ?_⟩
  · intro x _; simp [seed, CorrectionInitialization.bandSeed]
  · intro x _; simp [seed, CorrectionInitialization.bandSeed]
  · intro x _; simp [seed, CorrectionInitialization.bandSeed]
  · intro x _; simp [seed, CorrectionInitialization.bandSeed]
  · intro x hx θ i
    apply sum_eq_mul_sum_of_support
    · intro l hl
      exact congrFun (SelectedPrimaryCovariance.piece_velocity_inactive l n (hsub hx) θ hl) i
    · intro l hl
      exact congrFun (SelectedPrimaryCovariance.piece_velocity_inactive l m (hmap hx) θ hl) i
    · intro l
      exact congrFun
        (SelectedPrimaryCoherence.piece_velocity_band standardRegion l.2 l.1 n m k hi (x, θ)) i
  · intro x hx θ
    apply sum_eq_mul_sum_of_support
    · exact fun l hl ↦ SelectedPrimaryCovariance.piece_pressure_inactive l n (hsub hx) θ hl
    · exact fun l hl ↦ SelectedPrimaryCovariance.piece_pressure_inactive l m (hmap hx) θ hl
    · intro l
      exact SelectedPrimaryCoherence.piece_pressure_band standardRegion l.2 l.1 n m k hi (x, θ)
  · intro x hx θ i
    apply sum_eq_mul_sum_of_support
    · intro l hl
      exact congrFun (SelectedPrimaryCovariance.piece_excluded_inactive l n (hsub hx) θ hl) i
    · intro l hl
      exact congrFun (SelectedPrimaryCovariance.piece_excluded_inactive l m (hmap hx) θ hl) i
    · intro l
      exact congrFun
        (SelectedPrimaryCoherence.piece_excluded_band standardRegion l.2 l.1 n m k hi (x, θ)) i
  · intro x _ θ i
    simp [seed, CorrectionInitialization.bandSeed]

end Seed

section FinalState

open CorrectionInitialization.SelectedPrimary GaugeStateCoherence

/-- The primary state has primitive regularity. -/
theorem primary_primitive (B N0 : ℕ) :
    PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) (primary B N0) :=
  primary_primitive_of_seed B N0 (seed_primitive B N0)

/-- The temporal state has primitive regularity. -/
theorem temporal_primitive (B N0 : ℕ) :
    PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) (temporal B N0) :=
  temporal_primitive_of_seed B N0 (seed_primitive B N0)

/-- The ranked state has primitive regularity. -/
theorem ranked_primitive (B N0 : ℕ) :
    PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) (ranked B N0) :=
  ranked_primitive_of_seed B N0 (seed_primitive B N0)

/-- The initialized state has primitive regularity. -/
theorem initialized_primitive (B N0 : ℕ) :
    PrimitiveData standardRegion commonGauge.radial.inner commonGauge.radial.outer
      (commonContext B) (initialized B N0) :=
  have hh := ranked_primitive B N0
  ⟨hh.operators, hh.base, hh.mean, hh.covariance, hh.virtualTheta, hh.virtualAxial⟩

/-- The alias error of the initialized state is the temporal alias of the primary state plus the
reconstructed-pressure alias of the ranked state. -/
theorem initialized_aliases (B N0 : ℕ) :
    (initialized B N0).errors.aliasError =
      VariableGaugeMean.temporalAliasState commonGauge h
        (CorrectionInitialization.CommonWindow.index h)
        (commonContext B) (primary B N0) +
      VariableGaugeMean.pressureAliasState commonGauge (commonContext B) (ranked B N0) :=
  (CorrectionInitialization.GaugeInitialization.initializedBands_error_components commonGauge
    rankData h (CorrectionInitialization.CommonWindow.index h) ((0,1),0) (commonContext B)
    (activeLabels standardRegion B N0) (pieces B N0) (baseError B)).2.2

/-- The initialized state is coherent between bands `n` and `m` on every open slow set mapped into
the standard region, over full radial, angular and auxiliary fibers. -/
private theorem initialized_band (B N0 n m k : ℕ)
    (hi : CorrectionInitialization.CommonWindow.index h n + k =
      CorrectionInitialization.CommonWindow.index h m)
    {V : Set Plane} (hV : IsOpen V) (hsub : V ⊆ standardRegion.carrier)
    (hmap : MapsTo (bandSlowEquiv h n m) V standardRegion.carrier) :
    StateOn (PhysicalMeanDomain.slowDomain V) (bandChartEquiv h n m k)
      (bandVelocityScale h n m) (bandScale n m) (initialized B N0) (initialized B N0) n m :=
  initialized_band_of_seed B N0 n m k hi hV hsub hmap (seed_primitive B N0)
    (seed_band B N0 n m k hi hsub hmap)

/-- The overlap of bands `n` and `m`: points of the standard region carrier whose slow band image
also lies in it. -/
noncomputable def overlap (n m : ℕ) : Set Plane :=
  standardRegion.carrier ∩ (bandSlowEquiv h n m) ⁻¹' standardRegion.carrier

/-- The band overlap is open. -/
theorem overlap_open (n m : ℕ) : IsOpen (overlap n m) :=
  standardRegion.isOpen.inter (standardRegion.isOpen.preimage (bandSlowEquiv h n m).continuous)

/-- The initialized state is coherent between bands `n` and `m` on their overlap. -/
theorem initialized_on_overlap (B N0 n m k : ℕ)
    (hi : CorrectionInitialization.CommonWindow.index h n + k =
      CorrectionInitialization.CommonWindow.index h m) :
    StateOn (PhysicalMeanDomain.slowDomain (overlap n m)) (bandChartEquiv h n m k)
      (bandVelocityScale h n m) (bandScale n m) (initialized B N0) (initialized B N0) n m :=
  initialized_band B N0 n m k hi (overlap_open n m) inter_subset_left (fun _ hx ↦ hx.2)

/-- On the band overlap, the alias error in band `n` is `λ² s` times the alias error in band `m` at
the band chart image. -/
theorem initialized_alias_band (B N0 n m k : ℕ)
    (hi : CorrectionInitialization.CommonWindow.index h n + k =
      CorrectionInitialization.CommonWindow.index h m)
    {x : Point} (hx : x.2.1 ∈ overlap n m) (θ : ℝ) (i : Fin 3) :
    (initialized B N0).errors.aliasError n (x, θ) i =
      (bandVelocityScale h n m * bandVelocityScale h n m * bandScale n m) *
        (initialized B N0).errors.aliasError m (bandChartEquiv h n m k x, θ) i :=
  (initialized_on_overlap B N0 n m k hi).aliasError x hx θ i

end FinalState

end

end NavierStokes.SelectedInitialCoherence
