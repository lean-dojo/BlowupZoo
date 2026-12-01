/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Particular.Coherence.StageControls
import NavierStokes.Original.Actual.Signed.Native.Dynamics
import NavierStokes.Iteration.Localization.ClosedCellIdentities
import NavierStokes.Iteration.Cycle.State.ModeSolenoidalReindex
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Frame matching for the particular correction

Step (i) of Proposition 9.6 of the paper needs the native copy data of the particular correction
to match the primary frame of Lemma 7.1. Through `referencePoint`, the native tangent, damping,
action and normal of each copy agree with the frame of the primary data, and the phase, frequency
and cutoff are smooth where they are used. Further results are the modal tangency of complex copies,
the reindexing of cylindrical geometries under linear isometries, and the zero-cutoff alternatives
that the support argument of `NavierStokes.Actual.Particular.Dynamics` needs.

## Main definitions

* `referencePoint`: the reference slow point and slot coordinates of a native copy.

## Main results

* `native_normal_match`, `native_damping_match`, `native_action_match`: the native normal,
  damping and action of each copy agree with the primary frame.
* `complexCopy_tangent_germ`: near a point of the modal control set, the amplitude of a complex
  copy is orthogonal to the normal.
* `geometryAt_reindex`: cylindrical geometry is preserved by linear isometries.
* `associated_frame_match`: the associated context matches the wave frame on the product strip.
-/

open NavierStokes.PhysicalParticularWave (Parameter)

noncomputable section

namespace NavierStokes.SelectedParticularDynamics

open Set Function Filter HarmonicCalculus
open CorrectionInitialization CorrectionState CorrectionStep
open SelectedParticularStageControls CommonCoverSolve TorusInverse ParticularWaveBounds
    ParticularWaveAssembly
open scoped ContDiff Topology InnerProductSpace BigOperators

export SelectedParticularStageControls (data PreservesCarriers preserves_frequency)

variable {B N0 : ℕ}

/-- `nativeToFull` regroups the native coordinates `z` as `((z.1.1.1, (z.1.1.2, z.2)), z.1.2)`. -/
@[simp] theorem nativeToFull_apply (z : Native) :
    nativeToFull z = ((z.1.1.1,(z.1.1.2,z.2)),z.1.2) := rfl

/-- The reference slow point and slot coordinates of copy `k` of label `l` in band `n`. -/
noncomputable def referencePoint (l : Label B N0) (n : ℕ) (k : Frequency)
    (z : Native) : SelectedSignedGeometry.Native :=
  (SelectedSignedGeometry.swapParameter
      (PhysicalParticularWave.parameterChange SelectedPrimary.h (ChartScales.Q n)
        (ChartScales.Q (BaseChartJets.cellBand l.2)) z.1.1),
    (reference l).geometry.coordinates k (coverPower (gap l n) z.2))

/-- Below the native index, the reference point is the primary copy point of the full point. -/
private theorem referencePoint_eq_copy (l : Label B N0) (n : ℕ) (k : Frequency)
    (hi : CommonWindow.index SelectedPrimary.h n ≤
      ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.2)) (z : Native) :
    referencePoint l n k z =
      SelectedPrimaryDynamics.copyPoint l.1 l.2 n k (nativeToFull z) := by
  apply Prod.ext
  · ext <;>
      simp [referencePoint, PhysicalParticularWave.parameterChange,
        PhysicalParticularWave.ratioPower, SelectedSignedGeometry.swapParameter,
        SelectedPrimaryDynamics.copyPoint, SelectedPrimary.nativeSlow,
        SelectedPrimary.toAbsolute, Real.sqrt_eq_rpow, nativeToFull_apply] <;> ring
  · change (referenceGeometry l).coordinates k (coverPower (gap l n) z.2) = _
    have he : CopySolveCompatibility.refineGeometry (referenceGeometry l) (gap l n) =
        SelectedPrimary.chartGeometry n l.1 l.2 := by
      simp only [CopySolveCompatibility.refineGeometry, referenceGeometry,
        SelectedSignedGeometry.slotGeometry, CommonCoverClass.bandGeometry,
        Nat.zero_add, SelectedPrimary.chartGeometry, SelectedPrimary.geometry, spatialLabel, gap]
      rfl
    rw [← CopySolveCompatibility.coordinates_refine, he]
    exact (SelectedPrimary.chartGeometry_coordinates n l.1 l.2 hi k z.2).symm

/-- The data phase is the background phase. -/
theorem data_phase {x : CycleState (Label B N0)} (H : PreservesCarriers x)
    (l : Label B N0) (j : ℤ) :
    (data x l j).background.phase = (background l).phase := by
  funext n z
  change (x.coefficients.blocks l).phase n (cycleAssoc.symm (z.1.1,z.2)) +
      ((x.coefficients.blocks l).angularFrequency n : ℝ) /
        (x.coefficients.blocks l).frequency n * z.1.2 = _
  rw [← (H l).phase, ← (H l).angular, ← (H l).frequency]
  change (SelectedPrimary.chartCoefficients l.1 l.2).phase n
      ((z.1.1.1,(z.1.1.2,z.2)),0) +
      (PrimaryGeometryAssembly.angularMode SelectedPrimary.certificate
        SelectedPrimary.modulation (SelectedPrimary.choice B N0).prepared l.1 l.2 : ℝ) /
        (ChartScales.carrier SelectedPrimary.h n : ℝ) * z.1.2 =
      (SelectedPrimary.chartCoefficients l.1 l.2).phase n (nativeToFull z)
  simp only [SelectedPrimary.chartCoefficients, SelectedPrimary.absolutePhase,
    nativeToFull_apply, mul_zero, zero_add]
  ring

/-- The data frequency of harmonic `j` is `j` times the chart carrier. -/
theorem data_frequency {x : CycleState (Label B N0)} (H : PreservesCarriers x)
    (l : Label B N0) (j : ℤ) (n : ℕ) :
    (data x l j).background.frequency n = (j:ℝ)*ChartScales.carrier SelectedPrimary.h n := by
  change (j:ℝ)*(x.coefficients.blocks l).frequency n = _
  rw [preserves_frequency H]

/-- The native strip is the product strip moved to native coordinates. -/
private theorem native_strip_eq :
    UniformBlockBounds.nativeStrip (associatedStrip) =
      ParticularWaveBounds.reindexStrip nativeToFull
        (HarmonicWaveInteraction.productStrip
          (BaseContextAssembly.nativeStrip SelectedPrimary.nominal
            SelectedPrimary.standardRegion)) := rfl

/-- The background normal at positive radius and time. -/
private theorem background_normal (l : Label B N0) (n : ℕ) {z : Native}
    (hR : 0 < z.1.1.1) (hT : 0 < z.1.1.2.1) :
    (background l).normal (UniformBlockBounds.nativeStrip associatedStrip)
        (directions (B := B)) n z =
      (SelectedPrimary.chartCoefficients l.1 l.2).normal
        (HarmonicWaveInteraction.productStrip
          (BaseContextAssembly.nativeStrip SelectedPrimary.nominal SelectedPrimary.standardRegion))
        (PrimaryResidualClass.directions (SelectedPrimary.commonContext B)) n (nativeToFull z) := by
  have hΦ := ((SelectedPrimaryCoherence.chart_phase_smooth l.1 l.2 n).contDiffAt
    (SelectedPrimaryCoherence.isOpen_positiveRadialChart.mem_nhds
      (show nativeToFull z ∈ SelectedPrimaryCoherence.positiveRadialChart from
        ⟨hR,hT⟩))).differentiableAt (by simp)
  rw [native_strip_eq]
  have he := ParticularWaveBounds.phaseNormal_reindex nativeToFull
    ((SelectedPrimary.chartCoefficients l.1 l.2).radius n)
    ((PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).radialField n)
    (fun _ ↦ (PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).angular)
    ((PrimaryResidualClass.directions (SelectedPrimary.commonContext B)).axialField
      (HarmonicWaveInteraction.productStrip
        (BaseContextAssembly.nativeStrip SelectedPrimary.nominal SelectedPrimary.standardRegion))
      n) hΦ
  simp only [background, directions, LinearWaveBounds.WaveCoefficients.normal,
    ParticularWaveBounds.reindexCoefficients, ParticularWaveBounds.reindex_radialField,
    ParticularWaveBounds.reindex_axialField] at he ⊢
  exact he

/-- The data normal is the background normal. -/
private theorem data_normal {x : CycleState (Label B N0)} (H : PreservesCarriers x)
    (l : Label B N0) (j : ℤ) (n : ℕ) (z : Native) :
    (data x l j).background.normal (UniformBlockBounds.nativeStrip associatedStrip)
      (directions (B := B)) n z =
      (background l).normal (UniformBlockBounds.nativeStrip associatedStrip)
        (directions (B := B)) n z := by
  unfold LinearWaveBounds.WaveCoefficients.normal
  rw [data_phase H]
  rfl

/-- The clock map carries the parameter geometry to the reference coordinates. -/
theorem transported_coordinates (x : CycleState (Label B N0))
    (l : Label B N0) (n : ℕ) (k : Frequency) (z : Native) :
    CopySolveCompatibility.nativeTimeMap 0
      (PhysicalParticularWave.clockWeight SelectedPrimary.h (ChartScales.Q n)
        (ChartScales.Q (BaseChartJets.cellBand l.2)))
      (((parameters x l).geometry n).coordinates k z.2) = (referencePoint l n k z).2 :=
  ScaledTangentTransport.coordinates_transport (reference l).geometry (gap l n) 0 _ _ k z.2

/-- The native tangent normal is the normal scale times the reference frame normal. -/
private theorem tangent_normal {x : CycleState (Label B N0)}
    (hfrequency : ∀ l n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier SelectedPrimary.h n)
    (l : Label B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ) (k : Frequency) (z : Native) :
    ((parameters x l).nativeTangent j n).normal
      (ParticularWaveBounds.nativePoint ((parameters x l).geometry n) k z) =
      SelectedPrimaryDynamics.normalScale l.2 n •
        ((SelectedPrimary.phases B N0 l.1).frame l.2).normal
          ((referencePoint l n k z).1, (referencePoint l n k z).2.2) := by
  change PhysicalParticularWave.normalWeight (ChartScales.Q n)
      (ChartScales.Q (BaseChartJets.cellBand l.2))
      ((j:ℝ)*(x.coefficients.blocks l).frequency n)
      ((j:ℝ)*(x.coefficients.blocks l).frequency (BaseChartJets.cellBand l.2)) •
    ((SelectedPrimary.phases B N0 l.1).frame l.2).normal
      ((referencePoint l n k z).1,
        (CopySolveCompatibility.nativeTimeMap 0
          (PhysicalParticularWave.clockWeight SelectedPrimary.h (ChartScales.Q n)
            (ChartScales.Q (BaseChartJets.cellBand l.2)))
          (((parameters x l).geometry n).coordinates k z.2)).2) = _
  rw [hfrequency, hfrequency, ScaledParticularControl.normalWeight_harmonic _ _ _ _ j hj,
    transported_coordinates]
  simp only [PhysicalParticularWave.normalWeight, SelectedPrimaryDynamics.normalScale,
    SelectedPrimaryDynamics.radialScale_eq]

/-- The native tangent normal matches the data normal on the reference carrier. -/
theorem native_normal_match {x : CycleState (Label B N0)} (H : PreservesCarriers x)
    (l : Label B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ) (k : Frequency) {z : Native}
    (hi : CommonWindow.index SelectedPrimary.h n ≤
      ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.2))
    (hR : 0 < z.1.1.1) (hT : 0 < z.1.1.2.1)
    (hp : (referencePoint l n k z).1 ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier l.2)
    (ht : (referencePoint l n k z).2.2 ∈ Icc 0 ((SelectedPrimary.phases B N0 l.1).L l.2))
    (hc : (referencePoint l n k z).2 ∈ (SelectedPrimary.clockWindow l.2).core) :
    (data x l j).background.normal (UniformBlockBounds.nativeStrip associatedStrip)
      (directions (B := B)) n z =
      ((parameters x l).nativeTangent j n).normal
        (ParticularWaveBounds.nativePoint ((parameters x l).geometry n) k z) := by
  rw [data_normal H, background_normal l n hR hT,
    tangent_normal (preserves_frequency H) l j hj]
  have he := referencePoint_eq_copy l n k hi z
  rw [he] at hp ht hc ⊢
  rw [SelectedPrimaryDynamics.normal_eq_copy l.1 l.2 n SelectedPrimary.standardRegion k hR hT hc]
  congr 1
  exact (SelectedPrimaryDynamics.frame_normal (SelectedPrimary.phases B N0 l.1) l.2
    ⟨hp,(SelectedPrimary.phases B N0 l.1).interval l.2 ht⟩).symm

/-- The native tangent action is the clock scale times the base operator. -/
private theorem tangent_action (x : CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n : ℕ) (k : Frequency) (z : Native) :
    ((parameters x l).nativeTangent j n).action
      (ParticularWaveBounds.nativePoint ((parameters x l).geometry n) k z) =
      SelectedPrimaryDynamics.clockScale l.2 n • PrimaryCopyBridge.baseOperator
        ((SelectedPrimary.phases B N0 l.1).phase.F l.2 (referencePoint l n k z).1)
        ((SelectedPrimary.phases B N0 l.1).phase.shear l.2
          ((referencePoint l n k z).1,(referencePoint l n k z).2.2)) := by
  change PhysicalParticularWave.clockWeight SelectedPrimary.h (ChartScales.Q n)
      (ChartScales.Q (BaseChartJets.cellBand l.2)) •
    PrimaryCopyBridge.baseOperator
      ((SelectedPrimary.phases B N0 l.1).phase.F l.2 (referencePoint l n k z).1)
      ((SelectedPrimary.phases B N0 l.1).phase.shear l.2
        ((referencePoint l n k z).1,
          (CopySolveCompatibility.nativeTimeMap 0
            (PhysicalParticularWave.clockWeight SelectedPrimary.h (ChartScales.Q n)
              (ChartScales.Q (BaseChartJets.cellBand l.2)))
            (((parameters x l).geometry n).coordinates k z.2)).2)) = _
  rw [transported_coordinates, ← SelectedPrimaryDynamics.clockScale_eq]

/-- The native tangent damping is the clock scale times the reference damping. -/
private theorem tangent_damping (x : CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n : ℕ) (k : Frequency) (z : Native) :
    ((parameters x l).nativeTangent j n).damping
      (ParticularWaveBounds.nativePoint ((parameters x l).geometry n) k z) =
      SelectedPrimaryDynamics.clockScale l.2 n * ((j:ℝ)^2 *
        (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2) *
          (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand l.2) : ℝ)^2 *
          ‖(SelectedPrimary.phases B N0 l.1).phase.normal l.2
            ((referencePoint l n k z).1,(referencePoint l n k z).2.2)‖^2)) := by
  change PhysicalParticularWave.clockWeight SelectedPrimary.h (ChartScales.Q n)
      (ChartScales.Q (BaseChartJets.cellBand l.2)) * ((j:ℝ)^2 *
    ((SelectedPrimary.phases B N0 l.1).frame l.2).viscosity
      ((referencePoint l n k z).1,
        (CopySolveCompatibility.nativeTimeMap 0
            (PhysicalParticularWave.clockWeight SelectedPrimary.h (ChartScales.Q n)
              (ChartScales.Q (BaseChartJets.cellBand l.2)))
          (((parameters x l).geometry n).coordinates k z.2)).2)) = _
  rw [transported_coordinates, ← SelectedPrimaryDynamics.clockScale_eq]
  rfl

/-- On the clock-window core, the tangent damping matches the data damping. -/
theorem native_damping_match {x : CycleState (Label B N0)} (H : PreservesCarriers x)
    (l : Label B N0) (j : ℤ) (n : ℕ) (k : Frequency) {z : Native}
    (hi : CommonWindow.index SelectedPrimary.h n ≤
      ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.2))
    (hR : 0 < z.1.1.1) (hT : 0 < z.1.1.2.1)
    (hc : (referencePoint l n k z).2 ∈ (SelectedPrimary.clockWindow l.2).core) :
    ((parameters x l).nativeTangent j n).damping
      (ParticularWaveBounds.nativePoint ((parameters x l).geometry n) k z) =
      (UniformBlockBounds.nativeStrip associatedStrip).epsilon n *
        (data x l j).background.frequency n ^ 2 *
        ‖(data x l j).background.normal (UniformBlockBounds.nativeStrip associatedStrip)
          (directions (B := B)) n z‖ ^ 2 := by
  rw [tangent_damping, data_normal H, background_normal l n hR hT, data_frequency H]
  rw [referencePoint_eq_copy l n k hi z] at hc ⊢
  rw [SelectedPrimaryDynamics.normal_eq_copy l.1 l.2 n SelectedPrimary.standardRegion k hR hT hc]
  change _ = ChartScales.epsilon SelectedPrimary.h n * _ ^ 2 * _
  rw [mul_pow]
  calc
    _ = (j:ℝ)^2 * (SelectedPrimaryDynamics.clockScale l.2 n *
        (ChartScales.epsilon SelectedPrimary.h (BaseChartJets.cellBand l.2) *
          (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand l.2) : ℝ)^2 *
          ‖(SelectedPrimary.phases B N0 l.1).phase.normal l.2
            (SelectedPrimary.phasePoint l.2
              (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k (nativeToFull z)))‖^2)) := by cas
    _ = _ := by rw [← SelectedPrimaryDynamics.damping_scale]; ring

/-- The reference slot direction is the time coefficient times the temporal vector. -/
private theorem reference_slotDirection (l : Label B N0) :
    ParticularWaveBounds.slotDirection (reference l).geometry =
      ChartScales.timeCoefficient SelectedPrimary.h (BaseChartJets.cellBand l.2) •
        SelectedPrimary.temporalVector := by
  change (SelectedSignedGeometry.slotGeometry SelectedPrimary.slots SelectedPrimary.vectors_det
    (spatialLabel l) 0).basis (0,1) = _
  have he :=
    SelectedSignedGeometry.slotGeometry_basis SelectedPrimary.slots SelectedPrimary.vectors_det
    (spatialLabel l) 0 (0,1)
  simp only [zero_smul, zero_add, mul_one] at he
  exact he

/-- Below the native index, the fast direction matches the reference slot direction. -/
theorem native_fast (x : CycleState (Label B N0)) (l : Label B N0) (n : ℕ)
    (hi : CommonWindow.index SelectedPrimary.h n ≤
      ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.2)) :
    (directions (B := B)).fastScale n • (directions (B := B)).fast =
      ((0 : Parameter × ℝ), ParticularWaveBounds.slotDirection ((parameters x l).geometry n)) := by
  have hs : ParticularWaveBounds.slotDirection ((parameters x l).geometry n) =
      CommonBaseContext.fastCoefficient SelectedPrimary.h (CommonWindow.index SelectedPrimary.h) n •
        SelectedPrimary.temporalVector := by
    apply (coverPower (gap l n)).injective
    change coverPower (gap l n)
      (ParticularWaveBounds.slotDirection
        (CopySolveCompatibility.transportGeometry (reference l).geometry (gap l n) 0 _ _)) = _
    conv_lhs => erw [ScaledTangentTransport.slotDirection_transport]
    rw [reference_slotDirection, map_smul,
      show coverPower (gap l n) SelectedPrimary.temporalVector =
        ChartScales.Tg ^ gap l n • SelectedPrimary.temporalVector from
          CommonBaseContext.coverPower_temporal _, smul_smul, smul_smul]
    change (PhysicalParticularWave.clockWeight SelectedPrimary.h (ChartScales.Q n)
        (ChartScales.Q (BaseChartJets.cellBand l.2)) *
        ChartScales.timeCoefficient SelectedPrimary.h (BaseChartJets.cellBand l.2)) •
        SelectedPrimary.temporalVector = _
    congr 1
    rw [← SelectedPrimaryDynamics.clockScale_eq]
    unfold CommonBaseContext.fastCoefficient ChartScales.timeCoefficient
      SelectedPrimaryDynamics.clockScale
    have he : CommonWindow.index SelectedPrimary.h n + gap l n =
        ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.2) :=
      Nat.add_sub_of_le hi
    rw [← he, pow_add]
    field_simp [(Real.rpow_pos_of_pos (ChartScales.Q_pos (BaseChartJets.cellBand l.2))
      (1+SelectedPrimary.h)).ne']
  rw [hs]
  change CommonBaseContext.fastCoefficient SelectedPrimary.h
      (CommonWindow.index SelectedPrimary.h) n •
      ((0 : Parameter × ℝ), SelectedPrimary.temporalVector) = _
  simp only [Prod.smul_mk, smul_zero]

/-- The native tangent action matches the linear-wave shear of the data. -/
theorem native_action_match (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (k : Frequency) {z : Native}
    (hi : CommonWindow.index SelectedPrimary.h n ≤
      ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.2))
    (hR : 0 < z.1.1.1) (hT : 0 < z.1.1.2.1) (v : ℝ^3) :
    CurlClassBounds.complexify (((parameters x l).nativeTangent j n).action
      (ParticularWaveBounds.nativePoint ((parameters x l).geometry n) k z) v) =
      LinearWaveResidual.shear ((data x l j).background.radius n)
        ((data x l j).background.frequencyBase n) ((data x l j).background.axialBase n)
        ((directions (B := B)).radialField n) (fun _ ↦ CurlClassBounds.complexify v) z := by
  let q := nativeToFull z
  let a := SelectedPrimary.chartCoefficients l.1 l.2
  let d := PrimaryResidualClass.directions (SelectedPrimary.commonContext B)
  have hfg := SelectedPrimaryDynamics.frequency_germ l.1 l.2 n k (x := q) hR hT
  have hgg := SelectedPrimaryDynamics.axial_germ l.1 l.2 n k (x := q) hT
  obtain ⟨hFr,hGr⟩ := SelectedPrimaryDynamics.native_base_differentiable l.1 l.2 n k (x := q) hR hT
  have hF : DifferentiableAt ℝ (a.frequencyBase n) q :=
    ((hFr.comp q
      (SelectedPrimaryDynamics.copyPoint_hasFDerivAt l.1 l.2 n k q).fst.differentiableAt).const_mul
      (SelectedPrimaryDynamics.clockScale l.2 n)).congr_of_eventuallyEq hfg
  have hG : DifferentiableAt ℝ (a.axialBase n) q :=
    ((hGr.comp q
      (SelectedPrimaryDynamics.copyPoint_hasFDerivAt l.1 l.2 n k q).fst.differentiableAt).const_mul
      (SelectedPrimaryDynamics.velocityScale l.2 n)).congr_of_eventuallyEq hgg
  have hr : LinearWaveResidual.shear ((data x l j).background.radius n)
      ((data x l j).background.frequencyBase n) ((data x l j).background.axialBase n)
      ((directions (B := B)).radialField n) (fun _ ↦ CurlClassBounds.complexify v) z =
      LinearWaveResidual.shear (a.radius n) (a.frequencyBase n) (a.axialBase n)
        (d.radialField n) (fun _ ↦ CurlClassBounds.complexify v) q := by
    change LinearWaveResidual.shear (fun y ↦ a.radius n (nativeToFull y))
      (fun y ↦ a.frequencyBase n (nativeToFull y)) (fun y ↦ a.axialBase n (nativeToFull y))
      ((ParticularWaveBounds.reindexDirections nativeToFull d).radialField n)
      (fun _ ↦ CurlClassBounds.complexify v) z = _
    rw [ParticularWaveBounds.reindex_radialField]
    simp only [LinearWaveResidual.shear, ParticularWaveBounds.along_reindex nativeToFull _ hF,
      ParticularWaveBounds.along_reindex nativeToFull _ hG, q]
  rw [hr, tangent_action, referencePoint_eq_copy l n k hi z]
  have hs := SelectedPrimaryDynamics.copy_shear_function l.1 l.2 n k (fun _ ↦ v) (x := q) hR hT
  rw [SignedWaveUpdate.shear_smul] at hs
  apply smul_right_injective _ (SelectedPrimaryDynamics.velocityScale_pos l.2 n).ne'
  simpa only [_root_.smul_apply, map_smul, smul_smul, mul_comm,
    SelectedPrimary.phasePoint, q, a, d] using hs.symm

/-- The reference point map is smooth. -/
private theorem referencePoint_contDiff (l : Label B N0) (n : ℕ) (k : Frequency)
    (hi : CommonWindow.index SelectedPrimary.h n ≤
      ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.2)) :
    ContDiff ℝ ∞ (referencePoint l n k) := by
  rw [funext (referencePoint_eq_copy l n k hi)]
  exact (SelectedPrimaryDynamics.copyPoint_smooth l.1 l.2 n k).comp nativeToFull.contDiff

/-- The copied normal equality is a true germ, including on the closed
transverse core boundary.  Only slot time and the slow carrier are open. -/
theorem native_normal_germ {x : CycleState (Label B N0)} (H : PreservesCarriers x)
    (l : Label B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ) (k : Frequency) {z : Native}
    (hi : CommonWindow.index SelectedPrimary.h n ≤
      ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.2))
    (hR : 0 < z.1.1.1) (hT : 0 < z.1.1.2.1)
    (hp : (referencePoint l n k z).1 ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier l.2)
    (ht : (referencePoint l n k z).2.2 ∈ Ioo 0 ((SelectedPrimary.phases B N0 l.1).L l.2))
    (hc : (referencePoint l n k z).2 ∈ (SelectedPrimary.clockWindow l.2).core) :
    (data x l j).background.normal (UniformBlockBounds.nativeStrip associatedStrip)
      (directions (B := B)) n =ᶠ[𝓝 z]
      fun y ↦ ((parameters x l).nativeTangent j n).normal
        (ParticularWaveBounds.nativePoint ((parameters x l).geometry n) k y) := by
  have hc' := hc
  rw [referencePoint_eq_copy l n k hi z] at hc'
  have hn := nativeToFull.continuous.continuousAt.eventually
    (SelectedSignedDynamics.normal_eq_copy_germ l.1 l.2 n SelectedPrimary.standardRegion k
      hR hT hc')
  have hp' := (referencePoint_contDiff l n k hi).continuous.fst.continuousAt.eventually
    ((PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).isOpen l.2
      |>.mem_nhds hp)
  have ht' := (referencePoint_contDiff l n k hi).continuous.snd.snd.continuousAt.eventually
    (isOpen_Ioo.mem_nhds ht)
  filter_upwards [hn, hp', ht',
    (isOpen_lt continuous_const continuous_fst.fst.fst).mem_nhds hR,
    (isOpen_lt continuous_const continuous_fst.fst.snd.fst).mem_nhds hT] with y hny hpy hty hRy hTy
  rw [data_normal H, background_normal l n hRy hTy, hny,
    tangent_normal (preserves_frequency H) l j hj,
    ← referencePoint_eq_copy l n k hi y]
  congr 1
  have hf := SelectedPrimaryDynamics.frame_normal (SelectedPrimary.phases B N0 l.1) l.2
    (z := ((referencePoint l n k y).1,(referencePoint l n k y).2.2))
    ⟨hpy,(SelectedPrimary.phases B N0 l.1).interval l.2 ⟨hty.1.le,hty.2.le⟩⟩
  simpa only [SelectedPrimary.phasePoint] using hf.symm

section ModalTangency

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {s : WeightedClasses.StripData (P × Plane)} {α : ℝ}
  {ds : LinearWaveBounds.GraphDirections (P × Plane)}
  {frame : ℕ → PrimaryODE.FrameData (P × ℝ)}
  {t : ℕ → TangentData P ℝ^3}
  {source : ℕ → P × Plane → ComplexVector} {j : ℤ}
  {g : ℕ → Geometry} {len : ℕ → ℝ} {envelope : ℕ → ℝ → ℝ}
  {C : ℕ → Frequency → Set (P × Plane)}

/-- The modal reconstruction is tangent throughout a neighborhood
of a closed-cell point.  The normal match is a primitive geometric germ;
the tangency of both solved components follows from the modal bridges. -/
theorem complexCopy_tangent_germ
    (a : LinearWaveBounds.WaveCoefficients (P × Plane)) (hL : ∀ n, 0 < len n)
    (hr : ParticularCopyBounds.ModalControl s α frame
      (fun n ↦ ParticularWaveBounds.realData (t n) (source n)) j g len envelope C)
    (hi : ParticularCopyBounds.ModalControl s α frame
      (fun n ↦ ParticularWaveBounds.imagData (t n) (source n)) j g len envelope C)
    (n : ℕ) (k : Frequency) {z : P × Plane} (hz : z ∈ s.domain) (hC : z ∈ C n k)
    (hN : a.normal s ds n =ᶠ[𝓝 z]
      fun y ↦ (t n).normal (ParticularWaveBounds.nativePoint (g n) k y)) :
    (fun y ↦ normalDot (a.normal s ds n y)
      ((ParticularWaveBounds.complexCopyCoefficients a t source g (fun _ ↦ k) len hL).amplitude
        n y))
      =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [hN,
    (hr.open_neighborhood n k).mem_nhds (hr.contains n k z hz hC),
    (hi.open_neighborhood n k).mem_nhds (hi.contains n k z hz hC)] with y hy hyr hyi
  have htR := ParticularWaveBounds.copyVelocity_tangent_of_modal (frame n)
    (ParticularWaveBounds.realData (t n) (source n)) j (g n) k (hL n).le (hr.bridge n k) hyr
    ⟨(hr.current_slot n k y hyr).1.le,(hr.current_slot n k y hyr).2.le⟩
  have htI := ParticularWaveBounds.copyVelocity_tangent_of_modal (frame n)
    (ParticularWaveBounds.imagData (t n) (source n)) j (g n) k (hL n).le (hi.bridge n k) hyi
    ⟨(hi.current_slot n k y hyi).1.le,(hi.current_slot n k y hyi).2.le⟩
  rw [hy]
  change normalDot ((t n).normal (ParticularWaveBounds.nativePoint (g n) k y))
    (ParticularWaveBounds.copyVelocity (ParticularWaveBounds.realData (t n) (source n)) (g n)
      (hL n).le k y +
      Complex.I • ParticularWaveBounds.copyVelocity
        (ParticularWaveBounds.imagData (t n) (source n)) (g n) (hL n).le k y) = 0
  have hadd (N : ℝ^3) (u v : ComplexVector) :
      normalDot N (u + Complex.I • v) = normalDot N u + Complex.I * normalDot N v := by
    simp only [normalDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change normalDot ((t n).normal (ParticularWaveBounds.nativePoint (g n) k y))
    (ParticularWaveBounds.copyVelocity (ParticularWaveBounds.realData (t n) (source n)) (g n)
      (hL n).le k y) = 0 at htR
  change normalDot ((t n).normal (ParticularWaveBounds.nativePoint (g n) k y))
    (ParticularWaveBounds.copyVelocity (ParticularWaveBounds.imagData (t n) (source n)) (g n)
      (hL n).le k y) = 0 at htI
  rw [hadd,htR,htI,mul_zero,add_zero]

end ModalTangency

section ReindexGeometry

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a reindexed vector field is the conjugated derivative. -/
private theorem reindex_vector_derivative (e : E ≃ₗᵢ[ℝ] F) {V : F → F} {z : E}
    (hV : DifferentiableAt ℝ V (e z)) (w : F) :
    fderiv ℝ (ParticularWaveBounds.reindexVector e V) z (e.symm w) =
      e.symm (fderiv ℝ V (e z) w) := by
  have hd := e.symm.toContinuousLinearEquiv.hasFDerivAt.comp z
    (hV.hasFDerivAt.comp z e.toContinuousLinearEquiv.hasFDerivAt)
  change fderiv ℝ (e.symm.toContinuousLinearEquiv ∘ V ∘ e) z (e.symm w) = _
  rw [hd.fderiv]
  simp

/-- Pointwise closed-wave geometry transfers along a linear isometry. -/
private theorem geometryAt_reindex (e : E ≃ₗᵢ[ℝ] F) {R : F → ℝ} {Vr Vθ Vz : F → F} {z : E}
    (G : ClosedNativeWaveIdentities.GeometryAt R Vr Vθ Vz (e z)) :
    ClosedNativeWaveIdentities.GeometryAt (fun y ↦ R (e y))
      (ParticularWaveBounds.reindexVector e Vr) (ParticularWaveBounds.reindexVector e Vθ)
      (ParticularWaveBounds.reindexVector e Vz) z := by
  have smooth (V : F → F) (hV : ContDiffAt ℝ ∞ V (e z)) :
      ContDiffAt ℝ ∞ (ParticularWaveBounds.reindexVector e V) z :=
    e.symm.contDiff.contDiffAt.comp z (hV.comp z e.contDiff.contDiffAt)
  refine ⟨G.radius_smooth.comp z e.contDiff.contDiffAt, G.radius_ne,
    smooth Vr G.radial_smooth, smooth Vθ G.angular_smooth, smooth Vz G.axial_smooth, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
  · rw [ParticularWaveBounds.along_reindex e _ (G.radius_smooth.differentiableAt (by simp))]
    exact G.radial_radius
  · rw [ParticularWaveBounds.along_reindex e _ (G.radius_smooth.differentiableAt (by simp))]
    exact G.angular_radius
  · rw [ParticularWaveBounds.along_reindex e _ (G.radius_smooth.differentiableAt (by simp))]
    exact G.axial_radius
  · simp only [ParticularWaveBounds.reindexVector,
      reindex_vector_derivative e (G.radial_smooth.differentiableAt (by simp)),
      reindex_vector_derivative e (G.angular_smooth.differentiableAt (by simp)), G.radial_angular]
  · simp only [ParticularWaveBounds.reindexVector,
      reindex_vector_derivative e (G.radial_smooth.differentiableAt (by simp)),
      reindex_vector_derivative e (G.axial_smooth.differentiableAt (by simp)), G.radial_axial]
  · simp only [ParticularWaveBounds.reindexVector,
      reindex_vector_derivative e (G.angular_smooth.differentiableAt (by simp)),
      reindex_vector_derivative e (G.axial_smooth.differentiableAt (by simp)), G.angular_axial]

/-- Cylindrical geometry gives pointwise closed-wave geometry. -/
private theorem geometryAt_of_cylindrical {Ω : Set F} {R : F → ℝ} {Vr Vθ Vz : F → F} {z : F}
    (G : CurlClassBounds.CylindricalGeometry Ω R Vr Vθ Vz) (hz : z ∈ Ω) :
    ClosedNativeWaveIdentities.GeometryAt R Vr Vθ Vz z :=
  ⟨G.radius_smooth.contDiffAt (G.isOpen.mem_nhds hz), G.radius_ne z hz,
    G.radial_smooth.contDiffAt (G.isOpen.mem_nhds hz),
    G.angular_smooth.contDiffAt (G.isOpen.mem_nhds hz),
    G.axial_smooth.contDiffAt (G.isOpen.mem_nhds hz),
    G.radial_radius z hz, G.angular_radius z hz, G.axial_radius z hz,
    G.radial_angular z hz, G.radial_axial z hz, G.angular_axial z hz⟩

end ReindexGeometry

/-- The data background has closed-wave geometry at positive radius and time. -/
theorem native_geometry (x : CycleState (Label B N0)) (l : Label B N0) (j : ℤ)
    (n : ℕ) {z : Native} (hR : 0 < z.1.1.1) (hT : 0 < z.1.1.2.1) :
    ClosedNativeWaveIdentities.GeometryAt ((data x l j).background.radius n)
      ((directions (B := B)).radialField n) (fun _ ↦ (directions (B := B)).angular)
      ((directions (B := B)).axialField (UniformBlockBounds.nativeStrip associatedStrip) n)
      z := by
  have G := geometryAt_of_cylindrical
    (SelectedPrimaryCoherence.piece_geometry SelectedPrimary.standardRegion B n)
    (show nativeToFull z ∈ SelectedPrimaryCoherence.positiveRadialChart from ⟨hR,hT⟩)
  have he := geometryAt_reindex nativeToFull G
  rw [native_strip_eq]
  simp only [directions, ParticularWaveBounds.reindex_radialField,
    ParticularWaveBounds.reindex_axialField] at he ⊢
  exact he

/-- Angular invariance on full points transfers to native points. -/
private theorem invariant_native {E : Type} {f : SelectedPrimary.FullPoint → E}
    (hf : CopyAngularInvariance.Invariant ((0 : CyclePoint), 1) f) :
    CopyAngularInvariance.Invariant (directions (B := B)).angular
      (fun z ↦ f (nativeToFull z)) := by
  intro z t
  have he : nativeToFull (z+t • (directions (B := B)).angular) =
      nativeToFull z + t • ((0 : CyclePoint),1) := by rfl
  change f (nativeToFull (z+t • (directions (B := B)).angular)) = f (nativeToFull z)
  rw [he]
  exact hf _ _

/-- The raw data satisfy the angular hypotheses of the closed-wave identities. -/
theorem native_angular (x : CycleState (Label B N0)) (l : Label B N0) (j : ℤ)
    (n : ℕ) (k : Frequency) :
    ClosedNativeWaveIdentities.AngularData ((data x l j).raw k)
      (UniformBlockBounds.nativeStrip associatedStrip) (directions (B := B))
      (fun m ↦ (data x l j).cutoff m k) n := by
  have hA := SelectedPrimary.chartCoefficients_angular l.1 l.2
  refine ⟨invariant_native (B := B) (hA.radius n),
    invariant_native (B := B) (hA.radialBase n),
    invariant_native (B := B) (hA.frequencyBase n),
    invariant_native (B := B) (hA.axialBase n), ?_, ?_, ?_, ?_, ?_⟩
  · have hi := (invariant_native (B := B)
      (PrimaryResidualClass.directions_radial_invariant (SelectedPrimary.commonContext B) n)).map
        nativeToFull.symm
    simp only [directions, ParticularWaveBounds.reindex_radialField] at hi ⊢
    exact hi
  · exact ⟨_, ParticularWaveAssembly.residualCarrier_affine (parameters x l).background
      (assembly x l).carrierBlock j n⟩
  · exact ParticularWaveAssembly.complexCopyVelocity_invariant
      (ParticularWaveAssembly.angleTangent_invariant _)
      (ParticularWaveAssembly.angleLift_invariant _)
      ((parameters x l).geometry n) ((parameters x l).length_pos n).le k
  · exact ParticularWaveAssembly.complexCopyPressure_invariant
      (ParticularWaveAssembly.angleTangent_invariant _)
      (ParticularWaveAssembly.angleLift_invariant _)
      ((parameters x l).geometry n) ((parameters x l).length_pos n).le k _
  · exact CopyAngularInvariance.nativeCutoff_invariant ((0 : Parameter), (1 : ℝ))
      ((parameters x l).geometry n) ((parameters x l).cutoff n) k

/-- The associated context matches the wave frame on the product strip. -/
theorem associated_frame_match (l : Label B N0) :
    WaveFrameMatch (associatedContext (B := B))
      (HarmonicWaveInteraction.productStrip associatedStrip)
      (ParticularWaveBounds.reindexDirections ParticularWaveAssembly.angleShuffle
        (directions (B := B)))
      (ParticularWaveBounds.reindexCoefficients ParticularWaveAssembly.angleShuffle
        (background l)) := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, ?_, rfl, ?_, ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · intro n
    exact PrimaryResidualClass.directions_radial (associatedContext (B := B)) n
  · intro n
    exact PrimaryResidualClass.directions_axial associatedStrip (associatedContext (B := B)) rfl n
  · intro n
    exact PrimaryResidualClass.directions_time associatedStrip (associatedContext (B := B)) rfl n

/-- The radial profile is smooth at positive radius. -/
private theorem native_radialProfile_smoothAt {z : Native} (hR : 0 < z.1.1.1) :
    ContDiffAt ℝ ∞ (directions (B := B)).radialProfile z := by
  change ContDiffAt ℝ ∞ (fun y : Native ↦
    ChartScales.radialExponent SelectedPrimary.h *
      y.1.1.1 ^ (ChartScales.radialExponent SelectedPrimary.h - 1)) z
  exact contDiffAt_const.mul (contDiffAt_fst.fst.fst.rpow_const_of_ne hR.ne')

/-- The radial, frequency and axial bases are smooth at positive radius and time. -/
private theorem native_base_smoothAt (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) {z : Native} (hR : 0 < z.1.1.1) (hT : 0 < z.1.1.2.1) :
    ContDiffAt ℝ ∞ ((data x l j).background.radialBase n) z ∧
    ContDiffAt ℝ ∞ ((data x l j).background.frequencyBase n) z ∧
    ContDiffAt ℝ ∞ ((data x l j).background.axialBase n) z := by
  let χ : Native → PhaseCalculus.Slow := fun y ↦ (y.1.1.1,(y.1.1.2.2,y.1.1.2.1))
  have hχ : ContDiff ℝ ∞ χ := contDiff_fst.fst.fst.prodMk
    (contDiff_fst.fst.snd.snd.prodMk contDiff_fst.fst.snd.fst)
  refine ⟨?_,?_,?_⟩
  · exact (BaseContextAssembly.radialSlow_smoothAt SelectedPrimary.certificate
      SelectedPrimary.modulation
      SelectedPrimary.upper B n (p := χ z) hT).comp z hχ.contDiffAt
  · exact (SelectedPrimaryCoherence.contDiffAt_frequencySlow B n (p := χ z) hR hT).comp z
      hχ.contDiffAt
  · exact (SelectedPrimaryCoherence.contDiffAt_axialSlow B n (p := χ z) hT).comp z hχ.contDiffAt

/-- The data phase is smooth at positive radius and time. -/
theorem data_phase_smoothAt {x : CycleState (Label B N0)} (H : PreservesCarriers x)
    (l : Label B N0) (j : ℤ) (n : ℕ) {z : Native}
    (hR : 0 < z.1.1.1) (hT : 0 < z.1.1.2.1) :
    ContDiffAt ℝ ∞ ((data x l j).background.phase n) z := by
  rw [data_phase H]
  exact ((SelectedPrimaryCoherence.chart_phase_smooth l.1 l.2 n).contDiffAt
    (SelectedPrimaryCoherence.isOpen_positiveRadialChart.mem_nhds
      (show nativeToFull z ∈ SelectedPrimaryCoherence.positiveRadialChart from ⟨hR,hT⟩))).comp z
        nativeToFull.contDiff.contDiffAt

/-- The data cutoff is smooth. -/
theorem native_cutoff_smooth (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (k : Frequency) :
    ContDiff ℝ ∞ ((data x l j).cutoff n k) := by
  let χ : Native → Plane := fun z ↦ CopySolveCompatibility.nativeTimeMap 0
    (PhysicalParticularWave.clockWeight SelectedPrimary.h (ChartScales.Q n)
      (ChartScales.Q (BaseChartJets.cellBand l.2)))
      (((parameters x l).geometry n).coordinates k z.2)
  have hχ : ContDiff ℝ ∞ χ :=
    ((contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))).comp
      (((parameters x l).geometry n).coordinates_contDiff k)).comp contDiff_snd
  dsimp only [data, ParticularParameters.copyData, parameters, ParticularParameters.fromReference]
  exact ((SelectedPrimary.clockWindow l.2).cutoff_contDiff.comp hχ).mul
    ((GaussianTailFlat.slotCutoff_contDiff ((SelectedPrimary.phases B N0 l.1).L l.2)).comp hχ.snd)

/-- The data normal is nonzero on the reference carrier. -/
theorem native_normal_ne {x : CycleState (Label B N0)} (H : PreservesCarriers x)
    (l : Label B N0) (j : ℤ) (n : ℕ) (k : Frequency) {z : Native}
    (hi : CommonWindow.index SelectedPrimary.h n ≤
      ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.2))
    (hR : 0 < z.1.1.1) (hT : 0 < z.1.1.2.1)
    (hp : (referencePoint l n k z).1 ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier l.2)
    (ht : (referencePoint l n k z).2.2 ∈ Icc 0 ((SelectedPrimary.phases B N0 l.1).L l.2))
    (hc : (referencePoint l n k z).2 ∈ (SelectedPrimary.clockWindow l.2).core) :
    (data x l j).background.normal (UniformBlockBounds.nativeStrip associatedStrip)
      (directions (B := B)) n z ≠ 0 := by
  rw [data_normal H, background_normal l n hR hT]
  rw [referencePoint_eq_copy l n k hi z] at hp ht hc
  rw [SelectedPrimaryDynamics.normal_eq_copy l.1 l.2 n SelectedPrimary.standardRegion k hR hT hc]
  apply smul_ne_zero (SelectedPrimaryDynamics.normalScale_pos l.2 n).ne'
  intro hzero
  have hn := SelectedPrimaryDynamics.frame_tail_ne (SelectedPrimary.phases B N0 l.1) l.2
    (z := SelectedPrimary.phasePoint l.2
      (SelectedPrimaryDynamics.copyPoint l.1 l.2 n k (nativeToFull z)))
    ⟨hp,(SelectedPrimary.phases B N0 l.1).interval l.2 ht⟩
  exact hn (by rw [hzero]; ext i; fin_cases i <;> rfl)

/-- Raw jet identities hold at every point of the reference carrier. -/
theorem rawJets_at {x : CycleState (Label B N0)} (H : PreservesCarriers x)
    (l : Label B N0) (j : ℤ) (n : ℕ) (k : Frequency) {z : Native}
    (hi : CommonWindow.index SelectedPrimary.h n ≤
      ChartScales.nativeIndex SelectedPrimary.h (BaseChartJets.cellBand l.2))
    (hR : 0 < z.1.1.1) (hT : 0 < z.1.1.2.1)
    (hp : (referencePoint l n k z).1 ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier l.2)
    (ht : (referencePoint l n k z).2.2 ∈ Icc 0 ((SelectedPrimary.phases B N0 l.1).L l.2))
    (hc : (referencePoint l n k z).2 ∈ (SelectedPrimary.clockWindow l.2).core)
    (ha : ContDiffAt ℝ ∞ ((data x l j).amplitude n k) z)
    (hpres : ContDiffAt ℝ ∞ ((data x l j).pressure n k) z) :
    ClosedNativeWaveIdentities.RawJetsAt ((data x l j).raw k)
      (UniformBlockBounds.nativeStrip associatedStrip) (directions (B := B))
      (fun m ↦ (data x l j).cutoff m k) n z := by
  obtain ⟨-, hF, -⟩ := native_base_smoothAt x l j n hR hT
  exact ⟨native_radialProfile_smoothAt hR, data_phase_smoothAt H l j n hR hT,
    contDiffAt_fst.fst.fst, hF.differentiableAt (by simp), ha, hpres.differentiableAt (by simp),
    (native_cutoff_smooth x l j n k).contDiffAt, hR.ne',
      native_normal_ne H l j n k hi hR hT hp ht hc⟩

section ZeroCutoff

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Where the cutoff germ vanishes, the local Gaussian equals the source. -/
private theorem gaussian_eq_source_of_cutoff_germ (a : PeriodizedWaveBounds.CopyData D I)
    (d : LinearWaveBounds.GraphDirections D) {n : ℕ} {i : I} {z : D}
    (h : a.cutoff n i =ᶠ[𝓝 z] fun _ ↦ 0) :
    a.localGaussian d n i =ᶠ[𝓝 z] a.source n := by
  have hd := ParticularWaveAssembly.along_germ h (d.fastField n)
  filter_upwards [h, hd] with y hy hdy
  change along (d.fastField n) (a.cutoff n i) y • a.amplitude n i y +
    (1-a.cutoff n i y) • a.source n y = a.source n y
  rw [hdy,hy]
  simp [along]

/-- Where the cutoff germ vanishes, the residual plus source equals the good plus Gaussian part. -/
theorem cancellation_of_cutoff_germ (a : PeriodizedWaveBounds.CopyData D I)
    (s : WeightedClasses.StripData D) (d : LinearWaveBounds.GraphDirections D)
    {n : ℕ} {i : I} {z : D} (h : a.cutoff n i =ᶠ[𝓝 z] fun _ ↦ 0) :
    (a.corrected s d i).harmonicResidual s d n z +
        (fun q ↦ a.source n z q * carrier (a.background.frequency n) (a.background.phase n) z) =
      (fun q ↦ (a.localGood s d n i z q + a.localGaussian d n i z q) *
        carrier (a.background.frequency n) (a.background.phase n) z) := by
  obtain ⟨ha,hp⟩ := PeriodizedWaveBounds.CopyData.localized_zero_germs a h
  have hout := (LocalizedWaveBounds.nativeFamily a).outputs_zero_germs s d ha hp
  have hr := CorrectionStep.harmonicResidual_zero_germ (a.corrected s d i) s d hout.2.1 hp
  have hg : a.localGood s d n i =ᶠ[𝓝 z] fun _ ↦ 0 := hout.2.2
  rw [hr.eq_of_nhds,hg.eq_of_nhds,(gaussian_eq_source_of_cutoff_germ a d h).eq_of_nhds]
  ext q
  simp

end ZeroCutoff

end NavierStokes.SelectedParticularDynamics
