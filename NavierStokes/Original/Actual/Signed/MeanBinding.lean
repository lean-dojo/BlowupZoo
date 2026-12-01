/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Signed.Native.Bounds.StageControls
import NavierStokes.Original.Actual.Primary.Covariance
import NavierStokes.Original.Actual.Initial.Initialization
import NavierStokes.Original.Mean.Gauge.Balance.MeanGain
import NavierStokes.Original.Mean.Stage.CrossDefectClass
import NavierStokes.Original.Actual.Cycle.Parameters
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# The signed mean cross and its physical scale

The comparison primary is the tangent block of the initialization, and every signed coefficient
uses the same selected matrix, pulse and once-applied cutoff. Against this common data each
signed block is a scalar ratio times the primary block, and distinct primary labels have zero
cross products. The angular and torus average of the symmetric cross of the primary and signed
fields is then a finite sum over active labels, and summing the two signs reconstructs the
requested stress times `epsilon * mask ^ 2`. With the physical partition scale `Q n *
q_normalized` this gives `requested_cross_factor`, and beyond the prepared band cutoff the
partition factor is one, so the mean cross equals the requested stress exactly
(`requested_cross_tail`). This is the cross-covariance identity (7.36) as Step 2 of the proof of
Proposition 9.6 uses it, and the last section transfers it to the signed family of the correction
cycle.

## Main definitions

* `signedRatio`: the signed increment of the request relative to the primary amplitude.
* `primaryField`, `signedField`: the sums of the primary and signed tangent oscillations.
* `meanCross`: the symmetric cross tensor of the primary and signed fields.

## Main results

* `signed_tangent_ratio`: each signed tangent oscillation is the signed ratio times the primary
  one.
* `requested_cross_factor`: the mean of the cross is the partition factor times the requested
  stress.
* `requested_cross_tail`, `family_requested_cross_tail`: beyond the prepared band cutoff the mean
  cross is the requested stress.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6, Step 2: the operator `Las_phys` of (7.35) with the cross covariance
  (7.36), summed over slow labels with the squared slow partition.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.SelectedSignedMeanBinding

open Set Function Filter
open scoped ContDiff Topology BigOperators
open CorrectionInitialization.SelectedPrimary SelectedPrimaryCovariance

/-- A point of the torus lift together with an angle. -/
abbrev FullPoint := Point × ℝ

/-! ## Shared matrix, scaled target and ratio of the signed coefficients -/

variable {B N0 : ℕ}

/-- The velocity weight between band `n` and the reference band of `L`. -/
noncomputable def velocityScale (L : Label B N0) (n : ℕ) : ℝ :=
  PhysicalParticularWave.velocityWeight h (ChartScales.Q n)
    (ChartScales.Q (BaseChartJets.cellBand L))

/-- The covariance matrix of `L` at the native point of band `n`, shared by both signs. -/
noncomputable def commonMatrix (L : Label B N0) (n : ℕ) (x : Point) : Mat2 :=
  covariance B N0 L (nativePoint n x L)

/-- The leading target of `L` at the native point of band `n`. -/
noncomputable def referenceTarget (L : Label B N0) (n : ℕ) (x : Point) : Vec2 :=
  fun i ↦ PrimaryTargetBounds.leadingTarget modulation (nativePoint n x L) i

/-- The reference target scaled by `coefficientScale ^ 2`. -/
noncomputable def commonTarget (L : Label B N0) (n : ℕ) (x : Point) : Vec2 :=
  (SelectedSignedStageControls.coefficientScale (L, (0 : Fin 2)) n) ^ 2 • referenceTarget L n x

/-- The signed increment of the request relative to the primary amplitude at the reference band. -/
noncomputable def signedRatio (request : ℕ → FullPoint → Vec2) (L : Label B N0)
    (n : ℕ) (x : Point) (j : Fin 2) : ℝ :=
  SignedCovariance.increment (commonMatrix L n x) (commonTarget L n x) (request n (x, 0)) j /
    SmoothCovariance.amplitudes (commonMatrix L n x) (commonTarget L n x) j

/-- The velocity weight is `Q n ^ A h * Q ref ^ (-A h)`. -/
private theorem velocityScale_eq (L : Label B N0) (n : ℕ) :
    velocityScale L n = ChartScales.Q n ^ CoordinateAlgebra.A h *
      ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h) := by
  simp only [velocityScale, PhysicalParticularWave.velocityWeight,
    PhysicalParticularWave.ratioPower, Real.rpow_neg (ChartScales.Q_pos _).le, div_eq_mul_inv]

/-- Where the spatial mask is nonzero the common target lies in the strict cone of the common
matrix. -/
private theorem commonTarget_cone (L : Label B N0) (n : ℕ) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain)
    (hm : spatialMask L (nativePoint n x L) ≠ 0) :
    SmoothCovariance.StrictCone (commonMatrix L n x) (commonTarget L n x) := by
  have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
  have hp := spatialMask_carrier L (nativePoint_time n hT L) hm
  have hbase := sourcePair_strictCone L (nativePoint n x L) hp
    (nativePoint_reference n hx L hm) (nativePoint_weight_pos n hx L)
  rw [← PrimaryFieldAssembly.SourcePair.sourceMatrix_eq, sourcePair_matrix] at hbase
  apply (SmoothCovariance.weights_pos_iff _ _).mp
  intro i
  rw [commonTarget, PhysicalSignedWave.weights_smul_target]
  exact mul_pos (sq_pos_of_pos (SelectedSignedStageControls.coefficientScale_pos (L, 0) n))
    (hbase.weights_pos i)

/-- The primary amplitude at band `n` is the velocity weight times the primary amplitude at the
reference band. -/
private theorem primary_scalar_common (L : Label B N0) (n : ℕ) (x : Point) (m : ℝ) (j : Fin 2) :
    PartitionedCovariance.amplitude (ChartScales.epsilon h n) m
      (commonMatrix L n x) (commonTarget L n x) j =
      velocityScale L n * PartitionedCovariance.amplitude
        (ChartScales.epsilon h (BaseChartJets.cellBand L)) m
        (commonMatrix L n x) (referenceTarget L n x) j :=
  PhysicalSignedWave.primary_scalar_scale _ _ m (ChartScales.epsilon_pos h n)
    (ChartScales.epsilon_pos h _)
    (PhysicalParticularWave.ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos _) _) j

/-- The masked signed increment equals the signed ratio times the velocity weight times the primary
amplitude at the reference band. -/
private theorem signed_scalar_ratio (request : ℕ → FullPoint → Vec2) (L : Label B N0) (n : ℕ)
    {x : Point} (j : Fin 2) :
    Real.sqrt (ChartScales.epsilon h n) *
      SignedCovariance.increment (commonMatrix L n x) (commonTarget L n x) (request n (x, 0)) j *
        spatialMask L (nativePoint n x L) =
      signedRatio request L n x j * velocityScale L n *
        PartitionedCovariance.amplitude (ChartScales.epsilon h (BaseChartJets.cellBand L))
          (spatialMask L (nativePoint n x L)) (commonMatrix L n x) (referenceTarget L n x) j := by
  by_cases hm : spatialMask L (nativePoint n x L) = 0
  · simp [hm, PartitionedCovariance.amplitude]
  rw [mul_assoc (signedRatio request L n x j), ← primary_scalar_common]
  unfold signedRatio PartitionedCovariance.amplitude
  -- A zero amplitude makes the increment `0` as well.
  by_cases ha : SmoothCovariance.amplitudes (commonMatrix L n x) (commonTarget L n x) j = 0
  · simp [ha, SignedCovariance.increment]
  field_simp

/-! ## The once-cutoff coefficients -/

/-- The localized signed copy amplitude is the signed ratio times the velocity weight times the cut
velocity of that copy. -/
private theorem localized_amplitude_ratio (request : ℕ → FullPoint → Vec2) (L : Label B N0)
    (n : ℕ) {x : Point} (j : Fin 2) (k : Frequency) :
    (((SelectedSignedStageControls.parameters (L, j)).copyData
      SelectedInitialization.geometry.strip request).localized k).amplitude n (x, 0) =
      signedRatio request L n x j • (velocityScale L n •
        CurlClassBounds.complexify (cutVelocity j L
          (nativePoint n x L, (geometry j L).coordinates k (toAbsolute n x).2))) := by
  have hr := signed_scalar_ratio request L n (x := x) j
  change (SelectedSignedStageControls.cutoff (L, j) k n (x, 0)) •
    CurlClassBounds.complexify
      ((Real.sqrt (ChartScales.epsilon h n) *
        SignedCovariance.increment (commonMatrix L n x) (commonTarget L n x) (request n (x, 0)) j *
        spatialMask L (nativePoint n x L)) •
      SelectedSignedStageControls.fundamental (L, j) k n (x, 0)) = _
  rw [hr]
  simp only [SelectedSignedStageControls.cutoff, SelectedSignedStageControls.fundamental,
    SelectedSignedStageControls.nativePoint, cutVelocity, rawVelocity,
    PartitionedCovariance.amplitude, map_smul, smul_smul]
  congr 1
  simp only [commonMatrix, nativePoint]
  rw [show referenceTarget L n x = (fun i ↦ PrimaryTargetBounds.leadingTarget modulation
    (nativeSlow L (toAbsolute n x)) i) from rfl]
  ring

/-- The common signed amplitude is the signed ratio times the cut amplitude. -/
private theorem signed_common_amplitude_ratio (request : ℕ → FullPoint → Vec2) (L : Label B N0)
    (n : ℕ) {x : Point} (hx : x ∈ SelectedInitialization.geometry.strip.domain) (j : Fin 2) :
    ((SelectedSignedStageControls.parameters (L, j)).copyData
      SelectedInitialization.geometry.strip request).common.amplitude n (x, 0) =
      signedRatio request L n x j • cutAmplitude j L n (x, 0) := by
  rw [cutAmplitude_eq_common j L n hx 0, ← velocityScale_eq]
  change (∑' k : Frequency,
    (((SelectedSignedStageControls.parameters (L, j)).copyData
      SelectedInitialization.geometry.strip request).localized k).amplitude n (x, 0)) = _
  unfold commonAmplitude
  rw [← tsum_const_smul'', ← tsum_const_smul'']
  exact tsum_congr (fun k ↦ localized_amplitude_ratio request L n (x := x) j k)

/-- The primary tangent block is the block of the chart coefficients with the chart cutoff. -/
private theorem primaryBlock_eq_model (L : Label B N0) (j : Fin 2) :
    SelectedInitialization.tangentBlock (L, j) = SignedWaveUpdate.blockOfCoefficients
      ((chartCoefficients j L).withCutoff (chartCutoff j L))
      (fun _ ↦
        PrimaryGeometryAssembly.angularMode certificate modulation (choice B N0).prepared j L) :=
  rfl

/-- The signed tangent oscillation is the signed ratio times the primary tangent oscillation. -/
private theorem signed_tangent_ratio (request : ℕ → FullPoint → Vec2) (L : Label B N0)
    (n : ℕ) {x : Point} (hx : x ∈ SelectedInitialization.geometry.strip.domain)
    (j : Fin 2) (theta : ℝ) (i : Fin 3) :
    ((SelectedSignedStageControls.parameters (L, j)).tangentBlock
      SelectedInitialization.geometry.strip request).oscillation n (x, theta) i =
      signedRatio request L n x j *
        (SelectedInitialization.tangentBlock (L, j)).oscillation n (x, theta) i := by
  rw [primaryBlock_eq_model]
  unfold CorrectionStep.PeriodizedSignedParameters.tangentBlock SignedWaveUpdate.blockOfCoefficients
  rw [SignedWaveUpdate.coefficientBlock_velocity, SignedWaveUpdate.coefficientBlock_velocity,
    signed_common_amplitude_ratio request L n hx j]
  simp only [PeriodizedWaveBounds.CopyData.common,
    CorrectionStep.PeriodizedSignedParameters.copyData, SelectedSignedStageControls.parameters,
    LinearWaveBounds.WaveCoefficients.withCutoff, cutAmplitude, Pi.smul_apply, Complex.real_smul,
    ← mul_assoc, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, add_zero, sub_zero]
  ring

/-! ## Individual primary modes on the common cover -/

/-- Each primary tangent mode on the common cover is `Q n ^ A h` times the view tangent. -/
private theorem primary_mode_view (n : ℕ) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain)
    (l : Label B N0 × Fin 2) (Y : Plane) (theta : ℝ) (i : Fin 3) :
    (SelectedInitialization.tangentBlock l).oscillation n ((x.1, (x.2.1, Y)), theta) i =
      ChartScales.Q n ^ CoordinateAlgebra.A h * viewTangent n x l Y theta i := by
  rw [SelectedInitialization.tangentBlock_represents]
  have hr := ((BaseContextAssembly.nativeStrip_mem nominal standardRegion x).mp hx).2
  have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
  have hR := BaseContextAssembly.nativeStrip_radius nominal standardRegion hx
  have hrad : PrimaryTargetBounds.profileRadius h (nativePoint n x l.1) ∈
      Ioo (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal) := by
    rwa [nativePoint_profileRadius n hT hR]
  unfold SelectedInitialization.primaryPiece
  rw [piece_tangent_representation,
    absoluteTangent_eq l.2 l.1 (toAbsolute n (x.1, (x.2.1, Y)), theta) hrad]
  rfl

/-- On the common cover a product of two primary tangent modes is `(Q n ^ A h) ^ 2` times the
product of the view tangents. -/
private theorem primary_product_view (n : ℕ) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain)
    (l m : Label B N0 × Fin 2) (Y : Plane) (theta : ℝ) (i : Fin 2) :
    (SelectedInitialization.tangentBlock l).oscillation n ((x.1, (x.2.1, Y)), theta) 0 *
      (SelectedInitialization.tangentBlock m).oscillation n ((x.1, (x.2.1, Y)), theta) i.succ =
      (ChartScales.Q n ^ CoordinateAlgebra.A h) ^ 2 *
        (viewTangent n x l Y theta 0 * viewTangent n x m Y theta i.succ) := by
  rw [primary_mode_view n hx, primary_mode_view n hx]
  ring

/-- Distinct primary labels have zero cross products on the common cover. -/
private theorem primary_cross_zero (n : ℕ) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain)
    {l m : Label B N0 × Fin 2} (hlm : l ≠ m)
    (Y : Plane) (theta : ℝ) (i : Fin 2) :
    (SelectedInitialization.tangentBlock l).oscillation n ((x.1, (x.2.1, Y)), theta) 0 *
      (SelectedInitialization.tangentBlock m).oscillation n ((x.1, (x.2.1, Y)), theta) i.succ =
      0 := by
  rw [primary_product_view n hx, viewTangent_cross_zero n hx hlm Y theta i, mul_zero]

/-- The diagonal primary products are continuous in the angle and their angular means are continuous
on the torus. -/
private theorem primary_diagonal_continuous (n : ℕ) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain)
    (l : Label B N0 × Fin 2) (hl : l ∈ activeLabels standardRegion B N0 n) (i : Fin 2) :
    (∀ Y, Continuous (fun theta ↦
      (SelectedInitialization.tangentBlock l).oscillation n ((x.1, (x.2.1, Y)), theta) 0 *
      (SelectedInitialization.tangentBlock l).oscillation n ((x.1, (x.2.1, Y)), theta) i.succ)) ∧
    Continuous (fun Y ↦ SmoothLoop.angularMean (fun theta ↦
      (SelectedInitialization.tangentBlock l).oscillation n ((x.1, (x.2.1, Y)), theta) 0 *
      (SelectedInitialization.tangentBlock l).oscillation n ((x.1, (x.2.1, Y)), theta)
        i.succ)) := by
  have hc := viewTangent_diagonal_continuous n hx l hl i
  simp_rw [primary_product_view n hx l l]
  constructor
  · intro Y
    exact continuous_const.mul (hc.1 Y)
  · simp_rw [SmoothLoop.angularMean_const_mul]
    exact continuous_const.mul hc.2

/-- The double average of a diagonal primary product is the squared primary amplitude times a matrix
entry. -/
private theorem primary_diagonal_average (n : ℕ) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain)
    (L : Label B N0) (hL : L ∈ unsignedLabels B N0 n) (j i : Fin 2) :
    PartitionedCovariance.doubleAverage (fun Y theta ↦
      (SelectedInitialization.tangentBlock (L, j)).oscillation n ((x.1, (x.2.1, Y)), theta) 0 *
      (SelectedInitialization.tangentBlock (L, j)).oscillation n ((x.1, (x.2.1, Y)), theta)
        i.succ) =
      (PartitionedCovariance.amplitude (ChartScales.epsilon h n)
        (spatialMask L (nativePoint n x L)) (commonMatrix L n x) (commonTarget L n x) j) ^ 2 *
        commonMatrix L n x i j := by
  by_cases hm : spatialMask L (nativePoint n x L) = 0
  · simp only [primary_mode_view n hx, viewTangent, physicalTangentMode_zero_of_mask j L _ hm,
      Pi.zero_apply, mul_zero, PartitionedCovariance.doubleAverage, SmoothLoop.angularMean,
      TorusAverages.squareAverage, intervalIntegral.integral_zero, zero_div,
      PartitionedCovariance.amplitude, hm, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]
  have hT := BaseContextAssembly.nativeStrip_time nominal standardRegion hx
  have hp := spatialMask_carrier L (nativePoint_time n hT L) hm
  let P := (sourcePair L (nativePoint n x L) hp).pairData
  have hmat : P.matrix = commonMatrix L n x := by
    rw [← PrimaryFieldAssembly.SourcePair.sourceMatrix_eq, sourcePair_matrix]
    rfl
  simp_rw [primary_product_view n hx (L, j) (L, j)]
  rw [PartitionedCovariance.doubleAverage_const_mul]
  simp only [viewTangent, physicalTangentMode_eq_slot j L _ hp]
  rw [pair_diagonal_common P vectors_det (active_cover_le n hL), hmat]
  rw [primary_scalar_common, velocityScale_eq]
  change _ = (_ * PartitionedCovariance.amplitude _ _ _ _ j) ^ 2 * _
  simp only [PartitionedCovariance.amplitude, commonMatrix, spatialMask]
  rw [show referenceTarget L n x = (fun i ↦ PrimaryTargetBounds.leadingTarget modulation
    (nativePoint n x L) i) from rfl]
  ring

/-! ## The requested field and its finite covariance sum -/

/-- The full signed request of the current state on the initialization strip. -/
noncomputable def currentRequest (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point) : ℕ → FullPoint → Vec2 :=
  LocalSignedRequest.fullRequest SelectedInitialization.geometry.strip
    SelectedInitialization.geometry.patch SelectedInitialization.geometry.coord c u

/-- The signed tangent block of a label for the current request. -/
noncomputable def signedBlock (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point) (l : Label B N0 × Fin 2) :=
  (SelectedSignedStageControls.parameters l).tangentBlock SelectedInitialization.geometry.strip
    (currentRequest c u)

/-- The sum of the primary tangent oscillations over active labels. -/
noncomputable def primaryField (B N0 : ℕ) : CorrectionState.Oscillation Point :=
  LabelSumBounds.fieldSum (activeLabels standardRegion B N0)
    (fun l ↦ (SelectedInitialization.tangentBlock l).oscillation)

/-- The sum of the signed tangent oscillations over active labels. -/
noncomputable def signedField (B N0 : ℕ) (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point) : CorrectionState.Oscillation Point :=
  LabelSumBounds.fieldSum (activeLabels standardRegion B N0)
    (fun l ↦ (signedBlock c u l).oscillation)

/-- The symmetric cross tensor of the primary and signed fields. -/
noncomputable def meanCross (B N0 : ℕ) (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point) : CorrectionState.Tensor Point :=
  LabelSumBounds.symmetricCovariance (primaryField B N0) (signedField B N0 c u)

/-- On the common cover each signed tangent oscillation is the signed ratio times the primary
one. -/
private theorem signedBlock_fiber (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point) (l : Label B N0 × Fin 2)
    (n : ℕ) {x : Point} (hx : x ∈ SelectedInitialization.geometry.strip.domain)
    (Y : Plane) (theta : ℝ) (i : Fin 3) :
    (signedBlock c u l).oscillation n ((x.1, (x.2.1, Y)), theta) i =
      signedRatio (currentRequest c u) l.1 n x l.2 *
        (SelectedInitialization.tangentBlock l).oscillation n ((x.1, (x.2.1, Y)), theta) i := by
  rw [signedBlock, signed_tangent_ratio (currentRequest c u) l.1 n
    (SignedMeanGain.Geometry.strip_fiber SelectedInitialization.geometry hx Y)]
  rfl

/-- The symmetric cross on the common cover is a sum over active labels of twice the signed ratio
times the diagonal primary product. -/
private theorem cross_diagonal (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point) (n : ℕ) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain)
    (Y : Plane) (theta : ℝ) (i : Fin 2) :
    primaryField B N0 n ((x.1, (x.2.1, Y)), theta) 0 *
        signedField B N0 c u n ((x.1, (x.2.1, Y)), theta) i.succ +
      signedField B N0 c u n ((x.1, (x.2.1, Y)), theta) 0 *
        primaryField B N0 n ((x.1, (x.2.1, Y)), theta) i.succ =
    ∑ l ∈ activeLabels standardRegion B N0 n,
      (2 * signedRatio (currentRequest c u) l.1 n x l.2) *
        ((SelectedInitialization.tangentBlock l).oscillation n ((x.1, (x.2.1, Y)), theta) 0 *
         (SelectedInitialization.tangentBlock l).oscillation n ((x.1, (x.2.1, Y)), theta)
           i.succ) := by
  classical
  simp only [primaryField, signedField, LabelSumBounds.fieldSum,
    signedBlock_fiber c u _ n hx]
  rw [PartitionedCovariance.sum_product_diagonal,
    PartitionedCovariance.sum_product_diagonal, ← Finset.sum_add_distrib]
  · apply Finset.sum_congr rfl
    intro l _
    ring
  · intro l _ m _ hlm
    rw [mul_assoc, primary_cross_zero n hx hlm, mul_zero]
  · intro l _ m _ hlm
    rw [mul_left_comm, primary_cross_zero n hx hlm, mul_zero]

/-- The mean of the cross is the corresponding sum of squared primary amplitudes times matrix
entries. -/
private theorem cross_average_sum (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point) (n : ℕ) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain) (i : Fin 2) :
    StateMomentBalances.meanBar (meanCross B N0 c u 0 i.succ) n x =
      ∑ l ∈ activeLabels standardRegion B N0 n,
        (2 * signedRatio (currentRequest c u) l.1 n x l.2) *
          ((PartitionedCovariance.amplitude (ChartScales.epsilon h n)
            (spatialMask l.1 (nativePoint n x l.1))
            (commonMatrix l.1 n x) (commonTarget l.1 n x) l.2) ^ 2 *
            commonMatrix l.1 n x i l.2) := by
  rw [meanCross, SignedMeanGain.meanBar_symmetricCovariance
    (primaryField B N0) (signedField B N0 c u)
    (LabelSumBounds.fieldSum_angularContinuous _ _
      (fun _ ↦ LabelSumBounds.block_angularContinuous _))
    (LabelSumBounds.fieldSum_angularContinuous _ _
      (fun _ ↦ LabelSumBounds.block_angularContinuous _))]
  simp_rw [cross_diagonal c u n hx]
  rw [PartitionedCovariance.doubleAverage_sum]
  · apply Finset.sum_congr rfl
    intro l hl
    rw [PartitionedCovariance.doubleAverage_const_mul, primary_diagonal_average n hx]
    rw [activeLabels_product] at hl
    exact (Finset.mem_product.mp hl).1
  · intro l hl Y
    exact continuous_const.mul ((primary_diagonal_continuous n hx l hl i).1 Y)
  · intro l hl
    simp_rw [SmoothLoop.angularMean_const_mul]
    exact continuous_const.mul (primary_diagonal_continuous n hx l hl i).2

/-- Summing over the two signs reconstructs `epsilon * mask ^ 2` times the request. -/
private theorem pair_signed_reconstruction (request : ℕ → FullPoint → Vec2)
    (L : Label B N0) (n : ℕ) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain) (i : Fin 2) :
    ∑ j : Fin 2,
      (2 * signedRatio request L n x j) *
        ((PartitionedCovariance.amplitude (ChartScales.epsilon h n)
          (spatialMask L (nativePoint n x L)) (commonMatrix L n x) (commonTarget L n x) j) ^ 2 *
          commonMatrix L n x i j) =
      ChartScales.epsilon h n * spatialMask L (nativePoint n x L) ^ 2 * request n (x, 0) i := by
  by_cases hm : spatialMask L (nativePoint n x L) = 0
  · simp [PartitionedCovariance.amplitude, hm]
  have hcone := commonTarget_cone L n hx hm
  have hrec := SignedCovariance.cross_reconstruct_component
    (commonMatrix L n x) (commonTarget L n x) (request n (x, 0)) hcone i
  have heps := Real.sq_sqrt (ChartScales.epsilon_pos h n).le
  rw [← hrec]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have ha := ne_of_gt (hcone.amplitudes_pos j)
  unfold signedRatio PartitionedCovariance.amplitude
  simp only [mul_pow, heps]
  field_simp

/-! ## Exact physical partition factor, and exact cancellation on its tail -/

/-- The mean of the cross is the partition factor times the requested stress. -/
private theorem requested_cross_factor (B N0 : ℕ) (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point) (n : ℕ) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain) (i : Fin 2) :
    StateMomentBalances.meanBar (meanCross B N0 c u 0 i.succ) n x =
      partitionFactor B N0 n x * LocalSignedRequest.requestedStress
        SelectedInitialization.geometry.patch SelectedInitialization.geometry.coord c u n x i := by
  rw [cross_average_sum c u n hx i, activeLabels_product,
    Finset.product_eq_sprod, Finset.sum_product]
  simp_rw [pair_signed_reconstruction (currentRequest c u) _ n hx i]
  have he : ChartScales.epsilon h n * currentRequest c u n (x, 0) i =
      LocalSignedRequest.requestedStress SelectedInitialization.geometry.patch
        SelectedInitialization.geometry.coord c u n x i := by
    change ChartScales.epsilon h n * ((ChartScales.epsilon h n)⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ (ChartScales.epsilon_pos h n).ne', one_mul]
  rw [partitionFactor, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro L _
  rw [mul_right_comm, he, mul_comm]

/-- Beyond the prepared band cutoff the mean of the cross is the requested stress. The physical
scale, and so this threshold, is shared by every signed request made from the fixed primary
choice. -/
private theorem requested_cross_tail (B N0 : ℕ) (c : CorrectionState.Context Point)
    (u : CorrectionState.State Point) {n : ℕ}
    (hn : (choice B N0).prepared.N + 1 ≤ n) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain) (i : Fin 2) :
    StateMomentBalances.meanBar (meanCross B N0 c u 0 i.succ) n x =
      LocalSignedRequest.requestedStress SelectedInitialization.geometry.patch
        SelectedInitialization.geometry.coord c u n x i := by
  rw [requested_cross_factor B N0 c u n hx i,
    partitionFactor_eq_one B N0 n hx (physicalScale_tail B N0 hn hx), one_mul]

/-! ## Binding to the signed family of the correction cycle -/

open CorrectionStep CorrectionState

/-! The cycle field identity is stated without expanding its quantitative
`SignedFamily` proof object. Its coefficient projections are all that the
covariance uses. -/

section Family

variable {P : (Label B N0 × Fin 2) → ℕ → Point → ℝ} {α δ β η : ℝ}

/-- The cross tensor of a signed family equals `meanCross` once its primary block, tangent block and
labels agree. For `CycleParameters.signedFamily` these equalities are `rfl`. -/
private theorem family_cross_eq (c : Context Point) (u : State Point)
    (f : LabelSumBounds.SignedFamily SelectedInitialization.geometry.strip P α δ β η)
    (a : SignedMeanGain.Assembly f)
    (hprimary : f.primary = SelectedInitialization.tangentBlock)
    (htangent : f.tangent = signedBlock c u)
    (hlabels : a.labels = activeLabels standardRegion B N0) :
    SignedMeanGain.crossTensor f a = meanCross B N0 c u := by
  simp only [SignedMeanGain.crossTensor, SignedMeanGain.primaryField,
    SignedMeanGain.tangentField, hprimary, htangent, hlabels]
  rfl

/-- Beyond the prepared band cutoff the cross tensor of such a signed family is the requested
stress. -/
theorem family_requested_cross_tail (c : Context Point) (u : State Point)
    (f : LabelSumBounds.SignedFamily SelectedInitialization.geometry.strip P α δ β η)
    (a : SignedMeanGain.Assembly f)
    (hprimary : f.primary = SelectedInitialization.tangentBlock)
    (htangent : f.tangent = signedBlock c u)
    (hlabels : a.labels = activeLabels standardRegion B N0) {n : ℕ}
    (hn : (choice B N0).prepared.N + 1 ≤ n) {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain) (i : Fin 2) :
    StateMomentBalances.meanBar (SignedMeanGain.crossTensor f a 0 i.succ) n x =
      LocalSignedRequest.requestedStress SelectedInitialization.geometry.patch
        SelectedInitialization.geometry.coord c u n x i := by
  rw [family_cross_eq c u f a hprimary htangent hlabels, requested_cross_tail B N0 c u hn hx i]

end Family

end NavierStokes.SelectedSignedMeanBinding
