/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Waves.ParticularRegularity
import NavierStokes.Actual.Particular.Dynamics
import NavierStokes.Actual.Particular.Coherence.Basic
import NavierStokes.Actual.Signed.Physical.Data
import NavierStokes.Actual.Mean.PotentialRealization
import NavierStokes.Actual.Particular.Data.CycleData
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Physical fields of the current-band particular solve

The particular copy solve `copyData` is evaluated at the current band `n`. Its native
potential and pressure are carried to cylindrical coordinates with the scales
`Q n ^ (-h)` and `Q n ^ (-2A)`, and then to Cartesian coordinates through a pointwise
polar angle `angle`. The angle has cuts, but the current coefficients have integer angular
frequency, so the Cartesian modes agree with every valid polar chart
(`localPotentialMode_germ_chart`). The cycle invariant gives smoothness of the modes on the
native domain and the native curl identity (`nativePotential_curl_of_invariant`), which
transports to the Cartesian curl (`localPotentialMode_curl_of_invariant`).

## Main definitions

* `copyData`: the particular copy solve at the current band.
* `nativePotential`, `nativePressure`: its native potential and pressure.
* `localPotentialMode`, `localPressureMode`: one label and harmonic in Cartesian coordinates.
* `localPotential`, `localPressure`: the sums over active labels and nonzero harmonics.

## Main results

* `localPotentialMode_germ_chart`: the Cartesian modes agree with every valid polar chart.
* `localModes_contDiffAt_of_invariant`: smoothness of the Cartesian modes under the cycle
  invariant.
* `nativePotential_curl_of_invariant`: the cylindrical curl of the native potential is the
  native velocity.
* `localPotentialMode_curl_of_invariant`: the Cartesian curl identity.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.7: the curl identity (7.38) and the physical potentials and pressures, the chart ones
  times `Q^{1/2−A}` and `Q^{−2A}`; Lemma 7.1: every `e^{ikmΦ}` is single-valued in `θ`.
-/

open NavierStokes.SelectedParticularStageControls (Label)

noncomputable section

namespace NavierStokes.SelectedCurrentParticularPhysical

open Set Function Filter ProblemStatement HarmonicCalculus
open CorrectionState CorrectionStep CorrectionInitialization
open scoped Topology ContDiff BigOperators

/-- Native wave coordinates. -/
abbrev Native := PhysicalParticularWave.WaveSpace

variable {B N0 : ℕ}

/-- The particular copy solve of label `l` and mode `j`, with the canonical parameters. -/
noncomputable def copyData (x : CycleState (Label B N0)) (l : Label B N0) (j : ℤ) :=
  (SelectedParticularStageControls.canonicalParameters l).copyData
    (SelectedParticularStageControls.assembly x l).context
    (SelectedParticularStageControls.assembly x l).state
    (SelectedParticularStageControls.assembly x l).carrierBlock
    (SelectedParticularStageControls.assembly x l).gaussianInput
    (SelectedParticularStageControls.assembly x l).aliasInput j

/-- With carrier frequencies, `copyData` is the copy solve of `SelectedParticularCoherence`. -/
theorem copyData_eq_coherence (x : CycleState (Label B N0)) (l : Label B N0) (j : ℤ)
    (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier CorrectionInitialization.SelectedPrimary.h n) :
    copyData x l j = SelectedParticularCoherence.copyData x l j := by
  unfold copyData SelectedParticularCoherence.copyData
  rw [SelectedParticularStageControls.parameters_eq_canonical x l hf]

/-- The native potential of the common coefficient, which includes every localized
copy cutoff. -/
noncomputable def nativePotential (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) : Native → ComplexVector :=
  (copyData x l j).common.curlPotential
    (UniformBlockBounds.nativeStrip SelectedParticularStageControls.associatedStrip)
    (SelectedParticularStageControls.directions (B := B)) n

/-- The native pressure mode. -/
noncomputable def nativePressure (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) : Native → ℂ :=
  mode ((copyData x l j).background.frequency n)
    ((copyData x l j).background.phase n) ((copyData x l j).common.pressure n)

/-- A pointwise polar angle of the radial projection. Its cuts disappear from periodic
fields by `periodic_cylinderPoint_eq_chart`. -/
noncomputable def angle (w : SpaceTime) : ℝ :=
  (PolarCharts.localChart
    (PhysicalWaveSum.chooseChart ‖PhysicalGraphBounds.radialProjection w‖
      (PhysicalGraphBounds.radialProjection w))
    (PhysicalGraphBounds.radialProjection w)).2

/-- Cylindrical coordinates of `w` with the chosen angle. -/
noncomputable def cylinderPoint (w : SpaceTime) : SpaceTime :=
  (w.1, AxisymmetricResidual.pack
    (PolarCharts.radius (PhysicalGraphBounds.radialProjection w)) (angle w) (w.2 2))

/-- The native point of `w` at the current band `n`. -/
noncomputable def nativePoint (n : ℕ) (w : SpaceTime) : Native :=
  PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h
    (ChartScales.Q n) (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n)
    (cylinderPoint w)

/-- The native potential in cylindrical coordinates, scaled by `Q n ^ (-h)`. -/
noncomputable def cylindricalPotential (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (z : SpaceTime) : ComplexVector :=
  (ChartScales.Q n) ^ (-CorrectionInitialization.SelectedPrimary.h) •
    nativePotential x l j n
      (PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h
        (ChartScales.Q n) (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n) z)

/-- The real native pressure in cylindrical coordinates, scaled by `Q n ^ (-2A)`. -/
noncomputable def cylindricalPressure (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (z : SpaceTime) : ℝ :=
  (ChartScales.Q n) ^ (-2 * CoordinateAlgebra.A CorrectionInitialization.SelectedPrimary.h) *
    (nativePressure x l j n
      (PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h
        (ChartScales.Q n) (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n) z)).re

/-- The potential of one label and harmonic, in Cartesian coordinates. -/
noncomputable def localPotentialMode (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (w : SpaceTime) : ℝ^3 :=
  PhysicalCurlCovariance.realVector
    (CartesianCopySource.rotationMap (PhysicalGraphBounds.radialProjection w)
      (cylindricalPotential x l j n (cylinderPoint w)))

/-- The pressure of one label and harmonic, in Cartesian coordinates. -/
noncomputable def localPressureMode (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (w : SpaceTime) : ℝ :=
  cylindricalPressure x l j n (cylinderPoint w)

/-- The potential at band `n`: the sum over active labels and nonzero harmonics. -/
noncomputable def localPotential (x : CycleState (Label B N0)) (n : ℕ) : VelocityField :=
  fun w ↦ ∑ l ∈ x.coefficients.labels n,
    ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      localPotentialMode x l j n w

/-- The pressure at band `n`: the sum over active labels and nonzero harmonics. -/
noncomputable def localPressure (x : CycleState (Label B N0)) (n : ℕ) : PressureField :=
  fun w ↦ ∑ l ∈ x.coefficients.labels n,
    ∑ j ∈ ParticularWaveAssembly.modes x.coefficients.residualBand,
      localPressureMode x l j n w

/-- The native potential is the curl-class vector potential of the common amplitude. -/
theorem nativePotential_eq (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) :
    nativePotential x l j n = CurlClassBounds.vectorPotential
      ((copyData x l j).background.frequency n) ((copyData x l j).background.radius n)
      ((SelectedParticularStageControls.directions (B := B)).radialField n)
      (fun _ ↦ (SelectedParticularStageControls.directions (B := B)).angular)
      ((SelectedParticularStageControls.directions (B := B)).axialField
        (UniformBlockBounds.nativeStrip SelectedParticularStageControls.associatedStrip) n)
      ((copyData x l j).background.phase n) ((copyData x l j).common.amplitude n) := rfl

/-- The Cartesian potential mode is the scaled rotated native potential at the native
point. -/
theorem localPotentialMode_eq (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (w : SpaceTime) :
    localPotentialMode x l j n w =
      (ChartScales.Q n) ^ (-CorrectionInitialization.SelectedPrimary.h) •
        PhysicalCurlCovariance.realVector
          (CartesianCopySource.rotationMap (PhysicalGraphBounds.radialProjection w)
            (nativePotential x l j n (nativePoint n w))) := by
  ext i
  fin_cases i <;> simp [localPotentialMode, cylindricalPotential, nativePoint,
    PhysicalCurlCovariance.realVector, Complex.real_smul]

/-! ## The polar angle is only a coordinate choice -/

/-- Off the axis, the radial projection lies in the domain of the chosen chart. -/
theorem chosenChart_valid {w : SpaceTime}
    (hw : PhysicalGraphBounds.radialProjection w ≠ 0) :
    PhysicalGraphBounds.radialProjection w ∈ PolarCharts.chartDomain
      ‖PhysicalGraphBounds.radialProjection w‖
      (PhysicalWaveSum.chooseChart ‖PhysicalGraphBounds.radialProjection w‖
        (PhysicalGraphBounds.radialProjection w)) := by
  apply PhysicalWaveSum.chooseChart_valid (b := ‖PhysicalGraphBounds.radialProjection w‖)
    (norm_pos_iff.mpr hw)
  refine ⟨by simp, ?_⟩
  change ‖PhysicalGraphBounds.radialProjection w‖ ≤ ‖PhysicalGraphBounds.radialProjection w‖
  exact le_rfl

/-- A field that is `2π`-periodic in the angle agrees at `cylinderPoint w` and at the
chart coordinates of `w`: the chosen angle and the chart angle have the same cosine and
sine. -/
theorem periodic_cylinderPoint_eq_chart {E : Type*} {f : SpaceTime → E}
    (hf : ∀ t r z : ℝ, Function.Periodic
      (fun θ ↦ f (t, AxisymmetricResidual.pack r θ z)) (2 * Real.pi))
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    f (cylinderPoint w) = f (PhysicalCurlCovariance.polarCoordinates a i w) := by
  have hr := SelectedSignedPhysicalData.chart_radius_pos ha i hw
  have hn : PhysicalGraphBounds.radialProjection w ≠ 0 := by
    intro hz
    simp only [hz, PolarCharts.radius, Prod.fst_zero, Prod.snd_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero] at hr
    exact (lt_irrefl 0) hr
  have hpolar : PolarCharts.polar
      (PolarCharts.radius (PhysicalGraphBounds.radialProjection w), angle w) =
      PhysicalGraphBounds.radialProjection w := by
    have hc := chosenChart_valid hn
    have hp : 0 < (PolarCharts.rotate
        (PhysicalWaveSum.chooseChart ‖PhysicalGraphBounds.radialProjection w‖
          (PhysicalGraphBounds.radialProjection w)) (PhysicalGraphBounds.radialProjection w)).1 :=
      lt_trans (by positivity : 0 < ‖PhysicalGraphBounds.radialProjection w‖ / 4) hc
    simpa only [PolarCharts.localChart_apply, angle] using PolarCharts.polar_localChart _ hp
  have he := hpolar.trans (PolarCharts.polar_chart ha i hw).symm
  rw [show PolarCharts.chart a i (PhysicalGraphBounds.radialProjection w) =
      (PolarCharts.radius (PhysicalGraphBounds.radialProjection w),
        (PhysicalCurlCovariance.polarInput a i w).2) from
      Prod.ext (SelectedSignedPhysicalData.chart_radius ha i hw) rfl] at he
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj
    (mul_left_cancel₀ hr.ne' (congrArg Prod.fst he))
    (mul_left_cancel₀ hr.ne' (congrArg Prod.snd he)))
  have hθ : angle w = (PhysicalCurlCovariance.polarInput a i w).2 + (k : ℝ) * (2 * Real.pi) := by
    linarith
  change f (w.1, AxisymmetricResidual.pack (PolarCharts.radius
      (PhysicalGraphBounds.radialProjection w)) (angle w) (w.2 2)) =
    f (w.1, AxisymmetricResidual.pack
      (PolarCharts.chart a i (PhysicalGraphBounds.radialProjection w)).1
      (PhysicalCurlCovariance.polarInput a i w).2 (w.2 2))
  rw [SelectedSignedPhysicalData.chart_radius ha i hw, hθ]
  exact (hf w.1 _ (w.2 2)).int_mul k _

/-! ## The current coefficients have integer angular frequency -/

/-- The cylindrical potential is `2π`-periodic in the angle: the native potential is
invariant under a full angular turn because the harmonic `j` has integer angular
frequency. -/
theorem cylindricalPotential_periodic (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier CorrectionInitialization.SelectedPrimary.h n)
    (n : ℕ) (t r z : ℝ) : Function.Periodic
      (fun θ ↦ cylindricalPotential x l j n (t, AxisymmetricResidual.pack r θ z))
      (2 * Real.pi) := by
  intro θ
  dsimp only
  unfold cylindricalPotential
  rw [← PhysicalParticularWave.angle_translate_pack, PhysicalParticularWave.nativeMap_add_angle]
  congr 1
  rw [nativePotential_eq, copyData_eq_coherence x l j hf]
  have hA := SelectedParticularDynamics.native_angular x l j n (0,0)
  have ha := (SelectedParticularDynamics.data x l j).common_amplitude_invariant
    (SelectedParticularStageControls.directions (B := B)).angular
    (fun m k ↦ (SelectedParticularDynamics.native_angular x l j m k).cutoff)
    (fun m k ↦ (SelectedParticularDynamics.native_angular x l j m k).amplitude) n
  have hK : (x.coefficients.blocks l).frequency n ≠ 0 := by
    rw [hf n]
    exact (Scaling.carrier_frequency_pos
      (ChartScales.epsilon_pos CorrectionInitialization.SelectedPrimary.h n)).ne'
  apply PhysicalCurlCovariance.vectorPotential_fullTurn
    (j * (x.coefficients.blocks l).angularFrequency n) hA.radius hA.radial_field
    (CopyAngularInvariance.Invariant.const _) (CopyAngularInvariance.Invariant.const _)
    (ParticularWaveAssembly.residualCarrier_affine
      (SelectedParticularStageControls.parameters x l).background
      (SelectedParticularStageControls.assembly x l).carrierBlock j n) ha
  change ((j : ℝ) * (x.coefficients.blocks l).frequency n) *
    ((x.coefficients.blocks l).angularFrequency n / (x.coefficients.blocks l).frequency n) = _
  push_cast
  field_simp

/-- On a valid chart, the Cartesian pressure mode is the chart pullback of the
cylindrical pressure. -/
theorem localPressureMode_eq_chart (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier CorrectionInitialization.SelectedPrimary.h n) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    localPressureMode x l j n w = cylindricalPressure x l j n
      (PhysicalCurlCovariance.polarCoordinates a i w) := by
  -- The cylindrical pressure is `2π`-periodic in the angle, for the same reason as the potential.
  refine periodic_cylinderPoint_eq_chart (fun t r z ↦ ?_) ha i hw
  have hturn (w : Native) : nativePressure x l j n (w + (2 * Real.pi) •
      (SelectedParticularStageControls.directions (B := B)).angular) =
      nativePressure x l j n w := by
    unfold nativePressure
    rw [copyData_eq_coherence x l j hf]
    have hp := SelectedParticularDynamics.common_pressure_invariant x l j n
    have hΦ := ParticularWaveAssembly.residualCarrier_affine
      (SelectedParticularStageControls.parameters x l).background
      (SelectedParticularStageControls.assembly x l).carrierBlock j n
    have hK : (x.coefficients.blocks l).frequency n ≠ 0 := by
      rw [hf n]
      exact (Scaling.carrier_frequency_pos
        (ChartScales.epsilon_pos CorrectionInitialization.SelectedPrimary.h n)).ne'
    change mode ((j : ℝ) * (x.coefficients.blocks l).frequency n) _ _ _ = _
    have hp' : CopyAngularInvariance.Invariant
        (SelectedParticularStageControls.directions (B := B)).angular
        ((SelectedParticularCoherence.copyData x l j).common.pressure n) := hp
    have hΦ' : CopyAngularInvariance.AffinePhase
        (SelectedParticularStageControls.directions (B := B)).angular
        (((x.coefficients.blocks l).angularFrequency n : ℝ) / (x.coefficients.blocks l).frequency n)
        ((SelectedParticularCoherence.copyData x l j).background.phase n) := hΦ
    rw [CopyAngularInvariance.mode_translate hp' hΦ']
    have he : HarmonicCalculus.phaseFactor ((j : ℝ) * (x.coefficients.blocks l).frequency n) *
        ((((x.coefficients.blocks l).angularFrequency n : ℝ) /
          (x.coefficients.blocks l).frequency n * (2 * Real.pi) : ℝ) : ℂ) =
        ((j * (x.coefficients.blocks l).angularFrequency n : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I) := by
      unfold HarmonicCalculus.phaseFactor
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hK]
    rw [he, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rfl
  intro θ
  dsimp only
  unfold cylindricalPressure
  rw [← PhysicalParticularWave.angle_translate_pack, PhysicalParticularWave.nativeMap_add_angle]
  exact congrArg (fun v : ℂ ↦ (ChartScales.Q n) ^
    (-2 * CoordinateAlgebra.A CorrectionInitialization.SelectedPrimary.h) * v.re) (hturn _)

/-- On a valid chart, the Cartesian potential mode is, near `w`, the chart pullback of the
cylindrical potential. -/
private theorem localPotentialMode_germ_chart (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier CorrectionInitialization.SelectedPrimary.h n) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a i) :
    localPotentialMode x l j n =ᶠ[𝓝 w]
      PhysicalCurlCovariance.cartesianPotential a i (cylindricalPotential x l j n) := by
  filter_upwards [(SelectedMeanPotentialRealization.cartesianDomain_open a i).mem_nhds hw] with y hy
  unfold localPotentialMode
  rw [periodic_cylinderPoint_eq_chart (cylindricalPotential_periodic x l j hf n) ha i hy]
  ext k
  rw [PhysicalCurlCovariance.realVector_apply, SelectedSignedPhysicalData.cartesian_rotation]
  exact SelectedSignedPhysicalData.rotateCoefficient_chart_re ha i hy _ k

/-! ## Native smoothness and its exact physical transport -/

/-- The native domain of the particular chart over the standard region. -/
noncomputable def nativeDomain : Set Native :=
  SelectedWaveRegularity.nativeDomain SelectedWaveRegularity.particularChart
    CorrectionInitialization.SelectedPrimary.standardRegion

/-- The native domain is open. -/
theorem isOpen_nativeDomain : IsOpen nativeDomain :=
  SelectedWaveRegularity.nativeDomain_open SelectedWaveRegularity.particularChart
    CorrectionInitialization.SelectedPrimary.standardRegion

/-- The common amplitude and pressure vanish on the native domain outside the open radial
interval. -/
def RawBoundaryZero (x : CycleState (Label B N0)) (l : Label B N0) (j : ℤ) : Prop :=
  ∀ n z, z ∈ nativeDomain →
    SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm z) ∉
      Ioo (PrimaryTargetBounds.leftRadius CorrectionInitialization.SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius CorrectionInitialization.SelectedPrimary.nominal) →
    (copyData x l j).common.amplitude n z = 0 ∧ (copyData x l j).common.pressure n z = 0

/-- The native potential and the real native pressure are smooth on the native domain. -/
private theorem native_contDiffOn (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (hphase : (copyData x l j).background.phase =
      (SelectedParticularStageControls.background l).phase) {α β : ℝ}
    (ha : WeightedClasses.MemClass SelectedWaveRegularityData.particularFullStrip
      (fun _ z ↦ Real.sqrt (SelectedWaveRegularityData.particularFullStrip.zeta z)) α
      (copyData x l j).common.amplitude)
    (hp : WeightedClasses.MemClass SelectedWaveRegularityData.particularFullStrip
      (fun _ z ↦ Real.sqrt (SelectedWaveRegularityData.particularFullStrip.zeta z)) β
      (copyData x l j).common.pressure)
    (hz : RawBoundaryZero x l j) (n : ℕ) :
    ContDiffOn ℝ ∞ (nativePotential x l j n) nativeDomain ∧
    ContDiffOn ℝ ∞ (fun z ↦ (nativePressure x l j n z).re) nativeDomain := by
  let A := SelectedParticularStageControls.assembly x l
  refine ⟨?_, ?_⟩
  · have hzero := fun m z hm hr ↦ (hz m z hm hr).1
    have hnormal := SelectedWaveRegularityData.particular_normal_smooth l
      A.context A.state A.carrierBlock A.gaussianInput A.aliasInput j hphase ha hzero n
    have hphi := SelectedWaveRegularityData.particular_phase_smooth l
      A.context A.state A.carrierBlock A.gaussianInput A.aliasInput j hphase n
    apply SelectedWaveRegularityData.particular_smooth_of_positive_or_zero
    · apply contDiffOn_pi.mpr
      intro i
      exact HarmonicCalculus.contDiffOn_mode _ hphi
        (contDiffOn_pi.mp ((hnormal.mono (fun _ ↦ And.left)).const_smul
          (CurlClassBounds.inverseCarrier ((copyData x l j).background.frequency n))) i)
    · intro z hm hr
      filter_upwards [SelectedWaveRegularityData.particular_zero_germ _ hzero n hm
        (SelectedWaveRegularityData.radius_notMem_Icc_of_nonpos hm hr)] with y hy
      rw [nativePotential_eq]
      ext i
      simp only [CurlClassBounds.vectorPotential, vectorMode, mode, CurlClassBounds.coefficient,
        hy, PeriodizedWaveBounds.normalCoefficient_zero, smul_zero, Pi.zero_apply, zero_mul]
  · have hs := SelectedWaveRegularityData.particular_mode_pressure_smooth l
      A.context A.state A.carrierBlock A.gaussianInput A.aliasInput j hphase hp
      (fun m z hm hr ↦ (hz m z hm hr).2) n
    have he := hs.comp (s := nativeDomain)
      SelectedWaveRegularity.particularChart.symm.contDiff.contDiffOn (fun _ hx ↦ hx)
    simp only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] at he
    exact he

/-- The native map is smooth off the axis. -/
private theorem nativeMap_contDiffAt (n : ℕ) {z : SpaceTime} (hr : 0 < z.2 0) :
    ContDiffAt ℝ ∞ (PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h
      (ChartScales.Q n) (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n)) z := by
  apply PhysicalParticularWave.waveEquiv.contDiff.contDiffAt.comp
  exact (PhysicalResidualBridge.commonGraph (ChartScales.Q n)
    CorrectionInitialization.SelectedPrimary.h
    (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n)).map_smoothAt
      (mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) hr).ne'

/-- On a valid chart, the Cartesian potential mode is smooth where the native image lies
in the native domain. -/
private theorem localPotentialMode_contDiffAt_of_native (x : CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier CorrectionInitialization.SelectedPrimary.h n) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a i)
    (hP : ContDiffAt ℝ ∞ (nativePotential x l j n)
      (PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h
        (ChartScales.Q n) (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n)
        (PhysicalCurlCovariance.polarCoordinates a i w))) :
    ContDiffAt ℝ ∞ (localPotentialMode x l j n) w := by
  have hz := SelectedMeanPotentialRealization.polarCoordinates_valid ha i hw
  exact (PhysicalCurlCovariance.cartesianPotential_smoothAt ha i
    ((hP.comp _ (nativeMap_contDiffAt n hz.1)).const_smul _)).congr_of_eventuallyEq
      (localPotentialMode_germ_chart x l j hf n ha i hw)

/-- When carriers are preserved, the copy phase is the background phase. -/
private theorem copyData_phase {x : CycleState (Label B N0)}
    (hx : SelectedParticularStageControls.PreservesCarriers x) (l : Label B N0) (j : ℤ) :
    (copyData x l j).background.phase = (SelectedParticularStageControls.background l).phase := by
  rw [copyData_eq_coherence x l j (SelectedParticularStageControls.preserves_frequency hx l)]
  exact SelectedParticularDynamics.data_phase hx l j

/-- The native image of the chart coordinates lies in the native domain exactly when the
native point does. -/
theorem nativeMap_polar_mem_iff (n : ℕ) (a : ℝ) (i : PolarCharts.Index) (w : SpaceTime) :
    PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h (ChartScales.Q n)
      (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n)
      (PhysicalCurlCovariance.polarCoordinates a i w) ∈ nativeDomain ↔
    nativePoint n w ∈ nativeDomain := by
  change ((PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h
      (ChartScales.Q n) (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n)
      (PhysicalCurlCovariance.polarCoordinates a i w)).1.1.2 ∈
      CorrectionInitialization.SelectedPrimary.standardRegion.carrier ∧ True) ↔
    ((nativePoint n w).1.1.2 ∈
      CorrectionInitialization.SelectedPrimary.standardRegion.carrier ∧ True)
  simp only [PhysicalParticularWave.nativeMap, PhysicalParticularWave.waveEquiv_apply,
    PhysicalResidualBridge.ScaledGraph.map, PhysicalCurlCovariance.polarCoordinates,
    AxisymmetricResidual.pack_two, nativePoint, cylinderPoint]

/-! ## Smoothness from the cycle invariant -/

/-- The cycle invariant gives the boundary zero condition. -/
private theorem rawBoundaryZero_of_invariant {x : CycleState (SelectedInitialization.Index B N0)}
    {σ : ℝ} (H : SelectedParticularCycleData.Invariant σ x) (l : SelectedInitialization.Index B N0)
    (j : ℤ) :
    RawBoundaryZero (SelectedCycleParameters.particularState x) (l.2,l.1) j :=
  fun n _ hz hr ↦ SelectedParticularCycleData.native_common_boundary H l j n hz hr

/-- Under the cycle invariant, the native potential and real pressure are smooth on the
native domain. -/
theorem native_smooth_of_invariant {x : CycleState (SelectedInitialization.Index B N0)} {σ : ℝ}
    (H : SelectedParticularCycleData.Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : SelectedInitialization.Index B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ) :
    ContDiffOn ℝ ∞ (nativePotential (SelectedCycleParameters.particularState x) (l.2,l.1) j n)
      nativeDomain ∧
    ContDiffOn ℝ ∞ (fun z ↦ (nativePressure (SelectedCycleParameters.particularState x)
      (l.2,l.1) j n z).re) nativeDomain := by
  have hp : (copyData (SelectedCycleParameters.particularState x) (l.2,l.1) j).background.phase =
      (SelectedParticularStageControls.background (l.2,l.1)).phase :=
    SelectedParticularCycleData.native_phase H l j
  exact native_contDiffOn _ _ j hp (SelectedParticularCycleData.native_raw_class H hN l j hj)
    (SelectedParticularCycleData.native_pressure_class H hN l j hj)
    (rawBoundaryZero_of_invariant H l j) n

/-- Under the cycle invariant, the Cartesian modes are smooth on valid charts with native
image in the native domain. -/
theorem localModes_contDiffAt_of_invariant
    {x : CycleState (SelectedInitialization.Index B N0)} {σ : ℝ}
    (H : SelectedParticularCycleData.Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : SelectedInitialization.Index B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a i)
    (hm : nativePoint n w ∈ nativeDomain) :
    ContDiffAt ℝ ∞
        (localPotentialMode (SelectedCycleParameters.particularState x) (l.2,l.1) j n) w ∧
      ContDiffAt ℝ ∞
        (localPressureMode (SelectedCycleParameters.particularState x) (l.2,l.1) j n) w := by
  have hh := native_smooth_of_invariant H hN l j hj n
  have hm' := (nativeMap_polar_mem_iff n a i w).mpr hm
  have hf := SelectedParticularDynamics.preserves_frequency
    (SelectedParticularCycleData.preservesCarriers H) (l.2,l.1)
  refine ⟨localPotentialMode_contDiffAt_of_native _ _ j hf n ha i hw
    (hh.1.contDiffAt (isOpen_nativeDomain.mem_nhds hm')), ?_⟩
  -- The pressure mode is the chart pullback of the cylindrical pressure.
  have hz := SelectedMeanPotentialRealization.polarCoordinates_valid ha i hw
  refine ((show ContDiffAt ℝ ∞ (cylindricalPressure _ (l.2,l.1) j n) _ from
    contDiffAt_const.mul ((hh.2.contDiffAt (isOpen_nativeDomain.mem_nhds hm')).comp _
      (nativeMap_contDiffAt n hz.1))).comp w
    (PhysicalCurlCovariance.polarCoordinates_smooth ha i).contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(SelectedMeanPotentialRealization.cartesianDomain_open a i).mem_nhds hw] with y hy
  exact localPressureMode_eq_chart _ _ j hf n ha i hy

/-- Under the cycle invariant, the potential and pressure sums are smooth on valid charts
with native image in the native domain. -/
theorem localFields_contDiffAt_of_invariant
    {x : CycleState (SelectedInitialization.Index B N0)} {σ : ℝ}
    (H : SelectedParticularCycleData.Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ SelectedMeanPotentialRealization.cartesianDomain a i)
    (hm : nativePoint n w ∈ nativeDomain) :
    ContDiffAt ℝ ∞ (localPotential (SelectedCycleParameters.particularState x) n) w ∧
    ContDiffAt ℝ ∞ (localPressure (SelectedCycleParameters.particularState x) n) w := by
  constructor <;> apply ContDiffAt.sum <;> intro l _ <;>
    apply ContDiffAt.sum <;> intro j hj
  · exact (localModes_contDiffAt_of_invariant H hN (l.2,l.1) j
      ((ParticularWaveAssembly.mem_modes _ _).mp hj).1 n ha i hw hm).1
  · exact (localModes_contDiffAt_of_invariant H hN (l.2,l.1) j
      ((ParticularWaveAssembly.mem_modes _ _).mp hj).1 n ha i hw hm).2

/-! ## The native curl identity -/

/-- The native velocity mode of the corrected common amplitude. -/
noncomputable def nativeVelocity (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) : Native → ComplexVector :=
  vectorMode ((copyData x l j).background.frequency n) ((copyData x l j).background.phase n)
    (((copyData x l j).commonCorrected
      (UniformBlockBounds.nativeStrip SelectedParticularStageControls.associatedStrip)
      (SelectedParticularStageControls.directions (B := B))).amplitude n)

/-- Points of the native domain with radius in the open interval lie in the native strip. -/
theorem nativeStrip_mem {z : Native} (hz : z ∈ nativeDomain)
    (hr : SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm z) ∈
      Ioo (PrimaryTargetBounds.leftRadius CorrectionInitialization.SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius CorrectionInitialization.SelectedPrimary.nominal)) :
    z ∈ (UniformBlockBounds.nativeStrip
        SelectedParticularStageControls.associatedStrip).domain := by
  change SelectedWaveRegularity.particularChart.symm z ∈
    SelectedSignedStageControls.fullStrip.domain
  rw [SelectedWaveRegularityData.strip_domain_eq]
  exact ⟨hz,hr⟩

/-- On the native strip, the common amplitude is orthogonal to the normal. -/
private theorem common_tangent_on_strip (x : CycleState (Label B N0))
    (hx : SelectedParticularStageControls.PreservesCarriers x)
    (hs : SelectedParticularStageControls.InputSupport x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    {α : ℝ} (j : ℤ) (hj : j ≠ 0)
    (H : LabelSumBounds.UniformWaveClass
      (CommonCoverClass.sourceStrip
        (SelectedParticularControl.angleStrip SelectedParticularStageControls.slowStrip))
      SelectedParticularStageControls.nativeEnvelope α
      (SelectedParticularStageControls.currentSource x j))
    (l : Label B N0) (n : ℕ) {z : Native}
    (hz : z ∈
      (UniformBlockBounds.nativeStrip SelectedParticularStageControls.associatedStrip).domain) :
    normalDot ((copyData x l j).background.normal
        (UniformBlockBounds.nativeStrip SelectedParticularStageControls.associatedStrip)
        (SelectedParticularStageControls.directions (B := B)) n z)
      ((copyData x l j).common.amplitude n z) = 0 := by
  rw [copyData_eq_coherence x l j (SelectedParticularStageControls.preserves_frequency hx l)]
  let S := SelectedParticularDynamics.supportData x hs hN l j
  change normalDot ((SelectedParticularDynamics.data x l j).background.normal
      (UniformBlockBounds.nativeStrip SelectedParticularStageControls.associatedStrip)
      (SelectedParticularStageControls.directions (B := B)) n z)
    ((SelectedParticularDynamics.data x l j).common.amplitude n z) = 0
  by_cases he : ∃ k, z ∈ S.cells.carrier n k
  · obtain ⟨k,hk⟩ := he
    rw [((SelectedParticularDynamics.data x l j).common_amplitude_germ
      S.cells S.cutoff_support n hk).eq_of_nhds]
    rcases S.localized_alternative hz hk with hc | ⟨ha,_⟩
    · have ht := (SelectedParticularDynamics.native_tangency_germ hx j hj H l n k hc).eq_of_nhds
      change normalDot _ ((SelectedParticularDynamics.data x l j).cutoff n k z •
        (SelectedParticularDynamics.data x l j).amplitude n k z) = 0
      have hlin (N : ℝ^3) (a : ComplexVector) (c : ℝ) :
          normalDot N (c • a) = (c : ℂ) * normalDot N a := by
        simp only [normalDot, Pi.smul_apply, Complex.real_smul]
        ring
      rw [hlin, ht, mul_zero]
    · rw [ha.eq_of_nhds]
      simp [normalDot]
  · rw [((SelectedParticularDynamics.data x l j).common_zero_germs
      S.cells S.cutoff_support (not_exists.mp he)).1.eq_of_nhds]
    simp [normalDot]

/-- The normal is nonzero on the positive native region. -/
private theorem native_normal_ne {x : CycleState (Label B N0)}
    (hx : SelectedParticularStageControls.PreservesCarriers x) (l : Label B N0) (j : ℤ) (n : ℕ)
    {z : Native} (hz : z ∈ SelectedWaveRegularityData.particularPositive) :
    (copyData x l j).background.normal
      (UniformBlockBounds.nativeStrip SelectedParticularStageControls.associatedStrip)
      (SelectedParticularStageControls.directions (B := B)) n z ≠ 0 := by
  unfold LinearWaveBounds.WaveCoefficients.normal
  rw [copyData_phase hx l j]
  change (SelectedParticularStageControls.background l).normal
    SelectedWaveRegularityData.particularFullStrip
    (SelectedParticularStageControls.directions (B := B)) n z ≠ 0
  rw [SelectedWaveRegularityData.particular_native_normal l n hz]
  exact SelectedPrimaryCoherence.piece_normal_ne
    CorrectionInitialization.SelectedPrimary.standardRegion l.1 l.2 n hz.2

/-- On the positive native region, the cylindrical curl of the native potential is the
native velocity. At the radial faces the zero amplitude gives tangency, and the weighted
extension supplies the derivatives of the normal coefficient. -/
private theorem nativePotential_curl_of_invariant
    {x : CycleState (SelectedInitialization.Index B N0)} {σ : ℝ}
    (H : SelectedParticularCycleData.Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : SelectedInitialization.Index B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ)
    {z : Native} (hz : z ∈ SelectedWaveRegularityData.particularPositive) :
    CurlClassBounds.cylindricalCurl
      ((copyData (SelectedCycleParameters.particularState x) (l.2,l.1) j).background.radius n)
      ((SelectedParticularStageControls.directions (B := B)).radialField n)
      (fun _ ↦ (SelectedParticularStageControls.directions (B := B)).angular)
      ((SelectedParticularStageControls.directions (B := B)).axialField
        (UniformBlockBounds.nativeStrip SelectedParticularStageControls.associatedStrip) n)
      (nativePotential (SelectedCycleParameters.particularState x) (l.2,l.1) j n) z =
    nativeVelocity (SelectedCycleParameters.particularState x) (l.2,l.1) j n z := by
  let y := SelectedCycleParameters.particularState x
  have hx : SelectedParticularStageControls.PreservesCarriers y :=
    SelectedParticularCycleData.preservesCarriers H
  have hphase := copyData_phase hx (l.2,l.1) j
  have hzero := fun m w hm hr ↦
    (rawBoundaryZero_of_invariant H l j m w hm hr).1
  have hnormal := SelectedWaveRegularityData.particular_normal_smooth (l.2,l.1)
    (SelectedParticularStageControls.assembly y (l.2,l.1)).context
    (SelectedParticularStageControls.assembly y (l.2,l.1)).state
    (SelectedParticularStageControls.assembly y (l.2,l.1)).carrierBlock
    (SelectedParticularStageControls.assembly y (l.2,l.1)).gaussianInput
    (SelectedParticularStageControls.assembly y (l.2,l.1)).aliasInput j hphase
    (SelectedParticularCycleData.native_raw_class H hN l j hj) hzero n
  have hphi := SelectedWaveRegularityData.particular_phase_smooth (l.2,l.1)
    (SelectedParticularStageControls.assembly y (l.2,l.1)).context
    (SelectedParticularStageControls.assembly y (l.2,l.1)).state
    (SelectedParticularStageControls.assembly y (l.2,l.1)).carrierBlock
    (SelectedParticularStageControls.assembly y (l.2,l.1)).gaussianInput
    (SelectedParticularStageControls.assembly y (l.2,l.1)).aliasInput j hphase n
  have ht : normalDot ((copyData y (l.2,l.1) j).background.normal
      (UniformBlockBounds.nativeStrip SelectedParticularStageControls.associatedStrip)
      (SelectedParticularStageControls.directions (B := B)) n z)
      ((copyData y (l.2,l.1) j).common.amplitude n z) = 0 := by
    by_cases hr :
        SelectedWaveRegularityData.radius (SelectedWaveRegularity.particularChart.symm z) ∈
          Ioo (PrimaryTargetBounds.leftRadius CorrectionInitialization.SelectedPrimary.nominal)
            (PrimaryTargetBounds.rightRadius CorrectionInitialization.SelectedPrimary.nominal)
    · exact common_tangent_on_strip y hx (SelectedParticularCycleData.native_inputSupport H) hN
        j hj (SelectedParticularCycleData.native_source_class H j hj) (l.2,l.1) n
        (nativeStrip_mem hz.1 hr)
    · rw [hzero n z hz.1 hr]
      simp [normalDot]
  have hfreq : (copyData y (l.2,l.1) j).background.frequency n ≠ 0 := by
    rw [copyData_eq_coherence y (l.2,l.1) j
      (SelectedParticularStageControls.preserves_frequency hx _)]
    exact SelectedParticularDynamics.frequency_ne hx (l.2,l.1) j hj n
  exact ClosedNativeWaveIdentities.cylindricalCurl_vectorPotential_of_differentiable _ _ _ _ hfreq
    ((hphi.contDiffAt
      (SelectedWaveRegularityData.particularPositive_open.mem_nhds hz)).differentiableAt
      (by simp))
    (fun i ↦
      (contDiffAt_pi.mp (hnormal.contDiffAt (isOpen_nativeDomain.mem_nhds hz.1)) i).differentiableAt
      (by simp))
    (native_normal_ne hx (l.2,l.1) j n hz) ht

/-! ## The curl in Cartesian coordinates -/

/-- The cylindrical curl in the common graph coordinates equals the curl in the copy
coordinates. -/
private theorem nativeCurl_reindex (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (n : ℕ) (z : PhysicalResidualBridge.Cylinder) :
    CurlClassBounds.cylindricalCurl PhysicalResidualBridge.ScaledGraph.radius
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n)
        CorrectionInitialization.SelectedPrimary.h
        (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n)).radial
      PhysicalResidualBridge.ScaledGraph.angular
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n)
        CorrectionInitialization.SelectedPrimary.h
        (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n)).axial
      (fun y ↦ nativePotential x l j n (PhysicalParticularWave.waveEquiv y)) z =
    CurlClassBounds.cylindricalCurl ((copyData x l j).background.radius n)
      ((SelectedParticularStageControls.directions (B := B)).radialField n)
      (fun _ ↦ (SelectedParticularStageControls.directions (B := B)).angular)
      ((SelectedParticularStageControls.directions (B := B)).axialField
        (UniformBlockBounds.nativeStrip SelectedParticularStageControls.associatedStrip) n)
      (nativePotential x l j n) (PhysicalParticularWave.waveEquiv z) := by
  have he := SelectedParticularRealization.curl_pull PhysicalParticularWave.waveEquiv
    ((SelectedParticularStageControls.assembly x l).background.radius n)
    ((SelectedParticularStageControls.assembly x l).directions.radialField n)
    (fun _ ↦ (SelectedParticularStageControls.assembly x l).directions.angular)
    ((SelectedParticularStageControls.assembly x l).directions.axialField
      (UniformBlockBounds.nativeStrip SelectedParticularStageControls.associatedStrip) n)
    (nativePotential x l j n)
  rw [(SelectedParticularCoherence.targetChart x l n).radius,
    (SelectedParticularCoherence.targetChart x l n).radial,
    (SelectedParticularCoherence.targetChart x l n).angular,
    (SelectedParticularCoherence.targetChart x l n).axial] at he
  exact congrFun he z

/-- The framed Cartesian curl of the potential mode is the scaled cylindrical curl of the
native potential. -/
private theorem localPotentialMode_curl_transport (x : CycleState (Label B N0)) (l : Label B N0)
    (j : ℤ) (hf : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier CorrectionInitialization.SelectedPrimary.h n) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {z : SpaceTime}
    (hz : z ∈ PhysicalCurlCovariance.validCylindrical a i)
    (hP : ContDiffAt ℝ ∞ (nativePotential x l j n)
      (PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h
        (ChartScales.Q n) (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n) z))
    (k : Fin 3) :
    CylindricalResidual.frame (-(z.2 1))
      (SpatialCurl.spatialCurl (localPotentialMode x l j n)
        (z.1, CylindricalResidual.chart z.2)) k =
    (ChartScales.Q n) ^ (-CoordinateAlgebra.A CorrectionInitialization.SelectedPrimary.h) *
      (CurlClassBounds.cylindricalCurl ((copyData x l j).background.radius n)
        ((SelectedParticularStageControls.directions (B := B)).radialField n)
        (fun _ ↦ (SelectedParticularStageControls.directions (B := B)).angular)
        ((SelectedParticularStageControls.directions (B := B)).axialField
          (UniformBlockBounds.nativeStrip SelectedParticularStageControls.associatedStrip) n)
        (nativePotential x l j n)
        (PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h
          (ChartScales.Q n) (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n) z)
        k).re := by
  let G := PhysicalResidualBridge.commonGraph (ChartScales.Q n)
    CorrectionInitialization.SelectedPrimary.h
    (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n)
  have hl : 0 < G.radialScale := Real.rpow_pos_of_pos (ChartScales.Q_pos n) _
  have hw : (z.1, CylindricalResidual.chart z.2) ∈
      SelectedMeanPotentialRealization.cartesianDomain a i := by
    simpa [SelectedMeanPotentialRealization.cartesianDomain,
      PhysicalGraphBounds.radialProjection_apply,
      CylindricalResidual.chart, PolarCharts.polar] using hz.2.2
  have hP' : ContDiffAt ℝ ∞ (nativePotential x l j n)
      (PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h
        (ChartScales.Q n) (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n)
        (PhysicalCurlCovariance.polarCoordinates a i (z.1, CylindricalResidual.chart z.2))) := by
    rw [PhysicalCurlCovariance.polarCoordinates_forward ha i hz]
    exact hP
  have hA := localPotentialMode_contDiffAt_of_native x l j hf n ha i hw hP'
  have hB : ∀ k, DifferentiableAt ℝ
      (fun y ↦ nativePotential x l j n (PhysicalParticularWave.waveEquiv y) k) (G.map z) := by
    intro k
    exact (contDiffAt_pi.mp (hP.comp (G.map z)
      PhysicalParticularWave.waveEquiv.contDiff.contDiffAt) k).differentiableAt (by simp)
  have hr := ((localPotentialMode_germ_chart x l j hf n ha i hw).comp_tendsto
    (show ContDiff ℝ ∞ (fun w : SpaceTime ↦ (w.1, CylindricalResidual.chart w.2)) from
      contDiff_fst.prodMk
        (CylindricalResidual.contDiff_chart.comp contDiff_snd)).continuous.continuousAt).trans
    (PhysicalCurlCovariance.cartesianPotential_forward_germ ha i (cylindricalPotential x l j n) hz)
  have hc := PhysicalCurlCovariance.ScaledGraph.physical_curl G hl hz.1 hB
    ((ChartScales.Q n) ^ (-CorrectionInitialization.SelectedPrimary.h))
    (hA.differentiableAt (by simp)) hr k
  rw [nativeCurl_reindex x l j n] at hc
  have hscale : (ChartScales.Q n) ^ (-CorrectionInitialization.SelectedPrimary.h) * G.radialScale =
      (ChartScales.Q n) ^ (-CoordinateAlgebra.A CorrectionInitialization.SelectedPrimary.h) := by
    change (ChartScales.Q n) ^ (-CorrectionInitialization.SelectedPrimary.h) *
      (ChartScales.Q n) ^ (-(1/2 : ℝ)) = _
    rw [← Real.rpow_add (ChartScales.Q_pos n)]
    congr 1
    unfold CoordinateAlgebra.A
    ring
  simp only [hscale] at hc
  exact hc

/-- Under the cycle invariant, the framed Cartesian curl of the potential mode is the
scaled native velocity. -/
theorem localPotentialMode_curl_of_invariant
    {x : CycleState (SelectedInitialization.Index B N0)} {σ : ℝ}
    (H : SelectedParticularCycleData.Invariant σ x)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (l : SelectedInitialization.Index B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {z : SpaceTime}
    (hz : z ∈ PhysicalCurlCovariance.validCylindrical a i)
    (hm : PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h
      (ChartScales.Q n) (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n) z ∈
        nativeDomain)
    (k : Fin 3) :
    CylindricalResidual.frame (-(z.2 1))
      (SpatialCurl.spatialCurl
        (localPotentialMode (SelectedCycleParameters.particularState x) (l.2,l.1) j n)
        (z.1, CylindricalResidual.chart z.2)) k =
    (ChartScales.Q n) ^ (-CoordinateAlgebra.A CorrectionInitialization.SelectedPrimary.h) *
      (nativeVelocity (SelectedCycleParameters.particularState x) (l.2,l.1) j n
        (PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h
          (ChartScales.Q n) (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n) z)
        k).re := by
  have hh := localPotentialMode_curl_transport (SelectedCycleParameters.particularState x)
    (l.2,l.1) j
    (SelectedParticularDynamics.preserves_frequency
      (SelectedParticularCycleData.preservesCarriers H) (l.2,l.1))
    n ha i hz ((native_smooth_of_invariant H hN l j hj n).1.contDiffAt
      (isOpen_nativeDomain.mem_nhds hm)) k
  have hpos : PhysicalParticularWave.nativeMap CorrectionInitialization.SelectedPrimary.h
      (ChartScales.Q n) (CommonWindow.index CorrectionInitialization.SelectedPrimary.h n) z ∈
        SelectedWaveRegularityData.particularPositive :=
    ⟨hm, mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) hz.1,
      CorrectionInitialization.SelectedPrimary.standardRegion.time_pos _ hm.1⟩
  rwa [nativePotential_curl_of_invariant H hN l j hj n hpos] at hh

end NavierStokes.SelectedCurrentParticularPhysical
