/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Physical.JetBounds
import NavierStokes.Original.Iteration.Endpoint.OffplaneCorrectionExtensions
import NavierStokes.Original.Iteration.Cycle.PhysicalPrefixes
import NavierStokes.Original.Iteration.Correction.Initialization
import NavierStokes.Original.Iteration.Uniform.PolarGraph

/-!
# Cartesian curls of the mean stream potentials

A mean stream function `Ψ` on a scaled physical graph gives an azimuthal potential with the
scale `velocityScale / radialScale`. Its cylindrical curl, with the connection term `Ψ / R`
kept, is the meridional stream pair on the same graph (`componentPotential_realCurl`). Moved to
Cartesian coordinates by the local polar charts of the cycle prefixes, the Cartesian curl of the
potential is the polar image of the meridional velocity on each chart domain
(`cartesianPotential_curl_forward`). The temporal and rank stream potentials of the variable
gauge, and the angular field of a coherent physical mean family, are such Cartesian potentials.
Finite sums and the updated mean of the initialized bands follow by linearity. This realizes the
stream-function form of the mean corrections in Proposition 8.3.

## Main definitions

* `meridional`: the meridional stream pair of `Ψ`.
* `componentPotential`, `cartesianPotential`: the azimuthal potential in cylindrical
  components and in a polar chart.
* `GaugeMatches`: the chart coefficients of a gauge agree with those of a scaled graph.

## Main results

* `componentPotential_realCurl`: the cylindrical curl of the potential is `meridional`.
* `cartesianPotential_curl_forward`: the Cartesian curl is the polar image of `meridional`.
* `coherent_angularField_germ`: the angular field of a coherent mean family is a Cartesian curl.
* `initializedBands_mean`: the mean of the initialized bands is the temporal increment followed
  by the rank increment.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 8.3(ii): the azimuthal vector potential of (8.14), with a divergence-free increment;
  the proof of Proposition 9.9, Step 1: `curl(Ψj eθ) = (−∂zΨj, 0, (∂r + r⁻¹)Ψj)`.
-/

open NavierStokes.PhysicalResidualBridge (Cylinder ScaledGraph)

noncomputable section

namespace NavierStokes.SelectedMeanPotentialRealization

open Set Filter Function ProblemStatement HarmonicCalculus
open scoped ContDiff Topology BigOperators

/-- Lifted points: a radius, the slow plane and the fast plane. -/
abbrev Point := PhysicalResidualBridge.Lift

/-- The unit axial direction in the slow tangent space. -/
noncomputable def axial : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 1), 0)

/-- The slow chart point of a space-time point on a scaled graph. -/
noncomputable def chartPoint (G : ScaledGraph) (z : SpaceTime) : Point :=
  (PhysicalResidualTZ.graphMapTZ G z).1

/-- The meridional stream pair of `Ψ`: axial component `streamBeta` and radial component
`streamGamma`. -/
noncomputable def meridional (G : ScaledGraph) (Ψ : Point → ℝ) (x : Cylinder) : Fin 3 → ℝ :=
  ![PressureStream.streamBeta (G.epsilon • axial) Ψ x.1, 0,
    PressureStream.streamGamma (PressureStream.physicalSpeed G.exponent G.frequency)
      ((0 : ℝ × ℝ), G.radialVector) Ψ x.1]

/-- The azimuthal potential `(velocityScale / radialScale) Ψ` in cylindrical components. -/
noncomputable def componentPotential (G : ScaledGraph) (Ψ : Point → ℝ) (z : SpaceTime) : ℝ^3 :=
  AxisymmetricResidual.pack 0 ((G.velocityScale / G.radialScale) * Ψ (chartPoint G z)) 0

/-- The Cartesian potential in polar chart `j`, the same local polar realization used by the
physical cycle prefixes. -/
noncomputable def cartesianPotential (a : ℝ) (j : PolarCharts.Index)
    (G : ScaledGraph) (Ψ : Point → ℝ) : VelocityField :=
  CyclePhysicalPrefixes.polarVelocityMap a j (componentPotential G Ψ)

/-- The chart point is smooth off the axis. -/
private theorem chartPoint_smoothAt (G : ScaledGraph) {z : SpaceTime}
    (hr : G.radialScale * z.2 0 ≠ 0) : ContDiffAt ℝ ∞ (chartPoint G) z :=
  PhysicalResidualTZ.swapSlow.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
    (G.map_smoothAt hr).fst

/-- The component potential is smooth off the axis where `Ψ` is smooth. -/
private theorem componentPotential_smoothAt (G : ScaledGraph) {z : SpaceTime}
    (hr : G.radialScale * z.2 0 ≠ 0) {Ψ : Point → ℝ}
    (hΨ : ContDiffAt ℝ ∞ Ψ (chartPoint G z)) :
    ContDiffAt ℝ ∞ (componentPotential G Ψ) z := by
  have h : ContDiffAt ℝ ∞ (fun p ↦ (G.velocityScale / G.radialScale) * Ψ (chartPoint G p)) z :=
    contDiffAt_const.mul (hΨ.comp z (chartPoint_smoothAt G hr))
  convert! h.smul (contDiffAt_const (c := coordinateVector 1)) using 1
  funext p
  simp [componentPotential, AxisymmetricResidual.pack]

/-- The cylindrical curl of the component potential is `velocityScale` times the meridional pair.
The connection term `Ψ / R` is kept. -/
private theorem componentPotential_realCurl (G : ScaledGraph) (hl : 0 < G.radialScale)
    {z : SpaceTime}
    (hr : 0 < z.2 0) {Ψ : Point → ℝ} (hΨ : DifferentiableAt ℝ Ψ (chartPoint G z)) (i : Fin 3) :
    PhysicalCurlCovariance.realCurl LinearWaveResidual.coordinateRadius
      (LinearWaveResidual.spaceDirection 0) (LinearWaveResidual.spaceDirection 1)
      (LinearWaveResidual.spaceDirection 2) (fun p i ↦ componentPotential G Ψ p i) z i =
      G.velocityScale * meridional G Ψ (PhysicalResidualTZ.graphMapTZ G z) i := by
  have chartPoint_radius (G : ScaledGraph) (z : SpaceTime) :
      (chartPoint G z).1 = G.radialScale * z.2 0 := rfl
  have chartPoint_fderiv (G : ScaledGraph) {z : SpaceTime}
      (hr : G.radialScale * z.2 0 ≠ 0) (w : SpaceTime) :
      fderiv ℝ (chartPoint G) z w = PhysicalResidualTZ.swapSlow ((fderiv ℝ G.map z w).1) := by
    have hd := PhysicalResidualTZ.swapSlow.toContinuousLinearEquiv.hasFDerivAt.comp z
      (((G.map_smoothAt hr).differentiableAt (by simp)).hasFDerivAt.fst)
    change fderiv ℝ (PhysicalResidualTZ.swapSlow.toContinuousLinearEquiv ∘ fun p ↦ (G.map p).1) z
        w = _
    rw [hd.fderiv]
    rfl
  have chartPoint_axial (G : ScaledGraph) {z : SpaceTime}
      (hr : G.radialScale * z.2 0 ≠ 0) :
      fderiv ℝ (chartPoint G) z (LinearWaveResidual.spaceDirection 2 z) =
        G.radialScale • ((0 : ℝ), G.epsilon • axial) := by
    rw [chartPoint_fderiv G hr, G.map_axial hr]
    ext <;> simp [PhysicalResidualBridge.ScaledGraph.axial, PhysicalResidualTZ.swapSlow_apply,
      axial, smul_eq_mul]
  have chartPoint_radial (G : ScaledGraph) {z : SpaceTime}
      (hr : G.radialScale * z.2 0 ≠ 0) :
      fderiv ℝ (chartPoint G) z (LinearWaveResidual.spaceDirection 0 z) =
        G.radialScale • PressureStream.radialVector
          (PressureStream.physicalSpeed G.exponent G.frequency)
          ((0 : ℝ × ℝ), G.radialVector) (chartPoint G z) := by
    rw [chartPoint_fderiv G hr, G.map_radial hr]
    ext <;> simp [PhysicalResidualBridge.ScaledGraph.radial, PhysicalResidualTZ.swapSlow_apply,
      PressureStream.radialVector, PressureStream.physicalSpeed, RadialPullback.radialJacobian,
      GraphCalculus.radialSpeed, chartPoint_radius, PhysicalResidualBridge.ScaledGraph.map,
      smul_smul, smul_eq_mul] <;> ring_nf <;> simp
  have scalar_axial (G : ScaledGraph) (hl : 0 < G.radialScale) {z : SpaceTime}
      (hr : 0 < z.2 0) {Ψ : Point → ℝ} (hΨ : DifferentiableAt ℝ Ψ (chartPoint G z)) :
      along (LinearWaveResidual.spaceDirection 2)
        (fun p ↦ (G.velocityScale / G.radialScale) * Ψ (chartPoint G p)) z =
        G.velocityScale * PressureStream.graphDz (G.epsilon • axial) Ψ (chartPoint G z) := by
    have he := PhysicalResidualBridge.along_scaled_pull
      (V := LinearWaveResidual.spaceDirection 2) (W :=
          fun _ : Point ↦ ((0 : ℝ), G.epsilon • axial))
      (G.velocityScale / G.radialScale) G.radialScale
      ((chartPoint_smoothAt G (mul_pos hl hr).ne').differentiableAt (by simp)) hΨ
      (chartPoint_axial G (mul_pos hl hr).ne')
    simpa only [div_mul_cancel₀ _ hl.ne', along, PressureStream.graphDz] using he
  have scalar_radial (G : ScaledGraph) (hl : 0 < G.radialScale) {z : SpaceTime}
      (hr : 0 < z.2 0) {Ψ : Point → ℝ} (hΨ : DifferentiableAt ℝ Ψ (chartPoint G z)) :
      along (LinearWaveResidual.spaceDirection 0)
        (fun p ↦ (G.velocityScale / G.radialScale) * Ψ (chartPoint G p)) z =
        G.velocityScale * PressureStream.graphDr
          (PressureStream.physicalSpeed G.exponent G.frequency)
          ((0 : ℝ × ℝ), G.radialVector) Ψ (chartPoint G z) := by
    have he := PhysicalResidualBridge.along_scaled_pull (G.velocityScale / G.radialScale)
        G.radialScale
      ((chartPoint_smoothAt G (mul_pos hl hr).ne').differentiableAt (by simp)) hΨ
      (chartPoint_radial G (mul_pos hl hr).ne')
    simpa only [div_mul_cancel₀ _ hl.ne', along, PressureStream.graphDr] using he
  have h0 (k : Fin 3) : along (LinearWaveResidual.spaceDirection k) (fun _ : SpaceTime ↦ (0 : ℝ))
      z = 0 := by
    simp [along]
  have hR := scalar_radial G hl hr hΨ
  have hZ := scalar_axial G hl hr hΨ
  fin_cases i <;> simp only [PhysicalCurlCovariance.realCurl, LinearWaveResidual.coordinateRadius,
    Fin.isValue, componentPotential, AxisymmetricResidual.pack_two, h0, mul_zero,
    AxisymmetricResidual.pack_one, hZ, zero_sub, AxisymmetricResidual.pack_zero, sub_self, hR,
    sub_zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons,
    meridional, PressureStream.streamBeta, PressureStream.streamGamma, PressureStream.divideRadius,
    mul_neg, neg_inj, mul_eq_mul_left_iff]
  · exact Or.inl rfl
  · rw [show (PhysicalResidualTZ.graphMapTZ G z).1.1 = G.radialScale * z.2 0 from rfl]
    change G.velocityScale * _ + (z.2 0)⁻¹ *
        ((G.velocityScale / G.radialScale) * Ψ (chartPoint G z)) = _
    field_simp [hl.ne', hr.ne']
    unfold chartPoint
    ring

/-- The Cartesian potential is smooth where the chart point is off the axis and `Ψ` is smooth. -/
theorem cartesianPotential_smoothAt {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index)
    (G : ScaledGraph) {Ψ : Point → ℝ} {w : SpaceTime}
    (hr : G.radialScale * (PhysicalCurlCovariance.polarCoordinates a j w).2 0 ≠ 0)
    (hΨ : ContDiffAt ℝ ∞ Ψ (chartPoint G (PhysicalCurlCovariance.polarCoordinates a j w))) :
    ContDiffAt ℝ ∞ (cartesianPotential a j G Ψ) w := by
  exact (CylindricalResidual.contDiff_frame.contDiffAt.comp w
    (PhysicalCurlCovariance.polarInput_smooth ha j).contDiffAt.snd).clm_apply
      ((componentPotential_smoothAt G hr hΨ).comp w
        (PhysicalCurlCovariance.polarCoordinates_smooth ha j).contDiffAt)

/-- On valid cylindrical coordinates the polar velocity map is the cylindrical frame applied to the
field. -/
theorem polar_forward {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) (v : VelocityField)
    {z : SpaceTime} (hz : z ∈ PhysicalCurlCovariance.validCylindrical a j) :
    CyclePhysicalPrefixes.polarVelocityMap a j v (z.1, CylindricalResidual.chart z.2) =
      CylindricalResidual.frame (z.2 1) (v z) := by
  change CylindricalResidual.frame
    (PhysicalCurlCovariance.polarInput a j (z.1, CylindricalResidual.chart z.2)).2
    (v (PhysicalCurlCovariance.polarCoordinates a j (z.1, CylindricalResidual.chart z.2))) = _
  rw [PhysicalCurlCovariance.polarInput_forward ha j hz,
    PhysicalCurlCovariance.polarCoordinates_forward ha j hz]

/-- Near a valid cylindrical point the Cartesian potential is the framed component potential. -/
theorem cartesianPotential_forward_germ {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index)
    (G : ScaledGraph) (Ψ : Point → ℝ) {z : SpaceTime}
    (hz : z ∈ PhysicalCurlCovariance.validCylindrical a j) :
    (fun p : SpaceTime ↦ cartesianPotential a j G Ψ (p.1, CylindricalResidual.chart p.2)) =ᶠ[𝓝 z]
      (fun p ↦ CylindricalResidual.frame (p.2 1) (componentPotential G Ψ p)) :=
  eventually_of_mem ((PhysicalCurlCovariance.validCylindrical_open a j).mem_nhds hz)
    (fun _ hp ↦ polar_forward ha j _ hp)

/-- At valid cylindrical coordinates the Cartesian curl of the potential is the polar image of the
meridional velocity. The value formula is differentiated by the Cartesian curl theorem. -/
private theorem cartesianPotential_curl_forward {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index)
    (G : ScaledGraph) (hl : 0 < G.radialScale) {Ψ : Point → ℝ} {z : SpaceTime}
    (hz : z ∈ PhysicalCurlCovariance.validCylindrical a j)
    (hΨ : ContDiffAt ℝ ∞ Ψ (chartPoint G z)) :
    SpatialCurl.spatialCurl (cartesianPotential a j G Ψ) (z.1, CylindricalResidual.chart z.2) =
      CyclePhysicalPrefixes.polarVelocityMap a j
        (CyclePhysicalPrefixes.velocityMap G (meridional G Ψ))
        (z.1, CylindricalResidual.chart z.2) := by
  have hrad := (mul_pos hl hz.1).ne'
  have hb := componentPotential_smoothAt G hrad hΨ
  have ha' : ContDiffAt ℝ ∞ (cartesianPotential a j G Ψ) (z.1, CylindricalResidual.chart z.2) := by
    apply cartesianPotential_smoothAt ha j G
    · rwa [PhysicalCurlCovariance.polarCoordinates_forward ha j hz]
    · rwa [PhysicalCurlCovariance.polarCoordinates_forward ha j hz]
  have he : CylindricalResidual.frame (-(z.2 1))
      (SpatialCurl.spatialCurl (cartesianPotential a j G Ψ) (z.1, CylindricalResidual.chart z.2)) =
      CyclePhysicalPrefixes.velocityMap G (meridional G Ψ) z := by
    ext i
    rw [PhysicalCurlCovariance.curl_of_representation (ha'.differentiableAt (by simp))
      (hb.differentiableAt (by simp)) hz.1.ne' (cartesianPotential_forward_germ ha j G Ψ hz) i,
      componentPotential_realCurl G hl hz.1 (hΨ.differentiableAt (by simp))]
    simp [CyclePhysicalPrefixes.velocityMap, PhysicalResidualTZ.velocityTZ,
      PhysicalResidualBridge.ScaledGraph.velocity_apply, PhysicalResidualTZ.graphMapTZ]
  rw [polar_forward ha j _ hz]
  simpa only [CylindricalResidual.frame_inverse'] using
    congrArg (CylindricalResidual.frame (z.2 1)) he

/-! ## Ordinary Cartesian chart domains -/

/-- The Cartesian points whose radial projection lies in polar chart `j`. -/
noncomputable def cartesianDomain (a : ℝ) (j : PolarCharts.Index) : Set SpaceTime :=
  PhysicalGraphBounds.radialProjection ⁻¹' PolarCharts.chartDomain a j

/-- The Cartesian chart domain is open. -/
theorem cartesianDomain_open (a : ℝ) (j : PolarCharts.Index) : IsOpen (cartesianDomain a j) :=
  (PolarCharts.chartDomain_open a j).preimage PhysicalGraphBounds.radialProjection.continuous

/-- Polar coordinates of a point in the Cartesian chart domain are valid cylindrical coordinates. -/
theorem polarCoordinates_valid {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ cartesianDomain a j) :
    PhysicalCurlCovariance.polarCoordinates a j w ∈
      PhysicalCurlCovariance.validCylindrical a j := by
  have hrot : 0 < (PolarCharts.rotate j (PhysicalGraphBounds.radialProjection w)).1 :=
    (by positivity : 0 < a / 4).trans hw
  have hr : 0 < PolarCharts.radius (PhysicalGraphBounds.radialProjection w) := by
    rw [← PolarCharts.radius_rotate j]
    exact PolarCharts.radius_pos_of_fst_pos hrot
  have hp := PolarCharts.polar_chart ha j hw
  have hc : PhysicalCurlCovariance.polarInput a j w =
      (PolarCharts.radius (PhysicalGraphBounds.radialProjection w),
        Real.arctan ((PolarCharts.rotate j (PhysicalGraphBounds.radialProjection w)).2 /
          (PolarCharts.rotate j (PhysicalGraphBounds.radialProjection w)).1) +
              PolarCharts.offset j) := by
    rw [PhysicalCurlCovariance.polarInput, PolarCharts.chart_eq_localChart ha j hw,
      PolarCharts.localChart_apply]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [PhysicalCurlCovariance.polarCoordinates, hc,
      AxisymmetricResidual.pack_zero] using hr
  · simpa only [PhysicalCurlCovariance.polarCoordinates, hc, AxisymmetricResidual.pack_one,
      add_sub_cancel_right, Set.mem_Ioo] using
      And.intro (Real.neg_pi_div_two_lt_arctan _) (Real.arctan_lt_pi_div_two _)
  · simp only [PhysicalCurlCovariance.polarCoordinates, AxisymmetricResidual.pack_zero,
      AxisymmetricResidual.pack_one, PhysicalCurlCovariance.polarInput, Prod.eta, hp]
    exact hw

/-- Polar coordinates followed by the cylindrical chart return the original point. -/
theorem polarCoordinates_back {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ cartesianDomain a j) :
    ((PhysicalCurlCovariance.polarCoordinates a j w).1,
      CylindricalResidual.chart (PhysicalCurlCovariance.polarCoordinates a j w).2) = w := by
  have hp := PolarCharts.polar_chart ha j hw
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i
    · simpa [PhysicalCurlCovariance.polarCoordinates, CylindricalResidual.chart,
        AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one,
        PhysicalCurlCovariance.polarInput, PolarCharts.polar,
            PhysicalGraphBounds.radialProjection_apply]
        using congrArg Prod.fst hp
    · simpa [PhysicalCurlCovariance.polarCoordinates, CylindricalResidual.chart,
        AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one,
        PhysicalCurlCovariance.polarInput, PolarCharts.polar,
            PhysicalGraphBounds.radialProjection_apply]
        using congrArg Prod.snd hp
    · simp [PhysicalCurlCovariance.polarCoordinates, CylindricalResidual.chart,
        AxisymmetricResidual.pack_two]

/-! ## The variable-gauge temporal and rank fields -/

/-- The chart coefficients of a gauge agree with those of a scaled graph at band `n`. No derivative
or curl identity is part of this predicate. -/
structure GaugeMatches (g : VariableGaugeMean.GaugeData (ℝ × ℝ))
    (c : CorrectionState.Context Point) (G : ScaledGraph) (n : ℕ) : Prop where
  /-- The correction context and physical graph use the same band parameter. -/
  epsilon : c.operators.epsilon n = G.epsilon
  /-- The primitive gauge and physical graph use the same radial exponent. -/
  exponent : g.radial.exponent = G.exponent
  /-- The primitive gauge and physical graph use the same radial frequency. -/
  frequency : g.radial.frequency n = G.frequency
  /-- The primitive gauge and physical graph use the same fast radial vector. -/
  radialVector : g.radial.radialDirection = G.radialVector

/-- The similarity gauge matches the common graph of band `n`. -/
theorem similarityGauge_matches (h a b : ℝ) (hab : a < b) (index : ℕ → ℕ)
    (c : CorrectionState.Context Point) (n : ℕ) (hε : c.operators.epsilon n = ChartScales.Q n ^ h) :
    GaugeMatches (VariableGaugeMean.similarityGauge h (ChartScales.radialExponent h) a b 1 hab
      index)
      c (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (index n)) n := by
  refine ⟨hε, rfl, ?_, rfl⟩
  simp [VariableGaugeMean.similarityGauge, MeanChartCompatibility.radialFrequency,
    PhysicalResidualBridge.commonGraph]

/-- For a matching gauge the meridional pair of the temporal potential is the meridional part of the
temporal increment. -/
theorem meridional_temporal (g : VariableGaugeMean.GaugeData (ℝ × ℝ)) (h : ℝ)
    (index : ℕ → ℕ) (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    (G : ScaledGraph) (n : ℕ) (H : GaugeMatches g c G n) :
    meridional G (VariableGaugeMean.temporalPotential g h index c u n) =
      CyclePhysicalPrefixes.meridionalComponents
        (VariableGaugeMean.temporalIncrementState g h index axial c u) n := by
  funext x i
  fin_cases i <;> simp [meridional, CyclePhysicalPrefixes.meridionalComponents,
    VariableGaugeMean.temporalIncrementState, H.epsilon, H.exponent, H.frequency, H.radialVector]

/-- For a matching gauge the meridional pair of the rank potential is the meridional part of the
rank increment. -/
theorem meridional_rank (g : VariableGaugeMean.GaugeData (ℝ × ℝ))
    (r : CorrectionState.RankData (ℝ × ℝ))
    (c : CorrectionState.Context Point) (u : CorrectionState.State Point)
    (G : ScaledGraph) (n : ℕ) (H : GaugeMatches g c G n) :
    meridional G (VariableGaugeMean.rankPotential g r c u n) =
      CyclePhysicalPrefixes.meridionalComponents
        (VariableGaugeMean.rankIncrementState g r axial c u) n := by
  funext x i
  fin_cases i <;> simp [meridional, CyclePhysicalPrefixes.meridionalComponents,
    VariableGaugeMean.rankIncrementState, H.epsilon, H.exponent, H.frequency, H.radialVector]

/-! ## Identification with the coherent physical mean potential -/

/-- The radial projection of a cylindrical point is its polar point. -/
theorem projection_forward (z : SpaceTime) :
    PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2) =
      PolarCharts.polar (z.2 0, z.2 1) := by
  simp [PhysicalGraphBounds.radialProjection_apply, CylindricalResidual.chart, PolarCharts.polar]

/-- The Cartesian radius of the radial projection is the cylindrical radius. -/
theorem radius_forward {z : SpaceTime} (hr : 0 < z.2 0) :
    PhysicalClassBounds.cartesianRadius
      (PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2)) = z.2 0 := by
  change PolarCharts.radius
      (PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2)) = _
  rw [projection_forward, PolarCharts.radius_polar, abs_of_pos hr]

/-- The chart point of the common graph is the graph point of band `n` at depth `d`. -/
theorem chartPoint_eq_graph_forward (h : ℝ) (n d : ℕ)
    (hd : d ≤ ChartScales.nativeIndex h n) {z : SpaceTime} (hr : 0 < z.2 0) :
    chartPoint (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
      (ChartScales.nativeIndex h n - d)) z =
      PhysicalMeanJetBounds.graph h n d (z.1, CylindricalResidual.chart z.2) := by
  have physicalPoint_forward (h : ℝ) {z : SpaceTime} (hr : 0 < z.2 0) :
      PhysicalMeanJetBounds.physicalPoint h (z.1, CylindricalResidual.chart z.2) =
        PhysicalResidualTZ.absoluteLiftTZ h z := by
    have hp : PhysicalGraphBounds.radialProfile (ChartScales.radialExponent h)
        (PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2)) =
        (z.2 0) ^ ChartScales.radialExponent h • PhysicalGraphBounds.radialDirection := by
      rw [PhysicalGraphBounds.radialProfile, PhysicalGraphBounds.radiusPower_eq]
      change (PhysicalClassBounds.cartesianRadius
        (PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2))) ^ _ • _ = _
      rw [radius_forward hr]
    unfold PhysicalMeanJetBounds.physicalPoint
    rw [radius_forward hr, hp]
    simp only [PhysicalResidualTZ.absoluteLiftTZ, PhysicalResidualBridge.absoluteLift,
      PhysicalResidualTZ.swapSlow_apply, CylindricalResidual.chart, AxisymmetricResidual.pack_two]
  rw [PhysicalMeanJetBounds.graph_eq_physicalToChartTZ h n d hd, physicalPoint_forward h hr]
  have he := congrArg Prod.fst (PhysicalResidualTZ.commonGraph_eq_physicalToChartTZ h n
    (ChartScales.nativeIndex h n - d) hr)
  simpa only [chartPoint, ResidualPolarGraph.physicalToChartTZ_eq] using he

/-- On the Cartesian chart domain, the chart point of the polar coordinates is the graph point. -/
theorem chartPoint_eq_graph {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) (h : ℝ)
    (n d : ℕ) (hd : d ≤ ChartScales.nativeIndex h n) {w : SpaceTime}
    (hw : w ∈ cartesianDomain a j) :
    chartPoint (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
      (ChartScales.nativeIndex h n - d)) (PhysicalCurlCovariance.polarCoordinates a j w) =
      PhysicalMeanJetBounds.graph h n d w := by
  have he := chartPoint_eq_graph_forward h n d hd (polarCoordinates_valid ha j hw).1
  simpa only [polarCoordinates_back ha j hw] using he

/-- The angular vector of the radial projection is the framed unit angular vector. -/
theorem angularVector_forward {z : SpaceTime} (hr : 0 < z.2 0) :
    PhysicalMeanJetBounds.angularVector
      (PhysicalGraphBounds.radialProjection (z.1, CylindricalResidual.chart z.2)) =
      CylindricalResidual.frame (z.2 1) (coordinateVector 1) := by
  rw [PhysicalMeanJetBounds.angularVector, radius_forward hr]
  ext i
  fin_cases i <;> simp [PhysicalGraphBounds.radialProjection_apply, CylindricalResidual.chart,
    CylindricalResidual.frame_apply, coordinateVector]
  · field_simp [hr.ne']
  · field_simp [hr.ne']

/-- The angular field of a coherent family agrees near each chart point with the Cartesian potential
of its native field. -/
theorem coherent_angularField_germ {a h : ℝ} (ha : 0 < a) (j : PolarCharts.Index)
    {N Δ : ℕ} {U : Set (ℝ × ℝ)}
    (D : PhysicalMeanJetBounds.CoherentFamily h (CoordinateAlgebra.A h - 1 / 2) N Δ U ℝ)
    (hU : IsOpen U) (n : ℕ) (hn : N ≤ n) {w : SpaceTime}
    (ht : w ∈ PhysicalWaveSum.preterminal)
      (hu : (PhysicalMeanJetBounds.graph h n (D.gap n) w).2.1 ∈ U)
    (hw : w ∈ cartesianDomain a j) :
    D.angularField =ᶠ[𝓝 w] cartesianPotential a j
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h
        (ChartScales.nativeIndex h n - D.gap n)) (D.native n) := by
  have common_potential_units (h : ℝ) (n k : ℕ) :
      ChartScales.Q n ^ (-(CoordinateAlgebra.A h - 1 / 2)) =
        (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h k).velocityScale /
          (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h k).radialScale := by
    rw [PhysicalCurlCovariance.commonGraph_potentialScale (ChartScales.Q_pos n)]
    congr 1
    unfold CoordinateAlgebra.A
    ring
  have bandAngularField_forward (h : ℝ) (n d : ℕ) (hd : d ≤ ChartScales.nativeIndex h n)
      (Ψ : Point → ℝ) {z : SpaceTime} (hr : 0 < z.2 0) :
      PhysicalMeanJetBounds.bandAngularField h n d (CoordinateAlgebra.A h - 1 / 2) Ψ
        (z.1, CylindricalResidual.chart z.2) =
        CylindricalResidual.frame (z.2 1) (componentPotential
          (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (ChartScales.nativeIndex h n - d))
              Ψ z) := by
    rw [PhysicalMeanJetBounds.bandAngularField, PhysicalMeanJetBounds.bandField,
      ← chartPoint_eq_graph_forward h n d hd hr, angularVector_forward hr,
      common_potential_units h n (ChartScales.nativeIndex h n - d)]
    simp only [smul_eq_mul, componentPotential, AxisymmetricResidual.pack,
      zero_smul, zero_add, add_zero, map_smul]
  have bandAngularField_eq_cartesianPotential {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index)
      (h : ℝ) (n d : ℕ) (hd : d ≤ ChartScales.nativeIndex h n) (Ψ : Point → ℝ)
      {w : SpaceTime} (hw : w ∈ cartesianDomain a j) :
      PhysicalMeanJetBounds.bandAngularField h n d (CoordinateAlgebra.A h - 1 / 2) Ψ w =
        cartesianPotential a j
          (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (ChartScales.nativeIndex h n - d))
              Ψ w := by
    have hb := bandAngularField_forward h n d hd Ψ (polarCoordinates_valid ha j hw).1
    have hp := polar_forward ha j (componentPotential
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (ChartScales.nativeIndex h n - d)) Ψ)
      (polarCoordinates_valid ha j hw)
    rw [polarCoordinates_back ha j hw] at hb hp
    exact hb.trans hp.symm
  apply (D.angularField_germ hU n hn ht hu).trans
  filter_upwards [(cartesianDomain_open a j).mem_nhds hw] with z hz
  exact bandAngularField_eq_cartesianPotential ha j h n (D.gap n) (D.gap_native n hn)
      (D.native n) hz

/-! ## Finite sums of potentials -/

/-- The curl of a sum of two Cartesian potentials is the polar image of the sum of their meridional
velocities. -/
theorem cartesianPotential_add_curl {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index)
    (G : ScaledGraph) (hl : 0 < G.radialScale) (Ψ Φ : Point → ℝ) {w : SpaceTime}
    (hw : w ∈ cartesianDomain a j)
    (hΨ : ContDiffAt ℝ ∞ Ψ (chartPoint G (PhysicalCurlCovariance.polarCoordinates a j w)))
    (hΦ : ContDiffAt ℝ ∞ Φ (chartPoint G (PhysicalCurlCovariance.polarCoordinates a j w))) :
    SpatialCurl.spatialCurl (cartesianPotential a j G Ψ + cartesianPotential a j G Φ) w =
      CyclePhysicalPrefixes.polarVelocityMap a j
        (CyclePhysicalPrefixes.velocityMap G (meridional G Ψ + meridional G Φ)) w := by
  have cartesianPotential_finset_curl {ι : Type} (S : Finset ι)
      {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index) (G : ScaledGraph)
      (hl : 0 < G.radialScale) (Ψ : ι → Point → ℝ) {w : SpaceTime}
      (hw : w ∈ cartesianDomain a j)
      (hΨ : ∀ i ∈ S, ContDiffAt ℝ ∞ (Ψ i)
        (chartPoint G (PhysicalCurlCovariance.polarCoordinates a j w))) :
      SpatialCurl.spatialCurl (fun z ↦ ∑ i ∈ S, cartesianPotential a j G (Ψ i) z) w =
        CyclePhysicalPrefixes.polarVelocityMap a j
          (CyclePhysicalPrefixes.velocityMap G (∑ i ∈ S, meridional G (Ψ i))) w := by
    have cartesianPotential_curl {a : ℝ} (ha : 0 < a) (j : PolarCharts.Index)
        (G : ScaledGraph) (hl : 0 < G.radialScale) {Ψ : Point → ℝ} {w : SpaceTime}
        (hw : w ∈ cartesianDomain a j)
        (hΨ : ContDiffAt ℝ ∞ Ψ (chartPoint G (PhysicalCurlCovariance.polarCoordinates a j w))) :
        SpatialCurl.spatialCurl (cartesianPotential a j G Ψ) w =
          CyclePhysicalPrefixes.polarVelocityMap a j
              (CyclePhysicalPrefixes.velocityMap G (meridional G Ψ)) w := by
      have ht := cartesianPotential_curl_forward ha j G hl (polarCoordinates_valid ha j hw) hΨ
      simpa only [polarCoordinates_back ha j hw] using ht
    rw [PhysicalParticularWave.spatialCurl_finset_sum S _ (fun i hi ↦
      (cartesianPotential_smoothAt ha j G
        (mul_pos hl (polarCoordinates_valid ha j hw).1).ne' (hΨ i hi)).differentiableAt (by simp))]
    simp only [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i hi ↦ cartesianPotential_curl ha j G hl hw (hΨ i hi))
  have he := cartesianPotential_finset_curl (Finset.univ : Finset (Fin 2)) ha j G hl ![Ψ, Φ] hw
    (by
      intro i hi
      fin_cases i
      · exact hΨ
      · exact hΦ)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at he ⊢
  exact he

/-- The meridional components of an updated triple are the sum of the meridional components. -/
theorem meridionalComponents_updated (m t : MeanIncrementBounds.Triple Point) (n : ℕ) :
    CyclePhysicalPrefixes.meridionalComponents (MeanIncrementBounds.updated m t) n =
      CyclePhysicalPrefixes.meridionalComponents m n +
        CyclePhysicalPrefixes.meridionalComponents t n := by
  funext x i
  fin_cases i <;> simp [CyclePhysicalPrefixes.meridionalComponents, MeanIncrementBounds.updated]

open CorrectionState CorrectionStep

/-! ## The initialized mean -/

open CorrectionInitialization CorrectionInitialization.GaugeInitialization

/-- The mean of the initialized bands is the temporal increment followed by the rank increment. -/
theorem initializedBands_mean {ι : Type}
    (g : VariableGaugeMean.GaugeData (ℝ × ℝ)) (r : RankData (ℝ × ℝ))
    (h : ℝ) (index : ℕ → ℕ) (c : Context Point)
    (labels : ℕ → Finset ι) (pieces : ι → PrimaryPiece (Point × ℝ))
    (baseError : Oscillation Point) :
    (initializedBands g r h index axial c labels pieces baseError).mean =
      MeanIncrementBounds.updated
        (VariableGaugeMean.temporalIncrementState g h index axial c
          (primaryBands g c labels pieces baseError))
        (VariableGaugeMean.rankIncrementState g r axial c
          (temporalBands g h index axial c labels pieces baseError)) := by
  change MeanIncrementBounds.updated
    (MeanIncrementBounds.updated ⟨0, 0, 0⟩
      (VariableGaugeMean.temporalIncrementState g h index axial c
          (primaryBands g c labels pieces baseError)))
    (VariableGaugeMean.rankIncrementState g r axial c
      (temporalBands g h index axial c labels pieces baseError)) = _
  simp only [MeanIncrementBounds.updated, zero_add]

end NavierStokes.SelectedMeanPotentialRealization
