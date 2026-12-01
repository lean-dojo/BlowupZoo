/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Particular.Wave.Assembly
import NavierStokes.Original.Waves.Physical.CurlCovariance
import NavierStokes.Original.Torus.Residual.TZ
import NavierStokes.Iteration.Cycle.State.Reindex
import NavierStokes.Waves.Particular.Scaled.TangentTransport
import CAS.CEGA
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Reference particular waves in physical coordinates

Every band reads the reference wave solve through the chart change following (6.1), where
radius, axial variable and time are rescaled by `Q ^ (1/2)`, `Q ^ D` and `Q`. The cylinder change
passes from the chart of scale `Q` to the chart of scale `Qr` by the power ratios
`ratioPower Q Qr a = Q ^ a / Qr ^ a`, and shifts the cover index. It carries the common graph of
`Q` to that of `Qr`, the radial and axial fields to `(Q / Qr) ^ (1/2)` times the target fields
and the temporal field to `clockWeight` times it, so phase normals scale by `normalWeight`. The
weights `velocityWeight`, `pressureWeight` and `sourceWeight` are the ratios of the velocity,
pressure and residual chart factors `Q ^ A`, `Q ^ (2A)` and `Q ^ (2A + 1/2)`.

## Main definitions

* `ratioPower`: the power ratio `Q ^ a / Qr ^ a`.
* `chartChange`, `cylinderChange`: the band-to-reference chart change on lifts and cylinders.
* `velocityWeight`, `clockWeight`, `sourceWeight`, `pressureWeight`, `normalWeight`: the weights
  of the chart change.
* `parameterChange`: the chart change on the slow parameters.

## Main results

* `cylinderChange_graph`: the cylinder change maps common graphs to common graphs.
* `cylinderChange_radial`, `cylinderChange_axial`, `cylinderChange_temporal`: the coordinate
  fields under the cylinder change.
* `phaseNormal_chartChange`: phase normals scale by `normalWeight`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the charts (6.1) and the chart factors `Q^A`, `Q^(2A)` and `Q^(2A+1/2)`, between
  two bands.
-/

open NavierStokes.PhysicalResidualBridge (Cylinder Lift)

namespace NavierStokes.PhysicalParticularWave

open Set Filter Function ProblemStatement HarmonicCalculus
open ParticularWaveAssembly ParticularWaveBounds LinearWaveBounds WeightedClasses
open CommonCoverSolve TorusInverse CopyAngularInvariance
open scoped ContDiff Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ## The physical changes of band and cover -/

/-- The slow parameters of the wave solver. -/
abbrev Parameter := ℝ × Plane
/-- Points in the coordinate order of the wave solver. -/
abbrev WaveSpace := (Parameter × ℝ) × Plane

/-- The wave solver uses `(R,(T,Z),theta,Y)`. The physical graph theorem
uses `(R,(Z,T),Y,theta)`. This is an isometric reordering. -/
noncomputable def waveEquiv : Cylinder ≃ₗᵢ[ℝ] WaveSpace :=
  (PhysicalResidualTZ.swapCylinder.trans
    (StateReindex.cylinder (ParticularWaveBounds.liftAssoc Plane))).trans angleShuffle

/-- `waveEquiv` swaps the two slow coordinates and moves the angle after the fast torus. -/
@[simp] theorem waveEquiv_apply (x : Cylinder) :
    waveEquiv x = (((x.1.1, (x.1.2.1.2, x.1.2.1.1)), x.2), x.1.2.2) := rfl

/-- A space-time point read in the wave coordinates of the common graph with index `i`. -/
noncomputable def nativeMap (h Q : ℝ) (i : ℕ) (z : SpaceTime) : WaveSpace :=
  waveEquiv ((PhysicalResidualBridge.commonGraph Q h i).map z)

/-- The power ratio `Q ^ a / Qr ^ a`. -/
noncomputable def ratioPower (Q Qr a : ℝ) : ℝ := Q ^ a / Qr ^ a

/-- The power ratio is positive for positive `Q` and `Qr`. -/
theorem ratioPower_pos {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr) (a : ℝ) :
    0 < ratioPower Q Qr a := div_pos (Real.rpow_pos_of_pos hQ _) (Real.rpow_pos_of_pos hQr _)

/-- The power ratio of a scale with itself is one. -/
theorem ratioPower_self {Q : ℝ} (hQ : 0 < Q) (a : ℝ) : ratioPower Q Q a = 1 :=
  div_self (Real.rpow_pos_of_pos hQ a).ne'

/-- `ratioPower Q Qr a * Q ^ (-a) = Qr ^ (-a)`. -/
theorem ratioPower_cancel {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr) (a : ℝ) :
    ratioPower Q Qr a * Q ^ (-a) = Qr ^ (-a) := by cas

/-- `Qr ^ (-a) / Q ^ (-a)` is the power ratio of exponent `a`. -/
theorem ratioPower_neg_div {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr) (a : ℝ) :
    Qr ^ (-a) / Q ^ (-a) = ratioPower Q Qr a := by cas

/-- Power ratios multiply by adding exponents. -/
theorem ratioPower_mul {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr) (a b : ℝ) :
    ratioPower Q Qr a * ratioPower Q Qr b = ratioPower Q Qr (a + b) := by
  unfold ratioPower
  rw [Real.rpow_add hQ, Real.rpow_add hQr]
  ring

/-- Power ratios divide by subtracting exponents. -/
theorem ratioPower_div {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr) (a b : ℝ) :
    ratioPower Q Qr a / ratioPower Q Qr b = ratioPower Q Qr (a - b) := by
  unfold ratioPower
  rw [Real.rpow_sub hQ, Real.rpow_sub hQr]
  field_simp [(Real.rpow_pos_of_pos hQ b).ne', (Real.rpow_pos_of_pos hQr a).ne',
    (Real.rpow_pos_of_pos hQr b).ne']

/-- A band-to-reference change, in the `(Z,T)` order used by PCC.
The slow-coordinate swap is supplied by `waveEquiv`. -/
noncomputable def chartChange (h Q Qr : ℝ) (gap : ℕ) : Lift →L[ℝ] Lift :=
  MeanChartCompatibility.chartLinear (ratioPower Q Qr (1 / 2))
    (((ratioPower Q Qr (CoordinateAlgebra.D h) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ratioPower Q Qr 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)).prodMap
        (coverPower gap).toContinuousLinearMap)

/-- The chart change scales the radius by `(Q / Qr) ^ (1 / 2)`, the two slow coordinates by
`(Q / Qr) ^ D h` and `Q / Qr`, and shifts the cover. -/
@[simp] theorem chartChange_apply (h Q Qr : ℝ) (gap : ℕ) (x : Lift) :
    chartChange h Q Qr gap x =
      (ratioPower Q Qr (1 / 2) * x.1,
        ((ratioPower Q Qr (CoordinateAlgebra.D h) * x.2.1.1,
          ratioPower Q Qr 1 * x.2.1.2), coverPower gap x.2.2)) := rfl

/-- The chart change on the cylinder, acting on the lift and fixing the angle. -/
noncomputable def cylinderChange (h Q Qr : ℝ) (gap : ℕ) : Cylinder →L[ℝ] Cylinder :=
  ((chartChange h Q Qr gap).comp (ContinuousLinearMap.fst ℝ Lift ℝ)).prod
    (ContinuousLinearMap.snd ℝ Lift ℝ)

/-- The cylinder change acts by the chart change on the lift and fixes the angle. -/
@[simp] theorem cylinderChange_apply (h Q Qr : ℝ) (gap : ℕ) (x : Cylinder) :
    cylinderChange h Q Qr gap x = (chartChange h Q Qr gap x.1, x.2) := rfl

/-- The cylinder change maps the common graph of `Q` with index `i` to the common graph of
`Qr` with index `i + gap`. -/
theorem cylinderChange_graph {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr)
    (h : ℝ) (i gap : ℕ) {z : SpaceTime} (hz : 0 < z.2 0) :
    cylinderChange h Q Qr gap ((PhysicalResidualBridge.commonGraph Q h i).map z) =
      (PhysicalResidualBridge.commonGraph Qr h (i + gap)).map z := by
  rw [PhysicalResidualBridge.commonGraph_map hQ h i hz,
    PhysicalResidualBridge.commonGraph_map hQr h (i + gap) hz]
  apply Prod.ext
  · apply Prod.ext
    · simp only [cylinderChange_apply, chartChange_apply, ← mul_assoc, ratioPower_cancel hQ hQr]
    · apply Prod.ext
      · apply Prod.ext
        · simp only [cylinderChange_apply, chartChange_apply, ← mul_assoc, ratioPower_cancel hQ hQr]
        · change ratioPower Q Qr 1 * ((1 - z.1) / Q) = (1 - z.1) / Qr
          simp only [ratioPower, Real.rpow_one]
          field_simp
      · change coverPower gap ((SlotGeometry.cover ^ i) _) = (SlotGeometry.cover ^ (i + gap)) _
        rw [coverPower_apply, ← _root_.mul_apply_eq_comp, ← pow_add, Nat.add_comm gap i]
  · rfl

/-- The velocity weight `(Q / Qr) ^ A h` of a band change. -/
noncomputable def velocityWeight (h Q Qr : ℝ) : ℝ := ratioPower Q Qr (CoordinateAlgebra.A h)
/-- The clock weight `(Q / Qr) ^ (A h + 1 / 2)` of a band change. -/
noncomputable def clockWeight (h Q Qr : ℝ) : ℝ := ratioPower Q Qr (CoordinateAlgebra.A h + 1 / 2)
/-- The source weight `(Q / Qr) ^ (2 A h + 1 / 2)` of a band change. -/
noncomputable def sourceWeight (h Q Qr : ℝ) : ℝ := ratioPower Q Qr
    (2 * CoordinateAlgebra.A h + 1 / 2)
/-- The pressure weight `(Q / Qr) ^ (2 A h)` of a band change. -/
noncomputable def pressureWeight (h Q Qr : ℝ) : ℝ := ratioPower Q Qr (2 * CoordinateAlgebra.A h)
/-- The normal weight `(Kr / K) * (Q / Qr) ^ (1 / 2)` of a band change with frequencies `K`
and `Kr`. -/
noncomputable def normalWeight (Q Qr K Kr : ℝ) : ℝ := (Kr / K) * ratioPower Q Qr (1 / 2)

/-- The clock weight times the velocity weight is the source weight. -/
theorem clock_mul_velocity {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr) (h : ℝ) :
    clockWeight h Q Qr * velocityWeight h Q Qr = sourceWeight h Q Qr := by
  unfold clockWeight velocityWeight sourceWeight
  rw [ratioPower_mul hQ hQr]
  congr 1
  ring

/-- Both clock scaling and normal scaling are needed for the physical
pressure weight. Their frequency factors cancel exactly. -/
theorem pressure_scaling {Q Qr K Kr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr)
    (hK : K ≠ 0) (hKr : Kr ≠ 0) (h : ℝ) :
    (clockWeight h Q Qr * velocityWeight h Q Qr / normalWeight Q Qr K Kr) * (Kr / K) =
      pressureWeight h Q Qr := by
  rw [clock_mul_velocity hQ hQr]
  unfold normalWeight pressureWeight sourceWeight
  calc
    _ = ratioPower Q Qr (2 * CoordinateAlgebra.A h + 1 / 2) /
        ratioPower Q Qr (1 / 2) := by grind
    _ = _ := by
      rw [ratioPower_div hQ hQr]
      congr 1
      ring

/-- On the graphs, the cylinder change carries a coordinate field of the source graph to a
multiple of the matching field of the target graph: if the two graph maps differentiate `v`
to `a • u` and `b • w`, the cylinder change maps `u` to `(b / a) • w`. -/
private theorem cylinderChange_graph_field {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr)
    (h : ℝ) (i gap : ℕ) {z v : SpaceTime} (hz : 0 < z.2 0) {a b : ℝ} {u w : Cylinder}
    (hdf : (PhysicalResidualBridge.commonGraph Q h i).radialScale * z.2 0 ≠ 0 →
      fderiv ℝ (PhysicalResidualBridge.commonGraph Q h i).map z v = a • u)
    (hdg : (PhysicalResidualBridge.commonGraph Qr h (i + gap)).radialScale * z.2 0 ≠ 0 →
      fderiv ℝ (PhysicalResidualBridge.commonGraph Qr h (i + gap)).map z v = b • w)
    (ha : a ≠ 0) :
    cylinderChange h Q Qr gap u = (b / a) • w := by
  set G := PhysicalResidualBridge.commonGraph Q h i
  have hn : G.radialScale * z.2 0 ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hQ _) hz).ne'
  have hr : (PhysicalResidualBridge.commonGraph Qr h (i + gap)).radialScale * z.2 0 ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hQr _) hz).ne'
  have he : (fun y ↦ cylinderChange h Q Qr gap (G.map y)) =ᶠ[𝓝 z]
      (PhysicalResidualBridge.commonGraph Qr h (i + gap)).map :=
    eventually_of_mem ((isOpen_lt continuous_const
      (PhysicalGraphBounds.coordinateProjection 0).continuous).mem_nhds hz)
      fun y hy ↦ cylinderChange_graph hQ hQr h i gap hy
  have hd := congrArg (fun L : SpaceTime →L[ℝ] Cylinder ↦ L v) he.fderiv_eq
  change fderiv ℝ (cylinderChange h Q Qr gap ∘ G.map) z v = _ at hd
  rw [fderiv_comp z (cylinderChange h Q Qr gap).differentiableAt
    ((G.map_smoothAt hn).differentiableAt (by simp)), ContinuousLinearMap.fderiv] at hd
  simp only [ContinuousLinearMap.comp_apply, hdf hn, map_smul, hdg hr] at hd
  rw [div_eq_inv_mul, ← smul_smul, ← hd, smul_smul, inv_mul_cancel₀ ha, one_smul]

/-- The radial field of a scaled graph depends only on the radius. -/
private theorem radial_sameRadius (G : PhysicalResidualBridge.ScaledGraph) {x y : Cylinder}
    (hxy : x.1.1 = y.1.1) : G.radial x = G.radial y := by
  simp only [PhysicalResidualBridge.ScaledGraph.radial, hxy]

/-- At every cylinder point of positive radius, the cylinder change carries the radial field of
the common graph of `Q` to `ratioPower Q Qr (1 / 2)` times that of `Qr`. -/
theorem cylinderChange_radial {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr)
    (h : ℝ) (i gap : ℕ) {x : Cylinder} (hx : 0 < x.1.1) :
    let G := PhysicalResidualBridge.commonGraph Q h i
    let H := PhysicalResidualBridge.commonGraph Qr h (i + gap)
    cylinderChange h Q Qr gap (G.radial x) =
      ratioPower Q Qr (1 / 2) • H.radial (cylinderChange h Q Qr gap x) := by
  let G := PhysicalResidualBridge.commonGraph Q h i
  let H := PhysicalResidualBridge.commonGraph Qr h (i + gap)
  let z : SpaceTime := (0, AxisymmetricResidual.pack (Q ^ (1 / 2 : ℝ) * x.1.1) 0 0)
  have hz : 0 < z.2 0 := by
    simpa only [z, AxisymmetricResidual.pack_zero] using mul_pos
      (Real.rpow_pos_of_pos hQ (1 / 2)) hx
  have hn : (G.map z).1.1 = x.1.1 := by
    change Q ^ (-(1 / 2 : ℝ)) * (AxisymmetricResidual.pack (Q ^ (1 / 2 : ℝ) * x.1.1) 0 0) 0 = x.1.1
    rw [AxisymmetricResidual.pack_zero]
    rw [← mul_assoc, ← Real.rpow_add hQ, neg_add_cancel, Real.rpow_zero, one_mul]
  have hr : (H.map z).1.1 = (cylinderChange h Q Qr gap x).1.1 := by
    have he := congrArg (fun y : Cylinder ↦ y.1.1) (cylinderChange_graph hQ hQr h i gap hz)
    change ratioPower Q Qr (1 / 2) * (G.map z).1.1 = (H.map z).1.1 at he
    rw [hn] at he
    exact he.symm
  have he := cylinderChange_graph_field hQ hQr h i gap hz G.map_radial H.map_radial
    (Real.rpow_pos_of_pos hQ (-(1 / 2 : ℝ))).ne'
  change _ = (Qr ^ (-(1 / 2 : ℝ)) / Q ^ (-(1 / 2 : ℝ))) • _ at he
  rwa [ratioPower_neg_div hQ hQr, radial_sameRadius G hn, radial_sameRadius H hr] at he

/-- The cylinder change carries the axial field of the common graph of `Q` to
`ratioPower Q Qr (1 / 2)` times that of `Qr`. -/
theorem cylinderChange_axial {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr)
    (h : ℝ) (i gap : ℕ) (x : Cylinder) :
    let G := PhysicalResidualBridge.commonGraph Q h i
    let H := PhysicalResidualBridge.commonGraph Qr h (i + gap)
    cylinderChange h Q Qr gap (G.axial x) =
      ratioPower Q Qr (1 / 2) • H.axial (cylinderChange h Q Qr gap x) := by
  have he := cylinderChange_graph_field hQ hQr h i gap (z := (0, AxisymmetricResidual.pack 1 0 0))
    (by simp) (PhysicalResidualBridge.commonGraph Q h i).map_axial
    (PhysicalResidualBridge.commonGraph Qr h (i + gap)).map_axial
    (Real.rpow_pos_of_pos hQ (-(1 / 2 : ℝ))).ne'
  change _ = (Qr ^ (-(1 / 2 : ℝ)) / Q ^ (-(1 / 2 : ℝ))) • _ at he
  rwa [ratioPower_neg_div hQ hQr] at he

/-- The cylinder change carries the temporal field of the common graph of `Q` to
`clockWeight h Q Qr` times that of `Qr`. -/
theorem cylinderChange_temporal {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr)
    (h : ℝ) (i gap : ℕ) (x : Cylinder) :
    let G := PhysicalResidualBridge.commonGraph Q h i
    let H := PhysicalResidualBridge.commonGraph Qr h (i + gap)
    cylinderChange h Q Qr gap (G.temporal x) =
      clockWeight h Q Qr • H.temporal (cylinderChange h Q Qr gap x) := by
  have he := cylinderChange_graph_field hQ hQr h i gap (z := (0, AxisymmetricResidual.pack 1 0 0))
    (by simp) (PhysicalResidualBridge.commonGraph Q h i).map_temporal
    (PhysicalResidualBridge.commonGraph Qr h (i + gap)).map_temporal
    (mul_pos (Real.rpow_pos_of_pos hQ (-CoordinateAlgebra.A h))
      (Real.rpow_pos_of_pos hQ (-(1 / 2 : ℝ)))).ne'
  change _ = (Qr ^ (-CoordinateAlgebra.A h) * Qr ^ (-(1 / 2 : ℝ)) /
    (Q ^ (-CoordinateAlgebra.A h) * Q ^ (-(1 / 2 : ℝ)))) • _ at he
  rwa [← Real.rpow_add hQ, ← Real.rpow_add hQr, ← neg_add, ratioPower_neg_div hQ hQr] at he

/-- The cylinder change commutes with the angular field. -/
theorem cylinderChange_angular (h Q Qr : ℝ) (gap : ℕ) (x : Cylinder) :
    cylinderChange h Q Qr gap (PhysicalResidualBridge.ScaledGraph.angular x) =
      PhysicalResidualBridge.ScaledGraph.angular (cylinderChange h Q Qr gap x) := by
  change (chartChange h Q Qr gap 0, 1) = (0, 1)
  rw [map_zero]

/-- The normal scale comes from the spatial chart differential
and the raw carrier phase, independently of any solved velocity. -/
theorem phaseNormal_chartChange {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr)
    (h : ℝ) (i gap : ℕ) (K Kr : ℝ) {x : Cylinder} (hx : 0 < x.1.1)
    {Φ : Cylinder → ℝ} (hΦ : DifferentiableAt ℝ Φ (cylinderChange h Q Qr gap x)) :
    let G := PhysicalResidualBridge.commonGraph Q h i
    let H := PhysicalResidualBridge.commonGraph Qr h (i + gap)
    phaseNormal PhysicalResidualBridge.ScaledGraph.radius G.radial
      PhysicalResidualBridge.ScaledGraph.angular G.axial
      (fun y ↦ (Kr / K) * Φ (cylinderChange h Q Qr gap y)) x =
    normalWeight Q Qr K Kr • phaseNormal PhysicalResidualBridge.ScaledGraph.radius H.radial
      PhysicalResidualBridge.ScaledGraph.angular H.axial Φ (cylinderChange h Q Qr gap x) := by
  exact PhysicalCurlCovariance.phaseNormal_pull
    (Γ := cylinderChange h Q Qr gap) (x := x)
    (R := PhysicalResidualBridge.ScaledGraph.radius)
      (r := PhysicalResidualBridge.ScaledGraph.radius)
    (Sr := (PhysicalResidualBridge.commonGraph Q h i).radial)
    (Sθ := PhysicalResidualBridge.ScaledGraph.angular)
      (Sz := (PhysicalResidualBridge.commonGraph Q h i).axial)
    (Vr := (PhysicalResidualBridge.commonGraph Qr h (i + gap)).radial)
    (Vθ := PhysicalResidualBridge.ScaledGraph.angular)
    (Vz := (PhysicalResidualBridge.commonGraph Qr h (i + gap)).axial)
    (ratioPower_pos hQ hQr (1 / 2)).ne' hx.ne'
    (cylinderChange h Q Qr gap).differentiableAt
    (by simpa only [ContinuousLinearMap.fderiv] using cylinderChange_radial hQ hQr h i gap hx)
    (by simpa only [ContinuousLinearMap.fderiv] using cylinderChange_angular h Q Qr gap x)
    (by simpa only [ContinuousLinearMap.fderiv] using cylinderChange_axial hQ hQr h i gap x)
    rfl hΦ (Kr / K)

/-! ## One potential built from the reference solve -/

/-- The frequency of harmonic `j` in the reference band. -/
noncomputable def referenceFrequency (D : AssemblyData Parameter) (j : ℤ) : ℝ :=
  (j : ℝ) * D.carrierBlock.frequency D.reference.band

/-- Translating the physical angle translates the wave angle by the same amount. -/
theorem nativeMap_add_angle (h Q : ℝ) (i : ℕ) (z : SpaceTime) (s : ℝ) :
    nativeMap h Q i (z + s • (0, coordinateVector 1)) =
      nativeMap h Q i z + s • (((0 : Parameter), (1 : ℝ)), (0 : Plane)) := by
  ext <;> simp [nativeMap, waveEquiv_apply, PhysicalResidualBridge.ScaledGraph.map,
    coordinateVector, smul_eq_mul]

/-- Translating a packed cylindrical point along the angle adds to its angle. -/
theorem angle_translate_pack (t r theta z s : ℝ) :
    (t, AxisymmetricResidual.pack r theta z) + s • ((0 : ℝ), coordinateVector 1) =
      (t, AxisymmetricResidual.pack r (theta + s) z) := by
  apply Prod.ext
  · simp
  · ext i
    fin_cases i <;> simp [coordinateVector]

/-! ## Solves with the rescaled native clock -/

/-- The chart change on the slow parameters. -/
noncomputable def parameterChange (h Q Qr : ℝ) (p : Parameter) : Parameter :=
  (ratioPower Q Qr (1 / 2) * p.1,
    (ratioPower Q Qr 1 * p.2.1, ratioPower Q Qr (CoordinateAlgebra.D h) * p.2.2))

/-- In wave coordinates the cylinder change acts by the parameter change and the cover
shift. -/
theorem waveEquiv_cylinderChange (h Q Qr : ℝ) (gap : ℕ) (x : Cylinder) :
    waveEquiv (cylinderChange h Q Qr gap x) =
      ((parameterChange h Q Qr (waveEquiv x).1.1, (waveEquiv x).1.2), coverPower
        gap (waveEquiv x).2) := rfl

/-- The normal weight is nonzero for nonzero frequencies. -/
theorem normalWeight_ne {Q Qr K Kr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr)
    (hK : K ≠ 0) (hKr : Kr ≠ 0) : normalWeight Q Qr K Kr ≠ 0 :=
  mul_ne_zero (div_ne_zero hKr hK) (ratioPower_pos hQ hQr (1 / 2)).ne'

/-- `normalDot` is bilinear under real scalars. -/
theorem normalDot_scaled (s c : ℝ) (n : ℝ^3) (a : ComplexVector) :
    normalDot (s • n) (c • a) = (s : ℂ) * (c : ℂ) * normalDot n a := by
  simp [normalDot, Complex.real_smul]
  ring

/-! ## The pressure from the same reference solve -/

/-- With integer angular frequency, a mode with an angularly affine phase and invariant
amplitude is `2π`-periodic along the angle. -/
theorem mode_fullTurn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {theta : E} {phi : E → ℝ} {a : E → ℂ} {K slope : ℝ} (m : ℤ)
    (hphi : AffinePhase theta slope phi) (ha : Invariant theta a)
    (hf : K * slope = (m : ℝ)) (x : E) :
    mode K phi a (x + (2 * Real.pi) • theta) = mode K phi a x := by
  have hc : (K : ℂ) * (slope : ℂ) = (m : ℂ) := by exact_mod_cast hf
  have he : phaseFactor K * ((slope * (2 * Real.pi) : ℝ) : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold phaseFactor
    push_cast
    calc
      _ = ((K : ℂ) * (slope : ℂ)) * (2 * Real.pi * Complex.I) := by ring
      _ = _ := by rw [hc]
  rw [mode_translate ha hphi, he, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-! ## Finite harmonic assembly uses one potential -/

/-- The spatial curl of a finite sum of differentiable fields is the sum of their curls. -/
theorem spatialCurl_finset_sum {ι : Type} (S : Finset ι) (A : ι → VelocityField)
    {z : SpaceTime} (hA : ∀ i ∈ S, DifferentiableAt ℝ (A i) z) :
    SpatialCurl.spatialCurl (fun w ↦ ∑ i ∈ S, A i w) z =
      ∑ i ∈ S, SpatialCurl.spatialCurl (A i) z := by
  have hs : ∀ i ∈ S, DifferentiableAt ℝ (fun y : ℝ^3 ↦ A i (z.1, y)) z.2 :=
    fun i hi ↦ (hA i hi).comp z.2 ((differentiableAt_const z.1).prodMk differentiableAt_id)
  change Core.SpatialCurl.curl (fun y : ℝ^3 ↦ ∑ i ∈ S, A i (z.1, y)) z.2 =
    ∑ i ∈ S, Core.SpatialCurl.curl (fun y : ℝ^3 ↦ A i (z.1, y)) z.2
  simp only [Core.SpatialCurl.curl, fderiv_fun_sum hs, map_sum]

end
end NavierStokes.PhysicalParticularWave
