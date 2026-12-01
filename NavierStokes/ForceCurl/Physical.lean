/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.ForceCurl.Chart
import NavierStokes.Robustness.AxisymmetricCore
import Questions.NavierStokes

/-!
# The curl of the residual of every stage at space-time points

## Motivation

Questions `force` and `truncation` (Hou's second and fourth questions; thought experiments
`no-force`, `truncate-cycles`): when the construction is cut after `J` correction cycles, is
the curl of the force that is left different from zero near the singular point? Where no
cutoff acts, that force is the Navier–Stokes residual of the uncut stage-`J` field. This module
bounds the curl in space of this residual from below, at a point of every large band, with one
constant for all stages.

## The idea

The chart of band `n` reads a space-time point through a graph map that rescales by powers of
the band scale `Q_n = 2^(-n)`, and the chart residual is the physical residual, rescaled, in
rotated cylindrical components. The curl follows this change of variables by the chain rule:
the chart curl of the chart residual at the graph point is `Q_n^(2 + 2h)` times the rotated
spatial curl of the physical residual. By the chart inequality of the preceding module, at a
good chart point the chart curl differs between two angles by at least `exp (-C n²)`. A
rotation keeps the norm, so at one of the two angles the spatial curl of the physical residual
has norm at least `Q_n^(-(2 + 2h)) exp (-C n²) / 2`. Good points exist on the graph in every
large band, over a point of the plane `z = 0` whose slow time is near any prescribed one.

The right-hand side `Q_n^(-(2 + 2h)) exp (-C n²)` tends to zero as `n` grows: `exp (-C n²)`
decays faster than every fixed power of `Q_n`. This is a quantitative nonvanishing bound, not
growth of the curl; `Q_n^(-(2 + 2h))` is the factor between the curl in the chart of band `n`
and the curl in space (`chartCurl_point`). Here `2 + 2h = 2A + 1 = residualDegree h + 1/2`.

## Main results

* **construction** `NavierStokes.ForceCurl.exists_curl_ge_near`: above the geometric threshold
  there is `C ≥ 1` such that for every stage `J`, every slow time `T₀ ∈ (1/2, 2)` and every
  `μ > 0` there is `N` with: every band `n ≥ N` has a point of the plane `z = 0` with `t < 1`,
  at the scale of the band and with `|(1 - t) / Q_n - T₀| ≤ μ`, where
  `exp (-C n²) ≤ Q_n^(2 + 2h) ‖curl R_J‖`. Here `R_J` is the Navier–Stokes residual at viscosity
  one of the uncut stage-`J` field, and the curl is taken in space. Only `C` is uniform in `J`,
  `T₀` and `μ`.
* **construction** `NavierStokes.ForceCurl.chartCurl_point`: the chart identity for the curl.
  From the residual band on, for `t < 1`, `r > 0` and a graph point in the strip, the chart
  curl of the chart residual of stage `J` at the graph point with the angle `θ` is
  `Q_n^(2 + 2h)` times the spatial curl of the residual of the stage-`J` field at
  `(t, r, θ, z)`, rotated by `-θ` about the axis.
* **construction** `NavierStokes.ForceCurl.stageResidual_graphMap`: the chart identity for the
  residual. From the residual band on, at every cylindrical point with `t < 1` and `r > 0`
  whose graph point lies in the native polar domain, the chart residual of stage `J` is
  `Q_n^(2A + 1/2)` times the residual of the stage-`J` field, rotated by `-θ` about the axis.
* **construction** `NavierStokes.ForceCurl.exists_curl_ge_of_chartCurl_sub`: if the chart curl
  of the chart residual differs by at least `E` at two angles over the graph point of
  `(t, r, z)`, then at one of the two angles `E / 2 ≤ Q_n^(2 + 2h) ‖curl R_J (t, r, θ, z)‖`.

## Relations

* `exists_curl_ge_near` is deduced from the chart inequality
  `NavierStokes.ForceCurl.exists_goodPoint_curl_oscillation_ge`, from the good points on the
  graph (`NavierStokes.PhysicalOscillation.exists_goodPoint_graph_near`) and from
  `exists_curl_ge_of_chartCurl_sub`, which is a corollary of `chartCurl_point`. The other
  statements of this module do not use the chart inequality.
* It is the estimate of `NavierStokes.StageOscillation.exists_physical_oscillation_near` one
  derivative up: there the radial component of the residual differs between two angles, here
  the curl of the residual is bounded below at one point.
* Used later: `NavierStokes.ForceCurl.exists_curl_ge_of_gaps` reads it between two cutoffs of
  a schedule with gaps, and `NavierStokes.ForceCurl.exists_curl_ge_truncated` below the last
  cutoff of a cut sum.

## What stays open

The lower bound is at one point of the plane `z = 0` for each large band, at one of two angles
that are not specified; nothing is said about the other points of the band. The constant `C`
and the thresholds `N` are not computed, and `N` may depend on the stage, on `T₀` and on `μ`.
The statements are for the uncut stage fields at viscosity one: nothing is said here about the
summed field or its force.

## Implementation notes

Supporting lemmas:

* `stageResidual_contDiffOn`: the chart residual of a stage is smooth on the native domain.
* `graphMapTZ_point`: the graph map in cylindrical coordinates.
* `realCurl_pull`, `realCurl_graphMapTZ`: for a real field `a`, a real `c` and a map `Γ` whose
  derivative scales the radial and axial directions by `l` and keeps the angular direction, under
  the differentiability, nonzero-radius and radius-scaling hypotheses of `realCurl_pull`, the
  cylindrical curl of `c a ∘ Γ` is `c l` times the cylindrical curl of `a` at the image point; the
  case of the graph map of a scaled graph, with `l` its radial scale.
* `chartCurl_eq_realCurl`: the chart curl is the cylindrical curl along the frame of the band
  graph.
* `residual_contDiffOn`, `point_mem_physicalSublevel`: the residual of the stage-`J` field is
  smooth on the set `t < 1`, `q < qbig`, which contains the space-time points whose graph point
  lies in the strip of a band from the residual band on.

The chart identity for the curl is the chain rule: near a cylindrical point the residual of the
stage field is the rotated chart residual read through the graph map
(`stageResidual_graphMap`), `PhysicalCurlCovariance.curl_of_representation` turns its spatial
curl into the cylindrical curl in the coordinates `(r, θ, z)`, and `realCurl_graphMapTZ` pulls
that curl back to the chart. `realCurl_pull` is the private `cylindricalCurl_pull` of
`NavierStokes.Waves.Physical.CurlCovariance` for real fields, proved here from the public
`PhysicalResidualBridge.along_scaled_pull`. This file uses `realization_native_smooth` and
`bandGraph_windowGap` (`NavierStokes.Actual.Cycle.ResidualBounds`),
`physical_vector_of_components` and `vectorMap_apply`
(`NavierStokes.Iteration.Uniform.ResidualJetBounds`).
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.ForceCurl

open Set Filter CorrectionState CorrectionStep CorrectionInitialization ProblemStatement
open PhysicalResidualJetBounds (residual residualDegree bandGraph)
open CurrentPhysicalModeGerms (commonGap)
open PhysicalOscillation (point)
open StageOscillation (stage velocity pressure)
open scoped Topology ContDiff

open NavierStokes.SelectedCycleResidualBounds (realization_native_smooth bandGraph_windowGap)
open NavierStokes.PhysicalResidualJetBounds (physical_vector_of_components vectorMap_apply)

variable {B N0 : ℕ}

/-- Above the geometric threshold, from the residual band on, the chart residual of the
stage-`J` state is smooth on the native polar domain. -/
theorem stageResidual_contDiffOn (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n) :
    ContDiffOn ℝ ∞ (stageResidual B N0 J n) SelectedPolarCoverage.nativeDomain :=
  realization_native_smooth (StageOscillation.stateRealization_stage (B := B) hN J) hn

/-- The space-time point `point t r θ z` is the Cartesian point of the cylindrical point
`(t, (r, θ, z))`. -/
theorem point_eq_chart (t r θ z : ℝ) :
    point t r θ z = (t, CylindricalResidual.chart (AxisymmetricResidual.pack r θ z)) := by
  simp only [point, CylindricalResidual.chart, AxisymmetricResidual.pack_zero,
    AxisymmetricResidual.pack_one, AxisymmetricResidual.pack_two]

/-- **The graph map in cylindrical coordinates.** For `r > 0`, the graph map of band `n` (with
the slow coordinates in the order of the chart) sends the point with time `t` and cylindrical
coordinates `(r, θ, z)` to the graph point of `point t r 0 z` together with the angle `θ`. No
reduction of the angle modulo `2π` takes place. -/
theorem graphMapTZ_point (n : ℕ) {t r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    PhysicalResidualTZ.graphMapTZ (bandGraph SelectedPrimary.h n (commonGap n))
        (t, AxisymmetricResidual.pack r θ z) =
      (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z), θ) := by
  have hpos : 0 < ((t, AxisymmetricResidual.pack r θ z) : SpaceTime).2 0 := by
    rwa [AxisymmetricResidual.pack_zero]
  have h1 := SelectedMeanPotentialRealization.chartPoint_eq_graph_forward SelectedPrimary.h n
    (commonGap n) (Nat.sub_le _ _) hpos
  rw [← point_eq_chart, PhysicalOscillation.graph_point n _ hr θ z,
    ← PhysicalOscillation.graph_point n _ hr 0 z] at h1
  exact Prod.ext h1 (AxisymmetricResidual.pack_one r θ z)

/-- **The chart identity at every cylindrical point.** Above the geometric threshold, let `n`
be a band from the residual band on and `w` a point with time `w.1 < 1` and cylindrical
coordinates `w.2 = (r, θ, z)`, `r > 0`, whose graph point lies in the native polar domain. Then
component `i` of the chart residual of the stage-`J` state at the graph point of `w` is
`Q_n^(2A + 1/2)` times component `i` of the Navier–Stokes residual of the stage-`J` field at the
Cartesian point of `w`, rotated by `-θ` about the axis.

Why it matters: it carries statements on the chart of a band to the residual in space;
`chartCurl_point` is its consequence for the curl.
Proof idea: the state of stage `J` is realized by the stage fields on the band graphs
(`StageOscillation.stateRealization_stage`), and for such a realization the chart residual is
the rescaled, rotated physical residual
(`PhysicalResidualTZ.context_fullResidual_physicalTZ`). -/
theorem stageResidual_graphMap (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n) {w : SpaceTime}
    (hw : w.1 < 1)
    (hU : w ∈ PhysicalResidualTZ.graphSourceTZ (bandGraph SelectedPrimary.h n (commonGap n))
      SelectedPolarCoverage.nativeDomain) (i : Fin 3) :
    stageResidual B N0 J n
        (PhysicalResidualTZ.graphMapTZ (bandGraph SelectedPrimary.h n (commonGap n)) w) i =
      ChartScales.Q n ^ residualDegree SelectedPrimary.h *
        CylindricalResidual.frame (-(w.2 1))
          (residual (velocity B N0 hN J) (pressure B N0 hN J)
            (w.1, CylindricalResidual.chart w.2)) i := by
  have r := StageOscillation.stateRealization_stage (B := B) hN J
  exact PhysicalResidualTZ.context_fullResidual_physicalTZ (ChartScales.Q_pos n) SelectedPrimary.h
    (ChartScales.nativeIndex SelectedPrimary.h n - commonGap n) n _ _ (r.matching n hn)
    r.domain_open r.radius_ne (r.base_smooth n hn) (r.increment_smooth n hn)
    (r.base_pressure_smooth n hn) (r.pressure_smooth n hn) hU (r.base_equation n hn _ hU.2)
    (r.physical_velocity_smooth n hn w hw hU) (r.physical_pressure_differentiable n hn w hw hU)
    (r.velocity_germ n hn w hw hU) (r.pressure_germ n hn w hw hU) i

/-! ## The cylindrical curl of a field pulled back along a scaled graph -/

/-- **The cylindrical curl of a pulled back real field.** Let `Γ` be differentiable at `x`, and
let its derivative send the source directions `S_r`, `S_θ`, `S_z` at `x` to `l V_r`, `V_θ`, `l V_z`
at `Γ x`, with `R (Γ x) = l r(x)`, `l ≠ 0` and `r(x) ≠ 0`. For a field `a` whose components are
differentiable at `Γ x` and every real `c`, the cylindrical curl of `c a ∘ Γ` along the source
frame at `x` is `c l` times the cylindrical curl of `a` along the target frame at `Γ x`. This is
the private `cylindricalCurl_pull` of `NavierStokes.Waves.Physical.CurlCovariance` for real
fields. -/
theorem realCurl_pull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Γ : E → F} {R : F → ℝ} {r : E → ℝ}
    {Vr Vθ Vz : F → F} {Sr Sθ Sz : E → E} {x : E} {l : ℝ} (hl : l ≠ 0) (hr : r x ≠ 0)
    (hΓ : DifferentiableAt ℝ Γ x) (hDr : fderiv ℝ Γ x (Sr x) = l • Vr (Γ x))
    (hDθ : fderiv ℝ Γ x (Sθ x) = Vθ (Γ x)) (hDz : fderiv ℝ Γ x (Sz x) = l • Vz (Γ x))
    (hR : R (Γ x) = l * r x) {a : F → Fin 3 → ℝ}
    (ha : ∀ i, DifferentiableAt ℝ (fun y ↦ a y i) (Γ x)) (c : ℝ) (i : Fin 3) :
    PhysicalCurlCovariance.realCurl r Sr Sθ Sz (fun y j ↦ c * a (Γ y) j) x i =
      c * l * PhysicalCurlCovariance.realCurl R Vr Vθ Vz a (Γ x) i := by
  have hθ : fderiv ℝ Γ x (Sθ x) = (1 : ℝ) • Vθ (Γ x) := by rw [hDθ, one_smul]
  have h1 (j : Fin 3) := PhysicalResidualBridge.along_scaled_pull c l hΓ (ha j) hDr
  have h2 (j : Fin 3) := PhysicalResidualBridge.along_scaled_pull c 1 hΓ (ha j) hθ
  have h3 (j : Fin 3) := PhysicalResidualBridge.along_scaled_pull c l hΓ (ha j) hDz
  fin_cases i <;>
    simp only [PhysicalCurlCovariance.realCurl, h1, h2, h3, hR, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    field_simp

/-- For a scaled graph with positive radial scale, the set of the space-time points with
positive radius whose graph point, in the order `(T, Z)` of the slow coordinates, lies in an
open set is open. -/
theorem isOpen_graphSourceTZ (G : PhysicalResidualBridge.ScaledGraph) (hl : 0 < G.radialScale)
    {U : Set PhysicalResidualBridge.Cylinder} (hU : IsOpen U) :
    IsOpen (PhysicalResidualTZ.graphSourceTZ G U) :=
  G.source_open hl (hU.preimage PhysicalResidualTZ.swapCylinder.continuous)

/-- Away from the axis, the graph map in the order `(T, Z)` of the slow coordinates has a
derivative: the derivative of the graph map followed by the swap of the slow coordinates. -/
theorem hasFDerivAt_graphMapTZ (G : PhysicalResidualBridge.ScaledGraph) {x : SpaceTime}
    (hr : G.radialScale * x.2 0 ≠ 0) :
    HasFDerivAt (PhysicalResidualTZ.graphMapTZ G)
      ((PhysicalResidualTZ.swapCylinder.toContinuousLinearEquiv :
          PhysicalResidualBridge.Cylinder →L[ℝ] PhysicalResidualBridge.Cylinder).comp
        (fderiv ℝ G.map x)) x :=
  (PhysicalResidualTZ.swapCylinder.toContinuousLinearEquiv :
    PhysicalResidualBridge.Cylinder →L[ℝ] PhysicalResidualBridge.Cylinder).hasFDerivAt.comp x
      ((G.map_smoothAt hr).differentiableAt (by simp)).hasFDerivAt

/-- **The cylindrical curl of a field pulled back along a scaled graph.** Let `G` be a scaled
graph with positive radial scale `l`, `x` a space-time point in cylindrical coordinates with
positive radius, and `a` a field on the cylinder that is differentiable at the graph point of
`x` (slow coordinates in the order `(T, Z)`). For every real `c`, the cylindrical curl of
`c a ∘ graphMapTZ G` in the coordinates `(r, θ, z)` at `x` is `c l` times the cylindrical curl of
`a` along the graph frame at the graph point. -/
theorem realCurl_graphMapTZ (G : PhysicalResidualBridge.ScaledGraph) (hl : 0 < G.radialScale)
    {a : PhysicalResidualBridge.Cylinder → Fin 3 → ℝ} {x : SpaceTime} (hx : 0 < x.2 0)
    (ha : DifferentiableAt ℝ a (PhysicalResidualTZ.graphMapTZ G x)) (c : ℝ) (i : Fin 3) :
    PhysicalCurlCovariance.realCurl LinearWaveResidual.coordinateRadius
        (LinearWaveResidual.spaceDirection 0) (LinearWaveResidual.spaceDirection 1)
        (LinearWaveResidual.spaceDirection 2)
        (fun w j ↦ c * a (PhysicalResidualTZ.graphMapTZ G w) j) x i =
      c * G.radialScale * PhysicalCurlCovariance.realCurl
        PhysicalResidualBridge.ScaledGraph.radius (PhysicalResidualTZ.graphRadialTZ G)
        PhysicalResidualTZ.graphAngularTZ (PhysicalResidualTZ.graphAxialTZ G) a
        (PhysicalResidualTZ.graphMapTZ G x) i := by
  have hr : G.radialScale * x.2 0 ≠ 0 := (mul_pos hl hx).ne'
  have hd := hasFDerivAt_graphMapTZ G hr
  refine realCurl_pull (Γ := PhysicalResidualTZ.graphMapTZ G)
    (r := LinearWaveResidual.coordinateRadius) hl.ne' hx.ne' hd.differentiableAt ?_ ?_ ?_ rfl
    (fun j ↦ differentiableAt_pi.1 ha j) c i
  · rw [hd.fderiv, ContinuousLinearMap.comp_apply, G.map_radial hr, map_smul]
    rfl
  · rw [hd.fderiv, ContinuousLinearMap.comp_apply, G.map_angular hr]
    rfl
  · rw [hd.fderiv, ContinuousLinearMap.comp_apply, G.map_axial hr, map_smul]
    rfl

/-- **The chart curl is the cylindrical curl along the frame of the band graph.** The radial,
angular and axial chart directions of band `n` are the radial, angular and axial fields of the
band graph with the common gap, with the slow coordinates in the order `(T, Z)`, and the chart
radius is the radius of the cylinder. -/
theorem chartCurl_eq_realCurl (B n : ℕ) (F : Point × ℝ → Fin 3 → ℝ) (y : Point × ℝ) :
    chartCurl B n F y =
      PhysicalCurlCovariance.realCurl PhysicalResidualBridge.ScaledGraph.radius
        (PhysicalResidualTZ.graphRadialTZ (bandGraph SelectedPrimary.h n (commonGap n)))
        PhysicalResidualTZ.graphAngularTZ
        (PhysicalResidualTZ.graphAxialTZ (bandGraph SelectedPrimary.h n (commonGap n))) F y := by
  have hG : bandGraph SelectedPrimary.h n (commonGap n) =
      PhysicalResidualBridge.commonGraph (ChartScales.Q n) SelectedPrimary.h
        (CommonWindow.index SelectedPrimary.h n) := bandGraph_windowGap n
  have hrad : radialDir B n =
      PhysicalResidualTZ.graphRadialTZ (bandGraph SelectedPrimary.h n (commonGap n)) := by
    funext w
    have h := SelectedPrimaryCoherence.chart_radial_swap B n w
    rw [← hG] at h
    exact congrArg PhysicalResidualTZ.swapCylinder h
  have hax : axialDir B n =
      PhysicalResidualTZ.graphAxialTZ (bandGraph SelectedPrimary.h n (commonGap n)) := by
    funext w
    have h := SelectedPrimaryCoherence.chart_axial_swap B n SelectedPrimary.standardRegion w
    rw [← hG] at h
    exact congrArg PhysicalResidualTZ.swapCylinder h
  unfold chartCurl
  rw [hrad, hax]
  rfl

/-! ## The residual of the stage fields near a point of a band -/

/-- Above the geometric threshold, the Navier–Stokes residual of the uncut stage-`J` field is
smooth on the open set `t < 1`, `q < qbig`, on which every stage of the construction is
smooth. -/
theorem residual_contDiffOn (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ) :
    ContDiffOn ℝ ∞ (residual (velocity B N0 hN J) (pressure B N0 hN J))
      (CutStageEstimates.physicalSublevel SelectedPrimary.h
        (SelectedCandidateConstruction.qbig B N0)) := by
  have hU := CutStageEstimates.physicalSublevel_open SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half (SelectedCandidateConstruction.qbig B N0)
  exact ResidualRegularity.contDiffOn_residual hU
    (MixedDiagonalResidual.uncutVelocity_smooth hU
      ((SelectedCandidateAssembly.estimates B N0 hN).smooth 0)
      ((SelectedCandidateAssembly.estimates B N0 hN).smooth 1) J)
    (ContDiffOn.sum fun k _ ↦ (SelectedCandidateAssembly.estimates B N0 hN).smooth 2 k)

/-- From the residual band on, a space-time point `point t r θ z` with `t < 1` and `r > 0`
whose graph point lies in the strip of band `n` lies in the set `t < 1`, `q < qbig`. -/
theorem point_mem_physicalSublevel {n : ℕ}
    (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n) {t r z : ℝ} (ht : t < 1)
    (hr : 0 < r)
    (hp : PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z) ∈
      SelectedInitialization.geometry.strip.domain) (θ : ℝ) :
    point t r θ z ∈ CutStageEstimates.physicalSublevel SelectedPrimary.h
      (SelectedCandidateConstruction.qbig B N0) := by
  have hQ := ChartScales.Q_pos n
  have hg : PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r θ z) =
      PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z) := by
    rw [PhysicalOscillation.graph_point n _ hr θ z, PhysicalOscillation.graph_point n _ hr 0 z]
  have hpre : point t r θ z ∈ PhysicalWaveSum.preterminal := ht
  have hq := ((PhysicalOscillation.mem_strip_iff _).1 hp).1.2.2
  rw [← hg, PhysicalMeanJetBounds.graph_q_eq SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half n (commonGap n) hpre, div_lt_iff₀ hQ] at hq
  exact ⟨hpre, hq.trans_le ((mul_le_mul_of_nonneg_left
    (SelectedPrimaryCovariance.Q_antitone hn) (by norm_num)).trans
    (SelectedCandidateConstruction.two_mul_Q_residualBand B N0).le)⟩

/-- **The chart identity for the curl.** Above the geometric threshold, let `n` be a band from
the residual band on and `(t, r, z)` with `t < 1`, `r > 0` such that the graph point `p` of the
physical points `point t r θ z` lies in the strip. Then, for every angle `θ` and every component
`i`, the chart curl of the chart residual of the stage-`J` state at `(p, θ)` is
`Q_n^(2A + 1)` times component `i` of the spatial curl of the Navier–Stokes residual of the
stage-`J` field at `point t r θ z`, rotated by `-θ` about the axis. Here
`2A + 1 = residualDegree h + 1/2 = 2 + 2h`.

Why it matters: it turns a bound for the chart curl into a bound for the curl in space. The
factor `Q_n^(2 + 2h)` is the only change, and it is not growth of the curl.
Proof idea: the chain rule. Near the point the residual is the rescaled, rotated chart residual
read through the graph map (`stageResidual_graphMap`). Its spatial curl is a cylindrical curl
in the coordinates `(r, θ, z)` (`PhysicalCurlCovariance.curl_of_representation`), and the graph
map pulls that curl back to the chart with the factor of its radial scale
(`realCurl_graphMapTZ`). -/
theorem chartCurl_point (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n)
    {t r z : ℝ} (ht : t < 1) (hr : 0 < r)
    (hp : PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z) ∈
      SelectedInitialization.geometry.strip.domain) (θ : ℝ) (i : Fin 3) :
    chartCurl B n (stageResidual B N0 J n)
        (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z), θ) i =
      ChartScales.Q n ^ (residualDegree SelectedPrimary.h + 1 / 2) *
        CylindricalResidual.frame (-θ)
          (SpatialCurl.spatialCurl (residual (velocity B N0 hN J) (pressure B N0 hN J))
            (point t r θ z)) i := by
  have hQ := ChartScales.Q_pos n
  -- the cylindrical point `(t, (r, θ, z))` and its graph point
  have hq0 : (AxisymmetricResidual.pack r θ z) 0 = r := AxisymmetricResidual.pack_zero r θ z
  have hq1 : (AxisymmetricResidual.pack r θ z) 1 = θ := AxisymmetricResidual.pack_one r θ z
  have hpos : 0 < ((t, AxisymmetricResidual.pack r θ z) : SpaceTime).2 0 := by rwa [hq0]
  have hΓ := graphMapTZ_point n (t := t) hr θ z
  have hmem : PhysicalResidualTZ.graphMapTZ (bandGraph SelectedPrimary.h n (commonGap n))
      (t, AxisymmetricResidual.pack r θ z) ∈ SelectedPolarCoverage.nativeDomain := by
    rw [hΓ]
    refine ⟨⟨SelectedInitialization.geometry.strip_subset hp, ?_⟩, mem_univ _⟩
    change 0 < (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z)).1
    rw [PhysicalOscillation.graph_point n _ hr 0 z]
    exact mul_pos (Real.rpow_pos_of_pos hQ _) hr
  have hl : 0 < (bandGraph SelectedPrimary.h n (commonGap n)).radialScale :=
    Real.rpow_pos_of_pos hQ _
  have hS := (isOpen_graphSourceTZ _ hl SelectedPolarCoverage.nativeDomain_open).mem_nhds
    (show ((t, AxisymmetricResidual.pack r θ z) : SpaceTime) ∈ PhysicalResidualTZ.graphSourceTZ
      (bandGraph SelectedPrimary.h n (commonGap n)) SelectedPolarCoverage.nativeDomain from
      ⟨hpos, hmem⟩)
  -- the physical residual is differentiable at the point
  have hA : DifferentiableAt ℝ (residual (velocity B N0 hN J) (pressure B N0 hN J))
      (t, CylindricalResidual.chart (AxisymmetricResidual.pack r θ z)) := by
    rw [← point_eq_chart]
    exact ((residual_contDiffOn hN J).contDiffAt
      ((CutStageEstimates.physicalSublevel_open SelectedPrimary.outgoing.data.h_pos
        SelectedPrimary.outgoing.data.h_lt_half _).mem_nhds
          (point_mem_physicalSublevel hn ht hr hp θ))).differentiableAt (by simp)
  -- near the cylindrical point it is the rotated and rescaled chart residual on the graph
  have hrep : (fun w : SpaceTime ↦ residual (velocity B N0 hN J) (pressure B N0 hN J)
        (w.1, CylindricalResidual.chart w.2)) =ᶠ[𝓝 (t, AxisymmetricResidual.pack r θ z)]
      fun w ↦ CylindricalResidual.frame (w.2 1)
        (ChartScales.Q n ^ (-residualDegree SelectedPrimary.h) •
          PhysicalResidualJetBounds.vectorMap (stageResidual B N0 J n
            (PhysicalResidualTZ.graphMapTZ (bandGraph SelectedPrimary.h n (commonGap n)) w))) := by
    filter_upwards [hS, (isOpen_lt continuous_fst continuous_const).mem_nhds
      (show ((t, AxisymmetricResidual.pack r θ z) : SpaceTime).1 < 1 from ht)] with w hw1 hw2
    rw [map_smul]
    exact physical_vector_of_components hQ SelectedPrimary.h (w.2 1) _ _
      fun j ↦ stageResidual_graphMap hN J hn hw2 hw1 j
  have hRd : DifferentiableAt ℝ (stageResidual B N0 J n) (PhysicalResidualTZ.graphMapTZ
      (bandGraph SelectedPrimary.h n (commonGap n)) (t, AxisymmetricResidual.pack r θ z)) :=
    ((stageResidual_contDiffOn hN J hn).contDiffAt
      (SelectedPolarCoverage.nativeDomain_open.mem_nhds hmem)).differentiableAt (by simp)
  have hW : DifferentiableAt ℝ (fun w : SpaceTime ↦
      ChartScales.Q n ^ (-residualDegree SelectedPrimary.h) •
        PhysicalResidualJetBounds.vectorMap (stageResidual B N0 J n
          (PhysicalResidualTZ.graphMapTZ (bandGraph SelectedPrimary.h n (commonGap n)) w)))
      (t, AxisymmetricResidual.pack r θ z) :=
    (PhysicalResidualJetBounds.vectorMap.differentiableAt.comp _ (hRd.comp _
      (hasFDerivAt_graphMapTZ _ (mul_pos hl hpos).ne').differentiableAt)).fun_const_smul _
  -- the curl of the physical residual in cylindrical components, then the pull-back
  have hcurl := PhysicalCurlCovariance.curl_of_representation hA hW (by rw [hq0]; exact hr.ne')
    hrep i
  have hfun : (fun (w : SpaceTime) (j : Fin 3) ↦
      (ChartScales.Q n ^ (-residualDegree SelectedPrimary.h) •
        PhysicalResidualJetBounds.vectorMap (stageResidual B N0 J n
          (PhysicalResidualTZ.graphMapTZ (bandGraph SelectedPrimary.h n (commonGap n)) w))) j) =
      fun w j ↦ ChartScales.Q n ^ (-residualDegree SelectedPrimary.h) *
        stageResidual B N0 J n
          (PhysicalResidualTZ.graphMapTZ (bandGraph SelectedPrimary.h n (commonGap n)) w) j := by
    funext w j
    rw [PiLp.smul_apply, smul_eq_mul, vectorMap_apply]
  rw [hq1, ← point_eq_chart, hfun, realCurl_graphMapTZ _ hl hpos hRd, hΓ,
    ← chartCurl_eq_realCurl B] at hcurl
  have hone : ChartScales.Q n ^ (residualDegree SelectedPrimary.h + 1 / 2) *
      (ChartScales.Q n ^ (-residualDegree SelectedPrimary.h) *
        (bandGraph SelectedPrimary.h n (commonGap n)).radialScale) = 1 := by
    change ChartScales.Q n ^ (residualDegree SelectedPrimary.h + 1 / 2) *
      (ChartScales.Q n ^ (-residualDegree SelectedPrimary.h) *
        ChartScales.Q n ^ (-(1 / 2 : ℝ))) = 1
    rw [← Real.rpow_add hQ, ← Real.rpow_add hQ]
    have h0 : residualDegree SelectedPrimary.h + 1 / 2 +
        (-residualDegree SelectedPrimary.h + -(1 / 2 : ℝ)) = 0 := by ring
    rw [h0, Real.rpow_zero]
  rw [hcurl, ← mul_assoc, hone, one_mul]

/-- **From the chart to space-time at one point.** Above the geometric threshold, let `n` be a
band from the residual band on and `(t, r, z)` with `t < 1`, `r > 0` such that the graph point
`p` of the physical points `point t r θ z` lies in the strip. If some component of the chart curl
of the chart residual of the stage-`J` state differs by at least `E` in absolute value between
`(p, θ)` and `(p, θ')`, then at one of the two angles `φ ∈ {θ, θ'}` the spatial curl of the
Navier–Stokes residual `R_J` of the stage-`J` field satisfies
`E / 2 ≤ Q_n^(2 + 2h) ‖curl R_J (t, r, φ, z)‖`, with `2 + 2h = residualDegree h + 1/2`.

Why it matters: a difference between two angles on the chart becomes a lower bound at one
space-time point.
Proof idea: by `chartCurl_point` the difference is `Q_n^(2 + 2h)` times a difference of
components of two rotated curls. A component of a rotated vector is at most the norm of the
vector, so one of the two norms is at least half of the difference. -/
theorem exists_curl_ge_of_chartCurl_sub (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J : ℕ) {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n)
    {t r z : ℝ} (ht : t < 1) (hr : 0 < r)
    (hp : PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z) ∈
      SelectedInitialization.geometry.strip.domain) {θ θ' : ℝ} {i : Fin 3} {E : ℝ}
    (hb : E ≤ |chartCurl B n (stageResidual B N0 J n)
          (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z), θ) i -
        chartCurl B n (stageResidual B N0 J n)
          (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 z), θ') i|) :
    ∃ φ : ℝ, (φ = θ ∨ φ = θ') ∧ E / 2 ≤
      ChartScales.Q n ^ (residualDegree SelectedPrimary.h + 1 / 2) *
        ‖SpatialCurl.spatialCurl (residual (velocity B N0 hN J) (pressure B N0 hN J))
          (point t r φ z)‖ := by
  have hQd : 0 < ChartScales.Q n ^ (residualDegree SelectedPrimary.h + 1 / 2) :=
    Real.rpow_pos_of_pos (ChartScales.Q_pos n) _
  rw [chartCurl_point hN J hn ht hr hp θ i, chartCurl_point hN J hn ht hr hp θ' i, ← mul_sub,
    abs_mul, abs_of_pos hQd] at hb
  -- a component of a rotated vector is at most the norm of the vector
  have hcomp (φ : ℝ) (v : ℝ^3) : |CylindricalResidual.frame (-φ) v i| ≤ ‖v‖ := by
    rw [← AxisymmetricCore.norm_frame (-φ) v, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ i
  have hsum : E ≤
      ChartScales.Q n ^ (residualDegree SelectedPrimary.h + 1 / 2) *
          ‖SpatialCurl.spatialCurl (residual (velocity B N0 hN J) (pressure B N0 hN J))
            (point t r θ z)‖ +
        ChartScales.Q n ^ (residualDegree SelectedPrimary.h + 1 / 2) *
          ‖SpatialCurl.spatialCurl (residual (velocity B N0 hN J) (pressure B N0 hN J))
            (point t r θ' z)‖ := by
    rw [← mul_add]
    exact hb.trans (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hcomp θ _) (hcomp θ' _))) hQd.le)
  by_cases hθ : E / 2 ≤ ChartScales.Q n ^ (residualDegree SelectedPrimary.h + 1 / 2) *
      ‖SpatialCurl.spatialCurl (residual (velocity B N0 hN J) (pressure B N0 hN J))
        (point t r θ z)‖
  · exact ⟨θ, Or.inl rfl, hθ⟩
  · refine ⟨θ', Or.inr rfl, ?_⟩
    push Not at hθ
    linarith

/-- **The curl of the residual of every stage from below, near a prescribed slow time.** Let
`R_J` be the Navier–Stokes residual, at viscosity one, of the uncut stage-`J` field of the
construction with budget `B` and threshold `N0` (`StageOscillation.velocity`, `pressure`). Above
the geometric threshold there is one constant `C ≥ 1` such that for every `T₀ ∈ (1/2, 2)`, every
`μ > 0` and every stage `J` there is `N` such that for every band `n ≥ N` there are a time
`t < 1`, a radius `r > 0` and an angle `θ` with `|(1 - t) / Q_n - T₀| ≤ μ` and
`exp (-C n²) ≤ Q_n^(2 + 2h) ‖curl R_J (t, r, θ, 0)‖`, where the curl is taken in space and
`2 + 2h = residualDegree h + 1/2`. The point lies on the plane `z = 0` at the scale of band `n`:
`(1 - t) / Q_n ∈ (1/2, 2)` and the profile radius lies strictly between the two edge radii. The
constant `C` does not depend on the stage, on `T₀` or on `μ`; the threshold `N` may, and neither
is computed.

Why it matters: for every stage it gives a point in every large band where the curl of the
residual is not zero, with one constant for all stages. The lower bounds for the force of the
cut sums and of the schedules with gaps are this statement, read where the force is the
residual of a stage (`exists_curl_ge_truncated`, `exists_curl_ge_of_gaps`).
Proof idea: take a good point on the graph near the slow time `T₀`
(`PhysicalOscillation.exists_goodPoint_graph_near`), apply the chart inequality there
(`exists_goodPoint_curl_oscillation_ge`), and pass to space-time at one of the two angles
(`exists_curl_ge_of_chartCurl_sub`). The factor `1/2` is absorbed in the constant. -/
@[answers force truncation : construction]
theorem exists_curl_ge_near (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T₀ ∈ Ioo (1 / 2 : ℝ) 2, ∀ μ : ℝ, 0 < μ → ∀ J : ℕ, ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∃ t r θ : ℝ, t < 1 ∧ 0 < r ∧
        |(1 - t) / ChartScales.Q n - T₀| ≤ μ ∧
        (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
        ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r / Real.sqrt ((1 - t) / ChartScales.Q n) ∈
          Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
            (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
        Real.exp (-(C * (n : ℝ) ^ 2)) ≤
          ChartScales.Q n ^ (residualDegree SelectedPrimary.h + 1 / 2) *
            ‖SpatialCurl.spatialCurl (residual (velocity B N0 hN J) (pressure B N0 hN J))
              (point t r θ 0)‖ := by
  -- good points on the graph with one constant `M`, and the chart inequality for this `M`
  obtain ⟨M, hM, hgood⟩ := PhysicalOscillation.exists_goodPoint_graph_near B N0
  obtain ⟨C, hC, hosc⟩ := exists_goodPoint_curl_oscillation_ge (B := B) (N0 := N0) hN hM
  refine ⟨C + 1, by linarith, fun T₀ hT₀ μ hμ J ↦ ?_⟩
  obtain ⟨N₁, hgood⟩ := hgood T₀ hT₀ μ hμ
  obtain ⟨N₂, hosc⟩ := hosc J
  refine ⟨max (max N₁ N₂) (max (SelectedCandidateConstruction.residualBand B N0) 1),
    fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnr : SelectedCandidateConstruction.residualBand B N0 ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn0 : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  -- a good point of band `n` near the slow time `T₀`, two angles there, one of them in space
  obtain ⟨t, r, l, k, ht, hr, hnear, hg⟩ := hgood n hn1
  obtain ⟨θ, θ', i, hb⟩ := hosc n hn2 l _ k hg
  obtain ⟨hT, hρ⟩ := (PhysicalOscillation.graph_point_mem_strip_iff n hr ht).1 hg.strip
  obtain ⟨φ, -, hφ⟩ := exists_curl_ge_of_chartCurl_sub hN J hnr ht hr hg.strip hb
  -- `exp (-(C + 1) n²) ≤ exp (-C n²) / 2` for `n ≥ 1`
  have hexp : Real.exp (-((C + 1) * (n : ℝ) ^ 2)) ≤ Real.exp (-(C * (n : ℝ) ^ 2)) / 2 := by
    have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith
    have h2 : (2 : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) := by
      have h3 := Real.add_one_le_exp ((n : ℝ) ^ 2)
      linarith
    have hsplit : -((C + 1) * (n : ℝ) ^ 2) = -(C * (n : ℝ) ^ 2) + -((n : ℝ) ^ 2) := by ring
    rw [hsplit, Real.exp_add, Real.exp_neg ((n : ℝ) ^ 2), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h2) (Real.exp_pos _).le
  exact ⟨t, r, φ, ht, hr, hnear, hT, hρ, hexp.trans hφ⟩

end NavierStokes.ForceCurl
