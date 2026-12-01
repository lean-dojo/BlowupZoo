/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Actual.Cycle.ResidualBounds
import NavierStokes.Actual.Stage.InitialData
import NavierStokes.Precision.Absorbed
import NavierStokes.Precision.WaveSize
import NavierStokes.Robustness.AxisymmetricCore
import NavierStokes.Robustness.PhysicalOscillation
import Questions.NavierStokes

/-!
# The size of the waves against the base flow at space-time points

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? The bound of the module `WaveSize`
for the size of the waves is stated in the normalized variables of a band chart. Does it hold for
the physical velocity fields at a point of space-time, and at which points? This file states it
for the curl of the primary potential (the velocity of the stage-zero waves) against the base
velocity, at every space-time point of the active cone at the scale of a band.

## The idea

The chart of band `n` evaluates its fields at the chart point `chartPoint n z` of a space-time point
`z`: radius `Q_n^(-1/2) r`, slow time `(1 - t) / Q_n`, slow axial coordinate `Q_n^(-D) a`. At that
point the seed oscillation and the base of the chart are the cylindrical components of two physical
fields multiplied by the same positive factor `Q_n^A` (`seed_oscillation_chartPoint`,
`base_chartPoint`). The factor cancels in the ratio, so the chart inequality is the physical
inequality, component by component in the cylindrical frame at the point. The frame is orthonormal
and the azimuthal component is at most the norm, so three components give the statement in norm with
the factor `√3`.

A space-time point is given, as in `InitialPhysicalData.velocity_chart_slow`, by `z :
ProblemStatement.SpaceTime` holding the time `t = z.1` and the cylindrical coordinates `(r, θ, a) =
(z.2 0, z.2 1, z.2 2)`; the Cartesian point is `(z.1, CylindricalResidual.chart z.2)`. For a
Cartesian vector `V`, the vector `CylindricalResidual.frame (-θ) V` holds its radial, azimuthal and
axial components at the angle `θ`. Below `Q_n = 2^(-n)`, `ε_n = Q_n^h`, `S_n = n²`, `A = 1/2 + h`
and `D = 1/2 - h`.

## Main results

Every statement is for the selected construction (with every budget `B` and threshold `N0` where
they occur), every band `n` and every space-time point as stated. The constants `K` and `d` are
existential. In the bullets below "angular component" means the azimuthal component, index `1` of
the frame.

* **definition** `chartPoint n z`: the chart point of band `n` of the space-time point `z`, the
  point at which the band graph `SelectedCandidateConstruction.graph n` evaluates the chart
  fields. Its radius is `Q_n^(-1/2) r`, its slow time `(1 - t) / Q_n` and its slow axial
  coordinate `Q_n^(-D) a` (`chartPoint_radius`, `chartPoint_time`, `chartPoint_axial`).
* **construction** `chartPoint_mem_strip_iff`: for `t < 1` the chart point of band `n` lies in
  the strip exactly when the similarity scale `q` of the space-time point satisfies
  `q / Q_n ∈ (1/2, 2)` and the profile radius `r / √q` lies strictly between the two edge radii.
* **construction** `lt_one_and_pos_of_mem_strip`: a space-time point whose chart point lies in
  the strip has `t < 1` and `r > 0`.
* **construction** `exists_chartPoint_mem_strip`: every band has a space-time point whose chart
  point lies in the strip.
* **construction** `cylinderPoint_chartPoint`: the chart point of `z` with the angle of `z` is
  sent back to `z`.
* **construction** `seed_oscillation_chartPoint`: for `t < 1`, `r > 0` and slow coordinates in
  the standard region, component `i` of the stage-zero oscillation at the chart point and the
  angle `θ` is `Q_n^A` times component `i` of the curl of the potential in the frame of the angle
  `θ`.
* **construction** `base_chartPoint`: for `t < 1` and `r > 0`, the radial, angular and axial
  components of the base of the chart at the chart point are `Q_n^A` times those of the base
  velocity.
* **construction** `abs_frame_le_of_chart`, `norm_le_of_chart`: for `t < 1` and `r > 0`, a bound
  `|c| ≤ R |base.angular n x|` at the chart point `x`, for the chart value `c` of a component of
  a vector `V`, gives the same bound with `R` for that component of `V` against the angular
  component of the base velocity at the space-time point; for all three components and `R ≥ 0`,
  `‖V‖ ≤ √3 R ‖base velocity‖`. `abs_curl_potential_le_of_chart`,
  `norm_curl_potential_le_of_chart`: the case of the stage-zero oscillation and the curl of the
  potential, where the chart point lies in the strip.
* **construction** `abs_curl_potential_le_swirl` (the waves against the swirl of the base flow):
  there are `K ≥ 0` and `d` such that for every band `n` and every space-time point whose chart
  point of band `n` lies in the strip, the absolute value of every cylindrical component of the
  curl of the potential is at most `K ε_n^(1/2) (max 1 S_n)^d` times the absolute value of the
  angular component of the base velocity at the same space-time point.
* **construction** `norm_curl_potential_le_base`: there the norm of the curl of the potential is
  at most `√3 K ε_n^(1/2) (max 1 S_n)^d` times the norm of the base velocity.
* **construction** `norm_curl_potential_le_base_of_scale`: the same for every band `n` and every
  space-time point with `t < 1`, `q / Q_n ∈ (1/2, 2)` and `r / √q` strictly between the two edge
  radii.

## Relations

* Uses `abs_seed_oscillation_le_base` (module `WaveSize`: the chart inequality),
  `InitialPhysicalData.velocity_chart_slow` (the seed oscillation is the chart form of the curl of
  the potential) and `SelectedBaseResidual.velocityAtScale_eq_baseComponents` (the base of the chart
  is the chart form of `AnnularSlowBase.velocity`).

* `abs_curl_potential_le_swirl` is `abs_seed_oscillation_le_base` carried through
  `abs_curl_potential_le_of_chart`; `norm_curl_potential_le_base_of_scale` is
  `norm_curl_potential_le_base` with the hypothesis rewritten by `chartPoint_mem_strip_iff`.

* `exists_chartPoint_mem_strip` shows that the hypothesis "chart point in the strip" is satisfiable
  at every band.

* Used by the module `Stored`, which states the same inequalities with the pair `(K, d)` as a
  parameter and adds the rounding consequences.

## What stays open

`K` and `d` are those of `abs_seed_oscillation_le_base` (the proofs pass them on); they come from
existence statements and are not computed, and the statements here only say that such `K` and
`d` exist. The theorems on the potential are for the curl of the primary potential, which is the
stage-zero wave velocity: the wave increments of the correction cycles, the mean corrections and
the cutoffs of the stage sum are not included, and no chart field other than the stage-zero
oscillation is shown here to be the chart form of a physical field. The points are those of the
active cone at the scale of band `n` (chart point in the strip); nothing is stated on the axis
`r = 0`, at `t ≥ 1`, outside the cone, or for a band whose scale is not within a factor two of the
similarity scale of the point. Where the waves vanish the inequalities say nothing. This file
proves no lower bound for the waves. The lower bound of the module `Lower` is for the radial
component of the seed oscillation at one strip point and one angle of the lifted band chart of
each large band (`Lower.exists_oscillation_ge`); that point is not shown to be the chart point of
a space-time point, so no lower bound at a space-time point follows. Later stages: `StagePhysical`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The scales (6.1), (6.2) and the physical evaluation map (6.3); Proposition 9.5: the initial
  fields as curls of the primary potentials.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.Precision.WaveSize

open CorrectionInitialization SelectedPrimaryBounds

/-! ### The chart point of a space-time point -/

/-- The chart point of band `n` of the space-time point with time `z.1` and cylindrical
coordinates `z.2 = (r, θ, a)`: the point of the band graph `SelectedCandidateConstruction.graph n`
(the common graph of band `n`) over `z`, in the order radius, slow time, slow axial coordinate,
torus coordinate, without the angle. It is `SelectedMeanPotentialRealization.chartPoint` at the
graph of band `n`. -/
def chartPoint (n : ℕ) (z : ProblemStatement.SpaceTime) : Point :=
  SelectedMeanPotentialRealization.chartPoint (SelectedCandidateConstruction.graph n) z

/-- The common graph of band `n` sends `z` to its chart point and the angle `z.2 1`. -/
private theorem swapCylinder_map (n : ℕ) (z : ProblemStatement.SpaceTime) :
    PhysicalResidualTZ.swapCylinder ((PhysicalResidualBridge.commonGraph (ChartScales.Q n)
      SelectedPrimary.h (CommonWindow.index SelectedPrimary.h n)).map z) =
      (chartPoint n z, z.2 1) := rfl

/-- The radius of the chart point of band `n` is `Q_n^(-1/2) r`. It holds by definition; it is
stated so that the later proofs can rewrite with it. -/
theorem chartPoint_radius (n : ℕ) (z : ProblemStatement.SpaceTime) :
    (chartPoint n z).1 = ChartScales.Q n ^ (-(1 / 2 : ℝ)) * z.2 0 := rfl

/-- The slow time of the chart point of band `n` is `(1 - t) / Q_n`. It makes the time scale of
the band explicit. Proof idea: the product of the three scales of the band graph in front of
`1 - t` is `Q_n^(-1)`. -/
theorem chartPoint_time (n : ℕ) (z : ProblemStatement.SpaceTime) :
    (chartPoint n z).2.1.1 = (1 - z.1) / ChartScales.Q n := by
  have h : (SelectedCandidateConstruction.graph n).velocityScale *
      (SelectedCandidateConstruction.graph n).radialScale *
      (SelectedCandidateConstruction.graph n).epsilon = ChartScales.Q n ^ (-1 : ℝ) :=
    PhysicalResidualBridge.commonGraph_slowTimeScale (ChartScales.Q_pos n) SelectedPrimary.h _
  change _ * _ * _ * (1 - z.1) = _
  rw [h, Real.rpow_neg_one, inv_mul_eq_div]

/-- The slow axial coordinate of the chart point of band `n` is `Q_n^(-D) a`. It makes the axial
scale of the band explicit. Proof idea: the product of the two scales of the band graph in front
of `a` is `Q_n^(-D)`. -/
theorem chartPoint_axial (n : ℕ) (z : ProblemStatement.SpaceTime) :
    (chartPoint n z).2.1.2 =
      ChartScales.Q n ^ (-CoordinateAlgebra.D SelectedPrimary.h) * z.2 2 := by
  have h : (SelectedCandidateConstruction.graph n).radialScale *
      (SelectedCandidateConstruction.graph n).epsilon =
      ChartScales.Q n ^ (-CoordinateAlgebra.D SelectedPrimary.h) :=
    PhysicalResidualBridge.commonGraph_axialScale (ChartScales.Q_pos n) SelectedPrimary.h _
  change _ * _ * z.2 2 = _
  rw [h]

/-- `√Q_n · Q_n^(-1/2) = 1`. -/
private theorem sqrt_mul_rpow (n : ℕ) :
    Real.sqrt (ChartScales.Q n) * ChartScales.Q n ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (ChartScales.Q_pos n)]
  norm_num

/-- The slow time and the slow axial coordinate of the band graph of the Cartesian point, for
every cover gap `d`, are those of the chart point. -/
theorem graph_slow_eq (n d : ℕ) (z : ProblemStatement.SpaceTime) :
    (PhysicalMeanJetBounds.graph SelectedPrimary.h n d
      (z.1, CylindricalResidual.chart z.2)).2.1 = (chartPoint n z).2.1 := by
  have h2 : CylindricalResidual.chart z.2 2 = z.2 2 := AxisymmetricResidual.pack_two _ _ _
  rw [PhysicalMeanJetBounds.graph_slow]
  refine Prod.ext ?_ ?_
  · exact (chartPoint_time n z).symm
  · change ChartScales.Q n ^ (-CoordinateAlgebra.D SelectedPrimary.h) *
      CylindricalResidual.chart z.2 2 = (chartPoint n z).2.1.2
    rw [chartPoint_axial, h2]

/-- A space-time point whose chart point of band `n` lies in the strip has `t < 1` and
`r > 0`.

Why it matters: the chart identities for the waves and the base flow need `t < 1` and `r > 0`;
the strip hypothesis supplies both. Proof idea: on the strip the slow time and the radius of the
chart point are positive, and they are positive multiples of `1 - t` and of `r`. -/
theorem lt_one_and_pos_of_mem_strip {n : ℕ} {z : ProblemStatement.SpaceTime}
    (hx : chartPoint n z ∈ strip.domain) : z.1 < 1 ∧ 0 < z.2 0 := by
  have hQ := ChartScales.Q_pos n
  have hT := mul_pos (BaseContextAssembly.nativeStrip_time SelectedPrimary.nominal
    SelectedPrimary.standardRegion hx) hQ
  have hR := mul_pos (Real.sqrt_pos.2 hQ) (BaseContextAssembly.nativeStrip_radius
    SelectedPrimary.nominal SelectedPrimary.standardRegion hx)
  rw [chartPoint_time, div_mul_cancel₀ _ hQ.ne'] at hT
  rw [chartPoint_radius, ← mul_assoc, sqrt_mul_rpow, one_mul] at hR
  exact ⟨by linarith, hR⟩

/-- **Which space-time points have their chart point in the strip.** For `t < 1`, the chart point
of band `n` lies in the strip exactly when the similarity scale `q` of the space-time point
(`PhysicalWaveSum.physicalQ`) satisfies `q / Q_n ∈ (1/2, 2)` and the profile radius `r / √q` lies
strictly between the two edge radii.

Why it matters: it states the hypothesis "chart point in the strip" of the physical bounds in the
variables of the space-time point: the point lies in the active cone and the scale of band `n` is
within a factor two of its similarity scale. Proof idea: the similarity coordinate of the chart
point is `q / Q_n` and its profile radius is `r / √q`; the strip is defined by these two
quantities and a positive slow time. -/
@[answers precision : construction]
theorem chartPoint_mem_strip_iff (n : ℕ) {z : ProblemStatement.SpaceTime} (ht : z.1 < 1) :
    chartPoint n z ∈ strip.domain ↔
      PhysicalWaveSum.physicalQ SelectedPrimary.h (z.1, CylindricalResidual.chart z.2) /
          ChartScales.Q n ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧
        z.2 0 / Real.sqrt (PhysicalWaveSum.physicalQ SelectedPrimary.h
          (z.1, CylindricalResidual.chart z.2)) ∈
          Set.Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
            (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) := by
  have hQ := ChartScales.Q_pos n
  have hq : 0 < PhysicalWaveSum.physicalQ SelectedPrimary.h
      (z.1, CylindricalResidual.chart z.2) :=
    PhysicalWaveSum.physicalQ_pos SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half ht
  -- the similarity coordinate of the chart point is `q / Q_n`
  have hcq : SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) (chartPoint n z).2.1 =
      PhysicalWaveSum.physicalQ SelectedPrimary.h (z.1, CylindricalResidual.chart z.2) /
        ChartScales.Q n := by
    rw [← graph_slow_eq n 0 z]
    exact PhysicalMeanJetBounds.graph_q_eq SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half n 0 ht
  have hT : 0 < (chartPoint n z).2.1.1 := by
    rw [chartPoint_time]
    exact div_pos (sub_pos.2 ht) hQ
  have hsQ := (Real.sqrt_pos.2 hQ).ne'
  have hsq := (Real.sqrt_pos.2 hq).ne'
  -- the profile radius of the chart point is `r / √q`
  have hrad : (chartPoint n z).1 / Real.sqrt (PhysicalWaveSum.physicalQ SelectedPrimary.h
      (z.1, CylindricalResidual.chart z.2) / ChartScales.Q n) =
      z.2 0 / Real.sqrt (PhysicalWaveSum.physicalQ SelectedPrimary.h
        (z.1, CylindricalResidual.chart z.2)) := by
    rw [chartPoint_radius, Real.sqrt_div hq.le, Real.rpow_neg hQ.le, ← Real.sqrt_eq_rpow]
    field_simp
  -- the strip: positive slow time, similarity coordinate in `(1/2, 2)`, profile radius between
  -- the two edge radii
  refine (PhysicalOscillation.mem_strip_iff (chartPoint n z)).trans ?_
  rw [hcq, hrad]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hT, h.1⟩, h.2⟩⟩

/-- The cylinder map of band `n` sends the chart point of `z` with the angle of `z` back to `z`:
time `1 - Q_n T`, radius `√Q_n R` and axial coordinate `Q_n^D Z`.

Why it matters: the base of the chart is evaluated through this map, so the identity places it at
the space-time point `z` (`base_chartPoint`). Proof idea: the three scales of the chart point
cancel against those of the cylinder map. -/
theorem cylinderPoint_chartPoint (n : ℕ) (z : ProblemStatement.SpaceTime) :
    SelectedBaseResidual.cylinderPoint SelectedPrimary.h (ChartScales.Q n)
      (chartPoint n z, z.2 1) = z := by
  have hQ := ChartScales.Q_pos n
  have hd : ChartScales.Q n ^ CoordinateAlgebra.D SelectedPrimary.h *
      ChartScales.Q n ^ (-CoordinateAlgebra.D SelectedPrimary.h) = 1 := by
    rw [← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero]
  have ht : ChartScales.Q n * ((1 - z.1) / ChartScales.Q n) = 1 - z.1 :=
    mul_div_cancel₀ _ hQ.ne'
  refine Prod.ext ?_ ?_
  · change 1 - ChartScales.Q n * (chartPoint n z).2.1.1 = z.1
    rw [chartPoint_time, ht, sub_sub_cancel]
  · change AxisymmetricResidual.pack (Real.sqrt (ChartScales.Q n) * (chartPoint n z).1) (z.2 1)
      (ChartScales.Q n ^ CoordinateAlgebra.D SelectedPrimary.h * (chartPoint n z).2.1.2) = z.2
    rw [chartPoint_radius, chartPoint_axial, ← mul_assoc, sqrt_mul_rpow, one_mul, ← mul_assoc, hd,
      one_mul]
    ext j
    fin_cases j
    · exact AxisymmetricResidual.pack_zero _ _ _
    · exact AxisymmetricResidual.pack_one _ _ _
    · exact AxisymmetricResidual.pack_two _ _ _

/-! ### The chart fields at the chart point of a space-time point -/

/-- **The stage-zero oscillation at the chart point of a space-time point.** For `t < 1`, `r > 0`
and a chart point of band `n` whose slow coordinates lie in the standard region, component `i` of
the oscillation of the seed state at the chart point and the angle `θ` is `Q_n^A` times
component `i` of the curl of the global primary potential at the space-time point, in the frame
of the angle `θ`.

Why it matters: it identifies the chart field of the waves with a physical velocity field, the
curl of the primary potential. Proof idea: the seed oscillation is the sum of the primary pieces
over the active labels, and `InitialPhysicalData.velocity_chart_slow` is this identity for that
sum on the graph of band `n`. -/
theorem seed_oscillation_chartPoint (B N0 n : ℕ) {z : ProblemStatement.SpaceTime} (ht : z.1 < 1)
    (hr : 0 < z.2 0) (hs : (chartPoint n z).2.1 ∈ SelectedPrimary.standardRegion.carrier)
    (i : Fin 3) :
    (SelectedInitialCoherence.seed B N0).oscillation n (chartPoint n z, z.2 1) i =
      ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
        CylindricalResidual.frame (-(z.2 1))
          (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
            (z.1, CylindricalResidual.chart z.2)) i := by
  rw [← graph_slow_eq n 0 z] at hs
  change (∑ l ∈ SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n,
    (SelectedPrimary.piece SelectedPrimary.standardRegion l.2 l.1).velocity n
      (chartPoint n z, z.2 1) i) = _
  rw [← swapCylinder_map]
  exact InitialPhysicalData.velocity_chart_slow n 0 z ht hr hs i

/-- **The base of the chart at the chart point of a space-time point.** For `t < 1` and `r > 0`,
component `i` of the base of the common context in the chart of band `n` (radial, angular,
axial), at the chart point of the space-time point, is `Q_n^A` times component `i` of the base
velocity at the space-time point, in the frame of the angle `θ`.

Why it matters: the base of the chart carries the same factor `Q_n^A` as the waves, so the factor
cancels in a ratio. Proof idea: `SelectedBaseResidual.velocityAtScale_eq_baseComponents` at the
chart point, which the cylinder map sends back to the space-time point
(`cylinderPoint_chartPoint`). -/
theorem base_chartPoint (B n : ℕ) {z : ProblemStatement.SpaceTime} (ht : z.1 < 1)
    (hr : 0 < z.2 0) (i : Fin 3) :
    PhysicalResidualBridge.baseComponents (SelectedPrimary.commonContext B) n
        (chartPoint n z, z.2 1) i =
      ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
        CylindricalResidual.frame (-(z.2 1))
          (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) i := by
  have hQ := ChartScales.Q_pos n
  have hx : ((chartPoint n z, z.2 1) : SelectedBaseResidual.Full) ∈
      SelectedBaseResidual.domain := by
    refine ⟨?_, ?_⟩
    · change 0 < (chartPoint n z).1
      rw [chartPoint_radius]
      exact mul_pos (Real.rpow_pos_of_pos hQ _) hr
    · change 0 < (chartPoint n z).2.1.1
      rw [chartPoint_time]
      exact div_pos (sub_pos.2 ht) hQ
  have hp : SelectedBaseResidual.physicalPoint SelectedPrimary.h (ChartScales.Q n)
      (chartPoint n z, z.2 1) = (z.1, CylindricalResidual.chart z.2) := by
    unfold SelectedBaseResidual.physicalPoint
    rw [cylinderPoint_chartPoint]
  rw [← hp]
  exact (congrFun (SelectedBaseResidual.velocityAtScale_eq_baseComponents
    SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B
    (CommonWindow.index SelectedPrimary.h) n hx) i).symm

/-! ### A chart bound against the base swirl is a physical bound -/

/-- **A chart bound against the base swirl is a physical bound.** Let `z` be a space-time point
with `t < 1` and `r > 0`, `n` a band, `V` a vector and `c` the chart value of its component `i`:
`c` is `Q_n^A` times component `i` of `V` in the frame of the angle `θ`. If
`|c| ≤ R |base.angular n x|` at the chart point `x` of band `n`, then the absolute value of
component `i` of `V` in that frame is at most `R` times the absolute value of the angular
component of the base velocity at the space-time point.

Why it matters: it is the one step from chart variables to physical fields; the stage-zero waves
and the later stages both use it. Proof idea: both sides of the chart bound carry the factor
`Q_n^A` (`base_chartPoint` for the right side), and the factor is positive. -/
theorem abs_frame_le_of_chart (B : ℕ) {n : ℕ} {z : ProblemStatement.SpaceTime} (ht : z.1 < 1)
    (hr : 0 < z.2 0) {c R : ℝ} {V : ProblemStatement.Space} {i : Fin 3}
    (hV : c = ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
      CylindricalResidual.frame (-(z.2 1)) V i)
    (hb : |c| ≤ R * |(SelectedPrimary.commonContext B).base.angular n (chartPoint n z)|) :
    |CylindricalResidual.frame (-(z.2 1)) V i| ≤
      R * |CylindricalResidual.frame (-(z.2 1))
        (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1| := by
  have hQ : 0 < ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h :=
    Real.rpow_pos_of_pos (ChartScales.Q_pos n) _
  have h2 : (SelectedPrimary.commonContext B).base.angular n (chartPoint n z) = _ :=
    base_chartPoint B n ht hr 1
  rw [hV, h2, abs_mul, abs_mul, abs_of_pos hQ] at hb
  refine le_of_mul_le_mul_left (hb.trans_eq ?_) hQ
  ring

/-- The absolute value of each component of a vector rotated about the vertical axis is at most
the norm of the vector. -/
private theorem abs_frame_apply_le (θ : ℝ) (V : ProblemStatement.Space) (i : Fin 3) :
    |CylindricalResidual.frame θ V i| ≤ ‖V‖ := by
  have h := PiLp.norm_apply_le (CylindricalResidual.frame θ V) i
  rwa [Real.norm_eq_abs, AxisymmetricCore.norm_frame] at h

/-- **The norm form of a chart bound.** Let `z` be a space-time point with `t < 1` and `r > 0`,
`n` a band, `V` a vector and `c` its three chart values: `c i` is `Q_n^A` times component `i` of
`V` in the frame of the angle `θ`. If `|c i| ≤ R |base.angular n x|` for every `i` at the chart
point `x` of band `n`, with `R ≥ 0`, then `‖V‖ ≤ √3 R ‖u‖`, with `u` the base velocity at the
space-time point.

Why it matters: a norm does not depend on the frame, so this form has no cylindrical component in
its conclusion. Proof idea: the frame is orthonormal, so some component of `V` carries at least
the share `1 / √3` of `‖V‖`; `abs_frame_le_of_chart` bounds that component, and the angular
component of `u` is at most `‖u‖`. -/
theorem norm_le_of_chart (B : ℕ) {n : ℕ} {z : ProblemStatement.SpaceTime} (ht : z.1 < 1)
    (hr : 0 < z.2 0) {c : Fin 3 → ℝ} {R : ℝ} (hR : 0 ≤ R) {V : ProblemStatement.Space}
    (hV : ∀ i, c i = ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
      CylindricalResidual.frame (-(z.2 1)) V i)
    (hb : ∀ i, |c i| ≤
      R * |(SelectedPrimary.commonContext B).base.angular n (chartPoint n z)|) :
    ‖V‖ ≤ Real.sqrt 3 * R *
      ‖AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)‖ := by
  obtain ⟨i, hi⟩ := exists_norm_le_sqrt_card_mul (CylindricalResidual.frame (-(z.2 1)) V)
  rw [AxisymmetricCore.norm_frame, Fintype.card_fin, Nat.cast_ofNat] at hi
  have h1 := (abs_frame_le_of_chart B ht hr (hV i) (hb i)).trans
    (mul_le_mul_of_nonneg_left (abs_frame_apply_le _ _ 1) hR)
  exact (hi.trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 3))).trans_eq
    (mul_assoc _ _ _).symm

/-! ### The stage-zero waves: from a chart bound to a physical bound -/

/-- **The stage-zero waves against the swirl of the base flow, from a chart bound.** Let `z` be a
space-time point whose chart point `x` of band `n` lies in the strip. If the absolute value of
component `i` of the stage-zero oscillation at `(x, θ)` is at most `R |base.angular n x|`, then
the absolute value of cylindrical component `i` of the curl of the global primary potential at
the space-time point is at most `R` times the absolute value of the angular component of the base
velocity there.

Why it matters: the ratio `R` is a parameter, so every chart bound for the seed oscillation, with
whatever constants, becomes a physical bound (the module `Stored` uses it with a wave bound).
Proof idea: `abs_frame_le_of_chart` with `seed_oscillation_chartPoint`; the strip gives `t < 1`,
`r > 0` and the standard region. -/
theorem abs_curl_potential_le_of_chart (B N0 : ℕ) {n : ℕ} {z : ProblemStatement.SpaceTime}
    (hx : chartPoint n z ∈ strip.domain) {R : ℝ} {i : Fin 3}
    (hb : |(SelectedInitialCoherence.seed B N0).oscillation n (chartPoint n z, z.2 1) i| ≤
      R * |(SelectedPrimary.commonContext B).base.angular n (chartPoint n z)|) :
    |CylindricalResidual.frame (-(z.2 1))
        (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
          (z.1, CylindricalResidual.chart z.2)) i| ≤
      R * |CylindricalResidual.frame (-(z.2 1))
        (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1| := by
  obtain ⟨ht, hr⟩ := lt_one_and_pos_of_mem_strip hx
  exact abs_frame_le_of_chart B ht hr (seed_oscillation_chartPoint B N0 n ht hr
    ((BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
      SelectedPrimary.standardRegion _).1 hx).1 i) hb

/-- **The norm of the stage-zero waves against the norm of the base flow, from a chart bound.**
Let `z` be a space-time point whose chart point `x` of band `n` lies in the strip. If the
absolute value of every component of the stage-zero oscillation at `(x, θ)` is at most
`R |base.angular n x|`, with `R ≥ 0`, then the Euclidean norm of the curl of the global primary
potential at the space-time point is at most `√3 R` times the Euclidean norm of the base velocity
there.

Why it matters: it is the norm form of `abs_curl_potential_le_of_chart`, again with the ratio `R`
as a parameter. Proof idea: `norm_le_of_chart` with `seed_oscillation_chartPoint`. -/
theorem norm_curl_potential_le_of_chart (B N0 : ℕ) {n : ℕ} {z : ProblemStatement.SpaceTime}
    (hx : chartPoint n z ∈ strip.domain) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ i, |(SelectedInitialCoherence.seed B N0).oscillation n (chartPoint n z, z.2 1) i| ≤
      R * |(SelectedPrimary.commonContext B).base.angular n (chartPoint n z)|) :
    ‖SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
        (z.1, CylindricalResidual.chart z.2)‖ ≤
      Real.sqrt 3 * R *
        ‖AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)‖ := by
  obtain ⟨ht, hr⟩ := lt_one_and_pos_of_mem_strip hx
  exact norm_le_of_chart B ht hr hR (fun i ↦ seed_oscillation_chartPoint B N0 n ht hr
    ((BaseContextAssembly.nativeStrip_mem SelectedPrimary.nominal
      SelectedPrimary.standardRegion _).1 hx).1 i) hb

/-! ### The stage-zero waves against the base flow at space-time points -/

/-- **The waves against the swirl of the base flow, at space-time points.** For the selected
construction with budget `B` and threshold `N0` there are `K ≥ 0` and `d` such that for every band
`n` and every space-time point with time `t = z.1` and cylindrical coordinates `(r, θ, a) = z.2`
whose chart point of band `n` lies in the strip: the absolute value of every cylindrical
component of the curl of the global primary potential at the point is at most
`K ε_n^(1/2) (max 1 S_n)^d` times the absolute value of the angular component of the base
velocity at the same point.

Why it matters: this is the bound of the module `WaveSize` for the physical velocity fields, with no
chart variable in the conclusion. Proof idea: at the chart point both sides of the chart inequality
are `Q_n^A` times the physical components, and the factor cancels. -/
@[answers precision : construction]
theorem abs_curl_potential_le_swirl (B N0 : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ (n : ℕ) (z : ProblemStatement.SpaceTime),
      chartPoint n z ∈ strip.domain → ∀ i : Fin 3,
      |CylindricalResidual.frame (-(z.2 1))
          (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
            (z.1, CylindricalResidual.chart z.2)) i| ≤
        K * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d *
          |CylindricalResidual.frame (-(z.2 1))
            (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1| := by
  obtain ⟨K, hK, d, h⟩ := abs_seed_oscillation_le_base B N0
  exact ⟨K, hK, d, fun n z hx i ↦
    abs_curl_potential_le_of_chart B N0 hx (h n _ hx (z.2 1) i)⟩

/-- **The norm of the waves against the norm of the base flow, at space-time points.** For the
selected construction with budget `B` and threshold `N0` there are `K ≥ 0` and `d` such that for
every band `n` and every space-time point whose chart point of band `n` lies in the strip: the
Euclidean norm of the curl of the global primary potential at the point is at most
`√3 K ε_n^(1/2) (max 1 S_n)^d` times the Euclidean norm of the base velocity at the same point.

Why it matters: it compares the two velocity vectors themselves, with no choice of a frame or of
a component. Proof idea: the cylindrical frame is orthonormal, so the three component bounds give
the norm of the curl, and the azimuthal component of the base velocity is at most its norm. -/
@[answers precision : construction]
theorem norm_curl_potential_le_base (B N0 : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ (n : ℕ) (z : ProblemStatement.SpaceTime),
      chartPoint n z ∈ strip.domain →
      ‖SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
          (z.1, CylindricalResidual.chart z.2)‖ ≤
        Real.sqrt 3 * (K * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d) *
          ‖AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)‖ := by
  obtain ⟨K, hK, d, h⟩ := abs_seed_oscillation_le_base B N0
  refine ⟨K, hK, d, fun n z hx ↦
    norm_curl_potential_le_of_chart B N0 hx ?_ fun i ↦ h n _ hx (z.2 1) i⟩
  exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (ChartScales.epsilon_pos _ n).le _))
    (pow_nonneg (zero_le_one.trans (BaseContextAssembly.one_le_slowScale n)) _)

/-- **The norm of the waves against the norm of the base flow, in the active cone.** For the
selected construction with budget `B` and threshold `N0` there are `K ≥ 0` and `d` such that for
every band `n` and every space-time point with `t < 1` whose similarity scale `q` satisfies
`q / Q_n ∈ (1/2, 2)` and whose profile radius `r / √q` lies strictly between the two edge radii:
the Euclidean norm of the curl of the global primary potential at the point is at most
`√3 K ε_n^(1/2) (max 1 S_n)^d` times the Euclidean norm of the base velocity at the same point.
This is `norm_curl_potential_le_base` with the strip hypothesis in the variables of the
space-time point (`chartPoint_mem_strip_iff`).

Why it matters: neither the hypotheses nor the conclusion mention a chart. -/
theorem norm_curl_potential_le_base_of_scale (B N0 : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ (n : ℕ) (z : ProblemStatement.SpaceTime), z.1 < 1 →
      PhysicalWaveSum.physicalQ SelectedPrimary.h (z.1, CylindricalResidual.chart z.2) /
        ChartScales.Q n ∈ Set.Ioo (1 / 2 : ℝ) 2 →
      z.2 0 / Real.sqrt (PhysicalWaveSum.physicalQ SelectedPrimary.h
        (z.1, CylindricalResidual.chart z.2)) ∈
        Set.Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
          (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) →
      ‖SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
          (z.1, CylindricalResidual.chart z.2)‖ ≤
        Real.sqrt 3 * (K * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d) *
          ‖AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)‖ := by
  obtain ⟨K, hK, d, h⟩ := norm_curl_potential_le_base B N0
  exact ⟨K, hK, d, fun n z ht hq hρ ↦ h n z ((chartPoint_mem_strip_iff n ht).2 ⟨hq, hρ⟩)⟩

/-! ### The hypothesis is satisfied in every band -/

/-- **Every band has a space-time point whose chart point lies in the strip.** For every band
`n` there is a space-time point whose chart point of band `n` lies in the strip.

Why it matters: the hypothesis of `abs_curl_potential_le_swirl` and
`norm_curl_potential_le_base` on the point is satisfied in every band. Proof idea: take the
point with `t = 1 - Q_n`, `a = 0`, angle zero and `r = √Q_n ρ`, for a `ρ` strictly between the two
edge radii. -/
@[answers precision : construction]
theorem exists_chartPoint_mem_strip (n : ℕ) :
    ∃ z : ProblemStatement.SpaceTime, chartPoint n z ∈ strip.domain := by
  obtain ⟨ρ, h1, h2⟩ := exists_between
    (PrimaryTargetBounds.radii_ordered SelectedPrimary.nominal)
  have hQ := ChartScales.Q_pos n
  have hh : 0 < 2 * SelectedPrimary.h := by linarith [SelectedPrimary.outgoing.data.h_pos]
  have hh1 : 2 * SelectedPrimary.h < 1 := by
    linarith [SelectedPrimary.outgoing.data.h_lt_half]
  -- the point with `t = 1 - Q_n`, `r = √Q_n ρ`, angle zero and `a = 0`
  obtain ⟨z, hz⟩ : ∃ z : ProblemStatement.SpaceTime, z = (1 - ChartScales.Q n,
      AxisymmetricResidual.pack (Real.sqrt (ChartScales.Q n) * ρ) 0 0) := ⟨_, rfl⟩
  -- its chart point has radius `ρ`, slow time one and slow axial coordinate zero
  have hR : (chartPoint n z).1 = ρ := by
    rw [chartPoint_radius, hz]
    change ChartScales.Q n ^ (-(1 / 2 : ℝ)) *
      AxisymmetricResidual.pack (Real.sqrt (ChartScales.Q n) * ρ) 0 0 0 = ρ
    rw [AxisymmetricResidual.pack_zero, ← mul_assoc,
      mul_comm (ChartScales.Q n ^ (-(1 / 2 : ℝ))), sqrt_mul_rpow, one_mul]
  have hT : (chartPoint n z).2.1 = (1, 0) := by
    refine Prod.ext ?_ ?_
    · rw [chartPoint_time, hz]
      change (1 - (1 - ChartScales.Q n)) / ChartScales.Q n = 1
      rw [sub_sub_cancel, div_self hQ.ne']
    · rw [chartPoint_axial, hz]
      change _ * AxisymmetricResidual.pack (Real.sqrt (ChartScales.Q n) * ρ) 0 0 2 = 0
      rw [AxisymmetricResidual.pack_two, mul_zero]
  refine ⟨z, (PhysicalOscillation.mem_strip_iff _).2 ?_⟩
  rw [hT, hR, PhysicalOscillation.coordinateQ_zero hh hh1 one_pos, Real.sqrt_one, div_one]
  exact ⟨⟨one_pos, by norm_num, by norm_num⟩, h1, h2⟩

end NavierStokes.Precision.WaveSize
