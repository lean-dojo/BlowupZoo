/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Precision.Physical
import NavierStokes.Precision.StageSize
import Questions.NavierStokes

/-!
# The velocity of every stage against the base flow at space-time points

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? The module `StageSize` bounds, in
the normalized variables of the band charts, everything that the state after `J` correction
cycles adds to the base flow (its mean corrections and its waves) by the swirl of the base flow.
Is this a statement about a velocity field at points of space-time, and at which points? This
file states it for the velocity of stage `J`, the field `StageOscillation.velocity B N0 hN J`
(the curl of the sum of the potential stages `0, …, J` plus the sum of the direct stages
`0, …, J`, without the cutoffs of the stage sum), against the base velocity
`AnnularSlowBase.velocity`. It adds a bound for one rounding of the exact azimuthal component of
the velocity of stage `J` in FloatLib's rounding model. That model uses real-valued grids; it
does not model finite encodings, overflow, or the arithmetic of a simulation.

## The idea

The chart of band `n` evaluates its fields at the chart point `chartPoint n z` of a space-time
point `z` (module `Physical`). The library realizes the state of stage `J` by physical fields
(`SelectedCandidateAssembly.physicalData`, the input of
`StageOscillation.stateRealization_stage`): for a band `n` from the residual band on, at a
space-time point with `t < 1` and `r > 0` whose chart point, with the angle of the point, lies in
the native polar domain, the velocity of stage `J` has the cylindrical components
`Q_n^(-A) (b_i + w_i)`, where `b` is the base of the chart and `w` the perturbation of the state
(mean corrections plus waves), both taken at the chart point and the angle of the point. A strip
point, with any angle, lies in the native polar domain. The base of the chart is `Q_n^A` times
the cylindrical components of the base velocity (`base_chartPoint`). Subtracting, the
perturbation of the state is `Q_n^A` times the cylindrical components of the difference
`u_J - u_B` of the two velocity fields. The chart inequality of the module `StageSize` carries
the factor `Q_n^A` on both sides, so it is an inequality between the physical fields
(`abs_frame_le_of_chart`). The frame is orthonormal, so three components give the norm with the
factor `√3`. The rounding statement is `absorbed_of_ratio` for the azimuthal components.

A space-time point is `z : ProblemStatement.SpaceTime` with the time `t = z.1` and the cylindrical
coordinates `(r, θ, a) = (z.2 0, z.2 1, z.2 2)`; the Cartesian point is
`(z.1, CylindricalResidual.chart z.2)`. For a Cartesian vector `V`, the vector
`CylindricalResidual.frame (-θ) V` holds its radial, azimuthal and axial components at the angle
`θ`; component `1` is the azimuthal component. Below `u_J` is the velocity of stage `J` and `u_B`
the base velocity, both at the Cartesian point of `z`; `Q_n = 2^(-n)`, `ε_n = Q_n^h`, `S_n = n²`,
`A = 1/2 + h`, `R(n) = waveRatio h K d n = K ε_n^(1/2) (max 1 S_n)^d`; `N` is the band threshold
of the prepared geometry and `n_res = SelectedCandidateConstruction.residualBand B N0`.

## Main results

Every statement is for the fields of the selected construction, with every budget `B` and every
threshold `N0`; all but `residualBand_eq`, `succ_le_residualBand`, `frame_add_frame_sub` and
`exists_band_point` assume `N0` at or above the geometric threshold. They hold for every finite
stage `J`, with constants that depend on `J`. The bands are all `n ≥ n_res`; the points are all
space-time points whose chart point of band `n` lies in the strip. The rounding statements hold
for all radices, all formats with at most `p` digits and all round-to-nearest rules. `K` and `d`
are existential. The hypothesis on `N0` holds for the selected threshold
(`SelectedCandidateConstruction.selectedThreshold_geometry`).

* **construction** `residualBand_eq`, `succ_le_residualBand`: `n_res = max(4, N) + 1`, hence
  `N + 1 ≤ n_res`.
* **construction** `totalVelocity_chartPoint` (every stage): component `i` of the velocity of the
  state of stage `J` in the chart of band `n`, at the chart point and the angle of `z`, is
  `Q_n^A` times component `i` of `u_J` in the frame of the angle of `z`.
* **construction** `perturbation_chartPoint` (every stage; the perturbation of the state is the
  chart form of `u_J - u_B`): component `i` of the perturbation of the state of stage `J` is
  `Q_n^A` times component `i` of `u_J - u_B` in that frame.
* **construction** `abs_sub_base_le_of_chart`, `norm_sub_base_le_of_chart` (every stage): if the
  absolute value of component `i` of the perturbation at the chart point `x` and the angle of
  `z` is at most `R |base.angular n x|`, then the absolute value of component `i` of `u_J - u_B`
  is at most `R` times the absolute value of the azimuthal component of `u_B`; if this holds for
  all three components and `R ≥ 0`, then `‖u_J - u_B‖ ≤ √3 R ‖u_B‖`.
* **construction** `abs_sub_base_le` (the velocity of stage `J` against the swirl of the base
  flow): for every `J` there are `K ≥ 0` and `d` such that for every band `n ≥ n_res` and every
  such point the absolute value of every cylindrical component of `u_J - u_B` is at most `R(n)`
  times the absolute value of the azimuthal component of `u_B`.
* **construction** `norm_sub_base_le`: for every `J` there are `K ≥ 0` and `d` (its own existence
  statement) such that for every band `n ≥ n_res` and every such point
  `‖u_J - u_B‖ ≤ √3 R(n) ‖u_B‖`.
* **general lemma** `frame_add_frame_sub` (all vectors): a component of `u_B` plus the same
  component of `u_J - u_B` is that component of `u_J`.
* **construction** `exists_absorbed_azimuthal` (rounding the exact azimuthal velocity of stage
  `J`): for every `J` there are `K ≥ 0` and `d` such that in every radix, every format with at
  most `p ≥ 0` digits and for every round-to-nearest rule, in every band `n ≥ n_res` with
  `R(n) < β^(-p) / 2`, at every such point: `Absorbed` holds for the azimuthal components of
  `u_B` and of `u_J - u_B`. Their sum is the azimuthal component of `u_J`.
* **construction** `exists_band_point` (the hypotheses are satisfiable): for every `K ≥ 0`, `d`,
  radix and `p` there is `n₀` such that every band `n ≥ n₀` has `n ≥ n_res`, passes the test
  `R(n) < β^(-p) / 2` and has a space-time point whose chart point lies in the strip.
* **construction** `exists_band_absorbed`: for every `J`, every radix and every `p ≥ 0` there is
  a band `n₀` such that in every format with at most `p` digits, for every round-to-nearest rule,
  in every band `n ≥ n₀` and at every such point, `Absorbed` holds for the azimuthal components
  of `u_B` and of `u_J - u_B`. No amplitude constant `K`, degree `d` or ratio-test hypothesis
  appears in the statement. Formats with at most `p` digits exist for `p ≥ 1`; for `p = 0` there
  is none and the statement is empty.

## Relations

* Uses the field `velocity_germ` of `SelectedCandidateAssembly.physicalData` (the velocity of
  stage `J` near the graph-source points of the band graph `SelectedCandidateConstruction.graph n`
  over the native polar domain, for `n ≥ n_res`). `StageOscillation.stateRealization_stage` is
  proved from the same data and has the same identity as its field `velocity_germ`, written with
  the band graph
  `PhysicalResidualJetBounds.bandGraph h n (CurrentPhysicalModeGerms.commonGap n)`. Also uses
  `base_chartPoint`, `abs_frame_le_of_chart`, `norm_le_of_chart`, `lt_one_and_pos_of_mem_strip`
  and `exists_chartPoint_mem_strip` (module `Physical`),
  `StageSize.exists_perturbation_le_base_stage` (the chart inequality), `absorbed_of_ratio`
  (module `Absorbed`) and `eventually_waveRatio_lt` (module `Law`).

* `totalVelocity_chartPoint` with `LiftedMeanResidual.totalVelocity_eq` (the velocity of a state
  is base plus perturbation) and `base_chartPoint` gives `perturbation_chartPoint`; the file
  proves both from one private lemma.

* The increment components of a state (`PhysicalResidualBridge.incrementComponents`) equal the
  components of its perturbation by their definitions.

* `abs_sub_base_le` is the physical form of `StageSize.exists_perturbation_le_base_stage`, in the
  bands `n ≥ n_res`; its proof passes on the pair `(K, d)` of that theorem, and so do the proofs
  of `norm_sub_base_le` and `exists_absorbed_azimuthal`. `exists_absorbed_azimuthal` states for
  the physical fields what `StageSize.exists_absorbed_perturbation_stage` states in the chart
  with the factor `c = Q_n^(-A)`; it is proved from `abs_sub_base_le`, not from that theorem.

* `perturbation_chartPoint` is for stage `J` what `seed_oscillation_chartPoint` (module
  `Physical`) is for the stage-zero waves. It covers the mean corrections and the waves of the
  state, where `seed_oscillation_chartPoint` covers the seed oscillation and holds in every band.
  `abs_sub_base_le` and `norm_sub_base_le` are for `u_J - u_B` what `abs_curl_potential_le_swirl`
  and `norm_curl_potential_le_base` are for the curl of the primary potential. Neither is proved
  here as a case of the other.

* `exists_absorbed_azimuthal` is for `u_J` what `IsWaveBound.absorbed_azimuthal` (module
  `Stored`) is for the base velocity plus the stage-zero wave velocity. Here the rounded sum is
  the azimuthal component of a named field of the library, by `frame_add_frame_sub`.

* `exists_band_point` extends `exists_chartPoint_mem_strip` by the band range and the test;
  `exists_band_absorbed` is `exists_absorbed_azimuthal` with `exists_band_point`.

## What stays open

`K` and `d` come from existence statements and are not computed. They depend on the stage `J`
(and on `B` and `N0`): no bound uniform in `J` is proved, and nothing is proved for a limit in
`J`. The band `n₀` of `exists_band_absorbed` comes from `K` and `d` through `exists_band_point`
and is not computed either, so no number of digits follows for a given band.

The field `u_J` is the sum of the stages `0, …, J` without the cutoffs of the stage sum. No
statement is made for the cutoff-summed field of Theorem 1.1.

The bands are `n ≥ n_res = max(4, N) + 1`: the library realizes the state by the velocity of stage
`J` from the residual band on, and the floor of the base swirl on the whole strip is proved for
`n ≥ N + 1`. Nothing is stated for the bands below `n_res`. The points are those whose chart
point of band `n` lies in the strip (`chartPoint_mem_strip_iff`: `t < 1`, the similarity scale
`q` with `q / Q_n` strictly between `1/2` and `2`, the profile radius strictly between the two
edge radii); nothing is stated on the axis, at `t ≥ 1` or outside the strip.

The componentwise comparison is with the azimuthal component of the base velocity; the norm form
follows from it. Cartesian coordinates, which the module `Stored` treats for the stage-zero
waves, are not treated here: no rounding bound for fixed Cartesian components of `u_J` is proved.
The pressure is not treated. No lower bound for `u_J - u_B` is proved: these upper bounds do not
establish that `u_J - u_B` is not zero. The lower bound of the module `Lower` is for the seed
oscillation at a point of the lifted band chart, which is not shown to be the chart point of a
space-time point. The rounding statements concern one
rounding of the exact real value of a component of a field at a point.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The scales (6.1), (6.2) and the physical evaluation map (6.3); the velocity (8.1) of a state;
  Definition 9.4: the state at stage `j`; Proposition 9.6: the correction cycle.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.Precision.StagePhysical

open CorrectionInitialization
open SelectedPrimaryBounds (strip)
open WaveSize (chartPoint waveRatio)

variable {B N0 : ℕ}

/-! ### The band range -/

/-- The residual band is `max(4, N) + 1`, with `N` the band threshold of the prepared geometry of
the construction with budget `B` and threshold `N0`. It holds by definition; it makes the band
range of the statements below explicit. -/
theorem residualBand_eq (B N0 : ℕ) :
    SelectedCandidateConstruction.residualBand B N0 =
      max 4 (SelectedPrimary.choice B N0).prepared.N + 1 := rfl

/-- `N + 1` is at most the residual band, with `N` the band threshold of the prepared geometry.
So a band from the residual band on is a band `n ≥ N + 1`, the range of
`StageSize.exists_perturbation_le_base_stage`. -/
theorem succ_le_residualBand (B N0 : ℕ) :
    (SelectedPrimary.choice B N0).prepared.N + 1 ≤
      SelectedCandidateConstruction.residualBand B N0 := by
  rw [residualBand_eq]
  exact Nat.succ_le_succ (le_max_right _ _)

/-! ### The velocity of stage `J` at the chart point of a space-time point -/

/-- `Q_n^A · Q_n^(-A) = 1`. -/
private theorem rpow_mul_rpow_neg (n : ℕ) :
    ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
      ChartScales.Q n ^ (-CoordinateAlgebra.A SelectedPrimary.h) = 1 := by
  rw [← Real.rpow_add (ChartScales.Q_pos n), add_neg_cancel, Real.rpow_zero]

/-- A space-time point whose chart point of band `n` lies in the strip is a graph-source point
of the band graph over the native polar domain: `r > 0`, and the chart point lies in the domain
of the geometry and has positive radius. The band graph sends the point to its chart point and
its angle. -/
private theorem mem_graphSource {n : ℕ} {z : ProblemStatement.SpaceTime}
    (hx : chartPoint n z ∈ strip.domain) :
    z ∈ PhysicalResidualTZ.graphSourceTZ (SelectedCandidateConstruction.graph n)
      SelectedPolarCoverage.nativeDomain := by
  refine ⟨(WaveSize.lt_one_and_pos_of_mem_strip hx).2, ?_⟩
  change (chartPoint n z, z.2 1) ∈ SelectedPolarCoverage.nativeDomain
  exact ⟨⟨SelectedInitialization.geometry.strip_subset hx,
    BaseContextAssembly.nativeStrip_radius SelectedPrimary.nominal
      SelectedPrimary.standardRegion hx⟩, Set.mem_univ _⟩

/-- The increment components of a state are the components of its perturbation: the mean
components plus the oscillation, by the definitions. -/
private theorem increment_eq (s : CorrectionState.State Point) (n : ℕ) (x : Point × ℝ)
    (i : Fin 3) :
    PhysicalResidualBridge.incrementComponents s n x i =
      LiftedMeanResidual.perturbation s n x i := by
  fin_cases i <;> rfl

/-- Above the geometric threshold, for a band `n` from the residual band on and a space-time
point whose chart point of band `n` lies in the strip: component `i` of the velocity of stage `J`
in the frame of the angle of the point is `Q_n^(-A)` times the sum of component `i` of the base
of the chart and component `i` of the perturbation of the state of stage `J`, at the chart point
and the angle of the point. -/
private theorem frame_velocity (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n)
    {z : ProblemStatement.SpaceTime} (hx : chartPoint n z ∈ strip.domain) (i : Fin 3) :
    CylindricalResidual.frame (-(z.2 1))
        (StageOscillation.velocity B N0 hN J (z.1, CylindricalResidual.chart z.2)) i =
      ChartScales.Q n ^ (-CoordinateAlgebra.A SelectedPrimary.h) *
        (PhysicalResidualBridge.baseComponents (SelectedPrimary.commonContext B) n
            (chartPoint n z, z.2 1) i +
          LiftedMeanResidual.perturbation (SelectedCyclePreservation.state B N0 J).state n
            (chartPoint n z, z.2 1) i) := by
  have hu : StageOscillation.velocity B N0 hN J (z.1, CylindricalResidual.chart z.2) =
      CylindricalResidual.frame (z.2 1)
        (PhysicalResidualTZ.velocityTZ (SelectedCandidateConstruction.graph n)
          (fun v i ↦
            PhysicalResidualBridge.baseComponents (SelectedPrimary.commonContext B) n v i +
              PhysicalResidualBridge.incrementComponents
                (SelectedCyclePreservation.state B N0 J).state n v i) z) :=
    ((SelectedCandidateAssembly.physicalData B N0 hN J).velocity_germ n hn z
      (WaveSize.lt_one_and_pos_of_mem_strip hx).1 (mem_graphSource hx)).eq_of_nhds
  rw [hu, CylindricalResidual.frame_inverse, ← increment_eq]
  exact PhysicalResidualBridge.ScaledGraph.velocity_apply _ _ _ _

/-- **The velocity of the state of stage `J` in the chart is the chart form of the velocity of
stage `J`.** Let `N0` be at or above the geometric threshold, `n` a band from the residual band
on (`n ≥ max(4, N) + 1`) and `z` a space-time point whose chart point of band `n` lies in the
strip. Then component `i` of the velocity of the state after `J` correction cycles in the chart
of band `n` (base plus mean corrections plus waves, `CorrectionState.State.totalVelocity`), at
the chart point and the angle of `z`, is `Q_n^A` times component `i` of the velocity of stage `J`
at the space-time point, in the frame of the angle of `z`.

Why it matters: the velocity of the cycle state, a chart field, is a velocity field of the
library at these space-time points, up to the positive factor `Q_n^A`. Proof idea: the germ
identity `velocity_germ` of `SelectedCandidateAssembly.physicalData` at the point, where the
strip point is a graph-source point over the native polar domain, and
`CylindricalResidual.frame_inverse`. -/
@[answers precision : construction]
theorem totalVelocity_chartPoint (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n)
    {z : ProblemStatement.SpaceTime} (hx : chartPoint n z ∈ strip.domain) (i : Fin 3) :
    (SelectedCyclePreservation.state B N0 J).state.totalVelocity (SelectedPrimary.commonContext B)
        n (chartPoint n z, z.2 1) i =
      ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
        CylindricalResidual.frame (-(z.2 1))
          (StageOscillation.velocity B N0 hN J (z.1, CylindricalResidual.chart z.2)) i := by
  rw [frame_velocity hN J hn hx i, ← mul_assoc, rpow_mul_rpow_neg, one_mul]
  exact congrFun (congrFun (LiftedMeanResidual.totalVelocity_eq _ _ n) _) i

/-- **The perturbation of the state of stage `J` is the chart form of `u_J - u_B`.** Let `N0` be
at or above the geometric threshold, `n` a band from the residual band on (`n ≥ max(4, N) + 1`)
and `z` a space-time point whose chart point of band `n` lies in the strip. Then component `i` of
the perturbation of the base flow in the state after `J` correction cycles (its mean corrections
plus its waves), at the chart point and the angle of `z`, is `Q_n^A` times component `i`, in the
frame of the angle of `z`, of the difference of the velocity of stage `J` and the base velocity
at the space-time point.

Why it matters: the chart field that the module `StageSize` bounds is, up to the positive factor
`Q_n^A`, the difference of two velocity fields of the library at a space-time point. Proof idea:
the realization of the state by the velocity of stage `J`
(`SelectedCandidateAssembly.physicalData`) gives the components of `u_J` as `Q_n^(-A)` times base
plus perturbation; `base_chartPoint` removes the base. -/
@[answers precision : construction]
theorem perturbation_chartPoint (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n)
    {z : ProblemStatement.SpaceTime} (hx : chartPoint n z ∈ strip.domain) (i : Fin 3) :
    LiftedMeanResidual.perturbation (SelectedCyclePreservation.state B N0 J).state n
        (chartPoint n z, z.2 1) i =
      ChartScales.Q n ^ CoordinateAlgebra.A SelectedPrimary.h *
        CylindricalResidual.frame (-(z.2 1))
          (StageOscillation.velocity B N0 hN J (z.1, CylindricalResidual.chart z.2) -
            AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) i := by
  obtain ⟨ht, hr⟩ := WaveSize.lt_one_and_pos_of_mem_strip hx
  have key : ∀ a b f p : ℝ, a * b = 1 → p = a * (b * (a * f + p) - f) := by
    intro a b f p hab
    linear_combination (-(a * f + p)) * hab
  rw [map_sub, PiLp.sub_apply, frame_velocity hN J hn hx i,
    WaveSize.base_chartPoint B n ht hr i]
  exact key _ _ _ _ (rpow_mul_rpow_neg n)

/-! ### A chart bound for the perturbation is a physical bound -/

/-- **The velocity of stage `J` against the swirl of the base flow, from a chart bound.** Let
`N0` be at or above the geometric threshold, `n` a band from the residual band on and `z` a
space-time point whose chart point `x` of band `n` lies in the strip. If the absolute value of
component `i` of the perturbation of the state of stage `J` at `(x, θ)` is at most
`R |base.angular n x|`, then the absolute value of cylindrical component `i` of `u_J - u_B` at
the space-time point is at most `R` times the absolute value of the azimuthal component of the
base velocity `u_B` there, with `u_J` the velocity of stage `J`.

Why it matters: it turns any chart bound for the perturbation into a bound between two physical
fields. Proof idea: `abs_frame_le_of_chart` with `perturbation_chartPoint`. -/
theorem abs_sub_base_le_of_chart (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n)
    {z : ProblemStatement.SpaceTime} (hx : chartPoint n z ∈ strip.domain) {R : ℝ} {i : Fin 3}
    (hb : |LiftedMeanResidual.perturbation (SelectedCyclePreservation.state B N0 J).state n
        (chartPoint n z, z.2 1) i| ≤
      R * |(SelectedPrimary.commonContext B).base.angular n (chartPoint n z)|) :
    |CylindricalResidual.frame (-(z.2 1))
        (StageOscillation.velocity B N0 hN J (z.1, CylindricalResidual.chart z.2) -
          AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) i| ≤
      R * |CylindricalResidual.frame (-(z.2 1))
        (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1| := by
  obtain ⟨ht, hr⟩ := WaveSize.lt_one_and_pos_of_mem_strip hx
  exact WaveSize.abs_frame_le_of_chart B ht hr (perturbation_chartPoint hN J hn hx i) hb

/-- **The norm of `u_J - u_B` against the norm of the base velocity, from a chart bound.** Let
`N0` be at or above the geometric threshold, `n` a band from the residual band on and `z` a
space-time point whose chart point `x` of band `n` lies in the strip. If the absolute value of
every component of the perturbation of the state of stage `J` at `(x, θ)` is at most
`R |base.angular n x|`, with `R ≥ 0`, then the Euclidean norm of `u_J - u_B` at the space-time
point is at most `√3 R` times the Euclidean norm of the base velocity `u_B` there, with `u_J` the
velocity of stage `J`.

Why it matters: the conclusion does not refer to a frame. Proof idea: `norm_le_of_chart` with
`perturbation_chartPoint`. -/
theorem norm_sub_base_le_of_chart (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    {n : ℕ} (hn : SelectedCandidateConstruction.residualBand B N0 ≤ n)
    {z : ProblemStatement.SpaceTime} (hx : chartPoint n z ∈ strip.domain) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ i, |LiftedMeanResidual.perturbation (SelectedCyclePreservation.state B N0 J).state n
        (chartPoint n z, z.2 1) i| ≤
      R * |(SelectedPrimary.commonContext B).base.angular n (chartPoint n z)|) :
    ‖StageOscillation.velocity B N0 hN J (z.1, CylindricalResidual.chart z.2) -
        AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)‖ ≤
      Real.sqrt 3 * R *
        ‖AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)‖ := by
  obtain ⟨ht, hr⟩ := WaveSize.lt_one_and_pos_of_mem_strip hx
  exact WaveSize.norm_le_of_chart B ht hr hR
    (fun i ↦ perturbation_chartPoint hN J hn hx i) hb

/-! ### The velocity of stage `J` against the base flow at space-time points -/

/-- **The velocity of stage `J` against the swirl of the base flow, at space-time points.** Let
`N0` be at or above the geometric threshold. For every stage `J` there are `K ≥ 0` and `d` such
that for every band `n` from the residual band on (`n ≥ max(4, N) + 1`, `N` the band threshold of
the prepared geometry) and every space-time point with time `t = z.1` and cylindrical coordinates
`(r, θ, a) = z.2` whose chart point of band `n` lies in the strip: the absolute value of every
cylindrical component of `u_J - u_B` at the point is at most
`waveRatio h K d n = K ε_n^(1/2) (max 1 S_n)^d` times the absolute value of the azimuthal
component of `u_B` at the same point. Here `u_J` is the velocity of stage `J` (the sum of the
stages `0, …, J` without the cutoffs of the stage sum) and `u_B` the base velocity. The band
range is that of `perturbation_chartPoint`; the chart inequality needs `n ≥ N + 1`, which follows
(`succ_le_residualBand`). The proof passes on the pair `(K, d)` of
`StageSize.exists_perturbation_le_base_stage`; the statement does not relate it to the pair of
any other theorem. `K` and `d` are not computed and depend on `J` (and on `B` and `N0`). No bound
uniform in `J` is stated, and nothing is stated for the cutoff-summed field or for a limit in
`J`.

Why it matters: this is the bound of the module `StageSize` for physical velocity fields, with
no chart variable in the conclusion: every cylindrical component of what the state after `J`
correction cycles adds to the base velocity (mean corrections and waves) is, in absolute value,
at most `waveRatio h K d n` times the absolute swirl of the base velocity, at the points whose
chart point of band `n` lies in the strip. Proof idea: `perturbation_chartPoint` and
`base_chartPoint` put the factor `Q_n^A` on both sides of the chart inequality, and it
cancels. -/
@[answers precision : construction]
theorem abs_sub_base_le (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ n : ℕ, SelectedCandidateConstruction.residualBand B N0 ≤ n →
      ∀ z : ProblemStatement.SpaceTime, chartPoint n z ∈ strip.domain → ∀ i : Fin 3,
      |CylindricalResidual.frame (-(z.2 1))
          (StageOscillation.velocity B N0 hN J (z.1, CylindricalResidual.chart z.2) -
            AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) i| ≤
        waveRatio SelectedPrimary.h K d n *
          |CylindricalResidual.frame (-(z.2 1))
            (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1| := by
  obtain ⟨K, hK, d, h⟩ := StageSize.exists_perturbation_le_base_stage (B := B) hN J
  exact ⟨K, hK, d, fun n hn z hx i ↦ abs_sub_base_le_of_chart hN J hn hx
    (h n ((succ_le_residualBand B N0).trans hn) _ hx (z.2 1) i)⟩

/-- **The norm of `u_J - u_B` against the norm of the base velocity, at space-time points.** Let
`N0` be at or above the geometric threshold. For every stage `J` there are `K ≥ 0` and `d` such
that for every band `n` from the residual band on (`n ≥ max(4, N) + 1`) and every space-time point
whose chart point of band `n` lies in the strip: the Euclidean norm of `u_J - u_B` at the point
is at most `√3 waveRatio h K d n = √3 K ε_n^(1/2) (max 1 S_n)^d` times the Euclidean norm of the
base velocity `u_B` at the same point, with `u_J` the velocity of stage `J`. The proof passes on
the pair `(K, d)` of `StageSize.exists_perturbation_le_base_stage`; `K` and `d` are not computed
and depend on `J`.

Why it matters: the norm form does not refer to a frame. Proof idea: the cylindrical frame is
orthonormal, so the three component bounds give the norm of `u_J - u_B`, and the azimuthal
component of the base velocity is at most its norm (`norm_le_of_chart`). -/
@[answers precision : construction]
theorem norm_sub_base_le (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ n : ℕ, SelectedCandidateConstruction.residualBand B N0 ≤ n →
      ∀ z : ProblemStatement.SpaceTime, chartPoint n z ∈ strip.domain →
      ‖StageOscillation.velocity B N0 hN J (z.1, CylindricalResidual.chart z.2) -
          AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)‖ ≤
        Real.sqrt 3 * waveRatio SelectedPrimary.h K d n *
          ‖AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)‖ := by
  obtain ⟨K, hK, d, h⟩ := StageSize.exists_perturbation_le_base_stage (B := B) hN J
  exact ⟨K, hK, d, fun n hn z hx ↦ norm_sub_base_le_of_chart hN J hn hx
    (WaveSize.waveRatio_nonneg hK d n)
    fun i ↦ h n ((succ_le_residualBand B N0).trans hn) _ hx (z.2 1) i⟩

/-! ### Rounding the exact azimuthal velocity of stage `J` -/

/-- For all vectors `U`, `V`, every frame argument `θ` and every component `i`: component `i` of
`U` plus component `i` of `V - U` in the frame `CylindricalResidual.frame θ` is component `i` of
`V`. With `U = u_B`, `V = u_J`, `i = 1` and the frame argument `-(z.2 1)`: the sum of the two
numbers of `exists_absorbed_azimuthal` is the azimuthal component of the velocity of stage
`J`. Proof idea: the frame is linear. -/
theorem frame_add_frame_sub (θ : ℝ) (U V : ProblemStatement.Space) (i : Fin 3) :
    CylindricalResidual.frame θ U i + CylindricalResidual.frame θ (V - U) i =
      CylindricalResidual.frame θ V i := by
  rw [map_sub, PiLp.sub_apply]
  ring

section Rounding

open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq

/-- **Rounding the exact azimuthal velocity of stage `J`.** Let `N0` be at or above the
geometric threshold. For every stage `J` there are `K ≥ 0` and `d` such that for every radix `β`,
every format with at most `p ≥ 0` digits, every round-to-nearest rule, every band `n` from the
residual band on (`n ≥ max(4, N) + 1`) with `waveRatio h K d n < β^(-p) / 2` and every space-time
point whose chart point of band `n` lies in the strip: `Absorbed` holds for the azimuthal
component `b` of the base velocity `u_B` and the azimuthal component of `u_J - u_B` at the
point, with `u_J` the velocity of stage `J`. The sum of the two numbers is the azimuthal
component of `u_J` (`frame_add_frame_sub`). So the rounded azimuthal component of `u_J` lies
between the downward and the upward rounding of `b`, its distance from the rounding of `b` by
any monotone rule that fixes the integers is at most `ulp β fexp b`, and it equals `b` when `b`
is a number of the format; when `b ≠ 0`, the absolute value of the azimuthal component of
`u_J - u_B` is below `ulp β fexp b / 2`. The proof passes on the pair `(K, d)` of
`abs_sub_base_le`; `K` and `d` are not computed and depend on `J`. The statement is about one
rounding of the exact real value at a point, in a band where the ratio test holds; it gives no
number of digits for a given band.

Why it matters: for the azimuthal component of the velocity of stage `J`, a field of the
library with its mean corrections and its waves, the rounded exact value is within `ulp β fexp b`
of every rounding of the exact base value `b` by a monotone rule. The two rounded values need not
coincide. Proof idea: `absorbed_of_ratio` with the
inequality of `abs_sub_base_le` for the component `1`. -/
@[answers precision : construction]
theorem exists_absorbed_azimuthal (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (J : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ (β : Numerics.Radix) (fexp : ℤ → ℤ) [ValidExp fexp] (p : ℤ),
      0 ≤ p → (∀ e, e - p ≤ fexp e) → ∀ (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (n : ℕ),
      SelectedCandidateConstruction.residualBand B N0 ≤ n →
      waveRatio SelectedPrimary.h K d n < bpow β (-p) / 2 →
      ∀ z : ProblemStatement.SpaceTime, chartPoint n z ∈ strip.domain →
        Absorbed β fexp rnd
          (CylindricalResidual.frame (-(z.2 1))
            (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1)
          (CylindricalResidual.frame (-(z.2 1))
            (StageOscillation.velocity B N0 hN J (z.1, CylindricalResidual.chart z.2) -
              AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1) := by
  obtain ⟨K, hK, d, h⟩ := abs_sub_base_le (B := B) hN J
  exact ⟨K, hK, d, fun β fexp _ p hp hfexp rnd _ n hn hR z hx ↦
    absorbed_of_ratio hp hfexp rnd hR (h n hn z hx 1)⟩

/-! ### The hypotheses are satisfied from some band on -/

/-- **The hypotheses on the band and the point are satisfiable.** For every budget `B`, every
threshold `N0`, every `K ≥ 0`, every `d`, every radix `β` and every integer `p` there is a band
`n₀` such that every band `n ≥ n₀` is at or above the residual band, satisfies
`waveRatio h K d n < β^(-p) / 2`, and has a space-time point whose chart point of band `n` lies
in the strip. These are the hypotheses on the band and the point of `abs_sub_base_le`,
`norm_sub_base_le` and `exists_absorbed_azimuthal`. `n₀` is not computed.

Why it matters: the conditions on the band, the ratio and the strip point hold together in
every sufficiently late band. Formats with at most `p` digits exist for `p ≥ 1` (for `p = 0`
there is none). This does not establish that the perturbation is not zero. Proof idea:
`eventually_waveRatio_lt` and `exists_chartPoint_mem_strip`. -/
@[answers precision : construction]
theorem exists_band_point (B N0 : ℕ) {K : ℝ} (hK : 0 ≤ K) (d : ℕ) (β : Numerics.Radix)
    (p : ℤ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      SelectedCandidateConstruction.residualBand B N0 ≤ n ∧
        waveRatio SelectedPrimary.h K d n < bpow β (-p) / 2 ∧
        ∃ z : ProblemStatement.SpaceTime, chartPoint n z ∈ strip.domain := by
  obtain ⟨n₁, h₁⟩ := Filter.eventually_atTop.1
    (WaveSize.eventually_waveRatio_lt hK SelectedPrimary.outgoing.data.h_pos d β p)
  exact ⟨max n₁ (SelectedCandidateConstruction.residualBand B N0), fun n hn ↦
    ⟨(le_max_right _ _).trans hn, h₁ n ((le_max_left _ _).trans hn),
      WaveSize.exists_chartPoint_mem_strip n⟩⟩

/-- **From some band on the azimuthal perturbation of stage `J` is absorbed relative to the base.**
Let `N0` be at or above the geometric threshold. For every stage `J`, every radix `β` and every `p ≥
0` there is a band `n₀` such that for every format with at most `p` digits, every round-to-nearest
rule, every band `n ≥ n₀` and every space-time point whose chart point of band `n` lies in the
strip: `Absorbed` holds for the azimuthal component of the base velocity `u_B` and the azimuthal
component of `u_J - u_B` at the point, with `u_J` the velocity of stage `J`. Every band has such a
point (`exists_chartPoint_mem_strip`). `n₀` depends on `β`, `p`, `J`, `B` and `N0` and is not
computed; it does not depend on the format or on the rounding rule.

Why it matters: the conclusion of `exists_absorbed_azimuthal` holds in all late bands, and no
amplitude constant `K`, degree `d` or ratio-test hypothesis appears in the statement. It is a
statement about one rounding of the exact value at a point, for a finite stage; it does not say
that the rounded values coincide, and it is not a statement about the cutoff-summed solution or
about a simulation. Proof idea: `exists_absorbed_azimuthal` with the
band of `exists_band_point` for its pair `(K, d)`. -/
@[answers precision : construction]
theorem exists_band_absorbed (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (J : ℕ)
    (β : Numerics.Radix) (p : ℤ) (hp : 0 ≤ p) :
    ∃ n₀ : ℕ, ∀ (fexp : ℤ → ℤ) [ValidExp fexp], (∀ e, e - p ≤ fexp e) →
      ∀ (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (n : ℕ), n₀ ≤ n →
      ∀ z : ProblemStatement.SpaceTime, chartPoint n z ∈ strip.domain →
        Absorbed β fexp rnd
          (CylindricalResidual.frame (-(z.2 1))
            (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
              SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1)
          (CylindricalResidual.frame (-(z.2 1))
            (StageOscillation.velocity B N0 hN J (z.1, CylindricalResidual.chart z.2) -
              AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
                SelectedPrimary.upper B (z.1, CylindricalResidual.chart z.2)) 1) := by
  obtain ⟨K, hK, d, h⟩ := exists_absorbed_azimuthal (B := B) hN J
  obtain ⟨n₀, h₀⟩ := exists_band_point B N0 hK d β p
  exact ⟨n₀, fun fexp _ hfexp rnd _ n hn z hx ↦
    h β fexp p hp hfexp rnd n (h₀ n hn).1 (h₀ n hn).2.1 z hx⟩

end Rounding

end NavierStokes.Precision.StagePhysical
