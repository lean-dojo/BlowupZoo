/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Actual.Iteration.Candidate.Assembly
import NavierStokes.Robustness.ResidualOscillation
import Questions.NavierStokes

/-!
# Space-time points and good chart points

## Motivation

Question `force` (Hou's second question; thought experiment `no-force`): can the force be
removed near the singular point, and how large must it be there? The lower bounds of
`NavierStokes.ResidualOscillation` for the oscillation of the residual hold at good points of
the lifted chart, whose torus coordinate is free. At the graph point of a space-time point the
torus coordinate is fixed by the time and the radius. This module asks: does the graph reach
good points, in every large band? It shows that it does, near any prescribed slow time. This is
what puts the oscillation of the residual of every stage into every large band
(`NavierStokes.StageOscillation`), from which the lower bounds for a force are derived.

## The idea

A wave of the construction lives in a slot of a torus of fast variables. The torus coordinate
of a point of space-time is `r^(d_r) v_r + t v_t`, the physical evaluation map (6.3); in the
coordinates of a wave the two terms are multiplied by the fast scales of its band and read
modulo the lattice. A good point needs prescribed fast coordinates: transverse coordinate zero
and a clock at which the cutoff of the wave switches on. The fast scales of a band are huge,
so a small move of the radius and of the time reaches any prescribed fast coordinates in some
lattice copy. In the slow variables of the band these moves tend to zero faster than `1 / S³`,
with `S = m²` for the band `m` of the wave, while the mask of a wave is Lipschitz in the slow
point with constant of order `S³`. So start on the plane `z = 0` from a point with slow time
`T₀` and a profile radius strictly inside the profile interval, take a wave whose mask is at
least `√(1/2250)` there, and move to the prescribed fast coordinates. In large bands the mask
stays above half of that bound, the slow time stays within the tolerance and the profile radius
stays away from the edges. The point reached is a good point, with a constant that does not
depend on the band. Here `Q_n = 2^(-n)` is the scale of band `n` and the slow time of a point is
`(1 - t) / Q_n`.

The module also collects the facts about space-time points in cylindrical coordinates that the
chart identity needs. `NavierStokes.StageOscillation` uses both to carry the lower bound to
space-time points, for every stage of the iteration.

## Main results

The names are in the namespace `NavierStokes.PhysicalOscillation`. The statements are about the
charts, the labels and the weights of the selected construction, for every budget `B` and
threshold `N0`.

* **definition** `NavierStokes.PhysicalOscillation.point`: `point t r θ z` is the space-time point
  with time `t` and cylindrical coordinates `(r, θ, z)`.
* **definition** `NavierStokes.PhysicalOscillation.radialComponent`: `radialComponent θ V` is the
  radial component `V · e_r(θ)` of a vector `V`.
* **definition** `NavierStokes.PhysicalOscillation.chartNorm`: the norm of the inverse of the chart
  of the two torus directions.
* **construction** `NavierStokes.PhysicalOscillation.graph_point`,
  `NavierStokes.PhysicalOscillation.angle_point`: for `r > 0` the graph point of `point t r θ z`
  in band `n` does not depend on the angle, and the chart angle of the point is `θ` up to a
  multiple of `2π`.
* **construction** `NavierStokes.PhysicalOscillation.mem_strip_iff`,
  `NavierStokes.PhysicalOscillation.graph_point_mem_strip_iff`: which chart points lie in the
  strip, and which points of the plane `z = 0` have their graph point in the strip:
  `(1 - t) / Q_n ∈ (1/2, 2)` and profile radius `r / √(1 - t)` strictly between the two edge
  radii.
* **construction** `NavierStokes.PhysicalOscillation.exists_native_solve`: for a label, a clock
  and a starting point there is a lattice copy in which a small change of the radius and of the
  time gives native coordinates `(0, v)`.
* **construction** `NavierStokes.PhysicalOscillation.exists_mask_lipschitz`,
  `NavierStokes.PhysicalOscillation.exists_mask_lipschitz_point`: on the plane `Z = 0` the mask
  of a label is Lipschitz in the slow point, with constant of order `S³`.
* **construction** `NavierStokes.PhysicalOscillation.exists_goodPoint_graph_near`: there is
  `M > 0` such that for every `T₀ ∈ (1/2, 2)` and every `μ > 0` there is `N` such that for every
  band `n ≥ N` the graph point of some `point t r 0 0` with `t < 1`, `r > 0` and
  `|(1 - t) / Q_n - T₀| ≤ μ` is a good point with constant `M`
  (`NavierStokes.ResidualOscillation.GoodPoint`). The constant `M` does not depend on `T₀` or
  `μ`; the threshold `N` does.
* **construction** `NavierStokes.PhysicalOscillation.exists_goodPoint_graph`: the case `T₀ = 1`
  without the statement on the slow time `(1 - t) / Q_n`.
* **general lemma** `NavierStokes.PhysicalOscillation.abs_radialComponent_le`: the radial component
  of a vector is at most its norm.

## Relations

* `NavierStokes.PhysicalOscillation.exists_goodPoint_graph_near` uses
  `NavierStokes.ResidualOscillation.exists_label_mask` (a label with a large mask),
  `NavierStokes.PhysicalOscillation.exists_native_solve`,
  `NavierStokes.PhysicalOscillation.exists_mask_lipschitz_point` and
  `NavierStokes.ResidualOscillation.goodPoint_of_native`; the clock with the slope
  `15 / (2 ell)` is `NavierStokes.SeedLowerBound.exists_deriv_slotCutoff_on`.
* `NavierStokes.PhysicalOscillation.exists_goodPoint_graph` is a corollary of
  `exists_goodPoint_graph_near`, and
  `NavierStokes.PhysicalOscillation.exists_mask_lipschitz_point` is a corollary of
  `NavierStokes.PhysicalOscillation.exists_mask_lipschitz`.
* `NavierStokes.StageOscillation.exists_physical_oscillation_near` uses
  `exists_goodPoint_graph_near`, and `NavierStokes.StageOscillation.exists_chart_oscillation_ge`
  uses `exists_goodPoint_graph`: with the lower bound at good points they give the oscillation
  of the residual of every stage in every large band.
* `NavierStokes.ForceCurl.exists_curl_ge_near` uses `exists_goodPoint_graph_near` for the curl of
  the residual, and `NavierStokes.Precision.Lower.exists_oscillation_ge` uses
  `exists_goodPoint_graph` for the size of the waves.

## What stays open

This file contains no statement about a residual. It is about points and about the weights of
the stage-zero geometry. The constant `M` and the thresholds `N` of
`exists_goodPoint_graph_near` are not computed; the threshold depends on `T₀` and `μ` and is not
uniform as `T₀` tends to `1/2` or `2` or as `μ` tends to zero. The theorem gives one point for
each large band, on the plane `z = 0` and at angle zero. The
lower bounds for the residual of the stages at these points are in
`NavierStokes.StageOscillation`.

## Implementation notes

`rLeft` and `rRight` are local notation for the two edge radii of the profile. No private
lemma of the default library is used.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The scales (6.1), (6.2) and the physical evaluation map (6.3); Lemma 6.1: the slots and the
  labels.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedInitialization (Index)

noncomputable section

namespace NavierStokes.PhysicalOscillation

open Set Filter CorrectionState CorrectionStep CorrectionInitialization ProblemStatement
open CurrentPhysicalModeGerms (commonGap)

variable {B N0 : ℕ}

/-- The left edge radius of the profile interval. -/
local notation "rLeft" => PrimaryTargetBounds.leftRadius SelectedPrimary.nominal
/-- The right edge radius of the profile interval. -/
local notation "rRight" => PrimaryTargetBounds.rightRadius SelectedPrimary.nominal

/-! ## Physical points in cylindrical coordinates -/

/-- The space-time point with time `t` and cylindrical coordinates `(r, θ, z)`. -/
def point (t r θ z : ℝ) : SpaceTime :=
  (t, AxisymmetricResidual.pack (r * Real.cos θ) (r * Real.sin θ) z)

/-- The scaled horizontal position of `point t r θ z` in band `n` is the polar point with radius
`Q_n^(-1/2) r` and angle `θ`. -/
theorem scaledRadial_point (n : ℕ) (t r θ z : ℝ) :
    PhysicalGraphBounds.scaledRadial n (point t r θ z) =
      PolarCharts.polar (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r, θ) := by
  have h := SelectedSignedPhysicalData.scaledRadial_forward n (t, AxisymmetricResidual.pack r θ z)
  simpa only [point, CylindricalResidual.chart, AxisymmetricResidual.pack_zero,
    AxisymmetricResidual.pack_one, AxisymmetricResidual.pack_two] using h

/-- **The graph point does not depend on the angle.** For `r > 0`, the chart point of
`point t r θ z` in band `n` with cover gap `d` has radius `Q_n^(-1/2) r`, slow coordinates
`((1 - t) / Q_n, Q_n^(-D) z)` and the torus coordinate of `r^(d_r) v_r + t v_t`.

Why it matters: the points on one circle about the axis have the same chart point, so the
difference of the chart residual at two angles is a difference of the residual at two points of
space-time on that circle.
Proof idea: the chart uses the radius `√(x₀² + x₁²)`, the height and the time of the point, and
none of them depends on `θ`. -/
theorem graph_point (n d : ℕ) {t r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    PhysicalMeanJetBounds.graph SelectedPrimary.h n d (point t r θ z) =
      (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r,
        (((1 - t) / ChartScales.Q n,
            ChartScales.Q n ^ (-CoordinateAlgebra.D SelectedPrimary.h) * z),
          (CommonCoverSolve.coverPower d).symm
            ((SlotGeometry.cover ^ ChartScales.nativeIndex SelectedPrimary.h n)
              (r ^ ChartScales.radialExponent SelectedPrimary.h •
                  PhysicalGraphBounds.radialDirection +
                t • PhysicalGraphBounds.timeDirection)))) := by
  have hQ : 0 < ChartScales.Q n ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (ChartScales.Q_pos n) _
  have hsq (ρ : ℝ) : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [PhysicalMeanJetBounds.graph, Function.comp_apply,
    PhysicalClassBounds.cylindricalMap_commonLift, scaledRadial_point]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change Real.sqrt ((ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r * Real.cos θ) ^ 2 +
      (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r * Real.sin θ) ^ 2) = _
    rw [hsq, Real.sqrt_sq (mul_pos hQ hr).le]
  · simp only [point, AxisymmetricResidual.pack_two]
  · change (CommonCoverSolve.coverPower d).symm
      ((SlotGeometry.cover ^ ChartScales.nativeIndex SelectedPrimary.h n)
        (PhysicalGraphBounds.radiusPower (ChartScales.radialExponent SelectedPrimary.h)
            (PhysicalGraphBounds.radialProjection (point t r θ z)) •
              PhysicalGraphBounds.radialDirection +
          t • PhysicalGraphBounds.timeDirection)) = _
    have hpow : PhysicalGraphBounds.radiusPower (ChartScales.radialExponent SelectedPrimary.h)
        (PhysicalGraphBounds.radialProjection (point t r θ z)) =
        r ^ ChartScales.radialExponent SelectedPrimary.h := by
      rw [PhysicalGraphBounds.radiusPower_eq, PhysicalGraphBounds.radialProjection_apply]
      simp only [point, AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one]
      rw [hsq, Real.sqrt_sq hr.le]
    rw [hpow]

/-- **The chart angle of a point.** For `r > 0`, the angle of `point t r θ z` in a polar chart
whose domain contains its scaled horizontal position differs from `θ` by a multiple of `2π`.

Why it matters: the angle variable of the chart residual is the angle `θ` of the point of
space-time, up to the period, so an oscillation in the chart angle is an oscillation in `θ`.
Proof idea: the polar chart inverts the polar map, so the chart angle and `θ` have the same
cosine and the same sine. -/
theorem angle_point {n : ℕ} (j : PolarCharts.Index) {t r θ z : ℝ} (hr : 0 < r)
    (hj : PhysicalGraphBounds.scaledRadial n (point t r θ z) ∈
      PolarCharts.chartDomain SelectedPolarCoverage.inner j) :
    ∃ m : ℤ, ResidualPolarGraph.angle SelectedPolarCoverage.inner j n (point t r θ z) =
      θ + m * (2 * Real.pi) := by
  have hρ : 0 < ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r :=
    mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) hr
  have hy := scaledRadial_point n t r θ z
  have hpol := PolarCharts.polar_chart SelectedPolarCoverage.inner_pos j hj
  have hrad : (PolarCharts.chart SelectedPolarCoverage.inner j
      (PhysicalGraphBounds.scaledRadial n (point t r θ z))).1 =
      ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r := by
    rw [PolarCharts.chart_eq_localChart SelectedPolarCoverage.inner_pos j hj,
      PolarCharts.localChart_apply, hy, PolarCharts.radius_polar, abs_of_pos hρ]
  have h1 : (PolarCharts.polar (PolarCharts.chart SelectedPolarCoverage.inner j
      (PhysicalGraphBounds.scaledRadial n (point t r θ z)))).1 =
      (PolarCharts.polar (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r, θ)).1 :=
    (congrArg Prod.fst hpol).trans (congrArg Prod.fst hy)
  have h2 : (PolarCharts.polar (PolarCharts.chart SelectedPolarCoverage.inner j
      (PhysicalGraphBounds.scaledRadial n (point t r θ z)))).2 =
      (PolarCharts.polar (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r, θ)).2 :=
    (congrArg Prod.snd hpol).trans (congrArg Prod.snd hy)
  change (PolarCharts.chart SelectedPolarCoverage.inner j
      (PhysicalGraphBounds.scaledRadial n (point t r θ z))).1 *
    Real.cos (ResidualPolarGraph.angle SelectedPolarCoverage.inner j n (point t r θ z)) =
      ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r * Real.cos θ at h1
  change (PolarCharts.chart SelectedPolarCoverage.inner j
      (PhysicalGraphBounds.scaledRadial n (point t r θ z))).1 *
    Real.sin (ResidualPolarGraph.angle SelectedPolarCoverage.inner j n (point t r θ z)) =
      ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r * Real.sin θ at h2
  rw [hrad] at h1 h2
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj
    (mul_left_cancel₀ hρ.ne' h1) (mul_left_cancel₀ hρ.ne' h2))
  exact ⟨m, by linarith⟩

/-! ## Periodicity in the angle -/

/-- The oscillation of a harmonic block is `2π`-periodic in the angle. -/
theorem oscillation_add_int_mul (b : HarmonicBlock Point) (n : ℕ) (p : Point) (θ : ℝ) (m : ℤ)
    (i : Fin 3) :
    b.oscillation n (p, θ + m * (2 * Real.pi)) i = b.oscillation n (p, θ) i :=
  congrArg Complex.re ((HarmonicFields.field_angular_periodic (b.velocity n i) (b.frequency n)
    (b.phase n) (b.angularFrequency n) p).int_mul m θ)

/-! ## The strip, rotations and the radial component -/

/-- Membership in the strip of the stage-zero geometry: positive slow time, similarity coordinate
in `(1/2, 2)` and profile radius `R / √q` strictly between the two edge radii.

Why it matters: the statements of `NavierStokes.ResidualOscillation` are at chart points of the
strip; this is the strip in coordinates.
Proof idea: the description of the moving strip of the library
(`LocalSignedRequest.movingStrip_domain`) for the stage-zero geometry. -/
theorem mem_strip_iff (x : Point) :
    x ∈ SelectedInitialization.geometry.strip.domain ↔
      (0 < x.2.1.1 ∧
        SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.2.1 ∈ Ioo (1 / 2 : ℝ) 2) ∧
      x.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.2.1) ∈
        Ioo rLeft rRight :=
  LocalSignedRequest.movingStrip_domain SelectedInitialization.geometry.region
    SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b
    SelectedInitialization.geometry.leftWeight SelectedInitialization.geometry.rightWeight
    SelectedInitialization.geometry.patch.a_pos SelectedInitialization.geometry.left_pos
    SelectedInitialization.geometry.right_pos SelectedInitialization.geometry.epsilon
    SelectedInitialization.geometry.slow SelectedInitialization.geometry.epsilon_pos
    SelectedInitialization.geometry.epsilon_le_one SelectedInitialization.geometry.slow_ge_one x

/-- The radius of a chart point of the strip exceeds half the left edge radius. -/
theorem half_leftRadius_lt {x : Point}
    (hx : x ∈ SelectedInitialization.geometry.strip.domain) :
    rLeft / 2 < x.1 := by
  obtain ⟨⟨-, hq⟩, hr⟩ := (mem_strip_iff x).1 hx
  have ha := PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal
  set q := SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.2.1
  have hs : (1 / 2 : ℝ) < Real.sqrt q :=
    (Real.lt_sqrt (by norm_num)).2 (by nlinarith [hq.1])
  have hs0 : 0 < Real.sqrt q := lt_trans (by norm_num) hs
  have h1 := (lt_div_iff₀ hs0).1 hr.1
  nlinarith

/-- Rotating by `-(θ + 2π m)` is rotating by `-θ`. -/
theorem frame_neg_add_int_mul (θ : ℝ) (m : ℤ) (v : ℝ^3) :
    CylindricalResidual.frame (-(θ + m * (2 * Real.pi))) v = CylindricalResidual.frame (-θ) v := by
  have he : -(θ + m * (2 * Real.pi)) = -θ + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [he]
  exact congrArg (fun F ↦ F v) (PhysicalCurlCovariance.frame_periodic.int_mul (-m) (-θ))

/-- The radial component `V · e_r(θ)` of a vector `V` at the angle `θ`. -/
def radialComponent (θ : ℝ) (V : ℝ^3) : ℝ := Real.cos θ * V 0 + Real.sin θ * V 1

/-- The first component of the vector rotated by `-θ` is its radial component at `θ`. -/
theorem frame_neg_apply_zero (θ : ℝ) (V : ℝ^3) :
    CylindricalResidual.frame (-θ) V 0 = radialComponent θ V := by
  rw [CylindricalResidual.frame_apply, AxisymmetricResidual.pack_zero, Real.cos_neg, Real.sin_neg,
    radialComponent]
  ring

/-- The radial component of a vector is at most its norm.

Why it matters: a lower bound for the radial component of the residual at a point is a lower
bound for the norm of the residual there.
Proof idea: the radial and the angular component are the horizontal part of the vector in a
rotated orthonormal basis, so the square of the radial component is at most the square of the
norm. -/
theorem abs_radialComponent_le (θ : ℝ) (V : ℝ^3) : |radialComponent θ V| ≤ ‖V‖ := by
  have hid : (Real.cos θ * V 0 + Real.sin θ * V 1) ^ 2 +
      (Real.sin θ * V 0 - Real.cos θ * V 1) ^ 2 =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (V 0 ^ 2 + V 1 ^ 2) := by ring
  rw [Real.cos_sq_add_sin_sq, one_mul] at hid
  have h1 : radialComponent θ V ^ 2 ≤ ‖V‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, radialComponent]
    linarith [sq_nonneg (Real.sin θ * V 0 - Real.cos θ * V 1), sq_nonneg (V 2)]
  exact abs_le_of_sq_le_sq h1 (norm_nonneg V)

/-! ## The torus coordinate of a physical point -/

/-- **The absolute torus coordinate of a physical point.** For `r > 0`, the torus coordinate of
the graph point of `point t r θ z` in band `n`, in absolute coordinates, is
`r^(d_r) v_r + t v_t`: the physical evaluation map (6.3). -/
theorem toAbsolute_graph_point (n : ℕ) {t r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    (SelectedPrimary.toAbsolute n
        (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r θ z))).2 =
      r ^ ChartScales.radialExponent SelectedPrimary.h • PhysicalGraphBounds.radialDirection +
        t • PhysicalGraphBounds.timeDirection := by
  rw [graph_point n _ hr θ z]
  change (CommonCoverSolve.coverPower (CommonWindow.index SelectedPrimary.h n)).symm
    ((CommonCoverSolve.coverPower (commonGap n)).symm
      ((SlotGeometry.cover ^ ChartScales.nativeIndex SelectedPrimary.h n) _)) = _
  have hidx : ChartScales.nativeIndex SelectedPrimary.h n =
      commonGap n + CommonWindow.index SelectedPrimary.h n := by
    have h2 := CommonWindow.index_le_native SelectedPrimary.h n
    unfold CurrentPhysicalModeGerms.commonGap
    omega
  rw [← CommonCoverSolve.coverPower_apply, hidx, CopySolveCompatibility.coverPower_add,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- **The native coordinates of a physical point.** For `r > 0`, a label `L` of band `m` and a
lattice copy `k`, the native coordinates of the graph point of `point t r θ z` are
`E⁻¹ (Λ_g^i r^(d_r) v_r + T_g^i t v_t - center - k)`, with `i` the native index of band `m`, `E`
the native basis and `center` the slot centre of the label. -/
theorem coordinates_graph_point (L : SelectedPrimary.Label B N0) (k : TorusInverse.Frequency)
    (n : ℕ) {t r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    (SelectedPrimary.geometry 0 L).coordinates k (SelectedPrimary.toAbsolute n
        (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r θ z))).2 =
      (SelectedPrimary.geometry 0 L).basis.symm
        ((r ^ ChartScales.radialExponent SelectedPrimary.h *
              ChartScales.Lambda ^ ChartScales.nativeIndex SelectedPrimary.h
                (BaseChartJets.cellBand L)) • PhysicalGraphBounds.radialDirection +
            (t * ChartScales.Tg ^ ChartScales.nativeIndex SelectedPrimary.h
                (BaseChartJets.cellBand L)) • PhysicalGraphBounds.timeDirection -
          (SelectedPrimary.geometry 0 L).center - TorusAverages.latticePoint k) := by
  rw [toAbsolute_graph_point n hr θ z]
  change (SelectedPrimary.geometry 0 L).basis.symm
    (CommonCoverSolve.coverPower (ChartScales.nativeIndex SelectedPrimary.h
      (BaseChartJets.cellBand L)) _ - _ - _) = _
  rw [CommonCoverSolve.coverPower_apply, map_add, map_smul, map_smul,
    PhysicalGraphBounds.cover_pow_radialDirection, PhysicalGraphBounds.cover_pow_timeDirection,
    smul_smul, smul_smul]

/-- **Rounding to the lattice.** For a linear equivalence `E` of the plane, a point `W`, nonzero
`a`, `b` and reals `A₀`, `t₀` there are a lattice point `k` and `α`, `β` of modulus at most
`‖E⁻¹‖` with `E (a (A₀ - α / a), b (t₀ - β / b)) = W + k`. -/
theorem exists_lattice_solve (E : Plane ≃L[ℝ] Plane) (W : Plane) {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (A₀ t₀ : ℝ) :
    ∃ (k : TorusInverse.Frequency) (α β : ℝ),
      |α| ≤ ‖(E.symm : Plane →L[ℝ] Plane)‖ ∧ |β| ≤ ‖(E.symm : Plane →L[ℝ] Plane)‖ ∧
      E (a * (A₀ - α / a), b * (t₀ - β / b)) = W + TorusAverages.latticePoint k := by
  set P₀ : Plane := E (a * A₀, b * t₀) - W with hP
  set k : TorusInverse.Frequency := (round P₀.1, round P₀.2) with hk
  set δ : Plane := P₀ - TorusAverages.latticePoint k with hδ
  have hδn : ‖δ‖ ≤ 1 := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖P₀.1 - ((round P₀.1 : ℤ) : ℝ)‖ ≤ 1
      rw [Real.norm_eq_abs]
      exact (abs_sub_round P₀.1).trans (by norm_num)
    · change ‖P₀.2 - ((round P₀.2 : ℤ) : ℝ)‖ ≤ 1
      rw [Real.norm_eq_abs]
      exact (abs_sub_round P₀.2).trans (by norm_num)
  have hsym : ‖E.symm δ‖ ≤ ‖(E.symm : Plane →L[ℝ] Plane)‖ :=
    calc
      ‖E.symm δ‖ ≤ ‖(E.symm : Plane →L[ℝ] Plane)‖ * ‖δ‖ :=
        (E.symm : Plane →L[ℝ] Plane).le_opNorm δ
      _ ≤ ‖(E.symm : Plane →L[ℝ] Plane)‖ * 1 :=
        mul_le_mul_of_nonneg_left hδn (norm_nonneg _)
      _ = _ := mul_one _
  refine ⟨k, (E.symm δ).1, (E.symm δ).2, (norm_fst_le (E.symm δ)).trans hsym,
    (norm_snd_le (E.symm δ)).trans hsym, ?_⟩
  have h1 : a * (A₀ - (E.symm δ).1 / a) = a * A₀ - (E.symm δ).1 := by field_simp
  have h2 : b * (t₀ - (E.symm δ).2 / b) = b * t₀ - (E.symm δ).2 := by field_simp
  have h3 : ((a * A₀ - (E.symm δ).1, b * t₀ - (E.symm δ).2) : Plane) =
      (a * A₀, b * t₀) - E.symm δ := rfl
  rw [h1, h2, h3, map_sub, ContinuousLinearEquiv.apply_symm_apply, hδ, hP]
  abel

/-- The norm of the inverse of the chart `(x, y) ↦ x v_r + y v_t` of the torus directions. -/
def chartNorm : ℝ :=
  ‖((TorusAverages.slotChart SelectedPrimary.radialVector SelectedPrimary.temporalVector
    SelectedPrimary.vectors_det).symm : Plane →L[ℝ] Plane)‖

/-- **A physical point with prescribed native coordinates.** For a label `L` of band `m` with
native index `i`, a clock `v` and reals `A₀`, `t₀` there are a lattice copy `k` and `α`, `β` of
modulus at most `chartNorm` such that every `point t r θ z` with `r > 0`,
`r^(d_r) = A₀ - α / Λ_g^i` and `t = t₀ - β / T_g^i` has, in every band `n`, native coordinates
`(0, v)` in the copy `k` of the label.

Why it matters: any prescribed fast coordinates are reached by a move of `r^(d_r)` of size at
most `chartNorm / Λ_g^i` and a move of `t` of size at most `chartNorm / T_g^i`, which are tiny
in the slow variables.
Proof idea: the native coordinates are an affine image of `(Λ_g^i r^(d_r), T_g^i t)` modulo the
lattice (`coordinates_graph_point`); round the target to the nearest lattice point
(`exists_lattice_solve`). -/
theorem exists_native_solve (L : SelectedPrimary.Label B N0) (v A₀ t₀ : ℝ) :
    ∃ (k : TorusInverse.Frequency) (α β : ℝ), |α| ≤ chartNorm ∧ |β| ≤ chartNorm ∧
      ∀ (n : ℕ) {t r : ℝ} (_ : 0 < r) (θ z : ℝ),
        r ^ ChartScales.radialExponent SelectedPrimary.h =
          A₀ - α / ChartScales.Lambda ^ ChartScales.nativeIndex SelectedPrimary.h
            (BaseChartJets.cellBand L) →
        t = t₀ - β / ChartScales.Tg ^ ChartScales.nativeIndex SelectedPrimary.h
            (BaseChartJets.cellBand L) →
        (SelectedPrimary.geometry 0 L).coordinates k (SelectedPrimary.toAbsolute n
          (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r θ z))).2 =
            ((0 : ℝ), v) := by
  have hΛ : ChartScales.Lambda ^ ChartScales.nativeIndex SelectedPrimary.h
      (BaseChartJets.cellBand L) ≠ 0 := (pow_pos ChartScales.Lambda_pos _).ne'
  have hT : ChartScales.Tg ^ ChartScales.nativeIndex SelectedPrimary.h
      (BaseChartJets.cellBand L) ≠ 0 := (pow_pos ChartScales.Tg_pos _).ne'
  obtain ⟨k, α, β, hα, hβ, hE⟩ := exists_lattice_solve
    (TorusAverages.slotChart SelectedPrimary.radialVector SelectedPrimary.temporalVector
      SelectedPrimary.vectors_det)
    ((SelectedPrimary.geometry 0 L).center + (SelectedPrimary.geometry 0 L).basis ((0 : ℝ), v))
    hΛ hT A₀ t₀
  refine ⟨k, α, β, hα, hβ, fun n t r hr θ z hA ht ↦ ?_⟩
  rw [coordinates_graph_point L k n hr θ z, hA, ht]
  rw [TorusAverages.slotChart_apply] at hE
  have hvec : (((A₀ - α / ChartScales.Lambda ^ ChartScales.nativeIndex SelectedPrimary.h
        (BaseChartJets.cellBand L)) * ChartScales.Lambda ^ ChartScales.nativeIndex
          SelectedPrimary.h (BaseChartJets.cellBand L)) • PhysicalGraphBounds.radialDirection +
      ((t₀ - β / ChartScales.Tg ^ ChartScales.nativeIndex SelectedPrimary.h
        (BaseChartJets.cellBand L)) * ChartScales.Tg ^ ChartScales.nativeIndex SelectedPrimary.h
          (BaseChartJets.cellBand L)) • PhysicalGraphBounds.timeDirection : Plane) =
      (SelectedPrimary.geometry 0 L).center +
        (SelectedPrimary.geometry 0 L).basis ((0 : ℝ), v) + TorusAverages.latticePoint k := by
    rw [← hE, mul_comm (A₀ - _), mul_comm (t₀ - _)]
    rfl
  rw [hvec]
  have hsub : (SelectedPrimary.geometry 0 L).center +
      (SelectedPrimary.geometry 0 L).basis ((0 : ℝ), v) + TorusAverages.latticePoint k -
        (SelectedPrimary.geometry 0 L).center - TorusAverages.latticePoint k =
      (SelectedPrimary.geometry 0 L).basis ((0 : ℝ), v) := by abel
  rw [hsub, ContinuousLinearEquiv.symm_apply_apply]

/-! ## On the plane `Z = 0` the mask of a label is Lipschitz in the slow point -/

/-- On the plane `Z = 0` the similarity coordinate is the slow time. This is
`NaturalCore.physicalQ_at_zero_z` in the variables of the chart. -/
theorem coordinateQ_zero {a T : ℝ} (ha : 0 < a) (ha1 : a < 1) (hT : 0 < T) :
    SimilarityCoordinates.coordinateQ a (T, (0 : ℝ)) = T := by
  have h := NaturalCore.physicalQ_at_zero_z (h := a / 2) (by linarith) (by linarith)
    (t := 1 - T) (by linarith) 0
  have e : 2 * (a / 2) = a := by ring
  simpa only [NaturalCore.physicalQ, e, sub_sub_cancel] using h

/-- **On the plane `Z = 0` the mask of a label is Lipschitz with constant of order `S³`.** There
is `C ≥ 0` such that
for every label `L` of band `m` and all slow points `p`, `p'` on the plane `Z = 0` with positive
slow time, `|mask_L p' - mask_L p| ≤ C S_m³ max (|R' - R|) (|T' - T|)`.

Why it matters: a label whose mask is bounded below at one point keeps a bound at the nearby
point with the prescribed fast coordinates, because the move is small against `1 / S_m³`.
Proof idea: on the plane `Z = 0` the mask is the dyadic profile of the slow time times the
native mask. The profile is Lipschitz and bounded, and the native mask is bounded with
derivative of order `S_m³` (`SquaredPartition.slowMask_all_jet_bounds`). -/
theorem exists_mask_lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B N0 : ℕ) (L : SelectedPrimary.Label B N0) (p p' : PhaseCalculus.Slow),
      p.2.1 = 0 → p'.2.1 = 0 → 0 < p.2.2 → 0 < p'.2.2 →
      |SelectedPrimary.spatialMask L p' - SelectedPrimary.spatialMask L p| ≤
        C * ChartScales.S (BaseChartJets.cellBand L) ^ 3 *
          max |p'.1 - p.1| |p'.2.2 - p.2.2| := by
  -- Bounds for the native mask and its derivative; the dyadic profile is Lipschitz and bounded.
  obtain ⟨C₀, hC₀, hb₀⟩ := SquaredPartition.slowMask_all_jet_bounds 0
  obtain ⟨C₁, hC₁, hb₁⟩ := SquaredPartition.slowMask_all_jet_bounds 1
  have hcs : HasCompactSupport SquaredPartition.dyadicProfile := by
    rw [HasCompactSupport, SquaredPartition.dyadicProfile_tsupport]
    exact isCompact_Icc
  obtain ⟨Ld, hLd⟩ := SquaredPartition.dyadicProfile_smooth.lipschitzWith_of_hasCompactSupport
    hcs (by simp)
  obtain ⟨Bd, hBd⟩ :=
    SquaredPartition.dyadicProfile_smooth.continuous.bounded_above_of_compact_support hcs
  have hBd0 : 0 ≤ Bd := (norm_nonneg _).trans (hBd 0)
  refine ⟨(Ld : ℝ) * C₀ + Bd * C₁, add_nonneg (mul_nonneg Ld.coe_nonneg hC₀.le)
    (mul_nonneg hBd0 hC₁.le), fun B N0 L p p' hz hz' hT hT' ↦ ?_⟩
  have hh : 0 < 2 * SelectedPrimary.h := by linarith [SelectedPrimary.outgoing.data.h_pos]
  have hh1 : 2 * SelectedPrimary.h < 1 := by linarith [SelectedPrimary.outgoing.data.h_lt_half]
  have hm : 1 ≤ BaseChartJets.cellBand L :=
    le_trans (by norm_num) (SeedLowerBound.selected_four_le B N0 L)
  have hS : (1 : ℝ) ≤ ChartScales.S (BaseChartJets.cellBand L) ^ 3 := by
    unfold ChartScales.S
    exact one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hm))
  set m := BaseChartJets.cellBand L with hmdef
  set g := (PrimaryGeometryAssembly.label SelectedPrimary.nominal L).2 with hg
  set D := max |p'.1 - p.1| |p'.2.2 - p.2.2| with hD
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (le_max_left _ _)
  -- the two factors
  have hd : |SquaredPartition.dyadicProfile p'.2.2 - SquaredPartition.dyadicProfile p.2.2| ≤
      (Ld : ℝ) * D := by
    have h := hLd.dist_le_mul p'.2.2 p.2.2
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) Ld.coe_nonneg)
  have hdb : |SquaredPartition.dyadicProfile p.2.2| ≤ Bd := by
    simpa [Real.norm_eq_abs] using hBd p.2.2
  have hnb : |PrimaryRepresentatives.nativeMask m g p'| ≤ C₀ := by
    have h := hb₀ m hm g (PrimaryRepresentatives.position p')
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    simp only [mul_zero, pow_zero, mul_one] at h
    exact h
  have hpos : ‖PrimaryRepresentatives.position p' - PrimaryRepresentatives.position p‖ ≤ D := by
    rw [pi_norm_le_iff_of_nonneg hD0]
    intro j
    fin_cases j
    · exact le_max_left _ _
    · change ‖p'.2.1 - p.2.1‖ ≤ D
      rw [hz, hz', sub_zero, norm_zero]
      exact hD0
    · exact le_max_right _ _
  have hn : |PrimaryRepresentatives.nativeMask m g p' - PrimaryRepresentatives.nativeMask m g p| ≤
      C₁ * ChartScales.S m ^ 3 * D := by
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := SquaredPartition.slowMask m g) (s := univ)
      (C := C₁ * ChartScales.S m ^ (3 * 1))
      (fun x _ ↦ (SquaredPartition.slowMask_smooth m g).differentiable (by simp) x)
      (fun x _ ↦ by
        have h := hb₁ m hm g x
        rwa [norm_iteratedFDeriv_one] at h)
      convex_univ (mem_univ (PrimaryRepresentatives.position p))
      (mem_univ (PrimaryRepresentatives.position p'))
    rw [Real.norm_eq_abs, mul_one] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hpos
      (mul_nonneg hC₁.le (pow_nonneg (sq_nonneg _) _)))
  -- On the plane `Z = 0` the mask is the dyadic profile of the slow time times the native mask.
  rw [SelectedPrimary.spatialMask_eq, SelectedPrimary.spatialMask_eq, hz, hz',
    coordinateQ_zero hh hh1 hT, coordinateQ_zero hh hh1 hT']
  -- The difference of the products: a difference of the profiles and one of the native masks.
  have hsplit : SquaredPartition.dyadicProfile p'.2.2 * PrimaryRepresentatives.nativeMask m g p' -
      SquaredPartition.dyadicProfile p.2.2 * PrimaryRepresentatives.nativeMask m g p =
      (SquaredPartition.dyadicProfile p'.2.2 - SquaredPartition.dyadicProfile p.2.2) *
          PrimaryRepresentatives.nativeMask m g p' +
        SquaredPartition.dyadicProfile p.2.2 *
          (PrimaryRepresentatives.nativeMask m g p' - PrimaryRepresentatives.nativeMask m g p) := by
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |SquaredPartition.dyadicProfile p'.2.2 - SquaredPartition.dyadicProfile p.2.2| *
      |PrimaryRepresentatives.nativeMask m g p'| ≤ (Ld : ℝ) * D * C₀ :=
    mul_le_mul hd hnb (abs_nonneg _) (mul_nonneg Ld.coe_nonneg hD0)
  have h2 : |SquaredPartition.dyadicProfile p.2.2| *
      |PrimaryRepresentatives.nativeMask m g p' - PrimaryRepresentatives.nativeMask m g p| ≤
      Bd * (C₁ * ChartScales.S m ^ 3 * D) :=
    mul_le_mul hdb hn (abs_nonneg _) hBd0
  have h3 : (Ld : ℝ) * D * C₀ ≤ (Ld : ℝ) * C₀ * ChartScales.S m ^ 3 * D := by
    have h4 := mul_le_mul_of_nonneg_left hS
      (mul_nonneg (mul_nonneg Ld.coe_nonneg hC₀.le) hD0)
    nlinarith
  nlinarith

/-! ## Real inequalities -/

/-- For `d > 0` and `0 < R₁ ≤ y ≤ x ≤ R₂`: `x - y ≤ R₂ / (d R₁^d) · (x^d - y^d)`. -/
private theorem sub_le_rpow_sub {d R₁ R₂ x y : ℝ} (hd : 0 < d) (hR₁ : 0 < R₁) (hy : R₁ ≤ y)
    (hyx : y ≤ x) (hx : x ≤ R₂) : x - y ≤ R₂ / (d * R₁ ^ d) * (x ^ d - y ^ d) := by
  have hy0 : 0 < y := hR₁.trans_le hy
  have hx0 : 0 < x := hy0.trans_le hyx
  have hR₂ : 0 < R₂ := hx0.trans_le hx
  have hRd : 0 < R₁ ^ d := Real.rpow_pos_of_pos hR₁ d
  have hyd0 : 0 < y ^ d := Real.rpow_pos_of_pos hy0 d
  have hexp : x ^ d = y ^ d * Real.exp (d * (Real.log x - Real.log y)) := by
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hy0, ← Real.exp_add]
    congr 1
    ring
  have hlog : 1 - y / x ≤ Real.log x - Real.log y := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hy0)
    rwa [inv_div, Real.log_div hx0.ne' hy0.ne'] at h
  have hexp1 := Real.add_one_le_exp (d * (Real.log x - Real.log y))
  have hyd : R₁ ^ d ≤ y ^ d := Real.rpow_le_rpow hR₁.le hy hd.le
  have h1 : y ^ d * (d * (1 - y / x)) ≤ x ^ d - y ^ d := by
    rw [hexp]
    have h := mul_le_mul_of_nonneg_left
      (show d * (1 - y / x) ≤ Real.exp (d * (Real.log x - Real.log y)) - 1 by
        nlinarith [mul_le_mul_of_nonneg_left hlog hd.le]) hyd0.le
    linarith
  have h3 : (x - y) / R₂ ≤ 1 - y / x := by
    have he : 1 - y / x = (x - y) / x := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_left (sub_nonneg.2 hyx) hx0 hx
  have h2 : R₁ ^ d * (d * ((x - y) / R₂)) ≤ y ^ d * (d * (1 - y / x)) :=
    mul_le_mul hyd (mul_le_mul_of_nonneg_left h3 hd.le)
      (mul_nonneg hd.le (div_nonneg (sub_nonneg.2 hyx) hR₂.le)) hyd0.le
  have h4 := h2.trans h1
  have h5 : R₁ ^ d * (d * ((x - y) / R₂)) = (x - y) * (d * R₁ ^ d) / R₂ := by ring
  rw [h5, div_le_iff₀ hR₂] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hd hRd)]
  linarith

/-- For `d > 0` and `x, y ∈ [R₁, R₂]` with `R₁ > 0`: `|x - y| ≤ R₂ / (d R₁^d) · |x^d - y^d|`. -/
private theorem abs_sub_le_rpow {d R₁ R₂ x y : ℝ} (hd : 0 < d) (hR₁ : 0 < R₁)
    (hx : x ∈ Icc R₁ R₂) (hy : y ∈ Icc R₁ R₂) :
    |x - y| ≤ R₂ / (d * R₁ ^ d) * |x ^ d - y ^ d| := by
  rcases le_total y x with h | h
  · have hmono : y ^ d ≤ x ^ d := Real.rpow_le_rpow (hR₁.le.trans hy.1) h hd.le
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 hmono)]
    exact sub_le_rpow_sub hd hR₁ hy.1 h hx.2
  · have hmono : x ^ d ≤ y ^ d := Real.rpow_le_rpow (hR₁.le.trans hx.1) h hd.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm (x ^ d),
      abs_of_nonneg (sub_nonneg.2 hmono)]
    exact sub_le_rpow_sub hd hR₁ hx.1 h hy.2

/-- For `d > 0`, `sq > 0`, `ρ₀ > 0`, `0 < R₁` and `0 < R₂`, if `ρ₀^d - sq^d a` lies in
`[R₁^d, R₂^d]` there is `r > 0`
with `r^d = (ρ₀ / sq)^d - a`, and then `sq r ∈ [R₁, R₂]` and `(sq r)^d = ρ₀^d - sq^d a`. -/
private theorem exists_radius {d sq ρ₀ R₁ R₂ a : ℝ} (hd : 0 < d) (hsq : 0 < sq) (hρ₀ : 0 < ρ₀)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (h1 : R₁ ^ d ≤ ρ₀ ^ d - sq ^ d * a)
    (h2 : ρ₀ ^ d - sq ^ d * a ≤ R₂ ^ d) :
    ∃ r : ℝ, 0 < r ∧ r ^ d = (ρ₀ / sq) ^ d - a ∧ sq * r ∈ Icc R₁ R₂ ∧
      (sq * r) ^ d = ρ₀ ^ d - sq ^ d * a := by
  have hsqd : 0 < sq ^ d := Real.rpow_pos_of_pos hsq d
  have hE : 0 < ρ₀ ^ d - sq ^ d * a := (Real.rpow_pos_of_pos hR₁ d).trans_le h1
  have hR : 0 < (ρ₀ ^ d - sq ^ d * a) ^ d⁻¹ := Real.rpow_pos_of_pos hE _
  have hpow : ((ρ₀ ^ d - sq ^ d * a) ^ d⁻¹) ^ d = ρ₀ ^ d - sq ^ d * a :=
    Real.rpow_inv_rpow hE.le hd.ne'
  have hmul : sq * ((ρ₀ ^ d - sq ^ d * a) ^ d⁻¹ / sq) = (ρ₀ ^ d - sq ^ d * a) ^ d⁻¹ :=
    mul_div_cancel₀ _ hsq.ne'
  refine ⟨(ρ₀ ^ d - sq ^ d * a) ^ d⁻¹ / sq, div_pos hR hsq, ?_, ?_, ?_⟩
  · rw [Real.div_rpow hR.le hsq.le, hpow, Real.div_rpow hρ₀.le hsq.le, sub_div,
      mul_div_cancel_left₀ _ hsqd.ne']
  · rw [hmul]
    exact ⟨(Real.rpow_le_rpow_iff hR₁.le hR.le hd).1 (h1.trans_eq hpow.symm),
      (Real.rpow_le_rpow_iff hR.le hR₂.le hd).1 (hpow.trans_le h2)⟩
  · rw [hmul, hpow]

/-- For `0 < ρ₁`, `0 < ρ₂`, `0 ≤ R₁`, `0 ≤ R₂`, `R ∈ [R₁, R₂]` and `T > 0` with
`(R₂ / ρ₂)² ≤ T ≤ (R₁ / ρ₁)²`:
`R / √T ∈ [ρ₁, ρ₂]`. -/
private theorem div_sqrt_mem {ρ₁ ρ₂ R₁ R₂ R T : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hR₁ : 0 ≤ R₁)
    (hR₂ : 0 ≤ R₂) (hR : R ∈ Icc R₁ R₂) (hT : 0 < T) (h1 : T ≤ (R₁ / ρ₁) ^ 2)
    (h2 : (R₂ / ρ₂) ^ 2 ≤ T) : R / Real.sqrt T ∈ Icc ρ₁ ρ₂ := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hs1 : Real.sqrt T ≤ R₁ / ρ₁ := by
    have h := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (div_nonneg hR₁ hρ₁.le)] at h
  have hs2 : R₂ / ρ₂ ≤ Real.sqrt T := by
    have h := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (div_nonneg hR₂ hρ₂.le)] at h
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hs]
    calc ρ₁ * Real.sqrt T ≤ ρ₁ * (R₁ / ρ₁) := mul_le_mul_of_nonneg_left hs1 hρ₁.le
      _ = R₁ := mul_div_cancel₀ _ hρ₁.ne'
      _ ≤ R := hR.1
  · rw [div_le_iff₀ hs]
    calc R ≤ R₂ := hR.2
      _ = ρ₂ * (R₂ / ρ₂) := (mul_div_cancel₀ _ hρ₂.ne').symm
      _ ≤ ρ₂ * Real.sqrt T := mul_le_mul_of_nonneg_left hs2 hρ₂.le

/-- A positive number below every member of a list of positive numbers. -/
private theorem exists_pos_le_list (l : List ℝ) (hl : ∀ x ∈ l, 0 < x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ l, μ ≤ x := by
  induction l with
  | nil => exact ⟨1, one_pos, fun x hx ↦ absurd hx (List.not_mem_nil)⟩
  | cons a l ih =>
    obtain ⟨μ, hμ, h⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    refine ⟨min a μ, lt_min (hl a List.mem_cons_self) hμ, fun x hx ↦ ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (h x hx)

/-- **Chart radii at a slow time.** For profile radii `0 < ρ₁ < P₁ < π₀ < P₂ < ρ₂` and a slow
time `T₀ > 0` there are chart radii `0 < R₁ < ρ₀ < R₂` with `ρ₀ / √T₀ = π₀`,
`T₀ < (R₁ / ρ₁)²` and `(R₂ / ρ₂)² < T₀`: the radii `P₁ √T₀`, `π₀ √T₀`, `P₂ √T₀`. -/
private theorem exists_chart_radii {ρ₁ P₁ π₀ P₂ ρ₂ T₀ : ℝ} (hρ₁ : 0 < ρ₁) (h2 : ρ₁ < P₁)
    (h3 : P₁ < π₀) (h4 : π₀ < P₂) (h5 : P₂ < ρ₂) (hT₀ : 0 < T₀) :
    ∃ R₁ ρ₀ R₂ : ℝ, 0 < R₁ ∧ R₁ < ρ₀ ∧ ρ₀ < R₂ ∧ ρ₀ / Real.sqrt T₀ = π₀ ∧
      T₀ < (R₁ / ρ₁) ^ 2 ∧ (R₂ / ρ₂) ^ 2 < T₀ := by
  have hs : 0 < Real.sqrt T₀ := Real.sqrt_pos.2 hT₀
  have hss : Real.sqrt T₀ ^ 2 = T₀ := Real.sq_sqrt hT₀.le
  have hP₁ : 0 < P₁ := hρ₁.trans h2
  have hP₂ : 0 < P₂ := (hP₁.trans h3).trans h4
  have hρ₂ : 0 < ρ₂ := hP₂.trans h5
  have hp1 : 1 < P₁ / ρ₁ := (one_lt_div hρ₁).2 h2
  have hq1 : P₂ / ρ₂ < 1 := (div_lt_one hρ₂).2 h5
  have hq0 : 0 ≤ P₂ / ρ₂ := div_nonneg hP₂.le hρ₂.le
  refine ⟨P₁ * Real.sqrt T₀, π₀ * Real.sqrt T₀, P₂ * Real.sqrt T₀, mul_pos hP₁ hs,
    mul_lt_mul_of_pos_right h3 hs, mul_lt_mul_of_pos_right h4 hs,
    mul_div_cancel_right₀ _ hs.ne', ?_, ?_⟩
  · rw [mul_div_right_comm, mul_pow, hss]
    have h : 1 < (P₁ / ρ₁) ^ 2 := by nlinarith [mul_pos (sub_pos.2 hp1) (sub_pos.2 hp1)]
    nlinarith
  · rw [mul_div_right_comm, mul_pow, hss]
    have h : (P₂ / ρ₂) ^ 2 < 1 := by nlinarith [mul_nonneg hq0 (sub_nonneg.2 hq1.le)]
    nlinarith

/-! ## The slow point and the weights of a physical point -/

/-- **The native slow point of a physical point.** For `r > 0` and a label `L` of band `m`, the
native slow point of the graph point of `point t r θ z` is
`(r / √Q_m, (z / Q_m^D, (1 - t) / Q_m))`, in every band `n`. -/
theorem nativePoint_graph_point (L : SelectedPrimary.Label B N0) (n : ℕ) {t r : ℝ} (hr : 0 < r)
    (θ z : ℝ) :
    SelectedPrimaryCovariance.nativePoint n
        (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r θ z)) L =
      (r / Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L)),
        (z / ChartScales.Q (BaseChartJets.cellBand L) ^ CoordinateAlgebra.D SelectedPrimary.h,
          (1 - t) / ChartScales.Q (BaseChartJets.cellBand L))) := by
  have hQ := ChartScales.Q_pos n
  have h1 : Real.sqrt (ChartScales.Q n) * (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r) = r := by
    rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hQ]
    norm_num
  have h2 : ChartScales.Q n ^ CoordinateAlgebra.D SelectedPrimary.h *
      (ChartScales.Q n ^ (-CoordinateAlgebra.D SelectedPrimary.h) * z) = z := by
    rw [← mul_assoc, ← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, one_mul]
  have h3 : ChartScales.Q n * ((1 - t) / ChartScales.Q n) = 1 - t := mul_div_cancel₀ _ hQ.ne'
  rw [graph_point n _ hr θ z]
  change (Real.sqrt (ChartScales.Q n) * (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r) /
      Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L)),
    (ChartScales.Q n ^ CoordinateAlgebra.D SelectedPrimary.h *
        (ChartScales.Q n ^ (-CoordinateAlgebra.D SelectedPrimary.h) * z) /
        ChartScales.Q (BaseChartJets.cellBand L) ^ CoordinateAlgebra.D SelectedPrimary.h,
      ChartScales.Q n * ((1 - t) / ChartScales.Q n) /
        ChartScales.Q (BaseChartJets.cellBand L))) = _
  rw [h1, h2, h3]

/-- **The mask of a label along physical points.** There is `C ≥ 0` such that for every label
`L` of band `m`, every band `n` and all `r, r' > 0`, `t, t' < 1`, the masks of `L` at the native
points of the graph points of `point t r 0 0` and `point t' r' 0 0` differ by at most
`C S_m³ max |r' / √Q_m - r / √Q_m| |(1 - t') / Q_m - (1 - t) / Q_m|`.

Why it matters: it is the Lipschitz bound of the mask in the variables `r` and `t` of
space-time, the form that `exists_goodPoint_graph_near` uses.
Proof idea: `exists_mask_lipschitz` at the native slow points of the two graph points
(`nativePoint_graph_point`), which lie on the plane `Z = 0`. -/
theorem exists_mask_lipschitz_point :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B N0 : ℕ) (L : SelectedPrimary.Label B N0) (n : ℕ) {t t' r r' : ℝ},
      0 < r → 0 < r' → t < 1 → t' < 1 →
      |SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n
            (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t' r' 0 0)) L) -
          SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n
            (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 0)) L)| ≤
        C * ChartScales.S (BaseChartJets.cellBand L) ^ 3 *
          max |r' / Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L)) -
              r / Real.sqrt (ChartScales.Q (BaseChartJets.cellBand L))|
            |(1 - t') / ChartScales.Q (BaseChartJets.cellBand L) -
              (1 - t) / ChartScales.Q (BaseChartJets.cellBand L)| := by
  obtain ⟨C, hC, h⟩ := exists_mask_lipschitz
  refine ⟨C, hC, fun B N0 L n t t' r r' hr hr' ht ht' ↦ ?_⟩
  rw [nativePoint_graph_point L n hr' 0 0, nativePoint_graph_point L n hr 0 0]
  exact h B N0 L _ _ (by exact zero_div _) (by exact zero_div _)
    (by exact div_pos (sub_pos.2 ht) (ChartScales.Q_pos _))
    (by exact div_pos (sub_pos.2 ht') (ChartScales.Q_pos _))

/-- The profile radius of the slow coordinates of a chart point is `R / √q`. -/
theorem profileRadius_slowCoordinates (x : Point) :
    PrimaryTargetBounds.profileRadius SelectedPrimary.h (BaseContextAssembly.slowCoordinates x) =
      x.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.2.1) := by
  rw [PrimaryTargetBounds.profileRadius]
  change x.1 / Real.sqrt (BaseChartJets.normalizedCoordinates SelectedPrimary.h
    (PrimaryTargetBounds.meanPoint x)).1 = _
  rw [PrimaryTargetBounds.meanPoint_scalar]
  rfl

/-- **Uniform bounds away from the edges.** For `ρ₁ ≤ ρ₂` strictly between the two edge radii
there is `M₀` such that at every chart point `x` whose profile radius `R / √q` lies in
`[ρ₁, ρ₂]`, both `max 1 (1 / δ(x))`, with `δ` the edge distance of the strip, and the inverse of
the moving weight of `x` are at most `M₀`. -/
theorem exists_edge_bounds {ρ₁ ρ₂ : ℝ} (hρ₁ : rLeft < ρ₁) (h12 : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < rRight) :
    ∃ M₀ : ℝ, ∀ x : Point,
      x.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.2.1) ∈
        Icc ρ₁ ρ₂ →
      max 1 (SelectedInitialization.geometry.strip.delta x)⁻¹ ≤ M₀ ∧
        1 / PrimaryTargetBounds.movingWeight SelectedPrimary.nominal
          (BaseContextAssembly.slowCoordinates x) ≤ M₀ := by
  have ha := PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal
  have hρ₁0 : 0 < ρ₁ := ha.trans hρ₁
  -- The edge distance and the weight at the radii `ρ₁` and `ρ₂` are positive.
  have he := (AnnularSlowBase.edgeExponent_pos SelectedPrimary.nominal).le
  have hlp1 := (WeightedRadialPrimitive.logPosition_mem ha (b := rRight) (X := ρ₁)
    ⟨hρ₁, h12.trans_lt hρ₂⟩).1
  have hlp2 := sub_pos.2 (WeightedRadialPrimitive.logPosition_mem ha (b := rRight) (X := ρ₂)
    ⟨hρ₁.trans_le h12, hρ₂⟩).2
  have hδ₁ := lt_min one_pos (lt_min hlp1 hlp2)
  have hζ₁ := mul_pos
    (FlatCutoff.edge_pos (AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4) hlp1)
    (FlatCutoff.edge_pos 1 hlp2)
  refine ⟨max (max 1 (min 1 (min (WeightedRadialPrimitive.logPosition rLeft ρ₁)
      (WeightedRadialPrimitive.logLength rLeft rRight -
        WeightedRadialPrimitive.logPosition rLeft ρ₂)))⁻¹)
    (1 / (FlatCutoff.edge (AnnularSlowBase.edgeExponent SelectedPrimary.nominal / 4)
        (WeightedRadialPrimitive.logPosition rLeft ρ₁) *
      FlatCutoff.edge 1 (WeightedRadialPrimitive.logLength rLeft rRight -
        WeightedRadialPrimitive.logPosition rLeft ρ₂))), fun x hx ↦ ?_⟩
  -- The logarithmic position of the profile radius lies between those of `ρ₁` and `ρ₂`.
  have hl1 : WeightedRadialPrimitive.logPosition rLeft ρ₁ ≤
      WeightedRadialPrimitive.logPosition rLeft
        (x.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.2.1)) :=
    Real.log_le_log (div_pos hρ₁0 ha) (div_le_div_of_nonneg_right hx.1 ha.le)
  have hl2 : WeightedRadialPrimitive.logPosition rLeft
        (x.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.2.1)) ≤
      WeightedRadialPrimitive.logPosition rLeft ρ₂ :=
    Real.log_le_log (div_pos (hρ₁0.trans_le hx.1) ha) (div_le_div_of_nonneg_right hx.2 ha.le)
  constructor
  · refine (max_le_max le_rfl (inv_anti₀ hδ₁ ?_)).trans (le_max_left _ _)
    change _ ≤ WeightedRadialPrimitive.delta (WeightedRadialPrimitive.logLength rLeft rRight)
      (WeightedRadialPrimitive.logPosition rLeft
        (x.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h) x.2.1)))
    unfold WeightedRadialPrimitive.delta
    exact min_le_min le_rfl (min_le_min hl1 (sub_le_sub_left hl2 _))
  · refine (one_div_le_one_div_of_le hζ₁ ?_).trans (le_max_right _ _)
    unfold PrimaryTargetBounds.movingWeight PrimaryTargetBounds.stripWeight
    rw [profileRadius_slowCoordinates]
    unfold WeightedRadialPrimitive.zeta
    exact mul_le_mul (FlatCutoff.edge_mono (by positivity) hl1)
      (FlatCutoff.edge_mono zero_le_one (sub_le_sub_left hl2 _)) (FlatCutoff.edge_nonneg _ _)
      (FlatCutoff.edge_nonneg _ _)

/-! ## Scales of neighbouring bands -/

/-- **Two small quantities.** For every `δ > 0`, from some band `m` on,
`S_m³ · Λ_g ε_m^κ S_m^ρ < δ` and `S_m³ · T_g S_m ε_m < δ`: powers of `S_m = m²` times a positive
power of `ε_m = 2^(-h m)`. -/
theorem eventually_scales_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      ChartScales.S m ^ 3 * (ChartScales.Lambda *
          ChartScales.epsilon SelectedPrimary.h m ^ ChartScales.kappa *
          ChartScales.S m ^ ChartScales.rho) < δ ∧
      ChartScales.S m ^ 3 * (ChartScales.Tg * ChartScales.S m *
          ChartScales.epsilon SelectedPrimary.h m) < δ := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hκ : (0 : ℝ) < ChartScales.kappa := by norm_num [ChartScales.kappa]
  have h1 := ChartScales.eventually_slow_power_epsilon_lt SelectedPrimary.h hh
    (3 + ChartScales.rho) ChartScales.kappa (δ / ChartScales.Lambda) hκ
    (div_pos hδ ChartScales.Lambda_pos)
  have h2 := ChartScales.eventually_slow_power_epsilon_lt SelectedPrimary.h hh 4 1
    (δ / ChartScales.Tg) one_pos (div_pos hδ ChartScales.Tg_pos)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with m hm1 hm2 hm
  have hS : 0 < ChartScales.S m := ChartScales.S_pos hm
  rw [Real.rpow_add hS, Real.rpow_ofNat, lt_div_iff₀ ChartScales.Lambda_pos] at hm1
  rw [Real.rpow_ofNat, Real.rpow_one, lt_div_iff₀ ChartScales.Tg_pos] at hm2
  constructor
  · calc
      _ = ChartScales.S m ^ 3 * ChartScales.S m ^ ChartScales.rho *
          ChartScales.epsilon SelectedPrimary.h m ^ ChartScales.kappa * ChartScales.Lambda := by
        ring
      _ < δ := hm1
  · calc
      _ = ChartScales.S m ^ 4 * ChartScales.epsilon SelectedPrimary.h m * ChartScales.Tg := by
        ring
      _ < δ := hm2

/-- **The radial scale.** For bands `n`, `m` within four levels of each other and `m ≥ 4`,
`(Q_n^(-1/2))^(d_r) / Λ_g^(i(m)) ≤ 2^(2 d_r) · Λ_g ε_m^κ S_m^ρ`. -/
theorem radial_scale_le {n m : ℕ} (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) (hm : 4 ≤ m) :
    (ChartScales.Q n ^ (-(1 / 2 : ℝ))) ^ ChartScales.radialExponent SelectedPrimary.h /
        ChartScales.Lambda ^ ChartScales.nativeIndex SelectedPrimary.h m ≤
      SelectedSignedGeometry.powerBound (ChartScales.radialExponent SelectedPrimary.h / 2) *
        (ChartScales.Lambda * ChartScales.epsilon SelectedPrimary.h m ^ ChartScales.kappa *
          ChartScales.S m ^ ChartScales.rho) := by
  have hh := SelectedPrimary.outgoing.data.h_pos.le
  have hQn := ChartScales.Q_pos n
  have hQm := ChartScales.Q_pos m
  have hΛ : ChartScales.Lambda ^ ChartScales.nativeIndex SelectedPrimary.h m ≠ 0 :=
    (pow_pos ChartScales.Lambda_pos _).ne'
  have hp : ChartScales.Q m ^ (ChartScales.radialExponent SelectedPrimary.h / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hQm _).ne'
  have hq : ChartScales.Q n ^ (ChartScales.radialExponent SelectedPrimary.h / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hQn _).ne'
  have hratio := SelectedSignedGeometry.dyadic_ratioPower_le hmn hnm
    (ChartScales.radialExponent SelectedPrimary.h / 2)
  have hinv := ChartScales.radialCoefficient_inv_upper SelectedPrimary.h hh hm
  have he : (ChartScales.Q n ^ (-(1 / 2 : ℝ))) ^ ChartScales.radialExponent SelectedPrimary.h /
        ChartScales.Lambda ^ ChartScales.nativeIndex SelectedPrimary.h m =
      PhysicalParticularWave.ratioPower (ChartScales.Q m) (ChartScales.Q n)
          (ChartScales.radialExponent SelectedPrimary.h / 2) *
        (ChartScales.radialCoefficient SelectedPrimary.h m)⁻¹ := by
    unfold PhysicalParticularWave.ratioPower ChartScales.radialCoefficient
    rw [← Real.rpow_mul hQn.le]
    have h1 : -(1 / 2 : ℝ) * ChartScales.radialExponent SelectedPrimary.h =
        -(ChartScales.radialExponent SelectedPrimary.h / 2) := by ring
    rw [h1, Real.rpow_neg hQn.le]
    field_simp
  rw [he]
  exact (mul_le_mul hratio hinv
    (inv_nonneg.2 (ChartScales.radialCoefficient_pos _ _).le)
    (zero_le_one.trans (SelectedSignedGeometry.powerBound_one _))).trans_eq (by ring)

/-- **The time scale.** For bands `n`, `m` within four levels of each other and `m ≥ 4`,
`1 / (T_g^(i(m)) Q_n) ≤ 2^4 · T_g S_m ε_m`. -/
theorem time_scale_le {n m : ℕ} (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) (hm : 4 ≤ m) :
    1 / (ChartScales.Tg ^ ChartScales.nativeIndex SelectedPrimary.h m * ChartScales.Q n) ≤
      SelectedSignedGeometry.powerBound 1 *
        (ChartScales.Tg * ChartScales.S m * ChartScales.epsilon SelectedPrimary.h m) := by
  have hh := SelectedPrimary.outgoing.data.h_pos.le
  have hQn := ChartScales.Q_pos n
  have hQm := ChartScales.Q_pos m
  have hT : ChartScales.Tg ^ ChartScales.nativeIndex SelectedPrimary.h m ≠ 0 :=
    (pow_pos ChartScales.Tg_pos _).ne'
  have hp : ChartScales.Q m ^ SelectedPrimary.h ≠ 0 := (Real.rpow_pos_of_pos hQm _).ne'
  have hratio := SelectedSignedGeometry.dyadic_ratioPower_le hmn hnm 1
  have hinv := ChartScales.timeCoefficient_inv_upper SelectedPrimary.h hh hm
  have hε := ChartScales.epsilon_pos SelectedPrimary.h m
  have he : 1 / (ChartScales.Tg ^ ChartScales.nativeIndex SelectedPrimary.h m *
        ChartScales.Q n) =
      PhysicalParticularWave.ratioPower (ChartScales.Q m) (ChartScales.Q n) 1 *
        (ChartScales.epsilon SelectedPrimary.h m *
          (ChartScales.timeCoefficient SelectedPrimary.h m)⁻¹) := by
    unfold PhysicalParticularWave.ratioPower ChartScales.timeCoefficient ChartScales.epsilon
    rw [Real.rpow_one, Real.rpow_one, Real.rpow_add hQm, Real.rpow_one]
    field_simp
  rw [he]
  exact (mul_le_mul hratio (mul_le_mul_of_nonneg_left hinv hε.le)
    (mul_nonneg hε.le (inv_nonneg.2 (ChartScales.timeCoefficient_pos _ _).le))
    (zero_le_one.trans (SelectedSignedGeometry.powerBound_one _))).trans_eq (by ring)

/-- For bands `n`, `m` within four levels of each other, `1 / (Q_n^(-1/2) √Q_m) ≤ 2^2`. -/
theorem sqrt_scale_le {n m : ℕ} (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) :
    1 / (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * Real.sqrt (ChartScales.Q m)) ≤
      SelectedSignedGeometry.powerBound (1 / 2) := by
  have hQn := ChartScales.Q_pos n
  have hQm := ChartScales.Q_pos m
  have hp : ChartScales.Q m ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hQm _).ne'
  have hq : ChartScales.Q n ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hQn _).ne'
  have hratio := SelectedSignedGeometry.dyadic_ratioPower_le hnm hmn (1 / 2)
  have he : 1 / (ChartScales.Q n ^ (-(1 / 2 : ℝ)) * Real.sqrt (ChartScales.Q m)) =
      PhysicalParticularWave.ratioPower (ChartScales.Q n) (ChartScales.Q m) (1 / 2) := by
    unfold PhysicalParticularWave.ratioPower
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hQn.le]
    field_simp
  rw [he]
  exact hratio

/-! ## The graph point of a physical point on the plane `z = 0` -/

/-- For `r > 0` and `t < 1`, the graph point of `point t r 0 0` in band `n` has radius
`Q_n^(-1/2) r`, slow time `(1 - t) / Q_n` and similarity coordinate `(1 - t) / Q_n`. -/
theorem graph_point_plane (n : ℕ) {t r : ℝ} (hr : 0 < r) (ht : t < 1) :
    (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 0)).1 =
        ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r ∧
      (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 0)).2.1.1 =
        (1 - t) / ChartScales.Q n ∧
      SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h)
          (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 0)).2.1 =
        (1 - t) / ChartScales.Q n := by
  have hh : 0 < 2 * SelectedPrimary.h := by linarith [SelectedPrimary.outgoing.data.h_pos]
  have hh1 : 2 * SelectedPrimary.h < 1 := by linarith [SelectedPrimary.outgoing.data.h_lt_half]
  have hT : 0 < (1 - t) / ChartScales.Q n := div_pos (sub_pos.2 ht) (ChartScales.Q_pos n)
  rw [graph_point n _ hr 0 0]
  refine ⟨rfl, rfl, ?_⟩
  change SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h)
    ((1 - t) / ChartScales.Q n,
      ChartScales.Q n ^ (-CoordinateAlgebra.D SelectedPrimary.h) * 0) = _
  rw [mul_zero]
  exact coordinateQ_zero hh hh1 hT

/-- **Which physical points on the plane `z = 0` have their graph point in the strip.** For
`r > 0` and `t < 1`, the graph point of `point t r 0 0` in band `n` lies in the strip exactly
when `(1 - t) / Q_n ∈ (1/2, 2)` and the profile radius `Q_n^(-1/2) r / √((1 - t) / Q_n)` lies
strictly between the two edge radii.

Why it matters: it says in the variables `t` and `r` where the chart of band `n` sees a point
of the plane `z = 0`: at the times with `1 - t` between `Q_n / 2` and `2 Q_n`.
Proof idea: `mem_strip_iff` with the coordinates of the graph point (`graph_point_plane`); on
the plane `z = 0` the similarity coordinate is the slow time. -/
theorem graph_point_mem_strip_iff (n : ℕ) {t r : ℝ} (hr : 0 < r) (ht : t < 1) :
    PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 0) ∈
        SelectedInitialization.geometry.strip.domain ↔
      (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
        ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r / Real.sqrt ((1 - t) / ChartScales.Q n) ∈
          Ioo rLeft rRight := by
  obtain ⟨h1, h2, h3⟩ := graph_point_plane n hr ht
  rw [mem_strip_iff, h1, h2, h3]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩,
    fun h ↦ ⟨⟨div_pos (sub_pos.2 ht) (ChartScales.Q_pos n), h.1⟩, h.2⟩⟩

/-! ## The graph point of a physical point is a good point in every large band -/

/-- **A good point near a prescribed slow time, in every large band.** There is `M > 0` such
that for every `T₀ ∈ (1/2, 2)` and every `μ₀ > 0` there is `N` such that for every band `n ≥ N`
there are a time `t < 1`, a radius `r > 0`, a label `l` and a lattice copy `k` with
`|(1 - t) / Q_n - T₀| ≤ μ₀` for which the graph point of the physical point `point t r 0 0` in
band `n` is a good point with constant `M` (`ResidualOscillation.GoodPoint`). The constant `M`
does not depend on `T₀` or `μ₀`; the threshold `N` does.

The proof starts from the physical point whose graph point has slow time `T₀` and a profile
radius `π₀` strictly between the edge radii, and takes a label of some band `m` whose mask is at
least `√(1/2250)` there (`ResidualOscillation.exists_label_mask`). It then moves `r^(d_r)` by at
most `chartNorm / Λ_g^i` and `t` by at most `chartNorm / T_g^i`, with `i` the native index of
band `m`, so that the native coordinates become `(0, v)` with `ψ'(v) = 15 / (2 ell)`
(`exists_native_solve`). In the slow variables of band `m` the mask is
Lipschitz with constant of order `S_m³` and `S_m³` times either move tends to zero, so in large
bands the mask stays above `√(1/2250) / 2`, the slow time stays within `μ₀` of `T₀` and inside
`(1/2, 2)`, and the profile radius stays in a compact part of the profile interval.

Why it matters: the lower bounds for the oscillation of the residual hold at good points. This
theorem supplies good points that are points of space-time, in every large band and near every
slow time, so the oscillation is present in every large band
(`NavierStokes.StageOscillation.exists_physical_oscillation_near`). It is a statement about the
geometry of the selected construction, with one point for each large band; it contains no
statement about a residual. -/
@[answers force : construction]
theorem exists_goodPoint_graph_near (B N0 : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ T₀ ∈ Ioo (1 / 2 : ℝ) 2, ∀ μ₀ : ℝ, 0 < μ₀ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (t r : ℝ) (l : Index B N0) (k : TorusInverse.Frequency), t < 1 ∧ 0 < r ∧
        |(1 - t) / ChartScales.Q n - T₀| ≤ μ₀ ∧
        ResidualOscillation.GoodPoint B N0 M n l
          (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 0)) k := by
  -- five profile radii strictly between the edge radii
  obtain ⟨ρ₁, P₁, π₀, P₂, ρ₂, h1, h2, h3, h4, h5, h6⟩ : ∃ ρ₁ P₁ π₀ P₂ ρ₂ : ℝ,
      rLeft < ρ₁ ∧ ρ₁ < P₁ ∧ P₁ < π₀ ∧ π₀ < P₂ ∧ P₂ < ρ₂ ∧ ρ₂ < rRight := by
    obtain ⟨ρ₁, h1, h1'⟩ := exists_between
      (PrimaryTargetBounds.radii_ordered SelectedPrimary.nominal)
    obtain ⟨P₁, h2, h2'⟩ := exists_between h1'
    obtain ⟨π₀, h3, h3'⟩ := exists_between h2'
    obtain ⟨P₂, h4, h4'⟩ := exists_between h3'
    obtain ⟨ρ₂, h5, h6⟩ := exists_between h4'
    exact ⟨ρ₁, P₁, π₀, P₂, ρ₂, h1, h2, h3, h4, h5, h6⟩
  have hρ₁ : 0 < ρ₁ := (PrimaryTargetBounds.leftRadius_pos SelectedPrimary.nominal).trans h1
  have hρ₂ : 0 < ρ₂ := by linarith
  have hd : 0 < ChartScales.radialExponent SelectedPrimary.h :=
    ChartScales.radialExponent_pos SelectedPrimary.h SelectedPrimary.outgoing.data.h_pos.le
  set d := ChartScales.radialExponent SelectedPrimary.h
  -- the constants that do not depend on the reference slow time
  obtain ⟨Cm, hCm, hlip⟩ := exists_mask_lipschitz_point
  obtain ⟨M₀, hM₀⟩ := exists_edge_bounds h1 (by linarith : ρ₁ ≤ ρ₂) h6
  have hK : 0 ≤ chartNorm := norm_nonneg _
  have hPd : 1 ≤ SelectedSignedGeometry.powerBound (d / 2) :=
    SelectedSignedGeometry.powerBound_one _
  have hP1 : 1 ≤ SelectedSignedGeometry.powerBound 1 := SelectedSignedGeometry.powerBound_one _
  have hPh : 1 ≤ SelectedSignedGeometry.powerBound (1 / 2) :=
    SelectedSignedGeometry.powerBound_one _
  have hc₀ : 0 < Real.sqrt (1 / 2250) := Real.sqrt_pos.2 (by norm_num)
  set Pd := SelectedSignedGeometry.powerBound (d / 2)
  set P1 := SelectedSignedGeometry.powerBound 1
  set Ph := SelectedSignedGeometry.powerBound (1 / 2)
  set c₀ := Real.sqrt (1 / 2250)
  have hKPd : 0 ≤ chartNorm * Pd := mul_nonneg hK (zero_le_one.trans hPd)
  have hKP1 : 0 ≤ chartNorm * P1 := mul_nonneg hK (zero_le_one.trans hP1)
  refine ⟨max (max 1 M₀)
      (1 / (c₀ / 2 * |PartitionedCovariance.cutoff SelectedPrimary.slots.radius 0|)),
    zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _)),
    fun T₀ hT₀ μ₀ hμ₀ ↦ ?_⟩
  have hT₀pos : 0 < T₀ := lt_trans (by norm_num) hT₀.1
  -- the chart radii at the reference slow time
  obtain ⟨R₁, ρ₀, R₂, hR₁, hc3, hc4, hπ, hsq1, hsq2⟩ :=
    exists_chart_radii hρ₁ h2 h3 h4 h5 hT₀pos
  have hρ₀ : 0 < ρ₀ := hR₁.trans hc3
  have hR₂ : 0 < R₂ := hρ₀.trans hc4
  have hCi : 0 ≤ R₂ / (d * R₁ ^ d) :=
    div_nonneg hR₂.le (mul_pos hd (Real.rpow_pos_of_pos hR₁ d)).le
  set Ci := R₂ / (d * R₁ ^ d)
  have hc₁ : 0 ≤ Ph * Ci * (chartNorm * Pd) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hPh) hCi) hKPd
  have hCmt : 0 ≤ Cm * (Ph * Ci * (chartNorm * Pd) + chartNorm * P1) :=
    mul_nonneg hCm (add_nonneg hc₁ hKP1)
  obtain ⟨Ktot, hKpos, hK1, hK2, hK3⟩ : ∃ Ktot : ℝ, 0 < Ktot ∧ chartNorm * Pd ≤ Ktot ∧
      chartNorm * P1 ≤ Ktot ∧ Cm * (Ph * Ci * (chartNorm * Pd) + chartNorm * P1) ≤ Ktot :=
    ⟨1 + chartNorm * Pd + chartNorm * P1 + Cm * (Ph * Ci * (chartNorm * Pd) + chartNorm * P1),
      by linarith, by linarith, by linarith, by linarith⟩
  -- a positive number below eight positive numbers, and the smallness threshold
  obtain ⟨μ, hμ, hμl⟩ := exists_pos_le_list
    [c₀ / 2, ρ₀ ^ d - R₁ ^ d, R₂ ^ d - ρ₀ ^ d, μ₀, (T₀ - 1 / 2) / 2, (2 - T₀) / 2,
      (R₁ / ρ₁) ^ 2 - T₀, T₀ - (R₂ / ρ₂) ^ 2] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact half_pos hc₀
      · exact sub_pos.2 (Real.rpow_lt_rpow hR₁.le hc3 hd)
      · exact sub_pos.2 (Real.rpow_lt_rpow hρ₀.le hc4 hd)
      · exact hμ₀
      · linarith [hT₀.1]
      · linarith [hT₀.2]
      · linarith
      · linarith)
  have hμc : μ ≤ c₀ / 2 := hμl _ (by simp)
  have hμ1 : μ ≤ ρ₀ ^ d - R₁ ^ d := hμl _ (by simp)
  have hμ2 : μ ≤ R₂ ^ d - ρ₀ ^ d := hμl _ (by simp)
  have hμ3 : μ ≤ μ₀ := hμl _ (by simp)
  have hμ4 : μ ≤ (T₀ - 1 / 2) / 2 := hμl _ (by simp)
  have hμ5 : μ ≤ (2 - T₀) / 2 := hμl _ (by simp)
  have hμ6 : μ ≤ (R₁ / ρ₁) ^ 2 - T₀ := hμl _ (by simp)
  have hμ7 : μ ≤ T₀ - (R₂ / ρ₂) ^ 2 := hμl _ (by simp)
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ Ktot * δ = μ :=
    ⟨μ / Ktot, div_pos hμ hKpos, mul_div_cancel₀ _ hKpos.ne'⟩
  obtain ⟨Nev, hev⟩ := eventually_atTop.1 (eventually_scales_lt hδ)
  refine ⟨max (max (Nev + 4) ((SelectedPrimary.choice B N0).prepared.N + 1)) 1, fun n hn ↦ ?_⟩
  have hn1 : Nev + 4 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : (SelectedPrimary.choice B N0).prepared.N + 1 ≤ n :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 1 ≤ n := (le_max_right _ _).trans hn
  have hQ := ChartScales.Q_pos n
  have hsq : 0 < ChartScales.Q n ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hQ _
  set sq := ChartScales.Q n ^ (-(1 / 2 : ℝ))
  -- the reference point: profile radius `π₀` and slow time `T₀`
  have hr₀ : 0 < ρ₀ / sq := div_pos hρ₀ hsq
  have ht₀ : 1 - T₀ * ChartScales.Q n < 1 := by linarith [mul_pos hT₀pos hQ]
  have hT₀eq : (1 - (1 - T₀ * ChartScales.Q n)) / ChartScales.Q n = T₀ := by
    rw [sub_sub_cancel, mul_div_assoc, div_self hQ.ne', mul_one]
  have hT₀mem : (1 - (1 - T₀ * ChartScales.Q n)) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 := by
    rw [hT₀eq]
    exact hT₀
  have hprof₀ : sq * (ρ₀ / sq) /
      Real.sqrt ((1 - (1 - T₀ * ChartScales.Q n)) / ChartScales.Q n) ∈ Ioo rLeft rRight := by
    rw [hT₀eq, mul_div_cancel₀ _ hsq.ne', hπ]
    exact ⟨by linarith, by linarith⟩
  have hx₀ : PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n)
      (point (1 - T₀ * ChartScales.Q n) (ρ₀ / sq) 0 0) ∈
      SelectedInitialization.geometry.strip.domain :=
    (graph_point_mem_strip_iff n hr₀ ht₀).2 ⟨hT₀mem, hprof₀⟩
  set x₀ := PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n)
    (point (1 - T₀ * ChartScales.Q n) (ρ₀ / sq) 0 0)
  -- a label with a large mask at the reference point, and its band `m`
  obtain ⟨L, hL, hmask⟩ : ∃ L ∈ SelectedPrimaryCovariance.unsignedLabels B N0 n, c₀ ≤
      |SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x₀ L)| :=
    ResidualOscillation.exists_label_mask hn2 hx₀
  have hact : ((L, (0 : Fin 2)) : Index B N0) ∈
      (SelectedInitialization.initialCycleState B N0).coefficients.labels n := by
    have hact' : ((L, (0 : Fin 2)) : Index B N0) ∈
        SelectedPrimary.activeLabels SelectedPrimary.standardRegion B N0 n := by
      rw [SelectedPrimaryCovariance.activeLabels_product]
      exact Finset.mem_product.2 ⟨hL, Finset.mem_univ _⟩
    exact hact'
  obtain ⟨hnm, hmn⟩ : n ≤ BaseChartJets.cellBand L + 4 ∧ BaseChartJets.cellBand L ≤ n + 4 :=
    ResidualOscillation.active_distance hact
  have hm4 := SeedLowerBound.selected_four_le B N0 L
  set m := BaseChartJets.cellBand L
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm4
  have hQm := ChartScales.Q_pos m
  have hsqm : 0 < Real.sqrt (ChartScales.Q m) := Real.sqrt_pos.2 hQm
  have hS1 : (1 : ℝ) ≤ ChartScales.S m ^ 3 := by
    unfold ChartScales.S
    exact one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hm1))
  have hX0 : 0 ≤ ChartScales.Lambda *
      ChartScales.epsilon SelectedPrimary.h m ^ ChartScales.kappa *
      ChartScales.S m ^ ChartScales.rho :=
    (mul_pos (mul_pos ChartScales.Lambda_pos (Real.rpow_pos_of_pos
      (ChartScales.epsilon_pos _ _) _)) (Real.rpow_pos_of_pos (ChartScales.S_pos hm1) _)).le
  have hY0 : 0 ≤ ChartScales.Tg * ChartScales.S m * ChartScales.epsilon SelectedPrimary.h m :=
    (mul_pos (mul_pos ChartScales.Tg_pos (ChartScales.S_pos hm1))
      (ChartScales.epsilon_pos _ _)).le
  obtain ⟨hX, hY⟩ := hev m (by omega)
  set X := ChartScales.Lambda * ChartScales.epsilon SelectedPrimary.h m ^ ChartScales.kappa *
    ChartScales.S m ^ ChartScales.rho
  set Y := ChartScales.Tg * ChartScales.S m * ChartScales.epsilon SelectedPrimary.h m
  have hXδ : X < δ := (le_mul_of_one_le_left hX0 hS1).trans_lt hX
  have hYδ : Y < δ := (le_mul_of_one_le_left hY0 hS1).trans_lt hY
  have hΛ : 0 < ChartScales.Lambda ^ ChartScales.nativeIndex SelectedPrimary.h m :=
    pow_pos ChartScales.Lambda_pos _
  have hTg : 0 < ChartScales.Tg ^ ChartScales.nativeIndex SelectedPrimary.h m :=
    pow_pos ChartScales.Tg_pos _
  set Λg := ChartScales.Lambda ^ ChartScales.nativeIndex SelectedPrimary.h m
  set Tgg := ChartScales.Tg ^ ChartScales.nativeIndex SelectedPrimary.h m
  have hsqd : 0 < sq ^ d := Real.rpow_pos_of_pos hsq d
  have hu : sq ^ d / Λg ≤ Pd * X := radial_scale_le hnm hmn hm4
  have hw : 1 / (Tgg * ChartScales.Q n) ≤ P1 * Y := time_scale_le hnm hmn hm4
  have hw' : 1 / (Tgg * ChartScales.Q m) ≤ P1 * Y :=
    time_scale_le (Nat.le_add_right m 4) (Nat.le_add_right m 4) hm4
  have hs : 1 / (sq * Real.sqrt (ChartScales.Q m)) ≤ Ph := sqrt_scale_le hnm hmn
  -- a clock and the lattice copy
  obtain ⟨v, hv, hdv⟩ := SeedLowerBound.exists_deriv_slotCutoff_on
    ((SelectedPrimary.phases B N0 0).L_pos L)
  obtain ⟨k, α, β, hα, hβ, hsolve⟩ := exists_native_solve L v ((ρ₀ / sq) ^ d)
    (1 - T₀ * ChartScales.Q n)
  -- the radius
  have he' : |sq ^ d * (α / Λg)| ≤ chartNorm * (Pd * X) := by
    have he1 : sq ^ d * (α / Λg) = α * (sq ^ d / Λg) := by ring
    rw [he1, abs_mul, abs_of_nonneg (div_nonneg hsqd.le hΛ.le)]
    exact mul_le_mul hα hu (div_nonneg hsqd.le hΛ.le) hK
  have he : |sq ^ d * (α / Λg)| ≤ μ :=
    calc |sq ^ d * (α / Λg)| ≤ chartNorm * (Pd * X) := he'
      _ ≤ chartNorm * (Pd * δ) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hXδ.le (zero_le_one.trans hPd)) hK
      _ = chartNorm * Pd * δ := (mul_assoc _ _ _).symm
      _ ≤ Ktot * δ := mul_le_mul_of_nonneg_right hK1 hδ.le
      _ = μ := hδK
  obtain ⟨helo, hehi⟩ := abs_le.1 he
  obtain ⟨r, hr, hrd, hRmem, hRd⟩ := exists_radius hd hsq hρ₀ hR₁ hR₂
    (show R₁ ^ d ≤ ρ₀ ^ d - sq ^ d * (α / Λg) by linarith)
    (show ρ₀ ^ d - sq ^ d * (α / Λg) ≤ R₂ ^ d by linarith)
  have hRabs : |sq * r - ρ₀| ≤ Ci * (chartNorm * (Pd * X)) := by
    have h := abs_sub_le_rpow hd hR₁ hRmem (⟨hc3.le, hc4.le⟩ : ρ₀ ∈ Icc R₁ R₂)
    rw [hRd, sub_sub_cancel_left, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left he' hCi)
  -- the time
  have hf' : |β * (1 / (Tgg * ChartScales.Q n))| ≤ chartNorm * (P1 * Y) := by
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.2 (mul_pos hTg hQ).le)]
    exact mul_le_mul hβ hw (one_div_nonneg.2 (mul_pos hTg hQ).le) hK
  have hf : |β * (1 / (Tgg * ChartScales.Q n))| ≤ μ :=
    calc |β * (1 / (Tgg * ChartScales.Q n))| ≤ chartNorm * (P1 * Y) := hf'
      _ ≤ chartNorm * (P1 * δ) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hYδ.le (zero_le_one.trans hP1)) hK
      _ = chartNorm * P1 * δ := (mul_assoc _ _ _).symm
      _ ≤ Ktot * δ := mul_le_mul_of_nonneg_right hK2 hδ.le
      _ = μ := hδK
  obtain ⟨hflo, hfhi⟩ := abs_le.1 hf
  set t := 1 - T₀ * ChartScales.Q n - β / Tgg with ht_def
  have h1t : 1 - t = T₀ * ChartScales.Q n + β / Tgg := by
    rw [ht_def]
    ring
  have hT : (1 - t) / ChartScales.Q n = T₀ + β * (1 / (Tgg * ChartScales.Q n)) := by
    rw [h1t, add_div, mul_div_assoc, div_self hQ.ne', mul_one, div_div, mul_one_div]
  have hnear : |(1 - t) / ChartScales.Q n - T₀| ≤ μ₀ := by
    rw [hT, add_sub_cancel_left]
    exact hf.trans hμ3
  have hTlo : 1 / 2 < (1 - t) / ChartScales.Q n := by linarith
  have hThi : (1 - t) / ChartScales.Q n < 2 := by linarith
  have hTpos : 0 < (1 - t) / ChartScales.Q n := lt_trans (by norm_num) hTlo
  have ht1 : t < 1 := by
    have h := mul_pos hTpos hQ
    rw [div_mul_cancel₀ _ hQ.ne'] at h
    linarith
  -- the new point lies in the strip, with profile radius in `[ρ₁, ρ₂]`
  have hprof : sq * r / Real.sqrt ((1 - t) / ChartScales.Q n) ∈ Icc ρ₁ ρ₂ :=
    div_sqrt_mem hρ₁ hρ₂ hR₁.le hR₂.le hRmem hTpos (by linarith) (by linarith)
  have hx : PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 0) ∈
      SelectedInitialization.geometry.strip.domain :=
    (graph_point_mem_strip_iff n hr ht1).2
      ⟨⟨hTlo, hThi⟩, ⟨h1.trans_le hprof.1, hprof.2.trans_lt h6⟩⟩
  obtain ⟨hx1, -, hx3⟩ := graph_point_plane n hr ht1
  set x := PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 0)
  have hprofx : x.1 / Real.sqrt (SimilarityCoordinates.coordinateQ (2 * SelectedPrimary.h)
      x.2.1) ∈ Icc ρ₁ ρ₂ := by
    rw [hx1, hx3]
    exact hprof
  -- the mask at the new point
  have hsq0 : sq ≠ 0 := hsq.ne'
  have hsqm0 : Real.sqrt (ChartScales.Q m) ≠ 0 := hsqm.ne'
  have hD1 : |r / Real.sqrt (ChartScales.Q m) - ρ₀ / sq / Real.sqrt (ChartScales.Q m)| ≤
      Ph * Ci * (chartNorm * (Pd * X)) := by
    have hΔ : r / Real.sqrt (ChartScales.Q m) - ρ₀ / sq / Real.sqrt (ChartScales.Q m) =
        (sq * r - ρ₀) * (1 / (sq * Real.sqrt (ChartScales.Q m))) := by
      field_simp
    rw [hΔ, abs_mul, abs_of_nonneg (one_div_nonneg.2 (mul_pos hsq hsqm).le)]
    calc |sq * r - ρ₀| * (1 / (sq * Real.sqrt (ChartScales.Q m)))
        ≤ Ci * (chartNorm * (Pd * X)) * Ph :=
          mul_le_mul hRabs hs (one_div_nonneg.2 (mul_pos hsq hsqm).le)
            (mul_nonneg hCi (mul_nonneg hK (mul_nonneg (zero_le_one.trans hPd) hX0)))
      _ = Ph * Ci * (chartNorm * (Pd * X)) := by ring
  have hD2 : |(1 - t) / ChartScales.Q m -
      (1 - (1 - T₀ * ChartScales.Q n)) / ChartScales.Q m| ≤ chartNorm * (P1 * Y) := by
    have hΔ : (1 - t) / ChartScales.Q m - (1 - (1 - T₀ * ChartScales.Q n)) / ChartScales.Q m =
        β * (1 / (Tgg * ChartScales.Q m)) := by
      rw [h1t, sub_sub_cancel, ← sub_div, add_sub_cancel_left, div_div, mul_one_div]
    rw [hΔ, abs_mul, abs_of_nonneg (one_div_nonneg.2 (mul_pos hTg hQm).le)]
    exact mul_le_mul hβ hw' (one_div_nonneg.2 (mul_pos hTg hQm).le) hK
  have hsum : ChartScales.S m ^ 3 *
        (Ph * Ci * (chartNorm * (Pd * X)) + chartNorm * (P1 * Y)) ≤
      (Ph * Ci * (chartNorm * Pd) + chartNorm * P1) * δ :=
    calc ChartScales.S m ^ 3 * (Ph * Ci * (chartNorm * (Pd * X)) + chartNorm * (P1 * Y))
        = Ph * Ci * (chartNorm * Pd) * (ChartScales.S m ^ 3 * X) +
          chartNorm * P1 * (ChartScales.S m ^ 3 * Y) := by ring
      _ ≤ Ph * Ci * (chartNorm * Pd) * δ + chartNorm * P1 * δ :=
        add_le_add (mul_le_mul_of_nonneg_left hX.le hc₁) (mul_le_mul_of_nonneg_left hY.le hKP1)
      _ = (Ph * Ci * (chartNorm * Pd) + chartNorm * P1) * δ := by ring
  have hdiff : |SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x L) -
      SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x₀ L)| ≤ μ :=
    calc _ ≤ Cm * ChartScales.S m ^ 3 *
          max |r / Real.sqrt (ChartScales.Q m) - ρ₀ / sq / Real.sqrt (ChartScales.Q m)|
            |(1 - t) / ChartScales.Q m -
              (1 - (1 - T₀ * ChartScales.Q n)) / ChartScales.Q m| :=
        hlip B N0 L n hr₀ hr ht₀ ht1
      _ ≤ Cm * ChartScales.S m ^ 3 *
          (Ph * Ci * (chartNorm * (Pd * X)) + chartNorm * (P1 * Y)) :=
        mul_le_mul_of_nonneg_left (max_le
          (hD1.trans (le_add_of_nonneg_right
            (mul_nonneg hK (mul_nonneg (zero_le_one.trans hP1) hY0))))
          (hD2.trans (le_add_of_nonneg_left (mul_nonneg
            (mul_nonneg (zero_le_one.trans hPh) hCi)
            (mul_nonneg hK (mul_nonneg (zero_le_one.trans hPd) hX0))))))
          (mul_nonneg hCm (zero_le_one.trans hS1))
      _ = Cm * (ChartScales.S m ^ 3 *
          (Ph * Ci * (chartNorm * (Pd * X)) + chartNorm * (P1 * Y))) := mul_assoc _ _ _
      _ ≤ Cm * ((Ph * Ci * (chartNorm * Pd) + chartNorm * P1) * δ) :=
        mul_le_mul_of_nonneg_left hsum hCm
      _ = Cm * (Ph * Ci * (chartNorm * Pd) + chartNorm * P1) * δ := (mul_assoc _ _ _).symm
      _ ≤ Ktot * δ := mul_le_mul_of_nonneg_right hK3 hδ.le
      _ = μ := hδK
  have hc : c₀ / 2 ≤
      |SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x L)| := by
    have h := abs_sub_abs_le_abs_sub
      (SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x₀ L))
      (SelectedPrimary.spatialMask L (SelectedPrimaryCovariance.nativePoint n x L))
    rw [abs_sub_comm] at h
    linarith
  obtain ⟨hδx, hwx⟩ := hM₀ x hprofx
  exact ⟨t, r, (L, 0), k, ht1, hr, hnear, ResidualOscillation.goodPoint_of_native hn3 hx hL
    (half_pos hc₀) hc (hδx.trans ((le_max_right _ _).trans (le_max_left _ _))) (le_max_right _ _)
    (hwx.trans ((le_max_right _ _).trans (le_max_left _ _))) k hv hdv
    (hsolve n hr 0 0 hrd ht_def)⟩

/-- **The graph point of a physical point is a good point in every large band.** There are
`M > 0` and `N` such that for every band `n ≥ N` there are a time `t < 1`, a radius `r > 0`, a
label `l` and a lattice copy `k` for which the graph point of the physical point
`point t r 0 0` in band `n` is a good point with constant `M` (`ResidualOscillation.GoodPoint`).
This is `exists_goodPoint_graph_near` at the slow time `T₀ = 1`, without the statement on the
slow time.

Why it matters: it is the form that `NavierStokes.StageOscillation.exists_chart_oscillation_ge`
uses: one good point in every large band. -/
theorem exists_goodPoint_graph (B N0 : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (t r : ℝ) (l : Index B N0)
      (k : TorusInverse.Frequency), t < 1 ∧ 0 < r ∧
      ResidualOscillation.GoodPoint B N0 M n l
        (PhysicalMeanJetBounds.graph SelectedPrimary.h n (commonGap n) (point t r 0 0)) k := by
  obtain ⟨M, hM, h⟩ := exists_goodPoint_graph_near B N0
  obtain ⟨N, hN⟩ := h 1 ⟨by norm_num, by norm_num⟩ 1 one_pos
  refine ⟨M, hM, N, fun n hn ↦ ?_⟩
  obtain ⟨t, r, l, k, ht, hr, -, hg⟩ := hN n hn
  exact ⟨t, r, l, k, ht, hr, hg⟩

end NavierStokes.PhysicalOscillation
