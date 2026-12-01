/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.ForceCurl.Physical
import NavierStokes.Quantitative.GappedFlow
import Questions.NavierStokes

/-!
# The curl of the force of a flow with gaps: the lower bound in the bands

## Motivation

Questions `force` and `analytic` (Hou's second and third questions; thought experiments
`no-force`, `analytic-force`): near the singular point, is the force of the construction
needed in every band of scales, and how small can its curl be there? This module answers for
the force of the construction itself, at viscosity one, when the schedule of cutoff scales has
gaps: every band beyond the first cutoff has a point before the singular time where the curl in
space of the force has norm at least `Q_n^(-(2 + 2h)) exp (-C n²)`.
`NavierStokes.ForceCurl.Viscosity` carries the bound to every pressure and to every viscosity,
and derives from it that the force is of no Gevrey class and not real-analytic at the singular
point.

## The idea

The construction sums its stages with cutoffs. The cutoff of stage `j` is one where
`a_j q < 1/2` and zero where `a_j q > 1`, with `q` the similarity scale and `a_j` the cutoff
scales of the schedule. So between two consecutive cutoffs, where `a_J q < 1/2` and
`1 < a_(J+1) q`, the stages up to `J` are present and the later ones are absent, and the force
is the Navier–Stokes residual of the uncut stage-`J` field. The curl of that residual is
bounded below at a point of every large band, near any prescribed slow time. A schedule has
gaps when one `γ > 2` has `γ a_J ≤ a_(J+1)` for every stage and every scale lies above a
threshold of its stage. Then every band beyond the first cutoff has an interval of slow times
between two cutoffs, a point of a fixed geometric grid of slow times lies well inside it, and
the thresholds are those of the grid points. So the band has a point where the force is the
residual of one stage and its curl is bounded below.

In Lean the velocity is named: for a schedule `a`, `StageWindow.velocity B N0 hN a` is the
compact velocity of Proposition 10.1 for the stages of the construction with budget `B` and
threshold `N0`, summed with the cutoffs of `a`. The gap hypotheses are those of
`NavierStokes.GappedFlow`, and the bound for the stages is `exists_curl_ge_near`. The lower
bound in a band is the predicate `CurlLowerAt ν g C n`, stated at a viscosity `ν`: the rescaling
(10.22) to the viscosity `ν` dilates space by `√ν`. This module has it for the force of the
construction at `ν = 1`.

## Main results

* **definition** `NavierStokes.ForceCurl.CurlLowerAt`: `CurlLowerAt ν g C n` says that band `n`
  has a point of the plane `z = 0` with `0 < t < 1` where
  `exp (-C n²) ≤ Q_n^(2 + 2h) ‖curl g‖`, the curl taken in space; the point is at the scale of
  the band after the dilation of space by `√ν` (the profile radius of `r / √ν` lies between the
  two edge radii). No power of `ν` multiplies the bound.
* **family** `NavierStokes.ForceCurl.exists_curl_ge_of_gaps`: above the geometric threshold
  there is `C ≥ 1` such that for every ratio `γ > 2` there are thresholds `N J` with: for every
  schedule `a` and every force `f` with `Flow B N0 hN a f` (the fields of `a` have the
  properties of Theorem 1.1 at viscosity one with `f`, and `f` is flat at `(1, 0)`), if
  `2^(N J) ≤ a_J` and `γ a_J ≤ a_(J+1)` for every stage `J`, then `CurlLowerAt 1 f C n` in every
  band `n` with `3 a₀ < 2^(n+1)`.
* **family** `NavierStokes.ForceCurl.spatialCurl_eq_residual`: for every schedule `a` and every
  force `f` with `Flow B N0 hN a f`, at the points of the plane `z = 0` with `3/4 < t < 1`,
  `r² < 1/32`, `a_J (1 - t) < 1/2` and `1 < a_(J+1) (1 - t)` (between two cutoffs), the spatial
  curl of `f` is the spatial curl of the residual of the uncut stage-`J` field. No gap of the
  schedule is asked.
* **general lemma** `NavierStokes.ForceCurl.CurlLowerAt.congr`: for all fields, `CurlLowerAt`
  depends on the spatial curl of the field at the times `0 < t < 1` only.
* **general lemma** `NavierStokes.ForceCurl.CurlLowerAt.lowerAt`: for every field `g` and `ν > 0`,
  `CurlLowerAt ν g C n` gives the lower bound `GappedFlow.LowerAt 1 (ν X_b) C (curl g) n` of
  `NavierStokes.GappedFlow`: a point of the plane `z = 0` at the scale of band `n`, in the cone
  `r² / 2 ≤ ν X_b (1 - t)`, where `exp (-C n²) ≤ ‖curl g‖`.
* **general lemma** `NavierStokes.ForceCurl.CurlLowerAt.frequently`: for every field `g` and
  `ν > 0`, the lower bound in every band from some band on gives, for infinitely many `l`, a point
  with `t < 1`, similarity scale `q ≤ 2 Q_l` and `r² / 2 ≤ ν X_b q` where the curl has norm at least
  `exp (-C l²)`. This is the form that `not_gevreyAt_of_curl_band_lower` and
  `exists_mem_cylinder_of_band` of `NavierStokes.ForceCurl.Gauge` take; it is the only lemma of
  this kind and serves both.
* **general lemma** `NavierStokes.ForceCurl.CurlLowerAt.derivativeGrowth`: for every field `g` and
  `ν > 0`, if the spatial curl of `g` is flat at `(1, 0)` and smooth on a ball around it, and
  `CurlLowerAt ν g C n` holds in every band from some band on, then for every `A > C` with
  `A > 0` the derivatives of the curl grow on the ball as in `GappedFlow.DerivativeGrowth`:
  every bound for the derivative of order `m` is at least `m! C₀⁻ᵐ exp (κ m² - A / 4)` for all
  large `m`. This is a quantitative form of "the curl is of no Gevrey class".

## Relations

* `exists_curl_ge_of_gaps` is `NavierStokes.ForceCurl.exists_curl_ge_near` read between two
  cutoffs (`spatialCurl_eq_residual`, from `NavierStokes.GappedFlow.Flow.window`). Its
  hypotheses are those of `NavierStokes.GappedFlow.exists_oscillation_of_gaps`, which has the
  oscillation in the angle of the radial component of the force. The estimate here is the same
  one derivative up. The radial component changes with the pressure; the curl does not.
* `CurlLowerAt.lowerAt` is the bridge to the predicate `NavierStokes.GappedFlow.LowerAt`, and
  `CurlLowerAt.derivativeGrowth` is `NavierStokes.GappedFlow.exists_le_iteratedFDeriv_bound`
  for the curl.
* Used later: `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` uses
  `exists_curl_ge_of_gaps` and the lemmas on `CurlLowerAt`, and has the bound for every
  pressure, force and compact set of the velocity, at every viscosity for the rescaled
  velocity. There the pressure is arbitrary because the curl of the force at the times
  `0 < t < 1` is fixed by the velocity (`NavierStokes.ForceCurl.spatialCurl_eq_of_candidate`).
  `NavierStokes.ForceCurl.CurlLowerAt.at_viscosity` carries the predicate to every viscosity,
  and `NavierStokes.ForceCurl.exists_curl_ge_truncated` has it for the cut sums of every
  schedule. `NavierStokes.AnalyticForce.not_analyticAt_of_gaps` uses `CurlLowerAt.frequently`.

## What stays open

This file is about one force: a force `f` with `Flow B N0 hN a f`, which gives the fields of the
construction (the named velocity with the pressure of the construction) the properties of
Theorem 1.1 at viscosity one. Nothing is said here about another pressure or another viscosity;
that is `NavierStokes.ForceCurl.Viscosity`. The schedule satisfies gap hypotheses: one `γ > 2`
with `γ a_J ≤ a_(J+1)` for every stage, and each scale above a threshold of its stage that
depends on `γ`. These hypotheses have not been established for the schedule selected by
`NavierStokesR3.breakdown`, so nothing is proved for its fields: its recorded bound
`2 a_J ≤ a_(J+1)` does not ensure an open interval between the cutoffs. Nothing is proved for a
schedule whose ratios are not bounded away from `2`, or for another construction.

The lower bound holds at one point of each band `n` with `3 a₀ < 2^(n+1)`, on the plane `z = 0`;
the bands with `2^(n+1) ≤ 3 a₀` are not covered, and the covered ones have `n > 5 × 10⁶⁹`
(`GappedFlow.Schedule.lt_band`). The number `exp (-C n²)` decays faster than every power of
`Q_n`, and `Q_n^(-(2 + 2h))` is the factor between the curl in the chart of band `n` and the curl
in space (`chartCurl_point`), not growth. The constant `C` and the thresholds come from
existence statements and are not evaluated.

## Implementation notes

The selection of a stage and a time in every band, `exists_time_of_gaps`, is the combinatorial
part of the proof of `GappedFlow.exists_oscillation_of_gaps`, stated for an arbitrary property
of a stage, a band and a time. It uses the lemmas `exists_grid_step`, `exists_grid_point` and
`exists_window_interval` of `NavierStokes.Quantitative.GappedFlow`. `CurlLowerAt.frequently`
takes its point on the plane `z = 0`, where the similarity scale is `1 - t` at every viscosity;
this is why the predicate, and not only its consequence for the Gevrey theorem, carries the
viscosity. The rescaling to a viscosity acts on the predicate, which keeps the plane and the
radius (`CurlLowerAt.at_viscosity` of `NavierStokes.ForceCurl.Viscosity`), and the sequence of
points is taken afterwards; so one sequence lemma, for every `ν > 0`, is enough.
`CurlLowerAt.lowerAt` is the bridge to the predicate `GappedFlow.LowerAt` of
`NavierStokes.GappedFlow`, which that file has for the force itself: `CurlLowerAt.frequently` is
its point with the similarity scale and the radial energy in place of `1 - t` and `r² / 2`, and
`CurlLowerAt.derivativeGrowth` is `GappedFlow.exists_le_iteratedFDeriv_bound` for the curl.
`CurlLowerAt` says more than `LowerAt` for the curl: it keeps `0 < t`, the lower edge radius and
the factor `Q_n^(-(2 + 2h))`. The supporting lemma `isOpen_plateau` says that the plateau of the
spatial cutoff is open; it makes the conditions of `spatialCurl_eq_residual` hold on a
neighbourhood of the point.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Lemma 5.4: the cutoff scales; Proposition 9.9 and (9.21): the sum of the stages;
  Proposition 10.1: the compact fields; (10.22): the rescaling to viscosity `ν`.
* P. Constantin, M. Ignatova, V. Vicol, *Regularity of asymptotically axisymmetric solutions to
  the 3D Navier–Stokes equations with analytic forcing*, arXiv:2609.20803.
* B. Ingimarson, I. Kukavica, Q. Xu, *Regularity of asymptotically axisymmetric Navier–Stokes
  flows with rotationally invariant curl of the force*, arXiv:2610.25531.
* D. Giménez, *A quasianalytic obstruction for flat forcing at the singular point of the OpenAI
  Navier–Stokes construction*, Zenodo, doi:10.5281/zenodo.22925482. Remark 5.3 states the
  criterion for Gevrey classes and leaves the lower bound open.
* D. Giménez, *Rotation invariance of the curl of the force replaces analyticity in the
  regularity theorem of Constantin, Ignatova and Vicol*, Zenodo, doi:10.5281/zenodo.23021281.
  Corollaries 3 and 4: on paper, under the two structural properties of Constantin, Ignatova
  and Vicol, the curl of the force vanishes on no cylinder at the singular point; no
  quantitative bound is given there. The lower bound of this file is quantitative, at a point of
  every band beyond the first cutoff, and does not use those properties. What is known and what
  is added is said in `NavierStokes.ForceCurl.Viscosity`.
-/

noncomputable section

namespace NavierStokes.ForceCurl

open Set Filter ProblemStatement CorrectionInitialization
open PhysicalOscillation (point)
open PhysicalResidualJetBounds (residual residualDegree)
open GappedFlow (Flow)
open scoped Topology ContDiff

open NavierStokes.GappedFlow (exists_grid_step exists_grid_point exists_window_interval)

variable {B N0 : ℕ} {hN : SelectedCarrierGeometry.geometricThreshold ≤ N0} {a : ℕ → ℕ}

/-! ## The curl of the force between two cutoffs -/

/-- The plateau of the spatial cutoff, the set `SpatialLocalization.plateau` on which the cutoff
of Proposition 10.1 is one, is open. -/
theorem isOpen_plateau : IsOpen SpatialLocalization.plateau :=
  (isOpen_lt (((AxisymmetricFields.projection 0).continuous.pow 2).add
    ((AxisymmetricFields.projection 1).continuous.pow 2)) continuous_const).inter
    (isOpen_lt (AxisymmetricFields.projection 2).continuous.abs continuous_const)

/-- **The curl of the force between two cutoffs.** At a point of the plane `z = 0` with
`3/4 < t < 1`, `r² < 1/32`, `a_J (1 - t) < 1/2` and `1 < a_(J+1) (1 - t)`, the spatial curl of the
force of the fields of the schedule `a` is the spatial curl of the Navier–Stokes residual of the
uncut stage-`J` field. The conditions are open, so the force is that residual on a neighbourhood
of the point (`GappedFlow.Flow.window`). Here `f` is a force with `Flow B N0 hN a f`: the fields
of `a` have the properties of Theorem 1.1 at viscosity one with `f`. No gap of the schedule is
asked; when `a_(J+1) = 2 a_J` no point satisfies the last two conditions.

Why it matters: between two cutoffs the force of the summed fields is the residual of one
uncut stage, so the lower bound for the curl of the stages (`exists_curl_ge_near`) is a lower
bound for the curl of the force.
Proof idea: the conditions are open, the force equals the residual on a neighbourhood of the
point, and the spatial curl at a point depends on the field near the point only. -/
theorem spatialCurl_eq_residual {f : VelocityField} (F : Flow B N0 hN a f) (J : ℕ) {t r : ℝ}
    (ht34 : 3 / 4 < t) (ht : t < 1) (hr2 : r ^ 2 < 1 / 32)
    (hlo : (a J : ℝ) * (1 - t) < 1 / 2) (hhi : 1 < (a (J + 1) : ℝ) * (1 - t)) (φ : ℝ) :
    SpatialCurl.spatialCurl f (point t r φ 0) =
      SpatialCurl.spatialCurl (residual (StageOscillation.velocity B N0 hN J)
        (StageOscillation.pressure B N0 hN J)) (point t r φ 0) := by
  have hq : ContinuousAt (PhysicalWaveSum.physicalQ SelectedPrimary.h) (point t r φ 0) :=
    (PhysicalWaveSum.physicalQ_smoothAt SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half ht).continuousAt
  have hqφ := StageWindow.physicalQ_point ht r φ
  have hlo' : (a J : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (point t r φ 0) < 1 / 2 := by
    rw [hqφ]
    exact hlo
  have hhi' :
      1 < (a (J + 1) : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (point t r φ 0) := by
    rw [hqφ]
    exact hhi
  -- the conditions of `Flow.window` hold near the point
  have h1 : ∀ᶠ w in 𝓝 (point t r φ 0),
      (a J : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h w < 1 / 2 :=
    (continuousAt_const.mul hq).eventually_lt continuousAt_const hlo'
  have h2 : ∀ᶠ w in 𝓝 (point t r φ 0),
      1 < (a (J + 1) : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h w :=
    continuousAt_const.eventually_lt (continuousAt_const.mul hq) hhi'
  have h3 : ∀ᶠ w : SpaceTime in 𝓝 (point t r φ 0), 3 / 4 < w.1 :=
    continuousAt_const.eventually_lt continuousAt_fst ht34
  have h4 : ∀ᶠ w : SpaceTime in 𝓝 (point t r φ 0), w.1 < 1 :=
    continuousAt_fst.eventually_lt continuousAt_const ht
  have h5 : ∀ᶠ w : SpaceTime in 𝓝 (point t r φ 0), w.2 ∈ SpatialLocalization.plateau :=
    continuousAt_snd (isOpen_plateau.mem_nhds (StageWindow.point_mem_plateau t hr2 φ))
  refine SpatialCurl.spatialCurl_eq_of_eventuallyEq ?_
  filter_upwards [h1, h2, h3, h4, h5] with w hw1 hw2 hw3 hw4 hw5
  exact F.window J hw3 hw4 hw5 hw1 hw2

/-! ## The lower bound in every band beyond the first cutoff -/

/-- The spatial curl of the field `g` is bounded below in band `n`, at viscosity `ν`: there are
a time `0 < t < 1`, a radius `r > 0` and an angle `θ` with
`exp (-C n²) ≤ Q_n^(2 + 2h) ‖curl g (t, r, θ, 0)‖`, at a point of the plane `z = 0` at the scale
of band `n` after the dilation of space by `√ν`: `(1 - t) / Q_n ∈ (1/2, 2)` and the profile
radius of `r / √ν` lies strictly between the two edge radii of the active annulus. Here
`2 + 2h = residualDegree h + 1/2`, with `h` the exponent of the profile of the construction, and
the curl is taken in space at fixed time. At `ν = 1` the radius is `r` itself. No power of `ν`
multiplies the bound: the rescaling (10.22) of a field to the viscosity `ν` does not change its
spatial curl at the dilated point (`spatialCurl_scaledVelocity`). The predicate is meant for
`ν > 0`. -/
def CurlLowerAt (ν : ℝ) (g : VelocityField) (C : ℝ) (n : ℕ) : Prop :=
  ∃ t r θ : ℝ, 0 < t ∧ t < 1 ∧ 0 < r ∧
    (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
    ChartScales.Q n ^ (-(1 / 2 : ℝ)) * (r / Real.sqrt ν) /
        Real.sqrt ((1 - t) / ChartScales.Q n) ∈
      Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
        (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
    Real.exp (-(C * (n : ℝ) ^ 2)) ≤
      ChartScales.Q n ^ (residualDegree SelectedPrimary.h + 1 / 2) *
        ‖SpatialCurl.spatialCurl g (point t r θ 0)‖

/-- **The lower bound depends on the curl before the singular time only.** If the spatial curl
of `g'` is the spatial curl of `g` at every point with `0 < t < 1`, then `CurlLowerAt ν g C n`
gives `CurlLowerAt ν g' C n`: the point of `CurlLowerAt` has `0 < t < 1`.

Why it matters: before the singular time the curl of the force is the same for every pressure
(`spatialCurl_eq_of_candidate`) and is the curl of the residual
(`spatialCurl_residual_of_candidate`). So the bound in a band passes from the force of the
construction to the force of every pressure, and between a force and a residual. -/
theorem CurlLowerAt.congr {g g' : VelocityField} {ν C : ℝ} {n : ℕ}
    (h : CurlLowerAt ν g C n) (heq : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ^3,
      SpatialCurl.spatialCurl g' (t, x) = SpatialCurl.spatialCurl g (t, x)) :
    CurlLowerAt ν g' C n := by
  obtain ⟨t, r, θ, ht0, ht, hr, hT, hρ, hb⟩ := h
  have he : SpatialCurl.spatialCurl g' (point t r θ 0) =
      SpatialCurl.spatialCurl g (point t r θ 0) := heq t ⟨ht0, ht⟩ _
  exact ⟨t, r, θ, ht0, ht, hr, hT, hρ, he ▸ hb⟩

/-- **From the predicate to the lower bound of `NavierStokes.GappedFlow`.** For `ν > 0`,
`CurlLowerAt ν g C n` gives `GappedFlow.LowerAt 1 (ν X_b) C (curl g) n`, with `X_b` the right end
of the active annulus: band `n` has a point of the plane `z = 0` with `t < 1` and `r > 0`, at the
scale of the band (`(1 - t) / Q_n ∈ (1/2, 2)`) and inside the cone `r² / 2 ≤ ν X_b (1 - t)`, where
`exp (-C n²) ≤ ‖curl g‖`. The point is the point of `CurlLowerAt`, so the plane and the radius
are kept; the cone is the upper edge radius of the predicate after the dilation by `√ν`. The
lower edge radius and `0 < t` are not kept, and the factor `Q_n^(-(2 + 2h)) ≥ 1` is dropped.
`LowerAt` is the hypothesis of the theorems of `NavierStokes.GappedFlow` on a flat field with a
lower bound in the bands; they apply to the spatial curl through this lemma. -/
theorem CurlLowerAt.lowerAt {g : VelocityField} {ν C : ℝ} {n : ℕ} (hν : 0 < ν)
    (h : CurlLowerAt ν g C n) :
    GappedFlow.LowerAt 1 (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal) C
      (SpatialCurl.spatialCurl g) n := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  obtain ⟨t, r, θ, -, ht, hr, hT, hρ, hb⟩ := h
  have hQpos := ChartScales.Q_pos n
  have hT0 : 0 < (1 - t) / ChartScales.Q n := lt_trans (by norm_num) hT.1
  -- the cone of the band, dilated by `√ν`
  have hcone : r ^ 2 / 2 ≤
      ν * NominalConeAssembly.activeRight SelectedPrimary.nominal * (1 - t) := by
    have h1 := StageWindow.sq_div_two_le_of_profileRadius (div_pos hr hs) hT0 hρ.2
    rw [div_pow, Real.sq_sqrt hν.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hν.le
    have h3 : ν * (r ^ 2 / ν / 2) = r ^ 2 / 2 := by field_simp
    linarith
  have hQ1 : ChartScales.Q n ^ (residualDegree SelectedPrimary.h + 1 / 2) ≤ 1 := by
    refine Real.rpow_le_one hQpos.le (ChartScales.Q_le_one _) ?_
    unfold PhysicalResidualJetBounds.residualDegree CoordinateAlgebra.A
    linarith
  refine ⟨t, r, θ, ht, hr, hT, hcone, ?_⟩
  rw [one_mul]
  exact hb.trans (mul_le_of_le_one_left (norm_nonneg _) hQ1)

/-- **From the bands to a sequence of points below the singular point.** For `ν > 0`, if
`CurlLowerAt ν g C n` holds for every band `n ≥ n₁`, then for infinitely many `l` there is a
point `w` with `t < 1`, similarity scale `q ≤ 2 Q_l` and `r² / 2 ≤ ν X_b q` (`X_b` the right end
of the active annulus) at which `exp (-C l²) ≤ ‖curl g w‖`. The point is the point of
`CurlLowerAt.lowerAt` for a band `l ≥ n₁`: it lies on the plane `z = 0`, where `q = 1 - t` and
the radial energy is `r² / 2`. The conclusion is the hypothesis of
`not_gevreyAt_of_curl_band_lower` and of `exists_mem_cylinder_of_band`, with the cone constant
`ν X_b`; these do not use the plane, which the conclusion does not repeat. -/
theorem CurlLowerAt.frequently {g : VelocityField} {ν C : ℝ} {n₁ : ℕ} (hν : 0 < ν)
    (h : ∀ n : ℕ, n₁ ≤ n → CurlLowerAt ν g C n) :
    ∃ᶠ l : ℕ in atTop, ∃ w : SpaceTime, w.1 < 1 ∧
      PhysicalWaveSum.physicalQ SelectedPrimary.h w ≤ 2 * ChartScales.Q l ∧
      AxisymmetricFields.radialEnergy w.2 ≤
        ν * NominalConeAssembly.activeRight SelectedPrimary.nominal *
          PhysicalWaveSum.physicalQ SelectedPrimary.h w ∧
      Real.exp (-C * (l : ℝ) ^ 2) ≤ ‖SpatialCurl.spatialCurl g w‖ := by
  refine frequently_atTop.2 fun L ↦ ?_
  obtain ⟨t, r, θ, ht, -, hT, hcone, hb⟩ := (h (max L n₁) (le_max_right _ _)).lowerAt hν
  refine ⟨max L n₁, le_max_left _ _, point t r θ 0, ht, ?_, ?_, ?_⟩
  · rw [StageWindow.physicalQ_point ht]
    linarith [(div_lt_iff₀ (ChartScales.Q_pos (max L n₁))).1 hT.2]
  · rw [StageWindow.physicalQ_point ht, StageWindow.radialEnergy_point]
    exact hcone
  · rwa [one_mul, ← neg_mul] at hb

/-- **Growth of the derivatives of the curl.** Let `ν > 0`, and let `g` be a field on space-time
whose spatial curl is flat at the singular point `(1, 0)` and smooth on the ball of radius
`ρ > 0` around it, in the norm of `ℝ × ℝ³` (the curl of a field that is smooth on the ball is
smooth there, `SpatialCurl.contDiffAt_spatialCurl`). If `CurlLowerAt ν g C n` holds in EVERY band
`n ≥ n₁`, then for every `A > 0` with `C < A` the derivatives of the spatial curl of `g` grow on
the ball as in `GappedFlow.DerivativeGrowth (curl g) (ν X_b) A ρ`: there is an order `m₀` such
that for every `m ≥ m₀`, every bound `B` for the derivative of order `m` of the curl in `(t, x)`
on the ball satisfies `m! C₀⁻ᵐ exp (κ m² - A / 4) ≤ B`, with `C₀ = √(2 ν X_b + 1) 2^(1/2 - h)`
and `κ = ((1/2 - h) log 2)² / (4 A)`; `X_b` is the right end of the active annulus and `h` the
exponent of the profile of the construction. This is a quantitative form of "the curl is of no
Gevrey class near `(1, 0)`": a bound `C Rᵐ (m!)ˢ` of a Gevrey class grows more slowly, for every
`s`. It is `GappedFlow.exists_le_iteratedFDeriv_bound` for the curl, through
`CurlLowerAt.lowerAt`. The order `m₀` depends on `ρ`, `A`, `n₁` and the field and is not
evaluated; a lower bound in infinitely many bands only would not give it. The lower bounds and
the flatness are hypotheses here. -/
theorem CurlLowerAt.derivativeGrowth {g : VelocityField} {ν C A ρ : ℝ} {n₁ : ℕ} (hν : 0 < ν)
    (hflat : FlatAt (SpatialCurl.spatialCurl g) ((1 : ℝ), (0 : ℝ^3)))
    (h : ∀ n : ℕ, n₁ ≤ n → CurlLowerAt ν g C n) (hA : 0 < A) (hCA : C < A) (hρ : 0 < ρ)
    (hg : ContDiffOn ℝ ∞ (SpatialCurl.spatialCurl g) (Metric.ball ((1 : ℝ), (0 : ℝ^3)) ρ)) :
    GappedFlow.DerivativeGrowth (SpatialCurl.spatialCurl g)
      (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal) A ρ :=
  GappedFlow.exists_le_iteratedFDeriv_bound hflat
    (mul_nonneg hν.le (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le)
    one_pos hA hCA (fun n hn ↦ (h n hn).lowerAt hν) hρ hg

/-- **A stage and a time between two cutoffs, in every band beyond the first cutoff.** Let
`P J n t` be a property of a stage `J`, a band `n` and a time `t` such that for every slow time
`T₀ ∈ (1/2, 2)`, every `μ > 0` and every stage `J`, every band `n` from some band on has a time
`t` with `|(1 - t) / Q_n - T₀| ≤ μ` and `P J n t`. Then for every ratio `γ > 2` there are
thresholds `N J`, one for each stage, such that for every strictly increasing schedule `a` with
`a₀ > 0`, `2^(N J) ≤ a_J` and `γ a_J ≤ a_(J+1)`, every band `n` with `3 a₀ < 2^(n+1)` has a stage
`J` and a time `t` with `a_J (1 - t) < 1/2`, `1 < a_(J+1) (1 - t)` and `P J n t`. The band has an
interval of slow times between two cutoffs, a point of a geometric grid of slow times lies well
inside it, and the thresholds are those of the points of the grid. -/
private theorem exists_time_of_gaps {P : ℕ → ℕ → ℝ → Prop}
    (hall : ∀ T₀ ∈ Ioo (1 / 2 : ℝ) 2, ∀ μ : ℝ, 0 < μ → ∀ J : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ t : ℝ, |(1 - t) / ChartScales.Q n - T₀| ≤ μ ∧ P J n t)
    {γ : ℝ} (hγ : 2 < γ) :
    ∃ N : ℕ → ℕ, ∀ a : ℕ → ℕ, StrictMono a → 0 < a 0 → (∀ J, 2 ^ N J ≤ a J) →
      (∀ J, γ * (a J : ℝ) ≤ a (J + 1)) → ∀ n : ℕ, 3 * a 0 < 2 ^ (n + 1) →
      ∃ (J : ℕ) (t : ℝ), (a J : ℝ) * (1 - t) < 1 / 2 ∧ 1 < (a (J + 1) : ℝ) * (1 - t) ∧
        P J n t := by
  -- a geometric grid of slow times, and the thresholds of its points
  obtain ⟨ε, hε, hε3, hε4⟩ := exists_grid_step hγ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 ≤ (1 + ε) ^ m :=
    (pow_unbounded_of_one_lt 4 (by linarith : (1 : ℝ) < 1 + ε)).imp fun _ h ↦ h.le
  have hgrid : ∀ i J : ℕ, ∃ N : ℕ, 1 / 2 * (1 + ε) ^ i ∈ Ioo (1 / 2 : ℝ) 2 → ∀ n : ℕ, N ≤ n →
      ∃ t : ℝ, |(1 - t) / ChartScales.Q n - 1 / 2 * (1 + ε) ^ i| ≤ ε / 4 ∧ P J n t := by
    intro i J
    by_cases h : 1 / 2 * (1 + ε) ^ i ∈ Ioo (1 / 2 : ℝ) 2
    · obtain ⟨N, hN⟩ := hall _ h (ε / 4) (by positivity) J
      exact ⟨N, fun _ ↦ hN⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose Nc hNc using hgrid
  refine ⟨fun J ↦ (Finset.range (m + 1)).sup fun i ↦ Nc i J,
    fun a hmono hpos hbig hgap n h0 ↦ ?_⟩
  obtain ⟨J, lo, hi, hJ, hlo, hratio, hhi, hwin⟩ :=
    exists_window_interval hε3 hε4 hmono hpos hgap h0
  obtain ⟨i, him, hi1, hi2⟩ := exists_grid_point hε hlo hratio hhi hm
  have hTi : 1 / 2 * (1 + ε) ^ i ∈ Ioo (1 / 2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  -- the band lies beyond the thresholds of stage `J`
  have hthr : ((Finset.range (m + 1)).sup fun i ↦ Nc i J) ≤ n := by
    have h1 : 2 ^ ((Finset.range (m + 1)).sup fun i ↦ Nc i J) < 2 ^ (n + 1) := by
      have h2 : 2 ^ ((Finset.range (m + 1)).sup fun i ↦ Nc i J) ≤ a J := hbig J
      have h3 := pow_succ 2 n
      omega
    exact Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right one_lt_two).1 h1)
  have hni : Nc i J ≤ n :=
    (Finset.le_sup (f := fun i ↦ Nc i J) (Finset.mem_range.2 (Nat.lt_succ_of_le him))).trans hthr
  obtain ⟨t, hnear, hP⟩ := hNc i J hTi n hni
  obtain ⟨hnlo, hnhi⟩ := abs_le.1 hnear
  have hTe := GappedFlow.sub_mul_two_pow n t
  obtain ⟨hlo', hhi'⟩ := hwin (1 - t) (by rw [hTe]; linarith) (by rw [hTe]; linarith)
  exact ⟨J, t, hlo', hhi', hP⟩

/-- **The curl of the force of the construction in every band beyond the first cutoff.** Above
the geometric threshold there is a constant `C ≥ 1` such that for every ratio `γ > 2` there are
thresholds `N J`, one for each stage, with: for every schedule `a` and every force `f` with
`Flow B N0 hN a f`, if `2^(N J) ≤ a_J` and `γ a_J ≤ a_(J+1)` for every stage `J`, then
`CurlLowerAt 1 f C n` for every band `n` with `3 a₀ < 2^(n+1)`. The hypotheses have the form
of those of `GappedFlow.exists_oscillation_of_gaps`, with thresholds of their own.
`Flow B N0 hN a f` says that `a` is a schedule whose
fields have the properties of Theorem 1.1 at viscosity one with the force `f`, and that `f` is
flat at `(1, 0)`; the point of `CurlLowerAt` has `0 < t < 1`. The constant depends only on the
budget `B` and the threshold `N0`, the thresholds also on `γ`; none is evaluated. Nothing is
proved here under only the ratio bound `γ = 2`, and the gap hypotheses (the ratio `γ > 2` and the
thresholds) have not been established for the schedule selected by
`NavierStokesR3.breakdown`, so nothing is proved for its fields. This is a statement about the
force of the construction; every pressure and every viscosity are in
`NavierStokes.ForceCurl.Viscosity` (`exists_not_gevreyAt_of_gaps`).

Why it matters: `exists_not_gevreyAt_of_gaps` carries this bound to every pressure and to every
viscosity, and derives from it that the force is of no Gevrey class and not real-analytic at
the singular point, and that the velocity is not an unforced local singularity there.
Proof idea: a band beyond the first cutoff has a slow time between two cutoffs `a_J` and
`a_(J+1)`, taken from a fixed grid (`exists_time_of_gaps`). At the point of `exists_curl_ge_near`
with that slow time the force is the residual of stage `J` (`spatialCurl_eq_residual`), whose
curl is bounded below there. -/
@[answers force analytic : family]
theorem exists_curl_ge_of_gaps (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, 2 < γ → ∃ N : ℕ → ℕ, ∀ (a : ℕ → ℕ) (f : VelocityField),
      Flow B N0 hN a f → (∀ J, 2 ^ N J ≤ a J) → (∀ J, γ * (a J : ℝ) ≤ a (J + 1)) →
      ∀ n : ℕ, 3 * a 0 < 2 ^ (n + 1) → CurlLowerAt 1 f C n := by
  obtain ⟨N₁, hN₁⟩ := StageWindow.exists_band_neighbourhood
  obtain ⟨C, hC, hall⟩ := exists_curl_ge_near (B := B) hN
  refine ⟨C, hC, fun γ hγ ↦ ?_⟩
  -- the lower bound of every stage, in the bands that lie near the singular point
  have hall' : ∀ T₀ ∈ Ioo (1 / 2 : ℝ) 2, ∀ μ : ℝ, 0 < μ → ∀ J : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ t : ℝ, |(1 - t) / ChartScales.Q n - T₀| ≤ μ ∧ N₁ ≤ n ∧ ∃ r θ : ℝ, t < 1 ∧ 0 < r ∧
        (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
        ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r / Real.sqrt ((1 - t) / ChartScales.Q n) ∈
          Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
            (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
        Real.exp (-(C * (n : ℝ) ^ 2)) ≤
          ChartScales.Q n ^ (residualDegree SelectedPrimary.h + 1 / 2) *
            ‖SpatialCurl.spatialCurl (residual (StageOscillation.velocity B N0 hN J)
              (StageOscillation.pressure B N0 hN J)) (point t r θ 0)‖ := by
    intro T₀ hT₀ μ hμ J
    obtain ⟨N, hN'⟩ := hall T₀ hT₀ μ hμ J
    refine ⟨max N N₁, fun n hn ↦ ?_⟩
    obtain ⟨t, r, θ, ht, hr, hnear, hT, hρ, hb⟩ := hN' n ((le_max_left _ _).trans hn)
    exact ⟨t, hnear, (le_max_right _ _).trans hn, r, θ, ht, hr, hT, hρ, hb⟩
  -- in every band beyond the first cutoff: a stage `J` and a time between `a_J` and `a_(J+1)`
  obtain ⟨N, hsel⟩ := exists_time_of_gaps hall' hγ
  refine ⟨N, fun a f F hbig hgap n h0 ↦ ?_⟩
  obtain ⟨J, t, hlo, hhi, hnN, r, θ, ht, hr, hT, hρ, hb⟩ :=
    hsel a F.mono (F.pos 0) hbig hgap n h0
  -- the point is near the singular point, where the force is the residual of stage `J`
  obtain ⟨ht34, hr2⟩ := hN₁ n hnN t r ht hr hT hρ.2
  have hn1 : 1 ≤ n := (Nat.zero_le _).trans_lt (F.toSchedule.lt_band h0)
  refine ⟨t, r, θ, StageWindow.pos_of_mem_strip hn1 hT, ht, hr, hT, ?_, ?_⟩
  · rwa [Real.sqrt_one, div_one]
  · rw [spatialCurl_eq_residual F J ht34 ht hr2 hlo hhi θ]
    exact hb

end NavierStokes.ForceCurl
