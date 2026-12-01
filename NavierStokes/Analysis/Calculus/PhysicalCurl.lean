/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Core.Calculus.SpatialCurl
import NavierStokes.ProblemStatement
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# The physical Euclidean curl

The curl of a velocity field in space at fixed time, on the Euclidean space
of `ProblemStatement`: `spatialCurl A (t, x)` is `Core.SpatialCurl.curl` of the
slice `A (t, ·)` at `x`. The divergence of a spatial curl vanishes on every C²
slice, which gives the exact incompressibility of the curl potentials in (5.27)
and (7.38).
-/

noncomputable section

namespace NavierStokes.SpatialCurl

open ProblemStatement Set Filter
open scoped BigOperators ContDiff Topology

open Core.SpatialCurl (curl curlLinear divergence_curl curl_periodic)

/-- Curl taken only in space, with the physical time held fixed. -/
def spatialCurl (A : VelocityField) : VelocityField :=
  fun z ↦ curl (fun y ↦ A (z.1, y)) z.2

/-- The divergence of a spatial curl vanishes on every C² spatial
slice, including the time-zero slice when its spatial regularity is given. -/
theorem spatialDivergence_spatialCurl (A : VelocityField) (t : ℝ) (x : ℝ^3)
    (hA : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ A (t, y)) x) :
    spatialDivergence (spatialCurl A) t x = 0 := by
  change (∑ i : Fin 3,
    (fderiv ℝ (curl (fun y : ℝ^3 ↦ A (t, y))) x (coordinateVector i)) i) = 0
  exact divergence_curl hA

/-- The spatial curl loses one derivative of space-time regularity. -/
theorem contDiffAt_spatialCurl {A : VelocityField} {z : SpaceTime} {m n : WithTop ℕ∞}
    (hA : ContDiffAt ℝ n A z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (spatialCurl A) z := by
  have hp : ContDiffAt ℝ n (fun p : SpaceTime × ℝ^3 ↦ A (p.1.1, p.2)) (z, z.2) :=
    hA.comp (z, z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd : ContDiffAt ℝ m
      (fun w : SpaceTime ↦ fderiv ℝ (fun y : ℝ^3 ↦ A (w.1, y)) w.2) z :=
    hp.fderiv contDiffAt_snd hmn
  exact curlLinear.contDiff.comp_contDiffAt z hd

/-- Relative spacetime regularity suffices even at the endpoint of a time
interval, since the spatial derivative is taken on all of space. -/
theorem contDiffOn_spatialCurl {A : VelocityField} {times : Set ℝ}
    {m n : WithTop ℕ∞} (hA : ContDiffOn ℝ n A (times ×ˢ (univ : Set ℝ^3)))
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (spatialCurl A) (times ×ˢ (univ : Set ℝ^3)) := by
  intro z hz
  have hp : ContDiffWithinAt ℝ n
      (fun p : SpaceTime × ℝ^3 ↦ A (p.1.1, p.2))
      ((times ×ˢ (univ : Set ℝ^3)) ×ˢ (univ : Set ℝ^3)) (z, z.2) := by
    apply (hA z hz).comp (z, z.2)
      (contDiff_fst.fst.prodMk contDiff_snd).contDiffWithinAt
    intro p hp
    exact ⟨hp.1.1, mem_univ _⟩
  have hd : ContDiffWithinAt ℝ m
      (fun w : SpaceTime ↦ fderivWithin ℝ (fun y : ℝ^3 ↦ A (w.1, y)) univ w.2)
      (times ×ˢ (univ : Set ℝ^3)) z :=
    hp.fderivWithin contDiffWithinAt_snd uniqueDiffOn_univ hmn hz (by simp)
  have hd' : ContDiffWithinAt ℝ m
      (fun w : SpaceTime ↦ fderiv ℝ (fun y : ℝ^3 ↦ A (w.1, y)) w.2)
      (times ×ˢ (univ : Set ℝ^3)) z := by
    simpa only [fderivWithin_univ] using hd
  exact hd'.continuousLinearMap_comp curlLinear

/-- On a C² space-time domain the spatial curl is divergence-free at every time. -/
theorem spatialDivergence_spatialCurl_on {A : VelocityField} {times : Set ℝ}
    (hA : ContDiffOn ℝ 2 A (times ×ˢ (univ : Set ℝ^3)))
    {t : ℝ} (ht : t ∈ times) (x : ℝ^3) :
    spatialDivergence (spatialCurl A) t x = 0 :=
  spatialDivergence_spatialCurl A t x (hA.contDiff_prodMk_right ht).contDiffAt

/-- The spatial curl of a unit-periodic field is unit-periodic. -/
theorem spatialCurl_periodic {A : VelocityField} {times : Set ℝ}
    (hA : UnitSpatialPeriodsOn times A) : UnitSpatialPeriodsOn times (spatialCurl A) := by
  intro t ht x i
  exact curl_periodic (fun y ↦ hA t ht y i) x

/-- Eventually equal fields have the same spatial curl at the point. -/
theorem spatialCurl_eq_of_eventuallyEq {A B : VelocityField} {z : SpaceTime}
    (h : A =ᶠ[𝓝 z] B) : spatialCurl A z = spatialCurl B z := by
  apply Core.SpatialCurl.curl_eq_of_eventuallyEq
  exact h.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt

/-- Eventually equal fields have eventually equal spatial curls. -/
theorem spatialCurl_eventuallyEq {A B : VelocityField} {z : SpaceTime}
    (h : A =ᶠ[𝓝 z] B) : spatialCurl A =ᶠ[𝓝 z] spatialCurl B :=
  h.eventuallyEq_nhds.mono fun _ hz ↦ spatialCurl_eq_of_eventuallyEq hz

end NavierStokes.SpatialCurl
