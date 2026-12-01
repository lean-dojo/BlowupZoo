/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.ForceCurl.Truncated
import Questions.NavierStokes

/-!
# How the statements of this folder relate to each other

## Motivation

Questions `force` and `truncation` (Hou's second and fourth questions; thought experiments
`no-force`, `truncate-cycles`): how do the answers of this folder depend on each other? Some of
its statements have lower bounds for the curl in the bands as hypothesis or conclusion. Others
ask that the curl is not zero at a point of every backward cylinder below the singular point.
Others are the case of a general statement for one pressure. This module proves the links
between them, so that the relations are checked and not only described.

## The idea

The points of the bands tend to the singular point, so they enter every backward parabolic
cylinder below it. So a field whose curl in space is bounded below at a point of every band,
from some band on, has nonzero curl at a point of every such cylinder. A field that vanishes on
an open set has zero curl there, so such a field is itself not zero at a point of every such
cylinder. With the first fact, the statement on local singularities for a force with lower
bounds in the bands is a case of the statement for a force whose curl is not zero in every
cylinder. With the second, the main theorem of the folder gives in Lean what its docstring
says in words: for no pressure does a force of the velocity vanish on a backward cylinder
below the singular point. Last, the force of a cut flow is by definition the residual of the
cut velocity with the cut pressure, so the bound for that force is the case of one pressure of
the bound for every pressure.

## Main results

* **general lemma** `NavierStokes.ForceCurl.exists_curl_ne_zero_of_curlLowerAt`: for every field `g`
  and `ν > 0`, if `CurlLowerAt ν g C n` holds in every band from some band on, then every backward
  parabolic cylinder below `(1, 0)` has a point where the spatial curl of `g` is not zero.
* **general lemma** `NavierStokes.ForceCurl.exists_ne_zero_of_curlLowerAt`: under the same
  hypothesis, every backward parabolic cylinder below `(1, 0)` has a point where `g` is not zero.
* **family** `NavierStokes.ForceCurl.exists_force_ne_zero_of_gaps`: for every schedule with `Flow`,
  one ratio `γ > 2` and scales above thresholds that this statement asserts, every `ν > 0` and
  EVERY pressure `p'`, force `f'` and set `K'` that give the rescaled named velocity the
  properties of Theorem 1.1 at viscosity `ν`, every backward parabolic cylinder below `(1, 0)`
  has a point where the spatial curl of `f'` is not zero and a point where `f'` is not zero.
* **all** `recovers NavierStokes.ForceCurl.not_localSingularity_of_curlLowerAt`: the statement
  of that theorem is proved again from
  `NavierStokes.ForceCurl.not_localSingularity_of_curl_ne_zero` (the command `recovers` of
  `Questions.Answers` adds no declaration and records the link).
* **family** an `example` checks that the statement of
  `NavierStokes.ForceCurl.exists_curl_ge_truncated` is the case of the cut pressure of
  `NavierStokes.ForceCurl.exists_curl_ge_truncated_pressure`. It is no second proof: that
  theorem rests on `exists_curl_ge_truncated`.

## Relations

* `exists_curl_ne_zero_of_curlLowerAt` turns the hypothesis of
  `NavierStokes.ForceCurl.not_localSingularity_of_curlLowerAt` (lower bounds in the bands) into
  the hypothesis of `NavierStokes.ForceCurl.not_localSingularity_of_curl_ne_zero` (nonzero curl
  in every cylinder). So the first statement is a case of the second, and `recovers` proves it
  in this way. In `NavierStokes.ForceCurl.Viscosity` the first statement has its own
  proof, through `NavierStokes.ForceCurl.exists_residual_ne_zero_of_residual_curlLowerAt`.
* `exists_force_ne_zero_of_gaps` is a corollary of the lower bound in the bands of
  `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps` and of `exists_ne_zero_of_curlLowerAt`.
  The older statement that the force is not zero near the singular point
  (`NavierStokesR3.QuantitativeProperties.force_lowerOnBands`) is for the pressure of the
  construction and has a lower bound for the norm of the force. Here the pressure is arbitrary
  and the conclusion is that the force is not zero at a point, with no bound for its norm.
* `NavierStokes.ForceCurl.exists_curl_ge_truncated_viscosity` is proved from
  `NavierStokes.ForceCurl.exists_curl_ge_truncated`. The `example` checks the other
  direction: the statement of `exists_curl_ge_truncated` is the case of the cut pressure of
  `NavierStokes.ForceCurl.exists_curl_ge_truncated_pressure`, which is the case `ν = 1` of
  `exists_curl_ge_truncated_viscosity`.
* The other relations of the folder are proofs already. The lower bounds form one chain:
  `NavierStokes.ForceCurl.exists_goodPoint_curl_oscillation_ge` is used by
  `NavierStokes.ForceCurl.exists_curl_ge_near`, which is used by
  `NavierStokes.ForceCurl.exists_curl_ge_of_gaps` and
  `NavierStokes.ForceCurl.exists_curl_ge_truncated`. The first of these two is used by
  `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`, of which
  `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps_one`,
  `NavierStokes.ForceCurl.exists_flow_curl` and
  `NavierStokes.ForceCurl.selected_exists_flow_curl` are corollaries.
  `NavierStokes.ForceCurl.spatialCurl_eq_of_candidate` is a corollary of
  `NavierStokes.ForceCurl.spatialCurl_residual_congr`.

No module of the folder imports this one.

## What stays open

The theorems of this module add no estimate, and the `recovers` and the `example` restate
earlier results on purpose. No theorem relates the lower bound for the curl to the older
oscillation of the radial component of the force
(`NavierStokes.GappedFlow.exists_oscillation_of_gaps`): the stage thresholds of the two
statements come from two existence statements and need not agree, so neither statement is shown
to be a case of the other. For a pressure other than that of the construction no lower bound for
the norm of the force at a point is proved here, only that the force is not zero at a point of
every backward cylinder below the singular point.
-/

noncomputable section

namespace NavierStokes.ForceCurl

open Set Filter ProblemStatement CorrectionInitialization
open GappedFlow (Flow Schedule)
open NavierStokesR3.ViscosityScaling (scaledVelocity)
open scoped Topology

/-! ## From the bands to the backward cylinders -/

/-- **Lower bounds for the curl in the bands give nonzero curl in every backward cylinder.**
Let `ν > 0` and let `CurlLowerAt ν g C n` hold for every band `n ≥ n₁`. Then the backward
parabolic cylinder of every radius `ρ > 0` below the singular point `(1, 0)` has a point where
the spatial curl of `g` is not zero. The lower bounds are a hypothesis.

Why it matters: this is the step from the bounds in the bands to the hypothesis of
`not_localSingularity_of_curl_ne_zero` and of
`exists_residual_ne_zero_of_residual_curl_ne_zero`.
Proof idea: the points of the bounds enter every cylinder below `(1, 0)`
(`CurlLowerAt.frequently`, `exists_mem_cylinder_of_band`), and the bound `exp (-C l²)` is
positive. -/
theorem exists_curl_ne_zero_of_curlLowerAt {g : VelocityField} {ν C : ℝ} {n₁ : ℕ} (hν : 0 < ν)
    (h : ∀ n : ℕ, n₁ ≤ n → CurlLowerAt ν g C n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) ρ,
      SpatialCurl.spatialCurl g w ≠ 0 := by
  obtain ⟨l, w, hw, hb⟩ := exists_mem_cylinder_of_band
    (P := fun l w ↦ Real.exp (-C * (l : ℝ) ^ 2) ≤ ‖SpatialCurl.spatialCurl g w‖)
    SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half
    (mul_nonneg hν.le (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le)
    (CurlLowerAt.frequently hν h) hρ
  exact ⟨w, hw, norm_pos_iff.1 ((Real.exp_pos _).trans_le hb)⟩

/-- **A field with lower bounds for its curl in the bands vanishes on no backward cylinder.**
Let `ν > 0` and let `CurlLowerAt ν g C n` hold for every band `n ≥ n₁`. Then the backward
parabolic cylinder of every radius `ρ > 0` below the singular point `(1, 0)` has a point where
`g` is not zero. No regularity of `g` is asked. The lower bounds are a hypothesis.

Why it matters: for a force, it says that the force is present on every backward cylinder
below the singular point.
Proof idea: the cylinder is open. If `g` vanished on it, its spatial curl would vanish at
every point of it, against `exists_curl_ne_zero_of_curlLowerAt`. -/
theorem exists_ne_zero_of_curlLowerAt {g : VelocityField} {ν C : ℝ} {n₁ : ℕ} (hν : 0 < ν)
    (h : ∀ n : ℕ, n₁ ≤ n → CurlLowerAt ν g C n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) ρ, g w ≠ 0 := by
  obtain ⟨w, hw, hw0⟩ := exists_curl_ne_zero_of_curlLowerAt hν h hρ
  by_contra hcon
  have hzero : ∀ y ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) ρ, g y = 0 :=
    fun y hy ↦ by_contra fun hne ↦ hcon ⟨y, hy, hne⟩
  -- near the point with nonzero curl the field is zero, so its curl there is zero
  have h0 : g =ᶠ[𝓝 w] fun _ ↦ 0 := eventuallyEq_of_mem
    ((NavierStokesR3.Reduction.isOpen_cylinder _ ρ).mem_nhds hw) fun y hy ↦ hzero y hy
  apply hw0
  rw [SpatialCurl.spatialCurl_eq_of_eventuallyEq h0]
  exact Core.SpatialCurl.curl_zero _

/-- The statement of `not_localSingularity_of_curlLowerAt`, proved as a case of
`not_localSingularity_of_curl_ne_zero`: for a flow `(u, p, f)` with the properties of
Theorem 1.1 at a viscosity `ν > 0`, lower bounds for the curl of `f` in every band from some
band on give a point with nonzero curl in every backward cylinder below `(1, 0)`
(`exists_curl_ne_zero_of_curlLowerAt`), which is the hypothesis of that statement. -/
recovers not_localSingularity_of_curlLowerAt := fun hν _ _ _ _ hc _ _ h q r ↦
  not_localSingularity_of_curl_ne_zero hc
    (fun _ hρ ↦ exists_curl_ne_zero_of_curlLowerAt hν h hρ) q r

/-! ## Schedules with gaps: the force of every pressure -/

/-- **Schedules with gaps: for no pressure does the force vanish on a backward cylinder below
the singular point.** Above the geometric threshold, for every ratio `γ > 2` there are
thresholds `N J` with the following property. Let `a` be a schedule with `Flow B N0 hN a f` for
some force `f`, `2^(N J) ≤ a_J` and `γ a_J ≤ a_(J+1)` for every stage `J`, and let `ν > 0`. For
EVERY pressure `p'`, force `f'` and set `K'` that give the rescaled named velocity
`scaledVelocity ν (StageWindow.velocity B N0 hN a)` the properties of Theorem 1.1 at viscosity
`ν`, and every radius `ρ > 0`, the backward parabolic cylinder of radius `ρ` below `(1, 0)` has
a point where the spatial curl of `f'` is not zero, and a point where `f'` is not zero. The
thresholds are asserted by this statement (the proof takes those of
`exists_not_gevreyAt_of_gaps`). The gap hypotheses have not been established for the schedule
selected by `NavierStokesR3.breakdown`, and no lower bound for the norm of `f'` is stated.

Why it matters: the docstring of `exists_not_gevreyAt_of_gaps` says in words that no
admissible force vanishes on a backward cylinder below the singular point. This is that
statement in Lean, for every radius.
Proof idea: the lower bounds for the curl of `f'` in the bands, from
`exists_not_gevreyAt_of_gaps`, with `exists_curl_ne_zero_of_curlLowerAt` and
`exists_ne_zero_of_curlLowerAt`. -/
@[answers force : family]
theorem exists_force_ne_zero_of_gaps (B N0 : ℕ)
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∀ γ : ℝ, 2 < γ → ∃ N : ℕ → ℕ, ∀ (a : ℕ → ℕ) (f : VelocityField),
      Flow B N0 hN a f → (∀ J, 2 ^ N J ≤ a J) → (∀ J, γ * (a J : ℝ) ≤ a (J + 1)) →
      ∀ ν : ℝ, 0 < ν → ∀ (p' : PressureField) (f' : VelocityField) (K' : Set ℝ^3),
        NavierStokesR3.ProblemStatement.CandidateProperties ν
          (scaledVelocity ν (StageWindow.velocity B N0 hN a)) p' f' K' →
        ∀ ρ : ℝ, 0 < ρ →
          (∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) ρ,
            SpatialCurl.spatialCurl f' w ≠ 0) ∧
          ∃ w ∈ NavierStokesR3.Reduction.cylinder ((1 : ℝ), (0 : ℝ^3)) ρ, f' w ≠ 0 := by
  obtain ⟨C, -, hall⟩ := exists_not_gevreyAt_of_gaps B N0 hN
  intro γ hγ
  obtain ⟨N, h⟩ := hall γ hγ
  refine ⟨N, fun a f F hbig hgap ν hν p' f' K' hc ρ hρ ↦ ?_⟩
  -- the lower bound in every band `n ≥ 3 a₀`
  have hbands : ∀ n : ℕ, 3 * a 0 ≤ n → CurlLowerAt ν f' C n := fun n hn ↦
    ((h a f F hbig hgap ν hν).1 p' f' K' hc).1 n
      ((hn.trans_lt Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right one_lt_two n.lt_succ_self))
  exact ⟨exists_curl_ne_zero_of_curlLowerAt hν hbands hρ,
    exists_ne_zero_of_curlLowerAt hν hbands hρ⟩

/-! ## The cut sums: the force of the cut flow is the case of the cut pressure -/

/-- The statement of `exists_curl_ge_truncated`, proved as the case of the cut pressure of
`exists_curl_ge_truncated_pressure`: the force of the stage sum cut after `J` cycles is by
definition the Navier–Stokes residual, at viscosity one, of the cut velocity with the cut
pressure, and the spatial slices of the cut pressure at the times `0 < t < 1` are `C²`. This is
an `example` and not a `recovers`: `exists_curl_ge_truncated_pressure` rests on
`exists_curl_ge_truncated`. -/
example (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, ∃ N : ℕ, ∀ a : ℕ → ℕ, Schedule B N0 a → ∀ n : ℕ, N ≤ n →
      4 * a J ≤ 2 ^ n → CurlLowerAt 1 (TruncatedFlow.force B N0 hN a J) C n := by
  obtain ⟨C, hC, hall⟩ := exists_curl_ge_truncated_pressure B N0 hN
  refine ⟨C, hC, fun J ↦ ?_⟩
  obtain ⟨N, h⟩ := hall J
  exact ⟨N, fun a S n hn hlo ↦ h a S n hn hlo (TruncatedFlow.pressure B N0 hN a J)
    fun _ ht ↦ contDiff_slice_of_contDiffOn (TruncatedFlow.pressure_contDiffOn hN S J) ht⟩

end NavierStokes.ForceCurl
