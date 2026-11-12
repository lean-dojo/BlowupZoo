/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Analysis.Smooth.Cutoffs
import NavierStokes.Analysis.Extensions.DiagonalScale
import NavierStokes.Analysis.Calculus.PhysicalCurl
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.LocallyFinite

/-!
# Smooth solenoidal diagonal sums

The summation lemma (Lemma 5.4) sums cut potentials and takes the curl, so
the sum is divergence free. Here the sum is a `tsum` of cut potentials. At
each point where the scale `q` is positive, a whole tail vanishes on a common
neighborhood, so the sum equals a finite prefix locally. Continuity of `q`
gives local finiteness; smooth `q` and smooth potentials give smoothness.
The spatial curl of the sum is then smooth and divergence free.

## Main definitions

* `cutStage`, `potentialSum`, `partialPotential`: the cut stages, their sum and its prefixes.
* `velocitySum`: the spatial curl of the potential sum.

## Main results

* `eventually_zero_tail`: late cut stages vanish on a common neighborhood.
* `potentialSum_contDiffOn`: the potential sum is smooth where `q` is positive.
* `velocitySum_contDiffOn`: the velocity sum is smooth where `q` is positive.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 5.4, Step 2: the sum (5.34) is locally finite and its curl part is divergence
  free.
-/

noncomputable section

namespace NavierStokes.SolenoidalDiagonal

open Set Filter Function
open scoped Topology BigOperators ContDiff

section Topological

variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Cut the potential before applying any velocity derivative. -/
def cutStage (a : ℕ → ℝ) (q : X → ℝ) (A : ℕ → X → V) (j : ℕ) (x : X) : V :=
  SmoothCutoffs.scaledCutoff (a j) (q x) • A j x

/-- The sum `∑_j χ(a_j q) A_j` of the cut potentials. -/
def potentialSum (a : ℕ → ℝ) (q : X → ℝ) (A : ℕ → X → V) (x : X) : V :=
  ∑' j : ℕ, cutStage a q A j x

/-- The sum of the first `N` cut potentials. -/
def partialPotential (a : ℕ → ℝ) (q : X → ℝ) (A : ℕ → X → V)
    (N : ℕ) (x : X) : V :=
  ∑ j ∈ Finset.range N, cutStage a q A j x

/-- Where `q` is continuous and positive, all late cut stages vanish on a common neighborhood. -/
theorem eventually_zero_tail {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {q : X → ℝ} {x : X} (hq : ContinuousAt q x) (hqx : 0 < q x)
    (A : ℕ → X → V) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ j : ℕ, N ≤ j → cutStage a q A j y = 0 := by
  obtain ⟨N, hN⟩ := SmoothCutoffs.scaledCutoffs_zero_on_common_neighborhood a ha hqx
  refine ⟨N, ?_⟩
  filter_upwards [hq (lt_mem_nhds (half_lt_self hqx))] with y hy
  intro j hj
  simp only [cutStage, hN j hj (q y) hy, zero_smul]

/-- Local equality to a finite prefix establishes the meaning of the `tsum`.
The prefix length works for all derivative orders. -/
theorem potentialSum_eventuallyEq_partial {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {q : X → ℝ} {x : X} (hq : ContinuousAt q x) (hqx : 0 < q x)
    (A : ℕ → X → V) :
    ∃ N : ℕ, potentialSum a q A =ᶠ[𝓝 x] partialPotential a q A N := by
  obtain ⟨N, hN⟩ := eventually_zero_tail ha hq hqx A
  refine ⟨N, hN.mono ?_⟩
  intro y hy
  apply tsum_eq_sum
  intro j hj
  exact hy j (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj))

/-- The cut stages are summable at every point where `q` is continuous and positive. -/
theorem summable_cutStage {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {q : X → ℝ} {x : X} (hq : ContinuousAt q x) (hqx : 0 < q x)
    (A : ℕ → X → V) : Summable (fun j ↦ cutStage a q A j x) := by
  obtain ⟨N, hN⟩ := eventually_zero_tail ha hq hqx A
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro j hj
  exact hN.self_of_nhds j (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hj))

end Topological

section Smooth

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Each cut stage is smooth at a point where `q` and the potentials are. -/
theorem cutStage_contDiffAt {a : ℕ → ℝ} {q : E → ℝ} {A : ℕ → E → V}
    {x : E} (hq : ContDiffAt ℝ ∞ q x) (hA : ∀ j, ContDiffAt ℝ ∞ (A j) x)
    (j : ℕ) : ContDiffAt ℝ ∞ (cutStage a q A j) x :=
  ((SmoothCutoffs.scaledCutoff_contDiff (a j)).comp_contDiffAt x hq).smul (hA j)

/-- The potential sum is smooth where `q` is positive and `q` and the potentials are smooth. -/
theorem potentialSum_contDiffAt {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {q : E → ℝ} {A : ℕ → E → V} {x : E} (hqx : 0 < q x)
    (hq : ContDiffAt ℝ ∞ q x) (hA : ∀ j, ContDiffAt ℝ ∞ (A j) x) :
    ContDiffAt ℝ ∞ (potentialSum a q A) x := by
  obtain ⟨N, hN⟩ := potentialSum_eventuallyEq_partial ha hq.continuousAt hqx A
  have hpartial : ContDiffAt ℝ ∞ (partialPotential a q A N) x :=
    ContDiffAt.sum (fun j _ ↦ cutStage_contDiffAt hq hA j)
  exact hpartial.congr_of_eventuallyEq hN

/-- The potential sum is smooth on an open set where `q` is positive and smooth. -/
theorem potentialSum_contDiffOn {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {q : E → ℝ} {A : ℕ → E → V} {U : Set E} (hU : IsOpen U)
    (hqpos : ∀ x ∈ U, 0 < q x) (hq : ContDiffOn ℝ ∞ q U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) :
    ContDiffOn ℝ ∞ (potentialSum a q A) U := by
  intro x hx
  exact (potentialSum_contDiffAt ha (hqpos x hx) (hq.contDiffAt (hU.mem_nhds hx))
    (fun j ↦ (hA j).contDiffAt (hU.mem_nhds hx))).contDiffWithinAt

end Smooth

section Spatial

open ProblemStatement

/-- The constructed velocity is the spatial curl of the summed
potential, with time held fixed by `SpatialCurl.spatialCurl`. -/
def velocitySum (a : ℕ → ℝ) (q : SpaceTime → ℝ) (A : ℕ → VelocityField) :
    VelocityField :=
  SpatialCurl.spatialCurl (potentialSum a q A)

/-- The velocity sum is smooth at a point where `q` is positive and smooth. -/
private theorem velocitySum_contDiffAt {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {q : SpaceTime → ℝ} {A : ℕ → VelocityField} {z : SpaceTime}
    (hqz : 0 < q z) (hq : ContDiffAt ℝ ∞ q z)
    (hA : ∀ j, ContDiffAt ℝ ∞ (A j) z) :
    ContDiffAt ℝ ∞ (velocitySum a q A) z :=
  SpatialCurl.contDiffAt_spatialCurl (potentialSum_contDiffAt ha hqz hq hA) (by simp)

/-- The velocity sum is smooth on an open set where `q` is positive and smooth. -/
theorem velocitySum_contDiffOn {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {q : SpaceTime → ℝ} {A : ℕ → VelocityField} {U : Set SpaceTime}
    (hU : IsOpen U) (hqpos : ∀ z ∈ U, 0 < q z) (hq : ContDiffOn ℝ ∞ q U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) :
    ContDiffOn ℝ ∞ (velocitySum a q A) U := by
  intro z hz
  exact (velocitySum_contDiffAt ha (hqpos z hz) (hq.contDiffAt (hU.mem_nhds hz))
    (fun j ↦ (hA j).contDiffAt (hU.mem_nhds hz))).contDiffWithinAt

/-- Integer schedules from `DiagonalScale` supply the required real divergence
of the cutoff scales. -/
theorem realScales_tendsto {a : ℕ → ℕ} (ha : StrictMono a) :
    Tendsto (fun j ↦ (a j : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp ha.tendsto_atTop

end Spatial

end NavierStokes.SolenoidalDiagonal
