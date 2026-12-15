module

public import Upstream.PDEAtlas.Analysis.Scalar.TangentWitness
public import BoussinesqBlowup.Boundary.Stability.FarFieldGlue
public import BoussinesqBlowup.Boundary.FiniteRank.ProfileJets
import BoussinesqBlowup.Boundary.Analysis.InitialData

/-!
# Interior vorticity observations near the normalization point

## Motivation
Can one observe the nonzero boundary vorticity derivative strictly inside the quadrant?

## The idea
Along the segment from `(0,r)` to `(r,r)` the value starts at zero. Its horizontal secant is
a horizontal derivative at an interior point whose distance to the origin is at most `2r`.
The derivative therefore tends to the normalization jet. A uniform quadratic perturbation
cannot cancel that profile value at every sufficiently small radius.

## Main results
* `FrozenProfile.Spec.tendsto_diagonal_vorticity` (all): the diagonal slope tends to the jet.
* `FrozenProfile.Spec.exists_vorticity_observation` (family): one interior point detects all times.

## Relations
`exists_eq_mul_partialDerivWithin_zero` gives the secant and `tendsto_xDeriv_vorticity` its limit.

## What stays open
The uniform quadratic perturbation on a collar must be obtained from the actual split.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Filter Set PDE PDE.Common IncompressibleFlow
open scoped Topology

/-- The diagonal has the same limiting vorticity slope as the tangential derivative at the
origin. Only interior derivatives are evaluated; no extension across the wall is used. -/
theorem FrozenProfile.Spec.tendsto_diagonal_vorticity {P : FrozenProfile} (hP : P.Spec) :
    Tendsto (fun r : ℝ ↦ P.vorticity !₂[r, r] / r) (𝓝[>] 0) (𝓝 (xDerivAtOrigin P.vorticity)) := by
  apply Metric.tendsto_nhdsWithin_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.1 hP.tendsto_xDeriv_vorticity ε hε
  refine ⟨δ / 2, by linarith, fun {r} hr hsmall ↦ ?_⟩
  change 0 < r at hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hsmall
  have hx : (!₂[r, r] : ℝ^2) ∈ quadrant := ⟨hr, hr⟩
  obtain ⟨s, hs, heq⟩ := exists_eq_mul_partialDerivWithin_zero
    (hP.vorticity_regular.contDiffOn.of_le (by norm_num)) hx
    (hP.symmetric.vorticity_odd.apply_eq_zero (by simp) (by simpa using hr.le))
  change P.vorticity !₂[r, r] = r * partialDerivWithin 0 P.vorticity _ !₂[s * r, r] at heq
  have hu : (!₂[s * r, r] : ℝ^2) ∈ upperHalfPlane := hr
  rw [partialDerivWithin_of_mem_nhds 0
    (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hu)] at heq
  have hsr : 0 ≤ s * r := mul_nonneg hs.1.le hr.le
  have hsr' : s * r ≤ r := mul_le_of_le_one_left hr.le hs.2.le
  have hnorm : ‖(!₂[s * r, r] : ℝ^2)‖ ^ 2 = (s * r) ^ 2 + r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  rw [heq, mul_div_cancel_left₀ _ hr.ne']
  apply hd hu
  rw [dist_zero_right]
  apply (sq_lt_sq₀ (norm_nonneg _) hδ.le).1
  rw [hnorm]
  nlinarith [sq_le_sq' (by linarith : -r ≤ s * r) hsr',
    mul_self_lt_mul_self hr.le hsmall, sq_nonneg δ]

/-- For any time-indexed fields with uniform quadratic error on the diagonal, some fixed interior
point in the prescribed diagonal interval has vorticity bounded away from zero at every time.
The conclusion does not assert a numerical height of the frozen profile. -/
theorem FrozenProfile.Spec.exists_vorticity_observation {P : FrozenProfile} (hP : P.Spec)
    {ι : Type*} {fields : ι → ℝ^2 → ℝ} {cost radius : ℝ} (hr : 0 < radius)
    (error : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ idx,
      |fields idx !₂[r, r] - P.vorticity !₂[r, r]| ≤ cost * r ^ 2) :
    ∃ r ∈ Ioo 0 radius, ∃ lower > 0, ∀ idx, lower ≤ |fields idx !₂[r, r]| :=
  exists_uniform_abs_lower_of_tangent hP.vorticity_x_ne_zero hr hP.tendsto_diagonal_vorticity error

/-- A quadratic error on the quadrant gives one observation strictly above the wall, inside
any prescribed positive radius, simultaneously for the entire family. -/
theorem FrozenProfile.Spec.exists_interior_vorticity_floor {P : FrozenProfile} (spec : P.Spec)
    {ι : Type*} {fields : ι → ℝ^2 → ℝ} {cost radius : ℝ} (positive : 0 < radius)
    (collar : ∀ᶠ x in 𝓝[quadrant] (0 : ℝ^2), ∀ idx,
      |fields idx x - P.vorticity x| ≤ cost * ‖x‖ ^ 2) :
    ∃ x ∈ upperHalfPlane, ‖x‖ < radius ∧ ∃ lower > 0, ∀ idx, lower ≤ |fields idx x| := by
  have dnorm (r : ℝ) : ‖(!₂[r, r] : ℝ^2)‖ ^ 2 = r ^ 2 + r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have diagonal : Tendsto (fun r : ℝ ↦ (!₂[r, r] : ℝ^2)) (𝓝[>] 0) (𝓝[quadrant] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have continuous : Continuous (fun r : ℝ ↦ r • (!₂[1, 1] : ℝ^2)) :=
        continuous_id.smul continuous_const
      have eqn : (fun r : ℝ ↦ (!₂[r, r] : ℝ^2)) = (fun r : ℝ ↦ r • !₂[1, 1]) := by
        funext r
        ext i; fin_cases i <;> simp
      rw [eqn]
      have atZero := (continuous.continuousAt (x := (0 : ℝ))).tendsto
      simpa only [zero_smul] using atZero.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
      exact ⟨hr, hr⟩
  obtain ⟨r, hr, lower, hpos, observe⟩ := spec.exists_vorticity_observation
    (fields := fields) (cost := 2 * cost) (radius := radius / 2) (by positivity) (by
      filter_upwards [diagonal.eventually collar] with r hbound
      exact fun idx ↦ (hbound idx).trans_eq (by rw [dnorm]; ring))
  refine ⟨!₂[r, r], hr.1, ?_, lower, hpos, observe⟩
  apply (sq_lt_sq₀ (norm_nonneg _) positive.le).mp
  rw [dnorm]
  have small := mul_self_lt_mul_self hr.1.le hr.2
  nlinarith [sq_nonneg radius]

end Boussinesq.BoundaryBlowup
