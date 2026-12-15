module

public import BoussinesqBlowup.Boundary.Blowup.TangentObservation
public import BoussinesqBlowup.Boundary.FiniteRank.UniformObservation
public import EulerBlowup.Boundary.Stability.SplitHistory
public import EulerBlowup.Boundary.Stability.TruncatedProfile

/-!
# A persistent vorticity observation in the cylinder

## Motivation
Can the global solution have a fixed observation of positive amplitude without a computed height?

## The idea
Choose a split separately for each terminal time. The vorticity row of the cylinder energy uses
the planar decaying weight, so its remainder is quadratic at the wall point. The stopped mode
sums lie in a fixed finite-dimensional space, where pointwise control makes this bound uniform.
The truncated profile equals the frozen profile near the wall, and its nonzero linear term
dominates the quadratic error at one sufficiently small interior point.

## Main results
* `exists_interior_observation_of_endpoint_splits` (family): one fixed interior observation and
  one positive lower bound work for all times, even if the chosen splits do not agree.

## Relations
Uses `Certificates.exists_uniform_vorticity_collar` and
`FrozenProfile.Spec.exists_interior_vorticity_floor`.
The observation is used by the physical blowup argument after the cylinder bootstrap closes.

## What stays open
Neither the amplitude nor the observation point is a certified number for the stored profile.
-/

public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE
open scoped Topology ENNReal

/-- A subcritical split at each endpoint and a uniform full-field bound suffice for a single
positive vorticity observation inside the cutoff. Only the endpoint is used from each split. -/
theorem exists_interior_observation_of_endpoint_splits {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (cert : Certificates P D B) (spec : P.Spec) {χ : ℝ → ℝ}
    (cutoff : IsTruncationCutoff χ) {ν bound : ℝ} (positive : 0 < ν) {sol : VorticityStreamFields}
    (histories : ∀ t : Ici (0 : ℝ), ∃ history : SplitHistory, history.sol = sol ∧
      history.horizon = t ∧ history.IsSplit P D χ ν ∧
      history.energy P χ ν t < ENNReal.ofReal energyThreshold)
    (observe : ∀ t : Ici (0 : ℝ), ∀ x ∈ quadrant,
      |sol.vorticity x t - (truncatedProfile P χ ν).1 x| ≤ bound) :
    ∃ x ∈ upperHalfPlane, ‖x‖ < ν ∧ ∃ lower > 0, ∀ t ≥ 0, lower ≤ |sol.vorticity x t| := by
  choose history hsol horizon split energy using histories
  let coeff := fun t : Ici (0 : ℝ) ↦ (history t).coefficient P D χ ν
  obtain ⟨cost, _, common⟩ := cert.exists_uniform_vorticity_collar
    (time := fun t : Ici (0 : ℝ) ↦ (t : ℝ)) (coeff := coeff)
    (total := fun t x ↦ sol.vorticity x t - (truncatedProfile P χ ν).1 x)
    (part := fun t ↦ ((history t).remainder t).omega) (fun t ↦ t.property)
    (fun t m ↦ by simpa only [horizon t] using (split t).continuousOn_coefficient m)
    (fun t x ↦ by
      have eqn := congrArg (fun state : PerturbationState ↦ state.omega x)
        ((split t).eq_sub t ⟨t.property, (horizon t).ge⟩)
      change ((history t).remainder t).omega x =
        ((history t).sol.vorticity x t - _) - (D.duhamelSum (coeff t) t).omega x at eqn
      rw [hsol t] at eqn
      linarith)
    observe (fun t ↦ by
      let part := (history t).remainder t
      have first := le_iSup (fun i : Fin 2 ↦ weightedNorm
        (part.component (Fin.castLE (by norm_num) i)) (decayWeight (Fin.castLE (by norm_num) i)))
        (0 : Fin 2)
      exact (first.trans ((le_max_left _ _).trans (le_max_left _ _))).trans_lt (energy t))
  have inner : {x : ℝ^2 | ‖x‖ < ν} ∈ 𝓝[quadrant] (0 : ℝ^2) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds
      (by change ‖(0 : ℝ^2)‖ < ν; simpa only [norm_zero] using positive))
  obtain ⟨x, hx, hxν, lower, pos, witness⟩ := spec.exists_interior_vorticity_floor
    (fields := fun t : Ici (0 : ℝ) ↦ fun x ↦ sol.vorticity x t) (cost := cost) positive (by
      filter_upwards [common, inner] with x hbound hx
      simpa only [truncatedProfile_fst_eq cutoff positive (show ‖x‖ ≤ ν from le_of_lt hx)]
        using hbound)
  exact ⟨x, hx, hxν, lower, pos, fun t ht ↦ witness (⟨t, ht⟩ : Ici (0 : ℝ))⟩

end Euler.BoundaryBlowup
