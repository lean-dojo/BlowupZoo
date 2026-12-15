/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ForcingComparison
public import BoussinesqBlowup.Boundary.Stability.PoissonError
import PDE.FDeriv.Laplacian.Congruence
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The velocity-term difference on the finite-rank part vanishes beyond the modes

## Motivation

The comparison of the Euler and the Boussinesq velocity terms on the finite-rank part `Ŵ₂` is
needed in weighted norms on the whole quadrant. The velocity estimates hold only on a disc.
Beyond which radius is there nothing to estimate? (step 4 of the Euler outline, the comparison
of Part I, Section 6.4.9; question `bb-euler`)

## The idea

The jet-corrected difference `velocityTermDifference c φ ψ G` of the 3D and the planar
velocity terms (`ForcingComparison.lean`; Chen and Hou, Part I, Section 6.4.9) differentiates
`G`, multiplies its values and adds the ranges `F̄_{χ,k}` of the nonlinear modes. On the
finite-rank part `Ŵ₂` it therefore vanishes on the open upper half-plane beyond the box of the
modes and the support of the nonlinear cutoff `χ_NF`, the radius `finiteRankRadius B`,
whatever the velocities.

The ranges `f_{χ,k}` vanish beyond the radius `20` (for `f_{χ,1} = Δ((x₀ x₁³/6) χ_NF)` the
cutoff vanishes on an open set there), and at a point where the state vanishes nearby the
difference vanishes.

## Main results

* `velocityTermDifference_duhamelSum_component_eq_zero`: every component of the velocity-term
  difference on a Duhamel sum of the modes vanishes at the points of the open upper half-plane
  beyond `finiteRankRadius B` (all data and budgets with the bundle `Certificates P D B`, all
  coefficients, times `t ≥ 0`, scales and streams).
* `finiteRankRadius` (definition): the radius `max(2 max(L, 0) + 1, 20)`, with `L` the support
  of the modes.

## Relations

`velocityTermDifference` is defined in `ForcingComparison.lean`, the ranges `nonlinearRange`
and the cutoff `nonlinearCutoff` in `BoussinesqBlowup/Boundary/Interfaces/FiniteRank.lean`.
The Duhamel sums vanish beyond the support of the modes by
`Certificates.duhamelSum_component_eq_zero_of_lt_norm` (`FiniteRankVorticity.lean`).

`FiniteRankVelocityComparison.lean`, `FiniteRankVelocityFar.lean`,
`StrainForcingComparison.lean` and `TwoPointTendency.lean` use the vanishing, and
`FiniteRankLocalFar.lean` uses `finiteRankRadius`.

## What stays open

Nothing in this module.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (4.18), Section 6.4.9.
-/

@[expose] public noncomputable section

open EuclideanSpace (norm_le_abs_add_abs_fin_two)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE
open scoped Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-! ### The velocity-term difference vanishes beyond the modes -/

/-- The diagonal components `f_{χ,k}` of the ranges of the nonlinear modes vanish beyond the
radius `20`: the cutoff `χ_NF` vanishes where `|x₀| ≥ 10` or `|x₁| ≥ 10`, an open condition beyond
that radius, so the Laplacian of `(x₀ x₁³/6) χ_NF` vanishes there too. -/
private theorem nonlinearRange_component_self_eq_zero (k : Fin 3) {x : ℝ^2} (hx : 20 < ‖x‖) :
    (nonlinearRange k).component k x = 0 := by
  have h10 : (nonlinearCutoffScale 1 : ℝ) = 10 := by norm_num [nonlinearCutoffScale]
  have hcut : ∀ y : ℝ^2, (10 < |y 0| ∨ 10 < |y 1|) → nonlinearCutoff y = 0 := by
    intro y hy
    rcases hy with h0 | h1
    · simp only [nonlinearCutoff]
      rw [nearCutoff_eq_zero (by rw [h10]; norm_num) (by rw [h10]; exact h0.le), zero_mul]
    · simp only [nonlinearCutoff]
      rw [nearCutoff_eq_zero (t := y 1) (by rw [h10]; norm_num) (by rw [h10]; exact h1.le),
        mul_zero]
  have hx' : 10 < |x 0| ∨ 10 < |x 1| := by
    by_contra h
    push Not at h
    have := norm_le_abs_add_abs_fin_two x
    linarith
  fin_cases k
  · -- the Laplacian of a function vanishing near `x`
    have hU : IsOpen ({y : ℝ^2 | 10 < |y 0|} ∪ {y | 10 < |y 1|}) :=
      (isOpen_lt continuous_const (show Continuous fun y : ℝ^2 ↦ |y 0| by fun_prop)).union
        (isOpen_lt continuous_const (show Continuous fun y : ℝ^2 ↦ |y 1| by fun_prop))
    have hev : (fun y : ℝ^2 ↦ y 0 * y 1 ^ 3 / 6 * nonlinearCutoff y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hU.mem_nhds hx'] with y hy
      rw [hcut y hy, mul_zero]
    change laplacian (fun y : ℝ^2 ↦ y 0 * y 1 ^ 3 / 6 * nonlinearCutoff y) x = 0
    rw [EuclideanLaplacian.laplacian_congr_nhds hev]
    simp [laplacian, partialDeriv_const]
  · change x 0 * x 1 * nonlinearCutoff x = 0
    rw [hcut x hx', mul_zero]
  · change x 0 ^ 2 / 2 * nonlinearCutoff x = 0
    rw [hcut x hx', mul_zero]

/-- **The velocity-term difference vanishes where the state vanishes nearby**: at a point of the
open upper half-plane beyond the radius `20` near which all components of `G` vanish, every
component of `velocityTermDifference c φ ψ G` vanishes: the transport terms differentiate `G`
there, the stretchings multiply its values, and the jet correction is a combination of the
ranges of the nonlinear modes (`nonlinearRange_component_self_eq_zero`). -/
private theorem velocityTermDifference_component_eq_zero {c : ℝ} {φ ψ : ℝ^2 → ℝ}
    {G : PerturbationState} {x : ℝ^2} (hx : 0 < x 1) (h20 : 20 < ‖x‖)
    (hG : ∀ j, G.component j =ᶠ[𝓝 x] fun _ ↦ 0) (j : Fin 3) :
    (velocityTermDifference c φ ψ G).component j x = 0 := by
  have hH : {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 x := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have hval : ∀ j, G.component j x = 0 := fun j ↦ (hG j).eq_of_nhds
  have hfd : ∀ j, fderiv ℝ (G.component j) x = 0 := fun j ↦ by
    rw [(hG j).fderiv_eq]; exact fderiv_const_apply 0
  have hpd : ∀ j (k : Fin 2), partialDerivWithin k (G.component j) {y | 0 ≤ y 1} x = 0 :=
    fun j k ↦ by
      rw [partialDerivWithin_of_mem_nhds k hH, partialDeriv_congr_nhds k (hG j),
        partialDeriv_const]
  have hω := hval 0; have hη := hval 1; have hξ := hval 2
  have hfω := hfd 0; have hfη := hfd 1; have hfξ := hfd 2
  simp only [PerturbationState.component_zero, PerturbationState.component_one,
    PerturbationState.component_two] at hω hη hξ hfω hfη hfξ
  have hpω := hpd 0; have hpη := hpd 1; have hpξ := hpd 2
  simp only [PerturbationState.component_zero, PerturbationState.component_one,
    PerturbationState.component_two] at hpω hpη hpξ
  have hjet := sum_smul_nonlinearRange_component
    (fun k ↦ (rescaledStrain c φ - streamStrain ψ) * G.originJet k) j x
  rw [nonlinearRange_component_self_eq_zero j h20, mul_zero] at hjet
  rw [velocityTermDifference, PerturbationState.sub_component, PerturbationState.add_component,
    PerturbationState.sub_component]
  simp only [Pi.sub_apply, Pi.add_apply, hjet, sub_zero]
  fin_cases j <;>
    simp [PerturbationState.component, rescaledStretch, stretchTerm, advectiveDerivative,
      transportTerm, hω, hη, hξ, hfω, hfη, hfξ, hpω, hpη, hpξ]

/-- The radius beyond which the finite-rank part and the velocity-term difference on it vanish
on the quadrant: the box of the modes and the support of the nonlinear cutoff. -/
def finiteRankRadius (B : Budgets D) : ℝ :=
  max (2 * max B.spaceTime.support 0 + 1) 20

/-- **The velocity-term difference on `Ŵ₂` vanishes beyond the modes**: on the open upper
half-plane beyond `finiteRankRadius B`, for any Duhamel sum of the modes. So the comparisons of
the velocity term on `Ŵ₂` are needed only inside this radius. Proof: the Duhamel sum vanishes
near such a point, by the support of the modes, and the ranges of the nonlinear modes vanish
beyond the radius `20`. -/
theorem velocityTermDifference_duhamelSum_component_eq_zero (C : Certificates P D B)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (φ ψ : ℝ^2 → ℝ) (j : Fin 3) {x : ℝ^2}
    (hx : 0 < x 1) (hxR : finiteRankRadius B < ‖x‖) :
    (velocityTermDifference c φ ψ (D.duhamelSum a t)).component j x = 0 := by
  have h1 : 2 * max B.spaceTime.support 0 + 1 < ‖x‖ := (le_max_left _ _).trans_lt hxR
  have h20 : 20 < ‖x‖ := (le_max_right _ _).trans_lt hxR
  refine velocityTermDifference_component_eq_zero hx h20 (fun j' ↦ ?_) j
  have hU : IsOpen ({y : ℝ^2 | 0 < y 1} ∩ {y | 2 * max B.spaceTime.support 0 + 1 < ‖y‖}) :=
    (isOpen_lt continuous_const (show Continuous fun y : ℝ^2 ↦ y 1 by fun_prop)).inter
      (isOpen_lt continuous_const continuous_norm)
  filter_upwards [hU.mem_nhds ⟨hx, h1⟩] with y hy
  exact C.duhamelSum_component_eq_zero_of_lt_norm ht j' hy.1.le hy.2


end Euler.BoundaryBlowup
