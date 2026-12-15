module

public import BoussinesqBlowup.Boundary.Stability.HolderLargeDistance
public import BoussinesqBlowup.Boundary.Stability.OnePointDampingFloor
import BoussinesqBlowup.Boundary.Stability.NonlinearHolderBounds

/-!
# A finite cap at the base of an exterior pair

## Motivation
Does the joint exterior margin give the bounded sum needed for Hölder stability?

## The idea
The signed damping cannot be arbitrarily negative: the coordinate fractions of the radial
weight sum to one and each frozen transport increment is Lipschitz in the displacement.
Move the two costs to the left of the observed margin before taking their supremum.

## Main results
* `FrozenProfile.Spec.exists_abs_holderDampingCoefficient_le` (all): bounded nominal damping.
* `FrozenProfile.exteriorPairCost_le_cap` (all): one cap for the sum at the selected base.

## Relations
Uses `exists_dampingCoefficient_transport_cap` and `holderGapRateModulus_le_of_lipschitz`.
The gluings of the planar inequalities and the cylinder comparison use the common bound.

## What stays open
Comparison of the authors' signed exterior product with the chosen linear and nonlinear prices.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup.FrozenProfile.Spec

open PDE Boussinesq

/-- The profile bounds give a common absolute damping bound at either base on every distinct
quadrant pair; the velocity coordinate differences cancel the singular gap denominator. -/
theorem exists_abs_holderDampingCoefficient_le {P : FrozenProfile} (hP : P.Spec) :
    ∃ U, 0 ≤ U ∧ ∀ j p, p ∈ quadrant → ∀ x ∈ quadrant, ∀ z ∈ quadrant, x ≠ z →
      |P.holderDampingCoefficient j p x z| ≤ U := by
  obtain ⟨ε, -, htransport⟩ := hP.exists_numericalTransport_bounds
  obtain ⟨speed, react, hs, _, hb⟩ := hP.exists_dampingCoefficient_transport_cap
  let C (j : Fin 3) := speed * holderWeightExponentBound j + react
  have hC (j : Fin 3) (y : ℝ^2) (hy : y ∈ quadrant) :
      |P.dampingCoefficient j (holderWeight j) y| ≤ C j := by
    apply (hb j (holderWeight j) y hy).trans
    change weightTransportBound (fun _ ↦ speed) (holderWeight j) y + react ≤
      speed * holderWeightExponentBound j + react
    refine add_le_add ?_ le_rfl
    have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using EuclideanSpace.real_norm_sq_eq y
    have hn0 := (pow_pos (norm_pos_iff.2 (ne_zero_of_mem_quadrant hy)) 2).ne'
    have identity : y 0 ^ 2 / ‖y‖ ^ 2 + y 1 ^ 2 / ‖y‖ ^ 2 = 1 := by
      rw [← add_div, ← hn, div_self hn0]
    have coordinate (i : Fin 2) :=
      mul_le_mul_of_nonneg_left (abs_mul_partialDeriv_holderWeight_div_le j i hy) hs
    apply (add_le_add (coordinate 0) (coordinate 1)).trans_eq
    rw [← mul_add, ← mul_add, identity, mul_one]
  let price (j : Fin 3) := C j + (holderGapLipschitz j 0 + holderGapLipschitz j 1) * (ε + ε)
  refine ⟨∑ j, |price j|, Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _),
    fun j p hp x hx z hz hne ↦ ?_⟩
  have hdiff (l : Fin 2) : |(P.numericalTransport x - P.numericalTransport z) l| ≤
      (ε + ε) * ‖x - z‖ := by
    have h := convex_quadrant.norm_image_sub_le_of_norm_fderiv_le
      (f := fun y ↦ P.numericalTransport y l) (C := ε + ε)
      (fun y hy ↦ (EuclideanSpace.proj l).differentiableAt.comp y
        ((htransport y hy).1.differentiableAt one_ne_zero)) (fun y hy ↦ ?_) hz hx
    · simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h
    · refine (PDE.norm_fderiv_le_sum_norm_partialDeriv _ y).trans ?_
      simpa only [Fin.sum_univ_two, Real.norm_eq_abs] using
        add_le_add ((htransport y hy).2.2 0 l) ((htransport y hy).2.2 1 l)
  let v := P.numericalTransport x - P.numericalTransport z
  have hzero : FrozenProfile.holderGapRate j (x - z) 0 = 0 := by
    simp [FrozenProfile.holderGapRate, PiLp.zero_apply]
  have hg := abs_holderGapRate_add_sub_le j (x - z) 0 v
  rw [zero_add, hzero, sub_zero] at hg
  exact ((abs_add_le ..).trans (add_le_add (hC j p hp) (hg.trans
    (holderGapRateModulus_le_of_lipschitz j (sub_ne_zero.mpr hne) hdiff)))).trans
      ((le_abs_self (price j)).trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (price i))
        (Finset.mem_univ j)))

end Boussinesq.BoundaryBlowup.FrozenProfile.Spec

namespace Boussinesq.BoundaryBlowup

variable {P : FrozenProfile} {A : VelocityApproximation} {v : VelocityBudget A}
    {b : FarPairBudget} {rate edge : ℝ}

/-- The H1 lower bound for damping turns a margin at any ordered base into a uniform
forcing cap. The allowance is independent of the region and of the two forcing entries. -/
theorem FrozenProfile.pairCost_le_holderAllowance (spec : P.Spec) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hne : x ≠ z) {lin nonlin : ℝ}
    (margin : rate * energyThreshold ≤ -P.holderDampingCoefficient j x x z * energyThreshold -
      lin - nonlin) : lin + nonlin ≤ P.holderAllowance rate := by
  obtain ⟨upper, _, bound⟩ := spec.exists_abs_holderDampingCoefficient_le
  apply le_trans (show lin + nonlin ≤ (-P.holderDampingCoefficient j x x z - rate) *
    energyThreshold by linarith only [margin])
  unfold holderAllowance
  refine le_csSup ?_ (Set.mem_insert_of_mem _ ?_)
  on_goal 2 => exact ⟨j, x, z, hx, hz, hne, rfl⟩
  refine ⟨max 0 ((upper - rate) * energyThreshold), ?_⟩
  rintro c (rfl | ⟨i, p, q, hp, hq, hpq, rfl⟩)
  · exact le_max_left _ _
  · apply le_trans _ (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right
      ((neg_le_abs _).trans (bound i p hp p hp q hq hpq)) _) energyThreshold_nonneg

/-- A joint physical margin and the H1 bound on the damping suffice to make the supremum
finite and bound every retained cost. The cap is thus defined without an extra budget. -/
theorem FrozenProfile.exteriorPairCost_le_cap (spec : P.Spec)
    (margin : P.ExteriorPairMargin A v b rate edge) {c : ℝ}
    (hc : c ∈ P.exteriorPairCosts A v b edge) : c ≤ sSup (P.exteriorPairCosts A v b edge) := by
  apply le_csSup _ hc
  refine ⟨max 0 (P.holderAllowance rate), ?_⟩
  rintro cost (rfl | ⟨j, x, hx, z, hz, hord, hne, rfl⟩)
  · exact le_max_left _ _
  · exact (P.pairCost_le_holderAllowance spec j hx.1 hz.1 hne
      (margin j x hx z hz hord hne)).trans (le_max_right _ _)

end Boussinesq.BoundaryBlowup
