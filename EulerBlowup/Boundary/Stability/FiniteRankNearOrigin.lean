/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.VelocityTermSupport
public import EulerBlowup.Boundary.Stability.ModeRangeBounds
public import EulerBlowup.Boundary.Velocity.Origin
public import BoussinesqBlowup.Boundary.Stability.NonlinearJets
public import BoussinesqBlowup.Boundary.FiniteRank.Operator
public import BoussinesqBlowup.Boundary.FiniteRank.ProfileTaylor
import PDE.FDeriv.PartialDeriv.Norm
import PDE.FDeriv.PartialDeriv.OpenSet

/-!
# The finite-rank part near the origin

## Motivation

How small is the finite-rank part `Ŵ₂` near the origin, and how small is what is left of it after
its quadratic jets are removed? The weights of the energy are singular on the axis `x₀ = 0`, so
the bounds must carry the factor `x₀`. This module proves them for the comparisons of the Euler
terms on `Ŵ₂` with the Boussinesq terms (step 4 of the Euler outline, Part I, Section 6.4.9;
questions `bb-steps` and `bb-euler`).

## The idea

Write `x = (x₀, x₁)` for a point of the closed upper half-plane `x₁ ≥ 0` and `r = |x|`; the axis
is the half-line `x₀ = 0`.
The comparisons of Chen and Hou, Part I, Section 6.4.9 on the finite-rank part `Ŵ₂` cancel the
quadratic jets of `Ŵ₂` against the ranges `F̄_{χ,k}` of the nonlinear modes and need the size of
what is left near the origin, with the factor `x₀` that the weights `|x₀|^{-1/2}` of `E_{4,m}`
require.

The mechanism is a Taylor expansion at the origin together with the vanishing on the axis. A
`C²` function `g` with `g(0) = 0`, `∇g(0) = 0` and `‖D²g‖ ≤ K` has `‖∇g(z)‖ ≤ K |z|`. If `g`
also vanishes on the axis, the mean value inequality on the horizontal segment from the foot
`(0, x₁)` to `x` gives `|g(x)| ≤ K x₀ r`, and `∂₁g`, which vanishes on the axis too, has
`|∂₁g(x)| ≤ K x₀`. One order higher, a `C³` function `h` whose jets of order at most two vanish
at the origin and which vanishes on the axis has `|h| ≤ K x₀ r²`, `|∂₀h| ≤ K r²` and
`|∂₁h| ≤ K x₀ r`.

Under the bootstrap premise the components of `Ŵ₂` are `C⁴` with bounds that do not depend on
the history or the time (Part I (6.92)). They vanish to second order at the origin, `ω̂₂` and
`η̂₂` are odd in `x₀`, and `ξ̂₂` is even in `x₀` and vanishes on the axis (Part I (4.22)). So
every component vanishes on the axis and has the quadratic jet `D²ⱼŴ₂(0) qⱼ` with
`D² = (∂_xy, ∂_xy, ∂_xx)` and `q = (x₀ x₁, x₀ x₁, x₀²/2)`. The first bounds hold for the
components and the second ones for the jet remainders `hⱼ = Ŵ₂ⱼ - D²ⱼŴ₂(0) qⱼ`.

## Main results

* `abs_le_of_iteratedFDeriv_two_le`: a `C²` function with vanishing value and gradient at the
  origin that vanishes on the axis, with `‖D²g‖ ≤ K` on the closed quadrant inside the radius
  `R`, has `|g| ≤ K x₀ r`, `|∂₀g| ≤ K r`, `|∂₁g| ≤ K x₀` on the quadrant inside `R` (all such
  functions).
* `abs_le_of_iteratedFDeriv_three_le`: a `C³` function with vanishing jets of order at most two
  that vanishes on the axis, with `‖D³h‖ ≤ K`, has `|h| ≤ K x₀ r²`, `|∂₀h| ≤ K r²`,
  `|∂₁h| ≤ K x₀ r` (all such functions).
* `PerturbationState.jetRemainder`: the definition `G.jetRemainder j = G_j - D²_j G(0) q_j`, the
  component minus its quadratic jet, `q = (x₀ x₁, x₀ x₁, x₀²/2)` (`jetMonomial`). Its
  derivatives are `PerturbationState.partialDeriv_jetRemainder`.
* `SplitHistory.exists_finiteRankPart_jet_le`: for every radius `R` there are `K ≥ 0` and
  `ν₁ ≥ 1` such that for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every time of the bootstrap premise the jets
  of `Ŵ₂` are at most `K`, the components satisfy the first bounds and their jet remainders the
  second ones on the quadrant inside `R`, the second derivatives of the components are at most
  `K` and those of the jet remainders at most `K r`, and the components vanish on the axis (all
  profiles with `P.Spec`, all data and budgets with the bundle, all bootstrap histories; the
  constants exist and are chosen before `ν`, `δ`, the history and the time).
* `exists_abs_nonlinearRange_le`: the diagonal components `f_{χ,j}` of the ranges of the
  nonlinear modes and their first derivatives are bounded on every disc (the three ranges of
  the nonlinear modes; the constant is not computed).

## Relations

The uniform `C⁴` bounds of `Ŵ₂` are `SplitHistory.exists_finiteRankPart_iteratedFDeriv_le`
(`FiniteRankSpan.lean`). The symmetry of `Ŵ₂` is `FiniteRankData.duhamelSum_component_reflection`
(`BoussinesqBlowup/Boundary/FiniteRank/JetEvolution.lean`), its vanishing at the origin is
`Certificates.vanishesToOrder_duhamelSum_component` (`ForcingComparison.lean`), and its quadratic
jets are `PerturbationState.hasQuadraticJet`
(`BoussinesqBlowup/Boundary/Stability/NonlinearJets.lean`). The Taylor steps are
`abs_le_and_norm_fderiv_le_of_vanishing`, `abs_le_of_vanishing_on_axis` and
`abs_le_mul_abs_of_foot` (`BoussinesqBlowup/Boundary/Analysis/EnergyContinuity.lean`) and
`PDE.Analysis.norm_iteratedFDeriv_le_mul_pow_of_vanishing` of PDEAtlas. The Taylor remainders at
the origin of the ranges of the nonlinear modes are `exists_abs_nonlinearRange_sub_jetMonomial_le`
(`BoussinesqBlowup/Boundary/FiniteRank/ProfileTaylor.lean`).

`SplitHistory.exists_finiteRankPart_jet_le` is used by
`InnerComparisons.exists_finiteRankVelocity` (`FiniteRankVelocityComparison.lean`), by
`exists_velocityTermDifference_near` (`FiniteRankVelocityNear.lean`), by
`exists_velocityTermDifference_far` (`FiniteRankVelocityFar.lean`) and by the near bounds of
`Ŵ₂` in `FiniteRankLocalNear.lean`. The jet remainder is used in
`FiniteRankVelocityComparison.lean`, `FiniteRankVelocityNear.lean`, `FiniteRankLocalNear.lean`
and in the strain-range remainder of `VelocityTermIncrement.lean`.
`exists_abs_nonlinearRange_le` is used by `exists_velocityTermDifference_far`.
`abs_le_of_iteratedFDeriv_three_le` is the next order of `abs_le_of_iteratedFDeriv_two_le` and
uses it for `∂₁h`; no other module uses these two lemmas or `partialDeriv_one_eq_zero_of_axis`.

## What stays open

`P.Spec` and the bundle `Certificates P D B` are hypotheses. This module uses directly the
symmetry of the modes (fields of `SpaceTimeSpec`) and the field `nonlinearMode_le` of the scalar
inequalities (`NumericalBounds.scalar`), which bounds the coefficients `γ_k` of the bootstrap
premise by the printed ones; the rest of the bundle enters through the theorems named above.
The constants `K` and `ν₁` are not computed, and `K` depends on `R`. The bounds hold inside a
fixed radius only.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (4.22), (6.92), Section 6.4.9.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common
open scoped Topology

set_option linter.missingDocs true

/-! ### Functions vanishing on the axis near the origin -/

/-- **The vertical derivative vanishes on the axis** for a differentiable function vanishing on
the axis of the closed upper half-plane with `∇g(0) = 0`. -/
theorem partialDeriv_one_eq_zero_of_axis {g : ℝ^2 → ℝ} (hg : Differentiable ℝ g)
    (hd : fderiv ℝ g 0 = 0) (haxis : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → g y = 0) {y : ℝ^2}
    (hy0 : y 0 = 0) (hy1 : 0 ≤ y 1) : (∂[1] g) y = 0 := by
  rcases hy1.lt_or_eq with hy1 | hy1
  · exact partialDeriv_eq_zero_of_eqOn_hyperplane (i := 0) (j := 1) (by decide)
      isOpen_upperHalfPlane (fun x hx hx0 ↦ haxis x hx0 (le_of_lt (show 0 < x 1 from hx)))
      (show 0 < y 1 from hy1) hy0 (hg y)
  · have hy : y = 0 := by
      ext i; fin_cases i
      · simpa using hy0
      · simpa using hy1.symm
    subst hy
    simp [partialDeriv, hd]

/-- **First-order bounds near the origin**: a `C²` function with `g(0) = 0`, `∇g(0) = 0`,
vanishing on the axis of the closed upper half-plane, with `‖D²g‖ ≤ K` on the closed quadrant
inside the radius `R`, satisfies `|g(x)| ≤ K x₀ |x|`, `|∂₀g(x)| ≤ K |x|` and `|∂₁g(x)| ≤ K x₀` on
the quadrant inside that radius. `SplitHistory.exists_finiteRankPart_jet_le` applies it to the
components of `Ŵ₂`; the factor `x₀` is what the weights `|x₀|^{-1/2}` of the energy need. Proof:
`‖∇g(z)‖ ≤ K |z|` by Taylor, `g` vanishes at the foot `(0, x₁)`, and `∂₁g` vanishes on the axis
with `‖∇∂₁g‖ ≤ K`. -/
theorem abs_le_of_iteratedFDeriv_two_le {g : ℝ^2 → ℝ} (hg : ContDiff ℝ 2 g) (h0 : g 0 = 0)
    (hd : fderiv ℝ g 0 = 0) (haxis : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → g y = 0) {R K : ℝ}
    (hK : ∀ z : ℝ^2, 0 ≤ z 0 → 0 ≤ z 1 → ‖z‖ ≤ R → ‖iteratedFDeriv ℝ 2 g z‖ ≤ K) {x : ℝ^2}
    (hx : x ∈ quadrant) (hxR : ‖x‖ ≤ R) :
    |g x| ≤ K * (x 0 * ‖x‖) ∧ |(∂[0] g) x| ≤ K * ‖x‖ ∧ |(∂[1] g) x| ≤ K * x 0 := by
  set S := {z : ℝ^2 | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ ‖z‖ ≤ R} with hSdef
  have hSc : Convex ℝ S := convex_closedQuadrantBall R
  have h0S : (0 : ℝ^2) ∈ S := ⟨le_rfl, le_rfl, by simpa using (norm_nonneg x).trans hxR⟩
  have hxS : x ∈ S := ⟨hx.1.le, hx.2.le, hxR⟩
  have hstar : StarConvex ℝ 0 S := hSc.starConvex h0S
  have hjets : ∀ j < 2, iteratedFDeriv ℝ j g 0 = 0 := by
    intro j hj
    interval_cases j
    · ext m; simp [h0]
    · ext m; rw [iteratedFDeriv_one_apply, hd]; simp
  -- Taylor at the origin: `‖∇g(z)‖ ≤ K |z|` on the closed quadrant inside `R`
  have hgrad : ∀ z ∈ S, ‖fderiv ℝ g z‖ ≤ K * ‖z‖ := fun z hz ↦ by
    simpa using PDE.Analysis.norm_fderiv_le_mul_pow_of_vanishing hg (by norm_num) hstar hjets
      (fun w hw ↦ hK w hw.1 hw.2.1 hw.2.2) hz
  have h0x : |(∂[0] g) x| ≤ K * ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_partialDeriv_le_norm_fderiv 0 g x).trans (hgrad x hxS)
  have hpS : EuclideanSpace.single (1 : Fin 2) (x 1) ∈ S :=
    ⟨by simp, by simpa using hx.2.le, (norm_single_one_le x).trans hxR⟩
  have hseg := hSc.segment_subset hpS hxS
  have hball := (convex_closedBall (0 : ℝ^2) ‖x‖).segment_subset
    (mem_closedBall_zero_iff.2 (norm_single_one_le x)) (mem_closedBall_zero_iff.2 le_rfl)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x hx.1.le hx.2.le hxR)
  -- `g` vanishes at the foot `(0, x₁)` and `‖∇g‖ ≤ K |x|` on the segment from the foot to `x`
  have hgx := abs_le_mul_abs_of_foot (fun w _ ↦ hg.differentiable (by norm_num) w)
    (haxis _ (by simp) (by simpa using hx.2.le)) (K := K * ‖x‖) fun w hw ↦
      (hgrad w (hseg hw)).trans (by gcongr; exact mem_closedBall_zero_iff.1 (hball hw))
  rw [abs_of_pos hx.1] at hgx
  -- `∂₁g` vanishes on the axis and `‖∇∂₁g‖ ≤ K`, so `|∂₁g(x)| ≤ K x₀`
  have hg1 : ContDiff ℝ 1 (∂[1] g) := contDiff_partialDeriv (n := 1) hg 1
  have hax1 : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → (∂[1] g) y = 0 := fun y hy0 hy1 ↦
    partialDeriv_one_eq_zero_of_axis (hg.differentiable (by norm_num)) hd haxis hy0 hy1
  have h1x := abs_le_of_vanishing_on_axis (hg1.differentiable (by norm_num)) hax1 (R := R) (δ := K)
    (fun z hz0 hz1 hzR ↦ by
      have h := norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 1)
        (hg.contDiffAt (x := z)) 1
      rw [norm_iteratedFDeriv_one] at h
      exact h.trans (hK z hz0 hz1 hzR)) hx hxR
  refine ⟨?_, h0x, h1x⟩
  calc |g x| ≤ K * ‖x‖ * x 0 := hgx
    _ = K * (x 0 * ‖x‖) := by ring

/-- **Second-order bounds near the origin**: a `C³` function with vanishing jets of order at most
two at the origin, vanishing on the axis of the closed upper half-plane, with `‖D³h‖ ≤ K` on the
closed quadrant inside the radius `R`, satisfies `|h(x)| ≤ K x₀ |x|²`, `|∂₀h(x)| ≤ K |x|²` and
`|∂₁h(x)| ≤ K x₀ |x|` on the quadrant inside that radius.
`SplitHistory.exists_finiteRankPart_jet_le` applies it to the jet remainders of `Ŵ₂`. Proof: the
first two bounds are `abs_le_and_norm_fderiv_le_of_vanishing`; the last is
`abs_le_of_iteratedFDeriv_two_le` for `∂₁h`, which vanishes on the axis and has vanishing value
and gradient at the origin. -/
theorem abs_le_of_iteratedFDeriv_three_le {h : ℝ^2 → ℝ} (hh : ContDiff ℝ 3 h)
    (h0 : ∀ j < 3, iteratedFDeriv ℝ j h 0 = 0)
    (haxis : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → h y = 0) {R K : ℝ}
    (hK : ∀ z : ℝ^2, 0 ≤ z 0 → 0 ≤ z 1 → ‖z‖ ≤ R → ‖iteratedFDeriv ℝ 3 h z‖ ≤ K) {x : ℝ^2}
    (hx : x ∈ quadrant) (hxR : ‖x‖ ≤ R) :
    |h x| ≤ K * (x 0 * ‖x‖ ^ 2) ∧ |(∂[0] h) x| ≤ K * ‖x‖ ^ 2 ∧
      |(∂[1] h) x| ≤ K * (x 0 * ‖x‖) := by
  obtain ⟨e0, e1⟩ := abs_le_and_norm_fderiv_le_of_vanishing hh h0 haxis hK hx hxR
  have hd : fderiv ℝ h 0 = 0 := by
    have h1 := h0 1 (by norm_num)
    rw [← norm_eq_zero, norm_iteratedFDeriv_one, norm_eq_zero] at h1
    exact h1
  have hg1 : ContDiff ℝ 2 (∂[1] h) := contDiff_partialDeriv (n := 2) hh 1
  have hg10 : (∂[1] h) 0 = 0 := by simp [partialDeriv, hd]
  have hdg1 : fderiv ℝ (∂[1] h) 0 = 0 := by
    have h2 := norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 1)
      ((hh.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt (x := 0)) 1
    rw [h0 2 (by norm_num), norm_zero, norm_iteratedFDeriv_one] at h2
    exact norm_le_zero_iff.1 h2
  have hax1 : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → (∂[1] h) y = 0 := fun y hy0 hy1 ↦
    partialDeriv_one_eq_zero_of_axis (hh.differentiable (by norm_num)) hd haxis hy0 hy1
  obtain ⟨e2, -, -⟩ := abs_le_of_iteratedFDeriv_two_le hg1 hg10 hdg1 hax1 (R := R) (K := K)
    (fun z hz0 hz1 hzR ↦ (norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 2)
      (hh.contDiffAt (x := z)) 1).trans (hK z hz0 hz1 hzR)) hx hxR
  refine ⟨e0, ?_, e2⟩
  rw [← Real.norm_eq_abs]
  exact (norm_partialDeriv_le_norm_fderiv 0 h x).trans e1

/-! ### The jets of a state -/

/-- **The jet remainder** `G_j - D²_j G(0) q_j` of the component `j` of a state: the component
minus its quadratic jet at the origin, `D² = (∂_xy, ∂_xy, ∂_xx)` (`PerturbationState.originJet`)
and `q = (x₀ x₁, x₀ x₁, x₀²/2)` (`jetMonomial`). With it a component of `Ŵ₂` is its quadratic jet
plus a term of third order at the origin, the form in which the comparisons of Part I,
Section 6.4.9 use `Ŵ₂` near the origin (`abs_velocityTermDifference_component_le`). -/
def _root_.Boussinesq.BoundaryBlowup.PerturbationState.jetRemainder (G : PerturbationState)
    (j : Fin 3) (x : ℝ^2) : ℝ :=
  G.component j x - G.originJet j * jetMonomial j x

/-- The derivatives of the jet remainder: `∂ₖhⱼ = ∂ₖGⱼ - D²ⱼG(0) ∂ₖqⱼ` where `Gⱼ` is
differentiable. -/
theorem _root_.Boussinesq.BoundaryBlowup.PerturbationState.partialDeriv_jetRemainder
    (G : PerturbationState) (j : Fin 3) (k : Fin 2) {x : ℝ^2}
    (hG : DifferentiableAt ℝ (G.component j) x) :
    (∂[k] (G.jetRemainder j)) x =
      (∂[k] (G.component j)) x - G.originJet j * jetMonomialDeriv j k x := by
  have hq : DifferentiableAt ℝ (fun y ↦ G.originJet j * jetMonomial j y) x :=
    ((contDiff_jetMonomial j).differentiable (by norm_num) x).const_mul _
  change (∂[k] (fun y ↦ G.component j y - G.originJet j * jetMonomial j y)) x = _
  rw [partialDeriv_sub hG hq, partialDeriv_const_mul_fun]
  simp only [partialDeriv_jetMonomial]

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν₂ : ℝ}

/-- The quadratic jet `D²_j G(0)` of a state with `C⁴` components is at most `K₄` when the second
derivatives `D²G_i(0)` of all components are. -/
private theorem abs_originJet_le {G : PerturbationState} {K₄ : ℝ}
    (hC4 : ∀ j, ContDiff ℝ 4 (G.component j))
    (h2bd : ∀ i, ‖iteratedFDeriv ℝ 2 (G.component i) 0‖ ≤ K₄) (j : Fin 3) :
    |G.originJet j| ≤ K₄ := by
  have h2 : ∀ (i : Fin 3) (a b : Fin 2), |(∂[a] (∂[b] (G.component i))) 0| ≤ K₄ := by
    intro i a b
    have h := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [a, b] (f := G.component i)
      (x := 0) ((hC4 i).of_le (by norm_num)).contDiffAt
    change ‖(∂[a] (∂[b] (G.component i))) 0‖ ≤ _ at h
    rw [Real.norm_eq_abs] at h
    exact h.trans (h2bd i)
  have hc2 : ∀ (i : Fin 3) (a b : Fin 2), ContinuousAt (∂[a] (∂[b] (G.component i))) 0 :=
    fun i a b ↦ ((contDiff_partialDeriv (n := 0) (contDiff_partialDeriv (n := 1)
      ((hC4 i).of_le (by norm_num)) b) a).continuous).continuousAt
  fin_cases j
  · change |mixedDerivAtOrigin G.omega| ≤ K₄
    rw [mixedDerivAtOrigin, originLimit_eq (g := ∂[0] (∂[1] G.omega)) (hc2 0 0 1)]
    exact h2 0 0 1
  · change |mixedDerivAtOrigin G.eta| ≤ K₄
    rw [mixedDerivAtOrigin, originLimit_eq (g := ∂[0] (∂[1] G.eta)) (hc2 1 0 1)]
    exact h2 1 0 1
  · change |xxDerivAtOrigin G.xi| ≤ K₄
    rw [xxDerivAtOrigin, originLimit_eq (g := ∂[0] (∂[0] G.xi)) (hc2 2 0 0)]
    exact h2 2 0 0

/-- **The finite-rank part near the origin**: for every radius `R` there are `K ≥ 0` and `ν₁ ≥ 1`
such that for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, every history and every time of the bootstrap premise, and
for every component `j` of `Ŵ₂`: the jet `D²_j Ŵ₂(0)` is at most `K`, and on
the quadrant inside the radius `R`, `|Ŵ₂ⱼ| ≤ K x₀ r`, `|∂₀Ŵ₂ⱼ| ≤ K r`, `|∂₁Ŵ₂ⱼ| ≤ K x₀`, and the jet
remainder `hⱼ = Ŵ₂ⱼ - D²_j Ŵ₂(0) qⱼ` has `|hⱼ| ≤ K x₀ r²`, `|∂₀hⱼ| ≤ K r²`, `|∂₁hⱼ| ≤ K x₀ r`;
the second derivatives are `|∂ₗ∂ₖŴ₂ⱼ| ≤ K` and `|∂ₗ∂ₖhⱼ| ≤ K r`
(`norm_iteratedFDeriv_le_mul_pow_of_vanishing`); on the closed quadrant inside `R`,
`|Ŵ₂ⱼ| ≤ K r²`, `|DŴ₂ⱼ| ≤ K r`, `|D∂ₖŴ₂ⱼ| ≤ K`, `|hⱼ| ≤ K r³`, `|Dhⱼ| ≤ K r²`, `|D∂ₖhⱼ| ≤ K r`,
and `Ŵ₂ⱼ` vanishes on the axis.
The velocity comparisons on `Ŵ₂` take their bounds of `Ŵ₂` near the origin and on discs from this
statement (`InnerComparisons.exists_finiteRankVelocity`, `exists_velocityTermDifference_near`,
`exists_velocityTermDifference_far`). Proof:
the components are `C⁴` with uniform bounds (`exists_finiteRankPart_iteratedFDeriv_le`),
vanish to second order at the origin, are odd in `x₀` or vanish on the axis, and have the
quadratic jets `originJet` (`PerturbationState.hasQuadraticJet`), so the jets of order at most
two of `hⱼ` vanish (`VanishesToOrder.iteratedFDeriv_eq_zero`); the bounds with the factor `x₀`
are then `abs_le_of_iteratedFDeriv_two_le` and `abs_le_of_iteratedFDeriv_three_le`. -/
theorem SplitHistory.exists_finiteRankPart_jet_le (hP : P.Spec) (C : Certificates P D B)
    (R : ℝ) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ j,
        |(S.finiteRankPart P D χ ν t).originJet j| ≤ K ∧ (∀ x ∈ quadrant, ‖x‖ ≤ R →
          (|(S.finiteRankPart P D χ ν t).component j x| ≤ K * (x 0 * ‖x‖) ∧
            |(∂[0] ((S.finiteRankPart P D χ ν t).component j)) x| ≤ K * ‖x‖ ∧
            |(∂[1] ((S.finiteRankPart P D χ ν t).component j)) x| ≤ K * x 0) ∧
          (|(S.finiteRankPart P D χ ν t).jetRemainder j x| ≤ K * (x 0 * ‖x‖ ^ 2) ∧
            |(∂[0] ((S.finiteRankPart P D χ ν t).jetRemainder j)) x| ≤ K * ‖x‖ ^ 2 ∧
            |(∂[1] ((S.finiteRankPart P D χ ν t).jetRemainder j)) x| ≤ K * (x 0 * ‖x‖)) ∧
          ∀ k l : Fin 2,
            |(∂[l] (∂[k] ((S.finiteRankPart P D χ ν t).component j))) x| ≤ K ∧
            |(∂[l] (∂[k] ((S.finiteRankPart P D χ ν t).jetRemainder j))) x| ≤ K * ‖x‖) ∧
        (∀ y : ℝ^2, 0 ≤ y 0 → 0 ≤ y 1 → ‖y‖ ≤ R →
          |(S.finiteRankPart P D χ ν t).component j y| ≤ K * ‖y‖ ^ 2 ∧
          ‖fderiv ℝ ((S.finiteRankPart P D χ ν t).component j) y‖ ≤ K * ‖y‖ ∧
          (∀ k : Fin 2, ‖fderiv ℝ (∂[k] ((S.finiteRankPart P D χ ν t).component j)) y‖ ≤ K) ∧
          |(S.finiteRankPart P D χ ν t).jetRemainder j y| ≤ K * ‖y‖ ^ 3 ∧
          ‖fderiv ℝ ((S.finiteRankPart P D χ ν t).jetRemainder j) y‖ ≤ K * ‖y‖ ^ 2 ∧
          ∀ k : Fin 2,
            ‖fderiv ℝ (∂[k] ((S.finiteRankPart P D χ ν t).jetRemainder j)) y‖ ≤ K * ‖y‖) ∧
        ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → (S.finiteRankPart P D χ ν t).component j y = 0 := by
  obtain ⟨K₄, ν₁, hK₄, hν₁, hreg⟩ := SplitHistory.exists_finiteRankPart_iteratedFDeriv_le
    (χ := χ) (ν₂ := ν₂) hP C (le_refl 1)
  -- the third derivatives of the monomials on the disc
  have hQ : ∀ j, ∃ Q, 0 ≤ Q ∧ ∀ z ∈ Metric.closedBall (0 : ℝ^2) R,
      ‖iteratedFDeriv ℝ 3 (jetMonomial j) z‖ ≤ Q := fun j ↦ by
    obtain ⟨Q, hQ⟩ := (isCompact_closedBall (0 : ℝ^2) R).exists_bound_of_continuousOn
      ((contDiff_jetMonomial j).continuous_iteratedFDeriv (m := 3) le_rfl).continuousOn
    exact ⟨max Q 0, le_max_right _ _, fun z hz ↦ (hQ z hz).trans (le_max_left _ _)⟩
  choose Q hQ0 hQ using hQ
  set K := K₄ + K₄ * ∑ j, Q j with hKdef
  have hQs : ∀ j, Q j ≤ ∑ j, Q j := fun j ↦
    Finset.single_le_sum (f := Q) (fun j _ ↦ hQ0 j) (Finset.mem_univ j)
  have hK0 : 0 ≤ K := by
    have : 0 ≤ ∑ j, Q j := Finset.sum_nonneg fun j _ ↦ hQ0 j
    positivity
  have hK₄K : K₄ ≤ K := by
    have : 0 ≤ K₄ * ∑ j, Q j := mul_nonneg hK₄ (Finset.sum_nonneg fun j _ ↦ hQ0 j)
    linarith
  refine ⟨K, max ν₁ 1, hK0, le_max_right _ _, fun ν hν δ hδ S t ht j ↦ ?_⟩
  have hν₁ν : ν₁ ≤ ν := (le_max_left _ _).trans hν
  have hδ₁ : δ ≤ ν₁⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hS := ht.history.toIsSupportedHistory
  -- on `[0, t)` the nonlinear modes are below `(5, 10, 10)_k μ₆ E_*`: `γ_k ≤ (5, 10, 10)_k μ₆`
  have hmode : ∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k := by
    intro s hs k
    refine (ht.nonlinear_lt s (Ico_subset_Icc_self hs) k).trans_le ?_
    have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
    have h := mul_le_mul_of_nonneg_right (C.scalar.nonlinearMode_le k) hE0
    simpa [nonlinearModeBound] using h
  have hbd := fun j ↦ hreg ν hν₁ν δ hδ₁ S hS t ht.mem ht.energy_lt hmode j
  set G := S.finiteRankPart P D χ ν t with hG
  have hcoef := hS.split.continuousOn_coefficient_Icc ht.mem
  -- the symmetry, the axis and the quadratic jets of the components
  have hpar : ∀ j (x : ℝ^2), 0 ≤ x 1 →
      G.component j (coordinateReflection 0 x) = componentParity j * G.component j x :=
    fun j x hx ↦ FiniteRankData.duhamelSum_component_reflection C.spaceTime ht.mem.1 j hx
  have hξax : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → G.xi y = 0 := fun y hy0 hy1 ↦
    FiniteRankData.duhamelSum_component_eq_zero_of_forall ht.mem.1 2 fun m τ hτ ↦
      (C.spaceTime.even m τ hτ).2 y hy0 hy1
  have hoddax : ∀ j, j ≠ 2 → ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → G.component j y = 0 := by
    intro j hj y hy0 hy1
    have h := hpar j y hy1
    rw [coordinateReflection_zero_eq_self hy0] at h
    have hp : componentParity j = -1 := by
      fin_cases j <;> simp_all [componentParity]
    rw [hp] at h
    linarith
  have haxis : ∀ j (y : ℝ^2), y 0 = 0 → 0 ≤ y 1 → G.component j y = 0 := by
    intro j y hy0 hy1
    by_cases hj : j = 2
    · subst hj; exact hξax y hy0 hy1
    · exact hoddax j hj y hy0 hy1
  have hv2 : ∀ j, VanishesToOrder 2 (G.component j) :=
    fun j ↦ C.vanishesToOrder_duhamelSum_component ht.mem.1 hcoef j
  have hC4 : ∀ j, ContDiff ℝ 4 (G.component j) := fun j ↦ (hbd j).1
  have hval0 : ∀ j, G.component j 0 = 0 := fun j ↦ by
    have h : G.component j =O[𝓝[{x : ℝ^2 | 0 ≤ x 1}] 0] fun x ↦ ‖x - 0‖ ^ 2 := by
      simp only [sub_zero]; exact hv2 j
    exact h.eq_zero_of_norm_pow_within (by simp) (by norm_num)
  have hd0 : ∀ j, fderiv ℝ (G.component j) 0 = 0 := fun j ↦
    (hv2 j).fderiv_eq_zero ((hC4 j).differentiable (by norm_num) 0)
  have hHU : UniqueDiffWithinAt ℝ {x : ℝ^2 | 0 ≤ x 1} 0 :=
    PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1 0 (by simp)
  have hpw0 : ∀ j, partialDerivWithin 0 (G.component j) {x | 0 ≤ x 1} 0 = 0 := fun j ↦ by
    rw [((hC4 j).differentiable (by norm_num) 0).partialDerivWithin_eq 0 hHU]
    simp [partialDeriv, hd0 j]
  have hodd : ∀ j, j ≠ 2 → IsTangentiallyOdd (G.component j) := by
    intro j hj x hx
    rw [hpar j x hx]
    fin_cases j <;> simp [componentParity] at hj ⊢
  have hjet := PerturbationState.hasQuadraticJet (G := G)
    (fun j ↦ ((hC4 j).of_le (by norm_num)).contDiffOn) (hodd 0 (by decide)) (hodd 1 (by decide))
    (fun x hx ↦ by simpa [componentParity] using hpar 2 x hx) hξax (hpw0 0) (hpw0 1) j
  -- the jet is at most `K₄`
  have ha₄ : |G.originJet j| ≤ K₄ :=
    abs_originJet_le hC4 (fun i ↦ (hbd i).2.1 2 (by norm_num) 0 (by simp)) j
  have ha : |G.originJet j| ≤ K := ha₄.trans hK₄K
  -- the jet remainder
  set h := G.jetRemainder j with hhdef
  have hh3 : ContDiff ℝ 3 h :=
    ((hC4 j).of_le (by norm_num)).sub (contDiff_const.mul (contDiff_jetMonomial j))
  have hh0 : ∀ k < 3, iteratedFDeriv ℝ k h 0 = 0 :=
    hjet.value.iteratedFDeriv_eq_zero (hh3.of_le (by norm_num))
  have hhax : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → h y = 0 := fun y hy0 hy1 ↦ by
    simp only [hhdef, PerturbationState.jetRemainder, haxis j y hy0 hy1,
      jetMonomial_eq_zero_of_axis j hy0, mul_zero, sub_zero]
  have hh3K : ∀ z : ℝ^2, 0 ≤ z 0 → 0 ≤ z 1 → ‖z‖ ≤ R → ‖iteratedFDeriv ℝ 3 h z‖ ≤ K := by
    intro z _ hz1 hzR
    have hzB : z ∈ Metric.closedBall (0 : ℝ^2) R := mem_closedBall_zero_iff.2 hzR
    have hsm : iteratedFDeriv ℝ 3 (fun y ↦ G.originJet j * jetMonomial j y) z =
        G.originJet j • iteratedFDeriv ℝ 3 (jetMonomial j) z := by
      have := iteratedFDeriv_const_smul_apply' (a := G.originJet j) (f := jetMonomial j)
        (x := z) (contDiff_jetMonomial j).contDiffAt
      simpa [smul_eq_mul] using this
    have hsub : iteratedFDeriv ℝ 3 h z = iteratedFDeriv ℝ 3 (G.component j) z -
        iteratedFDeriv ℝ 3 (fun y ↦ G.originJet j * jetMonomial j y) z :=
      fun_iteratedFDeriv_sub_apply ((hC4 j).of_le (by norm_num)).contDiffAt
        (contDiff_const.mul (contDiff_jetMonomial j)).contDiffAt
    rw [hsub, hsm]
    have hG3 := (hbd j).2.1 3 (by norm_num) z hz1
    have hq3 := hQ j z hzB
    calc ‖iteratedFDeriv ℝ 3 (G.component j) z - G.originJet j • iteratedFDeriv ℝ 3
          (jetMonomial j) z‖
        ≤ ‖iteratedFDeriv ℝ 3 (G.component j) z‖ +
          |G.originJet j| * ‖iteratedFDeriv ℝ 3 (jetMonomial j) z‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ K₄ + K₄ * Q j := by
          gcongr
      _ ≤ K := by
          rw [hKdef]
          have := mul_le_mul_of_nonneg_left (hQs j) hK₄
          linarith
  -- Taylor on the closed quadrant inside `R`, which is star-shaped at the origin: the derivatives
  -- of order `m` of `Ŵ₂ⱼ` are at most `K r^{2-m}` and those of `hⱼ` at most `K r^{3-m}`
  have hSc : StarConvex ℝ 0 {z : ℝ^2 | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ ‖z‖ ≤ R} := by
    intro y hy a b _ hb hab
    simp only [Set.mem_ofPred_eq, smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hb] at hy ⊢
    refine ⟨mul_nonneg hb hy.1, mul_nonneg hb hy.2.1, ?_⟩
    have : b * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith [hy.2.2]
  have hG0 : ∀ k < 2, iteratedFDeriv ℝ k (G.component j) 0 = 0 := by
    intro k hk
    interval_cases k
    · ext m; simp [hval0 j]
    · rw [← norm_eq_zero, norm_iteratedFDeriv_one, hd0 j, norm_zero]
  have hG2 : ∀ z ∈ {z : ℝ^2 | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ ‖z‖ ≤ R},
      ‖iteratedFDeriv ℝ 2 (G.component j) z‖ ≤ K := fun z hz ↦
    ((hbd j).2.1 2 (by norm_num) z hz.2.1).trans hK₄K
  have hvG := fun (m : ℕ) (hm : m ≤ 2) (y : ℝ^2) (hy : y ∈ {z : ℝ^2 | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧
      ‖z‖ ≤ R}) ↦ PDE.Analysis.norm_iteratedFDeriv_le_mul_pow_of_vanishing (n := 2)
    ((hC4 j).of_le (by norm_num)) hSc hG0 hG2 hm hy
  have hvh := fun (m : ℕ) (hm : m ≤ 3) (y : ℝ^2) (hy : y ∈ {z : ℝ^2 | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧
      ‖z‖ ≤ R}) ↦ PDE.Analysis.norm_iteratedFDeriv_le_mul_pow_of_vanishing (n := 3) hh3 hSc hh0
    (fun z hz ↦ hh3K z hz.1 hz.2.1 hz.2.2) hm hy
  refine ⟨ha, fun x hx hxR ↦ ⟨?_, ?_, fun k l ↦ ⟨?_, ?_⟩⟩, fun y hy0 hy1 hyR ↦ ?_, haxis j⟩
  rotate_left 4
  -- the bounds on the closed quadrant inside `R`
  · have hy : y ∈ {z : ℝ^2 | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ ‖z‖ ≤ R} := ⟨hy0, hy1, hyR⟩
    have e0 := hvG 0 (by norm_num) y hy
    have e1 := hvG 1 (by norm_num) y hy
    have f0 := hvh 0 (by norm_num) y hy
    have f1 := hvh 1 (by norm_num) y hy
    have f2 := hvh 2 (by norm_num) y hy
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at e0 f0
    rw [norm_iteratedFDeriv_one] at e1 f1
    refine ⟨by simpa using e0, by simpa using e1, fun k ↦ ?_, by simpa using f0, by simpa using f1,
      fun k ↦ ?_⟩
    · have h2 := norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 1)
        (((hC4 j).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).contDiffAt (x := y)) k
      rw [norm_iteratedFDeriv_one] at h2
      exact h2.trans (hG2 y hy)
    · have h2 := norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (m := 1)
        ((hh3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt (x := y)) k
      rw [norm_iteratedFDeriv_one] at h2
      exact h2.trans (f2.trans_eq (by norm_num))
  -- the components and then the jet remainders on the quadrant, with the factor `x₀`
  · exact abs_le_of_iteratedFDeriv_two_le ((hC4 j).of_le (by norm_num)) (hval0 j) (hd0 j)
      (haxis j) (fun z _ hz1 _ ↦ ((hbd j).2.1 2 (by norm_num) z hz1).trans hK₄K) hx hxR
  · exact abs_le_of_iteratedFDeriv_three_le hh3 hh0 hhax hh3K hx hxR
  -- the second derivatives of the components and then of the jet remainders
  · have h2 := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [l, k] (f := G.component j)
      (x := x) ((hC4 j).of_le (by norm_num)).contDiffAt
    change ‖(∂[l] (∂[k] (G.component j))) x‖ ≤ _ at h2
    rw [Real.norm_eq_abs] at h2
    exact (h2.trans ((hbd j).2.1 2 (by norm_num) x hx.2.le)).trans hK₄K
  · have hv := hvh 2 (by norm_num) x ⟨hx.1.le, hx.2.le, hxR⟩
    have h2 := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [l, k] (f := h) (x := x)
      (hh3.of_le (by norm_num)).contDiffAt
    change ‖(∂[l] (∂[k] h)) x‖ ≤ _ at h2
    rw [Real.norm_eq_abs] at h2
    refine h2.trans (hv.trans_eq ?_)
    norm_num
/-! ### The ranges of the nonlinear modes -/

/-- **The ranges of the nonlinear modes on a disc**: `|f_{χ,j}| ≤ K` and `|∂ₖ f_{χ,j}| ≤ K` inside
the radius `R`, for the diagonal components `f_{χ,j}` of the three ranges.
`exists_velocityTermDifference_far` uses it for the jet correction away from the origin, where no
cancellation is needed. Proof: the components are `C¹` and a closed disc is compact. -/
theorem exists_abs_nonlinearRange_le (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ j, ∀ y : ℝ^2, ‖y‖ ≤ R →
      |(nonlinearRange j).component j y| ≤ K ∧
        ∀ k : Fin 2, |(∂[k] ((nonlinearRange j).component j)) y| ≤ K := by
  have hb : ∀ g : ℝ^2 → ℝ, Continuous g → ∃ K, 0 ≤ K ∧ ∀ y : ℝ^2, ‖y‖ ≤ R → |g y| ≤ K := by
    intro g hg
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ^2) R).exists_bound_of_continuousOn
      hg.continuousOn
    refine ⟨max K 0, le_max_right _ _, fun y hy ↦ ?_⟩
    have h := hK y (mem_closedBall_zero_iff.2 hy)
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hone : ∀ j : Fin 3, ∃ K, 0 ≤ K ∧ ∀ y : ℝ^2, ‖y‖ ≤ R →
      |(nonlinearRange j).component j y| ≤ K ∧
        ∀ k : Fin 2, |(∂[k] ((nonlinearRange j).component j)) y| ≤ K := by
    intro j
    have hc : ContDiff ℝ 1 ((nonlinearRange j).component j) :=
      (contDiff_nonlinearRange j j).of_le (by simp)
    obtain ⟨K₀, hK₀, h₀⟩ := hb _ hc.continuous
    obtain ⟨K₁, hK₁, h₁⟩ := hb _ (contDiff_partialDeriv (n := 0) hc 0).continuous
    obtain ⟨K₂, hK₂, h₂⟩ := hb _ (contDiff_partialDeriv (n := 0) hc 1).continuous
    refine ⟨K₀ + K₁ + K₂, by positivity, fun y hy ↦ ⟨by linarith [h₀ y hy],
      Fin.forall_fin_two.2 ⟨by linarith [h₁ y hy], by linarith [h₂ y hy]⟩⟩⟩
  choose K hK0 hK using hone
  have hKs : ∀ j, K j ≤ ∑ j, K j := fun j ↦
    Finset.single_le_sum (f := K) (fun j _ ↦ hK0 j) (Finset.mem_univ j)
  exact ⟨∑ j, K j, Finset.sum_nonneg fun j _ ↦ hK0 j, fun j y hy ↦
    ⟨(hK j y hy).1.trans (hKs j), fun k ↦ ((hK j y hy).2 k).trans (hKs j)⟩⟩

end Euler.BoundaryBlowup
