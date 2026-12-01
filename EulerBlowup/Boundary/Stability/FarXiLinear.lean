/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.PlanarTables
public import EulerBlowup.Boundary.Stability.WeightTransport
public import BoussinesqBlowup.Boundary.FiniteRank.KernelJets
public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds
public import BoussinesqBlowup.Boundary.Stability.HolderLargeDistance
public import PDE.Analysis.Calculus.HolderProduct
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# The linear two-point estimate of `η₁`, `ξ₁` on the pairs reaching far

## Motivation

Beyond the circle `|x| = ν/2` the energy of the Euler bootstrap controls `ξ₁` only with weights
that are not singular at the axis. Does the linear part of the Boussinesq two-point (Hölder)
estimate of `η₁` and `ξ₁` still hold on the pairs of points that reach beyond the circle, and
with which error? (step 4 of the Euler outline, the comparison of Part I, Section 6.4.8;
questions `bb-steps` and `bb-euler`)

## The idea

For 3D Euler the energy `E_{4,m}` replaces the weights of `ξ₁` beyond `|x| = ν/2` by the far
weights `p₆₅ |x|^{1/7}` and `p₉₂ |x|^{α_{g,n}}` (`modifiedEnergy₄`), which carry no factor
`|x₁|^{-1/2}`. The Boussinesq two-point estimate (D.12)-(D.16) of the components `η₁` and `ξ₁`
reads the weighted sup values of `J = ξ₁ ψ₃` at the endpoints, so on the pairs reaching
`|x| ≥ ν/2` (the pairs `(x, z)` with `max(|x|, |z|) ≥ ν/2`) it does not apply as it stands. Chen
and Hou, Part I, Section 6.4.8, show that the difference of the estimates is perturbative. This
module proves it for the linear part of the two-point forcing, the damping difference and the
bad terms of the modified system (`linearHolderForcing`). The argument has three steps.

1. **What the energy still gives.** The growing weight of `ξ₁` in `E_{4,m}` is at least
   `p₉₂ |y|^{α_{g,n}}` everywhere, inside and outside `|y| = ν/2`, and `ψ₃ ≤ 2 |y|^{1/6}` beyond
   the unit circle. So `E_{4,m}(W₁, W) ≤ E` gives
   `|ξ₁ ψ₃|(y) ≤ 2 (μ_{g,3} p₉₂)⁻¹ |y|^{1/6 - α_{g,n}} E` for `|y| ≥ 1`, which decays at least
   like `|y|^{-1/6}` because `α_{g,n} ≥ 1/3`, and `|ξ₁ ψ₃| ≤ farXiBound E` on the quadrant.
2. **The profile coefficients.** From `P.Spec`: `|∇ū^N| ≲ ⟨y⟩^{ᾱ}` with `ᾱ < -1/3`, and `∇ū^N`
   is Lipschitz; the transport field `c̄_l x + ū^N` grows at most linearly from the axis and
   from the wall and has bounded derivatives; the damping `d^num_{j,L}(ψⱼ)` is bounded on the
   quadrant and Lipschitz away from the origin.
3. **The comparison with `(ω₁, η₁, 0)`.** The nonlocal terms of the linear forcing read only
   `ω₁`. So the linear forcing of `W₁` minus the linear forcing of `(ω₁, η₁, 0)` with the same
   stream is the coupling `-v̄^N_x ξ₁` in the equation of `η₁`, the damping difference of `ξ₁`
   in the equation of `ξ₁`, and zero in the equation of `ω₁`. The state `(ω₁, η₁, 0)` is
   controlled by `E_{4,m}` at every pair, so the Boussinesq estimate bounds its linear forcing
   by `linearHolderBound`. The two differences are at most `K E ν^{-1/6}` on a pair reaching
   `|x| ≥ ν/2`. As in the paper, the pair has separated radii (one point lies within half the
   larger radius; then `|x - z|` is large and the gap weight `g(x - z) ≲ |x - z|^{-1/2}` is
   small) or comparable radii (both points are far; there `-v̄^N_x` and `J` decay, and the
   coefficients are Lipschitz at short distance).

## Main results

* `exists_holderScale_mul_abs_linearHolderForcing_le_far`: there is `K ≥ 0` with
  `μ_{h,j} |linear forcing of W₁| ≤ linearHolderBound + K E ν^{-1/6}` for every component, every
  base point and every pair of distinct points of the quadrant with `max(|x|, |z|) ≥ ν/2` (all
  profiles with `P.Spec`; all velocity approximations and budgets with `VelocityCertificates`
  and `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`; all `ν ≥ 8`; all states with `E_{4,m}(W₁, W) ≤ E` and `ω₁` odd
  with a half-plane stream). The constant `K` exists and is chosen before the velocity
  approximation, `ν`, `E`, the state and the pair.
* `abs_xi_mul_holderWeight_le_of_one_le` and `abs_xi_mul_holderWeight_le`: the two bounds of
  `ξ₁ ψ₃` of step 1, with the constants `farXiConstant = 2 (μ_{g,3} p₉₂)⁻¹` and
  `farXiBound = farXiConstant + 3` (all states with `E_{4,m}(W₁, W) ≤ E`; all `ν` for the first
  bound, all `ν ≥ 2` for the second).
* `FrozenProfile.Spec.exists_abs_numericalVelocityDeriv_le`,
  `FrozenProfile.Spec.exists_numericalTransport_bounds` and
  `FrozenProfile.Spec.exists_dampingCoefficient_holderWeight_le`: the bounds of `∇ū^N`, of the
  transport field and of the damping of step 2 (all profiles with `P.Spec`; the constants
  exist).
* `holderGap_mul_abs_mul_sub_mul_le_of_far` and `holderGap_mul_abs_sub_mul_le_of_far`: the two
  pair estimates of step 3 in a general form, for a coefficient `κ` or `d` and a function `J`
  with the bounds of steps 1 and 2 (all such functions; all pairs of distinct points of the
  quadrant with `|a| ≥ 4`, respectively `max(|x|, |z|) ≥ 4`).
* `FrozenProfile.linearHolderForcing_sub_withoutXi`: the linear forcing of `W₁` minus the linear
  forcing of `(ω₁, η₁, 0)` (all profiles, velocity approximations and states, all pairs of
  points other than the origin).
* `isHolderPairControlled_withoutXi_of_modifiedEnergy₄`: `E_{4,m}(W₁, W) ≤ E` controls the state
  `(ω₁, η₁, 0)` at every pair of the quadrant (all states, all `ν`).

## Relations

The module uses the energy `modifiedEnergy₄` with `farWeight_le` (`ModifiedEnergy.lean`); the
bounds from the energy `abs_mul_weight_le_of_modifiedEnergy₄` (`OnePointBounds.lean`),
`holderScale_mul_weightedHolder_le_modifiedEnergy₄`,
`abs_component_mul_decayWeight_le_of_modifiedEnergy₄` (`TwoPointBounds.lean`) and
`energy₃_vorticity_le_modifiedEnergy₄` (`FiniteRankBounds.lean`); the Boussinesq linear estimate
`FrozenProfile.holderScale_mul_abs_linearHolderForcing_le` with the decomposition
`FrozenProfile.modifiedBadTerm_mul_holderWeight` of the bad terms
(`BoussinesqBlowup/Boundary/Stability/HolderLinear.lean`); the increment
`abs_holderWeightTransport_sub_le` of the weight transport (`WeightTransport.lean`); and the
bounds `holderGap_le_div_sqrt`, `holderGap_mul_sqrt_norm_le` of the gap weight
(`BoussinesqBlowup/Boundary/Stability/HolderLargeDistance.lean`). The profile enters through the
fields `numericalStream_decay`, `numericalStream_regular`, `numericalStream_odd`,
`numericalStream_boundary` and `farFieldExponent_mem` of `FrozenProfile.Spec`.

`exists_twoPointFar` (`FarXiForcing.lean`) uses
`exists_holderScale_mul_abs_linearHolderForcing_le_far` at `E = E_*` for the linear half of the
field `far` of `TwoPointComparisons`; the nonlinear half of that field is proved in
`FarXiForcing.lean`, which also uses `farXiConstant` and
`abs_xi_mul_holderWeight_le_of_one_le`. `CouplingCross.lean` uses the two bounds of `ξ₁ ψ₃` and
`farXiBound` for the `η` component of the cross term of the couplings
(`isComponentBounded_couplingCross_one`). `FarXiVelocity.lean` uses
`FrozenProfile.Spec.exists_norm_iteratedFDeriv_numericalStream_le`,
`FrozenProfile.Spec.norm_iteratedFDeriv_two_numericalStream_sub_le` and the two lemmas
`holderGap_le_mul_rpow_of_le_norm`, `holderGap_mul_le_of_le_mul_norm` on the gap weight; the
first of these lemmas is also used in `FarXiForcing.lean` and `CouplingCross.lean`. No other
module uses the two pair estimates, the three theorems on the profile coefficients,
`FrozenProfile.linearHolderForcing_sub_withoutXi` or
`isHolderPairControlled_withoutXi_of_modifiedEnergy₄`: they serve the first result of the list.
`isHolderPairControlled_of_modifiedEnergy₄` (`TwoPointBounds.lean`) is the control of `W₁`
itself, for the vorticity component at every pair and for all components inside `|x| < ν/2`.

## What stays open

`P.Spec` is a hypothesis. The velocity certificates `VelocityCertificates A v` and the bound
`γ ≤ (1/τ₁, g₁(0, 1)/τ₁)` on their parameters are hypotheses of the first result;
`exists_twoPointFar` takes them from the bundle (the field `VelocityEstimates.velocity` and
`Certificates.holderLinear`). The constant `K` and the constants of the profile coefficients are
not computed: they depend on the constant of the field `numericalStream_decay` of `P.Spec`,
which is given by an existence statement. The nonlinear part of the two-point forcing on the
pairs reaching far is not treated here: see `FarXiForcing.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.74), (6.75), Section 6.4.8,
  (D.12)-(D.15).
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow
open scoped ENNReal Topology

set_option linter.missingDocs true

namespace Boussinesq.BoundaryBlowup.FrozenProfile.Spec

variable {P : FrozenProfile}

/-- **The second and third derivatives of `φ̄^N`** on the open upper half-plane, from (Decay):
`‖D²φ̄^N(y)‖ ≤ C ⟨y⟩^{ᾱ}` and `‖D³φ̄^N(y)‖ ≤ C`. -/
theorem exists_norm_iteratedFDeriv_numericalStream_le (hP : P.Spec) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ upperHalfPlane,
      ‖iteratedFDeriv ℝ 2 P.numericalStream y‖ ≤ C * (1 + ‖y‖) ^ P.farFieldExponent ∧
        ‖iteratedFDeriv ℝ 3 P.numericalStream y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hP.numericalStream_decay
  have hα := hP.farFieldExponent_mem
  refine ⟨|C|, abs_nonneg C, fun y hy ↦ ⟨?_, ?_⟩⟩
  · have h := hC 2 (by norm_num) y hy
    have e : (2 : ℝ) + P.farFieldExponent - ((2 : ℕ) : ℝ) = P.farFieldExponent := by
      push_cast; ring
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · have h := hC 3 (by norm_num) y hy
    have h1 : (1 + ‖y‖) ^ (2 + P.farFieldExponent - ((3 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y])
        (by push_cast; linarith [hα.2])
    have h0 : (0 : ℝ) ≤ (1 + ‖y‖) ^ (2 + P.farFieldExponent - ((3 : ℕ) : ℝ)) := by positivity
    calc _ ≤ C * (1 + ‖y‖) ^ (2 + P.farFieldExponent - ((3 : ℕ) : ℝ)) := h
      _ ≤ |C| * (1 + ‖y‖) ^ (2 + P.farFieldExponent - ((3 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) h0
      _ ≤ |C| := mul_le_of_le_one_right (abs_nonneg C) h1

/-- On the open upper half-plane `∂ₖ ū^N_l` is a value of `D²φ̄^N` on two coordinate directions,
with the sign `(-1, 1)_l`: `ū^N = (-∂₁φ̄^N, ∂₀φ̄^N)`. -/
theorem numericalVelocityDeriv_eq_iteratedFDeriv (hP : P.Spec) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) (k l : Fin 2) :
    P.numericalVelocityDeriv k l y = (![-1, 1] l : ℝ) * iteratedFDeriv ℝ 2 P.numericalStream y
      ![EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single (![1, 0] l) (1 : ℝ)] := by
  have hφ : ContDiffAt ℝ 2 P.numericalStream y :=
    (hP.numericalStream_regular.contDiffOn.contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).of_le (by norm_num)
  rw [P.numericalVelocityDeriv_eqOn k l hy]
  fin_cases l
  · have hfun : (fun z ↦ planarStreamVelocity P.numericalStream z 0) =
        -fun z ↦ (∂[(1 : Fin 2)] P.numericalStream) z := by funext z; simp
    change (∂[k] fun z ↦ planarStreamVelocity P.numericalStream z 0) y = (-1 : ℝ) *
      iteratedFDeriv ℝ 2 P.numericalStream y
        ![EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)]
    rw [hfun, partialDeriv_neg, secondPartialDeriv_eq_iteratedFDeriv_apply k 1 hφ]
    simp
  · have hfun : (fun z ↦ planarStreamVelocity P.numericalStream z 1) =
        fun z ↦ (∂[(0 : Fin 2)] P.numericalStream) z := by funext z; simp
    change (∂[k] fun z ↦ planarStreamVelocity P.numericalStream z 1) y = (1 : ℝ) *
      iteratedFDeriv ℝ 2 P.numericalStream y
        ![EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)]
    rw [hfun, secondPartialDeriv_eq_iteratedFDeriv_apply k 0 hφ, one_mul]

/-- **`D²φ̄^N` is Lipschitz** on the open upper half-plane with the bound of `D³φ̄^N`. -/
theorem norm_iteratedFDeriv_two_numericalStream_sub_le (hP : P.Spec) {C : ℝ}
    (hC : ∀ y ∈ upperHalfPlane, ‖iteratedFDeriv ℝ 3 P.numericalStream y‖ ≤ C) {x z : ℝ^2}
    (hx : x ∈ upperHalfPlane) (hz : z ∈ upperHalfPlane) :
    ‖iteratedFDeriv ℝ 2 P.numericalStream x - iteratedFDeriv ℝ 2 P.numericalStream z‖ ≤
      C * ‖x - z‖ := by
  have hU : IsOpen (upperHalfPlane : Set (ℝ^2)) := isOpen_upperHalfPlane
  have hF : ContDiffOn ℝ 4 P.numericalStream upperHalfPlane :=
    hP.numericalStream_regular.contDiffOn.mono
      Boussinesq.upperHalfPlane_subset_closed
  have h := PDE.Analysis.norm_iteratedFDerivWithin_sub_le_of_convex convex_upperHalfPlane
    hU.uniqueDiffOn hF
    (j := 2) (by norm_num) (M := C) (fun y hy ↦ by
      rw [iteratedFDerivWithin_of_isOpen 3 hU hy]; exact hC y hy) hx hz
  rwa [iteratedFDerivWithin_of_isOpen 2 hU hx, iteratedFDerivWithin_of_isOpen 2 hU hz] at h

/-- A value of a bilinear form on two coordinate directions is at most its norm. -/
private theorem abs_apply_single_le (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ^2) ℝ)
    (a b : Fin 2) :
    |A ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)]| ≤ ‖A‖ := by
  have h := A.le_opNorm ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)]
  simpa [Fin.prod_univ_two] using h

/-- **The gradient of the profile velocity** on the open upper half-plane:
`|∂ₖū^N_l(y)| ≤ C ⟨y⟩^{ᾱ}` and `|∂ₖū^N_l(x) - ∂ₖū^N_l(z)| ≤ C |x - z|`, with `1 + |y|` for `⟨y⟩`.
These are the decay and the Lipschitz bound of the coupling coefficient `-v̄^N_x` and of the rate
`ū^N_x` in the dampings, which the far estimates of this module need. Proof: `∂ₖū^N_l` is a value
of `D²φ̄^N` on two coordinate directions (`numericalVelocityDeriv_eq_iteratedFDeriv`); `D²φ̄^N`
decays by (Decay) and is Lipschitz with the bound of `D³φ̄^N`. -/
theorem exists_abs_numericalVelocityDeriv_le (hP : P.Spec) :
    ∃ C, 0 ≤ C ∧ ∀ k l : Fin 2, (∀ y ∈ upperHalfPlane,
      |P.numericalVelocityDeriv k l y| ≤ C * (1 + ‖y‖) ^ P.farFieldExponent) ∧
      ∀ x ∈ upperHalfPlane, ∀ z ∈ upperHalfPlane,
        |P.numericalVelocityDeriv k l x - P.numericalVelocityDeriv k l z| ≤ C * ‖x - z‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_numericalStream_le hP
  refine ⟨C, hC0, fun k l ↦ ⟨fun y hy ↦ ?_, fun x hx z hz ↦ ?_⟩⟩
  · rw [numericalVelocityDeriv_eq_iteratedFDeriv hP hy, abs_mul]
    have hs : |(![-1, 1] l : ℝ)| = 1 := by fin_cases l <;> simp
    rw [hs, one_mul]
    exact (abs_apply_single_le _ _ _).trans (hC y hy).1
  · rw [numericalVelocityDeriv_eq_iteratedFDeriv hP hx,
      numericalVelocityDeriv_eq_iteratedFDeriv hP hz, ← mul_sub, abs_mul]
    have hs : |(![-1, 1] l : ℝ)| = 1 := by fin_cases l <;> simp
    rw [hs, one_mul]
    have h := (abs_apply_single_le (iteratedFDeriv ℝ 2 P.numericalStream x -
      iteratedFDeriv ℝ 2 P.numericalStream z) k (![1, 0] l)).trans
      (norm_iteratedFDeriv_two_numericalStream_sub_le hP (fun y hy ↦ (hC y hy).2) hx hz)
    simpa using h

/-- `φ̄^N` vanishes on the vertical half-axis, by its oddness in `x₀`. -/
private theorem numericalStream_axis (hP : P.Spec) {q : ℝ^2} (hq0 : q 0 = 0) (hq1 : 0 ≤ q 1) :
    P.numericalStream q = 0 := by
  have hr : PDE.Common.coordinateReflection (0 : Fin 2) q = q := by
    ext j
    fin_cases j
    · simp [PDE.Common.coordinateReflection_apply_same, hq0]
    · simp [PDE.Common.coordinateReflection_apply_of_ne]
  have h := hP.numericalStream_odd q hq1
  rw [hr] at h
  linarith

/-- **The numerical transport field `c̄_l x + ū^N`** is `C¹` on the open quadrant, grows at most
linearly from the axis and the wall, `|bₗ(y)| ≤ ε yₗ`, and has bounded coordinate derivatives,
`|∂ₖbₗ| ≤ ε`. A field with these three properties transports a Hölder weight at a rate that is
bounded and Lipschitz away from the origin (`abs_holderWeightTransport_le`,
`abs_holderWeightTransport_sub_le`); the bounds of the damping below follow from this. Proof:
`ū^N₀` vanishes on the axis and `ū^N₁` on the wall, so the mean value theorem applies on the
segment to the axis and on the segment to the wall, and `|∇ū^N| ≤ C` by (Decay). -/
theorem exists_numericalTransport_bounds (hP : P.Spec) :
    ∃ ε, 0 ≤ ε ∧ ∀ y ∈ quadrant, ContDiffAt ℝ 1 P.numericalTransport y ∧
      (|P.numericalTransport y 0| ≤ ε * y 0 ∧ |P.numericalTransport y 1| ≤ ε * y 1) ∧
      ∀ k l : Fin 2, |(∂[k] fun w ↦ P.numericalTransport w l) y| ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_numericalVelocityDeriv_le hP
  have hα := hP.farFieldExponent_mem
  -- `|∇ū^N| ≤ C` on the open upper half-plane, since the exponent `ᾱ` is negative
  have hCb : ∀ k l : Fin 2, ∀ y ∈ upperHalfPlane, |P.numericalVelocityDeriv k l y| ≤ C :=
    fun k l y hy ↦ ((hC k l).1 y hy).trans (mul_le_of_le_one_right hC0
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith [hα.2])))
  set H : Set (ℝ^2) := {y | 0 ≤ y 1}
  have hU : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hφ : ContDiffOn ℝ 4 P.numericalStream H := hP.numericalStream_regular.contDiffOn
  -- the components of `ū^N = (-∂₁φ̄^N, ∂₀φ̄^N)` are `C¹` on the closed upper half-plane
  have hv : ∀ l : Fin 2, ContDiffOn ℝ 1 (fun y ↦ P.numericalVelocity y l) H := by
    intro l
    fin_cases l
    · have h := (hφ.partialDerivWithin (m := 1) 1 hU (by norm_num)).neg
      refine h.congr fun y _ ↦ ?_
      simp [FrozenProfile.numericalVelocity, H]
    · have h := hφ.partialDerivWithin (m := 1) 0 hU (by norm_num)
      refine h.congr fun y _ ↦ ?_
      simp [FrozenProfile.numericalVelocity, H]
  refine ⟨|P.spatialRate| + C, by positivity, fun y hy ↦ ⟨?_, ⟨?_, ?_⟩, fun k l ↦ ?_⟩⟩
  -- the field is `C¹` at `y`: near `y`, `ū^N = ∇^⊥φ̄^N` with `φ̄^N` of class `C²`
  · have hH :=
      FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy.2)
    have h2 : ContDiffAt ℝ (1 + 1) P.numericalStream y := (hφ.contDiffAt hH).of_le (by norm_num)
    have hu : ContDiffAt ℝ 1 P.numericalVelocity y :=
      (contDiffAt_planarStreamVelocity h2).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hy.2) fun w hw ↦
          P.numericalVelocity_eqOn hw)
    exact (contDiffAt_id.const_smul P.spatialRate).add hu
  · -- `ū^N₀ = x₀ ∂₀ū^N₀` at a point of the horizontal segment to the axis
    have h0 : P.numericalVelocity !₂[0, y 1] 0 = 0 := by
      have hp : (0 : ℝ) ≤ (!₂[0, y 1] : ℝ^2) 1 := by simpa using hy.2.le
      simp only [FrozenProfile.numericalVelocity, PiLp.toLp_apply, Matrix.cons_val_zero,
        neg_eq_zero]
      exact partialDerivWithin_eq_zero_of_ray 1 hp ((hφ.differentiableOn (by norm_num)) _ hp)
        fun t ht ↦ numericalStream_axis hP (by simp) (by simp; linarith [hy.2])
    obtain ⟨s, hs, hEq⟩ := exists_eq_mul_partialDerivWithin_zero (hv 0) hy h0
    have hw : (!₂[s * y 0, y 1] : ℝ^2) ∈ upperHalfPlane := by
      rw [Euler.BoundaryBlowup.upperHalfPlane_eq_setOf]; simpa using hy.2
    have hd := hCb 0 0 _ hw
    rw [FrozenProfile.numericalVelocityDeriv] at hd
    have e : P.numericalTransport y 0 = P.spatialRate * y 0 + P.numericalVelocity y 0 := by
      simp [FrozenProfile.numericalTransport]
    rw [e, hEq]
    calc |P.spatialRate * y 0 + y 0 * partialDerivWithin 0 (fun y ↦ P.numericalVelocity y 0) H
          !₂[s * y 0, y 1]| ≤ |P.spatialRate| * y 0 + y 0 * C := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos hy.1]
          · rw [abs_mul, abs_of_pos hy.1]
            exact mul_le_mul_of_nonneg_left hd hy.1.le
      _ = (|P.spatialRate| + C) * y 0 := by ring
  · -- `ū^N₁ = x₁ ∂₁ū^N₁` at a point of the vertical segment to the wall
    have h0 : P.numericalVelocity !₂[y 0, 0] 1 = 0 := by
      have hp : (0 : ℝ) ≤ (!₂[y 0, 0] : ℝ^2) 1 := by simp
      simp only [FrozenProfile.numericalVelocity, PiLp.toLp_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      refine partialDerivWithin_eq_zero_of_ray 0 hp ((hφ.differentiableOn (by norm_num)) _ hp)
        fun t ht ↦ ?_
      have hb := hP.numericalStream_boundary (y 0 + t)
      convert hb using 2
      ext i; fin_cases i <;> simp [horizontalBoundaryPoint]
    obtain ⟨s, hs, hEq⟩ := exists_eq_mul_partialDerivWithin_one (hv 1) hy h0
    have hw : (!₂[y 0, s * y 1] : ℝ^2) ∈ upperHalfPlane := by
      rw [Euler.BoundaryBlowup.upperHalfPlane_eq_setOf]; simpa using mul_pos hs.1 hy.2
    have hd := hCb 1 1 _ hw
    rw [FrozenProfile.numericalVelocityDeriv] at hd
    have e : P.numericalTransport y 1 = P.spatialRate * y 1 + P.numericalVelocity y 1 := by
      simp [FrozenProfile.numericalTransport]
    rw [e, hEq]
    calc |P.spatialRate * y 1 + y 1 * partialDerivWithin 1 (fun y ↦ P.numericalVelocity y 1) H
          !₂[y 0, s * y 1]| ≤ |P.spatialRate| * y 1 + y 1 * C := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos hy.2]
          · rw [abs_mul, abs_of_pos hy.2]
            exact mul_le_mul_of_nonneg_left hd hy.2.le
      _ = (|P.spatialRate| + C) * y 1 := by ring
  -- the derivatives: `∂ₖbₗ = c̄_l δₖₗ + ∂ₖū^N_l`
  · have hH :=
      FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy.2)
    have hdv : DifferentiableAt ℝ (fun w ↦ P.numericalVelocity w l) y :=
      ((hv l).contDiffAt hH).differentiableAt one_ne_zero
    have hdl : DifferentiableAt ℝ (fun w : ℝ^2 ↦ P.spatialRate * w l) y :=
      ((EuclideanSpace.proj l : ℝ^2 →L[ℝ] ℝ).differentiableAt).const_mul _
    have e : (fun w ↦ P.numericalTransport w l) =
        fun w ↦ P.spatialRate * w l + P.numericalVelocity w l := by
      funext w; simp [FrozenProfile.numericalTransport]
    have hk : (∂[k] fun w ↦ P.numericalVelocity w l) y = P.numericalVelocityDeriv k l y := by
      rw [FrozenProfile.numericalVelocityDeriv, PDE.partialDerivWithin_of_mem_nhds k hH]
    have hc : (∂[k] fun w : ℝ^2 ↦ P.spatialRate * w l) y =
        P.spatialRate * (if k = l then 1 else 0) := by
      rw [← partialDeriv_coord k l y]
      exact partialDeriv_const_smul (f := fun w : ℝ^2 ↦ w l) P.spatialRate
    rw [e, partialDeriv_add hdl hdv, hc, hk]
    have hd := hCb k l y hy.2
    refine (abs_add_le _ _).trans (add_le_add ?_ hd)
    rw [abs_mul]
    split_ifs <;> simp

/-- **The damping of a Hölder weight is bounded, and Lipschitz away from the origin**:
`d^num_{j,L}(ψⱼ) = T_b(ψⱼ) + cⱼ` with the transport `T_b` of `ψⱼ` by `b = c̄_l x + ū^N`
(`exists_numericalTransport_bounds`) and the rate `cⱼ = (c̄_ω^N, 2c̄_ω^N ∓ ū^N_x)ⱼ`, so
`|d| ≤ C` on the quadrant and `|d(x) - d(z)| ≤ C |x - z|/|z| + C |x - z|` for `|x - z| ≤ |z|/2`
(`abs_holderWeightTransport_sub_le` and the Lipschitz bound of `∇ū^N`). The estimate of the
damping difference of `ξ₁` on the pairs reaching far uses these two bounds for `j = 2`. Proof:
the transport is at most `(5/2) ε` and its increment at most `132 ε |x - z|/|z|`, for the constant
`ε` of the transport field; the rate is at most `2 |c̄_ω^N| + C_v` and Lipschitz with the constant
`C_v` of `∇ū^N`. -/
theorem exists_dampingCoefficient_holderWeight_le (hP : P.Spec) (j : Fin 3) :
    ∃ C, 0 ≤ C ∧ (∀ y ∈ quadrant, |P.dampingCoefficient j (holderWeight j) y| ≤ C) ∧
      ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x - z‖ ≤ ‖z‖ / 2 →
        |P.dampingCoefficient j (holderWeight j) x - P.dampingCoefficient j (holderWeight j) z| ≤
          C * ‖x - z‖ / ‖z‖ + C * ‖x - z‖ := by
  obtain ⟨ε, hε, hb⟩ := exists_numericalTransport_bounds hP
  obtain ⟨Cv, hCv0, hCv⟩ := exists_abs_numericalVelocityDeriv_le hP
  have hα := hP.farFieldExponent_mem
  have hCb : ∀ y ∈ upperHalfPlane, |P.numericalVelocityDeriv 0 0 y| ≤ Cv :=
    fun y hy ↦ ((hCv 0 0).1 y hy).trans (mul_le_of_le_one_right hCv0
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith [hα.2])))
  have hKj : holderWeightExponentBound j ≤ 5 / 2 := by
    fin_cases j <;> norm_num [holderWeightExponentBound]
  set c := P.numericalVorticityRate
  -- the damping is the transport of the weight by `b` plus the rate `cⱼ`
  have hd : ∀ y, P.dampingCoefficient j (holderWeight j) y =
      holderWeightTransport j P.numericalTransport y +
        ![c, 2 * c - P.numericalVelocityDeriv 0 0 y, 2 * c + P.numericalVelocityDeriv 0 0 y] j :=
    fun y ↦ rfl
  refine ⟨5 / 2 * ε + 2 * |c| + Cv + 132 * ε, by positivity, fun y hy ↦ ?_,
    fun x hx z hz hxz ↦ ?_⟩
  -- the bound: `|T_b(ψⱼ)| ≤ (5/2) ε` and `|cⱼ| ≤ 2 |c̄_ω^N| + C_v`
  · obtain ⟨-, ⟨h0, h1⟩, -⟩ := hb y hy
    have hT := (abs_holderWeightTransport_le j hy h0 h1).trans
      (mul_le_mul_of_nonneg_right hKj hε)
    have hv := hCb y hy.2
    rw [hd]
    refine (abs_add_le _ _).trans ?_
    have hr : |(![c, 2 * c - P.numericalVelocityDeriv 0 0 y,
        2 * c + P.numericalVelocityDeriv 0 0 y] j : ℝ)| ≤ 2 * |c| + Cv := by
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith [abs_nonneg c]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_two]; linarith
      · simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.isValue]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two]; linarith
    linarith
  -- the increment: the transport on comparable radii, the rate by the Lipschitz bound of `ū^N_x`
  · have hR : ‖x‖ < ‖x‖ + ‖z‖ + 1 := by linarith [norm_nonneg z]
    have hR' : ‖z‖ < ‖x‖ + ‖z‖ + 1 := by linarith [norm_nonneg x]
    have hT := Euler.BoundaryBlowup.abs_holderWeightTransport_sub_le j (R := ‖x‖ + ‖z‖ + 1)
      (fun y hy _ ↦ hb y hy) hx hz hR hR' hxz
    have hv := (hCv 0 0).2 x hx.2 z hz.2
    rw [hd, hd]
    have hr : |(![c, 2 * c - P.numericalVelocityDeriv 0 0 x,
        2 * c + P.numericalVelocityDeriv 0 0 x] j : ℝ) -
        ![c, 2 * c - P.numericalVelocityDeriv 0 0 z, 2 * c + P.numericalVelocityDeriv 0 0 z] j|
        ≤ Cv * ‖x - z‖ := by
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, sub_self, abs_zero]; positivity
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [show 2 * c - P.numericalVelocityDeriv 0 0 x - (2 * c - P.numericalVelocityDeriv 0 0 z) =
          -(P.numericalVelocityDeriv 0 0 x - P.numericalVelocityDeriv 0 0 z) by ring, abs_neg]
        exact hv
      · simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.isValue]
        rw [show 2 * c + P.numericalVelocityDeriv 0 0 x - (2 * c + P.numericalVelocityDeriv 0 0 z) =
          P.numericalVelocityDeriv 0 0 x - P.numericalVelocityDeriv 0 0 z by ring]
        exact hv
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hz)
    have hh := norm_nonneg (x - z)
    have e1 : 132 * ε * ‖x - z‖ / ‖z‖ ≤ (5 / 2 * ε + 2 * |c| + Cv + 132 * ε) * ‖x - z‖ / ‖z‖ := by
      gcongr; linarith [abs_nonneg c]
    have e2 : Cv * ‖x - z‖ ≤ (5 / 2 * ε + 2 * |c| + Cv + 132 * ε) * ‖x - z‖ := by
      gcongr; linarith [abs_nonneg c]
    calc _ = |(holderWeightTransport j P.numericalTransport x -
            holderWeightTransport j P.numericalTransport z) +
          ((![c, 2 * c - P.numericalVelocityDeriv 0 0 x,
            2 * c + P.numericalVelocityDeriv 0 0 x] j : ℝ) -
          ![c, 2 * c - P.numericalVelocityDeriv 0 0 z, 2 * c + P.numericalVelocityDeriv 0 0 z] j)|
          := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hT.trans e1) (hr.trans e2))

end Boussinesq.BoundaryBlowup.FrozenProfile.Spec

namespace Euler.BoundaryBlowup

/-! ### The far bound of `ξ₁ ψ₃` -/

/-- The constant `2 (μ_{g,3} p₉₂)⁻¹` of the bound of `ξ₁ ψ₃` beyond the unit circle. -/
noncomputable def farXiConstant : ℝ := 2 / ((growScale 2 : ℝ) * (growCoeff 2 1 : ℝ))

/-- The constant `2 (μ_{g,3} p₉₂)⁻¹` is positive. -/
theorem farXiConstant_pos : 0 < farXiConstant := by
  unfold farXiConstant; norm_num [growScale, growCoeff]

/-- **`ξ₁ ψ₃` beyond the unit circle from `E_{4,m}`**: if `E_{4,m}(W₁, W) ≤ E`, then at every point
of the quadrant with `|y| ≥ 1`, inside or outside `|y| = ν/2`,
`|ξ₁ ψ₃|(y) ≤ 2 (μ_{g,3} p₉₂)⁻¹ |y|^{1/6 - α_{g,n}} E`: the growing weight of `ξ₁` in `E_{4,m}` is
at least `p₉₂ |y|^{α_{g,n}}` everywhere (`farWeight_le`), and `ψ₃ ≤ 2 |y|^{1/6}`. This decay
takes the place of the weighted sup bound of `ξ₁` with `φ₃` in the Boussinesq estimate, which
`E_{4,m}` does not give beyond `|y| = ν/2`. The estimates on the pairs reaching far of this
module, of `FarXiForcing.lean` and of `CouplingCross.lean` use it. -/
theorem abs_xi_mul_holderWeight_le_of_one_le {ν E : ℝ} {W₁ W : PerturbationState} (hE0 : 0 ≤ E)
    (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) {y : ℝ^2} (hy : y ∈ quadrant)
    (h1 : 1 ≤ ‖y‖) :
    |W₁.xi y * holderWeight 2 y| ≤ farXiConstant * ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) * E := by
  have hr : 0 < ‖y‖ := zero_lt_one.trans_le h1
  -- the growing norm of `ξ₁` is a component of `E_{4,m}`: `μ_{g,3} |ξ₁| φ_{g,3,m} ≤ E` at `y`
  have hg : ENNReal.ofReal (growScale 2) * weightedNorm W₁.xi (modifiedGrowWeight ν) ≤
      modifiedEnergy₄ ν W₁ W :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans
      (le_max_right _ _)))
  have hpt := (mul_le_mul' le_rfl (enorm_le_weightedNorm (f := W₁.xi)
    (ρ := modifiedGrowWeight ν) hy)).trans (hg.trans hE)
  have hμ : (0 : ℝ) < growScale 2 := by norm_num [growScale]
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hμ.le,
    ENNReal.ofReal_le_ofReal_iff hE0] at hpt
  -- `φ_{g,3,m} ≥ p₉₂ |y|^{α_{g,n}}`: inside `|y| = ν/2` by `farWeight_le`, outside by definition
  have hfw : farWeight 1 y ≤ |modifiedGrowWeight ν y| := by
    rcases lt_or_ge ‖y‖ (ν / 2) with h | h
    · rw [modifiedGrowWeight_of_lt h]
      exact (farWeight_le y).2.trans (le_abs_self _)
    · rw [modifiedGrowWeight_of_le h]; exact le_abs_self _
  have hp : (0 : ℝ) < growCoeff 2 1 := by norm_num [growCoeff]
  have hfar : farWeight 1 y = (growCoeff 2 1 : ℝ) * ‖y‖ ^ (growExponent : ℝ) := rfl
  have hα : 0 < ‖y‖ ^ (growExponent : ℝ) := Real.rpow_pos_of_pos hr _
  have hξ : |W₁.xi y| * ((growScale 2 : ℝ) * ((growCoeff 2 1 : ℝ) * ‖y‖ ^ (growExponent : ℝ)))
      ≤ E := by
    rw [abs_mul] at hpt
    calc |W₁.xi y| * ((growScale 2 : ℝ) * ((growCoeff 2 1 : ℝ) * ‖y‖ ^ (growExponent : ℝ)))
        = (growScale 2 : ℝ) * (|W₁.xi y| * farWeight 1 y) := by rw [hfar]; ring
      _ ≤ (growScale 2 : ℝ) * (|W₁.xi y| * |modifiedGrowWeight ν y|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfw (abs_nonneg _)) hμ.le
      _ ≤ E := hpt
  -- `ψ₃ ≤ 2 |y|^{1/6}` beyond the unit circle
  have hψ : holderWeight 2 y ≤ 2 * ‖y‖ ^ (1 / 6 : ℝ) := by
    rw [← holderWeight_one_eq_two]
    exact ((holderWeight_bounds (norm_pos_iff.1 hr)).2.2.2.2.2 h1).2
  have hψ0 : 0 ≤ holderWeight 2 y := (holderWeight_pos 2 (norm_pos_iff.1 hr)).le
  have hsplit : ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) * ‖y‖ ^ (growExponent : ℝ) =
      ‖y‖ ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hr]; ring_nf
  have hK : 0 < (growScale 2 : ℝ) * (growCoeff 2 1 : ℝ) := mul_pos hμ hp
  rw [abs_mul, abs_of_nonneg hψ0]
  have key : |W₁.xi y| * ‖y‖ ^ (growExponent : ℝ) ≤ E / ((growScale 2 : ℝ) * growCoeff 2 1) := by
    rw [le_div_iff₀ hK]; linarith
  calc |W₁.xi y| * holderWeight 2 y ≤ |W₁.xi y| * (2 * ‖y‖ ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hψ (abs_nonneg _)
    _ = 2 * ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) * (|W₁.xi y| * ‖y‖ ^ (growExponent : ℝ)) := by
        rw [← hsplit]; ring
    _ ≤ 2 * ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) * (E / ((growScale 2 : ℝ) * growCoeff 2 1)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = farXiConstant * ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) * E := by
        unfold farXiConstant; ring

/-- `|y|^{1/6 - α_{g,n}} ≤ 1` for `|y| ≥ 1`. -/
private theorem rpow_sixth_sub_growExponent_le_one {y : ℝ^2} (h1 : 1 ≤ ‖y‖) :
    ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num [growExponent])

/-- The constant of the global bound of `ξ₁ ψ₃`. -/
noncomputable def farXiBound : ℝ := farXiConstant + 3

/-- **`ξ₁ ψ₃` on the whole quadrant from `E_{4,m}`**: for `ν ≥ 2`, `|ξ₁ ψ₃| ≤ farXiBound E`. Beyond
the unit circle by `abs_xi_mul_holderWeight_le_of_one_le`; inside it, `|y| < ν/2`, so `|ξ₁| φ₃ ≤ E`,
and `ψ₃ ≤ 2 |y|^{-5/2}`, `φ₃ ≥ p₆₁ |y|^{-29/10}` with `p₆₁ > 2/3`. It is the bound of `J = ξ₁ ψ₃`
at an endpoint of any radius in the estimates on the pairs reaching far, in this module and in
`CouplingCross.lean`. -/
theorem abs_xi_mul_holderWeight_le {ν E : ℝ} (hν : 2 ≤ ν) {W₁ W : PerturbationState}
    (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) {y : ℝ^2} (hy : y ∈ quadrant) :
    |W₁.xi y * holderWeight 2 y| ≤ farXiBound * E := by
  have hy0 := Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hy
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rcases le_or_gt 1 ‖y‖ with h1 | h1
  -- beyond the unit circle: the decay of `ξ₁ ψ₃`, with `|y|^{1/6 - α_{g,n}} ≤ 1`
  · refine (abs_xi_mul_holderWeight_le_of_one_le hE0 hE hy h1).trans ?_
    have h := mul_le_mul_of_nonneg_left (rpow_sixth_sub_growExponent_le_one h1)
      farXiConstant_pos.le
    have h3 : farXiConstant * E ≤ farXiBound * E :=
      mul_le_mul_of_nonneg_right (by unfold farXiBound; linarith) hE0
    nlinarith [mul_le_mul_of_nonneg_right h hE0]
  -- inside the unit circle `|y| < 1 ≤ ν/2`: the weight of `ξ₁` in `E_{4,m}` is `φ₃` there
  · have hin : ‖y‖ < ν / 2 := by linarith
    have hd := (abs_mul_weight_le_of_modifiedEnergy₄ hE0 hE hy 2 fun _ ↦ hin).1
    change |W₁.xi y| * decayWeight 2 y ≤ E at hd
    have hφ := le_decayWeight 2 hy h1.le
    have hψ : holderWeight 2 y ≤ 2 * ‖y‖ ^ (-(5 / 2) : ℝ) := by
      rw [← holderWeight_one_eq_two]
      exact ((holderWeight_bounds hy0).2.2.2.2.1 h1.le).2
    have hpow : ‖y‖ ^ (-(5 / 2) : ℝ) ≤ ‖y‖ ^ (-(29 / 10) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr h1.le (by norm_num)
    have hc : (2 / 3 : ℝ) ≤ decayCoeff 2 0 := by norm_num [decayCoeff]
    have hp := Real.rpow_pos_of_pos hr (-(29 / 10) : ℝ)
    have hξ0 := abs_nonneg (W₁.xi y)
    rw [abs_mul, abs_of_pos (holderWeight_pos 2 hy0)]
    have h3 : 3 * E ≤ farXiBound * E :=
      mul_le_mul_of_nonneg_right (by unfold farXiBound; linarith [farXiConstant_pos]) hE0
    have e1 := mul_le_mul_of_nonneg_left hψ hξ0
    have e2 := mul_le_mul_of_nonneg_left hpow hξ0
    have e3 := mul_le_mul_of_nonneg_left hφ hξ0
    have e4 : (2 / 3 : ℝ) * (|W₁.xi y| * ‖y‖ ^ (-(29 / 10) : ℝ)) ≤
        (decayCoeff 2 0 : ℝ) * (|W₁.xi y| * ‖y‖ ^ (-(29 / 10) : ℝ)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hξ0 hp.le)
    nlinarith

/-! ### Two estimates on the pairs reaching far -/

/-- `g(h) ≤ G ρ^{-1/2}` for `|h| ≥ ρ > 0`, with `G = gⱼ(0, 1)`. -/
theorem holderGap_le_mul_rpow_of_le_norm (j : Fin 3) {h : ℝ^2} {ρ : ℝ} (hρ : 0 < ρ)
    (hh : ρ ≤ ‖h‖) : holderGap j h ≤ holderGapBound j * ρ ^ (-(1 / 2) : ℝ) := by
  have hh0 : h ≠ 0 := norm_pos_iff.1 (hρ.trans_le hh)
  refine (holderGap_le_div_sqrt j hh0).trans ?_
  have hG : 0 ≤ holderGapBound j := holderGap_nonneg j _
  rw [Real.rpow_neg hρ.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.sqrt_pos.2 hρ) (Real.sqrt_le_sqrt hh)) hG

/-- `g(h) |f| ≤ G L` when `|f| ≤ L |h|` and `0 < |h| ≤ 1`. -/
theorem holderGap_mul_le_of_le_mul_norm (j : Fin 3) {h : ℝ^2} {f L : ℝ} (hh : h ≠ 0)
    (hh1 : ‖h‖ ≤ 1) (hf : |f| ≤ L * ‖h‖) : holderGap j h * |f| ≤ holderGapBound j * L := by
  have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hL : 0 ≤ L := by
    by_contra hneg
    have : L * ‖h‖ < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hn
    linarith [abs_nonneg f]
  have hg := holderGap_mul_sqrt_norm_le j h
  have hs : √‖h‖ * √‖h‖ = ‖h‖ := Real.mul_self_sqrt hn.le
  have hs1 : √‖h‖ ≤ 1 := Real.sqrt_le_one.2 hh1
  have hg0 := holderGap_nonneg j h
  have hG : 0 ≤ holderGapBound j := holderGap_nonneg j _
  have e : holderGap j h * (L * ‖h‖) = (holderGap j h * √‖h‖) * (L * √‖h‖) := by
    rw [show L * ‖h‖ = L * (√‖h‖ * √‖h‖) by rw [hs]]; ring
  calc holderGap j h * |f| ≤ holderGap j h * (L * ‖h‖) := mul_le_mul_of_nonneg_left hf hg0
    _ = (holderGap j h * √‖h‖) * (L * √‖h‖) := e
    _ ≤ holderGapBound j * (L * 1) :=
        mul_le_mul hg (mul_le_mul_of_nonneg_left hs1 hL) (by positivity) hG
    _ = holderGapBound j * L := by ring

/-- `ρ^a ≤ ρ^{-1/6}` for `ρ ≥ 1` and `a ≤ -1/6`. -/
private theorem rpow_le_rpow_neg_sixth {ρ a : ℝ} (hρ : 1 ≤ ρ) (ha : a ≤ -(1 / 6)) :
    ρ ^ a ≤ ρ ^ (-(1 / 6) : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le hρ ha

/-- `(1 + r)^{-1/3} ≤ ρ^{-1/6}` for `ρ ≤ 1 + r`, `ρ ≥ 1`. -/
private theorem one_add_rpow_le {r ρ : ℝ} (hρ : 1 ≤ ρ) (hr : ρ ≤ 1 + r) :
    (1 + r) ^ (-(1 / 3) : ℝ) ≤ ρ ^ (-(1 / 6) : ℝ) :=
  (Real.rpow_le_rpow_of_nonpos (by linarith) hr (by norm_num)).trans
    (rpow_le_rpow_neg_sixth hρ (by norm_num))

/-- **The coupling of a far-decaying component**, for the coupling `-v̄^N_x ξ₁` of Part I,
Section 6.4.8: let `κ` obey
`|κ| ≤ Cκ ⟨y⟩^{-1/3}` and `|κ(y) - κ(w)| ≤ Cκ |y - w|` on the quadrant, and `J` obey `|J| ≤ CJ E`,
`|J(y)| ≤ CJ |y|^{-1/6} E` beyond the unit circle and the Hölder bound `μ |δJ| g₂ ≤ E`. At a pair
`(a, c)` of distinct points with `|a| ≥ 4`,
`g₂(a - c) |κ(a) J(a) - κ(c) J(c)| ≤ (Cκ/μ + 2 G Cκ CJ) E (|a|/2)^{-1/6}`: write
`κ(a) δJ + δκ J(c)`; the first by the decay of `κ`, the second by the separation `|a - c| ≥ |a|/2`,
by the decay of `κ` at both points when `|a - c| ≥ 1`, or by the Lipschitz bound and the decay of
`J` at `c` when `|a - c| < 1`. The linear estimate on the pairs reaching far applies it with
`κ = -v̄^N_x`, `J = ξ₁ ψ₃` and `a` the point of the larger radius. -/
theorem holderGap_mul_abs_mul_sub_mul_le_of_far {κ J : ℝ^2 → ℝ} {Cκ CJ E μ : ℝ} (hμ : 0 < μ)
    (hE0 : 0 ≤ E) (hCκ : 0 ≤ Cκ) (hCJ : 0 ≤ CJ)
    (hκ : ∀ y ∈ quadrant, |κ y| ≤ Cκ * (1 + ‖y‖) ^ (-(1 / 3) : ℝ))
    (hκL : ∀ y ∈ quadrant, ∀ w ∈ quadrant, |κ y - κ w| ≤ Cκ * ‖y - w‖)
    (hJ : ∀ y ∈ quadrant, |J y| ≤ CJ * E)
    (hJf : ∀ y ∈ quadrant, 1 ≤ ‖y‖ → |J y| ≤ CJ * ‖y‖ ^ (-(1 / 6) : ℝ) * E)
    (hH : ∀ y ∈ quadrant, ∀ w ∈ quadrant, μ * (|J y - J w| * holderGap 2 (y - w)) ≤ E)
    {a c : ℝ^2} (ha : a ∈ quadrant) (hc : c ∈ quadrant) (hac : a ≠ c) (ha4 : 4 ≤ ‖a‖) :
    holderGap 2 (a - c) * |κ a * J a - κ c * J c| ≤
      (Cκ / μ + 2 * holderGapBound 2 * Cκ * CJ) * E * (‖a‖ / 2) ^ (-(1 / 6) : ℝ) := by
  set ρ := ‖a‖ / 2 with hρdef
  set θ := ρ ^ (-(1 / 6) : ℝ) with hθdef
  set G := holderGapBound 2 with hGdef
  have hρ1 : 1 ≤ ρ := by rw [hρdef]; linarith
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg (by linarith) _
  have hG : 0 ≤ G := holderGap_nonneg 2 _
  have hg0 := holderGap_nonneg 2 (a - c)
  have hh0 : a - c ≠ 0 := sub_ne_zero.2 hac
  have hκ1 : ∀ y ∈ quadrant, |κ y| ≤ Cκ := fun y hy ↦ (hκ y hy).trans
    (mul_le_of_le_one_right hCκ (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [norm_nonneg y]) (by norm_num)))
  have hκf : ∀ y ∈ quadrant, ρ ≤ ‖y‖ → |κ y| ≤ Cκ * θ := fun y hy hyρ ↦
    (hκ y hy).trans (mul_le_mul_of_nonneg_left (one_add_rpow_le hρ1 (by linarith)) hCκ)
  -- the first part `g |κ(a)| |δJ|`
  have hδJ : holderGap 2 (a - c) * |J a - J c| ≤ E / μ := by
    rw [le_div_iff₀ hμ]; linarith [hH a ha c hc]
  have t1 : holderGap 2 (a - c) * |κ a * (J a - J c)| ≤ Cκ / μ * E * θ := by
    rw [abs_mul, mul_left_comm]
    calc |κ a| * (holderGap 2 (a - c) * |J a - J c|) ≤ (Cκ * θ) * (E / μ) :=
          mul_le_mul (hκf a ha (by rw [hρdef]; linarith)) hδJ (by positivity) (by positivity)
      _ = Cκ / μ * E * θ := by field_simp
  -- the second part `g |δκ| |J(c)|`
  have t2 : holderGap 2 (a - c) * |(κ a - κ c) * J c| ≤ 2 * G * Cκ * CJ * E * θ := by
    rw [abs_mul, ← mul_assoc]
    rcases le_or_gt 1 ‖a - c‖ with h1 | h1
    -- `|a - c| ≥ 1`: the gap weight is at most `G`
    · have hg1 : holderGap 2 (a - c) ≤ G := by
        have := holderGap_le_mul_rpow_of_le_norm 2 one_pos h1
        rwa [Real.one_rpow, mul_one] at this
      rcases le_or_gt ρ ‖c‖ with hcρ | hcρ
      -- `c` is far as well: `κ` decays at both points
      · have hδκ : |κ a - κ c| ≤ 2 * (Cκ * θ) := (abs_sub _ _).trans (by
          linarith [hκf a ha (by rw [hρdef]; linarith), hκf c hc hcρ])
        calc holderGap 2 (a - c) * |κ a - κ c| * |J c| ≤ G * (2 * (Cκ * θ)) * (CJ * E) :=
              mul_le_mul (mul_le_mul hg1 hδκ (abs_nonneg _) hG) (hJ c hc) (abs_nonneg _)
                (by positivity)
          _ = 2 * G * Cκ * CJ * E * θ := by ring
      -- `c` is within `|a|/2`: the pair is separated by `|a|/2`, and the gap weight is small
      · have hsep : ρ ≤ ‖a - c‖ := by
          have := norm_sub_norm_le a c
          rw [hρdef] at hcρ ⊢; linarith
        have hgρ := holderGap_le_mul_rpow_of_le_norm 2 (by linarith) hsep
        have hρθ : ρ ^ (-(1 / 2) : ℝ) ≤ θ := rpow_le_rpow_neg_sixth hρ1 (by norm_num)
        have hδκ : |κ a - κ c| ≤ 2 * Cκ := (abs_sub _ _).trans (by
          linarith [hκ1 a ha, hκ1 c hc])
        calc holderGap 2 (a - c) * |κ a - κ c| * |J c| ≤ (G * θ) * (2 * Cκ) * (CJ * E) :=
              mul_le_mul (mul_le_mul (hgρ.trans (mul_le_mul_of_nonneg_left hρθ hG)) hδκ
                (abs_nonneg _) (by positivity)) (hJ c hc) (abs_nonneg _) (by positivity)
          _ = 2 * G * Cκ * CJ * E * θ := by ring
    -- `|a - c| < 1`: then `c` is far, `κ` is Lipschitz and `J` decays at `c`
    · have hcρ : ρ ≤ ‖c‖ := by
        have := norm_sub_norm_le a c
        rw [hρdef]; linarith
      have hgκ := holderGap_mul_le_of_le_mul_norm 2 hh0 h1.le (hκL a ha c hc)
      have hJc : |J c| ≤ CJ * θ * E := (hJf c hc (hρ1.trans hcρ)).trans (by
        gcongr
        exact Real.rpow_le_rpow_of_nonpos (by linarith) hcρ (by norm_num))
      calc holderGap 2 (a - c) * |κ a - κ c| * |J c| ≤ (G * Cκ) * (CJ * θ * E) :=
            mul_le_mul hgκ hJc (abs_nonneg _) (by positivity)
        _ ≤ 2 * G * Cκ * CJ * E * θ := by
            have : 0 ≤ G * Cκ * CJ * E * θ := by positivity
            nlinarith
  have hsplit : κ a * J a - κ c * J c = κ a * (J a - J c) + (κ a - κ c) * J c := by ring
  rw [hsplit]
  calc holderGap 2 (a - c) * |κ a * (J a - J c) + (κ a - κ c) * J c| ≤
        holderGap 2 (a - c) * |κ a * (J a - J c)| +
          holderGap 2 (a - c) * |(κ a - κ c) * J c| := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hg0
    _ ≤ Cκ / μ * E * θ + 2 * G * Cκ * CJ * E * θ := add_le_add t1 t2
    _ = (Cκ / μ + 2 * G * Cκ * CJ) * E * θ := by ring

/-- **The damping difference against a far-decaying component**, for the damping difference of
`ξ₁` of Part I, Section 6.4.8: let `d` obey `|d| ≤ Cd` on the quadrant and
`|d(y) - d(w)| ≤ Cd |y - w|/|w| + Cd |y - w|` for `|y - w| ≤ |w|/2`, and `J` obey `|J| ≤ CJ E` and
`|J(y)| ≤ CJ |y|^{-1/6} E` beyond the unit circle (no Hölder bound of `J` is used). At a pair of
distinct points with `R = max(|x|, |z|) ≥ 4` and `p ∈ {x, z}`,
`g₂(x - z) |d(x) - d(z)| |J(p)| ≤ 2 G Cd CJ E (R/2)^{-1/6}`: if a point lies within `R/2` the pair
is separated by `R/2`; otherwise `|J(p)| ≲ (R/2)^{-1/6} E` and `g₂ |δd| ≤ 2 G Cd`. The linear
estimate on the pairs reaching far applies it with the damping `d = d^num_{3,L}(ψ₃)` and
`J = ξ₁ ψ₃`. -/
theorem holderGap_mul_abs_sub_mul_le_of_far {d J : ℝ^2 → ℝ} {Cd CJ E : ℝ} (hE0 : 0 ≤ E)
    (hCd : 0 ≤ Cd) (hCJ : 0 ≤ CJ) (hd : ∀ y ∈ quadrant, |d y| ≤ Cd)
    (hdL : ∀ y ∈ quadrant, ∀ w ∈ quadrant, ‖y - w‖ ≤ ‖w‖ / 2 →
      |d y - d w| ≤ Cd * ‖y - w‖ / ‖w‖ + Cd * ‖y - w‖)
    (hJ : ∀ y ∈ quadrant, |J y| ≤ CJ * E)
    (hJf : ∀ y ∈ quadrant, 1 ≤ ‖y‖ → |J y| ≤ CJ * ‖y‖ ^ (-(1 / 6) : ℝ) * E)
    {x z p : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x ≠ z) (hp : p = x ∨ p = z)
    (hR : 4 ≤ max ‖x‖ ‖z‖) :
    holderGap 2 (x - z) * |d x - d z| * |J p| ≤
      2 * holderGapBound 2 * Cd * CJ * E * (max ‖x‖ ‖z‖ / 2) ^ (-(1 / 6) : ℝ) := by
  set ρ := max ‖x‖ ‖z‖ / 2 with hρdef
  set θ := ρ ^ (-(1 / 6) : ℝ) with hθdef
  set G := holderGapBound 2 with hGdef
  have hρ2 : 2 ≤ ρ := by rw [hρdef]; linarith
  have hρ1 : 1 ≤ ρ := by linarith
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg (by linarith) _
  have hG : 0 ≤ G := holderGap_nonneg 2 _
  have hg0 := holderGap_nonneg 2 (x - z)
  have hh0 : x - z ≠ 0 := sub_ne_zero.2 hxz
  have hpq : p ∈ quadrant := by rcases hp with rfl | rfl <;> assumption
  have hδd : |d x - d z| ≤ 2 * Cd := (abs_sub _ _).trans (by linarith [hd x hx, hd z hz])
  by_cases hmin : ‖x‖ ≤ ρ ∨ ‖z‖ ≤ ρ
  -- separated radii: a point lies within `ρ = R/2`, so `|x - z| ≥ ρ` and the gap weight is small
  · have hsep : ρ ≤ ‖x - z‖ := by
      have h1 := norm_sub_norm_le x z
      have h2 := norm_sub_norm_le z x
      rw [norm_sub_rev z x] at h2
      rcases le_total ‖x‖ ‖z‖ with hle | hle
      · rw [max_eq_right hle] at hρdef
        rcases hmin with h | h <;> rw [hρdef] at h ⊢ <;> linarith
      · rw [max_eq_left hle] at hρdef
        rcases hmin with h | h <;> rw [hρdef] at h ⊢ <;> linarith
    have hgρ := holderGap_le_mul_rpow_of_le_norm 2 (by linarith) hsep
    have hρθ : ρ ^ (-(1 / 2) : ℝ) ≤ θ := rpow_le_rpow_neg_sixth hρ1 (by norm_num)
    calc holderGap 2 (x - z) * |d x - d z| * |J p| ≤ (G * θ) * (2 * Cd) * (CJ * E) :=
          mul_le_mul (mul_le_mul (hgρ.trans (mul_le_mul_of_nonneg_left hρθ hG)) hδd
            (abs_nonneg _) (by positivity)) (hJ p hpq) (abs_nonneg _) (by positivity)
      _ = 2 * G * Cd * CJ * E * θ := by ring
  -- comparable radii: both points lie beyond `ρ`, so `J` decays at `p`
  · push Not at hmin
    obtain ⟨hxρ, hzρ⟩ := hmin
    have hJp : |J p| ≤ CJ * θ * E := by
      have hpρ : ρ ≤ ‖p‖ := by rcases hp with rfl | rfl <;> linarith
      refine (hJf p hpq (hρ1.trans hpρ)).trans ?_
      gcongr
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hpρ (by norm_num)
    have hgd : holderGap 2 (x - z) * |d x - d z| ≤ 2 * G * Cd := by
      rcases le_or_gt 1 ‖x - z‖ with h1 | h1
      -- at distance at least `1`, by the bound of `d`
      · have hg1 : holderGap 2 (x - z) ≤ G := by
          have := holderGap_le_mul_rpow_of_le_norm 2 one_pos h1
          rwa [Real.one_rpow, mul_one] at this
        calc holderGap 2 (x - z) * |d x - d z| ≤ G * (2 * Cd) :=
              mul_le_mul hg1 hδd (abs_nonneg _) hG
          _ = 2 * G * Cd := by ring
      -- at distance below `1`, which is at most `|z|/2`, by the Lipschitz bound of `d`
      · have hz1 : 1 ≤ ‖z‖ := by linarith
        have hle : ‖x - z‖ ≤ ‖z‖ / 2 := by linarith
        have hL : |d x - d z| ≤ 2 * Cd * ‖x - z‖ := by
          refine (hdL x hx z hz hle).trans ?_
          have : Cd * ‖x - z‖ / ‖z‖ ≤ Cd * ‖x - z‖ :=
            div_le_self (by positivity) hz1
          linarith
        have := holderGap_mul_le_of_le_mul_norm 2 hh0 h1.le hL
        linarith
    calc holderGap 2 (x - z) * |d x - d z| * |J p| ≤ (2 * G * Cd) * (CJ * θ * E) :=
          mul_le_mul hgd hJp (abs_nonneg _) (by positivity)
      _ = 2 * G * Cd * CJ * E * θ := by ring

/-! ### The linear estimate on the pairs reaching far -/

/-- **The linear forcing of `W₁` and of `(ω₁, η₁, 0)`** with the same stream `ψ₁`: the nonlocal
terms read only `ω₁`, so the difference is the coupling `-v̄^N_x ξ₁` of the `η₁` equation and the
damping difference of `ξ₁` at the other point `p'`; it is zero for the vorticity component. The
identity reduces the estimate of `W₁` on the pairs reaching far to the Boussinesq estimate of
`(ω₁, η₁, 0)` and to two explicit terms. Proof: the decomposition of the weighted bad terms
(`modifiedBadTerm_mul_holderWeight`) for the two states. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.linearHolderForcing_sub_withoutXi
    (P : FrozenProfile) (A : VelocityApproximation) (j : Fin 3) (base : Bool)
    (W₁ : PerturbationState) (ψ₁ : ℝ^2 → ℝ) {x z : ℝ^2} (hx : x ≠ 0) (hz : z ≠ 0) :
    P.linearHolderForcing A j base W₁ ψ₁ x z -
        P.linearHolderForcing A j base W₁.withoutXi ψ₁ x z =
      ![0, (P.couplingCoefficient 1 x * (W₁.xi x * holderWeight 2 x) -
            P.couplingCoefficient 1 z * (W₁.xi z * holderWeight 2 z)) * holderGap 1 (x - z),
        (P.dampingCoefficient 2 (holderWeight 2) x - P.dampingCoefficient 2 (holderWeight 2) z) *
          holderGap 2 (x - z) *
          (W₁.xi (if base then z else x) * holderWeight 2 (if base then z else x))] j := by
  unfold FrozenProfile.linearHolderForcing
  rw [P.modifiedBadTerm_mul_holderWeight A W₁ ψ₁ j hx,
    P.modifiedBadTerm_mul_holderWeight A W₁ ψ₁ j hz,
    P.modifiedBadTerm_mul_holderWeight A W₁.withoutXi ψ₁ j hx,
    P.modifiedBadTerm_mul_holderWeight A W₁.withoutXi ψ₁ j hz]
  have hω : W₁.withoutXi.omega = W₁.omega := rfl
  rw [hω]
  fin_cases j
  · simp [PerturbationState.withoutXi, PerturbationState.component, couplingIndex]
  · simp [PerturbationState.withoutXi, PerturbationState.component, couplingIndex]
    ring
  · simp [PerturbationState.withoutXi, PerturbationState.component, couplingIndex]

/-- `(ω₁, η₁, 0)` is controlled at every pair by `E_{4,m}`: its Hölder seminorms and its weighted
sup bounds are those of `ω₁`, `η₁` or zero. So the Boussinesq linear estimate applies to this
state on the pairs reaching far, where `E_{4,m}` does not control `W₁` itself: for the components
`η₁` and `ξ₁`, `isHolderPairControlled_of_modifiedEnergy₄` needs both points inside
`|x| < ν/2`. -/
theorem isHolderPairControlled_withoutXi_of_modifiedEnergy₄ {ν E : ℝ} {W₁ W : PerturbationState}
    (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) : IsHolderPairControlled W₁.withoutXi E j x z where
  vorticity := ((le_max_left _ _).trans (le_max_left _ _)).trans
    ((energy₃_vorticity_le_modifiedEnergy₄ ν W₁ W).trans hE)
  holder k := by
    fin_cases k
    · exact (holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν W₁ W 0).trans hE
    · exact (holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν W₁ W 1).trans hE
    · have h0 : weightedHolder 2 W₁.withoutXi.xi = 0 := by
        simp [PerturbationState.withoutXi, weightedHolder, HolderSpace.weightedSeminorm]
      change ENNReal.ofReal _ * weightedHolder 2 W₁.withoutXi.xi ≤ _
      rw [h0, mul_zero]
      exact bot_le
  sup k _ y hy := by
    have hy' : y ∈ quadrant := by
      rcases hy with rfl | rfl
      exacts [hx, hz]
    fin_cases k
    · exact abs_component_mul_decayWeight_le_of_modifiedEnergy₄ hE0 hE hy' 0
        (fun h ↦ absurd h (by decide))
    · exact abs_component_mul_decayWeight_le_of_modifiedEnergy₄ hE0 hE hy' 1
        (fun h ↦ absurd h (by decide))
    · simp [PerturbationState.withoutXi, PerturbationState.component, hE0]

/-- `(R/2)^{-1/6} ≤ 2 ν^{-1/6}` for `R ≥ ν/2 > 0`. -/
private theorem half_rpow_le {ν R : ℝ} (hν : 0 < ν) (hR : ν / 2 ≤ R) :
    (R / 2) ^ (-(1 / 6) : ℝ) ≤ 2 * ν ^ (-(1 / 6) : ℝ) := by
  have h1 : (R / 2) ^ (-(1 / 6) : ℝ) ≤ (ν / 4) ^ (-(1 / 6) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h2 : (ν / 4) ^ (-(1 / 6) : ℝ) = (1 / 4 : ℝ) ^ (-(1 / 6) : ℝ) * ν ^ (-(1 / 6) : ℝ) := by
    rw [div_eq_mul_one_div, mul_comm, Real.mul_rpow (by norm_num) hν.le]
  have h3 : (1 / 4 : ℝ) ^ (-(1 / 6) : ℝ) ≤ 2 := by
    rw [show (1 / 4 : ℝ) = 2⁻¹ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    calc (2 : ℝ) ^ (-(2 * -(1 / 6)) : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  rw [h2] at h1
  have := Real.rpow_nonneg hν.le (-(1 / 6) : ℝ)
  nlinarith

/-- **The linear Hölder estimate of `η₁` and `ξ₁` on the pairs reaching `|x| ≥ ν/2`**, Part I,
Section 6.4.8: from `P.Spec` there is `K ≥ 0` such that for the velocity certificates with
`γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`, `ν ≥ 8`, `E_{4,m}(W₁, W) ≤ E`, `ω₁` odd with half-plane stream `ψ₁`,
every component, base point and pair of distinct points of the quadrant with
`max(|x|, |z|) ≥ ν/2`, `μ_{h,j} |linear forcing of W₁| ≤ linearHolderBound + K E ν^{-1/6}`. It
matters because `exists_twoPointFar` uses it at `E = E_*` for the linear half of the field `far`
of `TwoPointComparisons`. Proof: the linear forcing of `(ω₁, η₁, 0)` with the same stream is
within `linearHolderBound` by the Boussinesq estimate (every pair is controlled), and the
difference is the coupling `-v̄^N_x ξ₁` (`j = 1`) or the damping difference of `ξ₁` (`j = 2`),
both `O(E ν^{-1/6})` since `ξ₁ ψ₃ ≲ |y|^{-1/6} E` beyond the unit circle
(`holderGap_mul_abs_mul_sub_mul_le_of_far`, `holderGap_mul_abs_sub_mul_le_of_far`). The right
side keeps `linearHolderBound` itself, with its minima over the alternative bounds, so the table
`linearHolder` of the bundle dominates it as for Boussinesq
(`HolderLinearCertificates.linear_le`). -/
theorem exists_holderScale_mul_abs_linearHolderForcing_le_far {P : FrozenProfile}
    (hP : P.Spec) :
    ∃ K, 0 ≤ K ∧ ∀ {A : VelocityApproximation} {v : VelocityBudget A},
      VelocityCertificates A v →
      (v.gamma 0 ≤ 1 / holderCoupling ∧
        v.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling) →
      ∀ ⦃ν E : ℝ⦄ ⦃W₁ W : PerturbationState⦄ ⦃ψ₁ : ℝ^2 → ℝ⦄, 8 ≤ ν → 0 ≤ E →
        modifiedEnergy₄ ν W₁ W ≤ ENNReal.ofReal E → IsTangentiallyOdd W₁.omega →
        IsHalfPlaneStream W₁.omega ψ₁ → ∀ (j : Fin 3) (base : Bool) {x z : ℝ^2},
        x ∈ quadrant → z ∈ quadrant → x ≠ z → ν / 2 ≤ max ‖x‖ ‖z‖ →
        (holderScale j : ℝ) * |P.linearHolderForcing A j base W₁ ψ₁ x z| ≤
          P.linearHolderBound A v j base x z E + K * E * ν ^ (-(1 / 6) : ℝ) := by
  -- the constants of the profile: the gradient of `ū^N` and the damping of `ψ₃`
  obtain ⟨Cv, hCv0, hCv⟩ := FrozenProfile.Spec.exists_abs_numericalVelocityDeriv_le hP
  obtain ⟨Cd, hCd0, hd, hdL⟩ :=
    FrozenProfile.Spec.exists_dampingCoefficient_holderWeight_le hP 2
  have hα := hP.farFieldExponent_mem
  set CJ := farXiBound + farXiConstant with hCJdef
  have hCJ : 0 ≤ CJ := by
    have := farXiConstant_pos; rw [hCJdef]; unfold farXiBound; linarith
  set G := holderGapBound 2 with hGdef
  have hG : 0 ≤ G := holderGap_nonneg 2 _
  have hμ2 : (0 : ℝ) < holderScale 2 := by norm_num [holderScale]
  -- the constants of the coupling and of the damping difference
  set K₁ := Cv / (holderScale 2 : ℝ) + 2 * G * Cv * CJ with hK₁def
  set K₂ := 2 * G * Cd * CJ with hK₂def
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨2 * (K₁ + K₂), by positivity, fun {A v} hv hγ ν E W₁ W ψ₁ hν8 hE0 hE hodd hψ₁ j base
    x z hx hz hxz hR ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  -- the larger radius `R ≥ ν/2 ≥ 4`, with `(R/2)^{-1/6} ≤ 2 ν^{-1/6}`
  set R := max ‖x‖ ‖z‖ with hRdef
  have hR4 : 4 ≤ R := by linarith
  have hθ : (R / 2) ^ (-(1 / 6) : ℝ) ≤ 2 * ν ^ (-(1 / 6) : ℝ) := half_rpow_le hν0 hR
  have hθ0 : 0 ≤ (R / 2) ^ (-(1 / 6) : ℝ) := Real.rpow_nonneg (by linarith) _
  -- the bounds of `J = ξ₁ ψ₃`
  set J : ℝ^2 → ℝ := fun y ↦ W₁.xi y * holderWeight 2 y with hJdef
  have hJ : ∀ y ∈ quadrant, |J y| ≤ CJ * E := fun y hy ↦
    (abs_xi_mul_holderWeight_le (by linarith) hE0 hE hy).trans
      (mul_le_mul_of_nonneg_right (by have := farXiConstant_pos; rw [hCJdef]; linarith) hE0)
  have hJf : ∀ y ∈ quadrant, 1 ≤ ‖y‖ → |J y| ≤ CJ * ‖y‖ ^ (-(1 / 6) : ℝ) * E := by
    intro y hy h1
    refine (abs_xi_mul_holderWeight_le_of_one_le hE0 hE hy h1).trans ?_
    have hp : ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) ≤ ‖y‖ ^ (-(1 / 6) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [growExponent])
    have hc : farXiConstant ≤ CJ := by
      rw [hCJdef]; unfold farXiBound; linarith [farXiConstant_pos]
    have := Real.rpow_nonneg (norm_nonneg y) (-(1 / 6) : ℝ)
    calc farXiConstant * ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) * E
        ≤ CJ * ‖y‖ ^ (-(1 / 6) : ℝ) * E := by
          gcongr
    _ = CJ * ‖y‖ ^ (-(1 / 6) : ℝ) * E := rfl
  have hH : ∀ y ∈ quadrant, ∀ w ∈ quadrant,
      (holderScale 2 : ℝ) * (|J y - J w| * holderGap 2 (y - w)) ≤ E := fun y hy w hw ↦
    holderScale_mul_abs_sub_le hE0 2
      ((holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν W₁ W 2).trans hE) hy hw
  -- the linear forcing of `(ω₁, η₁, 0)` and the difference
  have hc' := isHolderPairControlled_withoutXi_of_modifiedEnergy₄ hE0 hE j hx hz
  have hlin := P.holderScale_mul_abs_linearHolderForcing_le hv hγ (W₁ := W₁.withoutXi) hodd hψ₁
    hE0 hc' base hx hz hxz
  have heq := P.linearHolderForcing_sub_withoutXi A j base W₁ ψ₁
    (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hx)
    (Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hz)
  have hμ : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  have hdiff : (holderScale j : ℝ) *
      |P.linearHolderForcing A j base W₁ ψ₁ x z -
        P.linearHolderForcing A j base W₁.withoutXi ψ₁ x z| ≤
      (K₁ + K₂) * E * (R / 2) ^ (-(1 / 6) : ℝ) := by
    rw [heq]
    have hKE : 0 ≤ (K₁ + K₂) * E * (R / 2) ^ (-(1 / 6) : ℝ) :=
      mul_nonneg (mul_nonneg (add_nonneg hK₁ hK₂) hE0) hθ0
    fin_cases j
    -- the vorticity component: the two forcings agree
    · simpa using hKE
    · -- the coupling `-v̄^N_x ξ₁`
      change (holderScale 1 : ℝ) * |(P.couplingCoefficient 1 x * J x -
        P.couplingCoefficient 1 z * J z) * holderGap 1 (x - z)| ≤ _
      have hκ : ∀ y ∈ quadrant, |P.couplingCoefficient 1 y| ≤
          Cv * (1 + ‖y‖) ^ (-(1 / 3) : ℝ) := fun y hy ↦ by
        have h := (hCv 0 1).1 y hy.2
        have : (1 + ‖y‖) ^ P.farFieldExponent ≤ (1 + ‖y‖) ^ (-(1 / 3) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) hα.2.le
        simp only [FrozenProfile.couplingCoefficient, Matrix.cons_val_one, Matrix.cons_val_zero,
          abs_neg]
        exact h.trans (mul_le_mul_of_nonneg_left this hCv0)
      have hκL : ∀ y ∈ quadrant, ∀ w ∈ quadrant,
          |P.couplingCoefficient 1 y - P.couplingCoefficient 1 w| ≤ Cv * ‖y - w‖ :=
        fun y hy w hw ↦ by
          simp only [FrozenProfile.couplingCoefficient, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          rw [show -P.numericalVelocityDeriv 0 1 y - -P.numericalVelocityDeriv 0 1 w =
            -(P.numericalVelocityDeriv 0 1 y - P.numericalVelocityDeriv 0 1 w) by ring, abs_neg]
          exact (hCv 0 1).2 y hy.2 w hw.2
      -- the coupling estimate, applied at the point of the larger radius
      have key : holderGap 2 (x - z) *
          |P.couplingCoefficient 1 x * J x - P.couplingCoefficient 1 z * J z| ≤
          K₁ * E * (R / 2) ^ (-(1 / 6) : ℝ) := by
        rcases le_total ‖z‖ ‖x‖ with hle | hle
        · have hRx : R = ‖x‖ := max_eq_left hle
          have h := holderGap_mul_abs_mul_sub_mul_le_of_far hμ2 hE0 hCv0 hCJ hκ hκL hJ hJf hH
            hx hz hxz (by rw [← hRx]; exact hR4)
          rw [hRx]; exact h
        · have hRz : R = ‖z‖ := max_eq_right hle
          have h := holderGap_mul_abs_mul_sub_mul_le_of_far hμ2 hE0 hCv0 hCJ hκ hκL hJ hJf hH
            hz hx hxz.symm (by rw [← hRz]; exact hR4)
          rw [holderGap_sub_comm, abs_sub_comm] at h
          rw [hRz]; exact h
      rw [abs_mul, abs_of_nonneg (holderGap_nonneg 1 _), holderGap_one_eq_two]
      have hμ1 : (holderScale 1 : ℝ) ≤ 1 := by norm_num [holderScale]
      have hA0 : 0 ≤ holderGap 2 (x - z) *
          |P.couplingCoefficient 1 x * J x - P.couplingCoefficient 1 z * J z| :=
        mul_nonneg (holderGap_nonneg 2 _) (abs_nonneg _)
      calc _ ≤ 1 * (holderGap 2 (x - z) *
            |P.couplingCoefficient 1 x * J x - P.couplingCoefficient 1 z * J z|) := by
            rw [mul_comm |_| (holderGap 2 (x - z))]
            exact mul_le_mul_of_nonneg_right hμ1 hA0
        _ ≤ K₁ * E * (R / 2) ^ (-(1 / 6) : ℝ) := by rw [one_mul]; exact key
        _ ≤ _ := by
            have := mul_nonneg (mul_nonneg hK₂ hE0) hθ0
            rw [add_mul, add_mul]; linarith
    · -- the damping difference of `ξ₁`
      change (holderScale 2 : ℝ) * |(P.dampingCoefficient 2 (holderWeight 2) x -
          P.dampingCoefficient 2 (holderWeight 2) z) * holderGap 2 (x - z) *
          J (if base then z else x)| ≤ _
      have hp : (if base then z else x) = x ∨ (if base then z else x) = z := by
        cases base <;> simp
      have key := holderGap_mul_abs_sub_mul_le_of_far hE0 hCd0 hCJ hd hdL hJ hJf hx hz hxz hp
        hR4
      rw [abs_mul, abs_mul, abs_of_nonneg (holderGap_nonneg 2 _)]
      have hμ1 : (holderScale 2 : ℝ) ≤ 1 := by norm_num [holderScale]
      calc _ = (holderScale 2 : ℝ) * (holderGap 2 (x - z) *
            |P.dampingCoefficient 2 (holderWeight 2) x -
              P.dampingCoefficient 2 (holderWeight 2) z| * |J (if base then z else x)|) := by
            ring
        _ ≤ 1 * (K₂ * E * (R / 2) ^ (-(1 / 6) : ℝ)) :=
            mul_le_mul hμ1 (by rw [hRdef]; exact key)
              (mul_nonneg (mul_nonneg (holderGap_nonneg 2 _) (abs_nonneg _)) (abs_nonneg _))
              zero_le_one
        _ ≤ _ := by
            have := mul_nonneg (mul_nonneg hK₁ hE0) hθ0
            rw [one_mul, add_mul, add_mul]; linarith
  -- the triangle inequality, and `(R/2)^{-1/6} ≤ 2 ν^{-1/6}`
  have htri : |P.linearHolderForcing A j base W₁ ψ₁ x z| ≤
      |P.linearHolderForcing A j base W₁.withoutXi ψ₁ x z| +
        |P.linearHolderForcing A j base W₁ ψ₁ x z -
          P.linearHolderForcing A j base W₁.withoutXi ψ₁ x z| := by
    have := abs_add_le (P.linearHolderForcing A j base W₁.withoutXi ψ₁ x z)
      (P.linearHolderForcing A j base W₁ ψ₁ x z -
        P.linearHolderForcing A j base W₁.withoutXi ψ₁ x z)
    rwa [add_sub_cancel] at this
  have hfin : (K₁ + K₂) * E * (R / 2) ^ (-(1 / 6) : ℝ) ≤
      2 * (K₁ + K₂) * E * ν ^ (-(1 / 6) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hθ (mul_nonneg (add_nonneg hK₁ hK₂) hE0)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left htri hμ]

end Euler.BoundaryBlowup
