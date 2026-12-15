/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.PoissonErrorCertificates
public import BoussinesqBlowup.Boundary.Stability.CombinedVelocity
import BoussinesqBlowup.Boundary.Analysis.EnergyControl
import BoussinesqBlowup.Boundary.Stability.PoissonDomain.Formal.Frozen

/-!
# Weighted bounds of the nonlocal error

## Motivation

How large is the velocity remainder of the Poisson error, which the profile contributes to the
combined velocity of the modified system even when the perturbation is zero? This module bounds
`u_A(ε̄₁)` by the localized velocity estimates and the localized norms of `ε̄₁` (step 4 of the
outline, the bootstrap: the bound enters the tables of the nonlinear terms; question
`bb-steps`).

## The idea

The remainder `u_A(ε̄₁)` of the finite-rank approximation applied to the Poisson-error remainder
`ε̄₁` is bounded by the localized velocity estimates of Part II, Lemma 2.3 and Section 4.7, with
the localized norms of `ε̄₁` of `PoissonErrorCertificates` in place of the global norms
(Part I (5.95)): for the weighted sup bound and for the directional Hölder quotients. The
localized estimate bounds the remainder at a point by a sum over regions of a table times the
sup norm of `ε̄₁ φ_elli` on the region, plus a table times a Hölder norm on a singular region. It
applies to `ε̄₁` because `ε̄₁` is odd in `x₁`, has a half-plane stream function, and has a finite
global control. This is the step before Part I (5.96). The conclusions are kept in `ℝ≥0∞`, where
the tables enter through `ENNReal.ofReal`; points are in the open quadrant.

## Main results

* `FrozenProfile.Spec.velocityControl_poissonErrorRemainder_lt_top`: the global control of `ε̄₁`
  is finite (all profiles with the hypotheses `ResidualCertificates` and
  `PoissonErrorCertificates`).
* `FrozenProfile.Spec.supWeight_remainder_poissonErrorRemainder_le`: the localized weighted sup
  bound of `u_A(ε̄₁)` (all profiles with `P.Spec` and the hypotheses `VelocityCertificates`,
  `ResidualCertificates`, `PoissonErrorCertificates` and the optional one-point prices).
* `FrozenProfile.Spec.poissonVelocity_le_of_localized_price` and
  `FrozenProfile.Spec.poissonVelocity_le_of_cell_or_angle`: either a localized sum or direct
  heights for the fixed profile pay the physical price (all valid input bounds).
* `FrozenProfile.Spec.holderQuotient_remainder_poissonErrorRemainder_le`: the localized bound of
  the directional Hölder quotients of `u_A(ε̄₁)` (the same scope, all pairs of the quadrant on a
  line parallel to an axis).

## Relations

The localized estimates are the fields `localSup` and `localHolder` of `VelocityCertificates`
(`Interfaces/Certificates.lean`), and the localized norms of `ε̄₁` belong to optional
one-point and pair source certificates (`Interfaces/PoissonErrorCertificates.lean`). The oddness and
stream function of `ε̄₁` are from `Stability/PoissonError.lean`.

`Certificates.nonlinearTableInputs` uses the localized Hölder bound. The planar and cylinder
forcing proofs read the physical sup bound from `Certificates.poissonVelocity_ge`, proved for the
effective budget. The regional sum and finite-cell or angular prices can bound the cost in it.

## What stays open

The localized velocity estimates and the localized norms of `ε̄₁` are hypotheses
(`VelocityEstimates.velocity`, `NumericalBounds.poissonError` and `Certificates.residual` in the
bundle); no table is computed. The bound of the combined remainder `U_A = u_A(ω₁) + u_A(ε̄₁)` is
not in this module.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set
open scoped ENNReal NNReal

set_option linter.missingDocs true

/-- The Hölder part of the control of `ω` on a set `D₁`, with no sup norm, is at most the bound of
`max_j γ_j [ω ψ₁]_{C^{1/2}_{x_j}(D₁)}`. -/
theorem velocityControl_empty_le {γ : Fin 2 → ℝ} {s : ℝ≥0∞} (hs : s ≤ 1) {ω : ℝ^2 → ℝ}
    {D₁ : Set (ℝ^2)} {M : ℝ≥0∞}
    (hM : (⨆ j : Fin 2, ENNReal.ofReal (γ j) *
      HolderSpace.directionalSeminorm j (1 / 2) D₁ (fun x ↦ ω x * holderWeight 0 x)) ≤ M) :
    velocityControl γ s 0 ω ∅ D₁ ≤ M := by
  have h0 : supNormOn ∅ (fun x ↦ ω x * (0 : ℝ^2 → ℝ) x) = 0 := by simp [supNormOn]
  rw [velocityControl, h0, max_eq_right zero_le]
  exact (mul_le_of_le_one_left zero_le hs).trans hM

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec) {A : VelocityApproximation} {b : VelocityBudget A}
  {rb : ResidualBudget} {e : PoissonErrorBudget b}
include hP

omit hP in
/-- The global control `max(‖ε̄₁ φ_elli‖, s max_j γ_j [ε̄₁ ψ₁]_{C^{1/2}_{x_j}(ℝ²₊)})` of the
Poisson-error remainder is finite. -/
theorem velocityControl_poissonErrorRemainder_lt_top (hR : ResidualCertificates P A rb)
    (hE : PoissonErrorCertificates P A b e) {s : ℝ≥0∞} (hs : s ≤ 1) :
    velocityControl b.gamma s ellipticWeight P.poissonErrorRemainder quadrant upperHalfPlane <
      ⊤ := by
  refine max_lt (hR.poissonNorm.trans_lt ENNReal.ofReal_lt_top) ?_
  refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le hs) ?_
  refine lt_of_le_of_lt (iSup_le fun j ↦ Finset.single_le_sum (f := fun j : Fin 2 ↦
    ENNReal.ofReal (b.gamma j) * HolderSpace.directionalSeminorm j (1 / 2) upperHalfPlane
      (fun y ↦ P.poissonErrorRemainder y * holderWeight 0 y)) (fun _ _ ↦ zero_le)
    (Finset.mem_univ j)) ?_
  refine ENNReal.sum_lt_top.2 fun j _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  exact (hE.holder j).trans_lt ENNReal.ofReal_lt_top

/-- **The weighted sup bound of `u_A(ε̄₁)`** with localized norms, Part I (5.95) and Part II,
Section 4.7: `|ρ_f f_A(ε̄₁)(x)| ≤ ∑_j C_{f,∞,j}(x) ‖ε̄₁ φ_elli‖_{L^∞(D_j(x))} + C_{f,∞,S}(x) N_S(x)`
with the tables of the localized norms. The forcing table of `u_A(ε̄₁)` is compared with the
right side. Proof: the localized estimate `localSup` of the velocity certificates for `ε̄₁`, then
the optional bounds `region_le` and `singular_le` of the localized norms. -/
theorem supWeight_remainder_poissonErrorRemainder_le (hV : VelocityCertificates A b)
    (hR : ResidualCertificates P A rb) (hE : PoissonErrorCertificates P A b e)
    (prices : PoissonLocalSupCertificate P b)
    (f : VelocityComponent) {x : ℝ^2} (hx : x ∈ quadrant) :
    ENNReal.ofReal |f.supWeight x *
        A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| ≤
      ∑ j, ENNReal.ofReal (b.localSup f j x) * ENNReal.ofReal (prices.region j x) +
        ENNReal.ofReal (b.localSupSingular f x) * ENNReal.ofReal (prices.singular x) := by
  refine (hV.localSup f _ _ hP.isTangentiallyOdd_poissonErrorRemainder
    hP.isHalfPlaneStream_poissonErrorRemainder
    (hP.energy₃_poissonErrorRemainder_lt_top hR hE)
    (velocityControl_poissonErrorRemainder_lt_top hR hE f.holderSwitch_le_one) x hx).trans ?_
  gcongr with j
  · exact prices.region_le j x hx
  · exact velocityControl_empty_le f.holderSwitch_le_one (prices.singular_le x hx)

/-- A nonnegative price for the localized sum in (5.95) pays the physical fixed-profile
quantity in (5.96). A direct estimate of the latter need not dominate the localized sum. -/
theorem poissonVelocity_le_of_localized_price (hV : VelocityCertificates A b)
    (hR : ResidualCertificates P A rb) (hE : PoissonErrorCertificates P A b e)
    (prices : PoissonLocalSupCertificate P b)
    (f : VelocityComponent) {x : ℝ^2} (hx : x ∈ quadrant) {cap : ℝ} (hc : 0 ≤ cap)
    (price : ∑ j, ENNReal.ofReal (b.localSup f j x) * ENNReal.ofReal (prices.region j x) +
      ENNReal.ofReal (b.localSupSingular f x) * ENNReal.ofReal (prices.singular x) ≤
        ENNReal.ofReal cap) :
    |f.supWeight x * A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| ≤
      cap :=
  (ENNReal.ofReal_le_ofReal_iff hc).1
    ((hP.supWeight_remainder_poissonErrorRemainder_le hV hR hE prices f hx).trans price)

omit hP in
/-- On the last square use the unweighted frozen cell; outside use that source's angular
price before energy normalization. Multiplying by the exact target weight aligns both. -/
theorem poissonVelocity_le_of_cell_or_angle (f : VelocityComponent) (x : ℝ^2)
    (radius cell angle scale : ℝ) (hs : 0 < scale)
    (inside : max (x 0) (x 1) ≤ radius →
      |A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| ≤ cell)
    (outside : radius < max (x 0) (x 1) →
      |A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| / scale ≤ angle) :
    |f.supWeight x * A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| ≤
      |f.supWeight x| * (if max (x 0) (x 1) ≤ radius then cell else angle * scale) := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  split_ifs with hm
  · exact inside hm
  · exact (div_le_iff₀ hs).1 (outside (lt_of_not_ge hm))

/-- **The directional Hölder bound of `u_A(ε̄₁)`** with localized norms, for `x_{3-i} = z_{3-i}`:
the quotient `|ψ_f f_A(ε̄₁)(x) - ψ_f f_A(ε̄₁)(z)| / |x - z|^{1/2}` is at most
`∑_j C_{f,i,j}(x, z) ‖ε̄₁ φ_elli‖_{L^∞(D_j(x, z))} + C_{f,i,S}(x, z) N_S(x, z)`. The Hölder
bound is optional on the legs of rectangular paths. Apply `localHolder` to `ε̄₁`, then the
regional supremum and singular seminorm bounds of the pair source certificate. -/
theorem holderQuotient_remainder_poissonErrorRemainder_le (hV : VelocityCertificates A b)
    (hR : ResidualCertificates P A rb) (hE : PoissonErrorCertificates P A b e)
    (prices : PoissonLocalPairCertificate P b)
    (f : VelocityComponent) (i : Fin 2) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hxz : x i.rev = z i.rev) (hne : x ≠ z) :
    ENNReal.ofReal (|f.seminormWeight x *
          A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x -
        f.seminormWeight z *
          A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f z| /
        ‖x - z‖ ^ (1 / 2 : ℝ)) ≤
      ∑ j, ENNReal.ofReal (b.localHolder f i j x z) * ENNReal.ofReal (prices.holderRegion j x z) +
        ENNReal.ofReal (b.localHolderSingular f i x z) *
          ENNReal.ofReal (prices.holderSingular x z) := by
  refine (hV.localHolder f i _ _ hP.isTangentiallyOdd_poissonErrorRemainder
    hP.isHalfPlaneStream_poissonErrorRemainder
    (hP.energy₃_poissonErrorRemainder_lt_top hR hE)
    (velocityControl_poissonErrorRemainder_lt_top hR hE f.holderSwitch_le_one)
    x hx z hz hxz hne).trans ?_
  gcongr with j
  · exact prices.holderRegion_le j x hx z hz
  · exact velocityControl_empty_le f.holderSwitch_le_one (prices.holderSingular_le x hx z hz)

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup
