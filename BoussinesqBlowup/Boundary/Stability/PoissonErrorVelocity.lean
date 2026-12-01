/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.PoissonErrorCertificates
public import BoussinesqBlowup.Boundary.Stability.CombinedVelocity
import BoussinesqBlowup.Boundary.Analysis.EnergyControl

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
(Part I (5.94)): for the weighted sup bound and for the directional Hölder quotients. The
localized estimate bounds the remainder at a point by a sum over regions of a table times the
sup norm of `ε̄₁ φ_elli` on the region, plus a table times a Hölder norm on a singular region. It
applies to `ε̄₁` because `ε̄₁` is odd in `x₁`, has a half-plane stream function, and has a finite
global control. This is the step before Part I (5.95). The conclusions are kept in `ℝ≥0∞`, where
the tables enter through `ENNReal.ofReal`; points are in the open quadrant.

## Main results

* `FrozenProfile.Spec.velocityControl_poissonErrorRemainder_lt_top`: the global control of `ε̄₁`
  is finite (all profiles with the hypotheses `ResidualCertificates` and
  `PoissonErrorCertificates`).
* `FrozenProfile.Spec.supWeight_remainder_poissonErrorRemainder_le`: the localized weighted sup
  bound of `u_A(ε̄₁)` (all profiles with `P.Spec` and the hypotheses `VelocityCertificates`,
  `ResidualCertificates` and `PoissonErrorCertificates`, all points of the quadrant).
* `FrozenProfile.Spec.holderQuotient_remainder_poissonErrorRemainder_le`: the localized bound of
  the directional Hölder quotients of `u_A(ε̄₁)` (the same scope, all pairs of the quadrant on a
  line parallel to an axis).

## Relations

The localized estimates are the fields `localSup` and `localHolder` of `VelocityCertificates`
(`Interfaces/Certificates.lean`), and the localized norms of `ε̄₁` are the fields of
`PoissonErrorCertificates` (`Interfaces/PoissonErrorCertificates.lean`). The oddness and the
stream function of `ε̄₁` are from `Stability/PoissonError.lean`.

`Stability/SplitNonlinearBounds.lean` uses both bounds for the velocity hypotheses of the
nonlinear tables, and `Stability/FiniteRankStability.lean` uses the sup bound with
`NumericalBounds.poissonVelocity_ge`. For 3D Euler,
`EulerBlowup/Boundary/Stability/PlanarTables.lean` uses the sup bound.

## What stays open

The localized velocity estimates and the localized norms of `ε̄₁` are hypotheses
(`VelocityEstimates.velocity`, `NumericalBounds.poissonError` and `NumericalBounds.residual` in the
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

/-- **The weighted sup bound of `u_A(ε̄₁)`** with localized norms, Part I (5.94) and Part II,
Section 4.7: `|ρ_f f_A(ε̄₁)(x)| ≤ ∑_j C_{f,∞,j}(x) ‖ε̄₁ φ_elli‖_{L^∞(D_j(x))} + C_{f,∞,S}(x) N_S(x)`
with the tables of the localized norms. The forcing table of `u_A(ε̄₁)` is compared with the
right side. Proof: the localized estimate `localSup` of the velocity certificates for `ε̄₁`, then
the bounds `region` and `singular` of the localized norms. -/
theorem supWeight_remainder_poissonErrorRemainder_le (hV : VelocityCertificates A b)
    (hR : ResidualCertificates P A rb) (hE : PoissonErrorCertificates P A b e)
    (f : VelocityComponent) {x : ℝ^2} (hx : x ∈ quadrant) :
    ENNReal.ofReal |f.supWeight x *
        A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x| ≤
      ∑ j, ENNReal.ofReal (b.localSup f j x) * ENNReal.ofReal (e.region j x) +
        ENNReal.ofReal (b.localSupSingular f x) * ENNReal.ofReal (e.singular x) := by
  refine (hV.localSup f _ _ hP.isTangentiallyOdd_poissonErrorRemainder
    hP.isHalfPlaneStream_poissonErrorRemainder
    (velocityControl_poissonErrorRemainder_lt_top hR hE f.holderSwitch_le_one) x hx).trans ?_
  gcongr with j
  · exact hE.region j x hx
  · exact velocityControl_empty_le f.holderSwitch_le_one (hE.singular x hx)

/-- **The directional Hölder bound of `u_A(ε̄₁)`** with localized norms, for `x_{3-i} = z_{3-i}`:
the quotient `|ψ_f f_A(ε̄₁)(x) - ψ_f f_A(ε̄₁)(z)| / |x - z|^{1/2}` is at most
`∑_j C_{f,i,j}(x, z) ‖ε̄₁ φ_elli‖_{L^∞(D_j(x, z))} + C_{f,i,S}(x, z) N_S(x, z)`. The Hölder
bounds of the nonlinear tables use it on the legs of rectangular paths. Proof: the localized
estimate `localHolder` of the velocity certificates for `ε̄₁`, then the bounds `holderRegion` and
`holderSingular` of the localized norms. -/
theorem holderQuotient_remainder_poissonErrorRemainder_le (hV : VelocityCertificates A b)
    (hR : ResidualCertificates P A rb) (hE : PoissonErrorCertificates P A b e)
    (f : VelocityComponent) (i : Fin 2) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hxz : x i.rev = z i.rev) (hne : x ≠ z) :
    ENNReal.ofReal (|f.seminormWeight x *
          A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x -
        f.seminormWeight z *
          A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f z| /
        ‖x - z‖ ^ (1 / 2 : ℝ)) ≤
      ∑ j, ENNReal.ofReal (b.localHolder f i j x z) * ENNReal.ofReal (e.holderRegion j x z) +
        ENNReal.ofReal (b.localHolderSingular f i x z) * ENNReal.ofReal (e.holderSingular x z) := by
  refine (hV.localHolder f i _ _ hP.isTangentiallyOdd_poissonErrorRemainder
    hP.isHalfPlaneStream_poissonErrorRemainder
    (velocityControl_poissonErrorRemainder_lt_top hR hE f.holderSwitch_le_one)
    x hx z hz hxz hne).trans ?_
  gcongr with j
  · exact hE.holderRegion j x hx z hz
  · exact velocityControl_empty_le f.holderSwitch_le_one (hE.holderSingular x hx z hz)

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup
