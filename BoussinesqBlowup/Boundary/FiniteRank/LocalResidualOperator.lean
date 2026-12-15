/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.StoppedBracket
public import BoussinesqBlowup.Boundary.FiniteRank.Bounds
public import PDE.Analysis.Evolution.FiniteRankResponse.Separated
public import BoussinesqBlowup.Boundary.Stability.NonlinearJets
import PDE.Analysis.Calculus.HalfSpaceGluing
import PDE.Common.Euclidean.HalfSpace

/-!
# The local residual operator of the modified system

## Motivation

How large is the forcing of `W₁` by the local residual operator `R_loc` while the coefficients of
the modes are bounded? This module writes `R_loc` as a sum over the modes and takes the
coefficients out of the time integrals, at each point and on each pair of points (step 2 of the
outline, the finite-rank split; the bounds are used in step 4; question `bb-steps`).

## The idea

In the modified system of Part I (5.104) the energy component `W₁` is forced by the local
residual operator `R_loc = 𝓡 + R_ε̄ - D²R_ε̄(0) f_χ`, where `𝓡` is the residual operator (4.20) of
the split, `R_ε̄ = B_op(u(ε̄), Ŵ₂)` is the nonlocal error of the profile Poisson error (5.86), and
the jets of `R_ε̄` at the origin are removed with the nonlinear ranges (5.88), (5.102). Chen and
Hou bound `R_loc` mode by mode: `B_op(u(ε̄), ·)` is linear, so `R_ε̄` and its jets are the Duhamel
integrals of the same quantities for the modes, and

`R_loc(t) = ∑_m [a_m(t)(F̂_m(0) - F̄_m) + ∫₀ᵗ a_m(s) R_loc(F̂_m)(t - s) ds`
`          + 1_{T_m ≤ t} a_m(t - T_m)(F̂_m(T_m) - F̂_m(T_m⁻))]`

with the local evolution residuals `R_loc(F̂_m) = (∂_t - 𝓛^N)F̂_m - D²B_op(u(ε̄), F̂_m)(0) f_χ` of
the modes, where `𝓛^N = 𝓛 - B_op(u(ε̄), ·)`. This is (5.86), (5.88) and (5.102) mode by mode with
the exact mode streams. Part II's `𝓡_num` of a mode carries the initial mismatch and the stop as
atoms at `t = 0` and `t = T_m`, which appear here as the first and last terms, and removes the
jets with the cutoffs `χ_{·2}`; the densities `R_loc(F̂_m)` remove them with `f_χ`, so they also
contain the term `D²B_op(u(ε̄), F̂_m)(0)(f_χ - χ_{·2})` that (5.102) keeps separately.

The densities whose time integrals the tables bound, in the form of (5.87), are those with the
numerical streams, `R^p_m = R_loc(F̂_m) + V_m` (`FrozenProfile.numericalResidual`), with `V_m` the
action on the profile of the velocity remainder of the jet-corrected Poisson error of the mode.
`R^p_m` is the density of the mode in the modified residual (5.102); (5.87) itself bounds the
residual `R_num` and the Poisson errors of the mode separately. The bracket of a
mode is therefore defined for any density `G` (`FiniteRankData.localResidualTerm`), and the sum of
the brackets with the densities `R^p_m` is `R_loc(t) + V(t)`, `V(t) = B_op(u_A(ε̂₁(t)), W̄)`, as in
Part I, Section 5.8; `Stability/ModeErrors.lean` proves this identity and bounds `V`.

The residual operator enters `R_loc` additively, so only the Poisson-error correction
`R_loc(0, G) = B_op(u(ε̄), G) - D²B_op(u(ε̄), G)(0) f_χ` has to be moved through the Duhamel
integrals. Two facts make this possible. The derivatives in `B_op` are taken within the closed
upper half-plane and the jets are limits from the open one, so their linearity is proved for
states that are regular up to the boundary: differentiable for `B_op`, `C²` for the jets, and
`C³` for the jets of `B_op(u(ε̄), ·)`, which contains first derivatives of the state. And for a
separated representation `F̂_m(τ) = ∑_k φ_{mk}(τ) G_{mk}` the Duhamel integral of a mode is a
finite combination of the fixed spatial states `G_{mk}`, with scalar time integrals as
coefficients.

The bound is then the argument of (5.90) at each point: if `|a_m(s)| ≤ C_m` on `[0, t]`, the
`k`-th derivative of the sum `S(t)` of the brackets with the densities `G_m` at `x` is at most
`∑_m C_m (|∇ᵏ(F̂_m(0) - F̄_m)(x)| + ∫₀^∞ |∇ᵏG_m(τ)(x)| dτ + |∇ᵏ(F̂_m(T_m) - F̂_m(T_m⁻))(x)|)`,
uniformly in `t`, at a point near which the densities are finite sums of time coefficients times
spatial factors; for `G_m = R^p_m` these time integrals are the tables of
`LocalEvolutionBounds`. For a pair of points
the bounds of the orders zero and one give the two-point bound of `S_j ψ` for a weight `ψ`: the
values at the two points, or the mean value theorem on the segment. This is how Part I,
Section 5.8 derives the Hölder estimate of `R_loc,i ψᵢ` from the weighted `L∞` and `C¹` bounds
of `R_loc,i`.

## Main results

* `velocityTerm_sum_smul_right`, `originJet_sum_smul`: `B_op(U, ·)` is linear on finite
  combinations of states differentiable within the closed upper half-plane, and the jets at the
  origin are linear on states `C²` there (all velocity fields, all such states).
* `FrozenProfile.Spec.localResidualOperator_zero_sum_smul`: the Poisson-error correction
  `R_ε̄ - D²R_ε̄(0) f_χ` is linear on states `C³` on the closed upper half-plane (all profiles
  with `P.Spec`).
* `FiniteRankData.localResidualTerm`: the contribution of one mode with a density `G`, the
  bracket of the identity above (a definition).
* `FiniteRankData.SeparatedSolution.localResidualOperator_residualOperator`: the identity above,
  the transfer from the residual operator of the split to the local residuals of the modes (all
  profiles with `P.Spec`, all separated representations whose spatial states are `C³` on the
  closed upper half-plane, all data with the weak evolution `FiniteRankData.HasWeakEvolution`,
  all coefficients continuous on `[0, t]`).
* `enorm_sub_mul_le_twoPointBound`: `|Fψ(x) - Fψ(z)| ≤ twoPointBound ψ e⁰ e¹ x z` when
  `|F| ≤ e⁰` and `|∇F| ≤ e¹` on the segment (all functions and weights differentiable on the
  segment).
* `FiniteRankData.contDiffAt_sum_localResidualTerm`: the sum of the brackets is `Cⁿ` at a point
  where the densities are separated with `Cⁿ` factors and the initial mismatches and the jumps
  are `Cⁿ` (all densities, all orders `n`, all such points).
* `FiniteRankData.enorm_iteratedFDeriv_sum_localResidualTerm_le`: Part I (5.90) for the
  derivatives of the sum, at the same points (all densities, all orders `n`, all such points).
* `FiniteRankData.enorm_iteratedFDeriv_sum_localResidualTerm_le_of_certificates`: the same on
  the quadrant for the densities `R^p_m` and the orders up to two, against the pointwise tables of
  the local evolution budget (all data with `SpaceTimeCertificates` and
  `LocalEvolutionCertificates`).
* `FiniteRankData.enorm_sub_sum_localResidualTerm_mul_le`: `|S_j ψ(x) - S_j ψ(z)| ≤
  increment(x, z)` for the densities `R^p_m`, the two-point bound by the envelopes of the orders
  zero and one, for every pair whose segment lies in the quadrant and every weight `ψ`
  differentiable on the segment (the same data).
* `LocalEvolutionBudget.envelope_const_mul`, `LocalEvolutionBudget.increment_const_mul`: the
  envelope and the increment scale with the coefficient bounds (all budgets, all `q ≥ 0`).

## Relations

The operators are `FrozenProfile.localResidualOperator` and `FrozenProfile.poissonErrorTerm`
(`Interfaces/LocalResidual.lean`), `FrozenProfile.localEvolutionResidual`
(`Interfaces/LocalEvolution.lean`), and `residualOperator` (`FiniteRank/Evolution.lean`). The
linearity rests on `PDE.partialDerivWithin_sum_smul` of PDEAtlas and on the jets as derivatives
within the closed half-plane (`mixedDerivAtOrigin_eq_partialDerivWithin`,
`Stability/NonlinearJets.lean`). The transfer uses `FiniteRankData.SeparatedSolution.duhamel_eq`
(`FiniteRank/Operator.lean`), which writes the Duhamel integral of a mode as a combination of its
spatial states, and `PDE.Analysis.Evolution.integral_smul_eq_sum_smul` of PDEAtlas. The
derivative bound uses `PDE.Analysis.Evolution.IsSeparatedAt.enorm_iteratedFDeriv_integral_smul_le`
of PDEAtlas; `enorm_iteratedFDeriv_sum_localResidualTerm_le_of_certificates` is its corollary
with the tables of `LocalEvolutionBounds`, and the two-point bound uses it with
`enorm_sub_mul_le_twoPointBound`, which rests on the mean value theorem
`Convex.norm_image_sub_le_of_norm_fderiv_le` of Mathlib. The envelope, the increment and
`twoPointBound` are in `Interfaces/LocalEvolution.lean`.

Later modules use these results as follows. `Stability/ModeErrors.lean` writes `R_loc(t)` as the
sum of the brackets with the densities `R^p_m` minus `V(t)`, with the transfer
`localResidualOperator_residualOperator_component`, and bounds the Poisson error `ε̂₁(t)` with
`enorm_sub_mul_le_twoPointBound`; it bounds `R_loc` at a point and on a pair of points by the two
bounds of the sum (`enorm_iteratedFDeriv_sum_localResidualTerm_le_of_certificates`,
`enorm_sub_sum_localResidualTerm_mul_le`) and those of `V(t)`.
`Stability/FiniteRankStability.lean` inserts the coefficient bounds of the bootstrap and compares
the results with the tables of the forcing (`SplitHistory.IsSplit.dominates`,
`SplitHistory.IsSplit.holderNonlinear`). For 3D Euler,
`EulerBlowup/Boundary/Stability/PlanarTables.lean` does the same with the Euler coefficients and
`LocalEvolutionBudget.envelope_const_mul`, `LocalEvolutionBudget.increment_const_mul`, and
`EulerBlowup/Boundary/Stability/SplitConstruction.lean` uses `originJet_sum_smul`. The other
results are used only inside this module.

## What stays open

The coefficient bounds `|a_m(s)| ≤ C_m` are hypotheses of every bound here; under the bootstrap
assumption they are proved in `SplitHistory.IsSplit.coefficientBounds`. The derivatives of the
initial mismatches and of the jumps and the time integrals of the derivatives of the local
residuals of the modes are not computed: their tables are the hypotheses
`LocalEvolutionCertificates` of this separate-envelope estimate, not headline inputs. The
separated representation of the modes with `C³` spatial states is a hypothesis too
(`FiniteRankData.Spec.separated`). The residual `𝓡_num` of Part II is not defined in this
library: its relation to the densities is the remark above. The derivative bound says nothing at
a point where a density is not separated to that order, and the two-point bound needs the order
one on the whole segment.

## References

Chen and Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with
smooth data I: Analysis*, arXiv:2210.07191, (5.85)-(5.90), (5.102), (5.104); *II: Rigorous
Numerics*, arXiv:2305.05660v3, (3.35)-(3.40).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE.Analysis.Evolution
open PDE (advectiveDerivativeWithin partialDerivWithin)
open scoped ENNReal Interval Topology

set_option linter.missingDocs true

/-! ### Linearity of `B_op` and of the jets in the state -/

section Linearity

variable {ι : Type*} (s : Finset ι) (w : ι → ℝ)

/-- The transport term is linear on fields differentiable within the closed upper half-plane. -/
theorem transportTerm_sum_smul (Uu Uv : ℝ^2 → ℝ) (f : ι → ℝ^2 → ℝ)
    (hf : ∀ k ∈ s, DifferentiableOn ℝ (f k) {y | 0 ≤ y 1}) (x : ℝ^2) :
    transportTerm Uu Uv (∑ k ∈ s, w k • f k) x = ∑ k ∈ s, w k * transportTerm Uu Uv (f k) x := by
  have hu := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have hc : IsClosed {y : ℝ^2 | 0 ≤ y 1} := PDE.Common.isClosed_coordinateClosedHalfSpace 1
  simp only [transportTerm, PDE.partialDerivWithin_sum_smul s w f _ hc hu hf x, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The components of a finite combination of states. -/
theorem PerturbationState.sum_smul_component (G : ι → PerturbationState) (j : Fin 3) :
    (∑ k ∈ s, w k • G k).component j = ∑ k ∈ s, w k • (G k).component j := by
  rw [PerturbationState.sum_component]
  exact Finset.sum_congr rfl fun k _ ↦ PerturbationState.smul_component _ _ _

/-- **`B_op(U, ·)` is linear in the state** on states whose components are differentiable within
the closed upper half-plane, at every point: `B_op(U, ∑ₖ wₖ Gₖ) = ∑ₖ wₖ B_op(U, Gₖ)` for every
velocity field `U` with strain `c`. With `U = u(ε̄)` this is the linearity of the nonlocal error
`R_ε̄`, which lets it pass under the Duhamel integrals of the modes. Proof: `B_op` consists of
transport terms and of products with the fields of `U`, and the derivatives within the closed
half-plane are linear on differentiable functions (`transportTerm_sum_smul`). -/
theorem velocityTerm_sum_smul_right (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ)
    (G : ι → PerturbationState)
    (hG : ∀ k ∈ s, ∀ j, DifferentiableOn ℝ ((G k).component j) {y | 0 ≤ y 1}) (j : Fin 3)
    (x : ℝ^2) :
    (velocityTerm U c (∑ k ∈ s, w k • G k)).component j x =
      ∑ k ∈ s, w k * (velocityTerm U c (G k)).component j x := by
  have hω : (∑ k ∈ s, w k • G k).omega = ∑ k ∈ s, w k • (G k).omega :=
    PerturbationState.sum_smul_component s w G 0
  have hη : (∑ k ∈ s, w k • G k).eta = ∑ k ∈ s, w k • (G k).eta :=
    PerturbationState.sum_smul_component s w G 1
  have hξ : (∑ k ∈ s, w k • G k).xi = ∑ k ∈ s, w k • (G k).xi :=
    PerturbationState.sum_smul_component s w G 2
  have tω := transportTerm_sum_smul s w (U .u) (U .v) (fun k ↦ (G k).omega)
    (fun k hk ↦ hG k hk 0) x
  have tη := transportTerm_sum_smul s w (U .u) (U .v) (fun k ↦ (G k).eta)
    (fun k hk ↦ hG k hk 1) x
  have tξ := transportTerm_sum_smul s w (U .u) (U .v) (fun k ↦ (G k).xi)
    (fun k hk ↦ hG k hk 2) x
  fin_cases j
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PerturbationState.component_zero,
      PerturbationState.component_one, PerturbationState.component_two]
    simp only [velocityTerm, hω, hη, hξ, tω, tη, tξ, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- The second derivatives within the closed upper half-plane are linear on functions `C²`
there. -/
theorem partialDerivWithin_partialDerivWithin_sum_smul (f : ι → ℝ^2 → ℝ)
    (hf : ∀ k ∈ s, ContDiffOn ℝ 2 (f k) {y | 0 ≤ y 1}) (a b : Fin 2) (x : ℝ^2) :
    partialDerivWithin a (partialDerivWithin b (∑ k ∈ s, w k • f k) {y | 0 ≤ y 1})
        {y | 0 ≤ y 1} x =
      ∑ k ∈ s, w k * partialDerivWithin a (partialDerivWithin b (f k) {y | 0 ≤ y 1})
        {y | 0 ≤ y 1} x := by
  have hu := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have hc : IsClosed {y : ℝ^2 | 0 ≤ y 1} := PDE.Common.isClosed_coordinateClosedHalfSpace 1
  have h1 : partialDerivWithin b (∑ k ∈ s, w k • f k) {y | 0 ≤ y 1} =
      ∑ k ∈ s, w k • partialDerivWithin b (f k) {y | 0 ≤ y 1} := by
    funext y
    rw [PDE.partialDerivWithin_sum_smul s w f b hc hu
      (fun k hk ↦ (hf k hk).differentiableOn (by norm_num)) y, Finset.sum_apply]
    rfl
  rw [h1, PDE.partialDerivWithin_sum_smul s w _ a hc hu
    (fun k hk ↦ ((hf k hk).partialDerivWithin (m := 1) b hu (by norm_num)).differentiableOn
      (by norm_num)) x]
  rfl

/-- The jets `D²G(0)` as the jets of the components. -/
theorem PerturbationState.originJet_eq (G : PerturbationState) (j : Fin 3) :
    G.originJet j =
      ![mixedDerivAtOrigin, mixedDerivAtOrigin, xxDerivAtOrigin] j (G.component j) := by
  fin_cases j <;> rfl

/-- **The jets at the origin are linear** on states whose components are `C²` on the closed
upper half-plane: `D²(∑ₖ wₖ Gₖ)(0) = ∑ₖ wₖ D²Gₖ(0)` with `D² = (∂_xy, ∂_xy, ∂_xx)`. The jets are
limits from the open upper half-plane, so the regularity up to the boundary is needed. The
result is used for the jets of `R_ε̄` below and for the nonlinear coefficients of the 3D Euler
split. Proof: for a `C²` component the jet is the second derivative within the closed half-plane
at the origin (`mixedDerivAtOrigin_eq_partialDerivWithin`,
`xxDerivAtOrigin_eq_partialDerivWithin`), and that derivative is linear. -/
theorem originJet_sum_smul (G : ι → PerturbationState)
    (hG : ∀ k ∈ s, ∀ j, ContDiffOn ℝ 2 ((G k).component j) {y | 0 ≤ y 1}) (j : Fin 3) :
    (∑ k ∈ s, w k • G k).originJet j = ∑ k ∈ s, w k * (G k).originJet j := by
  have hsum : ∀ i, ContDiffOn ℝ 2 ((∑ k ∈ s, w k • G k).component i) {y | 0 ≤ y 1} := by
    intro i
    rw [PerturbationState.sum_smul_component, Finset.sum_fn]
    exact ContDiffOn.sum fun k hk ↦ (hG k hk i).const_smul (w k)
  simp only [PerturbationState.originJet_eq]
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [mixedDerivAtOrigin_eq_partialDerivWithin (hsum 0), PerturbationState.sum_smul_component,
      partialDerivWithin_partialDerivWithin_sum_smul s w _ (fun k hk ↦ hG k hk 0)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [mixedDerivAtOrigin_eq_partialDerivWithin (hG k hk 0)]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mixedDerivAtOrigin_eq_partialDerivWithin (hsum 1), PerturbationState.sum_smul_component,
      partialDerivWithin_partialDerivWithin_sum_smul s w _ (fun k hk ↦ hG k hk 1)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [mixedDerivAtOrigin_eq_partialDerivWithin (hG k hk 1)]
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [xxDerivAtOrigin_eq_partialDerivWithin (hsum 2), PerturbationState.sum_smul_component,
      partialDerivWithin_partialDerivWithin_sum_smul s w _ (fun k hk ↦ hG k hk 2)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [xxDerivAtOrigin_eq_partialDerivWithin (hG k hk 2)]

/-- The velocity quantities of a stream function `C⁴` on the closed upper half-plane are `C²`
there. -/
theorem contDiffOn_streamVelocity {ψ : ℝ^2 → ℝ} (hψ : ContDiffOn ℝ 4 ψ {y | 0 ≤ y 1})
    (f : VelocityComponent) : ContDiffOn ℝ 2 (streamVelocity ψ f) {y | 0 ≤ y 1} := by
  have hu := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have h1 : ∀ i : Fin 2, ContDiffOn ℝ 3 (partialDerivWithin i ψ {y | 0 ≤ y 1}) {y | 0 ≤ y 1} :=
    fun i ↦ hψ.partialDerivWithin (m := 3) i hu (by norm_num)
  have h2 : ∀ i i' : Fin 2, ContDiffOn ℝ 2 (partialDerivWithin i'
      (partialDerivWithin i ψ {y | 0 ≤ y 1}) {y | 0 ≤ y 1}) {y | 0 ≤ y 1} :=
    fun i i' ↦ (h1 i).partialDerivWithin (m := 2) i' hu (by norm_num)
  cases f
  · exact ((h1 1).neg).of_le (by norm_num)
  · exact (h1 0).of_le (by norm_num)
  · exact (h2 1 0).neg
  · exact (h2 1 1).neg
  · exact h2 0 0

end Linearity

/-! ### The Poisson-error correction of a state -/

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The residual operator enters `R_loc` additively: `R_loc(R, W₂) = R + R_loc(0, W₂)`, where
`R_loc(0, W₂) = B_op(u(ε̄), W₂) - D²B_op(u(ε̄), W₂)(0) f_χ` is the Poisson-error correction. -/
theorem localResidualOperator_eq_add (R W₂ : PerturbationState) :
    P.localResidualOperator R W₂ = R + P.localResidualOperator 0 W₂ := by
  simp only [localResidualOperator, zero_add]
  abel

/-- A component of the Poisson-error correction. -/
theorem localResidualOperator_zero_component (G : PerturbationState) (j : Fin 3) (x : ℝ^2) :
    (P.localResidualOperator 0 G).component j x =
      (P.poissonErrorTerm G).component j x -
        (P.poissonErrorTerm G).originJet j * (nonlinearRange j).component j x := by
  have h := sum_smul_nonlinearRange_component (fun k ↦ (P.poissonErrorTerm G).originJet k) j x
  simp only [localResidualOperator, PerturbationState.sub_component, Pi.sub_apply, zero_add, h]

variable {P}

/-- **The Poisson-error correction is linear** on states `C³` on the closed upper half-plane:
`R_loc(0, ∑ₖ wₖ Gₖ) = ∑ₖ wₖ R_loc(0, Gₖ)` at every point. This moves the correction from the
finite-rank part to the spatial states of the modes. Proof: `B_op(u(ε̄), ·)` is linear
(`velocityTerm_sum_smul_right`); the stream function of the Poisson error is `C⁴` up to the
boundary, so each `B_op(u(ε̄), Gₖ)` is `C²` there and the jets are linear on these states
(`originJet_sum_smul`). -/
theorem Spec.localResidualOperator_zero_sum_smul (hP : P.Spec) {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (G : ι → PerturbationState)
    (hG : ∀ k ∈ s, ∀ j, ContDiffOn ℝ 3 ((G k).component j) {y | 0 ≤ y 1}) (j : Fin 3)
    (x : ℝ^2) :
    (P.localResidualOperator 0 (∑ k ∈ s, w k • G k)).component j x =
      ∑ k ∈ s, w k * (P.localResidualOperator 0 (G k)).component j x := by
  have hd : ∀ k ∈ s, ∀ i, DifferentiableOn ℝ ((G k).component i) {y | 0 ≤ y 1} :=
    fun k hk i ↦ (hG k hk i).differentiableOn (by norm_num)
  have hpt : ∀ i y, (P.poissonErrorTerm (∑ k ∈ s, w k • G k)).component i y =
      ∑ k ∈ s, w k * (P.poissonErrorTerm (G k)).component i y :=
    fun i y ↦ velocityTerm_sum_smul_right s w _ _ G hd i y
  have hfun : P.poissonErrorTerm (∑ k ∈ s, w k • G k) =
      ∑ k ∈ s, w k • P.poissonErrorTerm (G k) := by
    refine (PerturbationState.equivComponents).injective (funext fun i ↦ funext fun y ↦ ?_)
    change (P.poissonErrorTerm (∑ k ∈ s, w k • G k)).component i y =
      (∑ k ∈ s, w k • P.poissonErrorTerm (G k)).component i y
    rw [hpt, PerturbationState.sum_smul_component, Finset.sum_apply]
    rfl
  have hU := contDiffOn_streamVelocity hP.poissonErrorStream_contDiffOn
  have hjet := originJet_sum_smul s w (fun k ↦ P.poissonErrorTerm (G k))
    (fun k hk i ↦ contDiffOn_velocityTerm hU (hG k hk) i) j
  rw [P.localResidualOperator_zero_component, hfun, hjet, PerturbationState.sum_smul_component,
    Finset.sum_apply]
  simp only [P.localResidualOperator_zero_component, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end FrozenProfile

/-! ### The local residual operator of the finite-rank part -/

namespace FiniteRankData

variable (D : FiniteRankData) (P : FrozenProfile)

namespace SeparatedSolution

variable {D P}

/-- The Poisson-error correction of a mode is the combination of those of its spatial states. -/
theorem localResidualOperator_zero_solution (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1}) (m : D.Mode)
    (τ : ℝ) (j : Fin 3) (x : ℝ^2) :
    (P.localResidualOperator 0 (D.solution m τ)).component j x =
      ∑ k, R.coeff m k τ * (P.localResidualOperator 0 (R.field m k)).component j x := by
  rw [R.solution_eq m τ]
  exact hP.localResidualOperator_zero_sum_smul _ _ _ (fun k _ ↦ hreg m k) j x

/-- The Duhamel integral of the Poisson-error correction of a mode is integrable. -/
theorem intervalIntegrable_localResidualOperator_zero (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1}) {a : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (ha : ContinuousOn a (Icc 0 t)) (m : D.Mode) (j : Fin 3) (x : ℝ^2) :
    IntervalIntegrable
      (fun s ↦ a s * (P.localResidualOperator 0 (D.solution m (t - s))).component j x)
      volume 0 t := by
  simp only [R.localResidualOperator_zero_solution hP hreg, Finset.mul_sum, ← mul_assoc]
  have h := IntervalIntegrable.sum Finset.univ fun k _ ↦
    (intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m k t)
      (R.bounded_coeff m k t) ha).mul_const
        ((P.localResidualOperator 0 (R.field m k)).component j x)
  convert h using 1
  funext s
  simp only [Finset.sum_apply]

/-- **The correction commutes with the Duhamel integral of a mode**:
`R_loc(0, ∫₀ᵗ a(s) F̂_m(t - s) ds) = ∫₀ᵗ a(s) R_loc(0, F̂_m(t - s)) ds`. -/
theorem localResidualOperator_zero_duhamel (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1}) {a : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (ha : ContinuousOn a (Icc 0 t)) (m : D.Mode) (j : Fin 3) (x : ℝ^2) :
    (P.localResidualOperator 0 (duhamel a (D.solution m) t)).component j x =
      (duhamel a (fun τ ↦ P.localResidualOperator 0 (D.solution m τ)) t).component j x := by
  have hint : ∀ k, IntervalIntegrable (fun s ↦ a s * R.coeff m k (t - s)) volume 0 t :=
    fun k ↦ intervalIntegrable_mul_kernel ht (R.aestronglyMeasurable_coeff m k t)
      (R.bounded_coeff m k t) ha
  rw [R.duhamel_eq ht ha m, hP.localResidualOperator_zero_sum_smul _ _ _ (fun k _ ↦ hreg m k) j x,
    duhamel_component]
  have h := integral_smul_eq_sum_smul (K := ∅)
    (g := fun τ ↦ (P.localResidualOperator 0 (D.solution m τ)).component j x)
    (φ := R.coeff m) (v := fun k ↦ (P.localResidualOperator 0 (R.field m k)).component j x)
    countable_empty (fun τ _ _ ↦ R.localResidualOperator_zero_solution hP hreg m τ j x) ht hint
  simp only [smul_eq_mul] at h
  exact h.symm

/-- The Duhamel components of a mode are `C³` on the closed upper half-plane when its spatial
states are. -/
theorem contDiffOn_duhamel (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1}) {a : ℝ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (ha : ContinuousOn a (Icc 0 t)) (m : D.Mode) (j : Fin 3) :
    ContDiffOn ℝ 3 ((duhamel a (D.solution m) t).component j) {y | 0 ≤ y 1} := by
  rw [R.duhamel_eq ht ha m, PerturbationState.sum_smul_component, Finset.sum_fn]
  exact ContDiffOn.sum fun k _ ↦
    (hreg m k j).const_smul (∫ r in 0..t, a r * R.coeff m k (t - r))

/-- **The correction of the finite-rank part is the sum of the Duhamel integrals of the
corrections of the modes.** -/
theorem localResidualOperator_zero_sum_duhamel (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (j : Fin 3) (x : ℝ^2) :
    (P.localResidualOperator 0 (∑ m, duhamel (a m) (D.solution m) t)).component j x =
      ∑ m, (duhamel (a m) (fun τ ↦ P.localResidualOperator 0 (D.solution m τ)) t).component j
        x := by
  have h1 : (∑ m, duhamel (a m) (D.solution m) t) =
      ∑ m, (1 : ℝ) • duhamel (a m) (D.solution m) t := by simp
  rw [h1, hP.localResidualOperator_zero_sum_smul _ _ _
    (fun m _ ↦ R.contDiffOn_duhamel hreg ht (ha m) m) j x]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [one_mul, R.localResidualOperator_zero_duhamel hP hreg ht (ha m) m j x]

/-- The local evolution residual is the evolution residual plus the Poisson-error correction. -/
theorem _root_.Boussinesq.BoundaryBlowup.FrozenProfile.localEvolutionResidual_eq_add
    (P : FrozenProfile) (F : ℝ → PerturbationState) (Ψ : ℝ → ℝ^2 → ℝ) (τ : ℝ) :
    P.localEvolutionResidual F Ψ τ =
      P.evolutionResidual F Ψ τ + P.localResidualOperator 0 (F τ) :=
  P.localResidualOperator_eq_add _ _

/-- The Duhamel integral of the local evolution residual of a mode is integrable. -/
theorem intervalIntegrable_localEvolutionResidual (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ContinuousOn a (Icc 0 t)) (m : D.Mode) (j : Fin 3) (x : ℝ^2) :
    IntervalIntegrable (fun s ↦ a s *
      (P.localEvolutionResidual (D.solution m) (D.solutionStream m) (t - s)).component j x)
      volume 0 t := by
  simpa only [FrozenProfile.localEvolutionResidual_eq_add, PerturbationState.add_component,
    Pi.add_apply, Pi.add_def, mul_add] using
    (intervalIntegrable_mul_comp_sub ht (hE.integrableOn_evolutionResidual m j x t) ha).add
      (R.intervalIntegrable_localResidualOperator_zero hP hreg ht ha m j x)

/-- **The transfer to the local residuals of the modes**, Part I (5.86), (5.88) and (5.102) mode
by mode. For a separated representation of the modes with spatial states `C³` on the closed upper
half-plane and coefficients continuous on `[0, t]`, the local residual operator of the finite-rank
part is the sum over the modes of the initial mismatch, the Duhamel integral of the local
evolution residual and the stopping jump:
`R_loc(𝓡(t), Ŵ₂(t)) = ∑_m localResidualTerm_m(t)`, at every point. It reduces the bound of
`R_loc` to bounds of the modes, which do not depend on the solution. Proof:
`R_loc(𝓡, Ŵ₂) = 𝓡 + R_loc(0, Ŵ₂)`; the correction `R_loc(0, ·)` commutes with the sum over the
modes and with their Duhamel integrals (`localResidualOperator_zero_sum_duhamel`); for each mode
the integrals of the evolution residual and of the correction add up to the integral of the local
evolution residual. -/
theorem localResidualOperator_residualOperator (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3) (x : ℝ^2) :
    (P.localResidualOperator (residualOperator P D a t)
        (∑ m, duhamel (a m) (D.solution m) t)).component j x =
      (∑ m, D.localResidualTerm P a
        (fun m ↦ P.localEvolutionResidual (D.solution m) (D.solutionStream m)) m t).component j
          x := by
  rw [P.localResidualOperator_eq_add, PerturbationState.add_component, Pi.add_apply,
    R.localResidualOperator_zero_sum_duhamel hP hreg ht ha j x, residualOperator,
    PerturbationState.sum_component, Finset.sum_apply, PerturbationState.sum_component,
    Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [FiniteRankData.residualTerm, FiniteRankData.localResidualTerm,
    PerturbationState.add_component, Pi.add_apply, duhamel_component]
  have hER := intervalIntegrable_mul_comp_sub ht (hE.integrableOn_evolutionResidual m j x t) (ha m)
  have hQ := R.intervalIntegrable_localResidualOperator_zero hP hreg ht (ha m) m j x
  have hsplit : ∫ s in 0..t, a m s *
      (P.localEvolutionResidual (D.solution m) (D.solutionStream m) (t - s)).component j x =
      (∫ s in 0..t, a m s *
        (P.evolutionResidual (D.solution m) (D.solutionStream m) (t - s)).component j x) +
      ∫ s in 0..t, a m s * (P.localResidualOperator 0 (D.solution m (t - s))).component j x := by
    rw [← intervalIntegral.integral_add hER hQ]
    simp only [FrozenProfile.localEvolutionResidual_eq_add, PerturbationState.add_component,
      Pi.add_apply, mul_add]
  rw [hsplit]
  ring

end SeparatedSolution

end FiniteRankData

/-! ### Bounds of the contributions of the modes -/

/-- **The two-point bound of a product** `F ψ` by the mean value theorem: if `F` and `ψ` are
differentiable on the segment from `x` to `z` and `|F| ≤ e⁰`, `|∇F| ≤ e¹` there, then
`|F ψ(x) - F ψ(z)|` is at most `twoPointBound ψ e⁰ e¹ x z`, the smaller of the bound by the values
at the two points and the bound by the derivative `F ∇ψ + ψ ∇F` on the segment. Proof: the
triangle inequality, and the mean value theorem `Convex.norm_image_sub_le_of_norm_fderiv_le` of
Mathlib. -/
theorem enorm_sub_mul_le_twoPointBound {F ψ : ℝ^2 → ℝ} {e₀ e₁ : ℝ^2 → ℝ≥0∞} {x z : ℝ^2}
    (hF : ∀ y ∈ segment ℝ x z, DifferentiableAt ℝ F y)
    (hψ : ∀ y ∈ segment ℝ x z, DifferentiableAt ℝ ψ y)
    (h0 : ∀ y ∈ segment ℝ x z, ‖F y‖ₑ ≤ e₀ y)
    (h1 : ∀ y ∈ segment ℝ x z, ‖fderiv ℝ F y‖ₑ ≤ e₁ y) :
    ‖F x * ψ x - F z * ψ z‖ₑ ≤ twoPointBound ψ e₀ e₁ x z := by
  unfold twoPointBound
  refine le_min ?_ ?_
  -- the values at the two points
  · refine eNorm_sub_le.trans (add_le_add ?_ ?_)
    · rw [eNorm_mul, mul_comm]
      exact mul_le_mul' le_rfl (h0 x (left_mem_segment ℝ x z))
    · rw [eNorm_mul, mul_comm]
      exact mul_le_mul' le_rfl (h0 z (right_mem_segment ℝ x z))
  -- the mean value theorem on the segment
  set S := ⨆ y ∈ segment ℝ x z, (‖fderiv ℝ ψ y‖ₑ * e₀ y + ‖ψ y‖ₑ * e₁ y)
  rcases eq_or_ne S ⊤ with hS | hS
  · rcases eq_or_ne x z with rfl | hxz
    · simp
    · rw [hS, ENNReal.mul_top (eNorm_ne_zero.2 (sub_ne_zero.2 hxz))]
      exact le_top
  have hbound : ∀ y ∈ segment ℝ x z, ‖fderiv ℝ (fun y ↦ F y * ψ y) y‖ ≤ S.toReal := by
    intro y hy
    rw [← ENNReal.ofReal_le_iff_le_toReal hS, ofReal_norm, fderiv_fun_mul (hF y hy) (hψ y hy)]
    refine le_trans (eNorm_add_le (F y • fderiv ℝ ψ y) (ψ y • fderiv ℝ F y))
      (le_trans (add_le_add ?_ ?_) (le_iSup₂ (f := fun y (_ : y ∈ segment ℝ x z) ↦
        ‖fderiv ℝ ψ y‖ₑ * e₀ y + ‖ψ y‖ₑ * e₁ y) y hy))
    · rw [eNorm_smul, mul_comm]
      exact mul_le_mul' le_rfl (h0 y hy)
    · rw [eNorm_smul]
      exact mul_le_mul' le_rfl (h1 y hy)
  have hmvt := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le
    (f := fun y ↦ F y * ψ y) (fun y hy ↦ (hF y hy).mul (hψ y hy)) hbound
    (right_mem_segment ℝ x z) (left_mem_segment ℝ x z)
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖F x * ψ x - F z * ψ z‖ ≤ ENNReal.ofReal (S.toReal * ‖x - z‖) :=
        ENNReal.ofReal_le_ofReal hmvt
    _ = ‖x - z‖ₑ * S := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hS, ofReal_norm,
          mul_comm]

namespace FiniteRankData

variable {P : FrozenProfile} {D : FiniteRankData}

/-- A component of the contribution of a mode: the initial mismatch, the Duhamel integral of the
component of the density, and the jump. -/
theorem localResidualTerm_component (a : D.Mode → ℝ → ℝ) (G : D.Mode → ℝ → PerturbationState)
    (m : D.Mode) (t : ℝ) (j : Fin 3) :
    (D.localResidualTerm P a G m t).component j =
      a m t • (D.solution m 0 - D.range P m).component j +
        (fun y ↦ ∫ s in 0..t, a m s • (G m (t - s)).component j y) +
        if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) • (D.jump m).component j
        else 0 := by
  funext y
  simp only [FiniteRankData.localResidualTerm, PerturbationState.add_component,
    PerturbationState.smul_component, Pi.add_apply, Pi.smul_apply, duhamel_component,
    smul_eq_mul]
  split_ifs <;> simp [PerturbationState.zero_component, PerturbationState.smul_component]

/-- **The sum of the contributions of the modes is `Cᵏ` at a point** where the initial mismatches
and the jumps of the modes are `Cᵏ` and the densities `G_m` are separated to order `k`, when the
coefficients are continuous on `[0, t]`. The two-point bound below needs it at the order one.
Proof: the initial mismatch and the jump of a mode enter with constant factors, and the Duhamel
integral of a separated field is `Cᵏ` (`IsSeparatedAt.contDiffAt_integral_smul` of PDEAtlas). -/
theorem contDiffAt_sum_localResidualTerm {a : D.Mode → ℝ → ℝ}
    {G : D.Mode → ℝ → PerturbationState} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) {k : ℕ} (j : Fin 3) {x : ℝ^2}
    (hinit : ∀ m, ContDiffAt ℝ k ((D.solution m 0 - D.range P m).component j) x)
    (hjump : ∀ m, ContDiffAt ℝ k ((D.jump m).component j) x)
    (hsep : ∀ m, IsSeparatedAt k (fun τ ↦ (G m τ).component j) x) :
    ContDiffAt ℝ k ((∑ m, D.localResidualTerm P a G m t).component j) x := by
  rw [PerturbationState.sum_component, Finset.sum_fn]
  refine ContDiffAt.sum fun m _ ↦ ?_
  rw [localResidualTerm_component]
  refine (((hinit m).const_smul (a m t)).add ((hsep m).contDiffAt_integral_smul ht (ha m))).add ?_
  split_ifs
  · exact (hjump m).const_smul (a m (t - D.stoppingTime m))
  · exact contDiffAt_const

namespace SeparatedSolution

/-- The local residual operator of the finite-rank part as a function, componentwise. -/
theorem localResidualOperator_residualOperator_component (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3) :
    (P.localResidualOperator (residualOperator P D a t)
        (∑ m, duhamel (a m) (D.solution m) t)).component j =
      ∑ m, (D.localResidualTerm P a (fun m ↦
        P.localEvolutionResidual (D.solution m) (D.solutionStream m)) m t).component j := by
  funext x
  rw [R.localResidualOperator_residualOperator hP hreg hE ht ha j x,
    PerturbationState.sum_component]

end SeparatedSolution

/-- **Part I (5.90) for the derivatives of the sum of the contributions of the modes.** At a point
`x` where the initial mismatches and the jumps of the modes are `Cᵏ` and the densities `G_m` are
separated to order `k`, if `|a_m(s)| ≤ C_m` and `a_m` is continuous on `[0, t]`, then the `k`-th
derivative of the component `j` of `∑_m localResidualTerm_m(t)` at `x` is at most
`∑_m C_m (‖∇ᵏ(F̂_m(0) - F̄_m)ⱼ(x)‖ + ∫₀^∞ ‖∇ᵏG_m(τ)ⱼ(x)‖ dτ + ‖∇ᵏ(F̂_m(T_m) - F̂_m(T_m⁻))ⱼ(x)‖)`. It
is the general form of the bound with tables that follows. Proof: each of the three terms of a
mode is `Cᵏ` at `x`, so the derivative of the sum is the sum of the derivatives; for a separated
field the derivative passes under the time integral
(`IsSeparatedAt.enorm_iteratedFDeriv_integral_smul_le` of PDEAtlas). -/
theorem enorm_iteratedFDeriv_sum_localResidualTerm_le {a : D.Mode → ℝ → ℝ}
    {G : D.Mode → ℝ → PerturbationState} {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ m, 0 ≤ D.stoppingTime m) {C : D.Mode → ℝ}
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    {k : ℕ} (j : Fin 3) {x : ℝ^2}
    (hinit : ∀ m, ContDiffAt ℝ k ((D.solution m 0 - D.range P m).component j) x)
    (hjump : ∀ m, ContDiffAt ℝ k ((D.jump m).component j) x)
    (hsep : ∀ m, IsSeparatedAt k (fun τ ↦ (G m τ).component j) x) :
    ‖iteratedFDeriv ℝ k ((∑ m, D.localResidualTerm P a G m t).component j) x‖ₑ ≤
      ∑ m, ENNReal.ofReal (C m) *
        (‖iteratedFDeriv ℝ k ((D.solution m 0 - D.range P m).component j) x‖ₑ +
          (∫⁻ τ in Ioi 0, ‖iteratedFDeriv ℝ k ((G m τ).component j) x‖ₑ) +
          ‖iteratedFDeriv ℝ k ((D.jump m).component j) x‖ₑ) := by
  -- the sum of the three terms of `localResidualTerm` over the modes
  rw [PerturbationState.sum_component]
  set J : D.Mode → ℝ^2 → ℝ := fun m ↦
    if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) • (D.jump m).component j else 0
  have hterm : ∀ m, (D.localResidualTerm P a G m t).component j =
      a m t • (D.solution m 0 - D.range P m).component j +
        (fun y ↦ ∫ s in 0..t, a m s • (G m (t - s)).component j y) + J m :=
    fun m ↦ localResidualTerm_component a G m t j
  -- each of the three terms of a mode is `Cᵏ` at `x`
  have hJ : ∀ m, ContDiffAt ℝ k (J m) x := fun m ↦ by
    simp only [J]
    split_ifs
    · exact (hjump m).const_smul (a m (t - D.stoppingTime m))
    · exact contDiffAt_const
  have hD : ∀ m, ContDiffAt ℝ k (fun y ↦ ∫ s in 0..t, a m s • (G m (t - s)).component j y) x :=
    fun m ↦ (hsep m).contDiffAt_integral_smul ht (ha m)
  have hI : ∀ m, ContDiffAt ℝ k (a m t • (D.solution m 0 - D.range P m).component j) x :=
    fun m ↦ (hinit m).const_smul (a m t)
  have henorm : ∀ m, ∀ s ∈ Icc 0 t, ‖a m s‖ₑ ≤ ENNReal.ofReal (C m) := fun m s hs ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hC m s hs)
  -- the derivative of the sum over the modes is the sum of the derivatives of the modes
  rw [iteratedFDeriv_sum_apply fun m _ ↦ by rw [hterm m]; exact ((hI m).add (hD m)).add (hJ m)]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  have hID : ContDiffAt ℝ k (a m t • (D.solution m 0 - D.range P m).component j +
      fun y ↦ ∫ s in 0..t, a m s • (G m (t - s)).component j y) x := (hI m).add (hD m)
  rw [hterm m, iteratedFDeriv_add_apply hID (hJ m),
    iteratedFDeriv_add_apply (hI m) (hD m), iteratedFDeriv_const_smul_apply (hinit m),
    mul_add, mul_add]
  refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  -- the initial mismatch, with the coefficient at time `t`
  · rw [eNorm_smul]
    exact mul_le_mul' (henorm m t ⟨ht, le_rfl⟩) le_rfl
  -- the Duhamel integral: the derivative passes under the time integral of a separated field
  · exact (hsep m).enorm_iteratedFDeriv_integral_smul_le ht (ha m) (hC m)
  -- the jump, present when `T_m ≤ t`, with the coefficient at time `t - T_m`
  · simp only [J]
    split_ifs with hlt
    · rw [iteratedFDeriv_const_smul_apply (hjump m), eNorm_smul]
      exact mul_le_mul' (henorm m _ ⟨sub_nonneg.2 hlt, sub_le_self t (hT m)⟩) le_rfl
    · rw [iteratedFDeriv_zero, Pi.zero_apply, eNorm_zero]
      exact zero_le

/-- The derivative bound for the local residual operator uses the exact local evolution density. -/
theorem SeparatedSolution.enorm_iteratedFDeriv_localResidualOperator_le
    (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {C : D.Mode → ℝ}
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    {k : ℕ} (j : Fin 3) {x : ℝ^2}
    (hinit : ∀ m, ContDiffAt ℝ k ((D.solution m 0 - D.range P m).component j) x)
    (hjump : ∀ m, ContDiffAt ℝ k ((D.jump m).component j) x)
    (hsep : ∀ m, IsSeparatedAt k
      (fun τ ↦ (P.localEvolutionResidual (D.solution m) (D.solutionStream m) τ).component j) x) :
    ‖iteratedFDeriv ℝ k ((P.localResidualOperator (residualOperator P D a t)
        (∑ m, duhamel (a m) (D.solution m) t)).component j) x‖ₑ ≤
      ∑ m, ENNReal.ofReal (C m) *
        (‖iteratedFDeriv ℝ k ((D.solution m 0 - D.range P m).component j) x‖ₑ +
          (∫⁻ τ in Ioi 0, ‖iteratedFDeriv ℝ k ((P.localEvolutionResidual (D.solution m)
            (D.solutionStream m) τ).component j) x‖ₑ) +
          ‖iteratedFDeriv ℝ k ((D.jump m).component j) x‖ₑ) := by
  rw [R.localResidualOperator_residualOperator_component hP hreg hE ht ha j,
    ← PerturbationState.sum_component]
  exact enorm_iteratedFDeriv_sum_localResidualTerm_le ht (fun m ↦ (hE.stoppingTime_pos m).le)
    hC ha j hinit hjump hsep

/-- **Part I (5.90) with the local evolution budgets.** On the quadrant, for `k ≤ 2`, if
`|a_m(s)| ≤ C_m` and `a_m` is continuous on `[0, t]`, the `k`-th derivative of the component `j`
of the sum of the contributions of the modes with the densities `R^p_m` is at most the envelope
`∑_m C_m (initial_m(x) + density_m(x) + jump_m(x))` of the pointwise derivative tables of the
local evolution certificates. This sum is `R_loc` plus the velocity of the Poisson errors of the
modes (`Stability/ModeErrors.lean`). Proof: the bound
`enorm_iteratedFDeriv_sum_localResidualTerm_le`, whose regularity hypotheses are the fields of
`LocalEvolutionSpec`, then the tables of `LocalEvolutionBounds`. -/
theorem enorm_iteratedFDeriv_sum_localResidualTerm_le_of_certificates
    {strainDamping : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D strainDamping b)
    {bL : LocalEvolutionBudget D} (hL : LocalEvolutionCertificates P D bL)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {C : D.Mode → ℝ}
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (k : Fin 3) (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    ‖iteratedFDeriv ℝ k
        ((∑ m, D.localResidualTerm P a (P.numericalResidual D) m t).component j) x‖ₑ ≤
      bL.envelope C k j x := by
  have hk : (k : ℕ) ≤ 2 := Nat.lt_succ_iff.1 k.isLt
  unfold LocalEvolutionBudget.envelope
  refine (enorm_iteratedFDeriv_sum_localResidualTerm_le ht (fun m ↦ (hb.stoppingTime_pos m).le)
    hC ha j (fun m ↦ (hL.contDiffAt_initial m j x hx).of_le (by exact_mod_cast hk))
    (fun m ↦ (hL.contDiffAt_jump m j x hx).of_le (by exact_mod_cast hk))
    (fun m ↦ (hL.separated m j x hx).of_le hk)).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  gcongr
  · exact hL.initialDerivative_le m j k x hx
  · exact hL.derivative_le m j k x hx
  · exact hL.jumpDerivative_le m j k x hx

/-- **The two-point bound with the local evolution budgets**, Part I, Section 5.8: for a pair
`x, z` whose segment lies in the quadrant and a weight `ψ` differentiable on it, if
`|a_m(s)| ≤ C_m` and `a_m` is continuous on `[0, t]`, then for the component `F` of the sum of the
contributions of the modes with the densities `R^p_m`, `|F ψ(x) - F ψ(z)|` is at most the
increment of the local evolution budget: the smaller of `|ψ(x)| e⁰(x) + |ψ(z)| e⁰(z)` and
`|x - z| sup_{y ∈ [x, z]} (|∇ψ(y)| e⁰(y) + |ψ(y)| e¹(y))`, with the envelopes `eᵏ` of (5.90) at
the orders zero and one. These are the weighted `L∞` and `C¹` bounds from which the paper derives
the Hölder estimate of `R_loc,i ψᵢ` (with the method of Part II, Appendix E). Proof: the envelopes
bound `F` and its first derivative at every point of the segment
(`enorm_iteratedFDeriv_sum_localResidualTerm_le_of_certificates`), `F` is differentiable there
(`contDiffAt_sum_localResidualTerm`), and `enorm_sub_mul_le_twoPointBound`. -/
theorem enorm_sub_sum_localResidualTerm_mul_le
    {strainDamping : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D strainDamping b)
    {bL : LocalEvolutionBudget D} (hL : LocalEvolutionCertificates P D bL)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {C : D.Mode → ℝ}
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (j : Fin 3) {ψ : ℝ^2 → ℝ} {x z : ℝ^2} (hseg : segment ℝ x z ⊆ quadrant)
    (hψ : ∀ y ∈ segment ℝ x z, DifferentiableAt ℝ ψ y) :
    ‖(∑ m, D.localResidualTerm P a (P.numericalResidual D) m t).component j x * ψ x -
        (∑ m, D.localResidualTerm P a (P.numericalResidual D) m t).component j z * ψ z‖ₑ ≤
      bL.increment C ψ j x z := by
  refine enorm_sub_mul_le_twoPointBound (fun y hy ↦ ?_) hψ (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · exact (contDiffAt_sum_localResidualTerm ht ha (k := 1) j
      (fun m ↦ (hL.contDiffAt_initial m j y (hseg hy)).of_le
        (by exact_mod_cast (by norm_num : 1 ≤ 2)))
      (fun m ↦ (hL.contDiffAt_jump m j y (hseg hy)).of_le
        (by exact_mod_cast (by norm_num : 1 ≤ 2)))
      (fun m ↦ (hL.separated m j y (hseg hy)).of_le (by norm_num))).differentiableAt
        (by norm_num)
  · have h := enorm_iteratedFDeriv_sum_localResidualTerm_le_of_certificates hb hL ht hC ha 0 j
      (hseg hy)
    rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, ← ofReal_norm, norm_iteratedFDeriv_zero,
      ofReal_norm] at h
    exact h
  · have h := enorm_iteratedFDeriv_sum_localResidualTerm_le_of_certificates hb hL ht hC ha 1 j
      (hseg hy)
    rw [show ((1 : Fin 3) : ℕ) = 1 from rfl, ← ofReal_norm, norm_iteratedFDeriv_one,
      ofReal_norm] at h
    exact h

end FiniteRankData

namespace LocalEvolutionBudget

variable {D : FiniteRankData} (b : LocalEvolutionBudget D)

/-- The envelope is linear in the coefficient bounds: scaling every `C_m` by `q ≥ 0` scales the
envelope by `q`. The 3D Euler estimates use it for the coefficient bounds `(1 + K δ) c_m E_*`. -/
theorem envelope_const_mul {q : ℝ} (hq : 0 ≤ q) (C : D.Mode → ℝ) (k j : Fin 3) (x : ℝ^2) :
    b.envelope (fun m ↦ q * C m) k j x = ENNReal.ofReal q * b.envelope C k j x := by
  simp only [envelope, ENNReal.ofReal_mul hq, mul_assoc, Finset.mul_sum]

/-- The increment is linear in the coefficient bounds: scaling every `C_m` by `q ≥ 0` scales the
increment by `q`. -/
theorem increment_const_mul {q : ℝ} (hq : 0 ≤ q) (C : D.Mode → ℝ) (ψ : ℝ^2 → ℝ) (j : Fin 3)
    (x z : ℝ^2) :
    b.increment (fun m ↦ q * C m) ψ j x z = ENNReal.ofReal q * b.increment C ψ j x z := by
  have e : ∀ (u : ℝ≥0∞) (k : Fin 3) (y : ℝ^2), u * b.envelope (fun m ↦ q * C m) k j y =
      ENNReal.ofReal q * (u * b.envelope C k j y) := fun u k y ↦ by
    rw [b.envelope_const_mul hq]
    ring
  simp only [increment, twoPointBound, e, ← mul_add, ← ENNReal.mul_iSup]
  rw [mul_left_comm ‖x - z‖ₑ, mul_min_of_nonneg _ _ zero_le]

end LocalEvolutionBudget

end Boussinesq.BoundaryBlowup
