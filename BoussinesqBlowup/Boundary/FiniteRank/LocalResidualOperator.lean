/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.LocalEvolution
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
coefficients out of the time integrals, in the norms of the energy and pointwise (step 2 of the
outline, the finite-rank split; the bounds are used in step 4; question `bb-steps`).

## The idea

In the modified system of Part I (5.103) the energy component `W₁` is forced by the local
residual operator `R_loc = 𝓡 + R_ε̄ - D²R_ε̄(0) f_χ`, where `𝓡` is the residual operator (4.20) of
the split, `R_ε̄ = B_op(u(ε̄), Ŵ₂)` is the nonlocal error of the profile Poisson error (5.85), and
the jets of `R_ε̄` at the origin are removed with the nonlinear ranges (5.87), (5.101). Chen and
Hou bound `R_loc` mode by mode: `B_op(u(ε̄), ·)` is linear, so `R_ε̄` and its jets are the Duhamel
integrals of the same quantities for the modes, and

`R_loc(t) = ∑_m [a_m(t)(F̂_m(0) - F̄_m) + ∫₀ᵗ a_m(s) R_loc(F̂_m)(t - s) ds`
`          + 1_{T_m ≤ t} a_m(t - T_m)(F̂_m(T_m) - F̂_m(T_m⁻))]`

with the local evolution residuals `R_loc(F̂_m) = (∂_t - 𝓛^N)F̂_m - D²B_op(u(ε̄), F̂_m)(0) f_χ` of
the modes, where `𝓛^N = 𝓛 - B_op(u(ε̄), ·)`. This is (5.85), (5.87) and (5.101) mode by mode with
`ε̂ = 0` (the mode streams are exact). Part II's `𝓡_num` of a mode carries the initial mismatch
and the stop as atoms at `t = 0` and `t = T_m`, which appear here as the first and last terms,
and removes the jets with the cutoffs `χ_{·2}`; the densities `R_loc(F̂_m)` remove them with
`f_χ`, so they also contain the term `D²B_op(u(ε̄), F̂_m)(0)(f_χ - χ_{·2})` that (5.101) keeps
separately.

The residual operator enters `R_loc` additively, so only the Poisson-error correction
`R_loc(0, G) = B_op(u(ε̄), G) - D²B_op(u(ε̄), G)(0) f_χ` has to be moved through the Duhamel
integrals. Two facts make this possible. The derivatives in `B_op` are taken within the closed
upper half-plane and the jets are limits from the open one, so their linearity is proved for
states that are regular up to the boundary: differentiable for `B_op`, `C²` for the jets, and
`C³` for the jets of `B_op(u(ε̄), ·)`, which contains first derivatives of the state. And for a
separated representation `F̂_m(τ) = ∑_k φ_{mk}(τ) G_{mk}` the Duhamel integral of a mode is a
finite combination of the fixed spatial states `G_{mk}`, with scalar time integrals as
coefficients.

The bound is then the argument of (5.89): if `|a_m(s)| ≤ C_m` on `[0, t]`, a norm of `R_loc(t)`
is at most `∑_m C_m (‖F̂_m(0) - F̄_m‖ + ∫₀^∞ ‖R_loc(F̂_m)(τ)‖ dτ + ‖F̂_m(T_m) - F̂_m(T_m⁻)‖)`,
uniformly in `t`, because a weighted sup norm or a weighted Hölder seminorm of a time integral is
at most the time integral of the norms. The same holds for the derivatives at a point near which
the local residuals of the modes are finite sums of time coefficients times spatial factors.

## Main results

* `velocityTerm_sum_smul_right`, `originJet_sum_smul`: `B_op(U, ·)` is linear on finite
  combinations of states differentiable within the closed upper half-plane, and the jets at the
  origin are linear on states `C²` there (all velocity fields, all such states).
* `FrozenProfile.Spec.localResidualOperator_zero_sum_smul`: the Poisson-error correction
  `R_ε̄ - D²R_ε̄(0) f_χ` is linear on states `C³` on the closed upper half-plane (all profiles
  with `P.Spec`).
* `FiniteRankData.localResidualTerm`: the contribution of one mode to `R_loc`, the bracket of
  the identity above (a definition).
* `FiniteRankData.SeparatedSolution.localResidualOperator_residualOperator`: the identity above,
  the transfer from the residual operator of the split to the local residuals of the modes (all
  data with the weak evolution `FiniteRankData.HasWeakEvolution`, all coefficients continuous on
  `[0, t]`).
* `FiniteRankData.SeparatedSolution.modeNorm_localResidualOperator_le`:
  `‖R_loc(t)ⱼ‖ ≤ ∑_m C_m (initial_m + local residual_m + jump_m)` in each of the three norms of
  the energy, uniformly in `t`, when `|a_m| ≤ C_m` on `[0, t]` (all data with the hypotheses
  `SpaceTimeCertificates` and `LocalEvolutionCertificates`).
* `FiniteRankData.SeparatedSolution.enorm_iteratedFDeriv_localResidualOperator_le`: Part I
  (5.89) for the derivatives of `R_loc`, at a point where the local residuals of the modes are
  separated with `Cⁿ` factors and the initial mismatches and the jumps are `Cⁿ` (all data with
  the weak evolution, all orders `n`, all such points).
* `FiniteRankData.SeparatedSolution.enorm_iteratedFDeriv_localResidualOperator_le_of_certificates`:
  the same on the quadrant for the orders up to two, against the pointwise tables of the local
  evolution budget (all data with `SpaceTimeCertificates` and `LocalEvolutionCertificates`).

The statements about `R_loc`, from the transfer on, are for all profiles with `P.Spec` and all
separated representations of the modes whose spatial states are `C³` on the closed upper
half-plane; the scope words name the further hypotheses.

## Relations

The operators are `FrozenProfile.localResidualOperator` and `FrozenProfile.poissonErrorTerm`
(`Interfaces/LocalResidual.lean`), `FrozenProfile.localEvolutionResidual`
(`Interfaces/LocalEvolution.lean`), and `residualOperator` (`FiniteRank/Evolution.lean`). The
linearity rests on `PDE.partialDerivWithin_sum_smul` of PDEAtlas and on the jets as derivatives
within the closed half-plane (`mixedDerivAtOrigin_eq_partialDerivWithin`,
`Stability/NonlinearJets.lean`). The transfer uses `FiniteRankData.SeparatedSolution.duhamel_eq`
(`FiniteRank/Operator.lean`), which writes the Duhamel integral of a mode as a combination of its
spatial states, and `PDE.Analysis.Evolution.integral_smul_eq_sum_smul` of PDEAtlas. The bound in the
norms uses `modeNorm_sum_le` and `modeNorm_integral_mul_le` of `FiniteRank/Bounds.lean`. The
derivative bound uses `PDE.Analysis.Evolution.IsSeparatedAt.enorm_iteratedFDeriv_integral_smul_le`
of PDEAtlas; `enorm_iteratedFDeriv_localResidualOperator_le_of_certificates` is its corollary with
the tables of `LocalEvolutionBounds`.

Later modules use these results as follows. `FiniteRank/CoefficientBounds.lean` inserts the
coefficient bounds of the bootstrap into `modeNorm_localResidualOperator_le` and into
`enorm_iteratedFDeriv_localResidualOperator_le_of_certificates`
(`FiniteRankData.modeNorm_localResidualOperator_le_of_bounds`,
`FiniteRankData.abs_localResidualOperator_le_of_bounds`), and `Stability/FiniteRankStability.lean`
compares the results with the tables of the forcing (`SplitHistory.IsSplit.holderNonlinear`,
`SplitHistory.IsSplit.dominates`). For 3D Euler,
`EulerBlowup/Boundary/Stability/PlanarTables.lean` uses the same two bounds with the Euler
coefficients, `EulerBlowup/Boundary/Stability/PlanarTail.lean` uses
`modeNorm_localResidualOperator_le`, and `EulerBlowup/Boundary/Stability/SplitConstruction.lean`
uses `originJet_sum_smul`. The other results are used only inside this module.

## What stays open

The coefficient bounds `|a_m(s)| ≤ C_m` are hypotheses of every bound here; under the bootstrap
assumption they are proved in `SplitHistory.IsSplit.coefficientBounds`. The norms and the time
integrals of the initial mismatches, of the local residuals and of the jumps of the modes are not
computed: their budgets and tables are the hypotheses `SpaceTimeCertificates` and
`LocalEvolutionCertificates`, which the bundle provides (`Certificates.spaceTime`,
`Certificates.localEvolution`). The separated representation of the modes with `C³` spatial
states is a hypothesis too (`FiniteRankData.Spec.separated`). The terms of (5.101) with the
Poisson error `ε̂` of numerical mode streams are left out: the modes carry their exact stream
functions (`SpaceTimeSpec.stream`). The residual `𝓡_num` of Part II is not defined in this
library: its relation to the densities `R_loc(F̂_m)` is the remark above, and no identity with a
numerical stream of a mode is proved. The axis norm `‖· φ₄‖` of `R_loc` is not bounded here. The
derivative bound says nothing at a point where the local residual of a mode is not separated to
that order.

## References

Chen and Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with
smooth data I: Analysis*, arXiv:2210.07191v4, (5.84)-(5.89), (5.101), (5.103); *II: Rigorous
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

/-- The contribution of one mode to the local residual operator `R_loc`: the initial mismatch,
the Duhamel integral of the local evolution residual of the mode, and the stopping jump with the
right-continuous indicator `1_{T_m ≤ t}` of `residualOperator`. -/
def localResidualTerm (a : D.Mode → ℝ → ℝ) (m : D.Mode) (t : ℝ) : PerturbationState :=
  a m t • (D.solution m 0 - D.range P m) +
    duhamel (a m) (P.localEvolutionResidual (D.solution m) (D.solutionStream m)) t +
    if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) • D.jump m else 0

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
  simp only [FrozenProfile.localEvolutionResidual_eq_add, PerturbationState.add_component,
    Pi.add_apply, mul_add]
  exact (intervalIntegrable_mul_comp_sub ht (hE.integrableOn_evolutionResidual m j x t) ha).add
    (R.intervalIntegrable_localResidualOperator_zero hP hreg ht ha m j x)

/-- **The transfer to the local residuals of the modes**, Part I (5.85), (5.87) and (5.101) mode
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
      (∑ m, D.localResidualTerm P a m t).component j x := by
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

/-! ### Bounds of the local residual operator -/

namespace FiniteRankData.SeparatedSolution

variable {P : FrozenProfile} {D : FiniteRankData}

/-- The local residual operator of the finite-rank part as a function, componentwise. -/
theorem localResidualOperator_residualOperator_component (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    (hE : D.HasWeakEvolution P) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3) :
    (P.localResidualOperator (residualOperator P D a t)
        (∑ m, duhamel (a m) (D.solution m) t)).component j =
      ∑ m, (D.localResidualTerm P a m t).component j := by
  funext x
  rw [R.localResidualOperator_residualOperator hP hreg hE ht ha j x,
    PerturbationState.sum_component]

/-- **`R_loc` in the norms of the energy**, Part I (5.89) with the local residual budgets: if
`|a_m(s)| ≤ C_m` and `a_m` is continuous on `[0, t]`, then in each of the norms `‖· φ_j‖`,
`‖· φ_{g,j}‖`, `[· ψ_j]_{g_j}`,
`‖R_loc(t)ⱼ‖ ≤ ∑_m C_m (initial_m + local residual_m + jump_m)`, with the budgets of the initial
mismatch and the jump from the space-time certificates and the budget of the local evolution
residual from the local evolution certificates. The bootstrap uses it for the Hölder seminorm of
the forcing by `R_loc` (`SplitHistory.IsSplit.holderNonlinear`), and the estimates of 3D Euler
use it also for the growing weights. Proof: the transfer
`localResidualOperator_residualOperator`; each norm is subadditive and passes under the time
integral (`modeNorm_integral_mul_le`); the three terms of each mode are bounded by
`SpaceTimeBounds.initial_le`, `LocalEvolutionBounds.residual_le` and `SpaceTimeBounds.jump_le`. -/
theorem modeNorm_localResidualOperator_le (hP : P.Spec) (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    {strainDamping : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D strainDamping b)
    {bL : LocalEvolutionBudget D} (hL : LocalEvolutionCertificates P D bL)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {C : D.Mode → ℝ}
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (n j : Fin 3) :
    modeNorm n j ((P.localResidualOperator (residualOperator P D a t)
        (∑ m, duhamel (a m) (D.solution m) t)).component j) ≤
      ∑ m, ENNReal.ofReal (C m) * (ENNReal.ofReal (b.initial m n j) +
        ENNReal.ofReal (bL.residual m n j) + ENNReal.ofReal (b.jump m n j)) := by
  have hE := hb.hasWeakEvolution
  -- `R_loc` is the sum over the modes of the three terms of `localResidualTerm`
  rw [R.localResidualOperator_residualOperator_component hP hreg hE ht ha j]
  refine (modeNorm_sum_le _ _ n j).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  have henorm : ∀ s ∈ Icc 0 t, ‖a m s‖ₑ ≤ ENNReal.ofReal (C m) := fun s hs ↦ by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hC m s hs)
  have hduh : (duhamel (a m)
      (P.localEvolutionResidual (D.solution m) (D.solutionStream m)) t).component j =
      fun x ↦ ∫ s in 0..t, a m s *
        (P.localEvolutionResidual (D.solution m) (D.solutionStream m) (t - s)).component j x := by
    funext x
    exact duhamel_component _ _ _ _ _
  simp only [FiniteRankData.localResidualTerm, PerturbationState.add_component,
    PerturbationState.smul_component, hduh]
  rw [mul_add, mul_add]
  refine (modeNorm_add_le n j _ _).trans (add_le_add ((modeNorm_add_le n j _ _).trans
    (add_le_add ?_ ?_)) ?_)
  -- the initial mismatch
  · exact (modeNorm_smul_le n j _ _).trans (mul_le_mul' (henorm t ⟨ht, le_rfl⟩)
      (hb.initial_le m n j))
  -- the time integral of the local residual: the norm passes under the integral
  · refine (modeNorm_integral_mul_le
      (F := fun τ ↦
        (P.localEvolutionResidual (D.solution m) (D.solutionStream m) τ).component j)
      ht (hC m) (fun x ↦ R.intervalIntegrable_localEvolutionResidual hP hreg hE ht (ha m) m j x)
      n j).trans ?_
    gcongr
    exact hL.residual_le m n j
  -- the jump at the stopping time
  · split_ifs with hlt
    · rw [PerturbationState.smul_component]
      exact (modeNorm_smul_le n j _ _).trans (mul_le_mul' (henorm _
        ⟨sub_nonneg.2 hlt, sub_le_self t (hb.stoppingTime_pos m).le⟩) (hb.jump_le m n j))
    · rw [PerturbationState.zero_component, modeNorm_zero]
      exact zero_le

/-- **Part I (5.89) for the derivatives of `R_loc`.** At a point `x` where the initial mismatches
and the jumps of the modes are `Cᵏ` and their local evolution residuals are separated to order
`k`, if `|a_m(s)| ≤ C_m` and `a_m` is continuous on `[0, t]`, then
`‖∇ᵏR_loc(t)ⱼ(x)‖ ≤ ∑_m C_m (‖∇ᵏ(F̂_m(0) - F̄_m)ⱼ(x)‖ + ∫₀^∞ ‖∇ᵏR_loc(F̂_m)(τ)ⱼ(x)‖ dτ
+ ‖∇ᵏ(F̂_m(T_m) - F̂_m(T_m⁻))ⱼ(x)‖)`. It is the general form of the bound with tables that
follows. Proof: the transfer `localResidualOperator_residualOperator`; each of the three terms
of a mode is `Cᵏ` at `x`, so the derivative of the sum is the sum of the derivatives; for a
separated field the derivative passes under the time integral
(`IsSeparatedAt.enorm_iteratedFDeriv_integral_smul_le` of PDEAtlas). -/
theorem enorm_iteratedFDeriv_localResidualOperator_le (hP : P.Spec) (R : D.SeparatedSolution)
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
  -- `R_loc` is the sum over the modes of the three terms of `localResidualTerm`
  rw [R.localResidualOperator_residualOperator_component hP hreg hE ht ha j]
  set G : D.Mode → ℝ → ℝ^2 → ℝ := fun m τ ↦
    (P.localEvolutionResidual (D.solution m) (D.solutionStream m) τ).component j
  set J : D.Mode → ℝ^2 → ℝ := fun m ↦
    if D.stoppingTime m ≤ t then a m (t - D.stoppingTime m) • (D.jump m).component j else 0
  have hterm : ∀ m, (D.localResidualTerm P a m t).component j =
      a m t • (D.solution m 0 - D.range P m).component j +
        (fun y ↦ ∫ s in 0..t, a m s • G m (t - s) y) + J m := by
    intro m
    funext y
    simp only [FiniteRankData.localResidualTerm, PerturbationState.add_component,
      PerturbationState.smul_component, Pi.add_apply, Pi.smul_apply, duhamel_component,
      smul_eq_mul, J, G]
    split_ifs <;> simp [PerturbationState.zero_component, PerturbationState.smul_component]
  -- each of the three terms of a mode is `Cᵏ` at `x`
  have hJ : ∀ m, ContDiffAt ℝ k (J m) x := fun m ↦ by
    simp only [J]
    split_ifs
    · exact (hjump m).const_smul (a m (t - D.stoppingTime m))
    · exact contDiffAt_const
  have hD : ∀ m, ContDiffAt ℝ k (fun y ↦ ∫ s in 0..t, a m s • G m (t - s) y) x :=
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
      fun y ↦ ∫ s in 0..t, a m s • G m (t - s) y) x := (hI m).add (hD m)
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
      exact mul_le_mul' (henorm m _ ⟨sub_nonneg.2 hlt, sub_le_self t (hE.stoppingTime_pos m).le⟩)
        le_rfl
    · rw [iteratedFDeriv_zero, Pi.zero_apply, eNorm_zero]
      exact zero_le

/-- **Part I (5.89) for `R_loc` with the local evolution budgets.** On the quadrant, for
`k ≤ 2`, if `|a_m(s)| ≤ C_m` and `a_m` is continuous on `[0, t]`, then
`‖∇ᵏR_loc(t)ⱼ(x)‖ ≤ ∑_m C_m (initial_m(x) + local residual_m(x) + jump_m(x))` with the pointwise
derivative tables of the local evolution certificates. At `k = 0` this is the pointwise bound of
`R_loc` that the weighted estimates refine region by region; the bootstrap compares it with the
table of `|R_loc,j φⱼ|` (`NumericalBounds.residualOperator_ge`). Proof: the bound
`enorm_iteratedFDeriv_localResidualOperator_le`, whose regularity hypotheses are the fields of
`LocalEvolutionSpec`, then the tables of `LocalEvolutionBounds`. -/
theorem enorm_iteratedFDeriv_localResidualOperator_le_of_certificates (hP : P.Spec)
    (R : D.SeparatedSolution)
    (hreg : ∀ m k j, ContDiffOn ℝ 3 ((R.field m k).component j) {y | 0 ≤ y 1})
    {strainDamping : ℝ} {b : SpaceTimeBudget D} (hb : SpaceTimeCertificates P D strainDamping b)
    {bL : LocalEvolutionBudget D} (hL : LocalEvolutionCertificates P D bL)
    {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) {C : D.Mode → ℝ}
    (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t))
    (k : Fin 3) (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    ‖iteratedFDeriv ℝ k ((P.localResidualOperator (residualOperator P D a t)
        (∑ m, duhamel (a m) (D.solution m) t)).component j) x‖ₑ ≤
      ∑ m, ENNReal.ofReal (C m) * (ENNReal.ofReal (bL.initialDerivative m j k x) +
        ENNReal.ofReal (bL.derivative m j k x) + ENNReal.ofReal (bL.jumpDerivative m j k x)) := by
  have hk : (k : ℕ) ≤ 2 := Nat.lt_succ_iff.1 k.isLt
  refine (R.enorm_iteratedFDeriv_localResidualOperator_le hP hreg hb.hasWeakEvolution ht hC ha j
    (fun m ↦ (hL.contDiffAt_initial m j x hx).of_le (by exact_mod_cast hk))
    (fun m ↦ (hL.contDiffAt_jump m j x hx).of_le (by exact_mod_cast hk))
    (fun m ↦ (hL.separated m j x hx).of_le hk)).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  gcongr
  · exact hL.initialDerivative_le m j k x hx
  · exact hL.derivative_le m j k x hx
  · exact hL.jumpDerivative_le m j k x hx

end FiniteRankData.SeparatedSolution

end Boussinesq.BoundaryBlowup
