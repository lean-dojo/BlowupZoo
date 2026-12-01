/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.HolderEstimate
public import BoussinesqBlowup.Boundary.Stability.NonlinearHolderBounds
import PDE.FDeriv.Calculus

/-!
# The nonlinear Hölder forcing of (D.16)

## Motivation

Why is the nonlinear part of the forcing of a Hölder component within its table under the
bootstrap assumption? This module reduces that bound to bounds of the pieces of Part I (D.14),
each of which is compared with a table of the nonlinear Hölder budget (step 4 of the outline,
the bootstrap; question `bb-steps`).

## The idea

The two-point equation of the Hölder components (`FrozenProfile.holder_budget`) has the forcing
`holderNonlinearForcing j U J R'` with `J = W₁ⱼ ψⱼ`: the transport of the weight
`δ(T_{d,N}(ψⱼ) J) gⱼ`, the change `holderGapCorrection` of the gap rate by the nonlinear
velocity `U`, and `δ(R' ψⱼ) gⱼ` with `R' = R - B_mod,ⱼ = Ñⱼ + U·∇W₁ⱼ + F̄_loc,ⱼ - R_loc,ⱼ`
(Part I (5.103), (5.104) with the jet defect zero). Since `Ñ + U·∇W₁ = N_{W₁} + N_{Ŵ₂}` (5.110),
the forcing is bounded by the pieces of Part I (D.14): `𝒩𝒯ⱼ`, the gap-rate modulus
`E holderGapRateModulus(x - z, U(x) - U(z))`, `N_{W₁,j,hol}`, the bound of
`δ(N_{Ŵ₂,j} ψⱼ) gⱼ` and the bounds of the residual terms. The paper keeps the change of the gap
rate in the damping `d_{gⱼ,U}`; the damping of the tables (`dampHolder`) contains only the
numerical transport, so the change is charged to the forcing here.

The proof is the triangle inequality over the pieces. The tables enter through the structure
`NonlinearHolderBudget.Dominates`: at a pair of points, each piece is at most its table. The sum
of the tables is at most the table `nonlinearHolder` of the stability inequality by the
hypothesis `NonlinearHolderCertificates`.

## Main results

* `velocityField`: the vector field `(U_u, U_v)` of a velocity given by its five quantities
  (definition).
* `holderWeightTransport_eq_weightRate`: on the open upper half-plane `T_{d,N}(ψⱼ)` for the
  vector field of `U` is `weightRate U ψⱼ` (all velocities, all three weights).
* `abs_holderWeightTransport_le`: `|T_{d,N}(ψⱼ)| ≤ Kⱼ ε` for a velocity with `|U₀| ≤ ε x₀` and
  `|U₁| ≤ ε x₁` at a point of the open quadrant (all such velocities).
* `holderScale_mul_abs_holderNonlinearForcing_le_of_pieces`: the bound of the whole nonlinear
  Hölder forcing from the bounds of its pieces (all states with
  `μ_{h,j} [W₁ⱼ ψⱼ]_{gⱼ} ≤ E`, all pairs of points of the quadrant).
* `NonlinearHolderBudget.Dominates`: the tables of the nonlinear Hölder budget bound the pieces
  and the increments of the velocity at a pair (definition).
* `FrozenProfile.holderNonlinearForcing_le`: with `NonlinearHolderCertificates`, the hypothesis
  `hNF` of `FrozenProfile.holder_budget` at an ordered pair where the tables dominate the pieces
  (all profiles, all states with `μ_{h,j} [W₁ⱼ ψⱼ]_{gⱼ} ≤ E_*`).

## Relations

The forcing `FrozenProfile.holderNonlinearForcing`, its bound from three pieces
`FrozenProfile.holderScale_mul_abs_holderNonlinearForcing_le` and `holderWeightTransport` are
from `Stability/HolderEstimate.lean`. `stretchTerm` is from `Stability/WeightedForcing.lean`,
`jetCorrectedVelocityTerm` and `weightRate` from `Stability/NonlinearDecomposition.lean`, and
`holderGapRateModulus_le_of_abs_le` and `abs_mul_partialDeriv_holderWeight_div_le` from
`Stability/NonlinearHolderBounds.lean`. The budget `NonlinearHolderBudget` and the hypothesis
`NonlinearHolderCertificates` are defined in `Interfaces/NonlinearBudget.lean`.
`FrozenProfile.holderNonlinearForcing_le` is a corollary of
`holderScale_mul_abs_holderNonlinearForcing_le_of_pieces`.

`Stability/FiniteRankStability.lean` uses `FrozenProfile.holderNonlinearForcing_le` along a split
(`SplitHistory.IsSplit.holderNonlinear`), and `Stability/NonlinearTables.lean` uses
`holderWeightTransport_eq_weightRate`. For 3D Euler,
`EulerBlowup/Boundary/Stability/PlanarTables.lean` uses `FrozenProfile.holderNonlinearForcing_le`,
`EulerBlowup/Boundary/Stability/FarXiForcing.lean` uses the bound from the pieces, and
`FarXiLinear.lean`, `FarXiVelocity.lean`, `TwoPointBounds.lean` and `WeightTransport.lean` in
`EulerBlowup/Boundary/Stability/` use `abs_holderWeightTransport_le`.

## What stays open

That the tables bound the pieces (`NonlinearHolderBudget.Dominates`) is a hypothesis here; along
a split it is proved in `Stability/FiniteRankStability.lean` and
`Stability/NonlinearTables.lean`. The inequality between the sum of the tables and the table
`nonlinearHolder` is the hypothesis `NonlinearHolderCertificates`. The identity
`Ñ + U·∇W₁ = N_{W₁} + N_{Ŵ₂}` is a hypothesis on `R'` at the two points.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.103)-(5.110), (D.14), (D.16).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE
open PDE (partialDerivWithin)
open scoped ENNReal

set_option linter.missingDocs true

/-- The vector field `(U_u, U_v)` of a velocity given by its five quantities. -/
def velocityField (U : VelocityComponent → ℝ^2 → ℝ) (x : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![U .u x, U .v x]

/-- The velocity field of the combined velocity `U = u(ω + ε̄)`. -/
theorem FrozenProfile.modifiedVelocityField_eq_velocityField (P : FrozenProfile) (ψ : ℝ^2 → ℝ) :
    P.modifiedVelocityField ψ = velocityField (P.modifiedVelocity ψ) := rfl

/-- On the open upper half-plane the weight transport `holderWeightTransport` of the vector field
`(U_u, U_v)` is the rate `T_{d,N}(ψⱼ) = weightRate U ψⱼ`. -/
theorem holderWeightTransport_eq_weightRate (j : Fin 3) (U : VelocityComponent → ℝ^2 → ℝ)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    holderWeightTransport j (velocityField U) x = weightRate U (holderWeight j) x := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  rw [holderWeightTransport, weightRate, transportTerm, partialDerivWithin_of_mem_nhds 0 hH,
    partialDerivWithin_of_mem_nhds 1 hH, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two]
  simp only [velocityField]
  simp
  ring

/-- **The nonlinear Hölder forcing of (D.16) from its pieces**, at a pair of points of the open
quadrant. Let `R'` agree at `x` and `z` with `N_{W₁,j} + N_{Ŵ₂,j} + F - G` (the pieces of
`R - B_mod,ⱼ`, with `F`, `G` the local residual and the local residual operator), and let
`μ_{h,j} |δ(T J) gⱼ| ≤ Nₜ`, `μ_{h,j} gⱼ |δ(N_{W₁,j} ψⱼ)| ≤ N₁`, `μ_{h,j} gⱼ |δ(N_{Ŵ₂,j} ψⱼ)| ≤ N₂`,
`μ_{h,j} gⱼ |δ(F ψⱼ)| ≤ N_F` and `μ_{h,j} gⱼ |δ(G ψⱼ)| ≤ N_G`. Under
`μ_{h,j} [W₁ⱼ ψⱼ]_{gⱼ} ≤ E` (the `j`-th Hölder part of `E₂`),
`μ_{h,j} |holderNonlinearForcing| ≤ Nₜ + E holderGapRateModulus(x - z, U(x) - U(z)) + N₁ + N₂ +
N_F + N_G`. It reduces the nonlinear Hölder bound to five bounds that are compared with tables
one by one. Proof: the triangle inequality for the four terms of `R'`, then
`FrozenProfile.holderScale_mul_abs_holderNonlinearForcing_le`. -/
theorem holderScale_mul_abs_holderNonlinearForcing_le_of_pieces (P : FrozenProfile)
    (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ) {W₁ W₂ : PerturbationState} {E : ℝ}
    (hE0 : 0 ≤ E) (j : Fin 3)
    (hE : ENNReal.ofReal (holderScale j) * weightedHolder j (W₁.component j) ≤ ENNReal.ofReal E)
    {R F G : ℝ^2 → ℝ}
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hR : ∀ y ∈ ({x, z} : Set (ℝ^2)), R y = (stretchTerm U c W₁).component j y +
      (jetCorrectedVelocityTerm U c W₂).component j y + F y - G y)
    {Nt N₁ N₂ NF NG : ℝ}
    (ht : (holderScale j : ℝ) *
      |(holderWeightTransport j (velocityField U) x * (W₁.component j x * holderWeight j x) -
          holderWeightTransport j (velocityField U) z * (W₁.component j z * holderWeight j z)) *
        holderGap j (x - z)| ≤ Nt)
    (h₁ : (holderScale j : ℝ) * holderGap j (x - z) *
      |(stretchTerm U c W₁).component j x * holderWeight j x -
        (stretchTerm U c W₁).component j z * holderWeight j z| ≤ N₁)
    (h₂ : (holderScale j : ℝ) * holderGap j (x - z) *
      |(jetCorrectedVelocityTerm U c W₂).component j x * holderWeight j x -
        (jetCorrectedVelocityTerm U c W₂).component j z * holderWeight j z| ≤ N₂)
    (hF : (holderScale j : ℝ) * holderGap j (x - z) *
      |F x * holderWeight j x - F z * holderWeight j z| ≤ NF)
    (hG : (holderScale j : ℝ) * holderGap j (x - z) *
      |G x * holderWeight j x - G z * holderWeight j z| ≤ NG) :
    (holderScale j : ℝ) * |P.holderNonlinearForcing j (velocityField U)
        (fun y ↦ W₁.component j y * holderWeight j y) R x z| ≤
      Nt + holderGapRateModulus j (x - z) (velocityField U x - velocityField U z) * E +
        (N₁ + N₂ + NF + NG) := by
  have hg : 0 ≤ holderGap j (x - z) :=
    anisotropicWeight_nonneg (fun k ↦ holderGapCoeff_pos j k) _
  have hμ : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  have h₃ : (holderScale j : ℝ) *
      |(R x * holderWeight j x - R z * holderWeight j z) * holderGap j (x - z)| ≤
        N₁ + N₂ + NF + NG := by
    rw [hR x (by simp), hR z (by simp), abs_mul, abs_of_nonneg hg]
    set n₁x := (stretchTerm U c W₁).component j x * holderWeight j x
    set n₁z := (stretchTerm U c W₁).component j z * holderWeight j z
    set n₂x := (jetCorrectedVelocityTerm U c W₂).component j x * holderWeight j x
    set n₂z := (jetCorrectedVelocityTerm U c W₂).component j z * holderWeight j z
    have hsplit : ((stretchTerm U c W₁).component j x +
          (jetCorrectedVelocityTerm U c W₂).component j x + F x - G x) * holderWeight j x -
        ((stretchTerm U c W₁).component j z +
          (jetCorrectedVelocityTerm U c W₂).component j z + F z - G z) * holderWeight j z =
        (n₁x - n₁z) + (n₂x - n₂z) + (F x * holderWeight j x - F z * holderWeight j z) -
          (G x * holderWeight j x - G z * holderWeight j z) := by
      simp only [n₁x, n₁z, n₂x, n₂z]
      ring
    rw [hsplit]
    have htri : |(n₁x - n₁z) + (n₂x - n₂z) + (F x * holderWeight j x - F z * holderWeight j z) -
          (G x * holderWeight j x - G z * holderWeight j z)| ≤
        |n₁x - n₁z| + |n₂x - n₂z| + |F x * holderWeight j x - F z * holderWeight j z| +
          |G x * holderWeight j x - G z * holderWeight j z| := by
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hk : (0 : ℝ) ≤ holderScale j * holderGap j (x - z) := mul_nonneg hμ hg
    calc (holderScale j : ℝ) * (|(n₁x - n₁z) + (n₂x - n₂z) +
          (F x * holderWeight j x - F z * holderWeight j z) -
          (G x * holderWeight j x - G z * holderWeight j z)| * holderGap j (x - z)) =
        (holderScale j * holderGap j (x - z)) * |(n₁x - n₁z) + (n₂x - n₂z) +
          (F x * holderWeight j x - F z * holderWeight j z) -
          (G x * holderWeight j x - G z * holderWeight j z)| := by ring
      _ ≤ (holderScale j * holderGap j (x - z)) * (|n₁x - n₁z| + |n₂x - n₂z| +
          |F x * holderWeight j x - F z * holderWeight j z| +
          |G x * holderWeight j x - G z * holderWeight j z|) :=
          mul_le_mul_of_nonneg_left htri hk
      _ ≤ N₁ + N₂ + NF + NG := by
          rw [mul_add, mul_add, mul_add]
          linarith
  have h := P.holderScale_mul_abs_holderNonlinearForcing_le hE0 j hE (velocityField U) R hx hz
    ht h₃
  linarith

/-- **The transport of the Hölder weight by a velocity small relative to the axes**: at a point
of the open quadrant where `|U₀(x)| ≤ ε x₀` and `|U₁(x)| ≤ ε x₁`,
`|T_{d,N}(ψⱼ)(x)| = |U·∇ψⱼ/ψⱼ| ≤ Kⱼ ε` with the largest absolute exponent `Kⱼ` of `ψⱼ`
(`holderWeightExponentBound`), by `|xₗ ∂ₗψⱼ/ψⱼ| ≤ Kⱼ xₗ²/|x|²`. The estimates of 3D Euler use it
for the velocity differences. Proof: `U·∇ψⱼ/ψⱼ` is the sum over the two coordinates of
`(Uₗ/xₗ)(xₗ ∂ₗψⱼ/ψⱼ)`, and `x₀²/|x|² + x₁²/|x|² = 1`. -/
theorem abs_holderWeightTransport_le (j : Fin 3) {U : ℝ^2 → ℝ^2} {x : ℝ^2} (hx : x ∈ quadrant)
    {ε : ℝ} (h0 : |U x 0| ≤ ε * x 0) (h1 : |U x 1| ≤ ε * x 1) :
    |holderWeightTransport j U x| ≤ holderWeightExponentBound j * ε := by
  have hx0 := hx.1
  have hx1 := hx.2
  have hε : 0 ≤ ε := by
    by_contra hneg
    have : ε * x 0 < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hx0
    linarith [abs_nonneg (U x 0)]
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using EuclideanSpace.real_norm_sq_eq x
  have hnpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 (ne_zero_of_mem_quadrant hx)) 2
  set a : Fin 2 → ℝ := fun l ↦ (∂[l] (holderWeight j)) x / holderWeight j x with ha
  have hk : ∀ l : Fin 2, |U x l| ≤ ε * x l →
      |a l * U x l| ≤ ε * (holderWeightExponentBound j * (x l ^ 2 / ‖x‖ ^ 2)) := by
    intro l hl
    have hxl : 0 < x l := by fin_cases l <;> assumption
    have k := abs_mul_partialDeriv_holderWeight_div_le j l hx
    rw [mul_div_assoc, abs_mul, abs_of_pos hxl] at k
    rw [abs_mul]
    calc |a l| * |U x l| ≤ |a l| * (ε * x l) := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
      _ = ε * (x l * |a l|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k hε
  have he : holderWeightTransport j U x = a 0 * U x 0 + a 1 * U x 1 := by
    rw [holderWeightTransport, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two]
    simp only [ha]
    ring
  have hsum : x 0 ^ 2 / ‖x‖ ^ 2 + x 1 ^ 2 / ‖x‖ ^ 2 = 1 := by
    rw [← add_div, ← hn, div_self hnpos.ne']
  rw [he]
  calc |a 0 * U x 0 + a 1 * U x 1| ≤ |a 0 * U x 0| + |a 1 * U x 1| := abs_add_le _ _
    _ ≤ ε * (holderWeightExponentBound j * (x 0 ^ 2 / ‖x‖ ^ 2)) +
        ε * (holderWeightExponentBound j * (x 1 ^ 2 / ‖x‖ ^ 2)) := add_le_add (hk 0 h0) (hk 1 h1)
    _ = holderWeightExponentBound j * ε * (x 0 ^ 2 / ‖x‖ ^ 2 + x 1 ^ 2 / ‖x‖ ^ 2) := by ring
    _ = holderWeightExponentBound j * ε := by rw [hsum, mul_one]

/-! ### The nonlinear Hölder budget -/

/-- The tables of `bh` bound, at the pair `(x, z)`, the pieces of the nonlinear Hölder forcing of
the `j`-th component, for the velocity `U` with strain `c`, the split `W = W₁ + Ŵ₂` and the
residual terms `F` (the local residual) and `G` (the local residual operator), and the increments
of the velocity. -/
structure NonlinearHolderBudget.Dominates (bh : NonlinearHolderBudget)
    (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ) (W₁ W₂ : PerturbationState) (F G : ℝ^2 → ℝ)
    (j : Fin 3) (x z : ℝ^2) : Prop where
  /-- `μ_{h,j} |δ(T_{d,N}(ψⱼ) J) gⱼ|` within budget, (D.14b). -/
  transport : (holderScale j : ℝ) *
      |(holderWeightTransport j (velocityField U) x * (W₁.component j x * holderWeight j x) -
          holderWeightTransport j (velocityField U) z * (W₁.component j z * holderWeight j z)) *
        holderGap j (x - z)| ≤ bh.transport j x z
  /-- `μ_{h,j} gⱼ |δ(N_{W₁,j} ψⱼ)|` within budget, (D.14c). -/
  stretch : (holderScale j : ℝ) * holderGap j (x - z) *
      |(stretchTerm U c W₁).component j x * holderWeight j x -
        (stretchTerm U c W₁).component j z * holderWeight j z| ≤ bh.stretch j x z
  /-- `μ_{h,j} gⱼ |δ(N_{Ŵ₂,j} ψⱼ)|` within budget, (D.14d)-(D.14e). -/
  finiteRank : (holderScale j : ℝ) * holderGap j (x - z) *
      |(jetCorrectedVelocityTerm U c W₂).component j x * holderWeight j x -
        (jetCorrectedVelocityTerm U c W₂).component j z * holderWeight j z| ≤ bh.finiteRank j x z
  /-- `μ_{h,j} gⱼ |δ(F ψⱼ)|` within budget. -/
  localResidual : (holderScale j : ℝ) * holderGap j (x - z) *
      |F x * holderWeight j x - F z * holderWeight j z| ≤ bh.localResidual j x z
  /-- `μ_{h,j} gⱼ |δ(G ψⱼ)|` within budget. -/
  residualOperator : (holderScale j : ℝ) * holderGap j (x - z) *
      |G x * holderWeight j x - G z * holderWeight j z| ≤ bh.residualOperator j x z
  /-- `|U(x) - U(z)|` and `|V(x) - V(z)|` within budget. -/
  velocityIncrement : |U .u x - U .u z| ≤ bh.velocityIncrement x z 0 ∧
    |U .v x - U .v z| ≤ bh.velocityIncrement x z 1

/-- **The nonlinear Hölder bound of (D.16) at one pair**, the hypothesis `hNF` of
`FrozenProfile.holder_budget` at `(x, z)`: under `NonlinearHolderCertificates` and
`μ_{h,j} [W₁ⱼ ψⱼ]_{gⱼ} ≤ E_*` (implied by `E₂(W₁) ≤ E_*`), at an ordered pair of distinct points of
the quadrant where `R'` is `N_{W₁,j} + N_{Ŵ₂,j} + F - G` and the tables dominate the pieces,
`μ_{h,j} |holderNonlinearForcing| ≤ nonlinearHolder j x z`. Proof: the bound from the pieces, the
monotonicity of the gap-rate modulus in the increments of the velocity, and the inequality
`nonlinearHolder` of `NonlinearHolderCertificates` between the sum of the tables and the table
of the stability inequality. -/
theorem FrozenProfile.holderNonlinearForcing_le (P : FrozenProfile) {bh : NonlinearHolderBudget}
    {b : StabilityTables} (hc : NonlinearHolderCertificates bh b)
    {U : VelocityComponent → ℝ^2 → ℝ} {c : ℝ} {W₁ W₂ : PerturbationState} {j : Fin 3}
    (hE : ENNReal.ofReal (holderScale j) * weightedHolder j (W₁.component j) ≤
      ENNReal.ofReal energyThreshold) {R F G : ℝ^2 → ℝ}
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z)
    (hR : ∀ y ∈ ({x, z} : Set (ℝ^2)), R y = (stretchTerm U c W₁).component j y +
      (jetCorrectedVelocityTerm U c W₂).component j y + F y - G y)
    (hd : bh.Dominates U c W₁ W₂ F G j x z) :
    (holderScale j : ℝ) * |P.holderNonlinearForcing j (velocityField U)
        (fun y ↦ W₁.component j y * holderWeight j y) R x z| ≤ b.nonlinearHolder j x z := by
  have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
  have h := holderScale_mul_abs_holderNonlinearForcing_le_of_pieces P U c hE0 j hE hx hz hR
    hd.transport hd.stretch hd.finiteRank hd.localResidual hd.residualOperator
  have hm : holderGapRateModulus j (x - z) (velocityField U x - velocityField U z) ≤
      holderGapRateModulus j (x - z) (bh.velocityIncrement x z) :=
    holderGapRateModulus_le_of_abs_le j (x - z)
      (by simpa [velocityField] using hd.velocityIncrement.1)
      (by simpa [velocityField] using hd.velocityIncrement.2)
  have hb := hc.nonlinearHolder j x hx z hz hxz hne
  unfold NonlinearHolderBudget.bound at hb
  linarith [mul_le_mul_of_nonneg_right hm hE0]

end Boussinesq.BoundaryBlowup
