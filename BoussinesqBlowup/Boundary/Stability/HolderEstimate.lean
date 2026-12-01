/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.HolderLinear
import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity

/-!
# The weighted Hölder estimate in the form of the stability inequality (D.16)

## Motivation

Which equation does a weighted Hölder component of `E₄` solve along pairs of characteristics, and
why is its forcing below its damping under the bootstrap assumption? This module writes the
two-point equation with the damping of the stability inequality (D.16) and proves the three
inequalities of Lemma A.2 for the three Hölder components (steps 3 and 4 of the outline: the
equation belongs to the energy, the budget to the bootstrap; question `bb-steps`).

## The idea

Chen and Hou, Part I, Section 5.4 and Appendix D.1.2. Along the two-point characteristics of the
transport `b = c̄_l x + ū^N + U` (the perturbative velocity `U = u(ω + ε̄)` moved into the
transport, (5.104)), Lemma 2.4 (`EnergyComponent.solvesAlongPaths_holder`) gives the Hölder
component `F = (J(x) - J(z)) gⱼ(x - z)`, `J = W₁ⱼ ψⱼ`, the damping
`d_U(x) + r(h, b(x) - b(z))` with `d_U = d^N_j + ψⱼ⁻¹ b·∇ψⱼ` and `r = holderGapRate`. The damping
of (D.16) is the linear coefficient `holderDampingCoefficient` at a base point `p ∈ {x, z}` chosen
by the table `StabilityTables.basePoint`. Exchanging the two splittings of the right-hand side
(`solvesAlongPaths_holder_table`) gives the forcing

`δ(d^num) g J(p') + δ(B_mod,j ψⱼ) g + δ(T J) g + Δr F + δ(R_N ψⱼ) g`,

where `p'` is the other point, `T = T_{d,N}(ψⱼ) = ψⱼ⁻¹ U·∇ψⱼ` (5.106b), `Δr` is the change
`r(h, b_N(x) - b_N(z) + U(x) - U(z)) - r(h, b_N(x) - b_N(z))` of the gap rate by the perturbative
velocity, and `R_N = R - B_mod,j` collects the nonlinear terms, the local residual, the residual
operator and the near-origin defect. The first two terms are the linear forcing bounded in
`Stability/HolderLinear.lean` ((D.12), (D.13), (D.15)); the last three are the nonlinear Hölder
forcing `holderNonlinearForcing` of (D.14), with the gap-rate change added. The paper keeps the
whole nonlinear gap rate `d_{gᵢ,U}` in the damping of (D.16), while the inequality
`InequalityCertificates.dampHolder_le` of the tables is for the linear rate, so the difference
belongs to the nonlinear budget.

For the nonlinear forcing, `holderScale_mul_abs_holderGapCorrection_le` bounds the gap-rate
change by `holderGapRateModulus` times the energy, `holderScale_mul_abs_holderNonlinearForcing_le`
puts the three pieces together, and `abs_sub_mul_holderGap_le_of_weightedHolder_le` turns a bound
of a weighted Hölder seminorm (from the residual and space-time certificates) into a two-point
bound (`holderScale_mul_abs_localResidual_sub_le` for the local residual).

All terms change sign when the two points are exchanged with the same base point, so the tables
are needed on the ordered pairs `x₁ ≤ z₁` only; on pairs with `x₁ > z₁` the base point is the
table's base point of the swapped pair. `holder_budget` is the Hölder part of the bootstrap
hypothesis of Part I, Lemma A.2 (A.11): under `E₄ < E_*`, with the budget
`linearHolder + nonlinearHolder` of the ordered pair, `μ_{h,j} |forcing| ≤ budget ≤ M` and
`budget ≤ (-d_lin) E_* - λ E_*`, from (D.16).

## Main results

* `holderWeightTransport`, `FrozenProfile.holderGapCorrection`,
  `FrozenProfile.holderNonlinearForcing`, `FrozenProfile.holderForcing`: the transport
  `T_{d,N}(ψⱼ)` of the Hölder weight, the gap-rate change `Δr`, the nonlinear Hölder forcing of
  (D.14) and the two-point forcing with a base point (definitions).
* `StabilityTables.holderBase`, `StabilityTables.holderBudget`: the base point and the budget
  `linearHolder + nonlinearHolder` of a pair, read from the tables of the ordered pair
  (definitions).
* `FrozenProfile.solvesAlongPaths_holder_table`: Lemma 2.4 in the form of (D.16), the two-point
  equation with the damping `-holderDampingCoefficient` at the base point and the forcing
  `holderForcing` (all profiles, all components that solve a transport equation with right time
  derivatives on the open quadrant, all tangent Lipschitz fields `b_N + U`).
* `FrozenProfile.holderScale_mul_abs_holderNonlinearForcing_le`: the nonlinear forcing is bounded
  by the bounds of its three pieces (all states with `μ_{h,j} [W₁ⱼ ψⱼ]_{gⱼ} ≤ E`).
* `FrozenProfile.holderScale_mul_abs_holderForcing_le_add`: two forcings of the same component
  with different velocities and right sides differ by three terms that are bounded in the same
  way (all such pairs of forcings).
* `FrozenProfile.holderScale_mul_abs_localResidual_sub_le`: the local residual term of (D.14)
  (all profiles with the hypothesis `ResidualCertificates`).
* `FrozenProfile.holderScale_mul_abs_holderForcing_le`: `μ_{h,j} |forcing| ≤ holderBudget` for all
  pairs of distinct points of the quadrant (all profiles with `VelocityCertificates` and
  `HolderLinearCertificates`, all states with the energy controls of the pair at `E_*` and the
  nonlinear bound on ordered pairs).
* `FrozenProfile.holderBudget_le`, `FrozenProfile.holderBudget_le_offDiagonalBound`: the budget is
  at most the damping times `E_*` minus `λ E_*`, and at most the bound `M` of (A.11) (all profiles
  and tables with `InequalityCertificates`).
* `FrozenProfile.holder_budget`: the three inequalities of Lemma A.2 for the Hölder components
  under the bootstrap assumption (all histories `W₁`, `W` with `ω₁` odd, a stream function of
  `ω₁` and the nonlinear bound (D.14) on ordered pairs).

## Relations

Lemma 2.4 for a component is `EnergyComponent.solvesAlongPaths_holder`
(`Analysis/EnergyBootstrap.lean`). The linear forcing `FrozenProfile.linearHolderForcing`, its
bound `FrozenProfile.holderScale_mul_abs_linearHolderForcing_le` and the energy controls
`IsHolderPairControlled` are from `Stability/HolderLinear.lean`. The modulus of the gap rate is
`abs_holderGapRate_add_sub_le` (`Analysis/HolderGapRate.lean`). The tables and their inequalities
are `StabilityTables` and `InequalityCertificates` (`Interfaces/Certificates.lean`) and
`HolderLinearCertificates` (`Interfaces/HolderBounds.lean`).
`holderScale_mul_abs_holderForcing_le` is the form for all pairs of the statement for ordered
pairs, by the exchange of the two points (`holderForcing_swap`).

`Stability/TransportComponents.lean` uses `solvesAlongPaths_holder_table` for the equations of
the three Hölder components along a split. `Stability/Bootstrap.lean` uses `holder_budget` in the
bootstrap. `Stability/NonlinearHolderForcing.lean` uses
`holderScale_mul_abs_holderNonlinearForcing_le` for the hypothesis on the nonlinear forcing, and
`Stability/FiniteRankStability.lean` uses `holderScale_mul_abs_localResidual_sub_le` there.
`Stability/Margins.lean` uses the two bounds of the budget. For 3D Euler,
`EulerBlowup/Boundary/Stability/HolderComponents.lean` uses `solvesAlongPaths_holder_table`,
`EulerBlowup/Boundary/Stability/TwoPointBounds.lean` uses
`holderScale_mul_abs_holderForcing_le_add`, and
`EulerBlowup/Boundary/Stability/PlanarTables.lean` uses `holderScale_mul_abs_holderForcing_le`.

## What stays open

The bound of the nonlinear Hölder forcing by the table `nonlinearHolder` on ordered pairs is a
hypothesis of `holder_budget`; it is proved along a split in
`Stability/FiniteRankStability.lean` (`SplitHistory.IsSplit.holderNonlinear`). The inequalities
between the tables (`InequalityCertificates`, `HolderLinearCertificates`) and the velocity and
residual bounds (`VelocityCertificates`, `ResidualCertificates`) are hypotheses; no table is
computed. The transport equation of the component and the Lipschitz bound of the field `b_N + U`
are hypotheses of `solvesAlongPaths_holder_table`.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Lemma 2.4, Section 5.4,
  Appendix D.1.2, Lemma A.2.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE.Hyperbolic.Transport
open scoped ENNReal NNReal

set_option linter.missingDocs true

/-- The transport of the Hölder weight by a velocity field, `T_{d,N}(ψⱼ) = ψⱼ⁻¹ U·∇ψⱼ`, Part I
(5.106b). -/
def holderWeightTransport (j : Fin 3) (U : ℝ^2 → ℝ^2) (x : ℝ^2) : ℝ :=
  fderiv ℝ (holderWeight j) x (U x) / holderWeight j x

/-- The gap weight of the swapped pair. -/
theorem holderGap_sub_comm (j : Fin 3) (x z : ℝ^2) : holderGap j (z - x) = holderGap j (x - z) := by
  rw [← neg_sub, holderGap_neg]

namespace StabilityTables

variable (b : StabilityTables)

/-- The base point of the damping for the pair `(x, z)`: `true` for `x`, `false` for `z`. On an
ordered pair `x₁ ≤ z₁` it is the table's `basePoint`; on a pair with `x₁ > z₁` it is the base
point of the swapped pair, the same physical point. -/
def holderBase (j : Fin 3) (x z : ℝ^2) : Bool :=
  if x 0 ≤ z 0 then b.basePoint j x z else !b.basePoint j z x

/-- The budget `linearHolder + nonlinearHolder` of the ordered pair. -/
def holderBudget (j : Fin 3) (x z : ℝ^2) : ℝ :=
  if x 0 ≤ z 0 then b.linearHolder j x z + b.nonlinearHolder j x z
  else b.linearHolder j z x + b.nonlinearHolder j z x

end StabilityTables

/-- A bound `[f ψⱼ]_{C_{gⱼ}} ≤ C` of a weighted Hölder seminorm (`weightedHolder`) bounds the
two-point term: `|f(x) ψⱼ(x) - f(z) ψⱼ(z)| gⱼ(x - z) ≤ max(C, 0)` on the quadrant. This is the form
in which the residual certificates and the space-time certificates (`modeNorm` with the Hölder
norm) enter the nonlinear Hölder forcing, Part I (D.14). Proof: the seminorm is the supremum of
the two-point terms over the pairs of the quadrant. -/
theorem abs_sub_mul_holderGap_le_of_weightedHolder_le {j : Fin 3} {f : ℝ^2 → ℝ} {C : ℝ}
    (hf : weightedHolder j f ≤ ENNReal.ofReal C) {x z : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) :
    |(f x * holderWeight j x - f z * holderWeight j z) * holderGap j (x - z)| ≤ max C 0 := by
  have h := (HolderSpace.edist_mul_le_weightedSeminorm (g := holderGap j)
    (f := fun y ↦ f y * holderWeight j y) hx hz).trans hf
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul (abs_nonneg _),
    show ENNReal.ofReal C = ENNReal.ofReal (max C 0) from by
      rcases le_total C 0 with hC | hC
      · rw [max_eq_right hC, ENNReal.ofReal_of_nonpos hC, ENNReal.ofReal_zero]
      · rw [max_eq_left hC]] at h
  rw [abs_mul, abs_of_nonneg (holderGap_nonneg j _)]
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 h

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The change `r(h, b_N(x) - b_N(z) + U(x) - U(z)) - r(h, b_N(x) - b_N(z))` of the gap rate of
Part I (D.16) by the perturbative velocity `U`, `h = x - z`, `b_N = c̄_l x + ū^N`. -/
def holderGapCorrection (j : Fin 3) (U : ℝ^2 → ℝ^2) (x z : ℝ^2) : ℝ :=
  holderGapRate j (x - z) (P.numericalTransport x + U x - (P.numericalTransport z + U z)) -
    holderGapRate j (x - z) (P.numericalTransport x - P.numericalTransport z)

/-- **The nonlinear Hölder forcing** of the `j`-th component, Part I (D.14) with the gap-rate
change: `δ(T J) g + Δr (J(x) - J(z)) g + δ(R ψⱼ) g` with `T = T_{d,N}(ψⱼ)` for the velocity `U`,
`J` the weighted component and `R` the nonlinear and residual part of the forcing. -/
def holderNonlinearForcing (j : Fin 3) (U : ℝ^2 → ℝ^2) (J R : ℝ^2 → ℝ) (x z : ℝ^2) : ℝ :=
  (holderWeightTransport j U x * J x - holderWeightTransport j U z * J z) * holderGap j (x - z) +
    P.holderGapCorrection j U x z * ((J x - J z) * holderGap j (x - z)) +
    (R x * holderWeight j x - R z * holderWeight j z) * holderGap j (x - z)

/-- **The two-point forcing of the `j`-th Hölder component** with the base point `x`
(`base = true`) or `z` of the damping: the linear forcing (`linearHolderForcing`) plus the
nonlinear forcing with `R_N = R - B_mod,j`, where `R` is the forcing of
`∂ₜW₁ⱼ + (b_N + U)·∇W₁ⱼ = d^N_j W₁ⱼ + R`. -/
def holderForcing (A : VelocityApproximation) (j : Fin 3) (base : Bool) (U : ℝ^2 → ℝ^2)
    (W₁ : PerturbationState) (ψ₁ R : ℝ^2 → ℝ) (x z : ℝ^2) : ℝ :=
  P.linearHolderForcing A j base W₁ ψ₁ x z +
    P.holderNonlinearForcing j U (fun y ↦ W₁.component j y * holderWeight j y)
      (fun y ↦ R y - (P.modifiedBadTerm A W₁ ψ₁).component j y) x z

/-! ### Exchanging the two points -/

/-- The linear two-point damping coefficient is symmetric in the pair for a fixed base point. -/
theorem holderDampingCoefficient_comm (j : Fin 3) (p x z : ℝ^2) :
    P.holderDampingCoefficient j p z x = P.holderDampingCoefficient j p x z := by
  unfold holderDampingCoefficient
  rw [← neg_sub x z, ← neg_sub (P.numericalTransport x), holderGapRate_neg]

/-- The gap-rate change is symmetric in the pair. -/
theorem holderGapCorrection_comm (j : Fin 3) (U : ℝ^2 → ℝ^2) (x z : ℝ^2) :
    P.holderGapCorrection j U z x = P.holderGapCorrection j U x z := by
  unfold holderGapCorrection
  rw [← neg_sub x z, ← neg_sub (P.numericalTransport x + U x),
    ← neg_sub (P.numericalTransport x), holderGapRate_neg, holderGapRate_neg]

/-- The linear forcing changes sign under the exchange of the points with the same base point. -/
theorem linearHolderForcing_swap (A : VelocityApproximation) (j : Fin 3) (base : Bool)
    (W₁ : PerturbationState) (ψ₁ : ℝ^2 → ℝ) (x z : ℝ^2) :
    P.linearHolderForcing A j base W₁ ψ₁ z x = -P.linearHolderForcing A j (!base) W₁ ψ₁ x z := by
  unfold linearHolderForcing
  rw [holderGap_sub_comm]
  cases base <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
    ite_false] <;> ring

/-- The nonlinear forcing changes sign under the exchange of the points. -/
theorem holderNonlinearForcing_swap (j : Fin 3) (U : ℝ^2 → ℝ^2) (J R : ℝ^2 → ℝ) (x z : ℝ^2) :
    P.holderNonlinearForcing j U J R z x = -P.holderNonlinearForcing j U J R x z := by
  unfold holderNonlinearForcing
  rw [holderGap_sub_comm, holderGapCorrection_comm]
  ring

/-- The forcing changes sign under the exchange of the points with the same base point. -/
theorem holderForcing_swap (A : VelocityApproximation) (j : Fin 3) (base : Bool)
    (U : ℝ^2 → ℝ^2) (W₁ : PerturbationState) (ψ₁ R : ℝ^2 → ℝ) (x z : ℝ^2) :
    P.holderForcing A j base U W₁ ψ₁ R z x = -P.holderForcing A j (!base) U W₁ ψ₁ R x z := by
  unfold holderForcing
  rw [linearHolderForcing_swap, holderNonlinearForcing_swap]
  ring

/-! ### The gap-rate change -/

/-- The whole change `Δr` of the gap rate by the perturbative velocity, times the Hölder
component, is bounded by the energy: with `μ_{h,j} [W₁ⱼ ψⱼ]_{gⱼ} ≤ E` (the `j`-th Hölder part of
`E₂`), `μ_{h,j} |Δr (J(x) - J(z)) gⱼ| ≤ κ(h, U(x) - U(z)) E`, where `κ = holderGapRateModulus`
bounds the change of the rate by the increment, `|r(h, d + e) - r(h, d)| ≤ κ(h, e)`; the rate is
not additive in the increment on the gap axes. -/
theorem holderScale_mul_abs_holderGapCorrection_le {W₁ : PerturbationState} {E : ℝ}
    (hE0 : 0 ≤ E) (j : Fin 3)
    (hE : ENNReal.ofReal (holderScale j) * weightedHolder j (W₁.component j) ≤ ENNReal.ofReal E)
    (U : ℝ^2 → ℝ^2) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) :
    (holderScale j : ℝ) * |P.holderGapCorrection j U x z *
        ((W₁.component j x * holderWeight j x - W₁.component j z * holderWeight j z) *
          holderGap j (x - z))| ≤
      holderGapRateModulus j (x - z) (U x - U z) * E := by
  have h1 : |P.holderGapCorrection j U x z| ≤ holderGapRateModulus j (x - z) (U x - U z) := by
    unfold holderGapCorrection
    rw [show P.numericalTransport x + U x - (P.numericalTransport z + U z) =
      (P.numericalTransport x - P.numericalTransport z) + (U x - U z) by abel]
    exact abs_holderGapRate_add_sub_le j (x - z) _ _
  have h2 := holderScale_mul_abs_sub_le hE0 j hE hx hz
  rw [abs_mul, abs_mul, abs_of_nonneg (holderGap_nonneg j _)]
  calc (holderScale j : ℝ) * (|P.holderGapCorrection j U x z| *
        (|W₁.component j x * holderWeight j x - W₁.component j z * holderWeight j z| *
          holderGap j (x - z)))
      = |P.holderGapCorrection j U x z| * ((holderScale j : ℝ) *
          (|W₁.component j x * holderWeight j x - W₁.component j z * holderWeight j z| *
            holderGap j (x - z))) := by ring
    _ ≤ holderGapRateModulus j (x - z) (U x - U z) * E :=
        mul_le_mul h1 h2 (mul_nonneg (by fin_cases j <;> norm_num [holderScale])
          (mul_nonneg (abs_nonneg _) (holderGap_nonneg j _))) ((abs_nonneg _).trans h1)

/-- **The nonlinear Hölder forcing from its pieces**: bounds `N₁` of `μ_{h,j} |δ(T J) gⱼ|` and
`N₃` of `μ_{h,j} |δ(R ψⱼ) gⱼ|` (Part I (D.14)) give
`μ_{h,j} |holderNonlinearForcing| ≤ N₁ + κ(h, U(x) - U(z)) E + N₃` when
`μ_{h,j} [W₁ⱼ ψⱼ]_{gⱼ} ≤ E`. The tables of the nonlinear Hölder forcing are sums of these three
terms. Proof: the triangle inequality, and `holderScale_mul_abs_holderGapCorrection_le` for the
gap-rate change. -/
theorem holderScale_mul_abs_holderNonlinearForcing_le {W₁ : PerturbationState} {E : ℝ}
    (hE0 : 0 ≤ E) (j : Fin 3)
    (hE : ENNReal.ofReal (holderScale j) * weightedHolder j (W₁.component j) ≤ ENNReal.ofReal E)
    (U : ℝ^2 → ℝ^2) (R : ℝ^2 → ℝ) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    {N₁ N₃ : ℝ}
    (h₁ : (holderScale j : ℝ) *
      |(holderWeightTransport j U x * (W₁.component j x * holderWeight j x) -
          holderWeightTransport j U z * (W₁.component j z * holderWeight j z)) *
        holderGap j (x - z)| ≤ N₁)
    (h₃ : (holderScale j : ℝ) *
      |(R x * holderWeight j x - R z * holderWeight j z) * holderGap j (x - z)| ≤ N₃) :
    (holderScale j : ℝ) * |P.holderNonlinearForcing j U
        (fun y ↦ W₁.component j y * holderWeight j y) R x z| ≤
      N₁ + holderGapRateModulus j (x - z) (U x - U z) * E + N₃ := by
  have h₂ := P.holderScale_mul_abs_holderGapCorrection_le hE0 j hE U hx hz
  have hμ : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  unfold holderNonlinearForcing
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) hμ

/-! ### Two forcings with the same component -/

/-- **Two two-point forcings of the same component** with the same base point, velocities `U`,
`U'` and forcings `R`, `R'` differ by the transport of the weight by `U - U'`, the change of the
gap-rate correction and the Hölder difference of `(R - R') ψⱼ`: the linear forcing and the bad
term depend only on `W₁` and `ψ₁`. -/
theorem holderForcing_sub_holderForcing (A : VelocityApproximation) (j : Fin 3) (base : Bool)
    (U U' : ℝ^2 → ℝ^2) (W₁ : PerturbationState) (ψ₁ R R' : ℝ^2 → ℝ) (x z : ℝ^2) :
    P.holderForcing A j base U W₁ ψ₁ R x z - P.holderForcing A j base U' W₁ ψ₁ R' x z =
      (holderWeightTransport j (U - U') x * (W₁.component j x * holderWeight j x) -
          holderWeightTransport j (U - U') z * (W₁.component j z * holderWeight j z)) *
        holderGap j (x - z) +
      (P.holderGapCorrection j U x z - P.holderGapCorrection j U' x z) *
        ((W₁.component j x * holderWeight j x - W₁.component j z * holderWeight j z) *
          holderGap j (x - z)) +
      ((R x - R' x) * holderWeight j x - (R z - R' z) * holderWeight j z) *
        holderGap j (x - z) := by
  simp only [holderForcing, holderNonlinearForcing, holderWeightTransport, Pi.sub_apply, map_sub]
  ring

/-- The change of the gap-rate correction between two velocities is bounded by the modulus of the
increment of their difference: `|Δr(U) - Δr(U')| ≤ κ(h, (U - U')(x) - (U - U')(z))`. -/
theorem abs_holderGapCorrection_sub_le (j : Fin 3) (U U' : ℝ^2 → ℝ^2) (x z : ℝ^2) :
    |P.holderGapCorrection j U x z - P.holderGapCorrection j U' x z| ≤
      holderGapRateModulus j (x - z) ((U - U') x - (U - U') z) := by
  have h := abs_holderGapRate_add_sub_le j (x - z)
    (P.numericalTransport x + U' x - (P.numericalTransport z + U' z))
    ((U - U') x - (U - U') z)
  rw [show P.numericalTransport x + U' x - (P.numericalTransport z + U' z) +
      ((U - U') x - (U - U') z) =
      P.numericalTransport x + U x - (P.numericalTransport z + U z) by
    simp only [Pi.sub_apply]; abel] at h
  unfold holderGapCorrection
  rwa [sub_sub_sub_cancel_right]

/-- **The comparison of two two-point forcings**: with `μ_{h,j} [W₁ⱼ ψⱼ]_{gⱼ} ≤ E`, a bound `N₁` of
the transport of the weight by `U - U'` and a bound `N₃` of the Hölder difference of
`(R - R') ψⱼ`, `μ_{h,j} |forcing(U, R)| ≤ μ_{h,j} |forcing(U', R')| + N₁ +
κ(h, (U - U')(x) - (U - U')(z)) E + N₃`. The comparison of the 3D Euler forcing with the planar
one uses it. Proof: the identity `holderForcing_sub_holderForcing`, the triangle inequality and
`abs_holderGapCorrection_sub_le`. -/
theorem holderScale_mul_abs_holderForcing_le_add {A : VelocityApproximation} {j : Fin 3}
    {base : Bool} {U U' : ℝ^2 → ℝ^2} {W₁ : PerturbationState} {ψ₁ R R' : ℝ^2 → ℝ} {E : ℝ}
    (hE0 : 0 ≤ E)
    (hE : ENNReal.ofReal (holderScale j) * weightedHolder j (W₁.component j) ≤ ENNReal.ofReal E)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) {N₁ N₃ : ℝ}
    (h₁ : (holderScale j : ℝ) *
      |(holderWeightTransport j (U - U') x * (W₁.component j x * holderWeight j x) -
          holderWeightTransport j (U - U') z * (W₁.component j z * holderWeight j z)) *
        holderGap j (x - z)| ≤ N₁)
    (h₃ : (holderScale j : ℝ) * holderGap j (x - z) *
      |(R x - R' x) * holderWeight j x - (R z - R' z) * holderWeight j z| ≤ N₃) :
    (holderScale j : ℝ) * |P.holderForcing A j base U W₁ ψ₁ R x z| ≤
      (holderScale j : ℝ) * |P.holderForcing A j base U' W₁ ψ₁ R' x z| + N₁ +
        holderGapRateModulus j (x - z) ((U - U') x - (U - U') z) * E + N₃ := by
  have hμ : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  have hg := holderGap_nonneg j (x - z)
  have hd := P.holderForcing_sub_holderForcing A j base U U' W₁ ψ₁ R R' x z
  have hδ := holderScale_mul_abs_sub_le hE0 j hE hx hz
  have hκ := P.abs_holderGapCorrection_sub_le j U U' x z
  set a := P.holderForcing A j base U W₁ ψ₁ R x z
  set b := P.holderForcing A j base U' W₁ ψ₁ R' x z
  set T := (holderWeightTransport j (U - U') x * (W₁.component j x * holderWeight j x) -
    holderWeightTransport j (U - U') z * (W₁.component j z * holderWeight j z)) *
      holderGap j (x - z)
  set G := P.holderGapCorrection j U x z - P.holderGapCorrection j U' x z
  set J := W₁.component j x * holderWeight j x - W₁.component j z * holderWeight j z
  set Q := (R x - R' x) * holderWeight j x - (R z - R' z) * holderWeight j z
  have h₂ : (holderScale j : ℝ) * |G * (J * holderGap j (x - z))| ≤
      holderGapRateModulus j (x - z) ((U - U') x - (U - U') z) * E := by
    rw [abs_mul, abs_mul, abs_of_nonneg hg]
    calc (holderScale j : ℝ) * (|G| * (|J| * holderGap j (x - z)))
        = |G| * ((holderScale j : ℝ) * (|J| * holderGap j (x - z))) := by ring
      _ ≤ _ := mul_le_mul hκ hδ (mul_nonneg hμ (mul_nonneg (abs_nonneg _) hg))
          ((abs_nonneg _).trans hκ)
  have h₃' : (holderScale j : ℝ) * |Q * holderGap j (x - z)| ≤ N₃ := by
    rw [abs_mul, abs_of_nonneg hg]
    calc (holderScale j : ℝ) * (|Q| * holderGap j (x - z))
        = (holderScale j : ℝ) * holderGap j (x - z) * |Q| := by ring
      _ ≤ N₃ := h₃
  have ha : a = b + (T + G * (J * holderGap j (x - z)) + Q * holderGap j (x - z)) := by
    rw [← hd]; ring
  have htri : |a| ≤ |b| + (|T| + |G * (J * holderGap j (x - z))| + |Q * holderGap j (x - z)|) := by
    rw [ha]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
  have := mul_le_mul_of_nonneg_left htri hμ
  rw [mul_add, mul_add, mul_add] at this
  linarith

/-! ### Terms bounded by a weighted Hölder seminorm -/

/-- The local residual term of the nonlinear Hölder forcing, Part I (D.14): by the residual
certificates (Part II, Appendix C.4), `μ_{h,j} |δ(F̄_loc,j ψⱼ) gⱼ| ≤ μ_{h,j} max(b_j, 0)`. -/
theorem holderScale_mul_abs_localResidual_sub_le {A : VelocityApproximation}
    {b : ResidualBudget} (hres : ResidualCertificates P A b) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) :
    (holderScale j : ℝ) * |((P.localResidual A).component j x * holderWeight j x -
        (P.localResidual A).component j z * holderWeight j z) * holderGap j (x - z)| ≤
      (holderScale j : ℝ) * max (b.holder j) 0 :=
  mul_le_mul_of_nonneg_left (abs_sub_mul_holderGap_le_of_weightedHolder_le (hres.holder j) hx hz)
    (by fin_cases j <;> norm_num [holderScale])

/-! ### The two-point equation with the certified damping -/

/-- **Lemma 2.4 in the form of (D.16).** For a component `W₁ⱼ` solving
`∂ₜW₁ⱼ + (b_N + U)·∇W₁ⱼ = d^N_j W₁ⱼ + R` on the open quadrant (right time derivatives), along the
characteristics of the tangent Lipschitz field `b_N + U`, the Hölder component solves the
two-point equation with the time-independent damping `-holderDampingCoefficient` at the base point
`holderBase` and the forcing `holderForcing`. This is the equation of a Hölder component that
the bootstrap compares with the tables. Proof: `EnergyComponent.solvesAlongPaths_holder` gives
the equation with the damping of Lemma 2.4; the difference between that damping and the linear
coefficient at the base point, times the component, is moved into the forcing, which is an
algebraic identity at each pair. -/
theorem solvesAlongPaths_holder_table (b : StabilityTables) (A : VelocityApproximation)
    {W₁ W : ℝ → PerturbationState} {ψ₁ : ℝ → ℝ^2 → ℝ} {j : Fin 3} {U : ℝ → ℝ^2 → ℝ^2}
    {T : ℝ} {K : ℝ≥0}
    (hb : IsTangentLipschitzField univ (fun t x ↦ P.numericalTransport x + U t x) 0 T K)
    {R : ℝ^2 → ℝ → ℝ} {f' : ℝ^2 → ℝ → ℝ^2 × ℝ →L[ℝ] ℝ}
    (hcont : ContinuousOn (Function.uncurry fun x t ↦ (W₁ t).component j x)
      (quadrant ×ˢ Icc 0 T))
    (hf : ∀ t ∈ Ico 0 T, ∀ x ∈ quadrant, HasFDerivWithinAt
      (Function.uncurry fun x t ↦ (W₁ t).component j x) (f' x t) (quadrant ×ˢ Ici t) (x, t))
    (heq : ∀ t ∈ Ico 0 T, ∀ x ∈ quadrant,
      f' x t (P.numericalTransport x + U t x, 1) =
        P.numericalRate j x * (W₁ t).component j x + R x t) :
    SolvesAlongPaths (EnergyComponent.holder j).domain
      (fun q _ ↦ -P.holderDampingCoefficient j (if b.holderBase j q.1 q.2 then q.1 else q.2)
        q.1 q.2)
      (fun q t ↦ P.holderForcing A j (b.holderBase j q.1 q.2) (U t) (W₁ t) (ψ₁ t)
        (fun y ↦ R y t) q.1 q.2)
      (fun q t ↦ (EnergyComponent.holder j).value (W₁ t) (W t) q) 0 T := by
  have hψ : ∀ x ∈ quadrant, HasFDerivAt (holderWeight j) (fderiv ℝ (holderWeight j) x) x :=
    fun x hx ↦ (differentiableAt_holderWeight j (ne_zero_of_mem_quadrant hx)).hasFDerivAt
  have h := EnergyComponent.solvesAlongPaths_holder (W₁ := W₁) (W := W)
    (c := fun x _ ↦ P.numericalRate j x) hb hcont hf heq hψ
  refine h.congr fun t _ q hq ↦ ?_
  obtain ⟨hx, hz, -⟩ := hq
  have hψx := (holderWeight_pos j (ne_zero_of_mem_quadrant hx)).ne'
  have hψz := (holderWeight_pos j (ne_zero_of_mem_quadrant hz)).ne'
  cases b.holderBase j q.1 q.2 <;>
  · simp only [holderForcing, linearHolderForcing, holderNonlinearForcing, holderGapCorrection,
      holderWeightTransport, holderDampingCoefficient, dampingCoefficient_eq,
      PDE.advectiveDerivative, EnergyComponent.value, Bool.false_eq_true, ite_true, ite_false,
      map_add]
    field_simp
    ring

/-! ### The budget -/

variable {P}

/-- **The forcing bound on ordered pairs**, Part I (D.12)-(D.15): with the linear estimate under
the energy controls of the pair at `E_*` and the nonlinear bound `hNF`,
`μ_{h,j} |forcing| ≤ linearHolder + nonlinearHolder` for `x₁ ≤ z₁`. -/
theorem holderScale_mul_abs_holderForcing_le_of_le {A : VelocityApproximation}
    {v : VelocityBudget A} {b : StabilityTables} (hv : VelocityCertificates A v)
    (hlin : HolderLinearCertificates P A v b) {W₁ : PerturbationState} {ψ₁ : ℝ^2 → ℝ}
    (hodd : IsTangentiallyOdd W₁.omega) (hψ₁ : IsHalfPlaneStream W₁.omega ψ₁) {j : Fin 3}
    {x z : ℝ^2} (hc : IsHolderPairControlled W₁ energyThreshold j x z) {U : ℝ^2 → ℝ^2}
    {R : ℝ^2 → ℝ} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x ≠ z)
    (hord : x 0 ≤ z 0)
    (hNF : (holderScale j : ℝ) * |P.holderNonlinearForcing j U
      (fun y ↦ W₁.component j y * holderWeight j y)
      (fun y ↦ R y - (P.modifiedBadTerm A W₁ ψ₁).component j y) x z| ≤
        b.nonlinearHolder j x z) :
    (holderScale j : ℝ) * |P.holderForcing A j (b.basePoint j x z) U W₁ ψ₁ R x z| ≤
      b.linearHolder j x z + b.nonlinearHolder j x z := by
  have hμ : (0 : ℝ) ≤ holderScale j := by fin_cases j <;> norm_num [holderScale]
  have hlinear := (P.holderScale_mul_abs_linearHolderForcing_le hv hlin.gamma_le hodd hψ₁
    (by norm_num [energyThreshold]) hc (b.basePoint j x z) hx hz hxz).trans
    (hlin.linear_le j x hx z hz hord hxz)
  unfold holderForcing
  calc (holderScale j : ℝ) * |P.linearHolderForcing A j (b.basePoint j x z) W₁ ψ₁ x z +
        P.holderNonlinearForcing j U (fun y ↦ W₁.component j y * holderWeight j y)
          (fun y ↦ R y - (P.modifiedBadTerm A W₁ ψ₁).component j y) x z|
      ≤ (holderScale j : ℝ) * |P.linearHolderForcing A j (b.basePoint j x z) W₁ ψ₁ x z| +
          (holderScale j : ℝ) * |P.holderNonlinearForcing j U
            (fun y ↦ W₁.component j y * holderWeight j y)
            (fun y ↦ R y - (P.modifiedBadTerm A W₁ ψ₁).component j y) x z| := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hμ
    _ ≤ _ := add_le_add hlinear hNF

/-- **The forcing bound on all pairs**: `μ_{h,j} |forcing| ≤ holderBudget` for distinct points
of the quadrant, with the base point `holderBase`, under the energy controls of the pair at `E_*`
and the nonlinear bound `hNF` of the ordered pair; pairs with `x₁ > z₁` reduce to the swapped
ordered pair. This is the first inequality of the bootstrap hypothesis for a Hölder component.
Proof: on an ordered pair the linear estimate of `Stability/HolderLinear.lean` with the table
`linearHolder`, plus the nonlinear bound; on the other pairs `holderForcing_swap`. -/
theorem holderScale_mul_abs_holderForcing_le {A : VelocityApproximation}
    {v : VelocityBudget A} {b : StabilityTables} (hv : VelocityCertificates A v)
    (hlin : HolderLinearCertificates P A v b) {W₁ : PerturbationState} {ψ₁ : ℝ^2 → ℝ}
    (hodd : IsTangentiallyOdd W₁.omega) (hψ₁ : IsHalfPlaneStream W₁.omega ψ₁) {j : Fin 3}
    {U : ℝ^2 → ℝ^2} {R : ℝ^2 → ℝ} {x z : ℝ^2}
    (hc : IsHolderPairControlled W₁ energyThreshold j x z)
    (hNF : ∀ p ∈ ({(x, z), (z, x)} : Set (ℝ^2 × ℝ^2)), p.1 0 ≤ p.2 0 →
      (holderScale j : ℝ) * |P.holderNonlinearForcing j U
        (fun y ↦ W₁.component j y * holderWeight j y)
        (fun y ↦ R y - (P.modifiedBadTerm A W₁ ψ₁).component j y) p.1 p.2| ≤
          b.nonlinearHolder j p.1 p.2)
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x ≠ z) :
    (holderScale j : ℝ) * |P.holderForcing A j (b.holderBase j x z) U W₁ ψ₁ R x z| ≤
      b.holderBudget j x z := by
  by_cases hord : x 0 ≤ z 0
  · simp only [StabilityTables.holderBase, StabilityTables.holderBudget, hord, ite_true]
    exact holderScale_mul_abs_holderForcing_le_of_le hv hlin hodd hψ₁ hc hx hz hxz hord
      (hNF (x, z) (by simp) hord)
  · have hord' : z 0 ≤ x 0 := (lt_of_not_ge hord).le
    simp only [StabilityTables.holderBase, StabilityTables.holderBudget, hord, ite_false]
    have hswap := P.holderForcing_swap A j (b.basePoint j z x) U W₁ ψ₁ R x z
    rw [show P.holderForcing A j (!b.basePoint j z x) U W₁ ψ₁ R x z =
        -P.holderForcing A j (b.basePoint j z x) U W₁ ψ₁ R z x by rw [hswap, neg_neg], abs_neg]
    exact holderScale_mul_abs_holderForcing_le_of_le hv hlin hodd hψ₁ hc.symm hz hx hxz.symm hord'
      (hNF (z, x) (by simp) hord')

/-- **The budget against the certified damping**, Part I (D.16):
`holderBudget ≤ -holderDampingCoefficient(base) E_* - λ E_*` for distinct points of the
quadrant. This is the margin `λ E_*` between forcing and damping that Lemma A.2 needs. Proof:
the fields `holder` and `dampHolder_le` of `InequalityCertificates` on the ordered pair, and the
symmetry of the damping coefficient in the pair. -/
theorem holderBudget_le {rate : ℝ} {b : StabilityTables}
    (hineq : InequalityCertificates P rate b) (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) (hxz : x ≠ z) :
    b.holderBudget j x z ≤
      -P.holderDampingCoefficient j (if b.holderBase j x z then x else z) x z * energyThreshold -
        rate * energyThreshold := by
  have hE : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  by_cases hord : x 0 ≤ z 0
  · simp only [StabilityTables.holderBase, StabilityTables.holderBudget, hord, ite_true]
    have h1 := hineq.holder j x hx z hz hord hxz
    have h2 := hineq.dampHolder_le j x hx z hz hord hxz
    nlinarith
  · have hord' : z 0 ≤ x 0 := (lt_of_not_ge hord).le
    simp only [StabilityTables.holderBase, StabilityTables.holderBudget, hord, ite_false]
    have h1 := hineq.holder j z hz x hx hord' hxz.symm
    have h2 := hineq.dampHolder_le j z hz x hx hord' hxz.symm
    have hp : (if (!b.basePoint j z x) = true then x else z) =
        if b.basePoint j z x = true then z else x := by
      cases b.basePoint j z x <;> rfl
    rw [hp, ← P.holderDampingCoefficient_comm]
    nlinarith

/-- The budget is bounded by the off-diagonal bound `M` of (A.11). -/
theorem holderBudget_le_offDiagonalBound {rate : ℝ} {b : StabilityTables}
    (hineq : InequalityCertificates P rate b) (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) (hxz : x ≠ z) : b.holderBudget j x z ≤ b.offDiagonalBound := by
  by_cases hord : x 0 ≤ z 0
  · simp only [StabilityTables.holderBudget, hord, ite_true]
    exact hineq.bounded.2.2 j x hx z hz hord hxz
  · simp only [StabilityTables.holderBudget, hord, ite_false]
    exact hineq.bounded.2.2 j z hz x hx (lt_of_not_ge hord).le hxz.symm

/-- **The Hölder components of the bootstrap hypothesis (A.11)**, Part I (D.16) with Lemma A.2:
under the bootstrap assumption `E₄ < E_*` on `[0, t]`, for every pair of distinct points of the
quadrant, the forcing of the two-point equation of `solvesAlongPaths_holder_table` satisfies
`μ_{h,j} |forcing| ≤ budget`, `budget ≤ M` and `budget ≤ damping · E_* - λ E_*` with
`budget = holderBudget`, `M = offDiagonalBound` and the damping `-holderDampingCoefficient` at the
base point. This is the hypothesis `hbudget` of `energy₄_lt_of_bootstrap_of_pos` for the component
`EnergyComponent.holder j` with `ε₀ = λ E_*`. The inputs are the certificates, the parity and the
stream function of `ω₁`, and the nonlinear Hölder bound `hNF` (Part I (D.14), with the gap-rate
change) on ordered pairs. Proof: the bootstrap assumption gives `E₂(W₁(t)) ≤ E_*`, hence the
energy controls of every pair; then `holderScale_mul_abs_holderForcing_le`, `holderBudget_le` and
`holderBudget_le_offDiagonalBound`. -/
theorem holder_budget {A : VelocityApproximation} {v : VelocityBudget A} {rate : ℝ}
    {b : StabilityTables} (hineq : InequalityCertificates P rate b)
    (hlin : HolderLinearCertificates P A v b) (hv : VelocityCertificates A v)
    {W₁ W : ℝ → PerturbationState} {ψ₁ : ℝ → ℝ^2 → ℝ} {j : Fin 3} {U : ℝ → ℝ^2 → ℝ^2}
    {R : ℝ^2 → ℝ → ℝ} {T : ℝ}
    (hodd : ∀ t ∈ Icc 0 T, IsTangentiallyOdd (W₁ t).omega)
    (hψ₁ : ∀ t ∈ Icc 0 T, IsHalfPlaneStream (W₁ t).omega (ψ₁ t))
    (hNF : ∀ t ∈ Icc 0 T, runningMax (fun t ↦ energy₄ (W₁ t) (W t)) t <
        ENNReal.ofReal energyThreshold →
      ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
        (holderScale j : ℝ) * |P.holderNonlinearForcing j (U t)
          (fun y ↦ (W₁ t).component j y * holderWeight j y)
          (fun y ↦ R y t - (P.modifiedBadTerm A (W₁ t) (ψ₁ t)).component j y) x z| ≤
            b.nonlinearHolder j x z) :
    ∀ t ∈ Icc 0 T, runningMax (fun t ↦ energy₄ (W₁ t) (W t)) t <
        ENNReal.ofReal energyThreshold →
      ∀ q ∈ (EnergyComponent.holder j).domain,
        (EnergyComponent.holder j).scale * |P.holderForcing A j (b.holderBase j q.1 q.2) (U t)
            (W₁ t) (ψ₁ t) (fun y ↦ R y t) q.1 q.2| ≤ b.holderBudget j q.1 q.2 ∧
          b.holderBudget j q.1 q.2 ≤ b.offDiagonalBound ∧
          b.holderBudget j q.1 q.2 ≤
            -P.holderDampingCoefficient j (if b.holderBase j q.1 q.2 then q.1 else q.2) q.1 q.2 *
                energyThreshold - rate * energyThreshold := by
  intro t ht hboot q hq
  obtain ⟨hx, hz, hxz⟩ := hq
  have hE₄ : energy₄ (W₁ t) (W t) ≤ runningMax (fun t ↦ energy₄ (W₁ t) (W t)) t :=
    le_iSup₂ (f := fun s (_ : s ∈ Icc 0 t) ↦ energy₄ (W₁ s) (W s)) t ⟨ht.1, le_rfl⟩
  have hE : energy₂ (W₁ t) ≤ ENNReal.ofReal energyThreshold :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hE₄.trans hboot.le)
  refine ⟨?_, holderBudget_le_offDiagonalBound hineq j hx hz hxz,
    holderBudget_le hineq j hx hz hxz⟩
  refine holderScale_mul_abs_holderForcing_le hv hlin (hodd t ht) (hψ₁ t ht)
    (IsHolderPairControlled.of_energy₂ (by norm_num [energyThreshold]) hE j hx hz) ?_ hx hz hxz
  rintro p (rfl | rfl) hord
  · exact hNF t ht hboot q.1 hx q.2 hz hord hxz
  · exact hNF t ht hboot q.2 hz q.1 hx hord hxz.symm

end FrozenProfile

end Boussinesq.BoundaryBlowup
