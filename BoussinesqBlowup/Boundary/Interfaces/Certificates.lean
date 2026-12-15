/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Constants
public import BoussinesqBlowup.Boundary.Interfaces.Energy
public import BoussinesqBlowup.Boundary.Interfaces.LocalResidual
public import BoussinesqBlowup.Boundary.Interfaces.ProfileSpec
public import BoussinesqBlowup.Boundary.Interfaces.Norms
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import PDE.Analysis.Evolution.FiniteRankResponse.Discontinuous
public import PDE.Fluid.Boussinesq.VorticityStream.Model

/-!
# The families of hypotheses on the profile and the finite-rank data

## Motivation

Which inequalities about the profile, the velocity approximation and the approximate space-time
solutions do the theorems assume, family by family? (question `bb-assumed`)

## The idea

The computer-assisted inputs of Chen and Hou's proof (Part II and Part I, Appendix D) are stated
here as closed inequalities about the frozen profile `P`, the finite-rank data `D` and budgets.
A budget is a record of numbers and tables; it is a parameter, so every theorem holds for all
budgets that satisfy the inequalities. Each family is one structure whose fields are the
inequalities, each with its equation in the papers and the printed value where there is one.
`Interfaces/Bundle.lean` collects the families into the hypotheses of the theorems.

## Main results

All are definitions of hypotheses, for **all** profiles, data and budgets.

* `ScalarInequalities` (for the seven numbers `ScalarData` of a profile) and `ScalarCertificates`:
  the scalar inequalities of Part I, Appendix D.1.3: the two Taylor-ODE inequalities, the
  nonlinear-mode bounds (5.84) with coefficients `γ_k` of the budget, the strain ODE inequalities
  (D.17) and the one for `c_ω(ω)` after it; and two that the papers use without displaying them,
  `λ > 0` and the sign of `c̄_ω + 100 E_*` that gives finite-time blowup.
* `ResidualCertificates`: weighted bounds of the local residual `F̄_loc,i` (Part II, Appendix C.4)
  and of the Poisson error `ε̄₁` (Part II (C.19)-(C.21)).
* `VelocityCertificates`: Part II, Lemma 2.3, the weighted sup and directional Hölder bounds of
  the remainder of the finite-rank velocity approximation, in the global and the localized form,
  and the functionals as integrals against kernels with the computed bounds of Part I (5.66).
  Its other fields are bounds for every vorticity of a class.
* `SpaceTimeSpec` and `SpaceTimeBounds`, together `SpaceTimeCertificates`: Part I (4.22) and
  Part II, Section 3: the structure of the approximate space-time solutions of the modes, and the
  bounds of their norms.
* `InequalityCertificates` over the tables `StabilityTables`: the final pointwise and two-point
  inequalities (D.4), (D.6), (D.10) and (D.16), and the damping coefficients that the tables
  bound. The linear and nonlinear tables enter as numbers; the links of the estimates of Part I,
  Section 5 state the bounds that the tables dominate: `DecayingWeightLinks` and
  `GrowingWeightLinks` ((D.2)-(D.3), (D.5), (D.7)-(D.9)) over a shared forcing budget, and
  `HolderLinearCertificates` and `NonlinearHolderCertificates` ((D.12)-(D.15)) for the same
  stability tables.

## Relations

`Interfaces/Bundle.lean` puts the families into `FiniteRankData.Spec`, `VelocityEstimates` and
`NumericalBounds`. `Interfaces/ScalarConsistency.lean` proves that the scalar inequalities can
hold together. The inequalities on the whole quadrant (`InequalityCertificates` and the links)
are not hypotheses: `Stability/FarFieldGlue.lean` derives them from the fields of the box and of
the far field.

## What stays open

No inequality of this module is proved for a profile. The sharp Hölder constants of Part I,
Section 3 are not among the hypotheses; the papers use them to prove Part II, Lemma 2.3, which is
the hypothesis `VelocityCertificates`.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set
open scoped ENNReal Topology Asymptotics

set_option linter.missingDocs true

/-! ### Scalar inequalities -/

/-- The budgets of the scalar inequalities: the bounds `Γ_k` and `N_k` of the linear and
nonlinear parts of the four strain ODEs (Part I, Appendix D, (D.17) and the `c_ω(ω)` inequality,
in the order `c_ω(ω₁ χ_ode)`, `c_ω(η₁ χ_ode)`, `c_ω(η₁)`, `c_ω(ω)`), the bound `N_ode` of the
finite-rank part of the last one, and the coefficients `γ_k` of the bounds `|a_{nl,k}| < γ_k E_*`
of the two nonlinear modes (5.83). Like the tables of `StabilityTables`, these numbers enter the
inequalities as numbers; that they dominate the corresponding integrals of Part I, Section 5.6 is
the hypothesis `StrainBounds` of the numerical bounds. The linear conditions (5.73a), which guide
the choice of `μ₅₁` and `μ₅₂` with the unprinted constants `μ₅₁,₁`, `μ₅₂,₁` of (5.72), are not
among the hypotheses: Appendix D.1 does not list them, and the proof does not use them. -/
structure ScalarBudget where
  /-- The linear bounds `Γ_k`. -/
  strainLinear : Fin 4 → ℝ
  /-- The nonlinear bounds `N_k`. -/
  strainNonlinear : Fin 4 → ℝ
  /-- The finite-rank bound `N_{Ŵ₂,ode}`. -/
  strainFiniteRank : ℝ
  /-- The coefficients `γ_k` of the two nonlinear modes in units of `E_*`: the bounds
  `|a_{nl,k}(W)| < γ_k E_*` under `E₄ < E_*`, the second for the combined mode of Part I,
  Appendix C.2.1. The bootstrap bound (5.83) of Part I, and (6.91), prints `γ = (5 μ₆, 10 μ₆)`;
  the estimate (5.84) gives the smaller `γ = (400 E_*, 800 E_*)`, which is what (5.89) then
  takes for the nonlinear modes. The analysis holds for every choice that meets the hypotheses;
  the numbers enter only through the conditions `ScalarInequalities.nonlinearMode_omega`,
  `nonlinearMode_theta` and `γ_k ≤ c_{nl,k}` for the coefficient budgets of the space-time family
  (`NumericalBounds.coefficient_ge`). -/
  nonlinearMode : Fin 2 → ℝ

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The strain `u_x(ε̄)(0) = c_ω(ε̄)` of the velocity of the Poisson error, Part I (D.11). -/
def poissonStrain : ℝ :=
  strainAtOrigin P.poissonError

end FrozenProfile

/-- **The numbers of a profile that the scalar inequalities compare**: the rates `c̄_l`, `c̄_ω` and
`c̄_ω^N`, the mixed derivatives `ω̄_xy(0)` and `θ̄_xxy(0)` of the profile at the origin, and the
jets `∂_xy F̄₁(0)`, `∂_xy F̄₂(0)` of its residual. The scalar inequalities see the
profile through these seven numbers only, so they can be checked, and shown to be consistent,
without a profile (`exists_scalarInequalities`). -/
structure ScalarData where
  /-- The spatial rate `c̄_l`. -/
  spatialRate : ℝ
  /-- The vorticity rate `c̄_ω` with the exact velocity. -/
  vorticityRate : ℝ
  /-- The vorticity rate `c̄_ω^N` with the numerical velocity. -/
  numericalVorticityRate : ℝ
  /-- The mixed derivative `ω̄_xy(0)` of the profile vorticity. -/
  vorticityMixed : ℝ
  /-- The mixed derivative `θ̄_xxy(0) = η̄_xy(0)` of the profile temperature. -/
  etaMixed : ℝ
  /-- The jet `∂_xy F̄₁(0)` of the vorticity residual. -/
  residualOmega : ℝ
  /-- The jet `∂_xy F̄₂(0)` of the residual of `η = θ_x`. -/
  residualEta : ℝ

/-- **The scalar inequalities** of Part I, Appendix D.1, for the seven numbers `n` of a profile,
the stability rate `λ`, the strain damping `λ̄_{c_ω}` and `E_* = energyThreshold`. The scales are
`scalarScale = (μ₅₁, μ₅₂, μ₆, μ₆₂, μ₇, μ₈)`. Every field is an inequality between finitely many
numbers. -/
structure ScalarInequalities (n : ScalarData) (rate strainDamping : ℝ) (b : ScalarBudget) :
    Prop where
  /-- The stability rate `λ` is positive. It is the common margin `λ E_*` of the final inequalities
  of Part I, (D.4), (D.6), (D.10), (D.16) and (D.17), which hold for some `λ > 0`. The paper prints
  no value of `λ`. -/
  rate_pos : 0 < rate
  /-- The rate `c̄_ω` of the profile stays negative after adding the bound `100 E_*` of the
  perturbation of `c_ω`: `c̄_ω + 100 E_* < 0`. This makes the physical blowup time finite, Part I,
  Theorem 4 and (5.124). The paper prints `c̄_ω ≈ -1.02942517`, Part I (2.14). -/
  vorticityRate_add_lt : n.vorticityRate + 100 * (energyThreshold : ℝ) < 0
  /-- In the ODE for the Taylor coefficient `ω_xy(0)`, Part I (5.80), the damping exceeds the
  forcing by the margin `λ E_*`: `(2 c̄_l - c̄_ω) E_* - μ₈⁻¹((μ₇ + μ₆ |ω̄_xy(0)|) E_* + μ₆ μ₈ E_*² +
  |∂_xy F̄₁(0)|) > λ E_*`. Part I, Appendix D.1.3, unnumbered display after (D.17), first line. The
  paper prints `c̄_l ≈ 3.00649798` and `c̄_ω ≈ -1.02942517`, (2.14). -/
  taylor_omega : rate * energyThreshold <
    (2 * n.spatialRate - n.vorticityRate) * energyThreshold -
      ((scalarScale 4 + scalarScale 2 * |n.vorticityMixed|) * energyThreshold +
        scalarScale 2 * scalarScale 5 * (energyThreshold : ℝ) ^ 2 +
        |n.residualOmega|) / scalarScale 5
  /-- In the ODE for the Taylor coefficient `θ_xxy(0)`, Part I (5.80), the damping exceeds the
  forcing by the margin `λ E_*`: `(3 c̄_l / 2 - c̄_ω) E_* - μ₇⁻¹(μ₆ |θ̄_xxy(0)| E_* + μ₆ μ₇ E_*² +
  |∂_xy F̄₂(0)|) > λ E_*`. Part I, Appendix D.1.3, unnumbered display after (D.17), second line. -/
  taylor_theta : rate * energyThreshold <
    (3 * n.spatialRate / 2 - n.vorticityRate) * energyThreshold -
      (scalarScale 2 * |n.etaMixed| * energyThreshold +
        scalarScale 2 * scalarScale 4 * (energyThreshold : ℝ) ^ 2 +
        |n.residualEta|) / scalarScale 4
  /-- The coefficient `a_{nl,1} = c_ω ω_xy(0) + ∂_xy F̄₁(0)` of the first nonlinear mode is below
  `γ₀ E_*` under `E₄ ≤ E_*`: since `|c_ω| ≤ μ₆ E_*` and `|ω_xy(0)| ≤ μ₈ E_*`, it suffices that
  `μ₈ μ₆ E_*² + |∂_xy F̄₁(0)| < γ₀ E_*`, the middle term of Part I (5.84), first line, with the
  free `γ₀` of the budget. Part I (5.84) bounds the middle term by `400 E_*²`; this is the row for
  `γ₀ = 400 E_*` (`nonlinearModes_iff_printed`), and it gives the row for every `γ₀ ≥ 400 E_*`,
  the `5 μ₆` of (5.83) included (`nonlinearModes_of_printed`). The coefficient `γ₀` enters (D.18)
  through the coefficient budgets of the modes. -/
  nonlinearMode_omega : scalarScale 5 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
    |n.residualOmega| < b.nonlinearMode 0 * energyThreshold
  /-- The coefficient `a_{nl,2} = c_ω η_xy(0) + ∂_xy F̄₂(0)` of the combined nonlinear mode is below
  `γ₁ E_*` under `E₄ ≤ E_*`, with `|η_xy(0)| = |θ_xxy(0)| ≤ μ₇ E_*`:
  `μ₇ μ₆ E_*² + |∂_xy F̄₂(0)| < γ₁ E_*`, the middle term of Part I (5.84), second line, with the
  free `γ₁` of the budget; (5.84) bounds the middle term by `800 E_*²`, which is the row for
  `γ₁ = 800 E_*` and gives it for every `γ₁ ≥ 800 E_*`, the `10 μ₆` of (5.83) included
  (`nonlinearModes_iff_printed`, `nonlinearModes_of_printed`). -/
  nonlinearMode_theta : scalarScale 4 * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
    |n.residualEta| < b.nonlinearMode 1 * energyThreshold
  /-- In the ODE for `c_ω(ω₁ χ_ode)` the damping exceeds the forcing by the margin `λ E_*`:
  `-c̄_ω^N E_* - μ₅₁⁻¹(Γ₀ + N₀ + μ₅₂ E_*) > λ E_*`, where `Γ₀` and `N₀` are the budgets of the
  linear part `(4/π) |⟨Γ_{1,M}, χ_ode f_*⟩|` and of the nonlinear part `N(c_ω(ω₁ χ_ode))`. Part I
  (D.17), first line. -/
  strain_omega_cutoff : rate * energyThreshold < -n.numericalVorticityRate * energyThreshold -
    (b.strainLinear 0 + b.strainNonlinear 0 + scalarScale 1 * energyThreshold) / scalarScale 0
  /-- In the ODE for `c_ω(η₁ χ_ode)` the damping exceeds the forcing by the margin `λ E_*`:
  `-2 c̄_ω^N E_* - μ₅₂⁻¹(Γ₁ + N₁) > λ E_*`, where `Γ₁` and `N₁` are the budgets of
  `(4/π) |⟨Γ_{2,M}, χ_ode f_*⟩|` and of `N(c_ω(η₁ χ_ode))`. Part I (D.17), second line. -/
  strain_eta_cutoff : rate * energyThreshold < -2 * n.numericalVorticityRate * energyThreshold -
    (b.strainLinear 1 + b.strainNonlinear 1) / scalarScale 1
  /-- In the ODE for `c_ω(η₁)` the damping exceeds the forcing by the margin `λ E_*`:
  `-2 c̄_ω^N E_* - μ₆₂⁻¹(Γ₂ + N₂) > λ E_*`, where `Γ₂` and `N₂` are the budgets of
  `(4/π) |⟨Γ_{2,M}, f_*⟩|` and of `N(c_ω(η₁))`. Part I (D.17), third line. -/
  strain_eta : rate * energyThreshold < -2 * n.numericalVorticityRate * energyThreshold -
    (b.strainLinear 2 + b.strainNonlinear 2) / scalarScale 3
  /-- In the ODE for `c_ω(ω)`, Part I (5.79), the damping `-λ̄_{c_ω}` exceeds the forcing by the
  margin `λ E_*`: `-λ̄_{c_ω} E_* - μ₆⁻¹(Γ₃ + N₃ + μ₆₂ E_* + N_{Ŵ₂,ode}) > λ E_*`, where `Γ₃`, `N₃`
  and `N_{Ŵ₂,ode}` are the budgets of `(4/π) |⟨Γ_{1,M}, f_*⟩|`, of `N(c_ω(ω₁))` and of the
  contribution of the modes. Part I, Appendix D.1.3, unnumbered display after (D.17). -/
  strain_omega : rate * energyThreshold < -strainDamping * energyThreshold -
    (b.strainLinear 3 + b.strainNonlinear 3 + scalarScale 3 * energyThreshold +
      b.strainFiniteRank) / scalarScale 2

/-- The seven numbers of the profile `P` that the scalar inequalities compare. -/
@[reducible] def FrozenProfile.scalarData (P : FrozenProfile) : ScalarData where
  spatialRate := P.spatialRate
  vorticityRate := P.vorticityRate
  numericalVorticityRate := P.numericalVorticityRate
  vorticityMixed := mixedDerivAtOrigin P.vorticity
  etaMixed := mixedDerivAtOrigin P.state.eta
  residualOmega := mixedDerivAtOrigin P.residual.omega
  residualEta := mixedDerivAtOrigin P.residual.eta

/-- The scalar inequalities of Part I, Appendix D.1 for the profile `P`: `ScalarInequalities` for
its seven numbers `P.scalarData`. -/
abbrev ScalarCertificates (P : FrozenProfile) (rate strainDamping : ℝ) (b : ScalarBudget) : Prop :=
  ScalarInequalities P.scalarData rate strainDamping b

/-! ### Residual of the profile -/

/-- The budget functions of the residual certificates. -/
structure ResidualBudget where
  /-- Bounds of `|F̄_loc,i φᵢ|`. -/
  decay : Fin 3 → ℝ^2 → ℝ
  /-- Bounds of `|F̄_loc,i φ_{g,i}|`. -/
  grow : Fin 3 → ℝ^2 → ℝ
  /-- Bound of `|F̄_loc,1 φ₄|`. -/
  axis : ℝ^2 → ℝ
  /-- Bound of `‖ε̄₁ φ_elli‖_{L^∞(ℝ²₊₊)}`. -/
  poissonNorm : ℝ

/-- Keep the axis and elliptic prices, and evaluate the two ordinary weighted residuals at the
observation point, without independently rounding either weight. -/
def ResidualBudget.ofFrozen (P : FrozenProfile) (A : VelocityApproximation)
    (axis : ℝ^2 → ℝ) (poissonNorm : ℝ) : ResidualBudget where
  decay i x := |(P.localResidual A).component i x| * decayWeight i x
  grow i x := |(P.localResidual A).component i x| * growWeight i x
  axis := axis
  poissonNorm := poissonNorm

/-- The two residual checks not given by evaluating ordinary weights on the fixed profile. -/
structure FrozenResidualChecks (P : FrozenProfile) (A : VelocityApproximation)
    (b : ResidualBudget) : Prop where
  /-- Undivided frozen vorticity row of (D.5). The exterior price must cover the weighted
  first component at the same radius and in the same subtraction as the other charges. -/
  axis : ∀ x ∈ quadrant,
    |(P.localResidual A).omega x| * holderWeight 0 x ≤ b.axis x * √(x 0)
  /-- The weighted sup norm of `ε̄₁` over the quadrant is within the budget: `‖ε̄₁ φ_elli‖ ≤ b`. Its
  finiteness makes the velocity estimates of Part II, Lemma 2.3 with the weight `φ_elli` applicable
  to `ε̄₁`, Part I, Section 5.8. -/
  poissonNorm : weightedNorm P.poissonErrorRemainder ellipticWeight ≤ ENNReal.ofReal b.poissonNorm

/-- The weighted bounds of the local residual `F̄_loc,i` of Part I (5.101) (Part II, Appendix C.4)
and of the Poisson error `ε̄₁` (Part II (C.19)-(C.21)), with the velocity approximation `A`. The
axis weight `φ₄` concerns the vorticity component only. -/
structure ResidualCertificates (P : FrozenProfile) (A : VelocityApproximation)
    (b : ResidualBudget) : Prop where
  /-- The undivided axis comparison and the Poisson norm of the frozen profile. -/
  toFrozenResidualChecks : FrozenResidualChecks P A b
  /-- At every point of the quadrant the local residual times the decaying weight is within the
  table: `|F̄_loc,i φᵢ| ≤ bᵢ`. The residual `F̄_loc,i` is that of Part I (5.101), and the bound
  enters the nonlinear terms of (D.3). -/
  decay : ∀ i, ∀ x ∈ quadrant,
    |(P.localResidual A).component i x| * decayWeight i x ≤ b.decay i x
  /-- At every point of the quadrant the local residual times the growing weight is within the
  table: `|F̄_loc,i φ_{g,i}| ≤ bᵢ`. It enters the nonlinear terms of Part I (D.9), where the paper
  writes it as `(φ_{g,i}/φᵢ) |F̄_loc,i φᵢ|`. -/
  grow : ∀ i, ∀ x ∈ quadrant,
    |(P.localResidual A).component i x| * growWeight i x ≤ b.grow i x

/-- Dividing the undivided frozen row by the positive horizontal square root recovers exactly
the axis-weighted inequality used by both bootstrap arguments, at the very same price. -/
theorem axisWeight_le_iff {value price : ℝ} {x : ℝ^2} (hx : x ∈ quadrant) :
    value * axisWeight x ≤ price ↔ value * holderWeight 0 x ≤ price * √(x 0) := by
  have hpos : 0 < x 0 := hx.1
  rw [axisWeight, abs_of_pos hpos, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow,
    ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.2 hpos)]

section

variable {P : FrozenProfile} {A : VelocityApproximation} {b : ResidualBudget}
  (self : ResidualCertificates P A b)

@[inherit_doc FrozenResidualChecks.poissonNorm]
abbrev ResidualCertificates.poissonNorm :=
  self.toFrozenResidualChecks.poissonNorm

include self in
/-- The undivided frozen vorticity row gives the axis-weighted bound at the same price. -/
theorem ResidualCertificates.axis (x : ℝ^2) (hx : x ∈ quadrant) :
    |(P.localResidual A).omega x| * axisWeight x ≤ b.axis x :=
  (axisWeight_le_iff hx).2 (self.toFrozenResidualChecks.axis x hx)

end

/-! ### Velocity remainders -/

namespace VelocityComponent

/-- The sup weight `ρ_f` of Part II, Lemma 2.3: `ρ₁₀` for `u, v` and `ψ₁` for the gradient. -/
def supWeight : VelocityComponent → ℝ^2 → ℝ
  | .u => velocityWeight
  | .v => velocityWeight
  | _ => holderWeight 0

/-- The Hölder weight `ψ_f` of Part II, Lemma 2.3: `ψ_u` for `u, v` and `ψ₁` for the gradient. -/
def seminormWeight : VelocityComponent → ℝ^2 → ℝ
  | .u => velocityHolderWeight
  | .v => velocityHolderWeight
  | _ => holderWeight 0

/-- The switch `s_f` of Part II, Lemma 2.3: `0` for `u, v` and `1` for the gradient. -/
def holderSwitch : VelocityComponent → ℝ≥0∞
  | .u => 0
  | .v => 0
  | _ => 1

end VelocityComponent

/-- The weights `φ ∈ {φ₁, φ_{g,1}, φ_elli}` of the vorticity norms in Part II, Lemma 2.3. -/
def velocityNormWeight : Fin 3 → ℝ^2 → ℝ :=
  ![decayWeight 0, growWeight 0, ellipticWeight]

/-- The control `max(‖ω φ‖, s_f max_j γ_j [ω ψ₁]_{C^{1/2}_{x_j}(D)})` of Part II, Lemma 2.3, with
the sup norm over `D₀` and the Hölder seminorms over `D₁`. -/
def velocityControl (γ : Fin 2 → ℝ) (s : ℝ≥0∞) (φ ω : ℝ^2 → ℝ) (D₀ D₁ : Set (ℝ^2)) : ℝ≥0∞ :=
  max (supNormOn D₀ (fun x ↦ ω x * φ x))
    (s * ⨆ j : Fin 2, ENNReal.ofReal (γ j) *
      HolderSpace.directionalSeminorm j (1 / 2) D₁ (fun x ↦ ω x * holderWeight 0 x))

/-- The budgets of the velocity certificates: the parameters `γ`, the tables `C_{f,∞}(x, φ)` and
`C_{f,i}(x, z, φ)` of Part II, Lemma 2.3, and for the
localized form the regions `D_j(x)`, `D_S(x)` (and `D_j(x, z)`, `D_S(x, z)` for the Hölder bound)
with their tables, and the bounds of the individual functionals. -/
structure VelocityBudget (A : VelocityApproximation) where
  /-- The parameters `γ₁, γ₂ > 0`. -/
  gamma : Fin 2 → ℝ
  /-- The constants `cᵢ` of the bounds `|aᵢ(ω)| ≤ cᵢ E₃(ω, 0, 0)` of the functionals, Part I
  (4.65) and (5.66). -/
  functional : Fin A.rank → ℝ
  /-- The table `C_{f,∞}(x, φ)`. -/
  sup : VelocityComponent → Fin 3 → ℝ^2 → ℝ
  /-- The table `C_{f,i}(x, z, φ)`. -/
  holder : VelocityComponent → Fin 3 → Fin 2 → ℝ^2 → ℝ^2 → ℝ
  /-- The number of regions of the localized estimates. -/
  regions : ℕ
  /-- The regions `D_j(x)` of the localized sup estimate. -/
  region : Fin regions → ℝ^2 → Set (ℝ^2)
  /-- The region `D_S(x)` of the Hölder part of the localized sup estimate. -/
  singularRegion : ℝ^2 → Set (ℝ^2)
  /-- The tables `C_{f,∞,j}(x)`. -/
  localSup : VelocityComponent → Fin regions → ℝ^2 → ℝ
  /-- The table `C_{f,∞,S}(x)`. -/
  localSupSingular : VelocityComponent → ℝ^2 → ℝ
  /-- The regions `D_j(x, z)` of the localized Hölder estimate. -/
  holderRegion : Fin regions → ℝ^2 → ℝ^2 → Set (ℝ^2)
  /-- The region `D_S(x, z)` of the localized Hölder estimate. -/
  holderSingularRegion : ℝ^2 → ℝ^2 → Set (ℝ^2)
  /-- The tables `C_{f,i,j}(x, z)`. -/
  localHolder : VelocityComponent → Fin 2 → Fin regions → ℝ^2 → ℝ^2 → ℝ
  /-- The tables `C_{f,i,S}(x, z)`. -/
  localHolderSingular : VelocityComponent → Fin 2 → ℝ^2 → ℝ^2 → ℝ

/-- Directional parameters for a global sup table. Only the growing-weight row changes the
normalization of its directional control; the localized and Hölder tables retain `gamma`. -/
def VelocityBudget.supGamma {A : VelocityApproximation} (b : VelocityBudget A) (k : Fin 3) :
    Fin 2 → ℝ := if k = 1 then fun j ↦ b.gamma j / growingDirectionDivisor else b.gamma

/-- **The velocity remainder bounds** of Part II, Lemma 2.3, with their constants, for the remainder
`f_A = f̃ - f̂` of the velocity approximation `A`: the kernels of the functionals, and the weighted
sup and directional Hölder bounds of the remainder in the global and the localized norms, for every
vorticity `ω` odd in `x₁` with half-plane stream function `ψ` and finite control. Directional means
`x_{3-i} = z_{3-i}`. Each field is a bound for every vorticity of a class with a computed table.
The kernels carry the factor `1/π` of Part I, which Part II, Section 4 drops. -/
structure VelocityCertificates (A : VelocityApproximation) (b : VelocityBudget A) : Prop where
  /-- Each functional of the velocity approximation is the integral of the vorticity against its
  kernel over the quadrant, `aᵢ(ω) = ∫_{ℝ²₊₊} ω pᵢ`, for every `ω` odd in `x₁` of finite energy.
  The functionals of Part I, Section 4.3 (`u_x(ω)(0)`, `K₀₀(ω)` of (4.26), `f̂_NS(ω)(xᵢ, 0)` of
  (4.32) and `Iᵢ(ω)` of (4.35)) have this form, the kernels symmetrized by the oddness;
  `FiniteRankData.Spec.modes` asks the kernels to be those (`VelocityModeParameters.kernel`). -/
  functional_eq : ∀ (i : Fin A.rank) (ω : ℝ^2 → ℝ), IsTangentiallyOdd ω →
    energy₃ ⟨ω, 0, 0⟩ < ⊤ → A.functional i ω = ∫ y in quadrant, ω y * A.kernel i y
  /-- The constants of the functionals bound the computed integrals of Part I (5.66),
  `∫_{ℝ²₊₊} φ_{M,1}⁻¹ |pᵢ| ≤ cᵢ`. With the pointwise control (5.65) they give
  `|aᵢ(ω)| ≤ cᵢ E₃(ω, 0, 0)` (`VelocityCertificates.functional_le`). -/
  kernel_le : ∀ i : Fin A.rank,
    ∫⁻ y in quadrant, ENNReal.ofReal (|A.kernel i y| / functionalWeight y) ≤
      ENNReal.ofReal (b.functional i)
  /-- The weighted sup bound of the remainder `f_A = f̃ - f̂`, for every `ω` odd in `x₁` with finite
  control and every weight `φ` among `φ₁`, `φ_{g,1}`, `φ_elli`:
  `|ρ_f f_A(x)| ≤ C_{f,∞}(x, φ) max(‖ω φ‖, s_f max_j γ_j [ω ψ₁]_{C^{1/2}_{x_j}(ℝ²₊)})`. Part II
  (2.19), first line, with the directional parameters `b.supGamma k` of this sup table. -/
  sup : ∀ (f : VelocityComponent) (k : Fin 3) (ω ψ : ℝ^2 → ℝ),
    IsTangentiallyOdd ω → IsHalfPlaneStream ω ψ →
    velocityControl (b.supGamma k) f.holderSwitch (velocityNormWeight k) ω quadrant
      upperHalfPlane < ⊤ →
    ∀ x ∈ quadrant, ENNReal.ofReal |f.supWeight x * A.remainder ω ψ f x| ≤
      ENNReal.ofReal (b.sup f k x) *
        velocityControl (b.supGamma k) f.holderSwitch (velocityNormWeight k) ω quadrant
          upperHalfPlane
  /-- The weighted directional Hölder bound of the remainder, for every `ω` odd in `x₁` with finite
  control and every pair of the quadrant with `x_{3-i} = z_{3-i}`:
  `|δ(ψ_f f_A, x, z)| / |x - z|^{1/2} ≤ C_{f,i}(x, z, φ) max(…)`, with the control of `sup`. Part II
  (2.19), second line. -/
  holder : ∀ (f : VelocityComponent) (k : Fin 3) (i : Fin 2) (ω ψ : ℝ^2 → ℝ),
    IsTangentiallyOdd ω → IsHalfPlaneStream ω ψ →
    velocityControl b.gamma f.holderSwitch (velocityNormWeight k) ω quadrant upperHalfPlane < ⊤ →
    ∀ x ∈ quadrant, ∀ z ∈ quadrant, x i.rev = z i.rev → x ≠ z →
      ENNReal.ofReal (|f.seminormWeight x * A.remainder ω ψ f x -
          f.seminormWeight z * A.remainder ω ψ f z| / ‖x - z‖ ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (b.holder f k i x z) *
          velocityControl b.gamma f.holderSwitch (velocityNormWeight k) ω quadrant upperHalfPlane
  /-- The localized sup bound for finite `E₃` with weight `φ_elli`, using the sup norms
  `‖ω φ_elli‖_{L^∞(D_j(x))}` over the regions, each with its table, plus the Hölder seminorms over
  the singular region `D_S(x)`. Part II, Lemma 2.3, localized form, first line, and Section 4.7. -/
  localSup : ∀ (f : VelocityComponent) (ω ψ : ℝ^2 → ℝ),
    IsTangentiallyOdd ω → IsHalfPlaneStream ω ψ → energy₃ ⟨ω, 0, 0⟩ < ⊤ →
    velocityControl b.gamma f.holderSwitch ellipticWeight ω quadrant upperHalfPlane < ⊤ →
    ∀ x ∈ quadrant, ENNReal.ofReal |f.supWeight x * A.remainder ω ψ f x| ≤
      ∑ j, ENNReal.ofReal (b.localSup f j x) *
          supNormOn (b.region j x) (fun y ↦ ω y * ellipticWeight y) +
        ENNReal.ofReal (b.localSupSingular f x) *
          velocityControl b.gamma f.holderSwitch 0 ω ∅ (b.singularRegion x)
  /-- The localized Hölder bound for finite `E₃` with weight `φ_elli`, using the sup norms over
  `D_j(x, z)` and the Hölder seminorms over the singular region `D_S(x, z)`. Part II, Lemma 2.3,
  localized form, second line, and Section 4.7. -/
  localHolder : ∀ (f : VelocityComponent) (i : Fin 2) (ω ψ : ℝ^2 → ℝ),
    IsTangentiallyOdd ω → IsHalfPlaneStream ω ψ → energy₃ ⟨ω, 0, 0⟩ < ⊤ →
    velocityControl b.gamma f.holderSwitch ellipticWeight ω quadrant upperHalfPlane < ⊤ →
    ∀ x ∈ quadrant, ∀ z ∈ quadrant, x i.rev = z i.rev → x ≠ z →
      ENNReal.ofReal (|f.seminormWeight x * A.remainder ω ψ f x -
          f.seminormWeight z * A.remainder ω ψ f z| / ‖x - z‖ ^ (1 / 2 : ℝ)) ≤
        ∑ j, ENNReal.ofReal (b.localHolder f i j x z) *
            supNormOn (b.holderRegion j x z) (fun y ↦ ω y * ellipticWeight y) +
          ENNReal.ofReal (b.localHolderSingular f i x z) *
            velocityControl b.gamma f.holderSwitch 0 ω ∅ (b.holderSingularRegion x z)

/-! ### Approximate space-time solutions -/

/-- The three norms of the residual operator: `‖f φ_j‖`, `‖f φ_{g,j}‖` and `[f ψ_j]_{g_j}`. -/
def modeNorm (n j : Fin 3) (f : ℝ^2 → ℝ) : ℝ≥0∞ :=
  ![weightedNorm f (decayWeight j), weightedNorm f (growWeight j), weightedHolder j f] n

namespace FiniteRankData

variable (D : FiniteRankData)

/-- The stream function of the vorticity component of `F̂_m(t)`. -/
def solutionStream (m : D.Mode) (t : ℝ) : ℝ^2 → ℝ :=
  (if t < D.stoppingTime m then D.rawStream m t else 0) + D.tailStream m t

/-- The left limit `F̂_m(T_m⁻)` at the stopping time, pointwise. -/
def leftLimit (m : D.Mode) : PerturbationState where
  omega x := Filter.limUnder (nhdsWithin (D.stoppingTime m) (Iio (D.stoppingTime m)))
    (fun t ↦ (D.solution m t).omega x)
  eta x := Filter.limUnder (nhdsWithin (D.stoppingTime m) (Iio (D.stoppingTime m)))
    (fun t ↦ (D.solution m t).eta x)
  xi x := Filter.limUnder (nhdsWithin (D.stoppingTime m) (Iio (D.stoppingTime m)))
    (fun t ↦ (D.solution m t).xi x)

/-- The jump `J_m = F̂_m(T_m) - F̂_m(T_m⁻)` at the stopping time; the residual operator of Part I
(4.20) and Part II (3.35)-(3.36) contains the atom `J_m δ_{T_m}`. -/
def jump (m : D.Mode) : PerturbationState :=
  D.solution m (D.stoppingTime m) - D.leftLimit m

end FiniteRankData

/-- The budgets of the space-time certificates, per mode `m`, norm `n` (`modeNorm`) and component
`j`: the initial mismatch, the time integral of the residual, the
time integrals of the pointwise derivatives up to order two and of the first derivatives in the
coordinate directions, the support size, the strain
functionals of the vorticity components used by (D.17), and the bounds `c_m` of the coefficients
that the analysis proves (Part I (5.89)). -/
structure SpaceTimeBudget (D : FiniteRankData) where
  /-- Bounds of the initial mismatch `F̂_m(0) - F̄_m`. -/
  initial : D.Mode → Fin 3 → Fin 3 → ℝ
  /-- Bounds of `∫₀^∞ |∇ᵏ F̂_{m,j}(t, x)| dt`, `k ≤ 2`: the orders that the analysis applies,
  `Ŵ₂` in (D.3) and (D.18), and `∇Ŵ₂`, `∇²Ŵ₂` on the segments between the points of the Hölder
  pairs (`NonlinearTableCertificates.derivativeMax_ge`). Part I (5.90) states the bound for
  `k + ℓ ≤ 5`. -/
  derivative : D.Mode → Fin 3 → Fin 3 → ℝ^2 → ℝ
  /-- Bounds of `∫₀^∞ |∂ₗF̂_{m,j}(t, x)| dt`, the first derivatives in the coordinate
  directions. -/
  partialDerivative : D.Mode → Fin 3 → Fin 2 → ℝ^2 → ℝ
  /-- The support size `L₂ < 10¹⁶`. -/
  support : ℝ
  /-- Bounds of `|c_ω(ω̂_m(0))|`. -/
  strainInitial : D.Mode → ℝ
  /-- Bounds of `|c_ω|` of the vorticity component of the jump. -/
  strainJump : D.Mode → ℝ
  /-- Bounds of `∫₀^∞ |∂_t c_ω(ω̂_m) - λ̄ c_ω(ω̂_m)| dt`. -/
  strainDefect : D.Mode → ℝ
  /-- The bounds `c_m` of the coefficients of the modes, `|a_m| ≤ c_m E_*`, Part I (5.89). -/
  coefficient : D.Mode → ℝ

/-- **The structure of the approximate space-time solutions**, Part I (4.22) and Part II, Sections
3.4 and 3.5: their vanishing orders at the origin, their symmetry, their regularity and support,
and the form of their dependence on time. These are qualitative properties of the constructed
functions, not inequalities; the one number among them is the bound of the support size. That
their stream functions are half-plane stream functions follows from the separated representation
(`FiniteRankData.SeparatedSolution.isHalfPlaneStream_solution`). The symmetry and the quadratic
vanishing of `F̂_m(t)`, (4.22a), follow from the parity of the computed parts by the corrections
(3.13) and (3.34) (`SpaceTimeSpec.odd`, `SpaceTimeSpec.even`, `SpaceTimeSpec.vanishes` in
`FiniteRank/Corrections.lean`), and so do its jets at time zero from the amplitudes then
(`SpaceTimeCertificates.originJet_solution_zero`) and its jet equations from the equations (3.21)
of the amplitudes (`FiniteRankData.SeparatedSolution.exists_jetKernelDeriv_eq`). -/
structure SpaceTimeSpec (P : FrozenProfile) (D : FiniteRankData) (b : SpaceTimeBudget D) :
    Prop where
  /-- The computed numerical part of each mode has the symmetry of the perturbation before the
  stopping time: its components `ω` and `η` are odd in `x₁`, and `ξ` is even in `x₁` and vanishes
  on the vertical axis. With the parity of the correctors this gives the symmetry of `F̂_m(t)` of
  Part I (4.22a) (`SpaceTimeSpec.odd`, `SpaceTimeSpec.even`). -/
  computedRaw_parity : ∀ m t, 0 ≤ t → t < D.stoppingTime m →
    IsTangentiallyOdd (D.computedRaw m t).omega ∧ IsTangentiallyOdd (D.computedRaw m t).eta ∧
      IsTangentiallyEven (D.computedRaw m t).xi ∧
      ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → (D.computedRaw m t).xi x = 0
  /-- The forcing `F_m` of the jet equations (3.21) of the amplitudes, the jets of the residual of
  the numerical part (`FiniteRankData.amplitudeForcing`, (3.22)), is integrable on `[0, T_m]` and
  continuous at every time of `(0, T_m)` outside a countable set. The numerical part is a piecewise
  cubic interpolant in time (Part II, Section 3.4), and Part II, Section 3.5 notes that `Ŵ^{(1)}`
  and `F` are cubic in time; the countable set is that of the knots. -/
  forcing_regular : ∃ S : Set ℝ, S.Countable ∧ ∀ m,
    IntervalIntegrable (D.amplitudeForcing P m) MeasureTheory.volume 0 (D.stoppingTime m) ∧
      ∀ t, 0 < t → t < D.stoppingTime m → t ∉ S → ContinuousAt (D.amplitudeForcing P m) t
  /-- At every time `t ≥ 0` the amplitudes of the second correction are given by Duhamel's formula
  of Part II (3.33) (`FiniteRankData.duhamelAmplitude`), with the initial amplitudes
  `a_m(0) = D²F̄_m(0) - D²F̂_m^{(1)}(0)` of Part II, Section 3.5, after (3.36). So they solve the
  equations (3.21), `ȧ_m = M a_m - F_m`, at every positive time other than the stopping time and
  the knots (`SpaceTimeSpec.amplitude_deriv`), they are continuous at every positive time other
  than the stopping time (`SpaceTimeSpec.continuousAt_amplitude`), where they jump by
  `D²Ŵ^{(1)}(T_m, 0)` (`SpaceTimeSpec.tendsto_amplitude_stoppingTime`), and at time zero they are
  the initial amplitudes (`SpaceTimeCertificates.amplitude_zero`). This gives `F̂_m(0)` the jets of
  `F̄_m` (`SpaceTimeCertificates.originJet_solution_zero`) and the jets of `F̂_m` the jet equations
  of the linearized operator (`FiniteRankData.SeparatedSolution.exists_jetKernelDeriv_eq`), the
  parts of Part I (4.22b) that the proof uses. -/
  amplitude_eq : ∀ m t, 0 ≤ t → D.amplitude m t = D.duhamelAmplitude P m t
  /-- Each component of `F̂_m(t)` is `C⁴` with a Lipschitz fourth derivative: `F̂_m(t) ∈ C^{4,1}`.
  Part I (4.22c). -/
  regular : ∀ m t j, 0 ≤ t → ContDiff ℝ 4 ((D.solution m t).component j) ∧
    ∃ K, LipschitzWith K (iteratedFDeriv ℝ 4 ((D.solution m t).component j))
  /-- The support size satisfies `L₂ < 10¹⁶`, and on the closed upper half-plane `F̂_m(t)` vanishes
  outside `[-L₂, L₂] × [0, L₂]`. Part I (4.22c), which prints `L₂ < 10¹⁶`. -/
  support : b.support < 10 ^ 16 ∧ ∀ m t j x, 0 ≤ t → 0 ≤ x 1 →
    (b.support < |x 0| ∨ b.support < x 1) → (D.solution m t).component j x = 0
  /-- At each point, `t ↦ F̂_m(t, x)` is the integral from zero of its time derivative plus the jump
  `F̂_m(T_m) - F̂_m(T_m⁻)` after the stopping time: the weak form of `∂_t F̂_m`. The cubic
  interpolants in time are only Lipschitz at the block boundaries (Part II, Section 3.4), so `F̂_m`
  need not be differentiable there. The jump is the atom at the stopping time in Part II
  (3.35)-(3.36). -/
  hasDerivWithJump : ∀ m j (x : ℝ^2), PDE.Analysis.Evolution.HasDerivWithJump
    (fun t ↦ (D.solution m t).component j x)
    (fun t ↦ deriv (fun s ↦ (D.solution m s).component j x) t) (D.stoppingTime m)
    ((D.jump m).component j x)
  /-- At each point, the residual `(∂_t - 𝓛) F̂_m(t, x)` is integrable in time on every `[0, T]`, so
  that the time integrals of the residual operator, Part I (4.20), are defined. -/
  integrableOn_evolutionResidual : ∀ m j (x : ℝ^2) T, MeasureTheory.IntegrableOn
    (fun t ↦ (P.evolutionResidual (D.solution m) (D.solutionStream m) t).component j x)
    (Icc 0 T)

/-- **The bounds of the approximate space-time solutions**, Part I (4.20), (5.86) to (5.90), (D.17),
(D.18) and Part II, Section 3: the positivity of the stopping times, and the budgets of the initial
mismatches, of the time-integrated residuals, of the derivatives and of the strain functionals.
At the stopping time the unweighted jump has superquadratic order at the origin. -/
structure SpaceTimeBounds (P : FrozenProfile) (D : FiniteRankData) (strainDamping : ℝ)
    (b : SpaceTimeBudget D) : Prop where
  /-- The stopping time `T_m` of the numerical part of each approximate solution is positive.
  Part II, Section 3.5, where the stopping times are at most `12`. -/
  stoppingTime_pos : ∀ m, 0 < D.stoppingTime m
  /-- The initial mismatch `F̂_m(0) - F̄_m` is within its budget in the three norms `‖· φ_j‖`,
  `‖· φ_{g,j}‖` and `[· ψ_j]_{g_j}` of each component. It is the first term of the residual
  operator, Part I (4.20) and Part II (3.36). -/
  initial_le : ∀ m n j,
    modeNorm n j ((D.solution m 0 - D.range P m).component j) ≤ ENNReal.ofReal (b.initial m n j)
  /-- Each unweighted component of the stopping jump has order strictly above two in the
  quadrant at the origin. Part II §3.6 bounds the cubic Taylor remainder on the first cell;
  no global jump norm is needed for the jet. The residual atom has its own joint budget. -/
  jump_le : ∀ m j, ∃ order : ℝ, 2 < order ∧
    (D.jump m).component j =O[𝓝[quadrant] 0] fun point ↦ ‖point‖ ^ order
  /-- At every point `x` of the quadrant, the time integral over `(0, ∞)` of the norm of the `k`-th
  derivative of each component of `F̂_m(t)` at `x` is within the table, for `k ≤ 2`. Part I (5.87)
  and (5.90), where the paper tracks the derivatives up to order five. -/
  derivative_le : ∀ m j (k : Fin 3), ∀ x ∈ quadrant,
    ∫⁻ t in Ioi 0, ‖iteratedFDeriv ℝ k ((D.solution m t).component j) x‖ₑ ≤
      ENNReal.ofReal (b.derivative m j k x)
  /-- The strain functionals of the modes are within their budgets: `|c_ω(ω̂_m(0))|`, `|c_ω|` of the
  vorticity component of the jump, and the time integral of `|∂_t c_ω(ω̂_m) - λ̄_{c_ω} c_ω(ω̂_m)|`.
  These are the three terms of the bound of `N_{Ŵ₂,ode}`, Part I, Appendix D.1.3, after (D.17), from
  the ODE (5.79). -/
  strain_le : ∀ m, |strainAtOrigin (D.solution m 0).omega| ≤ b.strainInitial m ∧
    |strainAtOrigin (D.jump m).omega| ≤ b.strainJump m ∧
    ∫⁻ t in Ioi 0, ‖deriv (fun s ↦ strainAtOrigin (D.solution m s).omega) t -
        strainDamping * strainAtOrigin (D.solution m t).omega‖ₑ ≤
      ENNReal.ofReal (b.strainDefect m)
  /-- The derivative budgets are nonnegative, so that their sums, Part I (5.89), bound the sums of
  the time integrals they bound. -/
  derivative_nonneg : ∀ m j k x, 0 ≤ b.derivative m j k x
  /-- At every point of the quadrant, the time integral of the size of each first coordinate
  derivative `∂ₗF̂_{m,j}(t, x)` is within a nonnegative table. Part I (5.90) bounds each `∂ₓᵏ∂ᵧˡŴ₂`
  separately. The directional budgets matter at the axis `x₁ = 0`, where the decaying weights grow
  like `|x₁|^{-1/2}`: the components of the modes are odd in `x₁` or vanish on the axis, so
  `∂ᵧF̂_{m,j}` vanishes there, while the full gradient of `ω̂_m` and `η̂_m` need not, and the table
  of `|∂ᵧŴ₂ⱼ|` multiplies `|Ṽ| φⱼ` in (D.3). Near the axis
  `|∂ᵧF̂_{m,j}(t, x₁, x₂)| ≤ x₁ sup_{0 ≤ u ≤ x₁} |∂ₓ∂ᵧF̂_{m,j}(t, u, x₂)|` gives budgets that vanish
  linearly there. -/
  partialDerivative_le : ∀ m j l, ∀ x ∈ quadrant,
    ∫⁻ t in Ioi 0, ‖(∂[l] ((D.solution m t).component j)) x‖ₑ ≤
        ENNReal.ofReal (b.partialDerivative m j l x) ∧ 0 ≤ b.partialDerivative m j l x
  /-- Order zero of (5.89)–(5.90) for (D.18): at every observation the joint absolute integral
  of the fixed responses is strictly below 100. No unknown history occurs. The sign test
  `FiniteRankData.orderZero_lt_iff` proves this is exactly the pointwise all-history criterion,
  not a strict bound on a supremum over time or space. -/
  orderZero_lt : (∀ m, 0 ≤ b.coefficient m) → ∀ t : ℝ, 0 ≤ t → ∀ j, ∀ x ∈ quadrant,
    ∑ m, b.coefficient m * (∫ s in 0..t, |(D.solution m s).component j x|) < 100

/-- The properties of the approximate space-time solutions `F̂_m` of Part I (4.22) and the
residual bounds of Part II, Section 3: the symmetry of the computed parts, the amplitudes of the
second correction at time zero and their equations (3.21), `C^{4,1}` regularity,
support in `[-L₂, L₂] × [0, L₂]`, half-plane stream functions, the integrated form of the time
derivative with the stopping jump and an integrable evolution residual, continuity with a left
limit at the stopping time, the local order of the jump, and residual and strain budgets with
the strain damping `λ̄_{c_ω}`, nonnegative budgets, and the bound (D.18). -/
structure SpaceTimeCertificates (P : FrozenProfile) (D : FiniteRankData) (strainDamping : ℝ)
    (b : SpaceTimeBudget D) : Prop
    extends SpaceTimeSpec P D b, SpaceTimeBounds P D strainDamping b

/-! ### Final inequalities -/

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The numerical transport field `c̄_l x + ū^N(x)` of the modified system (5.104). -/
def numericalTransport (x : ℝ^2) : ℝ^2 :=
  P.spatialRate • x + P.numericalVelocity x

/-- The numerical damping coefficient `d^num_{i,L}(ρ) = ρ⁻¹ (c̄_l x + ū^N)·∇ρ + cᵢ` of Part I
(5.106) and (5.104), with `c₁ = c̄_ω^N`, `c₂ = 2 c̄_ω^N - ū^N_x` and `c₃ = 2 c̄_ω^N + ū^N_x`. -/
def dampingCoefficient (i : Fin 3) (ρ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  PDE.advectiveDerivative P.numericalTransport ρ x / ρ x +
    ![P.numericalVorticityRate,
      2 * P.numericalVorticityRate - P.numericalVelocityDeriv 0 0 x,
      2 * P.numericalVorticityRate + P.numericalVelocityDeriv 0 0 x] i

/-- The right derivative of `log gᵢ(h(t))` along `h' = δ`, for `h ≠ 0`. With `a = |h₁|`,
`b = |h₂|` and `gᵢ = c / (√(a + q₁ b) + q₃ √(b + q₂ a))`, it is
`∂_a log gᵢ · a' + ∂_b log gᵢ · b'`, where `a' = sign(h₁) δ₁` if `h₁ ≠ 0` and `a' = |δ₁|` if
`h₁ = 0` (the right derivative of `|h₁(t)|`), and likewise for `b'`. -/
def holderGapRate (i : Fin 3) (h δ : ℝ^2) : ℝ :=
  let q₁ : ℝ := holderGapCoeff i 0
  let q₂ : ℝ := holderGapCoeff i 1
  let q₃ : ℝ := holderGapCoeff i 2
  let a := |h 0|
  let b := |h 1|
  let s₁ := Real.sqrt (a + q₁ * b)
  let s₂ := Real.sqrt (b + q₂ * a)
  let rate : Fin 2 → ℝ := fun j ↦
    if h j = 0 then abs (δ j) else if 0 < h j then δ j else -δ j
  let numerator :=
    (1 / (2 * s₁) + q₃ * q₂ / (2 * s₂)) * rate 0 + (q₁ / (2 * s₁) + q₃ / (2 * s₂)) * rate 1
  numerator / -(s₁ + q₃ * s₂)

/-- The linear two-point damping coefficient `d^num_{i,L}(ψᵢ)(p) + d_{gᵢ}(x, z)` of Part I,
Lemma 2.4 and (D.16), with the base point `p ∈ {x, z}` and
`d_{gᵢ}(x, z) = (b(x) - b(z))·∇gᵢ(x - z) / gᵢ(x - z)`, `b = c̄_l x + ū^N`, taken as the right
derivative `holderGapRate` where `gᵢ` is not differentiable. -/
def holderDampingCoefficient (i : Fin 3) (p x z : ℝ^2) : ℝ :=
  P.dampingCoefficient i (holderWeight i) p +
    holderGapRate i (x - z) (P.numericalTransport x - P.numericalTransport z)

end FrozenProfile

/-- The coefficients `κ_i(h, e)` of the modulus of the gap rate in the increment:
`((1/(2s₁) + q₃ q₂/(2s₂)) |e₁| + (q₁/(2s₁) + q₃/(2s₂)) |e₂|) / (s₁ + q₃ s₂)` with
`s₁ = √(|h₁| + q₁ |h₂|)`, `s₂ = √(|h₂| + q₂ |h₁|)` and `q = holderGapCoeff i`. It is
homogeneous of degree `-1` under positive scalings of `h` and linear in `|e|`. -/
def holderGapRateModulus (i : Fin 3) (h e : ℝ^2) : ℝ :=
  let q₁ : ℝ := holderGapCoeff i 0
  let q₂ : ℝ := holderGapCoeff i 1
  let q₃ : ℝ := holderGapCoeff i 2
  let s₁ := Real.sqrt (|h 0| + q₁ * |h 1|)
  let s₂ := Real.sqrt (|h 1| + q₂ * |h 0|)
  ((1 / (2 * s₁) + q₃ * q₂ / (2 * s₂)) * |e 0| + (q₁ / (2 * s₁) + q₃ / (2 * s₂)) * |e 1|) /
    (s₁ + q₃ * s₂)

/-- The coefficient tables of the final inequalities: for the decaying, growing and axis weights
and for the Hölder seminorms, an upper bound of the damping coefficient and the linear and
nonlinear tables `L`, `NF` of Part I (D.2)-(D.3), (D.5), (D.7), (D.9) and (D.12)-(D.15), with `E₄`
replaced by `E_*`. -/
structure StabilityTables where
  /-- Upper bounds of `d^num_{i,L}(φᵢ)`. -/
  dampDecay : Fin 3 → ℝ^2 → ℝ
  /-- The linear tables `Lᵢ(φᵢ)` of (D.2). -/
  linearDecay : Fin 3 → ℝ^2 → ℝ
  /-- The nonlinear tables `NFᵢ(φᵢ)` of (D.3). -/
  nonlinearDecay : Fin 3 → ℝ^2 → ℝ
  /-- Upper bound of `d^num_{1,L}(φ₄)`. -/
  dampAxis : ℝ^2 → ℝ
  /-- The linear table `L₁(φ₄)` of (D.5). -/
  linearAxis : ℝ^2 → ℝ
  /-- The nonlinear table `NF₁(φ₄)` of (D.5), unscaled. -/
  nonlinearAxis : ℝ^2 → ℝ
  /-- Upper bounds of `d^num_{i,L}(φ_{g,i})`. -/
  dampGrow : Fin 3 → ℝ^2 → ℝ
  /-- The linear tables `Lᵢ(φ_{g,i})` of (D.7). -/
  linearGrow : Fin 3 → ℝ^2 → ℝ
  /-- The nonlinear tables `NFᵢ(φ_{g,i})` of (D.9). -/
  nonlinearGrow : Fin 3 → ℝ^2 → ℝ
  /-- The base point of the two-point damping coefficient: `x` if `true`, `z` if `false`
  (Part I (D.16)). -/
  basePoint : Fin 3 → ℝ^2 → ℝ^2 → Bool
  /-- Upper bounds of the two-point damping coefficient. -/
  dampHolder : Fin 3 → ℝ^2 → ℝ^2 → ℝ
  /-- The linear two-point tables of (D.12), (D.13) and the linear line of (D.15). -/
  linearHolder : Fin 3 → ℝ^2 → ℝ^2 → ℝ
  /-- The nonlinear two-point tables of (D.14) and the nonlinear line of (D.15), with the change
  of the gap rate by the perturbative velocity; the certified damping `dampHolder` is the linear
  rate. -/
  nonlinearHolder : Fin 3 → ℝ^2 → ℝ^2 → ℝ
  /-- A common bound `M` of the off-diagonal sums, Part I Lemma A.2 (A.11). -/
  offDiagonalBound : ℝ

/-- The final inequalities of Part I, Appendix D.1 with stability rate `λ`: the damping tables
bound the damping coefficients, the stability conditions (D.4), (D.6), (D.10) and (D.16) hold with
the uniform margin `λ E_*`, and the off-diagonal sums are bounded by `M` (Lemma A.2, (A.11)). -/
structure InequalityCertificates (P : FrozenProfile) (rate : ℝ) (b : StabilityTables) :
    Prop where
  /-- The table bounds the damping coefficient of the decaying weights at every point of the
  quadrant: `d^num_{i,L}(φᵢ) ≤ dampDecay`. The coefficient is that of Part I (5.106) and enters
  (D.4). -/
  dampDecay_le : ∀ i, ∀ x ∈ quadrant, P.dampingCoefficient i (decayWeight i) x ≤ b.dampDecay i x
  /-- The table bounds the damping coefficient of the axis weight at every point of the quadrant:
  `d^num_{1,L}(φ₄) ≤ dampAxis`. The coefficient is that of Part I (5.106) and enters (D.6). -/
  dampAxis_le : ∀ x ∈ quadrant, P.dampingCoefficient 0 axisWeight x ≤ b.dampAxis x
  /-- The table bounds the damping coefficient of the growing weights at every point of the
  quadrant: `d^num_{i,L}(φ_{g,i}) ≤ dampGrow`. The coefficient is that of Part I (5.106) and enters
  (D.10). -/
  dampGrow_le : ∀ i, ∀ x ∈ quadrant, P.dampingCoefficient i (growWeight i) x ≤ b.dampGrow i x
  /-- The table bounds the two-point damping coefficient `d^num_{i,L}(ψᵢ)(p) + d_{gᵢ}(x, z)` at
  every ordered pair `x₁ ≤ z₁` of the quadrant, with the base point `p` chosen by the tables.
  Part I, Lemma 2.4 and the damping term of (D.16). -/
  dampHolder_le : ∀ i, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    P.holderDampingCoefficient i (if b.basePoint i x z then x else z) x z ≤ b.dampHolder i x z
  /-- The stability condition of the decaying weights at every point of the quadrant:
  `-d E_* - Lᵢ(φᵢ) - NFᵢ(φᵢ) ≥ λ E_*`. Part I (D.4). -/
  decay : ∀ i, ∀ x ∈ quadrant, rate * energyThreshold ≤
    -b.dampDecay i x * energyThreshold - b.linearDecay i x - b.nonlinearDecay i x
  /-- The stability condition of the axis weight at every point of the quadrant:
  `-d E_* - (√2/τ₁)(L₁(φ₄) + NF₁(φ₄)) ≥ λ E_*`. Part I (D.6). -/
  axis : ∀ x ∈ quadrant, rate * energyThreshold ≤
    -b.dampAxis x * energyThreshold -
      √2 / holderCoupling * (b.linearAxis x + b.nonlinearAxis x)
  /-- The stability condition of the growing weights at every point of the quadrant:
  `-d E_* - μ_{g,i}(Lᵢ(φ_{g,i}) + NFᵢ(φ_{g,i})) ≥ λ E_*`. Part I (D.10). -/
  grow : ∀ i, ∀ x ∈ quadrant, rate * energyThreshold ≤
    -b.dampGrow i x * energyThreshold - growScale i * (b.linearGrow i x + b.nonlinearGrow i x)
  /-- The stability condition of the Hölder seminorms at every ordered pair `x₁ ≤ z₁`, `x ≠ z` of
  the quadrant: `-d E_* - L - NF ≥ λ E_*`. Part I (D.16). -/
  holder : ∀ i, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    rate * energyThreshold ≤
      -b.dampHolder i x z * energyThreshold - b.linearHolder i x z - b.nonlinearHolder i x z
  /-- The sums of the linear and nonlinear tables are bounded by one number `M`, at every point and
  at every ordered pair. Part I, Lemma A.2, second line of (A.11), which the paper calls only
  qualitative. -/
  bounded : (∀ i, ∀ x ∈ quadrant, b.linearDecay i x + b.nonlinearDecay i x ≤ b.offDiagonalBound ∧
      b.linearGrow i x + b.nonlinearGrow i x ≤ b.offDiagonalBound) ∧
    (∀ x ∈ quadrant, b.linearAxis x + b.nonlinearAxis x ≤ b.offDiagonalBound) ∧
    ∀ i, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
      b.linearHolder i x z + b.nonlinearHolder i x z ≤ b.offDiagonalBound

end Boussinesq.BoundaryBlowup
