/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Certificates
public import PDE.Analysis.Evolution.FiniteRankResponse.Separated

/-!
# The local residuals of the approximate space-time solutions

## Motivation

The approximate solutions of the modes do not solve the linearized equation: they leave a
residual. Which residual enters the energy estimate, and what is assumed about its size and its
regularity? (question `bb-assumed`)

## The idea

Chen and Hou compute the approximate solutions `F̂_m` of the modes with the numerical profile
velocity `ū^N = ∇^⊥φ̄^N`, so the residual that their computer-assisted estimates bound is the
residual of the numerical operator, not of the exact one: Part II (3.35)-(3.40) splits
`(∂_t - 𝓛) = (∂_t - 𝓛^N) - 𝓛^ε̄ - 𝓛^ε̂` and bounds the local part `𝓡_num` (Part I (5.86),
(5.87)), while the profile Poisson error `ε̄ = ω̄ + Δφ̄^N` enters through `𝓛^ε̄ G = B_op(u(ε̄), G)`
and is moved into the modified nonlinearity (Part I (5.100), (5.102)). In this formalization the
operator acts on each mode with its exact half-plane stream
(`FiniteRankData.SeparatedSolution.isHalfPlaneStream_solution`); the residual with the numerical
stream `φ̂^N_m` differs from it by the Poisson error
`ε̂_m = ω̂_m + Δφ̂^N_m` of the mode (5.85).

`localEvolutionResidual F Ψ t` is the local residual operator of Part I (5.102) for one
space-time field: `𝓡 + B_op(u(ε̄), F) - D²B_op(u(ε̄), F)(0) f_χ` with `𝓡 = (∂_t - 𝓛) F`. Part I
(5.86) writes the residual through `R_loc,0 = ∑_i b_i * R_num,i` with the residuals `R_num,i` of
the numerical operator, and the modified residual (5.102) keeps of the Poisson error of the modes
the essentially local part
`B_op(u(ε̂), W̄) - D²B_op(u(ε̂), W̄)(0) χ_{·2} - B_op(u_A(ε̂₁), W̄)`, with `ε̂₁` the
jet-corrected error (5.92) and `u_A` the remainder of the velocity approximation. Only
`u_A(ε̂₁)` goes into `U_A`; the finite-rank part and the jet part of its velocity go into `U_FM`
(5.93a). The formalization asks one table per mode of the density
`R^p_m = R_loc(F̂_m, ψ̂_m) + B_op(u_A(ε̂_{m,1}), W̄)` (`numericalResidual`), the residual with the
exact stream plus the action of the velocity remainder of `ε̂_{m,1}`: up to the terms below, it is
the density of a mode in the modified residual (5.102). Part I (5.87) prints no table of it: it
bounds the time integrals of `R_num` and of the raw errors `Ĝ + Δφ̂^N` separately, and Section
5.8 bounds the essentially local part from the latter, so a table of `R^p_m` is a sufficient form
of the two. Part I (5.102) and Part II (3.38) print the essentially local part with opposite
signs; the identity `R_loc = S - V` of `Stability/ModeErrors.lean` is proved, with the sign of
Part I. The assembled `ε̂₁(t) = ∑_m ∫₀ᵗ a_m(s) ε̂_{m,1}(t - s) ds` is bounded at each point from
the time integrals of `ε̂_{m,1}` and its gradient, as Section 5.8 bounds `ε̂₁` from the tables of
(5.87) by the method of (5.90) at the coefficient bounds (5.89). These tables do not bound the
raw error `ε̂_m` or its jet `∂_xy ε̂_m(0)`: adding `a x y³ χ_ε̂/6` to a numerical stream changes
neither `ε̂_{m,1}` nor `R^p_m`. The proof needs neither, because `R_loc` is taken with the exact
streams. Part II's `𝓡_num` also contains the atoms of the initial mismatch at `t = 0` and of the
stop at `t = T`, which the formalization keeps as separate terms, and it removes the jets with
the cutoffs `χ_{·2}` instead of `f_χ`, so the two densities differ by
`D²B_op(u(ε̄), F)(0)(f_χ - χ_{·2})`, the term that (5.102) keeps separately.

The hypotheses are of two kinds. The structural part says that the residual of a mode is, near
each point, a finite sum of spatial fields with coefficients in time, and that the initial
mismatch and the stopping jump are `C²`: this makes the derivatives and the exchange of
derivatives with time integrals meaningful. The bounds are time integrals in the form of Part I
(5.87): at each point of the quadrant, the time integrals of the norms of the derivatives of the
density `R^p_m` up to order two (the paper bounds the coordinate derivatives `∂_x^k ∂_y^ℓ`), and
the derivatives of the initial mismatch and of the jump; at each point of the open upper
half-plane, the time integrals of `ε̂_{m,1}` and of its gradient. No norm of the residual is
assumed: the bounds of `R_loc` in the norms of the energy follow from these tables, at each point
by (5.90) and on each pair of points by the smaller of the values at the two points and the mean
value theorem on the segment. Part I, Section 5.8 derives the Hölder estimate of `R_loc,i ψᵢ` from
weighted `L∞` and `C¹` bounds with the directional estimates of Part II, Appendix E, along
coordinate segments; the bound on the segment here is another sufficient bound.
The two combinations of the tables that these bounds use are the definitions `envelope` and
`increment`; the velocity control of `ε̂₁` that the velocity certificates need is bounded through
`modeErrorEnvelope` and `modeErrorControl` by one number `E_ε` of the budget.

## Main results

* `FrozenProfile.localEvolutionResidual`: the local residual of a space-time field (definition).
* `FiniteRankData.modeError`, `FiniteRankData.modeErrorRemainder`,
  `FiniteRankData.modeErrorRemainderStream`: the Poisson error `ε̂_m` of a mode (5.85), its
  jet-corrected form `ε̂_{m,1}` (5.92) and the stream function of `ε̂_{m,1}` (definitions).
* `FrozenProfile.modeErrorVelocity`, `FrozenProfile.numericalResidual`: the action `V_m` of the
  velocity remainder of `ε̂_{m,1}` and the density `R^p_m = R_loc(F̂_m) + V_m` (definitions).
* `twoPointBound`: the smaller of the bound by the values at two points and the bound by the
  mean value theorem on the segment (definition).
* `LocalEvolutionBudget`: the tables `derivative`, `initialDerivative`, `jumpDerivative`,
  `modeError` and the bound `modeErrorBound` (definition).
* `LocalEvolutionBudget.envelope`: the pointwise bound of `∇ᵏR_loc` of Part I (5.90) from the
  tables, for coefficient bounds `C_m` (definition).
* `LocalEvolutionBudget.increment`: the two-point bound of `R_loc,j ψ` from the envelopes of the
  orders zero and one (definition).
* `LocalEvolutionBudget.modeErrorEnvelope`, `LocalEvolutionBudget.modeErrorControl`: the
  pointwise bounds of `ε̂₁` and `∇ε̂₁` and the bound of the velocity control of `ε̂₁` from them
  (definitions).
* `LocalEvolutionSpec`: the structural hypotheses (definition; fields `separated`,
  `contDiffAt_initial`, `contDiffAt_jump`).
* `LocalEvolutionBounds`: the bounds of Part I (5.87) and Part II, Section 3.6 (definition;
  fields `derivative_le`, `modeError_le`, `initialDerivative_le`, `jumpDerivative_le`).
* `LocalEvolutionCertificates`: the two together (definition).

## Relations

`FrozenProfile.localResidualOperator` is defined in `Interfaces/LocalResidual.lean`,
`FrozenProfile.evolutionResidual`, `FiniteRankData.solution` and `FiniteRankData.numericalStream`
in `Interfaces/FiniteRank.lean`, `FiniteRankData.solutionStream` and `FiniteRankData.jump` in
`Interfaces/Certificates.lean`, `velocityTerm` and `VelocityApproximation.remainder` in
`Interfaces/Velocity.lean`, `nearCutoff` in `Interfaces/Weights.lean`, `mixedDerivAtOrigin` in
`Interfaces/Perturbation.lean`, the parameters `modeErrorCutoffScale` in
`Interfaces/Parameters.lean`.
The notion `PDE.Analysis.Evolution.IsSeparatedAt` is of PDEAtlas.

The bundle retains `FiniteRankData.Spec.localEvolutionSpec` for the numerical bracket identity.
The four inequalities of `LocalEvolutionBounds` are optional: a direct point and pair comparison
need not bound the derivatives separately. For the separate comparison the envelope and
the increment at the coefficients `c_m E_*` are `Budgets.residualOperatorEnvelope`
and `Budgets.residualOperatorIncrement`. `FiniteRank/LocalResidualOperator.lean` bounds the sum of
the contributions of the modes with the densities `R^p_m` and its derivatives by the envelope
(Part I (5.90)) and its two-point differences by the increment; `Stability/ModeErrors.lean`
writes `R_loc` as that sum minus `B_op(u_A(ε̂₁), W̄)` and bounds the latter with the velocity
certificates; `FiniteRank/CoefficientBounds.lean` and `Stability/FiniteRankStability.lean` use
these bounds.

## What stays open

Both structures are hypotheses: no field is proved here for finite-rank data. The paper prints
no budget for a single mode and no value of the bound `E_ε` of the velocity control of `ε̂₁`.

## References

Chen and Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with
smooth data I: Analysis*, arXiv:2210.07191, (5.85)-(5.93), (5.102), (C.7), (C.9); *II: Rigorous
Numerics*, arXiv:2305.05660v3, (3.35)-(3.40).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set PDE
open PDE (advectiveDerivativeWithin partialDerivWithin)
open scoped ENNReal

set_option linter.missingDocs true

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The local evolution residual of a space-time field `F` with stream functions `Ψ`:
`R_loc = 𝓡 + B_op(u(ε̄), F) - D²B_op(u(ε̄), F)(0) f_χ` of Part I (5.102) for the single field, with
`𝓡 = (∂_t - 𝓛) F` its evolution residual. -/
def localEvolutionResidual (F : ℝ → PerturbationState) (Ψ : ℝ → ℝ^2 → ℝ) (t : ℝ) :
    PerturbationState :=
  P.localResidualOperator (P.evolutionResidual F Ψ t) (F t)

end FrozenProfile

/-! ### The Poisson errors of the modes -/

namespace FiniteRankData

variable (D : FiniteRankData)

/-- The Poisson error `ε̂_m(τ) = ω̂_m(τ) + Δφ̂^N_m(τ)` of the numerical stream function of a mode,
Part I (5.85). -/
def modeError (m : D.Mode) (τ : ℝ) (x : ℝ^2) : ℝ :=
  (D.solution m τ).omega x + laplacian (D.numericalStream m τ) x

/-- The jet-corrected Poisson error `ε̂_{m,1}(τ) = ε̂_m(τ) - ∂_xy ε̂_m(τ)(0) Δ((x y³/6) χ_ε̂)` of a
mode, Part I (5.92) mode by mode: its mixed derivative at the origin is zero. -/
def modeErrorRemainder (m : D.Mode) (τ : ℝ) (x : ℝ^2) : ℝ :=
  D.modeError m τ x - mixedDerivAtOrigin (D.modeError m τ) * laplacian modeErrorCorrector x

/-- The stream function `ψ̂_m(τ) - φ̂^N_m(τ) + ∂_xy ε̂_m(τ)(0) (x y³/6) χ_ε̂` of the jet-corrected
Poisson error of a mode. -/
def modeErrorRemainderStream (m : D.Mode) (τ : ℝ) (x : ℝ^2) : ℝ :=
  D.solutionStream m τ x - D.numericalStream m τ x +
    mixedDerivAtOrigin (D.modeError m τ) * modeErrorCorrector x

end FiniteRankData

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The action `V_m(τ) = B_op(u_A(ε̂_{m,1}(τ)), 0, W̄)` on the profile of the velocity remainder of
the jet-corrected Poisson error of a mode, with the remainder `u_A = ũ - û` of the velocity
approximation of the data, Part I (5.93a) mode by mode. -/
def modeErrorVelocity (D : FiniteRankData) (m : D.Mode) (τ : ℝ) : PerturbationState :=
  velocityTerm (D.approx.remainder (D.modeErrorRemainder m τ) (D.modeErrorRemainderStream m τ)) 0
    P.state

/-- The density `R^p_m(τ) = R_loc(F̂_m, ψ̂_m)(τ) + V_m(τ)` of a mode: the local evolution residual
with the exact stream plus the action on the profile of the velocity remainder of its
jet-corrected Poisson error. Up to the initial and stopping atoms and the cutoffs of the jets, it
is the density of the mode in the modified residual of Part I (5.102), whose `B_op(u_A(ε̂₁), W̄)`
Section 5.8 moves into `U_A`. Part I (5.87) bounds, separately, the time integrals of the
residual `R_num` of the numerical operator and of the raw Poisson error, from which Section 5.8
bounds the rest; a table of `R^p_m` is a sufficient form of these bounds. -/
def numericalResidual (D : FiniteRankData) (m : D.Mode) (τ : ℝ) : PerturbationState :=
  P.localEvolutionResidual (D.solution m) (D.solutionStream m) τ + P.modeErrorVelocity D m τ

end FrozenProfile

/-- The two-point bound of `F ψ` at the pair `x, z` for a function `F` with `|F| ≤ e⁰` and
`|∇F| ≤ e¹` and a weight `ψ`: the smaller of the bound by the values at the two points,
`|ψ(x)| e⁰(x) + |ψ(z)| e⁰(z)`, and the bound by the mean value theorem on the segment,
`|x - z| sup_{y ∈ [x, z]} (|∇ψ(y)| e⁰(y) + |ψ(y)| e¹(y))`. -/
def twoPointBound (ψ : ℝ^2 → ℝ) (e₀ e₁ : ℝ^2 → ℝ≥0∞) (x z : ℝ^2) : ℝ≥0∞ :=
  min (‖ψ x‖ₑ * e₀ x + ‖ψ z‖ₑ * e₀ z)
    (‖x - z‖ₑ * ⨆ y ∈ segment ℝ x z, (‖fderiv ℝ ψ y‖ₑ * e₀ y + ‖ψ y‖ₑ * e₁ y))

/-- The budgets of the local residuals of the modes: pointwise tables, per mode `m`, component
`j`, order `k ≤ 2` and point `x`, of the time integrals of the derivatives of the densities `R^p_m`
(Part I (5.87)) and of the derivatives of the initial mismatch and the jump; per mode, order
`k ≤ 1` and point, of the time integrals of the derivatives of the jet-corrected Poisson error; and
the bound `E_ε` of the velocity control of the assembled Poisson error. -/
structure LocalEvolutionBudget (D : FiniteRankData) where
  /-- Tables of `∫₀^∞ |∇ᵏ R^p_m(t)ⱼ(x)| dt`, `k ≤ 2`. -/
  derivative : D.Mode → Fin 3 → Fin 3 → ℝ^2 → ℝ
  /-- Tables of `|∇ᵏ (F̂_m(0) - F̄_m)ⱼ(x)|`, `k ≤ 2`. -/
  initialDerivative : D.Mode → Fin 3 → Fin 3 → ℝ^2 → ℝ
  /-- Tables of `|∇ᵏ (F̂_m(T_m) - F̂_m(T_m⁻))ⱼ(x)|`, `k ≤ 2`. -/
  jumpDerivative : D.Mode → Fin 3 → Fin 3 → ℝ^2 → ℝ
  /-- Tables of `∫₀^∞ |∇ᵏ ε̂_{m,1}(t)(x)| dt`, `k ≤ 1`. -/
  modeError : D.Mode → Fin 2 → ℝ^2 → ℝ
  /-- The bound `E_ε` of the velocity control
  `max(‖ε̂₁ φ_elli‖, max_j γ_j [ε̂₁ ψ₁]_{C^{1/2}_{x_j}})` of the assembled jet-corrected Poisson
  error. -/
  modeErrorBound : ℝ

/-- The pointwise envelope of the `k`-th derivative of the component `j` of `R_loc` at `x` for
coefficient bounds `|a_m| ≤ C_m`: `∑_m C_m (|∇ᵏ(F̂_m(0) - F̄_m)ⱼ(x)|
+ ∫₀^∞ |∇ᵏR^p_m(t)ⱼ(x)| dt + |∇ᵏ(F̂_m(T_m) - F̂_m(T_m⁻))ⱼ(x)|)` with the tables of the budget,
the right side of Part I (5.90), first line, with the integrals (5.87). -/
def LocalEvolutionBudget.envelope {D : FiniteRankData} (b : LocalEvolutionBudget D)
    (C : D.Mode → ℝ) (k j : Fin 3) (x : ℝ^2) : ℝ≥0∞ :=
  ∑ m, ENNReal.ofReal (C m) * (ENNReal.ofReal (b.initialDerivative m j k x) +
    ENNReal.ofReal (b.derivative m j k x) + ENNReal.ofReal (b.jumpDerivative m j k x))

/-- The two-point budget of `R_loc,j ψ` at the pair `x, z` for coefficient bounds `C_m` and a
weight `ψ`: the smaller of the bound by the values at the two points,
`|ψ(x)| e⁰(x) + |ψ(z)| e⁰(z)`, and the bound by the mean value theorem on the segment,
`|x - z| sup_{y ∈ [x, z]} (|∇ψ(y)| e⁰(y) + |ψ(y)| e¹(y))`, with the envelopes `eᵏ` of the order
`k`. It is a sufficient bound from the weighted `L∞` and `C¹` bounds of `R_loc,i`; Part I,
Section 5.8 derives the Hölder estimate of `R_loc,i ψᵢ` from such bounds with the directional
estimates of Part II, Appendix E, along coordinate segments. -/
def LocalEvolutionBudget.increment {D : FiniteRankData} (b : LocalEvolutionBudget D)
    (C : D.Mode → ℝ) (ψ : ℝ^2 → ℝ) (j : Fin 3) (x z : ℝ^2) : ℝ≥0∞ :=
  twoPointBound ψ (b.envelope C 0 j) (b.envelope C 1 j) x z

/-- The pointwise envelope of the `k`-th derivative, `k ≤ 1`, of the assembled jet-corrected
Poisson error `ε̂₁(t) = ∑_m ∫₀ᵗ a_m(s) ε̂_{m,1}(t - s) ds` at `x` for coefficient bounds
`|a_m| ≤ C_m`: `∑_m C_m ∫₀^∞ |∇ᵏε̂_{m,1}(τ)(x)| dτ` with the tables of the budget, the bound of
`ε̂₁` of Part I, Section 5.8 from the tables of (5.87) by the method of (5.90) at the coefficient
bounds (5.89). -/
def LocalEvolutionBudget.modeErrorEnvelope {D : FiniteRankData} (b : LocalEvolutionBudget D)
    (C : D.Mode → ℝ) (k : Fin 2) (x : ℝ^2) : ℝ≥0∞ :=
  ∑ m, ENNReal.ofReal (C m) * ENNReal.ofReal (b.modeError m k x)

/-- The bound of the velocity control `max(‖ε̂₁ φ_elli‖_{L∞(ℝ²₊₊)},
max_i γ_i [ε̂₁ ψ₁]_{C^{1/2}_{x_i}(ℝ²₊)})` of Part II, Lemma 2.3 for the assembled jet-corrected
Poisson error from the envelopes: the sup over the quadrant of `φ_elli` times the envelope of order
zero, and for each direction `i` the sup over the pairs of the open upper half-plane with
`x_{3-i} = z_{3-i}` of the two-point bound of `ε̂₁ ψ₁` over `|x_i - z_i|^{1/2}`. -/
def LocalEvolutionBudget.modeErrorControl {D : FiniteRankData} (b : LocalEvolutionBudget D)
    (γ : Fin 2 → ℝ) (C : D.Mode → ℝ) : ℝ≥0∞ :=
  max (⨆ x ∈ quadrant, ‖ellipticWeight x‖ₑ * b.modeErrorEnvelope C 0 x)
    (⨆ i : Fin 2, ENNReal.ofReal (γ i) * ⨆ x ∈ upperHalfPlane, ⨆ z ∈ upperHalfPlane,
      ⨆ (_ : ∀ k ≠ i, x k = z k), twoPointBound (holderWeight 0)
        (b.modeErrorEnvelope C 0) (b.modeErrorEnvelope C 1) x z /
          edist (x i) (z i) ^ ((1 / 2 : NNReal) : ℝ))

/-- **The regularity of the local residuals of the modes**: at every point of the quadrant the
density `R^p_m` has a separated representation in time, and the initial mismatch and the jump are
twice continuously differentiable. Qualitative properties of the approximate space-time
solutions. -/
structure LocalEvolutionSpec (P : FrozenProfile) (D : FiniteRankData) : Prop where
  /-- Near every point of the quadrant the density `R^p_m` of each mode is a finite sum
  `∑ₖ φₖ(τ) Hₖ(y)` of spatial fields `Hₖ` that are `C²` at the point, with time coefficients `φₖ`
  integrable on every `[0, T]`, for times `τ ≥ 0` off a countable set. The papers do not state it.
  Their approximate solutions have this form by construction: piecewise polynomials in space and
  piecewise cubic in time, with the numerical part stopped at a finite time and an analytic
  correction after it, Part II, Sections 3.4 and 3.5. -/
  separated : ∀ m j, ∀ x ∈ quadrant, PDE.Analysis.Evolution.IsSeparatedAt 2
    (fun t ↦ (P.numericalResidual D m t).component j) x
  /-- The components of the initial mismatch `F̂_m(0) - F̄_m` of every mode are twice continuously
  differentiable at every point of the quadrant. The paper requires `F̂_m(t) ∈ C^{4,1}` of the
  approximate solutions, Part I (4.22c). -/
  contDiffAt_initial : ∀ m j, ∀ x ∈ quadrant,
    ContDiffAt ℝ 2 ((D.solution m 0 - D.range P m).component j) x
  /-- The components of the stopping jump `F̂_m(T_m) - F̂_m(T_m⁻)` of every mode are twice
  continuously differentiable at every point of the quadrant. The paper requires `F̂_m(t) ∈ C^{4,1}`
  of the approximate solutions, Part I (4.22c); the stopping time is that of Part II,
  Section 3.5. -/
  contDiffAt_jump : ∀ m j, ∀ x ∈ quadrant, ContDiffAt ℝ 2 ((D.jump m).component j) x

/-- **The bounds of the local residuals of the modes**, Part I (5.87) and Part II, Section 3.6: the
tables of the time-integrated local residuals, of the initial mismatches and of the jumps, pointwise
with their derivatives. -/
structure LocalEvolutionBounds (P : FrozenProfile) (D : FiniteRankData)
    (b : LocalEvolutionBudget D) : Prop where
  /-- For every mode, component and order `k ≤ 2`, at every point of the quadrant the time integral
  over `(0, ∞)` of the `k`-th derivative of the density `R^p_m` of the mode is at most a table.
  These are integrals in the form of Part I (5.87), of the norm of the full derivative where the
  paper takes the coordinate derivatives `∂_x^k ∂_y^ℓ`, `k + ℓ ≤ 2`, and of the density `R^p_m`
  where (5.87) bounds `R_num` and the raw Poisson error separately; they bound the derivatives of
  `R_loc` as the first line of (5.90). The paper prints the resulting bounds
  `|R_loc,1 φ₁| ≤ 0.008 E₄` and `|R_loc,2 φ₂| ≤ 0.009 E₄` for `|x| ≤ 10⁴`, Part I, Section 5.8 and
  Figure 13, and no table per mode. -/
  derivative_le : ∀ m j (k : Fin 3), ∀ x ∈ quadrant,
    ∫⁻ t in Ioi 0, ‖iteratedFDeriv ℝ k ((P.numericalResidual D m t).component j) x‖ₑ ≤
      ENNReal.ofReal (b.derivative m j k x)
  /-- For every mode and order `k ≤ 1`, at every point of the open upper half-plane the time
  integral over `(0, ∞)` of the `k`-th derivative of the jet-corrected Poisson error `ε̂_{m,1}` of
  the mode is at most a table. Part I, Section 5.8 bounds `ε̂₁` at each point from the tables of
  (5.87) by the method of (5.90) at the coefficient bounds (5.89); the paper prints no table per
  mode. The tables bound neither the raw error `ε̂_m` nor its jet `∂_xy ε̂_m(0)`, which (5.87) and
  Part II, Section 3 bound separately; the proof does not use them. -/
  modeError_le : ∀ m (k : Fin 2), ∀ x ∈ upperHalfPlane,
    ∫⁻ t in Ioi 0, ‖iteratedFDeriv ℝ k (D.modeErrorRemainder m t) x‖ₑ ≤
      ENNReal.ofReal (b.modeError m k x)
  /-- For every mode, component and order `k ≤ 2`, at every point of the quadrant the `k`-th
  derivative of the initial mismatch `F̂_m(0) - F̄_m` is at most a table. The paper absorbs the
  initial error in the residual `R_num`, Part I (5.86) and Part II (3.36). The paper prints no
  table. -/
  initialDerivative_le : ∀ m j (k : Fin 3), ∀ x ∈ quadrant,
    ‖iteratedFDeriv ℝ k ((D.solution m 0 - D.range P m).component j) x‖ₑ ≤
      ENNReal.ofReal (b.initialDerivative m j k x)
  /-- For every mode, component and order `k ≤ 2`, at every point of the quadrant the `k`-th
  derivative of the stopping jump `F̂_m(T_m) - F̂_m(T_m⁻)` is at most a table. The paper treats the
  term at the stopping time as part of the residual `R_num`, Part II (3.36). The paper prints no
  table. -/
  jumpDerivative_le : ∀ m j (k : Fin 3), ∀ x ∈ quadrant,
    ‖iteratedFDeriv ℝ k ((D.jump m).component j) x‖ₑ ≤ ENNReal.ofReal (b.jumpDerivative m j k x)

/-- The computer-assisted bounds of Part I (5.87) and Part II, Section 3.6 for the local residuals
of the approximate space-time solutions: the time integrals of the derivatives up to order two of
the density `R^p_m` of every mode, and the derivatives up to order two of the initial mismatch and
of the stopping jump, are within the pointwise tables `b` on the quadrant, and the time integrals
of the jet-corrected Poisson error of every mode and of its gradient are within the tables `b` on
the open upper half-plane. On the quadrant the density `R^p_m` is separated to order two (a finite
combination of `C²` spatial fields with integrable time coefficients, for nonnegative times off a
countable set), and the initial mismatch and the jump are `C²`. The construction of the modes
(the spatial bases, the time blocks and corrections, and the streams) has to establish these
fields; the spatial regularity of the modes alone does not. -/
structure LocalEvolutionCertificates (P : FrozenProfile) (D : FiniteRankData)
    (b : LocalEvolutionBudget D) : Prop
    extends LocalEvolutionSpec P D, LocalEvolutionBounds P D b

end Boussinesq.BoundaryBlowup
