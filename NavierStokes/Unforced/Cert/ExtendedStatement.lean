/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveStatement

/-!
# The extended certificate: data, conditions and hypothesis

An extended certificate gives, for each parameter of a set in `ℝᵏ`, a period, an approximate profile
with a weak second derivative, extra forces, constraint fields and constants.
`Breakdown.IsExtendedCertificate` lists the 82 conditions under which a fixed point argument around
the profile gives a weak profile, and `Breakdown.ExtendedCertificateHypothesis` says that such data
exist. Nothing is proved here: Lean proves `IsExtendedCertificate` for no data, and the library
contains no certificate data. `Breakdown.extended_certificate_orbit_proved` derives a weak profile
from the hypothesis.

## Motivation

What exactly is assumed when the breakdown is derived from a certificate in the form that the
authors relate to the paper? This module is the answer: it defines the data of an extended
certificate, its 82 conditions and the hypothesis that such data exist. It is the hypothesis of
`extended_certificate_orbit` and the target of the cell layer (question `unforced`); the chains
certificate, coercive, cell and fractional reach it.

## The idea

The data give, for each parameter `α` in a set `K ⊂ ℝᵏ`, a period, an approximate profile `W^a`
with a weak second derivative and a field `g` in place of the pressure gradient, a reference
profile (`model`), `k` extra forces (`actuator`) with coefficients (`multiplier`), `k`
constraint fields (`pin`) with targets, adjoint fields, orthonormal row fields and constants.
The conditions are those under which a fixed point argument around `W^a` gives a weak profile.
There is a coercive estimate for the equations linearized at the reference profile,
`(‖v‖_w² + ω²|β|²)^(1/2) ≤ c₁‖F‖ + [F] + c₂|ℓ(v)|`. There are two clauses that pay for the
distance between the reference profile and `W^a`, a lower bound of a frozen quadratic form,
bounds of the residual of `W^a`, three smallness inequalities, and clauses on the adjoint fields
that locate a parameter at which the extra forces vanish. Six clauses are estimates for every
field of a class; the others are conditions on the given fields and numbers.

## Main results

The module has only definitions.

* **definition** `Breakdown.ExtendedCertificateData`: the data, 47 fields. The structure
  asserts nothing.
* **definition** `Breakdown.ExtendedCertificateData.params`: the parameter set, `|qⱼ| ≤ radius j`
  for `j` in `adjointSet` and `Σ (scale j * qⱼ)² ≤ stiffRadius²` over the other `j`.
* **definition** `Breakdown.IsExtendedCertificate`: the 82 conditions. Four quantify over every
  perturbation (`gap_transfer`, `coercive`, `adjoint_quadratic`, `adjoint_defect`) and two over
  every field of the class `IsProfileField` at a fixed time (`form_shift`, `frozen_form`).
* **definition** `Breakdown.ExtendedCertificateHypothesis`: there are `k` and data `d` with
  `IsExtendedCertificate d`.
* **definition** `Breakdown.rowNorm`, `Breakdown.ExtendedCertificateData.rows`: the seminorm
  `[F] = (Σ_a τ_a ⟨F, e_a⟩²)^(1/2)` of a field, for the row fields and weights of the data.
* **definition** `Breakdown.weakDefectField`, `Breakdown.ExtendedCertificateData.defect`: the
  residual `(1/P) ∂σW + W/2 + (y·∇)W/2 - tr H + (W·∇)W + Σ βᵢ bᵢ + g` of the approximate
  profile, with the trace of the weak second derivative as the Laplacian.
* **definition** `Breakdown.ExtendedCertificateData.targetGap`,
  `Breakdown.ExtendedCertificateData.adjustedMultiplier`,
  `Breakdown.ExtendedCertificateData.actuatorAdjointError`,
  `Breakdown.ExtendedCertificateData.transferLoss`: the target minus the pin value of the
  profile; the multiplier in the frame, corrected by the pairing of the defect with the
  adjoint field and by the coupling; the pairings of the forces with an adjoint field minus the
  frame; and the number `(coerciveL2 + rowBound) * gapSize`.
* **definition** `Breakdown.ExtendedCertificateData.withUnitWeight`,
  `Breakdown.ExtendedCertificateData.atProfile`: two maps of data. The first rescales forces
  and coefficients so that the weight `ω` becomes one. The second replaces the reference
  profile by `W^a`, sets the gap and shift constants to zero and divides the coercive constants
  by `1 - transferLoss`.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveStatement`, and through it the notions
of `NavierStokes.Unforced.Cert.Statement` (`Breakdown.IsPerturbation`, `Breakdown.IsRightSide`,
`Breakdown.frozenForm`). `NavierStokes.Unforced.Cert.ExtendedNodes` builds the fixed point
argument on it, and `Breakdown.extended_certificate_orbit_proved` derives a weak profile from
the hypothesis. `NavierStokes.Unforced.Cert.ExtendedUnitWeight` and
`NavierStokes.Unforced.Cert.ExtendedAtProfile` show that the two maps of data keep the
conditions. In the cell layer, `NavierStokes.Unforced.CellReduction.CellLayerBreakdownCompose`
derives the conditions from a cell system.

## What stays open

Everything: the module states a hypothesis and proves nothing. Lean proves
`IsExtendedCertificate` for no data, the library contains no certificate data, and the
certificate of the paper is not released. No theorem relates this form of a certificate to the
first form `Breakdown.IsCertificate`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

def rowNorm {m : ℕ} (e : Fin m → ℝ → Space → Space) (τ : Fin m → ℝ) (F : ℝ → Space → Space) : ℝ :=
  Real.sqrt (∑ a, τ a * periodPairing F (e a) ^ 2)

def weakDefectField {k : ℕ} (P : ℝ) (W : ℝ → Space → Space)
    (Hs : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space)
    (b : Fin k → ℝ → Space → Space) (lam : Fin k → ℝ) (σ : ℝ) (y : Space) : Space :=
  (1 / P) • deriv (fun s => W s y) σ + (1 / 2 : ℝ) • W σ y + (1 / 2 : ℝ) • fderiv ℝ (W σ) y y
    - secondDerivTrace (Hs σ y) + advectionAt (W σ) y + ∑ i, lam i • b i σ y + g σ y

/-- The data of a certificate in its second form, the extended form, for `k` parameters. In the
letters that the comments of `IsExtendedCertificate` use: the set `Γ` of symmetries (`symmetries`),
each a pair `(R, θ₀)` of a linear isometry of `ℝ³` and a shift of the time; the parameter set `K`
(`params`), given by the index set `J` (`adjointSet`) and the numbers `ϱ_j`, `ϱ_*` and `d_j`
(`radius`, `stiffRadius`, `scale`); for each parameter `α` the period `S(α)` with its bound `S_max`,
the approximate profile `W^a_α` (`profile`) with a weak second derivative `H_α`
(`profileSecondDeriv`) and a field `g_α` (`pressureGrad`), the reference profile `W^r_α` (`model`),
the coefficients `β^a(α)` of the force (`multiplier`), the target values `ℓ̄(α)` of the constraints
(`target`), the adjoint fields `ψ_{α,j}` (`adjoint`) and the matrix `Y(α)` (`coupling`); the forcing
fields `b_i` (`actuator`) and the constraint fields `Ξ_i` (`pin`); the fields `e_a` with the weights
`τ_a` (`rowField`, `rowWeight`); the weight `w` with its bounds `w_*` and `w_max`; the matrix `V`
with the columns `V_j` (`frame`); and the constants of the conditions. The time `θ` is the time of
the profile divided by its period, so that the fields are to have period `1` in `θ`. This structure
is data only and asserts nothing. -/
structure ExtendedCertificateData (k : ℕ) where
  symmetries : Set Symmetry
  period : (Fin k → ℝ) → ℝ
  profile : (Fin k → ℝ) → ℝ → Space → Space
  profileSecondDeriv : (Fin k → ℝ) → ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)
  pressureGrad : (Fin k → ℝ) → ℝ → Space → Space
  multiplier : (Fin k → ℝ) → Fin k → ℝ
  target : (Fin k → ℝ) → Fin k → ℝ
  actuator : Fin k → ℝ → Space → Space
  pin : Fin k → ℝ → Space → (Space →L[ℝ] Space)
  multiplierWeight : ℝ
  model : (Fin k → ℝ) → ℝ → Space → Space
  gapSize : ℝ
  formShift : ℝ
  rowCount : ℕ
  rowField : Fin rowCount → ℝ → Space → Space
  rowWeight : Fin rowCount → ℝ
  rowBound : ℝ
  weight : ℝ
  weightFn : Space → ℝ
  weightMax : ℝ
  coerciveL2 : ℝ
  coercivePin : ℝ
  coerciveTotal : ℝ
  decay : ℝ
  periodMax : ℝ
  twist : ℕ
  actuatorBound : ℝ
  modelFormBound : ℝ
  formBound : ℝ
  defectBound : (Fin k → ℝ) → ℝ
  defectRowBound : (Fin k → ℝ) → ℝ
  defectMax : ℝ
  sizeBound : ℝ
  supBound : ℝ
  frame : Matrix (Fin k) (Fin k) ℝ
  scale : Fin k → ℝ
  radius : Fin k → ℝ
  stiffRadius : ℝ
  adjointSet : Finset (Fin k)
  adjoint : Fin k → (Fin k → ℝ) → ℝ → Space → Space
  coupling : (Fin k → ℝ) → Matrix (Fin k) (Fin k) ℝ
  adjointDefect : Fin k → ℝ
  adjointL2 : Fin k → ℝ
  adjointQuad : Fin k → ℝ
  adjointOffset : Fin k → ℝ
  stiffNorm : ℝ
  stiffOffset : ℝ

namespace ExtendedCertificateData

variable {k : ℕ} (d : ExtendedCertificateData k)

/-- The parameter set, `|qⱼ| ≤ radius j` for `j` in `adjointSet` and
`Σ (scale j * qⱼ)² ≤ stiffRadius²` over the other `j`. -/
def params : Set (Fin k → ℝ) :=
  {q | (∀ j ∈ d.adjointSet, |q j| ≤ d.radius j) ∧
    ∑ j ∈ d.adjointSetᶜ, (d.scale j * q j) ^ 2 ≤ d.stiffRadius ^ 2}

def transferLoss : ℝ := (d.coerciveL2 + d.rowBound) * d.gapSize

def rows (F : ℝ → Space → Space) : ℝ := rowNorm d.rowField d.rowWeight F

def defect (q : Fin k → ℝ) : ℝ → Space → Space :=
  weakDefectField (d.period q) (d.profile q) (d.profileSecondDeriv q) (d.pressureGrad q) d.actuator
    (d.multiplier q)

def targetGap (q : Fin k → ℝ) (i : Fin k) : ℝ :=
  d.target q i - pinValue (d.pin i) (fun σ y => fderiv ℝ (d.profile q σ) y)

def adjustedMultiplier (q : Fin k → ℝ) (j : Fin k) : ℝ :=
  ∑ i, d.frame i j * d.multiplier q i - periodPairing (d.defect q) (d.adjoint j q)
    - ∑ l, d.coupling q j l * d.targetGap q l

def actuatorAdjointError (q : Fin k → ℝ) (j : Fin k) : Fin k → ℝ :=
  fun l => periodPairing (d.actuator l) (d.adjoint j q) - d.frame l j

end ExtendedCertificateData

/-- **The conditions of a certificate, second form.** These are conditions under which a fixed point
argument around the approximate profiles gives a weak profile (`extended_certificate_orbit`). The
approximate profile is once continuously differentiable with a weak second derivative, the coercive
estimate is made at a reference profile near it, and conditions on adjoint fields find a parameter
at which the force vanishes. Six fields are estimates for every field of a class. Four are for every
perturbation: `gap_transfer`, `coercive`, `adjoint_quadratic` and `adjoint_defect`. Two are for
every field on `ℝ³` of the class `IsProfileField`, at a fixed time: `form_shift` and `frozen_form`.
The other fields are conditions on the given fields and numbers. In the comments `‖F‖_H` is the norm
of `L²` over one period of `θ` and `ℝ³`, `⟨F, G⟩_H` is its inner product, `‖v‖_w^2` is the integral
of `|Δv|^2 + w |∇v|^2` over one period and `ℝ³`, `[F] = (∑_a τ_a ⟨F, e_a⟩_H^2)^{1/2}`,
`ℓ_i(v) = ⟨∇v, Ξ_i⟩_H` and `ϑ = (c_1 + c_0) c_r`. This structure is a hypothesis: Lean proves it for
no data, and the library contains no data. -/
structure IsExtendedCertificate {k : ℕ} (d : ExtendedCertificateData k) : Prop where
  /-- The radii of the parameter set are nonnegative: `ϱ_j ≥ 0` for every `j ∈ J`. -/
  radius_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.radius j
  /-- The radius of the parameter set in the coordinates outside `J` is nonnegative: `ϱ_* ≥ 0`. -/
  stiffRadius_nonneg : 0 ≤ d.stiffRadius
  /-- The scales of the parameter set are not zero: `d_j ≠ 0` for every `j`. -/
  scale_ne_zero : ∀ j, d.scale j ≠ 0
  /-- The lower bound of the weight is positive: `w_* > 0`. -/
  weight_pos : 0 < d.weight
  /-- The weight `w` is a measurable function on `ℝ³`. -/
  weightFn_measurable : Measurable d.weightFn
  /-- The weight is bounded below: `w(y) ≥ w_*` at every point `y`. -/
  weightFn_lower : ∀ y, d.weight ≤ d.weightFn y
  /-- The weight is bounded above: `w(y) ≤ w_max` at every point `y`. -/
  weightFn_upper : ∀ y, d.weightFn y ≤ d.weightMax
  /-- The weight is invariant under the symmetries: `w(R y) = w(y)` for every `(R, θ₀) ∈ Γ` and
  every point `y`. -/
  weightFn_invariant : ∀ γ ∈ d.symmetries, ∀ y, d.weightFn (γ.1 y) = d.weightFn y
  /-- The weight `ω` of the coefficients of the force in the norm of a pair `(v, β)` is positive:
  `ω > 0`. -/
  multiplierWeight_pos : 0 < d.multiplierWeight
  /-- The constant `c_1` of the coercive estimate is nonnegative: `c_1 ≥ 0`. -/
  coerciveL2_nonneg : 0 ≤ d.coerciveL2
  /-- The constant `c_2` of the constraint term of the coercive estimate is nonnegative:
  `c_2 ≥ 0`. -/
  coercivePin_nonneg : 0 ≤ d.coercivePin
  /-- The bound `c_0` of the seminorm `[F]` is nonnegative: `c_0 ≥ 0`. -/
  rowBound_nonneg : 0 ≤ d.rowBound
  /-- The constant `c_r` of the distance between the reference profile and the approximate profile
  is nonnegative: `c_r ≥ 0`. -/
  gapSize_nonneg : 0 ≤ d.gapSize
  /-- The constant of the shift of the frozen quadratic form is nonnegative: `c_3'' ≥ 0`. -/
  formShift_nonneg : 0 ≤ d.formShift
  /-- The loss in the passage from the reference profile to the approximate profile is less than
  one: `ϑ = (c_1 + c_0) c_r < 1`. -/
  transfer_lt : d.transferLoss < 1
  /-- The constant `c_L` dominates the constants of the coercive estimate after this loss:
  `c_1 + c_0 ≤ (1 - ϑ) c_L`. -/
  coerciveTotal_ge : d.coerciveL2 + d.rowBound ≤ (1 - d.transferLoss) * d.coerciveTotal
  /-- The constant `c_L` is positive: `c_L > 0`. -/
  coerciveTotal_pos : 0 < d.coerciveTotal
  /-- The bound `b_*` of the forcing fields is nonnegative: `b_* ≥ 0`. -/
  actuatorBound_nonneg : 0 ≤ d.actuatorBound
  /-- The constant of the frozen quadratic form of the reference profile is nonnegative:
  `c_3' ≥ 0`. -/
  modelFormBound_nonneg : 0 ≤ d.modelFormBound
  /-- The constant `c_3` of the frozen quadratic form of the approximate profile dominates the
  constants of the reference profile and of the shift: `c_3' + c_3'' ≤ c_3`. -/
  formBound_ge : d.modelFormBound + d.formShift ≤ d.formBound
  /-- The size `ε` of the perturbation is nonnegative: `ε ≥ 0`. -/
  sizeBound_nonneg : 0 ≤ d.sizeBound
  /-- The bound `M` for the supremum in time of the perturbation is positive: `M > 0`. -/
  supBound_pos : 0 < d.supBound
  /-- The period `S` is a continuous function on the parameter set `K`. -/
  period_continuous : ContinuousOn d.period d.params
  /-- The period is positive: `S(α) > 0` for every `α ∈ K`. -/
  period_pos : ∀ q ∈ d.params, 0 < d.period q
  /-- The period is bounded: `S(α) ≤ S_max` for every `α ∈ K`. -/
  period_le : ∀ q ∈ d.params, d.period q ≤ d.periodMax
  /-- The integer `m` is positive: `m > 0`. -/
  twist_pos : 0 < d.twist
  /-- Either `m = 1`, or `m = 2` and `Γ` contains a pair `(R, 1/2)`, a symmetry that shifts the time
  by half a period. -/
  twist_mem : d.twist = 1 ∨ (d.twist = 2 ∧ ∃ Q, (Q, (1 / 2 : ℝ)) ∈ d.symmetries)
  /-- The coefficients `β^a` of the force are a continuous function of the parameter on `K`. -/
  multiplier_continuous : ContinuousOn d.multiplier d.params
  /-- The target values `ℓ̄` of the constraints are a continuous function of the parameter on
  `K`. -/
  target_continuous : ContinuousOn d.target d.params
  /-- The approximate profile `W^a_α(θ, y)` is continuously differentiable as a function of
  `(α, θ, y)` on `ℝ^k × ℝ × ℝ³`. -/
  profile_smooth : ContDiff ℝ 1 (fun z : (Fin k → ℝ) × ℝ × Space => d.profile z.1 z.2.1 z.2.2)
  /-- For every parameter `α`, in `K` or not, `W^a_α` has period `1` in the time `θ`. -/
  profile_periodic : ∀ q, IsTimePeriodic (d.profile q)
  /-- The approximate profile is divergence free: `div W^a_α(θ) = 0` at every point, for every
  `α ∈ K` and every time `θ`. -/
  profile_divergence : ∀ q ∈ d.params, ∀ σ y, divergenceAt (d.profile q σ) y = 0
  /-- The approximate profile, its gradient and its weak second derivative decay:
  `|W^a_α| ≤ C_a (1 + |y|)^{-1}`, `|∇W^a_α| ≤ C_a (1 + |y|)^{-2}` and `|H_α| ≤ C_a (1 + |y|)^{-3}`
  at every `(θ, y)`, for every `α ∈ K`. -/
  profile_decay : ∀ q ∈ d.params, ∀ σ y, ‖d.profile q σ y‖ ≤ d.decay / (1 + ‖y‖) ∧
    ‖fderiv ℝ (d.profile q σ) y‖ ≤ d.decay / (1 + ‖y‖) ^ 2 ∧
    ‖d.profileSecondDeriv q σ y‖ ≤ d.decay / (1 + ‖y‖) ^ 3
  /-- For every `α ∈ K` the field `H_α` is almost everywhere strongly measurable as a function of
  `(θ, y)`. -/
  profileSecondDeriv_measurable : ∀ q ∈ d.params,
    AEStronglyMeasurable (fun z : ℝ × Space => d.profileSecondDeriv q z.1 z.2) volume
  /-- For every `α ∈ K` the field `H_α` has period `1` in `θ`. -/
  profileSecondDeriv_periodic : ∀ q ∈ d.params, IsTimePeriodic (d.profileSecondDeriv q)
  /-- For every `α ∈ K` and every time `θ`, the field `H_α(θ)` is the weak derivative of
  `∇W^a_α(θ)`: the second derivatives of `W^a_α(θ)` in `y`, in the sense of distributions, are the
  locally integrable functions `H_α(θ)`. -/
  profileSecondDeriv_weak : ∀ q ∈ d.params, ∀ σ, ∀ j : Fin 3,
    IsWeakGradient (fun y => fderiv ℝ (d.profile q σ) y (unitVector j))
      (fun y => (d.profileSecondDeriv q σ y).flip (unitVector j))
  /-- The approximate profile has the symmetries of `Γ`: `W^a_α(θ + θ₀, R y) = R W^a_α(θ, y)` for
  every `(R, θ₀) ∈ Γ`, every `α ∈ K` and every `(θ, y)`. -/
  profile_invariant : ∀ q ∈ d.params, ∀ γ ∈ d.symmetries, ∀ σ y,
    d.profile q (σ + γ.2) (γ.1 y) = γ.1 (d.profile q σ y)
  /-- For every `α ∈ K` the field `g_α` is almost everywhere strongly measurable as a function of
  `(θ, y)`. -/
  pressureGrad_measurable : ∀ q ∈ d.params,
    AEStronglyMeasurable (fun z : ℝ × Space => d.pressureGrad q z.1 z.2) volume
  /-- For every `α ∈ K` the field `g_α` has period `1` in `θ`. -/
  pressureGrad_periodic : ∀ q ∈ d.params, IsTimePeriodic (d.pressureGrad q)
  /-- For every `α ∈ K` the field `g_α` vanishes modulo gradients: its integral over `ℝ × ℝ³`
  against every smooth, compactly supported, divergence-free field of `(θ, y)` is zero. -/
  pressureGrad_orthogonal : ∀ q ∈ d.params, ∀ φ, IsSpaceTimeTestField φ →
    ∫ z : ℝ × Space, inner ℝ (d.pressureGrad q z.1 z.2) (φ z.1 z.2) = 0
  /-- Each forcing field `b_i` is almost everywhere strongly measurable as a function of
  `(θ, y)`. -/
  actuator_measurable : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.actuator i z.1 z.2) volume
  /-- Each forcing field `b_i` has period `1` in `θ`. -/
  actuator_periodic : ∀ i, IsTimePeriodic (d.actuator i)
  /-- Each forcing field has the symmetries of `Γ`: `b_i(θ + θ₀, R y) = R b_i(θ, y)` for almost
  every `(θ, y)` and every `(R, θ₀) ∈ Γ`. -/
  actuator_invariant : ∀ i, ∀ γ ∈ d.symmetries, ∀ᵐ z : ℝ × Space,
    d.actuator i (z.1 + γ.2) (γ.1 z.2) = γ.1 (d.actuator i z.1 z.2)
  /-- The forcing fields are bounded in `H`: `∑_i ‖b_i‖_H^2 ≤ b_*^2`. -/
  actuator_norm : ∑ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) ≤
    ENNReal.ofReal (d.actuatorBound ^ 2)
  /-- Each constraint field `Ξ_i`, a field of `3 × 3` matrices, is almost everywhere strongly
  measurable as a function of `(θ, y)`. -/
  pin_measurable : ∀ i, AEStronglyMeasurable (fun z : ℝ × Space => d.pin i z.1 z.2) volume
  /-- Each constraint field is square integrable over one period and `ℝ³`: `‖Ξ_i‖_H < ∞`. -/
  pin_finite : ∀ i, periodLIntegral (fun σ y => matSq (d.pin i σ y)) < ⊤
  /-- For every `α ∈ K` the reference profile `W^r_α(θ, y)` is continuously differentiable in
  `(θ, y)`. -/
  model_smooth : ∀ q ∈ d.params, ContDiff ℝ 1 (fun z : ℝ × Space => d.model q z.1 z.2)
  /-- For every `α ∈ K` the reference profile `W^r_α` has period `1` in `θ`. -/
  model_periodic : ∀ q ∈ d.params, IsTimePeriodic (d.model q)
  /-- **The reference profile is close to the approximate profile, for every perturbation.** For
  every `α ∈ K` and every perturbation `v` (`IsPerturbation`, with the period `S(α)` and the
  symmetries `Γ`): `‖((W^a_α - W^r_α)·∇)v + (v·∇)(W^a_α - W^r_α)‖_H^2 ≤ c_r^2 ‖v‖_w^2`. -/
  gap_transfer : ∀ q ∈ d.params, ∀ v G H g, IsPerturbation d.symmetries (d.period q) v G H g →
    periodLIntegral (fun σ y => ‖G σ y (d.profile q σ y - d.model q σ y)
      + (fderiv ℝ (d.profile q σ) y - fderiv ℝ (d.model q σ) y) (v σ y)‖ ^ 2) ≤
      ENNReal.ofReal (d.gapSize ^ 2 * weightedEnergy d.weightFn G H)
  /-- **The shift of the frozen quadratic form, an estimate for every field of a class.** For every
  `α ∈ K`, every time `θ` and every field `u` of the class of `frozen_form` (`IsProfileField`):
  `Q(W^a_α(θ), u) - Q(W^r_α(θ), u) ≥ -c_3'' |u|_w^2`, where
  `Q(W, u) = ∫ (|Δu|^2 + (1/4) |∇u|^2) dy - ∫ ((W·∇)u + (u·∇)W)·Δu dy` and
  `|u|_w^2 = ∫ (|Δu|^2 + w |∇u|^2) dy`. -/
  form_shift : ∀ q ∈ d.params, ∀ σ w G H, IsProfileField d.symmetries w G H →
    -d.formShift * stationaryEnergy d.weightFn G H ≤
      frozenForm (d.profile q σ) w G H - frozenForm (d.model q σ) w G H
  /-- Each field `e_a` is almost everywhere strongly measurable as a function of `(θ, y)`. -/
  rowField_measurable : ∀ a, AEStronglyMeasurable (fun z : ℝ × Space => d.rowField a z.1 z.2) volume
  /-- Each field `e_a` has period `1` in `θ`. -/
  rowField_periodic : ∀ a, IsTimePeriodic (d.rowField a)
  /-- Each field `e_a` is square integrable over one period and `ℝ³`: `‖e_a‖_H < ∞`. -/
  rowField_finite : ∀ a, periodLIntegral (fun σ y => ‖d.rowField a σ y‖ ^ 2) < ⊤
  /-- The fields `e_a` are orthonormal in `H`: `⟨e_a, e_b⟩_H = 1` if `a = b` and `⟨e_a, e_b⟩_H = 0`
  otherwise. -/
  rowField_orthonormal : ∀ a b, periodPairing (d.rowField a) (d.rowField b) = if a = b then 1 else 0
  /-- The weights of the seminorm `[F]` are nonnegative: `τ_a ≥ 0` for every `a`. -/
  rowWeight_nonneg : ∀ a, 0 ≤ d.rowWeight a
  /-- The weights of the seminorm `[F]` are bounded: `τ_a ≤ c_0^2` for every `a`. -/
  rowWeight_le : ∀ a, d.rowWeight a ≤ d.rowBound ^ 2
  /-- **The coercive estimate, for every perturbation.** For every `α ∈ K`, every perturbation `v`
  (`IsPerturbation`, with the period `S(α)` and the symmetries `Γ`), every `β ∈ ℝ^k` and every
  `F ∈ H` of period `1` that is equal to `T_{S(α)} v + (W^r_α·∇)v + (v·∇)W^r_α + ∑_i β_i b_i` modulo
  gradients: `(‖v‖_w^2 + ω^2 |β|^2)^{1/2} ≤ c_1 ‖F‖_H + [F] + c_2 |ℓ(v)|`. Here
  `T_S = (1/S) ∂_θ + 1/2 + (1/2) y·∇ - Δ`. The equations are linearized at the reference profile. -/
  coercive : ∀ q ∈ d.params, ∀ v G H g, IsPerturbation d.symmetries (d.period q) v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide (d.model q) d.actuator κ v G g F →
      Real.sqrt (weightedEnergy d.weightFn G H + d.multiplierWeight ^ 2 * ∑ i, κ i ^ 2) ≤
        d.coerciveL2 * periodNorm F + d.rows F + d.coercivePin * vecNorm (fun i => pinValue (d.pin i) G)
  /-- **The frozen quadratic form of the reference profile, an estimate for every field of a
  class.** For every `α ∈ K`, every time `θ` and every divergence-free field `u` on `ℝ³` with weak
  first and second derivatives, `u ∈ L⁶`, `∇u ∈ L²` and `Δu ∈ L²`, that is invariant under the
  symmetries `(R, 0) ∈ Γ` (`IsProfileField`):
  `∫ (|Δu|^2 + (1/4) |∇u|^2) dy - ∫ ((W^r_α(θ)·∇)u + (u·∇)W^r_α(θ))·Δu dy ≥ -c_3' |u|_w^2`, where
  `|u|_w^2 = ∫ (|Δu|^2 + w |∇u|^2) dy`. -/
  frozen_form : ∀ q ∈ d.params, ∀ σ w G H, IsProfileField d.symmetries w G H →
    -d.modelFormBound * stationaryEnergy d.weightFn G H ≤ frozenForm (d.model q σ) w G H
  /-- The two bounds of the residual are nonnegative: `δ(α) ≥ 0` and `δ_0(α) ≥ 0` for every
  `α ∈ K`. -/
  defect_nonneg : ∀ q ∈ d.params, 0 ≤ d.defectBound q ∧ 0 ≤ d.defectRowBound q
  /-- The residual of the approximate profile is bounded in `H`: `‖F^a_α‖_H^2 ≤ δ(α)^2` for every
  `α ∈ K`. Here `F^a_α = T_{S(α)} W^a_α + (W^a_α·∇)W^a_α + ∑_i β^a_i(α) b_i + g_α`, computed at
  every point with the trace of `H_α` as the Laplacian (`ExtendedCertificateData.defect`). -/
  defect_l2 : ∀ q ∈ d.params,
    periodLIntegral (fun σ y => ‖d.defect q σ y‖ ^ 2) ≤ ENNReal.ofReal (d.defectBound q ^ 2)
  /-- The seminorm of the residual is bounded: `[F^a_α] ≤ δ_0(α)` for every `α ∈ K`. -/
  defect_rows : ∀ q ∈ d.params, d.rows (d.defect q) ≤ d.defectRowBound q
  /-- The bound of the residual is bounded on the parameter set: `δ(α) ≤ δ_max` for every
  `α ∈ K`. -/
  defect_le : ∀ q ∈ d.params, d.defectBound q ≤ d.defectMax
  /-- The residual and the gap of the constraints are small compared with `ε`:
  `c_1 δ(α) + δ_0(α) + c_2 |ℓ̄(α) - ℓ(W^a_α)| ≤ (1 - ϑ) ε` for every `α ∈ K`. -/
  size : ∀ q ∈ d.params, d.coerciveL2 * d.defectBound q + d.defectRowBound q
    + d.coercivePin * vecNorm (d.targetGap q) ≤ (1 - d.transferLoss) * d.sizeBound
  /-- The first smallness condition: `2 c_L c_w M < 1`, where `c_w = (4π w_*^{1/2})^{-1/2}`
  (`supBoundFactor`). -/
  small_first : 2 * d.coerciveTotal * supBoundFactor d.weight * d.supBound < 1
  /-- The second smallness condition: `4 ε^2 (1/w_* + (2 S_max/m)(c_3 + b_*/ω + 1/c_L)) ≤ M^2`. -/
  small_second : 4 * d.sizeBound ^ 2 * ((1 / d.weight + 2 * (d.periodMax / d.twist) * d.formBound)
      + 2 * (d.periodMax / d.twist) * (d.actuatorBound / d.multiplierWeight)
      + 2 * (d.periodMax / d.twist) / d.coerciveTotal) ≤ d.supBound ^ 2
  /-- The third smallness condition:
  `4 ε^2 (1/w_* + (2 S_max/m) c_3) + (4 S_max/m) ε (δ_max + 2 c_w ε M + (2 b_*/ω) ε) ≤ M^2`. -/
  small_third : 4 * (1 / d.weight + 2 * (d.periodMax / d.twist) * d.formBound) * d.sizeBound ^ 2
    + 4 * (d.periodMax / d.twist) * d.sizeBound * (d.defectMax
      + 2 * supBoundFactor d.weight * d.sizeBound * d.supBound
      + 2 * (d.actuatorBound / d.multiplierWeight) * d.sizeBound) ≤ d.supBound ^ 2
  /-- The matrix `V` is invertible. -/
  frame_unit : IsUnit d.frame
  /-- For every `j ∈ J` and every `α ∈ K` the adjoint field `ψ_{α,j}` is almost everywhere strongly
  measurable as a function of `(θ, y)`. -/
  adjoint_measurable : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params,
    AEStronglyMeasurable (fun z : ℝ × Space => d.adjoint j q z.1 z.2) volume
  /-- For every `j ∈ J` and every `α ∈ K` the adjoint field `ψ_{α,j}` has period `1` in `θ`. -/
  adjoint_periodic : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, IsTimePeriodic (d.adjoint j q)
  /-- The adjoint fields are bounded in `L²` at every time: `∫ |ψ_{α,j}(θ, y)|^2 dy ≤ n_j^2` for
  every `j ∈ J`, every `α ∈ K` and every `θ`, with the numbers `n_j` of the data (`adjointL2`). -/
  adjoint_l2 : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ σ,
    ∫⁻ y, ENNReal.ofReal (‖d.adjoint j q σ y‖ ^ 2) ≤ ENNReal.ofReal (d.adjointL2 j ^ 2)
  /-- The bounds of the adjoint fields are nonnegative: `n_j ≥ 0` for every `j ∈ J`. -/
  adjointL2_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointL2 j
  /-- The constants `a_j` of the estimate `adjoint_defect` are nonnegative: `a_j ≥ 0` for every
  `j ∈ J`. -/
  adjointDefect_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointDefect j
  /-- The constants `ã_j` of the estimate `adjoint_quadratic` are nonnegative: `ã_j ≥ 0` for every
  `j ∈ J`. -/
  adjointQuad_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointQuad j
  /-- **The quadratic term against the adjoint fields, for every perturbation.** For every `j ∈ J`,
  every `α ∈ K` and every perturbation `v` (`IsPerturbation`, with the period `S(α)` and the
  symmetries `Γ`): `|⟨(v·∇)v, ψ_{α,j}⟩_H| ≤ ã_j ‖v‖_w^2`. -/
  adjoint_quadratic : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ v G H g,
    IsPerturbation d.symmetries (d.period q) v G H g →
      |periodPairing (fun σ y => G σ y (v σ y)) (d.adjoint j q)| ≤
        d.adjointQuad j * weightedEnergy d.weightFn G H
  /-- **The adjoint fields solve the adjoint problem approximately, for every perturbation.** For
  every `j ∈ J`, every `α ∈ K`, every perturbation `v` (`IsPerturbation`, with the period `S(α)` and
  the symmetries `Γ`) and every `F ∈ H` of period `1` that is equal to
  `T_{S(α)} v + (W^a_α·∇)v + (v·∇)W^a_α` modulo gradients:
  `|⟨F, ψ_{α,j}⟩_H - (Y(α) ℓ(v))_j| ≤ a_j ‖v‖_w`. -/
  adjoint_defect : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ v G H g,
    IsPerturbation d.symmetries (d.period q) v G H g → ∀ F : ℝ → Space → Space,
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide (d.profile q) d.actuator 0 v G g F →
      |periodPairing F (d.adjoint j q) - ∑ l, d.coupling q j l * pinValue (d.pin l) G| ≤
        d.adjointDefect j * Real.sqrt (weightedEnergy d.weightFn G H)
  /-- The offset of the coordinates in `J`: for every `j ∈ J` and every `α ∈ K`,
  `|V_j·β^a(α) - ⟨F^a_α, ψ_{α,j}⟩_H - (Y(α)(ℓ̄(α) - ℓ(W^a_α)))_j - d_j α_j| ≤ o_j`. -/
  adjoint_offset : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params,
    |d.adjustedMultiplier q j - d.scale j * q j| ≤ d.adjointOffset j
  /-- The inclusion inequality of the coordinates in `J`: for every `j ∈ J` and every `α ∈ K`,
  `ã_j (2ε)^2 + 2ε (a_j^2 + |⟨b, ψ_{α,j}⟩_H - V_j|^2 / ω^2)^{1/2} + o_j ≤ |d_j| ϱ_j`, where
  `⟨b, ψ⟩_H` is the vector of the pairings `⟨b_i, ψ⟩_H`. -/
  adjoint_inclusion : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params,
    d.adjointQuad j * (2 * d.sizeBound) ^ 2 + 2 * d.sizeBound * Real.sqrt (d.adjointDefect j ^ 2
      + (vecNorm (d.actuatorAdjointError q j) / d.multiplierWeight) ^ 2) + d.adjointOffset j ≤
      |d.scale j| * d.radius j
  /-- The constant `a_*` of the coordinates outside `J` is nonnegative: `a_* ≥ 0`. -/
  stiffNorm_nonneg : 0 ≤ d.stiffNorm
  /-- The columns of `V` outside `J` are bounded: `∑_{j ∉ J} (V_j·x)^2 ≤ a_*^2 |x|^2` for every
  `x ∈ ℝ^k`. -/
  stiff_norm : ∀ x : Fin k → ℝ, ∑ j ∈ d.adjointSetᶜ, (∑ i, d.frame i j * x i) ^ 2 ≤
    d.stiffNorm ^ 2 * ∑ i, x i ^ 2
  /-- The offset of the coordinates outside `J`: `(∑_{j ∉ J} (V_j·β^a(α) - d_j α_j)^2)^{1/2} ≤ o_*`
  for every `α ∈ K`. -/
  stiff_offset : ∀ q ∈ d.params, Real.sqrt (∑ j ∈ d.adjointSetᶜ,
    (∑ i, d.frame i j * d.multiplier q i - d.scale j * q j) ^ 2) ≤ d.stiffOffset
  /-- The inclusion inequality of the coordinates outside `J`: `2 ε a_*/ω + o_* ≤ ϱ_*`. -/
  stiff_inclusion : 2 * d.sizeBound * d.stiffNorm / d.multiplierWeight + d.stiffOffset ≤ d.stiffRadius
  /-- The nondegeneracy condition: `4 ε^2 / w_* < ‖∇W^a_α‖_H^2` for every `α ∈ K`. -/
  nontrivial : ∀ q ∈ d.params, 4 * d.sizeBound ^ 2 / d.weight <
    (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile q σ) y))).toReal

/-- **The certificate hypothesis, second form**: there are a number `k` of parameters and data `d`
of the structure `ExtendedCertificateData` that satisfy the conditions `IsExtendedCertificate`. It
is a proposition that Lean does not prove: the library contains no such data. Every theorem that has
it as its hypothesis is an implication. -/
def ExtendedCertificateHypothesis : Prop :=
  ∃ (k : ℕ) (d : ExtendedCertificateData k), IsExtendedCertificate d

namespace ExtendedCertificateData

variable {k : ℕ} (d : ExtendedCertificateData k)

def withUnitWeight : ExtendedCertificateData k :=
  { d with
    actuator := fun i σ y => (1 / d.multiplierWeight) • d.actuator i σ y
    multiplier := fun q i => d.multiplierWeight * d.multiplier q i
    multiplierWeight := 1
    actuatorBound := d.actuatorBound / d.multiplierWeight
    frame := (1 / d.multiplierWeight) • d.frame
    stiffNorm := d.stiffNorm / d.multiplierWeight }

def atProfile : ExtendedCertificateData k :=
  { d with
    model := d.profile
    gapSize := 0
    formShift := 0
    coerciveL2 := d.coerciveL2 / (1 - d.transferLoss)
    coercivePin := d.coercivePin / (1 - d.transferLoss)
    rowWeight := fun a => d.rowWeight a / (1 - d.transferLoss) ^ 2
    rowBound := d.rowBound / (1 - d.transferLoss)
    modelFormBound := d.formBound
    defectRowBound := fun q => d.defectRowBound q / (1 - d.transferLoss) }

end ExtendedCertificateData

end Breakdown
