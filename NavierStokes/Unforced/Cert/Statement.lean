/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Defs

/-!
# The certificate in its first form: data, conditions and the hypothesis

A certificate is what must be given, and what must be checked, so that a fixed point argument around
an approximate profile yields a weak profile. It consists of the data `Breakdown.CertificateData`
for `k` parameters and the 49 conditions `Breakdown.IsCertificate` on them, and
`Breakdown.CertificateHypothesis` says that such data exist. Lean proves `IsCertificate` for no
data, so every theorem with this hypothesis, such as `Breakdown.certificate_orbit_proved`, is an
implication. The auxiliary definitions are used widely: `Breakdown.periodLIntegral` alone in 206
other modules.

## Motivation

What must be given, and what must be checked, so that a fixed point argument around an
approximate profile yields a weak profile? This module states one answer: the data of a
certificate, its 49 conditions, and the hypothesis `CertificateHypothesis` of the headline
theorem `certificate_orbit` (question `unforced`), chain certificate. Its auxiliary
definitions, the integrals over a period and the class of perturbations, are used by the
chains coercive, cell and fractional as well.

## The idea

The time `θ` is the time of the profile divided by its period, so every field has period
one in `θ`. For each parameter `p` of a box in `ℝᵏ` the data give a period, an approximate
profile `W` with a pressure, and the coefficients of `k` given forces (the actuators); there
are `k` constraint fields (the pins) with target values. A perturbation `v`
(`IsPerturbation`) is a field of period one with weak first and second derivatives and a
field `g` in the role of `(1/P) ∂_θ v + ½ v + ½ (y·∇)v`. Its right side `F` (`IsRightSide`) is
`g - Δv + (W·∇)v + (v·∇)W + ∑ᵢ κᵢ bᵢ` modulo gradients. The main condition, `coercive`, bounds
the weighted energy of `v` and `|κ|` by norms of `F` and by the pin values of `v`. The
condition `frozen_form` is a lower bound of a quadratic form at a fixed time. The other
conditions bound the residual of `W` (`defectField`), ask for symmetries, and are
inequalities between the constants: three smallness conditions, the slope and inclusion
conditions that keep a map of the box inside the box, and a condition that excludes the zero
solution.

## Main results

The module has only definitions: 24 of them, no theorem.

* **definition** `Breakdown.CertificateData`, `Breakdown.CertificateData.box`: the data for
  `k` parameters (31 fields) and the box `center ± radius` of parameters. Data only.
* **definition** `Breakdown.IsCertificate`: the 49 conditions on the data. Two of them are
  estimates for every field of a class: `coercive`, for every perturbation, and
  `frozen_form`, for every field of the class `IsProfileField` at a fixed time.
* **definition** `Breakdown.CertificateHypothesis`: there are `k` and data `d` with
  `IsCertificate d`.
* **definition** `Breakdown.IsPerturbation`, `Breakdown.IsRightSide`: the class of
  perturbations (17 conditions: measurability, period one, weak derivatives, zero divergence,
  integrability, the weak transport identity, invariance under the symmetries), and the
  relation between a perturbation and its right side, tested against divergence-free fields.
* **definition** `Breakdown.IsProfileField`, `Breakdown.frozenForm`,
  `Breakdown.stationaryEnergy`: the class of fields at one time, the quadratic form
  `∫ |Δu|² + ¼ ∫ |∇u|² - ∫ ((W·∇)u + (u·∇)W)·Δu`, and the energy `∫ |Δu|² + ∫ w |∇u|²`.
* **definition** `Breakdown.defectField`: the residual of the approximate profile,
  `(1/P) ∂_θ W + ½ W + ½ (y·∇)W - ΔW + (W·∇)W + ∑ᵢ λᵢ bᵢ + ∇q`, at each point.
* **definition** `Breakdown.weightedEnergy`, `Breakdown.pinValue`,
  `Breakdown.supBoundFactor`: the integral of `|Δv|² + w |∇v|²` over a period and `ℝ³`; the
  pairing of a gradient with a constraint field over a period; the constant
  `(4π √w₀)^(-1/2)`.
* **definition** `Breakdown.periodLIntegral`, `Breakdown.periodBallLIntegral`,
  `Breakdown.periodNorm`, `Breakdown.periodBallNorm`, `Breakdown.IsTimePeriodic`: integrals
  and `L²` norms over one period and `ℝ³`, or a ball, and the property of period one.

The other 6 definitions are `Symmetry`, `matSq`, `matInner`, `secondDerivTrace`, `vecNorm`
and `IsSpaceTimeTestVector`.

## Relations

The module imports only `NavierStokes.Unforced.Defs`. `NavierStokes.Unforced.Cert.Basic`
builds the spaces and operators of the fixed point on these data, and
`NavierStokes.Unforced.Cert.CoerciveStatement` restates the condition `coercive`.
`Breakdown.CertificateHypothesis` is the hypothesis of `Breakdown.certificate_orbit_proved`
and of `Breakdown.certificate_orbit`. The auxiliary definitions, such as
`Breakdown.IsPerturbation` and `Breakdown.periodLIntegral`, are used in more than 200
modules. This is the earlier of the two forms of a certificate. The second form, which the authors
relate to the paper, is in `NavierStokes.Unforced.Cert.ExtendedStatement`; the library proves no
implication between the two forms.

## What stays open

Everything that the conditions ask. `IsCertificate` is a hypothesis: Lean proves it for no
data, the library contains no data, and the certificate of the paper is not released. The
conditions `coercive` and `frozen_form` quantify over all fields of a class, so they are not
finite checks as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

abbrev Symmetry := (Space ≃ₗᵢ[ℝ] Space) × ℝ

def matSq (G : Space →L[ℝ] Space) : ℝ := ∑ i : Fin 3, ‖G (unitVector i)‖ ^ 2

def matInner (G K : Space →L[ℝ] Space) : ℝ :=
  ∑ i : Fin 3, inner ℝ (G (unitVector i)) (K (unitVector i))

def secondDerivTrace (H : Space →L[ℝ] Space →L[ℝ] Space) : Space :=
  ∑ j : Fin 3, H (unitVector j) (unitVector j)

def periodLIntegral (f : ℝ → Space → ℝ) : ℝ≥0∞ :=
  ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (f σ y)

def periodBallLIntegral (r : ℝ) (f : ℝ → Space → ℝ) : ℝ≥0∞ :=
  ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y in Metric.closedBall (0 : Space) r, ENNReal.ofReal (f σ y)

def periodNorm (F : ℝ → Space → Space) : ℝ :=
  Real.sqrt (periodLIntegral (fun σ y => ‖F σ y‖ ^ 2)).toReal

def periodBallNorm (r : ℝ) (F : ℝ → Space → Space) : ℝ :=
  Real.sqrt (periodBallLIntegral r (fun σ y => ‖F σ y‖ ^ 2)).toReal

def vecNorm {k : ℕ} (x : Fin k → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

def IsTimePeriodic {β : Type*} (f : ℝ → Space → β) : Prop := ∀ σ y, f (σ + 1) y = f σ y

def IsSpaceTimeTestVector (φ : ℝ → Space → Space) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × Space => φ z.1 z.2) ∧
    HasCompactSupport (fun z : ℝ × Space => φ z.1 z.2)

/-- A perturbation: a field `v` of period one with weak derivatives `G`, `H` and a transport term
`g`. The 17 conditions say that all four are measurable and of period one, that at almost every time
`G` is the weak gradient of `v`, with zero trace, `H` is the weak derivative of `G` and `∫ |v|⁶` is
finite, that `matSq G`, `|tr H|²`, `|g|²` have finite integrals over a period and `ℝ³`, that `g` is
`(1/P)∂_σ v + ½ v + ½(y·∇)v` weakly, and that `v(σ + θ₀, R y) = R v(σ, y)` almost everywhere for
`(R, θ₀)` in `Γ`. The clause `coercive` of `IsCertificate` quantifies over perturbations. -/
structure IsPerturbation (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (g : ℝ → Space → Space) : Prop where
  measurable_velocity : AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume
  measurable_gradient : AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume
  measurable_secondDeriv : AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume
  measurable_derivative : AEStronglyMeasurable (fun z : ℝ × Space => g z.1 z.2) volume
  periodic_velocity : IsTimePeriodic v
  periodic_gradient : IsTimePeriodic G
  periodic_secondDeriv : IsTimePeriodic H
  periodic_derivative : IsTimePeriodic g
  weak_gradient : ∀ᵐ σ, IsWeakGradient (v σ) (G σ)
  weak_secondDeriv : ∀ᵐ σ, ∀ j : Fin 3,
    IsWeakGradient (fun y => G σ y (unitVector j)) (fun y => (H σ y).flip (unitVector j))
  divergence_free : ∀ᵐ σ, ∀ᵐ y, ∑ i : Fin 3, (G σ y (unitVector i)) i = 0
  sixth_power : ∀ᵐ σ, ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6) < ⊤
  gradient_finite : periodLIntegral (fun σ y => matSq (G σ y)) < ⊤
  sumSecondPartials_finite : periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2) < ⊤
  derivative_finite : periodLIntegral (fun σ y => ‖g σ y‖ ^ 2) < ⊤
  transport : ∀ φ, IsSpaceTimeTestVector φ →
    ∫ z : ℝ × Space, inner ℝ (v z.1 z.2) (-(1 / P) • deriv (fun s => φ s z.2) z.1 - φ z.1 z.2
      - (1 / 2 : ℝ) • fderiv ℝ (φ z.1) z.2 z.2) = ∫ z : ℝ × Space, inner ℝ (g z.1 z.2) (φ z.1 z.2)
  invariant : ∀ γ ∈ Γ, ∀ᵐ z : ℝ × Space, v (z.1 + γ.2) (γ.1 z.2) = γ.1 (v z.1 z.2)

def IsRightSide {k : ℕ} (W : ℝ → Space → Space) (b : Fin k → ℝ → Space → Space) (κ : Fin k → ℝ)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)) (g F : ℝ → Space → Space) :
    Prop :=
  ∀ φ, IsSpaceTimeTestField φ →
    ∫ z : ℝ × Space, inner ℝ (F z.1 z.2) (φ z.1 z.2) =
      ∫ z : ℝ × Space, (inner ℝ (g z.1 z.2 + G z.1 z.2 (W z.1 z.2) + fderiv ℝ (W z.1) z.2 (v z.1 z.2)
        + ∑ i, κ i • b i z.1 z.2) (φ z.1 z.2) + matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2))

def weightedEnergy (w : Space → ℝ) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  (periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w y * matSq (G σ y))).toReal

def pinValue (χ G : ℝ → Space → (Space →L[ℝ] Space)) : ℝ :=
  ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, matInner (G σ y) (χ σ y)

structure IsProfileField (Γ : Set Symmetry) (w : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : Prop where
  weak_gradient : IsWeakGradient w G
  weak_secondDeriv : ∀ j : Fin 3,
    IsWeakGradient (fun y => G y (unitVector j)) (fun y => (H y).flip (unitVector j))
  divergence_free : ∀ᵐ y, ∑ i : Fin 3, (G y (unitVector i)) i = 0
  sixth_power : ∫⁻ y, ENNReal.ofReal (‖w y‖ ^ 6) < ⊤
  gradient_finite : ∫⁻ y, ENNReal.ofReal (matSq (G y)) < ⊤
  sumSecondPartials_finite : ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H y)‖ ^ 2) < ⊤
  invariant : ∀ γ ∈ Γ, γ.2 = 0 → ∀ᵐ y, w (γ.1 y) = γ.1 (w y)

def frozenForm (W : Space → Space) (w : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  (∫ y, ‖secondDerivTrace (H y)‖ ^ 2) + (1 / 4 : ℝ) * (∫ y, matSq (G y))
    + ∫ y, inner ℝ (G y (W y) + fderiv ℝ W y (w y)) (-secondDerivTrace (H y))

def stationaryEnergy (w : Space → ℝ) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) : ℝ :=
  (∫ y, ‖secondDerivTrace (H y)‖ ^ 2) + ∫ y, w y * matSq (G y)

def defectField {k : ℕ} (P : ℝ) (W : ℝ → Space → Space) (q : ℝ → Space → ℝ)
    (b : Fin k → ℝ → Space → Space) (lam : Fin k → ℝ) (σ : ℝ) (y : Space) : Space :=
  (1 / P) • deriv (fun s => W s y) σ + (1 / 2 : ℝ) • W σ y + (1 / 2 : ℝ) • fderiv ℝ (W σ) y y
    - sumSecondPartialsAt (W σ) y + advectionAt (W σ) y + ∑ i, lam i • b i σ y + gradientAt (q σ) y

def supBoundFactor (w₀ : ℝ) : ℝ := 1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt w₀))

/-- The data of a certificate in its first form, for `k` parameters. In the letters that the
comments of `IsCertificate` use: the set `Γ` of symmetries (`symmetries`), each a pair `(R, θ₀)` of
a linear isometry of `ℝ³` and a shift of the time; the box `K` of parameters (`box`) with centre `c`
and half-widths `ϱ_i` (`center`, `radius`); for each parameter `α` the period `S(α)` with its bound
`S_max`, the approximate profile `W^a_α` (`profile`) with a pressure `q_α`, the coefficients
`β^a(α)` of the force (`multiplier`) and the target values `ℓ̄(α)` of the constraints (`target`);
the forcing fields `b_i` (`actuator`) and the constraint fields `Ξ_i` (`pin`); the slope matrix `A`
with a matrix `B` and offsets `o_j` (`slope`, `slopeInverse`, `slopeOffset`); the weight `w` with
its bounds `w_*` and `w_max`; the radius `r_b` of a ball (`ballRadius`); and the constants of the
conditions. The time `θ` is the time of the profile divided by its period, so that the fields are to
have period `1` in `θ`. This structure is data only and asserts nothing. -/
structure CertificateData (k : ℕ) where
  symmetries : Set Symmetry
  center : Fin k → ℝ
  radius : Fin k → ℝ
  period : (Fin k → ℝ) → ℝ
  profile : (Fin k → ℝ) → ℝ → Space → Space
  pressure : (Fin k → ℝ) → ℝ → Space → ℝ
  multiplier : (Fin k → ℝ) → Fin k → ℝ
  target : (Fin k → ℝ) → Fin k → ℝ
  actuator : Fin k → ℝ → Space → Space
  pin : Fin k → ℝ → Space → (Space →L[ℝ] Space)
  slope : Matrix (Fin k) (Fin k) ℝ
  slopeInverse : Matrix (Fin k) (Fin k) ℝ
  slopeOffset : Fin k → ℝ
  defectBound : (Fin k → ℝ) → ℝ
  defectBallBound : (Fin k → ℝ) → ℝ
  weight : ℝ
  weightFn : Space → ℝ
  weightMax : ℝ
  coerciveL2 : ℝ
  coerciveBall : ℝ
  coercivePin : ℝ
  coerciveTotal : ℝ
  ballRadius : ℝ
  decay : ℝ
  periodMax : ℝ
  twist : ℕ
  actuatorBound : ℝ
  formBound : ℝ
  defectMax : ℝ
  sizeBound : ℝ
  supBound : ℝ

def CertificateData.box {k : ℕ} (d : CertificateData k) : Set (Fin k → ℝ) :=
  Set.Icc (d.center - d.radius) (d.center + d.radius)

/-- **The conditions of a certificate, first form.** These are conditions under which a fixed point
argument around the approximate profiles gives a weak profile (`certificate_orbit`): for every
parameter `α` of the box `K`, a coercive estimate for the equations linearized at `W^a_α`, a lower
bound for a frozen quadratic form, bounds for the residual of `W^a_α`, and smallness, slope,
inclusion and nondegeneracy inequalities. Two fields are estimates for every field of a class:
`coercive` for every perturbation, and `frozen_form` for every field on `ℝ³` of the class
`IsProfileField`, at a fixed time. The other fields are conditions on the given fields and numbers.
In the comments `‖F‖_H` is the norm of `L²` over one period of `θ` and `ℝ³`, and `⟨F, G⟩_H` is its
inner product. This structure is a hypothesis: Lean proves it for no data, and the library contains
no data. -/
structure IsCertificate {k : ℕ} (d : CertificateData k) : Prop where
  /-- The half-widths of the box `K` of parameters are nonnegative: `ϱ_i ≥ 0` for every `i`. -/
  radius_nonneg : ∀ i, 0 ≤ d.radius i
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
  /-- The constant `c_1` of the coercive estimate is nonnegative: `c_1 ≥ 0`. -/
  coerciveL2_nonneg : 0 ≤ d.coerciveL2
  /-- The constant `c_b` of the ball term of the coercive estimate is nonnegative: `c_b ≥ 0`. -/
  coerciveBall_nonneg : 0 ≤ d.coerciveBall
  /-- The constant `c_2` of the constraint term of the coercive estimate is nonnegative:
  `c_2 ≥ 0`. -/
  coercivePin_nonneg : 0 ≤ d.coercivePin
  /-- The constant `c_L` dominates the first two constants of the coercive estimate:
  `c_1 + c_b ≤ c_L`. -/
  coerciveTotal_ge : d.coerciveL2 + d.coerciveBall ≤ d.coerciveTotal
  /-- The constant `c_L` is positive: `c_L > 0`. -/
  coerciveTotal_pos : 0 < d.coerciveTotal
  /-- The bound `b_*` of the forcing fields is nonnegative: `b_* ≥ 0`. -/
  actuatorBound_nonneg : 0 ≤ d.actuatorBound
  /-- The constant `c_3` of the frozen quadratic form is nonnegative: `c_3 ≥ 0`. -/
  formBound_nonneg : 0 ≤ d.formBound
  /-- The size `ε` of the perturbation is nonnegative: `ε ≥ 0`. -/
  sizeBound_nonneg : 0 ≤ d.sizeBound
  /-- The bound `M` for the supremum in time of the perturbation is positive: `M > 0`. -/
  supBound_pos : 0 < d.supBound
  /-- The period `S` is a continuous function on the box `K`. -/
  period_continuous : ContinuousOn d.period d.box
  /-- The period is positive: `S(α) > 0` for every `α ∈ K`. -/
  period_pos : ∀ p ∈ d.box, 0 < d.period p
  /-- The period is bounded: `S(α) ≤ S_max` for every `α ∈ K`. -/
  period_le : ∀ p ∈ d.box, d.period p ≤ d.periodMax
  /-- The integer `m` is positive: `m > 0`. -/
  twist_pos : 0 < d.twist
  /-- Either `m = 1`, or `m = 2` and `Γ` contains a pair `(R, 1/2)`, a symmetry that shifts the time
  by half a period. -/
  twist_mem : d.twist = 1 ∨ (d.twist = 2 ∧ ∃ Q, (Q, (1 / 2 : ℝ)) ∈ d.symmetries)
  /-- The coefficients `β^a` of the force are a continuous function of the parameter on `K`. -/
  multiplier_continuous : ContinuousOn d.multiplier d.box
  /-- The target values `ℓ̄` of the constraints are a continuous function of the parameter on
  `K`. -/
  target_continuous : ContinuousOn d.target d.box
  /-- The approximate profile `W^a_α(θ, y)` is twice continuously differentiable as a function of
  `(α, θ, y)` on `ℝ^k × ℝ × ℝ³`. -/
  profile_smooth : ContDiff ℝ 2 (fun q : (Fin k → ℝ) × ℝ × Space => d.profile q.1 q.2.1 q.2.2)
  /-- For every parameter `α`, in the box or not, `W^a_α` has period `1` in the time `θ`. -/
  profile_periodic : ∀ p, IsTimePeriodic (d.profile p)
  /-- The approximate profile is divergence free: `div W^a_α(θ) = 0` at every point, for every
  `α ∈ K` and every time `θ`. -/
  profile_divergence : ∀ p ∈ d.box, ∀ σ y, divergenceAt (d.profile p σ) y = 0
  /-- The approximate profile and its first two derivatives in `y` decay:
  `|∇^j W^a_α(θ, y)| ≤ C_a (1 + |y|)^{-1-j}` for `j = 0, 1, 2`, every `α ∈ K` and every `(θ, y)`. -/
  profile_decay : ∀ p ∈ d.box, ∀ σ y, ∀ j ≤ 2,
    ‖iteratedFDeriv ℝ j (d.profile p σ) y‖ ≤ d.decay / (1 + ‖y‖) ^ (j + 1)
  /-- The approximate profile has the symmetries of `Γ`: `W^a_α(θ + θ₀, R y) = R W^a_α(θ, y)` for
  every `(R, θ₀) ∈ Γ`, every `α ∈ K` and every `(θ, y)`. -/
  profile_invariant : ∀ p ∈ d.box, ∀ γ ∈ d.symmetries, ∀ σ y,
    d.profile p (σ + γ.2) (γ.1 y) = γ.1 (d.profile p σ y)
  /-- For every `α ∈ K` the pressure `q_α(θ, y)` is continuously differentiable in `(θ, y)`. -/
  pressure_smooth : ∀ p ∈ d.box, ContDiff ℝ 1 (fun z : ℝ × Space => d.pressure p z.1 z.2)
  /-- For every `α ∈ K` the pressure `q_α` has period `1` in `θ`. -/
  pressure_periodic : ∀ p ∈ d.box, IsTimePeriodic (d.pressure p)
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
  /-- **The coercive estimate, for every perturbation.** For every `α ∈ K`, every perturbation `v`
  (`IsPerturbation`, with the period `S(α)` and the symmetries `Γ`), every `β ∈ ℝ^k` and every
  `F ∈ H` of period `1` that is equal to `T_{S(α)} v + (W^a_α·∇)v + (v·∇)W^a_α + ∑_i β_i b_i` modulo
  gradients: `(‖v‖_w^2 + |β|^2)^{1/2} ≤ c_1 ‖F‖_H + c_b ‖F‖_{H(r_b)} + c_2 |ℓ(v)|`. Here
  `T_S = (1/S) ∂_θ + 1/2 + (1/2) y·∇ - Δ`, `‖v‖_w^2` is the integral of `|Δv|^2 + w |∇v|^2` over one
  period and `ℝ³`, `‖F‖_{H(r_b)}` is the norm of `F` over one period and the ball `|y| ≤ r_b`, and
  `ℓ_i(v) = ⟨∇v, Ξ_i⟩_H`. -/
  coercive : ∀ p ∈ d.box, ∀ v G H g, IsPerturbation d.symmetries (d.period p) v G H g →
    ∀ (κ : Fin k → ℝ) (F : ℝ → Space → Space),
      AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume → IsTimePeriodic F →
      periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤ →
      IsRightSide (d.profile p) d.actuator κ v G g F →
      Real.sqrt (weightedEnergy d.weightFn G H + ∑ i, κ i ^ 2) ≤
        d.coerciveL2 * periodNorm F + d.coerciveBall * periodBallNorm d.ballRadius F
          + d.coercivePin * vecNorm (fun i => pinValue (d.pin i) G)
  /-- **The frozen quadratic form, an estimate for every field of a class.** For every `α ∈ K`,
  every time `θ` and every divergence-free field `u` on `ℝ³` with weak first and second derivatives,
  `u ∈ L⁶`, `∇u ∈ L²` and `Δu ∈ L²`, that is invariant under the symmetries `(R, 0) ∈ Γ`
  (`IsProfileField`):
  `∫ (|Δu|^2 + (1/4) |∇u|^2) dy - ∫ ((W^a_α(θ)·∇)u + (u·∇)W^a_α(θ))·Δu dy ≥ -c_3 |u|_w^2`, where
  `|u|_w^2 = ∫ (|Δu|^2 + w |∇u|^2) dy`. -/
  frozen_form : ∀ p ∈ d.box, ∀ σ w G H, IsProfileField d.symmetries w G H →
    -d.formBound * stationaryEnergy d.weightFn G H ≤ frozenForm (d.profile p σ) w G H
  /-- The two bounds of the residual are nonnegative: `δ(α) ≥ 0` and `δ_b(α) ≥ 0` for every
  `α ∈ K`. -/
  defect_nonneg : ∀ p ∈ d.box, 0 ≤ d.defectBound p ∧ 0 ≤ d.defectBallBound p
  /-- The residual of the approximate profile is bounded in `H`: `‖F^a_α‖_H^2 ≤ δ(α)^2` for every
  `α ∈ K`. Here `F^a_α = T_{S(α)} W^a_α + (W^a_α·∇)W^a_α + ∑_i β^a_i(α) b_i + ∇q_α`, computed at
  every point (`defectField`). -/
  defect_l2 : ∀ p ∈ d.box,
    periodLIntegral (fun σ y => ‖defectField (d.period p) (d.profile p) (d.pressure p) d.actuator
      (d.multiplier p) σ y‖ ^ 2) ≤ ENNReal.ofReal (d.defectBound p ^ 2)
  /-- The residual is bounded on a ball: the integral of `|F^a_α|^2` over one period and the ball
  `|y| ≤ r_b` is at most `δ_b(α)^2`, for every `α ∈ K`. -/
  defect_ball : ∀ p ∈ d.box,
    periodBallLIntegral d.ballRadius (fun σ y => ‖defectField (d.period p) (d.profile p)
      (d.pressure p) d.actuator (d.multiplier p) σ y‖ ^ 2) ≤ ENNReal.ofReal (d.defectBallBound p ^ 2)
  /-- The bound of the residual is bounded on the box: `δ(α) ≤ δ_max` for every `α ∈ K`. -/
  defect_le : ∀ p ∈ d.box, d.defectBound p ≤ d.defectMax
  /-- The residual and the gap of the constraints are small compared with `ε`:
  `c_1 δ(α) + c_b δ_b(α) + c_2 |ℓ̄(α) - ℓ(W^a_α)| ≤ ε` for every `α ∈ K`, where
  `ℓ_i(W) = ⟨∇W, Ξ_i⟩_H`. -/
  size : ∀ p ∈ d.box, d.coerciveL2 * d.defectBound p + d.coerciveBall * d.defectBallBound p
    + d.coercivePin * vecNorm (fun i => d.target p i
      - pinValue (d.pin i) (fun σ y => fderiv ℝ (d.profile p σ) y)) ≤ d.sizeBound
  /-- The first smallness condition: `2 c_L c_w M < 1`, where `c_w = (4π w_*^{1/2})^{-1/2}`
  (`supBoundFactor`). -/
  small_first : 2 * d.coerciveTotal * supBoundFactor d.weight * d.supBound < 1
  /-- The second smallness condition: `4 ε^2 (1/w_* + (2 S_max/m)(c_3 + b_* + 1/c_L)) ≤ M^2`. -/
  small_second : 4 * d.sizeBound ^ 2 * ((1 / d.weight + 2 * (d.periodMax / d.twist) * d.formBound)
      + 2 * (d.periodMax / d.twist) * d.actuatorBound + 2 * (d.periodMax / d.twist) / d.coerciveTotal) ≤
    d.supBound ^ 2
  /-- The third smallness condition:
  `4 ε^2 (1/w_* + (2 S_max/m) c_3) + (4 S_max/m) ε (δ_max + 2 c_w ε M + 2 b_* ε) ≤ M^2`. -/
  small_third : 4 * (1 / d.weight + 2 * (d.periodMax / d.twist) * d.formBound) * d.sizeBound ^ 2
    + 4 * (d.periodMax / d.twist) * d.sizeBound * (d.defectMax + 2 * supBoundFactor d.weight * d.sizeBound * d.supBound
      + 2 * d.actuatorBound * d.sizeBound) ≤ d.supBound ^ 2
  /-- The matrix `B` is a left inverse of the slope matrix `A`: `B A = 1`. -/
  slope_inverse : d.slopeInverse * d.slope = 1
  /-- The coefficients of the force are close to a linear function of the parameter:
  `|β^a_j(α) - (A (α - c))_j| ≤ o_j` for every `α ∈ K` and every `j`, where `c` is the centre of the
  box. -/
  slope_offset : ∀ p ∈ d.box, ∀ j,
    |d.multiplier p j - (d.slope.mulVec (p - d.center)) j| ≤ d.slopeOffset j
  /-- The inclusion inequality of the box: `∑_j |B_{ij}| (2 ε + o_j) ≤ ϱ_i` for every `i`. -/
  inclusion : ∀ i, ∑ j, |d.slopeInverse i j| * (2 * d.sizeBound + d.slopeOffset j) ≤ d.radius i
  /-- The nondegeneracy condition: `4 ε^2 / w_* < ‖∇W^a_α‖_H^2` for every `α ∈ K`. -/
  nontrivial : ∀ p ∈ d.box, 4 * d.sizeBound ^ 2 / d.weight <
    (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile p σ) y))).toReal

/-- **The certificate hypothesis, first form**: there are a number `k` of parameters and data `d` of
the structure `CertificateData` that satisfy the conditions `IsCertificate`. It is a proposition
that Lean does not prove: the library contains no such data. Every theorem that has it as its
hypothesis is an implication. -/
def CertificateHypothesis : Prop := ∃ (k : ℕ) (d : CertificateData k), IsCertificate d

end Breakdown
