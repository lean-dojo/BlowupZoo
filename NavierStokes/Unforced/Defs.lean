/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib

/-!
# The Navier–Stokes equations without a force: solutions, breakdown and profiles

The equations are `∂ₜu + (u·∇)u = νΔu − ∇p`, `div u = 0` on `ℝ³`, with no force, and the definitions
here fix what a smooth solution, a breakdown and a profile are. `Breakdown.BreakdownOnSpace` is the
proposition that for every `ν > 0` there is a smooth divergence-free initial velocity with compact
support from which no smooth solution of bounded energy starts.
`Breakdown.PeriodicSimilarityProfileExists` and `Breakdown.WeakPeriodicSimilarityProfileExists` are
the hypotheses, which Lean does not prove, and `NavierStokes.Unforced.Solution` derives the
conclusions from them.

## Motivation

What do the theorems of the unforced library say, word for word, and what do they assume? This
module holds the definitions that answer it: the equations, the two conclusions (data without a
global smooth solution of bounded energy on `ℝ³`, and without a global smooth solution with
periodic velocity on the torus) and the two kinds of profile that serve as
hypotheses. It bears on the question `unforced` of the site, "How far is this forced blowup from
a blowup without a force, and what must be given up to get one?", which comes from Hou's second
question `force`. Here the force is zero, and what is given up is that every theorem has a
hypothesis.

## The idea

The equations are `∂ₜu + (u·∇)u = νΔu − ∇p`, `div u = 0` on `ℝ³`, with viscosity `ν > 0` and no
force. A solution is a pair `(u, p)` that is smooth on `[0, ∞) × ℝ³`, starts from `u₀` and
satisfies the two equations at every time `t > 0` (`Breakdown.IsSmoothSolution`). The operators
`div`, `Δ` and `∇` are written as sums over the three coordinates, and `(u·∇)u` as the
derivative of `u` applied to `u`.

A conclusion says: for every `ν > 0` there is a smooth divergence-free initial velocity from
which no solution of a class starts. On `ℝ³` the initial velocity has compact support, and the
class is that of the solutions with `∫ |u(t, x)|² dx ≤ C` for all `t ≥ 0`
(`Breakdown.BreakdownOnSpace`). On the torus the initial velocity has period one in each
coordinate, and the class is that of the solutions whose velocity keeps this period
(`Breakdown.BreakdownOnTorus`). The torus is written with periodic functions on `ℝ³`.

A hypothesis says that a profile exists. In self-similar variables a solution before the time
`T` is written `u(t, x) = (T − t)^(−1/2) W(s, y)` with `y = x/√(T − t)` and `s = −log(T − t)`.
For viscosity one the equations become `∂ₛW + ½W + ½(y·∇)W − ΔW + (W·∇)W + ∇q = 0`,
`div W = 0` (`Breakdown.SimilarityResidual`). A profile is a solution `W` of these equations for
all real `s` that is not zero, decays in `y` and returns to itself after a time `P > 0` up to a
linear isometry `R` of `ℝ³`: `W(s + P, y) = R W(s, R⁻¹y)`. Such a `W` describes a blowup at the
time `T` that is self-similar up to a period. The smooth form of the hypothesis asks for smooth
`W` and `q` with pointwise decay (`Breakdown.PeriodicSimilarityProfileExists`). The weak form
asks for a field with weak first and second derivatives and the integrability of the energy
class, which solves the equations against divergence-free test fields
(`Breakdown.WeakPeriodicSimilarityProfileExists`).

## Main results

This module proves no theorem. It has definitions only:

* **definition** `Breakdown.Space`, `Breakdown.unitVector`: the space `ℝ³` and its unit vectors.
* **definition** `Breakdown.divergenceAt`, `Breakdown.sumSecondPartialsAt`,
  `Breakdown.gradientAt`, `Breakdown.advectionAt`: `div v`, `Δv`, `∇p` and `(v·∇)v` at a point.
* **definition** `Breakdown.IsSmoothSolution`: `(u, p)` is a smooth solution of the equations
  without a force on `[0, ∞) × ℝ³`, with viscosity `ν`, from the initial velocity `u₀`.
* **definition** `Breakdown.BreakdownOnSpace`: for every `ν > 0` there are smooth
  divergence-free data with compact support on `ℝ³` from which no smooth solution of bounded
  energy starts.
* **definition** `Breakdown.BreakdownOnTorus`: for every `ν > 0` there are smooth
  divergence-free periodic data from which no smooth solution with periodic velocity starts.
  The pressure need not be periodic.
* **definition** `Breakdown.SimilarityResidual`: the left side of the equations in self-similar
  variables.
* **definition** `Breakdown.PeriodicSimilarityProfileExists`: a smooth profile exists. It is a
  hypothesis, which Lean does not prove.
* **definition** `Breakdown.IsTestFunction`, `Breakdown.IsWeakGradient`,
  `Breakdown.IsSpaceTimeTestField`, `Breakdown.weakSimilarityIntegrand`: test functions, weak
  derivatives and the integrand of the weak form of the self-similar equations.
* **definition** `Breakdown.WeakPeriodicSimilarityProfileExists`: a weak profile exists. It is a
  hypothesis, which Lean does not prove.

The two conclusions are propositions about **all** viscosities `ν > 0`. The theorems that reach
them are implications for **all** data that satisfy a hypothesis. They are in
`NavierStokes.Unforced.Solution`.

## Relations

The definitions have the same text as the statement file
`ComparatorChallenges/NavierStokesUnforced/Challenge.lean` of the authors' package, which states
the theorems `Breakdown.breakdown_on_space`, `Breakdown.breakdown_on_torus` and
`Breakdown.breakdown_on_space_of_weak` about them. `NavierStokes.Unforced.Solution` has these
theorems on the definitions of this module, and the configuration `comparator.json` beside the
statement file pairs the two files, so that the theorems and the definitions that they use can
be compared. This module imports Mathlib only. Among the modules that import it are
`NavierStokes.Unforced.Base.Framework`, `NavierStokes.Unforced.Cert.Statement` and
`NavierStokes.Unforced.Frac.Defs`.

`NavierStokes.Unforced.Clay` relates the two conclusions to the Clay alternatives of level 7.
`NavierStokes.Unforced.breakdownR3_of_breakdownOnSpace` and
`NavierStokes.Unforced.breakdownPeriodic_of_breakdownOnTorus` derive from them, for every `ν > 0`,
the propositions of `NavierStokes.Comparator.navier_stokes_breakdown_R3` and
`NavierStokes.Comparator.navier_stokes_breakdown_periodic` with the force fixed to zero. There
`NavierStokes.Unforced.isSmoothSolution`, `NavierStokes.Unforced.divergenceAt_eq` and
`NavierStokes.Unforced.sumSecondPartialsAt_eq` compare the solutions and the operators of the
two statements. `Breakdown.FarField.periodicLerayProfileExists_of_weak` shows that a weak
profile gives a profile, and `NavierStokes.Unforced.Outline` chains the hypotheses.

## What stays open

Both hypotheses are propositions that Lean does not prove. No profile and no weak profile is
known in Lean, and nothing here shows that one can exist: an implication from a hypothesis that
cannot hold is still a theorem. The paper of Alpöge and Buckmaster obtains a profile from a
certificate. The certificate is not released, and Lean has checked none of its conditions. The
two conclusions say that no global smooth solution of a class exists. They name no blowup time,
and the rate and the convergence to the profile, which the paper states, are not in them. They
do not exclude weak solutions.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

/-- The space `ℝ³`: three-dimensional Euclidean space, with the Euclidean norm and inner
product. A point `x` has the coordinates `x 0`, `x 1`, `x 2`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The unit vector `eᵢ` of `ℝ³`, for `i = 0, 1, 2`: its coordinate `i` is one and the two
others are zero. -/
def unitVector (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- The divergence of a vector field `v` on `ℝ³` at the point `x`: `div v(x) = ∑ᵢ ∂ᵢvᵢ(x)`, the
sum over the three coordinates of the component `i` of the derivative of `v` at `x` in the
direction `eᵢ`. The derivative is the Fréchet derivative of Mathlib, which is zero by convention
where `v` is not differentiable. In the statements of this module the field is smooth where its
divergence is taken, so the convention plays no role there. -/
def divergenceAt (v : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ v x (unitVector i)) i

/-- The Laplacian of a vector field `v` on `ℝ³` at the point `x`:
`Δv(x) = ∑ᵢ D²v(x)(eᵢ, eᵢ)`, the sum over the three coordinates of the second derivative of `v`
at `x` taken twice in the direction `eᵢ`. It is a vector of `ℝ³`. The name says what is written:
a sum of second partial derivatives. For a field that is twice continuously differentiable near
`x` it is the sum `∑ᵢ ∂ᵢ(∂ᵢv)(x)` of level 7 (`NavierStokes.Unforced.sumSecondPartialsAt_eq`). -/
def sumSecondPartialsAt (v : Space → Space) (x : Space) : Space :=
  ∑ i : Fin 3, iteratedFDeriv ℝ 2 v x ![unitVector i, unitVector i]

/-- The gradient of a scalar function `p` on `ℝ³` at the point `x`: `∇p(x) = ∑ᵢ ∂ᵢp(x) eᵢ`. -/
def gradientAt (p : Space → ℝ) (x : Space) : Space :=
  ∑ i : Fin 3, fderiv ℝ p x (unitVector i) • unitVector i

/-- The advection term of a vector field `v` on `ℝ³` at the point `x`:
`(v·∇)v(x) = ∑ⱼ vⱼ(x) ∂ⱼv(x)`, written as the derivative of `v` at `x` applied to the vector
`v(x)`. -/
def advectionAt (v : Space → Space) (x : Space) : Space :=
  fderiv ℝ v x (v x)

/-- **A global smooth solution of the Navier–Stokes equations without a force.** The pair
`(u, p)`, a velocity `u(t, x)` and a pressure `p(t, x)`, solves
`∂ₜu + (u·∇)u = νΔu − ∇p`, `div u = 0` with the viscosity `ν` from the initial velocity `u₀`:
both fields are smooth on `[0, ∞) × ℝ³`, `u(0, ·) = u₀`, and the two equations hold at every
time `t > 0` and every point `x`.

What the definition leaves free:
* the values at negative times, where the functions `u` and `p` are also defined;
* decay, integrability and periodicity of `u` and `p`: the conclusions `BreakdownOnSpace` and
  `BreakdownOnTorus` add a bound of the energy, or the periodicity of `u`;
* the sign of `ν`: the conclusions take `ν > 0`;
* the initial velocity `u₀`, beyond `u(0, ·) = u₀`: the conclusions ask that `u₀` is smooth and
  divergence-free. -/
structure IsSmoothSolution (ν : ℝ) (u₀ : Space → Space)
    (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) : Prop where
  /-- The velocity is smooth on the closed half-space of time: `(t, x) ↦ u(t, x)` is `C^∞` on
  `[0, ∞) × ℝ³`, jointly in `(t, x)`. In `ContDiffOn ℝ ∞` the sign `∞` means derivatives of all
  finite orders, not real-analyticity. The derivatives are taken within the set, so at `t = 0`
  they are one-sided in time. -/
  smooth_velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  /-- The pressure is smooth on the closed half-space of time: `(t, x) ↦ p(t, x)` is `C^∞` on
  `[0, ∞) × ℝ³`, in the same sense as the velocity. Nothing else is asked of the pressure: no
  decay, no periodicity and no normalization. -/
  smooth_pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Set.Ici 0 ×ˢ Set.univ)
  /-- The initial condition: `u(0, x) = u₀(x)` at every point `x`. -/
  initial : ∀ x, u 0 x = u₀ x
  /-- The momentum equation `∂ₜu + (u·∇)u = νΔu − ∇p` at every time `t > 0` and every point `x`.
  It is asked at positive times only, not at `t = 0`. At these times the fields are smooth near
  `(t, x)`, so the derivative in time and the derivatives in space are the usual ones. -/
  momentum : ∀ t > 0, ∀ x,
    deriv (fun τ => u τ x) t + advectionAt (u t) x = ν • sumSecondPartialsAt (u t) x - gradientAt (p t) x
  /-- Incompressibility: `div u(t, x) = 0` at every time `t > 0` and every point `x`. It is
  asked at positive times only, not at `t = 0`. -/
  incompressible : ∀ t > 0, ∀ x, divergenceAt (u t) x = 0

/-- **Breakdown on `ℝ³`**, the first conclusion of the library. For every viscosity `ν > 0` there
is an initial velocity `u₀` on `ℝ³` that is smooth, has compact support and is divergence-free,
such that no pair `(u, p)` is a smooth solution from `u₀` on `[0, ∞) × ℝ³` (`IsSmoothSolution`)
with bounded energy: `∫ |u(t, x)|² dx ≤ C` for all `t ≥ 0`, with one constant `C`.

How to read it:
* The initial velocity may depend on `ν`.
* Smooth means `C^∞`, with derivatives of all finite orders. For the solution it is smoothness
  on the closed set `[0, ∞) × ℝ³`, and the equations are asked at the times `t > 0`
  (`IsSmoothSolution`).
* The energy is a lower integral: the integral of the nonnegative function `|u(t, x)|²`, with
  values in `[0, ∞]`. It is `∞` when `u(t, ·)` is not square integrable, so the bound says also
  that `u(t, ·)` is square integrable. An integral of real functions would be zero by convention
  for a function that is not integrable.
* What is excluded is a global smooth solution of bounded energy. Weak solutions are not
  excluded, and neither are smooth solutions whose energy is not bounded.
* No blowup time and no rate are named.

This is a proposition, not a theorem. The library derives it from hypotheses only
(`breakdown_on_space`, `breakdown_on_space_of_weak`).
`NavierStokes.Unforced.breakdownR3_of_breakdownOnSpace` derives from it alternative (C) of the
Clay problem in the form of level 7, with the force equal to zero. -/
def BreakdownOnSpace : Prop :=
  ∀ ν > 0, ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
    (∀ x, divergenceAt u₀ x = 0) ∧
    ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ), IsSmoothSolution ν u₀ u p ∧
      ∃ C : ℝ, ∀ t ≥ 0, ∫⁻ x, ENNReal.ofReal (‖u t x‖ ^ 2) ≤ ENNReal.ofReal C

/-- **Breakdown on the torus**, the second conclusion of the library. For every viscosity
`ν > 0` there is an initial velocity `u₀` on `ℝ³` that is smooth, divergence-free and of period
one in each coordinate, `u₀(x + eᵢ) = u₀(x)`, such that no pair `(u, p)` is a smooth solution
from `u₀` on `[0, ∞) × ℝ³` (`IsSmoothSolution`) with `u(t, x + eᵢ) = u(t, x)` for all `t ≥ 0`,
all `i` and all `x`.

How to read it:
* The torus `ℝ³/ℤ³` is written with functions on `ℝ³` of period one in each coordinate.
* Smooth means `C^∞`, with derivatives of all finite orders. For the solution it is smoothness
  on the closed set `[0, ∞) × ℝ³`, and the equations are asked at the times `t > 0`
  (`IsSmoothSolution`).
* Only the velocity is asked to be periodic. The pressure need not be periodic: nothing is
  asked of it beyond smoothness. So more solutions are excluded than in a statement that also
  asks for a periodic pressure, and the proposition is the stronger for it.
* No bound of the energy is asked.
* No blowup time and no rate are named.

This is a proposition, not a theorem. The library derives it from hypotheses only
(`breakdown_on_torus`). `NavierStokes.Unforced.breakdownPeriodic_of_breakdownOnTorus` derives from
it alternative (D) of the Clay problem in the form of level 7, with the force equal to zero. -/
def BreakdownOnTorus : Prop :=
  ∀ ν > 0, ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧
    (∀ i x, u₀ (x + unitVector i) = u₀ x) ∧ (∀ x, divergenceAt u₀ x = 0) ∧
    ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ), IsSmoothSolution ν u₀ u p ∧
      ∀ t ≥ 0, ∀ i x, u t (x + unitVector i) = u t x

/-- The left side of the Navier–Stokes equations in self-similar variables, with viscosity one,
at the point `(s, y)`: `∂ₛW + ½W + ½(y·∇)W − ΔW + (W·∇)W + ∇q`. Here `W(s, y)` is the velocity
and `q(s, y)` the pressure in the variables `y = x/√(T − t)`, `s = −log(T − t)`. A direct
computation, which this module does not state, gives: for
`u(t, x) = (T − t)^(−1/2) W(s, y)` and `p(t, x) = (T − t)⁻¹ q(s, y)` the expression
`∂ₜu + (u·∇)u − Δu + ∇p` is `(T − t)^(−3/2)` times this residual. So `(u, p)` satisfies the
momentum equation with viscosity one before the time `T` exactly when the residual of `(W, q)`
vanishes. -/
def SimilarityResidual (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (s : ℝ) (y : Space) : Space :=
  deriv (fun σ => W σ y) s + (1 / 2 : ℝ) • W s y + (1 / 2 : ℝ) • fderiv ℝ (W s) y y
    - sumSecondPartialsAt (W s) y + advectionAt (W s) y + gradientAt (q s) y

/-- **A profile exists**: the hypothesis of `breakdown_on_space` and `breakdown_on_torus`. There
are a velocity `W(s, y)` and a pressure `q(s, y)`, both smooth on `ℝ × ℝ³`, a period `P > 0`, a
linear isometry `R` of `ℝ³` and a constant `C` with:
* the self-similar equations `∂ₛW + ½W + ½(y·∇)W − ΔW + (W·∇)W + ∇q = 0` and `div W = 0` at
  every `(s, y)` (`SimilarityResidual`);
* periodicity up to the isometry: `W(s + P, y) = R W(s, R⁻¹y)` for all `s` and `y`;
* `W` is not identically zero;
* decay, with the same constant for all `s`: `‖∇ʲW(s, y)‖ ≤ C/(1 + |y|)^(j+1)` for
  `j = 0, 1, 2` and `‖∇q(s, y)‖ ≤ C/(1 + |y|)³`, with derivatives in `y`.

This is a hypothesis which Lean does not prove. The library has no profile, and nothing in it
shows that one exists. How to read it:
* `∞` in `ContDiff ℝ ∞` means derivatives of all finite orders, jointly in `(s, y)`.
* The equations are asked for all real `s`, not from some time on.
* `R` is any linear isometry of `ℝ³`: a rotation, or a map that reverses the orientation.
* Nothing is asked of `q` beyond smoothness and the bound of its gradient.

The authors note that this asks for more bounds than the definition of a profile in the paper,
and that the bounds of `∇W`, `∇²W` and `∇q` follow from the bound of `W` by standard estimates. -/
def PeriodicSimilarityProfileExists : Prop :=
  ∃ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (C : ℝ),
    0 < P ∧
    ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2) ∧
    ContDiff ℝ ∞ (fun z : ℝ × Space => q z.1 z.2) ∧
    (∀ s y, SimilarityResidual W q s y = 0) ∧
    (∀ s y, divergenceAt (W s) y = 0) ∧
    (∀ s y, W (s + P) y = R (W s (R.symm y))) ∧
    (∃ s y, W s y ≠ 0) ∧
    (∀ s y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W s) y‖ ≤ C / (1 + ‖y‖) ^ (j + 1)) ∧
    (∀ s y, ‖fderiv ℝ (q s) y‖ ≤ C / (1 + ‖y‖) ^ 3)

/-- A scalar test function on `ℝ³`: smooth, with derivatives of all finite orders, and with
compact support. -/
def IsTestFunction (φ : Space → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- `g` is the weak gradient of the vector field `f` on `ℝ³`: `f` and `g` are locally
integrable, and `∫ φ(y) g(y)(eᵢ) dy = −∫ ∂ᵢφ(y) f(y) dy` for every test function `φ`
(`IsTestFunction`) and each coordinate `i`. So `g(y)(eᵢ)` is the weak partial derivative
`∂ᵢf(y)`, and the linear map `g(y)` is the weak derivative of `f` at `y`. -/
def IsWeakGradient (f : Space → Space) (g : Space → (Space →L[ℝ] Space)) : Prop :=
  LocallyIntegrable f ∧ LocallyIntegrable g ∧
    ∀ φ, IsTestFunction φ → ∀ i : Fin 3,
      ∫ y, φ y • g y (unitVector i) = -∫ y, fderiv ℝ φ y (unitVector i) • f y

/-- A divergence-free test field on space-time: `(s, y) ↦ φ(s, y)` is smooth on `ℝ × ℝ³`, has
compact support in `(s, y)`, and `div φ(s, ·) = 0` at every `(s, y)`. The weak form of the
self-similar equations is tested against these fields, so no pressure appears in it. -/
def IsSpaceTimeTestField (φ : ℝ → Space → Space) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × Space => φ z.1 z.2) ∧
    HasCompactSupport (fun z : ℝ × Space => φ z.1 z.2) ∧ ∀ s y, divergenceAt (φ s) y = 0

/-- The integrand of the weak form of the self-similar equations at the point `z = (s, y)`:
`−W·∂ₛφ − W·φ − ½ W·(y·∇)φ + ∑ᵢ G(eᵢ)·∂ᵢφ − ∑ᵢ Wᵢ W·∂ᵢφ`, where `G(s, y)` stands for the
gradient of `W(s, ·)` at `y`. For smooth `W`, `q` and a divergence-free test field `φ`,
integration by parts turns the integral over `ℝ × ℝ³` of
`(∂ₛW + ½W + ½(y·∇)W − ΔW + (W·∇)W + ∇q)·φ` into the integral of this expression. The term
`−W·φ` is `½ W·φ` of the equation plus `−(3/2) W·φ`, which comes from the divergence of `y` in
three dimensions. The last sum uses `div W = 0`, and `∇q` drops out because `div φ = 0`. This
computation is not a statement of this module. -/
def weakSimilarityIntegrand (W : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (φ : ℝ → Space → Space) (z : ℝ × Space) : ℝ :=
  -inner ℝ (W z.1 z.2) (deriv (fun σ => φ σ z.2) z.1)
    - inner ℝ (W z.1 z.2) (φ z.1 z.2)
    - (1 / 2 : ℝ) * inner ℝ (W z.1 z.2) (fderiv ℝ (φ z.1) z.2 z.2)
    + ∑ i : Fin 3, inner ℝ (G z.1 z.2 (unitVector i)) (fderiv ℝ (φ z.1) z.2 (unitVector i))
    - ∑ i : Fin 3, (W z.1 z.2) i * inner ℝ (W z.1 z.2) (fderiv ℝ (φ z.1) z.2 (unitVector i))

/-- **A weak profile exists**: the hypothesis of `breakdown_on_space_of_weak` and the conclusion
of `certificate_orbit` and `extended_certificate_orbit`. There are a field `W(s, y)`, fields
`G` and `H` in the role of `∇W` and `∇²W`, a period `P > 0`, a linear isometry `R` of `ℝ³` and a
constant `C` with:
* `W`, `G` and `H` are measurable on `ℝ × ℝ³` (almost everywhere strongly measurable);
* periodicity up to the isometry: `W(s + P, y) = R W(s, R⁻¹y)` for all `s` and `y`;
* `G(s, ·)` is the weak gradient of `W(s, ·)` for every `s`, and `H(s, ·)` is the weak
  derivative of `G(s, ·)` for almost every `s` (`IsWeakGradient`);
* `div W = 0`: the trace of `G(s, y)` vanishes for every `s` and almost every `y`;
* `∫ |W(s, y)|⁶ dy ≤ C` and `∫ ‖G(s, y)‖² dy ≤ C` for every `s`;
* `∫₀^P ∫ ‖H(s, y)‖² dy ds < ∞`;
* the self-similar equations in the weak form: for every divergence-free test field `φ` on
  space-time (`IsSpaceTimeTestField`) the function `weakSimilarityIntegrand W G φ` is integrable
  on `ℝ × ℝ³` and its integral is zero;
* `W` is not zero almost everywhere on `ℝ × ℝ³`.

This is a hypothesis which Lean does not prove. The library has no weak profile. How to read it:
* The three bounds are bounds of lower integrals, the integrals of nonnegative functions with
  values in `[0, ∞]`. So they say also that the functions are integrable.
* No pressure appears, because the test fields are divergence-free.
* "Not zero" means not zero almost everywhere: a field that vanishes outside a set of measure
  zero is not a weak profile.
* The norms of `G(s, y)` and `H(s, y)` are operator norms.
* That the integrand is integrable is asked, not assumed silently.

`FarField.periodicLerayProfileExists_of_weak` shows that a weak profile gives a profile in the
sense of `PeriodicSimilarityProfileExists`. -/
def WeakPeriodicSimilarityProfileExists : Prop :=
  ∃ (W : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (C : ℝ),
    0 < P ∧
    AEStronglyMeasurable (fun z : ℝ × Space => W z.1 z.2) volume ∧
    AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume ∧
    AEStronglyMeasurable (fun z : ℝ × Space => H z.1 z.2) volume ∧
    (∀ s y, W (s + P) y = R (W s (R.symm y))) ∧
    (∀ s, IsWeakGradient (W s) (G s)) ∧
    (∀ᵐ s, ∀ j : Fin 3, IsWeakGradient (fun y => G s y (unitVector j))
      (fun y => (H s y).flip (unitVector j))) ∧
    (∀ s, ∀ᵐ y, ∑ i : Fin 3, (G s y (unitVector i)) i = 0) ∧
    (∀ s, ∫⁻ y, ENNReal.ofReal (‖W s y‖ ^ 6) ≤ ENNReal.ofReal C) ∧
    (∀ s, ∫⁻ y, ENNReal.ofReal (‖G s y‖ ^ 2) ≤ ENNReal.ofReal C) ∧
    (∫⁻ s in Set.Icc 0 P, ∫⁻ y, ENNReal.ofReal (‖H s y‖ ^ 2)) < ⊤ ∧
    (∀ φ, IsSpaceTimeTestField φ →
      Integrable (weakSimilarityIntegrand W G φ) ∧ ∫ z, weakSimilarityIntegrand W G φ z = 0) ∧
    ¬ (∀ᵐ z : ℝ × Space, W z.1 z.2 = 0)

end Breakdown
