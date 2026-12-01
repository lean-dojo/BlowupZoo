/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StOperator
public import NavierStokes.Unforced.Uniqueness.EnergyDefs

/-!
# Statements for the uniqueness of smooth solutions of the fractional equation on the whole space

## Motivation

The chain on `ℝ³` ends by comparing a global smooth solution of bounded energy with the
solution that follows the orbit. That needs uniqueness of smooth solutions. How is it stated
and split into lemmas when the dissipation is `(-Δ)^α`? This module defines the notions and
states the lemmas. It serves the analogue with fractional dissipation of the step "uniqueness
of smooth solutions" (question `unforced`); the cell layer of the unforced equations also
reaches it.

## The idea

Take two smooth solutions `u`, `v` on `[0, T] × ℝ³` with bounded energy and the same datum,
`u` with bounded velocity and gradient, and put `w = v - u`. The proof is an energy estimate
for `∫ χ_r⁴ |w|²/2` with a cutoff `χ_r` of radius `r`. The dissipation is first treated as a
force: a solution of the fractional equation solves the Euler equations with the force
`(-Δ)^α v`, which is smooth, divergence free and weakly continuous in time. For such forced
solutions the pressure is recovered from the velocity, so the pressure difference is a sum
of stress terms with a Newtonian potential. The nonlocal term is then localized: the pairing
of `w` with `(-Δ)^α (χ_r⁴ w)` is bounded below by `3/4` of the dissipation of `χ_r² w` up to an
error `C a²/r²`. The result is a bound of the time derivative of the cutoff energy by
`2 U₁` times that energy plus a term of size `1/r`; letting `r` tend to infinity gives
`u = v`. Two further statements restrict a global solution to `[0, T]` and treat the
viscosity by scaling.

## Main results

The module has only definitions: two structures, five objects and twenty-one propositions.

* **definition** `Breakdown.FracSolutionOn`: `u`, `p` smooth on `[0, T] × ℝ³`,
  `∂ₜu + (u·∇)u + (-Δ)^α u = -∇p` on `(0, T)` and `div u = 0`.
* **definition** `Breakdown.IsForcedSolutionOn`: the same with a field `F(t)` in place of
  `(-Δ)^α u`; `F(t)` is smooth and divergence free, its pairing with every smooth compactly
  supported field is continuous on `[0, T]`, and its pairing with the mollified field
  `FundSol.mollify ρ ϕ` is small for large `ρ`, uniformly in time.
* **definition** `Breakdown.FracForcedStatement`: for `1 < α < 3/2`, a `FracSolutionOn` with
  bounded energy is a forced solution with `F(t) = (-Δ)^α v(t)`.
* **definition** `Breakdown.ForcedPressureDifferenceStatement`: for two forced solutions of
  bounded energy, `∫ ⟨∇q - ∇p, χ_r⁴ (v - u)⟩` equals three stress pairings with the Newtonian
  potential of `div (χ_r⁴ (v - u))`.
* **definition** `Breakdown.FracCutoffLowerBoundStatement`: for `1 < α < 5/4` there are
  `r₀ ≥ 1` and `C` such that for smooth `w` with `∫ |w|² ≤ a²` and `r ≥ r₀`,
  `(3/4) cutoffFracDissipation α r w - C a²/r² ≤ ∫ ⟨w, (-Δ)^α (χ_r⁴ w)⟩`.
* **definition** `Breakdown.FracDifferenceStatement`: for `1 < α < 5/4` there are `K` and
  `r₀ ≥ 1` such that, for difference data with constants `A`, `U₀`, `U₁` and `r ≥ r₀`,
  `fracDifferenceRHS α r u w ≤ 2 U₁ cutoffEnergy r w + K (1 + U₀) (A² + A⁶)/r`.
* **definition** `Breakdown.FracUniquenessStatement`: for `1 < α < 5/4`, two solutions in
  the sense of `FracSolutionOn` on `[0, T]` with bounded energy and `u(0) = v(0)`, one of
  them with bounded velocity and gradient, agree on `[0, T]`.
* **definition** `Breakdown.FracNoBoundedSolution`, `Breakdown.FracScalingStatement`: no
  global smooth solution with viscosity one and bounded energy starts from `u₀`; and if this
  holds for some smooth, compactly supported, divergence-free `u₀`, then
  `FractionalBreakdownOnSpace α` holds.
* and 19 further definitions and propositions: decay and continuity of `(-Δ)^α` of a
  compactly supported field, the statements on the pressure of a forced solution, the local
  energy identity, the localization identity, and bounds of the gradient and of the `L⁶`
  norm by the fractional dissipation.

## Relations

The module imports `NavierStokes.Unforced.Frac.StOperator` and the cutoff energy, the stress
pairing and the pressure defect of `NavierStokes.Unforced.Uniqueness.EnergyDefs`. The
propositions are proved in the modules `Frac.Space*`, for example
`NavierStokes.Unforced.Frac.SpaceForced`, `NavierStokes.Unforced.Frac.SpaceLocalization`,
`NavierStokes.Unforced.Frac.SpaceLowerBound`, `NavierStokes.Unforced.Frac.SpaceDifference`
and `NavierStokes.Unforced.Frac.SpaceUniqueness`; `NavierStokes.Unforced.Frac.SpaceExports`
closes them. `NavierStokes.Unforced.Frac.SpaceUnitBreakdown` uses the uniqueness statement,
and `NavierStokes.Unforced.Frac.StSpaceBlowup` and `NavierStokes.Unforced.Frac.StSpaceReg`
build on `Breakdown.FracSolutionOn`.

## What stays open

Nothing is proved here. The uniqueness statement is among smooth solutions of bounded
energy, one of which has bounded velocity and gradient; it says nothing about weak solutions.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

structure FracSolutionOn (α T : ℝ) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) : Prop where
  smooth_velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Icc 0 T ×ˢ univ)
  smooth_pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Icc 0 T ×ˢ univ)
  momentum : ∀ t ∈ Ioo 0 T, ∀ x,
    deriv (fun τ => u τ x) t + advectionAt (u t) x + fractionalPowerAt α (u t) x = -gradientAt (p t) x
  incompressible : ∀ t ∈ Icc 0 T, ∀ x, divergenceAt (u t) x = 0

structure IsForcedSolutionOn (T : ℝ) (v : ℝ → Space → Space) (q : ℝ → Space → ℝ)
    (F : ℝ → Space → Space) : Prop where
  smooth_velocity : ContDiffOn ℝ ∞ (fun z : ℝ × Space => v z.1 z.2) (Icc 0 T ×ˢ univ)
  smooth_pressure : ContDiffOn ℝ ∞ (fun z : ℝ × Space => q z.1 z.2) (Icc 0 T ×ˢ univ)
  momentum : ∀ t ∈ Ioo 0 T, ∀ x,
    deriv (fun τ => v τ x) t + advectionAt (v t) x + F t x = -gradientAt (q t) x
  incompressible : ∀ t ∈ Icc 0 T, ∀ x, divergenceAt (v t) x = 0
  force_smooth : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (F t)
  force_div : ∀ t ∈ Ioo 0 T, ∀ x, divergenceAt (F t) x = 0
  force_weak : ∀ ϕ : Space → Space, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
    ContinuousOn (fun t => ∫ x, inner ℝ (F t x) (ϕ x)) (Icc 0 T)
  force_mollify : ∀ ϕ : Space → Space, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ → ∀ ε : ℝ, 0 < ε →
    ∃ ρ₀ : ℝ, ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ t ∈ Ioo 0 T, |∫ x, inner ℝ (F t x) (FundSol.mollify ρ ϕ x)| ≤ ε

def scalarSecondOrderRemainder (g : Space → ℝ) (x z : Space) : ℝ :=
  g (x + z) - g x - fderiv ℝ g x z - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g x ![z, z]

def scalarPowerAt (α : ℝ) (g : Space → ℝ) (x : Space) : ℝ :=
  (fractionalNormalizer α)⁻¹ * ∫ z : Space, ‖z‖ ^ (-(3 + 2 * α)) * scalarSecondOrderRemainder g x z

def fracDifferenceRHS (α r : ℝ) (u w : Space → Space) : ℝ :=
  -(∫ x, inner ℝ (w x) (fractionalPowerAt α (fun y => cutoffPow r y • w y) x))
    + (1 / 2) * (∫ x, ‖w x‖ ^ 2 * inner ℝ (u x + w x) (gradientAt (cutoffPow r) x))
    - (∫ x, cutoffPow r x * inner ℝ (w x) (fderiv ℝ u x (w x)))
    - (stressPairing w w (FundSol.potential (cutoffSource r w))
      + stressPairing u w (FundSol.potential (cutoffSource r w))
      + stressPairing w u (FundSol.potential (cutoffSource r w)))

def FracNoBoundedSolution (α : ℝ) (u₀ : Space → Space) : Prop :=
  ¬ ∃ (u : ℝ → Space → Space) (p : ℝ → Space → ℝ), IsFractionalSolution α 1 u₀ u p ∧
    ∃ C : ℝ, ∀ t ≥ 0, ∫⁻ x, ENNReal.ofReal (‖u t x‖ ^ 2) ≤ ENNReal.ofReal C

def FracRestrictStatement : Prop :=
  ∀ (α : ℝ) (u₀ : Space → Space) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ),
    IsFractionalSolution α 1 u₀ u p → (∀ x, divergenceAt u₀ x = 0) → ∀ T : ℝ, FracSolutionOn α T u p

def FracScalingStatement : Prop :=
  ∀ α : ℝ, (∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
    (∀ x, divergenceAt u₀ x = 0) ∧ FracNoBoundedSolution α u₀) → FractionalBreakdownOnSpace α

def FracCompactDecayStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ ϕ : Space → Space, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
    Continuous (fractionalPowerAt α ϕ) ∧
    ∃ C : ℝ, ∀ x, ‖fractionalPowerAt α ϕ x‖ ≤ C * (1 + ‖x‖) ^ (-(3 + 2 * α))

def FracWeakSolenoidalStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ v : Space → Space, ContDiff ℝ ∞ v → MemLp v 2 volume →
    (∀ x, divergenceAt v x = 0) → ∀ ξ : Space → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
    ∫ x, inner ℝ (fractionalPowerAt α v x) (gradientAt ξ x) = 0

def FracWeakContinuityStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ (T : ℝ) (v : ℝ → Space → Space),
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => v z.1 z.2) (Icc 0 T ×ˢ univ) → EnergyBoundedOn T v →
    ∀ ϕ : Space → Space, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
    ContinuousOn (fun t => ∫ x, inner ℝ (v t x) (fractionalPowerAt α ϕ x)) (Icc 0 T)

def FracMollifyPairingStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ ϕ : Space → Space, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
    ∀ A ε : ℝ, 0 < ε → ∃ ρ₀ : ℝ, ∀ ρ : ℝ, ρ₀ ≤ ρ → ∀ w : Space → Space, Continuous w →
      ∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2) ≤ ENNReal.ofReal A →
      |∫ x, inner ℝ (w x) (fractionalPowerAt α (FundSol.mollify ρ ϕ) x)| ≤ ε

def FracForcedStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ (T : ℝ) (v : ℝ → Space → Space) (q : ℝ → Space → ℝ),
    FracSolutionOn α T v q → EnergyBoundedOn T v →
    IsForcedSolutionOn T v q (fun t => fractionalPowerAt α (v t))

def ForcedScalarTraceSecondDerivStatement : Prop :=
  ∀ (T : ℝ) (v : ℝ → Space → Space) (q : ℝ → Space → ℝ) (F : ℝ → Space → Space),
    IsForcedSolutionOn T v q F → ∀ t ∈ Ioo 0 T, ∀ x,
    FundSol.scalarSumSecondPartials (q t) x = -∑ i, ∑ j, FundSol.secondPartial (fun y => v t y i * v t y j) i j x

def ForcedPressureMollifyStatement : Prop :=
  ∀ (T : ℝ) (v : ℝ → Space → Space) (q : ℝ → Space → ℝ) (F : ℝ → Space → Space),
    IsForcedSolutionOn T v q F → EnergyBoundedOn T v → ∀ t ∈ Ioo 0 T,
    ∀ ϕ : Space → Space, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ → ∀ ρ : ℝ, 0 < ρ →
    pressureDefect v q t (FundSol.mollify ρ ϕ) = pressureDefect v q t ϕ

def ForcedPressureContinuityStatement : Prop :=
  ∀ (T : ℝ) (v : ℝ → Space → Space) (q : ℝ → Space → ℝ) (F : ℝ → Space → Space),
    IsForcedSolutionOn T v q F → EnergyBoundedOn T v →
    ∀ ϕ : Space → Space, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
    ContinuousOn (fun t => pressureDefect v q t ϕ) (Icc 0 T)

def ForcedTimeIdentityStatement : Prop :=
  ∀ (T : ℝ) (v : ℝ → Space → Space) (q : ℝ → Space → ℝ) (F : ℝ → Space → Space),
    IsForcedSolutionOn T v q F → ∀ t ∈ Ioo 0 T,
    ∀ Φ : Space → Space, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
    (∫ x, inner ℝ (deriv (fun τ => v τ x) t) (Φ x)) + pressureDefect v q t Φ =
      -(∫ x, inner ℝ (F t x) (Φ x)) +
        (∫ x, ∑ i, ∑ j, v t x i * v t x j * fderiv ℝ Φ x (unitVector i) j) -
        stressPairing (v t) (v t) (FundSol.potential (divergenceAt Φ))

def ForcedPressureAverageStatement : Prop :=
  ∀ (T : ℝ) (v : ℝ → Space → Space) (q : ℝ → Space → ℝ) (F : ℝ → Space → Space),
    IsForcedSolutionOn T v q F → EnergyBoundedOn T v →
    ∀ ϕ : Space → Space, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ → ∀ t₁ t₂ : ℝ,
    0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
    Filter.Tendsto (fun ρ => ∫ t in t₁..t₂, pressureDefect v q t (FundSol.mollify ρ ϕ))
      Filter.atTop (nhds 0)

def ForcedPressureIdentityStatement : Prop :=
  ∀ (T : ℝ) (v : ℝ → Space → Space) (q : ℝ → Space → ℝ) (F : ℝ → Space → Space),
    IsForcedSolutionOn T v q F → EnergyBoundedOn T v → ∀ t ∈ Ioo 0 T,
    ∀ ϕ : Space → Space, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ → pressureDefect v q t ϕ = 0

def ForcedPressureDifferenceStatement : Prop :=
  ∀ (T : ℝ) (u v : ℝ → Space → Space) (p q : ℝ → Space → ℝ) (F G : ℝ → Space → Space),
    IsForcedSolutionOn T u p F → IsForcedSolutionOn T v q G → EnergyBoundedOn T u →
    EnergyBoundedOn T v → ∀ r : ℝ, 0 < r → ∀ t ∈ Ioo 0 T,
    (∫ x, inner ℝ (gradientAt (q t) x - gradientAt (p t) x) (cutoffPow r x • (v t x - u t x))) =
      stressPairing (v t - u t) (v t - u t) (FundSol.potential (cutoffSource r (v t - u t)))
      + stressPairing (u t) (v t - u t) (FundSol.potential (cutoffSource r (v t - u t)))
      + stressPairing (v t - u t) (u t) (FundSol.potential (cutoffSource r (v t - u t)))

def ForcedLocalEnergyStatement : Prop :=
  ∀ (T : ℝ) (u v : ℝ → Space → Space) (p q : ℝ → Space → ℝ) (F G : ℝ → Space → Space),
    IsForcedSolutionOn T u p F → IsForcedSolutionOn T v q G → ∀ r : ℝ, 0 < r →
    ContinuousOn (fun τ => cutoffEnergy r (v τ - u τ)) (Icc 0 T) ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt (fun τ => cutoffEnergy r (v τ - u τ))
      (-(∫ x, cutoffPow r x * inner ℝ (v t x - u t x) (G t x - F t x))
        + (1 / 2) * (∫ x, ‖v t x - u t x‖ ^ 2 * inner ℝ (v t x) (gradientAt (cutoffPow r) x))
        - (∫ x, cutoffPow r x * inner ℝ (v t x - u t x) (fderiv ℝ (u t) x (v t x - u t x)))
        - (∫ x, inner ℝ (gradientAt (q t) x - gradientAt (p t) x)
            (cutoffPow r x • (v t x - u t x)))) t

def FracLocalizationStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ w : Space → Space, ContDiff ℝ ∞ w → MemLp w 2 volume →
    ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun z : Space × Space =>
      (φ z.1 - φ z.2) ^ 2 * ‖w z.1 - w z.2‖ ^ 2 * ‖z.1 - z.2‖ ^ (-(3 + 2 * α))) (volume.prod volume) ∧
    ∫ x, inner ℝ (w x) (fractionalPowerAt α (fun y => φ y ^ 2 • w y) x) =
      (∫ x, inner ℝ (φ x • w x) (fractionalPowerAt α (fun y => φ y • w y) x))
      + (1 / 2) * (∫ x, (scalarPowerAt α (fun y => φ y ^ 2) x - 2 * φ x * scalarPowerAt α φ x) *
          ‖w x‖ ^ 2)
      - (fractionalNormalizer α)⁻¹ / 4 * ∫ z : Space × Space,
          (φ z.1 - φ z.2) ^ 2 * ‖w z.1 - w z.2‖ ^ 2 * ‖z.1 - z.2‖ ^ (-(3 + 2 * α)) ∂(volume.prod volume)

def FracGradientBoundStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∀ W : Space → Space, ContDiff ℝ ∞ W → HasCompactSupport W →
    0 ≤ ∫ x, inner ℝ (W x) (fractionalPowerAt α W x) ∧
    (∫ x, ∑ i, ‖fderiv ℝ W x (unitVector i)‖ ^ 2) ≤
      (∫ x, ‖W x‖ ^ 2) + ∫ x, inner ℝ (W x) (fractionalPowerAt α W x)

def cutoffFracDissipation (α r : ℝ) (w : Space → Space) : ℝ :=
  ∫ x, inner ℝ (radialCutoff r x ^ 2 • w x) (fractionalPowerAt α (fun y => radialCutoff r y ^ 2 • w y) x)

def FracCutoffLowerBoundStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∃ r₀ C : ℝ, 1 ≤ r₀ ∧ ∀ w : Space → Space, ContDiff ℝ ∞ w →
    ∀ a : ℝ, 0 ≤ a → ∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2) ≤ ENNReal.ofReal (a ^ 2) → ∀ r : ℝ, r₀ ≤ r →
    (3 / 4) * cutoffFracDissipation α r w - C * a ^ 2 / r ^ 2 ≤
      ∫ x, inner ℝ (w x) (fractionalPowerAt α (fun y => cutoffPow r y • w y) x)

def FracSixthNormStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 3 / 2 → ∃ S : ℝ, 0 ≤ S ∧ ∀ (A : ℝ) (w : Space → Space),
    IsFiniteEnergyField A w → ∀ r : ℝ, 1 ≤ r →
    cutoffSixthNorm r w ≤ S * (A + Real.sqrt (cutoffFracDissipation α r w))

def FracDifferenceStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∃ K r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (A U₀ U₁ : ℝ) (u w : Space → Space),
    IsDifferenceData A U₀ U₁ u w → ∀ r : ℝ, r₀ ≤ r →
    fracDifferenceRHS α r u w ≤ 2 * U₁ * cutoffEnergy r w + K * (1 + U₀) * (A ^ 2 + A ^ 6) / r

def FracUniquenessStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (T : ℝ) (u v : ℝ → Space → Space) (p q : ℝ → Space → ℝ),
    FracSolutionOn α T u p → FracSolutionOn α T v q → EnergyBoundedOn T u → EnergyBoundedOn T v →
    GradientBoundedOn T u → u 0 = v 0 → ∀ t ∈ Icc 0 T, u t = v t

end Breakdown
