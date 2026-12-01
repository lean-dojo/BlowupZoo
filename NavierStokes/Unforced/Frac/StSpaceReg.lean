/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.RegDefs
public import NavierStokes.Unforced.Uniqueness.RegPersistAuxDefs
public import NavierStokes.Unforced.Uniqueness.RegCurve
public import NavierStokes.Unforced.Uniqueness.RegAprioriAuxMildPart1
public import NavierStokes.Unforced.Uniqueness.RegPhysAuxBasic
public import NavierStokes.Unforced.Frac.StSpace
public import NavierStokes.Unforced.Frac.StBilinH1
public import PDE.Analysis.Complex.Definitions

/-!
# Statements of the regularity theory for the fractional heat flow on the Fourier side

## Motivation

The chain on `ℝ³` needs that a mild solution from a test field is a smooth solution. For
the Navier-Stokes equations the folder `Uniqueness` proves this on the Fourier side. What
are the corresponding statements when the heat factor is `exp(-t (2π|ξ|)^(2α))`? This module
defines the objects and states the lemmas, one proposition each. It serves the analogue with
fractional dissipation of the step "a mild solution from a test field is smooth"
(question `unforced`).

## The idea

The unknown is the Fourier symbol `F(t, ξ)` of the velocity. It solves the Duhamel formula
`F(t) = E(t-a) F(a) + ∫ E(t-s) N(F(s)) ds` over `[a, t]`, with `E(t) = exp(-t (2π|ξ|)^(2α))`
and `N` the projected nonlinear term (`nonlinSymbol`). The statements follow the plan of the
classical case. A contraction in the Sobolev class `H^m`, `m ≥ 3`, gives a solution on a
short interval whose length depends on the size of the datum. An energy inequality and a
bound of the dissipation give an a priori bound of the `H^m` norm from a bound of the
homogeneous norm of order one, so the solution continues as long as that norm is bounded.
Higher regularity persists, through the smoothing of the heat factor. Then the inverse
Fourier transform of the symbol is a smooth solution of the fractional equation with a
pressure, and its embedding is a mild solution in `Freq.X`. The exponents of the gain are
those of the fractional heat factor, for example `(t-s)^(-1/(2α))`.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions: eight objects and
thirty-six propositions with a parameter `α`.

* **definition** `Breakdown.SmoothFlow.powerHeatSymbol`: the factor `exp(-t (2π|ξ|)^(2α))`.
* **definition** `Breakdown.SmoothFlow.IsPowerMildSymbol`: the Duhamel formula above, for
  every `t ∈ [a, b]` and every `ξ`.
* **definition** `Breakdown.SmoothFlow.IsPowerSymbolFlow`: a continuous curve in `H^m` on
  `[0, s]` that satisfies the Duhamel formula, is solenoidal at every time and starts at
  `F₀`.
* **definition** `Breakdown.SmoothFlow.PowerLocalStatement`: for `m ≥ 3` and `R` there is
  `δ > 0` such that every measurable solenoidal `F₀` with `‖F₀‖²` in `H^m` at most `R` has a
  solution on `[a, a + δ]` that is a continuous curve in `H^m`.
* **definition** `Breakdown.SmoothFlow.PowerAprioriStatement`: for `m ≥ 3` and `M`, `T`,
  `B₀` there is `B` such that a solenoidal solution on `[0, T']`, `T' ≤ T`, with
  `‖F(0)‖²` in `H^m` at most `B₀` and squared homogeneous norm of order one at most `M`
  has `‖F(t)‖²` in `H^m` at most `B`.
* **definition** `Breakdown.SmoothFlow.PowerFlowStatement`: a flow of order three whose
  datum has finite `H^m` norm for every `m` is a continuous curve in every `H^m`; and if
  all flows of order three from `F₀` on intervals `[0, s]`, `s ≤ T`, have squared
  homogeneous norm of order one at most `M`, then a flow exists on `[0, T]`.
* **definition** `Breakdown.SmoothFlow.PowerSolutionOnStatement`: for a solenoidal solution
  on `[0, T]` that is a continuous curve in every `H^m`, the field `physField (F t)` with
  the pressure `physScalar (pressureSymbol (F t))` is a `FracSolutionOn α T`.
* **definition** `Breakdown.SmoothFlow.PowerIdentifyStatement`: for such a solution the
  curve `t ↦ embedX (physField (F t))` is a mild solution in `Freq.X` on `[0, T]`
  (`Freq.IsFracMildX`).
* and 36 further definitions and propositions: the parts of the Duhamel map, bounds of the
  heat factor, the estimates of the contraction, concatenation, the energy inequality, the
  smoothness in time of the weighted symbol, and the formula of the bilinear term on
  physical fields.
* **general lemma** `Breakdown.SmoothFlow.integral_phi_smul_eq`,
  `Breakdown.SmoothFlow.pm_powerHeat_nonneg`, `Breakdown.SmoothFlow.pmap_symbol_le_one`,
  `Breakdown.SmoothFlow.powerHeat_continuous_sub`, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

The norms `hsNormSq`, `homNormSq`, the class `IsHsCurve` and the symbols `nonlinSymbol`,
`physField` are those of `NavierStokes.Unforced.Uniqueness.RegDefs`; the notion
`Breakdown.FracSolutionOn` is in `NavierStokes.Unforced.Frac.StSpace`. The propositions are
proved in the modules `Frac.RegPower*`, for example
`NavierStokes.Unforced.Frac.RegPowerLocal`, `NavierStokes.Unforced.Frac.RegPowerApriori`,
`NavierStokes.Unforced.Frac.RegPowerFlow`, `NavierStokes.Unforced.Frac.RegPowerSolution` and
`NavierStokes.Unforced.Frac.RegPowerIdentify`. `NavierStokes.Unforced.Frac.RegPowerGlue`
uses the last three with `Breakdown.FracMildRegularStatement`, and
`NavierStokes.Unforced.Frac.SpaceExports` closes the main ones.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. The propositions are stated
for every `α`; the proofs collected in `NavierStokes.Unforced.Frac.SpaceExports` assume `1 < α`, and
some of them `α < 3/2`. -/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown.SmoothFlow

open Breakdown.Freq

def powerHeatSymbol (α t : ℝ) (ξ : Space) : ℝ := Real.exp (-(t * (2 * π * ‖ξ‖) ^ (2 * α)))

def IsPowerMildSymbol (α : ℝ) (F : ℝ → Space → Coef) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ ξ, F t ξ = ((powerHeatSymbol α (t - a) ξ : ℝ) : ℂ) • F a ξ +
    ∫ s in a..t, ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ

def powerHeatPart (α a : ℝ) (f : Space → Coef) (t : ℝ) (ξ : Space) : Coef :=
  ((powerHeatSymbol α (t - a) ξ : ℝ) : ℂ) • f ξ

def powerMildMap (α a : ℝ) (F₀ : Space → Coef) (G : ℝ → Space → Coef) (t : ℝ) (ξ : Space) :
    Coef :=
  ((powerHeatSymbol α (t - a) ξ : ℝ) : ℂ) • F₀ ξ +
    ∫ s in a..t, ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (G s) ξ

def powerMildIntegral (α a : ℝ) (N : ℝ → Space → Coef) (t : ℝ) (ξ : Space) : Coef :=
  ∫ s in a..t, ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) • N s ξ

def IsPowerSymbolFlow (α : ℝ) (m : ℕ) (F : ℝ → Space → Coef) (F₀ : Space → Coef) (s : ℝ) :
    Prop :=
  IsHsCurve m F 0 s ∧ IsPowerMildSymbol α F 0 s ∧
    (∀ t ∈ Icc 0 s, IsSolenoidalSymbol (F t)) ∧ F 0 = F₀

def powerSymbol (α : ℝ) (f : Space → Coef) (ξ : Space) : Coef :=
  (((2 * π * ‖ξ‖) ^ (2 * α) : ℝ) : ℂ) • f ξ

def powerTimeDerivSymbol (α : ℝ) (f : Space → Coef) (ξ : Space) : Coef :=
  -powerSymbol α f ξ + nonlinSymbol f ξ

def PowerHeatGainStatement (α : ℝ) : Prop :=
  ∀ T : ℝ, ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → τ ≤ T → ∀ ξ : Space,
    ‖ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * powerHeatSymbol α τ ξ ^ 2 ≤ C * τ ^ (-(3 / (2 * α)))

def PowerHeatPartStatement (α : ℝ) : Prop :=
  (∀ f : Space → Coef, AEStronglyMeasurable f volume → ∀ a t : ℝ,
    AEStronglyMeasurable (powerHeatPart α a f t) volume) ∧
  (∀ (r : ℝ) (a t : ℝ), a ≤ t → ∀ f : Space → Coef,
    fracNormSq r (powerHeatPart α a f t) ≤ fracNormSq r f) ∧
  (∀ (m : ℕ) (f : Space → Coef), AEStronglyMeasurable f volume → hsNormSq m f < ⊤ →
    ∀ a b t₀ : ℝ, t₀ ∈ Icc a b →
      Tendsto (fun t => hsNormSq m (powerHeatPart α a f t - powerHeatPart α a f t₀))
        (𝓝[Icc a b] t₀) (𝓝 0))

def PowerMildGainStatement (α : ℝ) : Prop :=
  ∀ (F : ℝ → Space → Coef) (a b : ℝ), IsHsCurve 3 F a b → IsPowerMildSymbol α F a b →
    (∀ t ∈ Icc a b, IsSolenoidalSymbol (F t)) → ∀ r : ℝ, 0 ≤ r → ∀ B : ℝ,
    (∀ s ∈ Icc a b, fracNormSq r (F s) ≤ ENNReal.ofReal B) →
    ∃ B' : ℝ, ∀ t ∈ Icc a b,
      fracNormSq (r + 1 / 2) (F t - powerHeatPart α a (F a) t) ≤ ENNReal.ofReal B'

def PowerPersistStatement (α : ℝ) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (F : ℝ → Space → Coef) (a b : ℝ), IsHsCurve 3 F a b →
    IsPowerMildSymbol α F a b → (∀ t ∈ Icc a b, IsSolenoidalSymbol (F t)) →
    hsNormSq m (F a) < ⊤ → IsHsCurve m F a b

def PowerHeatBasicStatement (α : ℝ) : Prop :=
  (∀ t ξ, 0 ≤ powerHeatSymbol α t ξ) ∧
  (∀ t ξ, Continuous (fun s => powerHeatSymbol α (t - s) ξ)) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T t : ℝ, T ≤ t → ∀ ξ : Space,
    (1 + ‖ξ‖) * ∫ s in T..t, powerHeatSymbol α (t - s) ξ ≤ (t - T) + C * (t - T) ^ (1 - 1 / (2 * α))

def PowerHeatWeightStatement (α : ℝ) : Prop :=
  ∃ C : ℝ, ∀ a t : ℝ, a ≤ t → t ≤ a + 1 → ∀ ξ : Space,
    ∫⁻ s in Ioc a t, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) * powerHeatSymbol α (t - s) ξ ^ 2) ≤
      ENNReal.ofReal C

def PowerHeatIntegralStatement (α : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (a t : ℝ), a ≤ t → t ≤ a + 1 → ∀ N : ℝ → Space → Coef,
    Measurable (Function.uncurry N) → ∀ K : ℝ≥0∞, (∀ s ∈ Ioc a t, hsNormSq n (N s) ≤ K) →
    hsNormSq (n + 1) (fun ξ => ∫ s in a..t, ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) • N s ξ) ≤
      ENNReal.ofReal C * ENNReal.ofReal (t - a) * K

def PowerMildMapBasicStatement (α : ℝ) : Prop :=
  (∀ (a : ℝ) (F₀ : Space → Coef) (G : ℝ → Space → Coef), powerMildMap α a F₀ G a = F₀) ∧
  ∀ (a : ℝ) (F₀ : Space → Coef) (G : ℝ → Space → Coef) (t : ℝ), IsSolenoidalSymbol F₀ →
    (∀ s ∈ uIcc a t, ∀ᵐ η ∂volume, G s (-η) = conjVec (G s η)) →
    IsSolenoidalSymbol (powerMildMap α a F₀ G t)

def PowerMildMapEstStatement (α : ℝ) : Prop :=
  (∀ m : ℕ, 3 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (a δ B : ℝ) (F₀ : Space → Coef) (G : ℝ → Space → Coef), 0 < δ → δ ≤ 1 →
      AEStronglyMeasurable F₀ volume → IsHsCurve m G a (a + δ) →
      (∀ t ∈ Icc a (a + δ), hsNormSq m (G t) ≤ ENNReal.ofReal B) →
      ∀ t ∈ Icc a (a + δ),
        hsNormSq m (powerMildMap α a F₀ G t) ≤ 2 * hsNormSq m F₀ + ENNReal.ofReal (C * δ * B ^ 2)) ∧
  (∀ m : ℕ, 3 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (a δ B : ℝ) (F₀ : Space → Coef) (G H : ℝ → Space → Coef), 0 < δ → δ ≤ 1 →
      AEStronglyMeasurable F₀ volume → hsNormSq m F₀ < ⊤ →
      IsHsCurve m G a (a + δ) → IsHsCurve m H a (a + δ) →
      (∀ t ∈ Icc a (a + δ), hsNormSq m (G t) ≤ ENNReal.ofReal B) →
      (∀ t ∈ Icc a (a + δ), hsNormSq m (H t) ≤ ENNReal.ofReal B) →
      ∀ t ∈ Icc a (a + δ),
        hsNormSq m (powerMildMap α a F₀ G t - powerMildMap α a F₀ H t) ≤
          ENNReal.ofReal (C * δ * B) * ⨆ s ∈ Icc a (a + δ), hsNormSq m (G s - H s))

def PowerMildIntegralCurveStatement (α : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : ℝ) (N : ℝ → Space → Coef) (K : ℝ),
    AEStronglyMeasurable (fun p : Space × ℝ => N p.2 p.1)
      ((volume : Measure Space).prod (volume.restrict (Icc a b))) →
    (∀ s ∈ Icc a b, hsNormSq n (N s) ≤ ENNReal.ofReal K) →
    IsHsCurve (n + 1) (powerMildIntegral α a N) a b

def PowerMildMapCurveStatement (α : ℝ) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (a δ : ℝ) (F₀ : Space → Coef) (G : ℝ → Space → Coef), 0 < δ →
    AEStronglyMeasurable F₀ volume → hsNormSq m F₀ < ⊤ → IsHsCurve m G a (a + δ) →
    IsHsCurve m (powerMildMap α a F₀ G) a (a + δ)

def PowerFixedPointStatement (α : ℝ) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ R : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ (a : ℝ) (F₀ : Space → Coef), AEStronglyMeasurable F₀ volume → IsSolenoidalSymbol F₀ →
      hsNormSq m F₀ ≤ ENNReal.ofReal R →
      ∃ G : ℝ → Space → Coef, IsHsCurve m G a (a + δ) ∧
        (∀ t ∈ Icc a (a + δ), G t =ᵐ[volume] powerMildMap α a F₀ G t) ∧
        ∀ t ∈ Icc a (a + δ), ∀ᵐ ξ ∂volume, G t (-ξ) = conjVec (G t ξ)

def PowerLocalStatement (α : ℝ) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ R : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ (a : ℝ) (F₀ : Space → Coef), AEStronglyMeasurable F₀ volume → IsSolenoidalSymbol F₀ →
      hsNormSq m F₀ ≤ ENNReal.ofReal R →
      ∃ F : ℝ → Space → Coef, F a = F₀ ∧ IsHsCurve m F a (a + δ) ∧
        IsPowerMildSymbol α F a (a + δ) ∧ ∀ t ∈ Icc a (a + δ), IsSolenoidalSymbol (F t)

def PowerConcatStatement (α : ℝ) : Prop :=
  (∀ (F G : ℝ → Space → Coef) (a b c : ℝ), a ≤ b → b ≤ c → IsHsCurve 3 F a b →
    IsHsCurve 3 G b c → IsPowerMildSymbol α F a b → IsPowerMildSymbol α G b c →
    G b = F b → IsPowerMildSymbol α (fun t => if t ≤ b then F t else G t) a c) ∧
  ∀ (F : ℝ → Space → Coef) (a b b' : ℝ), b' ≤ b → IsPowerMildSymbol α F a b →
    IsPowerMildSymbol α F a b'

def PowerEnormMildStatement (α : ℝ) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∃ c : ℝ, 0 ≤ c ∧
    ∀ (T : ℝ) (F : ℝ → Space → Coef) (t : ℝ), IsHsCurve m F 0 T →
      IsPowerMildSymbol α F 0 T → (∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) → t ∈ Icc 0 T →
      ∀ ξ, ‖F t ξ‖ₑ ≤ ‖F 0 ξ‖ₑ + ∫⁻ s in Ioo 0 t,
        ENNReal.ofReal (c * (t - s) ^ (-(1 / (2 * α)))) * convEnormSum (F s) ξ

def PowerHsMildStatement (α : ℝ) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∃ C : ℝ,
    ∀ (T : ℝ) (F : ℝ → Space → Coef), IsHsCurve m F 0 T → IsPowerMildSymbol α F 0 T →
      (∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) → ∀ t ∈ Icc 0 T,
      hsNormSq m (F t) ^ (1 / 2 : ℝ) ≤ hsNormSq m (F 0) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal C * ∫⁻ s in Ioo 0 t, ENNReal.ofReal ((t - s) ^ (-(1 / (2 * α)))) *
          freqL1Norm (F s) * hsNormSq m (F s) ^ (1 / 2 : ℝ)

def PowerAEMeasStatement (α : ℝ) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ F : ℝ → Space → Coef, IsHsCurve 1 F 0 T →
    IsPowerMildSymbol α F 0 T →
    AEMeasurable (fun p : ℝ × Space => ‖F p.1 p.2‖ₑ) ((volume.restrict (Icc 0 T)).prod volume)

def PowerPointwiseDerivStatement (α : ℝ) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ F : ℝ → Space → Coef, IsPowerMildSymbol α F 0 T → ∀ ξ : Space,
    ContinuousOn (fun s => nonlinSymbol (F s) ξ) (Icc 0 T) → ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun τ => F τ ξ) (powerTimeDerivSymbol α (F t) ξ) (Icc 0 T) t

def PowerEnergyInequalityStatement (α : ℝ) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ F : ℝ → Space → Coef, IsHsCurve 1 F 0 T →
    IsPowerMildSymbol α F 0 T → ∀ ξ : Space,
    2 * ∫⁻ s in Icc 0 T, ENNReal.ofReal (‖ξ‖ ^ 2 * (2 * π * ‖ξ‖) ^ (2 * α)) * ‖F s ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖ξ‖ ^ 2) * ‖F 0 ξ‖ₑ ^ 2 +
        2 * ∫⁻ s in Icc 0 T, ENNReal.ofReal (‖ξ‖ ^ 2) * (‖F s ξ‖ₑ * ‖nonlinSymbol (F s) ξ‖ₑ)

def PowerDissipationStatement (α : ℝ) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ M T : ℝ, ∃ K : ℝ, ∀ T' ∈ Icc 0 T,
    ∀ F : ℝ → Space → Coef, IsHsCurve m F 0 T' → IsPowerMildSymbol α F 0 T' →
      (∀ t ∈ Icc 0 T', IsSolenoidalSymbol (F t)) →
      (∀ t ∈ Icc 0 T', homNormSq 1 (F t) ≤ ENNReal.ofReal M) →
      ∫⁻ s in Icc 0 T', homNormSq 2 (F s) ≤ ENNReal.ofReal K

def PowerAprioriStatement (α : ℝ) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ M T B₀ : ℝ, ∃ B : ℝ, ∀ T' ∈ Icc 0 T,
    ∀ F : ℝ → Space → Coef, IsHsCurve m F 0 T' → IsPowerMildSymbol α F 0 T' →
      (∀ t ∈ Icc 0 T', IsSolenoidalSymbol (F t)) → hsNormSq m (F 0) ≤ ENNReal.ofReal B₀ →
      (∀ t ∈ Icc 0 T', homNormSq 1 (F t) ≤ ENNReal.ofReal M) →
      ∀ t ∈ Icc 0 T', hsNormSq m (F t) ≤ ENNReal.ofReal B

def PowerWeightCurveStatement (α : ℝ) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ F : ℝ → Space → Coef, (∀ m, IsHsCurve m F 0 T) →
    IsPowerMildSymbol α F 0 T → (∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) →
    (∀ (k : ℕ), ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun τ => toWeightL1 k (F τ)) (toWeightL1 k (powerTimeDerivSymbol α (F t)))
        (Icc 0 T) t) ∧
    ∀ (k n : ℕ), ContDiffOn ℝ n (fun τ => toWeightL1 k (F τ)) (Icc 0 T)

def PowerPhysPowerStatement (α : ℝ) : Prop :=
  ∀ f : Space → Coef, MemLp f 1 (weightL1Measure 3) → ∀ x : Space,
    fractionalPowerAt α (physField f) x = physField (powerSymbol α f) x

def PowerPressureCurveStatement (α : ℝ) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ F : ℝ → Space → Coef, (∀ m, IsHsCurve m F 0 T) →
    IsPowerMildSymbol α F 0 T → (∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) → ∀ k n : ℕ,
    ContDiffOn ℝ n (fun τ => toWeightL1 k
      (fun ξ => pressureSymbol (F τ) ξ • EuclideanSpace.single (0 : Fin 3) (1 : ℂ))) (Icc 0 T)

def PowerPhysCurveStatement (α : ℝ) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ F : ℝ → Space → Coef, (∀ m, IsHsCurve m F 0 T) →
    IsPowerMildSymbol α F 0 T → (∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) →
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => physField (F z.1) z.2) (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => physScalar (pressureSymbol (F z.1)) z.2)
      (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Ioo 0 T, ∀ x : Space,
      HasDerivAt (fun τ => physField (F τ) x) (physField (powerTimeDerivSymbol α (F t)) x) t) ∧
    (∀ t ∈ Icc 0 T, Integrable (powerTimeDerivSymbol α (F t)) ∧ Integrable (advectionSymbol (F t)) ∧
      Integrable (powerSymbol α (F t)) ∧ Integrable (gradPressureSymbol (F t))) ∧
    (∀ t ∈ Icc 0 T, ∀ x : Space,
      fractionalPowerAt α (physField (F t)) x = physField (powerSymbol α (F t)) x) ∧
    ∀ t ∈ Icc 0 T, ∀ x : Space,
      gradientAt (physScalar (pressureSymbol (F t))) x = physField (gradPressureSymbol (F t)) x

def PowerSolutionOnStatement (α : ℝ) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ F : ℝ → Space → Coef, (∀ m, IsHsCurve m F 0 T) →
    IsPowerMildSymbol α F 0 T → (∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) →
    FracSolutionOn α T (fun t => physField (F t)) (fun t => physScalar (pressureSymbol (F t)))

def PowerHeatXStatement (α : ℝ) : Prop :=
  ∀ (t : ℝ) (x : X), ((fracHeatX α t x : X) : Space → Coef) =ᵐ[volume]
    fun ξ => ((fracHeatFactor α t ξ : ℝ) : ℂ) • ((x : X) : Space → Coef) ξ

def PowerSolenoidalStatement (α : ℝ) : Prop :=
  (∀ τ : ℝ, Continuous (fracPhiFactor α τ)) ∧
  (∀ (τ : ℝ) (ξ : Space), fracPhiFactor α τ (-ξ) = fracPhiFactor α τ ξ) ∧
  (∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ ξ : Space, ‖fracPhiFactor α τ ξ‖ ≤ C * (1 + τ⁻¹)) ∧
  ∀ (A : Space → Coef), MemLp A 1 volume → MemLp A 2 volume → (∀ ξ, A (-ξ) = conjVec (A ξ)) →
    ∀ τ : ℝ, 0 < τ →
    ((fracHeatSolenoidal α τ (toLpOrZero 2 (physField A)) : X) : Space → Coef) =ᵐ[volume]
      fun ξ => ((fracPhiFactor α τ ξ : ℝ) : ℂ) • divFreeC ξ (A ξ)

def PowerBilinPhysStatement (α : ℝ) : Prop :=
  ∀ f : Space → Coef, AEStronglyMeasurable f volume → IsSolenoidalSymbol f →
    (∀ m, hsNormSq m f < ⊤) → ∀ τ : ℝ, 0 < τ →
    ((fracBilinX α τ (embedX (physField f)) (embedX (physField f)) : X) : Space → Coef)
      =ᵐ[volume] fun ξ => ((fracPhiFactor α τ ξ : ℝ) : ℂ) • nonlinSymbol f ξ

def PowerBilinContinuousStatement (α : ℝ) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ F : ℝ → Space → Coef, (∀ m, IsHsCurve m F 0 T) →
    (∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) →
    (∀ t ∈ Icc 0 T, ContinuousOn
      (fun s => fracBilinX α (t - s) (embedX (physField (F s))) (embedX (physField (F s))))
      (Ico 0 t)) ∧
    ∃ C : ℝ, ∀ s ∈ Icc 0 T, ∀ τ : ℝ, 0 < τ →
      ‖fracBilinX α τ (embedX (physField (F s))) (embedX (physField (F s)))‖ ≤
        C * τ ^ (-(1 / (2 * α)))

def PowerBilinIntegralStatement (α : ℝ) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ F : ℝ → Space → Coef, (∀ m, IsHsCurve m F 0 T) →
    IsPowerMildSymbol α F 0 T → (∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) → ∀ t ∈ Icc 0 T,
    IntervalIntegrable
      (fun s => fracBilinX α (t - s) (embedX (physField (F s))) (embedX (physField (F s))))
      volume 0 t ∧
    (((∫ s in (0 : ℝ)..t,
        fracBilinX α (t - s) (embedX (physField (F s))) (embedX (physField (F s)))) : X) :
          Space → Coef) =ᵐ[volume]
      fun ξ => ∫ s in (0 : ℝ)..t, ((fracPhiFactor α (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (F s) ξ

def PowerIdentifyStatement (α : ℝ) : Prop :=
  ∀ (T : ℝ), 0 < T → ∀ F : ℝ → Space → Coef, (∀ m, IsHsCurve m F 0 T) →
    IsPowerMildSymbol α F 0 T → (∀ t ∈ Icc 0 T, IsSolenoidalSymbol (F t)) →
    IsFracMildX α (fun t => embedX (physField (F t))) 0 T

def PowerFlowStatement (α : ℝ) : Prop :=
  (∀ (F : ℝ → Space → Coef) (F₀ : Space → Coef) (s : ℝ), IsPowerSymbolFlow α 3 F F₀ s →
    (∀ m, hsNormSq m F₀ < ⊤) → ∀ m, IsHsCurve m F 0 s) ∧
  ∀ (F₀ : Space → Coef), AEStronglyMeasurable F₀ volume → IsSolenoidalSymbol F₀ →
    hsNormSq 3 F₀ < ⊤ → ∀ T M : ℝ, 0 < T →
    (∀ s ∈ Icc 0 T, ∀ F, IsPowerSymbolFlow α 3 F F₀ s → ∀ t ∈ Icc 0 s,
      homNormSq 1 (F t) ≤ ENNReal.ofReal M) →
    ∃ F, IsPowerSymbolFlow α 3 F F₀ T

end Breakdown.SmoothFlow

/-! ### Lemmas shared by several modules -/

namespace Breakdown.SmoothFlow

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal FourierTransform Topology

/-- For all real `α`, `t` and every `ξ` in `ℝ³`, the map `s ↦ powerHeatSymbol α (t - s) ξ`, with
values cast to `ℂ`, is continuous on `ℝ`. -/
theorem powerHeat_continuous_sub (α t : ℝ) (ξ : Space) :
    Continuous (fun s : ℝ => ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ)) := by
  unfold powerHeatSymbol
  fun_prop

/-- For every `v : ℝ → Coef`, `∫ s in 0..t, fracPhiFactor α (t - s) ξ • v s` equals
`2 * π * ‖ξ‖` times `∫ s in 0..t, powerHeatSymbol α (t - s) ξ • v s`, the real scalars being
cast to `ℂ`. Pointwise `fracPhiFactor α τ ξ = 2 * π * ‖ξ‖ * powerHeatSymbol α τ ξ`, and the
constant leaves the integral. -/
theorem integral_phi_smul_eq (α t : ℝ) (ξ : Space) (v : ℝ → Coef) :
    ∫ s in (0 : ℝ)..t, ((Freq.fracPhiFactor α (t - s) ξ : ℝ) : ℂ) • v s =
      (((2 * π * ‖ξ‖ : ℝ)) : ℂ) •
        ∫ s in (0 : ℝ)..t, ((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) • v s := by
  have hfac : ∀ s, ((Freq.fracPhiFactor α (t - s) ξ : ℝ) : ℂ) • v s =
      (((2 * π * ‖ξ‖ : ℝ)) : ℂ) • (((powerHeatSymbol α (t - s) ξ : ℝ) : ℂ) • v s) := by
    intro s
    rw [smul_smul]
    congr 1
    simp only [Freq.fracPhiFactor, powerHeatSymbol]
    push_cast
    ring
  simp_rw [hfac]
  rw [intervalIntegral.integral_smul]

/-- If `0 ≤ τ`, then `powerHeatSymbol α τ ξ ≤ 1` for every real `α` and every `ξ` in `ℝ³`, where
`powerHeatSymbol α τ ξ = Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α)))`. -/
theorem pmap_symbol_le_one (α : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (ξ : Space) :
    powerHeatSymbol α τ ξ ≤ 1 := by
  unfold powerHeatSymbol
  rw [Real.exp_le_one_iff, neg_nonpos]
  have : 0 ≤ (2 * π * ‖ξ‖) ^ (2 * α) := Real.rpow_nonneg (by positivity) _
  positivity

/-- For all real `α`, `τ` and every `ξ` in `ℝ³`, `0 ≤ powerHeatSymbol α τ ξ`. -/
theorem pm_powerHeat_nonneg (α τ : ℝ) (ξ : Space) : 0 ≤ powerHeatSymbol α τ ξ :=
  (Real.exp_pos _).le

end

end Breakdown.SmoothFlow
