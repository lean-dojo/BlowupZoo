/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusStep
public import NavierStokes.Unforced.Frac.StTorusForce
public import NavierStokes.Unforced.Torus.HeatComparisonStatements
public import NavierStokes.Unforced.Torus.StatementsShell
public import PDE.Analysis.Complex.Definitions

/-!
# Shell operators and heat comparison for the fractional equation: definitions and statements

## Motivation

The right inverse of the linearized problem is carried from `ℝ³` to the torus through shell
data: the values and gradients of a perturbation on a ball, which is all that the linearized
term with a compactly supported test field reads. What are the source operators into and
out of shell data for the fractional heat flow, and what must be shown about them? This
module defines them and states the lemmas. It serves the analogue with fractional
dissipation of the comparison step of the torus chain (question `unforced`).

## The idea

For a test field `φ` with support in the ball of radius `b`, the term
`(φ·∇)z + (z·∇)φ` is formed from shell data of `z` (`advectShell`). The source operator then
applies the fractional heat flow with the projection onto divergence-free fields: on `ℝ³`
this is `Freq.fracHeatSolenoidal`, on the torus `fracSourceOp`, which moves the field into
the cell at the space scale `√(simScale α μ) = μ^(1/(2α))` and applies `fracTorusForce`. The
factor statements say that twice the bilinear term with `φ` equals the source operator
applied to the shell data. The comparison statements say that, for a small scale `μ`, the
shell data of the torus heat flows are close to those of the heat flows on `ℝ³`. As in the
folder `Torus` this is reduced to densities in the frequency `ξ`: the data on `ℝ³` are
integrals of the densities, the data on the torus are lattice sums, and lattice sums
converge to integrals when the densities have decay and local Lipschitz bounds.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.Periodic.simScale`: `μ^(1/α)`, the square of the space scale
  that belongs to the time scale `μ`.
* **definition** `Breakdown.Periodic.fracSourceOp`: for `μ > 0` the map
  `A ↦ fracTorusForce α (μτ) (A ∘ simCoord (simScale α μ))` from `L²` to `V` as a bounded
  operator, defined by choice from `Breakdown.Periodic.FracSourceOpSpec` with the default
  zero (`Breakdown.Periodic.fracSourceFun` is the map).
* **definition** `Breakdown.Periodic.fracLambdaR3`, `Breakdown.Periodic.fracLambdaTorus`: the
  maps `-(fracHeatSolenoidal α τ ∘ advectShell φ b)` into `Freq.X` and
  `-μ^(-1/(4α)) (fracSourceOp α μ τ ∘ advectShell φ b)` into `V`.
* **definition** `Breakdown.Periodic.FracR3Factor`, `Breakdown.Periodic.FracTorusFactor`:
  `2 B(τ)(embedX φ, v)` is `fracLambdaR3` of the shell data of `v`; on the torus the same
  with the kernel at `μτ`, the factor `μ^(3/(4α))` and the transplanted test field.
* **definition** `Breakdown.Periodic.FracR3LambdaBound`,
  `Breakdown.Periodic.FracTorusLambdaBound`: both maps have norm at most
  `C τ^(-3/(4α)) ‖embedX φ‖`; on the torus for a shell scale and `μτ ≤ 1`.
* **definition** `Breakdown.Periodic.FracHeatSolenoidalComparison`,
  `Breakdown.Periodic.FracFreeHeatComparison`: for `δ > 0` and small `μ`, the shell data of
  the torus source flow of `A` and of the source flow on `ℝ³` differ by at most `δ` times
  the `L^(3/2)` norm of `A`, for `τ ∈ [ε, 1/ε]` and `A` supported in a ball; and the shell
  data of the free heat flows of a test field differ by at most `δ` for `τ ∈ [0, 1/ε]`.
* **definition** `Breakdown.Periodic.fracValueDensity`, `Breakdown.Periodic.fracGradDensity`,
  `Breakdown.Periodic.fracFreeDensity`, `Breakdown.Periodic.fracFreeGradDensity`: the
  densities `e^(2πi ξ·y) e^(-τ (2π|ξ|)^(2α)) P_ξ Â(ξ)`, the same times `2πi ξⱼ`, and the two
  with `φ̂(ξ)` in place of `P_ξ Â(ξ)`.
* **definition** `Breakdown.Periodic.FracTorusSourceSeries`,
  `Breakdown.Periodic.FracTorusFreeSeries`, `Breakdown.Periodic.FracR3ValueFormula`,
  `Breakdown.Periodic.FracR3FreeFormula`: on the torus the scaled series at the point
  `c + √(simScale α μ) y` are lattice sums of the densities; on `ℝ³` velocity and gradient
  are the real parts of their integrals.
* and 8 further propositions: existence and continuity of the source operators, a factor
  formula for `fracHeatSolenoidal`, and bounds and increment bounds of the densities.
* **general lemma** `Breakdown.Periodic.fracSourceOp_eq_fracTorusForce`, in the last section of the
  file: basic facts that several modules use. Each has its own docstring.
* **general lemma** `Breakdown.Periodic.simScale_pos`, `Breakdown.Periodic.lambda_cont`,
  `Breakdown.Periodic.isShellScale_sim`, `Breakdown.Periodic.simScale_le_one`,
  `Breakdown.Periodic.lambdaTorus_continuousOn` and 5 more, in the last section of the file: basic
  facts that several modules use. Each has its own docstring.

## Relations

Shell data, the restrictions, `advectShell` and the transplant are those of
`NavierStokes.Unforced.Torus.ShellDefs`; lattice sums and the classical densities are in
`NavierStokes.Unforced.Torus.HeatComparisonStatements`. The propositions are proved in
`NavierStokes.Unforced.Frac.TorusSource`, `NavierStokes.Unforced.Frac.TorusShellR3`,
`NavierStokes.Unforced.Frac.TorusShellTorus`, `NavierStokes.Unforced.Frac.TorusShellLambda`,
`NavierStokes.Unforced.Frac.TorusHeatSolenoidalCont` and the five modules
`Frac.TorusHeatCompare*`. `NavierStokes.Unforced.Frac.StTorusInverse` builds the operators on
sequences of pieces from `Breakdown.Periodic.fracLambdaR3` and
`Breakdown.Periodic.fracLambdaTorus`.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here.
`Breakdown.Periodic.fracSourceOp` is defined by choice, so it is the described map only where
`Breakdown.Periodic.FracSourceOpExists` is proved. -/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

def simScale (α μ : ℝ) : ℝ := μ ^ (1 / α)

def fracSourceFun (α μ τ : ℝ) (A : Freq.L2R) : V :=
  if 0 < μ then fracTorusForce α (μ * τ) (fun x => (A : Space → Space) (simCoord (simScale α μ) x)) else 0

def FracSourceOpSpec (α μ τ : ℝ) (S : Freq.L2R →L[ℝ] V) : Prop := ∀ A, S A = fracSourceFun α μ τ A

open Classical in
def fracSourceOp (α μ τ : ℝ) : Freq.L2R →L[ℝ] V :=
  if h : ∃ S, FracSourceOpSpec α μ τ S then h.choose else 0

def FracSourceOpExists (α : ℝ) : Prop := ∀ μ τ : ℝ, ∃ S, FracSourceOpSpec α μ τ S

def FracSourceOpContinuous (α : ℝ) : Prop :=
  ∀ (μ : ℝ) (A : Freq.L2R), 0 < μ → ContinuousOn (fun τ => fracSourceOp α μ τ A) (Ioi 0)

def FracHeatSolenoidalContinuous (α : ℝ) : Prop :=
  ∀ A : Freq.L2R, ContinuousOn (fun τ => Freq.fracHeatSolenoidal α τ A) (Ioi 0)

def fracLambdaR3 (α : ℝ) (φ : Space → Space) (hφ : IsTestField φ) (b τ : ℝ) : ShellData →L[ℝ] Freq.X :=
  -((Freq.fracHeatSolenoidal α τ).comp (advectShell φ hφ b))

def fracLambdaTorus (α : ℝ) (φ : Space → Space) (hφ : IsTestField φ) (b μ τ : ℝ) : ShellData →L[ℝ] V :=
  -((μ ^ (-(1 / (4 * α)))) • (fracSourceOp α μ τ).comp (advectShell φ hφ b))

def FracR3Factor (α : ℝ) : Prop :=
  ∀ (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ), tsupport φ ⊆ Metric.closedBall 0 b →
    ∀ τ : ℝ, 0 < τ → ∀ v : Freq.X,
      (2 : ℝ) • Freq.fracBilinX α τ (Freq.embedX φ) v = fracLambdaR3 α φ hφ b τ (restrictR3 b v)

def FracR3LambdaBound (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : Space → Space) (hφ : IsTestField φ) (b τ : ℝ), 0 < τ → ∀ ζ : ShellData,
    ‖fracLambdaR3 α φ hφ b τ ζ‖ ≤ C * τ ^ (-(3 / (4 * α))) * ‖Freq.embedX φ‖ * ‖ζ‖

def FracTorusFactor (α : ℝ) : Prop :=
  ∀ (φ : Space → Space) (hφ : IsTestField φ) (b μ : ℝ), 0 < μ → μ ≤ 1 → IsShellScale (simScale α μ) b →
    tsupport φ ⊆ Metric.closedBall 0 b → ∀ τ : ℝ, 0 < τ → ∀ z : V,
      (2 * μ ^ (3 / (4 * α))) • fracTorusKernel α (μ * τ)
          ((simScale α μ ^ (1 / 4 : ℝ)) • toV (transplantField (simScale α μ) φ)) z =
        fracLambdaTorus α φ hφ b μ τ (restrictTorus (simScale α μ) b z)

def FracTorusLambdaBound (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : Space → Space) (hφ : IsTestField φ) (b μ τ : ℝ), 0 < μ → μ ≤ 1 →
    IsShellScale (simScale α μ) b → 0 < τ → μ * τ ≤ 1 → ∀ ζ : ShellData,
      ‖fracLambdaTorus α φ hφ b μ τ ζ‖ ≤ C * τ ^ (-(3 / (4 * α))) * ‖Freq.embedX φ‖ * ‖ζ‖

def FracHeatSolenoidalComparison (α : ℝ) : Prop :=
  ∀ b b' ε δ : ℝ, 0 < b → 0 < b' → 0 < ε → 0 < δ → ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ < μ₀ →
    ∀ τ ∈ Icc ε ε⁻¹, ∀ A : Freq.L2R, (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) →
      ‖restrictTorus (simScale α μ) b ((μ ^ (-(1 / (4 * α)))) • fracSourceOp α μ τ A) -
          restrictR3 b (Freq.fracHeatSolenoidal α τ A)‖ ≤
        δ * (eLpNorm (A : Space → Space) (3 / 2) volume).toReal

def FracFreeHeatComparison (α : ℝ) : Prop :=
  ∀ (φ : Space → Space), IsTestField φ → ∀ b ε δ : ℝ, 0 < b → 0 < ε → 0 < δ →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ < μ₀ → ∀ τ ∈ Icc 0 ε⁻¹,
      ‖restrictTorus (simScale α μ) b ((simScale α μ ^ (1 / 4 : ℝ)) •
          fracTorusHeat α (μ * τ) (toV (transplantField (simScale α μ) φ))) -
        restrictR3 b (Freq.fracHeatX α τ (Freq.embedX φ))‖ ≤ δ

def fracValueDensity (α τ : ℝ) (A : Space → Space) (y ξ : Space) : Coef :=
  expChar y ξ • (Freq.fracHeatFactor α τ ξ • divFreeVec ξ (freqTrVec A ξ))

def fracGradDensity (α : ℝ) (j : Fin 3) (τ : ℝ) (A : Space → Space) (y ξ : Space) : Coef :=
  (2 * π * Complex.I * ((ξ j : ℝ) : ℂ)) • fracValueDensity α τ A y ξ

def fracFreeDensity (α τ : ℝ) (φ : Space → Space) (y ξ : Space) : Coef :=
  expChar y ξ • (Freq.fracHeatFactor α τ ξ • freqTrVec φ ξ)

def fracFreeGradDensity (α : ℝ) (j : Fin 3) (τ : ℝ) (φ : Space → Space) (y ξ : Space) : Coef :=
  (2 * π * Complex.I * ((ξ j : ℝ) : ℂ)) • fracFreeDensity α τ φ y ξ

def FracTorusSourceSeries (α : ℝ) : Prop :=
  ∀ (b b' μ τ : ℝ), 0 < μ → μ ≤ 1 → IsShellScale (simScale α μ) b →
    Real.sqrt (simScale α μ) * b' ≤ 1 / 4 → 0 < τ → ∀ A : Freq.L2R,
    (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) →
    (∀ᵐ y ∂(volume.restrict (Metric.closedBall (0 : Space) b)),
      (simScale α μ ^ (1 / 4 : ℝ)) •
          (torusSeries 6 (coeff ((μ ^ (-(1 / (4 * α)))) • fracSourceOp α μ τ A)) : Space → Coef)
        (center + Real.sqrt (simScale α μ) • y) =
        latticeSum (Real.sqrt (simScale α μ)) (fracValueDensity α τ (⇑A) y)) ∧
    ∀ j : Fin 3, ∀ᵐ y ∂(volume.restrict (Metric.closedBall (0 : Space) b)),
      (simScale α μ ^ (3 / 4 : ℝ)) •
          (torusSeries 2 (gradCoef j ((μ ^ (-(1 / (4 * α)))) • fracSourceOp α μ τ A)) : Space → Coef)
        (center + Real.sqrt (simScale α μ) • y) =
        latticeSum (Real.sqrt (simScale α μ)) (fracGradDensity α j τ (⇑A) y)

def FracTorusFreeSeries (α : ℝ) : Prop :=
  ∀ (φ : Space → Space), IsTestField φ → ∀ (b b' μ τ : ℝ), 0 < μ → μ ≤ 1 →
    IsShellScale (simScale α μ) b → IsShellScale (simScale α μ) b' →
    0 ≤ τ → tsupport φ ⊆ Metric.closedBall 0 b' →
    (∀ᵐ y ∂(volume.restrict (Metric.closedBall (0 : Space) b)),
      (simScale α μ ^ (1 / 4 : ℝ)) •
          (torusSeries 6 (coeff ((simScale α μ ^ (1 / 4 : ℝ)) •
            fracTorusHeat α (μ * τ) (toV (transplantField (simScale α μ) φ)))) : Space → Coef)
          (center + Real.sqrt (simScale α μ) • y) =
        latticeSum (Real.sqrt (simScale α μ)) (fracFreeDensity α τ φ y)) ∧
    ∀ j : Fin 3, ∀ᵐ y ∂(volume.restrict (Metric.closedBall (0 : Space) b)),
      (simScale α μ ^ (3 / 4 : ℝ)) •
          (torusSeries 2 (gradCoef j ((simScale α μ ^ (1 / 4 : ℝ)) •
            fracTorusHeat α (μ * τ) (toV (transplantField (simScale α μ) φ)))) : Space → Coef)
          (center + Real.sqrt (simScale α μ) • y) =
        latticeSum (Real.sqrt (simScale α μ)) (fracFreeGradDensity α j τ φ y)

def FracHeatSolenoidalFactor (α : ℝ) : Prop :=
  ∀ (b' τ : ℝ), 0 < τ → ∀ A : Freq.L2R,
    (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) →
    ∃ g : Freq.X, ((g : Freq.L2C) : Space → PDE.Analysis.Coef) =ᵐ[volume]
        (fun ξ => Freq.fracHeatFactor α τ ξ • divFreeVec ξ (freqTrVec (⇑A) ξ)) ∧
      Freq.IsHalfSspOf g (Freq.fracHeatSolenoidal α τ A)

def FracR3ValueFormula (α : ℝ) : Prop :=
  ∀ (b' τ : ℝ), 0 < τ → ∀ A : Freq.L2R,
    (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) →
    (Freq.velocity (Freq.fracHeatSolenoidal α τ A) : Space → Space) =ᵐ[volume]
        (fun y => Freq.realVec (∫ ξ, fracValueDensity α τ (⇑A) y ξ)) ∧
      ∀ j : Fin 3, (Freq.partialX j (Freq.fracHeatSolenoidal α τ A) : Space → Space) =ᵐ[volume]
        (fun y => Freq.realVec (∫ ξ, fracGradDensity α j τ (⇑A) y ξ))

def FracR3FreeFormula (α : ℝ) : Prop :=
  ∀ (φ : Space → Space), IsTestField φ → ∀ τ : ℝ, 0 ≤ τ →
    (Freq.velocity (Freq.fracHeatX α τ (Freq.embedX φ)) : Space → Space) =ᵐ[volume]
        (fun y => Freq.realVec (∫ ξ, fracFreeDensity α τ φ y ξ)) ∧
      ∀ j : Fin 3, (Freq.partialX j (Freq.fracHeatX α τ (Freq.embedX φ)) : Space → Space) =ᵐ[volume]
        (fun y => Freq.realVec (∫ ξ, fracFreeGradDensity α j τ φ y ξ))

def FracSourceDensityBounds (α : ℝ) : Prop :=
  ∀ b b' ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ A : Freq.L2R,
    (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) →
    (eLpNorm (A : Space → Space) (3 / 2) volume).toReal ≤ 1 →
    ∀ y : Space, ‖y‖ ≤ b → ∀ τ ∈ Icc ε ε⁻¹, ∀ ξ : Space,
      ‖fracValueDensity α τ (⇑A) y ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-4 : ℝ) ∧
      ∀ j : Fin 3, ‖fracGradDensity α j τ (⇑A) y ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-4 : ℝ)

def FracSourceDensityIncrement (α : ℝ) : Prop :=
  ∀ b b' ε r R : ℝ, 0 < ε → 0 < r → ∃ L : ℝ, ∀ A : Freq.L2R,
    (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) →
    (eLpNorm (A : Space → Space) (3 / 2) volume).toReal ≤ 1 →
    ∀ y : Space, ‖y‖ ≤ b → ∀ τ ∈ Icc ε ε⁻¹, ∀ ξ ξ' : Space,
      r ≤ ‖ξ‖ → ‖ξ‖ ≤ R → r ≤ ‖ξ'‖ → ‖ξ'‖ ≤ R →
      ‖fracValueDensity α τ (⇑A) y ξ - fracValueDensity α τ (⇑A) y ξ'‖ ≤ L * ‖ξ - ξ'‖ ∧
      ∀ j : Fin 3, ‖fracGradDensity α j τ (⇑A) y ξ - fracGradDensity α j τ (⇑A) y ξ'‖ ≤ L * ‖ξ - ξ'‖

def FracFreeDensityBounds (α : ℝ) : Prop :=
  ∀ φ : Space → Space, IsTestField φ → ∀ b ε : ℝ, 0 < ε → ∃ K : ℝ,
    ∀ y : Space, ‖y‖ ≤ b → ∀ τ ∈ Icc 0 ε⁻¹, ∀ ξ : Space,
      ‖fracFreeDensity α τ φ y ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-4 : ℝ) ∧
      ∀ j : Fin 3, ‖fracFreeGradDensity α j τ φ y ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-4 : ℝ)

def FracFreeDensityIncrement (α : ℝ) : Prop :=
  ∀ φ : Space → Space, IsTestField φ → ∀ b ε r R : ℝ, 0 < ε → 0 < r → ∃ L : ℝ,
    ∀ y : Space, ‖y‖ ≤ b → ∀ τ ∈ Icc 0 ε⁻¹, ∀ ξ ξ' : Space,
      r ≤ ‖ξ‖ → ‖ξ‖ ≤ R → r ≤ ‖ξ'‖ → ‖ξ'‖ ≤ R →
      ‖fracFreeDensity α τ φ y ξ - fracFreeDensity α τ φ y ξ'‖ ≤ L * ‖ξ - ξ'‖ ∧
      ∀ j : Fin 3, ‖fracFreeGradDensity α j τ φ y ξ - fracFreeGradDensity α j τ φ y ξ'‖ ≤ L * ‖ξ - ξ'‖

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Periodic

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

/-- If `0 < μ`, then `simScale α μ = μ ^ (1 / α)` is positive, for every real `α`. -/
theorem simScale_pos {α μ : ℝ} (hμ : 0 < μ) : 0 < simScale α μ := rpow_pos_of_pos hμ _

/-- Assume `FracHeatSolenoidalContinuous α`. For every test field `φ` (`hφ : IsTestField φ`), every
real `b` and every `ζ : ShellData`, the map `τ ↦ fracLambdaR3 α φ hφ b τ ζ` is continuous on
`Ioi 0`. It is the negative of `Freq.fracHeatSolenoidal α τ` applied to `advectShell φ hφ b ζ`. -/
theorem lambda_cont {α : ℝ} (hH : FracHeatSolenoidalContinuous α)
    (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) (ζ : ShellData) :
    ContinuousOn (fun τ => fracLambdaR3 α φ hφ b τ ζ) (Ioi 0) :=
  (hH (advectShell φ hφ b ζ)).neg

/-- If `1 < α`, `0 < T` and `T ≤ 1`, then `simScale α T ≤ 1`. -/
theorem simScale_le_one {α T : ℝ} (hα : 1 < α) (hT : 0 < T) (hT1 : T ≤ 1) : simScale α T ≤ 1 :=
  Real.rpow_le_one hT.le hT1 (one_div_pos.mpr (lt_trans one_pos hα)).le

/-- Assume `FracSourceOpContinuous α`. For every test field `φ` (`hφ : IsTestField φ`), every real
`b`, every `μ > 0` and every `ζ : ShellData`, the map `τ ↦ fracLambdaTorus α φ hφ b μ τ ζ` is
continuous on `Ioi 0`. It is a fixed multiple of `fracSourceOp α μ τ (advectShell φ hφ b ζ)`. -/
theorem lambdaTorus_continuousOn {α : ℝ} (hSC : FracSourceOpContinuous α) (φ : Space → Space)
    (hφ : IsTestField φ) (b : ℝ) {μ : ℝ} (hμ : 0 < μ) (ζ : ShellData) :
    ContinuousOn (fun τ => fracLambdaTorus α φ hφ b μ τ ζ) (Ioi 0) := by
  unfold fracLambdaTorus
  simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply]
  exact ((hSC μ (advectShell φ hφ b ζ) hμ).const_smul (μ ^ (-(1 / (4 * α))))).neg

/-- If `0 < μ`, then `Real.sqrt (simScale α μ) = μ ^ (1 / (2 * α))`. The square root is the power
`1 / 2`, and the exponents multiply. -/
theorem sqrtSim {α μ : ℝ} (hμ : 0 < μ) : Real.sqrt (simScale α μ) = μ ^ (1 / (2 * α)) := by
  rw [Real.sqrt_eq_rpow, simScale, ← Real.rpow_mul hμ.le]
  congr 1
  ring

/-- If `0 ≤ a` and `0 ≤ c`, then `simScale α (a * c) = simScale α a * simScale α c`. -/
theorem sim_mul {α a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    simScale α (a * c) = simScale α a * simScale α c := by
  unfold simScale
  exact Real.mul_rpow ha hc

/-- If `1 < α`, `0 < T`, `0 < y` and `T < y ^ α`, then `simScale α T < y`. The power `1 / α` is
applied to both sides of `T < y ^ α`. -/
theorem sim_lt {α T y : ℝ} (hα : 1 < α) (hT : 0 < T) (hy : 0 < y) (hTy : T < y ^ α) :
    simScale α T < y := by
  have hα0 : 0 < α := lt_trans one_pos hα
  have h := Real.rpow_lt_rpow hT.le hTy (one_div_pos.mpr hα0)
  unfold simScale
  rw [one_div, Real.rpow_rpow_inv hy.le hα0.ne'] at h
  rwa [one_div]

end

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal in
/-- Let `1 < α`, `0 < T ≤ 1`, `0 < lam ≤ 1`, `0 < b` and `Real.sqrt (simScale α T) * b ≤ 1 / 8`.
Then `IsShellScale (simScale α (stepScale T lam n)) b` holds for every `n : ℕ`, where
`stepScale T lam n = T * lam ^ n`. The step scale is positive and at most `T`, and
`simScale α` is monotone. -/
theorem isShellScale_sim {α T lam b : ℝ} (hα : 1 < α) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam)
    (hl1 : lam ≤ 1) (hb : 0 < b) (hTb : Real.sqrt (Periodic.simScale α T) * b ≤ 1 / 8) (n : ℕ) :
    IsShellScale (Periodic.simScale α (Periodic.stepScale T lam n)) b := by
  have hα0 : 0 ≤ 1 / α := by positivity
  have hs0 := stepScale_pos hT hl n
  have hs1 := stepScale_le_one hT1 hl hl1 n
  have hsT : Periodic.stepScale T lam n ≤ T := mul_le_of_le_one_right hT.le (pow_le_one₀ hl.le hl1)
  refine ⟨rpow_pos_of_pos hs0 _, rpow_le_one hs0.le hs1 hα0, hb, ?_⟩
  have h : Periodic.simScale α (Periodic.stepScale T lam n) ≤ Periodic.simScale α T := rpow_le_rpow hs0.le hsT hα0
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) hb.le).trans hTb

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal ContDiff in
/-- If `1 < α`, `0 < μ` and `μ ≤ T`, then `simScale α μ ≤ simScale α T`. -/
theorem simScale_mono {α μ T : ℝ} (hα : 1 < α) (hμ : 0 < μ) (h : μ ≤ T) : simScale α μ ≤ simScale α T :=
  Real.rpow_le_rpow hμ.le h (one_div_nonneg.2 (by linarith))

end Breakdown.Periodic

namespace Breakdown.Periodic

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- If `FracSourceOpExists α` and `μ > 0`, then for every `τ` and every `A` in `Freq.L2R`,
`fracSourceOp α μ τ A` is `fracTorusForce α (μ * τ)` of the field
`x ↦ A (simCoord (simScale α μ) x)`. -/
theorem fracSourceOp_eq_fracTorusForce {α : ℝ} (hE : FracSourceOpExists α) {μ : ℝ} (hμ : 0 < μ) (τ : ℝ)
    (A : Freq.L2R) :
    fracSourceOp α μ τ A =
      fracTorusForce α (μ * τ) (fun x => (A : Space → Space) (simCoord (simScale α μ) x)) := by
  have h := hE μ τ
  unfold fracSourceOp
  rw [dite_eq_left h, h.choose_spec A, fracSourceFun, ite_eq_left hμ]

end Breakdown.Periodic
