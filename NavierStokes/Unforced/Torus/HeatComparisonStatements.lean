/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsShell
public import PDE.Analysis.Complex.Definitions

/-!
# Definitions and statements for the comparison of heat flows on the torus and on ℝ³

Both sides of the heat comparison are written with one density in the frequency variable `ξ`: a
lattice sum of it on the torus, its integral on `ℝ³`. The central definitions are
`Breakdown.Periodic.valueDensity`, with `valueDensity τ A y ξ = e^(2πi ξ·y) e^(-4π²τ|ξ|²) P_ξ Â(ξ)`,
and `Breakdown.Periodic.latticeSum`, with `latticeSum h G = h³ ∑ₖ G(h k)`. We also state 14
propositions, which the `HeatComparison` modules prove and
`NavierStokes.Unforced.Torus.HeatComparison` composes.

## Motivation

The heat comparison of the torus chain (question `unforced`) shows that the shell data of a
heat flow on the torus at a small scale are close to those of the heat flow on `ℝ³`. This
module holds the definitions of that argument and the propositions that the `HeatComparison`
modules prove. The proof modules import these statements and not each other.

## The idea

Both sides are written with one density in the frequency variable `ξ`. For a source `A` the
density of the value at the point `y` is
`valueDensity τ A y ξ = e^(2πi ξ·y) e^(-4π²τ|ξ|²) P_ξ Â(ξ)`, and `gradDensity j` is the same
times `2πi ξⱼ`. For a test field `φ` the densities `freeDensity` and `freeGradDensity` have
`φ̂(ξ)` in place of `P_ξ Â(ξ)`. On `ℝ³` the shell data are the integrals of the densities
(`R3ValueFormula`, `R3FreeFormula`). On the torus at the scale `μ` they are the lattice sums
`latticeSum √μ`, that is `(√μ)³ ∑ₖ G(√μ k)` (`TorusSourceSeries`, `TorusFreeSeries`). Lattice
sums converge to integrals uniformly over families with a decay bound and local Lipschitz
bounds (`PartitionSumBound`), and the densities have such bounds (`SourceDensityBounds`,
`SourceDensitySlope`, `FreeDensityBounds`, `FreeDensitySlope`).

## Main results

Apart from the basic lemmas of its last section, the module has only definitions: nine objects and
14 propositions.

* **definition** `Breakdown.Periodic.freqTrVec`, `Breakdown.Periodic.divFreeVec`,
  `Breakdown.Periodic.expChar`: the Fourier transform on `ℝ³` of a field as a function with
  values in `ℂ³`, the projection `P_ξ` that removes the component along `ξ`, and the
  character `e^(2πi ξ·y)`.
* **definition** `Breakdown.Periodic.valueDensity`, `Breakdown.Periodic.gradDensity`,
  `Breakdown.Periodic.freeDensity`, `Breakdown.Periodic.freeGradDensity`: the four densities.
* **definition** `Breakdown.Periodic.latticeSum`, `Breakdown.Periodic.latticeIndex`: the sum
  `h³ ∑ₖ G(h k)`, and the integer vector `(⌊ξᵢ/h⌋)ᵢ` of the cube of side `h` that contains
  `ξ`.
* **definition** `Breakdown.Periodic.StepIntegral`: the integral of a step function on the
  cubes of side `h` is `h³` times the sum of its values, and `∑ₖ (1 + |h k|)^(-4)` converges.
* **definition** `Breakdown.Periodic.PartitionSumBound`: uniform convergence of lattice sums
  to integrals for a family with a decay bound and local Lipschitz bounds.
* **definition** `Breakdown.Periodic.TorusSourceSeries`,
  `Breakdown.Periodic.TorusFreeSeries`: on the ball of radius `b`, the scaled torus series of
  the source heat flow, respectively of the free heat flow of a transplanted test field, at
  the point `c + √μ y` are the lattice sums of the densities.
* **definition** `Breakdown.Periodic.R3ValueFormula`, `Breakdown.Periodic.R3FreeFormula`: on
  `ℝ³` the velocity and the gradient of the two heat flows are the real parts of the
  integrals of the densities.
* **definition** `Breakdown.Periodic.HeatDivFreeFactor`: `heatDivFree τ A` is `2π|ξ|` times an
  element of `Freq.X` with the values `e^(-4π²τ|ξ|²) P_ξ Â(ξ)`.
* and 7 further propositions: the two coefficient formulas, the pointwise form of the torus
  series, and the four bounds on the densities.
* **general lemma** `Breakdown.Periodic.divFreeVec_norm_le`, `Breakdown.Periodic.norm_expChar`,
  `Breakdown.Periodic.near_lattice`, in the last section of the file: basic facts that several
  modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Torus.StatementsShell`, which states the two
conclusions `Breakdown.Periodic.HeatDivFreeComparison` and
`Breakdown.Periodic.FreeHeatComparison`. Each proposition is proved in a `HeatComparison`
module, and `NavierStokes.Unforced.Torus.HeatComparison` composes them. The fractional
analogue `NavierStokes.Unforced.Frac.StTorusShell` reuses the definitions.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here: the rest states
propositions. Their proofs are in the `HeatComparison` modules of the folder. -/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

def divFreeVec (ξ : Space) (c : Coef) : Coef :=
  if ξ = 0 then c else c - ((∑ i, ((ξ i : ℝ) : ℂ) * c i) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) • Freq.complexifyVec ξ

def freqTrVec (A : Space → Space) (ξ : Space) : Coef :=
  FourierTransform.fourier (fun x => Freq.complexifyVec (A x)) ξ

def expChar (y ξ : Space) : ℂ := Complex.exp (2 * π * Complex.I * ((inner ℝ ξ y : ℝ) : ℂ))

def valueDensity (τ : ℝ) (A : Space → Space) (y ξ : Space) : Coef :=
  expChar y ξ • (Freq.heatFactor τ ξ • divFreeVec ξ (freqTrVec A ξ))

def gradDensity (j : Fin 3) (τ : ℝ) (A : Space → Space) (y ξ : Space) : Coef :=
  (2 * π * Complex.I * ((ξ j : ℝ) : ℂ)) • valueDensity τ A y ξ

def freeDensity (τ : ℝ) (φ : Space → Space) (y ξ : Space) : Coef :=
  expChar y ξ • (Freq.heatFactor τ ξ • freqTrVec φ ξ)

def freeGradDensity (j : Fin 3) (τ : ℝ) (φ : Space → Space) (y ξ : Space) : Coef :=
  (2 * π * Complex.I * ((ξ j : ℝ) : ℂ)) • freeDensity τ φ y ξ

def latticeSum (h : ℝ) (G : Space → Coef) : Coef := (h ^ 3) • ∑' k : Lattice, G (h • freq k)

def latticeIndex (h : ℝ) (ξ : Space) : Lattice := fun i => ⌊ξ i / h⌋

/-- The proposition that for `h > 0` the integral of a step function on the cubes of side `h` is
`h³` times the sum of its values. It also says that `∑ₖ (1 + |h k|)^(-4)` converges. The step
function is `ξ ↦ c (latticeIndex h ξ)`, with `c` nonnegative or with `∑ₖ ‖c k‖` finite, and `|h k|`
stands for `‖h • freq k‖`. -/
def StepIntegral : Prop :=
  ∀ h : ℝ, 0 < h →
    (∀ c : Lattice → ℝ≥0∞, ∫⁻ ξ, c (latticeIndex h ξ) = ENNReal.ofReal (h ^ 3) * ∑' k, c k) ∧
    (∀ c : Lattice → Coef, Summable (fun k => ‖c k‖) →
      Integrable (fun ξ => c (latticeIndex h ξ)) ∧ ∫ ξ, c (latticeIndex h ξ) = (h ^ 3) • ∑' k, c k) ∧
    Summable (fun k : Lattice => (1 + ‖h • freq k‖) ^ (-4 : ℝ))

/-- The proposition that lattice sums converge to integrals uniformly in a family `G i`. For every
`δ > 0` there is `h₀ > 0` with `‖latticeSum h (G i) - ∫ G i‖ ≤ δ` for `0 < h < h₀` and all `i`. The
family has the decay bound `‖G i ξ‖ ≤ K (1 + ‖ξ‖)^(-4)` and, on each annulus `r ≤ ‖ξ‖ ≤ R` with
`r > 0`, a common Lipschitz constant. -/
def PartitionSumBound : Prop :=
  ∀ (ι : Type) (G : ι → Space → Coef) (K : ℝ),
    (∀ i ξ, ‖G i ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-4 : ℝ)) →
    (∀ r R : ℝ, 0 < r → ∃ L : ℝ, ∀ i ξ ξ', r ≤ ‖ξ‖ → ‖ξ‖ ≤ R → r ≤ ‖ξ'‖ → ‖ξ'‖ ≤ R →
      ‖G i ξ - G i ξ'‖ ≤ L * ‖ξ - ξ'‖) →
    ∀ δ : ℝ, 0 < δ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ i,
      ‖latticeSum h (G i) - ∫ ξ, G i ξ‖ ≤ δ

def TorusSeriesPointwise : Prop :=
  ∀ c : Lattice → Coef, Summable (fun k => ‖c k‖) →
    (torusSeries 2 c : Space → Coef) =ᵐ[volume.restrict cell] (fun x => ∑' k, character (-k) x • c k) ∧
    (torusSeries 6 c : Space → Coef) =ᵐ[volume.restrict cell] (fun x => ∑' k, character (-k) x • c k)

def SourceCoefFormula : Prop :=
  ∀ (b' μ : ℝ), 0 < μ → Real.sqrt μ * b' ≤ 1 / 4 → ∀ A : Freq.L2R,
    (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) → ∀ k : Lattice,
      freqTrCoef (fun x => (A : Space → Space) (simCoord μ x)) k =
        (μ ^ (3 / 2 : ℝ)) • (character k center • freqTrVec (⇑A) (Real.sqrt μ • freq k))

def TransplantCoefFormula : Prop :=
  ∀ (φ : Space → Space), IsTestField φ → ∀ (b' μ : ℝ), 0 < μ → Real.sqrt μ * b' ≤ 1 / 4 →
    tsupport φ ⊆ Metric.closedBall 0 b' → ∀ k : Lattice,
      freqTrCoef (transplantField μ φ) k = μ • (character k center • freqTrVec φ (Real.sqrt μ • freq k))

def TorusSourceSeries : Prop :=
  ∀ (b b' μ τ : ℝ), IsShellScale μ b → Real.sqrt μ * b' ≤ 1 / 4 → 0 < τ → ∀ A : Freq.L2R,
    (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) →
    (∀ᵐ y ∂(volume.restrict (Metric.closedBall (0 : Space) b)),
      (μ ^ (1 / 4 : ℝ)) • (torusSeries 6 (coeff ((μ ^ (-(1 / 4 : ℝ))) • sourceOp μ τ A)) : Space → Coef)
        (center + Real.sqrt μ • y) = latticeSum (Real.sqrt μ) (valueDensity τ (⇑A) y)) ∧
    ∀ j : Fin 3, ∀ᵐ y ∂(volume.restrict (Metric.closedBall (0 : Space) b)),
      (μ ^ (3 / 4 : ℝ)) •
          (torusSeries 2 (gradCoef j ((μ ^ (-(1 / 4 : ℝ))) • sourceOp μ τ A)) : Space → Coef)
        (center + Real.sqrt μ • y) = latticeSum (Real.sqrt μ) (gradDensity j τ (⇑A) y)

def TorusFreeSeries : Prop :=
  ∀ (φ : Space → Space), IsTestField φ → ∀ (b b' μ τ : ℝ), IsShellScale μ b → IsShellScale μ b' →
    0 ≤ τ → tsupport φ ⊆ Metric.closedBall 0 b' →
    (∀ᵐ y ∂(volume.restrict (Metric.closedBall (0 : Space) b)),
      (μ ^ (1 / 4 : ℝ)) •
          (torusSeries 6 (coeff ((μ ^ (1 / 4 : ℝ)) • heat (μ * τ) (toV (transplantField μ φ)))) :
            Space → Coef) (center + Real.sqrt μ • y) = latticeSum (Real.sqrt μ) (freeDensity τ φ y)) ∧
    ∀ j : Fin 3, ∀ᵐ y ∂(volume.restrict (Metric.closedBall (0 : Space) b)),
      (μ ^ (3 / 4 : ℝ)) •
          (torusSeries 2 (gradCoef j ((μ ^ (1 / 4 : ℝ)) • heat (μ * τ) (toV (transplantField μ φ)))) :
            Space → Coef) (center + Real.sqrt μ • y) = latticeSum (Real.sqrt μ) (freeGradDensity j τ φ y)

/-- The proposition that `heatDivFree τ A` is `2π|ξ|` times an element `g` of `Freq.X` with the
values `e^(-4π²τ|ξ|²) P_ξ Â(ξ)` almost everywhere. It is stated for `τ > 0` and `A` in `L²` that
vanishes almost everywhere outside a closed ball about the origin. In the statement the values are
`heatFactor τ ξ • divFreeVec ξ (freqTrVec A ξ)` and the factor is `IsHalfSspOf g (heatDivFree τ A)`.
-/
def HeatDivFreeFactor : Prop :=
  ∀ (b' τ : ℝ), 0 < τ → ∀ A : Freq.L2R,
    (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) →
    ∃ g : Freq.X, ((g : Freq.L2C) : Space → PDE.Analysis.Coef) =ᵐ[volume]
        (fun ξ => Freq.heatFactor τ ξ • divFreeVec ξ (freqTrVec (⇑A) ξ)) ∧
      Freq.IsHalfSspOf g (Freq.heatDivFree τ A)

def R3ValueFormula : Prop :=
  ∀ (b' τ : ℝ), 0 < τ → ∀ A : Freq.L2R,
    (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) →
    (Freq.velocity (Freq.heatDivFree τ A) : Space → Space) =ᵐ[volume]
        (fun y => Freq.realVec (∫ ξ, valueDensity τ (⇑A) y ξ)) ∧
      ∀ j : Fin 3, (Freq.partialX j (Freq.heatDivFree τ A) : Space → Space) =ᵐ[volume]
        (fun y => Freq.realVec (∫ ξ, gradDensity j τ (⇑A) y ξ))

def R3FreeFormula : Prop :=
  ∀ (φ : Space → Space), IsTestField φ → ∀ τ : ℝ, 0 ≤ τ →
    (Freq.velocity (Freq.heatX τ (Freq.embedX φ)) : Space → Space) =ᵐ[volume]
        (fun y => Freq.realVec (∫ ξ, freeDensity τ φ y ξ)) ∧
      ∀ j : Fin 3, (Freq.partialX j (Freq.heatX τ (Freq.embedX φ)) : Space → Space) =ᵐ[volume]
        (fun y => Freq.realVec (∫ ξ, freeGradDensity j τ φ y ξ))

def SourceDensityBounds : Prop :=
  ∀ b b' ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ A : Freq.L2R,
    (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) → (eLpNorm (A : Space → Space) (3 / 2) volume).toReal ≤ 1 →
    ∀ y : Space, ‖y‖ ≤ b → ∀ τ ∈ Icc ε ε⁻¹, ∀ ξ : Space,
      ‖valueDensity τ (⇑A) y ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-4 : ℝ) ∧
      ∀ j : Fin 3, ‖gradDensity j τ (⇑A) y ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-4 : ℝ)

def SourceDensitySlope : Prop :=
  ∀ b b' ε r R : ℝ, 0 < ε → 0 < r → ∃ L : ℝ, ∀ A : Freq.L2R,
    (∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b' → A y = 0) → (eLpNorm (A : Space → Space) (3 / 2) volume).toReal ≤ 1 →
    ∀ y : Space, ‖y‖ ≤ b → ∀ τ ∈ Icc ε ε⁻¹, ∀ ξ ξ' : Space,
      r ≤ ‖ξ‖ → ‖ξ‖ ≤ R → r ≤ ‖ξ'‖ → ‖ξ'‖ ≤ R →
      ‖valueDensity τ (⇑A) y ξ - valueDensity τ (⇑A) y ξ'‖ ≤ L * ‖ξ - ξ'‖ ∧
      ∀ j : Fin 3, ‖gradDensity j τ (⇑A) y ξ - gradDensity j τ (⇑A) y ξ'‖ ≤ L * ‖ξ - ξ'‖

def FreeDensityBounds : Prop :=
  ∀ φ : Space → Space, IsTestField φ → ∀ b ε : ℝ, 0 < ε → ∃ K : ℝ,
    ∀ y : Space, ‖y‖ ≤ b → ∀ τ ∈ Icc 0 ε⁻¹, ∀ ξ : Space,
      ‖freeDensity τ φ y ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-4 : ℝ) ∧
      ∀ j : Fin 3, ‖freeGradDensity j τ φ y ξ‖ ≤ K * (1 + ‖ξ‖) ^ (-4 : ℝ)

def FreeDensitySlope : Prop :=
  ∀ φ : Space → Space, IsTestField φ → ∀ b ε r R : ℝ, 0 < ε → 0 < r → ∃ L : ℝ,
    ∀ y : Space, ‖y‖ ≤ b → ∀ τ ∈ Icc 0 ε⁻¹, ∀ ξ ξ' : Space,
      r ≤ ‖ξ‖ → ‖ξ‖ ≤ R → r ≤ ‖ξ'‖ → ‖ξ'‖ ≤ R →
      ‖freeDensity τ φ y ξ - freeDensity τ φ y ξ'‖ ≤ L * ‖ξ - ξ'‖ ∧
      ∀ j : Fin 3, ‖freeGradDensity j τ φ y ξ - freeGradDensity j τ φ y ξ'‖ ≤ L * ‖ξ - ξ'‖

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Periodic

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- For every `ξ` in `ℝ³` and every `c` in `ℂ³`, `‖divFreeVec ξ c‖ ≤ 2 * ‖c‖`. For `ξ = 0` the
vector `divFreeVec ξ c` is `c`; otherwise it is `c` minus `(∑ i, ξ i * c i) / ‖ξ‖ ^ 2` times
`ξ` read in `ℂ³`, and the subtracted vector has norm at most `‖c‖` by the Cauchy-Schwarz
inequality. -/
theorem divFreeVec_norm_le (ξ : Space) (c : Coef) : ‖divFreeVec ξ c‖ ≤ 2 * ‖c‖ := by
  unfold divFreeVec
  split_ifs with h
  · linarith [norm_nonneg c]
  refine (norm_sub_le _ _).trans ?_
  have hξ : 0 < ‖ξ‖ := norm_pos_iff.mpr h
  have hi := norm_inner_le_norm (𝕜 := ℂ) (Freq.complexifyVec ξ) c
  rw [Freq.norm_complexifyVec_eq] at hi
  have h1 : ‖((∑ i, ((ξ i : ℝ) : ℂ) * c i) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) • Freq.complexifyVec ξ‖ ≤ ‖c‖ := by
    rw [Freq.inner_eq_sum, norm_smul, norm_div, Complex.norm_real, Freq.norm_complexifyVec_eq,
      Real.norm_of_nonneg (by positivity)]
    calc ‖inner ℂ (Freq.complexifyVec ξ) c‖ / ‖ξ‖ ^ 2 * ‖ξ‖ ≤ ‖ξ‖ * ‖c‖ / ‖ξ‖ ^ 2 * ‖ξ‖ := by
          gcongr
      _ = ‖c‖ := by field_simp
  linarith

open MeasureTheory Set Real in
open scoped ENNReal ContDiff SchwartzMap in
/-- For all `y` and `ξ` in `ℝ³`, the complex number `expChar y ξ`, the exponential of
`2 * π * I * inner ℝ ξ y`, has norm one. The exponent is purely imaginary. -/
theorem norm_expChar (y ξ : Space) : ‖expChar y ξ‖ = 1 := by
  unfold expChar
  have : 2 * π * Complex.I * ((inner ℝ ξ y : ℝ) : ℂ) = ((2 * π * inner ℝ ξ y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal in
/-- For `h > 0` and every `ξ` in `ℝ³`, `‖ξ - h • freq (latticeIndex h ξ)‖ ≤ 2 * h`, where
`latticeIndex h ξ` is the lattice point with the coordinates `⌊ξ i / h⌋`. Each coordinate of
the difference lies in `[0, h)`, so the square of the norm is at most `3 * h ^ 2`. -/
theorem near_lattice {h : ℝ} (hh : 0 < h) (ξ : Space) :
    ‖ξ - h • Periodic.freq (Periodic.latticeIndex h ξ)‖ ≤ 2 * h := by
  have hc : ∀ j, ‖(ξ - h • Periodic.freq (Periodic.latticeIndex h ξ)) j‖ ≤ h := by
    intro j
    have e : (ξ - h • Periodic.freq (Periodic.latticeIndex h ξ)) j = ξ j - h * (⌊ξ j / h⌋ : ℝ) := by
      simp [freq_coord, Periodic.latticeIndex]
    rw [e, Real.norm_eq_abs, abs_le]
    have h1 := Int.floor_le (ξ j / h)
    have h2 := Int.lt_floor_add_one (ξ j / h)
    have h3 : h * (ξ j / h) = ξ j := by field_simp
    constructor
    · nlinarith
    · nlinarith
  have hsq : ‖ξ - h • Periodic.freq (Periodic.latticeIndex h ξ)‖ ^ 2 ≤ (2 * h) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have a0 := pow_le_pow_left₀ (norm_nonneg _) (hc 0) 2
    have a1 := pow_le_pow_left₀ (norm_nonneg _) (hc 1) 2
    have a2 := pow_le_pow_left₀ (norm_nonneg _) (hc 2) 2
    nlinarith [sq_nonneg h]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end Breakdown.Periodic
