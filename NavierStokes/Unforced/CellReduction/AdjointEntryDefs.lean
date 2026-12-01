/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedStatement
public import NavierStokes.Unforced.CertCell.StatementDefs
public import NavierStokes.Unforced.Cert.StatementLemmas

/-!
# The classes of fields of the adjoint defect: adjoint fields, potentials, residuals, pins

The integrations by parts behind the adjoint defect need regularity and decay of the fields, and we
define here the classes that record them. `Breakdown.AdjointDefect.IsAdjointField` asks that `ζ` is
`C¹`, time periodic, divergence free, has a weak second derivative, and decays like `C/(1 + ‖y‖)^γ`
with `γ > 5/2`. `Breakdown.AdjointDefect.RemainderDualBound` says that `|∫₀¹ ∫ ⟨v, R⟩| ≤ ρ ‖∇v‖` for
all `v` in `L⁶` on time slices with weak gradient in `L²` over a period.
`NavierStokes.Unforced.CellReduction.AdjointStatements` states the estimates of the folder with
these classes.

## Motivation

Which regularity and decay must the fields of an adjoint defect entry have, so that the
integrations by parts of the folder are justified? This module defines these classes, and the
bound of a remainder in a dual norm. It serves the cell chain, in the step from a cell system
to an extended certificate (question `unforced`).

## The idea

All fields depend on a time `σ` of period one and on `y ∈ ℝ³`. An adjoint field `ζ` is `C¹`,
divergence free, has a weak second derivative, and decays like `(1 + |y|)^(-γ)` with
`γ > 5/2`; its gradient decays one order faster. A curl potential `A` of `ζ` satisfies
`curl A = ζ` and decays with a rate `β > 3/2`. A flow piece is a bounded `C¹` divergence-free
field with `|∇W| ≤ D/(1 + |y|)`. A residual field is a pair `(T, K)` of a vector field and a
matrix field with decay, such that `K` has a weak divergence. Potential data are two vector
potentials `θ` and `φ`, a matrix flux and a scalar pressure, with decay and weak derivatives.
`RemainderDualBound R ρ` says that `R` acts on fields `v` with gradient in `L²` over a period
with norm at most `ρ`: `|∫₀¹ ∫ ⟨v, R⟩| ≤ ρ ‖∇v‖`. The pins of a certificate are matrix fields
`χ_l` that define the linear functionals `∫₀¹ ∫ ⟨∇v, χ_l⟩`. Pin data are potentials and
generators with support in a ball; the conditions of a cell system bound the distance of the
pins to the gradients of the potentials, and of the potentials to the generators.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.AdjointDefect.IsWeakMatrixDivergence`,
  `Breakdown.AdjointDefect.IsWeakScalarGradient`: `d` is the weak divergence of a matrix field,
  `g` is the weak gradient of a scalar, against test functions, for locally integrable fields.
* **definition** `Breakdown.AdjointDefect.curlAt`: the curl of a vector field at a point,
  written with the derivative.
* **definition** `Breakdown.AdjointDefect.periodInnerIntegral`,
  `Breakdown.AdjointDefect.periodMatrixIntegral`, `Breakdown.gradientNorm` (in
  `NavierStokes.Unforced.Cert.StatementLemmas`): the numbers `∫₀¹ ∫ ⟨v, T⟩`, `∫₀¹ ∫ ⟨G, K⟩` and
  `(∫₀¹ ∫ |G|²)^(1/2)`.
* **definition** `Breakdown.AdjointDefect.IsAdjointField`,
  `Breakdown.AdjointDefect.IsCurlPotential`, `Breakdown.AdjointDefect.IsFlowPiece`: the three
  classes of fields described above, with their constants and rates.
* **definition** `Breakdown.AdjointDefect.IsResidualField`,
  `Breakdown.AdjointDefect.IsPotentialData`: `|T| ≤ C/(1 + |y|)^γ`, `|K| ≤ C/(1 + |y|)^(γ+1)`
  and `|div K| ≤ C/(1 + |y|)^γ` with `γ > 5/2`; for potential data, `C¹` potentials with weak
  second derivatives, a flux with weak divergence, a pressure with weak gradient, and decay
  bounds of each of them with one constant `C`.
* **definition** `Breakdown.AdjointDefect.RemainderDualBound`: for all measurable `v` with
  `v σ` in `L⁶` and weak gradient `G` in `L²` over a period, the slice pairings with `R` are
  integrable and `|∫₀¹ ∫ ⟨v, R⟩| ≤ ρ · gradientNorm G`.
* **definition** `Breakdown.AdjointDefect.IsPinData`: for pins `χ_l` and pin data (potentials
  and generators): measurability, potentials with weak gradient in `L²` over a period,
  potentials and generators that vanish for `‖y‖ ≥ R₀`, generators that are `C¹`, time periodic
  and have a weak second derivative bounded by `C`.
* **general lemma** `Breakdown.AdjointDefect.field_C_nonneg`,
  `Breakdown.AdjointDefect.flow_D_nonneg`, in the last section of the file: basic facts that several
  modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Cert.ExtendedStatement` and
`NavierStokes.Unforced.CertCell.StatementDefs`, where `Breakdown.AdjointDefect.PotentialData`,
`Breakdown.AdjointDefect.PinData` and `Breakdown.AdjointDefect.AdjointDefectEntry` are defined.
`NavierStokes.Unforced.CellReduction.AdjointStatements`,
`NavierStokes.Unforced.CellReduction.AdjointAssemblyStatements` and
`NavierStokes.Unforced.CellReduction.PotentialShape` import it, and most modules of the folder
with the prefix `Adjoint` use its classes.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. That the fields of a cell
system belong to these classes is proved in other modules of the folder, for example in
`Breakdown.CellReduction.Instantiation.adjointField_holds_of`. -/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace AdjointDefect

def IsWeakMatrixDivergence (K : Space → (Space →L[ℝ] Space)) (d : Space → Space) : Prop :=
  LocallyIntegrable K ∧ LocallyIntegrable d ∧
    ∀ φ, IsTestFunction φ → ∀ c : Fin 3,
      ∫ y, φ y * d y c = -∫ y, ∑ i : Fin 3, fderiv ℝ φ y (unitVector i) * K y (unitVector i) c

def IsWeakScalarGradient (p : Space → ℝ) (g : Space → Space) : Prop :=
  LocallyIntegrable p ∧ LocallyIntegrable g ∧
    ∀ φ, IsTestFunction φ → ∀ i : Fin 3,
      ∫ y, φ y * g y i = -∫ y, fderiv ℝ φ y (unitVector i) * p y

/-- The curl of a vector field at a point, written with the derivative. -/
def curlAt (A : Space → Space) (y : Space) : Space :=
  (fderiv ℝ A y (unitVector 1) 2 - fderiv ℝ A y (unitVector 2) 1) • unitVector 0
    + (fderiv ℝ A y (unitVector 2) 0 - fderiv ℝ A y (unitVector 0) 2) • unitVector 1
    + (fderiv ℝ A y (unitVector 0) 1 - fderiv ℝ A y (unitVector 1) 0) • unitVector 2

def periodInnerIntegral (v T : ℝ → Space → Space) : ℝ :=
  ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (v σ y) (T σ y)

def periodMatrixIntegral (G K : ℝ → Space → (Space →L[ℝ] Space)) : ℝ :=
  ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, matInner (G σ y) (K σ y)

structure IsAdjointField (ζ : ℝ → Space → Space) (C γ : ℝ) : Prop where
  rate_gt : 5 / 2 < γ
  smooth : ContDiff ℝ 1 (fun z : ℝ × Space => ζ z.1 z.2)
  periodic : IsTimePeriodic ζ
  divergence_free : ∀ σ y, divergenceAt (ζ σ) y = 0
  second_weak : ∀ σ, ∀ j : Fin 3, IsWeakGradient (fun y => fderiv ℝ (ζ σ) y (unitVector j))
    (fun y => (secondDeriv (ζ σ) y).flip (unitVector j))
  decay : ∀ σ y, ‖ζ σ y‖ ≤ C / (1 + ‖y‖) ^ γ ∧ ‖timeDerivative ζ σ y‖ ≤ C / (1 + ‖y‖) ^ γ ∧
    ‖fderiv ℝ (ζ σ) y‖ ≤ C / (1 + ‖y‖) ^ (γ + 1)
  second_decay : ∀ σ, ∀ᵐ y, ‖secondDeriv (ζ σ) y‖ ≤ C / (1 + ‖y‖) ^ γ
  second_differentiable : ∀ σ, ∀ᵐ y, DifferentiableAt ℝ (fun x => fderiv ℝ (ζ σ) x) y

structure IsCurlPotential (ζ A : ℝ → Space → Space) (C β : ℝ) : Prop where
  rate_gt : 3 / 2 < β
  smooth : ContDiff ℝ 1 (fun z : ℝ × Space => A z.1 z.2)
  periodic : IsTimePeriodic A
  curl_eq : ∀ σ y, curlAt (A σ) y = ζ σ y
  decay : ∀ σ y, ‖A σ y‖ ≤ C / (1 + ‖y‖) ^ β ∧ ‖timeDerivative A σ y‖ ≤ C / (1 + ‖y‖) ^ β ∧
    ‖fderiv ℝ (A σ) y‖ ≤ C / (1 + ‖y‖) ^ (β + 1)

structure IsFlowPiece (W : ℝ → Space → Space) (D : ℝ) : Prop where
  smooth : ContDiff ℝ 1 (fun z : ℝ × Space => W z.1 z.2)
  periodic : IsTimePeriodic W
  divergence_free : ∀ σ y, divergenceAt (W σ) y = 0
  decay : ∀ σ y, ‖W σ y‖ ≤ D ∧ ‖fderiv ℝ (W σ) y‖ ≤ D / (1 + ‖y‖)

structure IsResidualField (T : ℝ → Space → Space) (K : ℝ → Space → (Space →L[ℝ] Space)) (C γ : ℝ) :
    Prop where
  rate_gt : 5 / 2 < γ
  residual_measurable : AEStronglyMeasurable (fun z : ℝ × Space => T z.1 z.2) volume
  flux_measurable : AEStronglyMeasurable (fun z : ℝ × Space => K z.1 z.2) volume
  flux_weak : ∀ σ, IsWeakMatrixDivergence (K σ) (matrixDivergence (K σ))
  decay : ∀ σ y, ‖T σ y‖ ≤ C / (1 + ‖y‖) ^ γ ∧ ‖K σ y‖ ≤ C / (1 + ‖y‖) ^ (γ + 1)
  flux_div_decay : ∀ σ, ∀ᵐ y, ‖matrixDivergence (K σ) y‖ ≤ C / (1 + ‖y‖) ^ γ

structure IsPotentialData (p : PotentialData) (C : ℝ) : Prop where
  theta_smooth : ContDiff ℝ 1 (fun z : ℝ × Space => p.theta z.1 z.2)
  phi_smooth : ContDiff ℝ 1 (fun z : ℝ × Space => p.phi z.1 z.2)
  flux_measurable : AEStronglyMeasurable (fun z : ℝ × Space => p.flux z.1 z.2) volume
  pressure_measurable : AEStronglyMeasurable (fun z : ℝ × Space => p.pressure z.1 z.2) volume
  theta_weak : ∀ σ, ∀ j : Fin 3, IsWeakGradient (fun y => fderiv ℝ (p.theta σ) y (unitVector j))
    (fun y => (secondDeriv (p.theta σ) y).flip (unitVector j))
  phi_weak : ∀ σ, ∀ j : Fin 3, IsWeakGradient (fun y => fderiv ℝ (p.phi σ) y (unitVector j))
    (fun y => (secondDeriv (p.phi σ) y).flip (unitVector j))
  flux_weak : ∀ σ, IsWeakMatrixDivergence (p.flux σ) (matrixDivergence (p.flux σ))
  pressure_weak : ∀ σ, IsWeakScalarGradient (p.pressure σ) (gradientAt (p.pressure σ))
  value_decay : ∀ σ y, ‖p.theta σ y‖ ≤ C / (1 + ‖y‖) ^ 2 ∧ ‖fderiv ℝ (p.theta σ) y‖ ≤ C / (1 + ‖y‖) ^ 3 ∧
    ‖p.phi σ y‖ ≤ C / (1 + ‖y‖) ∧ ‖fderiv ℝ (p.phi σ) y‖ ≤ C / (1 + ‖y‖) ^ 2 ∧
    ‖p.flux σ y‖ ≤ C / (1 + ‖y‖) ^ 2 ∧ |p.pressure σ y| ≤ C / (1 + ‖y‖) ^ 2
  second_decay : ∀ σ, ∀ᵐ y, ‖secondDerivTrace (secondDeriv (p.theta σ) y)‖ ≤ C / (1 + ‖y‖) ^ 4 ∧
    ‖secondDerivTrace (secondDeriv (p.phi σ) y)‖ ≤ C / (1 + ‖y‖) ^ 3 ∧
    ‖y‖ * ‖matrixDivergence (p.flux σ) y‖ ≤ C / (1 + ‖y‖) ^ 2 ∧
    ‖y‖ * ‖gradientAt (p.pressure σ) y‖ ≤ C ∧ ‖y‖ ^ 3 * ‖gradientAt (p.pressure σ) y‖ ≤ C

/-- The property that `|∫₀¹ ∫ ⟨v, R⟩| ≤ ρ · gradientNorm G` for all `v` with slices in `L⁶` and weak
gradient `G` in `L²` over a period. Here `v` and `G` are measurable on `ℝ × ℝ³`, and for almost
every `σ` the slice `v σ` is in `L⁶` with weak gradient `G σ`. The property also asks that
`⟨v σ, R σ⟩` is integrable for almost every `σ` in `[0, 1]` and that these integrals are integrable
over `[0, 1]`. -/
def RemainderDualBound (R : ℝ → Space → Space) (ρ : ℝ) : Prop :=
  ∀ (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space)),
    AEStronglyMeasurable (fun z : ℝ × Space => v z.1 z.2) volume →
    AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2) volume →
    (∀ᵐ σ, IsWeakGradient (v σ) (G σ)) →
    (∀ᵐ σ, ∫⁻ y, ENNReal.ofReal (‖v σ y‖ ^ 6) < ⊤) →
    periodLIntegral (fun σ y => matSq (G σ y)) < ⊤ →
    (∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), Integrable (fun y => inner ℝ (v σ y) (R σ y))) ∧
      IntegrableOn (fun σ => ∫ y, inner ℝ (v σ y) (R σ y)) (Set.Icc (0 : ℝ) 1) ∧
      |periodInnerIntegral v R| ≤ ρ * gradientNorm G

/-- The conditions on pins `χ l` and pin data `p`, its potentials and generators, with the constants
`C` and `R₀`. The pins, the potentials and the gradients of the potentials are measurable, each
potential has its gradient as weak gradient, in `L²` over a period, and potentials and generators
vanish for `‖y‖ ≥ R₀`. The generators are `C¹` in `(σ, y)` and time periodic, and their gradients
are differentiable almost everywhere and have the second derivative as weak gradient, with norm at
most `C` almost everywhere. -/
structure IsPinData {k : ℕ} (χ : Fin k → ℝ → Space → (Space →L[ℝ] Space)) (p : PinData k)
    (C R₀ : ℝ) : Prop where
  pin_measurable : ∀ l, AEStronglyMeasurable (fun z : ℝ × Space => χ l z.1 z.2) volume
  potential_measurable : ∀ l, AEStronglyMeasurable (fun z : ℝ × Space => p.potential l z.1 z.2) volume
  potentialGrad_measurable : ∀ l,
    AEStronglyMeasurable (fun z : ℝ × Space => fderiv ℝ (p.potential l z.1) z.2) volume
  potential_weak : ∀ l σ, IsWeakGradient (p.potential l σ) (fun y => fderiv ℝ (p.potential l σ) y)
  potentialGrad_finite : ∀ l, periodLIntegral (fun σ y => matSq (fderiv ℝ (p.potential l σ) y)) < ⊤
  potential_support : ∀ l σ y, R₀ ≤ ‖y‖ → p.potential l σ y = 0
  generator_smooth : ∀ l, ContDiff ℝ 1 (fun z : ℝ × Space => p.generator l z.1 z.2)
  generator_periodic : ∀ l, IsTimePeriodic (p.generator l)
  generator_weak : ∀ l σ, ∀ j : Fin 3, IsWeakGradient (fun y => fderiv ℝ (p.generator l σ) y (unitVector j))
    (fun y => (secondDeriv (p.generator l σ) y).flip (unitVector j))
  generator_support : ∀ l σ y, R₀ ≤ ‖y‖ → p.generator l σ y = 0
  generatorSecond_bound : ∀ l σ, ∀ᵐ y, ‖secondDeriv (p.generator l σ) y‖ ≤ C
  generator_differentiable : ∀ l σ, ∀ᵐ y, DifferentiableAt ℝ (fun x => fderiv ℝ (p.generator l σ) x) y

namespace AdjointDefectEntry

variable {k : ℕ} (r : AdjointDefectEntry k)

end AdjointDefectEntry

end AdjointDefect

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.AdjointDefect

section

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

/-- If `ζ` is an adjoint field with the constant `C` and the rate `γ` (`IsAdjointField ζ C γ`), then
`0 ≤ C`. The decay clause at `σ = 0` and `y = 0` gives `‖ζ 0 0‖ ≤ C`. -/
theorem field_C_nonneg {ζ : ℝ → Space → Space} {C γ : ℝ} (hζ : IsAdjointField ζ C γ) : 0 ≤ C := by
  have h := (hζ.decay 0 0).1
  simp only [norm_zero, add_zero, Real.one_rpow, div_one] at h
  exact (norm_nonneg _).trans h

/-- If `W` is a flow piece with the constant `D` (`IsFlowPiece W D`), then `0 ≤ D`. The decay clause
gives `‖W 0 0‖ ≤ D`. -/
theorem flow_D_nonneg {W : ℝ → Space → Space} {D : ℝ} (hW : IsFlowPiece W D) : 0 ≤ D :=
  (norm_nonneg _).trans (hW.decay 0 0).1

end

end Breakdown.AdjointDefect
