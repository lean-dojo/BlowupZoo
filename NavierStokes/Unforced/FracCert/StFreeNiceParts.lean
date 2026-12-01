/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StFreeNice
public import PDE.Analysis.Complex.Definitions

/-!
# Statements: the free problem on the Fourier side

## Motivation

For a right side that is a nice field, the free linear problem of the steady certificate is
solved on the Fourier side, where it is a first order equation along the rays and the circles
about the axis. This module defines the class of solutions and states the steps that turn a
solution on the Fourier side into a solution in physical space. It serves the step "a
certificate gives a weak rotating profile" of the analogue with fractional dissipation
(question `unforced`).

## The idea

On the Fourier side the free equation reads
`(1 - 2/α) w - (1/(2α)) (∇w) ξ + a ((∇w)(Jξ) - Jw) + (2π|ξ|)^{2α} w = s`. A profile symbol is a
solution class for it: smooth away from zero, zero for large `|ξ|`, with
`|∇ʲw(ξ)| ≤ C |ξ|^{2α-4-j}`, with the symmetry of a real field and orthogonal to `ξ`. The
singularity at zero is integrable, so the field of `w` exists, and the statements say that it
is a field of second order with the right fractional power that solves the free equation.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.SteadyCert.IsProfileSymbol`: the class of profile symbols.
* **definition** `Breakdown.SteadyCert.profileSymbolLhs`, `Breakdown.SteadyCert.axialTurnC`:
  the left side of the equation on the Fourier side, and the map `z ↦ (-z₂, z₁, 0)` on `ℂ³`.
* **definition** `Breakdown.SteadyCert.FreeSymbolExistsStatement`: for a nice symbol `s` whose
  field is of the symmetry class there is a profile symbol `w`, with field of the symmetry
  class, that solves the equation for `ξ ≠ 0`.
* **definition** `Breakdown.SteadyCert.ProfileSymbolEquationStatement`: then the drift of
  `niceField w` is in `L²` and `drift (niceField w) + niceField ((2π|ξ|)^{2α} w) = niceField s`
  almost everywhere.
* **definition** `Breakdown.SteadyCert.ProfileSymbolSmoothStatement`,
  `Breakdown.SteadyCert.ProfileSymbolSixStatement`,
  `Breakdown.SteadyCert.ProfileSymbolEnergyStatement`,
  `Breakdown.SteadyCert.ProfileSymbolPowerStatement`: the field of a profile symbol is `C²`
  with zero divergence; it is in `L⁶`; its first and second derivatives are square
  integrable; and `niceField ((2π|ξ|)^{2α} w)` is its weak fractional power.
* **definition** `Breakdown.SteadyCert.ProfileSymbolRealizeStatement`: the field of a profile
  symbol of the symmetry class, with its derivatives, is a field of second order with that
  weak fractional power.
* **general lemma** `Breakdown.SteadyCert.profile_aesm`, in the last section of the file: basic
  facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.FracCert.StFreeNice`. The propositions are proved in
`NavierStokes.Unforced.FracCert.FreeSymbolExists`,
`NavierStokes.Unforced.FracCert.ProfileSymbolEquation`,
`NavierStokes.Unforced.FracCert.ProfileSymbolSix` and `NavierStokes.Unforced.FracCert.FreeNice`,
and `Breakdown.SteadyCert.freeExistsNice_of` puts them together.

## What stays open

Apart from the basic lemmas of the last section, nothing is claimed here: the rest only defines and
states. -/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace SteadyCert

def axialTurnC (z : Coef) : Coef :=
  EuclideanSpace.single 0 (-(z 1)) + EuclideanSpace.single 1 (z 0)

def IsProfileSymbol (α : ℝ) (w : Space → Coef) : Prop :=
  ContDiffOn ℝ ∞ w {ξ | ξ ≠ 0} ∧ (∃ R : ℝ, ∀ ξ : Space, R < ‖ξ‖ → w ξ = 0) ∧
    (∀ j : ℕ, ∃ C : ℝ, ∀ ξ : Space, ξ ≠ 0 → ‖iteratedFDeriv ℝ j w ξ‖ ≤ C * ‖ξ‖ ^ (2 * α - 4 - (j : ℝ))) ∧
    (∀ ξ, w (-ξ) = Freq.conjVec (w ξ)) ∧ ∀ ξ, ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) * w ξ i = 0

def profileSymbolLhs (α a : ℝ) (w : Space → Coef) (ξ : Space) : Coef :=
  (1 - 2 / α) • w ξ - (1 / (2 * α)) • fderiv ℝ w ξ ξ
    + a • (fderiv ℝ w ξ (axialTurn ξ) - axialTurnC (w ξ)) + freqPow (2 * α) ξ • w ξ

def FreeSymbolExistsStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (m : ℕ) (s : Space → Coef), Freq.IsNiceSymbol s →
    IsClassField m (Freq.niceField s) →
    ∃ w : Space → Coef, IsProfileSymbol α w ∧ IsClassField m (Freq.niceField w) ∧
      ∀ ξ : Space, ξ ≠ 0 → profileSymbolLhs α a w ξ = s ξ

def ProfileSymbolRealizeStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (m : ℕ) (w : Space → Coef), IsProfileSymbol α w →
    IsClassField m (Freq.niceField w) →
    IsSecondOrderField m (Freq.niceField w) (fun y => fderiv ℝ (Freq.niceField w) y)
        (fun y => fderiv ℝ (fun z => fderiv ℝ (Freq.niceField w) z) y) ∧
      IsWeakFractionalPower α (Freq.niceField w) (Freq.niceField (fun ξ => freqPow (2 * α) ξ • w ξ))

def ProfileSymbolEquationStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (s w : Space → Coef), Freq.IsNiceSymbol s →
    IsProfileSymbol α w → (∀ ξ : Space, ξ ≠ 0 → profileSymbolLhs α a w ξ = s ξ) →
    MemLp (driftField α a (Freq.niceField w) (fun y => fderiv ℝ (Freq.niceField w) y)) 2 volume ∧
      ∀ᵐ y ∂volume, driftField α a (Freq.niceField w) (fun y => fderiv ℝ (Freq.niceField w) y) y
        + Freq.niceField (fun ξ => freqPow (2 * α) ξ • w ξ) y = Freq.niceField s y

def ProfileSymbolSmoothStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ w : Space → Coef, IsProfileSymbol α w →
    ContDiff ℝ 2 (Freq.niceField w) ∧
      ∀ y, ∑ i : Fin 3, inner ℝ (fderiv ℝ (Freq.niceField w) y (unitVector i)) (unitVector i) = 0

def ProfileSymbolSixStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ w : Space → Coef, IsProfileSymbol α w →
    MemLp (Freq.niceField w) 6 volume

def ProfileSymbolEnergyStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ w : Space → Coef, IsProfileSymbol α w →
    Integrable (fun y => entrySq (fderiv ℝ (Freq.niceField w) y)) ∧
      Integrable (fun y => ∑ i : Fin 3, ∑ j : Fin 3,
        ‖fderiv ℝ (fun z => fderiv ℝ (Freq.niceField w) z) y (unitVector i) (unitVector j)‖ ^ 2)

def ProfileSymbolPowerStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ w : Space → Coef, IsProfileSymbol α w →
    IsWeakFractionalPower α (Freq.niceField w) (Freq.niceField (fun ξ => freqPow (2 * α) ξ • w ξ))

end SteadyCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.SteadyCert

open MeasureTheory Real in
open scoped ContDiff ENNReal FourierTransform in
/-- A profile symbol `w : ℝ³ → ℂ³` (`IsProfileSymbol α w`) is almost everywhere strongly
measurable. It is smooth, hence continuous, on the complement of the origin, and the origin
has measure zero. -/
theorem profile_aesm {α : ℝ} {w : Breakdown.Space → Coef} (hw : IsProfileSymbol α w) :
    AEStronglyMeasurable w volume := by
  have h1 : AEStronglyMeasurable w (volume.restrict ({0}ᶜ : Set Breakdown.Space)) :=
    hw.1.continuousOn.aestronglyMeasurable isClosed_singleton.isOpen_compl.measurableSet
  rwa [restrict_compl_singleton] at h1

end Breakdown.SteadyCert
