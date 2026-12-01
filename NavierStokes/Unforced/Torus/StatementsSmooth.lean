/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Torus.Mild
public import PDE.Analysis.Complex.Definitions

/-!
# Periodic fields, their Fourier coefficients, and the statements that end the torus chain

A field is periodic if it has period one in each coordinate, and its Fourier coefficients are
integrals over the cell `[0, 1]³` against the characters `exp(-2πi k·x)`. The map
`Breakdown.Periodic.toV` sends a field to the sequence of its coefficients weighted by `√(weight k)`
if that sequence is in `V`, and to zero otherwise. The proposition `Breakdown.Periodic.TorusBlowup`
says that some smooth periodic divergence-free datum has a mild solution in `V` on `[0, T)` whose
norm is unbounded. `Breakdown.Periodic.breakdownOnTorus_of_blowup` in
`NavierStokes.Unforced.Torus.Final` derives `BreakdownOnTorus` from it and three further
propositions.

## Motivation

The statement on the torus is about smooth periodic solutions, and the construction produces
a mild solution in the sequence space `V`. This module defines the passage from fields to `V`
and states what is needed to return (question `unforced`), for the last step of the chain
`torus`.

## The idea

A field is periodic if it has period one in each coordinate. Its Fourier coefficients are
integrals over the cell `[0, 1]³` against the characters `exp (-2πi k·x)`. The map `toV` sends
a field to the sequence of its coefficients weighted by `√(weight k)`, if that sequence is in
`V`, and to zero otherwise. `TorusBlowup` says that some smooth periodic divergence-free datum
has a mild solution in `V` on an interval `[0, T)` whose norm is unbounded. The breakdown
statement follows from it with two more facts: a smooth solution with periodic velocity and
pressure is a mild solution, and a smooth solution with periodic velocity can be replaced by
one whose pressure is periodic too.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.Periodic.IsPeriodic`, `Breakdown.Periodic.cell`: period one in
  each coordinate, and the cell `[0, 1]³`.
* **definition** `Breakdown.Periodic.character`, `Breakdown.Periodic.freqTrCoef`,
  `Breakdown.Periodic.scalarCoef`: the characters and the Fourier coefficients of a vector
  field and of a function.
* **definition** `Breakdown.Periodic.toV`: the element of `V` with the weighted coefficients
  of a field, or zero.
* **definition** `Breakdown.Periodic.SmoothPeriodicIsMild`: for every smooth solution with
  viscosity one whose velocity and pressure are periodic for `t ≥ 0`, the curve
  `t ↦ toV (u t)` is a mild solution on `[0, T]` for every `T > 0`.
* **definition** `Breakdown.Periodic.MovingFrameReduction`: for every smooth solution with
  viscosity one and periodic velocity there is a smooth solution from the same datum with
  periodic velocity and periodic pressure.
* **definition** `Breakdown.Periodic.TorusBlowup`: there are a smooth periodic divergence-free
  `u₀`, a time `T > 0` and a mild solution on `[0, T)` from `toV u₀` whose norm in `V` is not
  bounded on `[0, T)`.

And two further definitions, `complexify` and `weightedCoef`.

* **definition** `Breakdown.Periodic.trigPoly`; **general lemma**
  `Breakdown.Periodic.isCompact_cell`, `Breakdown.Periodic.norm_character`,
  `Breakdown.Periodic.continuous_character`, `Breakdown.Periodic.norm_complexify`,
  `Breakdown.Periodic.measurableSet_cell` and 7 more, in the last section of the file: definitions
  and basic facts that several modules use. Each has its own docstring.

## Relations

The module uses the space `V` and the mild solutions of `NavierStokes.Unforced.Torus.Lattice`
and `NavierStokes.Unforced.Torus.Mild`. The propositions are proved by
`Breakdown.Periodic.smoothPeriodicIsMild` of `NavierStokes.Unforced.Torus.VarConst`,
`Breakdown.Periodic.movingFrameReduction` of `NavierStokes.Unforced.Torus.MovingFrame` and
`Breakdown.Periodic.torusBlowup_of_parts` of `NavierStokes.Unforced.Torus.Assembly`.
`Breakdown.Periodic.breakdownOnTorus_of_blowup` of `NavierStokes.Unforced.Torus.Final` derives
`Breakdown.BreakdownOnTorus` from them and from `MildUniqueness`.

## What stays open

Apart from the basic lemmas of its last section, the module proves nothing. `TorusBlowup` is derived
in the library only from a profile, and no profile is constructed. -/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

def IsPeriodic {E : Type*} (f : Space → E) : Prop := ∀ i x, f (x + unitVector i) = f x

def cell : Set Space := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

def complexify (x : Space) : Coef := WithLp.toLp 2 (fun i => ((x i : ℝ) : ℂ))

def character (k : Lattice) (x : Space) : ℂ :=
  Complex.exp (-(2 * π * Complex.I * ((inner ℝ (freq k) x : ℝ) : ℂ)))

def freqTrCoef (f : Space → Space) (k : Lattice) : Coef :=
  ∫ x in cell, character k x • complexify (f x)

def scalarCoef (g : Space → ℝ) (k : Lattice) : ℂ :=
  ∫ x in cell, character k x * (g x : ℂ)

def weightedCoef (f : Space → Space) (k : Lattice) : Coef := Real.sqrt (weight k) • freqTrCoef f k

open Classical in
/-- The element of `V` whose sequence is `k ↦ √(weight k) • freqTrCoef f k`, the weighted Fourier
coefficients of the field `f`. It is zero if this sequence is not in `V`. -/
def toV (f : Space → Space) : V :=
  if h : ∃ hm : Memℓp (weightedCoef f) 2, (⟨weightedCoef f, hm⟩ : Seq) ∈ fieldSpace then
    ⟨⟨weightedCoef f, h.choose⟩, h.choose_spec⟩
  else 0

/-- The proposition that a smooth solution with viscosity one whose velocity and pressure are
periodic for `t ≥ 0` gives a mild solution on the torus. In symbols, `IsSmoothSolution 1 u₀ u p`
with `u t` and `p t` periodic for `t ≥ 0` implies `IsMildOnIcc (fun t => toV (u t)) 0 T` for every
`T > 0`. -/
def SmoothPeriodicIsMild : Prop :=
  ∀ (u₀ : Space → Space) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ),
    IsSmoothSolution 1 u₀ u p → (∀ t ≥ 0, IsPeriodic (u t)) → (∀ t ≥ 0, IsPeriodic (p t)) →
      ∀ T : ℝ, 0 < T → IsMildOnIcc (fun t => toV (u t)) 0 T

/-- The proposition that a smooth solution with viscosity one and periodic velocity can be replaced
by one whose pressure is periodic too. If `IsSmoothSolution 1 u₀ u p` and `u t` is periodic for
`t ≥ 0`, there are `u'`, `p'` with `IsSmoothSolution 1 u₀ u' p'` and `u' t`, `p' t` periodic for
`t ≥ 0`. -/
def MovingFrameReduction : Prop :=
  ∀ (u₀ : Space → Space) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ),
    IsSmoothSolution 1 u₀ u p → (∀ t ≥ 0, IsPeriodic (u t)) →
      ∃ (u' : ℝ → Space → Space) (p' : ℝ → Space → ℝ), IsSmoothSolution 1 u₀ u' p' ∧
        (∀ t ≥ 0, IsPeriodic (u' t)) ∧ ∀ t ≥ 0, IsPeriodic (p' t)

/-- The statement that some mild solution on the torus has unbounded norm in `V` on a finite
interval. In full: there are a smooth, periodic, divergence-free `u₀`, a time `T > 0` and a curve
`u` in `V` with `u 0 = toV u₀` and `IsMildOn u 0 T` such that `‖u t‖` is not bounded above on
`[0, T)`. It is the conclusion of `Breakdown.Periodic.torusBlowup_of_parts`, which assumes a
profile, and one of the four hypotheses from which `Breakdown.Periodic.breakdownOnTorus_of_blowup`
derives `BreakdownOnTorus`. -/
def TorusBlowup : Prop :=
  ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧ IsPeriodic u₀ ∧ (∀ x, divergenceAt u₀ x = 0) ∧
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → V, u 0 = toV u₀ ∧ IsMildOn u 0 T ∧
      ¬ BddAbove ((fun t => ‖u t‖) '' Ico 0 T)

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Periodic

section

open MeasureTheory Set Real
open scoped ContDiff

/-- The set `cell`, the cube `[0, 1]³` in `ℝ³`, is compact. It is the preimage of a product of
three compact intervals under the homeomorphism of `ℝ³` with the space of coordinate triples. -/
theorem isCompact_cell : IsCompact Periodic.cell := by
  have h : Periodic.cell = (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹'
      Set.pi univ (fun _ => Icc (0 : ℝ) 1) := by
    ext x
    simp [Periodic.cell, Pi.le_def, forall_and]
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

/-- The map `complexify` from `ℝ³` to `ℂ³`, which reads each real coordinate as a complex number,
is continuous. -/
theorem continuous_complexify : Continuous complexify := by
  unfold complexify
  fun_prop

/-- For every lattice point `k` and every `x` in `ℝ³`, `‖character k x‖ = 1`. -/
theorem norm_character (k : Lattice) (x : Space) : ‖character k x‖ = 1 := by
  simp [character, Complex.norm_exp]

/-- For every lattice point `k`, the function `character k` on `ℝ³` is continuous. -/
theorem continuous_character (k : Lattice) : Continuous (character k) := by
  unfold character
  fun_prop

/-- For all `a` and `b` in `ℝ³`, `complexify (a - b) = complexify a - complexify b`. -/
theorem complexify_sub (a b : Space) : complexify (a - b) = complexify a - complexify b := by
  ext i
  simp [complexify]

end

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- For every `a` in `ℝ³`, `‖complexify a‖ = ‖a‖`. -/
theorem norm_complexify (a : Space) : ‖complexify a‖ = ‖a‖ := by
  simp [EuclideanSpace.norm_eq, complexify, Complex.norm_real]

open MeasureTheory Set Real Filter Topology in
open scoped ContDiff in
/-- If a field `f` on `ℝ³` satisfies `IsPeriodic f` (period one in each coordinate), then for
every vector `v` the function `x ↦ fderiv ℝ f x v` is periodic in the same sense. The
derivative of a translate of `f` is the translate of the derivative. -/
theorem isPeriodic_fderiv {f : Space → Space} (hf : IsPeriodic f) (v : Space) :
    IsPeriodic (fun x => fderiv ℝ f x v) := by
  intro i x
  have h : (fun y => f (y + unitVector i)) = f := funext fun y => hf i y
  simp only
  rw [← fderiv_comp_add_right (unitVector i), h]

section

open MeasureTheory Set Real
open scoped ContDiff

/-- For a continuous field `g` on `ℝ³` and a lattice point `k`, the function
`x ↦ character k x • complexify (g x)` is integrable on `cell`. It is continuous, and
`cell` is compact. -/
theorem integrableOn_coef {g : Space → Space} (hg : Continuous g) (k : Lattice) :
    IntegrableOn (fun x => character k x • complexify (g x)) cell := by
  exact ((continuous_character k).smul (continuous_complexify.comp hg)).continuousOn.integrableOn_compact
    isCompact_cell

/-- Every continuous function from `ℝ³` to a normed additive group is integrable on `cell`. -/
theorem integrableOn_cell {E : Type*} [NormedAddCommGroup E] {h : Space → E} (hc : Continuous h) :
    IntegrableOn h cell :=
  hc.continuousOn.integrableOn_compact isCompact_cell

end

open MeasureTheory Set Real Filter Topology in
open scoped ContDiff in
/-- The set `cell`, the cube `[0, 1]³` in `ℝ³`, is measurable. -/
theorem measurableSet_cell : MeasurableSet cell := isCompact_cell.isClosed.measurableSet

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal ContDiff in
/-- The restriction of Lebesgue measure on `ℝ³` to `cell` is a finite measure. -/
theorem finite_cell : IsFiniteMeasure (volume.restrict cell) :=
  isFiniteMeasure_restrict.2 isCompact_cell.measure_lt_top.ne

open MeasureTheory Set Real in
open scoped ContDiff in
/-- For continuous fields `g` and `h` on `ℝ³` and a lattice point `k`,
`freqTrCoef (fun x => g x - h x) k = freqTrCoef g k - freqTrCoef h k`. Both integrands are
integrable on `cell`, so the integral of the difference is the difference of the integrals. -/
theorem freqTrCoef_sub {g h : Space → Space} (hg : Continuous g) (hh : Continuous h) (k : Lattice) :
    freqTrCoef (fun x => g x - h x) k = freqTrCoef g k - freqTrCoef h k := by
  unfold freqTrCoef
  rw [← integral_sub (integrableOn_coef hg k) (integrableOn_coef hh k)]
  congr 1
  funext x
  rw [complexify_sub, smul_sub]

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Periodic

open MeasureTheory Set Real in
/-- The trigonometric polynomial with frequencies in the finite set `s` and coefficients `c`:
`trigPoly s c x = ∑ k ∈ s, character (-k) x • c k`. -/
def trigPoly (s : Finset Lattice) (c : Lattice → PDE.Analysis.Coef) (x : Space) : PDE.Analysis.Coef :=
  ∑ k ∈ s, character (-k) x • c k

end Breakdown.Periodic
