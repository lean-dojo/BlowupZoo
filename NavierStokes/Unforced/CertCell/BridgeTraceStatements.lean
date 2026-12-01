/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements
public import NavierStokes.Unforced.CertCell.CellCalculusStatements

/-!
# Statements on the traces of modes on the faces of a cell

In a cell layout the unknowns on a face are moments of the traces of the modes on that face, which
two cells compute from two sides. `Breakdown.CertCell.SideTrace.SideTraceMatchHolds` states that the
sides agree: if `f` has the weak derivative `fd` on an interval that contains `c`, `o` and `o'`,
then `sideTrace f fd c o = sideTrace f fd c o'`. Further propositions treat modes of a perturbation
and of a pressure potential, at the axis and under `z ↦ -z`. Those in use have proof modules, for
example `NavierStokes.Unforced.CertCell.SideTraceMatch`.

## Motivation

In a cell layout the unknowns on a face are moments of the traces of the modes on that face.
Two cells that share a face compute the same trace from two sides, a cell at the axis computes
it from the axis, and the reflection `z ↦ −z` exchanges the two sides of the plane `z = 0`. Do
these values agree? This module states the propositions that say so, for the velocity modes
and for the pressure modes. It serves the cell calculus of the cell layer, which derives the
coercive estimate of an extended certificate from a cell system (question `unforced`).

## The idea

`sideTrace f fd c o` is, up to a sign, the integral between `o` and `c` of
`(f(r) + (r − o) fd(r))/(c − o)`; for a function `f` with weak derivative `fd` it is the value
of `f` at `c`. The first statements say that this value does not depend on the side `o`, and
that the moments over strips of the fractional cell folder are integrals of side traces along
the face. The next statements say that the modes of a perturbation, as functions on the half
plane, have weak derivatives in `r` and `z` given by the modes of the gradient and of the
second derivative on rectangles away from the axis, and are integrable up to the axis, with
and without the weight `r`. The same is stated for the angular modes of a potential `q` of a
locally square integrable field `Q`, together with facts on potentials: two potentials of one
field differ by a constant, and a potential minus a constant is a potential. The last
statements say how strip moments and corner moments of modes behave under the reflection, for
strips that reach the axis.

## Main results

The module has definitions, and theorems that derive one proposition from others; the
theorems are not listed. The main definitions:

* **definition** `Breakdown.CertCell.SideTrace.sideTrace`: the integral formula above for the
  value at `c` from the side `o`.
* **definition** `Breakdown.CertCell.SideTrace.SideTraceMatchHolds`: if `f` has the weak
  derivative `fd` on an interval `(a, b)` that contains `c`, `o`, `o'`, with `o ≠ c ≠ o'`, then
  `sideTrace f fd c o = sideTrace f fd c o'`.
* **definition** `Breakdown.CertCell.SideTrace.HeightStripTraceHolds`: under integrability,
  `heightStripMoment c o lo hi wt F dF t` is the integral over `r ∈ [lo, hi]` of `wt(r) t(r)`
  times the side trace in `z` of `F(r, ·)`.
* **definition** `Breakdown.CertCell.SideTrace.planeVelocity`,
  `Breakdown.CertCell.SideTrace.planeGrad`, `Breakdown.CertCell.SideTrace.planeSlope`: the modes
  of the velocity, of the gradient and of the second derivative as functions of `(r, z)`.
* **definition** `Breakdown.CertCell.SideTrace.ModePlaneDerivsHolds`,
  `Breakdown.CertCell.SideTrace.ModeAxisIntegrableHolds`,
  `Breakdown.CertCell.SideTrace.ModeAxisPlainIntegrableHolds`: the weak derivatives of the
  velocity modes of a perturbation on rectangles `[lo, hi] × [zlo, zhi]` with `lo > 0`; the
  integrability on `[0, hi] × [zlo, zhi]` of `r` times the modes of `v`, `G`, `H`; and of the
  modes of `v` and `G` without the weight.
* **definition** `Breakdown.CertCell.SideTrace.IsSquareIntegrableNear`,
  `Breakdown.CertCell.SideTrace.PressureModeDerivHolds`,
  `Breakdown.CertCell.SideTrace.PressureModeIntegrableHolds`,
  `Breakdown.CertCell.SideTrace.PressurePlaneFlipHolds`,
  `Breakdown.CertCell.SideTrace.PressureStripFlipHolds`: for a field `Q` that is square
  integrable on every ball, with a potential `q`: the weak derivatives of the angular modes of
  `q` are the modes of `Q`; their integrability; if `Q` is compatible with the reflection, the
  mode `−n` at `(r, −z)` is the mode `n` at `(r, z)`, and the strip moments on `z = 0` agree.
* **definition** `Breakdown.CertCell.SideTrace.PotentialConstantHolds`,
  `Breakdown.CertCell.SideTrace.PotentialShiftHolds`: two potentials of one field differ by a
  constant almost everywhere; a potential minus a constant is a potential.
* **definition** `Breakdown.CertCell.SideTrace.HarmonicPressureSquareHolds`,
  `Breakdown.CertCell.SideTrace.HarmonicPressureFlipHolds`: the time harmonics of a periodic
  pressure field are square integrable on balls and keep the reflection symmetry.
* **definition** `Breakdown.CertCell.SideTrace.StripDataFlipAxisHolds`,
  `Breakdown.CertCell.SideTrace.CornerDataFlipAxisHolds`,
  `Breakdown.CertCell.SideTrace.IsAxisAdmissibleTest`: for a perturbation with the reflection
  symmetry, the strip moments and corner moments on `z = 0` of the mode with reflected index
  are those of the mode, up to the sign `frameSign a`, also for strips with `lo = 0`; a test
  function is admissible at the axis if `lo > 0`, or `lo = 0` and it is `r` times a continuous
  function.
* **general lemma** `Breakdown.CertCell.SideTrace.side_upper`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.CertCell.BridgeStatements` (weak derivatives, modes
on the plane) and `NavierStokes.Unforced.CertCell.CellCalculusStatements` (periodic pressure,
time harmonics). The moments `heightStripMoment`, `radialStripMoment`, `cornerMoment` and the
pressure modes are those of `NavierStokes.Unforced.FracCell.StatementDefs`. Each proposition is
proved in a module of its own, among them `NavierStokes.Unforced.CertCell.SideTraceMatch`,
`NavierStokes.Unforced.CertCell.HeightStripTrace`,
`NavierStokes.Unforced.CertCell.ModePlaneDerivatives`,
`NavierStokes.Unforced.CertCell.PressureModeDerivative`,
`NavierStokes.Unforced.CertCell.StripDataFlipAxis` and
`NavierStokes.Unforced.CertCell.CornerDataFlipAxis`. 23 modules import this one.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here for the analysis: the rest
states propositions, and the modules named above prove them for every perturbation and every
potential. -/

@[expose] public section

open scoped ContDiff ENNReal ComplexOrder
open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace SideTrace

open CellCert.CellFormula CellCert.CellAnalysis Bridge

def IsAxisAdmissibleTest (lo : ℝ) (t : ℝ → ℝ) : Prop :=
  0 < lo ∨ (lo = 0 ∧ ∃ t₀ : ℝ → ℝ, Continuous t₀ ∧ ∀ r, t r = r * t₀ r)

/-- The integral formula for the value at `c` of a function `f` with weak derivative `fd`, from the
side `o`. It is `edgeSign c o` times the integral between `o` and `c` of
`(f(r) + (r - o) fd(r))/(c - o)`. -/
def sideTrace (f fd : ℝ → ℂ) (c o : ℝ) : ℂ :=
  edgeSign c o * ∫ r in Set.Icc (min c o) (max c o),
    ((((1 / (c - o)) : ℝ) : ℂ) * f r + (((r - o) / (c - o) : ℝ) : ℂ) * fd r)

/-- The proposition that the side trace does not depend on the side. That is, if `f` has the weak
derivative `fd` on an interval `(a, b)` that contains `c`, `o`, `o'`, with `o ≠ c ≠ o'`, then
`sideTrace f fd c o = sideTrace f fd c o'`. -/
def SideTraceMatchHolds : Prop :=
  ∀ (f fd : ℝ → ℂ) (c o o' a b : ℝ), c ≠ o → c ≠ o' → a < min c (min o o') → max c (max o o') < b →
    HasWeakDerivOn f fd a b → sideTrace f fd c o = sideTrace f fd c o'

def AxisSideTraceHolds : Prop :=
  ∀ (f fd : ℝ → ℂ) (c o' b : ℝ), 0 < c → 0 ≤ o' → c ≠ o' → max c o' < b →
    (∀ lo, 0 < lo → HasWeakDerivOn f fd lo b) → MeasureTheory.IntegrableOn f (Set.Ioo 0 b) →
    MeasureTheory.IntegrableOn (fun r : ℝ => ((r : ℝ) : ℂ) * fd r) (Set.Ioo 0 b) →
    sideTrace f fd c 0 = sideTrace f fd c o'

def RadialStripTraceHolds : Prop :=
  ∀ (c o lo hi : ℝ) (F dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ), c ≠ o → lo < hi → Continuous t →
    MeasureTheory.IntegrableOn (fun p => ((t p.2 : ℝ) : ℂ) * F p) (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi) →
    MeasureTheory.IntegrableOn (fun p => (((p.1 - o) * t p.2 : ℝ) : ℂ) * dF p)
      (Set.Icc (min c o) (max c o) ×ˢ Set.Icc lo hi) →
    radialStripMoment c o lo hi F dF t
      = ∫ z in Set.Icc lo hi, ((t z : ℝ) : ℂ) * sideTrace (fun r => F (r, z)) (fun r => dF (r, z)) c o

/-- The proposition that a moment over a strip is an integral of side traces along the face. That
is, `heightStripMoment c o lo hi wt F dF t` is the integral over `r ∈ [lo, hi]` of `wt(r) t(r)`
times `sideTrace (F(r, ·)) (dF(r, ·)) c o`. The hypotheses are `c ≠ o`, `lo < hi`, continuous `wt`
and `t`, and the integrability of `wt t F` and `wt t dF` on the strip. -/
def HeightStripTraceHolds : Prop :=
  ∀ (c o lo hi : ℝ) (wt : ℝ → ℝ) (F dF : ℝ × ℝ → ℂ) (t : ℝ → ℝ), c ≠ o → lo < hi → Continuous wt → Continuous t →
    MeasureTheory.IntegrableOn (fun p => ((wt p.1 * t p.1 : ℝ) : ℂ) * F p)
      (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) →
    MeasureTheory.IntegrableOn (fun p => ((wt p.1 * t p.1 : ℝ) : ℂ) * dF p)
      (Set.Icc lo hi ×ˢ Set.Icc (min c o) (max c o)) →
    heightStripMoment c o lo hi wt F dF t
      = ∫ r in Set.Icc lo hi, ((wt r * t r : ℝ) : ℂ) * sideTrace (fun z => F (r, z)) (fun z => dF (r, z)) c o

def CornerPointTraceHolds : Prop :=
  ∀ (F Fr Fz Frz : ℝ × ℝ → ℂ) (cr orr orr' cz oz oz' lo hi zlo zhi : ℝ),
    cr ≠ orr → cr ≠ orr' → cz ≠ oz → cz ≠ oz' →
    lo < min cr (min orr orr') → max cr (max orr orr') < hi →
    zlo < min cz (min oz oz') → max cz (max oz oz') < zhi →
    HasWeakPlaneDerivsOn F Fr Fz Frz (Set.Icc lo hi ×ˢ Set.Icc zlo zhi) →
    cornerMoment cr orr cz oz F Fr Fz Frz = cornerMoment cr orr' cz oz' F Fr Fz Frz

def CornerAxisTraceHolds : Prop :=
  ∀ (F Fr Fz Frz : ℝ × ℝ → ℂ) (cr orr' cz oz oz' hi zlo zhi : ℝ),
    0 < cr → 0 ≤ orr' → cr ≠ orr' → cz ≠ oz → cz ≠ oz' → max cr orr' < hi →
    zlo < min cz (min oz oz') → max cz (max oz oz') < zhi →
    (∀ lo, 0 < lo → HasWeakPlaneDerivsOn F Fr Fz Frz (Set.Icc lo hi ×ˢ Set.Icc zlo zhi)) →
    MeasureTheory.IntegrableOn F (Set.Icc 0 hi ×ˢ Set.Icc zlo zhi) →
    MeasureTheory.IntegrableOn Fz (Set.Icc 0 hi ×ˢ Set.Icc zlo zhi) →
    MeasureTheory.IntegrableOn (fun p => (p.1 : ℂ) * Fr p) (Set.Icc 0 hi ×ˢ Set.Icc zlo zhi) →
    MeasureTheory.IntegrableOn (fun p => (p.1 : ℂ) * Frz p) (Set.Icc 0 hi ×ˢ Set.Icc zlo zhi) →
    cornerMoment cr 0 cz oz F Fr Fz Frz = cornerMoment cr orr' cz oz' F Fr Fz Frz

def planeGrad (ξ : ℤ × ℤ) (G : ℝ → Space → (Space →L[ℝ] Space)) (a b : Fin 3) : ℝ × ℝ → ℂ :=
  fun p => modeGrad ξ G 0 (planePoint p) (a, b)

def planeSlope (ξ : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b c : Fin 3) : ℝ × ℝ → ℂ :=
  fun p => modeSecondDeriv ξ H 0 (planePoint p) (a, c, b)

def planeVelocity (ξ : ℤ × ℤ) (v : ℝ → Space → Space) (a : Fin 3) : ℝ × ℝ → ℂ :=
  fun p => modeVel ξ v 0 (planePoint p) a

def ModeRadialDerivHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → ∀ (ξ : ℤ × ℤ) (a b : Fin 3),
    ∀ᵐ z : ℝ, ∀ lo hi : ℝ, 0 < lo → lo < hi →
      HasWeakDerivOn (fun r => planeVelocity ξ v a (r, z)) (fun r => planeGrad ξ G a 0 (r, z)) lo hi ∧
      HasWeakDerivOn (fun r => planeGrad ξ G a b (r, z)) (fun r => planeSlope ξ H a b 0 (r, z)) lo hi

def ModePlaneDerivsHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → ∀ (ξ : ℤ × ℤ) (a : Fin 3) (lo hi zlo zhi : ℝ), 0 < lo → lo < hi → zlo < zhi →
      HasWeakPlaneDerivsOn (planeVelocity ξ v a) (planeGrad ξ G a 0) (planeGrad ξ G a 2) (planeSlope ξ H a 0 2)
        (Set.Icc lo hi ×ˢ Set.Icc zlo zhi) ∧
      ∀ b c : Fin 3, MeasureTheory.IntegrableOn (planeGrad ξ G a b) (Set.Icc lo hi ×ˢ Set.Icc zlo zhi) ∧
        MeasureTheory.IntegrableOn (planeSlope ξ H a b c) (Set.Icc lo hi ×ˢ Set.Icc zlo zhi)

def ModeAxisIntegrableHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → ∀ (ξ : ℤ × ℤ) (a b c : Fin 3) (hi zlo zhi : ℝ), 0 < hi → zlo < zhi →
      MeasureTheory.IntegrableOn (fun p => (p.1 : ℂ) * planeVelocity ξ v a p) (Set.Icc 0 hi ×ˢ Set.Icc zlo zhi) ∧
      MeasureTheory.IntegrableOn (fun p => (p.1 : ℂ) * planeGrad ξ G a b p) (Set.Icc 0 hi ×ˢ Set.Icc zlo zhi) ∧
      MeasureTheory.IntegrableOn (fun p => (p.1 : ℂ) * planeSlope ξ H a b c p) (Set.Icc 0 hi ×ˢ Set.Icc zlo zhi)

def ModeAxisPlainIntegrableHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → ∀ (ξ : ℤ × ℤ) (a b : Fin 3) (hi zlo zhi : ℝ), 0 < hi → zlo < zhi →
      MeasureTheory.IntegrableOn (planeVelocity ξ v a) (Set.Icc 0 hi ×ˢ Set.Icc zlo zhi) ∧
      MeasureTheory.IntegrableOn (planeGrad ξ G a b) (Set.Icc 0 hi ×ˢ Set.Icc zlo zhi)

def IsSquareIntegrableNear (Q : Space → Space) : Prop :=
  AEStronglyMeasurable Q volume ∧ ∀ R : ℝ, ∫⁻ y in Metric.closedBall (0 : Space) R, ENNReal.ofReal (‖Q y‖ ^ 2) < ⊤

def PressureModeDerivHolds : Prop :=
  ∀ (m : ℕ) (Q : Space → Space) (q : Space → ℝ), 1 ≤ m → IsPotentialOf Q q → IsSquareIntegrableNear Q → ∀ n : ℤ,
    (∀ᵐ z : ℝ, ∀ lo hi : ℝ, 0 < lo → lo < hi →
      HasWeakDerivOn (fun r => presMode m n q r z) (fun r => modeVec m n Q r z 0) lo hi) ∧
    (∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ zlo zhi : ℝ, zlo < zhi →
      HasWeakDerivOn (fun z => presMode m n q r z) (fun z => modeVec m n Q r z 2) zlo zhi)

def PressureModeIntegrableHolds : Prop :=
  ∀ (m : ℕ) (Q : Space → Space) (q : Space → ℝ), 1 ≤ m → IsPotentialOf Q q → IsSquareIntegrableNear Q →
    ∀ (n : ℤ) (b : Fin 3) (hi zlo zhi : ℝ), 0 < hi → zlo < zhi →
      MeasureTheory.IntegrableOn (fun p => presMode m n q p.1 p.2) (Set.Icc 0 hi ×ˢ Set.Icc zlo zhi) ∧
      MeasureTheory.IntegrableOn (fun p => (p.1 : ℂ) * modeVec m n Q p.1 p.2 b) (Set.Icc 0 hi ×ˢ Set.Icc zlo zhi) ∧
      ∀ lo, 0 < lo → lo < hi →
        MeasureTheory.IntegrableOn (fun p => modeVec m n Q p.1 p.2 b) (Set.Icc lo hi ×ˢ Set.Icc zlo zhi)

def PressurePlaneFlipHolds : Prop :=
  ∀ (m : ℕ) (Q : Space → Space) (q : Space → ℝ), 1 ≤ m → IsPotentialOf Q q → IsSquareIntegrableNear Q →
    (∀ᵐ y, Q (flipPoint y) = flipPoint (Q y)) → ∀ n : ℤ,
      ∀ᵐ p ∂(volume.restrict halfPlane), presMode m (-n) q p.1 (-p.2) = presMode m n q p.1 p.2

def PressureStripFlipHolds : Prop :=
  ∀ (m : ℕ) (Q : Space → Space) (q : Space → ℝ), 1 ≤ m → IsPotentialOf Q q → IsSquareIntegrableNear Q →
    (∀ᵐ y, Q (flipPoint y) = flipPoint (Q y)) → ∀ n : ℤ,
    ∀ (lo hi h h' : ℝ) (wt t : ℝ → ℝ), IsAxisAdmissibleTest lo (fun r => wt r * t r) → lo < hi → 0 < h → 0 < h' →
      Continuous wt → Continuous t →
      heightStripMoment 0 h lo hi wt (fun p => presMode m (-n) q p.1 p.2) (fun p => modeVec m (-n) Q p.1 p.2 2) t
        = heightStripMoment 0 h' lo hi wt (fun p => presMode m n q p.1 p.2) (fun p => modeVec m n Q p.1 p.2 2) t

def PotentialConstantHolds : Prop :=
  ∀ (Q : Space → Space) (q q' : Space → ℝ), IsPotentialOf Q q → IsPotentialOf Q q' → ∃ C : ℝ, ∀ᵐ y, q' y = q y + C

def PotentialNegationHolds : Prop :=
  ∀ (Q : Space → Space) (q : Space → ℝ), IsPotentialOf Q q → IsPotentialOf (fun y => -Q y) (fun y => -q y)

def PotentialShiftHolds : Prop :=
  ∀ (Q : Space → Space) (q : Space → ℝ) (C : ℝ), IsPotentialOf Q q → IsPotentialOf Q (fun y => q y - C)

def PotentialOfGradientHolds : Prop :=
  ∀ Q : Space → Space, SteadyCert.IsGradientField Q → IsPotentialOf Q (potentialOf Q)

def HarmonicPressureSquareHolds : Prop :=
  ∀ Pg : ℝ → Space → Space, CellCalculus.IsPeriodicPressure Pg → ∀ ν : ℤ,
    IsSquareIntegrableNear (CellCalculus.harmonicCos ν Pg) ∧ IsSquareIntegrableNear (CellCalculus.harmonicSin ν Pg)

def HarmonicPressureFlipHolds : Prop :=
  ∀ Pg : ℝ → Space → Space, CellCalculus.IsPeriodicPressure Pg →
    (∀ᵐ z : ℝ × Space, Pg z.1 (flipPoint z.2) = flipPoint (Pg z.1 z.2)) → ∀ ν : ℤ,
      (∀ᵐ y, CellCalculus.harmonicCos ν Pg (flipPoint y) = flipPoint (CellCalculus.harmonicCos ν Pg y)) ∧
      (∀ᵐ y, CellCalculus.harmonicSin ν Pg (flipPoint y) = flipPoint (CellCalculus.harmonicSin ν Pg y))

def StripDataFlipAxisHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → (∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) →
    ∀ (ξ : ℤ × ℤ) (a : Fin 3) (lo hi h h' : ℝ) (wt t : ℝ → ℝ),
      0 ≤ lo → lo < hi → 0 < h → 0 < h' → Continuous wt → Continuous t →
      heightStripMoment 0 h lo hi wt (planeVelocity (flipLabel ξ) v a) (planeGrad (flipLabel ξ) G a 2) t
        = (frameSign a : ℂ) * heightStripMoment 0 h' lo hi wt (planeVelocity ξ v a) (planeGrad ξ G a 2) t ∧
      (IsAxisAdmissibleTest lo (fun r => wt r * t r) →
        heightStripMoment 0 h lo hi wt (planeGrad (flipLabel ξ) G a 2) (planeSlope (flipLabel ξ) H a 2 2) t
          = -((frameSign a : ℂ) * heightStripMoment 0 h' lo hi wt (planeGrad ξ G a 2) (planeSlope ξ H a 2 2) t))

def CornerDataFlipAxisHolds : Prop :=
  ∀ (Γ : Set Symmetry) (P : ℝ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (g : ℝ → Space → Space),
    IsPerturbation Γ P v G H g → (∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0) →
    ∀ (ξ : ℤ × ℤ) (a : Fin 3) (cr orr h h' : ℝ), 0 < cr → 0 ≤ orr → cr ≠ orr → 0 < h → 0 < h' →
      cornerMoment cr orr 0 h (planeVelocity (flipLabel ξ) v a) (planeGrad (flipLabel ξ) G a 0)
          (planeGrad (flipLabel ξ) G a 2) (planeSlope (flipLabel ξ) H a 0 2)
        = (frameSign a : ℂ) * cornerMoment cr orr 0 h' (planeVelocity ξ v a) (planeGrad ξ G a 0)
          (planeGrad ξ G a 2) (planeSlope ξ H a 0 2)

structure RadialTraceParts : Prop where
  side_match : SideTraceMatchHolds
  axis_side : AxisSideTraceHolds
  radial_strip : RadialStripTraceHolds
  height_strip : HeightStripTraceHolds
  radial_deriv : ModeRadialDerivHolds

structure CornerPointTraceParts : Prop where
  corner_point : CornerPointTraceHolds
  corner_axis : CornerAxisTraceHolds
  plane_derivs : ModePlaneDerivsHolds

structure PressurePotentialTraceParts : Prop where
  pressure_deriv : PressureModeDerivHolds
  pressure_integrable : PressureModeIntegrableHolds
  pressure_flip : PressurePlaneFlipHolds
  potential_constant : PotentialConstantHolds
  potential_negation : PotentialNegationHolds
  potential_shift : PotentialShiftHolds
  potential_of_gradient : PotentialOfGradientHolds
  harmonic_square : HarmonicPressureSquareHolds
  harmonic_flip : HarmonicPressureFlipHolds

structure AxisPlaneFlipParts : Prop where
  strip_axis : StripDataFlipAxisHolds
  corner_axis : CornerDataFlipAxisHolds

structure StripIntegrabilityParts : Prop where
  plane_derivs : ModePlaneDerivsHolds
  axis_weighted : ModeAxisIntegrableHolds
  axis_plain : ModeAxisPlainIntegrableHolds

end SideTrace

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.SideTrace

open MeasureTheory Set Filter in
open scoped ContDiff in
/-- For `k > 0`, `sideTrace f fd 0 k = Bridge.upperTrace f fd k`. Both sides are minus the integral
over `[0, k]` of `fd z * (1 - z / k) - f z / k`. -/
theorem side_upper (f fd : ℝ → ℂ) {k : ℝ} (hk : 0 < k) :
    sideTrace f fd 0 k = Bridge.upperTrace f fd k := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [sideTrace, Bridge.upperTrace, CellCert.CellFormula.edgeSign]
  rw [ite_eq_right (not_lt.2 hk.le), min_eq_left hk.le, max_eq_right hk.le, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hk.le, neg_one_mul]
  congr 1
  refine intervalIntegral.integral_congr fun z _ => ?_
  push_cast
  field_simp
  ring

end Breakdown.CertCell.SideTrace
