/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellDataDefs

/-!
# Statements: weak derivatives in `(r, z)` of angular means of a field with a weak gradient

Passing from a weak gradient `g` of `f` on `ℝ³`, both locally integrable, to weak derivatives of its
angular means in `(r, z)` takes three steps, stated here. The last,
`Breakdown.CellCert.CellFormula.CylModeWeakStatement`, says that for smooth linear functionals
`L(θ)` the mean `∫ e^{-i n m θ} L(θ) f dθ` has as weak derivatives the means of `L(θ) g(e_r)` in `r`
and of `L(θ) g(e_z)` in `z`. `NavierStokes.Unforced.FracCell.AxisWeak` proves
`Breakdown.CellCert.CellFormula.AxisWeakStatement` (the weak gradient tested off the axis),
`NavierStokes.Unforced.FracCell.CylChange` proves
`Breakdown.CellCert.CellFormula.CylChangeStatement` (the integral in cylinder coordinates), and
`NavierStokes.Unforced.FracCell.CylModeWeak` derives the last.

## Motivation

The angular modes of a field of second order have weak derivatives in the half plane
`(r, z)`. The proof passes from the weak gradient on `ℝ³` to the half plane in three steps:
test functions that depend on the radius, the height and the direction of the horizontal
part; the integral in cylinder coordinates; and the Fourier coefficient in the angle. This
module states the three steps. It serves the analogue with fractional dissipation, in the
bound of one cell (question `unforced`); the cell layer of the unforced equations reaches it
too.

## The idea

Let `f` be a locally integrable function on `ℝ³` with values in a finite dimensional space,
with a locally integrable weak gradient `g`. A test function of the form
`ψ(r, z)/r · W(y₀/r, y₁/r)`, with `ψ` smooth and compactly supported in `r > 0` and `W` a
smooth family of linear functionals, is smooth away from the axis. Testing the weak gradient
with it gives identities for the derivatives of `ψ` in `r` and in `z` (`AxisWeakStatement`).
In cylinder coordinates, `∫ h = ∫ r ∫ h(r, θ, z) dθ` (`CylChangeStatement`). With `W` equal to
`e^{-i n m θ}` times a functional `L(cos θ, sin θ)`, the identities become: the mean
`∫ e^{-i n m θ} L(θ) f dθ` has the weak derivative in `r` given by the mean of `L(θ) g(e_r)`,
and in `z` by the mean of `L(θ) g(e_z)` (`CylModeWeakStatement`).

## Main results

The module has three definitions.

* **definition** `Breakdown.CellCert.CellFormula.CylModeWeakStatement`: the two identities for
  the angular means, for every `f`, `g` as above, every smooth `L`, all `m`, `n` and every
  smooth `ψ` with compact support in `r > 0`.
* **definition** `Breakdown.CellCert.CellFormula.CylChangeStatement`: for every integrable
  complex function `h` on `ℝ³`, `∫ h = ∫ r ∫ h(cylPoint r θ z) dθ`, the outer integral over
  `r > 0` and `z` real, the inner one over `(0, 2π)`.
* **definition** `Breakdown.CellCert.CellFormula.AxisWeakStatement`: for `f`, `g`, `W`, `ψ` as
  above, the four integrands are integrable on `ℝ³` and the two identities with the test
  function hold.

## Relations

`NavierStokes.Unforced.FracCell.AxisWeak` and `NavierStokes.Unforced.FracCell.CylChange` prove
the last two statements; `NavierStokes.Unforced.FracCell.CylModeWeak` derives the first from
them, and `NavierStokes.Unforced.FracCell.ModeWeakIdentity` applies it to the modes of a field
of second order.

## What stays open

The module states the three propositions and does not prove them.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert CellAnalysis

/-- The proposition that a weak gradient passes to angular means on the half plane. Let `f` be
locally integrable on `ℝ³` with values in a finite dimensional space, with weak gradient `g` whose
columns are locally integrable, let `L` be smooth, and write `M(u)` for the integral over `θ` in
`(0, 2π)` of `exp(-i (azimuth m n) θ) L (cos θ, sin θ) (u θ)` at the point `cylPoint r θ z`. Then
`∫ ∂_r ψ M(f) = -∫ ψ M(g (radialUnit θ))` and `∫ ∂_z ψ M(f) = -∫ ψ M(g axialUnit)` for every smooth
`ψ` with compact support in `r > 0`. -/
def CylModeWeakStatement : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    (f : Space → F) (g : Space → (Space →L[ℝ] F)), LocallyIntegrable f volume →
    (∀ j : Fin 3, LocallyIntegrable (fun y => g y (unitVector j)) volume) →
    (∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) • f y = -∫ y, φ y • g y (unitVector j)) →
    ∀ (L : ℝ × ℝ → (F →L[ℝ] ℝ)), ContDiff ℝ ∞ L →
    ∀ (m : ℕ) (n : ℤ) (ψ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ p ∈ tsupport ψ, 0 < p.1) →
      (∫ p, ((fderiv ℝ ψ p (1, 0) : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) * (L (Real.cos θ, Real.sin θ) (f (cylPoint p.1 θ p.2)) : ℂ) =
        -∫ p, (ψ p : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
            (L (Real.cos θ, Real.sin θ) (g (cylPoint p.1 θ p.2) (radialUnit θ)) : ℂ)) ∧
      (∫ p, ((fderiv ℝ ψ p (0, 1) : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) * (L (Real.cos θ, Real.sin θ) (f (cylPoint p.1 θ p.2)) : ℂ) =
        -∫ p, (ψ p : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) *
            (L (Real.cos θ, Real.sin θ) (g (cylPoint p.1 θ p.2) axialUnit) : ℂ))

/-- The proposition that `∫ h = ∫ r ∫ h(cylPoint r θ z) dθ` for every integrable complex function
`h` on `ℝ³`. The outer integral is over `r > 0` and all real `z`, the inner one over `θ` in
`(0, 2π)`. -/
def CylChangeStatement : Prop :=
  ∀ h : Space → ℂ, Integrable h →
    ∫ y, h y = ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
      (q.1 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), h (cylPoint q.1 θ q.2)

/-- The proposition that a weak gradient on `ℝ³` can be tested with `ψ(r, z) / r` times a smooth
function `W` of the direction `(y₀ / r, y₁ / r)`. With `r = cylRadius y`, a locally integrable `f`
with weak gradient `g` whose columns are locally integrable, and a smooth `ψ` with compact support
in `r > 0`, `∫ (∂_r ψ / r) W(f) = -∫ (ψ / r) W(g e_r)` and
`∫ (∂_z ψ / r) W(f) = -∫ (ψ / r) W(g e_z)`. The four integrands are integrable on `ℝ³`. -/
def AxisWeakStatement : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    (f : Space → F) (g : Space → (Space →L[ℝ] F)), LocallyIntegrable f volume →
    (∀ j : Fin 3, LocallyIntegrable (fun y => g y (unitVector j)) volume) →
    (∀ φ : Space → ℝ, IsTestScalar φ → ∀ j : Fin 3,
      ∫ y, fderiv ℝ φ y (unitVector j) • f y = -∫ y, φ y • g y (unitVector j)) →
    ∀ (W : ℝ × ℝ → (F →L[ℝ] ℂ)), ContDiff ℝ ∞ W →
    ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ p ∈ tsupport ψ, 0 < p.1) →
      (Integrable (fun y => ((fderiv ℝ ψ (cylRadius y, y 2) (1, 0) / cylRadius y : ℝ) : ℂ) *
          W (y 0 / cylRadius y, y 1 / cylRadius y) (f y)) ∧
        Integrable (fun y => ((fderiv ℝ ψ (cylRadius y, y 2) (0, 1) / cylRadius y : ℝ) : ℂ) *
          W (y 0 / cylRadius y, y 1 / cylRadius y) (f y)) ∧
        Integrable (fun y => ((ψ (cylRadius y, y 2) / cylRadius y : ℝ) : ℂ) *
          W (y 0 / cylRadius y, y 1 / cylRadius y)
            (g y (EuclideanSpace.single 0 (y 0 / cylRadius y) + EuclideanSpace.single 1 (y 1 / cylRadius y)))) ∧
        Integrable (fun y => ((ψ (cylRadius y, y 2) / cylRadius y : ℝ) : ℂ) *
          W (y 0 / cylRadius y, y 1 / cylRadius y) (g y axialUnit))) ∧
      (∫ y, ((fderiv ℝ ψ (cylRadius y, y 2) (1, 0) / cylRadius y : ℝ) : ℂ) *
          W (y 0 / cylRadius y, y 1 / cylRadius y) (f y) =
        -∫ y, ((ψ (cylRadius y, y 2) / cylRadius y : ℝ) : ℂ) *
          W (y 0 / cylRadius y, y 1 / cylRadius y)
            (g y (EuclideanSpace.single 0 (y 0 / cylRadius y) + EuclideanSpace.single 1 (y 1 / cylRadius y)))) ∧
      (∫ y, ((fderiv ℝ ψ (cylRadius y, y 2) (0, 1) / cylRadius y : ℝ) : ℂ) *
          W (y 0 / cylRadius y, y 1 / cylRadius y) (f y) =
        -∫ y, ((ψ (cylRadius y, y 2) / cylRadius y : ℝ) : ℂ) *
          W (y 0 / cylRadius y, y 1 / cylRadius y) (g y axialUnit))

end Breakdown.CellCert.CellFormula
