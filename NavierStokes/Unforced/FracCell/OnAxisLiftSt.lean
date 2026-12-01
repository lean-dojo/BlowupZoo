/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.FieldWitnessRect

/-!
# Statements: norm and lifted competitor of a block on the axis

## Motivation

This module states the two facts that turn integrals over space into integrals over the
rectangle `[0, R] × [z₀, z₁]` for a block that touches the axis: the formula for the `L²` norm,
and the existence of a weak gradient of the competitor field with a bound of its energy. It
serves the analogue with fractional dissipation, in the spectral bound of the rows of the cell
certificate (question `unforced`).

## The idea

On an on-axis block the angular mode is `0`. A field has the components `f_c(r, z)` in the
cylindrical frame, and the integral in `θ` gives the factor `2π`. The competitor has the
components `χ(r/R) Σ_{j ≤ q} r^j u_{c,j}(z)`: a polynomial in `r` whose coefficients depend on
`z`, cut off by a function `χ` with `χ(1) = 0`, so that it vanishes on the side `r = R`. The
functions `u_{c,j}` vanish at the two ends of the interval of `z`. For the radial and the
angular component the coefficient of `r⁰` is zero. The lift statement bounds
`∫ |f - ψ|² + λ⁻¹ ∫ |Dψ|²` by `2π` times an integral over the rectangle with the weight `r`: the
squared error, plus `λ⁻¹` times the squared derivatives in `r` and `z` of the components and,
for the radial and the angular component, the squared component divided by `r²`.

## Main results

The module has two definitions, both propositions, and no theorem.

* **definition** `Breakdown.CellCert.Spectral.AxisNormStatement`: for a block with inner radius
  `0`, outer radius `R > 0`, `0 ≤ Z₀ < Z₁` and continuous `f_{s,c}`: if the field with the
  components `f_{s,c}(r, z)` on the two solids is in `L²`, then the integral of its squared norm
  is `2π Σ_{s,c} ∫_0^R ∫ f_{s,c}² r dz dr`.
* **definition** `Breakdown.CellCert.Spectral.AxisLiftStatement`: for such a block with mode `0`,
  a Lipschitz `χ` with `χ(1) = 0`, functions `u_{s,c,j}` of class `C¹` that vanish at the ends of
  the interval of `z`, with `u_{s,c,0} = 0` for `c ≠ 2`, and the field `ψ` with the components
  `χ(r/R) Σ_{j ≤ q} r^j u_{s,c,j}(z)`: `ψ` is in `L²` and has a weak gradient `D` that is
  measurable, has integrable `entrySq` and has the mode form of the block, such that the bound
  described above holds for every `λ > 0` and every continuous `f` whose field is in `L²`.

## Relations

Uses `Breakdown.CellCert.Spectral.cellSolid`, `Breakdown.CellCert.Spectral.ModeGradient` and
`Breakdown.SteadyCert.IsWeakGradientOf`. `NavierStokes.Unforced.FracCell.OnAxisNorm` proves the
norm statement, `NavierStokes.Unforced.FracCell.AxisLiftEnergy` derives the lift statement from
two further statements (`Breakdown.CellCert.Spectral.axisLift_of_parts`), and
`NavierStokes.Unforced.FracCell.OnAxisCore` uses both.

## What stays open

Nothing is proved here: the module only states the two propositions.
-/

@[expose] public section

open MeasureTheory Polynomial

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

def AxisNormStatement : Prop :=
  ∀ (g : CellBlock) (f : Fin 2 → Fin 3 → ℝ → ℝ → ℝ), g.innerRadius = 0 → 0 < g.outerRadius →
    g.lowerHeight < g.upperHeight → 0 ≤ g.lowerHeight → (∀ s c, Continuous (Function.uncurry (f s c))) →
    MemLp (fun y => ∑ s : Fin 2, Set.indicator (cellSolid g s)
      (fun w => ∑ c : Fin 3, f s c (radialCoord w) (w 2) • frameVector c w) y) 2 volume →
    ∫ y, ‖∑ s : Fin 2, Set.indicator (cellSolid g s)
        (fun w => ∑ c : Fin 3, f s c (radialCoord w) (w 2) • frameVector c w) y‖ ^ 2
      = 2 * Real.pi * ∑ s : Fin 2, ∑ c : Fin 3, ∫ r in (0 : ℝ)..g.outerRadius,
          ∫ z in (if s = 0 then g.lowerHeight else -g.upperHeight)..(if s = 0 then g.upperHeight else -g.lowerHeight),
            f s c r z ^ 2 * r

def AxisLiftStatement : Prop :=
  ∀ (g : CellBlock) (χ : ℝ → ℝ) (u : Fin 2 → Fin 3 → ℕ → ℝ → ℝ) (ψ : Space → Space),
    g.innerRadius = 0 → g.mode = 0 → 0 < g.outerRadius → g.lowerHeight < g.upperHeight → 0 ≤ g.lowerHeight →
    χ 1 = 0 → (∃ K, LipschitzWith K χ) → (∀ s c j, ContDiff ℝ 1 (u s c j)) →
    (∀ s c j, u s c j (if s = 0 then g.lowerHeight else -g.upperHeight) = 0 ∧
      u s c j (if s = 0 then g.upperHeight else -g.lowerHeight) = 0) →
    (∀ s c, c ≠ 2 → u s c 0 = 0) →
    (∀ y, ψ y = ∑ s : Fin 2, Set.indicator (cellSolid g s)
      (fun w => ∑ c : Fin 3, (χ (radialCoord w / g.outerRadius)
        * ∑ j ∈ Finset.range (g.degree + 1), radialCoord w ^ j * u s c j (w 2)) • frameVector c w) y) →
    ∃ D : Space → (Space →L[ℝ] Space),
      MemLp ψ 2 volume ∧ AEStronglyMeasurable D volume ∧ Integrable (fun y => entrySq (D y)) ∧
      IsWeakGradientOf ψ D ∧ ModeGradient g D ∧
      ∀ (lam : ℝ) (f : Fin 2 → Fin 3 → ℝ → ℝ → ℝ), 0 < lam → (∀ s c, Continuous (Function.uncurry (f s c))) →
        MemLp (fun y => ∑ s : Fin 2, Set.indicator (cellSolid g s)
          (fun w => ∑ c : Fin 3, f s c (radialCoord w) (w 2) • frameVector c w) y) 2 volume →
        (∫ y, ‖∑ s : Fin 2, Set.indicator (cellSolid g s)
            (fun w => ∑ c : Fin 3, f s c (radialCoord w) (w 2) • frameVector c w) y - ψ y‖ ^ 2)
          + (1 / lam) * ∫ y, entrySq (D y)
        ≤ 2 * Real.pi * ∑ s : Fin 2, ∑ c : Fin 3, ∫ r in (0 : ℝ)..g.outerRadius,
            ∫ z in (if s = 0 then g.lowerHeight else -g.upperHeight)..(if s = 0 then g.upperHeight else -g.lowerHeight),
              ((f s c r z - χ (r / g.outerRadius) * ∑ j ∈ Finset.range (g.degree + 1), r ^ j * u s c j z) ^ 2
                + lam⁻¹ * (deriv (fun t => χ (t / g.outerRadius)
                    * ∑ j ∈ Finset.range (g.degree + 1), t ^ j * u s c j z) r ^ 2
                  + (χ (r / g.outerRadius) * ∑ j ∈ Finset.range (g.degree + 1), r ^ j * deriv (u s c j) z) ^ 2
                  + ((if c = 2 then 0 else 1 : ℕ) : ℝ) ^ 2
                    * (χ (r / g.outerRadius) * ∑ j ∈ Finset.range (g.degree + 1), r ^ j * u s c j z) ^ 2
                    / r ^ 2)) * r

end Spectral

end CellCert

end Breakdown
