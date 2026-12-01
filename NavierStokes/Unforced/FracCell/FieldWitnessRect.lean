/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.FieldWitnessSt

/-!
# Statements: smoothing a polynomial on a rectangle, off the axis and on the axis

## Motivation

The smoothing of a block field is built from a smoothing of polynomials in `(r, z)` on the
rectangle of the block. What is the statement on the rectangle, with which constant, when the
block is away from the axis and when it touches the axis? This module states the two
propositions. It serves the analogue with fractional dissipation, in the spectral bound of
the rows (question `unforced`).

## The idea

Off the axis the measure is `dr dz`. Given interval certificates with values `v_r`, `v_z` at
`μ = λ (r₁ - r₀)²/4` and `μ = λ (z₁ - z₀)²/4`, a polynomial `P` of degree at most `q` in each
variable has a function `Q` of class `C¹` that vanishes on the four sides of the rectangle,
with `∫∫ (P - Q)² + λ⁻¹ (Q_r² + Q_z² + a Q²) ≤ (v_r + v_z + a/(λ + a)) ∫∫ P²`. The number
`a ≥ 0` stands for the angular part of the gradient. On the axis the measure is `r dr dz` on
`[0, R] × [z₀, z₁]`. The function has the form `Q = χ(r/R) ∑ rʲ uⱼ(z)` with the cutoff `χ`
of an axis certificate, and the constant is `v_a + v_z`. The index `i ∈ {0, 1}` adds the term
`i² Q²/r²`; for `i = 1` the polynomial must be divisible by `r`.

## Main results

The module has two definitions.

* **definition** `Breakdown.CellCert.Spectral.RectOffStatement`: the statement off the axis
  described above, for all `q`, all rectangles, `λ > 0`, `a ≥ 0` and all interval
  certificates.
* **definition** `Breakdown.CellCert.Spectral.RectAxisStatement`: the statement on the axis,
  for `q`, `i ≤ 1`, `R > 0`, `z₀ < z₁`, `λ > 0`, `ν ≤ λ R²`, an axis certificate at `ν` with
  cutoff `χ` and an interval certificate at `λ (z₁ - z₀)²/4`. The functions `uⱼ` are of class
  `C¹` and vanish at `z₀` and `z₁`, and `u₀ = 0` when `i = 1`.

## Relations

The certificates are defined in `NavierStokes.Unforced.FracCell.StatementDefs`. The
statements are proved in `NavierStokes.Unforced.FracCell.RectOff` and
`NavierStokes.Unforced.FracCell.RectAxis`, and used by
`NavierStokes.Unforced.FracCell.OffAxisCore` and `NavierStokes.Unforced.FracCell.OnAxisCore`.

## What stays open

Nothing is proved here: the module has definitions only.
-/

@[expose] public section

open MeasureTheory Polynomial

noncomputable section

namespace Breakdown

namespace CellCert

namespace Spectral

open SteadyCert

def RectOffStatement : Prop :=
  ∀ (q : ℕ) (r0 r1 z0 z1 lam vr vz a : ℝ), 0 < lam → r0 < r1 → z0 < z1 → 0 ≤ a →
    IntervalCertificate q (lam * (r1 - r0) ^ 2 / 4) vr → IntervalCertificate q (lam * (z1 - z0) ^ 2 / 4) vz →
    ∀ P : ℝ[X][X], P.natDegree ≤ q → (∀ j, (P.coeff j).natDegree ≤ q) →
      ∃ Q : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry Q) ∧
        (∀ z, Q r0 z = 0) ∧ (∀ z, Q r1 z = 0) ∧ (∀ r, Q r z0 = 0) ∧ (∀ r, Q r z1 = 0) ∧
        (∫ r in r0..r1, ∫ z in z0..z1, ((twoVarEval P r z - Q r z) ^ 2
            + lam⁻¹ * (deriv (fun s => Q s z) r ^ 2 + deriv (fun t => Q r t) z ^ 2 + a * Q r z ^ 2)))
          ≤ (vr + vz + ratioFn lam a) * ∫ r in r0..r1, ∫ z in z0..z1, twoVarEval P r z ^ 2

def RectAxisStatement : Prop :=
  ∀ (q i : ℕ) (R z0 z1 lam ν va vz : ℝ) (χ : ℝ → ℝ), 0 < lam → 0 < R → z0 < z1 → i ≤ 1 →
    ν ≤ lam * R ^ 2 → AxisCertificate q ν va χ → IntervalCertificate q (lam * (z1 - z0) ^ 2 / 4) vz →
    ∀ P : ℝ[X][X], P.natDegree ≤ q → (∀ j, (P.coeff j).natDegree ≤ q) → (i = 1 → X ∣ P) →
      ∃ u : ℕ → ℝ → ℝ, (∀ j, ContDiff ℝ 1 (u j)) ∧ (∀ j, u j z0 = 0 ∧ u j z1 = 0) ∧ (i = 1 → u 0 = 0) ∧
        (∫ r in (0 : ℝ)..R, ∫ z in z0..z1,
            ((twoVarEval P r z - χ (r / R) * ∑ j ∈ Finset.range (q + 1), r ^ j * u j z) ^ 2
              + lam⁻¹ * (deriv (fun s => χ (s / R) * ∑ j ∈ Finset.range (q + 1), s ^ j * u j z) r ^ 2
                + (χ (r / R) * ∑ j ∈ Finset.range (q + 1), r ^ j * deriv (u j) z) ^ 2
                + (i : ℝ) ^ 2 * (χ (r / R) * ∑ j ∈ Finset.range (q + 1), r ^ j * u j z) ^ 2 / r ^ 2)) * r)
          ≤ (va + vz) * ∫ r in (0 : ℝ)..R, ∫ z in z0..z1, twoVarEval P r z ^ 2 * r

end Spectral

end CellCert

end Breakdown
