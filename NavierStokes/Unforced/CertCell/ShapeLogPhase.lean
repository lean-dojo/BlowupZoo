/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.ShapeStatements
public import PDE.Analysis.Calculus.Deriv

/-!
# The logarithmic phase is a radial phase

The logarithmic phase `Φ(s) = (rate / 2) log(1 + s / h²)` is three times continuously differentiable
on `(-h², ∞)`, and `s Φ'(s)`, `s² Φ''(s)` and `s³ Φ'''(s)` are bounded for `s ≥ 0`. This is the
condition `IsRadialPhase` on the radial phase of shape parameters, and
`Breakdown.CertCell.GivenShape.logPhaseIsRadial` proves it for `logRadialPhase rate hbase`, for all
`rate` and all `hbase > 0`. The theorem is the field `log_phase` of
`Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`.

## Motivation

Shape parameters contain a radial phase `Φ`: each key field carries the factor
`exp(i j Φ(‖y‖²))`. The shape lemmas ask that `Φ` be a radial phase (`IsRadialPhase`): three
times continuously differentiable on an interval `(-δ, ∞)`, with `s Φ'(s)`, `s² Φ''(s)` and
`s³ Φ'''(s)` bounded for `s ≥ 0`. This module shows that the logarithmic phase
`Φ(s) = (rate / 2) log(1 + s / h²)` is one, for every rate and every `h > 0`. It serves the
shape step of the cell layer (question `unforced`).

## The idea

Put `c = h²`. On `(-c, ∞)` the function is smooth, with `Φ' = (rate / 2) / (c + s)`,
`Φ'' = -(rate / 2) / (c + s)²` and `Φ''' = rate / (c + s)³`. For `s ≥ 0` the quotient
`s / (c + s)` lies in `[0, 1]`, so the three scaled derivatives are bounded by `|rate|`. At
`s = ‖y‖²` the phase behaves like `rate · log ‖y‖` far from the origin.

## Main results

* **family** `Breakdown.CertCell.GivenShape.logPhaseIsRadial`: the proposition
  `LogPhaseIsRadial`. For all real `rate` and all `hbase > 0`, the function
  `logRadialPhase rate hbase` satisfies `IsRadialPhase`.
* **family** `Breakdown.CertCell.GivenShape.Internal.radial_of_pos`: for all `rate` and all
  `c > 0`, `s ↦ (rate / 2) log(1 + s / c)` satisfies `IsRadialPhase`, with `δ = c` and the
  bound `|rate|`.

One further lemma: `0 < c + t` for `t > -c`.

## Relations

`Breakdown.CertCell.GivenShape.logRadialPhase` is defined in
`NavierStokes.Unforced.CertCell.ShapeDefs`,
`Breakdown.CertCell.GivenShape.LogPhaseIsRadial` in
`NavierStokes.Unforced.CertCell.ShapeStatements` and
`Breakdown.CertCell.GivenShape.IsRadialPhase` in
`NavierStokes.Unforced.CertCell.StatementDefs`. The theorem is the field `log_phase` of
`Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`.

The module uses the shared lemmas `PDE.Analysis.deriv_eq_of_eqOn_isOpen` of
`PDE.Analysis.Calculus.Deriv`.

The module uses the shared lemmas `PDE.Analysis.hasDerivAt_mul_log_one_add_div`,
`PDE.Analysis.hasDerivAt_mul_inv_const_add` and `PDE.Analysis.hasDerivAt_neg_mul_inv_sq_const_add` of
`PDE.Analysis.Calculus.Deriv`.

## What stays open

Nothing: the statement is proved for all rates and all `hbase > 0`. The shape lemmas are
stated for every radial phase; that the phase of given shape parameters is a radial phase is
the clause `phase` of `IsShapeParams`.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

/-- For all `rate` and all `c > 0`, `s ↦ (rate / 2) log(1 + s / c)` satisfies `IsRadialPhase`. That
is, it is of class `C³` on `(-δ, ∞)` for some `δ > 0`, and `|s f'(s)|`, `|s² f''(s)|` and
`|s³ f'''(s)|` are bounded for `s ≥ 0`. The proof takes `δ = c` and the bound `|rate|`. -/
theorem radial_of_pos (rate c : ℝ) (hc : 0 < c) :
    IsRadialPhase (fun s => rate / 2 * Real.log (1 + s / c)) := by
  have hU : IsOpen (Set.Ioi (-c)) := isOpen_Ioi
  have d1 : ∀ t ∈ Set.Ioi (-c), deriv (fun s => rate / 2 * Real.log (1 + s / c)) t =
      rate / 2 * (c + t)⁻¹ := fun t ht => (hasDerivAt_mul_log_one_add_div rate c hc t ht).deriv
  have d2 : ∀ t ∈ Set.Ioi (-c), deriv (deriv (fun s => rate / 2 * Real.log (1 + s / c))) t =
      -(rate / 2) * ((c + t) ^ 2)⁻¹ :=
    deriv_eq_of_eqOn_isOpen hU d1 (fun t ht => hasDerivAt_mul_inv_const_add rate c t ht)
  have d3 : ∀ t ∈ Set.Ioi (-c),
      deriv (deriv (deriv (fun s => rate / 2 * Real.log (1 + s / c)))) t = rate * ((c + t) ^ 3)⁻¹ :=
    deriv_eq_of_eqOn_isOpen hU d2 (fun t ht => hasDerivAt_neg_mul_inv_sq_const_add rate c t ht)
  refine ⟨⟨c, hc, ?_⟩, ⟨|rate|, fun s hs => ?_⟩⟩
  · refine contDiffOn_const.mul (ContDiffOn.log ?_ ?_)
    · exact contDiffOn_const.add (contDiffOn_id.div_const c)
    · intro x hx
      have hpos : 0 < c + x := neg_lt_iff_pos_add'.mp hx
      have hrw : 1 + x / c = (c + x) / c := by field_simp
      rw [hrw]
      exact (div_pos hpos hc).ne'
  · have hs' : s ∈ Set.Ioi (-c) := by
      simp only [Set.mem_Ioi]
      linarith
    have hpos : 0 < c + s := neg_lt_iff_pos_add'.mp hs'
    have hq0 : 0 ≤ s * (c + s)⁻¹ := mul_nonneg hs (inv_nonneg.mpr hpos.le)
    have hq1 : s * (c + s)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hpos]
      linarith
    have hr2 : |rate / 2| = |rate| / 2 := by rw [abs_div, abs_two]
    have hra : 0 ≤ |rate| := abs_nonneg rate
    have i2 : iteratedDeriv 2 (fun s => rate / 2 * Real.log (1 + s / c)) s =
        deriv (deriv (fun s => rate / 2 * Real.log (1 + s / c))) s := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have i3 : iteratedDeriv 3 (fun s => rate / 2 * Real.log (1 + s / c)) s =
        deriv (deriv (deriv (fun s => rate / 2 * Real.log (1 + s / c)))) s := by
      rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [i2, i3, d1 s hs', d2 s hs', d3 s hs']
    have e1 : s * (rate / 2 * (c + s)⁻¹) = rate / 2 * (s * (c + s)⁻¹) := by ring
    have e2 : s ^ 2 * (-(rate / 2) * ((c + s) ^ 2)⁻¹) = -(rate / 2) * (s * (c + s)⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow]
      ring
    have e3 : s ^ 3 * (rate * ((c + s) ^ 3)⁻¹) = rate * (s * (c + s)⁻¹) ^ 3 := by
      rw [mul_pow, inv_pow]
      ring
    rw [e1, e2, e3]
    have p2 : (s * (c + s)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
    have p3 : (s * (c + s)⁻¹) ^ 3 ≤ 1 := pow_le_one₀ hq0 hq1
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg hq0, hr2]
      nlinarith
    · rw [abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hq0 2), hr2]
      nlinarith
    · rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 3)]
      nlinarith

end Internal

/-- The proposition `LogPhaseIsRadial`. For all real `rate` and all `hbase > 0`, the function
`logRadialPhase rate hbase` satisfies `IsRadialPhase`. -/
theorem logPhaseIsRadial : LogPhaseIsRadial := by
  intro rate hbase hcore
  exact Internal.radial_of_pos rate (hbase ^ 2) (by positivity)

end GivenShape

end CertCell

end Breakdown
