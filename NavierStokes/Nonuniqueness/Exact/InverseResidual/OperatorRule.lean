/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.ResidualSplit
public import NavierStokes.Nonuniqueness.EvenResidual.SplitNodes

/-!
# The exact rule for the operator part of the November residuals less a table

## Motivation

`November.even_residual_le_of_tables` asks for the norm over `ℝ³` of the operator part
`fieldOperator profile (operatorEven j)` of each residual less a table field. By which finite sum
is this norm given, and for how many nodes?

## The idea

Level 8 proves, for every profile and every stored field of its even layout, that the energy of
the operator less a table field with the parities of the velocity tables is `4π s³` times a
split form of node values on the grid `β_i = iπ/(2 Nn)`, `θ_n = nπ/(2P)`: the integrand is a
trigonometric polynomial, so the rule is exact as soon as `Nn` and `P` are large enough. For the
November profile (700 by 350 modes) and the even inverse fields (300 by 150 modes) the
conditions are `Nn ≥ 700 + 2·300 + 4 = 1304` and `P ≥ 2·350 + 2·150 + 1 = 1001`.

## Main results

* `November.integral_sq_fieldOperator_operatorEven_sub_eq` (one example, the 18 November fields;
  all tables with the velocity parities at the degrees `2006`, `1001`; all `Nn ≥ 1304`,
  `P ≥ 1001`): the energy as `4π 22³` times the split form of the node values.

## Relations

`EvenResidual.integral_sq_fieldOperator_sub_eq_evSplitForm`
(`NavierStokes/Nonuniqueness/EvenResidual/SplitNodes.lean`) with `evVelNodeVal`,
`evPressNodeVal`, and `Determinant.splitForm`, `splitTau`, `splitPress`, `splitMix`. Level 8's
instance for its own data is `EvenResidual.integral_evResidual_eq_splitForm`
(`EvenResidual/GramFinal.lean`), at `Nn = 1806`, `P = 612`. The left side is the hypothesis `hX`
of `November.even_residual_le_of_tables`.

## What stays open

The node values are real numbers defined by the tables. That a kernel program encloses the split
form is the soundness of level 8's even residual kernel, which level 8 proves for its own data
only.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory PDE.Analysis CAS.Analysis
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.Determinant NavierStokes.Nonuniqueness.EvenResidual

/-- **The exact rule for the operator part of a November residual less a table.** For a table
with the parities of the velocity tables, `Nn ≥ 1304` and `P ≥ 1001`, the energy over `ℝ³` of
`fieldOperator profile (operatorEven j) - tableField 22 tab` is `4π 22³` times level 8's split
form of the node values of the velocity tables less the table and of the quotient pressure
tables, with no remainder. -/
theorem integral_sq_fieldOperator_operatorEven_sub_eq (j : Fin 18)
    {tab : Fin 3 → TrigPoly2 (2 * 700 + 2 * 300 + 6) (2 * 350 + 2 * 150 + 1) ℝ}
    (htab : VelocityParity tab) {Nn P : ℕ} (hN : 1304 ≤ Nn) (hP : 1001 ≤ P) :
    ∫ y, ‖DecayingCoefficients.fieldOperator profile (operatorEven j) y -
        tableField 22 tab y‖ ^ 2 =
      4 * Real.pi * 22 ^ 3 * splitForm (fun n : Fin (P + 1) ↦ quarterSinWeight P n)
        (splitTau Nn) (splitPress 1 Nn) (splitMix 1 Nn)
        (evVelNodeVal (operatorEven j) profile tab Nn P) (evPressNodeVal (operatorEven j) Nn P)
        (evVelNodeVal (operatorEven j) profile tab Nn P)
        (evPressNodeVal (operatorEven j) Nn P) := by
  have hA : profile.scale = (operatorEven j).scale := by
    rw [profile_scale, operatorEven_scale]
  have h := integral_sq_fieldOperator_sub_eq_evSplitForm (B := operatorEven j) (A := profile)
    (operatorEven_scale_pos j) hA htab (Nn := Nn) (P := P) (by omega) (by omega)
  rw [operatorEven_scale] at h
  exact h

end NavierStokes.Nonuniqueness.Exact.November
