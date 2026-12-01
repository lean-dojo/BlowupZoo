/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ExactValues
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2RowParity
import Mathlib.Tactic.FinCases

/-!
# The entries of the row expressions are the Laurent rows of a table with their values

## Motivation

The row program of the residual of a stored odd field of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5, pp. 42-43) is compared with the Laurent rows of the residual
table `B.rawResidualTrig A lam k` (`ResidualRowsNear`). Its integers approximate the entries of
the three row expressions at the exact leaves. Are these entries the Laurent rows of the
table, slot by slot?

## The idea

The entries of the expression of the component `k` are the coefficient row of a series in `θ`
on the window `2L + 2K + 1`: a symmetric row and a cosine series for the radial component, an
antisymmetric row and a sine series for the other two (`laurentShape_coeff_velExprOf`). The
table of a component with the parity of a velocity in `θ` is the series of one Laurent row,
and a symmetric row is determined by its cosine series, an antisymmetric one by its sine
series. So if the series of the entries is `c` times the value of the table at every `θ`, the
entries are `c` times the Laurent row of the table. The window may be smaller than the degree
in `θ` that the type of the table allows.

## Main results

* `velocityParityθ₀_eq_decide`: the parity in `θ` of the component `k` of a velocity is even
  exactly for `k = 0`.
* `eq_mul_velocityLaurentRow_of_laurentEval` (scope: all triples of tables with the parities
  in `θ` of a velocity, all windows `T`, all rows `φ` with the shape of the component `k`, all
  `β`, all factors `c`, all slots below `2T + 1`): if the series of `φ` is `c` times the value
  of the table `p k` at `β` for every `θ`, then `φ` is `c` times
  `velocityLaurentRow p β T k`.
* `coeff_velExprOf_eq_mul_velocityLaurentRow` (scope: all leaves with the shapes `LeafShapes`,
  all scalars, all triples of tables with the parities in `θ` of a velocity, all `β`, all
  factors `c`, all components and all slots below `2 (2L + 2K + 1) + 1`): if the series of the
  entries of `velExprOf K k` is `c` times the value of the table `p k` at `β` for every `θ`,
  the entries are `c` times `velocityLaurentRow p β (2L + 2K + 1) k`.
* `coeff_velExprOf_residualLeaves` (scope: all stored odd fields `B` of any scale, all
  profiles `A`, `λ`, `β`, all degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`, all components
  and all slots below `2 (2L + 2K + 1) + 1`): the entries of `velExprOf K k` at the exact
  leaves `residualLeaves B A lam β` and the scalars `opScalars B.scale β` are `B.scale ^ 2`
  times the Laurent rows of the tables `B.rawResidualTrig A lam`.

## Relations

`laurentShape_coeff_velExprOf`, `LeafShapes` (`Exact/OddPrograms/ExprValues.lean`);
`ParityAtθ.eq_mul_cosLaurentRowθ`, `ParityAtθ.eq_mul_sinLaurentRowθ` (staged,
`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/TrigPoly2RowParity.lean`);
`velocityLaurentRow` (`Exact/OddPrograms/RowsNear.lean`); `residualLeaves`
(`Exact/OddPrograms/ExactLeaves.lean`); `velExprOf`
(`Exact/InverseResidual/OperatorVelFamily.lean`); `rawResidualTrig`,
`rawResidualTrig_parityAtθ_zero` (`Exact/Odd/ResidualTable.lean`); `velocityParityθ₀`
(`Profile/FiniteRank/Odd/WeightedParity.lean`). The shapes of the exact leaves and the
identity of values are `leafShapes_residualLeaves` and
`laurentEval_coeff_velExprOf_residualLeaves` (`Exact/OddPrograms/ExactValues.lean`). The
conclusion is the exact side of
`ResidualRowsNear`: with `RowExpr.abs_coeff_sub_le` it bounds the distance of the entries at
the leaves of a program from the Laurent rows of the table.

## What stays open

The entries at and past the slot `2 (2L + 2K + 1) + 1` are not compared. The distance of the
entries at the leaves of a program from the entries at the exact leaves is not in this module:
it is the perturbation bound of row expressions with the distances of the leaves.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (LaurentShape velocityParityθ₀)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (opLeafLen opScalars velExprOf)

/-- The parity in `θ` about `0` of the frame component `k` of an odd axisymmetric velocity is
even exactly for the radial component `k = 0`. -/
theorem velocityParityθ₀_eq_decide (k : Fin 3) : velocityParityθ₀ k = decide (k = 0) := by
  fin_cases k <;> rfl

variable {M L N K Nβ Nθ : ℕ}

/-- **A row with the shape and the series of a component of three tables is its Laurent
row.** Let the three tables `p` have the parities in `θ` about `0` of a velocity, and let `φ`
be a row on the window `T` with the shape of the component `k`: symmetric for `k = 0`,
antisymmetric otherwise. If the series of `φ`, a cosine series for `k = 0` and a sine series
otherwise, is `c` times the value of the table `p k` at `β` for every `θ`, then every entry of
`φ` below the slot `2T + 1` is `c` times the entry of `velocityLaurentRow p β T k`. For all
tables, windows, rows, `β`, factors `c`, components and slots; no bound relates the window and
the degree `Nθ`. -/
theorem eq_mul_velocityLaurentRow_of_laurentEval {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ}
    (hp : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (p k)) {β c : ℝ} {T : ℕ} (k : Fin 3)
    {φ : ℕ → ℝ} (hφ : LaurentShape (decide (k = 0)) T φ)
    (hval : ∀ θ, laurentEval (decide (k = 0)) T φ θ = c * (p k).eval β θ) {q : ℕ}
    (hq : q < 2 * T + 1) : φ q = c * velocityLaurentRow p β T k q := by
  have hpk := hp k
  rw [velocityParityθ₀_eq_decide] at hpk
  unfold velocityLaurentRow
  by_cases hk : k = 0
  · rw [decide_eq_true hk] at hφ hpk hval
    rw [ite_eq_left hk]
    have hφ' : IsLaurentSymm T φ := hφ
    have hval' : ∀ θ, laurentCos T φ θ = c * (p k).eval β θ := hval
    exact hpk.eq_mul_cosLaurentRowθ hφ' hval' q hq
  · rw [decide_eq_false hk] at hφ hpk hval
    rw [ite_eq_right hk]
    have hφ' : IsLaurentAnti T φ := hφ
    have hval' : ∀ θ, laurentSin T φ θ = c * (p k).eval β θ := hval
    exact hpk.eq_mul_sinLaurentRowθ hφ' hval' q hq

/-- **The entries of the expression of a component are the Laurent row of a table with their
values.** Let the leaves `ρ` have the shapes `LeafShapes L K ρ`, let `ζ` be any scalars, and
let the three tables `p` have the parities in `θ` about `0` of a velocity. If, for a component
`k`, the series on the window `2L + 2K + 1` of the entries of `velExprOf K k`, a cosine series
for `k = 0` and a sine series otherwise, is `c` times the value of the table `p k` at `β` for
every `θ`, then every entry below the slot `2 (2L + 2K + 1) + 1` is `c` times the entry of
`velocityLaurentRow p β (2L + 2K + 1) k`. No bound relates the window and the degree `Nθ`.
This is `eq_mul_velocityLaurentRow_of_laurentEval` for the row of the entries, whose shape is
`laurentShape_coeff_velExprOf`. -/
theorem coeff_velExprOf_eq_mul_velocityLaurentRow {ρ : ℕ → ℕ → ℝ} (hρ : LeafShapes L K ρ)
    (ζ : ℕ → ℝ) {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ}
    (hp : ∀ k, ParityAtθ 0 (velocityParityθ₀ k) (p k)) {β c : ℝ} (k : Fin 3)
    (hval : ∀ θ, laurentEval (decide (k = 0)) (2 * L + 2 * K + 1)
        (RowExpr.coeff (opLeafLen L K) ρ ζ (velExprOf K k)) θ = c * (p k).eval β θ)
    {q : ℕ} (hq : q < 2 * (2 * L + 2 * K + 1) + 1) :
    RowExpr.coeff (opLeafLen L K) ρ ζ (velExprOf K k) q =
      c * velocityLaurentRow p β (2 * L + 2 * K + 1) k q :=
  eq_mul_velocityLaurentRow_of_laurentEval hp k (laurentShape_coeff_velExprOf hρ ζ k) hval hq

variable (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-- **The entries of the row expressions at the exact leaves are `B.scale ^ 2` times the
Laurent rows of the residual table.** For every stored odd field `B` of any scale, every
profile `A`, every `λ` and `β`, every component `k` and every slot `q < 2 (2L + 2K + 1) + 1`,
and all degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1` of the table: the entry `q` of
`velExprOf K k` at the leaves `residualLeaves B A lam β` and the scalars `opScalars B.scale β`
is `B.scale ^ 2` times the entry `q` of the Laurent row on the window `2L + 2K + 1` of the
table `B.rawResidualTrig A lam k` at `β`. The shapes of the leaves are
`leafShapes_residualLeaves`, the identity of values is
`laurentEval_coeff_velExprOf_residualLeaves`, and the parity of the table is
`rawResidualTrig_parityAtθ_zero`. -/
theorem coeff_velExprOf_residualLeaves (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (lam β : ℝ) (k : Fin 3) {q : ℕ}
    (hq : q < 2 * (2 * L + 2 * K + 1) + 1) :
    RowExpr.coeff (opLeafLen L K) (residualLeaves B A lam β) (opScalars B.scale β)
        (velExprOf K k) q =
      B.scale ^ 2 * velocityLaurentRow
        (fun k ↦ (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ)) β (2 * L + 2 * K + 1) k q :=
  coeff_velExprOf_eq_mul_velocityLaurentRow (leafShapes_residualLeaves B A lam β)
    (opScalars B.scale β) (p := fun k ↦ (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ))
    (fun k ↦ B.rawResidualTrig_parityAtθ_zero A h₁ h₂ lam k) k
    (fun θ ↦ laurentEval_coeff_velExprOf_residualLeaves B A lam h₁ h₂ k β θ) hq

end NavierStokes.Nonuniqueness.Exact.OddPrograms
