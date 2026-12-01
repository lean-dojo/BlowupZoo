/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.Tables
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.NodeIdentity

/-!
# The value of a forcing table from the values of the two families of tables

## Motivation

The row programs of the fields `F_j = (φ_j · ∇) v + (v · ∇) φ_j` of (4.57) of arXiv:2509.25116v3
(p. 40) know the two fields at a point through cosine parts. Which function of the values of
the tables of the two fields is the value of the forcing table, and which polynomial of the
parts is it?

## The idea

Level 8 writes the value of a convection table as `(1/s) ∑ᵥ aᵥ Wₖᵥ` with the four transporting
values `a` of one field and coefficients `W` (`interactionCoeff`) built from the ten transported
values of the other, for two even fields. The same holds for any two families of tables, by the
same three formulas `eval_convection_zero`, `_one`, `_two`. When the values are those of cosine
parts (`partVec`), the sum is `sin^{ε_k} θ` times the polynomial `transportPart` of the parts,
`ε = (0, 1, 1)`: this is the polynomial that the kernel program `transportRows` evaluates on
coefficient rows.

## Main results

All for tables with real coefficients of any degrees (scope: all).

* `tableTransportValues`, `tableTransportedValues`: the four and the ten values of a family of
  tables; `transportValues_eq_table`, `transportedValues_eq_table`: level 8's values are those
  of the velocity tables of a field.
* `eval_convection_eq_sum`, `eval_forcing_eq_sum`: the values of the convection and of the
  forcing table.
* `transportPart`, `sum_mul_interactionCoeff_partVec`: the polynomial of the parts.
* `eval_forcing_of_parts`: the value of the forcing table when the values of both families are
  those of parts.

## Relations

`convection`, `eval_convection_zero`, `_one`, `_two`, `swirlDivSinθ`
(`Profile/CompactifiedTrig.lean`), `forcing`, `eval_forcing` (`Exact/Transport/Tables.lean`),
`interactionCoeff` (`Profile/FiniteRank/InteractionNodes.lean`), `partVec`
(`Profile/FiniteRank/Laurent/NodeIdentity.lean`), `transportValues`, `transportedValues`
(`Profile/FiniteRank/InteractionPolynomial.lean`). `eval_convection_eq_sum` is the general form
of `eval_interactionTrig_eq_pairPolyValue` with `pairPolyValue_interactionPoly` of level 8 (two
even fields); `sum_mul_interactionCoeff_partVec` is the linear twin of
`sum_sq_interactionCoeff_eq`. The kernel program is `transportRows`
(`Exact/Transport/RowPrograms.lean`).

## What stays open

Nothing here. The comparison with approximate parts is in `Exact/Transport/RowValues.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.SpectralProfile.CompactifiedTrig NavierStokes.Nonuniqueness.FiniteRank.Laurent

variable {Mβ Mθ Kβ Kθ Nβ Nθ : ℕ}

/-- The four transporting values of a family of tables: the three tables and the swirl table
over `sin θ`. -/
def tableTransportValues (A : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (β θ : ℝ) : Fin 4 → ℝ :=
  ![(A 0).eval β θ, (A 1).eval β θ, (A 2).eval β θ, (swirlDivSinθ A).eval β θ]

/-- The ten transported values of a family of tables: the three tables, their `β`-derivatives,
their `θ`-derivatives, and the swirl table over `sin θ`. -/
def tableTransportedValues (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (β θ : ℝ) : Fin 10 → ℝ :=
  ![(U 0).eval β θ, (U 1).eval β θ, (U 2).eval β θ, (U 0).dβ.eval β θ, (U 1).dβ.eval β θ,
    (U 2).dβ.eval β θ, (U 0).dθ.eval β θ, (U 1).dθ.eval β θ, (U 2).dθ.eval β θ,
    (swirlDivSinθ U).eval β θ]

/-- Level 8's transporting values of an even field are those of its velocity tables. -/
theorem transportValues_eq_table {M L : ℕ} (C : DecayingCoefficients M L) (β θ : ℝ) :
    transportValues C β θ = tableTransportValues C.velocityTrig β θ :=
  rfl

/-- Level 8's transported values of an even field are those of its velocity tables. -/
theorem transportedValues_eq_table {M L : ℕ} (B : DecayingCoefficients M L) (β θ : ℝ) :
    transportedValues B β θ = tableTransportedValues B.velocityTrig β θ :=
  rfl

/-- The radial convection table from the values of the two families. -/
private theorem eval_convection_eq_sum_zero (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) (β θ : ℝ) :
    (convection s A U 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s * ∑ v,
      tableTransportValues A β θ v * interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ]
        (tableTransportedValues U β θ) 0 v := by
  have h : ∑ v, tableTransportValues A β θ v *
      interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ] (tableTransportedValues U β θ) 0 v =
      (A 0).eval β θ * (Real.sin β * Real.cos β *
          (Real.cos β * (U 0).dβ.eval β θ - Real.sin β * (U 0).eval β θ)) +
        (A 1).eval β θ * (Real.cos β * ((U 0).dθ.eval β θ - (U 1).eval β θ)) +
        (A 2).eval β θ * -(Real.cos β * (U 2).eval β θ) + (swirlDivSinθ A).eval β θ * 0 := by
    rw [Fin.sum_univ_four]
    rfl
  rw [eval_convection_zero s A U β θ h₁ h₂, h]
  ring

/-- The polar convection table from the values of the two families. -/
private theorem eval_convection_eq_sum_one (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) (β θ : ℝ) :
    (convection s A U 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s * ∑ v,
      tableTransportValues A β θ v * interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ]
        (tableTransportedValues U β θ) 1 v := by
  have h : ∑ v, tableTransportValues A β θ v *
      interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ] (tableTransportedValues U β θ) 1 v =
      (A 0).eval β θ * (Real.sin β * Real.cos β *
          (Real.cos β * (U 1).dβ.eval β θ - Real.sin β * (U 1).eval β θ)) +
        (A 1).eval β θ * (Real.cos β * ((U 1).dθ.eval β θ + (U 0).eval β θ)) +
        (A 2).eval β θ * -(Real.cos β * Real.cos θ * (swirlDivSinθ U).eval β θ) +
        (swirlDivSinθ A).eval β θ * 0 := by
    rw [Fin.sum_univ_four]
    rfl
  rw [eval_convection_one s A U β θ h₁ h₂, h]
  ring

/-- The swirl convection table from the values of the two families. -/
private theorem eval_convection_eq_sum_two (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ) (β θ : ℝ) :
    (convection s A U 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s * ∑ v,
      tableTransportValues A β θ v * interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ]
        (tableTransportedValues U β θ) 2 v := by
  have h : ∑ v, tableTransportValues A β θ v *
      interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ] (tableTransportedValues U β θ) 2 v =
      (A 0).eval β θ * (Real.sin β * Real.cos β *
          (Real.cos β * (U 2).dβ.eval β θ - Real.sin β * (U 2).eval β θ)) +
        (A 1).eval β θ * (Real.cos β * (U 2).dθ.eval β θ) +
        (A 2).eval β θ * (Real.cos β * (U 0).eval β θ) +
        (swirlDivSinθ A).eval β θ * (Real.cos β * Real.cos θ * (U 1).eval β θ) := by
    rw [Fin.sum_univ_four]
    rfl
  rw [eval_convection_two s A U β θ h₁ h₂, h]
  ring

/-- **The value of a convection table from the values of the two families of tables**:
`(1/s) ∑ᵥ aᵥ Wₖᵥ` with the four transporting values `a` of `A` and the coefficients `W` of
`interactionCoeff` at `sin β`, `cos β`, `cos θ` and the ten transported values of `U`, for any two
families of tables, at every point. -/
theorem eval_convection_eq_sum (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (k : Fin 3) (β θ : ℝ) :
    (convection s A U k : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s * ∑ v,
      tableTransportValues A β θ v * interactionCoeff ![Real.sin β, Real.cos β, Real.cos θ]
        (tableTransportedValues U β θ) k v := by
  fin_cases k
  · exact eval_convection_eq_sum_zero s A U h₁ h₂ β θ
  · exact eval_convection_eq_sum_one s A U h₁ h₂ β θ
  · exact eval_convection_eq_sum_two s A U h₁ h₂ β θ

/-- **The value of a forcing table from the values of the two families of tables**: the sum of
the two convection tables, each family transporting the other. -/
theorem eval_forcing_eq_sum (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (k : Fin 3) (β θ : ℝ) :
    (forcing s A U k : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s *
      (∑ v, tableTransportValues A β θ v * interactionCoeff
          ![Real.sin β, Real.cos β, Real.cos θ] (tableTransportedValues U β θ) k v +
        ∑ v, tableTransportValues U β θ v * interactionCoeff
          ![Real.sin β, Real.cos β, Real.cos θ] (tableTransportedValues A β θ) k v) := by
  rw [eval_forcing, eval_convection_eq_sum s A U h₁ h₂ k β θ,
    eval_convection_eq_sum s U A (by omega) (by omega) k β θ]
  ring

/-- The three polynomials of the parts `a` of the transporting and `b` of the transported
field at `t₀ = sin β`, `t₁ = cos β`, `t₂ = cos θ`: the component `k` of the transport is
`sin^{ε_k} θ` times the entry `k`, `ε = (0, 1, 1)`, up to the scale. The parts are indexed as
level 8's (`partVec`): `0`, `1`, `3`, …, `9`. -/
def transportPart (t0 t1 t2 : ℝ) (a b : ℕ → ℝ) (k : Fin 3) : ℝ :=
  ![a 0 * t0 * t1 * (t1 * b 3 - t0 * b 0) + (1 - t2 ^ 2) * t1 * (a 1 * (b 6 - b 1) - a 9 * b 9),
    a 0 * t0 * t1 * (t1 * b 4 - t0 * b 1) + a 1 * t1 * (b 7 + b 0) - a 9 * t1 * t2 * b 9,
    a 0 * t0 * t1 * (t1 * b 5 - t0 * b 9) + a 1 * t1 * b 8 + a 9 * t1 * b 0 +
      a 9 * t1 * t2 * b 1] k

/-- **The transport in cosine parts.** For transporting values `(a₀, s a₁, s a₉, a₉)` and
transported values `partVec s b` with `s² = 1 - t₂²`, the component `k` of
`∑ᵥ aᵥ interactionCoeff` is `(1, s, s)ₖ` times `transportPart`, for all real parts. -/
theorem sum_mul_interactionCoeff_partVec (t0 t1 t2 s : ℝ) (hs : s ^ 2 = 1 - t2 ^ 2)
    (a b : ℕ → ℝ) (k : Fin 3) :
    ∑ v, ![a 0, s * a 1, s * a 9, a 9] v * interactionCoeff ![t0, t1, t2] (partVec s b) k v =
      ![1, s, s] k * transportPart t0 t1 t2 a b k := by
  rw [Fin.sum_univ_four]
  -- each `change` reduces the vector literals of `interactionCoeff`, `partVec` and
  -- `transportPart` at the given indices
  fin_cases k
  · change a 0 * (t0 * t1 * (t1 * b 3 - t0 * b 0)) + s * a 1 * (t1 * (s * b 6 - s * b 1)) +
        s * a 9 * -(t1 * (s * b 9)) + a 9 * 0 =
      1 * (a 0 * t0 * t1 * (t1 * b 3 - t0 * b 0) +
        (1 - t2 ^ 2) * t1 * (a 1 * (b 6 - b 1) - a 9 * b 9))
    linear_combination (t1 * (a 1 * (b 6 - b 1) - a 9 * b 9)) * hs
  · change a 0 * (t0 * t1 * (t1 * (s * b 4) - t0 * (s * b 1))) + s * a 1 * (t1 * (b 7 + b 0)) +
        s * a 9 * -(t1 * t2 * b 9) + a 9 * 0 =
      s * (a 0 * t0 * t1 * (t1 * b 4 - t0 * b 1) + a 1 * t1 * (b 7 + b 0) - a 9 * t1 * t2 * b 9)
    ring
  · change a 0 * (t0 * t1 * (t1 * (s * b 5) - t0 * (s * b 9))) + s * a 1 * (t1 * b 8) +
        s * a 9 * (t1 * b 0) + a 9 * (t1 * t2 * (s * b 1)) =
      s * (a 0 * t0 * t1 * (t1 * b 5 - t0 * b 9) + a 1 * t1 * b 8 + a 9 * t1 * b 0 +
        a 9 * t1 * t2 * b 1)
    ring

/-- **The value of a forcing table in cosine parts.** If at a point the transporting and the
transported values of both families are those of parts `a` (of `A`) and `b` (of `U`), the
component `k` of the forcing table is `(1/s) (1, sin θ, sin θ)ₖ` times the sum of the two
polynomials `transportPart`, each family transporting the other. For any two families of
tables. -/
theorem eval_forcing_of_parts (s : ℝ) (A : Fin 3 → TrigPoly2 Kβ Kθ ℝ)
    (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (k : Fin 3) (β θ : ℝ) (a b : ℕ → ℝ)
    (ha : tableTransportValues A β θ = ![a 0, Real.sin θ * a 1, Real.sin θ * a 9, a 9])
    (hA : tableTransportedValues A β θ = partVec (Real.sin θ) a)
    (hb : tableTransportValues U β θ = ![b 0, Real.sin θ * b 1, Real.sin θ * b 9, b 9])
    (hU : tableTransportedValues U β θ = partVec (Real.sin θ) b) :
    (forcing s A U k : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s *
      (![1, Real.sin θ, Real.sin θ] k *
        (transportPart (Real.sin β) (Real.cos β) (Real.cos θ) a b k +
          transportPart (Real.sin β) (Real.cos β) (Real.cos θ) b a k)) := by
  rw [eval_forcing_eq_sum s A U h₁ h₂ k β θ, ha, hA, hb, hU,
    sum_mul_interactionCoeff_partVec _ _ _ _ (Real.sin_sq θ) a b k,
    sum_mul_interactionCoeff_partVec _ _ _ _ (Real.sin_sq θ) b a k]
  ring

end NavierStokes.Nonuniqueness.FiniteRank
