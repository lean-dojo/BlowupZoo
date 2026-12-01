/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.MassFinal
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Final

/-!
# Level 8's mass certificate is the case of 19 fields of the general mass rows

## Motivation

`Exact/Trial/MassRowPrograms.lean`, `MassRows.lean` and `MassFinal.lean` state level 8's mass
program and its theorems for `n` fields and for any rows. Are level 8's own program and its
theorems cases of them, as Lean reads them?

## The idea

Level 8's definitions unfold to the general ones for its rows `massRowStage`, so six equations
hold by `rfl`. With them, level 8's bound of the summed row Gram matrix of its 19 even fields is
the general bound for `n = 19`, its stored values and its 76 checks, and level 8's sum over the
`β` rows is the general one at `K = 2 ^ 265`. Both are `example`s whose type is the type of
level 8's theorem (`type_of% @a`), so Lean reads the statement from level 8.

## Main results

* `massRowGram_eq_rowGramOf`, `massPartial_eq_rowPartialOf`,
  `massPartialCheck_eq_rowPartialCheckOf` (scope: all data rows, all columns, all row ranges):
  level 8's row Gram entry, its partial sums and its check of a batch are the general ones for
  its rows `massRowStage`.
* `massNodeW_eq_massNodeValue` (all families of 19 decaying fields): the node values.
* `evenMassRowSum_eq_rowSumOf`, `evenMassGram_eq_storedGramOf` (one example, level 8's 19 even
  fields): the summed row Gram matrix and the stored matrix.
* Two `example`s (one example and all words `lit`): level 8's
  `EvenMass.abs_evenMassRowSum_sub_le` from `abs_rowSumOf_sub_le`, and level 8's
  `sum_massOmega_div_mul_eq` from `sum_massOmega_div_mul_eq_of`.

## Relations

Level 8: `massRowStage`, `massRowGram`, `massPartial`, `massPartialCheck`
(`Profile/FiniteRank/MassGramCheck.lean`), `massNodeW`, `sum_massOmega_div_mul_eq`
(`MassBound.lean`), `massRowSums`, `evenMassGram` (`EvenMass/MapChecks.lean`), `evenMassRowSum`,
`massRows_check`, `abs_evenMassRowSum_sub_le` (`EvenMass/Final.lean`). General: `rowGramOf`,
`rowPartialOf`, `rowPartialCheckOf` (`Exact/Trial/MassRowPrograms.lean`), `massNodeValue`
(`MassRows.lean`, which has `massPartialCheckOf_eq`), `rowSumOf`, `storedGramOf`,
`abs_rowSumOf_sub_le`, `sum_massOmega_div_mul_eq_of` (`MassFinal.lean`). Nothing imports this
module: it checks that the general statements contain level 8's. `Exact/Trial/NodeGram.lean`
has the link of the same kind for the node theorem.

## What stays open

Level 8's rounding lemma `abs_factor_sub_massRounded_le` and its final bound of the mass form
are not derived from the general ones here. The four statements of `Exact/Trial/` that have a
twin for level 8's odd layout (`Profile/FiniteRank/Odd/`) have no link either.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction NavierStokes.SpectralProfile

/-- Level 8's `massRowGram` is `rowGramOf` for its rows `massRowStage`. -/
theorem massRowGram_eq_rowGramOf (lit a : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) :
    massRowGram lit a rad pol sw Mcol = rowGramOf (massRowStage lit a rad pol sw) Mcol := rfl

/-- Level 8's `massPartial` is `rowPartialOf` for its rows `massRowStage`. -/
theorem massPartial_eq_rowPartialOf (lit : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ)
    (a₀ cnt : ℕ) :
    massPartial lit rad pol sw Mcol a₀ cnt =
      rowPartialOf lit (fun j k a ↦ massRowStage lit a rad pol sw j k) Mcol a₀ cnt := rfl

/-- Level 8's check of a batch is `rowPartialCheckOf 19` of `rowPartialOf` for its rows. -/
theorem massPartialCheck_eq_rowPartialCheckOf (lit : ℕ) (rad pol sw : ℕ → ℕ → ℕ)
    (Mcol : ℕ → ℕ → ℕ) (a₀ cnt r : ℕ) (S : ℕ → ℤ) :
    massPartialCheck lit rad pol sw Mcol a₀ cnt r S =
      rowPartialCheckOf 19 r S
        (rowPartialOf lit (fun j k a ↦ massRowStage lit a rad pol sw j k) Mcol a₀ cnt) := rfl

/-- Level 8's `massNodeW F j` is `(F j).massNodeValue`. -/
theorem massNodeW_eq_massNodeValue (F : Fin 19 → DecayingCoefficients 300 150) (j : Fin 19) :
    massNodeW F j = (F j).massNodeValue := rfl

/-- Level 8's `evenMassRowSum` is `rowSumOf` for its rows and its columns. -/
theorem evenMassRowSum_eq_rowSumOf (i j : ℕ) :
    EvenMass.evenMassRowSum i j = rowSumOf trigTableLiteral606
      (fun j k a ↦ massRowStage trigTableLiteral606 a evenRad evenPol evenSw j k)
      EvenMass.massCol i j := rfl

/-- Level 8's `evenMassGram` is `storedGramOf 19` of its stored values. -/
theorem evenMassGram_eq_storedGramOf (i j : ℕ) :
    EvenMass.evenMassGram i j = storedGramOf 19 EvenMass.massRowSums i j := rfl

/-- Level 8's `abs_evenMassRowSum_sub_le` from `abs_rowSumOf_sub_le` for `19` fields. The type
is that of level 8's theorem. -/
example : type_of% @EvenMass.abs_evenMassRowSum_sub_le := by
  intro i j hi hj
  rw [evenMassRowSum_eq_rowSumOf, evenMassGram_eq_storedGramOf]
  refine abs_rowSumOf_sub_le (fun t ht ↦ ?_) hi hj
  rw [← massPartialCheck_eq_rowPartialCheckOf]
  exact EvenMass.massRows_check ht

/-- Level 8's `sum_massOmega_div_mul_eq` is `sum_massOmega_div_mul_eq_of` at `K = 2 ^ 265`. The
type is that of level 8's theorem. -/
example : type_of% @sum_massOmega_div_mul_eq := by
  intro lit Q
  have h := sum_massOmega_div_mul_eq_of lit (2 ^ 265) Q
  rw [show (606 : ℝ) * 2 ^ 65 * 2 ^ 265 = 606 * 2 ^ 330 by rw [mul_assoc, ← pow_add]] at h
  exact h

end NavierStokes.Nonuniqueness.FiniteRank
