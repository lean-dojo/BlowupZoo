/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Odd.SineTables
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Trig
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.CosineQuotientMaps

/-!
# The tables of the stored odd layout under a change of the coefficients

## Motivation

The certificate of (4.66) compares the tables of a stored odd field, which have real
coefficients, with the tables of packed data rows, which have rational coefficients, and it
bounds the change of a factor by the norm of the table of the change of the array. For the
profile the tables commute with a map of the coefficients and are additive in the array. Do
the tables of the stored odd layout?

## The idea

Yes. A table of an array is a sum of monomials whose coefficients are an entry of the array
times a fixed rational number, so a ring homomorphism passes through the sum and the product,
and the sum of two arrays gives the sum of the tables.

## Main results

* `Eigenpair.SineTrig.map_radialTable`, `map_polarTable`, `map_swirlTable` and
  `FiniteRank.OddTrig.map_pressureTable` (scope: all arrays, all ring homomorphisms of
  fields): the tables of the mapped array.
* `Eigenpair.SineTrig.radialTable_add`, `polarTable_add`, `swirlTable_add` and
  `FiniteRank.OddTrig.pressureTable_add` (all arrays over a field): additivity in the array.

## Relations

These are the twins of `CompactifiedTrig.map_radialTable` and its three companions
(`Profile/CandidateTrig.lean`), of `CompactifiedTrig.radialTable_add` and its three companions
(`Profile/ResidualFactorTables.lean`). The chain of (4.65) uses those in
`exactNodeVars_eq_factorTable` and `abs_eval_factorTable_add_sub_le`; the same two statements
for the 29 factors of the stored odd field (`EigenResidual.ExactTables`) use the lemmas of this
module, with the staged `TrigPoly2.map_divCosβ` and `TrigPoly2.divCosβ_add` for the quotient
by `cos β`.

## What stays open

* The lemmas on the tables belong next to the tables, in `Exact/Odd/SineTables.lean` and in
  level 8's `Profile/FiniteRank/Odd/Trig.lean`, which is not edited.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile.Eigenpair.SineTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

variable {M L : ℕ} {R : Type} [Field R]

/-- Mapping coefficients commutes with the radial table of the later columns, for all arrays
and all ring homomorphisms of fields. -/
theorem map_radialTable {S : Type} [Field S] (f : R →+* S) (a : Fin M → Fin L → R) :
    (radialTable a).map f = radialTable fun m l ↦ f (a m l) := by
  simp [radialTable, TrigPoly2.map_sum]

/-- Mapping coefficients commutes with the polar table of the later columns, for all arrays
and all ring homomorphisms of fields. -/
theorem map_polarTable {S : Type} [Field S] (f : R →+* S) (a : Fin (M + 1) → Fin L → R) :
    (polarTable a).map f = polarTable fun m l ↦ f (a m l) := by
  simp [polarTable, TrigPoly2.map_sum, map_ofNat]

/-- Mapping coefficients commutes with the swirl table of the stored odd layout, for all
arrays and all ring homomorphisms of fields. -/
theorem map_swirlTable {S : Type} [Field S] (f : R →+* S) (a : Fin M → Fin L → R) :
    (swirlTable a).map f = swirlTable fun m l ↦ f (a m l) := by
  simp [swirlTable, TrigPoly2.map_sum]

/-- The radial table of the later columns is additive in its coefficient array. -/
theorem radialTable_add (a b : Fin M → Fin L → R) :
    radialTable (a + b) = radialTable a + radialTable b := by
  simp only [radialTable, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_add, monomial, Pi.add_apply]
  split_ifs <;> ring

/-- The polar table of the later columns is additive in its coefficient array. -/
theorem polarTable_add (a b : Fin (M + 1) → Fin L → R) :
    polarTable (a + b) = polarTable a + polarTable b := by
  simp only [polarTable, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_add, monomial, Pi.add_apply]
  split_ifs <;> ring

/-- The swirl table of the stored odd layout is additive in its coefficient array. -/
theorem swirlTable_add (a b : Fin M → Fin L → R) :
    swirlTable (a + b) = swirlTable a + swirlTable b := by
  simp only [swirlTable, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_add, monomial, Pi.add_apply]
  split_ifs <;> ring

end NavierStokes.SpectralProfile.Eigenpair.SineTrig

namespace NavierStokes.Nonuniqueness.FiniteRank.OddTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

variable {M L : ℕ} {R : Type} [Field R]

/-- Mapping coefficients commutes with the pressure table of the stored odd layout, for all
arrays and all ring homomorphisms of fields. -/
theorem map_pressureTable {S : Type} [Field S] (f : R →+* S) (a : Fin M → Fin L → R) :
    (pressureTable a).map f = pressureTable fun m l ↦ f (a m l) := by
  simp [pressureTable, TrigPoly2.map_sum]

/-- The pressure table of the stored odd layout is additive in its coefficient array. -/
theorem pressureTable_add (a b : Fin M → Fin L → R) :
    pressureTable (a + b) = pressureTable a + pressureTable b := by
  simp only [pressureTable, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  ext i' j' k' l'
  simp only [coeff_add, monomial, Pi.add_apply]
  split_ifs <;> ring

end NavierStokes.Nonuniqueness.FiniteRank.OddTrig
