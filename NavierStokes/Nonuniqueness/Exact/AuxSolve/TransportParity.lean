/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompactifiedTrig
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity

/-!
# Parities in `θ` of the drift table and of the convection table

## Motivation

Level 8's tables `drift U` and `convection s A U` hold the weighted frame components of the
drift `-(u + x·∇u)/2` and of the transport `(a·∇)u` of fields that are given by tables in the
compactified radius `β` and the polar angle `θ`. A rule for an integral over the polar angle
needs the parities of such a table about `θ = 0` and about `θ = π/2`. Which parities do the
two tables have when the tables of the fields have the parities of velocities that are even or
odd in `z`?

## The idea

Every summand of the two tables is a product of the coordinate tables, of the tables of the
fields, of their derivatives and of quotients by `sin θ`, and every factor has a parity. The
sign of a product is the product of the signs, a derivative in `θ` changes the sign and a
derivative in `β` keeps it. PDEAtlas's tactic `trig_parity` computes the sign of each summand
from the parities of the factors. For a table with three components the proof is one script,
the tactic `table_parity`.

## Main results

* `drift_parityAtθ` (scope: all tables, all centres and both signs): `drift U k` has every
  parity in `θ` of `U k`.
* `convection_parityAtθ_zero` (scope: all tables with the parities about `θ = 0` of an
  axisymmetric velocity): so does `convection s A U`.
* `convection_parityAtθ_pi_div_two_of_even_of_odd`,
  `convection_parityAtθ_pi_div_two_of_odd_of_even` (scope: all tables with the parities about
  `θ = π/2` of a velocity even in `z` and of a velocity odd in `z`, in either order, whose swirl
  tables have no cosine in `θ`): `convection s A U` has the parities of a velocity odd in `z`.
* `table_parity` (a tactic): the proof of a parity in `θ` of a table `T s A U k` with three
  components from the parities of the tables of `A` and of `U`.

## Relations

`drift`, `convection`, `swirlDivSinθ` (`Profile/CompactifiedTrig.lean`), next to which the four
statements belong; `ParityAtθ` with its rules and `trig_parity` (PDEAtlas). The statements
`forcing_parityAtθ_zero` and `forcing_parityAtθ_pi_div_two` of `Exact/Transport/Tables.lean`
are sums of two of the convection statements here, since
`forcing s A U k = convection s A U k + convection s U A k`. The two links are `example`s of
`Exact/AuxSolve/SolveTables.lean`, which imports both modules: this module does not import
`Tables.lean`. The script of the tactic does not name the variable: it is the script of the
local macro `forcing_parity_β` of that module, which proves parities in `β` of the table
`forcing`, with the table as an argument. The parities of the table of the transposed term
(`transposedConvection_parityAtθ_zero`, `transposedConvection_parityAtθ_pi_div_two`,
`Exact/AuxSolve/TransposedConvection.lean`) are proved by the tactic of this module, and
`Exact/AuxSolve/SolveTables.lean` uses all of them for the tables of a stored odd field and of
a profile.

## What stays open

The parities in `β` of the two tables are not stated here. About `θ = π/2` the convection of
two velocities that are both even in `z`, or both odd in `z`, is not stated.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2

variable {Mβ Mθ Kβ Kθ Nβ Nθ : ℕ} {s : ℝ} {A : Fin 3 → TrigPoly2 Kβ Kθ ℝ}
  {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- **The drift table keeps every parity in `θ` of its velocity table**: if `U k` has the parity
`e` in `θ` about `a`, so does `drift U k`, for output degrees `Nβ ≥ Mβ + 2` and `Nθ ≥ Mθ`. The
factors `sin β` and `cos β` do not depend on `θ`, and the derivative in `β` keeps the parity. -/
theorem drift_parityAtθ {a : ℝ} {e : Bool} {k : Fin 3} (h₁ : Mβ + 2 ≤ Nβ) (h₂ : Mθ ≤ Nθ)
    (hU : ParityAtθ a e (U k)) : ParityAtθ a e (drift U k : TrigPoly2 Nβ Nθ ℝ) := by
  unfold drift
  cases e <;> trig_parity

/-- `table_parity T hA hU k` proves a parity of the component `k` of a table `T s A U` with
three components, from the parities `hA`, `hU` of the tables of `A` and of `U`: it names the
six parities, unfolds the table of each component and lets `trig_parity` multiply the signs.
The script does not name the angle of the parity; the tree uses it for the parities in `θ`
only. The degree bounds and the support conditions of the quotients by `sin θ` are taken from
the context. -/
macro "table_parity " T:ident hA:ident hU:ident k:ident : tactic =>
  `(tactic| (
    have a0 := $hA 0
    have a1 := $hA 1
    have a2 := $hA 2
    have u0 := $hU 0
    have u1 := $hU 1
    have u2 := $hU 2
    fin_cases $k:ident <;>
      simp only [$T:ident, swirlDivSinθ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] <;>
      trig_parity))

/-- If the tables of `A` and of `U` have the parities of an axisymmetric velocity about `θ = 0`
(radial even, polar and swirl odd), so does the convection table `convection s A U`. It is one
of the two summands of `forcing_parityAtθ_zero`. -/
theorem convection_parityAtθ_zero (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (hA : ∀ k, ParityAtθ 0 (![true, false, false] k) (A k))
    (hU : ∀ k, ParityAtθ 0 (![true, false, false] k) (U k)) (k : Fin 3) :
    ParityAtθ 0 (![true, false, false] k) (convection s A U k : TrigPoly2 Nβ Nθ ℝ) := by
  table_parity convection hA hU k

/-- If the tables of `A` have the parities of a velocity even in `z` about `θ = π/2` (radial and
swirl even, polar odd) and those of `U` the parities of a velocity odd in `z` (radial and swirl
odd, polar even), then `convection s A U` has the parities of a velocity odd in `z`. The swirl
tables must have no cosine in `θ`, for the quotients by `sin θ`. It is the first summand of
`forcing_parityAtθ_pi_div_two`. -/
theorem convection_parityAtθ_pi_div_two_of_even_of_odd
    (hA2 : ∀ i k l, (A 2).coeff i 0 k l = 0) (hU2 : ∀ i k l, (U 2).coeff i 0 k l = 0)
    (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (hA : ∀ k, ParityAtθ (Real.pi / 2) (![true, false, true] k) (A k))
    (hU : ∀ k, ParityAtθ (Real.pi / 2) (![false, true, false] k) (U k)) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (![false, true, false] k)
      (convection s A U k : TrigPoly2 Nβ Nθ ℝ) := by
  table_parity convection hA hU k

/-- If the tables of `A` have the parities of a velocity odd in `z` about `θ = π/2` (radial and
swirl odd, polar even) and those of `U` the parities of a velocity even in `z` (radial and swirl
even, polar odd), then `convection s A U` has the parities of a velocity odd in `z`. The swirl
tables must have no cosine in `θ`, for the quotients by `sin θ`. It is the second summand of
`forcing_parityAtθ_pi_div_two`. -/
theorem convection_parityAtθ_pi_div_two_of_odd_of_even
    (hA2 : ∀ i k l, (A 2).coeff i 0 k l = 0) (hU2 : ∀ i k l, (U 2).coeff i 0 k l = 0)
    (h₁ : Kβ + Mβ + 3 ≤ Nβ) (h₂ : Kθ + Mθ + 1 ≤ Nθ)
    (hA : ∀ k, ParityAtθ (Real.pi / 2) (![false, true, false] k) (A k))
    (hU : ∀ k, ParityAtθ (Real.pi / 2) (![true, false, true] k) (U k)) (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (![false, true, false] k)
      (convection s A U k : TrigPoly2 Nβ Nθ ℝ) := by
  table_parity convection hA hU k

end NavierStokes.SpectralProfile.CompactifiedTrig
