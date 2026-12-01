/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.SymLean.Numerics.RowExpr

/-!
# Row expressions: the parity of the slots that hold the entries

## Motivation

A row of coefficients of a trigonometric polynomial of one parity has its nonzero entries at
the slots of one parity. A program that rounds its rows keeps this exactly, because a zero
stays zero, while a symmetry of the row can break at a tie of the rounding. At which slots can
an entry of a row expression be nonzero, if every leaf has its entries at the slots of one
parity?

## The idea

The parity of an expression is computed from the parities of the leaves: a sum of two rows of
the same parity keeps it, a multiple keeps it, a product has the sum of the two parities (the
slots of a convolution add), a shift by `d` adds `d`. One induction on the expression proves
that an entry at a slot of the other parity is zero, over any commutative ring: no number is
compared, only zeros are followed.

## Main results

* `RowExpr.par`, `RowExpr.Parity` (definitions): the parity of an expression from the parities
  `π i` of the leaves, and the condition that every sum adds two rows of the same parity.
* `RowExpr.coeff_parity` (scope: all expressions, leaves and scalars over a commutative ring):
  a nonzero entry sits at a slot `q` with `q % 2 = par π e`.
* `RowExpr.cast_coeff_parity`: the same for integer entries read as real numbers.

## Relations

`RowExpr`, `coeff` (`RowExpr.lean`). Staged for SymLean. The first user is the certificate of
(4.77) of the nonuniqueness proof of Hou, Wang and Yang in BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/InverseResidual/`): the moment forms of its integer rows
are sums over the nodes of a quadrature rule only for rows with a parity.

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

namespace RowExpr

variable {ι κ : Type}

/-- The parity of the slots that can hold a nonzero entry of an expression, from the parities
`π i` of the leaves: a sum has the parity of its first term, a product the sum of the two
modulo `2`, a shift by `d` the parity plus `d` modulo `2`. -/
def par (π : ι → ℕ) : RowExpr ι κ → ℕ
  | leaf i => π i
  | add a _ => par π a
  | smul _ a => par π a
  | mul a b => (par π a + par π b) % 2
  | shift d a => (par π a + d) % 2

/-- Every sum of the expression adds two rows of the same parity. -/
def Parity (π : ι → ℕ) : RowExpr ι κ → Prop
  | leaf _ => True
  | add a b => Parity π a ∧ Parity π b ∧ par π a = par π b
  | smul _ a => Parity π a
  | mul a b => Parity π a ∧ Parity π b
  | shift _ a => Parity π a

/-- **A nonzero entry of an expression sits at a slot of the parity of the expression**, over
any commutative ring, if every nonzero entry of the leaf `i` sits at a slot of the parity `π i`
and every sum of the expression adds two rows of the same parity. -/
theorem coeff_parity {R : Type*} [CommRing R] {n : ι → ℕ} {c : ι → ℕ → R} (z : κ → R)
    {π : ι → ℕ} (hc : ∀ i q, c i q ≠ 0 → q % 2 = π i) (e : RowExpr ι κ) (he : Parity π e)
    {q : ℕ} (hq : coeff n c z e q ≠ 0) : q % 2 = par π e := by
  induction e generalizing q with
  | leaf i =>
    simp only [coeff] at hq
    simp only [par]
    by_cases h : q < n i
    · rw [ite_eq_left h] at hq
      exact hc i q hq
    · rw [ite_eq_right h] at hq
      exact absurd rfl hq
  | add a b iha ihb =>
    obtain ⟨ha, hb, hab⟩ := he
    simp only [coeff] at hq
    simp only [par]
    by_cases h : coeff n c z a q = 0
    · rw [h, zero_add] at hq
      rw [hab]
      exact ihb hb hq
    · exact iha ha h
  | smul k a ih =>
    simp only [coeff] at hq
    simp only [par]
    exact ih he (right_ne_zero_of_mul hq)
  | mul a b iha ihb =>
    obtain ⟨ha, hb⟩ := he
    simp only [coeff] at hq
    simp only [par]
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hq
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hi
    by_cases hij : i + j = q
    · rw [ite_eq_left hij] at hj
      have h1 := iha ha (left_ne_zero_of_mul hj)
      have h2 := ihb hb (right_ne_zero_of_mul hj)
      omega
    · rw [ite_eq_right hij] at hj
      exact absurd rfl hj
  | shift d a ih =>
    simp only [coeff] at hq
    simp only [par]
    by_cases h : d ≤ q
    · rw [ite_eq_left h] at hq
      have h1 := ih he hq
      omega
    · rw [ite_eq_right h] at hq
      exact absurd rfl hq

/-- **The parity of integer entries read as real numbers**: an integer entry of an expression
whose cast is nonzero sits at a slot of the parity of the expression. -/
theorem cast_coeff_parity {n : ι → ℕ} {c : ι → ℕ → ℤ} (z : κ → ℤ) {π : ι → ℕ}
    (hc : ∀ i q, c i q ≠ 0 → q % 2 = π i) (e : RowExpr ι κ) (he : Parity π e) {q : ℕ}
    (hq : ((coeff n c z e q : ℤ) : ℝ) ≠ 0) : q % 2 = par π e :=
  coeff_parity z hc e he fun h ↦ hq (by rw [h, Int.cast_zero])

end RowExpr

end CAS.Numerics
