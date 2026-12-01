/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.SymLean.Numerics.RowExprParity

/-!
# Row expressions: only the entries of the leaves below their lengths count

## Motivation

A leaf of a row expression is read on `n i` slots. A certificate knows the entries of its
leaves only there: past the end a stored row reads the bias, not zero. Do the entries of an
expression, and the parity of the slots that hold them, depend on what the leaves are past
their lengths?

## The idea

They do not: `coeff` reads the leaf `i` through `if q < n i then c i q else 0`, so two families
of leaves that agree below the lengths give the same entries, by one induction on the
expression. Hence the parity statement `coeff_parity` holds with a hypothesis on the entries
below the lengths only: apply it to the family cut at the lengths.

## Main results

* `RowExpr.coeff_congr` (scope: all expressions, leaves and scalars over a commutative ring):
  the entries at two families of leaves that agree below the lengths are equal.
* `RowExpr.coeff_parity_of_lt`, `RowExpr.cast_coeff_parity_of_lt` (the same scope; integer
  entries read as real numbers): a nonzero entry sits at a slot of the parity of the
  expression, if the nonzero entries of the leaf `i` below `n i` sit at slots of the parity
  `π i`.

## Relations

`RowExpr.coeff` (`RowExpr.lean`); `RowExpr.par`, `RowExpr.Parity`, `RowExpr.coeff_parity`
(`RowExprParity.lean`). Staged for SymLean. The first user is the certificate of (4.77) of the
nonuniqueness proof of Hou, Wang and Yang in BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/InverseResidual/OperatorRowParity.lean`).

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

namespace RowExpr

variable {ι κ : Type}

/-- **The entries of an expression depend on the leaves below their lengths only**: two
families of leaves with `c i q = c' i q` for `q < n i` give the same entries, over any
commutative ring. -/
theorem coeff_congr {R : Type*} [CommRing R] {n : ι → ℕ} {c c' : ι → ℕ → R} (z : κ → R)
    (h : ∀ i, ∀ q < n i, c i q = c' i q) (e : RowExpr ι κ) (q : ℕ) :
    coeff n c z e q = coeff n c' z e q := by
  induction e generalizing q with
  | leaf i =>
    simp only [coeff]
    by_cases hq : q < n i
    · rw [ite_eq_left hq, ite_eq_left hq]
      exact h i q hq
    · rw [ite_eq_right hq, ite_eq_right hq]
  | add a b iha ihb =>
    simp only [coeff]
    rw [iha, ihb]
  | smul k a ih =>
    simp only [coeff]
    rw [ih]
  | mul a b iha ihb =>
    simp only [coeff]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [iha, ihb]
  | shift d a ih =>
    simp only [coeff]
    rw [ih]

/-- **The parity of the entries from the entries of the leaves below their lengths.** If
every nonzero entry `c i q` with `q < n i` sits at a slot of the parity `π i` and every sum of
the expression adds two rows of the same parity, then a nonzero entry of the expression sits at
a slot of the parity of the expression, over any commutative ring. -/
theorem coeff_parity_of_lt {R : Type*} [CommRing R] {n : ι → ℕ} {c : ι → ℕ → R} (z : κ → R)
    {π : ι → ℕ} (hc : ∀ i, ∀ q < n i, c i q ≠ 0 → q % 2 = π i) (e : RowExpr ι κ)
    (he : Parity π e) {q : ℕ} (hq : coeff n c z e q ≠ 0) : q % 2 = par π e := by
  have e1 : coeff n c z e q = coeff n (fun i q ↦ if q < n i then c i q else 0) z e q :=
    coeff_congr (c' := fun i q ↦ if q < n i then c i q else 0) z
      (fun _ _ hlt ↦ (ite_eq_left hlt).symm) e q
  rw [e1] at hq
  refine coeff_parity (c := fun i q ↦ if q < n i then c i q else 0) z (fun i q h ↦ ?_) e he hq
  have h' : (if q < n i then c i q else 0) ≠ 0 := h
  by_cases hlt : q < n i
  · rw [ite_eq_left hlt] at h'
    exact hc i q hlt h'
  · exact absurd (ite_eq_right hlt) h'

/-- **The parity of integer entries read as real numbers, from the entries of the leaves below
their lengths.** -/
theorem cast_coeff_parity_of_lt {n : ι → ℕ} {c : ι → ℕ → ℤ} (z : κ → ℤ) {π : ι → ℕ}
    (hc : ∀ i, ∀ q < n i, c i q ≠ 0 → q % 2 = π i) (e : RowExpr ι κ) (he : Parity π e) {q : ℕ}
    (hq : ((coeff n c z e q : ℤ) : ℝ) ≠ 0) : q % 2 = par π e :=
  coeff_parity_of_lt z hc e he fun h ↦ hq (by rw [h, Int.cast_zero])

end RowExpr

end CAS.Numerics
