/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowPrograms

/-!
# What a passed check of a row of the operator program says

## Motivation

The kernel evaluates `OperatorKernel.opRowCheck a S` to `true` for every row of the mesh, in
the family of (4.77) of arXiv:2509.25116v3 (p. 43). The check is one Boolean. Which statements
about the scalars, the leaves, the rows and the three forms of a field does it contain?

## The idea

The check is a conjunction, and each part is a finite test over indices (`natAll`). This module
takes it apart: the guards of the scalars, the caps of the leaves and of the rows of each
field, and for each form of each field the two inequalities that place it between `2 ^ r₃`
times the stored integer less one and `2 ^ r₃` times the stored integer.

## Main results

All for every program record, every node, every stored value (scope: all).

* `OperatorKernel.storedOk_spec`: `storedOk r V s = true` gives `V ≤ 2 ^ r * s` and
  `2 ^ r * (s - 1) < V`.
* `OperatorKernel.opRowCheck_scalarGuards`, `opRowCheck_field`, `opRowCheck_stored`: the parts
  of a passed check.
* `OperatorKernel.scalarGuards_spec`, `sizeGuards_spec`: the guards index by index.

## Relations

`OperatorKernel.opRowCheck`, `scalarGuards`, `sizeGuards`, `storedOk`
(`Exact/InverseResidual/OperatorRowPrograms.lean`); SymLean's `natAll_spec`. The kernel checks
of the rows are in `ExactCert/OperatorRows/`.

## What stays open

Nothing here. What the guarded integers have to do with the exact rows is not in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics

namespace OperatorKernel

/-- **A passed comparison of a form with its stored integer**, for all integers: the form `V`
lies in the half-open interval `(2 ^ r (s - 1), 2 ^ r s]`. -/
theorem storedOk_spec {r : ℕ} {V s : ℤ} (h : storedOk r V s = true) :
    V ≤ 2 ^ r * s ∧ 2 ^ r * (s - 1) < V := by
  have e : (Int.ofNat (Nat.pow 2 r) : ℤ) = 2 ^ r := by
    change ((2 ^ r : ℕ) : ℤ) = 2 ^ r
    rw [Nat.cast_pow, Nat.cast_ofNat]
  unfold storedOk at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, e] at h
  exact h

variable (K : OperatorKernel)

/-- A passed check of a row contains the guards of its scalars. -/
theorem opRowCheck_scalarGuards {a S : ℕ} (h : K.opRowCheck a S = true) :
    K.scalarGuards a = true := by
  unfold opRowCheck at h
  exact (Bool.and_eq_true_iff.mp h).1

/-- A passed check of a row contains, for every field, the caps of its leaves and rows and the
three comparisons of its forms with the stored slots. -/
theorem opRowCheck_field {a S j : ℕ} (h : K.opRowCheck a S = true) (hj : j < K.F) :
    K.sizeGuards a j = true ∧
      storedOk K.r₃ (K.forms a j).1 (signedSlot 256 (3 * j) S) = true ∧
      storedOk K.r₃ (K.forms a j).2.1 (signedSlot 256 (3 * j + 1) S) = true ∧
      storedOk K.r₃ (K.forms a j).2.2 (signedSlot 256 (3 * j + 2) S) = true := by
  unfold opRowCheck at h
  have hj' := natAll_spec (Bool.and_eq_true_iff.mp h).2 hj
  simp only [Bool.and_eq_true] at hj'
  exact ⟨hj'.1.1.1, hj'.1.1.2, hj'.1.2, hj'.2⟩

/-- **The three forms of a field against the stored value of a passed row**, for every record,
node and field: each form lies in `(2 ^ r₃ (s - 1), 2 ^ r₃ s]` for its stored slot `s`. -/
theorem opRowCheck_stored {a S j : ℕ} (h : K.opRowCheck a S = true) (hj : j < K.F) :
    ((K.forms a j).1 ≤ 2 ^ K.r₃ * signedSlot 256 (3 * j) S ∧
        2 ^ K.r₃ * (signedSlot 256 (3 * j) S - 1) < (K.forms a j).1) ∧
      ((K.forms a j).2.1 ≤ 2 ^ K.r₃ * signedSlot 256 (3 * j + 1) S ∧
        2 ^ K.r₃ * (signedSlot 256 (3 * j + 1) S - 1) < (K.forms a j).2.1) ∧
      ((K.forms a j).2.2 ≤ 2 ^ K.r₃ * signedSlot 256 (3 * j + 2) S ∧
        2 ^ K.r₃ * (signedSlot 256 (3 * j + 2) S - 1) < (K.forms a j).2.2) :=
  have h' := K.opRowCheck_field h hj
  ⟨storedOk_spec h'.2.1, storedOk_spec h'.2.2.1, storedOk_spec h'.2.2.2⟩

/-- The guards of the scalars, index by index: the seventeen vectors of the fields and of the
tables and the six of the profile. -/
theorem scalarGuards_spec {a : ℕ} (h : K.scalarGuards a = true) :
    (∀ i < 17, zGuard (cond (Nat.ble 12 i && Nat.ble i 14) K.wt K.w) K.nF (K.gS i)
        ((K.scalars a).getD i 0) = true) ∧
      ∀ i < 6, zGuard K.v K.K (K.gS (17 + i)) ((K.scalars a).getD (17 + i) 0) = true := by
  unfold scalarGuards at h
  have h' := Bool.and_eq_true_iff.mp h
  exact ⟨fun i hi ↦ natAll_spec h'.1 hi, fun i hi ↦ natAll_spec h'.2 hi⟩

/-- The caps of the leaves and of the rows of a field, index by index: the sums of absolute
values of the 27 leaves, of the three velocity rows and of the two pressure rows. -/
theorem sizeGuards_spec {a j : ℕ} (h : K.sizeGuards a j = true) :
    (∀ i < 27, zAbsSum K.W K.nX (K.leaf a j i) ≤ K.cap i) ∧
      (∀ k < 3, zAbsSum K.W K.nX (K.velRow a j k) ≤ K.capX) ∧
      ∀ k < 2, zAbsSum K.W K.nX (K.pressRow a j k) ≤ K.capY := by
  unfold sizeGuards at h
  have h' := Bool.and_eq_true_iff.mp h
  have h'' := Bool.and_eq_true_iff.mp h'.1
  exact ⟨fun i hi ↦ Nat.le_of_ble_eq_true (natAll_spec h''.1 hi),
    fun k hk ↦ Nat.le_of_ble_eq_true (natAll_spec h''.2 hk),
    fun k hk ↦ Nat.le_of_ble_eq_true (natAll_spec h'.2 hk)⟩

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
