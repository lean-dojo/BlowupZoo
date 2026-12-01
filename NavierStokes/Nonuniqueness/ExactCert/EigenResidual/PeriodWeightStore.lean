/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FinalSum

/-!
# Stored enclosures of the weights of the period rule

## Motivation

`quarterPeriodWeight_mem_enclosure` encloses a weight of the period rule between two pairs of
natural numbers that a program computes from the table of the nodes. A program of 4016 terms
for each of the 8032 nodes is too slow to run again in every sum that reads a weight. How are
the pairs stored, how does the kernel check a stored pair, and what does a checked pair give?

## The idea

The two pairs of a node are four natural numbers below `2^128`. A block of consecutive nodes
is one natural number that holds them in slots of 128 bits, written once by compiled code
(`periodWeightSlot` is the entry that the block stores in each slot of 256 bits). The test
`periodWeightTest` of a node evaluates the two pairs from the table again and compares them
with the stored ones, entry by entry. A node that passes has its weight between two integers
over one denominator: the stored pairs times `4 · 10^20`, plus the 20 decimals of `π` times
`2^(63 + g)`, over `4 · 10^20 · N · 2^(63 + g)`. The integers are kept as pairs
(`weightIntPair`), so that a sum over the nodes stays in natural numbers.

## Main results

All for every mesh `NB`, every table, every number `g` of guard bits and all stored pairs
(scope: all).

* `periodWeightSlot`, `periodBlockUpper`, `periodBlockLower`: what a block stores and how a
  stored pair is read.
* `pairBeq`, `eq_of_pairBeq`, `periodWeightTest`, `periodWeight_eq_of_test`: the test of a node
  and what a passing test says.
* `weightIntPair`, `pairValue_weightIntPair`: the integer of an end of the enclosure as a pair.
* `quarterPeriodWeight_mem_of_test`: the weight of a node that passes the test lies between the
  two integers over `4 · 10^20 · N · 2^(63 + g)`.

## Relations

The enclosure is `quarterPeriodWeight_mem_enclosure` (`EigenResidual.PeriodWeights`), and its
ends as integers are `weightUpper_eq_int` and `weightLower_eq_int` (`EigenResidual.FinalSum`).
The (4.65) certificate stores its sine weights the same way (`Residual.weightLit`, checked in
`Residual.WeightChecks`). The stored blocks and the checks of the November instance are in
`EigenResidual.PeriodWeightRows` and `EigenResidual.PeriodWeightBounds`.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile

/-! ### Stored pairs -/

/-- The entry that a block of stored enclosures, starting at the node `lo`, keeps in its slot
`s` of 256 bits: for even `s` the upper end `periodWeightUpper` of the node `lo + s / 2`, for
odd `s` its lower end `periodWeightLower`, each as its first entry plus `2^128` times its
second. If the four entries of a node `i` are below `2^128`, they are the four slots of 128
bits `4 (i - lo)`, …, `4 (i - lo) + 3` of the block. Nothing is assumed about their size: the
test of a node compares the slots with the entries. -/
def periodWeightSlot (NB lit g lo s : ℕ) : ℕ :=
  let p := cond (Nat.beq (s % 2) 0) (periodWeightUpper NB lit g (lo + s / 2))
    (periodWeightLower NB lit g (lo + s / 2))
  Nat.add p.1 (Nat.shiftLeft p.2 128)

/-- The stored upper end of the node `i` in the block `L` that starts at the node `lo`. -/
def periodBlockUpper (lo L i : ℕ) : ℕ × ℕ :=
  (slot 128 (Nat.mul 4 (Nat.sub i lo)) L, slot 128 (Nat.add (Nat.mul 4 (Nat.sub i lo)) 1) L)

/-- The stored lower end of the node `i` in the block `L` that starts at the node `lo`. -/
def periodBlockLower (lo L i : ℕ) : ℕ × ℕ :=
  (slot 128 (Nat.add (Nat.mul 4 (Nat.sub i lo)) 2) L,
    slot 128 (Nat.add (Nat.mul 4 (Nat.sub i lo)) 3) L)

/-! ### The test of a node -/

/-- Two pairs of natural numbers are equal, entry by entry. This is `==` on `ℕ × ℕ`, written with
`Nat.beq` so that the kernel compares the entries with its arithmetic on literals and unfolds no
instance. -/
def pairBeq (a b : ℕ × ℕ) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2 b.2

/-- Pairs that pass `pairBeq` are equal. -/
theorem eq_of_pairBeq {a b : ℕ × ℕ} (h : pairBeq a b = true) : a = b := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact Prod.ext (Nat.eq_of_beq_eq_true h₁) (Nat.eq_of_beq_eq_true h₂)

/-- The test of the node `i`: the two ends of the enclosure of its weight, computed from the
table `lit` of mesh `NB` with `g` guard bits, are the stored pairs `up i` and `lo i`. -/
def periodWeightTest (NB lit g : ℕ) (up lo : ℕ → ℕ × ℕ) (i : ℕ) : Bool :=
  pairBeq (periodWeightUpper NB lit g i) (up i) && pairBeq (periodWeightLower NB lit g i) (lo i)

/-- A node that passes the test has the stored pairs as the two ends of its enclosure. -/
theorem periodWeight_eq_of_test {NB lit g : ℕ} {up lo : ℕ → ℕ × ℕ} {i : ℕ}
    (h : periodWeightTest NB lit g up lo i = true) :
    periodWeightUpper NB lit g i = up i ∧ periodWeightLower NB lit g i = lo i := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨eq_of_pairBeq h₁, eq_of_pairBeq h₂⟩

/-! ### The ends of an enclosure as integers -/

/-- The integer of an end of the enclosure of a weight, as a pair: the stored pair `p` times
`4 · 10^20`, plus the term `c` of `π`. -/
def weightIntPair (c : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 * (4 * 10 ^ 20) + c, p.2 * (4 * 10 ^ 20))

/-- The value of `weightIntPair c p` is the value of `p` times `4 · 10^20`, plus `c`. -/
theorem pairValue_weightIntPair (c : ℕ) (p : ℕ × ℕ) :
    pairValue (weightIntPair c p) = pairValue p * (4 * 10 ^ 20) + c := by
  simp only [weightIntPair, pairValue]
  push_cast
  ring

variable {NB lit : ℕ}

/-- **The weight of a checked node between two integers.** For a table of mesh `NB > 0` that
holds `trigTable NB 62`, every number `g` of guard bits and stored pairs `up`, `lo`: if the
node `i` passes `periodWeightTest`, the weight `quarterPeriodWeight (2 NB) i` lies between the
values of the pairs `weightIntPair` of `lo i` and of `up i`, with the 20 decimals of `π` from
below and from above times `2^(63 + g)`, over `4 · 10^20 · N · 2^(63 + g)`, `N = 2 NB`. -/
theorem quarterPeriodWeight_mem_of_test (hNB : 0 < NB)
    {words : Binary64WordTree (2 * (4 * NB + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * NB + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable NB 62 k) {g : ℕ}
    {up lo : ℕ → ℕ × ℕ} {i : ℕ} (h : periodWeightTest NB lit g up lo i = true) :
    ((pairValue (weightIntPair (314159265358979323846 * 2 ^ (63 + g)) (lo i)) : ℤ) : ℝ) /
          (4 * 10 ^ 20 * (((2 * NB : ℕ) : ℝ) * 2 ^ (63 + g))) ≤
        quarterPeriodWeight (2 * NB) i ∧
      quarterPeriodWeight (2 * NB) i ≤
        ((pairValue (weightIntPair (314159265358979323847 * 2 ^ (63 + g)) (up i)) : ℤ) : ℝ) /
          (4 * 10 ^ 20 * (((2 * NB : ℕ) : ℝ) * 2 ^ (63 + g))) := by
  obtain ⟨hu, hl⟩ := periodWeight_eq_of_test h
  have hN' : 0 < 2 * NB := by omega
  have hN : (0 : ℝ) < ((2 * NB : ℕ) : ℝ) := by exact_mod_cast hN'
  obtain ⟨hlo, hhi⟩ := quarterPeriodWeight_mem_enclosure hNB hlit hwords g i
  rw [hl, weightLower_eq_int _ hN g] at hlo
  rw [hu, weightUpper_eq_int _ hN g] at hhi
  rw [pairValue_weightIntPair, pairValue_weightIntPair]
  refine ⟨?_, ?_⟩
  · exact_mod_cast hlo
  · exact_mod_cast hhi

end NavierStokes.Nonuniqueness.Exact.EigenResidual
