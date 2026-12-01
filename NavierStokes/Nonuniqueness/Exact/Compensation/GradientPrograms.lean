/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.MatrixPositivity
public import CAS.Numerics.PairForms
public import CAS.Numerics.PackedSlots

/-!
# The programs of the tests of the frame matrix of the velocity derivative

## Motivation

The certificate of the bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) outside
the ball runs tests on natural numbers in the kernel. Which programs does it run, and can they
be read apart from the proofs about them?

## The idea

This module has the definitions that a certificate module evaluates, and nothing else, so a
change of a proof does not run the certificate again. A node of a row has 30 variables as pairs
of natural numbers `(p, q)`, which stand for `p - q`: the sines and cosines of the node on the
scale `2^62` and 26 factors on the scale `2^244`. `gradientPair` forms from them the six
entries of the symmetric part of the frame matrix, times `2 s 2^430`. The six entries at all
nodes of a row are packed into six numbers, in slots of `512` bits with the bias `2^511`
(`entryRow`), so that every test reads slots and no test forms a row again. A slot that would
not hold its entry is set to the mask `2^512 - 1`, and a guard checks that no slot is the mask.
Three tests read the slots: Sylvester's criterion for `E + T I` at a node, the second
difference of every entry across three rows, and the second difference along a row, where at
the two ends the missing neighbour is the reflected one with the sign of the parity of the
entry.

## Main results

Definitions only (scope: all pairs and all rows of pairs).

* `gradientPair`: the six entries at a node.
* `entrySlot`, `entryRow`, `entryPack`, `packRow`, `rowGuard`: the six rows of slots of a row
  of the mesh, the number that holds them side by side, and their guard.
* `rowLower`: the lower tests on a row.
* `rowSecondBeta`, `rowSecondTheta`, with `secondDiffLe`, `slotSigned`, `thetaPrev`,
  `thetaNext`, `evenAtAxis`, `evenAtEquator`: the tests of the second differences.

## Relations

The polynomials that `gradientPair` evaluates and the link to the frame matrix are in
`Compensation/GradientNodes.lean`, and what passing tests give is in
`Compensation/GradientChecks.lean`. The programs use SymLean's `pairMul`, `pairAdd`, `pairSub`,
`pairSmul`, `packSlots`, `slot`, `biasedAbs`, `sylvester3SlotCheck` and `natAll`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-! ### The entries at a node -/

/-- Straight-line pair code for the six polynomials `gradientMonomials`, with the variables
`x v` on the scales `2^62` (`v < 4`) and `2^244`: the value is `2^430` times the polynomial.
A monomial with two trigonometric factors gets the factor `2^62`. -/
def gradientPair (x : ℕ → ℕ × ℕ) (e : ℕ) : ℕ × ℕ :=
  let c2 := pairMul (x 1) (x 1)
  let c3 := pairMul c2 (x 1)
  let sc2 := pairMul (x 0) c2
  let c2s := pairMul c2 (x 2)
  let c2c := pairMul c2 (x 3)
  let c2u := pairSmul (2 ^ 62) c2
  cond (Nat.blt e 3)
    (cond (Nat.blt e 1) (pairSmul 2 (pairSub (pairMul c3 (x 5)) (pairMul sc2 (x 4))))
      (cond (Nat.blt e 2)
        (pairAdd (pairSub (pairMul c2u (x 9)) (pairMul c2s (x 16)))
          (pairSub (pairMul c3 (x 13)) (pairMul sc2 (x 12))))
        (pairSub (pairMul c3 (x 20)) (pairAdd (pairMul c2s (x 24)) (pairMul sc2 (x 19))))))
    (cond (Nat.blt e 4)
      (pairSmul 2 (pairAdd (pairAdd (pairMul c2c (x 16)) (pairMul c2s (x 17)))
        (pairMul c2u (x 8))))
      (cond (Nat.blt e 5) (pairMul c2s (x 25))
        (pairSmul 2 (pairAdd (pairMul c2u (x 8)) (pairMul c2c (x 16))))))

/-! ### The entries of a row -/

/-- The slot of a pair `(p, q)`: `p + 2^511 - q` when this is a natural number below
`2^512 - 1`, and the mask `2^512 - 1` otherwise. So a slot that is not the mask holds the value
`p - q` with the bias `2^511`. -/
def entrySlot (a : ℕ × ℕ) : ℕ :=
  cond (Nat.ble a.2 (Nat.add a.1 (slotBias 512)))
    (cond (Nat.blt (Nat.sub (Nat.add a.1 (slotBias 512)) a.2) (slotMask 512))
      (Nat.sub (Nat.add a.1 (slotBias 512)) a.2) (slotMask 512))
    (slotMask 512)

/-- The entry `e` of the symmetric part at the nodes `n ≤ P` of a row with the node variables
`x n`, in slots of `512` bits: one number for the row. -/
def entryRow (P : ℕ) (x : ℕ → ℕ → ℕ × ℕ) (e : ℕ) : ℕ :=
  packSlots 512 (Nat.add P 1) fun n ↦ entrySlot (gradientPair (x n) e)

/-- The six rows of entries of a row of the mesh side by side, in one number: the row of the
entry `e < 6` is the slot `e` of width `512 (P + 1)`. -/
def entryPack (P : ℕ) (x : ℕ → ℕ → ℕ × ℕ) : ℕ :=
  packSlots (Nat.mul 512 (Nat.add P 1)) 6 (entryRow P x)

/-- The row of the entry `e` in a number that holds six rows side by side. -/
def packRow (P pack e : ℕ) : ℕ := slot (Nat.mul 512 (Nat.add P 1)) e pack

/-! ### The tests -/

/-- **The guard of the six rows of a row of the mesh**: no slot is the mask. -/
def rowGuard (P : ℕ) (R : ℕ → ℕ) : Bool :=
  natAll 6 fun e ↦ natAll (Nat.add P 1) fun n ↦ Nat.blt (slot 512 n (R e)) (slotMask 512)

/-- **The lower tests on a row.** At every node `n ≤ P`, Sylvester's criterion for `E + T I`,
where `E` is the symmetric matrix with the entries of the slots `n` of the six rows `R 0, …,
R 5`, in the order `(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)`. -/
def rowLower (P T : ℕ) (R : ℕ → ℕ) : Bool :=
  natAll (Nat.add P 1) fun n ↦
    sylvester3SlotCheck (slotBias 512) (Nat.add (slot 512 n (R 0)) T) (slot 512 n (R 1))
      (slot 512 n (R 2)) (Nat.add (slot 512 n (R 3)) T) (slot 512 n (R 4))
      (Nat.add (slot 512 n (R 5)) T)

/-- The test `|a + c - 2 m| ≤ H` on natural numbers. Equal biases of `a`, `m`, `c` cancel. -/
def secondDiffLe (H a m c : ℕ) : Bool := Nat.ble (biasedAbs (Nat.mul 2 m) (Nat.add a c)) H

/-- A slot with the bias `2^511`, or its reflection `2^512 - a`, which holds the opposite
value. -/
def slotSigned (s : Bool) (a : ℕ) : ℕ := cond s a (Nat.sub (Nat.pow 2 512) a)

/-- **The second differences across three rows**: at every node `n ≤ P` and for every entry
`e`, the second difference of the slots of the rows `R₀`, `R₁`, `R₂` is at most `H e`. -/
def rowSecondBeta (P : ℕ) (H : ℕ → ℕ) (R₀ R₁ R₂ : ℕ → ℕ) : Bool :=
  natAll (Nat.add P 1) fun n ↦ natAll 6 fun e ↦
    secondDiffLe (H e) (slot 512 n (R₀ e)) (slot 512 n (R₁ e)) (slot 512 n (R₂ e))

/-- The neighbour below the node `n` of a row: the slot `n - 1`, and for `n = 0` the slot `1`
with the sign `s e` of the reflection. -/
def thetaPrev (s : ℕ → Bool) (R : ℕ → ℕ) (n e : ℕ) : ℕ :=
  cond (Nat.beq n 0) (slotSigned (s e) (slot 512 1 (R e))) (slot 512 (Nat.sub n 1) (R e))

/-- The neighbour above the node `n` of a row with the nodes `0, …, P`: the slot `n + 1`, and
for `n = P` the slot `P - 1` with the sign `s e` of the reflection. -/
def thetaNext (P : ℕ) (s : ℕ → Bool) (R : ℕ → ℕ) (n e : ℕ) : ℕ :=
  cond (Nat.beq n P) (slotSigned (s e) (slot 512 (Nat.sub P 1) (R e)))
    (slot 512 (Nat.add n 1) (R e))

/-- **The second differences along a row**: at every node `n ≤ P` and for every entry `e`,
the second difference of the slot and its two neighbours is at most `H e`. -/
def rowSecondTheta (P : ℕ) (H : ℕ → ℕ) (s₀ s₁ : ℕ → Bool) (R : ℕ → ℕ) : Bool :=
  natAll (Nat.add P 1) fun n ↦ natAll 6 fun e ↦
    secondDiffLe (H e) (thetaPrev s₀ R n e) (slot 512 n (R e)) (thetaNext P s₁ R n e)

/-- Whether the entry `e` of the symmetric part is even about `θ = 0`: the entries `(0,1)` and
`(0,2)` are odd. -/
def evenAtAxis (e : ℕ) : Bool := cond (Nat.beq e 1) false (cond (Nat.beq e 2) false true)

/-- Whether the entry `e` of the symmetric part is even about `θ = π/2`: the entries `(0,1)`
and `(1,2)` are odd. -/
def evenAtEquator (e : ℕ) : Bool := cond (Nat.beq e 1) false (cond (Nat.beq e 4) false true)

end NavierStokes.SpectralProfile
