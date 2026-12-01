/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.GradientChecks
public import Upstream.SymLean.Numerics.StrictSlots

/-!
# The tests of the fourth differences of the rows of the frame matrix

## Motivation

The bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) inside the ball needs the
second derivatives of the six entries of the symmetric part of `∇Ū` on one cell of the mesh, up
to a small error. The second differences at the corners of the cell give them up to fourth
derivatives. Which tests on the stored rows bound the fourth differences?

## The idea

Three tests on the slots of the stored rows, in the style of `rowSecondBeta` and
`rowSecondTheta`. The fourth difference across five rows, `a₂ - 4 a₁ + 6 m - 4 c₁ + c₂`; the
fourth difference along a row; and the mixed difference, the second difference along the row of
the second difference across three rows. Along a row the stencil leaves the nodes `0, …, P` by
up to two nodes at each end. `thetaAt` reads the node `k - 2`, and beyond an end the reflected
node with the sign of the parity of the entry. It reads a slot through its block of `32` slots
(`chunkSlot`), so that the kernel shifts a row once for a block.

## Main results

Definitions (scope: all rows of slots of `512` bits).

* `thetaAt`: a slot of a row, or the reflected slot beyond an end.
* `fourthDiffLe`, `rowFourthBeta`, `rowFourthTheta`: the fourth differences.
* `mixedDiffLe`, `rowMixed`: the mixed differences.

## Relations

`slotSigned`, `evenAtAxis`, `evenAtEquator` of `Compensation/GradientPrograms.lean`;
`CAS.Numerics.chunkSlot`. The certificate modules `ExactCert/Strain/Fourth*.lean` run the three
tests on the stored rows, and `Compensation/InnerPrograms.lean` reads the rows with `thetaAt`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The slot of the node `k - 2` of the entry `e` of a row with the nodes `0, …, P`, for
`k ≤ P + 4`: below the node `0` the reflected node `2 - k` with the sign `s₀ e`, above the node
`P` the reflected node `2 P + 2 - k` with the sign `s₁ e`. -/
def thetaAt (P : ℕ) (s₀ s₁ : ℕ → Bool) (R : ℕ → ℕ) (e k : ℕ) : ℕ :=
  cond (Nat.blt k 2) (slotSigned (s₀ e) (chunkSlot 512 32 (Nat.sub 2 k) (R e)))
    (cond (Nat.blt (Nat.add P 2) k)
      (slotSigned (s₁ e) (chunkSlot 512 32 (Nat.sub (Nat.add (Nat.mul 2 P) 2) k) (R e)))
      (chunkSlot 512 32 (Nat.sub k 2) (R e)))

/-- The test `|a₂ + c₂ + 6 m - 4 (a₁ + c₁)| ≤ H` on natural numbers. Equal biases of the five
numbers cancel. -/
def fourthDiffLe (H a₂ a₁ m c₁ c₂ : ℕ) : Bool :=
  Nat.ble (biasedAbs (Nat.mul 4 (Nat.add a₁ c₁)) (Nat.add (Nat.add a₂ c₂) (Nat.mul 6 m))) H

/-- **The fourth differences across five rows**: at every node `n ≤ P` and for every entry
`e`, the fourth difference of the slots of the rows `R₀, …, R₄` is at most `H e`. -/
def rowFourthBeta (P : ℕ) (H : ℕ → ℕ) (R₀ R₁ R₂ R₃ R₄ : ℕ → ℕ) : Bool :=
  natAll (Nat.add P 1) fun n ↦ natAll 6 fun e ↦
    fourthDiffLe (H e) (chunkSlot 512 32 n (R₀ e)) (chunkSlot 512 32 n (R₁ e))
      (chunkSlot 512 32 n (R₂ e)) (chunkSlot 512 32 n (R₃ e)) (chunkSlot 512 32 n (R₄ e))

/-- **The fourth differences along a row**: at every node `n ≤ P` and for every entry `e`, the
fourth difference of the slot and its four neighbours is at most `H e`. -/
def rowFourthTheta (P : ℕ) (H : ℕ → ℕ) (s₀ s₁ : ℕ → Bool) (R : ℕ → ℕ) : Bool :=
  natAll (Nat.add P 1) fun n ↦ natAll 6 fun e ↦
    fourthDiffLe (H e) (thetaAt P s₀ s₁ R e n) (thetaAt P s₀ s₁ R e (Nat.add n 1))
      (thetaAt P s₀ s₁ R e (Nat.add n 2)) (thetaAt P s₀ s₁ R e (Nat.add n 3))
      (thetaAt P s₀ s₁ R e (Nat.add n 4))

/-- The test `|(a₀ + c₀ - 2 m₀) + (a₂ + c₂ - 2 m₂) - 2 (a₁ + c₁ - 2 m₁)| ≤ H`: the second
difference along the row, at three consecutive nodes `0`, `1`, `2`, of the second difference
across the three rows `a`, `m`, `c`. Equal biases of the nine numbers cancel. -/
def mixedDiffLe (H a₀ a₁ a₂ m₀ m₁ m₂ c₀ c₁ c₂ : ℕ) : Bool :=
  Nat.ble (biasedAbs (Nat.mul 2 (Nat.add (Nat.add m₀ m₂) (Nat.add a₁ c₁)))
    (Nat.add (Nat.add (Nat.add a₀ c₀) (Nat.add a₂ c₂)) (Nat.mul 4 m₁))) H

/-- **The mixed differences on three rows**: at every node `n ≤ P` and for every entry `e`, the
second difference along the row of the second difference across the rows `A`, `J`, `C` is at
most `H e`. -/
def rowMixed (P : ℕ) (H : ℕ → ℕ) (s₀ s₁ : ℕ → Bool) (A J C : ℕ → ℕ) : Bool :=
  natAll (Nat.add P 1) fun n ↦ natAll 6 fun e ↦
    mixedDiffLe (H e) (thetaAt P s₀ s₁ A e (Nat.add n 1)) (thetaAt P s₀ s₁ A e (Nat.add n 2))
      (thetaAt P s₀ s₁ A e (Nat.add n 3)) (thetaAt P s₀ s₁ J e (Nat.add n 1))
      (thetaAt P s₀ s₁ J e (Nat.add n 2)) (thetaAt P s₀ s₁ J e (Nat.add n 3))
      (thetaAt P s₀ s₁ C e (Nat.add n 1)) (thetaAt P s₀ s₁ C e (Nat.add n 2))
      (thetaAt P s₀ s₁ C e (Nat.add n 3))

end NavierStokes.SpectralProfile
