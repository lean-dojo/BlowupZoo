/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.Quotient
public import CAS.Numerics.MatrixPositivity
public import CAS.Numerics.PackedLinearAlgebra

/-!
# The programs of the certificates of the compensation matrix

## Motivation

The certificates of (4.70) and (4.72) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) are
natural numbers that the kernel computes: values of the six entries of a matrix at the nodes
of a grid, and tests at these nodes. Which programs does the kernel run, and can they be
read apart from the proofs about them?

## The idea

This module has the definitions that a certificate module evaluates, and nothing else. A value
`∑ₘ ∑ₗ qₘₗ ρₘ(t) gₗ(θ)` is computed in two stages on packed rows. For a radial node, the `300`
coefficient rows of an entry are added with the radial modes at the node as weights: one row of
`150` numbers. For all angular nodes at once, the `150` stored rows of the angular modes are
added with these numbers as weights: one row that holds the values of the entry at every
angular node of the radial line. All numbers are integers: the coefficients over `2¹²⁸`, the
modes over `2ᵖ`, the values over `2^(128 + 2p)`, in slots of `256` bits. Nothing is rounded.

The second derivatives use the same two stages: the radial weights are multiplied by `-ω²` for
`∂tt`, and the `150` numbers of the first stage for `∂θθ`. The quotient by `cos t` of an
expansion with the radial modes `cos((2m+1) t)` uses the coefficient rows of the expansion with
the weights `cos((2m+1) t) / cos t`, which the recurrence `quotientSeq` makes from the values of
`cos(2k t)`. At a node the six values are tested: Sylvester's criterion for `C - τ I` or for
`τ I - C`, and a comparison of the Frobenius norm with a bound.

## Main results

Definitions only (scope: all tables, families and nodes).

* `TrigFamily.index`, `trigEntry`, `radialTerm`, `radialScalar`: the weights of the first stage.
* `radialRow`, `angularScale`, `angularRow`, `nodeRow`: the two stages and the stored rows of
  the angular modes.
* `vertexLower`, `vertexUpper`, `frobCheck`, `allNodes`: the tests at a node, and a test at
  every node of six rows.
* `Setup`, `Setup.value`, `Setup.radialSecond`, `Setup.angularSecond`: the rows of values of an
  entry and of its two second derivatives on a radial line.
* `Setup.lineLower`, `Setup.lineUpper`, `Setup.lineSecond`: the tests on a line.

## Relations

The proofs are in `Compensation/Evaluation.lean`. The programs use SymLean's
`packedRowCombination`, `biasedPack`, `slot`, `sylvester3SlotCheck`, `biasedAbs` and `natAll`.
`quotientSeq` is the recurrence of `Compensation/Quotient.lean`. For the November data the
coefficient rows are the slots of the six literals `wideA11`, …, `wideA33` of the certificate of
(6.6) (`ExactCert/Ball/Rows/`), which `wideRows` of `Ball/Pairing/Programs.lean` reads as a
list. The rows are functions of the mode index, not lists: a certificate module gives them as
slots of one literal or as a tree of comparisons, because the kernel pays for every step of a
walk through a list.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

open CAS.Numerics

namespace NavierStokes.Nonuniqueness.Exact

/-- The frequency `2n + offset` of the `n`-th function of a family, as a natural number. -/
def TrigFamily.index (f : TrigFamily) (n : ℕ) : ℕ := 2 * n + f.offset.toNat

namespace Compensation

/-! ### The weights of the radial stage -/

/-- The value of the `n`-th function of a family at the node `j` of a trigonometric lookup
`trig`, whose entry `k` holds the cosine and the sine of `k` times the mesh angle: the sine or
the cosine at the index `(2n + offset) j`. -/
def trigEntry (trig : ℕ → ℤ × ℤ) (f : TrigFamily) (n j : ℕ) : ℤ :=
  cond f.isSin (trig (f.index n * j)).2 (trig (f.index n * j)).1

/-- The radial weight of the mode `k` at the node `I`: the mode, or `-ω²` times the mode for the
second radial derivative. -/
def radialTerm (trig : ℕ → ℤ × ℤ) (f : TrigFamily) (second : Bool) (I k : ℕ) : ℤ :=
  cond second (-((f.index k : ℤ) ^ 2 * trigEntry trig f k I)) (trigEntry trig f k I)

/-- The weights of the coefficient rows at the node `I`: the radial terms, or their image under
`quotientSeq` for the quotient by `cos t`. -/
def radialScalar (trig : ℕ → ℤ × ℤ) (f : TrigFamily) (hat second : Bool) (I : ℕ) : ℕ → ℤ :=
  cond hat (quotientSeq (radialTerm trig f second I)) (radialTerm trig f second I)

/-! ### The two stages -/

/-- **The radial stage.** The combination of `300` coefficient rows of `150` signed slots of
`222` bits with integer weights `sc`, which are stored with the bias `2 ^ 200`. Its slot `l` is
`∑ₘ scₘ · (slot l of row m)` when the weights are at most `2⁶⁸` and the numerators at most
`2¹²⁸` in absolute value (`signedSlot_radialRow`). -/
def radialRow (rows : ℕ → ℕ) (sc : ℕ → ℤ) : ℕ :=
  packedRowCombination 222 150 300 (2 ^ 200) (fun m ↦ (sc m + 2 ^ 200).toNat) rows

/-- The row of the radial stage with slot `l` multiplied by `-ω²` for the frequency `ω` of the
angular mode `l`: the first stage of the second angular derivative. -/
def angularScale (g : TrigFamily) (U : ℕ) : ℕ :=
  biasedPack 222 150 fun l ↦ -((g.index l : ℤ) ^ 2 * signedSlot 222 l U)

/-- The stored row of the angular mode `l` of a family: its values at the nodes `J · stride`,
`J < count`, of the lookup, in signed slots of `256` bits. -/
def angularRow (trig : ℕ → ℤ × ℤ) (g : TrigFamily) (count stride l : ℕ) : ℕ :=
  biasedPack 256 count fun J ↦ trigEntry trig g l (J * stride)

/-- **The angular stage.** The row `∑ₗ Uₗ · (ang l)` of `count` signed slots of `256` bits,
with the `150` signed slots of `U` as weights: the values at all angular nodes of a line. -/
def nodeRow (count : ℕ) (ang : ℕ → ℕ) (U : ℕ) : ℕ :=
  packedRowCombination 256 count 150 (slotBias 222) (fun l ↦ slot 222 l U) ang

/-- One of six values by its index, by comparisons: the kernel reduces it in a few steps. -/
def pick6 {α : Type} (a₀ a₁ a₂ a₃ a₄ a₅ : α) (s : ℕ) : α :=
  cond (Nat.blt s 3) (cond (Nat.blt s 1) a₀ (cond (Nat.blt s 2) a₁ a₂))
    (cond (Nat.blt s 4) a₃ (cond (Nat.blt s 5) a₄ a₅))

/-! ### The tests at a node -/

/-- **The lower test at a node**: Sylvester's criterion for `C - τ I`, with `C` the symmetric
matrix of the signed slots `j` of six rows of values. -/
def vertexLower (τ x₀ x₁ x₂ x₃ x₄ x₅ j : ℕ) : Bool :=
  sylvester3SlotCheck (slotBias 256) (Nat.sub (slot 256 j x₀) τ) (slot 256 j x₁)
    (slot 256 j x₂) (Nat.sub (slot 256 j x₃) τ) (slot 256 j x₄) (Nat.sub (slot 256 j x₅) τ)

/-- **The upper test at a node**: Sylvester's criterion for `τ I - C`. -/
def vertexUpper (τ x₀ x₁ x₂ x₃ x₄ x₅ j : ℕ) : Bool :=
  sylvester3SlotCheck (slotBias 256)
    (Nat.sub (Nat.add τ (Nat.pow 2 256)) (slot 256 j x₀))
    (Nat.sub (Nat.pow 2 256) (slot 256 j x₁)) (Nat.sub (Nat.pow 2 256) (slot 256 j x₂))
    (Nat.sub (Nat.add τ (Nat.pow 2 256)) (slot 256 j x₃))
    (Nat.sub (Nat.pow 2 256) (slot 256 j x₄))
    (Nat.sub (Nat.add τ (Nat.pow 2 256)) (slot 256 j x₅))

/-- The square of the absolute value of a stored value, enlarged by the error radius `η`. -/
def sqAbs (η x : ℕ) : ℕ :=
  Nat.mul (Nat.add (biasedAbs (slotBias 256) x) η) (Nat.add (biasedAbs (slotBias 256) x) η)

/-- **The test of a Frobenius norm at a node**: for the symmetric matrix of the signed slots
`j` of six rows, with every absolute value enlarged by `η`, the square of the norm is at most
`D²`. -/
def frobCheck (η D x₀ x₁ x₂ x₃ x₄ x₅ j : ℕ) : Bool :=
  Nat.ble
    (Nat.add
      (Nat.add (Nat.add (sqAbs η (slot 256 j x₀)) (sqAbs η (slot 256 j x₃)))
        (sqAbs η (slot 256 j x₅)))
      (Nat.mul 2 (Nat.add (Nat.add (sqAbs η (slot 256 j x₁)) (sqAbs η (slot 256 j x₂)))
        (sqAbs η (slot 256 j x₄)))))
    (Nat.mul D D)

/-- A test at every slot `J < count` of six rows, read in blocks of `64` slots: a slot of a
block of `2 ^ 14` bits costs the kernel less than a slot of a whole row. -/
def allNodes (count : ℕ) (test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (x₀ x₁ x₂ x₃ x₄ x₅ : ℕ) :
    Bool :=
  natAll (Nat.add (Nat.div count 64) 1) fun b ↦ natAll 64 fun j ↦
    Nat.ble count (Nat.add (Nat.mul 64 b) j) ||
      test (slot (256 * 64) b x₀) (slot (256 * 64) b x₁) (slot (256 * 64) b x₂)
        (slot (256 * 64) b x₃) (slot (256 * 64) b x₄) (slot (256 * 64) b x₅) j

/-! ### The rows of a line and the tests of a line -/

/-- The data of a certificate: a trigonometric lookup, the radial family of the matrix that is
evaluated, whether it is the quotient by `cos t` of the expansion with the stored rows, the
angular family, the coefficient rows and the stored angular rows of each entry, and the number
of angular nodes. -/
structure Setup where
  /-- Entry `k` holds the cosine and the sine of `k` times the mesh angle, scaled. -/
  trig : ℕ → ℤ × ℤ
  /-- The radial family of the evaluated matrix. -/
  radial : TrigFamily
  /-- Whether the evaluated matrix is the quotient by `cos t`. -/
  hat : Bool
  /-- The angular family of each entry. -/
  angular : Fin 6 → TrigFamily
  /-- The coefficient rows of each entry: the row of the radial mode `m`. -/
  rows : Fin 6 → ℕ → ℕ
  /-- The stored angular rows of each entry: the row of the angular mode `l`. -/
  ang : Fin 6 → ℕ → ℕ
  /-- The number of angular nodes. -/
  count : ℕ

namespace Setup

variable (S : Setup)

/-- The values of the entry `s` at all angular nodes of the radial line `I`. -/
def value (s : Fin 6) (I : ℕ) : ℕ :=
  nodeRow S.count (S.ang s) (radialRow (S.rows s) (radialScalar S.trig S.radial S.hat false I))

/-- The values of `∂tt` of the entry `s` at all angular nodes of the radial line `I`. -/
def radialSecond (s : Fin 6) (I : ℕ) : ℕ :=
  nodeRow S.count (S.ang s) (radialRow (S.rows s) (radialScalar S.trig S.radial S.hat true I))

/-- The values of `∂θθ` of the entry `s` at all angular nodes of the radial line `I`. -/
def angularSecond (s : Fin 6) (I : ℕ) : ℕ :=
  nodeRow S.count (S.ang s)
    (angularScale (S.angular s) (radialRow (S.rows s) (radialScalar S.trig S.radial S.hat false I)))

/-- **The lower test on a line**: `C - τ I` passes Sylvester's criterion at every angular node
of the radial line `I`. -/
def lineLower (τ I : ℕ) : Bool :=
  allNodes S.count (vertexLower τ) (S.value 0 I) (S.value 1 I) (S.value 2 I) (S.value 3 I)
    (S.value 4 I) (S.value 5 I)

/-- **The upper test on a line**: `τ I - C` passes Sylvester's criterion at every angular node
of the radial line `I`. -/
def lineUpper (τ I : ℕ) : Bool :=
  allNodes S.count (vertexUpper τ) (S.value 0 I) (S.value 1 I) (S.value 2 I) (S.value 3 I)
    (S.value 4 I) (S.value 5 I)

/-- **The test of the second derivatives on a line**: at every angular node of the radial line
`I`, the Frobenius norms of `∂tt` and `∂θθ` of the matrix, with the error radii `η₀`, `η₁` added
to the entries, are at most `D₀`, `D₁`. -/
def lineSecond (η₀ D₀ η₁ D₁ I : ℕ) : Bool :=
  allNodes S.count (frobCheck η₀ D₀) (S.radialSecond 0 I) (S.radialSecond 1 I)
      (S.radialSecond 2 I) (S.radialSecond 3 I) (S.radialSecond 4 I) (S.radialSecond 5 I) &&
    allNodes S.count (frobCheck η₁ D₁) (S.angularSecond 0 I) (S.angularSecond 1 I)
      (S.angularSecond 2 I) (S.angularSecond 3 I) (S.angularSecond 4 I) (S.angularSecond 5 I)

end Setup

end Compensation

end NavierStokes.Nonuniqueness.Exact
