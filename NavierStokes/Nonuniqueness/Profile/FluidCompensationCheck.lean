/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCheck
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationNode
public meta import CAS.Numerics.PackedJson

/-!
# The checks of the fluid compensation inequality

The cover of `[0, π / 2) × [0, π / 2]` in the compactified radius and the polar angle has two
parts, each of `64` angular bands of `32` cells of the fine angular grid `π / 4096`:

* inside the ball of radius `32`, the `64 × 64` blocks of the compensation lower bound in
  `(t, θ)`, `t = π r / 64`, with the radial nodes `t = i π / 4096` (`r = i / 64`,
  `tan β = i / 1408`);
* outside, `22 × 64` blocks in `(u, θ)`, `u = 22 / r = cot β ≤ 11 / 16`, with the radial nodes
  `u = k / 1024`.

`fluidInnerField p q f` and `fluidOuterField p q f` read the fields of block `(p, q)` from
`Data/Compensation/fluid-cover.json`: `0` and `1` the exponents `a`, `c` of the vertex cover
(`2 ^ a` radial and `2 ^ c` angular cells), `2` the threshold `τ`, `3` the exponent `A` of the
radial nodes of the band. At a vertex the test is Sylvester's test of
`22 · 2 ^ 96 (Q + S + τ 2 ^ (-24) I)` (inside, `Q` from `compensationMinimumValues`) or of
`22 · 2 ^ 96 (S + τ 2 ^ (-24) I)` (outside), `S` from `fluidGOf`. `fluidInnerNodeCheck i` and
`fluidOuterNodeCheck k` run the guard of the node and the tests of every block of the bands that
contain the node; the budget checks compare the threshold, the value errors and the cell
remainders with `199 / 1000`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The rows of the inner block table: band `p` holds four fields of each of its `64` blocks. -/
def fluidInnerCoverRows : Binary64WordTree 64 :=
  packed_int_rows% 24 256 (include_str "Data/Compensation/fluid-cover.json") "inner"

/-- The rows of the outer block table. -/
def fluidOuterCoverRows : Binary64WordTree 22 :=
  packed_int_rows% 24 256 (include_str "Data/Compensation/fluid-cover.json") "outer"

/-- Field `f` of inner block `(p, q)`. -/
def fluidInnerField (p q f : ℕ) : ℕ :=
  Nat.sub (slot 24 (Nat.add (Nat.mul 4 q) f) (fluidInnerCoverRows.getNat p)) (slotBias 24)

/-- Field `f` of outer block `(p, q)`. -/
def fluidOuterField (p q f : ℕ) : ℕ :=
  Nat.sub (slot 24 (Nat.add (Nat.mul 4 q) f) (fluidOuterCoverRows.getNat p)) (slotBias 24)

/-- Slots `o` to `o + 32` of a packed row of width `128`. -/
def fluidChunk (o x : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight x (Nat.mul 128 o)) (slotMask (Nat.mul 128 33))

/-- Sylvester's test of `22 Q + S + T I` at slot `k` of the chunks `q₀, …, q₅` (`116` bits) and
`g₀, …, g₅` (`128` bits) of the six entries. -/
def fluidInnerVertexTest (T q₀ q₁ q₂ q₃ q₄ q₅ g₀ g₁ g₂ g₃ g₄ g₅ k : ℕ) : Bool :=
  sylvester3SlotCheck (Nat.add (Nat.mul 22 (2 ^ 115)) (2 ^ 127))
    (Nat.add (Nat.add (Nat.mul 22 (slot 116 k q₀)) (slot 128 k g₀)) T)
    (Nat.add (Nat.mul 22 (slot 116 k q₁)) (slot 128 k g₁))
    (Nat.add (Nat.mul 22 (slot 116 k q₂)) (slot 128 k g₂))
    (Nat.add (Nat.add (Nat.mul 22 (slot 116 k q₃)) (slot 128 k g₃)) T)
    (Nat.add (Nat.mul 22 (slot 116 k q₄)) (slot 128 k g₄))
    (Nat.add (Nat.add (Nat.mul 22 (slot 116 k q₅)) (slot 128 k g₅)) T)

/-- Sylvester's test of `S + T I` at slot `k` of the chunks `g₀, …, g₅`. -/
def fluidOuterVertexTest (T g₀ g₁ g₂ g₃ g₄ g₅ k : ℕ) : Bool :=
  sylvester3SlotCheck (2 ^ 127) (Nat.add (slot 128 k g₀) T) (slot 128 k g₁) (slot 128 k g₂)
    (Nat.add (slot 128 k g₃) T) (slot 128 k g₄) (Nat.add (slot 128 k g₅) T)

/-- The vertex tests of inner block `(p, q)` at the radial node `i`, for the values of the node:
when `i` lies on the radial cover of the block, the tests at its `2 ^ c + 1` angular vertices
`32 q + l 2 ^ (5 - c)`. -/
def fluidInnerBlockCheck (p q i Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ G₀ G₁ G₂ G₃ G₄ G₅ : ℕ) : Bool :=
  cond (Nat.beq (Nat.mod (Nat.sub i (Nat.mul 32 p)) (Nat.shiftRight 32 (fluidInnerField p q 0)))
      0)
    (let s := Nat.shiftRight 32 (fluidInnerField p q 1)
     let T := Nat.mul 22 (Nat.shiftLeft (fluidInnerField p q 2) 72)
     let o := Nat.add (Nat.mul 32 q) 1
     let q₀ := compensationMinimumChunk o Q₀
     let q₁ := compensationMinimumChunk o Q₁
     let q₂ := compensationMinimumChunk o Q₂
     let q₃ := compensationMinimumChunk o Q₃
     let q₄ := compensationMinimumChunk o Q₄
     let q₅ := compensationMinimumChunk o Q₅
     let g₀ := fluidChunk o G₀
     let g₁ := fluidChunk o G₁
     let g₂ := fluidChunk o G₂
     let g₃ := fluidChunk o G₃
     let g₄ := fluidChunk o G₄
     let g₅ := fluidChunk o G₅
     natAll (Nat.add (Nat.shiftLeft 1 (fluidInnerField p q 1)) 1) fun l ↦
       fluidInnerVertexTest T q₀ q₁ q₂ q₃ q₄ q₅ g₀ g₁ g₂ g₃ g₄ g₅ (Nat.mul l s))
    true

/-- The vertex tests of outer block `(p, q)` at the radial node `k`. -/
def fluidOuterBlockCheck (p q k G₀ G₁ G₂ G₃ G₄ G₅ : ℕ) : Bool :=
  cond (Nat.beq (Nat.mod (Nat.sub k (Nat.mul 32 p)) (Nat.shiftRight 32 (fluidOuterField p q 0)))
      0)
    (let s := Nat.shiftRight 32 (fluidOuterField p q 1)
     let T := Nat.mul 22 (Nat.shiftLeft (fluidOuterField p q 2) 72)
     let o := Nat.add (Nat.mul 32 q) 1
     let g₀ := fluidChunk o G₀
     let g₁ := fluidChunk o G₁
     let g₂ := fluidChunk o G₂
     let g₃ := fluidChunk o G₃
     let g₄ := fluidChunk o G₄
     let g₅ := fluidChunk o G₅
     natAll (Nat.add (Nat.shiftLeft 1 (fluidOuterField p q 1)) 1) fun l ↦
       fluidOuterVertexTest T g₀ g₁ g₂ g₃ g₄ g₅ (Nat.mul l s))
    true

/-- The tests of the inner band `p` at the radial node `i`. -/
def fluidInnerBandCheck (p i Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ G₀ G₁ G₂ G₃ G₄ G₅ : ℕ) : Bool :=
  natAll 64 fun q ↦ fluidInnerBlockCheck p q i Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ G₀ G₁ G₂ G₃ G₄ G₅

/-- The tests of the outer band `p` at the radial node `k`. -/
def fluidOuterBandCheck (p k G₀ G₁ G₂ G₃ G₄ G₅ : ℕ) : Bool :=
  natAll 64 fun q ↦ fluidOuterBlockCheck p q k G₀ G₁ G₂ G₃ G₄ G₅

/-- All checks of the inner radial node `i ≤ 2048`: the guard of the node and the tests of the
band `i / 32` and, at a band boundary, of the band below. -/
def fluidInnerNodeCheck (i : ℕ) : Bool :=
  let Q₀ := compensationMinimumValues 0 (Nat.add i 2)
  let Q₁ := compensationMinimumValues 1 (Nat.add i 2)
  let Q₂ := compensationMinimumValues 2 (Nat.add i 2)
  let Q₃ := compensationMinimumValues 3 (Nat.add i 2)
  let Q₄ := compensationMinimumValues 4 (Nat.add i 2)
  let Q₅ := compensationMinimumValues 5 (Nat.add i 2)
  fluidNodeWith 1408 i fun G₀ G₁ G₂ G₃ G₄ G₅ ↦
    cond (Nat.blt i 2048)
      (fluidInnerBandCheck (Nat.div i 32) i Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ G₀ G₁ G₂ G₃ G₄ G₅) true &&
    cond (Nat.beq (Nat.mod i 32) 0 && Nat.blt 0 i)
      (fluidInnerBandCheck (Nat.sub (Nat.div i 32) 1) i Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ G₀ G₁ G₂ G₃ G₄ G₅)
      true

/-- All checks of the outer radial node `k ≤ 704`. -/
def fluidOuterNodeCheck (k : ℕ) : Bool :=
  fluidNodeWith k 1024 fun G₀ G₁ G₂ G₃ G₄ G₅ ↦
    cond (Nat.blt k 704) (fluidOuterBandCheck (Nat.div k 32) k G₀ G₁ G₂ G₃ G₄ G₅) true &&
    cond (Nat.beq (Nat.mod k 32) 0 && Nat.blt 0 k)
      (fluidOuterBandCheck (Nat.sub (Nat.div k 32) 1) k G₀ G₁ G₂ G₃ G₄ G₅) true

/-! ### The budget -/

/-- The sums `M i j + M j i` of the moment bounds of entry `e` (source order) of the symmetric
gradient: `k = 1` the first radial derivative, `2` the second radial derivative, `3` the second
angular derivative. -/
def fluidMomentSum (e k : ℕ) : ℕ :=
  cond (Nat.beq k 1) ((![500, 613, 74, 484, 110, 70] : Fin 6 → ℕ) (Fin.ofNat 6 e))
    (cond (Nat.beq k 2) ((![23612, 29410, 2349, 23168, 2587, 1622] : Fin 6 → ℕ) (Fin.ofNat 6 e))
      ((![7480, 14296, 874, 7718, 4594, 828] : Fin 6 → ℕ) (Fin.ofNat 6 e)))

/-- An upper bound of the cell remainder of entry `e` of the symmetric gradient on inner band `p`
with exponents `a`, `c`, in units of `2 ^ (-73)`: the radial part through `t ↦ arctan (κ t)`,
`κ = 32 / (11 π)`, with `κ t ∈ [p / 44, (p + 1) / 44]`, and the angular part with
`π ^ 2 ≤ 98697 / 10000`. -/
def fluidInnerGradientError (p a c e : ℕ) : ℕ :=
  Nat.add
    (Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.shiftLeft 1 (Nat.sub 65 (Nat.mul 2 a)))
        (Nat.add (Nat.mul 44 (fluidMomentSum e 2)) (Nat.mul (Nat.mul 2 (fluidMomentSum e 1))
          (Nat.add p 1)))) 85184)
        (Nat.sub (Nat.mul 121 (Nat.mul (Nat.add 1936 (Nat.mul p p)) (Nat.add 1936 (Nat.mul p p))))
          1))
      (Nat.mul 121 (Nat.mul (Nat.add 1936 (Nat.mul p p)) (Nat.add 1936 (Nat.mul p p)))))
    (Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.shiftLeft 1 (Nat.sub 55 (Nat.mul 2 c))) 98697)
        (fluidMomentSum e 3)) 9999) 10000)

/-- An upper bound of the cell remainder of entry `e` of the symmetric gradient on outer band `p`
with exponents `a`, `c`, in units of `2 ^ (-73)`: the radial part through
`u ↦ π / 2 - arctan u`, `u ∈ [p / 32, (p + 1) / 32]`. -/
def fluidOuterGradientError (p a c e : ℕ) : ℕ :=
  Nat.add
    (Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.shiftLeft 1 (Nat.sub 59 (Nat.mul 2 a)))
        (Nat.add (Nat.mul 32 (fluidMomentSum e 2)) (Nat.mul (Nat.mul 2 (fluidMomentSum e 1))
          (Nat.add p 1)))) 32768)
        (Nat.sub (Nat.mul (Nat.add 1024 (Nat.mul p p)) (Nat.add 1024 (Nat.mul p p))) 1))
      (Nat.mul (Nat.add 1024 (Nat.mul p p)) (Nat.add 1024 (Nat.mul p p))))
    (Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.shiftLeft 1 (Nat.sub 55 (Nat.mul 2 c))) 98697)
        (fluidMomentSum e 3)) 9999) 10000)

/-- The cell remainder of entry `e` on inner block `(p, q)`: the compensation part of the lower
bound with the exponents of this cover, plus the gradient part, in units of `2 ^ (-73)`. -/
def fluidInnerCellError (p q e : ℕ) : ℕ :=
  Nat.add
    (compensationMinimumEntryError
      (Nat.max (compensationMinimumField p q (Nat.add 3 e))
        (compensationMinimumField p (Nat.add q 1) (Nat.add 3 e)))
      (Nat.max (compensationMinimumField p q (Nat.add 9 e))
        (compensationMinimumField p (Nat.add q 1) (Nat.add 9 e)))
      (fluidInnerField p q 0) (fluidInnerField p q 1) (compensationMinimumKt e)
      (compensationMinimumKh e))
    (fluidInnerGradientError p (fluidInnerField p q 0) (fluidInnerField p q 1) e)

/-- The budget inequality `1000 (τ 2 ^ (-24) + 3 ε) + 1000 F ≤ 199 / 1000 · 1000` in units of
`2 ^ (-73)`: with `R = 199 · 2 ^ 73 - 1000 (τ 2 ^ 49 + 3 ε)`, `R > 0` and
`10 ^ 6 ∑ w E ^ 2 ≤ R ^ 2` for the Frobenius weights `w` of the six entries. -/
def fluidBudgetHolds (τ ε E₀ E₁ E₂ E₃ E₄ E₅ : ℕ) : Bool :=
  let R := Nat.sub (Nat.mul 199 (2 ^ 73)) (Nat.mul 1000 (Nat.add (Nat.shiftLeft τ 49)
    (Nat.mul 3 ε)))
  Nat.blt 0 R &&
    Nat.ble (Nat.mul 1000000 (Nat.add (Nat.add (Nat.mul E₀ E₀) (Nat.mul E₃ E₃))
      (Nat.add (Nat.mul E₅ E₅)
        (Nat.mul 2 (Nat.add (Nat.add (Nat.mul E₁ E₁) (Nat.mul E₂ E₂)) (Nat.mul E₄ E₄))))))
      (Nat.mul R R)

/-- The budget of inner block `(p, q)`: the exponents (radial at most the band exponent, at most
`4`, so that the radial vertices are even nodes), the band exponent and the budget with the value
error `51 · 2 ^ (-28)` (compensation `35`, gradient `16`). -/
def fluidInnerBudgetCheck (p q : ℕ) : Bool :=
  Nat.ble (fluidInnerField p q 0) (fluidInnerField p q 3) &&
    Nat.ble (fluidInnerField p q 3) 4 && Nat.ble (fluidInnerField p q 1) 5 &&
    Nat.beq (fluidInnerField p q 3) (fluidInnerField p 0 3) &&
    fluidBudgetHolds (fluidInnerField p q 2) (Nat.mul 51 (2 ^ 45)) (fluidInnerCellError p q 0)
      (fluidInnerCellError p q 1) (fluidInnerCellError p q 2) (fluidInnerCellError p q 3)
      (fluidInnerCellError p q 4) (fluidInnerCellError p q 5)

/-- The budget of outer block `(p, q)`, radial exponent at most `3` (the radial vertices are
multiples of `4`), with the value error `16 · 2 ^ (-28)`. -/
def fluidOuterBudgetCheck (p q : ℕ) : Bool :=
  Nat.ble (fluidOuterField p q 0) (fluidOuterField p q 3) &&
    Nat.ble (fluidOuterField p q 3) 3 && Nat.ble (fluidOuterField p q 1) 5 &&
    Nat.beq (fluidOuterField p q 3) (fluidOuterField p 0 3) &&
    fluidBudgetHolds (fluidOuterField p q 2) (Nat.mul 16 (2 ^ 45))
      (fluidOuterGradientError p (fluidOuterField p q 0) (fluidOuterField p q 1) 0)
      (fluidOuterGradientError p (fluidOuterField p q 0) (fluidOuterField p q 1) 1)
      (fluidOuterGradientError p (fluidOuterField p q 0) (fluidOuterField p q 1) 2)
      (fluidOuterGradientError p (fluidOuterField p q 0) (fluidOuterField p q 1) 3)
      (fluidOuterGradientError p (fluidOuterField p q 0) (fluidOuterField p q 1) 4)
      (fluidOuterGradientError p (fluidOuterField p q 0) (fluidOuterField p q 1) 5)

end NavierStokes.SpectralProfile
