/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumAngularCos
public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumAngularEvenSin
public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumAngularOddSin
public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCoefficients
public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCover
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.MatrixPositivity
public import CAS.Numerics.PackedWindows

/-!
# The checks of the compensation lower bound

The entries of the compensation matrix are evaluated at the nodes
`(t, θ) = ((ι - 2) π / 4096, (κ - 1) π / 4096)` of the fine grid, `κ ≤ 2050`, by two packed
row combinations, as for the upper bound:

* `compensationMinimumRadialRowOf` combines the `300` coefficient rows of an entry (coefficients
  within `1` of `2 ^ 40` times the published ones) with the radial basis values at the node
  (within `1` of `2 ^ 28` times their values);
* `compensationMinimumValuesOf` combines the `150` angular rows (within `1` of `2 ^ 28` times the
  angular basis functions) with these sums; slot `κ` of `compensationMinimumValues slot ι`
  approximates `2 ^ 96` times the entry at the node.

The spectral square is covered by the `64 × 64` blocks of `compensationMinimumField`. For half `s`
of a radial band `p`, `compensationMinimumHalfCheck p s` runs at every even node
`i = 32 p + 16 s + 2 k`, `k ≤ 8`:

* the bounds of the second differences: the radial difference with step `2` and the angular one
  with step `1` of each entry, `compensationMinimumSecondDifference`, are compared slot by slot
  with the bounds of the blocks (`compensationMinimumBoundCheck` against
  `compensationMinimumOffsetRow`);
* the vertex tests: for every block of the band on whose vertex cover the node lies, Sylvester's
  test of `V + (τ - 2 ^ 22) 2 ^ 72 I` at every vertex of the block on the node
  (`compensationMinimumBlockCheck`).

Bands with blocks of `32` radial cells run the vertex tests at the odd nodes as well.
`compensationMinimumBudgetCheck` checks the budget of a block: the threshold, the value error
and the cell remainders, bounded through the second differences, stay within `1 / 5000`. Every
operation is a natural-number operation on literals.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Stored angular row `l` of basis `τ` (even cosines, even sines, odd sines), from its literal
of five rows. -/
def compensationMinimumAngularRowAt (τ l : ℕ) : ℕ :=
  slot (116 * 2051) (l % 5)
    (cond (Nat.blt τ 1) (compensationMinimumAngularBlockCos (l / 5))
      (cond (Nat.blt τ 2) (compensationMinimumAngularBlockEvenSin (l / 5))
        (compensationMinimumAngularBlockOddSin (l / 5))))

/-- Whether the radial basis of an entry is a sine (`1`) or a cosine (`0`). -/
def compensationMinimumRadialSine : Fin 6 → ℕ := ![0, 0, 1, 0, 1, 1]

/-- The angular basis of each entry: even cosines (`A11, A22, A33`), even sines (`A12, A23`)
and odd sines (`A13`). -/
def compensationMinimumAngularType : Fin 6 → ℕ := ![0, 1, 2, 0, 1, 0]

/-- The biased `32`-bit value of radial basis function `m` (frequency `2 m + 1 + sb`, sine
indicator `sb`) at the radial node `ι`, the point `t = (ι - 2) π / 4096`: the phase index
`n (ι + 8190)` is `n (ι - 2)` modulo `8192`. -/
def compensationMinimumRadialWord (sb ι m : ℕ) : ℕ :=
  compensationMinimumTrigWord sb
    (Nat.mul (Nat.add (Nat.add (Nat.mul 2 m) 1) sb) (Nat.add ι 8190))

/-- The angular coefficients of entry `s` with radial sine indicator `sb` at the radial node
`ι`: slot `l` holds `∑ m, r m c m l` in a biased `80`-bit slot. -/
def compensationMinimumRadialRowOf (sb s ι : ℕ) : ℕ :=
  packedRowCombination 80 150 300 (slotBias 32) (compensationMinimumRadialWord sb ι)
    (compensationMinimumCoefficientRowAt s)

/-- The values at the `2051` angular nodes of an entry with angular basis `τ`, from the angular
coefficients `row` of a radial node, in biased `116`-bit slots. -/
def compensationMinimumValuesOf (τ row : ℕ) : ℕ :=
  packedRowCombination 116 2051 150 (slotBias 80)
    (fun l ↦ CAS.Numerics.slot 80 l row) (compensationMinimumAngularRowAt τ)

/-- The values of an entry at the `2051` angular nodes of the radial node `ι`. -/
def compensationMinimumValues (slot : Fin 6) (ι : ℕ) : ℕ :=
  compensationMinimumValuesOf (compensationMinimumAngularType slot)
    (compensationMinimumRadialRowOf (compensationMinimumRadialSine slot) slot.val ι)

/-! ### Second differences and their bounds -/

/-- The packed row `a - 2 b + c` of three biased packed rows of `2049` slots of width `116`. -/
def compensationMinimumSecondDifference (a b c : ℕ) : ℕ :=
  packedRowCombination 116 2049 3 2 (fun j ↦ cond (Nat.beq j 1) 0 3)
    (fun j ↦ cond (Nat.beq j 0) a (cond (Nat.beq j 1) b c))

/-- Slots `o` to `o + 2048` of a packed row of width `116`. -/
def compensationMinimumWindow (o x : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight x (Nat.mul 116 o)) (slotMask (Nat.mul 116 2049))

/-- The offset `2 ^ 93 - 1 - b 2 ^ 72` of a bound `b`, truncated at `0`. -/
def compensationMinimumOffsetValue (b : ℕ) : ℕ :=
  Nat.sub (Nat.sub (Nat.shiftLeft 1 93) 1) (Nat.shiftLeft b 72)

/-- The offsets of field `f` of the blocks of band `p` at their angular samples: block `q`
holds the slots `32 q` to `32 q + 31`, and the last block also slot `2048`. -/
def compensationMinimumOffsetRow (p f : ℕ) : ℕ :=
  Nat.add
    (packSlots (Nat.mul 116 32) 64 fun q ↦
      constSlots 116 32 (compensationMinimumOffsetValue (compensationMinimumField p q f)))
    (Nat.shiftLeft (compensationMinimumOffsetValue (compensationMinimumField p 63 f))
      (Nat.mul 116 2048))

/-- Every signed slot `y j`, `j < 2049`, of a packed row satisfies `|y j| ≤ 2 ^ 93 - 1 - c j` for
the slots `c j` of the offset row: two guard checks, of `y + c` and of `c - y`. -/
def compensationMinimumBoundCheck (off y : ℕ) : Bool := offsetBoundCheck 116 94 2049 off y

/-- The bounds of the second differences of one entry at a radial node of band `p`, from the
values `a`, `b`, `c` of the entry at the node and at the nodes two steps below and above: the
radial difference with step `2` (fields `3` to `8`) and the angular difference with step `1`
(fields `9` to `14`), at the angular samples `0` to `2048`. -/
def compensationMinimumDerivativeCheck (p f a b c : ℕ) : Bool :=
  compensationMinimumBoundCheck (compensationMinimumOffsetRow p (Nat.add 3 f))
      (compensationMinimumSecondDifference (compensationMinimumWindow 1 a)
        (compensationMinimumWindow 1 b) (compensationMinimumWindow 1 c)) &&
    compensationMinimumBoundCheck (compensationMinimumOffsetRow p (Nat.add 9 f))
      (compensationMinimumSecondDifference (compensationMinimumWindow 0 b)
        (compensationMinimumWindow 1 b) (compensationMinimumWindow 2 b))

/-! ### Vertex tests -/

/-- Sylvester's test of `V + T I - 2 ^ 94 I` at slot `k` of the chunks `x₀, …, x₅` of the six
entries in source order. -/
def compensationMinimumVertexCheck (T x₀ x₁ x₂ x₃ x₄ x₅ k : ℕ) : Bool :=
  sylvester3SlotCheck (slotBias 116)
    (Nat.sub (Nat.add (CAS.Numerics.slot 116 k x₀) T) (Nat.shiftLeft 1 94))
    (CAS.Numerics.slot 116 k x₁) (CAS.Numerics.slot 116 k x₂)
    (Nat.sub (Nat.add (CAS.Numerics.slot 116 k x₃) T) (Nat.shiftLeft 1 94))
    (CAS.Numerics.slot 116 k x₄)
    (Nat.sub (Nat.add (CAS.Numerics.slot 116 k x₅) T) (Nat.shiftLeft 1 94))

/-- Slots `o` to `o + 32` of a packed row of width `116`. -/
def compensationMinimumChunk (o x : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight x (Nat.mul 116 o)) (slotMask (Nat.mul 116 33))

/-- The vertex tests of block `(p, q)` at the fine radial node `i`, for the values `x₀, …, x₅` of
the node: when `i` lies on the radial vertex cover of the block, the test at its `2 ^ c + 1`
angular vertices `32 q + l 2 ^ (5 - c)`. -/
def compensationMinimumBlockCheck (p q i x₀ x₁ x₂ x₃ x₄ x₅ : ℕ) : Bool :=
  cond (Nat.beq (Nat.mod (Nat.sub i (Nat.mul 32 p))
      (Nat.shiftRight 32 (compensationMinimumField p q 0))) 0)
    (let s := Nat.shiftRight 32 (compensationMinimumField p q 1)
     let T := Nat.shiftLeft (compensationMinimumField p q 2) 72
     let o := Nat.add (Nat.mul 32 q) 1
     let c₀ := compensationMinimumChunk o x₀
     let c₁ := compensationMinimumChunk o x₁
     let c₂ := compensationMinimumChunk o x₂
     let c₃ := compensationMinimumChunk o x₃
     let c₄ := compensationMinimumChunk o x₄
     let c₅ := compensationMinimumChunk o x₅
     natAll (Nat.add (Nat.shiftLeft 1 (compensationMinimumField p q 1)) 1) fun l ↦
       compensationMinimumVertexCheck T c₀ c₁ c₂ c₃ c₄ c₅ (Nat.mul l s))
    true

/-- The vertex tests of all blocks of band `p` at the fine radial node `i`. -/
def compensationMinimumNodeVertexCheck (p i x₀ x₁ x₂ x₃ x₄ x₅ : ℕ) : Bool :=
  natAll 64 fun q ↦ compensationMinimumBlockCheck p q i x₀ x₁ x₂ x₃ x₄ x₅

/-- All checks of band `p` at the even fine radial node `i`, from the values `a`, `b`, `c` of the
six entries at the nodes `i - 2`, `i` and `i + 2`. -/
def compensationMinimumNodeCheck (p i a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ c₀ c₁ c₂ c₃ c₄ c₅ : ℕ) :
    Bool :=
  compensationMinimumDerivativeCheck p 0 a₀ b₀ c₀ &&
    compensationMinimumDerivativeCheck p 1 a₁ b₁ c₁ &&
    compensationMinimumDerivativeCheck p 2 a₂ b₂ c₂ &&
    compensationMinimumDerivativeCheck p 3 a₃ b₃ c₃ &&
    compensationMinimumDerivativeCheck p 4 a₄ b₄ c₄ &&
    compensationMinimumDerivativeCheck p 5 a₅ b₅ c₅ &&
    compensationMinimumNodeVertexCheck p i b₀ b₁ b₂ b₃ b₄ b₅

/-- The checks of band `p` at the even nodes `e - 2 k`, …, `e`, step `k` checking node `e - 2 k`:
the arguments are the values of the six entries at the node below and at the node; the values
at the node above are computed once and passed to the next step, so every node is evaluated
once. -/
def compensationMinimumEvenScan (p e : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ true)
    (fun k scan a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ ↦
      let i := Nat.sub e (Nat.mul 2 k)
      let c₀ := compensationMinimumValues 0 (Nat.add i 4)
      let c₁ := compensationMinimumValues 1 (Nat.add i 4)
      let c₂ := compensationMinimumValues 2 (Nat.add i 4)
      let c₃ := compensationMinimumValues 3 (Nat.add i 4)
      let c₄ := compensationMinimumValues 4 (Nat.add i 4)
      let c₅ := compensationMinimumValues 5 (Nat.add i 4)
      compensationMinimumNodeCheck p i a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅ c₀ c₁ c₂ c₃ c₄ c₅ &&
        scan b₀ b₁ b₂ b₃ b₄ b₅ c₀ c₁ c₂ c₃ c₄ c₅)

/-- The vertex tests of band `p` at the odd fine radial node `i`. -/
def compensationMinimumOddNodeCheck (p i : ℕ) : Bool :=
  let ι := Nat.add i 2
  compensationMinimumNodeVertexCheck p i (compensationMinimumValues 0 ι)
    (compensationMinimumValues 1 ι) (compensationMinimumValues 2 ι)
    (compensationMinimumValues 3 ι) (compensationMinimumValues 4 ι)
    (compensationMinimumValues 5 ι)

/-- The checks of half `s` of band `p`: the even nodes `32 p + 16 s + 2 k`, `k ≤ 8`, and, when
the band is marked, the odd nodes `32 p + 16 s + 2 k + 1`, `k < 8`. -/
def compensationMinimumHalfCheck (p s : ℕ) : Bool :=
  let i := Nat.add (Nat.mul 32 p) (Nat.mul 16 s)
  compensationMinimumEvenScan p (Nat.add i 16) 9
      (compensationMinimumValues 0 i) (compensationMinimumValues 1 i)
      (compensationMinimumValues 2 i) (compensationMinimumValues 3 i)
      (compensationMinimumValues 4 i) (compensationMinimumValues 5 i)
      (compensationMinimumValues 0 (Nat.add i 2)) (compensationMinimumValues 1 (Nat.add i 2))
      (compensationMinimumValues 2 (Nat.add i 2)) (compensationMinimumValues 3 (Nat.add i 2))
      (compensationMinimumValues 4 (Nat.add i 2)) (compensationMinimumValues 5 (Nat.add i 2)) &&
    cond (Nat.beq (compensationMinimumField p 0 15) 1)
      (natAll 8 fun k ↦ compensationMinimumOddNodeCheck p (Nat.add i (Nat.add (Nat.mul 2 k) 1)))
      true

/-- The checks of half `h % 2` of band `h / 2`. -/
def compensationMinimumRowCheck (h : ℕ) : Bool :=
  compensationMinimumHalfCheck (Nat.div h 2) (Nat.mod h 2)

/-! ### The angular fourth moment and the budget -/

/-- The sum `∑ m, ∑ l, |c m l| k l ^ 4` of the grid coefficients `c` of entry `s`, with the
angular frequencies `k l = 2 l + o` of the entry. -/
def compensationMinimumGridFourthMoment (s : Fin 6) : ℕ :=
  let o := (![0, 2, 1, 0, 2, 0] : Fin 6 → ℕ) s
  natSum 300 fun m ↦ natSum 150 fun l ↦
    let k := Nat.add (Nat.mul 2 l) o
    Nat.mul (slotAbs 80 l (compensationMinimumCoefficientRowAt s.val m))
      (Nat.mul (Nat.mul k k) (Nat.mul k k))

/-- The scaled cell remainder of one entry in a block with exponents `a` and `c`, from the
bounds `bt`, `bh` of its second differences and the moment bounds `kt`, `kh`, in units of
`2 ^ (-73)`. -/
def compensationMinimumEntryError (bt bh a c kt kh : ℕ) : ℕ :=
  Nat.add
    (Nat.add (Nat.shiftLeft (Nat.mul 32 (Nat.add (Nat.mul 4 bt) 35)) (Nat.sub 47 (Nat.mul 2 a)))
      (Nat.shiftLeft (Nat.mul 128 (Nat.add (Nat.mul 4 bh) 35)) (Nat.sub 47 (Nat.mul 2 c))))
    (Nat.mul 6235 (Nat.add (Nat.shiftLeft kt (Nat.sub 26 (Nat.mul 2 a)))
      (Nat.shiftLeft kh (Nat.sub 26 (Nat.mul 2 c)))))

/-- The scaled cell remainder of entry `s` in block `(p, q)`, with the larger of the bounds of
the block and of its angular neighbour `q + 1`. -/
def compensationMinimumBlockError (p q : ℕ) (s : Fin 6) : ℕ :=
  compensationMinimumEntryError
    (Nat.max (compensationMinimumField p q (Nat.add 3 s.val))
      (compensationMinimumField p (Nat.add q 1) (Nat.add 3 s.val)))
    (Nat.max (compensationMinimumField p q (Nat.add 9 s.val))
      (compensationMinimumField p (Nat.add q 1) (Nat.add 9 s.val)))
    (compensationMinimumField p q 0) (compensationMinimumField p q 1)
    (compensationMinimumKt s.val) (compensationMinimumKh s.val)

/-- The budget margin `5000 (1 / 5000 - (τ - 2 ^ 22) 2 ^ (-24) - 3 · 35 · 2 ^ (-28)) 2 ^ 73`. -/
def compensationMinimumMargin (τ : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.shiftLeft 1 73) (Nat.mul 5000 (Nat.shiftLeft 1 71)))
    (Nat.add (Nat.mul 5000 (Nat.shiftLeft τ 49)) (Nat.mul 525000 (Nat.shiftLeft 1 45)))

/-- The budget of block `(p, q)`: exponents at most `5`, the band marked when the block has `32`
radial cells, and `5000 ^ 2 ∑ w E ^ 2 ≤ R ^ 2` for the Frobenius weights `w` of the scaled cell
remainders `E` and the margin `R > 0`. -/
def compensationMinimumBudgetCheck (p q : ℕ) : Bool :=
  let E₀ := compensationMinimumBlockError p q 0
  let E₁ := compensationMinimumBlockError p q 1
  let E₂ := compensationMinimumBlockError p q 2
  let E₃ := compensationMinimumBlockError p q 3
  let E₄ := compensationMinimumBlockError p q 4
  let E₅ := compensationMinimumBlockError p q 5
  let R := compensationMinimumMargin (compensationMinimumField p q 2)
  Nat.ble (compensationMinimumField p q 0) 5 && Nat.ble (compensationMinimumField p q 1) 5 &&
    (Nat.blt (compensationMinimumField p q 0) 5 || Nat.beq (compensationMinimumField p 0 15) 1) &&
    Nat.blt 0 R &&
    Nat.ble (Nat.mul 25000000 (Nat.add (Nat.add (Nat.mul E₀ E₀) (Nat.mul E₃ E₃))
      (Nat.add (Nat.mul E₅ E₅)
        (Nat.mul 2 (Nat.add (Nat.add (Nat.mul E₁ E₁) (Nat.mul E₂ E₂)) (Nat.mul E₄ E₄))))))
      (Nat.mul R R)

end NavierStokes.SpectralProfile
