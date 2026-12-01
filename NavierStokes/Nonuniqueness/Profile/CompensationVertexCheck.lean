/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationVertexTables
public import NavierStokes.Nonuniqueness.Profile.CompensationVertexCoefficients
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.MatrixPositivity

/-!
# The vertex check of the compensation matrix

At the radial node `ρ = i / 512` every entry of the compensation matrix is evaluated at the
`1025` angular nodes `θ = (π / 2) (j / 1024)` with two packed row combinations:

* `compensationVertexRadialRow slot i` combines the `300` stored coefficient rows of the entry
  with the radial basis values at the node, read from the stored table: slot `l` is
  `∑ m, r m c m l` with `r m ≈ 2 ^ 24` times the radial basis function and
  `c m l ≈ 2 ^ 32` times the coefficient;
* `compensationVertexValues slot i` combines the `150` stored angular rows with these sums as
  coefficients: slot `j` approximates `2 ^ 80` times the entry at the vertex.

`compensationVertexCheck` tests with Sylvester's criterion that the matrix
`(287 / 64) 2 ^ 80 I - V` of the six values `V` is positive definite at one vertex, and
`compensationVertexNodeCheck i` runs it at all `1025` vertices of the node, in chunks of `32`
vertices. Every operation is a natural-number operation on literals.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Whether the radial basis of an entry is a sine (`1`) or a cosine (`0`). -/
def compensationVertexRadialSine : Fin 6 → ℕ := ![0, 0, 1, 0, 1, 1]

/-- The biased `32`-bit value of radial basis function `m` at the node `ρ = i / 512` for an
entry with radial sine indicator `sb`: the frequency is `2 m + 1 + sb` and the phase
`2 (2 m + 1 + sb) i π / 2048`. -/
def compensationVertexRadialWord (sb i m : ℕ) : ℕ :=
  CAS.Numerics.slot 32 (2 * ((2 * m + 1 + sb) * (2 * i) % 4096) + sb)
    compensationVertexTrigTable

/-- The angular coefficients of entry `s` with radial sine indicator `sb` at the radial node
`i`: slot `l` holds `∑ m, r m c m l` in a biased `66`-bit slot. -/
def compensationVertexRadialRowOf (sb s i : ℕ) : ℕ :=
  packedRowCombination 66 150 300 (slotBias 32) (compensationVertexRadialWord sb i)
    (compensationVertexCoefficientRowAt s)

/-- The angular coefficients of an entry at the radial node `i`. -/
def compensationVertexRadialRow (slot : Fin 6) (i : ℕ) : ℕ :=
  compensationVertexRadialRowOf (compensationVertexRadialSine slot) slot.val i

/-- The values at the `1025` vertices of a radial node of an entry with angular basis `τ`, from
the angular coefficients `row` of the node, in biased `98`-bit slots. -/
def compensationVertexValuesOf (τ row : ℕ) : ℕ :=
  packedRowCombination 98 1025 150 (slotBias 66)
    (fun l ↦ CAS.Numerics.slot 66 l row) (compensationVertexAngularRowAt τ)

/-- The values of an entry at the `1025` vertices of the radial node `i`. Compiled code
computes the angular coefficients once and passes them as an argument. -/
def compensationVertexValues (slot : Fin 6) (i : ℕ) : ℕ :=
  compensationVertexValuesOf (compensationVertexAngularType slot)
    (compensationVertexRadialRow slot i)

/-- The vertex threshold `(287 / 64) 2 ^ 80 = (9 / 2 - 1 / 64) 2 ^ 80`. -/
def compensationVertexThreshold : ℕ := Nat.shiftLeft 287 74

/-- Sylvester's test of `T I - V` at vertex `j` for the packed values `x₀, …, x₅` of the six
entries in source order. -/
def compensationVertexCheck (x₀ x₁ x₂ x₃ x₄ x₅ j : ℕ) : Bool :=
  let β := slotBias 98
  let d := Nat.add (Nat.add β β) compensationVertexThreshold
  let o := Nat.add β β
  sylvester3SlotCheck β (Nat.sub d (CAS.Numerics.slot 98 j x₀))
    (Nat.sub o (CAS.Numerics.slot 98 j x₁))
    (Nat.sub o (CAS.Numerics.slot 98 j x₂))
    (Nat.sub d (CAS.Numerics.slot 98 j x₃))
    (Nat.sub o (CAS.Numerics.slot 98 j x₄))
    (Nat.sub d (CAS.Numerics.slot 98 j x₅))

/-- The vertex test at the `32` vertices `32 c + k` of chunk `c` of the values `x₀, …, x₅`:
one shift of each value row selects the chunk, whose slots are the vertex values. -/
def compensationVertexChunkCheck (x₀ x₁ x₂ x₃ x₄ x₅ c : ℕ) : Bool :=
  natAll 32
    (compensationVertexCheck (CAS.Numerics.slot (98 * 32) c x₀)
      (CAS.Numerics.slot (98 * 32) c x₁)
      (CAS.Numerics.slot (98 * 32) c x₂)
      (CAS.Numerics.slot (98 * 32) c x₃)
      (CAS.Numerics.slot (98 * 32) c x₄)
      (CAS.Numerics.slot (98 * 32) c x₅))

/-- The vertex test at the vertices `j < 1056` of the radial node `i`, which include all
`1025` vertices of the node. -/
def compensationVertexNodeCheck (i : ℕ) : Bool :=
  natAll 33
    (compensationVertexChunkCheck (compensationVertexValues 0 i) (compensationVertexValues 1 i)
      (compensationVertexValues 2 i) (compensationVertexValues 3 i)
      (compensationVertexValues 4 i) (compensationVertexValues 5 i))

end NavierStokes.SpectralProfile
