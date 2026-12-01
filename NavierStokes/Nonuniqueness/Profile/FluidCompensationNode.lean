/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationConversion
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationData
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationTheta
public import CAS.Numerics.SeparableRows
public import CAS.Numerics.MatrixPositivity

/-!
# The gradient values at a node of the compensation cover

At a node with `cos 2β = (P² - N²) / (P² + N²)` and `sin 2β = 2 P N / (P² + N²)` the gradient
certificate evaluates the symmetric part of the gradient tables at the `2051` angular nodes with
natural-number operations only:

1. `fluidBetaBase P N` rounds `2 ^ 48 (cos 2β, sin 2β)`; `fluidBetaCos P N` holds the rounded
   powers, the cosines of `2 j β`, `j ≤ 1202` (`rotationRows`).
2. `fluidModeRows` forms the coefficient rows: slot `m` of the three rows is
   `4 · 2 ^ 48` times `gradientRadialMode`, `gradientQuotientMode` and their difference at `m`,
   `m ≤ 1200`, from `Z i = c (i + 1) + 2 c i + c |i - 1|`.
3. `fluidHOf` combines the data rows (radial, the divergence stencil of the radial rows,
   swirl) with the coefficient rows; `fluidShift` scales the results to `2 ^ 48` (`2 ^ 47` for
   the swirl rows of the off-diagonal entry `(0, 2)`).
4. `fluidYOf` converts the angular coefficients to the modes `cos (2 j θ)`, `sin (2 j θ)` or
   `cos ((2 k + 1) θ)` with the tables of `FluidCompensationConversion`; `fluidYShift` scales
   them to `2 ^ 48`.
5. `fluidGOf` combines them with the trigonometric rows of `FluidCompensationTheta`: slot `κ`
   holds `22 · 2 ^ 96` times entry `e` of the symmetric part of the gradient tables at the node
   and `θ = (κ - 1) π / 4096`, up to the rounding.

`fluidGuardOf` checks the bounds on the scaled coefficients that keep every packed combination
inside its slots, and `fluidNodeWith P N test` computes every row of the node once and runs the
guard and `test` on the six rows of the symmetric gradient.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The biased base `(2 ^ 50 + ⌊2 ^ 48 (P² - N²) / D⌉, 2 ^ 50 + ⌊2 ^ 48 · 2 P N / D⌉)`,
`D = P² + N²`, of the rotation by `2 β`. -/
def fluidBetaBase (P N : ℕ) : ℕ × ℕ :=
  (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (2 ^ 49) (Nat.mul P P))
      (Nat.add (Nat.mul P P) (Nat.mul N N)))
      (Nat.mul (Nat.mul 2 (Nat.add (Nat.mul P P) (Nat.mul N N))) (2 ^ 50)))
      (Nat.mul (2 ^ 49) (Nat.mul N N)))
    (Nat.mul 2 (Nat.add (Nat.mul P P) (Nat.mul N N))),
   Nat.div (Nat.add (Nat.add (Nat.mul (2 ^ 49) (Nat.mul 2 (Nat.mul P N)))
      (Nat.add (Nat.mul P P) (Nat.mul N N)))
      (Nat.mul (Nat.mul 2 (Nat.add (Nat.mul P P) (Nat.mul N N))) (2 ^ 50)))
    (Nat.mul 2 (Nat.add (Nat.mul P P) (Nat.mul N N))))

/-- The biased cosines of `2 j β`, `j ≤ 1202`, at the node, in slots of `52` bits. -/
def fluidBetaCos (P N : ℕ) : ℕ :=
  (rotationRows 48 (2 ^ 50) (fluidBetaBase P N).1 (fluidBetaBase P N).2 52 1203).1

/-- One pass over the radial indices `m`: from the biased `Z m` and partial sum `P m`, add the
biased coefficients of `m` to the three rows. -/
def fluidModeRowsAux (c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ)
    (fun _ _ _ aR aQ aD ↦ (aR, aQ, aD))
    (fun _ rec m Z Q aR aQ aD ↦
      let Z' := Nat.add (Nat.add (slot 52 (Nat.add m 2) c) (Nat.mul 2 (slot 52 (Nat.add m 1) c)))
        (Nat.add (slot 52 m c) (2 ^ 52))
      let R := Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.add m 1) Z') (Nat.mul m Z)) (2 ^ 63))
        (Nat.mul (Nat.add (Nat.mul 2 m) 1) (2 ^ 53))
      rec (Nat.add m 1) Z' (Nat.sub (Nat.add Q (Nat.mul 2 Z')) (2 ^ 54))
        (Nat.add aR (Nat.shiftLeft R (Nat.mul 64 m))) (Nat.add aQ (Nat.shiftLeft Q (Nat.mul 64 m)))
        (Nat.add aD (Nat.shiftLeft (Nat.sub (Nat.add R (2 ^ 63)) Q) (Nat.mul 64 m))))

/-- The three coefficient rows of the radial modes, `1201` slots of `64` bits, from the cosines
`c` of a node. -/
def fluidModeRows (c : ℕ) : ℕ × ℕ × ℕ :=
  let Z := Nat.add (Nat.mul 2 (Nat.add (slot 52 1 c) (slot 52 0 c))) (2 ^ 52)
  fluidModeRowsAux c 1201 0 Z (Nat.sub (Nat.add Z (2 ^ 63)) (2 ^ 53)) 0 0 0

/-- The angular coefficients of the node from its coefficient rows `R` (radial derivative modes),
`Q` (quotient modes) and `D` (their difference), biased slots of `232` bits: `0` radial data with
`R`, `1` radial data with `Q`, `2` divergence stencil with `D`, `3` divergence stencil with `Q`,
`4` swirl data with `D`, `5` swirl data with `Q`. -/
def fluidHOf (R Q D h : ℕ) : ℕ :=
  cond (Nat.beq h 0)
    (packedRowCombination 232 150 1200 (2 ^ 63) (fun m ↦ slot 64 m R) fluidRadialRowAt)
    (cond (Nat.beq h 1)
      (packedRowCombination 232 150 1200 (2 ^ 63) (fun m ↦ slot 64 m Q) fluidRadialRowAt)
      (cond (Nat.beq h 2)
        (packedRowCombination 232 150 1201 (2 ^ 63) (fun m ↦ slot 64 m D) fluidDivergenceRow)
        (cond (Nat.beq h 3)
          (packedRowCombination 232 150 1201 (2 ^ 63) (fun m ↦ slot 64 m Q) fluidDivergenceRow)
          (cond (Nat.beq h 4)
            (packedRowCombination 232 150 1200 (2 ^ 63) (fun m ↦ slot 64 m D) fluidSwirlRowAt)
            (packedRowCombination 232 150 1200 (2 ^ 63) (fun m ↦ slot 64 m Q)
              fluidSwirlRowAt)))))

/-- Angular coefficient `l` of the row `H` scaled by `2 ^ (-e)`, biased by `2 ^ (231 - e)`. -/
def fluidShift (e l H : ℕ) : ℕ := slotShift 232 e l H

/-- The coefficients of the node in the angular modes of entry `e` from the angular rows
`H₀, H₁, H₂, H₃, H₅`, biased slots of `160` bits: `0`, `3`, `5` in `cos (2 j θ)`, `1` in
`sin (2 j θ)`, `4` in `cos ((2 k + 1) θ)`. -/
def fluidYOf (H₀ H₁ H₂ H₃ H₅ e : ℕ) : ℕ :=
  cond (Nat.beq e 0)
    (packedRowCombination 160 151 150 (2 ^ 93) (fun l ↦ fluidShift 138 l H₀) fluidConvYRowAt)
    (cond (Nat.beq e 1)
      (packedRowCombination 160 151 300 (2 ^ 93)
        (fun l ↦ cond (Nat.blt l 150) (fluidShift 138 l H₁) (fluidShift 138 (Nat.sub l 150) H₂))
        (fun l ↦ cond (Nat.blt l 150) (fluidConvDYRowAt l) (fluidConvPolRowAt (Nat.sub l 150))))
      (cond (Nat.beq e 3)
        (packedRowCombination 160 151 300 (2 ^ 93)
          (fun l ↦ cond (Nat.blt l 150) (fluidShift 138 l H₃) (fluidShift 138 (Nat.sub l 150) H₁))
          (fun l ↦ cond (Nat.blt l 150) (fluidConvDPolRowAt l) (fluidConvYRowAt (Nat.sub l 150))))
        (cond (Nat.beq e 4)
          (packedRowCombination 160 150 150 (2 ^ 93) (fun l ↦ fluidShift 138 l H₅)
            fluidConvSwDRowAt)
          (packedRowCombination 160 151 300 (2 ^ 93)
            (fun l ↦ cond (Nat.blt l 150) (fluidShift 138 l H₁)
              (fluidShift 138 (Nat.sub l 150) H₃))
            (fun l ↦ cond (Nat.blt l 150) (fluidConvYRowAt l)
              (fluidConvCPolSRowAt (Nat.sub l 150)))))))

/-- Mode coefficient `j` of the row `Y` scaled to `2 ^ 48`, biased by `2 ^ 79`. -/
def fluidYShift (j Y : ℕ) : ℕ := slotShift 160 80 j Y

/-- Entry `e` of the symmetric gradient at the angular nodes, biased slots of `128` bits,
`22 · 2 ^ 96` times its value, from the mode rows `Y` of the entry (`e ≠ 2`) or the swirl row
`H₄` (`e = 2`). -/
def fluidGOf (Y H₄ e : ℕ) : ℕ :=
  cond (Nat.beq e 2)
    (packedRowCombination 128 2051 150 (2 ^ 92) (fun l ↦ fluidShift 139 l H₄)
      (fun l ↦ fluidTrigSinRowAt (Nat.add (Nat.mul 2 l) 1)))
    (cond (Nat.beq e 4)
      (packedRowCombination 128 2051 150 (2 ^ 79) (fun k ↦ fluidYShift k Y)
        (fun k ↦ fluidTrigCosRowAt (Nat.add (Nat.mul 2 k) 1)))
      (cond (Nat.beq e 1)
        (packedRowCombination 128 2051 151 (2 ^ 79) (fun j ↦ fluidYShift j Y)
          (fun j ↦ fluidTrigSinRowAt (Nat.mul 2 j)))
        (packedRowCombination 128 2051 151 (2 ^ 79) (fun j ↦ fluidYShift j Y)
          (fun j ↦ fluidTrigCosRowAt (Nat.mul 2 j)))))

/-- `|x - b| ≤ 2 ^ g` for a biased natural `x`. -/
def fluidWithin (b g x : ℕ) : Bool :=
  Nat.ble (Nat.sub b (2 ^ g)) x && Nat.ble x (Nat.add b (2 ^ g))

/-- The bounds of the scaled coefficients of a node, from its angular rows `H` and mode rows `Y`:
`|H̃ - 2 ^ 93| ≤ 2 ^ 61` (`2 ^ 92` for the swirl row `4`) and `|ỹ - 2 ^ 79| ≤ 2 ^ 60`. -/
def fluidGuardOf (H₀ H₁ H₂ H₃ H₄ H₅ Y₀ Y₁ Y₃ Y₄ Y₅ : ℕ) : Bool :=
  natAll 150 (fun l ↦ fluidWithin (2 ^ 93) 61 (fluidShift 138 l H₀) &&
      fluidWithin (2 ^ 93) 61 (fluidShift 138 l H₁) &&
      fluidWithin (2 ^ 93) 61 (fluidShift 138 l H₂) &&
      fluidWithin (2 ^ 93) 61 (fluidShift 138 l H₃) &&
      fluidWithin (2 ^ 92) 61 (fluidShift 139 l H₄) &&
      fluidWithin (2 ^ 93) 61 (fluidShift 138 l H₅)) &&
    natAll 151 (fun j ↦ fluidWithin (2 ^ 79) 60 (fluidYShift j Y₀) &&
      fluidWithin (2 ^ 79) 60 (fluidYShift j Y₁) && fluidWithin (2 ^ 79) 60 (fluidYShift j Y₃) &&
      fluidWithin (2 ^ 79) 60 (fluidYShift j Y₅)) &&
    natAll 150 (fun j ↦ fluidWithin (2 ^ 79) 60 (fluidYShift j Y₄))

/-- The values of a node and the check `test` on them: the coefficient rows, angular rows, mode
rows and the six rows of the symmetric gradient are computed once and passed on. -/
def fluidNodeWith (P N : ℕ) (test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  let r := fluidModeRows (fluidBetaCos P N)
  let H₀ := fluidHOf r.1 r.2.1 r.2.2 0
  let H₁ := fluidHOf r.1 r.2.1 r.2.2 1
  let H₂ := fluidHOf r.1 r.2.1 r.2.2 2
  let H₃ := fluidHOf r.1 r.2.1 r.2.2 3
  let H₄ := fluidHOf r.1 r.2.1 r.2.2 4
  let H₅ := fluidHOf r.1 r.2.1 r.2.2 5
  let Y₀ := fluidYOf H₀ H₁ H₂ H₃ H₅ 0
  let Y₁ := fluidYOf H₀ H₁ H₂ H₃ H₅ 1
  let Y₃ := fluidYOf H₀ H₁ H₂ H₃ H₅ 3
  let Y₄ := fluidYOf H₀ H₁ H₂ H₃ H₅ 4
  let Y₅ := fluidYOf H₀ H₁ H₂ H₃ H₅ 5
  fluidGuardOf H₀ H₁ H₂ H₃ H₄ H₅ Y₀ Y₁ Y₃ Y₄ Y₅ &&
    test (fluidGOf Y₀ H₄ 0) (fluidGOf Y₁ H₄ 1) (fluidGOf Y₀ H₄ 2) (fluidGOf Y₃ H₄ 3)
      (fluidGOf Y₄ H₄ 4) (fluidGOf Y₅ H₄ 5)

end NavierStokes.SpectralProfile
