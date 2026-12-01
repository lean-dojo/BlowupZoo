/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.AngularConversionRows
public meta import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.AngularConversionRows -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# Rounded conversion tables of the gradient certificate

The angular sums of the gradient tables are combinations of `cos (2 j θ)`, `sin (2 j θ)` and
`cos ((2 k + 1) θ)` with the conversion numerators
`conv l j = conversionNumerator 150 l j / 2 ^ 600` and simple factors. The gradient certificate
converts the angular coefficients of a node to these modes with the tables below, each entry
rounded to the nearest multiple of `2 ^ (-80)` and stored
in a biased slot of `160` bits (`fluidConvEntry`):

* `fluidConvYRow l`, `conv l j`: the radial angular sum `P_{2 l + 2} (cos θ)`;
* `fluidConvDYRow l`, `-j conv l j`: half its derivative;
* `fluidConvPolRow l`, `-j conv l j / (2 μ_l)`: the polar angular sum with `-1 / (4 μ_l)`;
* `fluidConvDPolRow l`, `-2 j ^ 2 conv l j / μ_l`: its derivative with `-1 / (2 μ_l)`;
* `fluidConvCPolSRow l`, `-([1 ≤ k] T l k + T l (k + 1)) / (2 μ_l)` with
  `T l k = ∑_{j ≥ k} 2 j conv l j`: the polar sum of `cos θ sin (2 j θ) / sin θ` in the modes
  `cos (2 k θ)`, with `-1 / (2 μ_l)`;
* `fluidConvSwDRow l`, `((2 l + 1) [k = l] - [k ≤ l] - [k < l]) / 2`: half of
  `∂_θ sin ((2 l + 1) θ) - cos θ sin ((2 l + 1) θ) / sin θ` in the modes `cos ((2 k + 1) θ)`,
  exact.

Here `μ_l = (2 l + 2) (2 l + 3)`. The certificate `Certificates.FluidConversionTables` compares
every stored entry with its rational value.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The nearest integer to `2 ^ 80 num / den`, added to (`neg = false`) or subtracted from
(`neg = true`) the bias `2 ^ 159`. -/
def fluidConvEntry (neg : Bool) (num den : ℕ) : ℕ :=
  cond neg (Nat.sub (2 ^ 159) (Nat.div (Nat.add (Nat.shiftLeft num 81) den) (Nat.mul 2 den)))
    (Nat.add (2 ^ 159) (Nat.div (Nat.add (Nat.shiftLeft num 81) den) (Nat.mul 2 den)))

/-- `μ_l = (2 l + 2) (2 l + 3)`. -/
def fluidMu (l : ℕ) : ℕ := Nat.mul (Nat.add (Nat.mul 2 l) 2) (Nat.add (Nat.mul 2 l) 3)

/-- The conversion numerator `conversionNumerator 150 l j`, read from the central binomials. -/
def fluidCn (l j : ℕ) : ℕ := conversionNumeratorFast 150 l j

/-- `T l k = ∑_{k ≤ j ≤ 150} 2 j conversionNumerator 150 l j`. -/
def fluidCnTail (l k : ℕ) : ℕ :=
  natSum (Nat.sub 151 k) fun i ↦ Nat.mul (Nat.mul 2 (Nat.add k i)) (fluidCn l (Nat.add k i))

/-- Row `l` of `conv l j`, `j ≤ 150`. -/
def fluidConvYRow (l : ℕ) : ℕ :=
  packSlots 160 151 fun j ↦ fluidConvEntry false (fluidCn l j) (2 ^ 600)

/-- Row `l` of `-j conv l j`, `j ≤ 150`. -/
def fluidConvDYRow (l : ℕ) : ℕ :=
  packSlots 160 151 fun j ↦ fluidConvEntry true (Nat.mul j (fluidCn l j)) (2 ^ 600)

/-- Row `l` of `-j conv l j / (2 μ_l)`, `j ≤ 150`. -/
def fluidConvPolRow (l : ℕ) : ℕ :=
  packSlots 160 151 fun j ↦
    fluidConvEntry true (Nat.mul j (fluidCn l j)) (Nat.mul (Nat.mul 2 (fluidMu l)) (2 ^ 600))

/-- Row `l` of `-2 j ^ 2 conv l j / μ_l`, `j ≤ 150`. -/
def fluidConvDPolRow (l : ℕ) : ℕ :=
  packSlots 160 151 fun j ↦
    fluidConvEntry true (Nat.mul (Nat.mul 2 (Nat.mul j j)) (fluidCn l j))
      (Nat.mul (fluidMu l) (2 ^ 600))

/-- Row `l` of `-([1 ≤ k] T l k + T l (k + 1)) / (2 μ_l)`, `k ≤ 150`. -/
def fluidConvCPolSRow (l : ℕ) : ℕ :=
  packSlots 160 151 fun k ↦
    fluidConvEntry true
      (Nat.add (cond (Nat.beq k 0) 0 (fluidCnTail l k)) (fluidCnTail l (Nat.add k 1)))
      (Nat.mul (Nat.mul 2 (fluidMu l)) (2 ^ 600))

/-- Row `l` of `((2 l + 1) [k = l] - [k ≤ l] - [k < l]) / 2`, `k < 150`, exact. -/
def fluidConvSwDRow (l : ℕ) : ℕ :=
  packSlots 160 150 fun k ↦
    Nat.sub (Nat.add (2 ^ 159) (cond (Nat.beq k l) (Nat.mul (Nat.add (Nat.mul 2 l) 1) (2 ^ 79)) 0))
      (Nat.add (cond (Nat.ble k l) (2 ^ 79) 0) (cond (Nat.blt k l) (2 ^ 79) 0))

/-- The stored rows `fluidConvYRow l`, `l < 150`. -/
def fluidConvY : ℕ := nat_literal% (packSlots (160 * 151) 150 fluidConvYRow)

/-- The stored row `fluidConvYRow l`. -/
def fluidConvYRowAt (l : ℕ) : ℕ := slot (160 * 151) l fluidConvY

/-- The stored rows `fluidConvDYRow l`, `l < 150`. -/
def fluidConvDY : ℕ := nat_literal% (packSlots (160 * 151) 150 fluidConvDYRow)

/-- The stored row `fluidConvDYRow l`. -/
def fluidConvDYRowAt (l : ℕ) : ℕ := slot (160 * 151) l fluidConvDY

/-- The stored rows `fluidConvPolRow l`, `l < 150`. -/
def fluidConvPol : ℕ := nat_literal% (packSlots (160 * 151) 150 fluidConvPolRow)

/-- The stored row `fluidConvPolRow l`. -/
def fluidConvPolRowAt (l : ℕ) : ℕ := slot (160 * 151) l fluidConvPol

/-- The stored rows `fluidConvDPolRow l`, `l < 150`. -/
def fluidConvDPol : ℕ := nat_literal% (packSlots (160 * 151) 150 fluidConvDPolRow)

/-- The stored row `fluidConvDPolRow l`. -/
def fluidConvDPolRowAt (l : ℕ) : ℕ := slot (160 * 151) l fluidConvDPol

/-- The stored rows `fluidConvCPolSRow l`, `l < 150`. -/
def fluidConvCPolS : ℕ := nat_literal% (packSlots (160 * 151) 150 fluidConvCPolSRow)

/-- The stored row `fluidConvCPolSRow l`. -/
def fluidConvCPolSRowAt (l : ℕ) : ℕ := slot (160 * 151) l fluidConvCPolS

/-- The stored rows `fluidConvSwDRow l`, `l < 150`. -/
def fluidConvSwD : ℕ := nat_literal% (packSlots (160 * 150) 150 fluidConvSwDRow)

/-- The stored row `fluidConvSwDRow l`. -/
def fluidConvSwDRowAt (l : ℕ) : ℕ := slot (160 * 150) l fluidConvSwD

end NavierStokes.SpectralProfile
