/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.AngularConversionRows
public import NavierStokes.Nonuniqueness.Profile.GradientData

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.AngularConversionRows -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# Angular coefficients and column sequences of the gradient certificate

The angular conversion of a radial coefficient array has the numerators
`radialCoef l j = conversionNumerator 150 l j` over `2 ^ 600`. The polar coefficients carry the
factor `1 / (2 (2l + 2)(2l + 3))` of the polar overwrite; over the common denominator
`polarScale`, the least common multiple of `polarDivisor l = 2 (2l + 2)(2l + 3)` for `l < 150`,
their numerators are `polarCoef l j = polarWeight l * radialCoef l j` with
`polarWeight l = polarScale / polarDivisor l`. The sums
`polarTail l u = ∑_{j > u} 2 j polarCoef l j` enter the polar part of the gradient entry
`(2, 2)` through `polarSuffixCoef`; they are stored in `polarTailLiteral` and checked by their
recurrence in `u` (`polarTailCheck`).

For an output column the certificate combines the stored suffix columns of the data:
`gradientXi j n`, `gradientEta j n` and `gradientZeta u n` are the angular combinations of the
radial suffix sums with these numerators, `gradientOmega u n` the combination of the swirl
suffix sums with the weights `swirlWeight u l` of `cos θ · sin ((2l + 1) θ) / sin θ`.

On suffix sums `σ` of a sine series in `β`, the coefficients at `cos (2iβ)` of
`cos² β (cos β ∂_β - sin β)` and of `cos² β / sin β` are `suffixDiffForm σ i / 4` and
`suffixQuotForm σ i / 2`, and `stencilSuffix` gives the suffix sums of the polar stencil
`3 y_m + m y_(m-1) - (m + 1) y_(m+1)` from those of `y`. The integers `gradientCell00 j i`, …,
`gradientCell12 u i` are the coefficients of the nine gradient entries at the frequencies `2i`
in `β` over their common denominators (ordered by output column; the entry `(2, 1)` is `2l + 1`
times the entry `(0, 2)`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics Finset

/-- `2 (2l + 2)(2l + 3)`, twice the eigenvalue of the polar mode `l`. -/
def polarDivisor (l : ℕ) : ℕ := 2 * ((2 * l + 2) * (2 * l + 3))

/-- The least common multiple of `polarDivisor l` for `l < 150`. -/
def polarScale : ℕ := Nat.rec (motive := fun _ ↦ ℕ) 1 (fun l acc ↦ Nat.lcm acc (polarDivisor l)) 150

/-- `polarScale / polarDivisor l`. -/
def polarWeight (l : ℕ) : ℕ := polarScale / polarDivisor l

/-- The angular conversion numerator of the mode `l` at the frequency `2 j`, over `2 ^ 600`. -/
def radialCoef (l j : ℕ) : ℕ := conversionNumeratorFast 150 l j

/-- The polar conversion numerator over `polarScale * 2 ^ 600`. -/
def polarCoef (l j : ℕ) : ℕ := polarWeight l * radialCoef l j

/-- `∑_{u < j ≤ 150} 2 j polarCoef l j`. -/
def polarTail (l u : ℕ) : ℕ := ∑ j ∈ Ioc u 150, 2 * j * polarCoef l j

/-- The tails for `u ≤ 150`, row `u` holding the modes `l < 150` in slots of `1040` bits. -/
def polarTailLiteral : ℕ :=
  nat_literal% (packSlots (1040 * 150) 151 fun u ↦ packSlots 1040 150 fun l ↦ polarTail l u)

/-- The stored tails from `u` of all modes, slot `l` holding the mode `l`. -/
def polarTailRow (u : ℕ) : ℕ := slot (1040 * 150) u polarTailLiteral

/-- The stored tail of the mode `l` from `u`. -/
def polarTailStored (l u : ℕ) : ℕ := slot 1040 l (polarTailRow u)

/-- The weight of the polar mode `l` in the polar part of the gradient entry `(2, 2)` at the
frequency `2 u`, from the stored tails `row` from `u`. -/
def polarSuffixCoefOf (row l u : ℕ) : ℕ :=
  cond (Nat.beq u 0) (slot 1040 l row)
    (Nat.add (Nat.mul 2 (slot 1040 l row)) (Nat.mul (Nat.mul 2 u) (polarCoef l u)))

/-- The weight of the polar mode `l` in the polar part of the gradient entry `(2, 2)` at the
frequency `2 u`: `∑_j c'(u, j) 2 j polarCoef l j` with `c'(u, j) = [1 ≤ u ≤ j] + [u < j]`. -/
def polarSuffixCoef (l u : ℕ) : ℕ := polarSuffixCoefOf (polarTailRow u) l u

/-- The weight `[u ≤ l] + [u < l]` of `sin ((2l + 1) θ)` in the coefficient of `cos ((2u + 1) θ)`
of `cos θ · sin ((2l + 1) θ) / sin θ`. -/
def swirlWeight (u l : ℕ) : ℕ := (if u ≤ l then 1 else 0) + (if u < l then 1 else 0)

/-! ### Checks of the coefficients -/

/-- Every `polarDivisor l`, `l < 150`, divides `polarScale`. -/
def polarScaleCheck : Bool := natAll 150 fun l ↦ Nat.beq (polarScale % polarDivisor l) 0

/-- Row `u` of the stored tails satisfies the recurrence, the top row vanishes, and the
numerators of the column `u` are within their bounds. -/
def polarTailCheck (u : ℕ) : Bool :=
  let row := polarTailRow u
  let next := polarTailRow (u + 1)
  natAll 150 fun l ↦
    cond (Nat.beq u 150) (Nat.beq (slot 1040 l row) 0)
        (Nat.beq (slot 1040 l row) (Nat.add (slot 1040 l next)
          (Nat.mul (Nat.mul 2 (u + 1)) (polarCoef l (u + 1))))) &&
      Nat.blt (radialCoef l u) (2 ^ 600) && Nat.blt (polarCoef l u) (2 ^ 1029) &&
      Nat.blt (polarSuffixCoefOf row l u) (2 ^ 1030)

/-! ### Column sequences -/

/-- The radial column sequence of the output frequency `2 j`. -/
def gradientXi (j n : ℕ) : ℤ := ∑ l ∈ range 150, (radialCoef l j : ℤ) * refinedRadialSuffix l n

/-- The polar column sequence of the output frequency `2 j`. -/
def gradientEta (j n : ℕ) : ℤ := ∑ l ∈ range 150, (polarCoef l j : ℤ) * refinedRadialSuffix l n

/-- The polar column sequence of the entry `(2, 2)` at the output frequency `2 u`. -/
def gradientZeta (u n : ℕ) : ℤ :=
  ∑ l ∈ range 150, (polarSuffixCoef l u : ℤ) * refinedRadialSuffix l n

/-- The swirl column sequence of the output frequency `2 l + 1`. -/
def gradientChi (l n : ℕ) : ℤ := refinedSwirlSuffix l n

/-- The swirl column sequence of the entry `(1, 2)` at the output frequency `2 u + 1`. -/
def gradientOmega (u n : ℕ) : ℤ :=
  ∑ l ∈ range 150, (swirlWeight u l : ℤ) * refinedSwirlSuffix l n

/-! ### Cell formulas -/

/-- `-(i + 1) σ (i + 2) - 2 i σ (i + 1) + 2 σ i + 2 i σ (i - 1) + (i - 1) σ (i - 2)`, with natural
subtraction in the indices. -/
def suffixDiffForm {R : Type*} [CommRing R] (σ : ℕ → R) (i : ℕ) : R :=
  -((i : R) + 1) * σ (i + 2) - 2 * i * σ (i + 1) + 2 * σ i + 2 * i * σ (i - 1) +
    ((i : R) - 1) * σ (i - 2)

/-- `σ 0 + σ 1` at `i = 0`, `σ (i - 1) + 2 σ i + σ (i + 1)` otherwise. -/
def suffixQuotForm {R : Type*} [CommRing R] (σ : ℕ → R) (i : ℕ) : R :=
  if i = 0 then σ 0 + σ 1 else σ (i - 1) + 2 * σ i + σ (i + 1)

/-- The entry `(0, 0)` at `(2i, 2j)`, over `88 · 2 ^ 736`. -/
def gradientCell00 (j i : ℕ) : ℤ := suffixDiffForm (gradientXi j) i

/-- The entry `(1, 0)` at `(2i, 2j)`, up to sign, over `88 · polarScale · 2 ^ 736`. -/
def gradientCell10 (j i : ℕ) : ℤ := 2 * j * suffixDiffForm (stencilSuffix (gradientEta j)) i

/-- The entry `(0, 1)` at `(2i, 2j)`, up to sign, over `44 · polarScale · 2 ^ 736`. -/
def gradientCell01 (j i : ℕ) : ℤ :=
  2 * j * suffixQuotForm (fun n ↦ polarScale * gradientXi j n - stencilSuffix (gradientEta j) n) i

/-- The entry `(1, 1)` at `(2i, 2j)`, over `44 · polarScale · 2 ^ 736`. -/
def gradientCell11 (j i : ℕ) : ℤ :=
  suffixQuotForm
    (fun n ↦ polarScale * gradientXi j n - 4 * j ^ 2 * stencilSuffix (gradientEta j) n) i

/-- The entry `(2, 2)` at `(2i, 2u)`, over `44 · polarScale · 2 ^ 736`. -/
def gradientCell22 (u i : ℕ) : ℤ :=
  suffixQuotForm (fun n ↦ polarScale * gradientXi u n - stencilSuffix (gradientZeta u) n) i

/-- The entry `(2, 0)` at `(2i, 2l + 1)`, over `88 · 2 ^ 136`. -/
def gradientCell20 (l i : ℕ) : ℤ := suffixDiffForm (gradientChi l) i

/-- The entry `(0, 2)` at `(2i, 2l + 1)`, up to sign, over `44 · 2 ^ 136`. -/
def gradientCell02 (l i : ℕ) : ℤ := suffixQuotForm (gradientChi l) i

/-- The entry `(1, 2)` at `(2i, 2u + 1)`, up to sign, over `44 · 2 ^ 136`. -/
def gradientCell12 (u i : ℕ) : ℤ := suffixQuotForm (gradientOmega u) i

end NavierStokes.SpectralProfile
