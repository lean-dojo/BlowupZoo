/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Candidate

/-!
# Decaying finite-rank fields from rational arrays

The polar overwrite of boundary index three is the `00` stencil scaled by the negative inverse even
spherical eigenvalue; over any field of coefficients it is `evenPolarOverwrite`. A field with
rational arrays (`DecayingCoefficients.ofRational`) stores the cast of the rational overwrite of its
radial array as its polar array.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open NavierStokes.SpectralProfile (lowerRadialIndex)

variable {M L : ℕ}

section Fields

variable {R : Type} [Field R]

/-- One column of the `00` stencil over any field: `3/2` on the diagonal, `(2m+3)/4` below it
and `-(2m+1)/4` above it, the last omitted in the first column. -/
def evenDivergenceColumnOf (m : Fin M) : Fin (M + 1) → R :=
  (3 / 2 : R) • Pi.single m.castSucc 1 + ((2 * (m : R) + 3) / 4) • Pi.single m.succ 1 -
    (if (m : ℕ) = 0 then 0 else (2 * (m : R) + 1) / 4) • Pi.single (lowerRadialIndex m) 1

/-- The polar overwrite `-((2l+2)(2l+3))⁻¹ D a(·, l)` of boundary index three over any field,
with `D` the `00` stencil. -/
def evenPolarOverwrite (a : Fin M → Fin L → R) (m : Fin (M + 1)) (l : Fin L) : R :=
  -((2 * ((l : ℕ) : R) + 2) * (2 * ((l : ℕ) : R) + 3))⁻¹ *
    (∑ k, a k l • evenDivergenceColumnOf k) m

end Fields

namespace DecayingCoefficients

/-- The field of rational arrays with a rational scale; its stored polar array is the cast of
the rational overwrite of the radial array. -/
def ofRational (scale : ℚ) (radial swirl pressure : Fin M → Fin L → ℚ) :
    DecayingCoefficients M L where
  scale := scale
  radial m l := radial m l
  storedPolar m l := (evenPolarOverwrite radial m l : ℚ)
  swirl m l := swirl m l
  pressure m l := pressure m l

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
