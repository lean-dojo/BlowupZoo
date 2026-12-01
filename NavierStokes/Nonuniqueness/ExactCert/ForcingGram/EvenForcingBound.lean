/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.Final
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.EigenNear
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Final
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Rows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupBound
import FloatLib.Tactic.Interval

/-!
# (4.83) for the November data

## Motivation

(4.83) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) bounds the map
`f ↦ ∑_j c_j(f) F_j^U` of (4.57): `Θ_F^U ≤ 0.0638`. The certificate of this family proves it
from two statements about the stored eigenfunction: its mass is at least `0.999`, and its
stored rows are near its coefficients (`even_forcing_le_of_mass_of_near`). Do the two statements
hold?

## The idea

Yes, both by the certificate of (4.66). Its 2009 row checks give
`4π 22³ · eigenMassBound ≤ ∫ |v_raw|²` (`le_integral_inner_rawVelocity_of_rowChecks`), the
kernel has compared `eigenMassBound` with `7473 · 10⁻⁹` (`le_eigenMassBound`), and
`4π · 22³ · 7473 · 10⁻⁹` is about `0.99994`, above `0.999`. The stored rows are near the
coefficients by `eigenRowsNear`.

## Main results

* `forcingMass_le_integral` (one example): the mass of the raw eigenfunction of the November
  data is at least `forcingMassQ = 0.999`.
* `even_forcing_le` (one example, the November data): (4.83), with no hypothesis.

## Relations

`even_forcing_le_of_mass_of_near`, `forcingMassQ` (`ExactCert/ForcingGram/Final.lean`,
`Bound.lean`); `eigenRowsNear` (`ExactCert/ForcingGram/EigenNear.lean`);
`EigenResidual.le_integral_inner_rawVelocity_of_rowChecks`
(`ExactCert/EigenResidual/Final.lean`), `EigenResidual.eigenRows_check`
(`ExactCert/EigenResidual/Rows.lean`), `EigenResidual.le_eigenMassBound`
(`ExactCert/EigenResidual/SupBound.lean`); `rawEigenfunction_scale`
(`Exact/Candidates/Normalization.lean`): the scale of the raw eigenfunction is `22`.
`November.NumericalBounds.of_remaining` (`Exact/Candidates/CertifiedBounds.lean`) takes
`even_forcing_le` for its field of (4.83). The odd family has a second lower bound of the same mass,
`0.999998`, from its own rows (`OddFields.le_integral_inner_rawEigenfunction`,
`ExactCert/OddFields/CrossFinal.lean`); this module does not import that family.

## What stays open

Nothing for (4.83). This module imports the row checks of (4.66) and the node tests of (4.68)
through `EigenResidual.Rows` and `EigenResidual.SupBound`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open PDE.Analysis CAS.Numerics CAS.Analysis Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.Laurent NavierStokes.SpectralProfile MeasureTheory
open NavierStokes.Nonuniqueness.Exact.EigenResidual
open scoped RealInnerProductSpace

/-- **The mass of the raw eigenfunction of the November data is at least `0.999`**: the row
checks of the certificate of (4.66) give `4π 22³ · eigenMassBound`, which is at least
`4π · 22³ · 7473 · 10⁻⁹ > 0.9999`. -/
theorem forcingMass_le_integral :
    (forcingMassQ : ℝ) ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫ := by
  refine le_trans ?_ (le_integral_inner_rawVelocity_of_rowChecks eigenRows_check)
  rw [rawEigenfunction_scale]
  -- the same inequality with the decimal lower bound of `eigenMassBound`, between numbers and `π`
  have hnum : ((forcingMassQ : ℚ) : ℝ) ≤ 4 * Real.pi * (22 : ℝ) ^ 3 * (7473 / 10 ^ 9) := by
    unfold forcingMassQ
    push_cast
    interval
  exact hnum.trans (mul_le_mul_of_nonneg_left le_eigenMassBound (by positivity))

/-- **(4.83), p. 43, for the November data**: `Θ_F^U ≤ 0.0638`, that is
`‖∑_j c_j(f) F_j^U‖_{L²} ≤ 0.0638 ‖f‖_{L²}` for every `f ∈ L²(ℝ³)`, with no hypothesis. It
bounds the forcing term of the eigenpair map in Proposition 2. The proof applies
`even_forcing_le_of_mass_of_near` to the mass of the raw eigenfunction from the certificate of
(4.66) and to `eigenRowsNear`. -/
theorem even_forcing_le : EvenForcingLe :=
  even_forcing_le_of_mass_of_near forcingMass_le_integral eigenRowsNear

end NavierStokes.Nonuniqueness.Exact.November
