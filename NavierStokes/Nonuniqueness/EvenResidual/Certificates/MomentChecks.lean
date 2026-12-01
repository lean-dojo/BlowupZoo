/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Moments
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The stored moment kernels of the even pairings

The stored packed kernels at `2^56` are the kernels they copy (`evMomentRowR_eq`,
`evMomentRowE_eq`, `evMomentRowP_eq`), and each kernel sums to less than `2^56`, the bound of the
applied rows (`evMomentEntry_sums`).
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset

/-- The stored swirl moment row is exactly the 192-bit packing of the centered moment kernel for 602
coefficients, hence 1203 kernel entries. -/
theorem evMomentRowR_eq : evMomentRowR = evMomentRow 192 602 := by decide +kernel

/-- The stored radial/polar moment row is exactly the 192-bit packing of the centered moment kernel
for 601 coefficients, hence 1201 entries. -/
theorem evMomentRowE_eq : evMomentRowE = evMomentRow 192 601 := by decide +kernel

/-- The stored pressure moment row is exactly the 192-bit packing of the centered moment kernel for
301 coefficients, hence 601 entries. -/
theorem evMomentRowP_eq : evMomentRowP = evMomentRow 192 301 := by decide +kernel

/-- For all three row lengths 602, 601 and 301, the entire stored off-center moment kernel sums to
strictly less than `2^56`, the bound needed for carry-free application. -/
theorem evMomentEntry_sums : ∑ s ∈ range (2 * 602 - 1), evMomentEntry 602 s < 2 ^ 56 ∧
    ∑ s ∈ range (2 * 601 - 1), evMomentEntry 601 s < 2 ^ 56 ∧
    ∑ s ∈ range (2 * 301 - 1), evMomentEntry 301 s < 2 ^ 56 := by decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
