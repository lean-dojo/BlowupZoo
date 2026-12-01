/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualMoments

/-!
# The stored moment kernels of the residual pairings

The stored packed kernels are the kernels they copy, and each kernel sums to less than `2^40`
(the bound of the applied rows).
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The stored residual moment row is the 168-bit packing of the 1,203 off-center moment
coefficients for a 602-coefficient row. -/
theorem momentRowR_eq : momentRowR = momentRow 168 602 := by decide +kernel

/-- The stored even residual moment row is the 168-bit packing of the 1,201 off-center moment
coefficients for a 601-coefficient row. -/
theorem momentRowE_eq : momentRowE = momentRow 168 601 := by decide +kernel

/-- The stored pressure moment row is the 168-bit packing of the 599 off-center moment coefficients
for a 300-coefficient row. -/
theorem momentRowP_eq : momentRowP = momentRow 168 300 := by decide +kernel

/-- Each of the three nonnegative off-center moment kernels has total weight strictly below `2^40`,
over lengths 1,203, 1,201 and 599. This controls convolution amplification separately from the
central moment. -/
theorem momentEntry_sums : ((List.range 1203).map (momentEntry 602)).sum < 2 ^ 40 ∧
    ((List.range 1201).map (momentEntry 601)).sum < 2 ^ 40 ∧
    ((List.range 599).map (momentEntry 300)).sum < 2 ^ 40 := by decide +kernel

end NavierStokes.Nonuniqueness.Determinant
