/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationCheck
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.FluidCompensationCheck -- shake: keep

/-!
# The budgets of the outer blocks of the fluid compensation inequality

Every outer block passes `fluidOuterBudgetCheck`: its exponents, and the threshold, the
value error and the Frobenius norm of the cell remainders add up to at most
`199 / 1000`. Checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- All `22 × 64` outer blocks have radial exponents `a ≤ A ≤ 3`,
angular exponent `c ≤ 5`, and a band-constant `A`. Their margin
`R = 199 * 2^73 - 1000 (τ * 2^49 + 3 ε)` is positive and satisfies
`10^6 * ∑ e, w_e E_e^2 ≤ R^2`, with weights `1, 2, 2, 1, 2, 1`, error units `2^-73`, and
`ε = 16 * 2^45`. The flattened block index is `b = 64 p + q`. -/
theorem fluidOuterBudgetCheck_all : ∀ b : Fin 1408,
    fluidOuterBudgetCheck (b.val / 64) (b.val % 64) = true := by
  cega [fast, batch := 256]

end NavierStokes.SpectralProfile
