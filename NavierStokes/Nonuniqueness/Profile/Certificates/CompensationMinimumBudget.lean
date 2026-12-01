/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCheck
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCheck -- shake: keep

/-!
# The budget of every block of the compensation lower bound

Every block of the table passes `compensationMinimumBudgetCheck`: its exponents are at most `5`,
its band is marked when it needs odd radial nodes, and the vertex threshold, the value error and
the Frobenius norm of the cell remainders add up to at most `1 / 5000`. Checked with
`cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- All `64 × 64` blocks have cover exponents at most `5`, and a band is marked for odd
radial nodes whenever a block uses radial exponent `5`. The margin `R` from
`compensationMinimumMargin` is positive and bounds the six scaled cell errors by
`5000^2 * ∑ e, w_e E_e^2 ≤ R^2`, with weights `1, 2, 2, 1, 2, 1` and error units `2^-73`.
The flattened block index is `b = 64 p + q`, with `p, q < 64`. -/
theorem compensationMinimumBudgetCheck_all : ∀ b : Fin 4096,
    compensationMinimumBudgetCheck (b.val / 64) (b.val % 64) = true := by
  cega [fast, batch := 256]

end NavierStokes.SpectralProfile
