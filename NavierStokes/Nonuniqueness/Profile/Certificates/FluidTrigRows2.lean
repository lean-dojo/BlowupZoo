/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationAngles
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.FluidCompensationAngles -- shake: keep

/-!
# Trigonometric rows 202 to 302 of the gradient certificate

The stored rows of the cosines and sines of the angular nodes are their definitions
(`fluidTrigRowsCheck`), checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Cosine rows `202 ≤ k < 303` and sine rows `202 ≤ k < 302` equal
their packed definitions. Each has `2051` biased `128`-bit slots at scale `2^48`, selecting
rotation index `k (κ - 1) mod 8192` at angular node `(κ - 1) π / 4096`. The sine equality
is omitted at `k = 302`; the binder is relative to frequency `202`. -/
theorem fluidTrigRowsCheck_range2 : ∀ k : Fin 101,
    fluidTrigRowsCheck (202 + k.val) = true := by
  cega [fast, batch := 8]

end NavierStokes.SpectralProfile
