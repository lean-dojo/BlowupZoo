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
# The stored angles of the gradient certificate

The stored cosines and sines of `k π / 4096` are the rounded powers of the rotation by
`π / 4096` (`fluidThetaCheck`), checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The stored cosine and sine arrays equal the `8192` rounded rotation powers from
`fluidThetaBase`, computed at scale `2^48` with bias `2^50` in `52`-bit slots. The base
approximates rotation by `π / 4096`; the `Fin 1` binder carries no table index. -/
theorem fluidThetaCheck_eq_true : ∀ _b : Fin 1, fluidThetaCheck = true := by
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
