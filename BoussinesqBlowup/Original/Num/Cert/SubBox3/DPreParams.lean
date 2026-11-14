/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Data.Int.Notation
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Dressed cell 3, range

The range `ψ₀ c₀ ∈ [3/800, 4/800]` of dressed cell 3, shared by its Big, Small and realized
pre-crossing certificates.
-/

public section

namespace BoussinesqBlowup.Num.Cert.SubBox3

/-- Lower end of the range `ψ₀ c₀ ∈ [3/800, 4/800]` of dressed cell 3. -/
@[expose] def sbClo : ℤ := 4323455642275676
/-- Upper end of the range `ψ₀ c₀ ∈ [3/800, 4/800]` of dressed cell 3. -/
@[expose] def sbChi : ℤ := 5764607523034235

end BoussinesqBlowup.Num.Cert.SubBox3
