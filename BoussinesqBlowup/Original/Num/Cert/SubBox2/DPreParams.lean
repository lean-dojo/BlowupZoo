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
# Dressed cell 2, range

The range `ψ₀ c₀ ∈ [2/800, 3/800]` of dressed cell 2, shared by its Big, Small and realized
pre-crossing certificates.
-/

public section

namespace BoussinesqBlowup.Num.Cert.SubBox2

/-- Lower end of the range `ψ₀ c₀ ∈ [2/800, 3/800]` of dressed cell 2. -/
@[expose] def sbClo : ℤ := 2882303761517117
/-- Upper end of the range `ψ₀ c₀ ∈ [2/800, 3/800]` of dressed cell 2. -/
@[expose] def sbChi : ℤ := 4323455642275677

end BoussinesqBlowup.Num.Cert.SubBox2
