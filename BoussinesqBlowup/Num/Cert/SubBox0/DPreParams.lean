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
# Dressed cell 0, range

The range `ψ₀ c₀ ∈ [0, 1/800]` of dressed cell 0, shared by its Big, Small and realized pre-crossing
certificates.
-/

public section

namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- Lower end of the range `ψ₀ c₀ ∈ [0, 1/800]` of dressed cell 0. -/
@[expose] def sbClo : ℤ := 0
/-- Upper end of the range `ψ₀ c₀ ∈ [0, 1/800]` of dressed cell 0. -/
@[expose] def sbChi : ℤ := 1441151880758559

end BoussinesqBlowup.Num.Cert.SubBox0
