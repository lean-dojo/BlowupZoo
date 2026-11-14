/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Num.PreCrossingCert

/-!
# Cell 0, pre-crossing parameters

The parameter box `preP` of the dressed pre-crossing certificates of the cell `ψ₀ c₀ ∈ [0, 1/800]`:
`ψ₀² ∈ [0, 1/10000]`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

private local instance : DecidableEq FixedInterval := fun I J ↦
  decidable_of_iff (I.lo = J.lo ∧ I.hi = J.hi)
    (by cases I; cases J; simp only [FixedInterval.mk.injEq])

/-- The parameter box `ψ₀² ∈ [0, 1/10000]` of every dressed pre-crossing certificate. -/
@[expose] def preP : Array FixedInterval := #[⟨0, 115292150460685⟩]

/-- `preP` is `[0, 1/10000]`, its upper end being `(DI.const (1 / 10000)).hi`. -/
theorem preP_eq : preP = #[⟨0, (FixedInterval.const (1 / 10000)).hi⟩] := by
  decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
