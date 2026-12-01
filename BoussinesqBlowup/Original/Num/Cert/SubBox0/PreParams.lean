/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.PreCrossingCert

/-!
# Sub-box SB0, pre-crossing parameters

The boxes of the undressed pre-crossing certificate of sub-box SB0, `ψ₀ c₀ ∈ [0, 1/800]`: the range
of `ψ₀ c₀`, the start boxes of phases A and B, and the crossing bracket `[preSLo, preSHi]`.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

private local instance : DecidableEq FixedInterval := fun I J ↦
  decidable_of_iff (I.lo = J.lo ∧ I.hi = J.hi)
    (by cases I; cases J; simp only [FixedInterval.mk.injEq])

/-- The parameter box `ψ₀² ∈ [0, 1/10000]` of every pre-crossing certificate, undressed and dressed,
in all eight sub-boxes. -/
@[expose] def preP : Array FixedInterval := #[⟨0, 115292150460685⟩]
/-- Lower end of the range `ψ₀ c₀ ∈ [0, 1/800]` of SB0 (scale `2^-60`). -/
@[expose] def preClo : ℤ := 0
/-- Upper end of the range `ψ₀ c₀ ∈ [0, 1/800]` of SB0 (scale `2^-60`). -/
@[expose] def preChi0 : ℤ := 1441151880758559
/-- Start box of phase A at `u = 0`: `C = ψ₀ c₀` in the range of SB0, `Φ = 0`. -/
@[expose] def preInitA : Array FixedInterval := #[⟨0, 1441151880758559⟩, ⟨0, 0⟩]
/-- Phase B start box at `u = 1/2`: about `C ∈ [0.004778, 0.006034]`, `r ∈ [0, 0.0732]`. -/
@[expose]
def preInitB : Array FixedInterval := #[⟨5508936111721704, 6956578657772907⟩, ⟨65562390484724261, 65567699971196721⟩, ⟨0, 84393854137221199⟩]
/-- Lower end of the crossing bracket of SB0, so `s_v ≥ 1.906509`. -/
@[expose] def preSLo : ℤ := 2198055685319557120
/-- Upper end of the crossing bracket of SB0, so `s_v ≤ 1.907459`. -/
@[expose] def preSHi : ℤ := 2199149699389194240

/-- `preP` is `[0, 1/10000]`, its upper end being `(DI.const (1 / 10000)).hi`. -/
theorem preP_eq : preP = #[⟨0, (FixedInterval.const (1 / 10000)).hi⟩] := by
  decide +kernel

/-- `preInitA` is the box `[preClo, preChi0] × {0}` that `PreCert.Valid` asks for. -/
theorem preInitA_eq₂ : preInitA = #[⟨preClo, preChi0⟩, ⟨0, 0⟩] := by rfl

end BoussinesqBlowup.Num.Cert.SubBox0
