/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.PackedSlots
public import CAS.Numerics.Binary64
public import CAS.Numerics.Tactic
public meta import CAS.Numerics.PackedSlots
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Per-mode tables of the even capture certificates

For every even mode `a`: the scaling exponent `p_a` of `σ_a = 2 ^ (3 - p_a)`, the frame scale
numerator `r_a` of `ρ̂_a = r_a / 2 ^ 62`, the multiplier `m_a = r_a 2 ^ (17 - p_a)`, the
diagonal mass shift `dg_a`, the squared-norm bounds, the K₆ weights and the energy
weights of the residual certificate, read from `Data/CaptureCertificates/even-tables.hex`.

In the notation for `σ_a`, exponent differences are taken in `ℤ`: `σ_a = 2^3 / 2^{p_a}` in `ℝ`.
The multiplier exponent `17 - p_a` uses natural subtraction; checked modes have `p_a ≤ 17`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The rows `p`, `r`, `dg`, `M_lo`, `M_hi`, `g`, `el`, `eh` of the per-mode tables, in slots
of `80` bits (`Data/CaptureCertificates/even-tables.hex`). -/
def evenCapTab : Binary64WordTree 8 :=
  hex_rows% 80 1257 (include_str "../../Data/CaptureCertificates/even-tables.hex")

/-- Entry `a` of the scaling exponents `p_a` (`σ_a = 2 ^ (q - p_a)`).
Here `q = 3` and `q - p_a` is an integer difference; equivalently, `σ_a = 2^3 / 2^{p_a}`. -/
def evenCapP (a : ℕ) : ℕ := Nat.sub (slot 80 a (evenCapTab.getNat 0)) (slotBias 80)

/-- Entry `a` of the frame scale numerators `r_a` (`ρ̂_a = r_a / 2 ^ 62`). -/
def evenCapR (a : ℕ) : ℕ := Nat.sub (slot 80 a (evenCapTab.getNat 1)) (slotBias 80)

/-- Entry `a` of the diagonal mass shifts `dg_a ≈ 2 ^ 40 δ_Q σ_a² M_aa`. -/
def evenCapDg (a : ℕ) : ℕ := Nat.sub (slot 80 a (evenCapTab.getNat 2)) (slotBias 80)

/-- Entry `a` of the lower squared-norm bounds (grid `2 ^ (-40)`). -/
def evenCapMlo (a : ℕ) : ℕ := Nat.sub (slot 80 a (evenCapTab.getNat 3)) (slotBias 80)

/-- Entry `a` of the upper squared-norm bounds (grid `2 ^ (-40)`). -/
def evenCapMhi (a : ℕ) : ℕ := Nat.sub (slot 80 a (evenCapTab.getNat 4)) (slotBias 80)

/-- Entry `a` of the K₆ weights `g_a ≤ 2 ^ 72 K₆ σ_a² e_a`. -/
def evenCapG (a : ℕ) : ℕ := Nat.sub (slot 80 a (evenCapTab.getNat 5)) (slotBias 80)

/-- Entry `a` of the lower energy weights `el_a ≤ 2 ^ 40 σ_a² e_a`. -/
def evenCapEl (a : ℕ) : ℕ := Nat.sub (slot 80 a (evenCapTab.getNat 6)) (slotBias 80)

/-- Entry `a` of the energy weights `eh_a ≈ 2 ^ 40 σ_a² e_a`. -/
def evenCapEh (a : ℕ) : ℕ := Nat.sub (slot 80 a (evenCapTab.getNat 7)) (slotBias 80)

/-- The multipliers `m_a = r_a 2 ^ (17 - p_a)` in slots of `82` bits. -/
def evenCapMTab : ℕ := computed_nat% (packSlots 82 1257 fun a ↦ evenCapR a * 2 ^ (17 - evenCapP a))

/-- The computed multiplier literal equals the packing of `1257` values
`r_a * 2^(17 - p_a)`, with `82` bits between entries and subtraction in `ℕ`. -/
theorem evenCapMTab_eq :
    evenCapMTab = packSlots 82 1257 (fun a ↦ evenCapR a * 2 ^ (17 - evenCapP a)) := by
  cega [fast]

/-- The diagonal mass shifts in slots of `36` bits. -/
def evenCapDgTab : ℕ := computed_nat% (packSlots 36 1257 evenCapDg)

/-- The computed diagonal-shift literal equals the packing of the `1257` numerators
`evenCapDg a`, with `36` bits between consecutive entries. -/
theorem evenCapDgTab_eq : evenCapDgTab = packSlots 36 1257 evenCapDg := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
