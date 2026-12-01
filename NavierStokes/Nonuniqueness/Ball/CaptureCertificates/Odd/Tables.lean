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
# Per-mode tables of the odd capture certificates

For every odd mode `a`: the scaling exponent `p_a` of `σ_a = 2 ^ (0 - p_a)`, the frame scale
numerator `r_a` of `ρ̂_a = r_a / 2 ^ 62`, the multiplier `m_a = r_a 2 ^ (15 - p_a)`, the
diagonal mass shift `dg_a`, the squared-norm bounds, the K₆ weights and the energy
weights of the residual certificate, read from `Data/CaptureCertificates/odd-tables.hex`.

In the notation for `σ_a`, exponent differences are taken in `ℤ`: `σ_a = 2^0 / 2^{p_a}` in `ℝ`.
The multiplier exponent `15 - p_a` uses natural subtraction; checked modes have `p_a ≤ 15`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The rows `p`, `r`, `dg`, `M_lo`, `M_hi`, `g`, `el`, `eh` of the per-mode tables, in slots
of `80` bits (`Data/CaptureCertificates/odd-tables.hex`). -/
def oddCapTab : Binary64WordTree 8 :=
  hex_rows% 80 1260 (include_str "../../Data/CaptureCertificates/odd-tables.hex")

/-- Entry `a` of the scaling exponents `p_a` (`σ_a = 2 ^ (q - p_a)`).
Here `q = 0` and `q - p_a` is an integer difference; equivalently, `σ_a = 2^0 / 2^{p_a}`. -/
def oddCapP (a : ℕ) : ℕ := Nat.sub (slot 80 a (oddCapTab.getNat 0)) (slotBias 80)

/-- Entry `a` of the frame scale numerators `r_a` (`ρ̂_a = r_a / 2 ^ 62`). -/
def oddCapR (a : ℕ) : ℕ := Nat.sub (slot 80 a (oddCapTab.getNat 1)) (slotBias 80)

/-- Entry `a` of the diagonal mass shifts `dg_a ≈ 2 ^ 40 δ_Q σ_a² M_aa`. -/
def oddCapDg (a : ℕ) : ℕ := Nat.sub (slot 80 a (oddCapTab.getNat 2)) (slotBias 80)

/-- Entry `a` of the lower squared-norm bounds (grid `2 ^ (-40)`). -/
def oddCapMlo (a : ℕ) : ℕ := Nat.sub (slot 80 a (oddCapTab.getNat 3)) (slotBias 80)

/-- Entry `a` of the upper squared-norm bounds (grid `2 ^ (-40)`). -/
def oddCapMhi (a : ℕ) : ℕ := Nat.sub (slot 80 a (oddCapTab.getNat 4)) (slotBias 80)

/-- Entry `a` of the K₆ weights `g_a ≤ 2 ^ 72 K₆ σ_a² e_a`. -/
def oddCapG (a : ℕ) : ℕ := Nat.sub (slot 80 a (oddCapTab.getNat 5)) (slotBias 80)

/-- Entry `a` of the lower energy weights `el_a ≤ 2 ^ 40 σ_a² e_a`. -/
def oddCapEl (a : ℕ) : ℕ := Nat.sub (slot 80 a (oddCapTab.getNat 6)) (slotBias 80)

/-- Entry `a` of the energy weights `eh_a ≈ 2 ^ 40 σ_a² e_a`. -/
def oddCapEh (a : ℕ) : ℕ := Nat.sub (slot 80 a (oddCapTab.getNat 7)) (slotBias 80)

/-- The multipliers `m_a = r_a 2 ^ (15 - p_a)` in slots of `79` bits. -/
def oddCapMTab : ℕ := computed_nat% (packSlots 79 1260 fun a ↦ oddCapR a * 2 ^ (15 - oddCapP a))

/-- The computed multiplier literal equals the packing of `1260` values
`r_a * 2^(15 - p_a)`, with `79` bits between entries and subtraction in `ℕ`. -/
theorem oddCapMTab_eq :
    oddCapMTab = packSlots 79 1260 (fun a ↦ oddCapR a * 2 ^ (15 - oddCapP a)) := by
  cega [fast]

/-- The diagonal mass shifts in slots of `36` bits. -/
def oddCapDgTab : ℕ := computed_nat% (packSlots 36 1260 oddCapDg)

/-- The computed diagonal-shift literal equals the packing of the `1260` numerators
`oddCapDg a`, with `36` bits between consecutive entries. -/
theorem oddCapDgTab_eq : oddCapDgTab = packSlots 36 1260 oddCapDg := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
