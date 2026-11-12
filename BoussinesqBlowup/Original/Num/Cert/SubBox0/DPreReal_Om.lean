/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.PreCrossingP

/-!
# Perturbation boxes of the realized pre-crossing certificates

The perturbation boxes of the realized dressed pre-crossing tubes, phase A for `η`, `Λ`, `ε₁` and
phase B for `η`, `Λ`, `ε₁`, `ε₂`, `ε₃`, with kernel checks (`omPOKA`, `omPOKB`) that they contain
the realized box `|εᵢ| ≤ 0.0015`, `|Λ| ≤ 0.00032`, `|η| ≤ 10⁻¹⁰`. They are the same for all eight
cells.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The perturbation boxes of the realized pre-crossing certificates, phase A and phase B, the same
for all eight sub-boxes. -/
@[expose]
def dpreR_OmA : Array FixedInterval := #[⟨(-115292152), 115292152⟩, ⟨(-368934881474193), 368934881474193⟩, ⟨(-1729382256910272), 1729382256910272⟩]
/-- Perturbation box of realized phase B for `η`, `Λ`, `ε₁`, `ε₂`, `ε₃`, shared by all cells. -/
@[expose]
def dpreR_OmB : Array FixedInterval := #[⟨(-115292152), 115292152⟩, ⟨(-368934881474193), 368934881474193⟩, ⟨(-1729382256910272), 1729382256910272⟩, ⟨(-1729382256910272), 1729382256910272⟩, ⟨(-1729382256910272), 1729382256910272⟩]
/-- `omPOKA`: `dpreR_OmA` contains the realized perturbation bounds. -/
theorem dpreR_OmA_ok : omPOKA dpreR_OmA (0.0015 : ℚ) (0.00032 : ℚ) (1/10000000000 : ℚ) = true := by decide +kernel
/-- `omPOKB`: `dpreR_OmB` contains the realized perturbation bounds. -/
theorem dpreR_OmB_ok : omPOKB dpreR_OmB (0.0015 : ℚ) (0.0015 : ℚ) (0.0015 : ℚ) (0.00032 : ℚ) (1/10000000000 : ℚ) = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
