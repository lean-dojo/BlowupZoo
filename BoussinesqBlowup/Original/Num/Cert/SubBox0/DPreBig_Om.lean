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
# Perturbation boxes of the Big pre-crossing certificates

The perturbation boxes of the Big dressed pre-crossing tubes, phase A for `η`, `Λ`, `ε₁` and phase B
for `η`, `Λ`, `ε₁`, `ε₂`, `ε₃`, with kernel checks (`omPOKA`, `omPOKB`) that they contain the Big
box `|εᵢ| ≤ 0.0015`, `|η| ≤ 0.002`. They are the same for all eight cells.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The perturbation boxes of the Big pre-crossing certificates, phase A and phase B, the same
for all eight sub-boxes. -/
@[expose]
def dpreB_OmA : Array FixedInterval := #[⟨(-2305843009213695), 2305843009213695⟩, ⟨0, 0⟩, ⟨(-1729382256910272), 1729382256910272⟩]
/-- Perturbation box of Big phase B for `η`, `Λ`, `ε₁`, `ε₂`, `ε₃`, shared by all cells. -/
@[expose]
def dpreB_OmB : Array FixedInterval := #[⟨(-2305843009213695), 2305843009213695⟩, ⟨0, 0⟩, ⟨(-1729382256910272), 1729382256910272⟩, ⟨(-1729382256910272), 1729382256910272⟩, ⟨(-1729382256910272), 1729382256910272⟩]
/-- `omPOKA`: the box `dpreB_OmA` contains the Big box `|εᵢ| ≤ 0.0015`, `|η| ≤ 0.002`. -/
theorem dpreB_OmA_ok : omPOKA dpreB_OmA (0.0015 : ℚ) (0 : ℚ) (0.002 : ℚ) = true := by decide +kernel
/-- `omPOKB`: the box `dpreB_OmB` contains the Big box `|εᵢ| ≤ 0.0015`, `|η| ≤ 0.002`. -/
theorem dpreB_OmB_ok : omPOKB dpreB_OmB (0.0015 : ℚ) (0.0015 : ℚ) (0.0015 : ℚ) (0 : ℚ) (0.002 : ℚ) = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
