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
# Perturbation boxes of the Small pre-crossing certificates

The perturbation boxes of the Small dressed pre-crossing tubes, phase A for `η`, `Λ`, `ε₁` and phase
B for `η`, `Λ`, `ε₁`, `ε₂`, `ε₃`, with kernel checks (`omPOKA`, `omPOKB`) that they contain the
Small box `|εᵢ| ≤ 0.0008`, `|η| ≤ 0.0002`. They are the same for all eight cells.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The perturbation boxes of the Small pre-crossing certificates, phase A and phase B, the same
for all eight sub-boxes. -/
@[expose]
def dpreS_OmA : Array FixedInterval := #[⟨(-230584300921371), 230584300921371⟩, ⟨0, 0⟩, ⟨(-922337203685479), 922337203685479⟩]
/-- Perturbation box of Small phase B for `η`, `Λ`, `ε₁`, `ε₂`, `ε₃`, shared by all cells. -/
@[expose]
def dpreS_OmB : Array FixedInterval := #[⟨(-230584300921371), 230584300921371⟩, ⟨0, 0⟩, ⟨(-922337203685479), 922337203685479⟩, ⟨(-922337203685479), 922337203685479⟩, ⟨(-922337203685479), 922337203685479⟩]
/-- `omPOKA`: the box `dpreS_OmA` contains the Small box `|εᵢ| ≤ 0.0008`, `|η| ≤ 0.0002`. -/
theorem dpreS_OmA_ok : omPOKA dpreS_OmA (0.0008 : ℚ) (0 : ℚ) (0.0002 : ℚ) = true := by decide +kernel
/-- `omPOKB`: the box `dpreS_OmB` contains the Small box `|εᵢ| ≤ 0.0008`, `|η| ≤ 0.0002`. -/
theorem dpreS_OmB_ok : omPOKB dpreS_OmB (0.0008 : ℚ) (0.0008 : ℚ) (0.0008 : ℚ) (0 : ℚ) (0.0002 : ℚ) = true := by decide +kernel

end BoussinesqBlowup.Num.Cert.SubBox0
