/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
import AffineCore.Statement.External
import AffineCore.Proofs.External.Blowup

/-!
# The affine-core Boussinesq blowup

Solution side of the comparator pair. The challenge file (Challenge.lean, Mathlib only) states
`AffineCore.External.ForcedBoussinesqBlowup`; this file proves it from the library: the internal
form `AffineCore.StaircaseBlowupStatement` (Theorem 1 with its staircase record) is proved by the
assembly of
the named parts, the neutral form `AffineCore.BlowupStatement` follows by forgetting the
staircase, and `AffineCore.External.ForcedBoussinesqBlowup` is the same proposition written over the
statement file's own copies of the kernel, the potential, the Biot–Savart velocity and the datum
(module AffineCore.Proofs.R01.Theorem1).
-/

/-- Finite-time gradient blow-up with bounded temperature for the forced planar Boussinesq system
(the affine-cored stratified layers construction): the neutral form of Theorem 1. -/
theorem forced_boussinesq_affine_core_blowup : AffineCore.External.ForcedBoussinesqBlowup :=
  AffineCore.External.ForcedBoussinesqBlowup.proof
