/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.NatLiteralPrivate
public import Mathlib.Data.Nat.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Positivity.Finset

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
import NavierStokes.Nonuniqueness.Profile.TrigTableLiteral1806 -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.TrigTableLiteral1806 -- shake: keep

/-!
# The trigonometric table of the residual kernel

A copy of `trigTableLiteral1806` (the cosines and sines of `jπ/3612` at `2^62`) in a module whose
consumers need no other import. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored trigonometric table of the nodes. -/
def resTrigLit : ℕ :=
  nat_literal_priv% NavierStokes.SpectralProfile.trigTableLiteral1806

end NavierStokes.Nonuniqueness.Determinant
