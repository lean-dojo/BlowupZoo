/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualTrig
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiteral1806

/-!
# The trigonometric table of the residual kernel is the stored table

Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored residual trigonometric table equals `trigTableLiteral1806`, the packed sine and
cosine table for nodes `jπ/3612` at scale `2^62`. -/
theorem resTrigLit_eq : resTrigLit = NavierStokes.SpectralProfile.trigTableLiteral1806 := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
