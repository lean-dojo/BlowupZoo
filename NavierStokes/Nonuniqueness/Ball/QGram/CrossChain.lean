/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.CrossNodeSound
public import NavierStokes.Nonuniqueness.Ball.QGram.TableChain

/-!
# Trigonometric sums of zero rows

The field and table trigonometric sums of the zero rows vanish (`fieldTrig_zero`,
`tableTrig_zero`): the cross kernel of the velocity fields
(`NavierStokes.Nonuniqueness.Ball.QGram.VelCrossChain`) writes its targets with zero tables and
zero fields through them.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball

/-- A field whose radial coefficient rows are all zero has zero trigonometric evaluation
in every spherical component. -/
theorem fieldTrig_zero (I : Fin 3) (θ : ℝ) : fieldTrig (fun _ _ ↦ 0) I θ = 0 := by
  unfold fieldTrig trigSum fieldReal
  simp

/-- A table with all coefficient rows zero has zero trigonometric evaluation in every
spherical component. -/
theorem tableTrig_zero (i : Fin 3) (θ : ℝ) : tableTrig (fun _ _ _ ↦ 0) i θ = 0 := by
  unfold tableTrig trigSum
  simp

end NavierStokes.Nonuniqueness.Ball
