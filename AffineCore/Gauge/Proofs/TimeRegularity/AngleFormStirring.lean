/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.AngleForm

/-!
# Lemma 4.17 (vii): the stirring angle

The stirring angle equals the angle from the base to the current layer minus the tilt of that layer
(`AngleFormStirringStatement.proof`), an identity of the readout.
-/

public section

noncomputable section

namespace AffineCore.TimeRegularity

namespace AngleFormStirringStatement

/-- The angle from the base to layer `c` minus the tilt of layer `c` is the stirring angle `ψ`. -/
private theorem thetaPair_zero_sub_tilt (S : SkeletonReadout) (c : ℕ) (t : ℝ) :
    S.thetaPair 0 c t - S.tilt c t = S.psi t := by
  have h0 : S.tilt 0 t = -S.psi t := by rfl
  unfold SkeletonReadout.thetaPair
  rw [h0]
  ring

/-- Part (vii) at stage `l`. -/
private theorem core (S : SkeletonReadout) (l : ℕ) : AngleFormStirring S l :=
  ⟨fun _ t _ ↦ (thetaPair_zero_sub_tilt S (l - 1) t).symm,
    fun t _ ↦ (thetaPair_zero_sub_tilt S l t).symm⟩

end AngleFormStirringStatement

open TimeRegularity.AngleFormStirringStatement in
/-- Lemma 4.17 (vii) for every readout. -/
theorem AngleFormStirringStatement.proof : AngleFormStirringStatement :=
  fun _ _ _ _ _ _ S _ l _ ↦ core S l

end AffineCore.TimeRegularity
