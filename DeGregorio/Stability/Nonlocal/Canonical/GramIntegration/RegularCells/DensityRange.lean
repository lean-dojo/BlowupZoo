/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff.Derivative
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Moments
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Reserve

/-!
# Gram-density denominators on ordinary cells

The reserve and the energy weight form the positive denominator of the signed
Gram density. The fine cutoff derivative and exact-slope transfer connect their
rational ranges to the continuum reserve and denominator on every ordinary
cell. `CellValid` collects the rational facts needed for continuum soundness on
an ordinary cell.
-/

/-! ## Interval ranges -/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open ReserveCells

/-- Reserve evaluated with the certified fine cutoff derivative. -/
def reserveRange (i : Fin 8000) : RationalInterval := reserve i (Cutoff.derivativePanelRange i.val)

/-- The positive weight used by the six-vector Gram matrix. -/
def densityWeight (i : Fin 8000) : RationalInterval := compact ((reserveRange i).mul (weight i))

/-- The rational facts needed for continuum soundness on an ordinary cell. -/
def CellValid (i : Fin 8000) : Prop :=
  Valid i ∧ MomentsValid i ∧ 0 < (densityWeight i).lo

instance (i : Fin 8000) : Decidable (CellValid i) := by
  unfold CellValid
  infer_instance

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

end

/-! ## Whole-panel soundness -/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open _root_.DeGregorio.LinearStability VelocityMoments

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)

/-- The fine cutoff derivative yields a range of the reserve on the whole panel. -/
private theorem reserveRange_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    (hv : Valid i) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (reserveRange i).MemReal (R₀ x) :=
  reserve_mem hlo hhi hv (Cutoff.derivativePanelRange_sound (mem_coordinate hx)) hx

/-- The density denominator contains the product `R φ`. -/
theorem densityWeight_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    (hv : Valid i) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (densityWeight i).MemReal (R₀ x * φ x) :=
  compact_sound (mul_sound (reserveRange_mem hlo hhi hv hx) (weight_mem hlo hhi hv hx))

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

end
end
