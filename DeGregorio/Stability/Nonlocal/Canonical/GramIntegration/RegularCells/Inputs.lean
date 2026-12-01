/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Evaluation
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Inputs

/-!
# Canonical inputs on ordinary closed cells

The plateau and transition certificates already cover every cell away from the
two support endpoints. This interface joins those existing enclosures and fixes
the coordinate conventions used by the moment and cutoff tables.
-/

@[expose] public section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10

/-- Convert the rational interval convention into the spline's closed panel. -/
theorem mem_panel {i : Fin 8000} {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  simpa only [referencePanelCell, MemReal, panelLeftQ_cast, panelRightQ_cast, mem_Icc] using hx

/-- Rational interval membership is the usual closed-panel condition. -/
theorem mem_closedPanel_iff {i : Fin 8000} {x : ℝ} :
    (referencePanelCell i).MemReal x ↔
      x ∈ Icc ((i.val : ℝ) / 800) (((i.val : ℝ) + 1) / 800) := by
  change (panelLeftQ i : ℝ) ≤ x ∧ x ≤ (panelRightQ i : ℝ) ↔ _
  rw [panelLeftQ_cast, panelRightQ_cast]
  change (i.val : ℝ) / 800 ≤ x ∧ x ≤ ((i.val + 1 : ℕ) : ℝ) / 800 ↔ _
  simp only [Nat.cast_add, Nat.cast_one, mem_Icc]

/-- Convert the same interval to the endpoint convention of the cutoff table. -/
theorem mem_coordinate {i : Fin 8000} {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    x ∈ Icc ((i.val : ℝ) / 800) (((i.val : ℝ) + 1) / 800) :=
  mem_closedPanel_iff.mp hx

/-- Closed cells strictly between the endpoint panels lie in the open support. -/
theorem mem_support {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    {x : ℝ} (hx : (referencePanelCell i).MemReal x) : x ∈ Ioo (0 : ℝ) 10 := by
  have h := mem_coordinate hx
  have hl : (0 : ℝ) < i.val := by exact_mod_cast hlo
  have hu : (i.val : ℝ) ≤ 7998 := by exact_mod_cast (show i.val ≤ 7998 by omega)
  constructor <;> linarith [h.1, h.2]

/-- All seven enclosures concern the exact-slope profile and velocity. -/
theorem inputs_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (inputs i).x.MemReal x ∧ (inputs i).f.MemReal (f₀ x) ∧
      (inputs i).p.MemReal (deriv f₀ x) ∧
      (inputs i).q.MemReal (deriv (deriv f₀) x) ∧
      (inputs i).u.MemReal (u₀ x) ∧ (inputs i).v.MemReal (deriv u₀ x) ∧
      (inputs i).c.MemReal c₀ := by
  by_cases h0 : i.val < 3200
  · exact ReserveCells.inputs_sound (origin := true) ⟨hlo, h0⟩ hx
  by_cases h1 : i.val < 4800
  · exact Transition.inputs_sound ⟨by omega, h1⟩ hx
  exact ReserveCells.inputs_sound (origin := false) ⟨by omega, hhi⟩ hx

/-- The fine monotonicity table encloses the cutoff on the entire panel. -/
theorem cutoff_mem {i : Fin 8000} {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (Cutoff.panelRange i.val).MemReal (originCutoff x) :=
  Cutoff.panelRange_sound (mem_coordinate hx)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
