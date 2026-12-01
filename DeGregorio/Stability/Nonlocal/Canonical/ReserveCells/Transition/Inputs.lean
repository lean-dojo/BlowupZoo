/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Evaluation

/-!
# Spline and velocity inputs on the transition

The same certified convolution cells and exact-slope Bernstein ranges used on
the cutoff plateaus also enclose every closed transition cell, including knots.
-/

@[expose] public section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open DeGregorio.Profiles.NonlinearWeightBounds

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10

/-- Exactly the 1,600 closed cells between four and six. -/
def InTransition (i : Fin 8000) : Prop := 3200 ≤ i.val ∧ i.val < 4800

instance (i : Fin 8000) : Decidable (InTransition i) := by
  unfold InTransition
  infer_instance

/-- Every point of a transition cell lies between the cutoff joins. -/
theorem transition_mem {i : Fin 8000} (hi : InTransition i) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) : x ∈ Icc (4 : ℝ) 6 := by
  have hcell : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
    simpa only [referencePanelCell, MemReal, panelLeftQ_cast, panelRightQ_cast, mem_Icc] using hx
  change (i.val : ℝ) / 800 ≤ x ∧ x ≤ ((i.val + 1 : ℕ) : ℝ) / 800 at hcell
  push_cast at hcell
  have hlo : (3200 : ℝ) ≤ i.val := by exact_mod_cast hi.1
  have hhi : (i.val : ℝ) ≤ 4799 := by
    exact_mod_cast (show i.val ≤ 4799 by have := hi.2; omega)
  constructor <;> linarith [hcell.1, hcell.2]

/-- Transition cells stay strictly inside the profile's support. -/
theorem support_mem {i : Fin 8000} (hi : InTransition i) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) : x ∈ Ioo (0 : ℝ) 10 := by
  have h := transition_mem hi hx
  constructor <;> linarith [h.1, h.2]

/-- All seven inputs contain the canonical values on the closed transition cell. -/
theorem inputs_sound {i : Fin 8000} (hi : InTransition i) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
    (inputs i).x.MemReal x ∧ (inputs i).f.MemReal (f₀ x) ∧
      (inputs i).p.MemReal (deriv f₀ x) ∧
      (inputs i).q.MemReal (deriv (deriv f₀) x) ∧
      (inputs i).u.MemReal (u₀ x) ∧ (inputs i).v.MemReal (deriv u₀ x) ∧
      (inputs i).c.MemReal c₀ := by
  have himax : i.val < 7999 := lt_trans hi.2 (by norm_num)
  obtain ⟨hf, hp, hq⟩ := inputs_jets_sound i (support_mem hi hx) hx
  exact ⟨hx, hf, hp, hq, Convolution.velocityCell_sound i himax hx,
    Convolution.firstCell_sound i himax hx, normalization_sound⟩

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition
