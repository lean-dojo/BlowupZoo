/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Parity

/-!
# Cutting a level off outside the stage interval

`cutT D φ` is `φ` for `t_in < t < T_*` and zero otherwise. A level function that already vanishes up
to `t_in` agrees with its cut on the slab (`cutT_eqOn_slab`), and the cut keeps periodicity, the
classes, vanishing on the flat core and parity. The cut makes a level a globally defined function
without changing it where it is used.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

/-- `φ` cut off outside `t_in < t < T_*`. -/
@[expose] def cutT (D : Frame) {E : Type} [Zero E] (φ : P3 → E) : P3 → E :=
  fun x ↦ if D.tin < x.1 ∧ x.1 < D.Tstar then φ x else 0

/-- Inside the stage interval the cut is `φ`. -/
theorem cutT_of_mem {D : Frame} {E : Type} [Zero E] (φ : P3 → E) {x : P3} (h1 : D.tin < x.1)
    (h2 : x.1 < D.Tstar) : cutT D φ x = φ x := by simp [cutT, h1, h2]

/-- At or after `T_*` the cut is zero. -/
theorem cutT_of_ge {D : Frame} {E : Type} [Zero E] (φ : P3 → E) {x : P3} (hx : D.Tstar ≤ x.1) :
    cutT D φ x = 0 := by simp [cutT, not_lt.2 hx]

/-- At or before `t_in` the cut is zero. -/
theorem cutT_of_le {D : Frame} {E : Type} [Zero E] (φ : P3 → E) {x : P3} (hx : x.1 ≤ D.tin) :
    cutT D φ x = 0 := by simp [cutT, not_lt.2 hx]

/-- For `φ` vanishing up to `t_in`, the cut equals `φ` on the slab. -/
private theorem cutT_eqOn_slab {D : Frame} {E : Type} [Zero E] (φ : P3 → E)
    (hvan : ∀ x : P3, x.1 ≤ D.tin → φ x = 0) :
    EqOn (cutT D φ) φ D.slab := by
  intro x hx
  by_cases h : D.tin < x.1
  · exact cutT_of_mem φ h hx.2
  · rw [cutT_of_le φ (not_lt.1 h), hvan x (not_lt.1 h)]

/-- For `φ` vanishing up to `t_in`, the cut equals `φ` at every time before `T_*`. -/
theorem cutT_of_lt {D : Frame} {E : Type} [Zero E] (φ : P3 → E)
    (hvan : ∀ x : P3, x.1 ≤ D.tin → φ x = 0)
    {x : P3} (hx : x.1 < D.Tstar) : cutT D φ x = φ x := by
  by_cases h : D.tin < x.1
  · exact cutT_of_mem φ h hx
  · rw [cutT_of_le φ (not_lt.1 h), hvan x (not_lt.1 h)]

end AffineCore.Framework.Cascade

namespace AffineCore.CascadeClasses

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The cut of a phase-periodic function is phase periodic. -/
theorem SPeriodic.cutT {D : Frame} {E : Type} [NormedAddCommGroup E]
    {φ : P3 → E} (h : SPeriodic φ) : SPeriodic (Framework.Cascade.cutT D φ) := by
  intro x
  have ht : (x + sPer).1 = x.1 := by simp [sPer]
  simp only [Framework.Cascade.cutT, ht, h x]

/-- The cut of a level function is a level function with the same constants. -/
theorem YMem.cutT {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : YMem D ρ A n φ) :
    YMem D ρ A n (Framework.Cascade.cutT D φ) where
  smooth := h.smooth.congr (cutT_eqOn_slab φ h.vanish)
  periodic := h.periodic.cutT
  bound w hw x hx ha := by
    rw [iter_congr D.isOpen_slab (cutT_eqOn_slab φ h.vanish) w (D.mem_slab_of_I hx)]
    exact h.bound w hw x hx ha
  suppA x hx := by
    by_cases ht : x.1 < D.Tstar
    · rw [cutT_of_lt φ h.vanish ht]; exact h.suppA x hx
    · exact cutT_of_ge φ (not_lt.1 ht)
  vanish x hx := cutT_of_le φ hx

/-- The cut of a zero-mean level function is a zero-mean level function. -/
theorem Y0Mem.cutT {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : Y0Mem D ρ A n φ) :
    Y0Mem D ρ A n (Framework.Cascade.cutT D φ) :=
  ⟨h.toYMem.cutT, fun x hx ↦ by
    rw [smean_congr D.sCyl_slab (cutT_eqOn_slab φ h.vanish) hx]; exact h.mean_zero x hx⟩

/-- The cut of a function vanishing on the flat core vanishes there. -/
theorem FlatCore.cutT {D : Frame} {φ : P3 → ℝ} (h : FlatCore D φ) :
    FlatCore D (Framework.Cascade.cutT D φ) := by
  intro x hs hx
  by_cases ht : D.tin < x.1
  · rw [cutT_of_mem φ ht hs.2]; exact h x hs hx
  · exact cutT_of_le φ (not_lt.1 ht)

/-- Slow derivatives of the cut vanish on the flat core when those of `φ` do. -/
theorem FlatCore.dd_cutT {D : Frame} {φ : P3 → ℝ}
    (hvan : ∀ x : P3, x.1 ≤ D.tin → φ x = 0) (k : Fin 2)
    (h : FlatCore D (CascadeClasses.dd (Ltr.a k).vec φ)) :
    FlatCore D (CascadeClasses.dd (Ltr.a k).vec (Framework.Cascade.cutT D φ)) :=
  fun x hs hx ↦ by rw [dd_congr D.isOpen_slab (cutT_eqOn_slab φ hvan) _ hs]; exact h x hs hx

end AffineCore.CascadeClasses

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

/-- The cut keeps parity under a symmetry that does not change time. -/
theorem HasParity.cutT {D : Frame} {L : P3 →L[ℝ] P3} (hL : ∀ x, (L x).1 = x.1) {ε : ℝ} {φ : P3 → ℝ}
    (h : HasParity L ε φ) : HasParity L ε (Cascade.cutT D φ) := by
  intro x
  simp only [Cascade.cutT, hL x]
  split_ifs
  · exact h x
  · rw [smul_zero]

end AffineCore.Framework.Cascade
