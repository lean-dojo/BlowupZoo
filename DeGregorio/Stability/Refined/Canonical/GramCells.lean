/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CutoffRanges
public import DeGregorio.Stability.Refined.Canonical.JetRanges
public import CAS.CEGA
public meta import DeGregorio.Stability.Refined.Canonical.CutoffRanges
public meta import DeGregorio.Stability.Refined.Canonical.JetRanges

/-!
# Grouping the regular panels for the refined Gram replay

Eight consecutive spline panels share one integration cell away from the
endpoints. The first and last fifteen regular panels remain separate. Taking
hulls of the certified jet ranges preserves every interior knot and the
outgoing third derivative. The cells also respect the step at `6.5`.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles CAS.Splines CAS.Continuum RationalInterval Set

/-- The mesh index at a grouped Gram-cell boundary. -/
def gramCellStart (k : ℕ) : ℕ :=
  if k < 15 then k + 1 else if k < 1011 then 16 + 8 * (k - 15) else k + 6972

/-- The grouped cells cover regular panels and never cross the step cutoff. -/
theorem gramCell_geometry (k : Fin 1026) :
    1 ≤ gramCellStart k.val ∧ gramCellStart k.val < gramCellStart (k.val + 1) ∧
      gramCellStart (k.val + 1) ≤ 7998 ∧
      (if gramCellStart k.val < 5200 then gramCellStart (k.val + 1) ≤ 5200
        else 5200 ≤ gramCellStart k.val) := by
  revert k
  cega [fast]

/-- The coordinate enclosure of one grouped integration cell. -/
def gramCellCoordinate (k : ℕ) : RationalInterval :=
  (const (1 / 800)).mul
    (Profiles.NonlinearWeightBounds.integerHull (gramCellStart k) (gramCellStart (k + 1)))

/-- The hull of consecutive mesh-panel enclosures, including both index endpoints. -/
def panelRangeHull (F : ℕ → RationalInterval) (base : ℕ) : ℕ → RationalInterval
  | 0 => F base
  | n + 1 => (panelRangeHull F base n).hull (F (base + n + 1))

/-- Every constituent panel enclosure is contained in the consecutive hull. -/
private theorem memReal_panelRangeHull (F : ℕ → RationalInterval) {base count i : ℕ} {x : ℝ}
    (hlo : base ≤ i) (hhi : i ≤ base + count) (hx : (F i).MemReal x) :
    (panelRangeHull F base count).MemReal x := by
  induction count with
  | zero =>
    have hi : i = base := by omega
    simpa only [panelRangeHull, hi] using hx
  | succ n ih =>
    by_cases hi : i ≤ base + n
    · exact memReal_hull_left (ih hi)
    · have hi' : i = base + n + 1 := by omega
      exact memReal_hull_right (by simpa only [hi'] using hx)

/-- The hull of a panel quantity across one grouped Gram cell. -/
def gramCellHull (F : ℕ → RationalInterval) (k : ℕ) : RationalInterval :=
  panelRangeHull F (gramCellStart k) (gramCellStart (k + 1) - gramCellStart k - 1)

/-- A mesh enclosure transfers to the grouped cell that contains its index. -/
theorem memReal_gramCellHull (F : ℕ → RationalInterval) {k i : ℕ} {x : ℝ}
    (hlo : gramCellStart k ≤ i) (hhi : i < gramCellStart (k + 1))
    (hx : (F i).MemReal x) : (gramCellHull F k).MemReal x :=
  memReal_panelRangeHull F hlo (by omega) hx

noncomputable section

local notation "f₀" => interpolatedProfile exactSlopes

/-- The step cutoff is constant on the interior of each grouped cell. -/
theorem gramCell_step (k : Fin 1026) {x : ℝ}
    (hx : x ∈ Ioo ((gramCellStart k.val : ℝ) / 800)
      ((gramCellStart (k.val + 1) : ℝ) / 800)) :
    decide (x ≤ (13 / 2 : ℝ)) = decide (gramCellStart k.val < 5200) := by
  have hg := (gramCell_geometry k).2.2.2
  by_cases hs : gramCellStart k.val < 5200
  · rw [ite_eq_left hs] at hg
    have hh : (gramCellStart (k.val + 1) : ℝ) ≤ 5200 := by exact_mod_cast hg
    have hstep : x ≤ 13 / 2 := by linarith [hx.2]
    simp only [hs, hstep, decide_true]
  · rw [ite_eq_right hs] at hg
    have hl : (5200 : ℝ) ≤ gramCellStart k.val := by exact_mod_cast hg
    have hstep : ¬x ≤ 13 / 2 := by linarith [hx.1]
    simp only [hs, hstep, decide_false]

/-- Every interior point of a grouped cell has an outgoing mesh panel inside that cell. -/
theorem exists_panel_in_gramCell (k : Fin 1026) {x : ℝ}
    (hx : x ∈ Ioo ((gramCellStart k.val : ℝ) / 800)
      ((gramCellStart (k.val + 1) : ℝ) / 800)) :
    ∃ i : Fin 8000, gramCellStart k.val ≤ i.val ∧ i.val < gramCellStart (k.val + 1) ∧
      x ∈ Ico (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
  have hg := gramCell_geometry k
  have hstart : (1 : ℝ) ≤ gramCellStart k.val := by exact_mod_cast hg.1
  have hend : (gramCellStart (k.val + 1) : ℝ) ≤ 7998 := by exact_mod_cast hg.2.2.1
  have hx10 : x ∈ Ioo (0 : ℝ) 10 := by
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_Ico (by norm_num)
    (show x ∈ Ico (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) from
      ⟨by simpa only [referenceMesh_endpoints.1] using hx10.1.le, by
        simpa only [referenceMesh_endpoints.2] using hx10.2⟩)
  have hl : (i.val : ℝ) / 800 ≤ x := hi.1
  have hr : x < ((i.val : ℝ) + 1) / 800 := by
    simpa only [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
      Fin.val_succ, Nat.cast_add, Nat.cast_one] using hi.2
  have hlo : gramCellStart k.val < i.val + 1 := by
    have h : (gramCellStart k.val : ℝ) < (i.val : ℝ) + 1 := by linarith [hx.1]
    exact_mod_cast h
  have hhi : i.val < gramCellStart (k.val + 1) := by
    have h : (i.val : ℝ) < gramCellStart (k.val + 1) := by linarith [hx.2]
    exact_mod_cast h
  exact ⟨i, by omega, hhi, hi⟩

/-- The grouped hulls enclose the coordinate, value, and first two derivatives. -/
theorem gramCell_ranges_mem_actual (k : Fin 1026) {x : ℝ}
    (hx : x ∈ Ioo ((gramCellStart k.val : ℝ) / 800)
      ((gramCellStart (k.val + 1) : ℝ) / 800)) :
    (gramCellCoordinate k.val).MemReal x ∧
      (gramCellHull valueRange k.val).MemReal (f₀ x) ∧
      (gramCellHull firstRange k.val).MemReal (deriv f₀ x) ∧
      (gramCellHull secondRange k.val).MemReal (deriv (deriv f₀) x) ∧
      (gramCellHull cutoffPanelRange k.val).MemReal (originCutoff x) := by
  obtain ⟨i, hlo, hhi, hp⟩ := exists_panel_in_gramCell k hx
  have hg := gramCell_geometry k
  have hstart : (1 : ℝ) ≤ gramCellStart k.val := by exact_mod_cast hg.1
  have hend : (gramCellStart (k.val + 1) : ℝ) ≤ 7998 := by exact_mod_cast hg.2.2.1
  have hx10 : x ∈ Ioo (0 : ℝ) 10 := by
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨_, hF, hFX, hFXX⟩ := ranges_mem_actual i hx10 ⟨hp.1, hp.2.le⟩
  refine ⟨?_, memReal_gramCellHull valueRange hlo hhi hF,
    memReal_gramCellHull firstRange hlo hhi hFX,
    memReal_gramCellHull secondRange hlo hhi hFXX, ?_⟩
  · have hmem : (Profiles.NonlinearWeightBounds.integerHull (gramCellStart k.val)
        (gramCellStart (k.val + 1))).MemReal (800 * x) := by
      simp only [Profiles.NonlinearWeightBounds.integerHull, MemReal, hull_lo, hull_hi,
        const_lo, const_hi,
        Rat.cast_min, Rat.cast_max]
      push_cast
      constructor
      · exact (min_le_left _ _).trans (by linarith [hx.1])
      · apply le_trans _ (le_max_right _ _)
        linarith [hx.2]
    have h := mul_sound (memReal_const (1 / 800)) hmem
    convert h using 1
    · rfl
    · norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      cas
  · apply memReal_gramCellHull cutoffPanelRange hlo hhi
    apply cutoffPanelRange_mem
    simpa only [referenceMesh, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight,
      StrictKnotMesh.knot, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      (show x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) from ⟨hp.1, hp.2.le⟩)

end

end DeGregorio.Stability.Refined.Canonical
