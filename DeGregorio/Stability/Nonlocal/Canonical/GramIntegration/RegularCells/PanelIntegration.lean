/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Integration
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.BlockIntegral
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Replay

/-!
# Integrating a checked block of signed Gram panels

The pointwise replay checks transfer to integrals by the rational partition
lemma. This step uses the canonical density and its global integrability.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

/-- The eighty ordinary panel checks enclose the integral over their block. -/
theorem blockIntegral_mem_of_ordinaryCheck (b : Fin 99) {rows : Array (Array ℤ)}
    (hc : OrdinaryBlockCheck b rows) (j k : Fin 3 × Bool) :
    (blockIntegral 80 rows j k).MemReal
      (∫ x in ((16 + 80 * (b.val : ℝ)) / 800)..((96 + 80 * (b.val : ℝ)) / 800),
        gramDensity j k x) := by
  let a : ℕ → ℚ := fun i ↦ (16 + 80 * b.val) / 800 + i * (1 / 800)
  have hb : (b.val : ℝ) ≤ 98 := by exact_mod_cast (show b.val ≤ 98 by omega)
  have hb0 : 0 ≤ (b.val : ℝ) := by positivity
  have hf (i : ℕ) (hi : i < 80) :
      IntervalIntegrable (gramDensity j k) volume (a i : ℝ) (a (i + 1)) := by
    have hi' : (i : ℝ) ≤ 79 := by exact_mod_cast (show i ≤ 79 by omega)
    have hi0 : 0 ≤ (i : ℝ) := by positivity
    apply intervalIntegrable_gramDensity j k
    all_goals dsimp only [a]; push_cast; linarith
  have hI (i : Fin 80) (x : ℝ) (hx : x ∈ Ioo (a i : ℝ) (a (i + 1))) :
      (storedDensity (rows[i.val]?.getD #[]) j k).MemReal (gramDensity j k x) := by
    apply storedDensity_mem_of_ordinaryCheck (by dsimp [blockCell]; omega)
      (by dsimp [blockCell]; omega) (hc i) j k
    apply mem_closedPanel_iff.mpr
    dsimp only [a] at hx
    push_cast at hx
    norm_num only [blockCell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mem_Icc]
    constructor <;> linarith [hx.1, hx.2]
  have h : (blockIntegral 80 rows j k).MemReal
      (∫ x in (a 0 : ℝ)..(a 80 : ℝ), gramDensity j k x) := by
    simpa only [blockIntegral, a, Nat.cast_zero, zero_mul, add_zero] using
      intervalIntegral_mem_uniform (a := ((16 + 80 * b.val) / 800 : ℚ)) (h := 1 / 800)
        (by norm_num) (fun i : Fin 80 ↦ storedDensity (rows[i.val]?.getD #[]) j k) hf hI
  have hleft : (a 0 : ℝ) = (16 + 80 * (b.val : ℝ)) / 800 := by
    norm_num [a]
  have hright : (a 80 : ℝ) = (96 + 80 * (b.val : ℝ)) / 800 := by
    norm_num [a]
    ring
  rw [hleft, hright] at h
  exact h

/-- The normalized right-panel checks enclose the integral up to the last panel. -/
theorem blockIntegral_mem_of_rightCheck {rows : Array (Array ℤ)}
    (hc : ∀ i : Fin 63, RightCheck ⟨i.val, by omega⟩ (rows[i.val]?.getD #[]))
    (j k : Fin 3 × Bool) :
    (blockIntegral 63 rows j k).MemReal
      (∫ x in (7936 / 800 : ℝ)..(7999 / 800 : ℝ), gramDensity j k x) := by
  let a : ℕ → ℚ := fun i ↦ 7936 / 800 + i * (1 / 800)
  have hf (i : ℕ) (hi : i < 63) :
      IntervalIntegrable (gramDensity j k) volume (a i : ℝ) (a (i + 1)) := by
    have hi' : (i : ℝ) ≤ 62 := by exact_mod_cast (show i ≤ 62 by omega)
    have hi0 : 0 ≤ (i : ℝ) := by positivity
    apply intervalIntegrable_gramDensity j k
    all_goals dsimp only [a]; push_cast; linarith
  have hI (i : Fin 63) (x : ℝ) (hx : x ∈ Ioo (a i : ℝ) (a (i + 1))) :
      (storedDensity (rows[i.val]?.getD #[]) j k).MemReal (gramDensity j k x) := by
    dsimp only [a] at hx
    push_cast at hx
    have hi : (i.val : ℝ) ≤ 62 := by exact_mod_cast (show i.val ≤ 62 by omega)
    apply storedDensity_mem_of_rightCheck (hc i) j k (hx10 := by linarith [hx.2])
    change (referencePanelCell ⟨7936 + i.val, by omega⟩).MemReal x
    apply mem_closedPanel_iff.mpr
    norm_num only [Nat.cast_add, Nat.cast_ofNat, mem_Icc]
    constructor <;> linarith [hx.1, hx.2]
  have h : (blockIntegral 63 rows j k).MemReal
      (∫ x in (a 0 : ℝ)..(a 63 : ℝ), gramDensity j k x) := by
    simpa only [blockIntegral, a, Nat.cast_zero, zero_mul, add_zero] using
      intervalIntegral_mem_uniform (a := (7936 / 800 : ℚ)) (h := 1 / 800)
        (by norm_num) (fun i : Fin 63 ↦ storedDensity (rows[i.val]?.getD #[]) j k) hf hI
  norm_num [a] at h
  simpa only [show (7936 / 800 : ℝ) = 248 / 25 by norm_num] using h

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
