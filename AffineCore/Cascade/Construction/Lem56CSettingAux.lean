/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Construction.Lem56CThetaAux
import AffineCore.Cascade.Framework.Periodic

public import AffineCore.Cascade.Construction.Lem56COmegaTwoAux

/-!
# The level setting facts used by part C of Lemma 5.6

We read off a level setting the regularity that the mean computations of part C of Lemma 5.6 need:
smooth coefficients, and a truncated family whose levels are smooth on the slab, `s` periodic and,
for the temperatures, of zero `s` mean.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.SourceMeans

open AffineCore.CascadeClasses

/-- The temperatures of the family truncated at `m` are those of the family below `m` and zero from
`m` on. -/
private theorem lem_5_6_C_asm_lvV_trunc (Y : ℕ → Cascade.LevelPair) (m j : ℕ) :
    Cascade.lvV (Cascade.truncLv Y m) j = if j < m then Cascade.lvV Y j else fun _ ↦ 0 := by
  unfold Cascade.lvV Cascade.truncLv
  by_cases h : j < m <;> simp [h]

/-- The vorticities of the family truncated at `m` are those of the family below `m` and zero from
`m` on. -/
private theorem lem_5_6_C_asm_lvW_trunc (Y : ℕ → Cascade.LevelPair) (m j : ℕ) :
    Cascade.lvW (Cascade.truncLv Y m) j = if j < m then Cascade.lvW Y j else fun _ ↦ 0 := by
  unfold Cascade.lvW Cascade.truncLv
  by_cases h : j < m <;> simp [h]

/-- A level setting gives smooth coefficients `kap`, `kinv`, `cp`, `Gt`, `e1t`, `Cm` and smooth
ramped amplitudes, among the facts of `LevelDataOK` that part C uses. -/
theorem lem_5_6_C_asm_data {D : CascadeClasses.Frame} {L : Cascade.LayerCoeffs}
    {M Minv : ℝ → AffineCore.Mat2} {ζ G : ℝ → R2} {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ}
    {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ} {Y : ℕ → Cascade.LevelPair}
    (hS : Cascade.LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    ContDiffOn ℝ ∞ L.kap D.cdom ∧ ContDiffOn ℝ ∞ L.kinv D.cdom ∧
    (∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom ∧ ContDiffOn ℝ ∞ (L.Gt k) D.cdom ∧
      ContDiffOn ℝ ∞ (L.e1t k) D.cdom ∧ ∀ l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom) ∧
    ContDiffOn ℝ ∞ PΘ D.cdom ∧ ContDiffOn ℝ ∞ PΩ D.cdom ∧
    (∀ t ∈ D.I, PΘ t = w t * Θ t ∧ PΩ t = w t * Ωh t) ∧
    ContDiff ℝ ∞ F ∧ (∀ s : ℝ, F (-s) = -F s) ∧ Function.Periodic F (2 * π) ∧
    ContDiff ℝ ∞ f ∧ (∀ a : R2, ‖a‖ < 1 / 2 → f a = 1) := by
  obtain ⟨⟨-, -, -, -, hkap, hkinv, hcoef, -, -, -, -, hPΘ, hPΩ, -, -, -, hI, hF, hFodd, hFper, hf,
    -, hfin, -⟩, -⟩ := hS
  exact ⟨hkap, hkinv, hcoef, hPΘ, hPΩ, fun t ht ↦ ⟨(hI t ht).2.2.2.2.2.2.2.1,
    (hI t ht).2.2.2.2.2.2.2.2.1⟩, hF, hFodd, hFper, hf, hfin⟩

/-- In a level setting, every level of the family truncated at `J + 1` is smooth on the slab and `s`
periodic. -/
theorem lem_5_6_C_asm_setting {D : CascadeClasses.Frame} {L : Cascade.LayerCoeffs}
    {M Minv : ℝ → AffineCore.Mat2} {ζ G : ℝ → R2} {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ}
    {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ} {Y : ℕ → Cascade.LevelPair}
    (hS : Cascade.LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y) :
    (∀ j, ContDiffOn ℝ ∞ (Cascade.lvV (Cascade.truncLv Y (J + 1)) j) D.slab) ∧
    (∀ j, SPeriodic (Cascade.lvV (Cascade.truncLv Y (J + 1)) j)) ∧
    (∀ j, ContDiffOn ℝ ∞ (Cascade.lvW (Cascade.truncLv Y (J + 1)) j) D.slab) ∧
    (∀ j, SPeriodic (Cascade.lvW (Cascade.truncLv Y (J + 1)) j)) ∧
    Cascade.lvV (Cascade.truncLv Y (J + 1)) 0
      = (fun y ↦ PΘ y.1 * F y.2.1 * (fun a ↦ f (D.ell⁻¹ • a)) y.2.2) ∧
    Cascade.lvW (Cascade.truncLv Y (J + 1)) 0
      = (fun y ↦ PΩ y.1 * F y.2.1 * (fun a ↦ f (D.ell⁻¹ • a)) y.2.2) := by
  obtain ⟨-, ⟨hV0, hW0, -⟩, hreg⟩ := hS
  have hV0' : Cascade.lvV Y 0 = fun y ↦ PΘ y.1 * F y.2.1 * (fun a ↦ f (D.ell⁻¹ • a)) y.2.2 := hV0
  have hW0' : Cascade.lvW Y 0 = fun y ↦ PΩ y.1 * F y.2.1 * (fun a ↦ f (D.ell⁻¹ • a)) y.2.2 := hW0
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · rw [lem_5_6_C_asm_lvV_trunc]
    by_cases hj : j < J + 1
    · rw [ite_eq_left hj]; exact (hreg j (by omega)).1
    · rw [ite_eq_right hj]; exact contDiffOn_const
  · rw [lem_5_6_C_asm_lvV_trunc]
    by_cases hj : j < J + 1
    · rw [ite_eq_left hj]; exact (hreg j (by omega)).2.2.1
    · rw [ite_eq_right hj]; exact SPeriodic.const 0
  · rw [lem_5_6_C_asm_lvW_trunc]
    by_cases hj : j < J + 1
    · rw [ite_eq_left hj]; exact (hreg j (by omega)).2.1
    · rw [ite_eq_right hj]; exact contDiffOn_const
  · rw [lem_5_6_C_asm_lvW_trunc]
    by_cases hj : j < J + 1
    · rw [ite_eq_left hj]; exact (hreg j (by omega)).2.2.2
    · rw [ite_eq_right hj]; exact SPeriodic.const 0
  · rw [lem_5_6_C_asm_lvV_trunc, ite_eq_left (Nat.succ_pos J)]; exact hV0'
  · rw [lem_5_6_C_asm_lvW_trunc, ite_eq_left (Nat.succ_pos J)]; exact hW0'

/-- If the temperatures of the levels `1 ≤ n ≤ J` have zero `s` mean, so do all temperatures of the
family truncated at `J + 1`. Level zero has zero mean because the profile `F` is odd. -/
theorem lem_5_6_C_asm_lvV_mean_zero {D : CascadeClasses.Frame} {L : Cascade.LayerCoeffs}
    {M Minv : ℝ → AffineCore.Mat2} {ζ G : ℝ → R2} {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ}
    {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ} {Y : ℕ → Cascade.LevelPair}
    (hS : Cascade.LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y)
    (hVm : ∀ n : ℕ, 1 ≤ n → n ≤ J → ∀ z ∈ D.slab, CascadeClasses.smean (Cascade.lvV Y n) z = 0) :
    ∀ j, ∀ x ∈ D.slab, smean (Cascade.lvV (Cascade.truncLv Y (J + 1)) j) x = 0 := by
  obtain ⟨-, -, -, -, hV0, -⟩ := lem_5_6_C_asm_setting hS
  obtain ⟨-, -, -, -, -, -, -, hFodd, hFper, -⟩ := lem_5_6_C_asm_data hS
  intro j x hx
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rw [hV0, lem_5_6_C_lvl_smean_sepProd PΘ F (fun a ↦ f (D.ell⁻¹ • a)) x,
      lem_5_6_C_asm_pmean_odd hFodd hFper, mul_zero]
  · rw [lem_5_6_C_asm_lvV_trunc]
    by_cases hj' : j < J + 1
    · rw [ite_eq_left hj']; exact hVm j hj (by omega) x hx
    · rw [ite_eq_right hj']; exact smean_zero x

end AffineCore.Construction.Cascade.SourceMeans
