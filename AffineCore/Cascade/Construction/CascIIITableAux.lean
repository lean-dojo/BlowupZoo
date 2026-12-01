/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
public import AffineCore.Cascade.Construction.TableTranslation
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Table coefficients and the master threshold

`casc_iii_coeffsOf` reads a statement level table as framework cascade coefficients, whose `sfrak`,
`Ccal`, `Ccalp` and `Mcal` are the table entries. The master threshold `masterK` dominates every
term `K0 (1 + CRc) frakX^k' (1 + rfrak) (1 + calM)` with `k' ≤ k`, so it is at least 1 and at least
`calM k`, and the master bound of `H0p` gives `calM k ≤ N^(7/10)`.
-/

public section

noncomputable section
open Real

namespace AffineCore.Construction.Cascade.CascIIITableAux

open AffineCore AffineCore.Cascade AffineCore.Framework.Cascade
  AffineCore.Construction.Cascade.TableTranslation

/-- The framework cascade coefficients of a statement table with nonnegative coefficients. -/
def casc_iii_coeffsOf (LC : LevelTableCoeffs) (h : LC.CoeffsNonneg) : CascadeCoeffs :=
  ⟨LC.E0, LC.cprime, LC.csfrak, LC.Dcoef, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The table entry `frakS` is the framework's `sfrak`. -/
theorem casc_iii_frakS_eq (LC : LevelTableCoeffs) (h : LC.CoeffsNonneg) (n r : ℕ) :
    LC.frakS n r = (casc_iii_coeffsOf LC h).sfrak n r := by
  rw [← frakS_eq (casc_iii_coeffsOf LC h) n r]; rfl

/-- The table entry `calC` is the framework's `Ccal`. -/
private theorem casc_iii_calC_eq (LC : LevelTableCoeffs) (h : LC.CoeffsNonneg) (n r : ℕ) :
    LC.calC n r = (casc_iii_coeffsOf LC h).Ccal n r := by
  rw [← calC_eq (casc_iii_coeffsOf LC h) n r]; rfl

/-- The table entry `calCp` is the framework's `Ccalp`. -/
private theorem casc_iii_calCp_eq (LC : LevelTableCoeffs) (h : LC.CoeffsNonneg) (n r : ℕ) :
    LC.calCp n r = (casc_iii_coeffsOf LC h).Ccalp n r := by
  rw [← calCp_eq (casc_iii_coeffsOf LC h) n r]; rfl

/-- The table constant `calM` is the framework's `Mcal`. -/
theorem casc_iii_calM_eq (LC : LevelTableCoeffs) (h : LC.CoeffsNonneg) (k : ℕ) :
    LC.calM k = (casc_iii_coeffsOf LC h).Mcal k := by
  unfold LevelTableCoeffs.calM CascadeCoeffs.Mcal
  simp only [casc_iii_calC_eq LC h, casc_iii_calCp_eq LC h, casc_iii_frakS_eq LC h]

/-- Each term `K0 (1 + CRc k') (max 1 frakX)^k' (1 + rfrak k') (1 + calM k')` with `k' ≤ k` is at
most `masterK k`. -/
theorem casc_iii_term_le_masterK (K0 : ℝ) (CRc Cbar rfrak : ℕ → ℝ) (LC : LevelTableCoeffs)
    {k k' : ℕ} (hk : k' ≤ k) :
    K0 * (1 + CRc k') * (max 1 (frakX Cbar k')) ^ k' * (1 + rfrak k') * (1 + LC.calM k')
      ≤ masterK K0 CRc Cbar rfrak LC k := by
  unfold masterK
  exact Finset.le_sup' (fun k' ↦ K0 * (1 + CRc k') * (max 1 (frakX Cbar k')) ^ k'
    * (1 + rfrak k') * (1 + LC.calM k')) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- `(max 1 frakX)^k (1 + calM k) ≤ masterK k`. -/
theorem casc_iii_pow_mul_calM_le_masterK {K0 : ℝ} (hK0 : 1 ≤ K0) {CRc rfrak : ℕ → ℝ}
    (hC : ∀ k, 0 ≤ CRc k) (hr : ∀ k, 0 ≤ rfrak k) (Cbar : ℕ → ℝ) (LC : LevelTableCoeffs)
    (h : LC.CoeffsNonneg) (k : ℕ) :
    (max 1 (frakX Cbar k)) ^ k * (1 + LC.calM k) ≤ masterK K0 CRc Cbar rfrak LC k := by
  refine le_trans ?_ (casc_iii_term_le_masterK K0 CRc Cbar rfrak LC le_rfl)
  have hM := LevelTableCoeffs.calM_nonneg h.1 k
  have h1 : 1 ≤ 1 + CRc k := le_add_of_nonneg_right (hC k)
  have h2 : 1 ≤ 1 + rfrak k := le_add_of_nonneg_right (hr k)
  calc (max 1 (frakX Cbar k)) ^ k * (1 + LC.calM k)
      = 1 * 1 * (max 1 (frakX Cbar k)) ^ k * 1 * (1 + LC.calM k) := by ring
    _ ≤ K0 * (1 + CRc k) * (max 1 (frakX Cbar k)) ^ k * (1 + rfrak k) * (1 + LC.calM k) := by
        gcongr

/-- `calM k ≤ masterK k`. -/
theorem casc_iii_calM_le_masterK {K0 : ℝ} (hK0 : 1 ≤ K0) {CRc rfrak : ℕ → ℝ}
    (hC : ∀ k, 0 ≤ CRc k) (hr : ∀ k, 0 ≤ rfrak k) (Cbar : ℕ → ℝ) (LC : LevelTableCoeffs)
    (h : LC.CoeffsNonneg) (k : ℕ) : LC.calM k ≤ masterK K0 CRc Cbar rfrak LC k := by
  refine le_trans ?_ (casc_iii_pow_mul_calM_le_masterK hK0 hC hr Cbar LC h k)
  have hM := LevelTableCoeffs.calM_nonneg h.1 k
  have hx : 1 ≤ (max 1 (frakX Cbar k)) ^ k := one_le_pow₀ (le_max_left _ _)
  nlinarith

/-- `masterK k ≥ 1`. -/
theorem casc_iii_one_le_masterK {K0 : ℝ} (hK0 : 1 ≤ K0) {CRc rfrak : ℕ → ℝ}
    (hC : ∀ k, 0 ≤ CRc k) (hr : ∀ k, 0 ≤ rfrak k) (Cbar : ℕ → ℝ) (LC : LevelTableCoeffs)
    (h : LC.CoeffsNonneg) (k : ℕ) : 1 ≤ masterK K0 CRc Cbar rfrak LC k := by
  refine le_trans ?_ (casc_iii_pow_mul_calM_le_masterK hK0 hC hr Cbar LC h k)
  have hM := LevelTableCoeffs.calM_nonneg h.1 k
  have hx : 1 ≤ (max 1 (frakX Cbar k)) ^ k := one_le_pow₀ (le_max_left _ _)
  nlinarith

/-- The master bound `3 (1 + CRc k) masterK k ≤ N^(7/10)` gives `calM k ≤ N^(7/10)`. -/
theorem casc_iii_calM_le_of_H0 {K0 N : ℝ} (hK0 : 1 ≤ K0) {CRc rfrak : ℕ → ℝ}
    (hC : ∀ k, 0 ≤ CRc k) (hr : ∀ k, 0 ≤ rfrak k) (Cbar : ℕ → ℝ) (LC : LevelTableCoeffs)
    (h : LC.CoeffsNonneg) {k : ℕ}
    (hH0 : 3 * (1 + CRc k) * masterK K0 CRc Cbar rfrak LC k ≤ N ^ ((7 : ℝ) / 10)) :
    LC.calM k ≤ N ^ ((7 : ℝ) / 10) := by
  have hK := casc_iii_calM_le_masterK hK0 hC hr Cbar LC h k
  have hK1 := casc_iii_one_le_masterK hK0 hC hr Cbar LC h k
  have := hC k
  nlinarith

end AffineCore.Construction.Cascade.CascIIITableAux
