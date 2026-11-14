/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Coefficients

public import AffineCore.Cascade.Framework.Levels
import AffineCore.Cascade.Framework.Brackets

/-!
# The source term `U3`

The vorticity source `U3 = -(σ/N) (e_0 ∂_{a_0} + e_1 ∂_{a_1})` applied to the temperature of the
previous level, with coefficients `e1t`, and its leaf condition `leafS_U3` with amplitude constant
`cU3`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses
namespace LevelData

/-- The source `U3`: `-(σ/N)` times the slow derivative of the previous level's temperature along
`e1t`. -/
@[expose] def U3 (C : LevelData) (e1t : Fin 2 → ℝ → ℝ) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ -(C.S.sigma / C.S.N) * (e1t 0 x.1 * dd (Ltr.a 0).vec (F (n - 1)).1 x
    + e1t 1 x.1 * dd (Ltr.a 1).vec (F (n - 1)).1 x)

/-- The amplitude constant `2 · 2^r Cbar_r` of `U3`. -/
@[expose] def cU3 (Cbar : ℕ → ℝ) (r : ℕ) : ℝ := 2 * 2 ^ r * Cbar r

/-- Leaf condition for `U3`, with coefficients in `TMem` of amplitude `Cbar_r Π`. -/
theorem leafS_U3 (C : LevelData) {e1t : Fin 2 → ℝ → ℝ} {Cbar : ℕ → ℝ} (hCbar : ∀ r, 0 ≤ Cbar r)
    (he : ∀ r, r ≤ C.rstar → ∀ k, TMem C.D (fun _ ↦ 1) (Cbar r * C.S.piL) r (e1t k)) :
    C.TermLeafS (C.U3 e1t) (cU3 Cbar) := by
  intro F n hn hI _
  have hlev := hI (n - 1) (by omega)
  constructor
  · intro r hr
    have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
    have hV : YMem C.D C.S.wt (C.ampV (n - 1) (r + 2)) (r + 1) (F (n - 1)).1 :=
      (hlev.memV (r + 2) (by omega)).toYMem.mono hwt le_rfl (by omega)
    have hA0 : 0 ≤ Cbar r * C.S.piL := mul_nonneg (hCbar r) C.S.piL_pos.le
    have h0 := (hV.dd_a 0).tlift_mul (he r (by omega) 0) hA0
    have h1 := (hV.dd_a 1).tlift_mul (he r (by omega) 1) hA0
    have h2 := (h0.add h1).const_mul (-(C.S.sigma / C.S.N))
    have hfun : C.U3 e1t F n = fun x ↦
        -(C.S.sigma / C.S.N) * (e1t 0 x.1 * dd (Ltr.a 0).vec (F (n - 1)).1 x
        + e1t 1 x.1 * dd (Ltr.a 1).vec (F (n - 1)).1 x) := rfl
    rw [hfun]
    have hN := C.S.N_pos
    have hσ := C.S.sigma_pos
    have hδ := C.S.delta_pos
    have hY := C.S.Ystar_pos
    have hP := C.S.piL_pos
    have hl := C.S.ellInv_pos
    have hCcal := C.K.Ccal_nonneg (n - 1) (r + 2)
    have hbr : C.S.sigma * C.S.piL ^ 3 * C.S.ell⁻¹ * (C.S.N * C.S.delta)⁻¹ ≤ 1 :=
      C.S.bracket_U3.trans (Real.rpow_le_one_of_one_le_of_nonpos C.S.one_lt_N.le (by norm_num))
    have hmn : n - 1 + 1 = n := by omega
    refine h2.retarget hwt (T := cU3 Cbar r * C.ampS (n - 1) r)
      (b := (C.K.Ccal (n - 1) (r + 2) / C.SBracket (n - 1) r)
        * (C.S.sigma * C.S.piL ^ 3 * C.S.ell⁻¹ * (C.S.N * C.S.delta)⁻¹)) ?_ ?_ ?_
    · unfold ampV ampS cU3
      rw [hmn, abs_neg, abs_of_pos (by positivity)]
      have hq' : C.S.delta ^ n = C.S.delta ^ (n - 1) * C.S.delta := by
        rw [← pow_succ, hmn]
      rw [hq']
      by_cases hB : C.SBracket (n - 1) r = 0
      · have : C.K.Ccal (n - 1) (r + 2) = 0 :=
          le_antisymm (hB ▸ C.Ccal_le_SBracket_one (n - 1) r) hCcal
        rw [this, hB]; ring
      · field_simp
        ring
    · have hratio : C.K.Ccal (n - 1) (r + 2) / C.SBracket (n - 1) r ≤ 1 := by
        rcases eq_or_lt_of_le (C.SBracket_nonneg (n - 1) r) with hz | hz
        · rw [← hz]; simp
        · rw [div_le_one hz]; exact C.Ccal_le_SBracket_one (n - 1) r
      calc _ ≤ 1 * 1 := mul_le_mul hratio hbr (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · unfold cU3
      have := C.ampS_nonneg (n - 1) r; have := hCbar r
      positivity
  · intro hg x hs hx
    simp [U3, (hlev.coreV (by omega) 0) x hs hx, (hlev.coreV (by omega) 1) x hs hx]

end LevelData
end AffineCore.Framework.Cascade
