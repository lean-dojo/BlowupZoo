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
# The term `Z1`

The `𝒵` term `Z1 = (2/N) κ⁻¹ (c_0 ∂_{a_0} + c_1 ∂_{a_1})` applied to the vorticity of the previous
level, and its leaf condition `leafZ_Z1` with amplitude constant `cZ1`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses
namespace LevelData

/-- The term `Z1`: `(2/N) κ⁻¹` times the slow derivative of the previous level's vorticity along
`cp`. -/
@[expose]
def Z1 (C : LevelData) (kinv : ℝ → ℝ) (cp : Fin 2 → ℝ → ℝ) (F : ℕ → Pair) (q : ℕ) : P3 → ℝ :=
  fun x ↦ (2 / C.S.N) * (kinv x.1 * (cp 0 x.1 * dd (Ltr.a 0).vec (F (q - 1)).2 x
    + cp 1 x.1 * dd (Ltr.a 1).vec (F (q - 1)).2 x))

/-- The amplitude constant `4 · 4^r κ_r Cbar_r` of `Z1`. -/
@[expose] def cZ1 (kap Cbar : ℕ → ℝ) (r : ℕ) : ℝ := 4 * 4 ^ r * kap r * Cbar r

/-- Leaf condition for `Z1`, with `κ⁻¹` and `cp` in `TMem`. -/
theorem leafZ_Z1 (C : LevelData) {kinv : ℝ → ℝ} {cp : Fin 2 → ℝ → ℝ} {kap Cbar : ℕ → ℝ}
    (hkap : ∀ r, 0 ≤ kap r) (hCbar : ∀ r, 0 ≤ Cbar r)
    (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hcp : ∀ r, r ≤ C.rstar → ∀ k, TMem C.D (fun _ ↦ 1) (Cbar r * C.S.piL) r (cp k)) :
    C.TermLeafZ (C.Z1 kinv cp) (cZ1 kap Cbar) := by
  intro F q hq hI
  have hlev := hI (q - 1) (by omega)
  constructor
  · intro r hr
    have hW := hlev.memW (r + 1) (by omega)
    have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
    have hA0 : 0 ≤ Cbar r * C.S.piL := mul_nonneg (hCbar r) C.S.piL_pos.le
    have h0 := ((hW.dd_a 0).toYMem).tlift_mul (hcp r (by omega) 0) hA0
    have h1 := ((hW.dd_a 1).toYMem).tlift_mul (hcp r (by omega) 1) hA0
    have h2 := ((h0.add h1).tlift_mul (hk r (by omega)) (hkap r)).const_mul (2 / C.S.N)
    have hfun : C.Z1 kinv cp F q = fun x ↦ 2 / C.S.N * (kinv x.1 *
        (cp 0 x.1 * dd (Ltr.a 0).vec (F (q - 1)).2 x +
          cp 1 x.1 * dd (Ltr.a 1).vec (F (q - 1)).2 x)) := rfl
    rw [hfun]
    have hN := C.S.N_pos
    have hδ := C.S.delta_pos
    have hY := C.S.Ystar_pos
    have hP := C.S.piL_pos
    have hl := C.S.ellInv_pos
    have hCcal := C.K.Ccal_nonneg (q - 1) (r + 1)
    have hbr : C.S.piL * C.S.ell⁻¹ * (C.S.N * C.S.delta)⁻¹ ≤ 1 := by
      have := C.S.bracket_Z1
      refine this.trans ?_
      have h1 : (C.S.piL ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ C.S.one_le_piL)
      have h2 : C.S.N ^ (-(1 : ℝ)/8) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos C.S.one_lt_N.le (by norm_num)
      have h3 : 0 ≤ C.S.N ^ (-(1 : ℝ)/8) := Real.rpow_nonneg C.S.N_pos.le _
      nlinarith
    refine h2.retarget hwt (T := cZ1 kap Cbar r * C.ZBracket q r * C.S.Ystar * C.S.delta ^ q)
      (b := (C.K.Ccal (q - 1) (r + 1) / C.ZBracket q r) *
        (C.S.piL * C.S.ell⁻¹ * (C.S.N * C.S.delta)⁻¹)) ?_ ?_ ?_
    · unfold ampV cZ1
      have hq' : C.S.delta ^ q = C.S.delta ^ (q - 1) * C.S.delta := by
        rw [← pow_succ]; congr 1; omega
      rw [abs_of_pos (by positivity), hq']
      by_cases hZ : C.ZBracket q r = 0
      · have : C.K.Ccal (q - 1) (r + 1) = 0 := by
          have := C.ZBracket_nonneg q r
          unfold ZBracket at hZ this
          have h' := C.K.Ccal_nonneg (q - 2) (r + 2)
          split_ifs at hZ <;> linarith
        rw [this, hZ]; ring
      · have h4 : (4 : ℝ) ^ r = 2 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
        rw [h4]
        field_simp
        ring
    · have hratio : C.K.Ccal (q - 1) (r + 1) / C.ZBracket q r ≤ 1 := by
        rcases eq_or_lt_of_le (C.ZBracket_nonneg q r) with hz | hz
        · rw [← hz]; simp
        · rw [div_le_one hz]
          unfold ZBracket
          split_ifs
          · simp
          · linarith [C.K.Ccal_nonneg (q - 2) (r + 2)]
      calc _ ≤ 1 * 1 := mul_le_mul hratio hbr (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · unfold cZ1
      have := C.ZBracket_nonneg q r; have := hkap r; have := hCbar r
      positivity
  · intro hg x hs hx
    simp [Z1, (hlev.coreW (by omega) 0) x hs hx, (hlev.coreW (by omega) 1) x hs hx]

end LevelData
end AffineCore.Framework.Cascade
