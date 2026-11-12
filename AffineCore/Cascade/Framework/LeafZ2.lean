/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Levels
import AffineCore.Cascade.Framework.Brackets

/-!
# The term `Z2`

The `𝒵` term `Z2 = (σ/N) DeltaM Cm Ψ_m` at level `m + 2`, with `Ψ_m` the stream function of
level `m`, and its leaf condition `leafZ_Z2` with amplitude constant `cZ2`.
-/

public section

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

/-- The term `Z2`: zero at levels `0` and `1`, and `(σ/N) DeltaM Cm` of the stream function of
level `m` at level `m + 2`. -/
@[expose] noncomputable def LevelData.Z2 (C : LevelData) (kinv : ℝ → ℝ) (Cm : Fin 2 → Fin 2 → ℝ → ℝ)
    (F : ℕ → Pair) : ℕ → P3 → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 0
  | m + 2 => fun x ↦ C.S.sigma / C.S.N * DeltaM Cm (C.Psi kinv (F m).2) x

/-- The amplitude constant of `Z2`. -/
@[expose] noncomputable def LevelData.cZ2 (kap Cbar : ℕ → ℝ) (r : ℕ) : ℝ :=
  2 ^ (r + 2) * Cbar r * (Real.pi / 2 * 2 ^ (r + 2) * kap (r + 2))

/-- Leaf condition for `Z2`, with `κ⁻¹` and `Cm` in `TMem`. -/
theorem LevelData.leafZ_Z2 (C : LevelData) {kinv : ℝ → ℝ} {Cm : Fin 2 → Fin 2 → ℝ → ℝ}
    {kap Cbar : ℕ → ℝ} (hkap : ∀ r, 0 ≤ kap r) (hCbar : ∀ r, 0 ≤ Cbar r)
    (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hCm : ∀ r, r ≤ C.rstar → ∀ k l, TMem C.D (fun _ ↦ 1) (Cbar r * C.S.piL) r (Cm k l)) :
    C.TermLeafZ (C.Z2 kinv Cm) (LevelData.cZ2 kap Cbar) := by
  intro F q hq hI
  have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
  have hδ := C.S.delta_pos
  have hY := C.S.Ystar_pos
  match q, hq with
  | 1, _ =>
    have hfun : C.Z2 kinv Cm F 1 = fun _ ↦ 0 := rfl
    rw [hfun]
    refine ⟨fun r _ ↦ YMem.zero ?_ hwt, fun _ x _ _ ↦ rfl⟩
    unfold LevelData.cZ2
    have := C.ZBracket_nonneg 1 r; have := hkap (r + 2); have := hCbar r
    positivity
  | m + 2, _ =>
    have hlev := hI m (by omega)
    constructor
    · intro r hr
      have hW := hlev.memW (r + 2) (by omega)
      have hA0 : 0 ≤ Cbar r * C.S.piL := mul_nonneg (hCbar r) C.S.piL_pos.le
      have hΨ := (C.psi_mem (hk (r + 2) (by omega)) (hkap (r + 2)) hW).toYMem
      have h2 := (hΨ.DeltaM' (hCm r (by omega)) hA0).const_mul (C.S.sigma / C.S.N)
      have hfun : C.Z2 kinv Cm F (m + 2)
          = fun x ↦ C.S.sigma / C.S.N * DeltaM Cm (C.Psi kinv (F m).2) x := rfl
      rw [hfun]
      have hN := C.S.N_pos
      have hσ := C.S.sigma_pos
      have hP := C.S.piL_pos
      have hl := C.S.ellInv_pos
      have hkr := hkap (r + 2)
      have hCr := hCbar r
      have hCcal := C.K.Ccal_nonneg m (r + 2)
      have hbr : C.S.piL * C.S.ell⁻¹ ^ 2 * (C.S.N ^ 2)⁻¹ * (C.S.delta ^ 2)⁻¹ ≤ 1 := by
        refine C.S.bracket_Z2.trans ?_
        have h1 : (C.S.piL ^ 7)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ C.S.one_le_piL)
        have h2 : C.S.N ^ (-(1 : ℝ)/4) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos C.S.one_lt_N.le (by norm_num)
        have h3 : 0 ≤ C.S.N ^ (-(1 : ℝ)/4) := Real.rpow_nonneg C.S.N_pos.le _
        calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h3 zero_le_one
          _ = 1 := one_mul 1
      have hZle : C.K.Ccal m (r + 2) ≤ C.ZBracket (m + 2) r := by
        simpa using C.Ccal_le_ZBracket_two (m + 2) r (by omega)
      refine h2.retarget hwt
        (T := LevelData.cZ2 kap Cbar r * C.ZBracket (m + 2) r * C.S.Ystar * C.S.delta ^ (m + 2))
        (b := (C.K.Ccal m (r + 2) / C.ZBracket (m + 2) r)
          * (C.S.piL * C.S.ell⁻¹ ^ 2 * (C.S.N ^ 2)⁻¹ * (C.S.delta ^ 2)⁻¹)) ?_ ?_ ?_
      · unfold LevelData.ampV LevelData.cZ2
        rw [abs_of_pos (by positivity)]
        by_cases hZ : C.ZBracket (m + 2) r = 0
        · have : C.K.Ccal m (r + 2) = 0 := le_antisymm (hZ ▸ hZle) hCcal
          rw [this, hZ]; ring
        · field_simp
          ring
      · have hratio : C.K.Ccal m (r + 2) / C.ZBracket (m + 2) r ≤ 1 := by
          rcases eq_or_lt_of_le (C.ZBracket_nonneg (m + 2) r) with hz | hz
          · rw [← hz]; simp
          · rw [div_le_one hz]; exact hZle
        calc _ ≤ 1 * 1 := mul_le_mul hratio hbr (by positivity) zero_le_one
          _ = 1 := one_mul 1
      · unfold LevelData.cZ2
        have := C.ZBracket_nonneg (m + 2) r
        positivity
    · intro hg x hs hx
      have hW := hlev.memW 0 (by omega)
      have hψ : ∀ k l : Fin 2,
          FlatCore C.D (dd (Ltr.a k).vec (dd (Ltr.a l).vec (C.Psi kinv (F m).2))) :=
        fun k l ↦ (C.psi_core (hk 0 (by omega)) hW (hlev.coreW (by omega)) l).dd (Ltr.a k).vec
      simp [LevelData.Z2, DeltaM, fun k l ↦ hψ k l x hs hx]

end AffineCore.Framework.Cascade
