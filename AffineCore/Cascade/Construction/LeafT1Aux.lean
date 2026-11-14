/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Coefficients

public import AffineCore.Cascade.Framework.LevelsParity
import AffineCore.Cascade.Framework.Brackets

/-!
# The `T1` leaf of the cascade

The temperature source of a level is `T1 + T2 + T3`. The background term `termT1` pairs the
background gradient `Gt` with the stream functions of the slow derivatives of the vorticity one
level down. `leafS_T1` puts it in the level class `TermLeafS` with row constants `cT1`, and
`parity_T1` gives it the parity of a temperature of its level (`TermParityTheta`). The parity lemmas
for the stream function `C.Psi` (`psiA_T1`, `psiS_T1`, `psiPer_T1`) are reused by the other leaves.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.LeafT1Aux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The background term of the temperature source at level `n`:
`-Gt₀ Psi (∂_a₁ W) + Gt₁ Psi (∂_a₀ W)`, with `W` the vorticity of level `n - 1`. -/
@[expose]
def termT1 (C : LevelData) (kinv : ℝ → ℝ) (Gt : Fin 2 → ℝ → ℝ) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ -(Gt 0 x.1 * C.Psi kinv (dd (Ltr.a 1).vec (F (n - 1)).2) x)
    + Gt 1 x.1 * C.Psi kinv (dd (Ltr.a 0).vec (F (n - 1)).2) x

/-- The row constants of the `T1` leaf at order `r`, built from the bound `kap (r + 1)` on `kinv`
and the bound `Cbar r` on the gradient coefficients `Gt`. -/
@[expose]
def cT1 (kap Cbar : ℕ → ℝ) (r : ℕ) : ℝ := 2 * 2 ^ r * Cbar r * (π / 2 * 2 ^ (r + 1) * kap (r + 1))

/-- The `T1` term obeys the leaf bound `TermLeafS` with row constants `cT1 kap Cbar`, when `kinv`
lies in the time class with amplitude `kap r` and each `Gt k` with amplitude `Cbar r * piL²`, for
all orders `r ≤ rstar`. The bound comes from the class bound of the vorticity one level down through
`psi_mem`, and the term vanishes on the flat core by `psi_core`. -/
theorem leafS_T1 (C : LevelData) {kinv : ℝ → ℝ} {Gt : Fin 2 → ℝ → ℝ} {kap Cbar : ℕ → ℝ}
    (hkap : ∀ r, 0 ≤ kap r) (hCbar : ∀ r, 0 ≤ Cbar r)
    (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hG : ∀ r, r ≤ C.rstar → ∀ k, TMem C.D (fun _ ↦ 1) (Cbar r * C.S.piL ^ 2) r (Gt k)) :
    C.TermLeafS (termT1 C kinv Gt) (cT1 kap Cbar) := by
  intro F n hn hI _
  have hlev := hI (n - 1) (by omega)
  constructor
  · intro r hr
    have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
    have hW : Y0Mem C.D C.S.wt (C.ampV (n - 1) (r + 2)) (r + 2) (F (n - 1)).2 :=
      hlev.memW (r + 2) (by omega)
    have hΨ : ∀ k : Fin 2, YMem C.D C.S.wt
        (π / 2 * 2 ^ (r + 1) * kap (r + 1) * (C.D.ell⁻¹ * C.ampV (n - 1) (r + 2))
          / (C.S.N * C.S.sigma)) r (C.Psi kinv (dd (Ltr.a k).vec (F (n - 1)).2)) := fun k ↦
      (C.psi_mem (hk (r + 1) (by omega)) (hkap (r + 1)) (hW.dd_a k)).toYMem.mono hwt le_rfl
        (by omega)
    have hA0 : 0 ≤ Cbar r * C.S.piL ^ 2 := mul_nonneg (hCbar r) (pow_nonneg C.S.piL_pos.le _)
    have h1 := ((hΨ 1).tlift_mul (hG r (by omega) 0) hA0).neg
    have h0 := (hΨ 0).tlift_mul (hG r (by omega) 1) hA0
    have h2 := h1.add h0
    have hfun : termT1 C kinv Gt F n = fun x ↦
        -(Gt 0 x.1 * C.Psi kinv (dd (Ltr.a 1).vec (F (n - 1)).2) x)
          + Gt 1 x.1 * C.Psi kinv (dd (Ltr.a 0).vec (F (n - 1)).2) x := rfl
    rw [hfun]
    have hN := C.S.N_pos
    have hσ := C.S.sigma_pos
    have hδ := C.S.delta_pos
    have hY := C.S.Ystar_pos
    have hP := C.S.piL_pos
    have hl := C.S.ellInv_pos
    have hCcal := C.K.Ccal_nonneg (n - 1) (r + 2)
    have hbr : C.S.piL ^ 2 * (C.S.piL ^ 2 * C.S.ell⁻¹) * (C.S.N * C.S.sigma * C.S.delta)⁻¹ ≤ 1 :=
      C.S.bracket_T1.trans (Real.rpow_le_one_of_one_le_of_nonpos C.S.one_lt_N.le (by norm_num))
    have hmn : n - 1 + 1 = n := by omega
    refine h2.retarget hwt (T := cT1 kap Cbar r * C.ampS (n - 1) r)
      (b := (C.K.Ccal (n - 1) (r + 2) / C.SBracket (n - 1) r)
        * (C.S.piL ^ 2 * (C.S.piL ^ 2 * C.S.ell⁻¹) * (C.S.N * C.S.sigma * C.S.delta)⁻¹)) ?_ ?_ ?_
    · unfold LevelData.ampV LevelData.ampS cT1
      rw [hmn]
      have hq' : C.S.delta ^ n = C.S.delta ^ (n - 1) * C.S.delta := by grind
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
    · unfold cT1
      have := C.ampS_nonneg (n - 1) r; have := hCbar r; have := hkap (r + 1)
      positivity
  · intro hg x hs hx
    have e0 := (hlev.coreW (by omega) 0).sAnti x hs hx
    have e1 := (hlev.coreW (by omega) 1).sAnti x hs hx
    simp [termT1, LevelGeom.Psi, e0, e1]

/-- The level sign `epsSign j = (-1)^j` is never zero. -/
theorem lsign_ne_zero_T1 (j : ℕ) : Cascade.epsSign j ≠ 0 := by
  rcases lsign_cases j with h | h <;> rw [h] <;> norm_num

/-- `epsSign (n - 1) = -epsSign n` for `n ≥ 1`. -/
theorem lsign_pred_T1 {n : ℕ} (hn : 1 ≤ n) : Cascade.epsSign (n - 1) = -Cascade.epsSign n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Cascade.epsSign, pow_succ]

/-- The stream function `C.Psi kinv` keeps the parity under `a ↦ -a`. -/
theorem psiA_T1 (C : LevelData) (kinv : ℝ → ℝ) {ε : ℝ} {φ : P3 → ℝ}
    (h : HasParity aNegL ε φ) : HasParity aNegL ε (C.Psi kinv φ) := by
  intro x
  have h1 := aParity_sAnti h x
  simp only [aNegL_apply, smul_eq_mul] at h1
  simp only [LevelGeom.Psi, aNegL_apply, smul_eq_mul, h1]
  ring

/-- The stream function `C.Psi kinv` of an `s` periodic function reverses its parity under `s ↦ -s`,
since the `s` antiderivative does. -/
theorem psiS_T1 (C : LevelData) (kinv : ℝ → ℝ) {ε : ℝ} {φ : P3 → ℝ}
    (h : HasParity sNegL ε φ) (hper : SPeriodic φ) : HasParity sNegL (-ε) (C.Psi kinv φ) := by
  intro x
  have h1 := sParity_sAnti h hper x
  simp only [sNegL_apply, smul_eq_mul] at h1
  simp only [LevelGeom.Psi, sNegL_apply, smul_eq_mul, h1]
  ring

/-- The stream function of an `s` periodic function is `s` periodic. -/
theorem psiPer_T1 (C : LevelData) (kinv : ℝ → ℝ) {φ : P3 → ℝ} (hper : SPeriodic φ) :
    SPeriodic (C.Psi kinv φ) := by
  intro x
  have h1 : (x + sPer).1 = x.1 := by simp [sPer]
  simp only [LevelGeom.Psi, sAnti_periodic hper x, h1]

/-- At level `n ≥ 1` the `T1` term has sign `epsSign n` under `a ↦ -a`, given the parities of the
earlier levels. -/
private theorem aParity_T1 (C : LevelData) (kinv : ℝ → ℝ) (Gt : Fin 2 → ℝ → ℝ) {F : ℕ → Pair}
    {n : ℕ} (hn : 1 ≤ n) (hP : ∀ j < n, LevelData.ParityOK F j) :
    HasParity aNegL (Cascade.epsSign n) (termT1 C kinv Gt F n) := by
  have hW := (hP (n - 1) (by omega)).aW
  have hd : ∀ k : Fin 2,
      HasParity aNegL (Cascade.epsSign n) (C.Psi kinv (dd (Ltr.a k).vec (F (n - 1)).2)) := by
    intro k
    have h1 := hW.dd_reversed aNegL_aNegL (lsign_ne_zero_T1 _) (aNegL_vec_a k)
    rw [lsign_pred_T1 hn, neg_neg] at h1
    exact psiA_T1 C kinv h1
  have h := (((HasParity.of_t aNegL (fun x ↦ by simp) (Gt 0)).mul (hd 1)).neg').add
    ((HasParity.of_t aNegL (fun x ↦ by simp) (Gt 1)).mul (hd 0))
  rw [one_mul] at h
  exact h

/-- At level `n ≥ 1` the `T1` term has sign `-epsSign n` under `s ↦ -s`, given the parities of the
earlier levels and the periodicity of the vorticity of level `n - 1`. -/
private theorem sParity_T1 (C : LevelData) (kinv : ℝ → ℝ) (Gt : Fin 2 → ℝ → ℝ) {F : ℕ → Pair}
    {n : ℕ} (hn : 1 ≤ n) (hP : ∀ j < n, LevelData.ParityOK F j) (hper : SPeriodic (F (n - 1)).2) :
    HasParity sNegL (-Cascade.epsSign n) (termT1 C kinv Gt F n) := by
  have hW := (hP (n - 1) (by omega)).sW
  have hd : ∀ k : Fin 2,
      HasParity sNegL (-Cascade.epsSign n) (C.Psi kinv (dd (Ltr.a k).vec (F (n - 1)).2)) := by
    intro k
    have h1 := hW.dd_fixed sNegL_sNegL (neg_ne_zero.2 (lsign_ne_zero_T1 _)) (sNegL_vec_a k)
    have h2 := psiS_T1 C kinv h1 (hper.dd _)
    rw [lsign_pred_T1 hn, neg_neg] at h2
    exact h2
  have h := (((HasParity.of_t sNegL (fun x ↦ by simp) (Gt 0)).mul (hd 1)).neg').add
    ((HasParity.of_t sNegL (fun x ↦ by simp) (Gt 1)).mul (hd 0))
  rw [one_mul] at h
  exact h

/-- The `T1` term is `2π` periodic in `s` when the vorticity of level `n - 1` is. -/
private theorem periodic_T1 (C : LevelData) (kinv : ℝ → ℝ) (Gt : Fin 2 → ℝ → ℝ) {F : ℕ → Pair}
    {n : ℕ} (hper : SPeriodic (F (n - 1)).2) : SPeriodic (termT1 C kinv Gt F n) := by
  have hd : ∀ k : Fin 2, SPeriodic (C.Psi kinv (dd (Ltr.a k).vec (F (n - 1)).2)) :=
    fun k ↦ psiPer_T1 C kinv (hper.dd _)
  intro x
  have h1 : (x + sPer).1 = x.1 := by simp [sPer]
  simp only [termT1, hd 1 x, hd 0 x, h1]

/-- The `T1` term has the parity and periodicity of a temperature of its level (`TermParityTheta`).
-/
theorem parity_T1 (C : LevelData) (kinv : ℝ → ℝ) (Gt : Fin 2 → ℝ → ℝ)
    (Z : (ℕ → Pair) → ℕ → P3 → ℝ) : LevelData.TermParityTheta Z (termT1 C kinv Gt) :=
  fun F n hn hP _ ↦
  ⟨sParity_T1 C kinv Gt hn hP (hP (n - 1) (by omega)).pW, aParity_T1 C kinv Gt hn hP,
    periodic_T1 C kinv Gt (hP (n - 1) (by omega)).pW⟩

end AffineCore.Construction.Cascade.LeafT1Aux
