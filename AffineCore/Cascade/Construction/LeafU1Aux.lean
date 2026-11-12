/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Coefficients

import AffineCore.Cascade.Framework.Levels
import AffineCore.Cascade.Framework.Brackets
public import AffineCore.Cascade.Framework.LevelsParity
import AffineCore.Cascade.Construction.LeafT1Aux

/-!
# The `U1` leaf of the cascade

The vorticity source of a level is `U1 + ... + U5`. The term `termU1` is the time derivative of the
mixed correction `termU1core`, which is `2 / N` times `kinv` times the derivative of the vorticity
one level down along the mixed coefficients `cp`. `termU1_leafS` puts it in the level class
`TermLeafS` with row constants `constU1`, and `termU1_parity` gives it the parity of a vorticity
source of its level (`TermParityOmega`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.LeafU1Aux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The `U1` term of the vorticity source at level `n`: the time derivative of the mixed correction
built from the vorticity of level `n - 1`. -/
@[expose]
def termU1 (C : Framework.Cascade.LevelData) (kinv : ℝ → ℝ) (cp : Fin 2 → ℝ → ℝ) (F : ℕ → Pair)
    (n : ℕ) : P3 → ℝ :=
  dd Ltr.t.vec (fun x ↦ (2 / C.S.N) * (kinv x.1 * (cp 0 x.1 * dd (Ltr.a 0).vec (F (n - 1)).2 x
    + cp 1 x.1 * dd (Ltr.a 1).vec (F (n - 1)).2 x)))

/-- The row constants of the `U1` leaf at order `r`, built from the bounds `kap (r + 1)` on `kinv`
and `Cbar (r + 1)` on the mixed coefficients. -/
@[expose] def constU1 (kap Cbar : ℕ → ℝ) (r : ℕ) : ℝ := 4 * 4 ^ (r + 1) * kap (r + 1) * Cbar (r + 1)

/-- The `U1` term obeys the leaf bound `TermLeafS` with row constants `constU1 kap Cbar`, when
`kinv` lies in the time class with amplitude `kap r` and each `cp k` with amplitude `Cbar r * piL`,
for all orders `r ≤ rstar`. The time derivative costs one factor `piL`, and the term vanishes on the
flat core because the slow derivatives of the vorticity do. -/
theorem termU1_leafS (C : Framework.Cascade.LevelData) {kinv : ℝ → ℝ} {cp : Fin 2 → ℝ → ℝ}
    {kap Cbar : ℕ → ℝ}
    (hkap : ∀ r, 0 ≤ kap r) (hCbar : ∀ r, 0 ≤ Cbar r)
    (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hcp : ∀ r, r ≤ C.rstar → ∀ k, TMem C.D (fun _ ↦ 1) (Cbar r * C.S.piL) r (cp k)) :
    C.TermLeafS (termU1 C kinv cp) (constU1 kap Cbar) := by
  intro F n hn hI _
  have hlev := hI (n - 1) (by omega)
  constructor
  · intro r hr
    have hW := hlev.memW (r + 2) (by omega)
    have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
    have hA0 : 0 ≤ Cbar (r + 1) * C.S.piL := mul_nonneg (hCbar (r + 1)) C.S.piL_pos.le
    have h0 := ((hW.dd_a 0).toYMem).tlift_mul (hcp (r + 1) (by omega) 0) hA0
    have h1 := ((hW.dd_a 1).toYMem).tlift_mul (hcp (r + 1) (by omega) 1) hA0
    have h2 := ((h0.add h1).tlift_mul (hk (r + 1) (by omega)) (hkap (r + 1))).const_mul (2 / C.S.N)
    have h3 := h2.dd_t
    have hfun : termU1 C kinv cp F n = dd Ltr.t.vec (fun x ↦ 2 / C.S.N * (kinv x.1 *
        (cp 0 x.1 * dd (Ltr.a 0).vec (F (n - 1)).2 x +
          cp 1 x.1 * dd (Ltr.a 1).vec (F (n - 1)).2 x))) := rfl
    rw [hfun]
    have hN := C.S.N_pos
    have hδ := C.S.delta_pos
    have hY := C.S.Ystar_pos
    have hP := C.S.piL_pos
    have hl' := C.S.ell_pos
    have hCcal := C.K.Ccal_nonneg (n - 1) (r + 2)
    have hbr : C.S.piL * (C.S.piL * C.S.ell⁻¹) * C.S.N⁻¹ * C.S.delta⁻¹ * C.S.piL ^ 2 ≤ 1 :=
      C.S.bracket_U1.trans (Real.rpow_le_one_of_one_le_of_nonpos C.S.one_lt_N.le (by norm_num))
    have hmn : n - 1 + 1 = n := by omega
    refine h3.retarget hwt (T := constU1 kap Cbar r * C.ampS (n - 1) r)
      (b := (C.K.Ccal (n - 1) (r + 2) / C.SBracket (n - 1) r)
        * (C.S.piL * (C.S.piL * C.S.ell⁻¹) * C.S.N⁻¹ * C.S.delta⁻¹ * C.S.piL ^ 2)) ?_ ?_ ?_
    · unfold LevelData.ampV LevelData.ampS constU1
      rw [hmn, abs_of_pos (by positivity)]
      have hq' : C.S.delta ^ n = C.S.delta ^ (n - 1) * C.S.delta := by grind
      rw [hq']
      by_cases hB : C.SBracket (n - 1) r = 0
      · have : C.K.Ccal (n - 1) (r + 2) = 0 :=
          le_antisymm (hB ▸ C.Ccal_le_SBracket_one (n - 1) r) hCcal
        rw [this, hB]; ring
      · have h4 : (4 : ℝ) ^ (r + 1) = 2 ^ (r + 1) * 2 ^ (r + 1) := by rw [← mul_pow]; norm_num
        rw [h4]
        field_simp
        ring
    · have hratio : C.K.Ccal (n - 1) (r + 2) / C.SBracket (n - 1) r ≤ 1 := by
        rcases eq_or_lt_of_le (C.SBracket_nonneg (n - 1) r) with hz | hz
        · rw [← hz]; simp
        · rw [div_le_one hz]; exact C.Ccal_le_SBracket_one (n - 1) r
      calc _ ≤ 1 * 1 := mul_le_mul hratio hbr (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · unfold constU1
      have := C.ampS_nonneg (n - 1) r; have := hkap (r + 1); have := hCbar (r + 1)
      positivity
  · intro hg
    have hin : FlatCore C.D (fun x ↦ 2 / C.S.N * (kinv x.1 *
        (cp 0 x.1 * dd (Ltr.a 0).vec (F (n - 1)).2 x +
          cp 1 x.1 * dd (Ltr.a 1).vec (F (n - 1)).2 x))) :=
      fun x hs hx ↦ by simp [(hlev.coreW (by omega) 0) x hs hx, (hlev.coreW (by omega) 1) x hs hx]
    exact hin.dd Ltr.t.vec

/-- The mixed correction under the time derivative of `U1`: `2 / N` times `kinv` times the
derivative of the vorticity of level `n - 1` along `cp`. -/
def termU1core (C : Framework.Cascade.LevelData) (kinv : ℝ → ℝ) (cp : Fin 2 → ℝ → ℝ)
    (F : ℕ → Pair) (n : ℕ) :
    P3 → ℝ :=
  fun x ↦ (2 / C.S.N) * (kinv x.1 * (cp 0 x.1 * dd (Ltr.a 0).vec (F (n - 1)).2 x
    + cp 1 x.1 * dd (Ltr.a 1).vec (F (n - 1)).2 x))

/-- `termU1` is the time derivative of `termU1core`. -/
private theorem termU1_eq (C : Framework.Cascade.LevelData) (kinv : ℝ → ℝ) (cp : Fin 2 → ℝ → ℝ)
    (F : ℕ → Pair) (n : ℕ) :
    termU1 C kinv cp F n = dd Ltr.t.vec (termU1core C kinv cp F n) := rfl

/-- `-epsSign (n - 1) = epsSign n` for `n ≥ 1`. -/
private theorem U1_neg_lsign_pred (n : ℕ) (hn : 1 ≤ n) :
    -Cascade.epsSign (n - 1) = Cascade.epsSign n := by
  rw [LeafT1Aux.lsign_pred_T1 hn, neg_neg]

/-- The mixed correction keeps the parity under `s ↦ -s` of the vorticity one level down. -/
private theorem termU1core_sParity (C : Framework.Cascade.LevelData) (kinv : ℝ → ℝ)
    (cp : Fin 2 → ℝ → ℝ) {F : ℕ → Pair}
    {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) (hW : HasParity sNegL ε (F (n - 1)).2) :
    HasParity sNegL ε (termU1core C kinv cp F n) := by
  have h0 := hW.dd_fixed sNegL_sNegL hε (sNegL_vec_a 0)
  have h1 := hW.dd_fixed sNegL_sNegL hε (sNegL_vec_a 1)
  intro x
  have e0 := h0 x
  have e1 := h1 x
  simp only [termU1core]
  rw [e0, e1]
  simp only [sNegL_apply, smul_eq_mul]
  ring

/-- The mixed correction reverses the parity under `a ↦ -a` of the vorticity one level down, since
it takes one slow derivative. -/
private theorem termU1core_aParity (C : Framework.Cascade.LevelData) (kinv : ℝ → ℝ)
    (cp : Fin 2 → ℝ → ℝ) {F : ℕ → Pair}
    {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) (hW : HasParity aNegL ε (F (n - 1)).2) :
    HasParity aNegL (-ε) (termU1core C kinv cp F n) := by
  have h0 := hW.dd_reversed aNegL_aNegL hε (aNegL_vec_a 0)
  have h1 := hW.dd_reversed aNegL_aNegL hε (aNegL_vec_a 1)
  intro x
  have e0 := h0 x
  have e1 := h1 x
  simp only [termU1core]
  rw [e0, e1]
  simp only [aNegL_apply, smul_eq_mul]
  ring

/-- The mixed correction is `2π` periodic in `s` when the vorticity one level down is. -/
private theorem termU1core_periodic (C : Framework.Cascade.LevelData) (kinv : ℝ → ℝ)
    (cp : Fin 2 → ℝ → ℝ) {F : ℕ → Pair}
    {n : ℕ} (hW : SPeriodic (F (n - 1)).2) : SPeriodic (termU1core C kinv cp F n) := by
  intro x
  simp only [termU1core]
  rw [(hW.dd (Ltr.a 0).vec) x, (hW.dd (Ltr.a 1).vec) x]
  simp [sPer]

/-- At level `n ≥ 1` the `U1` term has sign `epsSign n` under `s ↦ -s`, given the parities of the
earlier levels. -/
private theorem termU1_sParity (C : Framework.Cascade.LevelData) (kinv : ℝ → ℝ) (cp : Fin 2 → ℝ → ℝ)
    (F : ℕ → Pair) (n : ℕ)
    (hn : 1 ≤ n) (hP : ∀ j < n, LevelData.ParityOK F j) :
    HasParity sNegL (Cascade.epsSign n) (termU1 C kinv cp F n) := by
  have hW : HasParity sNegL (Cascade.epsSign n) (F (n - 1)).2 := by
    rw [← U1_neg_lsign_pred n hn]; exact (hP (n - 1) (by omega)).sW
  rw [termU1_eq]
  exact (termU1core_sParity C kinv cp (LeafT1Aux.lsign_ne_zero_T1 n) hW).dd_fixed sNegL_sNegL
      (LeafT1Aux.lsign_ne_zero_T1 n) sNegL_vec_t

/-- At level `n ≥ 1` the `U1` term has sign `epsSign n` under `a ↦ -a`, given the parities of the
earlier levels. -/
private theorem termU1_aParity (C : Framework.Cascade.LevelData) (kinv : ℝ → ℝ) (cp : Fin 2 → ℝ → ℝ)
    (F : ℕ → Pair) (n : ℕ)
    (hn : 1 ≤ n) (hP : ∀ j < n, LevelData.ParityOK F j) :
    HasParity aNegL (Cascade.epsSign n) (termU1 C kinv cp F n) := by
  have hW : HasParity aNegL (Cascade.epsSign (n - 1)) (F (n - 1)).2 := (hP (n - 1) (by omega)).aW
  have hc := termU1core_aParity C kinv cp (LeafT1Aux.lsign_ne_zero_T1 (n - 1)) hW
  rw [U1_neg_lsign_pred n hn] at hc
  rw [termU1_eq]
  exact hc.dd_fixed aNegL_aNegL (LeafT1Aux.lsign_ne_zero_T1 n) aNegL_vec_t

/-- The `U1` term is `2π` periodic in `s` when the vorticity of level `n - 1` is. -/
private theorem termU1_periodic (C : Framework.Cascade.LevelData) (kinv : ℝ → ℝ)
    (cp : Fin 2 → ℝ → ℝ) (F : ℕ → Pair) (n : ℕ)
    (hW : SPeriodic (F (n - 1)).2) : SPeriodic (termU1 C kinv cp F n) := by
  rw [termU1_eq]; exact (termU1core_periodic C kinv cp hW).dd Ltr.t.vec

/-- The two parities and the periodicity of the `U1` term at level `n ≥ 1`, given the parities of
the earlier levels and the periodicity of the vorticity of level `n - 1`. -/
private theorem termU1_parity_of_periodic (C : Framework.Cascade.LevelData) (kinv : ℝ → ℝ)
    (cp : Fin 2 → ℝ → ℝ) (F : ℕ → Pair)
    (n : ℕ) (hn : 1 ≤ n) (hP : ∀ j < n, LevelData.ParityOK F j) (hW : SPeriodic (F (n - 1)).2) :
    HasParity sNegL (Cascade.epsSign n) (termU1 C kinv cp F n) ∧
    HasParity aNegL (Cascade.epsSign n) (termU1 C kinv cp F n)
      ∧ SPeriodic (termU1 C kinv cp F n) :=
  ⟨termU1_sParity C kinv cp F n hn hP, termU1_aParity C kinv cp F n hn hP,
    termU1_periodic C kinv cp F n hW⟩

/-- The `U1` term has the parity and periodicity of a vorticity source of its level
(`TermParityOmega`). -/
theorem termU1_parity (C : Framework.Cascade.LevelData) (kinv : ℝ → ℝ) (cp : Fin 2 → ℝ → ℝ)
    (Z : (ℕ → Pair) → ℕ → P3 → ℝ) : LevelData.TermParityOmega Z (termU1 C kinv cp) :=
  fun F n hn hP _ ↦ termU1_parity_of_periodic C kinv cp F n hn hP (hP (n - 1) (by omega)).pW

end AffineCore.Construction.Cascade.LeafU1Aux
