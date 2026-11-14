/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.LevelsParity
import AffineCore.Cascade.Framework.Brackets
import AffineCore.Cascade.Construction.LeafT1Aux
import AffineCore.Cascade.Construction.LeafU5Aux
import AffineCore.Cascade.Framework.LeafParity
import AffineCore.Cascade.Construction.Lem56COpsAux

/-!
# The `U2` leaf of the cascade

The vorticity source of a level is a sum of five terms `U1` to `U5`. The term `termU2` is the time
derivative of the metric part `DeltaM Cm` of the Laplacian, applied to the stream function of the
vorticity two levels down, and scaled by `σ / N`.

`leafS_U2_guarded` puts it in the level class `TermLeafS` with row constants `rowU2`, and
`parity_U2` gives it the parity and the `2π` periodicity in `s` of its level. Both feed the leaf
family of the cascade lemma through `U2_eq` in `Builders.lean`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.LeafU2Aux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The `U2` term of the vorticity source. It is zero at levels 0 and 1, and at level `m + 2` it is
`σ / N` times the `t` derivative of `DeltaM Cm` applied to `C.Psi kinv` of the vorticity part of
level `m`. -/
@[expose] def termU2 (C : LevelData) (Cm : Fin 2 → Fin 2 → ℝ → ℝ) (kinv : ℝ → ℝ) (F : ℕ → Pair) :
    ℕ → P3 → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 0
  | m + 2 => fun x ↦ C.S.sigma / C.S.N * dd Ltr.t.vec (DeltaM Cm (C.Psi kinv (F m).2)) x

/-- The row constants of the `U2` leaf at order `r`, built from the bound `kap (r + 3)` on the
inverse coefficient `kinv` and the bound `Cbar (r + 1)` on the metric coefficients `Cm`. -/
@[expose] def rowU2 (kap Cbar : ℕ → ℝ) (r : ℕ) : ℝ :=
  2 ^ (r + 3) * Cbar (r + 1) * (π / 2 * 2 ^ (r + 3) * kap (r + 3))

/-- The `U2` term obeys the leaf bound `TermLeafS` with row constants `rowU2 kap Cbar`, when `kinv`
lies in the time class with amplitude `kap r` and every `Cm k l` with amplitude `Cbar r * piL`, for
all orders `r ≤ rstar`. At level `m + 2` the bound comes from the class bound of the vorticity of
level `m` and the scale inequality `bracket_U2`, and the term vanishes on the flat core because the
stream function does. -/
theorem leafS_U2_guarded (C : LevelData) {Cm : Fin 2 → Fin 2 → ℝ → ℝ} {kinv : ℝ → ℝ}
    {kap Cbar : ℕ → ℝ} (hkap : ∀ r, 0 ≤ kap r) (hCbar : ∀ r, 0 ≤ Cbar r)
    (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hC : ∀ r, r ≤ C.rstar → ∀ k l, TMem C.D (fun _ ↦ 1) (Cbar r * C.S.piL) r (Cm k l)) :
    C.TermLeafS (termU2 C Cm kinv) (rowU2 kap Cbar) := by
  intro F n hn hI hZ
  have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
  cases n with
  | zero => exact absurd hn (by omega)
  | succ n =>
  cases n with
  | zero =>
    refine ⟨fun r _ ↦ ?_, fun _ x _ _ ↦ rfl⟩
    have hT : 0 ≤ rowU2 kap Cbar r * C.ampS (0 + 1 - 1) r := by
      unfold rowU2
      have := C.ampS_nonneg (0 + 1 - 1) r; have := hkap (r + 3); have := hCbar (r + 1)
      positivity
    exact YMem.zero hT hwt
  | succ m =>
  have hlev := hI m (by omega)
  have hfun : termU2 C Cm kinv F (m + 1 + 1)
      = fun x ↦ C.S.sigma / C.S.N * dd Ltr.t.vec (DeltaM Cm (C.Psi kinv (F m).2)) x := rfl
  refine ⟨fun r hr ↦ ?_, fun hg ↦ ?_⟩
  · have hW : Y0Mem C.D C.S.wt (C.ampV m (r + 3)) (r + 3) (F m).2 := hlev.memW (r + 3) (by omega)
    have hN := C.S.N_pos
    have hσ := C.S.sigma_pos
    have hδ := C.S.delta_pos
    have hY := C.S.Ystar_pos
    have hP := C.S.piL_pos
    have hl := C.S.ellInv_pos
    have hCcal := C.K.Ccal_nonneg m (r + 3)
    have hA0 : 0 ≤ Cbar (r + 1) * C.S.piL := mul_nonneg (hCbar _) C.S.piL_pos.le
    have hΨ := C.psi_mem (hk (r + 3) (by omega)) (hkap (r + 3)) hW
    have h6 := ((hΨ.toYMem.DeltaM' (hC (r + 1) (by omega)) hA0).dd_t).const_mul
      (C.S.sigma / C.S.N)
    rw [hfun, Nat.add_sub_cancel]
    have hbr : C.S.piL ^ 2 * C.S.ell⁻¹ ^ 2 * (C.S.N ^ 2)⁻¹ * (C.S.delta ^ 2)⁻¹ * C.S.piL ^ 2 ≤ 1 :=
      C.S.bracket_U2.trans
        ((mul_le_of_le_one_left (Real.rpow_nonneg C.S.N_pos.le _)
          (inv_le_one_of_one_le₀ (one_le_pow₀ C.S.one_le_piL))).trans
        (Real.rpow_le_one_of_one_le_of_nonpos C.S.one_lt_N.le (by norm_num)))
    refine h6.retarget hwt (T := rowU2 kap Cbar r * C.ampS (m + 1) r)
      (b := (C.K.Ccal m (r + 3) / C.SBracket (m + 1) r)
        * (C.S.piL ^ 2 * C.S.ell⁻¹ ^ 2 * (C.S.N ^ 2)⁻¹ * (C.S.delta ^ 2)⁻¹ * C.S.piL ^ 2)) ?_ ?_ ?_
    · unfold LevelData.ampV LevelData.ampS rowU2
      rw [abs_of_pos (div_pos hσ hN)]
      by_cases hB : C.SBracket (m + 1) r = 0
      · have hle := C.Ccal_le_SBracket_two (m + 1) r (by omega)
        rw [Nat.add_sub_cancel, hB] at hle
        have : C.K.Ccal m (r + 3) = 0 := le_antisymm hle hCcal
        rw [this, hB]; ring
      · field_simp
        ring
    · have hratio : C.K.Ccal m (r + 3) / C.SBracket (m + 1) r ≤ 1 := by
        rcases eq_or_lt_of_le (C.SBracket_nonneg (m + 1) r) with hz | hz
        · rw [← hz]; simp
        · rw [div_le_one hz]
          have hle := C.Ccal_le_SBracket_two (m + 1) r (by omega)
          rwa [Nat.add_sub_cancel] at hle
      calc _ ≤ 1 * 1 := mul_le_mul hratio hbr (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · unfold rowU2
      have := C.ampS_nonneg (m + 1) r; have := hkap (r + 3); have := hCbar (r + 1)
      positivity
  · have hW : Y0Mem C.D C.S.wt (C.ampV m 0) 0 (F m).2 := hlev.memW 0 (by omega)
    have hΨ : ∀ l, FlatCore C.D (dd (Ltr.a l).vec (C.Psi kinv (F m).2)) :=
      C.psi_core (hk 0 (Nat.zero_le _)) hW (hlev.coreW (by omega))
    have hΔ : FlatCore C.D (DeltaM Cm (C.Psi kinv (F m).2)) := by
      intro x hs hx
      have h2 : ∀ k l, dd (Ltr.a k).vec (dd (Ltr.a l).vec (C.Psi kinv (F m).2)) x = 0 :=
        fun k l ↦ ((hΨ l).dd (Ltr.a k).vec) x hs hx
      simp [DeltaM, h2]
    rw [hfun]
    exact (hΔ.dd Ltr.t.vec).const_mul (C.S.sigma / C.S.N)

open AffineCore.Framework.Cascade.LevelData

/-- The `U2` term has the parity of its level (`TermParityOmega`): at level `n` it has sign
`epsSign n` under both reflections `sNegL` and `aNegL`, and it is `2π` periodic in `s`, once the
earlier levels have theirs. -/
theorem parity_U2 (C : LevelData) (Cm : Fin 2 → Fin 2 → ℝ → ℝ) (kinv : ℝ → ℝ)
    (Z : (ℕ → Pair) → ℕ → P3 → ℝ) : TermParityOmega Z (termU2 C Cm kinv) := by
  intro F n
  match n with
  | 0 =>
    intro _ _ _
    exact ⟨fun x ↦ by simp [termU2], fun x ↦ by simp [termU2], fun _ ↦ by simp [termU2]⟩
  | 1 =>
    intro _ _ _
    exact ⟨fun x ↦ by simp [termU2], fun x ↦ by simp [termU2], fun _ ↦ by simp [termU2]⟩
  | m + 2 =>
    intro _ hP _
    have hm : ParityOK F m := hP m (by omega)
    have h0 := LeafT1Aux.lsign_ne_zero_T1 m
    have hs :=
      (Framework.Cascade.LeafParity.aux.deltaM_sParity h0 (LeafU5Aux.sParity_Psi_level C kinv hm)
        Cm).dd_fixed sNegL_sNegL h0
      sNegL_vec_t
    have ha :=
      (Framework.Cascade.LeafParity.aux.deltaM_aParity h0 (LeafU5Aux.aParity_Psi_level C kinv hm)
        Cm).dd_fixed aNegL_aNegL h0
      aNegL_vec_t
    have hp :=
      (SourceMeans.lem_5_6_C_asm_DeltaM_periodic Cm (LeafT1Aux.psiPer_T1 C kinv hm.pW)).dd
          Ltr.t.vec
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · change C.S.sigma / C.S.N * dd Ltr.t.vec (DeltaM Cm (C.Psi kinv (F m).2)) (sNegL x)
          = Cascade.epsSign (m + 2) •
            (C.S.sigma / C.S.N * dd Ltr.t.vec (DeltaM Cm (C.Psi kinv (F m).2)) x)
      rw [hs x, LeafParity.aux.lsign_add_two, smul_eq_mul, smul_eq_mul]
      ring
    · change C.S.sigma / C.S.N * dd Ltr.t.vec (DeltaM Cm (C.Psi kinv (F m).2)) (aNegL x)
          = Cascade.epsSign (m + 2) •
            (C.S.sigma / C.S.N * dd Ltr.t.vec (DeltaM Cm (C.Psi kinv (F m).2)) x)
      rw [ha x, LeafParity.aux.lsign_add_two, smul_eq_mul, smul_eq_mul]
      ring
    · change C.S.sigma / C.S.N * dd Ltr.t.vec (DeltaM Cm (C.Psi kinv (F m).2)) (x + sPer)
          = C.S.sigma / C.S.N * dd Ltr.t.vec (DeltaM Cm (C.Psi kinv (F m).2)) x
      rw [hp x]

end AffineCore.Construction.Cascade.LeafU2Aux
