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
# The source term `T3`

The temperature source `T3`, the sum over `i` of the slow Poisson brackets of the stream function of
level `i` with the temperature of level `n - 2 - i`, and its leaf condition `leafS_T3`. The
amplitude constant is `cT3`, and the brackets fit into the source bracket of the level recursion
(`sum_Ccal_le_SBracket`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

namespace cascade_leafTheta_T3.aux

/-- The quadratic sum `Σ_i C_i(r + 3) C_{n-2-i}(r + 3)` is part of the source bracket. -/
private theorem sum_Ccal_le_SBracket (C : LevelData) (n r : ℕ) :
    ∑ i ∈ Finset.range (n - 1), C.K.Ccal i (r + 3) * C.K.Ccal (n - 2 - i) (r + 3)
      ≤ C.SBracket (n - 1) r := by
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (C.parts_le_SBracket (n - 1) r).2.2.2
  rw [show n - 1 - 1 - i = n - 2 - i by omega]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (C.K.Ccalp_nonneg _ _))
    (C.K.Ccal_nonneg _ _)

end cascade_leafTheta_T3.aux

namespace LevelData

/-- The source `T3`: `Σ_{i < n-1} brA (Ψ_i, Θ_{n-2-i})`, with `Ψ_i` the stream function of the
vorticity of level `i`. -/
@[expose] def T3 (C : LevelData) (kinv : ℝ → ℝ) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ ∑ i ∈ Finset.range (n - 1), brA (C.Psi kinv (F i).2) (F (n - 2 - i)).1 x

/-- The amplitude constant of `T3`. -/
@[expose] def cT3 (kap : ℕ → ℝ) (Ybr : ℝ) (r : ℕ) : ℝ :=
  2 * 2 ^ r * (π / 2 * 2 ^ (r + 3) * kap (r + 3)) * Ybr

/-- Leaf condition for `T3`, with `κ⁻¹ ∈ TMem` of amplitude `κ_r`. -/
theorem leafS_T3 (C : LevelData) {kinv : ℝ → ℝ} {kap : ℕ → ℝ}
    (hkap : ∀ r, 0 ≤ kap r) (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv) :
    C.TermLeafS (C.T3 kinv) (cT3 kap C.U.Ybr) := by
  intro F n hn hI _
  have hYbr := C.U.one_le_Ybr
  have hY := C.hYstar
  constructor
  · intro r hr
    have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
    have hN := C.S.N_pos
    have hσ := C.S.sigma_pos
    have hδ := C.S.delta_pos
    have hY0 := C.S.Ystar_pos
    have hP := C.S.piL_pos
    have hb0 : 0 < C.U.Ybr := lt_of_lt_of_le one_pos hYbr
    have hmn : n - 1 + 1 = n := by omega
    have hbr : C.S.Ystar * C.S.piL ^ 2 * C.S.ell⁻¹ ^ 2 * (C.S.N * C.S.sigma * C.S.delta ^ 2)⁻¹
        * C.U.Ybr⁻¹ ≤ 1 := by
      have h1 : (C.S.piL ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ C.S.one_le_piL)
      have h2 : C.S.N ^ (-(1 : ℝ) / 8) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos C.S.one_lt_N.le (by norm_num)
      have h3 : 0 ≤ C.S.N ^ (-(1 : ℝ) / 8) := Real.rpow_nonneg C.S.N_pos.le _
      calc _ ≤ C.U.Ybr * (C.S.piL ^ 6)⁻¹ * C.S.N ^ (-(1 : ℝ) / 8) * C.U.Ybr⁻¹ :=
            mul_le_mul_of_nonneg_right (C.S.bracket_T3 hYbr hY) (inv_nonneg.2 hb0.le)
        _ = (C.S.piL ^ 6)⁻¹ * C.S.N ^ (-(1 : ℝ) / 8) := by field_simp
        _ ≤ 1 := by nlinarith
    have hsum : YMem C.D C.S.wt
        (∑ i ∈ Finset.range (n - 1), cT3 kap C.U.Ybr r
          * (C.S.Ystar * C.S.delta ^ n * (C.S.piL ^ 2)⁻¹)
          * (C.K.Ccal i (r + 3) * C.K.Ccal (n - 2 - i) (r + 3))) r
        (fun x ↦ ∑ i ∈ Finset.range (n - 1), brA (C.Psi kinv (F i).2) (F (n - 2 - i)).1 x) := by
      refine YMem.sum (Finset.range (n - 1)) _
        (fun i ↦ brA (C.Psi kinv (F i).2) (F (n - 2 - i)).1) hwt (fun i _ ↦ ?_) (fun i hi ↦ ?_)
      · unfold cT3
        have := hkap (r + 3); have := C.K.Ccal_nonneg i (r + 3)
        have := C.K.Ccal_nonneg (n - 2 - i) (r + 3)
        positivity
      have hi' : i < n - 1 := Finset.mem_range.1 hi
      have hlevi := hI i (by omega)
      have hlevj := hI (n - 2 - i) (by omega)
      have hW := hlevi.memW (r + 3) (by omega)
      have hΨ : YMem C.D C.S.wt
          (π / 2 * 2 ^ (r + 3) * kap (r + 3) * C.ampV i (r + 3) / (C.S.N * C.S.sigma)) (r + 1)
          (C.Psi kinv (F i).2) :=
        (C.psi_mem (hk (r + 3) (by omega)) (hkap (r + 3)) hW).toYMem.mono hwt le_rfl (by omega)
      have hV : YMem C.D C.S.wt (C.ampV (n - 2 - i) (r + 3)) (r + 1) (F (n - 2 - i)).1 :=
        (hlevj.memV (r + 3) (by omega)).toYMem.mono hwt le_rfl (by omega)
      have hbrA := hΨ.brA' hV
      refine hbrA.retarget hwt
        (b := C.S.Ystar * C.S.piL ^ 2 * C.S.ell⁻¹ ^ 2 * (C.S.N * C.S.sigma * C.S.delta ^ 2)⁻¹
          * C.U.Ybr⁻¹) ?_ hbr ?_
      · unfold ampV cT3
        have hδn : C.S.delta ^ n = C.S.delta ^ i * C.S.delta ^ (n - 2 - i) * C.S.delta ^ 2 := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hδn]
        field_simp
      · unfold cT3
        have := hkap (r + 3); have := C.K.Ccal_nonneg i (r + 3)
        have := C.K.Ccal_nonneg (n - 2 - i) (r + 3)
        positivity
    have hfun : C.T3 kinv F n
        = fun x ↦ ∑ i ∈ Finset.range (n - 1), brA (C.Psi kinv (F i).2) (F (n - 2 - i)).1 x := rfl
    rw [hfun]
    refine hsum.mono hwt ?_ le_rfl
    rw [← Finset.mul_sum]
    unfold ampS
    rw [hmn]
    have hS := cascade_leafTheta_T3.aux.sum_Ccal_le_SBracket C n r
    have hc : 0 ≤ cT3 kap C.U.Ybr r * (C.S.Ystar * C.S.delta ^ n * (C.S.piL ^ 2)⁻¹) := by
      unfold cT3; have := hkap (r + 3); positivity
    calc _ ≤ cT3 kap C.U.Ybr r * (C.S.Ystar * C.S.delta ^ n * (C.S.piL ^ 2)⁻¹)
          * C.SBracket (n - 1) r := mul_le_mul_of_nonneg_left hS hc
      _ = cT3 kap C.U.Ybr r
          * (C.SBracket (n - 1) r * C.S.Ystar * C.S.delta ^ n * (C.S.piL ^ 2)⁻¹) := by ring
  · intro hg x hs hx
    refine Finset.sum_eq_zero (fun i _ ↦ ?_)
    have hlevj := hI (n - 2 - i) (by omega)
    simp [brA, (hlevj.coreV (by omega) 0) x hs hx, (hlevj.coreV (by omega) 1) x hs hx]

end LevelData
end AffineCore.Framework.Cascade
