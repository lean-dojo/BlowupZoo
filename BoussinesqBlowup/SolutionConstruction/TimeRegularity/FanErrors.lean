/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit.WeightedBounds
import BoussinesqBlowup.TowerEstimates.TheoremR.Rates.ScheduleSizes

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors.StructGauge

/-!
# Error rows of the fan for the exceptional layers

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `fan_err_exceptional_aux_uv`: An entry of the unit shear factors into two functions with the
  weighted bounds of `cos τ` and `sin τ`.
* `fan_err_exceptional_aux_dyad_entry`: The entries of the unit shear along `xi l'` in terms of its
  tilt.
* `fan_err_exceptional_aux_G_unit`: Scaling a vector does not change its unit vector.
* `fan_err_exceptional_aux_G_varpi`: A fan sum dominates its own rate, is nonnegative, and the rate
  powers are controlled by `max 1 varpi⁻¹`.
* `fan_err_exceptional_aux_G_Arows`: Bounds on the log derivatives of a positive function give
  weighted bounds on the function.
* `fan_err_exceptional_aux_G_congr`: Weighted bounds pass to a function equal to the bounded one on
  the set.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg

/-- An entry of the unit shear factors into two functions with the weighted bounds of `cos τ` and
`sin τ`. -/
theorem fan_err_exceptional_aux_uv {W : ℕ → ℝ} {n : ℕ} {τ : ℝ → ℝ} {s : Set ℝ} {M : ℝ}
    (hcos : Kit.Weight.Bdd M W n (fun x ↦ Real.cos (τ x)) s)
    (hnsin : Kit.Weight.Bdd M W n (fun x ↦ -Real.sin (τ x)) s)
    (hncos : Kit.Weight.Bdd M W n (fun x ↦ -Real.cos (τ x)) s)
    (csin : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (τ x)) s)
    (ccos : ContDiffOn ℝ ∞ (fun x ↦ Real.cos (τ x)) s)
    (p q : Fin 2) :
    ∃ u v : ℝ → ℝ, Kit.Weight.Bdd M W n u s ∧ Kit.Weight.Bdd M W n v s ∧ ContDiffOn ℝ ∞ u s ∧
    ContDiffOn ℝ ∞ v s ∧
      ∀ x, (![-Real.sin (τ x), Real.cos (τ x)] q) * (![-Real.cos (τ x), -Real.sin (τ x)] p) =
        u x * v x := by
  fin_cases p <;> fin_cases q
  · exact ⟨fun x ↦ -Real.sin (τ x), fun x ↦ -Real.cos (τ x), hnsin, hncos, csin.neg,
        ccos.neg, fun x ↦ by simp⟩
  · exact ⟨fun x ↦ Real.cos (τ x), fun x ↦ -Real.cos (τ x), hcos, hncos, ccos,
        ccos.neg, fun x ↦ by simp⟩
  · exact ⟨fun x ↦ -Real.sin (τ x), fun x ↦ -Real.sin (τ x), hnsin, hnsin, csin.neg,
        csin.neg, fun x ↦ by simp⟩
  · exact ⟨fun x ↦ Real.cos (τ x), fun x ↦ -Real.sin (τ x), hcos, hnsin, ccos,
        csin.neg, fun x ↦ by simp⟩

/-- The entries of the unit shear along `xi l'` in terms of its tilt. -/
theorem fan_err_exceptional_aux_dyad_entry (T : TowerData κ Pr) (l' : ℕ) (hl1 : 1 ≤ l') (s : ℝ)
    (h0 : T.xiN l' s ≠ 0) (p q : Fin 2) :
    inner ℝ (e p) (Layer.shearCLM (T.xi l' s) (e q)) =
      (![-Real.sin (T.tauTilt l' s), Real.cos (T.tauTilt l' s)] q) *
        (![-Real.cos (T.tauTilt l' s), -Real.sin (T.tauTilt l' s)] p) := by
  have hN : T.N l' ≠ 0 := by
    simp only [TowerData.N, show l' ≠ 0 by omega, ↓reduceIte, ne_eq]; unfold LayerParams.N;
        exact (Real.exp_pos _).ne'
  have hxi : T.xi l' s = T.N l' • T.xiN l' s := rfl
  rw [hxi, fan_frame_aux_shear_smul (T.N l') hN (T.xiN l' s), fan_frame_aux_shear_apply _ _ h0,
    (fan_frame T l' l' s h0 h0 0).1]
  have hperp : perp ((-Real.sin (T.tauTilt l' s)) • e 0 + Real.cos (T.tauTilt l' s) • e 1 : R2) =
      (-Real.cos (T.tauTilt l' s)) • e 0 + (-Real.sin (T.tauTilt l' s)) • e 1 := by
    ext i; fin_cases i <;> simp [perp, e]
  rw [hperp, inner_smul_right]
  fin_cases p <;> fin_cases q <;>
      simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]

/-- Scaling a vector does not change its unit vector. -/
theorem fan_err_exceptional_aux_G_unit (v : R2) (N : ℝ) (hN : 0 < N) :
    ‖N • v‖ = N * ‖v‖ ∧ ‖N • v‖⁻¹ • (N • v) = unitVec v ∧ (v ≠ 0 → v = ‖v‖ • unitVec v) := by
  have hN0 : N ≠ 0 := hN.ne'
  have hn : ‖N • v‖ = N * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  refine ⟨hn, ?_, fun hv ↦ ?_⟩
  · rw [hn, unitVec, smul_smul, one_div]
    rcases eq_or_ne v 0 with h0 | h0
    · rw [h0, smul_zero, smul_zero]
    · congr 1
      have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
      field_simp
  · rw [unitVec, smul_smul, one_div, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

/-- A fan sum dominates its own rate, is nonnegative, and the rate powers are controlled by
`max 1 varpi⁻¹`. -/
theorem fan_err_exceptional_aux_G_varpi (T : TowerData κ Pr) (hFS : FanSched T) (l' k : ℕ)
    (hl'k : l' ≤ k) (i : ℕ) :
    T.varpiS l' ^ i ≤ T.Ufan l' k i ∧ 0 ≤ T.Ufan l' k i ∧
    ∀ n, i ≤ n + 1 → 1 ≤ (max 1 (T.varpiS l')⁻¹) ^ (n + 1) * T.varpiS l' ^ i := by
  have hψ : ∀ m, 0 < T.psi0 (m + 1) := fun m ↦ (hFS.pos m).1
  have hϖ : ∀ m, 0 < T.varpiS m := fun m ↦ (hFS.pos m).2
  have hsum : T.psi0 (l' + 1) * T.varpiS l' ^ i ≤ ∑ m ∈ Finset.Icc l' k,
      T.psi0 (m + 1) * T.varpiS m ^ i :=
    Finset.single_le_sum (f := fun m ↦ T.psi0 (m + 1) * T.varpiS m ^ i)
      (fun m _ ↦ mul_nonneg (hψ m).le (pow_nonneg (hϖ m).le _)) (Finset.mem_Icc.2 ⟨le_rfl, hl'k⟩)
  have hU : T.varpiS l' ^ i ≤ T.Ufan l' k i := by
    unfold TowerData.Ufan
    rw [le_div_iff₀ (hψ l')]
    linarith
  refine ⟨hU, (pow_nonneg (hϖ l').le _).trans hU, fun n hin ↦ ?_⟩
  have hb : 1 ≤ max 1 (T.varpiS l')⁻¹ := le_max_left _ _
  have h1 : 1 ≤ max 1 (T.varpiS l')⁻¹ * T.varpiS l' := by
    rcases le_or_gt 1 (T.varpiS l') with h | _
    · exact h.trans (le_mul_of_one_le_left (hϖ l').le hb)
    · have : (T.varpiS l')⁻¹ * T.varpiS l' = 1 := inv_mul_cancel₀ (hϖ l').ne'
      nlinarith [le_max_right 1 (T.varpiS l')⁻¹, (hϖ l').le]
  calc (1 : ℝ) = 1 ^ i := (one_pow i).symm
    _ ≤ (max 1 (T.varpiS l')⁻¹ * T.varpiS l') ^ i := pow_le_pow_left₀ zero_le_one h1 i
    _ = (max 1 (T.varpiS l')⁻¹) ^ i * T.varpiS l' ^ i := mul_pow _ _ _
    _ ≤ (max 1 (T.varpiS l')⁻¹) ^ (n + 1) * T.varpiS l' ^ i :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hin) (pow_nonneg (hϖ l').le _)

/-- Bounds on the log derivatives of a positive function give weighted bounds on the function. -/
theorem fan_err_exceptional_aux_G_Arows {A : ℝ → ℝ} {a₀ b₀ a b Q H M : ℝ} {W : ℕ → ℝ} {n : ℕ}
    (hW : Kit.Weight.SubMult M W) (hW0 : 1 ≤ W 0) (h₀ : 0 ≤ a₀) (ha : a₀ < a)
    (hab : a < b) (hb : b < b₀)
    (hA : ContDiffOn ℝ ∞ A (Icc a₀ b₀)) (hpos : ∀ x ∈ Icc a₀ b₀, 0 < A x)
    (hQ : ∀ x ∈ Icc a₀ b₀, A x ≤ Q) (hH : 0 ≤ H)
    (hrow : ∀ i, 1 ≤ i → i ≤ n →
      ∀ x ∈ Icc a b, |iteratedDerivWithin i (fun y ↦ Real.log (A y)) (Ici 0) x| ≤ H * W i) :
    Kit.Weight.Bdd (Q * (2 ^ n * M * H + 1) ^ n) W n A (Icc a b) := by
  have hsub : Icc a b ⊆ Icc a₀ b₀ := Icc_subset_Icc ha.le hb.le
  have hlog : ContDiffOn ℝ ∞ (fun y ↦ Real.log (A y)) (Icc a₀ b₀) :=
    hA.log fun x hx ↦ (hpos x hx).ne'
  have hlogab := hlog.mono hsub
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hhC : ContDiffOn ℝ ∞ (fun x ↦ derivWithin (fun y ↦ Real.log (A y)) (Icc a b) x) (Icc a b) :=
    ((contDiffOn_infty_iff_derivWithin hU).1 hlogab).2
  have hd : DifferentiableOn ℝ (fun y ↦ Real.log (A y)) (Icc a b) :=
    hlogab.differentiableOn (by simp)
  have hq : ∀ x ∈ Icc a b, HasDerivWithinAt A
      (derivWithin (fun y ↦ Real.log (A y)) (Icc a b) x * A x) (Icc a b) x := by
    intro x hx
    have h1 := ((hd x hx).hasDerivWithinAt).exp
    have h2 :
        HasDerivWithinAt A (Real.exp (Real.log (A x)) *
          derivWithin (fun y ↦ Real.log (A y)) (Icc a b) x) (Icc a b) x :=
      h1.congr_of_mem (fun y hy ↦ (Real.exp_log (hpos y (hsub hy))).symm) hx
    refine h2.congr_deriv ?_
    rw [Real.exp_log (hpos x (hsub hx)), mul_comm]
  have hQ0 : 0 ≤ Q := (hpos a₀ ⟨le_rfl, (ha.trans (hab.trans hb)).le⟩).le.trans
      (hQ a₀ ⟨le_rfl, (ha.trans (hab.trans hb)).le⟩)
  have h0 : ∀ x ∈ Icc a b, |A x| ≤ Q * W 0 := fun x hx ↦ by
    rw [abs_of_pos (hpos x (hsub hx))]
    exact (hQ x (hsub hx)).trans (le_mul_of_one_le_right hQ0 hW0)
  have hev : ∀ x ∈ Icc a b, Icc a₀ b₀ =ᶠ[nhds x] Ici 0 := by
    intro x hx
    have h1 : Ioo a₀ b₀ ∈ nhds x := Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
    filter_upwards [h1] with z hz
    simp only [eq_iff_iff]
    exact ⟨fun _ ↦ (h₀.trans hz.1.le : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
  have hh : ∀ m, m + 1 ≤ n → ∀ x ∈ Icc a b,
      |iteratedDerivWithin m (fun x ↦ derivWithin (fun y ↦ Real.log (A y)) (Icc a b) x) (Icc a b)
          x| ≤ H * W (m + 1) := by
    intro m hm x hx
    rw [← iteratedDerivWithin_succ', iteratedDerivWithin_Icc_subset hab ha.le hb.le hlog hx,
        iteratedDerivWithin_congr_set (hev x hx)]
    exact hrow (m + 1) (by omega) hm x hx
  exact fan_kit_aux_ode hab hW (hA.mono hsub) hhC hq hH h0 n hh

/-- Weighted bounds pass to a function equal to the bounded one on the set. -/
theorem fan_err_exceptional_aux_G_congr {F : ℝ} {W : ℕ → ℝ} {n : ℕ} {f g : ℝ → ℝ} {s : Set ℝ}
    (hfg : ∀ x ∈ s, f x = g x) (h : Kit.Weight.Bdd F W n g s) : Kit.Weight.Bdd F W n f s :=
      fun m hm x hx ↦ by
  rw [iteratedDerivWithin_congr hfg hx]; exact h m hm x hx

end SolutionConstruction
end BoussinesqBlowup
