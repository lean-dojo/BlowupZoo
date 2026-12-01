/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Coefficients
import Mathlib.Geometry.Manifold.IsManifold.Basic

public import AffineCore.Cascade.Framework.Levels
import PDE.FDeriv.PartialDeriv.Norm
import PDE.FDeriv.PartialDeriv.Dilation

/-!
# The class bound of level zero for Lemma 5.4

Level zero of a layer is `c(t) P(s) f(a / ℓ)`. `levelZero_mem_YMem` puts it in the class `YMem` at
order `r` with amplitude `2^r etaN Cbarp FN fN Ystar`, from derivative bounds on the time factor
`c`, the profile `P` and the bump `f`. `rescaled_profile` handles the rescaled bump and `amp_step`
bounds the derivatives of the ramped amplitude `w Θ` by the Leibniz rule.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.LevelZeroClass

open AffineCore.CascadeClasses PDE

/-- The rescaled bump `f(a / ℓ)` of a smooth `f` supported in the unit ball is smooth, supported in
the ball of radius `ℓ`, and its partial derivatives of order `|u|` are at most `fb |u| ℓ^(-|u|)`. -/
theorem rescaled_profile {D : Frame} {f : R2 → ℝ} {fb : ℕ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfs : ∀ a : R2, 1 < ‖a‖ → f a = 0)
    (hfb : ∀ u : List (Fin 2), ∀ a : R2, ‖a‖ ≤ 1 → |iteratedPartialDeriv u f a| ≤ fb u.length) :
    (ContDiff ℝ ∞ (fun a : R2 ↦ f (D.ell⁻¹ • a))) ∧
    (∀ a : R2, D.ell < ‖a‖ → f (D.ell⁻¹ • a) = 0) ∧
    (∀ u : List (Fin 2), ∀ a : R2, ‖a‖ ≤ D.ell →
      |iteratedPartialDeriv u (fun a : R2 ↦ f (D.ell⁻¹ • a)) a| ≤
        fb u.length * D.ell⁻¹ ^ u.length) := by
  have hl := D.ell_pos
  have hnorm : ∀ a : R2, ‖D.ell⁻¹ • a‖ = D.ell⁻¹ * ‖a‖ := fun a ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl)]
  refine ⟨hf.comp (contDiff_const_smul _), fun a ha ↦ hfs _ ?_, fun u a ha ↦ ?_⟩
  · rw [hnorm, lt_inv_mul_iff₀ hl]; simpa using ha
  · rw [PDE.iteratedPartialDeriv_comp_const_smul u hf, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hl.le) _), mul_comm]
    refine mul_le_mul_of_nonneg_right (hfb u _ ?_) (pow_nonneg (inv_nonneg.mpr hl.le) _)
    rw [hnorm, inv_mul_le_iff₀ hl]; simpa using ha

/-- An iterated partial derivative is at most the norm of the iterated Fréchet derivative. -/
theorem abs_iteratedPartialDeriv_le {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f) (u : List (Fin 2)) (a : R2) :
    |iteratedPartialDeriv u f a| ≤ ‖iteratedFDeriv ℝ u.length f a‖ :=
  norm_iteratedPartialDeriv_le_norm_iteratedFDeriv u (hf.contDiffAt.of_le ENat.LEInfty.out)

/-- The level zero product `c(t) P(s) f(a / ℓ)` lies in the class `YMem` at order `r` with amplitude
`2^r etaN Cbarp FN fN Ystar`, when `c` vanishes up to planting with
`|c^(b)| ≤ 2^b etaN Cbarp piL^b Ystar wt`, `P` is smooth and `2π` periodic with derivatives at most
`FN`, and `f` is smooth, supported in the unit ball, with derivatives at most `fN`. -/
theorem levelZero_mem_YMem (D : Frame) {c P : ℝ → ℝ} {f : R2 → ℝ} {r : ℕ}
    {etaN Cbarp FN fN Ystar : ℝ}
    (hc : ContDiffOn ℝ ∞ c D.cdom) (hc0 : ∀ t, t ≤ D.tin → c t = 0)
    (hcb : ∀ b, b ≤ r → ∀ t ∈ D.I,
      |iteratedDeriv b c t| ≤ 2 ^ b * etaN * Cbarp * D.piL ^ b * Ystar * D.wt t)
    (hP : ContDiff ℝ ∞ P) (hPper : Function.Periodic P (2 * π))
    (hPb : ∀ i, i ≤ r → ∀ s : ℝ, |iteratedDeriv i P s| ≤ FN)
    (hf : ContDiff ℝ ∞ f) (hfs : ∀ a : R2, 1 < ‖a‖ → f a = 0)
    (hfb : ∀ i, i ≤ r → ∀ a : R2, ‖iteratedFDeriv ℝ i f a‖ ≤ fN) :
    YMem D D.wt (2 ^ r * etaN * Cbarp * FN * fN * Ystar) r
      (fun z ↦ c z.1 * P z.2.1 * f (D.ell⁻¹ • z.2.2)) := by
  have hl := D.ell_pos
  have hX : 0 ≤ etaN * Cbarp * Ystar := by
    have h := hcb 0 (Nat.zero_le _) D.tin D.tin_mem_I
    have hw := D.wt_pos D.tin D.tin_mem_I
    have h' : 0 ≤ etaN * Cbarp * Ystar * D.wt D.tin := by grind
    by_contra hneg
    have : etaN * Cbarp * Ystar * D.wt D.tin < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hw
    linarith
  have hcT : TMem D D.wt (2 ^ r * etaN * Cbarp * Ystar) r c := by
    refine ⟨hc, fun b hb t ht ↦ (hcb b hb t ht).trans ?_⟩
    have h2 : (2 : ℝ) ^ b ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hb
    have hq : 0 ≤ etaN * Cbarp * Ystar * (D.piL ^ b * D.wt t) :=
      mul_nonneg hX (mul_nonneg (pow_nonneg D.piL_pos.le _) (D.wt_nonneg ht))
    calc 2 ^ b * etaN * Cbarp * D.piL ^ b * Ystar * D.wt t
        = 2 ^ b * (etaN * Cbarp * Ystar * (D.piL ^ b * D.wt t)) := by ring
      _ ≤ 2 ^ r * (etaN * Cbarp * Ystar * (D.piL ^ b * D.wt t)) :=
          mul_le_mul_of_nonneg_right h2 hq
      _ = 2 ^ r * etaN * Cbarp * Ystar * D.wt t * D.piL ^ b := by ring
  have hnorm : ∀ a : R2, ‖D.ell⁻¹ • a‖ = D.ell⁻¹ * ‖a‖ := fun a ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl)]
  have hg : ContDiff ℝ ∞ (fun a : R2 ↦ f (D.ell⁻¹ • a)) := hf.comp (contDiff_const_smul _)
  have hgs : ∀ a : R2, D.ell < ‖a‖ → f (D.ell⁻¹ • a) = 0 := fun a ha ↦ hfs _ (by
    rw [hnorm, lt_inv_mul_iff₀ hl]; simpa using ha)
  have hgb : ∀ u : List (Fin 2), u.length ≤ r → ∀ a : R2, ‖a‖ ≤ D.ell →
      |iteratedPartialDeriv u (fun a : R2 ↦ f (D.ell⁻¹ • a)) a| ≤ fN * D.ell⁻¹ ^ u.length := by
    intro u hu a _
    rw [PDE.iteratedPartialDeriv_comp_const_smul u hf, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hl.le) _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.mpr hl.le) _)
    exact (abs_iteratedPartialDeriv_le hf u _).trans (hfb u.length hu _)
  have hFN : 0 ≤ FN := (abs_nonneg _).trans (hPb 0 (Nat.zero_le _) 0)
  have hmem := YMem.sepProd hcT hc0 hP hPper hPb hg hgs hgb (fun t ht ↦ D.wt_nonneg ht)
    (hcT.amp_nonneg D.weight_wt) hFN
  exact hmem.mono (fun t ht ↦ D.wt_nonneg ht) (le_of_eq (by ring)) le_rfl

/-- Leibniz bound for the ramped amplitude: if `|w^(b)| ≤ A piL^b` and `|Θ^(b)| ≤ C piL^b Ystar wt`
for `b ≤ r`, then `|(w Θ)^(b)| ≤ 2^b A C piL^b Ystar wt`. -/
theorem amp_step {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {w Θ : ℝ → ℝ} {r : ℕ}
    {A C piL Ystar : ℝ} {wt : ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ w s) (hΘ : ContDiffOn ℝ ∞ Θ s)
    (hwb : ∀ b, b ≤ r → ∀ t ∈ s, |iteratedDerivWithin b w s t| ≤ A * piL ^ b)
    (hΘb : ∀ b, b ≤ r → ∀ t ∈ s, |iteratedDerivWithin b Θ s t| ≤ C * piL ^ b * Ystar * wt t) :
    ∀ b, b ≤ r → ∀ t ∈ s,
      |iteratedDerivWithin b (fun τ ↦ w τ * Θ τ) s t| ≤ 2 ^ b * A * C * piL ^ b * Ystar * wt t := by
  intro b hb t ht
  have hL := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) hw hΘ hs ht (n := b)
    (by exact_mod_cast le_top)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs] at hL
  refine hL.trans ?_
  have hterm : ∀ i ∈ Finset.range (b + 1),
      (b.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i w s t‖ * ‖iteratedFDerivWithin ℝ (b - i) Θ s t‖
        ≤ (b.choose i : ℝ) * (A * C * piL ^ b * Ystar * wt t) := by
    intro i hi
    have hi' : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 := hwb i (hi'.trans hb) t ht
    have h2 := hΘb (b - i) ((Nat.sub_le b i).trans hb) t ht
    have hprod := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    have hpow : piL ^ i * piL ^ (b - i) = piL ^ b := by
      rw [← pow_add, Nat.add_sub_cancel' hi']
    calc |iteratedDerivWithin i w s t| * |iteratedDerivWithin (b - i) Θ s t|
        ≤ A * piL ^ i * (C * piL ^ (b - i) * Ystar * wt t) := hprod
      _ = A * C * (piL ^ i * piL ^ (b - i)) * Ystar * wt t := by ring
      _ = A * C * piL ^ b * Ystar * wt t := by rw [hpow]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) = 2 ^ b := by
    have := Nat.sum_range_choose b
    exact_mod_cast this
  rw [hsum]
  ring_nf
  rfl

end AffineCore.Construction.Cascade.LevelZeroClass
