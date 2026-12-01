/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Iteration.ExactEquation
import BoussinesqBlowup.Layer.Strain
import BoussinesqBlowup.Layer.TimeRates.Shear.NonlocalShear
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import BoussinesqBlowup.Layer.TimeRates.Shear.StructuredShear.CorrectorRows
import BoussinesqBlowup.Lit.PotentialTheory

/-!
# Time rows of the structured shear

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `timeRows_siteShear_aux_leib`: Leibniz rule for a bilinear map `B` of norm at most one: if `‖∂ₜ^k
  f‖ ≤ cf k Rf ^ k X` and `‖∂ₜ^k g‖ ≤ cg k Rg ^ k Y` with `Rf, Rg ≤ R`, then `‖∂ₜ^n B(f, g)‖ ≤ (∑_k
  n.choose k · cf k cg (n - k)) R ^ n X Y`.
* `le_of_polylog_absorb`: A bound `x ≤ C lg ^ C R ^ j N ^ a Y` becomes `x ≤ R ^ j N ^ a' Y` once the
  polylogarithmic factor `C lg ^ C` is at most `N ^ (β / 8)` and `β / 8 + a = a'`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

set_option maxHeartbeats 400000 in
-- 278374 heartbeats: 35 `simp`, 13 `positivity`, 3 `nlinarith`; 468-line proof, 24-line statement

/-- Leibniz rule for a bilinear map `B` of norm at most one: if `‖∂ₜ^k f‖ ≤ cf k Rf ^ k X` and
`‖∂ₜ^k g‖ ≤ cg k Rg ^ k Y` with `Rf, Rg ≤ R`, then
`‖∂ₜ^n B(f, g)‖ ≤ (∑_k n.choose k · cf k cg (n - k)) R ^ n X Y`. -/
theorem timeRows_siteShear_aux_leib {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {a b : ℝ} (hab : a < b)
    (B : E →L[ℝ] F →L[ℝ] G)
    (hB : ‖B‖ ≤ 1) {f : ℝ → E} {g : ℝ → F} (hf : ContDiffOn ℝ ∞ f (Icc a b))
    (hg : ContDiffOn ℝ ∞ g (Icc a b))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) {cf cg : ℕ → ℝ} {Rf Rg R X Y : ℝ} (h0f : ∀ k, 0 ≤ cf k)
    (h0g : ∀ k, 0 ≤ cg k)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hRf : 0 ≤ Rf) (hRg : 0 ≤ Rg) (hRfR : Rf ≤ R) (hRgR : Rg ≤ R)
    (hfb : ∀ k ≤ n, ‖iteratedDerivWithin k f (Icc a b) t‖ ≤ cf k * Rf ^ k * X)
    (hgb : ∀ k ≤ n, ‖iteratedDerivWithin k g (Icc a b) t‖ ≤ cg k * Rg ^ k * Y) :
    ‖iteratedDerivWithin n (fun s ↦ B (f s) (g s)) (Icc a b) t‖ ≤
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * cf k * cg (n - k)) * R ^ n * (X * Y) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one (N := ((n : ℕ) : ℕ∞ω))
    (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top)) hU ht
      (n := n) le_rfl hB
  refine h.trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have h1 := hfb k hk'
  have h2 := hgb (n - k) (Nat.sub_le n k)
  have hRn : R ^ n = R ^ k * R ^ (n - k) := (pow_mul_pow_sub R hk').symm
  have hR0 : 0 ≤ R := hRf.trans hRfR
  calc (n.choose k : ℝ) * ‖iteratedDerivWithin k f (Icc a b) t‖ * ‖iteratedDerivWithin
        (n - k) g (Icc a b) t‖
      ≤ (n.choose k : ℝ) * (cf k * Rf ^ k * X) * (cg (n - k) * Rg ^ (n - k) * Y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (h0f k) (pow_nonneg hRf k)) hX))
    _ ≤ (n.choose k : ℝ) * (cf k * R ^ k * X) * (cg (n - k) * R ^ (n - k) * Y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hRf hRfR k) (h0f k)) hX) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRg hRgR _) (h0g _)) hY)
          (mul_nonneg (mul_nonneg (h0g _) (pow_nonneg hRg _)) hY)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (h0f k) (pow_nonneg hR0 k)) hX))
    _ = (n.choose k : ℝ) * cf k * cg (n - k) * R ^ n * (X * Y) := by rw [hRn]; ring

/-- A bound `x ≤ C lg ^ C R ^ j N ^ a Y` becomes `x ≤ R ^ j N ^ a' Y` once the polylogarithmic
factor `C lg ^ C` is at most `N ^ (β / 8)` and `β / 8 + a = a'`. -/
theorem le_of_polylog_absorb {x C lg N β a a' R Y : ℝ} {j : ℕ} (hN : 0 < N)
    (hR : 0 ≤ R) (hY : 0 ≤ Y)
    (habs : C * lg ^ C ≤ N ^ (β / 8)) (he : β / 8 + a = a')
    (h : x ≤ C * lg ^ C * R ^ j * N ^ a * Y) :
    x ≤ R ^ j * N ^ a' * Y := by
  refine h.trans ?_
  calc C * lg ^ C * R ^ j * N ^ a * Y = (C * lg ^ C) * (R ^ j * N ^ a * Y) := by ring
    _ ≤ N ^ (β / 8) * (R ^ j * N ^ a * Y) :=
        mul_le_mul_of_nonneg_right habs
          (mul_nonneg (mul_nonneg (pow_nonneg hR j) (Real.rpow_nonneg hN.le a)) hY)
    _ = R ^ j * N ^ a' * Y := by rw [← he, Real.rpow_add hN]; ring

end Layer
end BoussinesqBlowup
