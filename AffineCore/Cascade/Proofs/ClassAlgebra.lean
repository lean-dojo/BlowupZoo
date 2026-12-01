/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

public import AffineCore.Cascade.Statement.ClassAlgebra
import AffineCore.Cascade.Framework.Classes
import AffineCore.Cascade.Framework.Coefficients

/-!
# Lemma 5.2 (f): four ways into the time class

The time class `TMem D w A n X` asks that `X` be smooth on the frame and that its `b`-th derivative
be at most `A π_L^b` for `b ≤ n`. Lemma 5.2 (f) gives four sufficient conditions: derivative bounds
with bounded constants (item 1), the reciprocal `1/κ` of a coefficient with `κ ≥ z_lo²` with the
recursive constants `kapRec` (item 2), a weight whose bounds increase with the order (item 3), and
the amplitude coefficients `â`, `b̂` under `CoeffBudget` (item 4) (`ClassAlgebraStatement.proof`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Cascade

namespace ClassAlgebraStatement

open AffineCore.CascadeClasses

/-- The frame gauge `π_L` is nonnegative. -/
private theorem piL_nonneg (D : Frame) : 0 ≤ D.piL := zero_le_one.trans D.one_le_piL

/-- Item 1: if `|X^(b)| ≤ C_b π_L^b S` with every `C_b ≤ Cb`, then `X` is in the class with
amplitude `Cb S`. -/
private theorem tMem_of_iteratedDeriv_le (D : Frame) (n : ℕ) (X : ℝ → ℝ) (C : ℕ → ℝ) (Cb S : ℝ)
    (hS : 0 ≤ S) (hC : ∀ b : ℕ, b ≤ n → C b ≤ Cb) (hs : ContDiffOn ℝ ∞ X D.cdom)
    (hb : ∀ b : ℕ, b ≤ n → ∀ t ∈ D.I, |iteratedDeriv b X t| ≤ C b * D.piL ^ b * S) :
    TMem D (fun _ ↦ 1) (Cb * S) n X := by
  refine CascadeClasses.TMem.ofDerivBounds hs (fun b hb' t ht ↦ (hb b hb' t ht).trans ?_)
  have hP : 0 ≤ D.piL ^ b := pow_nonneg (piL_nonneg D) b
  calc C b * D.piL ^ b * S ≤ Cb * D.piL ^ b * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC b hb') hP) hS
    _ = Cb * S * D.piL ^ b := by ring

/-- Item 3: if `|w^(b)| ≤ η_b π_L^b` with `η` monotone, then `w` is in the class with amplitude
`η_n`. -/
private theorem tMem_of_iteratedDeriv_le_of_monotone (D : Frame) (n : ℕ) (w : ℝ → ℝ) (etaN : ℕ → ℝ)
    (hmono : Monotone etaN)
    (hs : ContDiffOn ℝ ∞ w D.cdom)
    (hb : ∀ b : ℕ, b ≤ n → ∀ t ∈ D.I, |iteratedDeriv b w t| ≤ etaN b * D.piL ^ b) :
    TMem D (fun _ ↦ 1) (etaN n) n w :=
  CascadeClasses.TMem.ofDerivBounds hs (fun b hb' t ht ↦ (hb b hb' t ht).trans
    (mul_le_mul_of_nonneg_right (hmono hb') (pow_nonneg (piL_nonneg D) b)))

/-- Item 4: under `CoeffBudget` the coefficients `â` and `b̂` are in the class with amplitude
`Cbar c n π_L`. -/
private theorem tMem_of_coeffBudget (D : Frame) (n : ℕ) (ah bh : ℝ → ℝ) (c : ℕ → ℝ)
    (h : CoeffBudget D ah bh c n) :
    TMem D (fun _ ↦ 1) (Cbar c n * D.piL) n ah ∧
      TMem D (fun _ ↦ 1) (Cbar c n * D.piL) n bh := by
  obtain ⟨hsa, hsb, hb⟩ := h
  have hP0 : 0 ≤ D.piL := piL_nonneg D
  have key : ∀ j : ℕ, j ≤ n → c j * D.piL ^ (j + 1) ≤ Cbar c n * D.piL * D.piL ^ j := by
    intro j hj
    rw [pow_succ]
    calc c j * (D.piL ^ j * D.piL) ≤ Cbar c n * (D.piL ^ j * D.piL) :=
        mul_le_mul_of_nonneg_right (AffineCore.Cascade.le_Cbar c hj) (by positivity)
      _ = Cbar c n * D.piL * D.piL ^ j := by ring
  exact ⟨CascadeClasses.TMem.ofDerivBounds hsa (fun j hj t ht ↦ (hb j hj t ht).1.trans (key j hj)),
    CascadeClasses.TMem.ofDerivBounds hsb (fun j hj t ht ↦ (hb j hj t ht).2.trans (key j hj))⟩

/-- The recursion `kapRec` starts at `kap0`. -/
private theorem kapRec_zero (kap0 ck : ℝ) (Cbar : ℕ → ℝ) : kapRec kap0 ck Cbar 0 = kap0 := by
  rw [kapRec]

/-- The recursion step of `kapRec`, a binomial sum over the lower constants weighted by
`ck kap0 Cbar_(b+1)`, which comes from differentiating `κ (1/κ) = 1`. -/
private theorem kapRec_succ (kap0 ck : ℝ) (Cbar : ℕ → ℝ) (b : ℕ) :
    kapRec kap0 ck Cbar (b + 1) = ck * kap0 * Cbar (b + 1) *
      ∑ i ∈ Finset.range (b + 1),
        (((b + 1).choose (i + 1) : ℕ) : ℝ) * kapRec kap0 ck Cbar (b - i) := by
  rw [kapRec]

/-- The constants `kapRec` are nonnegative. -/
private theorem kapRec_nonneg {kap0 ck : ℝ} {Cbar : ℕ → ℝ} {n : ℕ} (hk : 0 ≤ kap0) (hck : 0 ≤ ck)
    (hCb : ∀ b : ℕ, b ≤ n → 0 ≤ Cbar b) : ∀ b : ℕ, b ≤ n → 0 ≤ kapRec kap0 ck Cbar b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hbn
    cases b with
    | zero => rw [kapRec_zero]; exact hk
    | succ b =>
      rw [kapRec_succ]
      refine mul_nonneg (mul_nonneg (mul_nonneg hck hk) (hCb _ hbn))
        (Finset.sum_nonneg (fun j _ ↦ ?_))
      exact mul_nonneg (Nat.cast_nonneg _) (ih _ (Nat.lt_succ_of_le (Nat.sub_le b j)) (by omega))

/-- The constants `kapRec` increase with the order when each factor `ck kap0 Cbar_(b+1)` is at least
`1`. -/
private theorem kapRec_mono {kap0 ck : ℝ} {Cbar : ℕ → ℝ} {n : ℕ} (hk : 0 ≤ kap0) (hck : 0 ≤ ck)
    (hCb : ∀ b : ℕ, b ≤ n → 0 ≤ Cbar b)
    (hfac : ∀ b : ℕ, b + 1 ≤ n → 1 ≤ ck * kap0 * Cbar (b + 1)) :
    ∀ b m : ℕ, b ≤ m → m ≤ n → kapRec kap0 ck Cbar b ≤ kapRec kap0 ck Cbar m := by
  have hnn := kapRec_nonneg hk hck hCb
  have step : ∀ b : ℕ, b + 1 ≤ n → kapRec kap0 ck Cbar b ≤ kapRec kap0 ck Cbar (b + 1) := by
    intro b hb
    rw [kapRec_succ]
    have h2 : kapRec kap0 ck Cbar b ≤ ∑ i ∈ Finset.range (b + 1),
        (((b + 1).choose (i + 1) : ℕ) : ℝ) * kapRec kap0 ck Cbar (b - i) := by
      have hmem : 0 ∈ Finset.range (b + 1) := Finset.mem_range.2 b.succ_pos
      refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ (((b + 1).choose (i + 1) : ℕ) : ℝ) *
        kapRec kap0 ck Cbar (b - i)) (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (hnn _ (by omega))) hmem)
      have hc : (1 : ℝ) ≤ (((b + 1).choose (0 + 1) : ℕ) : ℝ) := by norm_num
      simpa using mul_le_mul_of_nonneg_right hc (hnn b (by omega))
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (b + 1),
        (((b + 1).choose (i + 1) : ℕ) : ℝ) * kapRec kap0 ck Cbar (b - i) :=
      (hnn b (by omega)).trans h2
    calc kapRec kap0 ck Cbar b ≤ ∑ i ∈ Finset.range (b + 1),
          (((b + 1).choose (i + 1) : ℕ) : ℝ) * kapRec kap0 ck Cbar (b - i) := h2
      _ = 1 * ∑ i ∈ Finset.range (b + 1),
          (((b + 1).choose (i + 1) : ℕ) : ℝ) * kapRec kap0 ck Cbar (b - i) := (one_mul _).symm
      _ ≤ ck * kap0 * Cbar (b + 1) * ∑ i ∈ Finset.range (b + 1),
          (((b + 1).choose (i + 1) : ℕ) : ℝ) * kapRec kap0 ck Cbar (b - i) :=
        mul_le_mul_of_nonneg_right (hfac b hb) hs0
  intro b m hbm hmn
  induction m, hbm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (step m hmn)

/-- Item 2: for a smooth nonvanishing `κ` with `κ ≥ z_lo²` on the interval and
`|κ^(b)| ≤ C_b π_L^b ck`, the reciprocal `1/κ` is in the class with amplitude
`kapRec (z_lo²)⁻¹ ck Cbar n`. -/
private theorem tMem_inv (D : Frame) (n : ℕ) (κ : ℝ → ℝ) (C Cbar : ℕ → ℝ) (zlo ck : ℝ)
    (hz : 0 < zlo) (hck : 0 ≤ ck) (hCb1 : ∀ b : ℕ, b ≤ n → 1 ≤ Cbar b)
    (hC : ∀ b j : ℕ, j ≤ b → b ≤ n → C j ≤ Cbar b) (hs : ContDiffOn ℝ ∞ κ D.cdom)
    (hne : ∀ t ∈ D.cdom, κ t ≠ 0) (hlow : ∀ t ∈ D.I, zlo ^ 2 ≤ κ t)
    (hb : ∀ b : ℕ, b ≤ n → ∀ t ∈ D.I, |iteratedDeriv b κ t| ≤ C b * D.piL ^ b * ck) :
    TMem D (fun _ ↦ 1) (kapRec (zlo ^ 2)⁻¹ ck Cbar n) n (fun t ↦ (κ t)⁻¹) := by
  have hk0 : 0 < zlo ^ 2 := by positivity
  have hkap : 0 ≤ (zlo ^ 2)⁻¹ := inv_nonneg.2 hk0.le
  have hCb0 : ∀ b : ℕ, b ≤ n → 0 ≤ Cbar b := fun b hb' ↦ zero_le_one.trans (hCb1 b hb')
  have hnn := kapRec_nonneg (ck := ck) hkap hck hCb0
  have hP := piL_nonneg D
  have hfac : ∀ b : ℕ, b + 1 ≤ n → 1 ≤ ck * (zlo ^ 2)⁻¹ * Cbar (b + 1) := by
    intro b hb'
    have h1 := hlow D.tin D.tin_mem_I
    have h2 := hb 0 (by omega) D.tin D.tin_mem_I
    rw [iteratedDeriv_zero, pow_zero, mul_one] at h2
    have h3 : C 0 ≤ Cbar (b + 1) := hC (b + 1) 0 (by omega) hb'
    have h4 : zlo ^ 2 ≤ Cbar (b + 1) * ck := by
      calc zlo ^ 2 ≤ κ D.tin := h1
        _ ≤ |κ D.tin| := le_abs_self _
        _ ≤ C 0 * ck := h2
        _ ≤ Cbar (b + 1) * ck := mul_le_mul_of_nonneg_right h3 hck
    calc (1 : ℝ) = zlo ^ 2 * (zlo ^ 2)⁻¹ := (mul_inv_cancel₀ hk0.ne').symm
      _ ≤ (Cbar (b + 1) * ck) * (zlo ^ 2)⁻¹ := mul_le_mul_of_nonneg_right h4 hkap
      _ = ck * (zlo ^ 2)⁻¹ * Cbar (b + 1) := by ring
  have hsg : ContDiffOn ℝ ∞ (fun t ↦ (κ t)⁻¹) D.cdom := hs.inv hne
  have key : ∀ b : ℕ, b ≤ n → ∀ t ∈ D.I,
      |iteratedDeriv b (fun t ↦ (κ t)⁻¹) t| ≤ kapRec (zlo ^ 2)⁻¹ ck Cbar b * D.piL ^ b := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
    intro hbn t ht
    have hκt : 0 < κ t := hk0.trans_le (hlow t ht)
    cases b with
    | zero =>
      rw [iteratedDeriv_zero, kapRec_zero, pow_zero, mul_one, abs_inv, abs_of_pos hκt]
      exact inv_anti₀ hk0 (hlow t ht)
    | succ b =>
      have htc : t ∈ D.cdom := D.I_subset_cdom ht
      have hκd : ContDiffAt ℝ (↑(b + 1)) κ t :=
        (hs.contDiffAt (D.isOpen_cdom.mem_nhds htc)).of_le (by exact_mod_cast le_top)
      have hgd : ContDiffAt ℝ (↑(b + 1)) (fun t ↦ (κ t)⁻¹) t :=
        (hsg.contDiffAt (D.isOpen_cdom.mem_nhds htc)).of_le (by exact_mod_cast le_top)
      have hL := iteratedDeriv_mul hκd hgd
      have h0 : iteratedDeriv (b + 1) (κ * fun t ↦ (κ t)⁻¹) t = 0 := by
        have heq : Set.EqOn (κ * fun t ↦ (κ t)⁻¹) (fun _ ↦ (1 : ℝ)) D.cdom :=
          fun u hu ↦ by simp [mul_inv_cancel₀ (hne u hu)]
        rw [heq.iteratedDeriv_of_isOpen D.isOpen_cdom (b + 1) htc, iteratedDeriv_const,
          ite_eq_right (by omega)]
      rw [h0, Finset.sum_range_succ'] at hL
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
        Nat.add_sub_add_right] at hL
      have hid : iteratedDeriv (b + 1) (fun t ↦ (κ t)⁻¹) t
          = -(∑ j ∈ Finset.range (b + 1), ((b + 1).choose (j + 1) : ℝ) * iteratedDeriv (j + 1) κ t
              * iteratedDeriv (b - j) (fun t ↦ (κ t)⁻¹) t) / κ t := by
        rw [eq_div_iff hκt.ne']
        linarith
      have hCbb : 0 ≤ Cbar (b + 1) := hCb0 (b + 1) hbn
      have hterm : ∀ j ∈ Finset.range (b + 1),
          |((b + 1).choose (j + 1) : ℝ) * iteratedDeriv (j + 1) κ t
              * iteratedDeriv (b - j) (fun t ↦ (κ t)⁻¹) t|
            ≤ Cbar (b + 1) * ck * D.piL ^ (b + 1) * ((((b + 1).choose (j + 1) : ℕ) : ℝ)
              * kapRec (zlo ^ 2)⁻¹ ck Cbar (b - j)) := by
        intro j hj
        have hjb : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [abs_mul, abs_mul, Nat.abs_cast]
        have e1 := hb (j + 1) (by omega) t ht
        have e2 := ih (b - j) (by omega) (by omega) t ht
        have e3 : C (j + 1) * D.piL ^ (j + 1) * ck ≤ Cbar (b + 1) * D.piL ^ (j + 1) * ck :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hC (b + 1) (j + 1) (by omega) hbn) (pow_nonneg hP _)) hck
        have epow : D.piL ^ (j + 1) * D.piL ^ (b - j) = D.piL ^ (b + 1) := by
          rw [← pow_add]; congr 1; omega
        calc ((b + 1).choose (j + 1) : ℝ) * |iteratedDeriv (j + 1) κ t|
              * |iteratedDeriv (b - j) (fun t ↦ (κ t)⁻¹) t|
            ≤ ((b + 1).choose (j + 1) : ℝ) * (Cbar (b + 1) * D.piL ^ (j + 1) * ck)
              * (kapRec (zlo ^ 2)⁻¹ ck Cbar (b - j) * D.piL ^ (b - j)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (e1.trans e3) (Nat.cast_nonneg _)) e2
                (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          _ = Cbar (b + 1) * ck * (D.piL ^ (j + 1) * D.piL ^ (b - j))
              * (((b + 1).choose (j + 1) : ℝ) * kapRec (zlo ^ 2)⁻¹ ck Cbar (b - j)) := by ring
          _ = _ := by rw [epow]
      calc |iteratedDeriv (b + 1) (fun t ↦ (κ t)⁻¹) t|
          = |∑ j ∈ Finset.range (b + 1), ((b + 1).choose (j + 1) : ℝ) * iteratedDeriv (j + 1) κ t
              * iteratedDeriv (b - j) (fun t ↦ (κ t)⁻¹) t| / κ t := by
            rw [hid, abs_div, abs_neg, abs_of_pos hκt]
        _ ≤ (∑ j ∈ Finset.range (b + 1), Cbar (b + 1) * ck * D.piL ^ (b + 1)
              * ((((b + 1).choose (j + 1) : ℕ) : ℝ) * kapRec (zlo ^ 2)⁻¹ ck Cbar (b - j)))
              / zlo ^ 2 := by
            refine div_le_div₀ (Finset.sum_nonneg (fun j _ ↦ ?_)) ?_ hk0 (hlow t ht)
            · exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (hnn _ (by omega)))
            · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
        _ = kapRec (zlo ^ 2)⁻¹ ck Cbar (b + 1) * D.piL ^ (b + 1) := by
            rw [← Finset.mul_sum, kapRec_succ, div_eq_mul_inv]; ring
  refine CascadeClasses.TMem.ofDerivBounds hsg (fun b hbn t ht ↦ (key b hbn t ht).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (kapRec_mono hkap hck hCb0 hfac b n hbn le_rfl) (pow_nonneg hP _)

end ClassAlgebraStatement

/-- Lemma 5.2 (f), the four items of the time class algebra together. -/
theorem ClassAlgebraStatement.proof : ClassAlgebraStatement :=
  ⟨Cascade.ClassAlgebraStatement.tMem_of_iteratedDeriv_le, Cascade.ClassAlgebraStatement.tMem_inv,
    Cascade.ClassAlgebraStatement.tMem_of_iteratedDeriv_le_of_monotone,
    Cascade.ClassAlgebraStatement.tMem_of_coeffBudget⟩

end AffineCore.Cascade
