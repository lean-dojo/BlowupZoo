/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.FDeriv.Mul

public import AffineCore.Cascade.Framework.Classes
public import PDE.FDeriv.PartialDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# The phase operators and separable products on the classes

We close the classes of `AffineCore.Cascade.Framework.Classes` under the phase operators of
`AffineCore.Cascade.Framework.Periodic`: the phase mean `smean` keeps a class (`YMem.smean`), the
oscillating part `Pne = φ - smean φ` has zero mean at twice the amplitude (`YMem.Pne`), and the
phase antiderivative `sAnti` has zero mean at the amplitude `π/2 · A` and differentiates back to `φ`
on zero-mean functions (`YMem.sAnti`, `Y0Mem.dd_s_sAnti`).

Separable products `c(t) P(s) g(a)` of a time coefficient, a periodic profile and a bump in the slow
variable are level functions (`YMem.sepProd`), their derivatives along a word splitting into the
three factors (`iter_sepProd`). Vanishing on the flat core `|a| < ℓ/2` passes through products,
derivatives, the phase operators and linear combinations.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.CascadeClasses

section SRules

/-- The phase mean of `f` at `x` is bounded by any bound on `f` along the phase circle through
`x`. -/
private theorem norm_smean_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P3 → E} {x : P3} {M : ℝ} (hM : ∀ σ : ℝ, ‖f (sAt x σ)‖ ≤ M) : ‖smean f x‖ ≤ M := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (f := fun σ ↦ f (sAt x σ)) (C := M) (fun σ _ ↦ hM σ)
  rw [sub_zero, abs_of_pos h2π] at hb
  calc ‖smean f x‖ = |(2 * π)⁻¹| * ‖∫ σ in (0 : ℝ)..2 * π, f (sAt x σ)‖ := by
        rw [smean, norm_smul, Real.norm_eq_abs]
    _ ≤ |(2 * π)⁻¹| * (M * (2 * π)) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = M := by rw [abs_of_pos (inv_pos.2 h2π)]; field_simp

/-- Derivatives of the phase mean: along a word without phase letters, the mean of the derivative,
and zero for a word with a phase letter. -/
private theorem iter_smean {D : Frame} {φ : P3 → ℝ} (hφ : ContDiffOn ℝ ∞ φ D.slab) (w : List Ltr) :
    EqOn (iter w (smean φ)) (if ns w = 0 then smean (iter w φ) else fun _ ↦ 0) D.slab := by
  induction w with
  | nil => intro x _; simp
  | cons l w ih =>
    intro x hx
    rw [iter_cons, dd_congr D.isOpen_slab ih l.vec hx]
    by_cases hw : ns w = 0
    · rw [ite_eq_left hw]
      have hsm : ContDiffOn ℝ ∞ (iter w φ) D.slab := contDiffOn_iter D.isOpen_slab hφ w
      cases l with
      | t =>
        rw [ite_eq_left (by simpa using hw), dd_smean_t D.isOpen_slab D.sCyl_slab hsm hx]; rfl
      | s =>
        rw [ite_eq_right (by simp [hw]), dd_smean_s D.isOpen_slab D.sCyl_slab hsm hx]
      | a k =>
        rw [ite_eq_left (by simpa using hw), dd_smean_a D.isOpen_slab D.sCyl_slab hsm k hx]; rfl
    · have hne : ¬ ns (l :: w) = 0 := by simp [ns_cons]; omega
      rw [ite_eq_right hw, ite_eq_right hne, dd_const]

/-- The phase mean of a bounded function is bounded with the same weight, amplitude and order. -/
theorem YBnd.smean {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : YBnd D ρ A n φ)
    (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) (hA : 0 ≤ A) :
    YBnd D ρ A n (smean φ) where
  smooth := contDiffOn_smean D.isOpen_slab D.sCyl_slab h.smooth
  periodic := (smean_sIndep φ).periodic
  bound w hw x hx ha := by
    rw [iter_smean h.smooth w (D.mem_slab_of_I hx)]
    by_cases hs : ns w = 0
    · rw [ite_eq_left hs, ← Real.norm_eq_abs]
      exact norm_smean_le (fun σ ↦ by
        rw [Real.norm_eq_abs]; exact h.bound w hw (sAt x σ) (by simpa using hx) (by simpa using ha))
    · rw [ite_eq_right hs, abs_zero]
      exact mul_nonneg (mul_nonneg hA (hρ _ hx)) (D.wcost_nonneg w)

/-- The phase mean of a level function is a level function. -/
theorem YMem.smean {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : YMem D ρ A n φ)
    (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) (hA : 0 ≤ A) :
    YMem D ρ A n (smean φ) :=
  ⟨h.toYBnd.smean hρ hA, fun x hx ↦ smean_eq_zero_of (fun σ ↦ h.suppA _ (by simpa using hx)),
    fun x hx ↦ smean_eq_zero_of (fun σ ↦ h.vanish _ (by simpa using hx))⟩

/-- The oscillating part `Pne φ` of a level function is a zero-mean level function of amplitude
`2 A`. -/
theorem YMem.Pne {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : YMem D ρ A n φ)
    (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) (hA : 0 ≤ A) :
    Y0Mem D ρ (A + A) n (Pne φ) where
  toYMem := h.sub (h.smean hρ hA)
  mean_zero _x hx := smean_Pne (sliceCont_of_contDiffOn D.sCyl_slab h.smooth hx)

/-- Derivatives commute with the phase antiderivative on the slab. -/
private theorem iter_sAnti {D : Frame} {φ : P3 → ℝ} (hφ : ContDiffOn ℝ ∞ φ D.slab) (w : List Ltr) :
    EqOn (iter w (sAnti φ)) (sAnti (iter w φ)) D.slab := by
  induction w with
  | nil => intro x _; rfl
  | cons l w ih =>
    intro x hx
    rw [iter_cons, dd_congr D.isOpen_slab ih l.vec hx,
      dd_sAnti D.isOpen_slab D.sCyl_slab (contDiffOn_iter D.isOpen_slab hφ w) l.vec hx]
    rfl

/-- The phase antiderivative of a level function is a zero-mean level function of amplitude
`π/2 · A`. -/
theorem YMem.sAnti {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ} (h : YMem D ρ A n φ) :
    Y0Mem D ρ (π / 2 * A) n (sAnti φ) where
  smooth := contDiffOn_sAnti D.isOpen_slab D.sCyl_slab h.smooth
  periodic := sAnti_periodic h.periodic
  bound w hw x hx ha := by
    rw [iter_sAnti h.smooth w (D.mem_slab_of_I hx), ← Real.norm_eq_abs, mul_assoc, mul_assoc]
    refine norm_sAnti_le (fun u _ ↦ ?_)
    rw [Real.norm_eq_abs, sub_smul_svec, ← mul_assoc]
    exact h.bound w hw _ (by simpa using hx) (by simpa using ha)
  suppA x hx := sAnti_eq_zero_of (fun σ ↦ h.suppA _ (by simpa using hx))
  vanish x hx := sAnti_eq_zero_of (fun σ ↦ h.vanish _ (by simpa using hx))
  mean_zero x hx := smean_sAnti D.isOpen_slab D.sCyl_slab h.smooth h.periodic hx

/-- For zero-mean level functions the phase antiderivative inverts `∂_s`: `∂_s (sAnti φ) = φ` on the
slab. -/
theorem Y0Mem.dd_s_sAnti {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ} {φ : P3 → ℝ}
    (h : Y0Mem D ρ A n φ) : EqOn (dd Ltr.s.vec (sAnti φ)) φ D.slab := by
  intro x hx
  rw [CascadeClasses.dd_s_sAnti D.isOpen_slab D.sCyl_slab h.smooth h.periodic hx, Pne,
      h.mean_zero x hx,
    sub_zero]

end SRules

section Profiles

open PDE

/-- A profile in the phase lifted to `P3`: `x ↦ P(s)`. -/
@[expose] def slift (P : ℝ → ℝ) : P3 → ℝ := fun x ↦ P x.2.1

/-- A function of the slow variable lifted to `P3`: `x ↦ g(a)`. -/
@[expose] def alift (g : R2 → ℝ) : P3 → ℝ := fun x ↦ g x.2.2

/-- The derivative of `g` at `a` in the direction `u`. -/
@[expose] def ddA (u : R2) (g : R2 → ℝ) (a : R2) : ℝ := fderiv ℝ g a u

/-- The slow letters of a word, as a word of plane directions. -/
def aword : List Ltr → List (Fin 2)
  | [] => []
  | Ltr.a k :: w => k :: aword w
  | _ :: w => aword w

/-- The empty word has no slow letters. -/
@[simp] theorem aword_nil : aword [] = [] := by rfl
/-- A time letter adds no slow letter. -/
@[simp] theorem aword_cons_t (w : List Ltr) : aword (Ltr.t :: w) = aword w := by rfl
/-- A phase letter adds no slow letter. -/
@[simp] theorem aword_cons_s (w : List Ltr) : aword (Ltr.s :: w) = aword w := by rfl
/-- A slow letter `a k` adds the direction `k`. -/
@[simp] theorem aword_cons_a (k : Fin 2) (w : List Ltr) : aword (Ltr.a k :: w) = k :: aword w := by
  rfl

/-- The slow part of a word has length `na w`. -/
private theorem length_aword (w : List Ltr) : (aword w).length = na w := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp [ih]

/-- The derivative of a lifted phase profile in direction `v` is `v.2.1 P'(s)`. -/
theorem dd_slift {P : ℝ → ℝ} {x : P3} (hP : DifferentiableAt ℝ P x.2.1) (v : P3) :
    dd v (slift P) x = v.2.1 * deriv P x.2.1 := by
  have hl : HasFDerivAt (fun y : P3 ↦ y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ R2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2))) x :=
    ((ContinuousLinearMap.fst ℝ ℝ R2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2))).hasFDerivAt
  have h := hP.hasDerivAt.hasFDerivAt.comp x hl
  simp only [dd]
  rw [show slift P = (P ∘ fun y : P3 ↦ y.2.1) from rfl, h.fderiv]
  simp [smul_eq_mul]

/-- The derivative of a lifted slow function in direction `v` is the derivative of `g` in the slow
component of `v`. -/
theorem dd_alift {g : R2 → ℝ} {x : P3} (hg : DifferentiableAt ℝ g x.2.2) (v : P3) :
    dd v (alift g) x = ddA v.2.2 g x.2.2 := by
  have hl : HasFDerivAt (fun y : P3 ↦ y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ R2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2))) x :=
    ((ContinuousLinearMap.snd ℝ ℝ R2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2))).hasFDerivAt
  have h := hg.hasFDerivAt.comp x hl
  simp only [dd, ddA]
  rw [show alift g = (g ∘ fun y : P3 ↦ y.2.2) from rfl, h.fderiv]
  simp

/-- The derivative in the zero direction is zero. -/
private theorem ddA_zero (g : R2 → ℝ) (a : R2) : ddA 0 g a = 0 := by simp [ddA]

/-- Derivatives of a separable product `c(t) P(s) g(a)` along a word: the `nt w`-th derivative of
`c` times the `ns w`-th derivative of `P` times the slow partial of `g` along the slow letters. -/
private theorem iter_sepProd {D : Frame} {c P : ℝ → ℝ} {g : R2 → ℝ} (hc : ContDiffOn ℝ ∞ c D.cdom)
    (hP : ContDiff ℝ ∞ P)
    (hg : ContDiff ℝ ∞ g) (w : List Ltr) :
    EqOn (iter w (fun x ↦ c x.1 * P x.2.1 * g x.2.2))
      (fun x ↦ iteratedDeriv (nt w) c x.1 * iteratedDeriv (ns w) P x.2.1 *
        iteratedPartialDeriv (aword w) g x.2.2)
      D.slab := by
  induction w with
  | nil => intro x _; simp [iteratedPartialDeriv]
  | cons l w ih =>
    intro x hx
    rw [iter_cons, dd_congr D.isOpen_slab ih l.vec hx]
    set c' := iteratedDeriv (nt w) c with hc'
    set P' := iteratedDeriv (ns w) P with hP'
    set g' := iteratedPartialDeriv (aword w) g with hg'
    have hc's : ContDiffOn ℝ ∞ c' D.cdom := contDiffOn_iteratedDeriv_of_isOpen D.isOpen_cdom hc _
    have hP's : ContDiff ℝ ∞ P' := by
      have := contDiffOn_iteratedDeriv_of_isOpen isOpen_univ hP.contDiffOn (ns w)
      exact contDiffOn_univ.1 this
    have hg's : ContDiff ℝ ∞ g' := contDiff_top_iteratedPartialDeriv hg _
    have hcd : DifferentiableAt ℝ c' x.1 :=
      (hc's.contDiffAt (D.isOpen_cdom.mem_nhds hx)).differentiableAt (by simp)
    have hPd : DifferentiableAt ℝ P' x.2.1 := (hP's.differentiable (by simp)).differentiableAt
    have hgd : DifferentiableAt ℝ g' x.2.2 := (hg's.differentiable (by simp)).differentiableAt
    have hF : DifferentiableAt ℝ (tlift c') x := by
      have := (hcd.hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × R2)))
      exact this.differentiableAt
    have hG : DifferentiableAt ℝ (slift P') x :=
      (hPd.hasFDerivAt.comp x (((ContinuousLinearMap.fst ℝ ℝ R2).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2))).hasFDerivAt)).differentiableAt
    have hH : DifferentiableAt ℝ (alift g') x :=
      (hgd.hasFDerivAt.comp x (((ContinuousLinearMap.snd ℝ ℝ R2).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × R2))).hasFDerivAt)).differentiableAt
    have hFG : DifferentiableAt ℝ (fun y ↦ tlift c' y * slift P' y) x := hF.mul hG
    have e1 := dd_bilin (ContinuousLinearMap.mul ℝ ℝ) hFG hH l.vec
    have e2 := dd_bilin (ContinuousLinearMap.mul ℝ ℝ) hF hG l.vec
    simp only [ContinuousLinearMap.mul_apply'] at e1 e2
    have hfun : (fun y : P3 ↦ c' y.1 * P' y.2.1 * g' y.2.2)
        = fun y ↦ (fun y ↦ tlift c' y * slift P' y) y * alift g' y := rfl
    rw [hfun, e1, e2, dd_tlift hcd, dd_slift hPd, dd_alift hgd]
    cases l with
    | t =>
      simp only [Ltr.vec_t_fst, Ltr.vec_t_snd_fst, Ltr.vec_t_snd_snd, one_mul, zero_mul, ddA_zero,
        add_zero, mul_zero, nt_cons, ns_cons, aword_cons_t, Ltr.isT_t, Ltr.isS_t, ite_true,
        Bool.false_eq_true, ite_false, tlift, slift, alift, hc', hP', hg', iteratedDeriv_succ]
    | s =>
      simp only [Ltr.vec_s_fst, Ltr.vec_s_snd_fst, Ltr.vec_s_snd_snd, one_mul, zero_mul, ddA_zero,
        add_zero, mul_zero, zero_add, nt_cons, ns_cons, aword_cons_s, Ltr.isT_s,
          Ltr.isS_s, ite_true,
        Bool.false_eq_true, ite_false, tlift, slift, alift, hc', hP', hg', iteratedDeriv_succ]
    | a k =>
      simp only [Ltr.vec_a_fst, Ltr.vec_a_snd_fst, Ltr.vec_a_snd_snd, zero_mul,
        add_zero, mul_zero, zero_add, nt_cons, ns_cons, aword_cons_a, Ltr.isT_a, Ltr.isS_a,
        Bool.false_eq_true, ite_false, tlift, slift, alift, hc', hP', hg', iteratedPartialDeriv]
      rfl

/-- Separable products are level functions: for `c ∈ TMem` vanishing before `t_in`, `P` smooth, `2π`
periodic with derivatives bounded by `A_s`, and `g` smooth, supported in the ball of radius `ℓ` with
slow derivatives bounded by `A_g ℓ^(-|u|)`, the product `c P g` is in `YMem` with amplitude
`A_t A_s A_g`. -/
theorem YMem.sepProd {D : Frame} {ρ : ℝ → ℝ} {n : ℕ} {c P : ℝ → ℝ} {g : R2 → ℝ} {At As Ag : ℝ}
    (hc : TMem D ρ At n c) (hc0 : ∀ t, t ≤ D.tin → c t = 0)
    (hP : ContDiff ℝ ∞ P) (hPper : Function.Periodic P (2 * π))
    (hPb : ∀ i ≤ n, ∀ s : ℝ, |iteratedDeriv i P s| ≤ As)
    (hg : ContDiff ℝ ∞ g) (hgs : ∀ a : R2, D.ell < ‖a‖ → g a = 0)
    (hgb : ∀ u : List (Fin 2), u.length ≤ n → ∀ a : R2, ‖a‖ ≤ D.ell →
      |iteratedPartialDeriv u g a| ≤ Ag * D.ell⁻¹ ^ u.length)
    (hρ : ∀ t ∈ D.I, 0 ≤ ρ t) (hAt : 0 ≤ At) (hAs : 0 ≤ As) :
    YMem D ρ (At * As * Ag) n (fun x ↦ c x.1 * P x.2.1 * g x.2.2) where
  smooth := by
    refine ((contDiffOn_tlift hc.smooth).mul ?_).mul ?_
    · exact (hP.comp (contDiff_fst.comp contDiff_snd)).contDiffOn
    · exact (hg.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  periodic x := by
    change c (x + sPer).1 * P (x + sPer).2.1 * g (x + sPer).2.2 = c x.1 * P x.2.1 * g x.2.2
    simp only [sPer, Prod.fst_add, Prod.snd_add, add_zero, hPper x.2.1]
  bound w hw x hx ha := by
    rw [iter_sepProd hc.smooth hP hg w (D.mem_slab_of_I hx), abs_mul, abs_mul]
    have h1 := hc.bound (nt w) ((nt_le_length w).trans hw) x.1 hx
    have h2 := hPb (ns w) ((ns_le_length w).trans hw) x.2.1
    have h3 := hgb (aword w) (by rw [length_aword]; exact (na_le_length w).trans hw) x.2.2 ha
    rw [length_aword] at h3
    calc |iteratedDeriv (nt w) c x.1| * |iteratedDeriv (ns w) P x.2.1| *
          |iteratedPartialDeriv (aword w) g x.2.2|
        ≤ (At * ρ x.1 * D.piL ^ nt w) * As * (Ag * D.ell⁻¹ ^ na w) := by
          apply mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) ?_) h3 (abs_nonneg _) ?_
          · exact mul_nonneg (mul_nonneg hAt (hρ _ hx)) (pow_nonneg D.piL_pos.le _)
          · exact mul_nonneg (mul_nonneg (mul_nonneg hAt (hρ _ hx)) (pow_nonneg D.piL_pos.le _)) hAs
      _ = At * As * Ag * ρ x.1 * D.wcost w := by simp [Frame.wcost]; ring
  suppA x hx := by simp [hgs x.2.2 hx]
  vanish x hx := by simp [hc0 x.1 hx]

end Profiles

section InnerCore

/-- The inner core `{x ∈ slab | |a| < ℓ/2}` is open. -/
theorem isOpen_core (D : Frame) : IsOpen (D.slab ∩ {x : P3 | ‖x.2.2‖ < D.ell / 2}) :=
  D.isOpen_slab.inter (isOpen_lt
    (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const)

/-- A product vanishes on the flat core if its left factor does. -/
theorem FlatCore.mul_left {D : Frame} {φ : P3 → ℝ} (h : FlatCore D φ) (ψ : P3 → ℝ) :
    FlatCore D (fun x ↦ φ x * ψ x) := fun x hs hx ↦ by simp [h x hs hx]

/-- A product vanishes on the flat core if its right factor does. -/
theorem FlatCore.mul_right {D : Frame} {ψ : P3 → ℝ} (h : FlatCore D ψ) (φ : P3 → ℝ) :
    FlatCore D (fun x ↦ φ x * ψ x) := fun x hs hx ↦ by simp [h x hs hx]

/-- Directional derivatives of a function vanishing on the flat core vanish there. -/
theorem FlatCore.dd {D : Frame} {φ : P3 → ℝ} (h : FlatCore D φ) (v : P3) : FlatCore D (dd v φ) := by
  intro x hs hx
  have hev : φ =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
    Filter.eventuallyEq_of_mem ((isOpen_core D).mem_nhds ⟨hs, hx⟩) (fun y hy ↦ h y hy.1 hy.2)
  simp only [CascadeClasses.dd, hev.fderiv_eq]
  simp

/-- The phase mean of a function vanishing on the flat core vanishes there. -/
theorem FlatCore.smean {D : Frame} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P3 → E} (h : FlatCore D f) : FlatCore D (smean f) :=
  fun x hs hx ↦ smean_eq_zero_of (fun σ ↦ h _ (D.sCyl_slab x hs σ) (by simpa using hx))

/-- The phase antiderivative of a function vanishing on the flat core vanishes there. -/
theorem FlatCore.sAnti {D : Frame} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P3 → E} (h : FlatCore D f) : FlatCore D (sAnti f) :=
  fun x hs hx ↦ sAnti_eq_zero_of (fun σ ↦ h _ (D.sCyl_slab x hs σ) (by simpa using hx))

/-- The oscillating part of a function vanishing on the flat core vanishes there. -/
theorem FlatCore.Pne {D : Frame} {φ : P3 → ℝ} (h : FlatCore D φ) : FlatCore D (Pne φ) :=
  fun x hs hx ↦ by simp [CascadeClasses.Pne, h x hs hx, h.smean x hs hx]

/-- Sums of functions vanishing on the flat core vanish there. -/
theorem FlatCore.add {D : Frame} {φ ψ : P3 → ℝ} (hφ : FlatCore D φ) (hψ : FlatCore D ψ) :
    FlatCore D (fun x ↦ φ x + ψ x) :=
  fun x hs hx ↦ by simp [hφ x hs hx, hψ x hs hx]

/-- Differences of functions vanishing on the flat core vanish there. -/
theorem FlatCore.sub {D : Frame} {φ ψ : P3 → ℝ} (hφ : FlatCore D φ) (hψ : FlatCore D ψ) :
    FlatCore D (fun x ↦ φ x - ψ x) :=
  fun x hs hx ↦ by simp [hφ x hs hx, hψ x hs hx]

/-- Zero vanishes on the flat core. -/
theorem FlatCore.zero (D : Frame) : FlatCore D (fun _ ↦ (0 : ℝ)) := fun _ _ _ ↦ rfl

/-- Finite sums of functions vanishing on the flat core vanish there. -/
theorem FlatCore.fsum {D : Frame} {ι : Type*} (s : Finset ι) {f : ι → P3 → ℝ}
    (h : ∀ i ∈ s, FlatCore D (f i)) :
    FlatCore D (fun x ↦ ∑ i ∈ s, f i x) :=
  fun x hs hx ↦ Finset.sum_eq_zero (fun i hi ↦ h i hi x hs hx)

/-- Negatives of functions vanishing on the flat core vanish there. -/
theorem FlatCore.neg {D : Frame} {φ : P3 → ℝ} (hφ : FlatCore D φ) : FlatCore D (fun x ↦ -φ x) :=
  fun x hs hx ↦ by simp [hφ x hs hx]

/-- Constant multiples of functions vanishing on the flat core vanish there. -/
theorem FlatCore.const_mul {D : Frame} {φ : P3 → ℝ} (hφ : FlatCore D φ) (c : ℝ) :
    FlatCore D (fun x ↦ c * φ x) :=
  fun x hs hx ↦ by simp [hφ x hs hx]

end InnerCore

end AffineCore.CascadeClasses
