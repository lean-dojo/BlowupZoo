/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Kit.MixedBounds
import PDE.Analysis.Calculus.PowerBounds

public import BoussinesqBlowup.Original.Layer.TimeRates.Core.RecipeRows
import CAS.CEGA

/-!
# Time rows of products

Defines the time rows of presentations (`PresTimeRows`, `Pres2TimeRows`) and the Leibniz
convolution `rowConv` of two row bounds. Proves the Leibniz rule for time rows of a product of two
jointly smooth functions (`timeRows_mul_fun`, through `cnorm_iteratedDerivWithin_mul_le`) and of a
presentation times a coefficient whose rows hold only on a set containing the supports
(`timeRows_smulFun`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time rows of a presentation on a time set `J` up to order `jm`: every coefficient is jointly
smooth (`EnvSmooth`), and the `C^k` norm of its `j'`-th time derivative at time `t` is at most
`A j' k t`, for `j' ≤ jm` and every `k`. -/
@[expose] def PresTimeRows (J : Set ℝ) (P : Analysis.Pres) (jm : ℕ) (A : ℕ → ℕ → ℝ → ℝ) : Prop :=
  (∀ l q, EnvSmooth J (P.g l q)) ∧
  ∀ j' ≤ jm, ∀ (k : ℕ), ∀ t ∈ J, ∀ (l : ℕ) (q : Fin 2),
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦ P.g l q s x) J t) ≤
      ENNReal.ofReal (A j' k t)

/-- Time rows of a `Pres2`: rows `Aθ` for the temperature presentation and `Aω` for the vorticity
presentation. -/
@[expose] def Pres2TimeRows (J : Set ℝ) (P : Pres2) (jm : ℕ) (Aθ Aω : ℕ → ℕ → ℝ → ℝ) : Prop :=
  PresTimeRows J P.th jm Aθ ∧ PresTimeRows J P.om jm Aω

/-- The Leibniz convolution of two row bounds, `Σ_{i ≤ j'} C(j', i) 2 ^ k A i k t B (j' - i) k t`,
which bounds the time rows of a product. -/
@[expose] def rowConv (A B : ℕ → ℕ → ℝ → ℝ) (j' k : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) * 2 ^ k * A i k t * B (j' - i) k t

/-- A time derivative of a jointly smooth function is smooth in space at each time. -/
theorem timeRows_mul_fun_aux_xsmooth {a b : ℝ} (hab : a < b) (f : ℝ → R2 → ℝ)
    (hf : EnvSmooth (Icc a b) f)
    (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j (fun s ↦ f s x) (Icc a b) t) := by
  have h := Kit.contDiffOn_iteratedDerivWithin_slice_fst a b hab (fun z ↦ f z.1 z.2) hf j
  have hmap : ContDiff ℝ ∞ (fun x : R2 ↦ ((t, x) : ℝ × R2)) := contDiff_const.prodMk contDiff_id
  have hmaps : MapsTo (fun x : R2 ↦ ((t, x) : ℝ × R2)) univ (Icc a b ×ˢ univ) :=
    fun x _ ↦ ⟨ht, mem_univ _⟩
  exact contDiffOn_univ.1 (h.comp hmap.contDiffOn hmaps)

/-- A jointly smooth function is smooth in time at each point. -/
theorem timeRows_mul_fun_aux_tslice {a b : ℝ} (hab : a < b) (f : ℝ → R2 → ℝ)
    (hf : EnvSmooth (Icc a b) f)
    (x : R2) : ContDiffOn ℝ ∞ (fun s ↦ f s x) (Icc a b) :=
  (Kit.fderivWithin_prod_fst_eq_derivWithin a b hab (fun z ↦ f z.1 z.2) hf a
    (left_mem_Icc.2 hab.le) x).1

/-- Leibniz bound at one time `t` and one order `k`: the time derivatives of `f * g` are bounded by
the binomial sums of the bounds `A` of `f` and `A'` of `g`. -/
theorem cnorm_iteratedDerivWithin_mul_le {a b : ℝ} (hab : a < b) (f g : ℝ → R2 → ℝ)
    (hf : EnvSmooth (Icc a b) f)
    (hg : EnvSmooth (Icc a b) g) (jm k : ℕ) (A A' : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hA' : ∀ i, 0 ≤ A' i) (t : ℝ)
    (ht : t ∈ Icc a b)
    (hfA : ∀ i ≤ jm, Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t) ≤
      ENNReal.ofReal (A i))
    (hgA : ∀ i ≤ jm, Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) ≤
      ENNReal.ofReal (A' i)) :
    ∀ j' ≤ jm, Analysis.cnorm k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ f s x * g s x) (Icc a b) t) ≤
        ENNReal.ofReal (∑ i ∈ Finset.range (j' + 1),
          (j'.choose i : ℝ) * 2 ^ k * A i * A' (j' - i)) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro j' hj'
  have hLeib : (fun x ↦ iteratedDerivWithin j' (fun s ↦ f s x * g s x) (Icc a b) t) =
      fun x ↦ ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t * iteratedDerivWithin (j' - i)
          (fun s ↦ g s x) (Icc a b) t) := by
    funext x
    have hfx : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ f s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab f hf x) t ht).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ g s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab g hg x) t ht).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul ht hU hfx hgx
    have hfg : (fun s ↦ f s x * g s x) = (fun s ↦ f s x) * (fun s ↦ g s x) := rfl
    rw [hfg, hmul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLeib, ← Analysis.cnormOn_univ]
  have hterm : ∀ i ∈ Finset.range (j' + 1),
      Analysis.cnormOn univ k (fun x ↦ (j'.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t * iteratedDerivWithin (j' - i)
          (fun s ↦ g s x) (Icc a b) t)) ≤
      ENNReal.ofReal ((j'.choose i : ℝ) * 2 ^ k * A i * A' (j' - i)) := by
    intro i hi
    have hi' : i ≤ jm := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hj'
    have hji : j' - i ≤ jm := (Nat.sub_le j' i).trans hj'
    have hFs := (timeRows_mul_fun_aux_xsmooth hab f hf i t ht).contDiffOn (s := univ)
    have hGs := (timeRows_mul_fun_aux_xsmooth hab g hg (j' - i) t ht).contDiffOn (s := univ)
    have hFb : Analysis.cnormOn univ k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A i) := by
      rw [Analysis.cnormOn_univ]; exact hfA i hi'
    have hGb : Analysis.cnormOn univ k (fun x ↦
        iteratedDerivWithin (j' - i) (fun s ↦ g s x) (Icc a b) t) ≤
        ENNReal.ofReal (A' (j' - i)) := by
      rw [Analysis.cnormOn_univ]; exact hgA (j' - i) hji
    have hprod := Evolution.cnormOn_mul_le isOpen_univ hFs hGs (hA i) (hA' (j' - i)) hFb hGb
    have hnn : (0 : ℝ) ≤ 2 ^ k * A i * A' (j' - i) :=
      mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) k) (hA i)) (hA' (j' - i))
    have hc := Evolution.cnormOn_const_mul_le (j'.choose i : ℝ) hprod
    refine hc.trans (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j'.choose i : ℝ))]
    ring_nf
  have hsm : ∀ i ∈ Finset.range (j' + 1), ContDiffOn ℝ ∞ (fun x ↦ (j'.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t * iteratedDerivWithin (j' - i)
          (fun s ↦ g s x) (Icc a b) t))
        univ := by
    intro i _
    exact (contDiff_const.mul ((timeRows_mul_fun_aux_xsmooth hab f hf i t ht).mul
      (timeRows_mul_fun_aux_xsmooth hab g hg (j' - i) t ht))).contDiffOn
  exact Evolution.cnormOn_sum_le isOpen_univ (Finset.range (j' + 1))
    (fun i x ↦ (j'.choose i : ℝ) *
      (iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t * iteratedDerivWithin (j' - i)
        (fun s ↦ g s x) (Icc a b) t))
    hsm (fun i ↦ (j'.choose i : ℝ) * 2 ^ k * A i * A' (j' - i))
    (fun i _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) k)) (hA i))
      (hA' (j' - i))) hterm

/-- Leibniz rule for time rows: the product of two jointly smooth functions with time rows `A` and
`A'` is jointly smooth with time rows `rowConv A A'`. -/
theorem timeRows_mul_fun {a b : ℝ} (hab : a < b) (f g : ℝ → R2 → ℝ) (hf : EnvSmooth (Icc a b) f)
    (hg : EnvSmooth (Icc a b) g) (jm : ℕ) (A A' : ℕ → ℕ → ℝ → ℝ) (hA : ∀ i k t, 0 ≤ A i k t)
    (hA' : ∀ i k t, 0 ≤ A' i k t)
    (hfA : ∀ i ≤ jm, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A i k t))
    (hgA : ∀ i ≤ jm, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ g s x) (Icc a b) t) ≤
        ENNReal.ofReal (A' i k t)) :
    EnvSmooth (Icc a b) (fun t x ↦ f t x * g t x) ∧
    ∀ j' ≤ jm, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦ f s x * g s x) (Icc a b) t) ≤
        ENNReal.ofReal (rowConv A A' j' k t) := by
  refine ⟨hf.mul hg, fun j' hj' k t ht ↦ ?_⟩
  exact cnorm_iteratedDerivWithin_mul_le hab f g hf hg jm k (fun i ↦ A i k t) (fun i ↦ A' i k t)
    (fun i ↦ hA i k t) (fun i ↦ hA' i k t) t ht (fun i hi ↦ hfA i hi k t ht)
      (fun i hi ↦ hgA i hi k t ht) j' hj'

/-- Time rows of a sum: a sum of two jointly smooth functions with rows `A`, `A'` has rows
`A + A'`. -/
theorem timeRows_add_aux_sum2 {a b : ℝ} (hab : a < b) (u v : ℝ → R2 → ℝ)
    (hu : EnvSmooth (Icc a b) u)
    (hv : EnvSmooth (Icc a b) v) (jm : ℕ) (A A' : ℕ → ℕ → ℝ → ℝ) (hA : ∀ i k t, 0 ≤ A i k t)
    (hA' : ∀ i k t, 0 ≤ A' i k t)
    (huA : ∀ j' ≤ jm, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦ u s x) (Icc a b) t) ≤
        ENNReal.ofReal (A j' k t))
    (hvA : ∀ j' ≤ jm, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦ v s x) (Icc a b) t) ≤
        ENNReal.ofReal (A' j' k t)) :
    EnvSmooth (Icc a b) (fun t x ↦ u t x + v t x) ∧
    ∀ j' ≤ jm, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦ u s x + v s x) (Icc a b) t) ≤
        ENNReal.ofReal (A j' k t + A' j' k t) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨hu.add hv, fun j' hj' k t ht ↦ ?_⟩
  have hsum : (fun x ↦ iteratedDerivWithin j' (fun s ↦ u s x + v s x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦ u s x) (Icc a b) t +
        iteratedDerivWithin j' (fun s ↦ v s x) (Icc a b) t := by
    funext x
    have hux : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ u s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab u hu x) t ht).of_le (by exact_mod_cast le_top)
    have hvx : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ v s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab v hv x) t ht).of_le (by exact_mod_cast le_top)
    exact iteratedDerivWithin_fun_add ht hU hux hvx
  rw [hsum]
  have hus : ContDiff ℝ k (fun x ↦ iteratedDerivWithin j' (fun s ↦ u s x) (Icc a b) t) :=
    (timeRows_mul_fun_aux_xsmooth hab u hu j' t ht).of_le (by exact_mod_cast le_top)
  have hvs : ContDiff ℝ k (fun x ↦ iteratedDerivWithin j' (fun s ↦ v s x) (Icc a b) t) :=
    (timeRows_mul_fun_aux_xsmooth hab v hv j' t ht).of_le (by exact_mod_cast le_top)
  refine (Analysis.cnorm_add_le hus hvs).trans ?_
  rw [ENNReal.ofReal_add (hA j' k t) (hA' j' k t)]
  exact add_le_add (huA j' hj' k t ht) (hvA j' hj' k t ht)

/-- The zero function has every time row bound. -/
theorem timeRows_neg_Ppos_aux_zero (J : Set ℝ) (j' k : ℕ) (t : ℝ) (c : ℝ) :
    Analysis.cnorm k (fun _ : R2 ↦ iteratedDerivWithin j' (fun _ : ℝ ↦ (0 : ℝ)) J t) ≤
      ENNReal.ofReal c := by
  have h0 : (fun _ : R2 ↦ iteratedDerivWithin j' (fun _ : ℝ ↦ (0 : ℝ)) J t) = fun _ ↦ 0 := by
    norm_num
  rw [h0, Analysis.cnorm_zero]
  exact zero_le

/-- Pointwise Leibniz bound in space: derivatives of order `|w|` of `f g` at `x` are at most
`2 ^ |w| A B` when those of `f` and `g` are at most `A` and `B`. -/
theorem timeRows_smulFun_aux_leibniz_pt (x : R2) : ∀ (w : List (Fin 2)) (f g : R2 → ℝ) (A B : ℝ),
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    (∀ v : List (Fin 2), v.length ≤ w.length → |iteratedPartialDeriv v f x| ≤ A) →
    (∀ v : List (Fin 2), v.length ≤ w.length → |iteratedPartialDeriv v g x| ≤ B) →
    |iteratedPartialDeriv w (fun y ↦ f y * g y) x| ≤ 2 ^ w.length * A * B := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro f g A B _ _ hA hB
    have h1 := hA [] le_rfl
    have h2 := hB [] le_rfl
    change |f x| ≤ A at h1
    change |g x| ≤ B at h2
    change |f x * g x| ≤ 2 ^ 0 * A * B
    rw [pow_zero, one_mul, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  | append_singleton u i ih =>
    intro f g A B hf hg hA hB
    simp only [List.length_append, List.length_singleton] at hA hB ⊢
    have hf1 : ContDiff ℝ ∞ (∂[i] f) := contDiff_top_iteratedPartialDeriv hf [i]
    have hg1 : ContDiff ℝ ∞ (∂[i] g) := contDiff_top_iteratedPartialDeriv hg [i]
    have hA0 : ∀ v : List (Fin 2), v.length ≤ u.length → |iteratedPartialDeriv v f x| ≤ A :=
      fun v hv ↦ hA v (by omega)
    have hB0 : ∀ v : List (Fin 2), v.length ≤ u.length → |iteratedPartialDeriv v g x| ≤ B :=
      fun v hv ↦ hB v (by omega)
    have hA1 : ∀ v : List (Fin 2), v.length ≤ u.length →
        |iteratedPartialDeriv v (∂[i] f) x| ≤ A := by
      intro v hv
      have h := hA (v ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega)
      rwa [Analysis.iterPartial_append] at h
    have hB1 : ∀ v : List (Fin 2), v.length ≤ u.length →
        |iteratedPartialDeriv v (∂[i] g) x| ≤ B := by
      intro v hv
      have h := hB (v ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega)
      rwa [Analysis.iterPartial_append] at h
    have h1 := ih f (∂[i] g) A B hf hg1 hA0 hB1
    have h2 := ih g (∂[i] f) B A hg hf1 hB0 hA1
    have hfd : Differentiable ℝ f := hf.differentiable (by simp)
    have hgd : Differentiable ℝ g := hg.differentiable (by simp)
    have hsum : iteratedPartialDeriv (u ++ [i]) (fun y ↦ f y * g y) =
        fun y ↦ iteratedPartialDeriv u (fun y ↦ f y * ∂[i] g y) y +
          iteratedPartialDeriv u (fun y ↦ g y * ∂[i] f y) y := by
      rw [Analysis.iterPartial_append]
      change iteratedPartialDeriv u (∂[i] (fun y ↦ f y * g y)) = _
      rw [PDE.Analysis.partialDeriv_mul_eq hfd hgd i]
      have hcomm : (fun y ↦ ∂[i] f y * g y + f y * ∂[i] g y) =
          fun y ↦ f y * ∂[i] g y + g y * ∂[i] f y := by grind
      rw [hcomm]
      have hs1 : ContDiff ℝ (u.length : ℕ) (fun y ↦ f y * ∂[i] g y) :=
        (hf.mul hg1).of_le (by exact_mod_cast le_top)
      have hs2 : ContDiff ℝ (u.length : ℕ) (fun y ↦ g y * ∂[i] f y) :=
        (hg.mul hf1).of_le (by exact_mod_cast le_top)
      exact Analysis.iterPartial_add hs1 hs2 u le_rfl
    rw [hsum]
    calc |iteratedPartialDeriv u (fun y ↦ f y * ∂[i] g y) x +
          iteratedPartialDeriv u (fun y ↦ g y * ∂[i] f y) x|
        ≤ 2 ^ u.length * A * B + 2 ^ u.length * B * A := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = 2 ^ (u.length + 1) * A * B := by ring

/-- A `C^k` bound on a set `S` holds for the derivatives on the closure of `S`, by continuity. -/
theorem timeRows_smulFun_aux_closure {S : Set R2} {k : ℕ} {F : R2 → ℝ} (hF : ContDiff ℝ ∞ F)
    {c : ℝ} (hc : 0 ≤ c)
    (h : Analysis.cnormOn S k F ≤ ENNReal.ofReal c) :
    ∀ v : List (Fin 2), v.length ≤ k → ∀ x ∈ closure S, |iteratedPartialDeriv v F x| ≤ c := by
  intro v hv x hx
  have hcont : Continuous (fun y ↦ |iteratedPartialDeriv v F y|) :=
    continuous_abs.comp (contDiff_top_iteratedPartialDeriv hF v).continuous
  have hclosed : IsClosed {y : R2 | |iteratedPartialDeriv v F y| ≤ c} :=
    isClosed_le hcont continuous_const
  have hsub : S ⊆ {y : R2 | |iteratedPartialDeriv v F y| ≤ c} :=
    fun y hy ↦ Evolution.abs_iterPartial_le_of_cnormOn hc h v hv y hy
  exact closure_minimal hsub hclosed hx

/-- Off the closure of a set containing the supports of `g`, the products `F ∂ₜ^m g` and all their
space derivatives vanish. -/
theorem timeRows_smulFun_aux_vanish {J : Set ℝ} {S : Set R2} (g : ℝ → R2 → ℝ)
    (hsupp : ∀ s ∈ J, tsupport (g s) ⊆ S) (F : R2 → ℝ) (m : ℕ) {t : ℝ} (ht : t ∈ J)
    (w : List (Fin 2)) {x : R2} (hx : x ∉ closure S) :
    iteratedPartialDeriv w (fun y ↦ F y * iteratedDerivWithin m (fun s ↦ g s y) J t) x = 0 := by
  have hV : IsOpen (closure S)ᶜ := isClosed_closure.isOpen_compl
  have hEq : EqOn (fun y ↦ F y * iteratedDerivWithin m (fun s ↦ g s y) J t) (fun _ ↦ (0 : ℝ))
      (closure S)ᶜ := by
    intro y hy
    have hg0 : EqOn (fun s ↦ g s y) (fun _ ↦ (0 : ℝ)) J := by
      intro s hs
      have hyS : y ∉ tsupport (g s) := fun h ↦ hy (subset_closure (hsupp s hs h))
      exact image_eq_zero_of_notMem_tsupport hyS
    change F y * iteratedDerivWithin m (fun s ↦ g s y) J t = 0
    rw [iteratedDerivWithin_congr hg0 ht, iteratedDerivWithin_const]
    split_ifs <;> simp
  have h := Evolution.iterPartial_congr hV hEq w hx
  rw [h, Analysis.iterPartial_zero w]

/-- Time rows of a product with a coefficient: if `c` has time rows `Ac` on a set `S` containing the
supports of the coefficients of `P`, and `P` has time rows `A`, then `c P` has time rows
`rowConv Ac A`. -/
theorem timeRows_smulFun {a b : ℝ} (hab : a < b) (S : Set R2) (c : ℝ → R2 → ℝ)
    (P : Analysis.Pres) (jm : ℕ)
    (Ac A : ℕ → ℕ → ℝ → ℝ) (hAc : ∀ i k t, 0 ≤ Ac i k t) (hA : ∀ i k t, 0 ≤ A i k t)
    (hc : CoefTimeRows (Icc a b) S c jm Ac) (hP : PresTimeRows (Icc a b) P jm A)
    (hsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc a b, tsupport (P.g l q t) ⊆ S) :
    PresTimeRows (Icc a b) (Analysis.Pres.smulFun c P) jm (rowConv Ac A) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨fun l q ↦ ?_, fun j' hj' k t ht l q ↦ ?_⟩
  · change EnvSmooth (Icc a b) (fun t x ↦ c t x * P.g l q t x)
    exact hc.1.mul (hP.1 l q)
  change Analysis.cnorm k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ c s x * P.g l q s x) (Icc a b) t) ≤
    ENNReal.ofReal (rowConv Ac A j' k t)
  set g : ℝ → R2 → ℝ := P.g l q
  have hg : EnvSmooth (Icc a b) g := hP.1 l q
  have hLeib : (fun x ↦ iteratedDerivWithin j' (fun s ↦ c s x * g s x) (Icc a b) t) =
      fun x ↦ ∑ i ∈ Finset.range (j' + 1), (j'.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ c s x) (Icc a b) t * iteratedDerivWithin (j' - i)
          (fun s ↦ g s x) (Icc a b) t) := by
    funext x
    have hcx : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ c s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab c hc.1 x) t ht).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ g s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab g hg x) t ht).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul ht hU hcx hgx
    have hfg : (fun s ↦ c s x * g s x) = (fun s ↦ c s x) * (fun s ↦ g s x) := rfl
    rw [hfg, hmul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hLeib, ← Analysis.cnormOn_univ]
  have hrow : 0 ≤ rowConv Ac A j' k t := Finset.sum_nonneg fun i _ ↦
    mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) k)) (hAc i k t))
      (hA (j' - i) k t)
  refine Analysis.cnormOn_le_of_forall fun w hw x _ ↦ ?_
  have hFs : ∀ i, ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin i (fun s ↦ c s y) (Icc a b) t) :=
    fun i ↦ timeRows_mul_fun_aux_xsmooth hab c hc.1 i t ht
  have hGs : ∀ m, ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin m (fun s ↦ g s y) (Icc a b) t) :=
    fun m ↦ timeRows_mul_fun_aux_xsmooth hab g hg m t ht
  have hterm_s : ∀ i ∈ Finset.range (j' + 1), ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (j'.choose i : ℝ) *
      (iteratedDerivWithin i (fun s ↦ c s y) (Icc a b) t * iteratedDerivWithin (j' - i)
        (fun s ↦ g s y) (Icc a b) t)) :=
    fun i _ ↦ contDiff_const.mul ((hFs i).mul (hGs (j' - i)))
  rw [Analysis.iterPartial_finset_sum _ _ hterm_s w]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi' : i ≤ jm := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hj'
  have hji : j' - i ≤ jm := (Nat.sub_le j' i).trans hj'
  rw [Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  by_cases hx : x ∈ closure S
  · have hFb : ∀ v : List (Fin 2), v.length ≤ w.length →
        |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin i (fun s ↦ c s y) (Icc a b) t) x| ≤
            Ac i k t :=
      fun v hv ↦ timeRows_smulFun_aux_closure (hFs i) (hAc i k t) (hc.2 i hi' k t ht) v
            (hv.trans hw) x hx
    have hGb : ∀ v : List (Fin 2), v.length ≤ w.length →
        |iteratedPartialDeriv v (fun y ↦ iteratedDerivWithin (j' - i) (fun s ↦ g s y) (Icc a b) t)
            x| ≤ A (j' - i) k t := by
      intro v hv
      have h := hP.2 (j' - i) hji k t ht l q
      rw [← Analysis.cnormOn_univ] at h
      exact Evolution.abs_iterPartial_le_of_cnormOn (hA _ k t) h v (hv.trans hw) x (mem_univ _)
    have key := timeRows_smulFun_aux_leibniz_pt x w _ _ (Ac i k t) (A (j' - i) k t) (hFs i)
        (hGs (j' - i)) hFb hGb
    refine key.trans ?_
    have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hw
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (hAc i k t)) (hA _ k t)
  · rw [timeRows_smulFun_aux_vanish g (fun s hs ↦ hsupp l q s hs) _ (j' - i) ht w hx, abs_zero]
    exact mul_nonneg (pow_nonneg (by norm_num) k) (mul_nonneg (hAc i k t) (hA (j' - i) k t))

end Layer
end BoussinesqBlowup
