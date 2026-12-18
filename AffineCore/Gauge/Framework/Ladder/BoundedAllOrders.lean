/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.Main
import AffineCore.Gauge.Statement.Ladders
public import AffineCore.Gauge.Framework.Ladder.LinearSystem
import AffineCore.Gauge.Framework.Ladder.Compose
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Functions bounded with all their derivatives

`IsBoundedAllOrders t₁ T f`: `f` is smooth on `[t₁, T)` and each of its derivatives is bounded
there. The class is closed under the operations the skeleton readings are built from: constants,
linear maps, sums, bilinear maps, products, inner products, matrix products, coordinates, powers,
composition with functions smooth on a neighbourhood of the range and with bounded derivatives there
(`bao_comp_on`, giving `sin`, `cos`, profiles and inverses bounded away from zero), `unitAt`, `perp`
and outer products. A bounded solution of a linear ODE with a coefficient in the class is in the
class (`bao_of_linearODE`). Windows covering `[t₁, T)` with uniform bounds, in particular laddered
windows with ladder sums bounded uniformly (`bao_of_laddered_windows`), give the class as well.
-/

public section

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace AffineCore.TimeRegularity

open BoussinesqBlowup Ladders LadderAux

/-- Constants are bounded with all derivatives. -/
theorem bao_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) (t₁ T : ℝ) :
    IsBoundedAllOrders t₁ T (fun _ : ℝ ↦ c) := by
  refine ⟨contDiffOn_const, fun n ↦ ⟨‖c‖, fun t _ ↦ ?_⟩⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rw [iteratedDerivWithin_zero]
  · rw [iteratedDerivWithin_const_eq_zero c _ h, norm_zero]; exact norm_nonneg _

/-- Continuous linear images keep the class. -/
theorem bao_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {t₁ T : ℝ} {f : ℝ → E} (L : E →L[ℝ] F')
    (hf : IsBoundedAllOrders t₁ T f) : IsBoundedAllOrders t₁ T (fun t ↦ L (f t)) := by
  obtain ⟨hs, hb⟩ := hf
  refine ⟨L.contDiff.fun_comp_contDiffOn hs, fun n ↦ ?_⟩
  obtain ⟨K, hK⟩ := hb n
  refine ⟨‖L‖ * K, fun t ht ↦ ?_⟩
  have hft : ContDiffWithinAt ℝ (n : ℕ) f (Ico t₁ T) t :=
    (hs t ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_left L hft (uniqueDiffOn_Ico t₁ T)
    ht (i := n) le_rfl
  have h1 : ‖iteratedDerivWithin n (fun t ↦ L (f t)) (Ico t₁ T) t‖
      = ‖iteratedFDerivWithin ℝ n (L ∘ f) (Ico t₁ T) t‖ := by
    rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    rfl
  rw [h1, hcomp]
  calc ‖L.compContinuousMultilinearMap (iteratedFDerivWithin ℝ n f (Ico t₁ T) t)‖
      ≤ ‖L‖ * ‖iteratedFDerivWithin ℝ n f (Ico t₁ T) t‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ‖L‖ * K := by
        rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
        exact mul_le_mul_of_nonneg_left (hK t ht) (norm_nonneg _)

/-- Sums keep the class. -/
theorem bao_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₁ T : ℝ} {f g : ℝ → E}
    (hf : IsBoundedAllOrders t₁ T f) (hg : IsBoundedAllOrders t₁ T g) :
    IsBoundedAllOrders t₁ T (fun t ↦ f t + g t) := by
  refine ⟨hf.1.add hg.1, fun n ↦ ?_⟩
  obtain ⟨K, hK⟩ := hf.2 n
  obtain ⟨K', hK'⟩ := hg.2 n
  refine ⟨K + K', fun t ht ↦ ?_⟩
  rw [iteratedDerivWithin_fun_add ht (uniqueDiffOn_Ico t₁ T)
    ((hf.1 t ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n))
      ((hg.1 t ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n))]
  exact (norm_add_le _ _).trans (add_le_add (hK t ht) (hK' t ht))

/-- Negatives keep the class. -/
theorem bao_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₁ T : ℝ} {f : ℝ → E}
    (hf : IsBoundedAllOrders t₁ T f) : IsBoundedAllOrders t₁ T (fun t ↦ -f t) := by
  refine ⟨hf.1.neg, fun n ↦ ?_⟩
  obtain ⟨K, hK⟩ := hf.2 n
  exact ⟨K, fun t ht ↦ by rw [iteratedDerivWithin_fun_neg, norm_neg]; exact hK t ht⟩

/-- Differences keep the class. -/
theorem bao_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₁ T : ℝ} {f g : ℝ → E}
    (hf : IsBoundedAllOrders t₁ T f) (hg : IsBoundedAllOrders t₁ T g) :
    IsBoundedAllOrders t₁ T (fun t ↦ f t - g t) := by
  have := bao_add hf (bao_neg hg)
  simpa only [sub_eq_add_neg] using this

/-- Finite sums keep the class. -/
theorem bao_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₁ T : ℝ} {ι : Type*}
    {F : ι → ℝ → E} (s : Finset ι) (hF : ∀ i ∈ s, IsBoundedAllOrders t₁ T (F i)) :
    IsBoundedAllOrders t₁ T (fun t ↦ ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := bao_const (0 : E) t₁ T
    simpa only [Finset.sum_empty] using this
  | insert a s ha ih =>
    have h := bao_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h

/-- Continuous bilinear images keep the class, by the Leibniz rule. -/
private theorem bao_bilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {t₁ T : ℝ} {f : ℝ → E} {g : ℝ → F'} (B : E →L[ℝ] F' →L[ℝ] G)
    (hf : IsBoundedAllOrders t₁ T f) (hg : IsBoundedAllOrders t₁ T g) :
    IsBoundedAllOrders t₁ T (fun t ↦ B (f t) (g t)) := by
  obtain ⟨hfs, hfb⟩ := hf
  obtain ⟨hgs, hgb⟩ := hg
  refine ⟨(B.contDiff.comp_contDiffOn hfs).clm_apply hgs, fun n ↦ ?_⟩
  choose Kf hKf using hfb
  choose Kg hKg using hgb
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Kf i * Kg (n - i), fun t ht ↦ ?_⟩
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
      (hfs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n))
    (hgs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)) (uniqueDiffOn_Ico t₁ T) ht
      (n := n) le_rfl
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (norm_nonneg B))
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact mul_le_mul (hKf i t ht) (hKg (n - i) t ht) (norm_nonneg _)
    ((norm_nonneg _).trans (hKf i t ht))

/-- Products of real functions keep the class. -/
theorem bao_mul {t₁ T : ℝ} {f g : ℝ → ℝ} (hf : IsBoundedAllOrders t₁ T f)
    (hg : IsBoundedAllOrders t₁ T g) : IsBoundedAllOrders t₁ T (fun t ↦ f t * g t) := by
  have := bao_bilin (ContinuousLinearMap.mul ℝ ℝ) hf hg
  simpa only [ContinuousLinearMap.mul_apply'] using this

/-- Scalar multiples by a function in the class keep it. -/
theorem bao_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₁ T : ℝ} {f : ℝ → ℝ}
    {g : ℝ → E} (hf : IsBoundedAllOrders t₁ T f) (hg : IsBoundedAllOrders t₁ T g) :
    IsBoundedAllOrders t₁ T (fun t ↦ f t • g t) := by
  have := bao_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf hg
  simpa only [ContinuousLinearMap.lsmul_apply] using this

/-- Constant multiples keep the class. -/
theorem bao_const_mul {t₁ T : ℝ} {f : ℝ → ℝ} (c : ℝ) (hf : IsBoundedAllOrders t₁ T f) :
    IsBoundedAllOrders t₁ T (fun t ↦ c * f t) :=
  bao_mul (bao_const c t₁ T) hf

/-- Inner products keep the class. -/
theorem bao_inner {t₁ T : ℝ} {f g : ℝ → R2} (hf : IsBoundedAllOrders t₁ T f)
    (hg : IsBoundedAllOrders t₁ T g) : IsBoundedAllOrders t₁ T (fun t ↦ inner ℝ (f t) (g t)) := by
  have h := bao_bilin (innerSL ℝ (E := R2)) hf hg
  have hfun : (fun t ↦ inner ℝ (f t) (g t)) = fun t ↦ innerSL ℝ (f t) (g t) :=
    funext fun t ↦ (innerSL_apply_apply (𝕜 := ℝ) (f t) (g t)).symm
  rw [hfun]
  exact h

/-- Applying a matrix function in the class to a vector function in the class keeps it. -/
private theorem bao_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {t₁ T : ℝ} {A : ℝ → E →L[ℝ] F'} {g : ℝ → E}
    (hA : IsBoundedAllOrders t₁ T A) (hg : IsBoundedAllOrders t₁ T g) :
    IsBoundedAllOrders t₁ T (fun t ↦ A t (g t)) := by
  have := bao_bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] F')) hA hg
  simpa only [ContinuousLinearMap.id_apply] using this

/-- Compositions of operator functions in the class keep it. -/
private theorem bao_op_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {t₁ T : ℝ} {A : ℝ → F' →L[ℝ] G} {A' : ℝ → E →L[ℝ] F'}
    (hA : IsBoundedAllOrders t₁ T A) (hA' : IsBoundedAllOrders t₁ T A') :
    IsBoundedAllOrders t₁ T (fun t ↦ (A t).comp (A' t)) := by
  have := bao_bilin (ContinuousLinearMap.compL ℝ E F' G) hA hA'
  simpa only [ContinuousLinearMap.compL_apply] using this

/-- Products of 2×2 matrix functions keep the class. -/
theorem bao_mat_comp {t₁ T : ℝ} {A A' : ℝ → Mat2} (hA : IsBoundedAllOrders t₁ T A)
    (hA' : IsBoundedAllOrders t₁ T A') : IsBoundedAllOrders t₁ T (fun t ↦ (A t).comp (A' t)) :=
  bao_op_comp hA hA'

/-- 2×2 matrices applied to vectors keep the class. -/
theorem bao_mat_apply {t₁ T : ℝ} {A : ℝ → Mat2} {g : ℝ → R2} (hA : IsBoundedAllOrders t₁ T A)
    (hg : IsBoundedAllOrders t₁ T g) : IsBoundedAllOrders t₁ T (fun t ↦ A t (g t)) :=
  bao_clm_apply hA hg

/-- Coordinates of a plane vector function in the class are in the class. -/
theorem bao_coord {t₁ T : ℝ} {f : ℝ → R2} (hf : IsBoundedAllOrders t₁ T f) (i : Fin 2) :
    IsBoundedAllOrders t₁ T (fun t ↦ f t i) := by
  exact bao_clm_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) hf

/-- Powers keep the class. -/
theorem bao_pow {t₁ T : ℝ} {f : ℝ → ℝ} (hf : IsBoundedAllOrders t₁ T f) (n : ℕ) :
    IsBoundedAllOrders t₁ T (fun t ↦ f t ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using bao_const (1 : ℝ) t₁ T
  | succ n ih =>
    have := bao_mul ih hf
    simpa only [pow_succ] using this

/-- The class passes to a later start time. -/
theorem bao_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₁ T : ℝ} {f : ℝ → E}
    (hf : IsBoundedAllOrders t₁ T f) {t₁' : ℝ} (h : t₁ ≤ t₁') : IsBoundedAllOrders t₁' T f := by
  have hsub : Ico t₁' T ⊆ Ico t₁ T := Ico_subset_Ico_left h
  refine ⟨hf.1.mono hsub, fun n ↦ ?_⟩
  obtain ⟨K, hK⟩ := hf.2 n
  refine ⟨K, fun t ht ↦ ?_⟩
  have heq : iteratedDerivWithin n f (Ico t₁' T) t = iteratedDerivWithin n f (Ico t₁ T) t := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hsub (uniqueDiffOn_Ico t₁' T) (uniqueDiffOn_Ico t₁ T)
        (hf.1.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)) ht]
  rw [heq]
  exact hK t (hsub ht)

/-- Globally smooth functions are in the class on every interval. -/
private theorem bao_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₁ T : ℝ}
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : IsBoundedAllOrders t₁ T f := by
  refine ⟨hf.contDiffOn, fun n ↦ ?_⟩
  have hcont : Continuous (iteratedDeriv n f) :=
    hf.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := t₁) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨B, fun t ht ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico t₁ T)
      (hf.of_le (by exact_mod_cast le_top)).contDiffAt ht]
  exact hB t (Ico_subset_Icc_self ht)

/-- Composition `g ∘ f` is in the class when `f` is, `f` stays in `V ⊆ U`, `g` is smooth on the open
`U` and every derivative of `g` is bounded on `V`. -/
private theorem bao_comp_on {t₁ T : ℝ} {f : ℝ → ℝ} (hf : IsBoundedAllOrders t₁ T f) {g : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {V : Set ℝ} (hVU : V ⊆ U)
    (hV : ∀ t ∈ Ico t₁ T, f t ∈ V) (hgb : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ V, ‖iteratedDeriv n g x‖ ≤ C) :
    IsBoundedAllOrders t₁ T (fun t ↦ g (f t)) := by
  have hmaps : MapsTo f (Ico t₁ T) U := fun t ht ↦ hVU (hV t ht)
  refine ⟨hg.comp hf.1 hmaps, fun n ↦ ?_⟩
  choose Cg hCg using hgb
  choose Bf hBf using hf.2
  refine ⟨∑ c : OrderedFinpartition n, Cg c.length * ∏ j, Bf (c.partSize j), fun t ht ↦ ?_⟩
  have hcomp : iteratedDerivWithin n (fun t ↦ g (f t)) (Ico t₁ T) t =
      ∑ c : OrderedFinpartition n, iteratedDerivWithin c.length g U (f t) *
        ∏ j, iteratedDerivWithin (c.partSize j) f (Ico t₁ T) t :=
    iteratedDerivWithin_comp_eq_sum_orderedFinpartition (hg (f t) (hmaps ht)) (hf.1 t ht)
      hU.uniqueDiffOn (uniqueDiffOn_Ico t₁ T) ht hmaps (by exact_mod_cast le_top)
  rw [hcomp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [norm_mul, norm_prod, iteratedDerivWithin_of_isOpen hU (hmaps ht)]
  have hout : ‖iteratedDeriv c.length g (f t)‖ ≤ Cg c.length := hCg c.length (f t) (hV t ht)
  have hin : ∏ j, ‖iteratedDerivWithin (c.partSize j) f (Ico t₁ T) t‖ ≤ ∏ j, Bf (c.partSize j) :=
    Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ hBf (c.partSize j) t ht
  exact mul_le_mul hout hin (Finset.prod_nonneg fun j _ ↦ norm_nonneg _)
    ((norm_nonneg _).trans hout)

/-- Composition with a globally smooth `g` with bounded derivatives keeps the class. -/
private theorem bao_comp {t₁ T : ℝ} {f : ℝ → ℝ} (hf : IsBoundedAllOrders t₁ T f) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgb : ∀ n : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖iteratedDeriv n g x‖ ≤ C) :
    IsBoundedAllOrders t₁ T (fun t ↦ g (f t)) :=
  bao_comp_on hf isOpen_univ hg.contDiffOn (subset_univ _) (fun _ _ ↦ mem_univ _)
    fun n ↦ (hgb n).imp fun _ hC x _ ↦ hC x

/-- `sin ∘ f` is in the class. -/
theorem bao_sin {t₁ T : ℝ} {f : ℝ → ℝ} (hf : IsBoundedAllOrders t₁ T f) :
    IsBoundedAllOrders t₁ T (fun t ↦ Real.sin (f t)) :=
  bao_comp hf Real.contDiff_sin fun n ↦ ⟨1, fun x ↦ by
    rw [Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_sin_le_one n x⟩

/-- `cos ∘ f` is in the class. -/
private theorem bao_cos {t₁ T : ℝ} {f : ℝ → ℝ} (hf : IsBoundedAllOrders t₁ T f) :
    IsBoundedAllOrders t₁ T (fun t ↦ Real.cos (f t)) :=
  bao_comp hf Real.contDiff_cos fun n ↦ ⟨1, fun x ↦ by
    rw [Real.norm_eq_abs]
    exact Real.abs_iteratedDeriv_cos_le_one n x⟩

/-- A smooth profile `η (Γ (t - t0))` is in the class. -/
theorem bao_profile {t₁ T : ℝ} (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (Γ t0 : ℝ) :
    IsBoundedAllOrders t₁ T (fun t ↦ η (Γ * (t - t0))) :=
  bao_of_contDiff (hη.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const))))

/-- `1 / f` is in the class when `f` is and `f ≥ r > 0`. -/
theorem bao_inv {t₁ T : ℝ} {f : ℝ → ℝ} (hf : IsBoundedAllOrders t₁ T f) {r : ℝ} (hr : 0 < r)
    (hfr : ∀ t ∈ Ico t₁ T, r ≤ f t) : IsBoundedAllOrders t₁ T (fun t ↦ (f t)⁻¹) := by
  have hU : IsOpen (Ioi (r / 2)) := isOpen_Ioi
  have hg : ContDiffOn ℝ ∞ (fun y : ℝ ↦ y⁻¹) (Ioi (r / 2)) :=
    contDiffOn_id.inv fun y hy ↦ (lt_trans (half_pos hr) hy).ne'
  have hVU : Ici r ⊆ Ioi (r / 2) := fun y hy ↦ lt_of_lt_of_le (half_lt_self hr) hy
  refine bao_comp_on hf hU hg hVU hfr fun n ↦ ⟨(n.factorial : ℝ) / r ^ (n + 1), fun x hx ↦ ?_⟩
  rw [Real.norm_eq_abs]
  exact LadderAux.abs_iteratedDeriv_inv_le hr (le_trans hx (le_abs_self x)) n

/-- Derivatives within a closed window agree with those within `[t₁, T)`. -/
theorem bao_iteratedDerivWithin_Icc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₁ T : ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Ico t₁ T)) {a b : ℝ} (hab : a < b)
    (ha : t₁ ≤ a) (hb : b < T) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin n f (Icc a b) t = iteratedDerivWithin n f (Ico t₁ T) t := by
  have hsub : Icc a b ⊆ Ico t₁ T := fun s hs ↦ ⟨ha.trans hs.1, lt_of_le_of_lt hs.2 hb⟩
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab) (uniqueDiffOn_Ico t₁ T)
      (hf.of_le (by exact_mod_cast le_top)) ht]

/-- A function smooth on `[t₁, T)` is in the class if closed windows inside cover `[t₁, T)` with
uniform bounds on every derivative. -/
theorem bao_of_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₁ T : ℝ}
    {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Ico t₁ T)) {ι : Type*} (a b : ι → ℝ)
    (hwin : ∀ i, t₁ ≤ a i ∧ a i < b i ∧ b i < T)
    (hcover : ∀ t ∈ Ico t₁ T, ∃ i, t ∈ Icc (a i) (b i))
    (hbd : ∀ n : ℕ, ∃ B : ℝ, ∀ i, ∀ t ∈ Icc (a i) (b i),
      ‖iteratedDerivWithin n f (Icc (a i) (b i)) t‖ ≤ B) :
    IsBoundedAllOrders t₁ T f := by
  refine ⟨hf, fun n ↦ ?_⟩
  obtain ⟨B, hB⟩ := hbd n
  refine ⟨B, fun t ht ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcover t ht
  obtain ⟨h1, h2, h3⟩ := hwin i
  rw [← bao_iteratedDerivWithin_Icc_eq hf h2 h1 h3 n hi]
  exact hB i t hi

/-- A bounded solution of `Y' = B(t) Y` with `B` in the class is in the class. -/
theorem bao_of_linearODE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₁ T : ℝ}
    {Bop : ℝ → E →L[ℝ] E} (hB : IsBoundedAllOrders t₁ T Bop) {Y : ℝ → E}
    (hODE : ∀ t ∈ Ico t₁ T, HasDerivWithinAt Y (Bop t (Y t)) (Ico t₁ T) t)
    {K : ℝ} (hK : ∀ t ∈ Ico t₁ T, ‖Y t‖ ≤ K) : IsBoundedAllOrders t₁ T Y := by
  refine ⟨contDiffOn_of_linearODE (uniqueDiffOn_Ico t₁ T) hB.1 hODE, fun n ↦ ?_⟩
  choose c hc using hB.2
  have hc' : ∀ i ≤ n, ∀ t ∈ Ico t₁ T,
      ‖iteratedDerivWithin i Bop (Ico t₁ T) t‖ ≤ c i * (1 : ℝ) ^ (i + 1) := by
    intro i _ t ht
    rw [one_pow, mul_one]
    exact hc i t ht
  refine ⟨|Dconst c n 0| * K, fun t ht ↦ ?_⟩
  have h := norm_iteratedDerivWithin_le_of_linearODE_Ico hB.1 hODE hc' (m := n) (Nat.le_succ n) ht
  rw [one_pow, mul_one] at h
  calc ‖iteratedDerivWithin n Y (Ico t₁ T) t‖ ≤ Dconst c n 0 * ‖Y t‖ := h
    _ ≤ |Dconst c n 0| * ‖Y t‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ ≤ |Dconst c n 0| * K := mul_le_mul_of_nonneg_left (hK t ht) (abs_nonneg _)



/-- Laddered windows: if windows `[a_l, b_l]` for `l ≥ m` cover `[t₁, T)`, `f` is laddered on each
with sizes `Sz` and ladder sums at most `L k` uniformly in `l`, and the constants are nonnegative,
then `f` is in the class (version for orders `k ≥ 1` in the sum hypothesis). -/
theorem bao_of_laddered_windows_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₁ T : ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Ico t₁ T)) (a b : ℕ → ℝ) (m : ℕ)
    (hwin : ∀ l : ℕ, m ≤ l → t₁ ≤ a l ∧ a l < b l ∧ b l < T)
    (hcover : ∀ t ∈ Ico t₁ T, ∃ l : ℕ, m ≤ l ∧ t ∈ Icc (a l) (b l))
    (C : ℕ → ℝ) (Sz : ℝ) (X : ℕ → ℝ) (amp : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (hlad : ∀ n l : ℕ, m ≤ l → Ladders.IsLaddered C n (a l) (b l) f Sz X (amp l) l)
    (hsum : ∀ k l : ℕ, 1 ≤ k → m ≤ l → Ladders.ladderSum X (amp l) l k ≤ L k)
    (hC : ∀ k : ℕ, 0 ≤ C k) : IsBoundedAllOrders t₁ T f := by
  refine bao_of_cover hf (ι := {l : ℕ // m ≤ l}) (fun i ↦ a i.val) (fun i ↦ b i.val)
    (fun i ↦ hwin i.val i.property) (fun t ht ↦ ?_) (fun n ↦ ?_)
  · obtain ⟨l, hl, ht'⟩ := hcover t ht
    exact ⟨⟨l, hl⟩, ht'⟩
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · refine ⟨Sz, fun i t ht ↦ ?_⟩
      rw [hn, iteratedDerivWithin_zero]
      exact (hlad 0 i.val i.property).2.1 t ht
    · refine ⟨C n * L n, fun i t ht ↦ ?_⟩
      have h := (hlad n i.val i.property).2.2 n hn le_rfl t ht
      exact h.trans (mul_le_mul_of_nonneg_left (hsum n i.val hn i.property) (hC n))

/-- `bao_of_laddered_windows_pos` with the ladder sum bounded at every order. -/
theorem bao_of_laddered_windows {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₁ T : ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Ico t₁ T)) (a b : ℕ → ℝ) (m : ℕ)
    (hwin : ∀ l : ℕ, m ≤ l → t₁ ≤ a l ∧ a l < b l ∧ b l < T)
    (hcover : ∀ t ∈ Ico t₁ T, ∃ l : ℕ, m ≤ l ∧ t ∈ Icc (a l) (b l))
    (C : ℕ → ℝ) (Sz : ℝ) (X : ℕ → ℝ) (amp : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (hlad : ∀ n l : ℕ, m ≤ l → Ladders.IsLaddered C n (a l) (b l) f Sz X (amp l) l)
    (hsum : ∀ k l : ℕ, m ≤ l → Ladders.ladderSum X (amp l) l k ≤ L k) (hC : ∀ k : ℕ, 0 ≤ C k) :
    IsBoundedAllOrders t₁ T f :=
  bao_of_laddered_windows_pos hf a b m hwin hcover C Sz X amp L hlad (fun k l _ hl ↦ hsum k l hl) hC

/-- The class transfers along functions equal on `[t₁, T)`. -/
theorem bao_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₁ T : ℝ} {f g : ℝ → E}
    (hfg : ∀ t ∈ Ico t₁ T, f t = g t) (hg : IsBoundedAllOrders t₁ T g) :
    IsBoundedAllOrders t₁ T f := by
  refine ⟨hg.1.congr hfg, fun n ↦ ?_⟩
  obtain ⟨B, hB⟩ := hg.2 n
  refine ⟨B, fun t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr (fun s hs ↦ hfg s hs) ht]
  exact hB t ht

/-- `unitAt ∘ φ` is in the class. -/
theorem bao_unitAt {t₁ T : ℝ} {φ : ℝ → ℝ} (hφ : IsBoundedAllOrders t₁ T φ) :
    IsBoundedAllOrders t₁ T (fun t ↦ Mat2.unitAt (φ t)) := by
  change IsBoundedAllOrders t₁ T (fun t ↦ Real.sin (φ t) • e 0 + Real.cos (φ t) • e 1)
  exact bao_add (bao_smul (bao_sin hφ) (bao_const (e 0) t₁ T))
    (bao_smul (bao_cos hφ) (bao_const (e 1) t₁ T))

/-- `perp ∘ v` is in the class. -/
theorem bao_perp {t₁ T : ℝ} {v : ℝ → R2} (hv : IsBoundedAllOrders t₁ T v) :
    IsBoundedAllOrders t₁ T (fun t ↦ Mat2.perp (v t)) := by
  change IsBoundedAllOrders t₁ T (fun t ↦ (-(v t 1)) • e 0 + (v t 0) • e 1)
  exact bao_add (bao_smul (bao_neg (bao_coord hv 1)) (bao_const (e 0) t₁ T))
    (bao_smul (bao_coord hv 0) (bao_const (e 1) t₁ T))

/-- Outer products keep the class. -/
theorem bao_outer {t₁ T : ℝ} {u v : ℝ → R2} (hu : IsBoundedAllOrders t₁ T u)
    (hv : IsBoundedAllOrders t₁ T v) :
      IsBoundedAllOrders t₁ T (fun t ↦ Mat2.outer (u t) (v t)) := by
  have h := bao_bilin ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ R2 R2).comp
    (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)) hv hu
  refine bao_congr (fun t _ ↦ ?_) h
  simp [Mat2.outer]

end AffineCore.TimeRegularity
