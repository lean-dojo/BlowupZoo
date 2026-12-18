/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.Operators
import PDE.FDeriv.PartialDeriv.Support.Iterated

import BoussinesqBlowup.Main
public import EulerBlowup.Ring
public import BoussinesqBlowup.Hypotheses
import BoussinesqBlowup.Analysis.Kit
import BoussinesqBlowup.Kit.MixedBounds
import BoussinesqBlowup.Kit.SmoothODE
import PDE.FDeriv.PartialDeriv
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Set.Finite.List
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Calculus in space and the cylindrical frame

Calculus kits for `R^3`: the `C^j` norm `cnorm3`, the Laplacian, `curl curl = ∇ div - Δ`, the
Leibniz rule and the comparisons between partial and Fréchet derivatives (`calc3_kit`,
`cnorm3_kit`), and the mixed time and space bounds `smoothForce_mixed_bounds` and
`norm_iteratedFDerivWithin_le_of_mixed3`. We also define the points off the axis `offAxis`, the
frame `eR`, `ePhi`, `eZ`, the meridional point `merid`, its inverse `embed0`, the solid torus
`solidTorus` and the lifts `liftFun`, `liftAzim`, `liftSwirl` and `liftPol`, which are smooth off
the axis (`frame_contDiffOn`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

open PDE

/-- The defining equations of `iteratedPartialDeriv` on spatial words, with the outer derivative
written as `pd3`, as one `simp` argument. -/
theorem iteratedPartialDeriv_word_pd3 :
    (∀ g : R3 → ℝ, iteratedPartialDeriv [] g = g) ∧
      ∀ (i : Fin 3) (w : List (Fin 3)) (g : R3 → ℝ),
        iteratedPartialDeriv (i :: w) g = pd3 i (iteratedPartialDeriv w g) :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The `C^j` norm on all of `R^3`: the supremum of all partial derivatives of order at most `j`. -/
@[expose] def cnorm3 (j : ℕ) (g : R3 → ℝ) : ℝ≥0∞ := Analysis.cnormOn univ j g

/-- A partial derivative of a `C^2` function on `R^3` is `C^1`. -/
private theorem s_cyl_0_aux_pd_contDiff2 (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (i : Fin 3) :
    ContDiff ℝ 1 (pd3 i g) := by apply ContDiff.partialDeriv <;> first | assumption | exact le_rfl

/-- The Laplacian of a `C^2` function on `R^3` is the sum of its three second partial
derivatives. -/
private theorem s_cyl_0_aux_lap (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (x : R3) :
    Δ g x = ∑ i : Fin 3, pd3 i (pd3 i g) x :=
  hg.contDiffAt.coordinate_laplacian_eq_laplacian.symm

/-- `pd3` of a difference of differentiable functions is the difference of the `pd3`s. -/
theorem s_cyl_0_aux_pd_sub (a b : R3 → ℝ) (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (i : Fin 3) (x : R3) : pd3 i (fun y ↦ a y - b y) x = pd3 i a x - pd3 i b x := by
  apply PDE.partialDeriv_sub <;> fun_prop

/-- `pd3` of a sum of three differentiable functions is the sum of the `pd3`s. -/
private theorem s_cyl_0_aux_pd_add3 (a b c : R3 → ℝ) (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b)
    (hc : Differentiable ℝ c) (i : Fin 3) (x : R3) :
    pd3 i (fun y ↦ a y + b y + c y) x = pd3 i a x + pd3 i b x + pd3 i c x := by
  change fderiv ℝ (a + b + c) x (e3 i) = _
  rw [fderiv_add ((ha x).add (hb x)) (hc x), fderiv_add (ha x) (hb x)]
  rfl

/-- The three components of `curl3 w` in terms of partial derivatives. -/
theorem s_cyl_0_aux_curl_apply (w : R3 → R3) (y : R3) :
    curl3 w y 0 = pd3 1 (fun y ↦ w y 2) y - pd3 2 (fun y ↦ w y 1) y ∧
    curl3 w y 1 = pd3 2 (fun y ↦ w y 0) y - pd3 0 (fun y ↦ w y 2) y ∧
    curl3 w y 2 = pd3 0 (fun y ↦ w y 1) y - pd3 1 (fun y ↦ w y 0) y := by
  simp [curl3, e3]

/-- For a `C^2` field, `curl curl w = ∇(div w) - Δw` componentwise. -/
private theorem s_cyl_0_aux_curlcurl (w : R3 → R3) (hw : ContDiff ℝ 2 w) (x : R3) (i : Fin 3) :
    curl3 (curl3 w) x i = pd3 i (div3 w) x - Δ (fun y ↦ w y i) x := by
  have hW : ∀ k, ContDiff ℝ 2 (fun y ↦ w y k) := fun k ↦ contDiff_euclidean.1 hw k
  have hD : ∀ j k, Differentiable ℝ (pd3 j (fun y ↦ w y k)) := fun j k ↦
    (s_cyl_0_aux_pd_contDiff2 _ (hW k) j).differentiable one_ne_zero
  have hc : ∀ k i j, pd3 i (pd3 j (fun y ↦ w y k)) x = pd3 j (pd3 i (fun y ↦ w y k)) x :=
    fun k i j ↦ partialDeriv_partialDeriv_comm i j (hW k) x
  have hc0 : (fun y ↦ curl3 w y 0) = fun y ↦ pd3 1 (fun y ↦ w y 2) y - pd3 2 (fun y ↦ w y 1) y :=
    funext fun y ↦ (s_cyl_0_aux_curl_apply w y).1
  have hc1 : (fun y ↦ curl3 w y 1) = fun y ↦ pd3 2 (fun y ↦ w y 0) y - pd3 0 (fun y ↦ w y 2) y :=
    funext fun y ↦ (s_cyl_0_aux_curl_apply w y).2.1
  have hc2 : (fun y ↦ curl3 w y 2) = fun y ↦ pd3 0 (fun y ↦ w y 1) y - pd3 1 (fun y ↦ w y 0) y :=
    funext fun y ↦ (s_cyl_0_aux_curl_apply w y).2.2
  have hdiv : div3 w = fun y ↦
      pd3 0 (fun y ↦ w y 0) y + pd3 1 (fun y ↦ w y 1) y + pd3 2 (fun y ↦ w y 2) y :=
    funext fun y ↦ by simp [div3, Fin.sum_univ_three]
  have hlap : ∀ k, Δ (fun y ↦ w y k) x = pd3 0 (pd3 0 (fun y ↦ w y k)) x +
      pd3 1 (pd3 1 (fun y ↦ w y k)) x + pd3 2 (pd3 2 (fun y ↦ w y k)) x := fun k ↦ by
    rw [s_cyl_0_aux_lap _ (hW k), Fin.sum_univ_three]
  have hdivpd : ∀ j, pd3 j (div3 w) x = pd3 j (pd3 0 (fun y ↦ w y 0)) x +
      pd3 j (pd3 1 (fun y ↦ w y 1)) x + pd3 j (pd3 2 (fun y ↦ w y 2)) x := fun j ↦ by
    rw [hdiv, s_cyl_0_aux_pd_add3 _ _ _ (hD 0 0) (hD 1 1) (hD 2 2)]
  obtain ⟨h0, h1, h2⟩ := s_cyl_0_aux_curl_apply (curl3 w) x
  fin_cases i
  · change curl3 (curl3 w) x 0 = pd3 0 (div3 w) x - Δ (fun y ↦ w y 0) x
    rw [h0, hc2, hc1, s_cyl_0_aux_pd_sub _ _ (hD 0 1) (hD 1 0),
        s_cyl_0_aux_pd_sub _ _ (hD 2 0) (hD 0 2),
      hdivpd, hlap]
    linarith [hc 1 1 0, hc 2 2 0]
  · change curl3 (curl3 w) x 1 = pd3 1 (div3 w) x - Δ (fun y ↦ w y 1) x
    rw [h1, hc0, hc2, s_cyl_0_aux_pd_sub _ _ (hD 1 2) (hD 2 1),
        s_cyl_0_aux_pd_sub _ _ (hD 0 1) (hD 1 0),
      hdivpd, hlap]
    linarith [hc 0 0 1, hc 2 2 1]
  · change curl3 (curl3 w) x 2 = pd3 2 (div3 w) x - Δ (fun y ↦ w y 2) x
    rw [h2, hc1, hc0, s_cyl_0_aux_pd_sub _ _ (hD 2 0) (hD 0 2),
        s_cyl_0_aux_pd_sub _ _ (hD 1 2) (hD 2 1),
      hdivpd, hlap]
    linarith [hc 0 0 2, hc 1 1 2]

/-- For a smooth function on `R^3`, the iterated partial derivative along a word is the iterated
Fréchet derivative applied to the corresponding basis vectors. -/
private theorem s_cyl_0_aux_iter_eq (f : R3 → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∀ (w : List (Fin 3)) (x : R3),
      iteratedPartialDeriv w f x = iteratedFDeriv ℝ w.length f x (fun k ↦ e3 (w.get k)) := by
  intro w
  induction w with
  | nil =>
    intro x
    simp [iteratedPartialDeriv_word_pd3]
  | cons i w ih =>
    intro x
    have hfun : iteratedPartialDeriv w f = fun y ↦
        iteratedFDeriv ℝ w.length f y (fun k ↦ e3 (w.get k)) :=
      funext ih
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) x :=
      (hf.differentiable_iteratedFDeriv
        (by rw [← WithTop.coe_natCast]; exact WithTop.coe_lt_coe.2 (ENat.natCast_lt_top _))) x
    change pd3 i (iteratedPartialDeriv w f) x = _
    rw [pd3, hfun, fderiv_continuousMultilinear_apply_const_apply hd]
    change _ = iteratedFDeriv ℝ (w.length + 1) f x (fun k ↦ e3 ((i :: w).get k))
    rw [iteratedFDeriv_succ_apply_left]
    congr 1

/-- The standard basis vectors of `R^3` have norm 1. -/
theorem s_cyl_0_aux_e3_norm (i : Fin 3) : ‖e3 i‖ = 1 := by
  simp [e3]

/-- The iterated Fréchet derivative on basis vectors indexed by `σ` is the iterated partial
derivative along the word `List.ofFn σ`. -/
private theorem s_cyl_0_aux_iter_ofFn (f : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (σ : Fin n → Fin 3) (x : R3) :
    iteratedFDeriv ℝ n f x (fun k ↦ e3 (σ k)) = iteratedPartialDeriv (List.ofFn σ) f x := by
  rw [s_cyl_0_aux_iter_eq f hf]
  have hlen : (List.ofFn σ).length = n := List.length_ofFn
  have key : ∀ (m : ℕ) (h : m = n) (v : Fin m → R3) (v' : Fin n → R3),
      (∀ k : Fin m, v k = v' (Fin.cast h k)) → iteratedFDeriv ℝ n f x v' =
        iteratedFDeriv ℝ m f x v := by
    intro m h v v' hv
    subst h
    congr 1
    funext k
    rw [hv k]
    rfl
  refine key _ hlen _ _ fun k ↦ ?_
  rw [List.get_ofFn]

/-- A vector of `R^3` is the sum of its coordinates times the basis vectors. -/
theorem s_cyl_0_aux_repr (v : R3) : v = ∑ i : Fin 3, v i • e3 i := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  have hb : ∀ i, (EuclideanSpace.basisFun (Fin 3) ℝ) i = e3 i := fun i ↦ by simp [e3]
  simp only [EuclideanSpace.basisFun_repr, hb] at h
  exact h.symm

/-- Each coordinate of a vector of `R^3` is at most its norm in absolute value. -/
theorem s_cyl_0_aux_coord_le (v : R3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v i

/-- An iterated partial derivative is bounded by the norm of the iterated Fréchet derivative of the
same order. -/
private theorem s_cyl_0_aux_le_fderiv (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (w : List (Fin 3)) (x : R3) :
    |iteratedPartialDeriv w g x| ≤ ‖iteratedFDeriv ℝ w.length g x‖ := by
  rw [s_cyl_0_aux_iter_eq g hg w x]
  refine (Real.norm_eq_abs _ ▸ ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hp : ∏ k : Fin w.length, ‖e3 (w.get k)‖ = 1 := by
    simp [s_cyl_0_aux_e3_norm]
  rw [hp, mul_one]

/-- If every iterated partial derivative of order `n` at `x` is at most `M`, the `n`-th Fréchet
derivative at `x` has norm at most `3^n M`. -/
private theorem s_cyl_0_aux_fderiv_le (f : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : R3) (M : ℝ)
    (hM : ∀ w : List (Fin 3), w.length = n → |iteratedPartialDeriv w f x| ≤ M) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ 3 ^ n * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (List.replicate n 0) List.length_replicate)
  have hσ : ∀ σ : Fin n → Fin 3, |iteratedFDeriv ℝ n f x (fun k ↦ e3 (σ k))| ≤ M := by
    intro σ
    rw [s_cyl_0_aux_iter_ofFn f hf n σ x]
    exact hM _ List.length_ofFn
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  set A := iteratedFDeriv ℝ n f x
  have hexp : A m = ∑ σ : Fin n → Fin 3, (∏ k, m k (σ k)) * A (fun k ↦ e3 (σ k)) := by
    have h1 : m = fun k ↦ ∑ i : Fin 3, m k i • e3 i := funext fun k ↦ s_cyl_0_aux_repr (m k)
    conv_lhs => rw [h1]
    rw [A.map_sum (fun k i ↦ m k i • e3 i)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [A.map_smul_univ (fun k ↦ m k (σ k)) (fun k ↦ e3 (σ k)), smul_eq_mul]
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Fin n → Fin 3, |(∏ k, m k (σ k)) * A (fun k ↦ e3 (σ k))| ≤
      (∏ k, ‖m k‖) * M := by
    intro σ
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul ?_ (hσ σ) (abs_nonneg _) (Finset.prod_nonneg fun k _ ↦ norm_nonneg _)
    exact Finset.prod_le_prod₀ (fun k _ ↦ abs_nonneg _) fun k _ ↦ s_cyl_0_aux_coord_le _ _
  refine (Finset.sum_le_sum fun σ _ ↦ hterm σ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  ring_nf
  rfl

/-- A smooth compactly supported function on `R^3` has all partial derivatives up to order `j`
uniformly bounded. -/
private theorem s_cyl_0_aux_cpt_bound (f : R3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : List (Fin 3), w.length ≤ j → ∀ x, |iteratedPartialDeriv w f x| ≤ K := by
  have hcw : ∀ w : List (Fin 3), HasCompactSupport (iteratedPartialDeriv w f) := fun w ↦
    hc.mono' ((subset_tsupport _).trans (tsupport_iteratedPartialDeriv_subset w f))
  have hb : ∀ w : List (Fin 3), ∃ C, ∀ x, ‖iteratedPartialDeriv w f x‖ ≤ C := fun w ↦
    ((contDiff_top_iteratedPartialDeriv hf) w).continuous.bounded_above_of_compact_support (hcw w)
  choose B hB using hb
  have hS := List.finite_length_le (Fin 3) j
  refine ⟨∑ w ∈ hS.toFinset, |B w|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  intro w hw x
  have h1 : |iteratedPartialDeriv w f x| ≤ |B w| :=
    ((Real.norm_eq_abs _).symm.le.trans (hB w x)).trans (le_abs_self _)
  exact h1.trans (Finset.single_le_sum (f := fun w ↦ |B w|) (fun _ _ ↦ abs_nonneg _)
    (hS.mem_toFinset.mpr (by simpa using hw)))

/-- A smooth compactly supported function has finite `C^j` norm, which bounds each of its partial
derivatives up to order `j`. -/
private theorem s_cyl_0_aux_cnorm (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (j : ℕ) :
    cnorm3 j g < ⊤ ∧
      ∀ (w : List (Fin 3)), w.length ≤ j → ∀ x, |iteratedPartialDeriv w g x| ≤
        (cnorm3 j g).toReal := by
  obtain ⟨K, _, hK⟩ := s_cyl_0_aux_cpt_bound g hg hc j
  have hle : cnorm3 j g ≤ ENNReal.ofReal K := by
    unfold cnorm3 Analysis.cnormOn
    refine iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun x ↦ iSup_le fun _ ↦ ?_
    rw [← eNorm_eq_nnNorm, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hK w hw x)
  have hlt : cnorm3 j g < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hlt, fun w hw x ↦ ?_⟩
  have h1 : (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) ≤ cnorm3 j g := by
    unfold cnorm3 Analysis.cnormOn
    exact le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le x (le_iSup_of_le (mem_univ _) le_rfl)))
  have h2 := ENNReal.toReal_mono hlt.ne h1
  rwa [ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs] at h2

/-- Calculus kit for `R^3`: the Laplacian as a sum of second partials, symmetry of second partials,
`curl curl = ∇ div - Δ`, and the comparisons between partial and Fréchet derivatives and the `C^j`
norm. -/
theorem calc3_kit :
    (∀ g : R3 → ℝ, ContDiff ℝ 2 g → ∀ x, Δ g x = ∑ i : Fin 3, pd3 i (pd3 i g) x) ∧
    (∀ g : R3 → ℝ, ContDiff ℝ 2 g → ∀ (i j : Fin 3) (x : R3),
      pd3 i (pd3 j g) x = pd3 j (pd3 i g) x) ∧
    (∀ w : R3 → R3, ContDiff ℝ 2 w → ∀ (x : R3) (i : Fin 3),
      curl3 (curl3 w) x i = pd3 i (div3 w) x - Δ (fun y ↦ w y i) x) ∧
    (∀ g : R3 → ℝ, ContDiff ℝ ∞ g → ∀ (w : List (Fin 3)) (x : R3), |iteratedPartialDeriv w g x| ≤
      ‖iteratedFDeriv ℝ w.length g x‖) ∧
    (∀ g : R3 → ℝ, ContDiff ℝ ∞ g → ∀ (n : ℕ) (x : R3) (M : ℝ),
      (∀ w : List (Fin 3), w.length = n → |iteratedPartialDeriv w g x| ≤ M) →
      ‖iteratedFDeriv ℝ n g x‖ ≤ 3 ^ n * M) ∧
    (∀ g : R3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ j : ℕ, cnorm3 j g < ⊤ ∧
      ∀ (w : List (Fin 3)), w.length ≤ j → ∀ x, |iteratedPartialDeriv w g x| ≤
        (cnorm3 j g).toReal) := by
  exact ⟨s_cyl_0_aux_lap, fun _ hg i j x ↦ partialDeriv_partialDeriv_comm i j hg x,
      s_cyl_0_aux_curlcurl, s_cyl_0_aux_le_fderiv,
    s_cyl_0_aux_fderiv_le, s_cyl_0_aux_cnorm⟩

/-- `pd3` is additive and commutes with scalars on differentiable functions. -/
private theorem s_cyl_k_aux_pd_add {f g : R3 → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g)
    (i : Fin 3) : pd3 i (f + g) = pd3 i f + pd3 i g ∧ ∀ c : ℝ, pd3 i (c • f) = c • pd3 i f := by
  refine ⟨?_, fun c ↦ ?_⟩
  · funext x; unfold pd3; rw [fderiv_add (hf x) (hg x)]; rfl
  · funext x; unfold pd3; rw [fderiv_const_smul (hf x)]; rfl

/-- Iterated partial derivatives are linear on smooth functions. -/
private theorem s_cyl_k_aux_iter_add {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∀ w : List (Fin 3), iteratedPartialDeriv w (f + g) = iteratedPartialDeriv w f +
      iteratedPartialDeriv w g ∧
      ∀ c : ℝ, iteratedPartialDeriv w (c • f) = c • iteratedPartialDeriv w f := fun w ↦ by
  exact ⟨iteratedPartialDeriv_add_of_contDiff w (contDiff_infty.1 hf _) (contDiff_infty.1 hg _),
    fun c ↦ iteratedPartialDeriv_const_smul c w f⟩

/-- A bound on all partial derivatives up to order `j` on `S` bounds the `C^j` norm on `S`. -/
private theorem s_cyl_k_aux_cnormOn_le {S : Set R3} {j : ℕ} {g : R3 → ℝ} {r : ℝ≥0∞}
    (h : ∀ w : List (Fin 3), w.length ≤ j → ∀ x ∈ S, (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) ≤ r) :
    Analysis.cnormOn S j g ≤ r := by
  unfold Analysis.cnormOn
  exact iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun x ↦ iSup_le fun hx ↦ h w hw x hx

/-- The `C^j` norm on `S` bounds every partial derivative of order at most `j` at points of `S`. -/
private theorem s_cyl_k_aux_le_cnormOn {S : Set R3} {j : ℕ} {g : R3 → ℝ} (w : List (Fin 3))
    (hw : w.length ≤ j) (x : R3) (hx : x ∈ S) : (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) ≤
      Analysis.cnormOn S j g := by
  unfold Analysis.cnormOn
  exact le_iSup_of_le w (le_iSup_of_le hw (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))

/-- A function vanishing on an open set has zero partial derivatives there. -/
private theorem s_cyl_k_aux_zero_pd (f : R3 → ℝ) (i : Fin 3) (U : Set R3) (hU : IsOpen U)
    (h0 : ∀ x ∈ U, f x = 0) : ∀ x ∈ U, pd3 i f x = 0 := by
  intro x hx
  have he : f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h0
  unfold pd3
  rw [he.fderiv_eq]
  simp

/-- A function vanishing on an open set has all iterated partial derivatives zero there. -/
private theorem s_cyl_k_aux_zero_iter (f : R3 → ℝ) (U : Set R3) (hU : IsOpen U)
    (h0 : ∀ x ∈ U, f x = 0) :
    ∀ w : List (Fin 3), ∀ x ∈ U, iteratedPartialDeriv w f x = 0
  | [] => h0
  | i :: w => s_cyl_k_aux_zero_pd _ i U hU (s_cyl_k_aux_zero_iter f U hU h0 w)

/-- The product rule for `pd3`. -/
private theorem s_cyl_k_aux_pd_mul {a b : R3 → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) (i : Fin 3)
    (x : R3) : pd3 i (fun y ↦ a y * b y) x = pd3 i a x * b x + a x * pd3 i b x := by
  apply partialDeriv_mul <;> fun_prop

/-- A finite sum, over a list, of differentiable functions is differentiable. -/
private theorem s_cyl_k_aux_list_diff {ι : Type*} (F : ι → R3 → ℝ)
    (hF : ∀ p, Differentiable ℝ (F p)) :
    ∀ L : List ι, Differentiable ℝ (fun y ↦ (L.map fun p ↦ F p y).sum)
  | [] => by simp
  | p :: L => by
      have e : (fun y ↦ ((p :: L).map fun p ↦ F p y).sum) = fun y ↦
          F p y + (fun y ↦ (L.map fun p ↦ F p y).sum) y := by
        rfl
      rw [e]; exact (hF p).add (s_cyl_k_aux_list_diff F hF L)

/-- `pd3` of a finite sum over a list is the sum of the `pd3`s. -/
private theorem s_cyl_k_aux_list_pd {ι : Type*} (F : ι → R3 → ℝ)
    (hF : ∀ p, Differentiable ℝ (F p)) (i : Fin 3)
    (x : R3) : ∀ L : List ι, pd3 i (fun y ↦ (L.map fun p ↦ F p y).sum) x =
      (L.map fun p ↦ pd3 i (F p) x).sum
  | [] => by simp [pd3]
  | p :: L => by
      have e : (fun y ↦ ((p :: L).map fun p ↦ F p y).sum) =
          (F p) + (fun y ↦ (L.map fun p ↦ F p y).sum) := by
        rfl
      rw [e, (s_cyl_k_aux_pd_add (hF p) (s_cyl_k_aux_list_diff F hF L) i).1, Pi.add_apply,
        s_cyl_k_aux_list_pd F hF i x L]
      simp

/-- Leibniz rule: the iterated partial derivative of `f g` along a word `w` is a sum of `2^|w|`
products of iterated partials of `f` and `g` whose orders add up to `|w|`. -/
private theorem s_cyl_k_aux_leibniz {f g : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∀ w : List (Fin 3), ∃ L : List (List (Fin 3) × List (Fin 3)), L.length = 2 ^ w.length ∧
      (∀ p ∈ L, p.1.length + p.2.length = w.length) ∧
      ∀ x, iteratedPartialDeriv w (fun y ↦ f y * g y) x =
        (L.map fun p ↦ iteratedPartialDeriv p.1 f x * iteratedPartialDeriv p.2 g x).sum
  | [] => ⟨[([], [])], by simp, by simp, fun x ↦ by simp [iteratedPartialDeriv_word_pd3]⟩
  | i :: w => by
      obtain ⟨L, hL1, hL2, hL3⟩ := s_cyl_k_aux_leibniz hf hg w
      refine ⟨L.flatMap fun p ↦ [(i :: p.1, p.2), (p.1, i :: p.2)], ?_, ?_, ?_⟩
      · rw [List.length_flatMap]; simp [hL1, pow_succ]
      · intro p hp
        rw [List.mem_flatMap] at hp
        obtain ⟨q, hq, hpq⟩ := hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpq
        have := hL2 q hq
        rcases hpq with rfl | rfl <;> simp <;> omega
      · intro x
        have e : iteratedPartialDeriv w (fun y ↦ f y * g y) = fun y ↦
            (L.map fun p ↦ iteratedPartialDeriv p.1 f y * iteratedPartialDeriv p.2 g y).sum :=
          funext (hL3)
        have hdf : ∀ v : List (Fin 3), Differentiable ℝ (iteratedPartialDeriv v f) := fun v ↦
          (contDiff_top_iteratedPartialDeriv hf v).differentiable (by simp)
        have hdg : ∀ v : List (Fin 3), Differentiable ℝ (iteratedPartialDeriv v g) := fun v ↦
          (contDiff_top_iteratedPartialDeriv hg v).differentiable (by simp)
        change pd3 i (iteratedPartialDeriv w (fun y ↦ f y * g y)) x = _
        rw [e, s_cyl_k_aux_list_pd (fun p y ↦
            iteratedPartialDeriv p.1 f y * iteratedPartialDeriv p.2 g y)
          (fun p ↦ (hdf p.1).mul (hdg p.2)) i x L,
          Analysis.sum_map_flatMap_pair (fun q : List (Fin 3) × List (Fin 3) ↦
            iteratedPartialDeriv q.1 f x * iteratedPartialDeriv q.2 g x)
            (fun p ↦ (i :: p.1, p.2)) (fun p ↦ (p.1, i :: p.2)) L]
        congr 1
        refine List.map_congr_left fun p _ ↦ ?_
        rw [s_cyl_k_aux_pd_mul (hdf p.1) (hdg p.2)]
        rfl

/-- A sum over a list of terms each bounded by `b` is bounded by the length times `b`. -/
private theorem s_cyl_k_aux_list_ennbound {ι : Type*} (Φ : ι → ℝ) (b : ℝ≥0∞) :
    ∀ L : List ι, (∀ p ∈ L, (‖Φ p‖₊ : ℝ≥0∞) ≤ b) → (‖(L.map Φ).sum‖₊ : ℝ≥0∞) ≤ L.length * b
  | [], _ => by simp
  | p :: L, h => by
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h p (by simp)
      have h2 := s_cyl_k_aux_list_ennbound Φ b L (fun q hq ↦ h q (by simp [hq]))
      calc (‖Φ p + (L.map Φ).sum‖₊ : ℝ≥0∞) ≤ (‖Φ p‖₊ : ℝ≥0∞) + (‖(L.map Φ).sum‖₊ : ℝ≥0∞) := by
            rw [← ENNReal.coe_add]; exact ENNReal.coe_le_coe.mpr (nnNorm_add_le _ _)
        _ ≤ b + L.length * b := by gcongr
        _ = ((L.length + 1 : ℕ) : ℝ≥0∞) * b := by push_cast; ring

/-- `ENNReal.ofReal |a|` is the extended norm of `a`. -/
private theorem s_cyl_k_aux_ofReal_abs (a : ℝ) : ENNReal.ofReal |a| = (‖a‖₊ : ℝ≥0∞) := by
  rw [← Real.norm_eq_abs, ofReal_norm, eNorm_eq_nnNorm]

/-- Properties of `C^j` norms on subsets of `R^3`: the triangle inequality for linear combinations,
monotonicity in the set and the order, supports and vanishing of iterated partials, the product
estimate `‖f g‖_{C^j} ≤ C ‖f‖_{C^j} ‖g‖_{C^j}`, and the pointwise bound by the norm. -/
theorem cnorm3_kit :
    (∀ (S : Set R3) (j : ℕ) (f g : R3 → ℝ) (a b : ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      Analysis.cnormOn S j (a • f + b • g) ≤ ENNReal.ofReal |a| * Analysis.cnormOn S j f +
        ENNReal.ofReal |b| * Analysis.cnormOn S j g) ∧
    (∀ (S S' : Set R3) (i j : ℕ) (g : R3 → ℝ), S ⊆ S' → i ≤ j →
      Analysis.cnormOn S i g ≤ Analysis.cnormOn S' j g) ∧
    (∀ (w : List (Fin 3)) (g : R3 → ℝ), tsupport (iteratedPartialDeriv w g) ⊆ tsupport g) ∧
    (∀ (w : List (Fin 3)) (g : R3 → ℝ) (U : Set R3), IsOpen U → (∀ x ∈ U, g x = 0) →
      ∀ x ∈ U, iteratedPartialDeriv w g x = 0) ∧
    (∀ j : ℕ, ∃ C : ℝ≥0, ∀ (S : Set R3) (f g : R3 → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      Analysis.cnormOn S j (f * g) ≤ C * Analysis.cnormOn S j f * Analysis.cnormOn S j g) ∧
    (∀ (S : Set R3) (j : ℕ) (g : R3 → ℝ) (w : List (Fin 3)) (x : R3), w.length ≤ j → x ∈ S →
      (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) ≤ Analysis.cnormOn S j g) := by
  refine ⟨?_, ?_, fun w g ↦ tsupport_iteratedPartialDeriv_subset w g,
    fun w g U hU h0 ↦ s_cyl_k_aux_zero_iter g U hU h0 w, ?_, fun S j g w x hw hx ↦
      s_cyl_k_aux_le_cnormOn w hw x hx⟩
  · intro S j f g a b hf hg
    refine s_cyl_k_aux_cnormOn_le fun w hw x hx ↦ ?_
    have haf : ContDiff ℝ ∞ (a • f) := hf.const_smul a
    have hbg : ContDiff ℝ ∞ (b • g) := hg.const_smul b
    rw [(s_cyl_k_aux_iter_add haf hbg w).1, Pi.add_apply, (s_cyl_k_aux_iter_add hf hg w).2 a,
      (s_cyl_k_aux_iter_add hg hf w).2 b, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      s_cyl_k_aux_ofReal_abs, s_cyl_k_aux_ofReal_abs]
    calc (‖a * iteratedPartialDeriv w f x + b * iteratedPartialDeriv w g x‖₊ : ℝ≥0∞)
        ≤ (‖a‖₊ : ℝ≥0∞) * ‖iteratedPartialDeriv w f x‖₊ +
          (‖b‖₊ : ℝ≥0∞) * ‖iteratedPartialDeriv w g x‖₊ := by
          rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← nnNorm_mul, ← nnNorm_mul]
          exact ENNReal.coe_le_coe.mpr (nnNorm_add_le _ _)
      _ ≤ _ := by
          gcongr
          · exact s_cyl_k_aux_le_cnormOn w hw x hx
          · exact s_cyl_k_aux_le_cnormOn w hw x hx
  · intro S S' i j g hS hij
    exact s_cyl_k_aux_cnormOn_le fun w hw x hx ↦ s_cyl_k_aux_le_cnormOn w (hw.trans hij) x (hS hx)
  · intro j
    refine ⟨2 ^ j, fun S f g hf hg ↦ ?_⟩
    refine s_cyl_k_aux_cnormOn_le fun w hw x hx ↦ ?_
    obtain ⟨L, hL1, hL2, hL3⟩ := s_cyl_k_aux_leibniz hf hg w
    have e : (f * g) = fun y ↦ f y * g y := rfl
    rw [e, hL3 x]
    have hb : ∀ p ∈ L, (‖iteratedPartialDeriv p.1 f x * iteratedPartialDeriv p.2 g x‖₊ : ℝ≥0∞)
        ≤ Analysis.cnormOn S j f * Analysis.cnormOn S j g := by
      intro p hp
      have hp' := hL2 p hp
      rw [nnNorm_mul, ENNReal.coe_mul]
      gcongr
      · exact s_cyl_k_aux_le_cnormOn p.1 (by omega) x hx
      · exact s_cyl_k_aux_le_cnormOn p.2 (by omega) x hx
    refine (s_cyl_k_aux_list_ennbound _ _ L hb).trans ?_
    rw [hL1, ← mul_assoc]
    gcongr
    push_cast
    exact pow_le_pow_right₀ one_le_two hw

/-- For `H` smooth on `[a, b] × E`, the spatial derivative of a time slice is the derivative within
the slab restricted to spatial directions. -/
private theorem smoothForce_mixed_bounds_aux_slice_x {E F' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (a b : ℝ) (H : ℝ × E → F') (hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ univ))
    (t : ℝ) (ht : t ∈ Icc a b) (y : E) :
    HasFDerivAt (fun y' ↦ H (t, y'))
      ((fderivWithin ℝ H (Icc a b ×ˢ univ) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y ∧
    ∀ v : E, fderivWithin ℝ H (Icc a b ×ˢ univ) (t, y) ((0 : ℝ), v) =
      fderiv ℝ (fun y' ↦ H (t, y')) y v := by
  have hd : HasFDerivWithinAt H (fderivWithin ℝ H (Icc a b ×ˢ univ) (t, y))
      (Icc a b ×ˢ univ) (t, y) :=
    (hH.differentiableOn (by simp) (t, y) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y' : E ↦ ((t, y') : ℝ × E))
      (ContinuousLinearMap.inr ℝ ℝ E) univ y :=
    (hasFDerivAt_prodMk_right t y).hasFDerivWithinAt
  have hmt : MapsTo (fun y' : E ↦ ((t, y') : ℝ × E)) univ (Icc a b ×ˢ univ) :=
    fun y' _ ↦ ⟨ht, mem_univ _⟩
  have h1 : HasFDerivAt (fun y' ↦ H (t, y'))
      ((fderivWithin ℝ H (Icc a b ×ˢ univ) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    (hd.comp y h2 hmt).hasFDerivAt_of_univ
  refine ⟨h1, fun v ↦ ?_⟩
  rw [h1.fderiv]
  simp

/-- Evaluating a family of multilinear maps at fixed vectors commutes with the derivative within a
set. -/
private theorem smoothForce_mixed_bounds_aux_eval_cmm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ}
    (G : ℝ × E → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ × E) ℝ) (S : Set (ℝ × E)) (p : ℝ × E)
    (hG : DifferentiableWithinAt ℝ G S p) (hU : UniqueDiffWithinAt ℝ S p)
    (m : Fin k → ℝ × E) (u : ℝ × E) :
    fderivWithin ℝ (fun q ↦ G q m) S p u = (fderivWithin ℝ G S p u) m := by
  rw [fderivWithin_continuousMultilinear_apply_const hU hG m]
  simp

/-- Prepending a vector of norm at most 1 to a family of vectors of norm at most 1 keeps all norms
at most 1. -/
private theorem smoothForce_mixed_bounds_aux_cons {V : Type*} [NormedAddCommGroup V] {k : ℕ} (v : V)
    (m : Fin k → V)
    (hv : ‖v‖ ≤ 1) (hm : ∀ l, ‖m l‖ ≤ 1) : ∀ l, ‖(Fin.cons v m : Fin (k + 1) → V) l‖ ≤ 1 := by
  intro l
  refine Fin.cases ?_ (fun i ↦ ?_) l
  · simpa using hv
  · simpa using hm i

/-- The time derivative of the `n`-th derivative within the slab, applied to `m`, is the `(n+1)`-th
derivative applied to `(1, 0)` followed by `m`. -/
private theorem smoothForce_mixed_bounds_aux_step_t {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (F : ℝ × E → ℝ) (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ univ))
    (n : ℕ) (m : Fin n → ℝ × E) (s : ℝ) (hs : s ∈ Icc a b) (y : E) :
    derivWithin (fun s' ↦ iteratedFDerivWithin ℝ n F (Icc a b ×ˢ univ) (s', y) m) (Icc a b) s =
      iteratedFDerivWithin ℝ (n + 1) F (Icc a b ×ˢ univ) (s, y)
        (Fin.cons ((1 : ℝ), (0 : E)) m) := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hG : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ n F (Icc a b ×ˢ univ)) (Icc a b ×ˢ univ) :=
    fun p hp ↦ (hF p hp).iteratedFDerivWithin_right (m := ∞) hU (by norm_cast) hp
  have hH : ContDiffOn ℝ ∞ (fun p ↦ iteratedFDerivWithin ℝ n F (Icc a b ×ˢ univ) p m)
      (Icc a b ×ˢ univ) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ × E) ℝ m).contDiff.comp_contDiffOn hG
  rw [← (Kit.fderivWithin_prod_fst_eq_derivWithin a b hab _ hH s hs y).2,
      iteratedFDerivWithin_succ_apply_left,
    smoothForce_mixed_bounds_aux_eval_cmm _ _ (s, y)
      (hG.differentiableOn (by simp) (s, y) ⟨hs, mem_univ _⟩)
      (hU _ ⟨hs, mem_univ _⟩)]
  rfl

/-- The spatial derivative in direction `v` of the `n`-th derivative within the slab, applied to
`m`, is the `(n+1)`-th derivative applied to `(0, v)` followed by `m`. -/
private theorem smoothForce_mixed_bounds_aux_step_x {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (F : ℝ × E → ℝ) (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ univ))
    (n : ℕ) (m : Fin n → ℝ × E) (t : ℝ) (ht : t ∈ Icc a b) (y v : E) :
    fderiv ℝ (fun y' ↦ iteratedFDerivWithin ℝ n F (Icc a b ×ˢ univ) (t, y') m) y v =
      iteratedFDerivWithin ℝ (n + 1) F (Icc a b ×ˢ univ) (t, y) (Fin.cons ((0 : ℝ), v) m) := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hG : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ n F (Icc a b ×ˢ univ)) (Icc a b ×ˢ univ) :=
    fun p hp ↦ (hF p hp).iteratedFDerivWithin_right (m := ∞) hU (by norm_cast) hp
  have hH : ContDiffOn ℝ ∞ (fun p ↦ iteratedFDerivWithin ℝ n F (Icc a b ×ˢ univ) p m)
      (Icc a b ×ˢ univ) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ × E) ℝ m).contDiff.comp_contDiffOn hG
  rw [← (smoothForce_mixed_bounds_aux_slice_x a b _ hH t ht y).2 v,
      iteratedFDerivWithin_succ_apply_left,
    smoothForce_mixed_bounds_aux_eval_cmm _ _ (t, y)
      (hG.differentiableOn (by simp) (t, y) ⟨ht, mem_univ _⟩)
      (hU _ ⟨ht, mem_univ _⟩)]
  rfl

/-- Iterating `step_t`: `j` time derivatives of an `n`-th slab derivative are one slab derivative of
order `j + n` applied to unit vectors. -/
private theorem smoothForce_mixed_bounds_aux_jet_t {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (F : ℝ × E → ℝ) (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ univ)) :
    ∀ (j n : ℕ) (m : Fin n → ℝ × E), (∀ l, ‖m l‖ ≤ 1) → ∀ N : ℕ, N = j + n →
      ∃ m' : Fin N → ℝ × E, (∀ l, ‖m' l‖ ≤ 1) ∧ ∀ t ∈ Icc a b, ∀ y : E,
        iteratedDerivWithin j (fun s ↦
          iteratedFDerivWithin ℝ n F (Icc a b ×ˢ univ) (s, y) m) (Icc a b) t =
          iteratedFDerivWithin ℝ N F (Icc a b ×ˢ univ) (t, y) m' := by
  intro j
  induction j with
  | zero =>
    intro n m hm N hN
    rw [zero_add] at hN
    subst hN
    exact ⟨m, hm, fun t _ y ↦ by rw [iteratedDerivWithin_zero]⟩
  | succ j ih =>
    intro n m hm N hN
    have h1 : ‖((1 : ℝ), (0 : E))‖ ≤ 1 := by simp [Prod.norm_def]
    obtain ⟨m', hm', h'⟩ := ih (n + 1) (Fin.cons ((1 : ℝ), (0 : E)) m)
      (smoothForce_mixed_bounds_aux_cons _ m h1 hm) N (by omega)
    refine ⟨m', hm', fun t ht y ↦ ?_⟩
    rw [iteratedDerivWithin_succ', ← h' t ht y]
    exact iteratedDerivWithin_congr
      (fun s hs ↦ smoothForce_mixed_bounds_aux_step_t a b hab F hF n m s hs y) ht

/-- Iterating `step_x`: spatial partials along `w` of an `n`-th slab derivative are one slab
derivative of order `|w| + n` applied to unit vectors. -/
private theorem smoothForce_mixed_bounds_aux_jet_x (a b : ℝ) (hab : a < b) (F : ℝ × R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ univ)) :
    ∀ (w : List (Fin 2)) (n : ℕ) (m : Fin n → ℝ × R2), (∀ l, ‖m l‖ ≤ 1) →
    ∀ N : ℕ, N = w.length + n →
      ∃ m' : Fin N → ℝ × R2, (∀ l, ‖m' l‖ ≤ 1) ∧ ∀ t ∈ Icc a b, ∀ x : R2,
        iteratedPartialDeriv w (fun y ↦ iteratedFDerivWithin ℝ n F (Icc a b ×ˢ univ) (t, y) m) x =
          iteratedFDerivWithin ℝ N F (Icc a b ×ˢ univ) (t, x) m' := by
  intro w
  induction w with
  | nil =>
    intro n m hm N hN
    rw [List.length_nil, zero_add] at hN
    subst hN
    exact ⟨m, hm, fun t _ x ↦ rfl⟩
  | cons i w ih =>
    intro n m hm N hN
    obtain ⟨m', hm', h'⟩ := ih n m hm (w.length + n) rfl
    have hN' : N = (w.length + n) + 1 := by rw [hN, List.length_cons]; omega
    subst hN'
    have h0 : ‖((0 : ℝ), EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 := by norm_num
    refine ⟨Fin.cons ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) m',
        smoothForce_mixed_bounds_aux_cons _ m' h0 hm', fun t ht x ↦ ?_⟩
    have hfun : iteratedPartialDeriv w (fun y ↦
        iteratedFDerivWithin ℝ n F (Icc a b ×ˢ univ) (t, y) m) =
        fun y ↦ iteratedFDerivWithin ℝ (w.length + n) F (Icc a b ×ˢ univ) (t, y) m' :=
          funext (h' t ht)
    change ∂[i] (iteratedPartialDeriv w
        (fun y ↦ iteratedFDerivWithin ℝ n F (Icc a b ×ˢ univ) (t, y) m)) x = _
    rw [hfun]
    exact smoothForce_mixed_bounds_aux_step_x a b hab F hF _ m' t ht x
        (EuclideanSpace.single i (1 : ℝ))

/-- A mixed derivative, spatial partials along `w` of `j` time derivatives, is one slab derivative
of order `|w| + j` applied to unit vectors. -/
private theorem smoothForce_mixed_bounds_aux_jet (a b : ℝ) (hab : a < b) (F : ℝ × R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ univ)) (w : List (Fin 2)) (j : ℕ) :
    ∃ m : Fin (w.length + j) → ℝ × R2, (∀ l, ‖m l‖ ≤ 1) ∧ ∀ t ∈ Icc a b, ∀ x : R2,
      iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin j (fun s ↦ F (s, y)) (Icc a b) t) x =
        iteratedFDerivWithin ℝ (w.length + j) F (Icc a b ×ˢ univ) (t, x) m := by
  obtain ⟨m₁, hm₁, h₁⟩ := smoothForce_mixed_bounds_aux_jet_t a b hab F hF j 0 Fin.elim0
    (fun l ↦ Fin.elim0 l) j (by omega)
  obtain ⟨m₂, hm₂, h₂⟩ := smoothForce_mixed_bounds_aux_jet_x a b hab F hF w j m₁ hm₁
      (w.length + j) rfl
  refine ⟨m₂, hm₂, fun t ht x ↦ ?_⟩
  have hfun : (fun y ↦ iteratedDerivWithin j (fun s ↦ F (s, y)) (Icc a b) t) =
      fun y ↦ iteratedFDerivWithin ℝ j F (Icc a b ×ˢ univ) (t, y) m₁ := by
    funext y
    rw [← h₁ t ht y]
    simp only [iteratedFDerivWithin_zero_apply]
  rw [hfun]
  exact h₂ t ht x

/-- A smooth force is smooth on every slab `[0, τ] × R2` with `τ < T`, and each `C^k` norm of each
`j`-th time derivative is bounded uniformly over all such slabs and times. -/
theorem smoothForce_mixed_bounds (T : ℝ) (F : ℝ × R2 → ℝ) (hF : SmoothForce T F) :
    (∀ τ, 0 < τ → τ < T → ContDiffOn ℝ ∞ F (Icc 0 τ ×ˢ univ)) ∧
    ∀ j k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ τ, 0 < τ → τ < T → ∀ t ∈ Icc 0 τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j (fun s ↦ F (s, x)) (Icc 0 τ) t) ≤
        ENNReal.ofReal M := by
  have hsub : ∀ τ, τ < T → Icc 0 τ ×ˢ (univ : Set R2) ⊆ Ico 0 T ×ˢ univ :=
    fun τ hτ ↦ prod_mono (Icc_subset_Ico_right hτ) Subset.rfl
  have hsm : ∀ τ, 0 < τ → τ < T → ContDiffOn ℝ ∞ F (Icc 0 τ ×ˢ univ) :=
    fun τ _ hτ ↦ hF.smooth.mono (hsub τ hτ)
  refine ⟨hsm, fun j k ↦ ?_⟩
  choose Mb hMb using hF.bounded
  refine ⟨∑ n ∈ Finset.range (j + k + 1), |Mb n|, Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), ?_⟩
  intro τ hτ hτT t ht
  apply Analysis.cnorm_le_of_forall_le
  intro w hw x
  obtain ⟨m, hm, h⟩ := smoothForce_mixed_bounds_aux_jet 0 τ hτ F (hsm τ hτ hτT) w j
  rw [h t ht x]
  have hUτ : UniqueDiffOn ℝ (Icc 0 τ ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hτ).prod uniqueDiffOn_univ
  have hUT : UniqueDiffOn ℝ (Ico 0 T ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  have hmem : ((t, x) : ℝ × R2) ∈ Icc 0 τ ×ˢ (univ : Set R2) := ⟨ht, mem_univ _⟩
  rw [iteratedFDerivWithin_subset (hsub τ hτT) hUτ hUT
      (hF.smooth.of_le (by exact_mod_cast le_top)) hmem]
  calc |iteratedFDerivWithin ℝ (w.length + j) F (Ico 0 T ×ˢ univ) (t, x) m|
      ≤ ‖iteratedFDerivWithin ℝ (w.length + j) F (Ico 0 T ×ˢ univ) (t, x)‖ * ∏ l, ‖m l‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ |Mb (w.length + j)| * 1 := by
        refine mul_le_mul ((hMb _ (t, x) (hsub τ hτT hmem)).trans (le_abs_self _)) ?_
          (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)) (abs_nonneg _)
        exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun l _ ↦ hm l)
    _ ≤ ∑ n ∈ Finset.range (j + k + 1), |Mb n| := by
        rw [mul_one]
        exact Finset.single_le_sum (f := fun n ↦ |Mb n|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (by omega))

/-- Evaluating a family of linear maps at a fixed vector commutes with the derivative within a
set. -/
private theorem norm_iteratedFDerivWithin_le_of_mixed3_aux_eval_clm {E F' : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (D : ℝ × E → (ℝ × E →L[ℝ] F')) (S : Set (ℝ × E)) (p : ℝ × E)
    (hD : DifferentiableWithinAt ℝ D S p) (hU : UniqueDiffWithinAt ℝ S p) (v u : ℝ × E) :
    fderivWithin ℝ (fun q ↦ D q v) S p u = (fderivWithin ℝ D S p u) v := by
  rw [fderivWithin_clm_apply hU hD (differentiableWithinAt_const v)]
  simp [fderivWithin_const_apply]

/-- The slab `[a, b] × E` with `a < b` is the closure of its interior. -/
private theorem norm_iteratedFDerivWithin_le_of_mixed3_aux_closure {E : Type*}
    [NormedAddCommGroup E]
   
    (a b : ℝ) (hab : a < b) :
    closure (interior (Icc a b ×ˢ (univ : Set E))) = Icc a b ×ˢ univ := by
  rw [interior_prod_eq, interior_Icc, interior_univ, closure_prod_eq,
      closure_Ioo hab.ne, closure_univ]

/-- On the slab, a spatial derivative and the time derivative of a smooth function commute. -/
private theorem norm_iteratedFDerivWithin_le_of_mixed3_aux_comm1 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (K : ℝ × E → ℝ)
    (hK : ContDiffOn ℝ ∞ K (Icc a b ×ˢ univ)) (t : ℝ) (ht : t ∈ Icc a b) (x v : E) :
    fderiv ℝ (fun y ↦ derivWithin (fun s ↦ K (s, y)) (Icc a b) t) x v =
      derivWithin (fun s ↦ fderiv ℝ (fun y ↦ K (s, y)) x v) (Icc a b) t := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hmem : ((t, x) : ℝ × E) ∈ Icc a b ×ˢ (univ : Set E) := ⟨ht, mem_univ _⟩
  set DK := fderivWithin ℝ K (Icc a b ×ˢ univ)
  have hDK : ContDiffOn ℝ ∞ DK (Icc a b ×ˢ univ) := ((contDiffOn_infty_iff_fderivWithin hU).1 hK).2
  have hDKd : DifferentiableWithinAt ℝ DK (Icc a b ×ˢ univ) (t, x) :=
    hDK.differentiableOn (by simp) (t, x) hmem
  have step1 : (fun y ↦ derivWithin (fun s ↦ K (s, y)) (Icc a b) t) = fun y ↦
      DK (t, y) ((1 : ℝ), (0 : E)) := by
    funext y
    exact (Kit.fderivWithin_prod_fst_eq_derivWithin a b hab K hK t ht y).2.symm
  have lhs : fderiv ℝ (fun y ↦ derivWithin (fun s ↦ K (s, y)) (Icc a b) t) x v =
      (fderivWithin ℝ DK (Icc a b ×ˢ univ) (t, x) ((0 : ℝ), v)) ((1 : ℝ), (0 : E)) := by
    rw [step1]
    have h2 := (smoothForce_mixed_bounds_aux_slice_x a b (fun p ↦ DK p ((1 : ℝ), (0 : E)))
      (hDK.clm_apply contDiffOn_const) t ht x).2 v
    rw [← h2]
    exact norm_iteratedFDerivWithin_le_of_mixed3_aux_eval_clm DK _ (t, x) hDKd (hU _ hmem) _ _
  have step2 : EqOn (fun s ↦ fderiv ℝ (fun y ↦ K (s, y)) x v) (fun s ↦ DK (s, x) ((0 : ℝ), v))
      (Icc a b) := by
    intro s hs
    exact ((smoothForce_mixed_bounds_aux_slice_x a b K hK s hs x).2 v).symm
  have rhs : derivWithin (fun s ↦ fderiv ℝ (fun y ↦ K (s, y)) x v) (Icc a b) t =
      (fderivWithin ℝ DK (Icc a b ×ˢ univ) (t, x) ((1 : ℝ), (0 : E))) ((0 : ℝ), v) := by
    rw [derivWithin_congr step2 (step2 ht)]
    have h3 := (Kit.fderivWithin_prod_fst_eq_derivWithin a b hab (fun p ↦ DK p ((0 : ℝ), v))
      (hDK.clm_apply contDiffOn_const) t ht x).2
    rw [← h3]
    exact norm_iteratedFDerivWithin_le_of_mixed3_aux_eval_clm DK _ (t, x) hDKd (hU _ hmem) _ _
  have hsym : IsSymmSndFDerivWithinAt ℝ K (Icc a b ×ˢ univ) (t, x) := by
    apply (hK (t, x) hmem).isSymmSndFDerivWithinAt (n := ∞)
      (by rw [minSmoothness_of_isRCLikeNormedField]; norm_cast) hU _ hmem
    rw [norm_iteratedFDerivWithin_le_of_mixed3_aux_closure a b hab]
    exact hmem
  rw [lhs, rhs]
  exact hsym _ _

/-- On the slab, a spatial derivative commutes with every iterated time derivative. -/
private theorem norm_iteratedFDerivWithin_le_of_mixed3_aux_comm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (a b : ℝ) (hab : a < b) (H : ℝ × E → ℝ)
    (hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ univ)) (v : E) : ∀ (j : ℕ), ∀ t ∈ Icc a b, ∀ x : E,
    iteratedDerivWithin j (fun s ↦ fderiv ℝ (fun y ↦ H (s, y)) x v) (Icc a b) t =
      fderiv ℝ (fun y ↦ iteratedDerivWithin j (fun s ↦ H (s, y)) (Icc a b) t) x v := by
  intro j
  induction j with
  | zero => intro t _ x; simp only [iteratedDerivWithin_zero]
  | succ j ih =>
    intro t ht x
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun s hs ↦ ih s hs x) (ih t ht x)]
    have hK := Kit.contDiffOn_iteratedDerivWithin_slice_fst a b hab H hH j
    rw [← norm_iteratedFDerivWithin_le_of_mixed3_aux_comm1 a b hab
      (fun p : ℝ × E ↦ iteratedDerivWithin j (fun s ↦ H (s, p.2)) (Icc a b) p.1) hK t ht x v]
    have hfun : (fun y ↦ iteratedDerivWithin (j + 1) (fun s ↦ H (s, y)) (Icc a b) t) =
        fun y ↦ derivWithin (fun s ↦ iteratedDerivWithin j (fun s ↦ H (s, y)) (Icc a b) s)
          (Icc a b) t := by
      funext y
      rw [iteratedDerivWithin_succ]
    rw [hfun]

/-- Iterated partials along `u ++ w` are iterated partials along `u` of iterated partials along
`w`. -/
theorem norm_iteratedFDerivWithin_le_of_mixed3_aux_append (u w : List (Fin 3)) (f : R3 → ℝ) :
    iteratedPartialDeriv (u ++ w) f = iteratedPartialDeriv u (iteratedPartialDeriv w f) := by
  exact funext (iteratedPartialDeriv_append u w f)

/-- A `C^k` bound `r` on all of `R^3` bounds each partial derivative of order at most `k` by `r`. -/
private theorem norm_iteratedFDerivWithin_le_of_mixed3_aux_ptwise {k : ℕ} {g : R3 → ℝ}
    {r : ℝ} (hr : 0 ≤ r)
    (h : cnorm3 k g ≤ ENNReal.ofReal r) (w : List (Fin 3)) (hw : w.length ≤ k) (x : R3) :
    |iteratedPartialDeriv w g x| ≤ r := by
  have h1 : (‖iteratedPartialDeriv w g x‖₊ : ℝ≥0∞) ≤ cnorm3 k g := by
    unfold cnorm3 Analysis.cnormOn
    exact le_iSup₂_of_le w hw (le_iSup₂_of_le x (mem_univ x) le_rfl)
  have h2 : ENNReal.ofReal |iteratedPartialDeriv w g x| ≤ ENNReal.ofReal r := by
    rw [← Real.norm_eq_abs, ofReal_norm]
    exact h1.trans h
  exact (ENNReal.ofReal_le_ofReal_iff hr).1 h2

/-- Induction step of `norm_iteratedFDerivWithin_le_of_mixed3`: every mixed derivative made of time
derivatives, spatial partials and slab derivatives along coordinate directions is bounded by a sum
of the bounds `M j' k'` of total order. -/
private theorem norm_iteratedFDerivWithin_le_of_mixed3_aux_main (a b : ℝ) (hab : a < b)
    (F : ℝ → R3 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ F z.1 z.2) (Icc a b ×ˢ univ)) (M : ℕ → ℕ → ℝ)
    (hM : ∀ (j k : ℕ), ∀ t ∈ Icc a b,
      cnorm3 k (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (M j k)) :
    ∀ (k : ℕ) (tail : Fin k → Option (Fin 3)) (j : ℕ) (w : List (Fin 3)), ∀ t ∈ Icc a b, ∀ x : R3,
      |iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin j (fun s ↦
          iteratedFDerivWithin ℝ k (fun z : ℝ × R3 ↦ F z.1 z.2) (Icc a b ×ˢ univ) (s, y)
            (fun l ↦ (tail l).elim ((1 : ℝ), (0 : R3)) (fun i ↦ ((0 : ℝ), e3 i)))) (Icc a b) t) x| ≤
        ∑ j' ∈ Finset.range (j + w.length + k + 1), |M j' (j + w.length + k - j')| := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R3)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  intro k
  induction k with
  | zero =>
    intro tail j w t ht x
    simp only [iteratedFDerivWithin_zero_apply, add_zero]
    have h1 : cnorm3 w.length (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal |M j w.length| :=
      (hM j w.length t ht).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
    have h2 := norm_iteratedFDerivWithin_le_of_mixed3_aux_ptwise (abs_nonneg _) h1 w le_rfl x
    refine h2.trans ?_
    have hmem : j ∈ Finset.range (j + w.length + 1) := Finset.mem_range.mpr (by omega)
    have h3 := Finset.single_le_sum (f := fun j' ↦ |M j' (j + w.length - j')|)
        (fun _ _ ↦ abs_nonneg _) hmem
    simp only [Nat.add_sub_cancel_left] at h3
    exact h3
  | succ k ih =>
    intro tail j w t ht x
    obtain ⟨m, hm⟩ : ∃ m : Fin k → ℝ × R3,
        m = fun l ↦ (tail l.succ).elim ((1 : ℝ), (0 : R3)) (fun i ↦ ((0 : ℝ), e3 i)) := ⟨_, rfl⟩
    obtain ⟨H, hHdef⟩ : ∃ H : ℝ × R3 → ℝ,
        H = fun p ↦ iteratedFDerivWithin ℝ k (fun z : ℝ × R3 ↦ F z.1 z.2) (Icc a b ×ˢ univ) p m :=
          ⟨_, rfl⟩
    have hG :
        ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ k (fun z : ℝ × R3 ↦ F z.1 z.2) (Icc a b ×ˢ univ))
        (Icc a b ×ˢ univ) :=
      fun p hp ↦ (hF p hp).iteratedFDerivWithin_right (m := ∞) hU (by norm_cast) hp
    have hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ univ) := by
      rw [hHdef]
      exact (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin k ↦ ℝ × R3) ℝ m).contDiff.comp_contDiffOn hG
    have htup : (fun l ↦ (tail l).elim ((1 : ℝ), (0 : R3)) (fun i ↦ ((0 : ℝ), e3 i))) =
        Fin.cons ((tail 0).elim ((1 : ℝ), (0 : R3)) (fun i ↦ ((0 : ℝ), e3 i))) m := by
      rw [hm]
      exact (Fin.cons_self_tail _).symm
    have ihH : ∀ (j' : ℕ) (w' : List (Fin 3)), ∀ x' : R3,
        |iteratedPartialDeriv w' (fun y ↦
            iteratedDerivWithin j' (fun s ↦ H (s, y)) (Icc a b) t) x'| ≤
          ∑ i ∈ Finset.range (j' + w'.length + k + 1), |M i (j' + w'.length + k - i)| := by
      intro j' w' x'
      have h := ih (fun l ↦ tail l.succ) j' w' t ht x'
      rw [hHdef, hm]
      exact h
    cases h0 : tail 0 with
    | none =>
      have hfun : (fun y ↦ iteratedDerivWithin j (fun s ↦
            iteratedFDerivWithin ℝ (k + 1) (fun z : ℝ × R3 ↦ F z.1 z.2) (Icc a b ×ˢ univ) (s, y)
              (fun l ↦ (tail l).elim ((1 : ℝ), (0 : R3)) (fun i ↦ ((0 : ℝ), e3 i)))) (Icc a b) t) =
          fun y ↦ iteratedDerivWithin (j + 1) (fun s ↦ H (s, y)) (Icc a b) t := by
        funext y
        rw [iteratedDerivWithin_succ']
        apply iteratedDerivWithin_congr (fun s hs ↦ ?_) ht
        change _ = derivWithin (fun s ↦ H (s, y)) (Icc a b) s
        rw [htup, h0, hHdef]
        exact (smoothForce_mixed_bounds_aux_step_t a b hab _ hF k m s hs y).symm
      rw [hfun]
      have h := ihH (j + 1) w x
      have e1 : j + 1 + w.length + k = j + w.length + (k + 1) := by omega
      rw [e1] at h
      exact h
    | some i =>
      have hfun : (fun y ↦ iteratedDerivWithin j (fun s ↦
            iteratedFDerivWithin ℝ (k + 1) (fun z : ℝ × R3 ↦ F z.1 z.2) (Icc a b ×ˢ univ) (s, y)
              (fun l ↦ (tail l).elim ((1 : ℝ), (0 : R3)) (fun i ↦ ((0 : ℝ), e3 i)))) (Icc a b) t) =
          pd3 i (fun y ↦ iteratedDerivWithin j (fun s ↦ H (s, y)) (Icc a b) t) := by
        funext y
        unfold pd3
        rw [← norm_iteratedFDerivWithin_le_of_mixed3_aux_comm a b hab H hH (e3 i) j t ht y]
        apply iteratedDerivWithin_congr (fun s hs ↦ ?_) ht
        change _ = fderiv ℝ (fun y' ↦ H (s, y')) y (e3 i)
        rw [htup, h0, hHdef]
        exact (smoothForce_mixed_bounds_aux_step_x a b hab _ hF k m s hs y (e3 i)).symm
      rw [hfun]
      have happ : iteratedPartialDeriv w
          (pd3 i (fun y ↦ iteratedDerivWithin j (fun s ↦ H (s, y)) (Icc a b) t)) =
          iteratedPartialDeriv (w ++ [i]) (fun y ↦
            iteratedDerivWithin j (fun s ↦ H (s, y)) (Icc a b) t) := by
        rw [norm_iteratedFDerivWithin_le_of_mixed3_aux_append]; rfl
      rw [happ]
      have h := ihH j (w ++ [i]) x
      have e1 : j + (w ++ [i]).length + k = j + w.length + (k + 1) := by simp; omega
      rw [e1] at h
      exact h

/-- A vector of `ℝ × R^3` is the sum of its four coordinates times the coordinate directions. -/
private theorem norm_iteratedFDerivWithin_le_of_mixed3_aux_decomp (v : ℝ × R3) :
    v = ∑ o : Option (Fin 3), (o.elim v.1 (fun i ↦ v.2 i)) •
      (o.elim ((1 : ℝ), (0 : R3)) (fun i ↦ ((0 : ℝ), e3 i))) := by
  rw [Fintype.sum_option, Fin.sum_univ_three]
  ext
  · simp
  · rename_i j
    fin_cases j <;> simp [e3]

/-- Each coordinate of a vector of `ℝ × R^3` is at most its norm. -/
private theorem norm_iteratedFDerivWithin_le_of_mixed3_aux_coord (v : ℝ × R3) (o : Option (Fin 3)) :
    |o.elim v.1 (fun i ↦ v.2 i)| ≤ ‖v‖ := by
  cases o with
  | none =>
    change |v.1| ≤ ‖v‖
    rw [← Real.norm_eq_abs]; exact norm_fst_le v
  | some i =>
    change |v.2 i| ≤ ‖v‖
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v.2 i).trans (norm_snd_le v)

/-- Joint derivative bound from mixed bounds: if each `C^k` norm of each `j`-th time derivative of
`F` is at most `M j k` on `[a, b]`, the `n`-th joint derivative within the slab is at most
`4^n ∑_{j ≤ n} |M j (n - j)|`. -/
theorem norm_iteratedFDerivWithin_le_of_mixed3 (a b : ℝ) (hab : a < b) (F : ℝ → R3 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ F z.1 z.2) (Icc a b ×ˢ univ)) (M : ℕ → ℕ → ℝ)
    (hM : ∀ (j k : ℕ), ∀ t ∈ Icc a b,
      cnorm3 k (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t) ≤ ENNReal.ofReal (M j k))
    (n : ℕ) :
    ∀ z ∈ Icc a b ×ˢ (univ : Set R3),
      ‖iteratedFDerivWithin ℝ n (fun z : ℝ × R3 ↦ F z.1 z.2) (Icc a b ×ˢ univ) z‖ ≤
        4 ^ n * ∑ j ∈ Finset.range (n + 1), |M j (n - j)| := by
  intro z hz
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (n + 1), |M j (n - j)| :=
    Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hbasis : ∀ r : Fin n → Option (Fin 3),
      |iteratedFDerivWithin ℝ n (fun z : ℝ × R3 ↦ F z.1 z.2) (Icc a b ×ˢ univ) z
        (fun l ↦ (r l).elim ((1 : ℝ), (0 : R3)) (fun i ↦ ((0 : ℝ), e3 i)))| ≤
        ∑ j ∈ Finset.range (n + 1), |M j (n - j)| := by
    intro r
    have h := norm_iteratedFDerivWithin_le_of_mixed3_aux_main a b hab F hF M hM n r 0
        [] z.1 hz.1 z.2
    simpa only [iteratedPartialDeriv_word_pd3, iteratedDerivWithin_zero, List.length_nil, add_zero,
        zero_add, Prod.mk.eta] using h
  have hv : v = fun l ↦ ∑ o : Option (Fin 3), ((fun l o ↦ o.elim (v l).1 (fun i ↦ (v l).2 i)) l o) •
      (o.elim ((1 : ℝ), (0 : R3)) (fun i ↦ ((0 : ℝ), e3 i))) := by
    funext l
    exact norm_iteratedFDerivWithin_le_of_mixed3_aux_decomp (v l)
  have hexp : iteratedFDerivWithin ℝ n (fun z : ℝ × R3 ↦ F z.1 z.2) (Icc a b ×ˢ univ) z v =
      ∑ r : Fin n → Option (Fin 3),
        iteratedFDerivWithin ℝ n (fun z : ℝ × R3 ↦ F z.1 z.2) (Icc a b ×ˢ univ) z
        (fun l ↦ ((fun l o ↦ o.elim (v l).1 (fun i ↦ (v l).2 i)) l (r l)) •
          ((r l).elim ((1 : ℝ), (0 : R3)) (fun i ↦ ((0 : ℝ), e3 i)))) := by
    conv_lhs => rw [hv]
    rw [ContinuousMultilinearMap.map_sum]
  rw [hexp]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r : Fin n → Option (Fin 3),
      ‖iteratedFDerivWithin ℝ n (fun z : ℝ × R3 ↦ F z.1 z.2) (Icc a b ×ˢ univ) z
        (fun l ↦ ((fun l o ↦ o.elim (v l).1 (fun i ↦ (v l).2 i)) l (r l)) •
          ((r l).elim ((1 : ℝ), (0 : R3)) (fun i ↦ ((0 : ℝ), e3 i))))‖ ≤
        (∑ j ∈ Finset.range (n + 1), |M j (n - j)|) * ∏ l, ‖v l‖ := by
    intro r
    rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs,
        Finset.abs_prod, mul_comm]
    refine mul_le_mul (hbasis r) (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      (fun l _ ↦ norm_iteratedFDerivWithin_le_of_mixed3_aux_coord (v l) (r l)))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hS0
  refine (Finset.sum_le_sum (fun r _ ↦ hterm r)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin n → Option (Fin 3)) : ℝ) = 4 ^ n := by norm_num
  exact le_of_eq (by rw [hcard]; ring)

/-- The points off the axis of symmetry, where `cylR x > 0`. -/
@[expose] def offAxis : Set R3 := {x | 0 < cylR x}

/-- The radial unit vector `(x 0, x 1, 0) / r`. -/
@[expose] def eR (x : R3) : R3 := (x 0 / cylR x) • e3 0 + (x 1 / cylR x) • e3 1

/-- The azimuthal unit vector `(-x 1, x 0, 0) / r`. -/
@[expose] def ePhi (x : R3) : R3 := -(x 1 / cylR x) • e3 0 + (x 0 / cylR x) • e3 1

/-- The axial unit vector `e3 2`. -/
@[expose] def eZ : R3 := e3 2

/-- The meridional point `(x 2 - z₀, r - r₀)` of a point of space, height in slot 0 and radial
offset in slot 1. -/
@[expose] def merid (r₀ z₀ : ℝ) (x : R3) : R2 := (x 2 - z₀) • e 0 + (cylR x - r₀) • e 1

/-- The point of the plane `φ = 0` with meridional coordinates `x`. -/
@[expose] def embed0 (r₀ z₀ : ℝ) (x : R2) : R3 := (r₀ + x 1) • e3 0 + (z₀ + x 0) • e3 2

/-- The solid torus of points whose meridional point lies in the closed disc of radius `R₀`. -/
@[expose] def solidTorus (r₀ z₀ R₀ : ℝ) : Set R3 := {x | merid r₀ z₀ x ∈ closedBall (0 : R2) R₀}

/-- The lift of a scalar on the half-plane, `G ∘ merid`. -/
@[expose] def liftFun (r₀ z₀ : ℝ) (G : R2 → ℝ) (x : R3) : ℝ := G (merid r₀ z₀ x)

/-- The azimuthal lift `f e_φ`, used for the vorticity. -/
@[expose] def liftAzim (r₀ z₀ : ℝ) (f : R2 → ℝ) (x : R3) : R3 := f (merid r₀ z₀ x) • ePhi x

/-- The swirl lift `(Γ / r) e_φ`, the velocity with swirl `Γ`. -/
@[expose]
def liftSwirl (r₀ z₀ : ℝ) (Γ : R2 → ℝ) (x : R3) : R3 := (Γ (merid r₀ z₀ x) / cylR x) • ePhi x

/-- The poloidal lift `v_r e_r + v_z e_z` of a meridional velocity. -/
@[expose] def liftPol (r₀ z₀ : ℝ) (v : R2 → R2) (x : R3) : R3 :=
  (v (merid r₀ z₀ x) 1) • eR x + (v (merid r₀ z₀ x) 0) • eZ

/-- The set off the axis is open and the distance to the axis is smooth on it. -/
theorem cylR_contDiffOn : IsOpen offAxis ∧ ContDiffOn ℝ ∞ cylR offAxis := by
  have h0 : ContDiff ℝ ∞ (fun x : R3 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : R3 ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff
  have hq : ContDiff ℝ ∞ (fun x : R3 ↦ (x 0) ^ 2 + (x 1) ^ 2) := (h0.pow 2).add (h1.pow 2)
  have hcont : Continuous cylR := by
    unfold cylR
    exact Real.continuous_sqrt.comp hq.continuous
  refine ⟨isOpen_lt continuous_const hcont, ?_⟩
  intro x hx
  have hne : (x 0) ^ 2 + (x 1) ^ 2 ≠ 0 := by
    intro h
    simp [offAxis, cylR, h] at hx
  have := (hq.contDiffAt (x := x)).sqrt hne
  exact this.contDiffWithinAt

/-- The frame vectors `eR`, `ePhi` and the map `merid` are smooth off the axis. -/
theorem frame_contDiffOn (r₀ z₀ : ℝ) :
    ContDiffOn ℝ ∞ eR offAxis ∧ ContDiffOn ℝ ∞ ePhi offAxis ∧
    ContDiffOn ℝ ∞ (merid r₀ z₀) offAxis := by
  have hc : ContDiffOn ℝ ∞ cylR offAxis := cylR_contDiffOn.2
  have hne : ∀ x ∈ offAxis, cylR x ≠ 0 := fun x hx ↦ ne_of_gt hx
  have h0 : ContDiffOn ℝ ∞ (fun x : R3 ↦ x 0) offAxis :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff.contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun x : R3 ↦ x 1) offAxis :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff.contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun x : R3 ↦ x 2) offAxis :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.contDiffOn
  have q0 : ContDiffOn ℝ ∞ (fun x : R3 ↦ x 0 / cylR x) offAxis := h0.div hc hne
  have q1 : ContDiffOn ℝ ∞ (fun x : R3 ↦ x 1 / cylR x) offAxis := h1.div hc hne
  refine ⟨?_, ?_, ?_⟩
  · change ContDiffOn ℝ ∞ (fun x : R3 ↦ (x 0 / cylR x) • e3 0 + (x 1 / cylR x) • e3 1) offAxis
    exact (q0.smul contDiffOn_const).add (q1.smul contDiffOn_const)
  · change ContDiffOn ℝ ∞ (fun x : R3 ↦ -(x 1 / cylR x) • e3 0 + (x 0 / cylR x) • e3 1) offAxis
    exact (q1.neg.smul contDiffOn_const).add (q0.smul contDiffOn_const)
  · change ContDiffOn ℝ ∞ (fun x : R3 ↦ (x 2 - z₀) • e 0 + (cylR x - r₀) • e 1) offAxis
    exact ((h2.sub contDiffOn_const).smul contDiffOn_const).add
      ((hc.sub contDiffOn_const).smul contDiffOn_const)

end Ring3D
end EulerBlowup
