/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Kit.Bootstrap
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Linear operators applied to families in time

`paramLinearOp_contDiffOn`: let `L` be a linear operator on a class `D` of planar functions that is
closed under linear combinations, with `L G` smooth and `|L G|_{C^k} ≤ C_k |G|_{C^k}` for every
`k`. For a family `F t` jointly smooth on `[a, b] × ℝ^2`, vanishing outside a fixed ball and
with every time derivative in `D`, the family `L (F t)` is jointly smooth and its time derivatives
are `L` of the time derivatives of `F`. The proof bounds differences in time by Taylor's theorem in
the `C^k` norms (`paramLinearOp_contDiffOn_aux_cnorm`), carries the bounds through `L`, and
assembles joint derivatives from little-o estimates. `integral_iteratedDerivWithin_comm` does the
same for the integral over the plane. Every iterated time derivative of a jointly smooth family is
jointly smooth (`contDiffOn_iteratedDerivWithin_slab`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup.Kit

open PDE

/-- Each time slice of a jointly smooth family on `[a, b] × ℝ^2` is smooth. -/
theorem paramLinearOp_contDiffOn_aux_slice (a b : ℝ) (H : ℝ → R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ univ)) (t : ℝ)
    (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (H t) :=
  hH.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨ht, mem_univ y⟩)

/-- The time derivative within `[a, b]` of a jointly smooth family is jointly smooth. -/
private theorem paramLinearOp_contDiffOn_aux_dts (a b : ℝ) (hab : a < b) (H : ℝ → R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin (fun s ↦ H s z.2) (Icc a b) z.1)
      (Icc a b ×ˢ univ) := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      fderivWithin ℝ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ univ) z
      ((1 : ℝ), (0 : R2))) (Icc a b ×ˢ univ) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : R2))).contDiff.comp_contDiffOn
      (hH.fderivWithin hU (by norm_cast))
  refine hD.congr (fun z hz ↦ ?_)
  exact (fderivWithin_prod_fst_eq_derivWithin a b hab
      (fun p : ℝ × R2 ↦ H p.1 p.2) hH z.1 hz.1 z.2).2.symm

/-- Every iterated time derivative within `[a, b]` of a jointly smooth family on `[a, b] × ℝ^2` is
jointly smooth. -/
theorem contDiffOn_iteratedDerivWithin_slab {a b : ℝ} (hab : a < b) {G : ℝ → R2 → ℝ}
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ univ)) (p : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedDerivWithin p (fun s ↦ G s z.2) (Icc a b) z.1)
      (Icc a b ×ˢ univ) := by
  induction p with
  | zero => simpa only [iteratedDerivWithin_zero] using hG
  | succ p ih =>
    refine (paramLinearOp_contDiffOn_aux_dts a b hab (fun t y ↦
        iteratedDerivWithin p (fun s ↦ G s y) (Icc a b) t) ih).congr fun z _ ↦ ?_
    rw [iteratedDerivWithin_succ]

/-- If every member of a family vanishes where `ρ ≤ |x|`, so does its time derivative. -/
private theorem paramLinearOp_contDiffOn_aux_dts_vanish (a b ρ : ℝ) (H : ℝ → R2 → ℝ)
    (hHρ : ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → H t x = 0) :
    ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → derivWithin (fun s ↦ H s x) (Icc a b) t = 0 := by
  intro t ht x hx
  rw [derivWithin_congr (f := fun _ : ℝ ↦ (0 : ℝ)) (fun s hs ↦ hHρ s hs x hx) (hHρ t ht x hx),
      derivWithin_fun_const]

/-- Every time derivative of a jointly smooth family vanishing where `ρ ≤ |x|` is jointly smooth and
vanishes there too. -/
theorem paramLinearOp_contDiffOn_aux_Fj (a b ρ : ℝ) (hab : a < b) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ))
    (hρ : ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → F t x = 0) : ∀ j : ℕ,
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedDerivWithin j (fun s ↦ F s z.2) (Icc a b) z.1)
      (Icc a b ×ˢ univ) ∧
    ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t = 0 := by
  intro j
  induction j with
  | zero => simpa only [iteratedDerivWithin_zero] using ⟨hF, hρ⟩
  | succ j ih =>
    refine ⟨?_, ?_⟩
    · have h := paramLinearOp_contDiffOn_aux_dts a b hab
        (fun t y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t) ih.1
      refine h.congr (fun z _ ↦ ?_)
      rw [iteratedDerivWithin_succ]
    · intro t ht x hx
      rw [iteratedDerivWithin_succ]
      exact paramLinearOp_contDiffOn_aux_dts_vanish a b ρ
        (fun t y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t) ih.2 t ht x hx

/-- A function vanishing where `ρ ≤ |x|` has all iterated partials zero where `ρ < |x|`. -/
private theorem paramLinearOp_contDiffOn_aux_partial_vanish (ρ : ℝ) (g : R2 → ℝ)
    (hg : ∀ x : R2, ρ ≤ ‖x‖ → g x = 0) (w : List (Fin 2)) (x : R2) (hx : ρ < ‖x‖) :
    iteratedPartialDeriv w g x = 0 := by
  have hsupp : tsupport g ⊆ Metric.closedBall (0 : R2) ρ := by
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact hy (hg y (le_of_lt (not_le.mp h)))
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have h2 := hsupp ((tsupport_iteratedPartialDeriv_subset w _) hmem)
  rw [Metric.mem_closedBall, dist_zero_right] at h2
  linarith

/-- Each iterated partial in space of a jointly smooth family vanishing outside a ball is bounded
uniformly on `[a, b] × ℝ^2`. -/
theorem paramLinearOp_contDiffOn_aux_bound (a b ρ : ℝ) (H : ℝ → R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ univ))
    (hHρ : ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → H t x = 0) (w : List (Fin 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ x : R2, |iteratedPartialDeriv w (H t) x| ≤ M := by
  have hcont : ContinuousOn (fun z : ℝ × R2 ↦ iteratedPartialDeriv w (H z.1) z.2)
      (Icc a b ×ˢ Metric.closedBall (0 : R2) (|ρ| + 1)) :=
    (iterPartial_slice_contDiffOn H a b hH w).1.continuousOn.mono
      (prod_mono subset_rfl (subset_univ _))
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : R2) (|ρ| + 1))).exists_bound_of_continuousOn
    hcont
  refine ⟨max M₀ 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ |ρ| + 1
  · have h := hM₀ (t, x) ⟨ht, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · have hρx : ρ < ‖x‖ := by linarith [le_abs_self ρ, not_le.mp hx]
    rw [paramLinearOp_contDiffOn_aux_partial_vanish ρ (H t) (hHρ t ht) w x hρx, abs_zero]
    exact le_max_right _ _

/-- The time derivative of an iterated partial in space is the iterated partial of the time
derivative. -/
private theorem paramLinearOp_contDiffOn_aux_hasDeriv (a b : ℝ) (hab : a < b) (H : ℝ → R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ univ)) (w : List (Fin 2))
    (t : ℝ) (ht : t ∈ Icc a b) (x : R2) :
    HasDerivWithinAt (fun s ↦ iteratedPartialDeriv w (H s) x)
      (iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) x) (Icc a b) t := by
  have hsm : ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (H s) x) (Icc a b) :=
    (iterPartial_slice_contDiffOn H a b hH w).1.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hd : HasDerivWithinAt (fun s ↦ iteratedPartialDeriv w (H s) x)
      (derivWithin (fun s ↦ iteratedPartialDeriv w (H s) x) (Icc a b) t) (Icc a b) t :=
    ((hsm.differentiableOn (by simp)) t ht).hasDerivWithinAt
  rw [iteratedFDerivWithin_eq_zero_of_flat_aux_comm a b hab w
      (fun p : ℝ × R2 ↦ H p.1 p.2) hH t ht x]
  exact hd

/-- Each iterated partial in space of such a family is Lipschitz in time, uniformly in space. -/
private theorem paramLinearOp_contDiffOn_aux_lip (a b ρ : ℝ) (hab : a < b) (H : ℝ → R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ univ))
    (hHρ : ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → H t x = 0) (w : List (Fin 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, ∀ x : R2,
      |iteratedPartialDeriv w (H t') x - iteratedPartialDeriv w (H t) x| ≤ M * |t' - t| := by
  obtain ⟨M, hM0, hM⟩ := paramLinearOp_contDiffOn_aux_bound a b ρ (fun t y ↦
      derivWithin (fun s ↦ H s y) (Icc a b) t)
    (paramLinearOp_contDiffOn_aux_dts a b hab H hH)
      (paramLinearOp_contDiffOn_aux_dts_vanish a b ρ H hHρ) w
  refine ⟨M, hM0, fun t ht t' ht' x ↦ ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ paramLinearOp_contDiffOn_aux_hasDeriv a b hab H hH w s hs x)
    (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hM s hs x) (convex_Icc a b) ht ht'
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h

/-- Taylor's theorem in time for each iterated partial in space, with a remainder `M (t' - t)^2`
uniform in space. -/
private theorem paramLinearOp_contDiffOn_aux_taylor (a b ρ : ℝ) (hab : a < b) (H : ℝ → R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ univ))
    (hHρ : ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → H t x = 0) (w : List (Fin 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, ∀ x : R2,
      |iteratedPartialDeriv w (H t') x - iteratedPartialDeriv w (H t) x -
        (t' - t) * iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) x| ≤
          M * (t' - t) ^ 2 := by
  have hH' := paramLinearOp_contDiffOn_aux_dts a b hab H hH
  have hH'ρ := paramLinearOp_contDiffOn_aux_dts_vanish a b ρ H hHρ
  obtain ⟨M, hM0, hM⟩ := paramLinearOp_contDiffOn_aux_lip a b ρ hab
    (fun t y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) hH' hH'ρ w
  refine ⟨M, hM0, fun t ht t' ht' x ↦ ?_⟩
  have hI : uIcc t t' ⊆ Icc a b := uIcc_subset_Icc ht ht'
  have hder : ∀ s ∈ uIcc t t', HasDerivWithinAt
      (fun s ↦ iteratedPartialDeriv w (H s) x -
        (s - t) * iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) x)
      (iteratedPartialDeriv w (fun y ↦ derivWithin (fun s' ↦ H s' y) (Icc a b) s) x -
        iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) x)
          (uIcc t t') s := by
    intro s hs
    have h1 := (paramLinearOp_contDiffOn_aux_hasDeriv a b hab H hH w s (hI hs) x).mono hI
    have h2 : HasDerivWithinAt (fun s : ℝ ↦ (s - t) *
        iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) x)
        ((1 : ℝ) * iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) x)
          (uIcc t t') s :=
      ((hasDerivAt_id s).sub_const t).hasDerivWithinAt.mul_const _
    have h3 : HasDerivWithinAt (fun s ↦ iteratedPartialDeriv w (H s) x -
        (s - t) * iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) x)
        (iteratedPartialDeriv w (fun y ↦ derivWithin (fun s' ↦ H s' y) (Icc a b) s) x -
          (1 : ℝ) * iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) x)
            (uIcc t t') s :=
      h1.sub h2
    simpa only [one_mul] using h3
  have hbound : ∀ s ∈ uIcc t t',
      ‖iteratedPartialDeriv w (fun y ↦ derivWithin (fun s' ↦ H s' y) (Icc a b) s) x -
        iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) x‖ ≤
          M * |t' - t| := by
    intro s hs
    rw [Real.norm_eq_abs]
    refine (hM t ht s (hI hs) x).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    exact abs_sub_left_of_mem_uIcc hs
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_uIcc t t')
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_self, zero_mul, sub_zero] at h
  calc _ = |iteratedPartialDeriv w (H t') x -
        (t' - t) * iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) x -
        iteratedPartialDeriv w (H t) x| := by ring_nf
    _ ≤ M * |t' - t| * |t' - t| := h
    _ = M * (t' - t) ^ 2 := by rw [mul_assoc, ← abs_mul, ← pow_two, abs_pow, sq_abs]

/-- The Lipschitz and Taylor estimates in time in every `C^k` norm:
`|H t' - H t|_{C^k} ≤ M |t' - t|` and `|H t' - H t - (t' - t) ∂ₜH t|_{C^k} ≤ M (t' - t)^2`. -/
private theorem paramLinearOp_contDiffOn_aux_cnorm (a b ρ : ℝ) (hab : a < b) (H : ℝ → R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ univ))
    (hHρ : ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → H t x = 0) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b,
      Analysis.cnorm k (fun y ↦ H t' y - H t y) ≤ ENNReal.ofReal (M * |t' - t|) ∧
      Analysis.cnorm k (fun y ↦
        H t' y - H t y - (t' - t) * derivWithin (fun s ↦ H s y) (Icc a b) t) ≤
        ENNReal.ofReal (M * (t' - t) ^ 2) := by
  choose M₁ hM₁0 hM₁ using paramLinearOp_contDiffOn_aux_lip a b ρ hab H hH hHρ
  choose M₂ hM₂0 hM₂ using paramLinearOp_contDiffOn_aux_taylor a b ρ hab H hH hHρ
  have hS := List.finite_length_le (Fin 2) k
  refine ⟨∑ w ∈ hS.toFinset, (M₁ w + M₂ w),
      Finset.sum_nonneg (fun w _ ↦ add_nonneg (hM₁0 w) (hM₂0 w)),
    fun t ht t' ht' ↦ ⟨?_, ?_⟩⟩
  · apply Analysis.cnorm_le_of_forall_le
    intro w hw x
    have hmem : w ∈ hS.toFinset := hS.mem_toFinset.mpr hw
    have hle : M₁ w ≤ ∑ w ∈ hS.toFinset, (M₁ w + M₂ w) :=
      le_trans (le_add_of_nonneg_right (hM₂0 w))
        (Finset.single_le_sum (f := fun w ↦ M₁ w + M₂ w) (fun w _ ↦
          add_nonneg (hM₁0 w) (hM₂0 w)) hmem)
    have hsl := paramLinearOp_contDiffOn_aux_slice a b H hH
    have hcomb := Analysis.iterPartial_comb (H t') (H t) (hsl t' ht') (hsl t ht) 1 (-1) w x
    have e1 : (fun y ↦ H t' y - H t y) = fun y ↦ 1 * H t' y + (-1) * H t y := by funext y; ring
    rw [e1, hcomb]
    calc |1 * iteratedPartialDeriv w (H t') x + -1 * iteratedPartialDeriv w (H t) x|
        = |iteratedPartialDeriv w (H t') x - iteratedPartialDeriv w (H t) x| := by ring_nf
      _ ≤ M₁ w * |t' - t| := hM₁ w t ht t' ht' x
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  · apply Analysis.cnorm_le_of_forall_le
    intro w hw x
    have hmem : w ∈ hS.toFinset := hS.mem_toFinset.mpr hw
    have hle : M₂ w ≤ ∑ w ∈ hS.toFinset, (M₁ w + M₂ w) :=
      le_trans (le_add_of_nonneg_left (hM₁0 w))
        (Finset.single_le_sum (f := fun w ↦ M₁ w + M₂ w) (fun w _ ↦
          add_nonneg (hM₁0 w) (hM₂0 w)) hmem)
    have hsl := paramLinearOp_contDiffOn_aux_slice a b H hH
    have hsl' := paramLinearOp_contDiffOn_aux_slice a b (fun t y ↦
        derivWithin (fun s ↦ H s y) (Icc a b) t)
      (paramLinearOp_contDiffOn_aux_dts a b hab H hH)
    have hdiff : ContDiff ℝ ∞ (fun y ↦ H t' y - H t y) := (hsl t' ht').sub (hsl t ht)
    have hcomb1 := Analysis.iterPartial_comb (H t') (H t) (hsl t' ht') (hsl t ht) 1 (-1) w x
    have hcomb2 := Analysis.iterPartial_comb (fun y ↦ H t' y - H t y)
      (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) hdiff (hsl' t ht) 1 (-(t' - t)) w x
    have e1 : (fun y ↦ H t' y - H t y) = fun y ↦ 1 * H t' y + (-1) * H t y := by funext y; ring
    have e2 : (fun y ↦ H t' y - H t y - (t' - t) * derivWithin (fun s ↦ H s y) (Icc a b) t) =
        fun y ↦ 1 * (H t' y - H t y) + (-(t' - t)) * derivWithin (fun s ↦ H s y) (Icc a b) t := by
      grind
    rw [e2, hcomb2, e1, hcomb1]
    calc |1 * (1 * iteratedPartialDeriv w (H t') x + -1 * iteratedPartialDeriv w (H t) x) +
          -(t' - t) * iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t) x|
        = |iteratedPartialDeriv w (H t') x - iteratedPartialDeriv w (H t) x -
            (t' - t) * iteratedPartialDeriv w (fun y ↦ derivWithin (fun s ↦ H s y) (Icc a b) t)
              x| := by ring_nf
      _ ≤ M₂ w * (t' - t) ^ 2 := hM₂ w t ht t' ht' x
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- A linear operator on a class closed under linear combinations, applied to `c G + d H`, gives
`c L G + d L H`, with the combination written pointwise. -/
private theorem paramLinearOp_contDiffOn_aux_Lcomb (D : (R2 → ℝ) → Prop) (L : (R2 → ℝ) → (R2 → ℝ))
    (hD : ∀ (G H : R2 → ℝ) (c d : ℝ), D G → D H → D (c • G + d • H))
    (hlin : ∀ (G H : R2 → ℝ) (c d : ℝ), D G → D H → L (c • G + d • H) = c • L G + d • L H)
    (G H : R2 → ℝ) (hG : D G) (hH : D H) (c d : ℝ) :
    D (fun y ↦ c * G y + d * H y) ∧ L (fun y ↦ c * G y + d * H y) = fun y ↦
      c * L G y + d * L H y := by
  have e : (fun y ↦ c * G y + d * H y) = c • G + d • H := by rfl
  rw [e]
  refine ⟨hD G H c d hG hH, ?_⟩
  rw [hlin G H c d hG hH]
  funext y; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- A `C^k` bound `|L G|_{C^k} ≤ C |G|_{C^k}` and `|G|_{C^k} ≤ r` bound each iterated partial of
order at most `k` of `L G` by `C r`. -/
private theorem paramLinearOp_contDiffOn_aux_Lpt (D : (R2 → ℝ) → Prop) (L : (R2 → ℝ) → (R2 → ℝ))
    (k : ℕ) (C : ℝ≥0)
    (hC : ∀ G : R2 → ℝ, D G → Analysis.cnorm k (L G) ≤ C * Analysis.cnorm k G)
    (G : R2 → ℝ) (hG : D G) (r : ℝ) (hr : 0 ≤ r) (hGr : Analysis.cnorm k G ≤ ENNReal.ofReal r)
    (w : List (Fin 2)) (hw : w.length ≤ k) (x : R2) :
    |iteratedPartialDeriv w (L G) x| ≤ C * r := by
  have h1 : Analysis.cnorm k (L G) ≤ ENNReal.ofReal (C * r) := by
    calc Analysis.cnorm k (L G) ≤ C * Analysis.cnorm k G := hC G hG
      _ ≤ C * ENNReal.ofReal r := by gcongr
      _ = ENNReal.ofReal (C * r) := by norm_num
  exact Analysis.abs_iterPartial_le_of_cnorm_le (mul_nonneg (NNReal.coe_nonneg C) hr) h1 w hw x

/-- A quadratic Taylor bound `|f t' - f t - (t' - t) f'| ≤ K (t' - t)^2` on `s` gives the derivative
`f'` within `s` at `t`. -/
private theorem paramLinearOp_contDiffOn_aux_hasDerivWithinAt_of_sq {f : ℝ → ℝ} {f' K : ℝ}
    {s : Set ℝ} {t : ℝ}
    (h : ∀ t' ∈ s, |f t' - f t - (t' - t) * f'| ≤ K * (t' - t) ^ 2) :
      HasDerivWithinAt f f' s t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hK : 0 < |K| + 1 := by positivity
  have hball : Metric.ball t (c / (|K| + 1)) ∈ 𝓝[s] t :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t (div_pos hc hK))
  filter_upwards [hball, self_mem_nhdsWithin] with t' ht' ht's
  rw [Metric.mem_ball, Real.dist_eq] at ht'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  calc |f t' - f t - (t' - t) * f'| ≤ K * (t' - t) ^ 2 := h t' ht's
    _ ≤ |K| * (t' - t) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _)
    _ = (|K| * |t' - t|) * |t' - t| := by rw [← sq_abs]; ring
    _ ≤ c * |t' - t| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have h1 : |K| * |t' - t| ≤ |K| * (c / (|K| + 1)) :=
          mul_le_mul_of_nonneg_left ht'.le (abs_nonneg K)
        have h2 : |K| * (c / (|K| + 1)) ≤ c := by
          rw [mul_div_assoc']
          rw [div_le_iff₀ hK]
          nlinarith [abs_nonneg K]
        linarith

/-- One more time derivative within `[a, b]` of the `j`-th one is the `(j + 1)`-th. -/
private theorem paramLinearOp_contDiffOn_aux_succ (a b : ℝ) (F : ℝ → R2 → ℝ) (j : ℕ)
    (t : ℝ) (y : R2) :
    derivWithin (fun s ↦ iteratedDerivWithin j (fun s' ↦ F s' y) (Icc a b) s) (Icc a b) t =
      iteratedDerivWithin (j + 1) (fun s ↦ F s y) (Icc a b) t := by
  rw [iteratedDerivWithin_succ]

/-- The time estimates passed through `L`: each iterated partial in space of `L` applied to the
`j`-th time derivative of `F` is Lipschitz in time with a Taylor remainder `K (t' - t)^2`, uniformly
in space. -/
private theorem paramLinearOp_contDiffOn_aux_T (D : (R2 → ℝ) → Prop) (L : (R2 → ℝ) → (R2 → ℝ))
    (hD : ∀ (G H : R2 → ℝ) (c d : ℝ), D G → D H → D (c • G + d • H))
    (hlin : ∀ (G H : R2 → ℝ) (c d : ℝ), D G → D H → L (c • G + d • H) = c • L G + d • L H)
    (hsm : ∀ G : R2 → ℝ, D G → ContDiff ℝ ∞ (L G))
    (hbd : ∀ k : ℕ, ∃ C : ℝ≥0, ∀ G : R2 → ℝ, D G → Analysis.cnorm k (L G) ≤ C * Analysis.cnorm k G)
    (a b ρ : ℝ) (hab : a < b) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ))
    (hρ : ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → F t x = 0)
    (hDF : ∀ j : ℕ, ∀ t ∈ Icc a b, D (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t))
    (j : ℕ) (w : List (Fin 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, ∀ x : R2,
      |iteratedPartialDeriv w (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t')) x -
          iteratedPartialDeriv w (L (fun y ↦
            iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t)) x| ≤
        K * |t' - t| ∧
      |iteratedPartialDeriv w (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t')) x -
          iteratedPartialDeriv w (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t)) x -
          (t' - t) * iteratedPartialDeriv w
            (L (fun y ↦ iteratedDerivWithin (j + 1) (fun s ↦ F s y) (Icc a b) t)) x| ≤
        K * (t' - t) ^ 2 := by
  obtain ⟨hHj, hHjρ⟩ := paramLinearOp_contDiffOn_aux_Fj a b ρ hab F hF hρ j
  obtain ⟨M, hM0, hM⟩ := paramLinearOp_contDiffOn_aux_cnorm a b ρ hab
    (fun t y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t) hHj hHjρ w.length
  obtain ⟨C, hC⟩ := hbd w.length
  refine ⟨C * M, mul_nonneg C.coe_nonneg hM0, fun t ht t' ht' x ↦ ?_⟩
  have hDt := hDF j t ht
  have hDt' := hDF j t' ht'
  have hD1 := hDF (j + 1) t ht
  obtain ⟨hDG₁, hLG₁⟩ := paramLinearOp_contDiffOn_aux_Lcomb D L hD hlin _ _ hDt' hDt 1 (-1)
  have e1 : (fun y ↦ (1 : ℝ) * iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t' +
      (-1) * iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t) =
      fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t' -
        iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t := by
    funext y; ring
  rw [e1] at hDG₁ hLG₁
  have hsm' := hsm _ hDt'
  have hsmt := hsm _ hDt
  have hsm1 := hsm _ hD1
  have hcomb := Analysis.iterPartial_comb _ _ hsm' hsmt 1 (-1) w x
  refine ⟨?_, ?_⟩
  · have hpt := paramLinearOp_contDiffOn_aux_Lpt D L w.length C hC _ hDG₁ (M * |t' - t|)
        (by positivity)
      (hM t ht t' ht').1 w le_rfl x
    rw [hLG₁, hcomb] at hpt
    calc _ = |1 * iteratedPartialDeriv w
          (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t')) x +
          -1 * iteratedPartialDeriv w
            (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t)) x| := by ring_nf
      _ ≤ C * (M * |t' - t|) := hpt
      _ = C * M * |t' - t| := by ring
  · obtain ⟨hDG₂, hLG₂⟩ := paramLinearOp_contDiffOn_aux_Lcomb D L hD hlin _ _ hDG₁ hD1 1 (-(t' - t))
    have e2 : (fun y ↦ (1 : ℝ) * (iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t' -
        iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t) +
        (-(t' - t)) * iteratedDerivWithin (j + 1) (fun s ↦ F s y) (Icc a b) t) =
        fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t' -
          iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t -
          (t' - t) * derivWithin (fun s ↦ iteratedDerivWithin j (fun s' ↦ F s' y) (Icc a b) s)
            (Icc a b) t := by
      funext y; rw [paramLinearOp_contDiffOn_aux_succ]; ring
    have hG₂bd := (hM t ht t' ht').2
    rw [← e2] at hG₂bd
    have hpt := paramLinearOp_contDiffOn_aux_Lpt D L w.length C hC _ hDG₂ (M * (t' - t) ^ 2)
        (by positivity)
      hG₂bd w le_rfl x
    have hdiffL : ContDiff ℝ ∞ (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t' -
        iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t)) := hsm _ hDG₁
    have hcomb2 := Analysis.iterPartial_comb _ _ hdiffL hsm1 1 (-(t' - t)) w x
    rw [hLG₂, hcomb2, hLG₁, hcomb] at hpt
    calc _ = |1 * (1 * iteratedPartialDeriv w
        (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t')) x +
          -1 * iteratedPartialDeriv w
            (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t)) x) +
          -(t' - t) * iteratedPartialDeriv w
            (L (fun y ↦ iteratedDerivWithin (j + 1) (fun s ↦ F s y) (Icc a b) t)) x| := by
            grind
      _ ≤ C * (M * (t' - t) ^ 2) := hpt
      _ = C * M * (t' - t) ^ 2 := by ring

/-- A remainder bounded by `K (z'₁ - z₁)^2` is little-o of `z' - z`. -/
private theorem paramLinearOp_contDiffOn_aux_o_sq {T : ℝ × R2 → ℝ} {z : ℝ × R2}
    {S : Set (ℝ × R2)} {K : ℝ}
    (h : ∀ z' ∈ S, |T z'| ≤ K * (z'.1 - z.1) ^ 2) :
    T =o[𝓝[S] z] (fun z' ↦ z' - z) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hK : 0 < |K| + 1 := by positivity
  have hball : Metric.ball z (c / (|K| + 1)) ∈ 𝓝[S] z :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z (div_pos hc hK))
  filter_upwards [hball, self_mem_nhdsWithin] with z' hz' hz'S
  rw [Metric.mem_ball, dist_eq_norm] at hz'
  have h1 : |z'.1 - z.1| ≤ ‖z' - z‖ := by
    have := norm_fst_le (z' - z); rwa [Prod.fst_sub, Real.norm_eq_abs] at this
  rw [Real.norm_eq_abs]
  calc |T z'| ≤ K * (z'.1 - z.1) ^ 2 := h z' hz'S
    _ ≤ |K| * ‖z' - z‖ ^ 2 := by
        rw [← sq_abs]
        exact mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (abs_nonneg _) h1 2)
            (sq_nonneg _) (abs_nonneg K)
    _ = (|K| * ‖z' - z‖) * ‖z' - z‖ := by ring
    _ ≤ c * ‖z' - z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have h2 : |K| * ‖z' - z‖ ≤ |K| * (c / (|K| + 1)) :=
          mul_le_mul_of_nonneg_left hz'.le (abs_nonneg K)
        have h3 : |K| * (c / (|K| + 1)) ≤ c := by
          rw [mul_div_assoc', div_le_iff₀ hK]; nlinarith [abs_nonneg K]
        linarith

/-- `(z'₁ - z₁)(g z'₂ - g z₂)` is little-o of `z' - z` when `g` is continuous at `z₂`. -/
private theorem paramLinearOp_contDiffOn_aux_o_cont {g : R2 → ℝ} {z : ℝ × R2} {S : Set (ℝ × R2)}
    (hg : ContinuousAt g z.2) :
    (fun z' : ℝ × R2 ↦ (z'.1 - z.1) * (g z'.2 - g z.2)) =o[𝓝[S] z] (fun z' ↦ z' - z) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ z' : ℝ × R2 in 𝓝 z, dist (g z'.2) (g z.2) < c := by
    have ht : Tendsto (fun z' : ℝ × R2 ↦ z'.2) (𝓝 z) (𝓝 z.2) := continuous_snd.continuousAt
    exact ht.eventually (Metric.tendsto_nhds.mp hg c hc)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with z' hz'
  rw [Real.dist_eq] at hz'
  have h2 : |z'.1 - z.1| ≤ ‖z' - z‖ := by
    have := norm_fst_le (z' - z); rwa [Prod.fst_sub, Real.norm_eq_abs] at this
  rw [Real.norm_eq_abs, abs_mul]
  calc |z'.1 - z.1| * |g z'.2 - g z.2| ≤ ‖z' - z‖ * c :=
        mul_le_mul h2 hz'.le (abs_nonneg _) (norm_nonneg _)
    _ = c * ‖z' - z‖ := mul_comm _ _

/-- The first order Taylor remainder in space of a smooth `φ` is little-o of `z' - z`. -/
private theorem paramLinearOp_contDiffOn_aux_o_x {φ : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ) {z : ℝ × R2}
    {S : Set (ℝ × R2)} :
    (fun z' : ℝ × R2 ↦ φ z'.2 - φ z.2 -
        (∂[0] φ z.2 * (z'.2 - z.2) 0 + ∂[1] φ z.2 * (z'.2 - z.2) 1)) =o[𝓝[S] z]
      (fun z' ↦ z' - z) := by
  have hd : HasFDerivAt φ (fderiv ℝ φ z.2) z.2 := (hφ.differentiable (by simp) z.2).hasFDerivAt
  have hc : HasFDerivWithinAt (fun z' : ℝ × R2 ↦ φ z'.2)
      ((fderiv ℝ φ z.2).comp (ContinuousLinearMap.snd ℝ ℝ R2))
      S z := (hd.comp z hasFDerivAt_snd).hasFDerivWithinAt
  have ho := (hasFDerivWithinAt_iff_isLittleO.mp hc)
  refine ho.congr_left (fun z' ↦ ?_)
  have hlin : fderiv ℝ φ z.2 (z'.2 - z.2) =
      ∂[0] φ z.2 * (z'.2 - z.2) 0 + ∂[1] φ z.2 * (z'.2 - z.2) 1 := by
    conv_lhs => rw [Analysis.R11_dw_aux_basis (z'.2 - z.2)]
    rw [map_add, map_smul, map_smul]
    simp only [PDE.partialDeriv, smul_eq_mul]
    ring
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Prod.snd_sub]
  rw [hlin]

/-- A function on `S ⊆ ℝ × ℝ^2` that is continuous in space on each time slice and Lipschitz in
time uniformly in space is continuous on `S`. -/
private theorem paramLinearOp_contDiffOn_aux_contOn {Φ : ℝ × R2 → ℝ} {S : Set (ℝ × R2)} {K : ℝ}
    (hsl : ∀ z ∈ S, ContinuousAt (fun x ↦ Φ (z.1, x)) z.2)
    (hlip : ∀ z ∈ S, ∀ z' ∈ S, |Φ z' - Φ (z.1, z'.2)| ≤ K * |z'.1 - z.1|) : ContinuousOn Φ S := by
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp (hsl z hz) (ε / 2) (half_pos hε)
  have hK : 0 < |K| + 1 := by positivity
  refine ⟨min δ₁ (ε / 2 / (|K| + 1)), lt_min hδ₁ (by positivity), fun z' hz'S hz' ↦ ?_⟩
  obtain ⟨hd1, hd2⟩ := lt_min_iff.mp hz'
  have hdz : dist z' z = ‖z' - z‖ := dist_eq_norm _ _
  have hx : dist z'.2 z.2 < δ₁ := by
    refine lt_of_le_of_lt ?_ hd1
    rw [dist_eq_norm, hdz, ← Prod.snd_sub]
    exact norm_snd_le _
  have ht : |z'.1 - z.1| < ε / 2 / (|K| + 1) := by
    refine lt_of_le_of_lt ?_ hd2
    rw [hdz, ← Real.norm_eq_abs, ← Prod.fst_sub]
    exact norm_fst_le _
  have hA : |Φ z' - Φ (z.1, z'.2)| < ε / 2 := by
    calc |Φ z' - Φ (z.1, z'.2)| ≤ K * |z'.1 - z.1| := hlip z hz z' hz'S
      _ ≤ |K| * |z'.1 - z.1| := mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)
      _ ≤ |K| * (ε / 2 / (|K| + 1)) := mul_le_mul_of_nonneg_left ht.le (abs_nonneg K)
      _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_iff₀ hK]; nlinarith [abs_nonneg K]
  have hB : dist (Φ (z.1, z'.2)) (Φ (z.1, z.2)) < ε / 2 := h₁ hx
  rw [Real.dist_eq] at hB ⊢
  have hzz : Φ (z.1, z.2) = Φ z := rfl
  rw [hzz] at hB
  calc |Φ z' - Φ z| = |(Φ z' - Φ (z.1, z'.2)) + (Φ (z.1, z'.2) - Φ z)| := by ring_nf
    _ ≤ |Φ z' - Φ (z.1, z'.2)| + |Φ (z.1, z'.2) - Φ z| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hA hB
    _ = ε := by ring

/-- The induction of `paramLinearOp_contDiffOn`: every iterated partial in space of `L` applied to
the `j`-th time derivative of `F` is jointly `C^n` for every `n`. -/
private theorem paramLinearOp_contDiffOn_aux_main (D : (R2 → ℝ) → Prop) (L : (R2 → ℝ) → (R2 → ℝ))
    (hD : ∀ (G H : R2 → ℝ) (c d : ℝ), D G → D H → D (c • G + d • H))
    (hlin : ∀ (G H : R2 → ℝ) (c d : ℝ), D G → D H → L (c • G + d • H) = c • L G + d • L H)
    (hsm : ∀ G : R2 → ℝ, D G → ContDiff ℝ ∞ (L G))
    (hbd : ∀ k : ℕ, ∃ C : ℝ≥0, ∀ G : R2 → ℝ, D G → Analysis.cnorm k (L G) ≤ C * Analysis.cnorm k G)
    (a b ρ : ℝ) (hab : a < b) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ))
    (hρ : ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → F t x = 0)
    (hDF : ∀ j : ℕ, ∀ t ∈ Icc a b, D (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t)) :
    ∀ (n j : ℕ) (w : List (Fin 2)),
      ContDiffOn ℝ n (fun z : ℝ × R2 ↦
        iteratedPartialDeriv w (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) z.1))
          z.2) (Icc a b ×ˢ univ) := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hslice : ∀ (j : ℕ) (w : List (Fin 2)), ∀ t ∈ Icc a b,
      ContDiff ℝ ∞ (iteratedPartialDeriv w
        (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t))) :=
    fun j w t ht ↦ contDiff_top_iteratedPartialDeriv (hsm _ (hDF j t ht)) w
  intro n
  induction n with
  | zero =>
    intro j w
    obtain ⟨K, _, hK⟩ := paramLinearOp_contDiffOn_aux_T D L hD hlin hsm hbd a b ρ hab
        F hF hρ hDF j w
    rw [Nat.cast_zero, contDiffOn_zero]
    refine paramLinearOp_contDiffOn_aux_contOn (K := K) (fun z hz ↦ ?_) (fun z hz z' hz' ↦ ?_)
    · exact ((hslice j w z.1 hz.1).continuous).continuousAt
    · exact (hK z.1 hz.1 z'.1 hz'.1 z'.2).1
  | succ n ih =>
    intro j w
    obtain ⟨K, _, hK⟩ := paramLinearOp_contDiffOn_aux_T D L hD hlin hsm hbd a b ρ hab
        F hF hρ hDF j w
    have hderiv : ∀ z ∈ Icc a b ×ˢ (univ : Set R2), HasFDerivWithinAt
        (fun z : ℝ × R2 ↦ iteratedPartialDeriv w
          (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) z.1)) z.2)
        (iteratedPartialDeriv w (L (fun y ↦
          iteratedDerivWithin (j + 1) (fun s ↦ F s y) (Icc a b) z.1)) z.2 •
            ContinuousLinearMap.fst ℝ ℝ R2 +
          iteratedPartialDeriv ((0 : Fin 2) :: w)
            (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) z.1)) z.2 •
            ((EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ R2)) +
          iteratedPartialDeriv ((1 : Fin 2) :: w)
            (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) z.1)) z.2 •
            ((EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ R2)))
        (Icc a b ×ˢ univ) z := by
      intro z hz
      rw [hasFDerivWithinAt_iff_isLittleO]
      have hT1 := paramLinearOp_contDiffOn_aux_o_sq (S := Icc a b ×ˢ (univ : Set R2))
          (z := z) (K := K)
        (T := fun z' : ℝ × R2 ↦
          iteratedPartialDeriv w (L (fun y ↦
            iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) z'.1)) z'.2 -
          iteratedPartialDeriv w (L (fun y ↦
            iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) z.1)) z'.2 -
          (z'.1 - z.1) * iteratedPartialDeriv w
            (L (fun y ↦ iteratedDerivWithin (j + 1) (fun s ↦ F s y) (Icc a b) z.1)) z'.2)
        (fun z' hz' ↦ (hK z.1 hz.1 z'.1 hz'.1 z'.2).2)
      have hT2 := paramLinearOp_contDiffOn_aux_o_cont (S := Icc a b ×ˢ (univ : Set R2)) (z := z)
        (g := iteratedPartialDeriv w
          (L (fun y ↦ iteratedDerivWithin (j + 1) (fun s ↦ F s y) (Icc a b) z.1)))
        ((hslice (j + 1) w z.1 hz.1).continuous.continuousAt)
      have hT3 := paramLinearOp_contDiffOn_aux_o_x (S := Icc a b ×ˢ (univ : Set R2))
          (z := z) (hslice j w z.1 hz.1)
      refine ((hT1.add hT2).add hT3).congr_left (fun z' ↦ ?_)
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub,
        EuclideanSpace.coe_proj, smul_eq_mul, iteratedPartialDeriv_word]
      ring
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hU]
    refine ⟨fun z hz ↦ (hderiv z hz).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
    have hcont : ContDiffOn ℝ n (fun z : ℝ × R2 ↦
        iteratedPartialDeriv w (L (fun y ↦
          iteratedDerivWithin (j + 1) (fun s ↦ F s y) (Icc a b) z.1)) z.2 •
            ContinuousLinearMap.fst ℝ ℝ R2 +
          iteratedPartialDeriv ((0 : Fin 2) :: w)
            (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) z.1)) z.2 •
            ((EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ R2)) +
          iteratedPartialDeriv ((1 : Fin 2) :: w)
            (L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) z.1)) z.2 •
            ((EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ ℝ R2))) (Icc
              a b ×ˢ univ) :=
      (((ih (j + 1) w).smul contDiffOn_const).add ((ih j (0 :: w)).smul contDiffOn_const)).add
        ((ih j (1 :: w)).smul contDiffOn_const)
    exact hcont.congr (fun z hz ↦ (hderiv z hz).fderivWithin (hU z hz))

/-- Smooth dependence of a linear operator on a time parameter: under the hypotheses on `L` and `F`
above, `(t, x) ↦ L (F t) x` is jointly smooth on `[a, b] × ℝ^2`, and its `j`-th time derivative is
`L` applied to the `j`-th time derivative of `F`. -/
theorem paramLinearOp_contDiffOn (D : (R2 → ℝ) → Prop) (L : (R2 → ℝ) → (R2 → ℝ))
    (hD : ∀ (G H : R2 → ℝ) (c d : ℝ), D G → D H → D (c • G + d • H))
    (hlin : ∀ (G H : R2 → ℝ) (c d : ℝ), D G → D H → L (c • G + d • H) = c • L G + d • L H)
    (hsm : ∀ G : R2 → ℝ, D G → ContDiff ℝ ∞ (L G))
    (hbd : ∀ k : ℕ, ∃ C : ℝ≥0, ∀ G : R2 → ℝ, D G → Analysis.cnorm k (L G) ≤ C * Analysis.cnorm k G)
    (a b ρ : ℝ) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ))
    (hρ : ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → F t x = 0)
    (hDF : ∀ j : ℕ, ∀ t ∈ Icc a b, D (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ L (F z.1) z.2) (Icc a b ×ˢ univ) ∧
    ∀ j : ℕ, ∀ t ∈ Icc a b, ∀ x : R2,
      iteratedDerivWithin j (fun s ↦ L (F s) x) (Icc a b) t =
        L (fun y ↦ iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t) x := by
  rcases lt_trichotomy a b with hab | rfl | hba
  rotate_left
  · -- `[a, a] = {a}`: the function is `L (F a)` there, and derivatives within a point vanish.
    have hD0 : D (F a) := by simpa only [iteratedDerivWithin_zero] using hDF 0 a ⟨le_rfl, le_rfl⟩
    have hL0 : L (fun _ ↦ 0) = fun _ ↦ 0 := by
      have h := hlin (F a) (F a) 0 0 hD0 hD0
      simp only [zero_smul, add_zero] at h
      exact h
    have hna : ¬AccPt a (𝓟 (Icc a a)) := by
      rw [Icc_self, accPt_iff_nhds]; push Not
      exact ⟨univ, univ_mem, fun z hz ↦ mem_singleton_iff.1 hz.2⟩
    have hc : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ L (F a) z.2) := (hsm _ hD0).comp contDiff_snd
    refine ⟨hc.contDiffOn.congr fun z hz ↦ ?_, fun j t ht x ↦ ?_⟩
    · rw [show z.1 = a from le_antisymm hz.1.2 hz.1.1]
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    cases j with
    | zero => simp only [iteratedDerivWithin_zero]
    | succ j =>
      simp only [iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt hna, hL0]
  · refine ⟨by simp [Icc_eq_empty_of_lt hba], fun j t ht ↦ absurd (ht.1.trans ht.2) (not_le.2 hba)⟩
  have hmain := paramLinearOp_contDiffOn_aux_main D L hD hlin hsm hbd a b ρ hab F hF hρ hDF
  refine ⟨?_, ?_⟩
  · rw [contDiffOn_infty]
    intro n
    have h := hmain n 0 []
    simpa only [iteratedPartialDeriv_word, iteratedDerivWithin_zero] using h
  · intro j
    induction j with
    | zero => intro t _ x; simp only [iteratedDerivWithin_zero]
    | succ j ih =>
      intro t ht x
      obtain ⟨K, _, hK⟩ := paramLinearOp_contDiffOn_aux_T D L hD hlin hsm hbd a b ρ hab
          F hF hρ hDF j []
      have hd : HasDerivWithinAt (fun s ↦
          L (fun y ↦ iteratedDerivWithin j (fun s' ↦ F s' y) (Icc a b) s) x)
          (L (fun y ↦ iteratedDerivWithin (j + 1) (fun s ↦ F s y) (Icc a b) t) x) (Icc a b) t :=
        paramLinearOp_contDiffOn_aux_hasDerivWithinAt_of_sq (K := K) (fun t' ht' ↦
          (hK t ht t' ht' x).2)
      rw [iteratedDerivWithin_succ, ← hd.derivWithin (uniqueDiffOn_Icc hab t ht)]
      exact derivWithin_congr (fun s hs ↦ ih s hs x) (ih t ht x)

/-- Every iterated partial of a constant function is bounded by the absolute value of the constant.
-/
theorem integral_iteratedDerivWithin_comm_aux_const (c : ℝ) :
    ∀ (w : List (Fin 2)) (x : R2), |iteratedPartialDeriv w (fun _ : R2 ↦ c) x| ≤ |c| := by
  have hzero : ∀ w : List (Fin 2), w ≠ [] → iteratedPartialDeriv w (fun _ : R2 ↦ c) =
      fun _ ↦ 0 := by
    intro w
    induction w with
    | nil => intro h; exact absurd rfl h
    | cons i w ih =>
      intro _
      change PDE.partialDeriv i (iteratedPartialDeriv w (fun _ : R2 ↦ c)) = fun _ ↦ 0
      by_cases hw : w = []
      · subst hw
        funext x
        simp [iteratedPartialDeriv_word, PDE.partialDeriv]
      · rw [ih hw]
        funext x
        simp [PDE.partialDeriv]
  intro w x
  by_cases hw : w = []
  · subst hw; exact le_rfl
  · rw [hzero w hw]; simp

/-- The `C^i` norm is at most the `C^k` norm for `i ≤ k`. -/
theorem integral_iteratedDerivWithin_comm_aux_mono {i k : ℕ} (hik : i ≤ k) (g : R2 → ℝ) :
    Analysis.cnorm i g ≤ Analysis.cnorm k g := by
  unfold Analysis.cnorm
  exact iSup₂_le fun w hw ↦ le_iSup₂_of_le w (hw.trans hik) le_rfl

/-- The constant function `∫ G` has `C^k` norm at most the area of the disc of radius `|ρ| + 1`
times the `C^k` norm of `G`, for `G` vanishing where `ρ ≤ |x|`. -/
theorem integral_iteratedDerivWithin_comm_aux_int (ρ : ℝ) (G : R2 → ℝ)
    (hG : ∀ x : R2, ρ ≤ ‖x‖ → G x = 0) (k : ℕ) :
    Analysis.cnorm k (fun _ : R2 ↦ ∫ y, G y) ≤
      volume (Metric.closedBall (0 : R2) (|ρ| + 1)) * Analysis.cnorm k G := by
  have hvol : volume (Metric.closedBall (0 : R2) (|ρ| + 1)) < ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top
  by_cases htop : Analysis.cnorm 0 G = ⊤
  · have hk : Analysis.cnorm k G =
        ⊤ := eq_top_iff.mpr (htop ▸ integral_iteratedDerivWithin_comm_aux_mono (Nat.zero_le k) G)
    rw [hk, ENNReal.mul_top]
    · exact le_top
    · have hpos : 0 < volume (Metric.closedBall (0 : R2) (|ρ| + 1)) :=
        Metric.measure_closedBall_pos volume _ (by positivity)
      exact hpos.ne'
  · have hr0 : 0 ≤ (Analysis.cnorm 0 G).toReal := ENNReal.toReal_nonneg
    have hle : Analysis.cnorm 0 G ≤ ENNReal.ofReal (Analysis.cnorm 0 G).toReal := by
      rw [ENNReal.ofReal_toReal htop]
    have hpt : ∀ y, |G y| ≤ (Analysis.cnorm 0 G).toReal := fun y ↦
      Analysis.abs_iterPartial_le_of_cnorm_le hr0 hle [] le_rfl y
    have hout : ∀ y ∉ Metric.closedBall (0 : R2) (|ρ| + 1), G y = 0 := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      exact hG y (by linarith [le_abs_self ρ])
    have hint : |∫ y, G y| ≤ (Analysis.cnorm 0 G).toReal *
        (volume (Metric.closedBall (0 : R2) (|ρ| + 1))).toReal := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← Real.norm_eq_abs]
      exact norm_setIntegral_le_of_norm_le_const hvol (fun y _ ↦ by
        rw [Real.norm_eq_abs]; exact hpt y)
    calc Analysis.cnorm k (fun _ : R2 ↦ ∫ y, G y) ≤ ENNReal.ofReal |∫ y, G y| :=
          Analysis.cnorm_le_of_forall_le (fun w _ x ↦
            integral_iteratedDerivWithin_comm_aux_const _ w x)
      _ ≤ ENNReal.ofReal ((Analysis.cnorm 0 G).toReal *
          (volume (Metric.closedBall (0 : R2) (|ρ| + 1))).toReal) :=
          ENNReal.ofReal_le_ofReal hint
      _ = volume (Metric.closedBall (0 : R2) (|ρ| + 1)) * Analysis.cnorm 0 G := by
          rw [ENNReal.ofReal_mul hr0, ENNReal.ofReal_toReal htop,
              ENNReal.ofReal_toReal hvol.ne, mul_comm]
      _ ≤ volume (Metric.closedBall (0 : R2) (|ρ| + 1)) * Analysis.cnorm k G :=
          mul_le_mul' le_rfl (integral_iteratedDerivWithin_comm_aux_mono (Nat.zero_le k) G)

/-- For a family jointly smooth on `[a, b] × ℝ^2` and vanishing outside a fixed ball, the integral
`t ↦ ∫ F t x dx` is smooth on `[a, b]` and its time derivatives are the integrals of the time
derivatives. -/
theorem integral_iteratedDerivWithin_comm (a b ρ : ℝ) (hab : a < b) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ))
    (hρ : ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → F t x = 0) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ x, F t x) (Icc a b) ∧
    ∀ j : ℕ, ∀ t ∈ Icc a b,
      iteratedDerivWithin j (fun s ↦ ∫ x, F s x) (Icc a b) t =
        ∫ x, iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t := by
  have hcs : ∀ G : R2 → ℝ, (∀ x : R2, ρ ≤ ‖x‖ → G x = 0) → HasCompactSupport G := by
    intro G hG
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) ρ) (fun x hx ↦ hG x ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le
  have key := paramLinearOp_contDiffOn (fun G ↦ ContDiff ℝ ∞ G ∧ ∀ x : R2, ρ ≤ ‖x‖ → G x = 0)
    (fun G _ ↦ ∫ y, G y) ?_ ?_ (fun G _ ↦ contDiff_const) ?_ a b ρ F hF hρ ?_
  · refine ⟨key.1.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ ⟨ht, mem_univ (0 : R2)⟩),
      fun j t ht ↦ ?_⟩
    exact key.2 j t ht 0
  · intro G H c d hG hH
    refine ⟨(hG.1.const_smul c).add (hH.1.const_smul d), fun x hx ↦ ?_⟩
    simp [Pi.add_apply, Pi.smul_apply, hG.2 x hx, hH.2 x hx]
  · intro G H c d hG hH
    have hiG : Integrable G := hG.1.continuous.integrable_of_hasCompactSupport (hcs G hG.2)
    have hiH : Integrable H := hH.1.continuous.integrable_of_hasCompactSupport (hcs H hH.2)
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add (hiG.const_mul c) (hiH.const_mul d), integral_const_mul, integral_const_mul]
  · intro k
    have hvol : volume (Metric.closedBall (0 : R2) (|ρ| + 1)) < ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top
    refine ⟨(volume (Metric.closedBall (0 : R2) (|ρ| + 1))).toNNReal, fun G hG ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hvol.ne]
    exact integral_iteratedDerivWithin_comm_aux_int ρ G hG.2 k
  · intro j t ht
    obtain ⟨h1, h2⟩ := paramLinearOp_contDiffOn_aux_Fj a b ρ hab F hF hρ j
    exact ⟨paramLinearOp_contDiffOn_aux_slice a b (fun t y ↦
        iteratedDerivWithin j (fun s ↦ F s y) (Icc a b) t) h1 t ht,
      h2 t ht⟩

end BoussinesqBlowup.Kit
