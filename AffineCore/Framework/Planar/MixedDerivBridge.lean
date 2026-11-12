/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
import BoussinesqBlowup.Kit.MixedBounds
public import AffineCore.Design.Statement.Planar
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Mixed derivatives and the space-time norm

Bridges between the mixed partial derivatives `mixedPartial a w g` of
`AffineCore.Design.Statement.Planar` (`a` time derivatives and a word `w` of spatial ones) and the
derivatives of `g` as a function of `(t, x)`. Iterated time derivatives are derivatives within
`[0, ∞)`, and they do not depend on the interval used near a point. Time and space derivatives
commute for jointly smooth functions. Each mixed partial is bounded by the space-time norm
`cnormST`, and finite `cnormST` norms of all orders bound the joint derivatives
(`mixedBridge_bounded_iteratedFDerivWithin`).
-/

public section

noncomputable section
open Real Set Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Planar.MixedDerivBridge

open BoussinesqBlowup PDE

/-- Iterated `pdt` is the iterated time derivative within `[0, ∞)`. -/
theorem mixedBridge_iterate_pdt (h : ℝ → R2 → ℝ) :
    ∀ (j : ℕ) (t : ℝ) (x : R2), (pdt^[j]) h t x =
      iteratedDerivWithin j (fun τ ↦ h τ x) (Ici 0) t := by
  intro j
  induction j with
  | zero => intro t x; simp
  | succ j ih =>
    intro t x
    rw [Function.iterate_succ_apply', iteratedDerivWithin_succ]
    change derivWithin (fun τ ↦ (pdt^[j]) h τ x) (Ici 0) t = _
    congr 1
    funext τ
    exact ih τ x

/-- Time and space derivatives commute for functions smooth on `[a, b] × R2`. -/
private theorem mixedBridge_comm_time_space (a b : ℝ) (hab : a < b) (g : ℝ → R2 → ℝ)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ univ)) (w : List (Fin 2)) :
    ∀ (j : ℕ), ∀ t ∈ Icc a b, ∀ x : R2,
      iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin j (fun s ↦ g s y) (Icc a b) t) x =
        iteratedDerivWithin j (fun s ↦ iteratedPartialDeriv w (g s) x) (Icc a b) t := by
  intro j
  induction j with
  | zero => intro t _ x; simp only [iteratedDerivWithin_zero]
  | succ j ih =>
    intro t ht x
    have hH := Kit.contDiffOn_iteratedDerivWithin_slice_fst a b hab (fun z ↦ g z.1 z.2) hg j
    have e1 : (fun y ↦ iteratedDerivWithin (j + 1) (fun s ↦ g s y) (Icc a b) t)
        = fun y ↦ derivWithin (fun s ↦ iteratedDerivWithin j (fun s ↦ g s y) (Icc a b) s)
          (Icc a b) t := by
      funext y; rw [iteratedDerivWithin_succ]
    rw [e1, Kit.iteratedFDerivWithin_eq_zero_of_flat_aux_comm a b hab w
      (fun p ↦ iteratedDerivWithin j (fun s ↦ g s p.2) (Icc a b) p.1) hH t ht x,
      iteratedDerivWithin_succ]
    exact derivWithin_congr (fun s hs ↦ ih s hs x) (ih t ht x)

/-- Each mixed partial of order at most `k` is bounded by the space-time `C^k` norm. -/
theorem mixedBridge_nnnorm_mixedPartial_le_cnormST (S : Set ℝ) (k a : ℕ) (w : List (Fin 2))
    (hk : a + w.length ≤ k)
    (g : ℝ → R2 → ℝ) (t : ℝ) (ht : t ∈ S) (x : R2) :
    (‖mixedPartial a w g t x‖₊ : ℝ≥0∞) ≤ cnormST S k g := by
  unfold cnormST
  exact le_iSup_of_le a (le_iSup_of_le w (le_iSup_of_le hk (le_iSup_of_le t (le_iSup_of_le ht
    (le_iSup (fun y ↦ (‖mixedPartial a w g t y‖₊ : ℝ≥0∞)) x)))))

/-- Joint derivative bound from the space-time norms: if `cnormST k g ≤ B_k` for all `k`, then the
`n`-th joint derivative is at most `3^n (n + 1) |B_n|`. -/
private theorem mixedBridge_norm_iteratedFDerivWithin_le (T : ℝ) (hT : 0 < T) (g : ℝ → R2 → ℝ)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Ico 0 T ×ˢ univ))
    (B : ℕ → ℝ) (hB : ∀ k : ℕ, cnormST (Ico 0 T) k g ≤ ENNReal.ofReal (B k)) (n : ℕ) :
    ∀ z ∈ Ico 0 T ×ˢ (univ : Set R2),
      ‖iteratedFDerivWithin ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (Ico 0 T ×ˢ univ) z‖
        ≤ 3 ^ n * ((n + 1) * |B n|) := by
  intro z hz
  have hz0 : 0 ≤ z.1 := hz.1.1
  have hzT : z.1 < T := hz.1.2
  set τ : ℝ := (z.1 + T) / 2 with hτdef
  have hτ0 : 0 < τ := by rw [hτdef]; linarith
  have hzτ : z.1 < τ := by rw [hτdef]; linarith
  have hτT : τ < T := by rw [hτdef]; linarith
  set T₂ : ℝ := (τ + T) / 2 with hT2def
  have hτT2 : τ < T₂ := by rw [hT2def]; linarith
  have hT2T : T₂ < T := by rw [hT2def]; linarith
  have hgτ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc 0 τ ×ˢ univ) :=
    hg.mono (prod_mono (Icc_subset_Ico_right hτT) subset_rfl)
  have hgT2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc 0 T₂ ×ˢ univ) :=
    hg.mono (prod_mono (Icc_subset_Ico_right hT2T) subset_rfl)
  have hM : ∀ (j k : ℕ), ∀ t ∈ Icc 0 τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j (fun s ↦ g s x) (Icc 0 τ) t)
        ≤ ENNReal.ofReal (B (j + k)) := by
    intro j k t ht
    have htS : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 hτT⟩
    unfold Analysis.cnorm
    refine iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun x ↦ ?_
    have hslice : ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (g s) x) (Icc 0 T₂) :=
      (Kit.iterPartial_slice_contDiffOn g 0 T₂ hgT2 w).1.comp
        (contDiffOn_id.prodMk contDiffOn_const)
        (fun s hs ↦ ⟨hs, mem_univ x⟩)
    have e : iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin j (fun s ↦ g s y) (Icc 0 τ) t) x
        = mixedPartial j w g t x := by
      rw [mixedBridge_comm_time_space 0 τ hτ0 g hgτ w j t ht x,
        Analysis.iteratedDerivWithin_Icc_eq_Ici_of_lt _ τ T₂ hτ0 hτT2 hslice j t ht, mixedPartial,
          mixedBridge_iterate_pdt]
    rw [e]
    exact (mixedBridge_nnnorm_mixedPartial_le_cnormST (Ico 0 T) (j + k) j w
        (by omega) g t htS x).trans (hB (j + k))
  rw [BoussinesqBlowup.Kit.iteratedFDerivWithin_slab_congr T τ hτT _ n z hzτ]
  have h := Kit.norm_iteratedFDerivWithin_le_of_mixed 0 τ hτ0 g hgτ (fun j k ↦ B (j + k)) hM n z
    ⟨⟨hz0, hzτ.le⟩, mem_univ _⟩
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [Finset.sum_congr rfl (fun j hj ↦ by
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- Finite space-time norms of all orders bound every joint derivative on `[0, T) × R2`. -/
theorem mixedBridge_bounded_iteratedFDerivWithin (T : ℝ) (hT : 0 < T) (g : ℝ → R2 → ℝ)
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Ico 0 T ×ˢ univ))
    (hfin : ∀ k : ℕ, cnormST (Ico 0 T) k g < ⊤) (n : ℕ) :
    ∃ M : ℝ, ∀ z ∈ Ico 0 T ×ˢ (univ : Set R2),
      ‖iteratedFDerivWithin ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (Ico 0 T ×ˢ univ) z‖ ≤ M :=
  ⟨_, mixedBridge_norm_iteratedFDerivWithin_le T hT g hg (fun k ↦ (cnormST (Ico 0 T) k g).toReal)
    (fun k ↦ by rw [ENNReal.ofReal_toReal (hfin k).ne]) n⟩

end AffineCore.Planar.MixedDerivBridge
