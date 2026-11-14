/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
import BoussinesqBlowup.Hypotheses
import BoussinesqBlowup.CurlInversion.Basic
public import AffineCore.Design.Statement.Planar
import AffineCore.Framework.Planar.MixedDerivBridge
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Finite space-time norms

Criteria for a finite space-time `C^k` norm `cnormST S k g`: uniform bounds on all mixed partials of
order at most `k`, a smooth compactly supported function of space alone, or a function of time alone
with bounded derivatives on `[0, T)`.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Planar.SlabNorms

open BoussinesqBlowup AffineCore.Planar.MixedDerivBridge PDE

/-- Uniform bounds on the mixed partials of order at most `k` give a finite `C^k` norm. -/
theorem slabNorms_cnormST_lt_top_of_bounds {S : Set ℝ} {k : ℕ} {g : ℝ → R2 → ℝ}
    (h : ∀ (a : ℕ) (w : List (Fin 2)), a + w.length ≤ k →
      ∃ B : ℝ, ∀ t ∈ S, ∀ x : R2, ‖mixedPartial a w g t x‖ ≤ B) :
    cnormST S k g < ⊤ := by
  classical
  have hfin : {w : List (Fin 2) | w.length ≤ k}.Finite := List.finite_length_le (Fin 2) k
  let bd : ℕ → List (Fin 2) → ℝ := fun a w ↦
    if hw : a + w.length ≤ k then Classical.choose (h a w hw) else 0
  have hbd : ∀ (a : ℕ) (w : List (Fin 2)) (_ : a + w.length ≤ k), ∀ t ∈ S, ∀ x : R2,
      ‖mixedPartial a w g t x‖ ≤ bd a w := by
    intro a w hw t ht x
    simp only [bd, dite_eq_left hw]
    exact Classical.choose_spec (h a w hw) t ht x
  refine lt_of_le_of_lt (b := ∑ a ∈ Finset.range (k + 1), ∑ w ∈ hfin.toFinset,
      ENNReal.ofReal (bd a w))
    ?_ ?_
  · unfold cnormST
    refine iSup_le fun a ↦ iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun t ↦ iSup_le fun ht ↦
      iSup_le fun x ↦ ?_
    have ha : a ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hwm : w ∈ hfin.toFinset := hfin.mem_toFinset.mpr (by change w.length ≤ k; omega)
    calc (‖mixedPartial a w g t x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (bd a w) := by
          rw [← enorm_eq_nnnorm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hbd a w hw t ht x)
      _ ≤ ∑ w' ∈ hfin.toFinset, ENNReal.ofReal (bd a w') :=
          Finset.single_le_sum (f := fun w' ↦ ENNReal.ofReal (bd a w')) (fun _ _ ↦ zero_le) hwm
      _ ≤ ∑ a' ∈ Finset.range (k + 1), ∑ w' ∈ hfin.toFinset, ENNReal.ofReal (bd a' w') :=
          Finset.single_le_sum (f := fun a' ↦ ∑ w' ∈ hfin.toFinset, ENNReal.ofReal (bd a' w'))
            (fun _ _ ↦ zero_le) ha
  · exact ENNReal.sum_lt_top.mpr fun a _ ↦ ENNReal.sum_lt_top.mpr fun w _ ↦ ENNReal.ofReal_lt_top

/-- Time derivatives of a function of space alone vanish. -/
private theorem slabNorms_iterate_pdt_const_time (G : R2 → ℝ) :
    ∀ (a : ℕ) (t : ℝ) (x : R2), (pdt^[a + 1]) (fun (_ : ℝ) (y : R2) ↦ G y) t x = 0 := by
  have h0 : ∀ (b : ℕ) (t : ℝ) (x : R2), (pdt^[b]) (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) t x = 0 := by
    intro b
    induction b with
    | zero => intro t x; rfl
    | succ b ih =>
      intro t x
      rw [Function.iterate_succ_apply']
      change derivWithin (fun τ ↦ (pdt^[b]) (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) τ x) (Ici 0) t = 0
      rw [show (fun τ ↦ (pdt^[b]) (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) τ x) = fun _ ↦ (0 : ℝ) from
        funext fun τ ↦ ih τ x]
      simp
  have h1 : pdt (fun (_ : ℝ) (y : R2) ↦ G y) = fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ) := by
    funext t x
    change derivWithin (fun _ : ℝ ↦ G x) (Ici 0) t = 0
    simp
  intro a t x
  rw [Function.iterate_succ_apply, h1]
  exact h0 a t x

/-- A smooth compactly supported function of space alone has finite space-time norms. -/
theorem slabNorms_cnormST_lt_top_of_space {S : Set ℝ} {g : R2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (k : ℕ) : cnormST S k (fun (_ : ℝ) (x : R2) ↦ g x) < ⊤ := by
  obtain ⟨K, -, hK⟩ := CurlInversion.exists_bound_iteratedPartialDeriv hg hc k
  refine slabNorms_cnormST_lt_top_of_bounds fun a w hw ↦ ⟨K, fun t _ x ↦ ?_⟩
  cases a with
  | zero =>
    change ‖iteratedPartialDeriv w g x‖ ≤ K
    rw [Real.norm_eq_abs]
    exact hK w (by omega) x
  | succ b =>
    change ‖(pdt^[b + 1]) (fun (_ : ℝ) (y : R2) ↦ iteratedPartialDeriv w g y) t x‖ ≤ K
    rw [slabNorms_iterate_pdt_const_time (iteratedPartialDeriv w g) b t x, norm_zero]
    exact (abs_nonneg _).trans (hK [] (by simp) 0)

/-- Iterated derivatives within `[0, T)` and `[0, ∞)` agree at `t < T`. -/
private theorem slabNorms_iteratedDerivWithin_Ico_eq_Ici (f : ℝ → ℝ) (T t : ℝ) (ht : t < T)
    (j : ℕ) :
    iteratedDerivWithin j f (Ico 0 T) t = iteratedDerivWithin j f (Ici 0) t := by
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set]
  filter_upwards [Iio_mem_nhds ht] with s hs
  apply propext
  show s ∈ Ico 0 T ↔ s ∈ Ici 0
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hs⟩⟩

/-- A function of time alone with bounded derivatives on `[0, T)` has finite space-time norms. -/
theorem slabNorms_cnormST_lt_top_of_time {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hb : ∀ n : ℕ, ∃ M : ℝ, ∀ t ∈ Ico 0 T, ‖iteratedDerivWithin n f (Ico 0 T) t‖ ≤ M) (k : ℕ) :
    cnormST (Ico 0 T) k (fun (t : ℝ) (_ : R2) ↦ f t) < ⊤ := by
  have _ := hT
  refine slabNorms_cnormST_lt_top_of_bounds fun a w hw ↦ ?_
  by_cases hw0 : w = []
  · subst hw0
    obtain ⟨M, hM⟩ := hb a
    refine ⟨M, fun t ht x ↦ ?_⟩
    change ‖(pdt^[a]) (fun (τ : ℝ) (y : R2) ↦
        iteratedPartialDeriv [] (fun (_ : R2) ↦ f τ) y) t x‖ ≤ M
    have e : (fun (τ : ℝ) (y : R2) ↦ iteratedPartialDeriv [] (fun (_ : R2) ↦ f τ) y) =
        fun τ _ ↦ f τ := rfl
    rw [e, mixedBridge_iterate_pdt (fun τ _ ↦ f τ) a t x,
      ← slabNorms_iteratedDerivWithin_Ico_eq_Ici f T t ht.2 a]
    exact hM t ht
  · refine ⟨0, fun t _ x ↦ ?_⟩
    change ‖(pdt^[a]) (fun (τ : ℝ) (y : R2) ↦
        iteratedPartialDeriv w (fun (_ : R2) ↦ f τ) y) t x‖ ≤ 0
    have e : (fun (τ : ℝ) (y : R2) ↦ iteratedPartialDeriv w (fun (_ : R2) ↦ f τ) y) =
        fun _ _ ↦ (0 : ℝ) := by
      funext τ y
      rw [Analysis.iterPartial_const (f τ) w hw0]
    rw [e]
    cases a with
    | zero => simp
    | succ b =>
      rw [slabNorms_iterate_pdt_const_time (fun _ ↦ (0 : ℝ)) b t x, norm_zero]

end AffineCore.Planar.SlabNorms
