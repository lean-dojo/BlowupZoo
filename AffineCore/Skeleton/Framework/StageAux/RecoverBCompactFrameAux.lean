/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.FrameAlongRun

import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactItems
public import AffineCore.Skeleton.Framework.StageAux.RecoverBLeaves
import AffineCore.Framework.ODE.Along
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
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Flow map norms during the blend

We bound the norms of the flow maps along a blend run. The control of the blend is continuous along
the run (`rbc_f_continuousOn_control`), and a flow map driven by a strain whose shear parts are
bounded by `B k` grows at most linearly in time with the stated factors of the covector length ratio
`ζhi / ζlo` (`rbc_frame_item`). `rbc_frame_item_cap` turns this into a fixed cap.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore.Skeleton.StageAux.RecoverBCompactFrameAux

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric

/-- Along a solution with nonzero covectors and an upward covector of layer `i`, the feedback rate
of layer `i` is continuous in time. -/
private theorem rbc_f_continuousOn_feedbackIdx {m : ℕ} {eta : ℝ → ℝ} (heta : Continuous eta)
    {P : Planting m} {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ}
    {x : ℝ → StageState m} (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x)
    (i : Fin m) (h2 : ∀ s ∈ Icc a b, 0 < Readings.zeta P (x s) i 1)
    (hz : ∀ s ∈ Icc a b, ∀ k : Fin m, Readings.zeta P (x s) k ≠ 0) :
    ContinuousOn (fun s ↦ Readings.feedbackIdx eta P s (x s) i) (Icc a b) := by
  unfold Readings.feedbackIdx
  have hζi : ContinuousOn (fun s ↦ Readings.zeta P (x s) i) (Icc a b) :=
    Along.continuousOn_zeta hx i
      (fun s hs ↦ Readings.det_ne_zero_of_zeta_ne_zero P (x s) i (hz s hs i))
  have hζi1 : ContinuousOn (fun s ↦ Readings.zeta P (x s) i 1) (Icc a b) :=
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous).comp_continuousOn hζi
  refine ContinuousOn.div ?_ hζi1 (fun s hs ↦ (h2 s hs).ne')
  refine (continuousOn_finsetSum _ fun k _ ↦ ?_).neg
  split_ifs with hk
  · have hramp : Continuous (fun s ↦ Readings.ramp eta P s k) := by
      unfold Readings.ramp
      exact heta.comp (continuous_const.mul (continuous_id.sub continuous_const))
    have he := Along.continuousOn_ehat hx k (fun s hs ↦ hz s hs k)
    have he0 := Along.continuousOn_ehat_coord hx k (fun s hs ↦ hz s hs k) 0
    have hinner : ContinuousOn
        (fun s ↦ inner ℝ (Mat2.perp (Readings.ehat P (x s) k)) (Readings.zeta P (x s) i))
        (Icc a b) :=
      (FrameAlongRun.continuous_perp.comp_continuousOn he).inner hζi
    exact ((hramp.continuousOn.mul (Along.continuousOn_Omega hx k)).mul he0).mul hinner
  · exact continuousOn_const

/-- Covectors with positive second coordinate are nonzero. -/
private theorem zeta_ne_zero_of_pos {m : ℕ} {P : Planting m} {a b : ℝ} {x : ℝ → StageState m}
    (h2 : ∀ s ∈ Icc a b, ∀ k : Fin m, 0 < Readings.zeta P (x s) k 1) :
    ∀ s ∈ Icc a b, ∀ k : Fin m, Readings.zeta P (x s) k ≠ 0 :=
  fun s hs k h ↦ absurd (h2 s hs k) (by rw [h]; exact lt_irrefl _)

/-- Along a solution whose covectors have positive second coordinate, the blend control without
kick is continuous in time. -/
theorem rbc_f_continuousOn_control {pd : ProtocolData} {j : ℕ} (heta : Continuous pd.pr.eta)
    {a b : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th) a b x)
    (h2 : ∀ s ∈ Icc a b, ∀ i : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x s) i 1) :
    ContinuousOn (fun s ↦ StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
      ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) s (x s)) (Icc a b) := by
  have hz := zeta_ne_zero_of_pos h2
  have hx' := hx
  rw [RecoverBLeaves.preField_eq_fieldWith] at hx'
  have hfeed : ∀ n : ℕ, ContinuousOn
      (fun s ↦ Readings.feedback pd.pr.eta (setupAt pd j).P s (x s) n) (Icc a b) := by
    intro n
    unfold Readings.feedback
    split_ifs with hn
    · exact rbc_f_continuousOn_feedbackIdx heta hx' _ (fun s hs ↦ h2 s hs _) hz
    · exact continuousOn_const
  have hZ : ∀ s, StageField.Zdot pd.pr (setupAt pd j).clock
      ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) s = 0 := by
    intro s
    have h : StageField.Zsteer pd.pr (setupAt pd j).clock
        ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) = fun _ ↦ 0 := by
      funext s'; simp [StageField.Zsteer, StageSetup.frozenWith]
    unfold StageField.Zdot; rw [h, deriv_const]
  have hω : Continuous (fun s ↦ StageField.omega1 pd.pr (setupAt pd j).clock
      ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) s) := by
    unfold StageField.omega1
    exact continuous_const.sub
      (heta.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  unfold StageField.control
  simp only [hZ, zero_div, sub_zero]
  exact (hfeed _).add (hω.continuousOn.mul ((hfeed _).sub (hfeed _)))

/-- Along a solution with the shear bounds `B k` and covector lengths in `[ζlo, ζhi]`, the flow map
of layer `i` grows at most like its initial norm times
`(ζhi/ζlo)(1 + 2 (ζhi/ζlo)^2 (Σ B / 2)(t - a)) + ζhi/ζlo`. -/
theorem rbc_frame_item {pd : ProtocolData} {j : ℕ} (heta : Continuous pd.pr.eta)
    (heta01 : ∀ y : ℝ, 0 ≤ pd.pr.eta y ∧ pd.pr.eta y ≤ 1) {a b : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th) a b x)
    (i : Fin (j + 1)) (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) = 1)
    (h2 : ∀ s ∈ Icc a b, ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x s) k 1)
    {ζlo ζhi : ℝ} (hζlo : 0 < ζlo)
    (hζ : ∀ s ∈ Icc a b, ζlo ≤ ‖Readings.zeta (setupAt pd j).P (x s) i‖ ∧
      ‖Readings.zeta (setupAt pd j).P (x s) i‖ ≤ ζhi)
    (B : Fin (j + 1) → ℝ)
    (hB : ∀ s ∈ Icc a b, ∀ k : Fin (j + 1), k.val + 1 < i.val + 1 → |(x s).Omega k| ≤ B k)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖(x t).M i‖ ≤ ‖(x a).M i‖ *
      ((ζhi / ζlo) * (1 + 2 * (ζhi / ζlo) ^ 2 *
        (((2 : ℝ)⁻¹ * ∑ k : Fin (j + 1), if k.val + 1 < i.val + 1 then B k else 0) * (t - a))) +
        ζhi / ζlo) := by
  have hu := rbc_f_continuousOn_control heta hx h2
  have hx' := hx
  rw [RecoverBLeaves.preField_eq_fieldWith] at hx'
  have hD := FrameAlongRun.continuousOn_Dbelow_along heta hx' (i.val + 1) hu
    (fun k _ s hs ↦ zeta_ne_zero_of_pos h2 s hs k)
  exact RecoverSCompactItems.frame_factor_segment heta heta01 hx' i hdet hD hζlo hζ B hB ht

/-- If that growth bound over the whole length stays below `cap`, the flow map norm stays below
`cap`. -/
theorem rbc_frame_item_cap {pd : ProtocolData} {j : ℕ} (heta : Continuous pd.pr.eta)
    (heta01 : ∀ y : ℝ, 0 ≤ pd.pr.eta y ∧ pd.pr.eta y ≤ 1) {a b : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th) a b x)
    (i : Fin (j + 1)) (hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) = 1)
    (h2 : ∀ s ∈ Icc a b, ∀ k : Fin (j + 1), 0 < Readings.zeta (setupAt pd j).P (x s) k 1)
    {ζlo ζhi : ℝ} (hζlo : 0 < ζlo)
    (hζ : ∀ s ∈ Icc a b, ζlo ≤ ‖Readings.zeta (setupAt pd j).P (x s) i‖ ∧
      ‖Readings.zeta (setupAt pd j).P (x s) i‖ ≤ ζhi)
    (B : Fin (j + 1) → ℝ)
    (hB : ∀ s ∈ Icc a b, ∀ k : Fin (j + 1), k.val + 1 < i.val + 1 → |(x s).Omega k| ≤ B k)
    {R₀ len cap : ℝ} (h0 : ‖(x a).M i‖ ≤ R₀) (hwin : ∀ t ∈ Icc a b, t - a ≤ len)
    (hbud : R₀ * ((ζhi / ζlo) * (1 + 2 * (ζhi / ζlo) ^ 2 *
        (((2 : ℝ)⁻¹ * ∑ k : Fin (j + 1), if k.val + 1 < i.val + 1 then B k else 0) * len)) +
        ζhi / ζlo) ≤ cap) :
    ∀ t ∈ Icc a b, ‖(x t).M i‖ ≤ cap := by
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hq : 0 ≤ ζhi / ζlo := div_nonneg (hζlo.le.trans ((hζ a ha).1.trans (hζ a ha).2)) hζlo.le
  have hS : 0 ≤ (2 : ℝ)⁻¹ * ∑ k : Fin (j + 1), if k.val + 1 < i.val + 1 then B k else 0 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
    split_ifs with hk
    · exact (abs_nonneg _).trans (hB a ha k hk)
    · exact le_rfl
  have hfac : (ζhi / ζlo) * (1 + 2 * (ζhi / ζlo) ^ 2 *
        (((2 : ℝ)⁻¹ * ∑ k : Fin (j + 1), if k.val + 1 < i.val + 1 then B k else 0) * (t - a))) +
        ζhi / ζlo ≤
      (ζhi / ζlo) * (1 + 2 * (ζhi / ζlo) ^ 2 *
        (((2 : ℝ)⁻¹ * ∑ k : Fin (j + 1), if k.val + 1 < i.val + 1 then B k else 0) * len)) +
        ζhi / ζlo := by
    have h1 := mul_le_mul_of_nonneg_left (hwin t ht) hS
    have h2 : 0 ≤ 2 * (ζhi / ζlo) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2, hq]
  have hta : 0 ≤ t - a := by linarith [ht.1]
  have hfac0 : 0 ≤ (ζhi / ζlo) * (1 + 2 * (ζhi / ζlo) ^ 2 *
        (((2 : ℝ)⁻¹ * ∑ k : Fin (j + 1), if k.val + 1 < i.val + 1 then B k else 0) * (t - a))) +
        ζhi / ζlo := by positivity
  refine (rbc_frame_item heta heta01 hx i hdet h2 hζlo hζ B hB ht).trans (le_trans ?_ hbud)
  exact mul_le_mul h0 hfac hfac0 ((norm_nonneg _).trans h0)

end AffineCore.Skeleton.StageAux.RecoverBCompactFrameAux
