/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.ReadoutDict
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
# Angles between layers on the stage state

Works on the stage state, with the tilt chart `tiltChart`, the angle of each unit covector from the
vertical. `thetaIdx k i` is the angle from layer `k` to layer `i`, a sum of the relative tilts
`relTilt` of the layers between them, and for upward covectors the inner products of the unit
covectors are `cos thetaIdx` and `-sin thetaIdx`. These give the bounds on the strain sums
`SigmaIdx` and on the rotation sums used for the old strain in Lemma 4.13, and `zeta2_pos_persist`
keeps a covector pointing upward along a path whose tilt stays below `π/2`.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore.Skeleton.StageAux.OldStrainState

open BoxesGrowth

/-- The angle from layer `k` to layer `i` in the tilt chart. -/
@[expose] def thetaIdx {m : ℕ} (P : Planting m) (x : StageState m) (k i : Fin m) : ℝ :=
  tiltChart P x i - tiltChart P x k

/-- The angle from a layer to itself is `0`. -/
private theorem thetaIdx_self {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) :
    thetaIdx P x i i = 0 := sub_self _

/-- Angles between layers add: `thetaIdx k l + thetaIdx l i = thetaIdx k i`. -/
theorem thetaIdx_add {m : ℕ} (P : Planting m) (x : StageState m) (k l i : Fin m) :
    thetaIdx P x k l + thetaIdx P x l i = thetaIdx P x k i := by cas

/-- The angle from `i` to `k` is minus the angle from `k` to `i`. -/
theorem thetaIdx_antisymm {m : ℕ} (P : Planting m) (x : StageState m) (k i : Fin m) :
    thetaIdx P x i k = -thetaIdx P x k i := by cas

/-- The relative tilt of layer `l > 0` is the angle from layer `l - 1` to layer `l`. -/
theorem relTilt_eq_thetaIdx {m : ℕ} (P : Planting m) (x : StageState m) (l : Fin m)
    (hl : 0 < l.val) :
    relTilt P x l = thetaIdx P x ⟨l.val - 1, by omega⟩ l := by
  unfold relTilt thetaIdx
  rw [dite_eq_right (by omega)]

/-- For `k ≤ i`, the angle from `k` to `i` is the sum of the relative tilts of the layers in
`(k, i]`. -/
private theorem thetaIdx_eq_sum_relTilt {m : ℕ} (P : Planting m) (x : StageState m) (k i : Fin m)
    (hki : k ≤ i) :
    thetaIdx P x k i = ∑ l : Fin m, if k < l ∧ l ≤ i then relTilt P x l else 0 := by
  obtain ⟨kv, hk⟩ := k
  obtain ⟨iv, hi⟩ := i
  simp only [Fin.le_def] at hki
  induction iv, hki using Nat.le_induction with
  | base =>
    rw [thetaIdx_self]
    symm
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
  | succ n hkn ih =>
    have hn : n < m := by omega
    have hrel : relTilt P x ⟨n + 1, hi⟩ = thetaIdx P x ⟨n, hn⟩ ⟨n + 1, hi⟩ :=
      relTilt_eq_thetaIdx P x ⟨n + 1, hi⟩ (Nat.succ_pos n)
    rw [← thetaIdx_add P x ⟨kv, hk⟩ ⟨n, hn⟩ ⟨n + 1, hi⟩, ih hn, ← hrel]
    have hsplit :
        (fun l : Fin m ↦ if (⟨kv, hk⟩ : Fin m) < l ∧ l ≤ ⟨n + 1, hi⟩ then relTilt P x l else 0) =
        fun l ↦ (if (⟨kv, hk⟩ : Fin m) < l ∧ l ≤ ⟨n, hn⟩ then relTilt P x l else 0) +
          (if l = ⟨n + 1, hi⟩ then relTilt P x l else 0) := by grind
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

/-- If every relative tilt in `(k, i]` lies in its window `[lo l, hi l]`, the angle from `k` to `i`
lies between the sums of the windows. -/
theorem thetaIdx_window {m : ℕ} (P : Planting m) (x : StageState m) (k i : Fin m) (hki : k ≤ i)
    {lo hi : Fin m → ℝ}
    (hwin : ∀ l : Fin m, k < l → l ≤ i → lo l ≤ relTilt P x l ∧ relTilt P x l ≤ hi l) :
    (∑ l : Fin m, if k < l ∧ l ≤ i then lo l else 0) ≤ thetaIdx P x k i ∧
      thetaIdx P x k i ≤ ∑ l : Fin m, if k < l ∧ l ≤ i then hi l else 0 := by
  rw [thetaIdx_eq_sum_relTilt P x k i hki]
  constructor <;> refine Finset.sum_le_sum fun l _ ↦ ?_ <;> by_cases h : k < l ∧ l ≤ i
  · rw [ite_eq_left h, ite_eq_left h]; exact (hwin l h.1 h.2).1
  · rw [ite_eq_right h, ite_eq_right h]
  · rw [ite_eq_left h, ite_eq_left h]; exact (hwin l h.1 h.2).2
  · rw [ite_eq_right h, ite_eq_right h]

/-- If the relative tilts in `(k, i]` lie in `[0, hi l]`, the angle from `k` to `i` is nonnegative
and at most the sum of the `hi l`. -/
theorem abs_thetaIdx_le {m : ℕ} (P : Planting m) (x : StageState m) (k i : Fin m) (hki : k ≤ i)
    {hi : Fin m → ℝ}
    (hwin : ∀ l : Fin m, k < l → l ≤ i → 0 ≤ relTilt P x l ∧ relTilt P x l ≤ hi l) :
    0 ≤ thetaIdx P x k i ∧ |thetaIdx P x k i| ≤ ∑ l : Fin m, if k < l ∧ l ≤ i then hi l else 0 := by
  obtain ⟨h1, h2⟩ := thetaIdx_window P x k i hki (lo := fun _ ↦ 0) hwin
  have h0 : (0 : ℝ) ≤ thetaIdx P x k i := by
    refine le_trans ?_ h1
    exact Finset.sum_nonneg fun l _ ↦ by split_ifs <;> exact le_rfl
  exact ⟨h0, by rw [abs_of_nonneg h0]; exact h2⟩

/-- An upward unit covector is `unitAt` of its tilt. -/
theorem ehat_eq_unitAt_tiltChart {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m)
    (h2 : 0 < Readings.zeta P x i 1) :
    Readings.ehat P x i = Mat2.unitAt (tiltChart P x i) := by
  unfold tiltChart Readings.ehat
  exact (ReadoutDict.unitAt_arcsin_unitVec h2).symm

/-- For upward covectors, the inner product of two unit covectors is the cosine of the angle between
them. -/
theorem inner_ehat_ehat {m : ℕ} (P : Planting m) (x : StageState m) (k i : Fin m)
    (hk : 0 < Readings.zeta P x k 1) (hi : 0 < Readings.zeta P x i 1) :
    inner ℝ (Readings.ehat P x k) (Readings.ehat P x i) = Real.cos (thetaIdx P x k i) := by
  rw [ehat_eq_unitAt_tiltChart P x k hk, ehat_eq_unitAt_tiltChart P x i hi,
    ReadoutAlong.inner_unitAt_unitAt_eq_cos, ← Real.cos_neg]
  unfold thetaIdx
  ring_nf

/-- For upward covectors, `⟨perp ehat k, ehat i⟩ = -sin (thetaIdx k i)`. -/
theorem inner_perp_ehat_ehat {m : ℕ} (P : Planting m) (x : StageState m) (k i : Fin m)
    (hk : 0 < Readings.zeta P x k 1) (hi : 0 < Readings.zeta P x i 1) :
    inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i) =
      -Real.sin (thetaIdx P x k i) := by
  rw [ehat_eq_unitAt_tiltChart P x k hk, ehat_eq_unitAt_tiltChart P x i hi,
    ReadoutAlong.inner_perp_unitAt_unitAt_eq_sin, ← Real.sin_neg]
  unfold thetaIdx
  ring_nf

/-- The inner product of two unit covectors is at most `1` in absolute value. -/
theorem abs_inner_ehat_ehat_le_one {m : ℕ} (P : Planting m) (x : StageState m) (k i : Fin m)
    (hk : Readings.zeta P x k ≠ 0) (hi : Readings.zeta P x i ≠ 0) :
    |inner ℝ (Readings.ehat P x k) (Readings.ehat P x i)| ≤ 1 := by
  have h := abs_real_inner_le_norm (Readings.ehat P x k) (Readings.ehat P x i)
  unfold Readings.ehat at h ⊢
  rw [ReadoutDict.norm_unitVec_of_ne_zero hk, ReadoutDict.norm_unitVec_of_ne_zero hi,
    mul_one] at h
  exact h

/-- For upward covectors, `|⟨perp ehat k, ehat i⟩| ≤ |thetaIdx k i|`. -/
theorem abs_inner_perp_ehat_ehat_le {m : ℕ} (P : Planting m) (x : StageState m) (k i : Fin m)
    (hk : 0 < Readings.zeta P x k 1) (hi : 0 < Readings.zeta P x i 1) :
    |inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i)| ≤ |thetaIdx P x k i| := by
  rw [inner_perp_ehat_ehat P x k i hk hi, abs_neg]
  exact Real.abs_sin_le_abs

/-- A sum over the layers below `i` is bounded in absolute value by the sum of termwise bounds. -/
private theorem abs_sum_ite_lt_le {m : ℕ} {i : Fin m} {f g : Fin m → ℝ}
    (h : ∀ k : Fin m, k < i → |f k| ≤ g k) :
    |∑ k : Fin m, if k < i then f k else 0| ≤ ∑ k : Fin m, if k < i then g k else 0 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hk : k < i
  · rw [ite_eq_left hk, ite_eq_left hk]
    exact h k hk
  · rw [ite_eq_right hk, ite_eq_right hk, abs_zero]

/-- `|a b c| ≤ A B C` from `|a| ≤ A`, `|b| ≤ B` and `|c| ≤ C`. -/
private theorem abs_mul_mul_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a * b * c| ≤ A * B * C := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hA) hc (abs_nonneg _)
    (mul_nonneg hA ((abs_nonneg _).trans hb))

/-- The rotation sum of the layers below `i`, ramp times vorticity times `cos θ sin θ`, is bounded
by the sum of the products of the bounds on the ramps, vorticities and angles. -/
theorem abs_rhoSum_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (i : Fin m)
    {Wb B Θ : Fin m → ℝ} (hi : 0 < Readings.zeta P x i 1)
    (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P x k 1)
    (hw : ∀ k : Fin m, k < i → |Readings.ramp eta P t k| ≤ Wb k)
    (hΩ : ∀ k : Fin m, k < i → |x.Omega k| ≤ B k)
    (hθ : ∀ k : Fin m, k < i → |thetaIdx P x k i| ≤ Θ k) :
    |∑ k : Fin m, if k < i then Readings.ramp eta P t k * x.Omega k *
        (inner ℝ (Readings.ehat P x k) (Readings.ehat P x i) *
          inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i)) else 0| ≤
      ∑ k : Fin m, if k < i then Wb k * B k * Θ k else 0 := by
  refine abs_sum_ite_lt_le fun k hk ↦ ?_
  have h1 := abs_inner_ehat_ehat_le_one P x k i
    (fun h ↦ by have := hchart k hk; rw [h] at this; simp at this)
    (fun h ↦ by rw [h] at hi; simp at hi)
  have h2 := abs_inner_perp_ehat_ehat_le P x k i (hchart k hk) hi
  refine abs_mul_mul_le (hw k hk) (hΩ k hk) ?_
  rw [abs_mul]
  exact (mul_le_mul h1 (h2.trans (hθ k hk)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The strain sum below layer `i` is bounded by the sum of ramp bound times vorticity bound times
the squared angle bound. -/
theorem SigmaIdx_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (i : Fin m)
    {Wb B Θ : Fin m → ℝ} (hi : 0 < Readings.zeta P x i 1)
    (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P x k 1)
    (hw : ∀ k : Fin m, k < i → |Readings.ramp eta P t k| ≤ Wb k)
    (hΩ : ∀ k : Fin m, k < i → |x.Omega k| ≤ B k)
    (hθ : ∀ k : Fin m, k < i → |thetaIdx P x k i| ≤ Θ k) :
    |Readings.SigmaIdx eta P t x i| ≤ ∑ k : Fin m, if k < i then Wb k * B k * Θ k ^ 2 else 0 := by
  unfold Readings.SigmaIdx
  refine abs_sum_ite_lt_le fun k hk ↦ ?_
  refine abs_mul_mul_le (hw k hk) (hΩ k hk) ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_inner_perp_ehat_ehat_le P x k i (hchart k hk) hi).trans (hθ k hk)) 2

/-- A nonzero covector whose tilt is below `π/2` in absolute value has nonzero vertical
component. -/
private theorem zeta2_ne_zero_of_abs_tiltChart_lt {m : ℕ} (P : Planting m) (x : StageState m)
    (i : Fin m) (hz : Readings.zeta P x i ≠ 0) (hlt : |tiltChart P x i| < Real.pi / 2) :
    Readings.zeta P x i 1 ≠ 0 := by
  intro h0
  have hn : ‖Readings.zeta P x i‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hnorm : ‖Readings.zeta P x i‖ = |Readings.zeta P x i 0| := by
    have hsq := normSq_coord (Readings.zeta P x i)
    rw [h0] at hsq
    have : ‖Readings.zeta P x i‖ ^ 2 = |Readings.zeta P x i 0| ^ 2 := by rw [hsq, sq_abs]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 this
  have he : Readings.ehat P x i 0 = Readings.zeta P x i 0 / |Readings.zeta P x i 0| := by
    change ((1 / ‖Readings.zeta P x i‖) • Readings.zeta P x i) 0 = _
    rw [PiLp.smul_apply, smul_eq_mul, hnorm]
    ring
  have h0' : Readings.zeta P x i 0 ≠ 0 := by
    rw [hnorm] at hn; exact fun h ↦ hn (by rw [h, abs_zero])
  have habs : |Readings.ehat P x i 0| = 1 := by
    rw [he, abs_div, abs_abs, div_self (abs_ne_zero.2 h0')]
  unfold tiltChart at hlt
  rcases (abs_eq (zero_le_one)).1 habs with h1 | h1
  · rw [h1, Real.arcsin_one, abs_of_pos (by positivity)] at hlt
    exact lt_irrefl _ hlt
  · rw [h1, Real.arcsin_neg, Real.arcsin_one, abs_neg, abs_of_pos (by positivity)] at hlt
    exact lt_irrefl _ hlt

/-- A continuous function on `[a, b]` that never vanishes and is positive at `a` is positive
throughout. -/
private theorem pos_of_ne_zero_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hne : ∀ s ∈ Icc a b, f s ≠ 0) (ha : 0 < f a) : ∀ s ∈ Icc a b, 0 < f s := by
  intro s hs
  by_contra hle
  push Not at hle
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
  have hivt := intermediate_value_Icc' hs.1 (hf.mono hsub)
  have h0 : (0 : ℝ) ∈ Icc (f s) (f a) := ⟨hle, ha.le⟩
  obtain ⟨r, hr, hr0⟩ := hivt h0
  exact hne r (hsub hr) hr0

/-- Along a continuous path with nonzero covector and tilt below `π/2`, a covector that starts
upward stays upward. -/
theorem zeta2_pos_persist {m : ℕ} (P : Planting m) {x : ℝ → StageState m} {a b : ℝ} (i : Fin m)
    (hcont : ContinuousOn (fun s ↦ Readings.zeta P (x s) i 1) (Icc a b))
    (hz : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0)
    (hlt : ∀ s ∈ Icc a b, |tiltChart P (x s) i| < Real.pi / 2)
    (ha : 0 < Readings.zeta P (x a) i 1) : ∀ s ∈ Icc a b, 0 < Readings.zeta P (x s) i 1 :=
  pos_of_ne_zero_of_continuousOn hcont
    (fun s hs ↦ zeta2_ne_zero_of_abs_tiltChart_lt P (x s) i (hz s hs) (hlt s hs)) ha

/-- With nonnegative ramps and vorticities and angles in `[0, π/2]`, minus the rotation sum below
layer `i` is nonnegative. -/
theorem rhoSum_nonneg {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (i : Fin m)
    (hi : 0 < Readings.zeta P x i 1) (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P x k 1)
    (hw : ∀ k : Fin m, k < i → 0 ≤ Readings.ramp eta P t k)
    (hΩ : ∀ k : Fin m, k < i → 0 ≤ x.Omega k)
    (hθ : ∀ k : Fin m, k < i → 0 ≤ thetaIdx P x k i ∧ thetaIdx P x k i ≤ Real.pi / 2) :
    0 ≤ -(∑ k : Fin m, if k < i then Readings.ramp eta P t k * x.Omega k *
        (inner ℝ (Readings.ehat P x k) (Readings.ehat P x i) *
          inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.ehat P x i)) else 0) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  by_cases hk : k < i
  · rw [ite_eq_left hk, inner_ehat_ehat P x k i (hchart k hk) hi,
      inner_perp_ehat_ehat P x k i (hchart k hk) hi]
    have hs : 0 ≤ Real.sin (thetaIdx P x k i) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (hθ k hk).1 ((hθ k hk).2.trans (by linarith [Real.pi_pos]))
    have hc : 0 ≤ Real.cos (thetaIdx P x k i) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hθ k hk).1, Real.pi_pos], (hθ k hk).2⟩
    have := mul_nonneg (mul_nonneg (hw k hk) (hΩ k hk)) (mul_nonneg hc hs)
    nlinarith
  · rw [ite_eq_right hk, neg_zero]

end AffineCore.Skeleton.StageAux.OldStrainState
