/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.Hitting
public import BoussinesqBlowup.ReducedSystem.Prufer
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Windows for hitting times from growth rates

Two-sided bounds on when a positive function reaches a level, given bounds on the derivative of its
logarithm. If `d/dt log P` lies in `[α Γ, β Γ]` and `ℓ = log (c / P a) > 0`, then `P` is strictly
increasing and reaches `c` after a time between `ℓ / (β Γ)` and `ℓ / (α Γ)` (`hitTime_window`,
`hitTime_window_of_fit`).

This is the clock of the growth phase of a stage: the amplitude grows at a rate close to `Γ` and the
log gain `ℓ` fixes how long growth lasts. `AffineCore.Skeleton.Construction.StageAnalysis.TauWindow`
applies it.
-/

public section

noncomputable section

open Set Filter Topology

namespace AffineCore
namespace ODE

/-- Mean value bound: if `P' ≤ hi` on `(a, b)` then `P t - P s ≤ hi (t - s)` for `a ≤ s ≤ t ≤ b`. -/
theorem sub_le_mul_of_deriv_le {P P' : ℝ → ℝ} {a b hi : ℝ} (hP : ContinuousOn P (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt P (P' t) t) (hhi : ∀ t ∈ Ioo a b, P' t ≤ hi)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    P t - P s ≤ hi * (t - s) := by
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hP ?_ ?_ s hs t ht hst
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd x hx).deriv]
    exact hhi x hx

/-- Mean value bound from below: if `lo ≤ P'` on `(a, b)` then `lo (t - s) ≤ P t - P s` for
`a ≤ s ≤ t ≤ b`. -/
theorem mul_le_sub_of_le_deriv {P P' : ℝ → ℝ} {a b lo : ℝ} (hP : ContinuousOn P (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt P (P' t) t) (hlo : ∀ t ∈ Ioo a b, lo ≤ P' t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    lo * (t - s) ≤ P t - P s := by
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hP ?_ ?_ s hs t ht hst
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd x hx).deriv]
    exact hlo x hx

/-- For continuous `P` that reaches `c` somewhere on `[a, b]`, `P` is at least `c` at the hitting
time. -/
private theorem le_apply_hitTime {P : ℝ → ℝ} {c a b : ℝ} (hP : ContinuousOn P (Icc a b))
    (hex : ∃ t ∈ Icc a b, c ≤ P t) : c ≤ P (hitTime P c a b) := by
  set Z : Set ℝ := {t ∈ Icc a b | c ≤ P t} with hZ
  have hT : hitTime P c a b = sInf Z := by rw [hitTime, ite_eq_left hex]
  have hZcl : IsClosed Z := by
    have : Z = Icc a b ∩ P ⁻¹' (Ici c) := by ext s; simp [hZ]
    rw [this]
    exact hP.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨t, ht, hct⟩ := hex
  have hne : Z.Nonempty := ⟨t, ht, hct⟩
  have hbdd : BddBelow Z := ⟨a, fun s hs ↦ hs.1.1⟩
  have hmem : sInf Z ∈ Z := hZcl.csInf_mem hne hbdd
  rw [hT]
  exact hmem.2

/-- With slope at least `lo > 0`, `P` has climbed from `P a ≤ c` to at least `c` by the time
`a + (c - P a) / lo`, provided that time is still in `[a, b]`. -/
private theorem le_apply_of_le_deriv {P P' : ℝ → ℝ} {c a b lo : ℝ} (hlo : 0 < lo)
    (hP : ContinuousOn P (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt P (P' t) t)
    (hlo' : ∀ t ∈ Ioo a b, lo ≤ P' t) (hca : P a ≤ c) (hfit : a + (c - P a) / lo ≤ b) :
    c ≤ P (a + (c - P a) / lo) := by
  have hτ : 0 ≤ (c - P a) / lo := div_nonneg (sub_nonneg.2 hca) hlo.le
  have hat : a ≤ a + (c - P a) / lo := le_add_of_nonneg_right hτ
  have key := mul_le_sub_of_le_deriv hP hd hlo' ⟨le_rfl, hat.trans hfit⟩ ⟨hat, hfit⟩ hat
  have hid : lo * (a + (c - P a) / lo - a) = c - P a := by grind
  linarith

/-- Upper bound on the hitting time from a lower bound `lo > 0` on the slope: the level `c` is
reached by `a + (c - P a) / lo`. -/
private theorem hitTime_le_of_le_deriv {P P' : ℝ → ℝ} {c a b lo : ℝ} (hlo : 0 < lo)
    (hP : ContinuousOn P (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt P (P' t) t)
    (hlo' : ∀ t ∈ Ioo a b, lo ≤ P' t) (hca : P a ≤ c) (hfit : a + (c - P a) / lo ≤ b) :
    hitTime P c a b ≤ a + (c - P a) / lo := by
  have hτ : 0 ≤ (c - P a) / lo := div_nonneg (sub_nonneg.2 hca) hlo.le
  exact hitTime_le_of_le ⟨le_add_of_nonneg_right hτ, hfit⟩
    (le_apply_of_le_deriv hlo hP hd hlo' hca hfit)

/-- Lower bound on the hitting time from an upper bound `hi > 0` on the slope: if `P` reaches `c` on
`[a, b]`, it cannot do so before `a + (c - P a) / hi`. -/
private theorem le_hitTime_of_deriv_le {P P' : ℝ → ℝ} {c a b hi : ℝ} (hhi : 0 < hi) (hab : a ≤ b)
    (hP : ContinuousOn P (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt P (P' t) t)
    (hhi' : ∀ t ∈ Ioo a b, P' t ≤ hi) (hex : ∃ t ∈ Icc a b, c ≤ P t) :
    a + (c - P a) / hi ≤ hitTime P c a b := by
  have hT := hitTime_mem (P := P) (c := c) hab
  have hcT := le_apply_hitTime hP hex
  have key := sub_le_mul_of_deriv_le hP hd hhi' ⟨le_rfl, hab⟩ hT hT.1
  have h1 : (c - P a) / hi ≤ hitTime P c a b - a := by
    rw [div_le_iff₀ hhi]
    linarith
  linarith

/-- For positive `P` and `c > 0`, `log P` reaches `log c` exactly when `P` reaches `c`, so the two
hitting times agree. -/
private theorem hitTime_log {P : ℝ → ℝ} {c a b : ℝ} (hc : 0 < c) (hpos : ∀ t ∈ Icc a b, 0 < P t) :
    hitTime (fun t ↦ Real.log (P t)) (Real.log c) a b = hitTime P c a b := by
  have hiff : ∀ t ∈ Icc a b, (Real.log c ≤ Real.log (P t) ↔ c ≤ P t) := fun t ht ↦
    Real.log_le_log_iff hc (hpos t ht)
  have hset : {t ∈ Icc a b | Real.log c ≤ Real.log (P t)} = {t ∈ Icc a b | c ≤ P t} := by grind
  have hex : (∃ t ∈ Icc a b, Real.log c ≤ Real.log (P t)) ↔ ∃ t ∈ Icc a b, c ≤ P t :=
    ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (hiff t ht).1 h⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht, (hiff t ht).2 h⟩⟩
  by_cases h : ∃ t ∈ Icc a b, c ≤ P t
  · rw [hitTime, ite_eq_left (hex.2 h), hitTime, ite_eq_left h, hset]
  · rw [hitTime_of_not h, hitTime_of_not (fun h' ↦ h (hex.1 h'))]

/-- A positive function whose logarithm is strictly increasing on `s` is itself strictly increasing
on `s`. -/
private theorem strictMonoOn_of_log {P : ℝ → ℝ} {s : Set ℝ} (hpos : ∀ t ∈ s, 0 < P t)
    (h : StrictMonoOn (fun t ↦ Real.log (P t)) s) : StrictMonoOn P s := by
  intro x hx y hy hxy
  exact (Real.log_lt_log_iff (hpos x hx) (hpos y hy)).1 (h hx hy hxy)

/-- Exponential lower bound: if `d/dt log P ≥ lo` on `(a, b)` then `P t ≥ P a exp (lo (t - a))`. -/
theorem mul_exp_le_of_le_deriv_log {P L' : ℝ → ℝ} {a b lo : ℝ} (hP : ContinuousOn P (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < P t)
    (hL : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ Real.log (P s)) (L' t) t)
    (hlo : ∀ t ∈ Ioo a b, lo ≤ L' t) {t : ℝ} (ht : t ∈ Icc a b) :
    P a * Real.exp (lo * (t - a)) ≤ P t := by
  have hLc : ContinuousOn (fun s ↦ Real.log (P s)) (Icc a b) :=
    hP.log (fun s hs ↦ (hpos s hs).ne')
  have key := mul_le_sub_of_le_deriv hLc hL hlo ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have h1 : Real.log (P a) + lo * (t - a) ≤ Real.log (P t) := by linarith
  have h2 := Real.exp_le_exp.2 h1
  rw [Real.exp_add, Real.exp_log (hpos a ⟨le_rfl, ht.1.trans ht.2⟩), Real.exp_log (hpos t ht)] at h2
  exact h2

/-- Exponential upper bound: if `d/dt log P ≤ hi` on `(a, b)` then `P t ≤ P a exp (hi (t - a))`. -/
theorem le_mul_exp_of_deriv_log_le {P L' : ℝ → ℝ} {a b hi : ℝ} (hP : ContinuousOn P (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < P t)
    (hL : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ Real.log (P s)) (L' t) t)
    (hhi : ∀ t ∈ Ioo a b, L' t ≤ hi) {t : ℝ} (ht : t ∈ Icc a b) :
    P t ≤ P a * Real.exp (hi * (t - a)) := by
  have hLc : ContinuousOn (fun s ↦ Real.log (P s)) (Icc a b) :=
    hP.log (fun s hs ↦ (hpos s hs).ne')
  have key := sub_le_mul_of_deriv_le hLc hL hhi ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have h1 : Real.log (P t) ≤ Real.log (P a) + hi * (t - a) := by linarith
  have h2 := Real.exp_le_exp.2 h1
  rw [Real.exp_add, Real.exp_log (hpos a ⟨le_rfl, ht.1.trans ht.2⟩), Real.exp_log (hpos t ht)] at h2
  exact h2

/-- For positive `x` and `c`, `log (c / x) > 0` forces `x < c`. -/
private theorem lt_of_log_div_pos {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : 0 < Real.log (c / x)) :
    x < c := by
  have h2 : 1 < c / x := (Real.log_pos_iff (div_pos hc hx).le).1 h
  rwa [one_lt_div hx] at h2

/-- Hitting window: if `P > 0` is continuous on `[a, b]`, `d/dt log P` lies in `[α Γ, β Γ]`, the log
gap `ℓ = log (c / P a)` is positive and `P b ≥ c`, then the hitting time of `c` lies between
`a + ℓ / (β Γ)` and `a + ℓ / (α Γ)`, and `P` is strictly increasing on `[a, b]`. -/
private theorem hitTime_window (P : ℝ → ℝ) (a b c α β Γ ℓ : ℝ) (hab : a ≤ b) (hα : 0 < α)
    (hΓ : 0 < Γ) (hc : 0 < c) (hP : ContinuousOn P (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < P t)
    (hlog : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt (fun s ↦ Real.log (P s)) d t ∧ α * Γ ≤ d ∧ d ≤ β * Γ)
    (hℓ : Real.log (c / P a) = ℓ) (hℓpos : 0 < ℓ) (hreach : c ≤ P b) :
    hitTime P c a b - a ∈ Icc (ℓ / (β * Γ)) (ℓ / (α * Γ)) ∧ StrictMonoOn P (Icc a b) := by
  classical
  set f : ℝ → ℝ := fun s ↦ Real.log (P s) with hf
  set d : ℝ → ℝ := fun t ↦ if h : t ∈ Ioo a b then (hlog t h).choose else 0 with hd
  have hder : ∀ t ∈ Ioo a b, HasDerivAt f (d t) t ∧ α * Γ ≤ d t ∧ d t ≤ β * Γ := by
    intro t ht
    have h := (hlog t ht).choose_spec
    simp only [hd, dite_eq_left ht]
    exact h
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hfc : ContinuousOn f (Icc a b) := hP.log fun s hs ↦ (hpos s hs).ne'
  have hαΓ : 0 < α * Γ := mul_pos hα hΓ
  have hgap : Real.log c - f a = ℓ := by
    simp only [hf]
    rw [← Real.log_div hc.ne' (hpos a haI).ne']
    exact hℓ
  have hPa_lt : P a < c := lt_of_log_div_pos (hpos a haI) hc (by rw [hℓ]; exact hℓpos)
  have hab' : a < b := by
    rcases eq_or_lt_of_le hab with h | h
    · exact absurd hreach (by rw [← h]; exact not_le.2 hPa_lt)
    · exact h
  have hβΓ : 0 < β * Γ := by
    obtain ⟨t0, ht0⟩ := nonempty_Ioo.2 hab'
    obtain ⟨_, h1, h2⟩ := hder t0 ht0
    exact hαΓ.trans_le (h1.trans h2)
  have hmono_f : StrictMonoOn f (Icc a b) :=
    BoussinesqBlowup.ReducedSystem.strictMonoOn_of_hasDerivAt_pos hfc (fun t ht ↦ (hder t ht).1)
      (fun t ht ↦ hαΓ.trans_le (hder t ht).2.1)
  have hmono : StrictMonoOn P (Icc a b) := strictMonoOn_of_log hpos hmono_f
  have hT : hitTime f (Real.log c) a b = hitTime P c a b := hitTime_log hc hpos
  have hfa_le : f a ≤ Real.log c := by linarith
  have hreach_f : ∃ t ∈ Icc a b, Real.log c ≤ f t :=
    ⟨b, hbI, Real.log_le_log hc hreach⟩
  refine ⟨⟨?_, ?_⟩, hmono⟩
  · have h := le_hitTime_of_deriv_le hβΓ hab hfc (fun t ht ↦ (hder t ht).1)
      (fun t ht ↦ (hder t ht).2.2) hreach_f
    rw [hgap, hT] at h
    linarith
  · by_cases hfit : a + ℓ / (α * Γ) ≤ b
    · have h := hitTime_le_of_le_deriv hαΓ hfc (fun t ht ↦ (hder t ht).1)
        (fun t ht ↦ (hder t ht).2.1) hfa_le (by rw [hgap]; exact hfit)
      rw [hgap, hT] at h
      linarith
    · have h := (hitTime_mem (P := P) (c := c) hab).2
      rw [not_le] at hfit
      linarith

/-- Reaching from a rate: under the log-rate bounds of `hitTime_window`, `P a < c` and `P t ≥ c` at
every `t ∈ [a, b]` with `t ≥ a + ℓ / (α Γ)`, and `P` is strictly increasing. -/
private theorem reach_of_log_rate (P : ℝ → ℝ) (a b c α β Γ ℓ : ℝ) (hα : 0 < α) (hΓ : 0 < Γ)
    (hc : 0 < c) (hP : ContinuousOn P (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < P t)
    (hlog : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt (fun s ↦ Real.log (P s)) d t ∧ α * Γ ≤ d ∧ d ≤ β * Γ)
    (hℓ : Real.log (c / P a) = ℓ) (hℓpos : 0 < ℓ) {t : ℝ} (ht : t ∈ Icc a b)
    (hfit : a + ℓ / (α * Γ) ≤ t) :
    P a < c ∧ c ≤ P t ∧ StrictMonoOn P (Icc a b) := by
  classical
  have hab : a ≤ b := ht.1.trans ht.2
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hαΓ : 0 < α * Γ := mul_pos hα hΓ
  have hPa : P a < c := lt_of_log_div_pos (hpos a haI) hc (by rw [hℓ]; exact hℓpos)
  set d : ℝ → ℝ := fun t ↦ if h : t ∈ Ioo a b then (hlog t h).choose else 0 with hd
  have hder : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ Real.log (P s)) (d t) t ∧ α * Γ ≤ d t ∧ d t ≤ β * Γ := by grind
  have hfc : ContinuousOn (fun s ↦ Real.log (P s)) (Icc a b) :=
    hP.log fun s hs ↦ (hpos s hs).ne'
  have hmono : StrictMonoOn P (Icc a b) :=
    strictMonoOn_of_log hpos (BoussinesqBlowup.ReducedSystem.strictMonoOn_of_hasDerivAt_pos hfc
      (fun t ht ↦ (hder t ht).1)
      (fun t ht ↦ hαΓ.trans_le (hder t ht).2.1))
  have hexp := mul_exp_le_of_le_deriv_log hP hpos (fun t ht ↦ (hder t ht).1)
    (fun t ht ↦ (hder t ht).2.1) ht
  have hℓle : ℓ ≤ α * Γ * (t - a) := by
    have : ℓ / (α * Γ) ≤ t - a := by linarith
    rwa [div_le_iff₀' hαΓ] at this
  have hc' : c = P a * Real.exp ℓ := by
    rw [← hℓ, Real.exp_log (div_pos hc (hpos a haI)), mul_div_cancel₀ _ (hpos a haI).ne']
  refine ⟨hPa, ?_, hmono⟩
  calc c = P a * Real.exp ℓ := hc'
    _ ≤ P a * Real.exp (α * Γ * (t - a)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hℓle) (hpos a haI).le
    _ ≤ P t := hexp

/-- Hitting window when the interval is long enough: if `a + ℓ / (α Γ) ≤ b`, then `P b ≥ c`, the
hitting time lies in `(a, b]` with `P = c` there, it exceeds `a` by between `ℓ / (β Γ)` and
`ℓ / (α Γ)`, and `P` is strictly increasing. -/
theorem hitTime_window_of_fit (P : ℝ → ℝ) (a b c α β Γ ℓ : ℝ) (hα : 0 < α) (hΓ : 0 < Γ)
    (hc : 0 < c) (hP : ContinuousOn P (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < P t)
    (hlog : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt (fun s ↦ Real.log (P s)) d t ∧ α * Γ ≤ d ∧ d ≤ β * Γ)
    (hℓ : Real.log (c / P a) = ℓ) (hℓpos : 0 < ℓ) (hfit : a + ℓ / (α * Γ) ≤ b) :
    c ≤ P b ∧ hitTime P c a b ∈ Ioc a b ∧ P (hitTime P c a b) = c ∧
      hitTime P c a b - a ∈ Icc (ℓ / (β * Γ)) (ℓ / (α * Γ)) ∧ StrictMonoOn P (Icc a b) := by
  have hab : a ≤ b :=
    (le_add_of_nonneg_right (div_nonneg hℓpos.le (mul_pos hα hΓ).le)).trans hfit
  obtain ⟨hPa, hreach, hmono⟩ :=
    reach_of_log_rate P a b c α β Γ ℓ hα hΓ hc hP hpos hlog hℓ hℓpos ⟨hab, le_rfl⟩ hfit
  obtain ⟨hTI, heq, _⟩ := hitTime_spec hab hP hPa hreach
  obtain ⟨hwin, _⟩ := hitTime_window P a b c α β Γ ℓ hab hα hΓ hc hP hpos hlog hℓ hℓpos hreach
  exact ⟨hreach, hTI, heq, hwin, hmono⟩

end ODE
end AffineCore
