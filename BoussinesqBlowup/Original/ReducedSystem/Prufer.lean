/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Reduced
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.ODE.ExistUnique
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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

/-!
# Lemma 2.1 and the Prüfer angle

Two tools for one stage of the reduced system. The first is the manuscript's Lemma 2.1 on the
pre-crossing run: under the hypotheses `IsRunToCrossing` (a box start, a control with
`0 ≤ ψ₀ p < π / 2` and over-tilt below one) the clocks `C` and `Φ` are nonnegative and nondecreasing
(`clock_nonneg_monotoneOn`), `Θ` and `V` are positive (`amplitudes_pos`) and nondecreasing
(`amplitudes_monotoneOn`), and the ratio `V / Θ` grows at most at unit speed
(`ratio_le_initial_add`).

The second is the Prüfer angle of a linear system `x' = α y`, `y' = -γ x` (`PruferSystem`), the form
the window equations take for `(Θ, V)` under the over-tilt hump. The angle solves
`ϑ' = -(γ cos^2 ϑ + α sin^2 ϑ)`. It exists (`prufer_exists`), is unique (`prufer_unique`), writes
`(x, y)` as a positive radius times `(cos ϑ, sin ϑ)` when it starts at `arctan(y / x)`
(`prufer_polar`), and never increases when `α, γ ≥ 0` (`prufer_antitone`). The shooting angle that
defines the landing root is built on it.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.ReducedSystem

/-- Hypotheses of Lemma 2.1 on a run `x` of the reduced system up to the crossing time `sv`: a start
`rsInit ψ₀ c₀ Θ₀ W₀` with `ψ₀ > 0`, `c₀ ≥ 0`, `Θ₀ > 0` and `0 ≤ W₀ ≤ 3 Θ₀ / 2`, a control with
`0 ≤ ψ₀ p < π / 2`, and an over-tilt below one before `sv`. -/
structure IsRunToCrossing (ψ₀ c₀ Θ₀ W₀ sv : ℝ) (p : ℝ → ℝ) (x : ℝ → St) : Prop where
  /-- The tilt scale `ψ₀` is positive. -/
  ψ₀_pos : 0 < ψ₀
  /-- The starting turn `c₀` is nonnegative. -/
  c₀_nonneg : 0 ≤ c₀
  /-- The starting temperature amplitude is positive. -/
  Θ₀_pos : 0 < Θ₀
  /-- The starting vorticity amplitude is nonnegative. -/
  W₀_nonneg : 0 ≤ W₀
  /-- The starting vorticity amplitude is at most `3 / 2` times the starting temperature
  amplitude. -/
  W₀_le : W₀ ≤ 3 / 2 * Θ₀
  /-- The crossing time is positive. -/
  sv_pos : 0 < sv
  /-- The run solves the reduced system under the control `p` on `[0, sv]`. -/
  solves : SolvesRs ψ₀ p x 0 sv
  /-- The run starts at `rsInit ψ₀ c₀ Θ₀ W₀`. -/
  init : x 0 = rsInit ψ₀ c₀ Θ₀ W₀
  /-- The tilt `ψ₀ p` lies in `[0, π / 2)` up to the crossing. -/
  range : ∀ s ∈ Icc 0 sv, 0 ≤ ψ₀ * p s ∧ ψ₀ * p s < π / 2
  /-- The over-tilt stays below one before the crossing. -/
  before : ∀ s ∈ Ico 0 sv, overTilt ψ₀ (p s) (x s).C < 1

/-- A function continuous on `[a, b]` with a nonnegative derivative on `(a, b)` is monotone on
`[a, b]`. -/
theorem monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hnn : ∀ s ∈ Ioo a b, 0 ≤ f' s) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
    (by rw [interior_Icc]; exact fun s hs ↦ (hd s hs).hasDerivWithinAt) (by rwa [interior_Icc])

/-- Lemma 2.1, the clock part. Up to the crossing, `Φ` and `C` are nonnegative and nondecreasing, so
either can serve as a clock. -/
theorem clock_nonneg_monotoneOn {ψ₀ c₀ Θ₀ W₀ sv : ℝ} {p : ℝ → ℝ} {x : ℝ → St}
    (h : IsRunToCrossing ψ₀ c₀ Θ₀ W₀ sv p x) :
    (∀ s ∈ Icc 0 sv, 0 ≤ (x s).Φ) ∧ MonotoneOn (fun s ↦ (x s).Φ) (Icc 0 sv) ∧
      MonotoneOn (fun s ↦ (x s).C) (Icc 0 sv) ∧ ∀ s ∈ Icc 0 sv, 0 ≤ (x s).C := by
  obtain ⟨hcont, hder⟩ := h.solves
  have hΦd : ∀ s ∈ Ioo 0 sv, HasDerivAt (fun s ↦ (x s).Φ) (sin (ψ₀ * p s) / ψ₀) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hder s hs)) 1
    simpa [rsField, St.Φ] using this
  have hCd : ∀ s ∈ Ioo 0 sv, HasDerivAt (fun s ↦ (x s).C) ((x s).Φ) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hder s hs)) 0
    simpa [rsField, St.C] using this
  have hΦc : ContinuousOn (fun s ↦ (x s).Φ) (Icc 0 sv) :=
    (continuous_apply 1).comp_continuousOn hcont
  have hCc : ContinuousOn (fun s ↦ (x s).C) (Icc 0 sv) :=
    (continuous_apply 0).comp_continuousOn hcont
  have hΦ0 : (x 0).Φ = 0 := by rw [h.init]; simp [rsInit, St.Φ]
  have hC0 : (x 0).C = ψ₀ * c₀ := by rw [h.init]; simp [rsInit, St.C]
  have hsin : ∀ s ∈ Ioo 0 sv, 0 ≤ sin (ψ₀ * p s) / ψ₀ := by
    intro s hs
    obtain ⟨h1, h2⟩ := h.range s (Ioo_subset_Icc_self hs)
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [pi_pos])) h.ψ₀_pos.le
  have hΦm : MonotoneOn (fun s ↦ (x s).Φ) (Icc 0 sv) := monotoneOn_of_hasDerivAt_nonneg hΦc hΦd hsin
  have hΦnn : ∀ s ∈ Icc 0 sv, 0 ≤ (x s).Φ := by
    intro s hs
    have := hΦm (left_mem_Icc.2 h.sv_pos.le) hs hs.1
    simpa [hΦ0] using this
  have hCm : MonotoneOn (fun s ↦ (x s).C) (Icc 0 sv) :=
    monotoneOn_of_hasDerivAt_nonneg hCc hCd (fun s hs ↦ hΦnn s (Ioo_subset_Icc_self hs))
  refine ⟨hΦnn, hΦm, hCm, ?_⟩
  intro s hs
  have h1 := hCm (left_mem_Icc.2 h.sv_pos.le) hs hs.1
  have h2 : ψ₀ * c₀ ≤ (x s).C := by simpa [hC0] using h1
  exact le_trans (mul_nonneg h.ψ₀_pos.le h.c₀_nonneg) h2

/-- A function continuous on `[a, b]` with a positive derivative on `(a, b)` is strictly monotone on
`[a, b]`. -/
theorem strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hpos : ∀ s ∈ Ioo a b, 0 < f' s) : StrictMonoOn f (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc
  rw [interior_Icc]; intro s hs; rw [(hd s hs).deriv]; exact hpos s hs

/-- The torque is positive when the tilt `ψ₀ q` lies in `[0, π / 2)` and the over-tilt is below
one. -/
theorem torque_pos {ψ₀ q C : ℝ} (hψ : 0 < ψ₀) (h0 : 0 ≤ ψ₀ * q)
    (h1 : ψ₀ * q < π / 2) (hβ : overTilt ψ₀ q C < 1) : 0 < torque ψ₀ q C := by
  have hcos : 0 < cos (ψ₀ * q) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have key : torque ψ₀ q C = cos (ψ₀ * q) * (1 - overTilt ψ₀ q C) := by
    unfold torque overTilt
    rw [tan_eq_sin_div_cos]
    field_simp
  rw [key]
  exact mul_pos hcos (by linarith)

/-- Lemma 2.1, positivity. On `(0, sv]` the temperature amplitude `Θ` and the vorticity amplitude
`V` of the run are both positive. -/
theorem amplitudes_pos {ψ₀ c₀ Θ₀ W₀ sv : ℝ} {p : ℝ → ℝ} {x : ℝ → St}
    (h : IsRunToCrossing ψ₀ c₀ Θ₀ W₀ sv p x) :
    ∀ s ∈ Ioc 0 sv, 0 < (x s).Θ ∧ 0 < (x s).V := by
  obtain ⟨hcont, hder⟩ := h.solves
  have hΘd : ∀ s ∈ Ioo 0 sv,
      HasDerivAt (fun s ↦ (x s).Θ) ((x s).V / feedDen ψ₀ (x s).C) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hder s hs)) 2
    simpa [rsField, St.Θ] using this
  have hVd : ∀ s ∈ Ioo 0 sv,
      HasDerivAt (fun s ↦ (x s).V) (torque ψ₀ (p s) (x s).C * (x s).Θ) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hder s hs)) 3
    simpa [rsField, St.V] using this
  have hΘc : ContinuousOn (fun s ↦ (x s).Θ) (Icc 0 sv) :=
    (continuous_apply 2).comp_continuousOn hcont
  have hVc : ContinuousOn (fun s ↦ (x s).V) (Icc 0 sv) :=
    (continuous_apply 3).comp_continuousOn hcont
  have hΘ0 : (x 0).Θ = Θ₀ := by rw [h.init]; simp [rsInit, St.Θ]
  have hV0 : (x 0).V = ψ₀ * W₀ := by rw [h.init]; simp [rsInit, St.V]
  have htorque : ∀ s ∈ Ioo 0 sv, 0 < torque ψ₀ (p s) (x s).C := by
    intro s hs
    obtain ⟨h0, h1⟩ := h.range s (Ioo_subset_Icc_self hs)
    exact torque_pos h.ψ₀_pos h0 h1 (h.before s (Ioo_subset_Ico_self hs))
  have claim : ∀ t ∈ Ioc 0 sv, (∀ s ∈ Ico 0 t, 0 < (x s).Θ) →
      0 < (x t).Θ ∧ 0 < (x t).V := by
    intro t ht hpos
    have hsub : Icc 0 t ⊆ Icc 0 sv := Icc_subset_Icc le_rfl ht.2
    have hsub' : Ioo 0 t ⊆ Ioo 0 sv := Ioo_subset_Ioo le_rfl ht.2
    have hVm : StrictMonoOn (fun s ↦ (x s).V) (Icc 0 t) :=
      strictMonoOn_of_hasDerivAt_pos (hVc.mono hsub) (fun s hs ↦ hVd s (hsub' hs))
        (fun s hs ↦ mul_pos (htorque s (hsub' hs)) (hpos s (Ioo_subset_Ico_self hs)))
    have hVpos : ∀ s ∈ Ioc 0 t, 0 < (x s).V := by
      intro s hs
      have := hVm (left_mem_Icc.2 ht.1.le) ⟨hs.1.le, hs.2⟩ hs.1
      have hW : 0 ≤ (x 0).V := by rw [hV0]; exact mul_nonneg h.ψ₀_pos.le h.W₀_nonneg
      exact lt_of_le_of_lt hW this
    have hΘm : MonotoneOn (fun s ↦ (x s).Θ) (Icc 0 t) :=
      monotoneOn_of_hasDerivAt_nonneg (hΘc.mono hsub) (fun s hs ↦ hΘd s (hsub' hs))
        (fun s hs ↦ div_nonneg (hVpos s (Ioo_subset_Ioc_self hs)).le
          (by unfold feedDen; positivity))
    refine ⟨?_, hVpos t ⟨ht.1, le_rfl⟩⟩
    have := hΘm (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1.le
    simp only at this
    linarith [h.Θ₀_pos]
  have hΘpos : ∀ s ∈ Icc 0 sv, 0 < (x s).Θ := by
    by_contra hcon
    push Not at hcon
    set A : Set ℝ := {s ∈ Icc 0 sv | (x s).Θ ≤ 0}
    have hAne : A.Nonempty := by
      obtain ⟨s, hs, hs'⟩ := hcon; exact ⟨s, hs, hs'⟩
    have hAcl : IsClosed A := hΘc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hAbdd : BddBelow A := ⟨0, fun s hs ↦ hs.1.1⟩
    have htA : sInf A ∈ A := hAcl.csInf_mem hAne hAbdd
    obtain ⟨htI, htΘ⟩ := htA
    have ht0 : sInf A ≠ 0 := by
      intro h0; rw [h0, hΘ0] at htΘ; linarith [h.Θ₀_pos]
    have ht : sInf A ∈ Ioc 0 sv := ⟨lt_of_le_of_ne htI.1 (Ne.symm ht0), htI.2⟩
    have hbelow : ∀ s ∈ Ico 0 (sInf A), 0 < (x s).Θ := by
      intro s hs
      by_contra hneg
      push Not at hneg
      have hsA : s ∈ A := ⟨⟨hs.1, le_trans hs.2.le htI.2⟩, hneg⟩
      have := csInf_le hAbdd hsA
      linarith [hs.2]
    have := (claim (sInf A) ht hbelow).1
    linarith
  intro s hs
  exact claim s hs (fun t ht ↦ hΘpos t ⟨ht.1, le_trans ht.2.le hs.2⟩)

/-- Lemma 2.1, growth. `Θ` and `V` are nondecreasing on `[0, sv]`. -/
theorem amplitudes_monotoneOn {ψ₀ c₀ Θ₀ W₀ sv : ℝ} {p : ℝ → ℝ} {x : ℝ → St}
    (h : IsRunToCrossing ψ₀ c₀ Θ₀ W₀ sv p x) :
    MonotoneOn (fun s ↦ (x s).Θ) (Icc 0 sv) ∧ MonotoneOn (fun s ↦ (x s).V) (Icc 0 sv) := by
  obtain ⟨hcont, hder⟩ := h.solves
  have hpos := amplitudes_pos h
  have hΘd : ∀ s ∈ Ioo 0 sv,
      HasDerivAt (fun s ↦ (x s).Θ) ((x s).V / feedDen ψ₀ (x s).C) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hder s hs)) 2
    simpa [rsField, St.Θ] using this
  have hVd : ∀ s ∈ Ioo 0 sv,
      HasDerivAt (fun s ↦ (x s).V) (torque ψ₀ (p s) (x s).C * (x s).Θ) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hder s hs)) 3
    simpa [rsField, St.V] using this
  have hΘc : ContinuousOn (fun s ↦ (x s).Θ) (Icc 0 sv) :=
    (continuous_apply 2).comp_continuousOn hcont
  have hVc : ContinuousOn (fun s ↦ (x s).V) (Icc 0 sv) :=
    (continuous_apply 3).comp_continuousOn hcont
  have htorque : ∀ s ∈ Ioo 0 sv, 0 < torque ψ₀ (p s) (x s).C := by
    intro s hs
    obtain ⟨h0, h1⟩ := h.range s (Ioo_subset_Icc_self hs)
    exact torque_pos h.ψ₀_pos h0 h1 (h.before s (Ioo_subset_Ico_self hs))
  refine ⟨monotoneOn_of_hasDerivAt_nonneg hΘc hΘd ?_, monotoneOn_of_hasDerivAt_nonneg hVc hVd ?_⟩
  · intro s hs
    exact div_nonneg (hpos s (Ioo_subset_Ioc_self hs)).2.le (by unfold feedDen; positivity)
  · intro s hs
    exact (mul_pos (htorque s hs) (hpos s (Ioo_subset_Ioc_self hs)).1).le

/-- A function continuous on `[a, b]` with a nonpositive derivative on `(a, b)` is antitone on
`[a, b]`. -/
theorem antitoneOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hnp : ∀ s ∈ Ioo a b, f' s ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc
    (by rw [interior_Icc]; exact fun s hs ↦ (hd s hs).hasDerivWithinAt) (by rwa [interior_Icc])

/-- Lemma 2.1, the slope bound. Up to the crossing, `V / Θ ≤ V(0) / Θ(0) + s ≤ 3 ψ₀ / 2 + s`,
because the torque is at most one. -/
theorem ratio_le_initial_add {ψ₀ c₀ Θ₀ W₀ sv : ℝ} {p : ℝ → ℝ} {x : ℝ → St}
    (h : IsRunToCrossing ψ₀ c₀ Θ₀ W₀ sv p x) :
    ∀ s ∈ Icc 0 sv, (x s).V / (x s).Θ ≤ (x 0).V / (x 0).Θ + s ∧
      (x 0).V / (x 0).Θ + s ≤ 3 / 2 * ψ₀ + s := by
  obtain ⟨hcont, hder⟩ := h.solves
  have hpos := amplitudes_pos h
  have hCnn := (clock_nonneg_monotoneOn h).2.2.2
  have hΘd : ∀ s ∈ Ioo 0 sv,
      HasDerivAt (fun s ↦ (x s).Θ) ((x s).V / feedDen ψ₀ (x s).C) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hder s hs)) 2
    simpa [rsField, St.Θ] using this
  have hVd : ∀ s ∈ Ioo 0 sv,
      HasDerivAt (fun s ↦ (x s).V) (torque ψ₀ (p s) (x s).C * (x s).Θ) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hder s hs)) 3
    simpa [rsField, St.V] using this
  have hΘc : ContinuousOn (fun s ↦ (x s).Θ) (Icc 0 sv) :=
    (continuous_apply 2).comp_continuousOn hcont
  have hVc : ContinuousOn (fun s ↦ (x s).V) (Icc 0 sv) :=
    (continuous_apply 3).comp_continuousOn hcont
  have hΘ0 : (x 0).Θ = Θ₀ := by rw [h.init]; simp [rsInit, St.Θ]
  have hV0 : (x 0).V = ψ₀ * W₀ := by rw [h.init]; simp [rsInit, St.V]
  have hΘpos : ∀ s ∈ Icc 0 sv, 0 < (x s).Θ := by
    intro s hs
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0, hΘ0]; exact h.Θ₀_pos
    · exact (hpos s ⟨h0, hs.2⟩).1
  have htorque : ∀ s ∈ Ioo 0 sv, torque ψ₀ (p s) (x s).C ≤ 1 := by
    intro s hs
    obtain ⟨h0, h1⟩ := h.range s (Ioo_subset_Icc_self hs)
    have hsin : 0 ≤ sin (ψ₀ * p s) := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
    have : 0 ≤ (x s).C * sin (ψ₀ * p s) / ψ₀ :=
      div_nonneg (mul_nonneg (hCnn s (Ioo_subset_Icc_self hs)) hsin) h.ψ₀_pos.le
    unfold torque
    linarith [cos_le_one (ψ₀ * p s)]
  set g : ℝ → ℝ := fun s ↦ (x s).V / (x s).Θ - s with hg
  have hgd : ∀ s ∈ Ioo 0 sv, HasDerivAt g
      ((torque ψ₀ (p s) (x s).C * (x s).Θ * (x s).Θ -
          (x s).V * ((x s).V / feedDen ψ₀ (x s).C)) / (x s).Θ ^ 2 - 1) s := by
    intro s hs
    exact ((hVd s hs).div (hΘd s hs) (hΘpos s (Ioo_subset_Icc_self hs)).ne').sub
      (hasDerivAt_id s)
  have hgc : ContinuousOn g (Icc 0 sv) :=
    (hVc.div hΘc (fun s hs ↦ (hΘpos s hs).ne')).sub continuousOn_id
  have hgle : ∀ s ∈ Ioo 0 sv,
      (torque ψ₀ (p s) (x s).C * (x s).Θ * (x s).Θ -
          (x s).V * ((x s).V / feedDen ψ₀ (x s).C)) / (x s).Θ ^ 2 - 1 ≤ 0 := by
    intro s hs
    have hΘ := hΘpos s (Ioo_subset_Icc_self hs)
    have hfd : 0 < feedDen ψ₀ (x s).C := by have := h.ψ₀_pos; unfold feedDen; positivity
    have h1 : 0 ≤ (x s).V * ((x s).V / feedDen ψ₀ (x s).C) := by
      rw [← mul_div_assoc]; exact div_nonneg (mul_self_nonneg _) hfd.le
    have h2 : torque ψ₀ (p s) (x s).C * (x s).Θ * (x s).Θ ≤ (x s).Θ ^ 2 := by
      nlinarith [htorque s hs, mul_pos hΘ hΘ]
    rw [sub_nonpos, div_le_one (pow_pos hΘ 2)]
    linarith
  have hga : AntitoneOn g (Icc 0 sv) := antitoneOn_of_hasDerivAt_nonpos hgc hgd hgle
  intro s hs
  constructor
  · have := hga (left_mem_Icc.2 h.sv_pos.le) hs hs.1
    simp only [hg, sub_zero] at this
    linarith
  · rw [hV0, hΘ0]
    have : ψ₀ * W₀ / Θ₀ ≤ 3 / 2 * ψ₀ := by
      rw [div_le_iff₀ h.Θ₀_pos]; nlinarith [h.W₀_le, h.ψ₀_pos]
    linarith

/-- A linear system `x' = α y`, `y' = -γ x` on `[a, b]` with continuous coefficients and continuous
solution, differentiable on the open interval. -/
structure PruferSystem (a b : ℝ) (α γ x y : ℝ → ℝ) : Prop where
  /-- The coefficient `α` is continuous on `[a, b]`. -/
  α_cont : ContinuousOn α (Icc a b)
  /-- The coefficient `γ` is continuous on `[a, b]`. -/
  γ_cont : ContinuousOn γ (Icc a b)
  /-- The first component `x` is continuous on `[a, b]`. -/
  x_cont : ContinuousOn x (Icc a b)
  /-- The second component `y` is continuous on `[a, b]`. -/
  y_cont : ContinuousOn y (Icc a b)
  /-- On `(a, b)`, `x' = α y`. -/
  x_deriv : ∀ s ∈ Ioo a b, HasDerivAt x (α s * y s) s
  /-- On `(a, b)`, `y' = -γ x`. -/
  y_deriv : ∀ s ∈ Ioo a b, HasDerivAt y (-(γ s * x s)) s

/-- `ϑ` is a Prüfer angle on `[a, b]` with initial value `θ₀`: it starts at `θ₀`, is continuous, and
solves `ϑ' = -(γ cos^2 ϑ + α sin^2 ϑ)` on `(a, b)`. -/
@[expose] def IsPruferAngleAbs (a b : ℝ) (α γ : ℝ → ℝ) (θ₀ : ℝ) (ϑ : ℝ → ℝ) : Prop :=
  ϑ a = θ₀ ∧ ContinuousOn ϑ (Icc a b) ∧
    ∀ s ∈ Ioo a b, HasDerivAt ϑ (-(γ s * cos (ϑ s) ^ 2 + α s * sin (ϑ s) ^ 2)) s

/-- For continuous `α` and `γ` on `[a, b]`, a Prüfer angle with any initial value exists, by
Picard–Lindelöf for the globally Lipschitz right side. -/
theorem prufer_exists {a b : ℝ} (hab : a ≤ b) {α γ : ℝ → ℝ} (hα : ContinuousOn α (Icc a b))
    (hγ : ContinuousOn γ (Icc a b)) (θ₀ : ℝ) :
    ∃ ϑ : ℝ → ℝ, IsPruferAngleAbs a b α γ θ₀ ϑ := by
  obtain ⟨Kα, hKα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
  obtain ⟨Kγ, hKγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  have hK0 : 0 ≤ |Kα| + |Kγ| := by positivity
  have hPL : IsPicardLindelof (fun t θ ↦ -(γ t * cos θ ^ 2 + α t * sin θ ^ 2))
      (⟨a, left_mem_Icc.2 hab⟩ : Icc a b) θ₀ ⟨(|Kα| + |Kγ|) * (b - a),
        mul_nonneg hK0 (sub_nonneg.2 hab)⟩
      0 ⟨|Kα| + |Kγ|, hK0⟩ ⟨2 * (|Kα| + |Kγ|), by positivity⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      have h1 := hKα t ht
      have h2 := hKγ t ht
      rw [Real.norm_eq_abs] at h1 h2
      apply (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := fun θ ↦ 2 * (γ t - α t) * sin θ * cos θ)
      · intro θ _
        have h := ((((Real.hasDerivAt_cos θ).pow 2).const_mul (γ t)).add
          (((Real.hasDerivAt_sin θ).pow 2).const_mul (α t))).neg
        refine (h.congr_deriv ?_).hasDerivWithinAt
        push_cast
        ring
      · intro θ _
        refine NNReal.coe_le_coe.1 ?_
        rw [coe_nnnorm, Real.norm_eq_abs]
        change |2 * (γ t - α t) * sin θ * cos θ| ≤ 2 * (|Kα| + |Kγ|)
        have hs := abs_sin_le_one θ
        have hc := abs_cos_le_one θ
        have h3 : |γ t - α t| ≤ |Kα| + |Kγ| := by
          rw [abs_le] at h1 h2 ⊢
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, le_abs_self Kα, le_abs_self Kγ]
        rw [abs_mul, abs_mul, abs_mul, abs_two]
        calc 2 * |γ t - α t| * |sin θ| * |cos θ| ≤ 2 * |γ t - α t| :=
              (mul_le_of_le_one_right (by positivity) hc).trans
                (mul_le_of_le_one_right (by positivity) hs)
          _ ≤ 2 * (|Kα| + |Kγ|) := by linarith
    · intro θ _
      exact ((hγ.mul continuousOn_const).add (hα.mul continuousOn_const)).neg
    · intro t ht θ _
      have h1 := hKα t ht
      have h2 := hKγ t ht
      rw [Real.norm_eq_abs] at h1 h2
      change |-(γ t * cos θ ^ 2 + α t * sin θ ^ 2)| ≤ |Kα| + |Kγ|
      rw [abs_neg]
      have hs : sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (cos θ)]
      have hc : cos θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (sin θ)]
      calc |γ t * cos θ ^ 2 + α t * sin θ ^ 2| ≤ |γ t * cos θ ^ 2| + |α t * sin θ ^ 2| :=
            abs_add_le _ _
        _ = |γ t| * cos θ ^ 2 + |α t| * sin θ ^ 2 := by norm_num
        _ ≤ |γ t| + |α t| := add_le_add (mul_le_of_le_one_right (abs_nonneg _) hc)
            (mul_le_of_le_one_right (abs_nonneg _) hs)
        _ ≤ |Kα| + |Kγ| := by linarith [le_abs_self Kα, le_abs_self Kγ]
    · change (|Kα| + |Kγ|) * max (b - a) (a - a) ≤ (|Kα| + |Kγ|) * (b - a) - 0
      rw [sub_self, sub_zero, max_eq_left (sub_nonneg.2 hab)]
  obtain ⟨ϑ, hϑ0, hϑd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨ϑ, hϑ0, fun t ht ↦ (hϑd t ht).continuousWithinAt, fun s hs ↦ ?_⟩
  exact (hϑd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

/-- If `f' = c f` on `(a, b)` with `|c| ≤ K`, then `f^2 e^(2 K s)` is monotone and `f^2 e^(-2 K s)`
is antitone on `[a, b]`. -/
private theorem prufer_polar_aux1 {a b K : ℝ} {f c : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (c s * f s) s) (hK : ∀ s ∈ Ioo a b, |c s| ≤ K) :
    MonotoneOn (fun s ↦ f s * f s * Real.exp (2 * K * s)) (Icc a b) ∧
      AntitoneOn (fun s ↦ f s * f s * Real.exp (-(2 * K * s))) (Icc a b) := by
  constructor
  · apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    · exact (hf.mul hf).mul (by fun_prop)
    · intro s hs
      rw [interior_Icc] at hs
      exact (((hd s hs).mul (hd s hs)).mul
        ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id' s).const_mul (2 * K)))).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hc := abs_le.mp (hK s hs)
      have h1 : 0 ≤ (c s + K) * (f s * f s) * Real.exp (2 * K * s) :=
        mul_nonneg (mul_nonneg (by linarith [hc.1]) (mul_self_nonneg _)) (Real.exp_pos _).le
      change 0 ≤ (c s * f s * f s + f s * (c s * f s)) * Real.exp (2 * K * s) +
        f s * f s * (Real.exp (2 * K * s) * (2 * K * 1))
      nlinarith [h1]
  · apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    · exact (hf.mul hf).mul (by fun_prop)
    · intro s hs
      rw [interior_Icc] at hs
      exact (((hd s hs).mul (hd s hs)).mul
        ((Real.hasDerivAt_exp _).comp s
          ((hasDerivAt_id' s).const_mul (2 * K)).neg)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hc := abs_le.mp (hK s hs)
      have h1 : 0 ≤ (K - c s) * (f s * f s) * Real.exp (-(2 * K * s)) :=
        mul_nonneg (mul_nonneg (by linarith [hc.2]) (mul_self_nonneg _)) (Real.exp_pos _).le
      change (c s * f s * f s + f s * (c s * f s)) * Real.exp (-(2 * K * s)) +
        f s * f s * (Real.exp (-(2 * K * s)) * -(2 * K * 1)) ≤ 0
      nlinarith [h1]

/-- If `f' = c f` on `(a, b)` with `|c| ≤ K` and `f` vanishes at one point of `[a, b]`, then `f`
vanishes on all of `[a, b]`. This is the Grönwall step behind `prufer_unique` and `prufer_polar`. -/
private theorem prufer_polar_aux2 {a b K : ℝ} {f c : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (c s * f s) s) (hK : ∀ s ∈ Ioo a b, |c s| ≤ K)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc a b) (h0 : f s₀ = 0) : ∀ s ∈ Icc a b, f s = 0 := by
  intro s hs
  obtain ⟨hmono, hanti⟩ := prufer_polar_aux1 hf hd hK
  rcases le_total s s₀ with hle | hle
  · have h := hmono hs hs₀ hle
    simp only [h0, mul_zero, zero_mul] at h
    have he := Real.exp_pos (2 * K * s)
    have h2 : f s * f s ≤ 0 := by nlinarith [he, h]
    exact mul_self_eq_zero.mp (le_antisymm h2 (mul_self_nonneg _))
  · have h := hanti hs₀ hs hle
    simp only [h0, mul_zero, zero_mul] at h
    have he := Real.exp_pos (-(2 * K * s))
    have h2 : f s * f s ≤ 0 := by nlinarith [he, h]
    exact mul_self_eq_zero.mp (le_antisymm h2 (mul_self_nonneg _))

/-- The identity `sin^2 x - sin^2 y = sin(x + y) sin(x - y)`. -/
theorem prufer_unique_aux2 (x y : ℝ) : sin x ^ 2 - sin y ^ 2 = sin (x + y) * sin (x - y) := by
  rw [Real.sin_add, Real.sin_sub]
  linear_combination (sin y ^ 2) * Real.sin_sq_add_cos_sq x +
      (-(sin x ^ 2)) * Real.sin_sq_add_cos_sq y

/-- Two Prüfer angles with the same initial value agree on `[a, b]`. -/
theorem prufer_unique {a b : ℝ} {α γ : ℝ → ℝ} (hα : ContinuousOn α (Icc a b))
    (hγ : ContinuousOn γ (Icc a b)) {θ₀ : ℝ} {ϑ₁ ϑ₂ : ℝ → ℝ}
    (h₁ : IsPruferAngleAbs a b α γ θ₀ ϑ₁) (h₂ : IsPruferAngleAbs a b α γ θ₀ ϑ₂) :
    EqOn ϑ₁ ϑ₂ (Icc a b) := by
  obtain ⟨h1a, h1c, h1d⟩ := h₁
  obtain ⟨h2a, h2c, h2d⟩ := h₂
  obtain ⟨Kα, hKα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
  obtain ⟨Kγ, hKγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  intro s hs
  refine sub_eq_zero.mp (prufer_polar_aux2 (K := Kα + Kγ)
    (c := fun s ↦ if ϑ₁ s - ϑ₂ s = 0 then 0 else
      (γ s - α s) * sin (ϑ₁ s + ϑ₂ s) * sin (ϑ₁ s - ϑ₂ s) / (ϑ₁ s - ϑ₂ s))
    (h1c.sub h2c) ?_ ?_ (left_mem_Icc.2 (hs.1.trans hs.2)) ?_ s hs)
  · intro s hs
    refine ((h1d s hs).sub (h2d s hs)).congr_deriv ?_
    have hid := prufer_unique_aux2 (ϑ₁ s) (ϑ₂ s)
    split_ifs with hg
    · rw [sub_eq_zero] at hg
      rw [hg]
      ring
    · rw [Pi.sub_apply, div_mul_cancel₀ _ hg]
      linear_combination (γ s - α s) * hid - γ s * Real.sin_sq_add_cos_sq (ϑ₁ s) +
        γ s * Real.sin_sq_add_cos_sq (ϑ₂ s)
  · intro s hs
    have h1 := hKα s (Ioo_subset_Icc_self hs)
    have h2 := hKγ s (Ioo_subset_Icc_self hs)
    rw [Real.norm_eq_abs] at h1 h2
    have hK : |γ s - α s| ≤ Kα + Kγ := by grind
    have hKnn : 0 ≤ Kα + Kγ := (abs_nonneg _).trans hK
    split_ifs with hg
    · rw [abs_zero]
      exact hKnn
    · rw [abs_div, abs_mul, abs_mul, div_le_iff₀ (abs_pos.mpr hg)]
      calc |γ s - α s| * |sin (ϑ₁ s + ϑ₂ s)| * |sin (ϑ₁ s - ϑ₂ s)|
          ≤ (Kα + Kγ) * 1 * |ϑ₁ s - ϑ₂ s| :=
            mul_le_mul (mul_le_mul hK (abs_sin_le_one _) (abs_nonneg _) hKnn)
              Real.abs_sin_le_abs (abs_nonneg _) (by rw [mul_one]; exact hKnn)
        _ = (Kα + Kγ) * |ϑ₁ s - ϑ₂ s| := by ring
  · change ϑ₁ a - ϑ₂ a = 0
    rw [h1a, h2a, sub_self]

/-- Along a Prüfer system and its angle, `P = x sin ϑ - y cos ϑ` satisfies the linear equation
`P' = (γ - α) sin ϑ cos ϑ P`. It is the step of `prufer_polar` that keeps `P` at zero. -/
private theorem prufer_polar_aux3 {α γ x y ϑ : ℝ → ℝ} {s : ℝ} (hx : HasDerivAt x (α s * y s) s)
    (hy : HasDerivAt y (-(γ s * x s)) s)
    (hϑ : HasDerivAt ϑ (-(γ s * cos (ϑ s) ^ 2 + α s * sin (ϑ s) ^ 2)) s) :
    HasDerivAt (fun s ↦ x s * sin (ϑ s) - y s * cos (ϑ s))
      (((γ s - α s) * sin (ϑ s) * cos (ϑ s)) * (x s * sin (ϑ s) - y s * cos (ϑ s))) s := by
  have h := (hx.mul ((Real.hasDerivAt_sin _).comp s hϑ)).sub
    (hy.mul ((Real.hasDerivAt_cos _).comp s hϑ))
  refine h.congr_deriv ?_
  simp only [Function.comp]
  linear_combination (-(α s * y s * sin (ϑ s) + γ s * x s * cos (ϑ s))) *
      Real.sin_sq_add_cos_sq (ϑ s)

/-- Where `x sin ϑ = y cos ϑ`, the radius `Q = x cos ϑ + y sin ϑ` satisfies
`Q' = (α - γ) sin ϑ cos ϑ Q`. It is the step of `prufer_polar` that keeps the radius positive. -/
private theorem prufer_polar_aux4 {α γ x y ϑ : ℝ → ℝ} {s : ℝ} (hx : HasDerivAt x (α s * y s) s)
    (hy : HasDerivAt y (-(γ s * x s)) s)
    (hϑ : HasDerivAt ϑ (-(γ s * cos (ϑ s) ^ 2 + α s * sin (ϑ s) ^ 2)) s)
    (hP : x s * sin (ϑ s) - y s * cos (ϑ s) = 0) :
    HasDerivAt (fun s ↦ x s * cos (ϑ s) + y s * sin (ϑ s))
      (((α s - γ s) * sin (ϑ s) * cos (ϑ s)) * (x s * cos (ϑ s) + y s * sin (ϑ s))) s := by
  have h := (hx.mul ((Real.hasDerivAt_cos _).comp s hϑ)).add
    (hy.mul ((Real.hasDerivAt_sin _).comp s hϑ))
  refine h.congr_deriv ?_
  simp only [Function.comp]
  linear_combination ((γ s - α s) * (cos (ϑ s) ^ 2 - sin (ϑ s) ^ 2)) * hP +
    (γ s * x s * sin (ϑ s) - α s * y s * cos (ϑ s)) * Real.sin_sq_add_cos_sq (ϑ s)

/-- Polar form of a Prüfer system. If `x(a) > 0` and the angle starts at `arctan(y(a) / x(a))`, then
on `[a, b]` the radius `sqrt(x^2 + y^2)` is positive and `x`, `y` are the radius times `cos ϑ` and
`sin ϑ`. -/
theorem prufer_polar {a b : ℝ} {α γ x y ϑ : ℝ → ℝ} (P : PruferSystem a b α γ x y) (hxa : 0 < x a)
    (hϑ : IsPruferAngleAbs a b α γ (arctan (y a / x a)) ϑ) :
    ∀ s ∈ Icc a b, x s = Real.sqrt (x s ^ 2 + y s ^ 2) * cos (ϑ s) ∧
      y s = Real.sqrt (x s ^ 2 + y s ^ 2) * sin (ϑ s) ∧ 0 < Real.sqrt (x s ^ 2 + y s ^ 2) := by
  intro s hs
  have hab : a ≤ b := hs.1.trans hs.2
  obtain ⟨hϑa, hϑc, hϑd⟩ := hϑ
  obtain ⟨Kα, hKα⟩ := isCompact_Icc.exists_bound_of_continuousOn P.α_cont
  obtain ⟨Kγ, hKγ⟩ := isCompact_Icc.exists_bound_of_continuousOn P.γ_cont
  have hsin : ContinuousOn (fun s ↦ sin (ϑ s)) (Icc a b) := continuous_sin.comp_continuousOn hϑc
  have hcos : ContinuousOn (fun s ↦ cos (ϑ s)) (Icc a b) := continuous_cos.comp_continuousOn hϑc
  have hbd : ∀ s ∈ Ioo a b, |(γ s - α s) * sin (ϑ s) * cos (ϑ s)| ≤ Kα + Kγ ∧
      |(α s - γ s) * sin (ϑ s) * cos (ϑ s)| ≤ Kα + Kγ := by
    intro s hs
    have h1 := hKα s (Ioo_subset_Icc_self hs)
    have h2 := hKγ s (Ioo_subset_Icc_self hs)
    rw [Real.norm_eq_abs] at h1 h2
    have h3 : |sin (ϑ s)| ≤ 1 := abs_sin_le_one _
    have h4 : |cos (ϑ s)| ≤ 1 := abs_cos_le_one _
    have h5 : |γ s - α s| ≤ Kα + Kγ := by grind
    have hKnn : 0 ≤ Kα + Kγ := (abs_nonneg _).trans h5
    have h6 : |γ s - α s| * |sin (ϑ s)| ≤ Kα + Kγ :=
      (mul_le_mul h5 h3 (abs_nonneg _) hKnn).trans_eq (mul_one _)
    have h7 : |(γ s - α s) * sin (ϑ s) * cos (ϑ s)| ≤ Kα + Kγ := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul h6 h4 (abs_nonneg _) hKnn).trans_eq (mul_one _)
    refine ⟨h7, ?_⟩
    rwa [show (α s - γ s) * sin (ϑ s) * cos (ϑ s) = -((γ s - α s) * sin (ϑ s) * cos (ϑ s)) by ring,
      abs_neg]
  have hPc : ContinuousOn (fun s ↦ x s * sin (ϑ s) - y s * cos (ϑ s)) (Icc a b) :=
    (P.x_cont.mul hsin).sub (P.y_cont.mul hcos)
  have hPa : x a * sin (ϑ a) - y a * cos (ϑ a) = 0 := by
    rw [hϑa, Real.sin_arctan, Real.cos_arctan]
    field_simp
    ring
  have hP0 : ∀ s ∈ Icc a b, x s * sin (ϑ s) - y s * cos (ϑ s) = 0 :=
    prufer_polar_aux2 hPc (fun s hs ↦
      prufer_polar_aux3 (P.x_deriv s hs) (P.y_deriv s hs) (hϑd s hs))
      (fun s hs ↦ (hbd s hs).1) (left_mem_Icc.2 hab) hPa
  have hxQ : ∀ s ∈ Icc a b, x s = (x s * cos (ϑ s) + y s * sin (ϑ s)) * cos (ϑ s) := by
    intro s hs
    linear_combination sin (ϑ s) * hP0 s hs + (-x s) * Real.sin_sq_add_cos_sq (ϑ s)
  have hyQ : ∀ s ∈ Icc a b, y s = (x s * cos (ϑ s) + y s * sin (ϑ s)) * sin (ϑ s) := by
    intro s hs
    linear_combination (-cos (ϑ s)) * hP0 s hs + (-y s) * Real.sin_sq_add_cos_sq (ϑ s)
  have hQc : ContinuousOn (fun s ↦ x s * cos (ϑ s) + y s * sin (ϑ s)) (Icc a b) :=
    (P.x_cont.mul hcos).add (P.y_cont.mul hsin)
  have hQa : 0 < x a * cos (ϑ a) + y a * sin (ϑ a) := by
    have hc : 0 < cos (ϑ a) := by rw [hϑa]; exact Real.cos_arctan_pos _
    have h := hxQ a (left_mem_Icc.2 hab)
    by_contra hle
    push Not at hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hc.le]
  have hQpos : 0 < x s * cos (ϑ s) + y s * sin (ϑ s) := by
    by_contra hle
    push Not at hle
    obtain ⟨s₀, hs₀, hQ0⟩ := intermediate_value_Icc' hs.1 (hQc.mono (Icc_subset_Icc_right hs.2))
      ⟨hle, hQa.le⟩
    have h := prufer_polar_aux2 hQc
      (fun s hs ↦ prufer_polar_aux4 (P.x_deriv s hs) (P.y_deriv s hs) (hϑd s hs)
        (hP0 s (Ioo_subset_Icc_self hs)))
      (fun s hs ↦ (hbd s hs).2) ⟨hs₀.1, hs₀.2.trans hs.2⟩ hQ0 a (left_mem_Icc.2 hab)
    linarith
  have hR : x s ^ 2 + y s ^ 2 = (x s * cos (ϑ s) + y s * sin (ϑ s)) ^ 2 := by grind
  have hsqrt : Real.sqrt (x s ^ 2 + y s ^ 2) = x s * cos (ϑ s) + y s * sin (ϑ s) := by
    rw [hR, Real.sqrt_sq hQpos.le]
  rw [hsqrt]
  exact ⟨hxQ s hs, hyQ s hs, hQpos⟩

/-- A Prüfer angle never increases where `α ≥ 0` and `γ ≥ 0`. -/
theorem prufer_antitone {a b : ℝ} {α γ : ℝ → ℝ} {θ₀ : ℝ} {ϑ : ℝ → ℝ}
    (hϑ : IsPruferAngleAbs a b α γ θ₀ ϑ) (hα : ∀ s ∈ Ioo a b, 0 ≤ α s)
    (hγ : ∀ s ∈ Ioo a b, 0 ≤ γ s) :
    AntitoneOn ϑ (Icc a b) := by
  obtain ⟨-, hϑc, hϑd⟩ := hϑ
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hϑc
  · intro s hs
    rw [interior_Icc] at hs
    exact (hϑd s hs).hasDerivWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have h1 := mul_nonneg (hγ s hs) (sq_nonneg (cos (ϑ s)))
    have h2 := mul_nonneg (hα s hs) (sq_nonneg (sin (ϑ s)))
    linarith

end BoussinesqBlowup.ReducedSystem
