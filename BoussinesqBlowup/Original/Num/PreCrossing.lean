/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.ReducedSystem.Dressed.PreCrossingDressed.Existence

public import BoussinesqBlowup.Original.ReducedSystem.LandingWindows
import BoussinesqBlowup.Original.ReducedSystem.FlatInterface
import BoussinesqBlowup.Original.ReducedSystem.WindowEstimates
public import BoussinesqBlowup.Original.ReducedSystem.Dressed.Parking
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.Topology.Sheaves.Init

/-!
# Analytic facts about the pre-crossing run

Facts about an undressed pre-crossing run of the reduced equation under the flat control that the
certificates do not prove numerically. `preRun_components` lists the equations the run solves in the
variables `C`, `Φ` and `r = V / Θ` the certificates use, with signs and monotonicity from Lemma 2.1
of the manuscript (`preRun_isRunToCrossing`). `preRun_half` bounds `r` analytically on `[0, 1/2]`,
where the certificate cannot divide by `ψ₀² + C²`. `crossing_W6_of_tube` turns tube bounds read off
a certificate into the crossing clause and W6 of the windows.
-/

public section

open Real Set

namespace BoussinesqBlowup.Num

/-- A pre-crossing run from a box point satisfies the hypotheses of Lemma 2.1 of the manuscript
(`ReducedSystem.IsRunToCrossing`) under the flat control. -/
theorem preRun_isRunToCrossing {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl
      ReducedSystem.Dressing.trivial) :
    ReducedSystem.IsRunToCrossing ψ₀ c₀ Θ₀ (w * Θ₀) R.sv flatControl R.x := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hψ1 := hB.ψ₀_le
  exact
    { ψ₀_pos := hψ
      c₀_nonneg := hB.c₀_mem.1
      Θ₀_pos := hΘ₀
      W₀_nonneg := mul_nonneg hB.w_mem.1 hΘ₀.le
      W₀_le := mul_le_mul_of_nonneg_right hB.w_mem.2 hΘ₀.le
      sv_pos := R.sv_pos
      solves := ⟨R.solves.1, fun s hs ↦ by
        have h := R.solves.2 s hs
        rwa [ReducedSystem.dressedRsField_trivial] at h⟩
      init := R.init
      range := fun s _ ↦ by
        obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux s
        have hfc : flatControl s = flatStep s := rfl
        rw [hfc]
        constructor
        · exact mul_nonneg hψ.le h0
        · calc ψ₀ * flatStep s ≤ 1 / 100 * 1 := mul_le_mul hψ1 h1 h0 (by norm_num)
            _ < π / 2 := by linarith [Real.pi_gt_three]
      before := R.before }

/-- The equations of an undressed pre-crossing run in the certificate's variables: `C' = Φ`,
`Φ' = sin (ψ₀ p) / ψ₀` and `r' = cos (ψ₀ p) - C sin (ψ₀ p) / ψ₀ - r² / (ψ₀² + C²)` for `r = V / Θ`,
with `p = flatStep`, together with the initial values, `Θ > 0`, `r ≥ 0`, `Φ ≥ 0`, `C ≥ ψ₀ c₀` and
`C` monotone up to the crossing. -/
theorem preRun_components {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl
      ReducedSystem.Dressing.trivial) :
    ContinuousOn (fun s ↦ (R.x s).C) (Icc 0 R.sv) ∧
    ContinuousOn (fun s ↦ (R.x s).Φ) (Icc 0 R.sv) ∧
    ContinuousOn (fun s ↦ (R.x s).V / (R.x s).Θ) (Icc 0 R.sv) ∧
    (∀ s ∈ Ioo 0 R.sv, HasDerivAt (fun s ↦ (R.x s).C) ((R.x s).Φ) s) ∧
    (∀ s ∈ Ioo 0 R.sv, HasDerivAt (fun s ↦ (R.x s).Φ) (sin (ψ₀ * flatStep s) / ψ₀) s) ∧
    (∀ s ∈ Ioo 0 R.sv, HasDerivAt (fun s ↦ (R.x s).V / (R.x s).Θ)
        (cos (ψ₀ * flatStep s) - (R.x s).C * sin (ψ₀ * flatStep s) / ψ₀
          - ((R.x s).V / (R.x s).Θ) ^ 2 / (ψ₀ ^ 2 + (R.x s).C ^ 2)) s) ∧
    (R.x 0).C = ψ₀ * c₀ ∧ (R.x 0).Φ = 0 ∧ (R.x 0).V / (R.x 0).Θ = ψ₀ * w ∧
    (∀ s ∈ Icc 0 R.sv, 0 < (R.x s).Θ) ∧
    (∀ s ∈ Icc 0 R.sv, 0 ≤ (R.x s).V / (R.x s).Θ) ∧
    (∀ s ∈ Icc 0 R.sv, 0 ≤ (R.x s).Φ) ∧
    (∀ s ∈ Icc 0 R.sv, ψ₀ * c₀ ≤ (R.x s).C) ∧
    MonotoneOn (fun s ↦ (R.x s).C) (Icc 0 R.sv) := by
  have h21 := preRun_isRunToCrossing hbox R
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  obtain ⟨hxc, hxd⟩ := R.solves
  have hpos := ReducedSystem.amplitudes_pos h21
  obtain ⟨hΦnn, -, hCm, -⟩ := ReducedSystem.clock_nonneg_monotoneOn h21
  have hΘ0 : (R.x 0).Θ = Θ₀ := by rw [R.init]; simp [rsInit, St.Θ]
  have hV0 : (R.x 0).V = ψ₀ * (w * Θ₀) := by rw [R.init]; simp [rsInit, St.V]
  have hC0 : (R.x 0).C = ψ₀ * c₀ := by rw [R.init]; simp [rsInit, St.C]
  have hΦ0 : (R.x 0).Φ = 0 := by rw [R.init]; simp [rsInit, St.Φ]
  have hΘpos : ∀ s ∈ Icc 0 R.sv, 0 < (R.x s).Θ := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hΘ0]; exact hΘ₀
    · exact (hpos s ⟨h, hs.2⟩).1
  have hCc : ContinuousOn (fun s ↦ (R.x s).C) (Icc 0 R.sv) :=
    (continuous_apply 0).comp_continuousOn hxc
  have hΦc : ContinuousOn (fun s ↦ (R.x s).Φ) (Icc 0 R.sv) :=
    (continuous_apply 1).comp_continuousOn hxc
  have hΘc : ContinuousOn (fun s ↦ (R.x s).Θ) (Icc 0 R.sv) :=
    (continuous_apply 2).comp_continuousOn hxc
  have hVc : ContinuousOn (fun s ↦ (R.x s).V) (Icc 0 R.sv) :=
    (continuous_apply 3).comp_continuousOn hxc
  have hrc : ContinuousOn (fun s ↦ (R.x s).V / (R.x s).Θ) (Icc 0 R.sv) :=
    hVc.div hΘc (fun s hs ↦ (hΘpos s hs).ne')
  have hCd : ∀ s ∈ Ioo 0 R.sv, HasDerivAt (fun s ↦ (R.x s).C) ((R.x s).Φ) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s hs)) 0
    simpa [ReducedSystem.dressedRsField, St.C, ReducedSystem.Dressing.trivial,
        ReducedSystem.Dressing.η] using this
  have hΦd : ∀ s ∈ Ioo 0 R.sv,
      HasDerivAt (fun s ↦ (R.x s).Φ) (sin (ψ₀ * flatStep s) / ψ₀) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s hs)) 1
    simpa [ReducedSystem.dressedRsField, St.Φ,
        ReducedSystem.Dressing.trivial, flatControl] using this
  have hrd : ∀ s ∈ Ioo 0 R.sv, HasDerivAt (fun s ↦ (R.x s).V / (R.x s).Θ)
      (cos (ψ₀ * flatStep s) - (R.x s).C * sin (ψ₀ * flatStep s) / ψ₀
        - ((R.x s).V / (R.x s).Θ) ^ 2 / (ψ₀ ^ 2 + (R.x s).C ^ 2)) s := by
    intro s hs
    have := ReducedSystem.dressed_riccati ψ₀ ReducedSystem.Dressing.trivial flatControl R.x R.sv
        R.solves hΘpos s hs
    convert this using 1
    simp [ReducedSystem.Dressing.trivial, torque, feedDen, flatControl]
  have hr0 : (R.x 0).V / (R.x 0).Θ = ψ₀ * w := by
    rw [hV0, hΘ0]
    field_simp
  have hrnn : ∀ s ∈ Icc 0 R.sv, 0 ≤ (R.x s).V / (R.x s).Θ := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hr0]; exact mul_nonneg hψ.le hB.w_mem.1
    · obtain ⟨a, b⟩ := hpos s ⟨h, hs.2⟩
      exact div_nonneg b.le a.le
  have hCge : ∀ s ∈ Icc 0 R.sv, ψ₀ * c₀ ≤ (R.x s).C := by
    intro s hs
    rw [← hC0]
    exact hCm (left_mem_Icc.2 R.sv_pos.le) hs hs.1
  exact ⟨hCc, hΦc, hrc, hCd, hΦd, hrd, hC0, hΦ0, hr0, hΘpos, hrnn, hΦnn, hCge, hCm⟩

/-- Coarse facts at the crossing of an undressed run: `1 < s_v ≤ 4`,
`C(s_v) = ψ₀ / tan ψ₀ ∈ (0, 1]`, `Φ(s_v) ∈ [1, 1.55]`, and `|C| ≤ 1`, `0 ≤ Φ ≤ Φ(s_v)` before it. -/
theorem preRun_crossing_facts {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl
      ReducedSystem.Dressing.trivial) :
    1 < R.sv ∧ R.sv ≤ 4 ∧ (R.x R.sv).C = ψ₀ / tan ψ₀ ∧ 0 < (R.x R.sv).C ∧ (R.x R.sv).C ≤ 1 ∧
    1 ≤ (R.x R.sv).Φ ∧ (R.x R.sv).Φ ≤ 1.55 ∧
    (∀ s ∈ Icc 0 R.sv, |(R.x s).C| ≤ 1 ∧ 0 ≤ (R.x s).Φ ∧ (R.x s).Φ ≤ (R.x R.sv).Φ) := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  obtain ⟨hd, -⟩ := ReducedSystem.flat_parking_exists_triv_aux
  have heps : ∀ s, |ReducedSystem.Dressing.trivial.ε₁ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₂ s| ≤ 0.0015 ∧
      |ReducedSystem.Dressing.trivial.ε₃ s| ≤ 0.0015 := fun s ↦ by
        norm_num [ReducedSystem.Dressing.trivial]
  have hΛ : ∀ s, |ReducedSystem.Dressing.trivial.Λ s| ≤ 0.00032 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  have hη : ∀ s, |ReducedSystem.Dressing.trivial.ηadd s| ≤ 0.002 := fun s ↦ by
    norm_num [ReducedSystem.Dressing.trivial]
  obtain ⟨h1, hC, -, -, hΦ1, -, hCpos, hCle⟩ :=
    stretch_bound_run_aux ⟨hB, hΘ₀⟩ ReducedSystem.Dressing.trivial hd heps hΛ hη R
  obtain ⟨h4, hall, h155⟩ :=
    ReducedSystem.flat_preCrossingRun_exists_dressed_bounds_aux ψ₀ c₀ Θ₀ w hB
      ReducedSystem.Dressing.trivial
      heps hΛ hη R
  exact ⟨h1, h4, hC, hCpos, hCle, hΦ1, h155, hall⟩

/-- The analytic bound on `r` over `[0, 1/2]`: `s_v ≥ 1/2`, `C(1/2) ≤ ψ₀ c₀ + 1/16`, and
`0 ≤ r ≤ 0.0732` on `[0, 1/2]`. Phase B of the certificates starts from this box at `1/2`. -/
theorem preRun_half {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl
      ReducedSystem.Dressing.trivial) :
    (1 / 2 : ℝ) ≤ R.sv ∧
    (R.x (1 / 2)).C ≤ ψ₀ * c₀ + 1 / 16 ∧
    0 ≤ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ ∧ (R.x (1 / 2)).V / (R.x (1 / 2)).Θ ≤ 0.0732 ∧
    (∀ s ∈ Icc (0 : ℝ) (1 / 2),
      (R.x s).V / (R.x s).Θ ≤ max (ψ₀ * w) (Real.sqrt (ψ₀ ^ 2 + (ψ₀ * c₀ + 1 / 16) ^ 2))) ∧
    (∀ s ∈ Icc (0 : ℝ) (1 / 2), (R.x s).V / (R.x s).Θ ≤ 0.0732) := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hψ1 := hB.ψ₀_le
  obtain ⟨hc0, hc1⟩ := hB.c₀_mem
  obtain ⟨_, hw1⟩ := hB.w_mem
  have h1 := (preRun_crossing_facts ⟨hB, hΘ₀⟩ R).1
  have hsv : (1 / 2 : ℝ) ≤ R.sv := by linarith
  have hC := ReducedSystem.flat_E1c_C_half ψ₀ c₀ Θ₀ w hψ R hsv
  obtain ⟨hr0, hr1⟩ := ReducedSystem.flat_E1c_r_half ψ₀ c₀ Θ₀ w hB hΘ₀ R hsv
  obtain ⟨-, -, -, -, -, -, -, -, hrinit, -, -, -, hCge, hCm⟩ := preRun_components ⟨hB, hΘ₀⟩ R
  have hbr := WindowEstimates.lemmaE1_c_bracket (preRun_isRunToCrossing ⟨hB, hΘ₀⟩ R)
  have hmax : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      (R.x s).V / (R.x s).Θ ≤ max (ψ₀ * w) (Real.sqrt (ψ₀ ^ 2 + (ψ₀ * c₀ + 1 / 16) ^ 2)) := by
    intro s hs
    have hs' : s ∈ Icc 0 R.sv := ⟨hs.1, hs.2.trans hsv⟩
    have hb := hbr s hs'
    rw [hrinit] at hb
    refine hb.trans (max_le_max le_rfl (Real.sqrt_le_sqrt ?_))
    have hCs : (R.x s).C ≤ (R.x (1 / 2)).C := hCm hs' ⟨by norm_num, hsv⟩ hs.2
    have hCnn : 0 ≤ (R.x s).C := (mul_nonneg hψ.le hc0).trans (hCge s hs')
    unfold feedDen
    nlinarith
  have hnum : max (ψ₀ * w) (Real.sqrt (ψ₀ ^ 2 + (ψ₀ * c₀ + 1 / 16) ^ 2)) ≤ 0.0732 := by
    apply max_le
    · nlinarith
    · have hpc : ψ₀ * c₀ ≤ 1 / 100 := by nlinarith
      have hpc0 : 0 ≤ ψ₀ * c₀ := mul_nonneg hψ.le hc0
      have hsq : ψ₀ ^ 2 + (ψ₀ * c₀ + 1 / 16) ^ 2 ≤ (0.0732 : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt (ψ₀ ^ 2 + (ψ₀ * c₀ + 1 / 16) ^ 2) ≤ Real.sqrt ((0.0732 : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = 0.0732 := Real.sqrt_sq (by norm_num)
  exact ⟨hsv, hC, hr0, hr1, hmax, fun s hs ↦ (hmax s hs).trans hnum⟩

/-- On the coast (`s ≥ 1`, control `1`), the over-tilt is `C tan ψ₀ / ψ₀`. -/
theorem overTilt_coast {ψ₀ s : ℝ} (hs : 1 ≤ s) (C : ℝ) :
    overTilt ψ₀ (flatControl s) C = C * tan ψ₀ / ψ₀ := by
  change C * tan (ψ₀ * flatStep s) / ψ₀ = C * tan ψ₀ / ψ₀
  rw [ReducedSystem.flatStep_of_one_le s hs, mul_one]

/-- If `C tan ψ₀ / ψ₀ < 1` at every time of `[1, s₁]` before the crossing, the crossing comes after
`s₁`. -/
theorem sv_gt_of_subcritical {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl ReducedSystem.Dressing.trivial)
    {s₁ : ℝ}
    (h : ∀ s ∈ Icc 1 s₁, s ≤ R.sv → (R.x s).C * (tan ψ₀ / ψ₀) < 1) : s₁ < R.sv := by
  by_contra hle
  push Not at hle
  have h1 := (preRun_crossing_facts hbox R).1
  have hc := R.crossing
  rw [overTilt_coast h1.le] at hc
  have := h R.sv ⟨h1.le, hle⟩ le_rfl
  rw [← mul_div_assoc] at this
  linarith

/-- If the over-tilt is at least `1` at `s₂` whenever `s₂` comes before the crossing, the crossing
is at or before `s₂`. -/
theorem sv_le_of_supercritical {ψ₀ c₀ Θ₀ w : ℝ}
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl ReducedSystem.Dressing.trivial)
    {s₂ : ℝ} (hs₂ : 0 ≤ s₂)
    (h : s₂ < R.sv → 1 ≤ overTilt ψ₀ (flatControl s₂) (R.x s₂).C) : R.sv ≤ s₂ := by
  by_contra hlt
  push Not at hlt
  have hb := R.before s₂ ⟨hs₂, hlt⟩
  linarith [h hlt]

/-- On the coast, `C(s₂) ≥ 1` (whenever `s₂` precedes the crossing) puts the crossing at or before
`s₂`. -/
theorem sv_le_of_one_le_C {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl ReducedSystem.Dressing.trivial)
    {s₂ : ℝ} (hs₂ : 1 ≤ s₂)
    (h : s₂ < R.sv → 1 ≤ (R.x s₂).C) : R.sv ≤ s₂ := by
  obtain ⟨hB, -⟩ := hbox
  refine sv_le_of_supercritical R (by linarith) (fun hlt ↦ ?_)
  rw [overTilt_coast hs₂, mul_div_assoc]
  obtain ⟨-, hT, -⟩ := ReducedSystem.flat_E1g_smallD_tau_aux hB.ψ₀_pos hB.ψ₀_le
  have hC := h hlt
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ (R.x s₂).C * (tan ψ₀ / ψ₀) := mul_le_mul hC hT zero_le_one (by linarith)

/-- For `0 < ψ₀ ≤ 1/100`, `1 + ψ₀²/3 ≤ tan ψ₀ / ψ₀ ≤ 1 + ψ₀²/3 + 0.14 ψ₀⁴`. -/
theorem tan_ratio_bounds {ψ₀ : ℝ} (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) :
    1 + ψ₀ ^ 2 / 3 ≤ tan ψ₀ / ψ₀ ∧ tan ψ₀ / ψ₀ ≤ 1 + ψ₀ ^ 2 / 3 + 0.14 * ψ₀ ^ 4 := by
  have h := WindowEstimates.lemmaE1_k_tan_small hψ.le (by linarith : ψ₀ ≤ 0.02)
  constructor
  · rw [le_div_iff₀ hψ]
    nlinarith [h.1]
  · rw [div_le_iff₀ hψ]
    nlinarith [h.2]

/-- Alternating Taylor bounds for the time inputs: `sin (ψ₀ y) / ψ₀` lies between `y (1 - ψ₀² y²/6)`
and `y (1 - ψ₀² y²/6 + ψ₀⁴ y⁴/120)`, and `cos (ψ₀ y)` between `1 - ψ₀² y²/2` and
`1 - ψ₀² y²/2 + ψ₀⁴ y⁴/24`, for `y = flatStep s`. -/
theorem preTimeInputs_enclosure {ψ₀ : ℝ} (hψ : 0 < ψ₀) (s : ℝ) :
    flatStep s * (1 - ψ₀ ^ 2 * flatStep s ^ 2 / 6) ≤ sin (ψ₀ * flatStep s) / ψ₀ ∧
    sin (ψ₀ * flatStep s) / ψ₀ ≤
      flatStep s * (1 - ψ₀ ^ 2 * flatStep s ^ 2 / 6 + ψ₀ ^ 4 * flatStep s ^ 4 / 120) ∧
    1 - ψ₀ ^ 2 * flatStep s ^ 2 / 2 ≤ cos (ψ₀ * flatStep s) ∧
    cos (ψ₀ * flatStep s) ≤ 1 - ψ₀ ^ 2 * flatStep s ^ 2 / 2 + ψ₀ ^ 4 * flatStep s ^ 4 / 24 := by
  obtain ⟨h0, _⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux s
  have hx0 : 0 ≤ ψ₀ * flatStep s := mul_nonneg hψ.le h0
  obtain ⟨hs1, hs2⟩ := WindowEstimates.lemmaE1_k_sin_small hx0
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := ψ₀ * flatStep s)
  have hc2 := WindowEstimates.cos_le_taylor_four (ψ₀ * flatStep s)
  have e1 : ψ₀ * flatStep s * (1 - (ψ₀ * flatStep s) ^ 2 / 6)
      = flatStep s * (1 - ψ₀ ^ 2 * flatStep s ^ 2 / 6) * ψ₀ := by ring
  have e2 : ψ₀ * flatStep s * (1 - (ψ₀ * flatStep s) ^ 2 / 6 + (ψ₀ * flatStep s) ^ 4 / 120)
      = flatStep s * (1 - ψ₀ ^ 2 * flatStep s ^ 2 / 6 + ψ₀ ^ 4 * flatStep s ^ 4 / 120) * ψ₀ := by
    ring
  have e3 : (ψ₀ * flatStep s) ^ 2 / 2 = ψ₀ ^ 2 * flatStep s ^ 2 / 2 := by ring
  have e4 : (ψ₀ * flatStep s) ^ 4 / 24 = ψ₀ ^ 4 * flatStep s ^ 4 / 24 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hψ, ← e1]
    exact hs1
  · rw [div_le_iff₀ hψ, ← e2]
    exact hs2
  · rw [← e3]
    exact hc1
  · rw [← e3, ← e4]
    exact hc2

/-- Time derivatives of the two inputs `sin (ψ₀ flatStep s) / ψ₀` and `cos (ψ₀ flatStep s)`. -/
theorem preTimeInputs_hasDerivAt {ψ₀ : ℝ} (hψ : 0 < ψ₀) (s : ℝ) :
    HasDerivAt (fun s ↦ sin (ψ₀ * flatStep s) / ψ₀) (cos (ψ₀ * flatStep s) * deriv flatStep s) s ∧
    HasDerivAt (fun s ↦ cos (ψ₀ * flatStep s))
      (-(ψ₀ ^ 2) * (sin (ψ₀ * flatStep s) / ψ₀) * deriv flatStep s) s := by
  have hH : HasDerivAt flatStep (deriv flatStep s) s :=
    (ReducedSystem.flatStep_hasDerivAt_aux s).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s ↦ ψ₀ * flatStep s) (ψ₀ * deriv flatStep s) s := hH.const_mul ψ₀
  have hk : ψ₀ ^ 2 / ψ₀ = ψ₀ := by rw [pow_two, mul_div_cancel_right₀ _ hψ.ne']
  constructor
  · refine (h1.sin.div_const ψ₀).congr_deriv ?_
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hψ.ne']
  · refine h1.cos.congr_deriv ?_
    calc -sin (ψ₀ * flatStep s) * (ψ₀ * deriv flatStep s)
        = -(ψ₀ ^ 2 / ψ₀) * sin (ψ₀ * flatStep s) * deriv flatStep s := by rw [hk]; ring
      _ = -(ψ₀ ^ 2) * (sin (ψ₀ * flatStep s) / ψ₀) * deriv flatStep s := by ring

/-- From tube bounds to windows. If `C`, `Φ` and `r` stay between given walls, `hiC tan ψ₀ / ψ₀ < 1`
on `[1, sLo]`, `loC(sHi) ≥ 1`, `[sLo, sHi] ⊆ [1.90026, 1.90748]`, the walls of `Φ` and `r` meet the
window ranges on `[sLo, sHi]` and `hir ≤ 0.32` on `[1/2, sHi]`, then the crossing clause holds and
`r ≤ 0.32` up to the crossing (W6). -/
theorem crossing_W6_of_tube {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl ReducedSystem.Dressing.trivial)
    (loC hiC loΦ hiΦ lor hir : ℝ → ℝ) (sLo sHi sEnd Thi : ℝ)
    (hT : tan ψ₀ / ψ₀ ≤ Thi)
    (htubeC : ∀ s ∈ Icc 0 R.sv, s ≤ sEnd → loC s ≤ (R.x s).C ∧ (R.x s).C ≤ hiC s)
    (htubeΦ : ∀ s ∈ Icc 0 R.sv, s ≤ sEnd → loΦ s ≤ (R.x s).Φ ∧ (R.x s).Φ ≤ hiΦ s)
    (htuber : ∀ s ∈ Icc (1 / 2 : ℝ) R.sv, s ≤ sEnd →
      lor s ≤ (R.x s).V / (R.x s).Θ ∧ (R.x s).V / (R.x s).Θ ≤ hir s)
    (hlo : ∀ s ∈ Icc 1 sLo, hiC s * Thi < 1) (hhi : 1 ≤ loC sHi)
    (h12 : sLo ≤ sHi) (hend : sHi ≤ sEnd)
    (hwin_s : (1.90026 : ℝ) ≤ sLo ∧ sHi ≤ 1.90748)
    (hwin_σ : ∀ s ∈ Icc sLo sHi, (1.40024 : ℝ) ≤ loΦ s ∧ hiΦ s * Thi ≤ 1.40752)
    (hwin_r : ∀ s ∈ Icc sLo sHi, (0.29240 : ℝ) ≤ lor s ∧ hir s ≤ 0.29652)
    (hW6 : ∀ s ∈ Icc (1 / 2 : ℝ) sHi, hir s ≤ 0.32) :
    (R.sv ∈ Icc (1.90026 : ℝ) 1.90748 ∧ coastSigma ψ₀ (R.x R.sv) ∈ Icc (1.40024 : ℝ) 1.40752 ∧
      (R.x R.sv).V / (R.x R.sv).Θ ∈ Icc (0.29240 : ℝ) 0.29652) ∧
    (∀ s ∈ Icc 0 R.sv, (R.x s).V / (R.x s).Θ ≤ 0.32) := by
  have h1 : 1 ≤ sLo := by linarith
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hc₀ := hB.c₀_mem.1
  obtain ⟨_, -⟩ := preRun_crossing_facts ⟨hB, hΘ₀⟩ R
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hΦnn, hCge, -⟩ := preRun_components ⟨hB, hΘ₀⟩ R
  obtain ⟨-, hT1, -⟩ := ReducedSystem.flat_E1g_smallD_tau_aux hψ hB.ψ₀_le
  have hlo' : sLo < R.sv := by
    refine sv_gt_of_subcritical ⟨hB, hΘ₀⟩ R (fun s hs hsv ↦ ?_)
    have hs0 : 0 ≤ s := by linarith [hs.1]
    obtain ⟨-, hC⟩ := htubeC s ⟨hs0, hsv⟩ (by linarith [hs.2])
    have hCnn : 0 ≤ (R.x s).C := (mul_nonneg hψ.le hc₀).trans (hCge s ⟨hs0, hsv⟩)
    calc (R.x s).C * (tan ψ₀ / ψ₀) ≤ hiC s * (tan ψ₀ / ψ₀) :=
          mul_le_mul_of_nonneg_right hC (by linarith)
      _ ≤ hiC s * Thi := mul_le_mul_of_nonneg_left hT (hCnn.trans hC)
      _ < 1 := hlo s hs
  have hhi' : R.sv ≤ sHi := by
    refine sv_le_of_one_le_C ⟨hB, hΘ₀⟩ R (h1.trans h12) (fun hlt ↦ ?_)
    obtain ⟨hC, -⟩ := htubeC sHi ⟨by linarith, hlt.le⟩ hend
    exact hhi.trans hC
  have hsvI : R.sv ∈ Icc sLo sHi := ⟨hlo'.le, hhi'⟩
  have hsvE : R.sv ≤ sEnd := hhi'.trans hend
  have hsv0 : R.sv ∈ Icc 0 R.sv := ⟨R.sv_pos.le, le_rfl⟩
  refine ⟨⟨⟨by linarith [hwin_s.1], by linarith [hwin_s.2]⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨hl, hh⟩ := htubeΦ R.sv hsv0 hsvE
    obtain ⟨wl, wh⟩ := hwin_σ R.sv hsvI
    have hΦ := hΦnn R.sv hsv0
    change (R.x R.sv).Φ * tan ψ₀ / ψ₀ ∈ Icc (1.40024 : ℝ) 1.40752
    rw [mul_div_assoc]
    constructor
    · calc (1.40024 : ℝ) ≤ loΦ R.sv := wl
        _ ≤ (R.x R.sv).Φ := hl
        _ = (R.x R.sv).Φ * 1 := (mul_one _).symm
        _ ≤ (R.x R.sv).Φ * (tan ψ₀ / ψ₀) := mul_le_mul_of_nonneg_left hT1 hΦ
    · calc (R.x R.sv).Φ * (tan ψ₀ / ψ₀) ≤ hiΦ R.sv * (tan ψ₀ / ψ₀) :=
            mul_le_mul_of_nonneg_right hh (by linarith)
        _ ≤ hiΦ R.sv * Thi := mul_le_mul_of_nonneg_left hT (hΦ.trans hh)
        _ ≤ 1.40752 := wh
  · have h12' : (1 / 2 : ℝ) ≤ R.sv := by linarith
    obtain ⟨hl, hh⟩ := htuber R.sv ⟨h12', le_rfl⟩ hsvE
    obtain ⟨wl, wh⟩ := hwin_r R.sv hsvI
    exact ⟨wl.trans hl, hh.trans wh⟩
  · intro s hs
    obtain ⟨-, -, -, -, -, hhalf⟩ := preRun_half ⟨hB, hΘ₀⟩ R
    rcases le_or_gt s (1 / 2) with hle | hlt
    · exact (hhalf s ⟨hs.1, hle⟩).trans (by norm_num)
    · obtain ⟨-, hh⟩ := htuber s ⟨hlt.le, hs.2⟩ (hs.2.trans hsvE)
      exact hh.trans (hW6 s ⟨hlt.le, hs.2.trans hhi'⟩)

end BoussinesqBlowup.Num
