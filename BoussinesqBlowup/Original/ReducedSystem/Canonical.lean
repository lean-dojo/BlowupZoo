/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Kit.ODE

public import BoussinesqBlowup.Original.Reduced
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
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
# Comparison bounds for a Riccati equation

Lower bounds for a scalar function `r` with `r' = f - r^2 / m` or `r' ≥ A - B r^2`, the form of the
Riccati equation that the ratio `r = V / Θ` of a stage satisfies. `running_min` keeps `r` above any
level that starts below it and stays below the running equilibrium `sqrt(f m)`, `tanh_subsolution`
compares `r` with the explicit solution `sqrt(A / B) tanh(sqrt(A B) (s - a))` started at zero, and
`reciprocal_growth` gives `r(s) ≥ r(a) / (1 + B r(a) (s - a))` when `r' ≥ -B r^2`.

These are the elementary comparison steps of `flat_dressed_slope_floor` in
`BoussinesqBlowup.StageStep.Landing.Selection.SlopeFloor`, which bounds the ratio `r` from below up
to the crossing of a dressed stage.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.ReducedSystem

/-- Barrier for a Riccati equation. Let `r ≥ 0` be continuous on `[a, b]` with `r' = f - r^2 / m`
and `m > 0`. A level `ρ` with `ρ ≤ r(a)` and `ρ ≤ sqrt(f u m u)` for all `u` in `[a, s]` stays below
`r` at `s`. -/
theorem running_min (r f m : ℝ → ℝ) (a b : ℝ) (hcont : ContinuousOn r (Icc a b))
    (hder : ∀ s ∈ Ioo a b, HasDerivAt r (f s - r s ^ 2 / m s) s)
    (hm : ∀ s ∈ Icc a b, 0 < m s) (hr : ∀ s ∈ Icc a b, 0 ≤ r s) :
    ∀ s ∈ Icc a b, ∀ ρ : ℝ, ρ ≤ r a → (∀ u ∈ Icc a s, ρ ≤ Real.sqrt (f u * m u)) → ρ ≤ r s := by
  intro s hs ρ hρa hρeq
  rcases le_or_gt ρ 0 with hρ0 | hρ0
  · exact hρ0.trans (hr s hs)
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
  have hPc : ContinuousOn (fun u ↦ ρ - r u) (Icc a s) := continuousOn_const.sub (hcont.mono hsub)
  have hPa : ρ - r a ≤ 0 := by linarith
  have hP : ∀ t ∈ Ioo a s, 0 < ρ - r t → ρ - r t < ρ →
      HasDerivAt (fun u ↦ ρ - r u) (-(f t - r t ^ 2 / m t)) t ∧ -(f t - r t ^ 2 / m t) ≤ 0 := by
    intro t ht h1 h2
    have htb : t ∈ Ioo a b := ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩
    have htI : t ∈ Icc a b := ⟨ht.1.le, htb.2.le⟩
    refine ⟨by simpa using (hder t htb).const_sub ρ, ?_⟩
    have hmt := hm t htI
    have hsq : ρ ≤ Real.sqrt (f t * m t) := hρeq t ⟨ht.1.le, ht.2.le⟩
    have hfm : ρ ^ 2 ≤ f t * m t := by
      by_contra hlt
      push Not at hlt
      have : Real.sqrt (f t * m t) < ρ := by
        rcases le_or_gt (f t * m t) 0 with hn | hp
        · rw [Real.sqrt_eq_zero'.2 hn]; exact hρ0
        · calc Real.sqrt (f t * m t) < Real.sqrt (ρ ^ 2) := Real.sqrt_lt_sqrt hp.le hlt
            _ = ρ := Real.sqrt_sq hρ0.le
      linarith
    have hr2 : r t ^ 2 < ρ ^ 2 := by nlinarith
    have : r t ^ 2 / m t < f t := by
      rw [div_lt_iff₀ hmt]; nlinarith
    linarith
  have := Kit.scalar_comparison_barrier_aux hρ0 hPc hPa hP s ⟨hs.1, le_rfl⟩
  linarith

/-- The derivative of `tanh` at `x` is `1 - tanh(x)^2`. -/
private theorem tanh_subsolution_aux_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have heq : Real.sinh / Real.cosh = Real.tanh := by
    funext y; simp [Real.tanh_eq_sinh_div_cosh]
  rw [heq] at h
  apply h.congr_deriv
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  field_simp

/-- For `A', B > 0` the function `y(u) = sqrt(A' / B) tanh(sqrt(A' B) (u - c))` solves
`y' = A' - B y^2`, the comparison solution in `tanh_subsolution`. -/
private theorem tanh_subsolution_aux_y (A' B c : ℝ) (hA : 0 < A') (hB : 0 < B) (s : ℝ) :
    HasDerivAt (fun u ↦ Real.sqrt (A' / B) * Real.tanh (Real.sqrt (A' * B) * (u - c)))
      (A' - B * (Real.sqrt (A' / B) * Real.tanh (Real.sqrt (A' * B) * (s - c))) ^ 2) s := by
  have h1 : HasDerivAt (fun u ↦ Real.sqrt (A' * B) * (u - c)) (Real.sqrt (A' * B)) s := by cas
  have h2' := (tanh_subsolution_aux_tanh (Real.sqrt (A' * B) * (s - c))).comp s h1
  have h2 : HasDerivAt (fun u ↦ Real.tanh (Real.sqrt (A' * B) * (u - c)))
      ((1 - Real.tanh (Real.sqrt (A' * B) * (s - c)) ^ 2) * Real.sqrt (A' * B)) s := by
    simpa only [Function.comp_def] using h2'
  have h3 := h2.const_mul (Real.sqrt (A' / B))
  apply h3.congr_deriv
  set T := Real.tanh (Real.sqrt (A' * B) * (s - c))
  have hs1 : Real.sqrt (A' / B) * Real.sqrt (A' * B) = A' := by
    rw [← Real.sqrt_mul (div_nonneg hA.le hB.le)]
    have : A' / B * (A' * B) = A' ^ 2 := by field_simp
    rw [this, Real.sqrt_sq hA.le]
  have hs2 : Real.sqrt (A' / B) ^ 2 = A' / B := Real.sq_sqrt (div_nonneg hA.le hB.le)
  symm
  calc A' - B * (Real.sqrt (A' / B) * T) ^ 2 = A' - B * (Real.sqrt (A' / B) ^ 2) * T ^ 2 := by ring
    _ = A' - A' * T ^ 2 := by rw [hs2]; field_simp
    _ = (Real.sqrt (A' / B) * Real.sqrt (A' * B)) * (1 - T ^ 2) := by rw [hs1]; ring
    _ = Real.sqrt (A' / B) * ((1 - T ^ 2) * Real.sqrt (A' * B)) := by ring

/-- A continuous `r` on `[a, b]` with `r(a) ≥ 0` and `r' ≥ A - B r^2`, `A, B > 0`, stays nonnegative
on `[a, b]`. It is the first step of `tanh_subsolution`. -/
private theorem tanh_subsolution_aux_nonneg (r r' : ℝ → ℝ) (A B a b : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hcont : ContinuousOn r (Icc a b)) (hder : ∀ s ∈ Ioo a b, HasDerivAt r (r' s) s)
    (hineq : ∀ s ∈ Ioo a b, A - B * r s ^ 2 ≤ r' s) (h0 : 0 ≤ r a) :
    ∀ s ∈ Icc a b, 0 ≤ r s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s1, hs1, hrs1⟩ := hcon
  set S : Set ℝ := Icc a s1 ∩ r ⁻¹' (Ici 0)
  have haS : a ∈ S := ⟨⟨le_rfl, hs1.1⟩, h0⟩
  have hSbdd : BddAbove S := ⟨s1, fun s hs ↦ hs.1.2⟩
  have hSclosed : IsClosed S :=
    (hcont.mono (Icc_subset_Icc le_rfl hs1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  set s0 := sSup S
  have hs0S : s0 ∈ S := hSclosed.csSup_mem ⟨a, haS⟩ hSbdd
  have has0 : a ≤ s0 := le_csSup hSbdd haS
  have hs0s1 : s0 ≤ s1 := hs0S.1.2
  have hr0 : 0 ≤ r s0 := hs0S.2
  have hlt : s0 < s1 := lt_of_le_of_ne hs0s1 (fun h ↦ by rw [h] at hr0; linarith)
  have hneg : ∀ s, s0 < s → s ≤ s1 → r s < 0 := by
    intro s h1 h2
    by_contra hh
    push Not at hh
    have hsS : s ∈ S := ⟨⟨le_trans has0 h1.le, h2⟩, hh⟩
    have := le_csSup hSbdd hsS
    linarith
  have hs0I : s0 ∈ Icc a b := ⟨has0, le_trans hs0s1 hs1.2⟩
  have hcs0 := hcont s0 hs0I
  have hr00 : r s0 = 0 := by
    by_contra hne
    have hpos : 0 < r s0 := lt_of_le_of_ne hr0 (Ne.symm hne)
    obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuousWithinAt_iff.mp hcs0) (r s0) hpos
    set s := min (s0 + δ / 2) s1
    have hs_gt : s0 < s := lt_min (by linarith) hlt
    have hs_le : s ≤ s1 := min_le_right _ _
    have hsI : s ∈ Icc a b := ⟨by linarith, le_trans hs_le hs1.2⟩
    have hdist : dist s s0 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      have : s ≤ s0 + δ / 2 := min_le_left _ _
      linarith
    have h3 := hδ' hsI hdist
    rw [Real.dist_eq, abs_lt] at h3
    have hrs := hneg s hs_gt hs_le
    linarith [h3.1]
  set ρ := Real.sqrt (A / B) with hρ
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr (div_pos hA hB)
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuousWithinAt_iff.mp hcs0) ρ hρpos
  set s2 := min (s0 + δ / 2) s1
  have h20 : s0 < s2 := lt_min (by linarith) hlt
  have h21 : s2 ≤ s1 := min_le_right _ _
  have h2b : s2 ≤ b := le_trans h21 hs1.2
  have hr2 : r s2 < 0 := hneg s2 h20 h21
  have hcont2 : ContinuousOn r (Icc s0 s2) := hcont.mono (Icc_subset_Icc has0 h2b)
  have hder2 : ∀ x ∈ Ioo s0 s2, HasDerivAt r (r' x) x :=
    fun x hx ↦ hder x ⟨lt_of_le_of_lt has0 hx.1, lt_of_lt_of_le hx.2 h2b⟩
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope r r' h20 hcont2 hder2
  have hξI : ξ ∈ Ioo a b := ⟨lt_of_le_of_lt has0 hξ.1, lt_of_lt_of_le hξ.2 h2b⟩
  have hslope_neg : r' ξ < 0 := by
    rw [hξeq, hr00]
    apply div_neg_of_neg_of_pos <;> linarith
  have hξdist : dist ξ s0 < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hξ.1])]
    have : s2 ≤ s0 + δ / 2 := min_le_left _ _
    linarith [hξ.2]
  have hrξ := hδ' ⟨hξI.1.le, hξI.2.le⟩ hξdist
  rw [hr00, Real.dist_eq, sub_zero] at hrξ
  have hsq : r ξ ^ 2 < A / B := by
    have h' : r ξ ^ 2 < ρ ^ 2 := by
      have := abs_lt.mp hrξ
      have hρ2 : |r ξ| ^ 2 < ρ ^ 2 := by
        apply pow_lt_pow_left₀ hrξ (abs_nonneg _) (by norm_num)
      rwa [sq_abs] at hρ2
    rw [hρ, Real.sq_sqrt (div_pos hA hB).le] at h'
    exact h'
  have hpos : 0 < A - B * r ξ ^ 2 := by
    have : B * r ξ ^ 2 < B * (A / B) := mul_lt_mul_of_pos_left hsq hB
    have hBA : B * (A / B) = A := by field_simp
    linarith
  linarith [hineq ξ hξI]

/-- Tanh lower bound. If `r` is continuous on `[a, b]`, `r(a) ≥ 0` and `r' ≥ A - B r^2` with
`A, B > 0`, then `r(b) ≥ sqrt(A / B) tanh(sqrt(A B) (b - a))`, the value at `b` of the exact
solution that starts at zero. -/
theorem tanh_subsolution (r r' : ℝ → ℝ) (A B a b : ℝ) (hA : 0 < A) (hB : 0 < B) (hab : a ≤ b)
    (hcont : ContinuousOn r (Icc a b)) (hder : ∀ s ∈ Ioo a b, HasDerivAt r (r' s) s)
    (hineq : ∀ s ∈ Ioo a b, A - B * r s ^ 2 ≤ r' s) (h0 : 0 ≤ r a) :
    Real.sqrt (A / B) * Real.tanh (Real.sqrt (A * B) * (b - a)) ≤ r b := by
  rcases eq_or_lt_of_le hab with hab' | hab'
  · subst hab'
    simp only [sub_self, mul_zero, tanh_zero]
    exact h0
  have hnn := tanh_subsolution_aux_nonneg r r' A B a b hA hB hcont hder hineq h0
  have htanh_cont : Continuous Real.tanh :=
    continuous_iff_continuousAt.mpr fun x ↦ (tanh_subsolution_aux_tanh x).continuousAt
  set g : ℝ → ℝ := fun ε ↦
    Real.sqrt ((A - ε) / B) * Real.tanh (Real.sqrt ((A - ε) * B) * (b - (a + ε))) with hg
  have hstep : ∀ ε, 0 < ε → ε < A → a + ε < b → g ε ≤ r b := by
    intro ε hε hεA hεb
    have hA' : 0 < A - ε := by linarith
    have hyder := fun u ↦ tanh_subsolution_aux_y (A - ε) B (a + ε) hA' hB u
    have key := image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun u ↦ Real.sqrt ((A - ε) / B) * Real.tanh (Real.sqrt ((A - ε) * B) * (u - (a + ε))))
      (f' := fun u ↦ (A - ε) - B *
        (Real.sqrt ((A - ε) / B) * Real.tanh (Real.sqrt ((A - ε) * B) * (u - (a + ε)))) ^ 2)
      (a := a + ε) (b := b) (B := r) (B' := r')
      (fun u _ ↦ (hyder u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hyder u).hasDerivWithinAt)
      (by
        have h1 : 0 ≤ r (a + ε) := hnn (a + ε) ⟨by linarith, hεb.le⟩
        simpa using h1)
      (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun u hu ↦ (hder u ⟨by linarith [hu.1], hu.2⟩).hasDerivWithinAt)
      (by grind)
      (x := b) ⟨hεb.le, le_rfl⟩
    have : g ε = Real.sqrt ((A - ε) / B) *
        Real.tanh (Real.sqrt ((A - ε) * B) * (b - (a + ε))) := rfl
    rw [this]
    exact key
  have hlim : Filter.Tendsto g (nhdsWithin 0 (Ioi 0))
      (nhds (Real.sqrt (A / B) * Real.tanh (Real.sqrt (A * B) * (b - a)))) := by
    have hc : ContinuousAt g 0 := by fun_prop
    have h2 := hc.tendsto
    have hg0 : g 0 = Real.sqrt (A / B) * Real.tanh (Real.sqrt (A * B) * (b - a)) := by grind
    rw [hg0] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  have hmem : Ioo (0 : ℝ) (min A (b - a)) ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    Ioo_mem_nhdsGT (lt_min hA (by linarith))
  filter_upwards [hmem] with ε hε
  exact hstep ε hε.1 (lt_of_lt_of_le hε.2 (min_le_left _ _))
    (by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)])

/-- The bound of `reciprocal_growth` under the extra hypothesis that `r` stays positive on the whole
interval, proved by bounding the derivative of `1 / r` by `B`. -/
private theorem reciprocal_growth_aux_pos (r r' : ℝ → ℝ) (B a b : ℝ) (hB : 0 ≤ B)
    (hcont : ContinuousOn r (Icc a b)) (hder : ∀ s ∈ Ioo a b, HasDerivAt r (r' s) s)
    (hineq : ∀ s ∈ Ioo a b, -B * r s ^ 2 ≤ r' s) (hpos : ∀ s ∈ Icc a b, 0 < r s) :
    ∀ s ∈ Icc a b, r a / (1 + B * r a * (s - a)) ≤ r s := by
  intro s hs
  have haI : a ∈ Icc a b := ⟨le_rfl, le_trans hs.1 hs.2⟩
  have hra : 0 < r a := hpos a haI
  have hrs : 0 < r s := hpos s hs
  set wf : ℝ → ℝ := fun u ↦ (r u)⁻¹ with hwf
  have hcontw : ContinuousOn wf (Icc a b) := hcont.inv₀ (fun u hu ↦ (hpos u hu).ne')
  have hderw : ∀ u ∈ Ioo a b, HasDerivAt wf (-(r' u) / (r u) ^ 2) u :=
    fun u hu ↦ (hder u hu).inv (hpos u ⟨hu.1.le, hu.2.le⟩).ne'
  have hbound : ∀ u ∈ interior (Icc a b), deriv wf u ≤ B := by
    rw [interior_Icc]
    intro u hu
    rw [(hderw u hu).deriv]
    have hru : 0 < r u := hpos u ⟨hu.1.le, hu.2.le⟩
    rw [div_le_iff₀ (by positivity)]
    linarith [hineq u hu]
  have hdiffw : DifferentiableOn ℝ wf (interior (Icc a b)) := by
    rw [interior_Icc]
    intro u hu
    exact (hderw u hu).differentiableAt.differentiableWithinAt
  have hmv := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcontw hdiffw hbound a haI s hs hs.1
  have hD : 0 < 1 + B * r a * (s - a) := by
    have : 0 ≤ B * r a * (s - a) := by
      apply mul_nonneg (mul_nonneg hB hra.le); linarith [hs.1]
    linarith
  rw [div_le_iff₀ hD]
  have h1 : (r s)⁻¹ ≤ (r a)⁻¹ + B * (s - a) := by simp only [hwf] at hmv; linarith
  have h2 : (r s)⁻¹ * (r s * r a) ≤ ((r a)⁻¹ + B * (s - a)) * (r s * r a) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : (r s)⁻¹ * (r s * r a) = r a := by field_simp
  have h4 : ((r a)⁻¹ + B * (s - a)) * (r s * r a) = r s * (1 + B * r a * (s - a)) := by grind
  linarith [h2, h3, h4]

/-- If `r(a) > 0`, `B ≥ 0` and `r' ≥ -B r^2` on `[a, b]`, then `r(s) ≥ r(a) / (1 + B r(a) (s - a))`
for every `s` in `[a, b]`. In particular `r` stays positive. -/
theorem reciprocal_growth (r r' : ℝ → ℝ) (B a b : ℝ) (hB : 0 ≤ B)
    (hcont : ContinuousOn r (Icc a b)) (hder : ∀ s ∈ Ioo a b, HasDerivAt r (r' s) s)
    (hineq : ∀ s ∈ Ioo a b, -B * r s ^ 2 ≤ r' s) (h0 : 0 < r a) :
    ∀ s ∈ Icc a b, r a / (1 + B * r a * (s - a)) ≤ r s := by
  by_cases hall : ∀ s ∈ Icc a b, 0 < r s
  · exact reciprocal_growth_aux_pos r r' B a b hB hcont hder hineq hall
  exfalso
  push Not at hall
  obtain ⟨s1, hs1, hrs1⟩ := hall
  set S0 : Set ℝ := Icc a b ∩ r ⁻¹' (Iic 0)
  have hS1 : s1 ∈ S0 := ⟨hs1, hrs1⟩
  have hbdd : BddBelow S0 := ⟨a, fun s hs ↦ hs.1.1⟩
  have hclosed : IsClosed S0 := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set s0 := sInf S0
  have hs0S : s0 ∈ S0 := hclosed.csInf_mem ⟨s1, hS1⟩ hbdd
  have has0 : a ≤ s0 := hs0S.1.1
  have hs0b : s0 ≤ b := hs0S.1.2
  have hr0 : r s0 ≤ 0 := hs0S.2
  have hne : a ≠ s0 := fun h ↦ by rw [← h] at hr0; linarith
  have hlt : a < s0 := lt_of_le_of_ne has0 hne
  have hposI : ∀ s ∈ Ico a s0, 0 < r s := by
    intro s hs
    by_contra hh
    push Not at hh
    have hsS : s ∈ S0 := ⟨⟨hs.1, le_trans hs.2.le hs0b⟩, hh⟩
    have := csInf_le hbdd hsS
    linarith [hs.2]
  set m0 := r a / (1 + B * r a * (b - a))
  have hDb : 0 < 1 + B * r a * (b - a) := by
    have : 0 ≤ B * r a * (b - a) := mul_nonneg (mul_nonneg hB h0.le) (by linarith)
    linarith
  have hm0pos : 0 < m0 := div_pos h0 hDb
  have hge : ∀ s' ∈ Ico a s0, m0 ≤ r s' := by
    intro s' hs'
    have hsub : Icc a s' ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith [hs'.2])
    have hpos' : ∀ u ∈ Icc a s', 0 < r u := fun u hu ↦ hposI u ⟨hu.1, lt_of_le_of_lt hu.2 hs'.2⟩
    have key := reciprocal_growth_aux_pos r r' B a s' hB (hcont.mono hsub)
      (fun u hu ↦ hder u ⟨hu.1, by linarith [hu.2, hs'.2]⟩)
      (fun u hu ↦ hineq u ⟨hu.1, by linarith [hu.2, hs'.2]⟩) hpos' s' ⟨hs'.1, le_rfl⟩
    have hD' : 0 < 1 + B * r a * (s' - a) := by cas
    have hcmp : m0 ≤ r a / (1 + B * r a * (s' - a)) := by
      apply div_le_div_of_nonneg_left h0.le hD'
      have : B * r a * (s' - a) ≤ B * r a * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [hs'.2]) (mul_nonneg hB h0.le)
      linarith
    linarith
  set T : Set ℝ := Icc a s0 ∩ r ⁻¹' (Ici m0)
  have hTclosed : IsClosed T :=
    (hcont.mono (Icc_subset_Icc le_rfl hs0b)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hIco : Ico a s0 ⊆ T := fun s hs ↦ ⟨⟨hs.1, hs.2.le⟩, hge s hs⟩
  have hcl : closure (Ico a s0) ⊆ T := closure_minimal hIco hTclosed
  rw [closure_Ico hne] at hcl
  have hs0T : s0 ∈ T := hcl ⟨has0, le_rfl⟩
  have : m0 ≤ r s0 := hs0T.2
  linarith

end BoussinesqBlowup.ReducedSystem
