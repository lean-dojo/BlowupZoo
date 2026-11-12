/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.KinematicsLip

public import BoussinesqBlowup.Evolution.Tower
public import BoussinesqBlowup.Layer.Regularity.RawCongr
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
import Mathlib.Topology.Sheaves.Init

/-!
# The tower fields of a recorded history

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `glue_hasDerivAt`: A function equal to `g` left of `a` and to `h` right of `a`, where `g` and `h`
  meet at `a` with the same one-sided derivative `d`, has derivative `d` at `a`.
* `oneTime_propagator`: If `Y' = A Y` on `[a, b]` with `Y t` invertible, then `Y t ∘ (Y s)⁻¹` is the
  propagator of `A`, and these propagators compose: `Φ(s, t) Φ(t, u) = Φ(s, u)`.
* `oneTime_propagator_continuousOn`: `(s, t) ↦ Y s ∘ (Y t)⁻¹` is continuous on `[a, b]²` when `Y` is
  continuous with invertible values.
* `Om0_of_ode`: If `q' = c sin g` on `[t₀, T₁]` and `q(t₀) = c ∫₀^t₀ sin g`, then `q(s) = c ∫₀^s sin
  g` on `[t₀, T₁]`.
* `glue_hasDerivWithinAt_Icc`: Gluing derivatives on `[a, c]` and `[c, b]`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer

variable (κ : ℝ) (Pr : Profiles)

/-- A function equal to `g` left of `a` and to `h` right of `a`, where `g` and `h` meet at `a` with
the same one-sided derivative `d`, has derivative `d` at `a`. -/
theorem glue_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g h u : ℝ → F) (a : ℝ)
    (d : F) (hg : HasDerivWithinAt g d (Iic a) a) (hh : HasDerivWithinAt h d (Ici a) a)
    (hga : g a = h a)
    (hul : ∀ t ≤ a, u t = g t) (hur : ∀ t, a ≤ t → u t = h t) : HasDerivAt u d a := by
  have h1 : HasDerivWithinAt u d (Iic a) a :=
    hg.congr (fun t ht ↦ hul t ht) (hul a le_rfl)
  have h2 : HasDerivWithinAt u d (Ici a) a :=
    hh.congr (fun t ht ↦ hur t ht) (by rw [hul a le_rfl, hga])
  have h3 := h1.union h2
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h3

/-- If `Y' = A Y` on `[a, b]` with `Y t` invertible, then `Y t ∘ (Y s)⁻¹` is the propagator of `A`,
and these propagators compose: `Φ(s, t) Φ(t, u) = Φ(s, u)`. -/
theorem oneTime_propagator (A Y : ℝ → (R2 →L[ℝ] R2)) (a b : ℝ)
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y ((A t).comp (Y t)) (Icc a b) t)
    (hU : ∀ t ∈ Icc a b, IsUnit (Y t)) :
    IsLinPropagator A (Icc a b) (fun t s ↦ (Y t).comp (Ring.inverse (Y s))) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b,
      ((Y s).comp (Ring.inverse (Y t))).comp ((Y t).comp (Ring.inverse (Y u))) =
        (Y s).comp (Ring.inverse (Y u))) := by
  have hinv : ∀ t ∈ Icc a b, (Ring.inverse (Y t)).comp (Y t) = ContinuousLinearMap.id ℝ R2 := by
    intro t ht
    have := Ring.inverse_mul_cancel (Y t) (hU t ht)
    rwa [ContinuousLinearMap.mul_def] at this
  have hinv' : ∀ t ∈ Icc a b, (Y t).comp (Ring.inverse (Y t)) = ContinuousLinearMap.id ℝ R2 := by
    intro t ht
    have := Ring.mul_inverse_cancel (Y t) (hU t ht)
    rwa [ContinuousLinearMap.mul_def] at this
  refine ⟨⟨fun s hs ↦ hinv' s hs, fun s _ t ht ↦ ?_⟩, fun s _ t ht u _ ↦ ?_⟩
  · have h := (hY t ht).clm_comp (hasDerivWithinAt_const t (Icc a b) (Ring.inverse (Y s)))
    simpa [ContinuousLinearMap.comp_assoc] using h
  · rw [ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc (Ring.inverse (Y t)), hinv t ht,
      ContinuousLinearMap.id_comp]

/-- `(s, t) ↦ Y s ∘ (Y t)⁻¹` is continuous on `[a, b]²` when `Y` is continuous with invertible
values. -/
theorem oneTime_propagator_continuousOn (Y : ℝ → (R2 →L[ℝ] R2)) (a b : ℝ)
    (hYc : ContinuousOn Y (Icc a b))
    (hU : ∀ t ∈ Icc a b, IsUnit (Y t)) :
    ContinuousOn (fun z : ℝ × ℝ ↦ (Y z.1).comp (Ring.inverse (Y z.2))) (Icc a b ×ˢ Icc a b) := by
  have h1 : ContinuousOn (fun z : ℝ × ℝ ↦ Y z.1) (Icc a b ×ˢ Icc a b) :=
    hYc.comp continuousOn_fst fun z hz ↦ hz.1
  have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ Ring.inverse (Y z.2)) (Icc a b ×ˢ Icc a b) :=
    inverse_continuousOn.comp (hYc.comp continuousOn_snd fun z hz ↦ hz.2) fun z hz ↦ hU z.2 hz.2
  exact h1.clm_comp h2

/-- If `q' = c sin g` on `[t₀, T₁]` and `q(t₀) = c ∫₀^t₀ sin g`, then `q(s) = c ∫₀^s sin g` on
`[t₀, T₁]`. This is the formula for the base vorticity driven by the stirrer angle `g`. -/
theorem Om0_of_ode (g q : ℝ → ℝ) (c t₀ T₁ : ℝ) (h0 : 0 ≤ t₀)
    (hg : ContinuousOn g (Icc 0 T₁)) (hq0 : q t₀ = c * ∫ τ in (0 : ℝ)..t₀, Real.sin (g τ))
    (hq : ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt q (c * Real.sin (g t)) (Icc t₀ T₁) t) :
    ∀ s ∈ Icc t₀ T₁, q s = c * ∫ τ in (0 : ℝ)..s, Real.sin (g τ) := by
  have hsg : ContinuousOn (fun τ ↦ Real.sin (g τ)) (Icc 0 T₁) :=
    Real.continuous_sin.comp_continuousOn hg
  set P : ℝ → ℝ := fun s ↦ c * ∫ τ in (0 : ℝ)..s, Real.sin (g τ) with hP
  have hPder : ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt P (c * Real.sin (g t)) (Icc t₀ T₁) t := by
    intro t ht
    have hint : ∀ u ∈ Icc 0 T₁, IntervalIntegrable (fun τ ↦ Real.sin (g τ)) volume 0 u := fun u hu ↦
      (hsg.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2)).intervalIntegrable
    have ht0 : t ∈ Icc 0 T₁ := ⟨h0.trans ht.1, ht.2⟩
    have hcw : ContinuousWithinAt (fun τ ↦ Real.sin (g τ)) (Icc 0 T₁) t := hsg t ht0
    have hmeas : StronglyMeasurableAtFilter (fun τ ↦ Real.sin (g τ)) (𝓝[Icc 0 T₁] t) volume :=
      hsg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have : Fact (t ∈ Icc 0 T₁) := ⟨ht0⟩
    have h1 : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin (g τ)) (Real.sin (g t))
        (Icc 0 T₁) t :=
      intervalIntegral.integral_hasDerivWithinAt_right (hint t ht0) hmeas hcw
    exact (h1.const_mul c).mono (Icc_subset_Icc_left h0)
  intro s hs
  have hqc : ContinuousOn q (Icc t₀ T₁) := fun t ht ↦ (hq t ht).continuousWithinAt
  have hPc : ContinuousOn P (Icc t₀ T₁) := fun t ht ↦ (hPder t ht).continuousWithinAt
  have key := constant_of_has_deriv_right_zero (f := fun t ↦ q t - P t) (a := t₀)
      (b := T₁) (hqc.sub hPc)
    (fun t ht ↦ by
      have h := (hq t (Ico_subset_Icc_self ht)).sub (hPder t (Ico_subset_Icc_self ht))
      rw [sub_self] at h
      exact h.mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)))
    s hs
  have hPt₀ : q t₀ - P t₀ = 0 := by rw [hq0]; simp [hP]
  simp only [hPt₀, sub_eq_zero] at key
  exact key

/-- Gluing derivatives on `[a, c]` and `[c, b]`. If `g` and `h` meet at `c` with equal derivatives
there and `u` is `g` up to `c` and `h` after it, then `u` has derivative `g'` or `h'` within
`[a, b]` on the matching side. -/
theorem glue_hasDerivWithinAt_Icc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g h u : ℝ → V)
    (g' h' : ℝ → V) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hg : ∀ t ∈ Icc a c, HasDerivWithinAt g (g' t) (Icc a c) t)
    (hh : ∀ t ∈ Icc c b, HasDerivWithinAt h (h' t) (Icc c b) t)
    (hgc : g c = h c) (hder : g' c = h' c) (hul : ∀ t ≤ c, u t = g t)
    (hur : ∀ t, c < t → u t = h t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt u (if t ≤ c then g' t else h' t) (Icc a b) t := by
  have hur' : ∀ t, c ≤ t → u t = h t := fun t ht ↦ by grind
  intro t ht
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    have h1 : HasDerivWithinAt g (g' t) (Icc a b) t :=
      (hg t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Iio c, Iio_mem_nhds hlt, fun y hy ↦
          ⟨hy.2.1, le_of_lt hy.1⟩⟩)
    refine h1.congr_of_eventuallyEq ?_ (hul t hlt.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with y hy using hul
        y (le_of_lt hy)
  · rw [ite_eq_left le_rfl]
    have h1 : HasDerivWithinAt u (g' t) (Icc a t) t :=
      (hg t ⟨hac, le_rfl⟩).congr (fun y hy ↦ hul y hy.2) (hul t le_rfl)
    have h2 : HasDerivWithinAt u (g' t) (Icc t b) t := by
      rw [hder]; exact (hh t ⟨le_rfl, hcb⟩).congr (fun y hy ↦ hur' y hy.1) (hur' t le_rfl)
    have h3 := h1.union h2
    rwa [Icc_union_Icc_eq_Icc hac hcb] at h3
  · rw [ite_eq_right (not_le.2 hgt)]
    have h1 : HasDerivWithinAt h (h' t) (Icc a b) t :=
      (hh t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Ioi c, Ioi_mem_nhds hgt, fun y hy ↦
          ⟨le_of_lt hy.1, hy.2.2⟩⟩)
    refine h1.congr_of_eventuallyEq ?_ (hur t hgt)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)] with y hy using hur y hy

end Tower
end Evolution
end BoussinesqBlowup
end
