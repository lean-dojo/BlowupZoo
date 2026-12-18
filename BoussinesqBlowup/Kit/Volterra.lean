/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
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
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Sheaves.Init

/-!
# Volterra equations

Local existence for `x'(t) = G(t, x)` where the right side may read the whole past of `x`.
`VolterraAdm` describes the admissible curves, which follow a given history `h` on `[a, t₀]`, are
continuous and stay in a set `S` on `[t₀, T]`, and `IsVolterraField` asks that `G` be bounded by
`M`, continuous in time, and Lipschitz with constant `L` in the supremum of the difference of two
pasts. `volterra_exists_local` finds a solution in the ball of radius `r` about `h t₀` when
`M (T - t₀) ≤ r` and `L (T - t₀) < 1`, by the contraction mapping theorem in the form
`ContractingWith.exists_fixedPoint'` of Mathlib.
-/

public section

noncomputable section
open Real Set Metric Filter Topology

namespace BoussinesqBlowup.Kit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An admissible curve for the Volterra equation: equal to the history `h` on `[a, t₀]`,
continuous on `[a, T]`, and inside `S` on `[t₀, T]`. -/
structure VolterraAdm (a t₀ T : ℝ) (h : ℝ → E) (S : Set E) (f : ℝ → E) : Prop where
  /-- The curve follows the history on `[a, t₀]`. -/
  hist : ∀ s ∈ Icc a t₀, f s = h s
  /-- The curve is continuous on `[a, T]`. -/
  cont : ContinuousOn f (Icc a T)
  /-- The curve stays in `S` on `[t₀, T]`. -/
  mem : ∀ s ∈ Icc t₀ T, f s ∈ S

/-- The right side `G` of a Volterra equation, read on admissible curves, is Lipschitz with constant
`L` in the supremum of the difference of two pasts, bounded by `M`, and continuous in time. -/
structure IsVolterraField (G : ℝ → (ℝ → E) → E) (a t₀ T : ℝ) (h : ℝ → E) (S : Set E)
    (L M : ℝ) : Prop where
  /-- If two admissible curves differ by at most `C` on `[t₀, t]`, their right sides at `t` differ
  by at most `L C`. -/
  lipschitz : ∀ f g : ℝ → E, VolterraAdm a t₀ T h S f → VolterraAdm a t₀ T h S g →
    ∀ t ∈ Icc t₀ T, ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖f s - g s‖ ≤ C) → ‖G t f - G t g‖ ≤ L * C
  /-- The right side is bounded by `M` along every admissible curve. -/
  bounded : ∀ f : ℝ → E, VolterraAdm a t₀ T h S f → ∀ t ∈ Icc t₀ T, ‖G t f‖ ≤ M
  /-- The right side is continuous in time along every admissible curve. -/
  cont : ∀ f : ℝ → E, VolterraAdm a t₀ T h S f → ContinuousOn (fun t ↦ G t f) (Icc t₀ T)

omit [NormedSpace ℝ E] in
/-- An admissible curve stays admissible on a shorter interval and a larger set. -/
theorem VolterraAdm.mono {a t₀ T T' : ℝ} {h : ℝ → E} {S S' : Set E} {f : ℝ → E}
    (hf : VolterraAdm a t₀ T h S f) (hT' : T' ≤ T) (hS : S ⊆ S') : VolterraAdm a t₀ T' h S' f := by
  exact ⟨hf.hist, hf.cont.mono (Icc_subset_Icc_right hT'), fun s hs ↦
      hS (hf.mem s ⟨hs.1, hs.2.trans hT'⟩)⟩

omit [NormedSpace ℝ E] in
/-- A Volterra field stays one on a smaller set and with larger constants. -/
theorem IsVolterraField.mono {G : ℝ → (ℝ → E) → E} {a t₀ T : ℝ} {h : ℝ → E} {S S' : Set E}
    {L M L' M' : ℝ}
    (hG : IsVolterraField G a t₀ T h S L M) (hS : S' ⊆ S) (hL : L ≤ L') (hM : M ≤ M') :
    IsVolterraField G a t₀ T h S' L' M' := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hf hg t ht C hC
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨le_rfl, ht.1⟩)
    exact (hG.lipschitz f g (hf.mono le_rfl hS) (hg.mono le_rfl hS) t ht C hC).trans
      (mul_le_mul_of_nonneg_right hL hC0)
  · intro f hf t ht
    exact (hG.bounded f (hf.mono le_rfl hS) t ht).trans hM
  · intro f hf
    exact hG.cont f (hf.mono le_rfl hS)

/-- Local existence for a Volterra equation: for a history `h` continuous on `[a, t₀]` and a right
side that is a Volterra field on the ball of radius `r` about `h t₀`, there is an admissible
solution of `x' = G(t, x)` on `[t₀, T]` when `M (T - t₀) ≤ r` and `L (T - t₀) < 1`. -/
theorem volterra_exists_local [CompleteSpace E] {G : ℝ → (ℝ → E) → E} {a t₀ T : ℝ}
    {h : ℝ → E} {r L M : ℝ}
    (ha : a ≤ t₀) (hT : t₀ ≤ T) (hh : ContinuousOn h (Icc a t₀)) (hr : 0 ≤ r)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hG : IsVolterraField G a t₀ T h (closedBall (h t₀) r) L M) (hMT : M * (T - t₀) ≤ r)
    (hLT : L * (T - t₀) < 1) :
    ∃ f : ℝ → E, VolterraAdm a t₀ T h (closedBall (h t₀) r) f ∧
      ∀ t ∈ Icc t₀ T, HasDerivWithinAt f (G t f) (Icc t₀ T) t := by
  classical
  have ht₀mem : t₀ ∈ Icc t₀ T := left_mem_Icc.2 hT
  set x₀ : Icc t₀ T := ⟨t₀, ht₀mem⟩ with hx₀
  set ext : C(Icc t₀ T, E) → ℝ → E :=
    fun u s ↦ h (min s t₀) + (u (projIcc t₀ T hT s) - u x₀) with hext
  have ext_hist : ∀ u, ∀ s ∈ Icc a t₀, ext u s = h s := by
    intro u s hs
    simp only [hext, min_eq_left hs.2, projIcc_of_le_left hT hs.2, hx₀, sub_self, add_zero]
  have ext_Icc : ∀ u : C(Icc t₀ T, E), u x₀ = h t₀ → ∀ s (hs : s ∈ Icc t₀ T), ext u s =
      u ⟨s, hs⟩ := by
    intro u hu s hs
    simp only [hext, min_eq_right hs.1, projIcc_of_mem hT hs, hu]
    abel
  have ext_cont : ∀ u, ContinuousOn (ext u) (Icc a T) := by
    intro u
    apply ContinuousOn.add
    · exact hh.comp (continuous_id.min continuous_const).continuousOn
        (fun s hs ↦ ⟨le_min hs.1 ha, min_le_right _ _⟩)
    · exact ((u.continuous.comp continuous_projIcc).sub continuous_const).continuousOn
  set X₁ : Set C(Icc t₀ T, E) := {u | u x₀ = h t₀ ∧ ∀ x, u x ∈ closedBall (h t₀) r} with hX₁
  have adm : ∀ u ∈ X₁, VolterraAdm a t₀ T h (closedBall (h t₀) r) (ext u) := by
    intro u hu
    refine ⟨ext_hist u, ext_cont u, fun s hs ↦ ?_⟩
    rw [ext_Icc u hu.1 s hs]
    exact hu.2 _
  have hclosed : IsClosed X₁ := by
    have : X₁ = {u : C(Icc t₀ T, E) | u x₀ = h t₀} ∩ ⋂ x, {u | u x ∈ closedBall (h t₀) r} := by
      ext u; simp [hX₁]
    rw [this]
    exact (isClosed_eq (continuous_eval_const x₀) continuous_const).inter
      (isClosed_iInter fun x ↦ isClosed_closedBall.preimage (continuous_eval_const x))
  have hii : ∀ u ∈ X₁, ∀ x ∈ Icc t₀ T,
      IntervalIntegrable (fun s ↦ G s (ext u)) MeasureTheory.volume t₀ x := by
    intro u hu x hx
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.1]
    exact (hG.cont _ (adm u hu)).mono (Icc_subset_Icc_right hx.2)
  have prim_cont : ∀ u ∈ X₁,
      Continuous (fun t : Icc t₀ T ↦ h t₀ + ∫ s in t₀..(t : ℝ), G s (ext u)) := by
    intro u hu
    have hc : ContinuousOn (fun t ↦ ∫ s in t₀..t, G s (ext u)) (Icc t₀ T) := by
      have := intervalIntegral.continuousOn_primitive_interval' (hii u hu T ⟨hT, le_rfl⟩)
        (by rw [uIcc_of_le hT]; exact ht₀mem)
      rwa [uIcc_of_le hT] at this
    exact continuous_const.add (hc.comp_continuous continuous_subtypeVal (fun t ↦ t.property))
  set Φ : C(Icc t₀ T, E) → C(Icc t₀ T, E) := fun u ↦
    if hu :
      u ∈ X₁ then ⟨fun t ↦ h t₀ + ∫ s in t₀..(t : ℝ), G s (ext u), prim_cont u hu⟩ else u with hΦ
  have Φ_apply : ∀ u (_ : u ∈ X₁) (t : Icc t₀ T), Φ u t = h t₀ + ∫ s in t₀..(t : ℝ),
      G s (ext u) := by
    intro u hu t
    simp only [hΦ, dite_eq_left hu]
    rfl
  have hmaps : MapsTo Φ X₁ X₁ := by
    intro u hu
    refine ⟨by rw [Φ_apply u hu, hx₀]; simp, fun x ↦ ?_⟩
    rw [Φ_apply u hu, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    calc ‖∫ s in t₀..(x : ℝ), G s (ext u)‖ ≤ M * |(x : ℝ) - t₀| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro s hs
          rw [uIoc_of_le x.property.1] at hs
          exact hG.bounded _ (adm u hu) s ⟨hs.1.le, hs.2.trans x.property.2⟩
      _ ≤ M * (T - t₀) := by
          rw [abs_of_nonneg (sub_nonneg.2 x.property.1)]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right x.property.2 _) hM
      _ ≤ r := hMT
  have hlipΦ : ∀ u ∈ X₁, ∀ v ∈ X₁, dist (Φ u) (Φ v) ≤ L * (T - t₀) * dist u v := by
    intro u hu v hv
    rw [ContinuousMap.dist_le (by positivity)]
    intro x
    rw [Φ_apply u hu, Φ_apply v hv, dist_eq_norm, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hii u hu x x.property) (hii v hv x x.property)]
    calc ‖∫ s in t₀..(x : ℝ), (G s (ext u) - G s (ext v))‖ ≤ (L * dist u v) * |(x : ℝ) - t₀| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro s hs
          rw [uIoc_of_le x.property.1] at hs
          have hs' : s ∈ Icc t₀ T := ⟨hs.1.le, hs.2.trans x.property.2⟩
          apply hG.lipschitz _ _ (adm u hu) (adm v hv) s hs' (dist u v)
          intro s' hs'2
          have hs'T : s' ∈ Icc t₀ T := ⟨hs'2.1, hs'2.2.trans hs'.2⟩
          rw [ext_Icc u hu.1 s' hs'T, ext_Icc v hv.1 s' hs'T, ← dist_eq_norm]
          exact ContinuousMap.dist_apply_le_dist _
      _ ≤ L * (T - t₀) * dist u v := by
          rw [abs_of_nonneg (sub_nonneg.2 x.property.1)]
          have h1 : (x : ℝ) - t₀ ≤ T - t₀ := sub_le_sub_right x.property.2 _
          have h2 : 0 ≤ L * dist u v := mul_nonneg hL dist_nonneg
          nlinarith [h1, h2]
  set K : NNReal := ⟨L * (T - t₀), mul_nonneg hL (sub_nonneg.2 hT)⟩
  have hcontr : ContractingWith K (hmaps.restrict Φ X₁ X₁) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    · rw [← NNReal.coe_lt_coe]
      exact hLT
    · rw [Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply, Subtype.dist_eq]
      exact hlipΦ u u.property v v.property
  set u₀ : C(Icc t₀ T, E) := ContinuousMap.const _ (h t₀)
  have hu₀ : u₀ ∈ X₁ := ⟨rfl, fun _ ↦ mem_closedBall_self hr⟩
  obtain ⟨u, huX, hfix, -, -⟩ :=
    ContractingWith.exists_fixedPoint' hclosed.isComplete hmaps hcontr hu₀ (edist_ne_top _ _)
  refine ⟨ext u, adm u huX, fun t ht ↦ ?_⟩
  have hGc : ContinuousOn (fun s ↦ G s (ext u)) (Icc t₀ T) := hG.cont _ (adm u huX)
  have key : HasDerivWithinAt (fun t ↦ h t₀ + ∫ s in t₀..t, G s (ext u)) (G t (ext u))
      (Icc t₀ T) t := by
    apply HasDerivWithinAt.const_add
    have : Fact (t ∈ Icc t₀ T) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right (hii u huX t ht)
      (hGc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hGc t ht)
  refine key.congr_of_mem (fun s hs ↦ ?_) ht
  rw [ext_Icc u huX.1 s hs, show u ⟨s, hs⟩ = Φ u ⟨s, hs⟩ by rw [hfix.eq], Φ_apply u huX]

end BoussinesqBlowup.Kit
