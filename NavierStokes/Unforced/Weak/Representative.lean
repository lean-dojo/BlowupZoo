/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Weak.StatementsOrbit
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Powers.Basic

/-!
# A global continuous representative, and the change of time on null sets

A curve built from a weak profile is defined for almost every time, in self-similar time `σ` or in
physical time `t` with `σ = s₀ - log (1 - t)`. `Breakdown.WeakProfile.globalRepresentative_holds`
joins local continuous representatives: if a curve in `X` agrees almost everywhere on each `(a, b)`
with a function continuous there, it agrees almost everywhere with a continuous function on `ℝ`.
`Breakdown.WeakProfile.timeChangeNull_holds` and
`Breakdown.WeakProfile.physicalCurveMeasurable_holds` carry null sets and measurability through the
change of time. `NavierStokes.Unforced.Weak.Main` and
`NavierStokes.Unforced.CertTorus.TopStatements` use all three.

## Motivation

The curve built from a weak profile is defined for almost every time, and the argument passes
between self-similar time and physical time. Three facts of measure theory make this passage
sound. This module proves them. It serves the step from a weak profile to an orbit, for the
breakdown on `ℝ³` from a weak profile (question `unforced`).

## The idea

Two continuous functions on an open interval that agree almost everywhere agree everywhere. So
continuous representatives on overlapping intervals agree on the overlap, and the
representatives on the intervals `(-n, n)` join to one continuous function on `ℝ`. The change of
time `t ↦ s₀ - log(1 - t)` is a smooth bijection from `(-∞, 1)` onto `ℝ` with a smooth inverse,
so it maps null sets to null sets in both directions, and composition with it keeps
measurability; the dilation is jointly continuous, which gives the measurability of the
physical curve.

## Main results

* **general lemma** `Breakdown.WeakProfile.globalRepresentative_holds`: a curve in `X` that agrees
  almost everywhere, on each bounded open interval, with a function that is continuous on that
  interval agrees almost everywhere with a continuous function on `ℝ`. This is the proposition
  `GlobalRepresentative`.
* **general lemma** `Breakdown.WeakProfile.timeChangeNull_holds`: a property holds for almost every
  `σ` if and only if it holds at `s₀ - log(1 - t)` for almost every `t < 1`. This is the proposition
  `TimeChangeNull`.
* **general lemma** `Breakdown.WeakProfile.physicalCurveMeasurable_holds`: if `x` is measurable up
  to a null set, so is its physical curve on `(-∞, 1)`. This is the proposition
  `PhysicalCurveMeasurable`.

## Relations

Uses the propositions of `NavierStokes.Unforced.Weak.StatementsOrbit`. Used by
`NavierStokes.Unforced.Weak.Main` and `NavierStokes.Unforced.CertTorus.TopStatements`.

## What stays open

Nothing: the three lemmas are proved as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace Breakdown.WeakProfile

open Freq

private theorem eqOn_of_ae_interval (x : ℝ → X) (c : ℕ → ℝ → X)
    (hc : ∀ n : ℕ, ContinuousOn (c n) (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)) ∧
      ∀ᵐ σ ∂(volume.restrict (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1))), c n σ = x σ)
    {m n : ℕ} (hmn : m ≤ n) :
    EqOn (c m) (c n) (Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1)) := by
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hsub : Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1) ⊆ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have h2 : ∀ᵐ σ ∂(volume.restrict (Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1))), c n σ = x σ :=
    ae_restrict_of_ae_restrict_of_subset hsub (hc n).2
  have h3 : c m =ᵐ[volume.restrict (Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1))] c n := by
    filter_upwards [(hc m).2, h2] with σ h1 h2 using h1.trans h2.symm
  exact Measure.eqOn_open_of_ae_eq h3 isOpen_Ioo (hc m).1 ((hc n).1.mono hsub)

/-- A curve with a continuous representative on each bounded interval has a continuous
representative on `ℝ`. If for all `a < b` the curve `x` in `X` agrees almost everywhere on `(a, b)`
with a function continuous on `(a, b)`, then some continuous `w` on `ℝ` has `w σ = x σ` for almost
every `σ`. The proof picks representatives `c n` on `(-(n + 1), n + 1)`, which agree on overlaps
because continuous functions that agree almost everywhere on an open set agree there, and sets
`w σ = c ⌈|σ|⌉₊ σ`. -/
theorem globalRepresentative_holds : GlobalRepresentative := by
  intro x hx
  have hex : ∀ n : ℕ, ∃ c : ℝ → X, ContinuousOn c (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)) ∧
      ∀ᵐ σ ∂(volume.restrict (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1))), c σ = x σ :=
    fun n => hx _ _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  choose c hc using hex
  have hmem : ∀ σ : ℝ, σ ∈ Ioo (-((⌈|σ|⌉₊ : ℝ) + 1)) ((⌈|σ|⌉₊ : ℝ) + 1) := by
    intro σ
    have h1 : |σ| ≤ (⌈|σ|⌉₊ : ℝ) := Nat.le_ceil _
    constructor
    · linarith [neg_abs_le σ]
    · linarith [le_abs_self σ]
  have hagree : ∀ m n : ℕ, ∀ σ, σ ∈ Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1) →
      σ ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) → c m σ = c n σ := by
    intro m n σ hm hn
    rcases le_total m n with h | h
    · exact eqOn_of_ae_interval x c hc h hm
    · exact (eqOn_of_ae_interval x c hc h hn).symm
  refine ⟨fun σ => c ⌈|σ|⌉₊ σ, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro σ
    have hU : Ioo (-((⌈|σ|⌉₊ : ℝ) + 1)) ((⌈|σ|⌉₊ : ℝ) + 1) ∈ 𝓝 σ :=
      isOpen_Ioo.mem_nhds (hmem σ)
    have hcont : ContinuousAt (c ⌈|σ|⌉₊) σ := ((hc _).1).continuousAt hU
    refine hcont.congr ?_
    filter_upwards [hU] with τ hτ
    exact hagree _ _ τ hτ (hmem τ)
  · have hall : ∀ᵐ σ, ∀ n : ℕ, σ ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) → c n σ = x σ := by
      rw [ae_all_iff]
      intro n
      exact (ae_restrict_iff' measurableSet_Ioo).mp (hc n).2
    filter_upwards [hall] with σ hσ
    exact hσ _ (hmem σ)

/-- A property holds for almost every `σ` if and only if it holds at `s₀ - log(1 - t)` for almost
every `t < 1`. This is the proposition `TimeChangeNull`. -/
theorem timeChangeNull_holds : TimeChangeNull := by
  intro s₀ p
  rw [ae_restrict_iff' measurableSet_Iio, ae_iff, ae_iff]
  simp only [Classical.not_imp, mem_Iio]
  constructor
  · intro h
    have hd : DifferentiableOn ℝ (fun σ : ℝ => 1 - Real.exp (-(σ - s₀))) {a | ¬p a} :=
      (by fun_prop : Differentiable ℝ fun σ : ℝ => 1 - Real.exp (-(σ - s₀))).differentiableOn
    refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd h)
    rintro t ⟨ht, hp⟩
    exact ⟨s₀ - Real.log (1 - t), hp, one_sub_exp_neg_log_one_sub s₀ t ht⟩
  · intro h
    have hd : DifferentiableOn ℝ (fun t : ℝ => s₀ - Real.log (1 - t))
        {a | a < 1 ∧ ¬p (s₀ - Real.log (1 - a))} := by
      intro t ht
      have hne : (1 - t) ≠ 0 := by
        have h1 : t < 1 := ht.1
        linarith
      exact ((differentiableAt_const _).sub
        (((differentiableAt_const _).sub differentiableAt_id).log hne)).differentiableWithinAt
    refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd h)
    intro σ hσ
    refine ⟨1 - Real.exp (-(σ - s₀)), ⟨one_sub_exp_neg_sub_lt_one s₀ σ, ?_⟩, sub_log_one_sub_one_sub_exp s₀ σ⟩
    rw [sub_log_one_sub_one_sub_exp]
    exact hσ

private theorem timeChange_quasiMeasurePreserving (s₀ : ℝ) :
    QuasiMeasurePreserving (fun t : ℝ => s₀ - Real.log (1 - t))
      (volume.restrict (Iio 1)) volume := by
  have hm : Measurable (fun t : ℝ => s₀ - Real.log (1 - t)) :=
    measurable_const.sub (Real.measurable_log.comp (measurable_const.sub measurable_id))
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hm hs]
  have h := (timeChangeNull_holds s₀ (fun σ => σ ∉ s)).mp (measure_eq_zero_iff_ae_notMem.mp h0)
  exact measure_eq_zero_iff_ae_notMem.mpr h

/-- If `x` is measurable up to a null set, so is its physical curve on `(-∞, 1)`. This is the
proposition `PhysicalCurveMeasurable`. -/
theorem physicalCurveMeasurable_holds : PhysicalCurveMeasurable := by
  intro s₀ x hx
  have hy : AEStronglyMeasurable (fun t => x (s₀ - Real.log (1 - t))) (volume.restrict (Iio 1)) :=
    hx.comp_quasiMeasurePreserving (timeChange_quasiMeasurePreserving s₀)
  have hJ : ContinuousOn (fun p : ℝ × X => dilX p.1 p.2) (Ioi 0 ×ˢ univ) :=
    dilateJointContinuous_holds X realization.F
  have hH : Continuous (fun p : ℝ × X => dilX (Real.exp p.1) p.2) :=
    hJ.comp_continuous (Real.continuous_exp.prodMap continuous_id)
      (fun p => ⟨Real.exp_pos p.1, mem_univ _⟩)
  have hl : AEStronglyMeasurable (fun t : ℝ => -Real.log (1 - t)) (volume.restrict (Iio 1)) :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.aestronglyMeasurable
  refine (hH.comp_aestronglyMeasurable (hl.prodMk hy)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
  have h : 0 < 1 - t := by
    have h1 : t < 1 := ht
    linarith
  simp only [physicalCurve]
  rw [Real.exp_neg, Real.exp_log h]

end Breakdown.WeakProfile
