/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.LocalGlobal

public import AffineCore.Skeleton.Framework.UpToBridge
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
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
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The remaining bridges to `[0, T*)`

Finishes the passage from the facts of Lemma S up to each `T < T*` to the facts on `[0, T*)`. The
integral clause `CoefficientBounds` needs `integrableOn_Ico_of_forall_lt`, a monotone limit for
integrals of nonnegative functions, and the time clause `Timeline` needs the global facts `GlobalB`
about `T*`.

`lemmaSFacts_of_upTo` assembles every clause into `ReadoutFacts` from `TstarFacts`, `GlobalB` and
`ReadoutFactsUpTo` at every `T < T*`.
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff


namespace AffineCore
namespace StageAnalysis

/-- A nonnegative function that is integrable on `[a, T)` with integral at most `C` for every
`T < b` is integrable on `[a, b)` with integral at most `C`. -/
private theorem integrableOn_Ico_of_forall_lt {f : ℝ → ℝ} {a b C : ℝ} (hf : ∀ t, 0 ≤ f t)
    (h : ∀ T, T < b → IntegrableOn f (Ico a T) ∧ ∫ t in Ico a T, f t ≤ C) :
    IntegrableOn f (Ico a b) ∧ ∫ t in Ico a b, f t ≤ C := by
  set u : ℕ → ℝ := fun i ↦ b - 1 / ((i : ℝ) + 1) with hu
  have hu_lt : ∀ i, u i < b := fun i ↦ by cas
  have hu_tend : Tendsto u atTop (𝓝 b) := by
    have : Tendsto (fun i : ℕ ↦ 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [hu] using (tendsto_const_nhds (x := b)).sub this
  have hu_mono : Monotone u := by
    intro i j hij
    simp only [hu]
    have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith
  have hIoc : ∀ i, IntegrableOn f (Ioc a (u i)) := by
    intro i
    have h1 := (h (u i) (hu_lt i)).1
    exact (integrableOn_Ioc_iff_integrableOn_Ioo' (by simp)).2
        ((integrableOn_Ico_iff_integrableOn_Ioo' (by simp)).1 h1)
  have hbound : ∀ᶠ i in atTop, (∫ x in Ioc a (u i), ‖f x‖) ≤ C := by
    refine Filter.Eventually.of_forall (fun i ↦ ?_)
    have h2 := (h (u i) (hu_lt i)).2
    have : ∫ x in Ioc a (u i), ‖f x‖ = ∫ x in Ico a (u i), f x := by
      rw [setIntegral_congr_set (Ico_ae_eq_Ioc (μ := volume) (a := a) (b := u i)).symm]
      congr 1; funext x; simp [Real.norm_eq_abs, abs_of_nonneg (hf x)]
    rw [this]; exact h2
  have hint : IntegrableOn f (Ioc a b) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_right hIoc hu_tend hbound
  have hintIco : IntegrableOn f (Ico a b) :=
    (integrableOn_Ico_iff_integrableOn_Ioo' (by simp)).2
      ((integrableOn_Ioc_iff_integrableOn_Ioo' (by simp)).1 hint)
  refine ⟨hintIco, ?_⟩
  have hunion : (⋃ i, Ico a (u i)) = Ico a b := by
    ext x
    simp only [mem_iUnion, mem_Ico]
    constructor
    · rintro ⟨i, hxa, hxu⟩; exact ⟨hxa, hxu.trans (hu_lt i)⟩
    · rintro ⟨hxa, hxb⟩
      obtain ⟨i, hi⟩ := exists_nat_gt (1 / (b - x))
      refine ⟨i, hxa, ?_⟩
      simp only [hu]
      have hbx : 0 < b - x := by linarith
      have : 1 / ((i : ℝ) + 1) < b - x := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hbx).1 hi
        nlinarith
      linarith
  have htend := tendsto_setIntegral_of_monotone (μ := volume) (f := f) (s := fun i ↦ Ico a (u i))
    (fun i ↦ measurableSet_Ico) (fun i j hij ↦ Ico_subset_Ico le_rfl (hu_mono hij))
      (by rw [hunion]; exact hintIco)
  rw [hunion] at htend
  exact le_of_tendsto' htend (fun i ↦ (h (u i) (hu_lt i)).2)

/-- The integral bounds `CoefficientBounds` on `[0, T*)` follow from their versions up to every
`T < T*`. -/
private theorem coeffBounds_of_upTo {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (hT : TstarFacts S) (h : ∀ T, T < S.Tstar → CoefficientBoundsUpTo W P ε N1 k S T) :
      CoefficientBounds W P ε N1 k S := by
  intro m hm
  obtain ⟨T0, hT0s, hpb0⟩ := hT.pick' hm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ := h T0 hT0s m hm hpb0
  obtain ⟨T1, hT1s, hpb1⟩ := hT.pick' (show 1 ≤ m + 1 by omega)
  obtain ⟨b1, b2, b3, b4, _, _, _⟩ :=
    (h T1 hT1s m hm (fun i hi him ↦ hpb1 i hi (by omega))).2.2.2.2.2.2.2 hpb1
  have hnn : ∀ t, 0 ≤ |S.ahat P N1 k m t| + |S.bhat m t| := fun t ↦ by positivity
  have tail : ∀ C : ℝ, (∀ T, T < S.Tstar → PlantedBefore S T (m + 1) →
        ∫ t in Ico (S.tA (m + 1)) T, (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ C) →
      ∀ T, T < S.Tstar → IntegrableOn (fun t ↦ |S.ahat P N1 k m t| + |S.bhat m t|)
        (Ico (S.tA (m + 1)) T) ∧
        ∫ t in Ico (S.tA (m + 1)) T, (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ C := by
    intro C hC T hTs
    rcases le_or_gt T (S.tA (m + 1)) with hle | hgt
    · rw [Ico_eq_empty (not_lt.2 hle)]
      refine ⟨integrableOn_empty, ?_⟩
      rw [Measure.restrict_empty, integral_zero_measure]
      obtain ⟨T', _, hT's, hpb'⟩ :=
        hT.pick (show 1 ≤ m + 1 by omega) (hT.tA_mem (m + 1) (by omega)).2
      exact (setIntegral_nonneg measurableSet_Ico (fun t _ ↦ hnn t)).trans (hC T' hT's hpb')
    · have hpb : PlantedBefore S T (m + 1) := fun i hi him ↦
        ((hT.mono i (m + 1) hi him).trans (hT.tA_mem (m + 1) (by omega)).1).trans_lt hgt
      obtain ⟨_, _, _, _, c5, _, _⟩ :=
        (h T hTs m hm (fun i hi him ↦ hpb i hi (by omega))).2.2.2.2.2.2.2 hpb
      exact ⟨c5, hC T hTs hpb⟩
  have tailE := integrableOn_Ico_of_forall_lt hnn (tail ε (fun T hTs hpb ↦
    ((h T hTs m hm (fun i hi him ↦ hpb i hi (by omega))).2.2.2.2.2.2.2 hpb).2.2.2.2.2.1))
  have tailC := integrableOn_Ico_of_forall_lt hnn (tail W.Ctl (fun T hTs hpb ↦
    ((h T hTs m hm (fun i hi him ↦ hpb i hi (by omega))).2.2.2.2.2.2.2 hpb).2.2.2.2.2.2))
  exact ⟨a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, tailE.1, tailE.2, tailC.2⟩

/-- The facts about `T*` that the time clause of Lemma S needs beyond `TstarFacts`: `T*` is
positive, the planting times tend to it, the time left after stage `j + 1` starts is at most
`CT / sigma (j - 1)`, and every stage ends before `T*`. -/
structure GlobalB (W : StageWindows) (S : SkeletonReadout) : Prop where
  /-- `T*` is positive. -/
  pos : 0 < S.Tstar
  /-- The planting times tend to `T*`. -/
  tendsto : Tendsto S.tIn atTop (𝓝 S.Tstar)
  /-- The time left after layer `j + 1` is planted is at most `CT / sigma (j - 1)`. -/
  tail : ∀ j : ℕ, 1 ≤ j → S.Tstar - S.tIn (j + 1) ≤ W.CT / S.sigma (j - 1)
  /-- Every stage ends before `T*`. -/
  tB_lt : ∀ m : ℕ, 1 ≤ m → S.tB m < S.Tstar

/-- Lemma S (b), the stage times, on `[0, T*)` follows from its versions up to every `T < T*` and
the global facts `GlobalB`. -/
private theorem timeline_of_upTo {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (hT : TstarFacts S) (hg : GlobalB W S) (h : ∀ T, T < S.Tstar → TimelineUpTo W P ε N1 k S T) :
    Timeline W P ε N1 k S := by
  obtain ⟨T0, hT0s, hpb1⟩ := hT.pick' (le_refl 1)
  refine ⟨hg.pos, (h T0 hT0s).1, ?_, (h T0 hT0s).2.2.1 hpb1, hg.tendsto, ?_, hg.tail⟩
  · intro m hm
    obtain ⟨T, hTs, hpb⟩ := hT.pick' hm
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := (h T hTs).2.1 m hm hpb
    exact ⟨a1, a2, a3, a4, hg.tB_lt m hm, a5, a6, a7, a8⟩
  · intro m hm
    obtain ⟨T, hTs, hpb⟩ := hT.pick' (show 1 ≤ m by omega)
    exact (h T hTs).2.2.2 m hm hpb

/-- The no-default clause on `[0, T*)` follows from its versions up to every `T < T*`. -/
private theorem noDefault_of_upTo {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (hT : TstarFacts S) (h : ∀ T, T < S.Tstar → HitsBeforeHorizonUpTo W P N1 k S T) :
    HitsBeforeHorizon W P N1 k S := by
  obtain ⟨T0, hT0s, hpb1⟩ := hT.pick' (le_refl 1)
  refine ⟨(h T0 hT0s).1 hpb1, fun m hm ↦ ?_⟩
  obtain ⟨T, hTs, hpb⟩ := hT.pick' (show 1 ≤ m by omega)
  exact (h T hTs).2 m hm hpb

/-- The loop equations on `[0, T*)` follow from their versions up to every `T < T*`. -/
private theorem loopEquations_of_upTo {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (hT : TstarFacts S) (h : ∀ T, T < S.Tstar → LoopEquationsUpTo P N1 k S T) :
      LoopEquations P N1 k S := by
  obtain ⟨T0, hT0s, _⟩ := hT.pick' (le_refl 1)
  refine ⟨?_, (h T0 hT0s).2.1, ?_⟩
  · intro j hj
    obtain ⟨T1, hT1s, hpb1⟩ := hT.pick' hj
    obtain ⟨a1, _, a3, a4, _⟩ := (h T1 hT1s).1 j hj hpb1
    refine ⟨a1, fun t ht ↦ ?_, a3, a4⟩
    obtain ⟨T, htT, hTs, hpb⟩ := hT.pick hj ht.2
    obtain ⟨b1, b2, b3, b4⟩ := ((h T hTs).1 j hj hpb).2.1 t ⟨ht.1, htT⟩
    exact ⟨ODE.hasDerivWithinAt_Ico_of_lt htT b1, b2, ODE.hasDerivWithinAt_Ico_of_lt htT b3,
      ODE.hasDerivWithinAt_Ico_of_lt htT b4⟩
  · intro m hm
    obtain ⟨T, hTs, hpb⟩ := hT.pick' (show 1 ≤ m + 1 by omega)
    have hpbm : PlantedBefore S T m := fun i hi him ↦ hpb i hi (by omega)
    obtain ⟨a1, a2, a3, a4, a5⟩ := (h T hTs).2.2 m hm hpbm
    exact ⟨a1, a2, a3, a4 hpb, a5⟩

/-- The clauses (a), (c), (d), (e), (f), the per-stage clauses, (J), (H4), (W) and the ramp-up of
Lemma S on `[0, T*)` follow from `ReadoutFactsUpTo` at every `T < T*`. -/
private theorem perTime_of_upTo {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (hT : TstarFacts S) (h : ∀ T, T < S.Tstar → ReadoutFactsUpTo W P ε N1 k S T) :
    StirringAngleSmooth S ∧ CovectorAmplitudeBounds W P ε N1 k S ∧ VorticityScaleBounds W P ε N1 S ∧
      AngleBounds W P ε N1 k S ∧ FlowMapBounds W P N1 k S ∧ LandingBounds W P ε N1 k S ∧
      JunctionRegularity P N1 k S ∧ CoefficientBounds W P ε N1 k S ∧ CoreVorticityLowerBound W P ε
      N1 k S ∧
      RampUpBounds P ε N1 k S :=
  ⟨stirringAngle_of_upTo (fun T hTs ↦ (h T hTs).a) ⟨S.Tstar - 1, by linarith⟩,
    windowClauses_of_upTo hT (fun T hTs ↦ (h T hTs).c),
      vorticityScales_of_upTo hT (fun T hTs ↦ (h T hTs).d),
    angles_of_upTo hT (fun T hTs ↦ (h T hTs).e), flowMaps_of_upTo hT (fun T hTs ↦ (h T hTs).f),
    landingClauses_of_upTo hT (fun T hTs ↦ (h T hTs).plus),
      junctions_of_upTo hT (fun T hTs ↦ (h T hTs).junctions),
    coeffBounds_of_upTo hT (fun T hTs ↦ (h T hTs).H4),
      landingVorticity_of_upTo hT (fun T hTs ↦ (h T hTs).witness) (fun T hTs ↦ (h T hTs).loop),
    ramp_of_upTo hT (fun T hTs ↦ (h T hTs).ramp)⟩

/-- The facts of Lemma S on `[0, T*)` follow from `ReadoutFactsUpTo` at every `T < T*`, given
`TstarFacts` and `GlobalB`. -/
theorem lemmaSFacts_of_upTo {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hT : TstarFacts S) (hg : GlobalB W S)
    (h : ∀ T, T < S.Tstar → ReadoutFactsUpTo W P ε N1 k S T) :
    ReadoutFacts W P ε N1 k S := by
  obtain ⟨ha, hc, hd, he, hf, hplus, hJ, hH4, hW, hramp⟩ := perTime_of_upTo hT h
  exact { loop := loopEquations_of_upTo hT (fun T hTs ↦ (h T hTs).loop)
          nodefault := noDefault_of_upTo hT (fun T hTs ↦ (h T hTs).nodefault)
          a := ha, b := timeline_of_upTo hT hg (fun T hTs ↦ (h T hTs).b), c := hc, d :=
            hd, e := he, f := hf,
          plus := hplus, junctions := hJ, H4 := hH4, witness := hW, ramp := hramp }

end StageAnalysis
end AffineCore
