/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Induction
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

/-!
# Facts up to a time hold up to every earlier time

Each clause `lemS_*_upTo ... T` of Lemma S, and the bundle `ReadoutFactsUpTo`, is antitone in `T`:
what holds up to `T` holds up to every `T' ≤ T`. These are the `.anti` lemmas, used when the facts
proved up to one stage are read at an earlier time.
-/

public section

noncomputable section

open Set MeasureTheory


namespace AffineCore
namespace StageAnalysis

/-- Layers planted before `T'` are planted before every `T ≥ T'`. -/
theorem PlantedBefore.mono {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T) {j : ℕ}
    (h : PlantedBefore S T' j) : PlantedBefore S T j :=
  fun i hi hij ↦ (h i hi hij).trans_le hT

/-- `[a, T') ⊆ [a, T)` when `T' ≤ T`. -/
private theorem Ico_min_mono {a T T' : ℝ} (hT : T' ≤ T) :
    Ico a T' ⊆ Ico a T := Ico_subset_Ico le_rfl hT

/-- `(a, T') ⊆ (a, T)` when `T' ≤ T`. -/
private theorem Ioo_min_mono {a T T' : ℝ} (hT : T' ≤ T) :
    Ioo a T' ⊆ Ioo a T := Ioo_subset_Ioo le_rfl hT

/-- `[a, T'] ⊆ [a, T]` when `T' ≤ T`. -/
private theorem Icc_T_mono {a T T' : ℝ} (hT : T' ≤ T) :
    Icc a T' ⊆ Icc a T := Icc_subset_Icc le_rfl hT

/-- Lemma S (a) up to `T` gives it up to every `T' ≤ T`. -/
theorem StirringAngleSmoothUpTo.anti {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T)
    (h : StirringAngleSmoothUpTo S T) :
    StirringAngleSmoothUpTo S T' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1.mono (Ico_min_mono hT), fun t ht ↦
      (h2 t (Ico_min_mono hT ht)).mono (Ico_min_mono hT), h3, h4⟩

/-- Lemma S (c) up to `T` gives it up to every `T' ≤ T`. -/
theorem CovectorAmplitudeBoundsUpTo.anti {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T)
    (h : CovectorAmplitudeBoundsUpTo W P ε N1 k S T) :
    CovectorAmplitudeBoundsUpTo W P ε N1 k S T' := by
  intro j hj hpb
  obtain ⟨h1, h2⟩ := h j hj (hpb.mono hT)
  exact ⟨h1, fun t ht ↦ h2 t (Ico_min_mono hT ht)⟩

/-- Lemma S (d) up to `T` gives it up to every `T' ≤ T`. -/
theorem VorticityScaleBoundsUpTo.anti {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T) (h : VorticityScaleBoundsUpTo W P ε N1 S T) :
    VorticityScaleBoundsUpTo W P ε N1 S T' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h5, ?_⟩
  · intro n hn hpb
    obtain ⟨a1, a2⟩ := h1 n hn (hpb.mono hT)
    exact ⟨a1, fun hpb' ↦ a2 (hpb'.mono hT)⟩
  · intro j hj hpb
    obtain ⟨a1, a2⟩ := h2 j hj (hpb.mono hT)
    refine ⟨fun hpb' ↦ ?_, fun t ht ↦ a2 t (Ico_min_mono hT ht)⟩
    obtain ⟨b1, b2, b3, b4⟩ := a1 (hpb'.mono hT)
    exact ⟨b1, b2, b3.mono (Ico_min_mono hT), fun t ht ↦ b4 t (Ico_min_mono hT ht)⟩
  · intro n hn hpb
    exact h3 n hn (hpb.mono hT)
  · intro j hj hpb
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h4 j hj (hpb.mono hT)
    exact ⟨a1, a2, a3, a4, fun t ht ↦ a5 t (Ico_min_mono hT ht), a6, a7⟩
  · intro j hpb
    exact h6 j (hpb.mono hT)

/-- Lemma S (e) up to `T` gives it up to every `T' ≤ T`. -/
theorem AngleBoundsUpTo.anti {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T) (h : AngleBoundsUpTo W P ε N1 k S T) :
    AngleBoundsUpTo W P ε N1 k S T' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨fun t ht ↦ h1 t (Ico_min_mono hT ht), ?_, ?_, ?_, fun t ht ↦
      h5 t (Ico_min_mono hT ht), h6,
    fun t ht ↦ h7 t (Ico_min_mono hT ht), fun t ht ↦ h8 t (Ico_min_mono hT ht),
    fun hpb ↦ h9 (hpb.mono hT), fun t ht ↦ h10 t (Ico_min_mono hT ht), ?_⟩
  · intro l hl hpb t ht
    exact h2 l hl (hpb.mono hT) t (Ico_min_mono hT ht)
  · intro i l hi hl hpi hpl t hti htl
    exact h3 i l hi hl (hpi.mono hT) (hpl.mono hT) t (Ico_min_mono hT hti) (Ico_min_mono hT htl)
  · intro l hl hpb t ht
    exact h4 l hl (hpb.mono hT) t (Ico_min_mono hT ht)
  · intro q hq hpb t ht
    exact h11 q hq (hpb.mono hT) t (Ico_min_mono hT ht)

/-- Lemma S (f) up to `T` gives it up to every `T' ≤ T`. -/
theorem FlowMapBoundsUpTo.anti {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T) (h : FlowMapBoundsUpTo W P N1 k S T) :
    FlowMapBoundsUpTo W P N1 k S T' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hj hpb t ht ↦ h1 j hj (hpb.mono hT) t (Ico_min_mono hT ht),
    fun t ht ↦ h2 t (Ico_min_mono hT ht), fun m hm hpb ↦ ?_⟩
  obtain ⟨a1, a2, a3⟩ := h3 m hm (hpb.mono hT)
  exact ⟨a1, a2, fun t ht ↦ a3 t (Ico_min_mono hT ht)⟩

/-- The per-stage clauses up to `T` give them up to every `T' ≤ T`. -/
theorem LandingBoundsUpTo.anti {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T) (h : LandingBoundsUpTo W P ε N1 k S T) :
    LandingBoundsUpTo W P ε N1 k S T' :=
  fun m hm hpb ↦ h m hm (hpb.mono hT)

/-- The smoothness and hit clause (J) up to `T` gives it up to every `T' ≤ T`. -/
theorem JunctionRegularityUpTo.anti {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T) (h : JunctionRegularityUpTo P N1 k S T) :
    JunctionRegularityUpTo P N1 k S T' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, h2.mono (Ico_min_mono hT), ?_, ?_⟩
  · intro j hj hpb
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 j hj (hpb.mono hT)
    exact ⟨a1.mono (Ico_min_mono hT), a2.mono (Ico_min_mono hT), a3.mono (Ico_min_mono hT),
      a4.mono (Ico_min_mono hT), a5.mono (Ico_min_mono hT), a6.mono (Ico_min_mono hT)⟩
  · intro m hm hpb
    obtain ⟨a1, a2⟩ := h3 m hm (hpb.mono hT)
    exact ⟨a1.mono (Ioo_min_mono hT), a2.mono (Ioo_min_mono hT)⟩
  · intro m hm hpb
    obtain ⟨a1, a2, d, hd, hder⟩ := h4 m hm (hpb.mono hT)
    exact ⟨a1, a2, d, hd, hder.mono (Ico_min_mono hT)⟩

/-- The integral bounds (H4) up to `T` give them up to every `T' ≤ T`. -/
theorem CoefficientBoundsUpTo.anti {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T) (h : CoefficientBoundsUpTo W P ε N1 k S T) :
    CoefficientBoundsUpTo W P ε N1 k S T' := by
  intro m hm hpb
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h m hm (hpb.mono hT)
  refine ⟨a1, a2, a3, a4, a5, a6, a7, fun hpb' ↦ ?_⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := a8 (hpb'.mono hT)
  have hsub : Ico (S.tA (m + 1)) T' ⊆ Ico (S.tA (m + 1)) T := Ico_min_mono hT
  have hnn : ∀ t, 0 ≤ |S.ahat P N1 k m t| + |S.bhat m t| := fun t ↦ by positivity
  have hmono : ∫ t in Ico (S.tA (m + 1)) T', (|S.ahat P N1 k m t| + |S.bhat m t|) ≤
      ∫ t in Ico (S.tA (m + 1)) T, (|S.ahat P N1 k m t| + |S.bhat m t|) :=
    setIntegral_mono_set b5 (Filter.Eventually.of_forall hnn) (Filter.Eventually.of_forall hsub)
  exact ⟨b1, b2, b3, b4, b5.mono_set hsub, hmono.trans b6, hmono.trans b7⟩

/-- The landing vorticity clause (W) up to `T` gives it up to every `T' ≤ T`. -/
theorem CoreVorticityLowerBoundUpTo.anti {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T)
    (h : CoreVorticityLowerBoundUpTo W P ε N1 k S T) :
    CoreVorticityLowerBoundUpTo W P ε N1 k S T' :=
  fun n hn hpb ↦ h n hn (hpb.mono hT)

/-- The ramp-up clause up to `T` gives it up to every `T' ≤ T`. -/
theorem RampUpBoundsUpTo.anti {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T) (h : RampUpBoundsUpTo P ε N1 k S T) :
    RampUpBoundsUpTo P ε N1 k S T' :=
  fun m hm hpb ↦ h m hm (hpb.mono hT)

/-- Lemma S (b) up to `T` gives it up to every `T' ≤ T`. -/
theorem TimelineUpTo.anti {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T) (h : TimelineUpTo W P ε N1 k S T) :
    TimelineUpTo W P ε N1 k S T' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, fun m hm hpb ↦ h2 m hm (hpb.mono hT), fun hpb ↦ h3 (hpb.mono hT),
    fun m hm hpb ↦ h4 m hm (hpb.mono hT)⟩

/-- The no-default clause up to `T` gives it up to every `T' ≤ T`. -/
theorem HitsBeforeHorizonUpTo.anti {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T) (h : HitsBeforeHorizonUpTo W P N1 k S T) :
    HitsBeforeHorizonUpTo W P N1 k S T' :=
  ⟨fun hpb ↦ h.1 (hpb.mono hT), fun m hm hpb ↦ h.2 m hm (hpb.mono hT)⟩

/-- The loop equations up to `T` give them up to every `T' ≤ T`. -/
theorem LoopEquationsUpTo.anti {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T) (h : LoopEquationsUpTo P N1 k S T) :
    LoopEquationsUpTo P N1 k S T' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2, ?_⟩
  · intro j hj hpb
    obtain ⟨a1, a2, a3, a4, a5⟩ := h1 j hj (hpb.mono hT)
    refine ⟨a1, fun t ht ↦ ?_, a3, a4, ?_⟩
    · obtain ⟨b1, b2, b3, b4⟩ := a2 t (Ico_min_mono hT ht)
      exact ⟨b1.mono (Ico_min_mono hT), b2, b3.mono (Ico_min_mono hT), b4.mono (Ico_min_mono hT)⟩
    · obtain ⟨_, c2, c3, c4, c5⟩ := a5
      exact ⟨(hpb j hj le_rfl).le, c2.mono (Icc_T_mono hT), c3.mono (Icc_T_mono hT),
        fun t ht ↦ c4 t (Ioo_min_mono hT ht), c5⟩
  · intro m hm hpb
    obtain ⟨a1, a2, a3, a4, a5⟩ := h3 m hm (hpb.mono hT)
    exact ⟨a1, a2, a3, fun hpb' ↦ a4 (hpb'.mono hT), a5⟩

/-- The facts of Lemma S up to `T` give them up to every `T' ≤ T`. -/
theorem ReadoutFactsUpTo.anti {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {T T' : ℝ} (hT : T' ≤ T) (h : ReadoutFactsUpTo W P ε N1 k S T) :
    ReadoutFactsUpTo W P ε N1 k S T' :=
  { a := h.a.anti hT
    c := h.c.anti hT
    d := h.d.anti hT
    e := h.e.anti hT
    f := h.f.anti hT
    plus := h.plus.anti hT
    junctions := h.junctions.anti hT
    H4 := h.H4.anti hT
    witness := h.witness.anti hT
    ramp := h.ramp.anti hT
    b := h.b.anti hT
    nodefault := h.nodefault.anti hT
    loop := h.loop.anti hT }

end StageAnalysis
end AffineCore
