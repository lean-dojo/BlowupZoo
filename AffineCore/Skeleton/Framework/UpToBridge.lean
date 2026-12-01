/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Design.Statement.StageAnalysis
public import AffineCore.Skeleton.Statement.StageAnalysis.Induction
import AffineCore.Framework.ODE.LocalGlobal
import AffineCore.Skeleton.Framework.UpToAnti
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# From facts up to every time to facts on `[0, T*)`

Lemma S is first proved up to each time `T < T*` (the clauses `LemS*UpTo`), and each clause gives
its global form on `[0, T*)`. `TstarFacts` records how the planting times sit below `T*`, and
`TstarFacts.pick` finds a time `T < T*` past a given time with the first `j` layers planted, which
is how every global clause is read off a finite one.

The bridges are `stirringAngle_of_upTo`, `windowClauses_of_upTo`, `vorticityScales_of_upTo`,
`angles_of_upTo`, `flowMaps_of_upTo`, `landingClauses_of_upTo`, `landingVorticity_of_upTo`,
`ramp_of_upTo` and `junctions_of_upTo`. The remaining clauses are bridged in
`AffineCore.Skeleton.Framework.UpToBridgeH4`.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff
open BoussinesqBlowup

namespace AffineCore
namespace StageAnalysis

/-- How the planting times of a readout sit below `T*`: they increase, each lies below `T*` with its
hit time `tA`, each stage ends where the next begins, and `T*` is positive. -/
structure TstarFacts (S : SkeletonReadout) : Prop where
  /-- The planting times increase with the layer index. -/
  mono : ∀ i j : ℕ, 1 ≤ i → i ≤ j → S.tIn i ≤ S.tIn j
  /-- Every planting time lies below `T*`. -/
  lt : ∀ j : ℕ, 1 ≤ j → S.tIn j < S.Tstar
  /-- Every hit time lies between its planting time and `T*`. -/
  tA_mem : ∀ j : ℕ, 1 ≤ j → S.tIn j ≤ S.tA j ∧ S.tA j < S.Tstar
  /-- The steer of layer `j` ends when layer `j + 1` is planted. -/
  tB_eq : ∀ j : ℕ, 1 ≤ j → S.tB j = S.tIn (j + 1)
  /-- `T*` is positive. -/
  pos : 0 < S.Tstar

namespace TstarFacts

/-- Below `T*` every time `t` is exceeded by some `T < T*` before which the first `j` layers are
planted. -/
theorem pick {S : SkeletonReadout} (h : TstarFacts S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t < S.Tstar) :
    ∃ T : ℝ, t < T ∧ T < S.Tstar ∧ PlantedBefore S T j := by
  obtain ⟨T, hT1, hT2⟩ := exists_between (max_lt ht (h.lt j hj))
  exact ⟨T, (le_max_left _ _).trans_lt hT1, hT2,
    fun i hi hij ↦ ((h.mono i j hi hij).trans (le_max_right t _)).trans_lt hT1⟩

/-- Some time `T < T*` has the first `j` layers planted before it. -/
theorem pick' {S : SkeletonReadout} (h : TstarFacts S) {j : ℕ} (hj : 1 ≤ j) :
    ∃ T : ℝ, T < S.Tstar ∧ PlantedBefore S T j := by
  obtain ⟨T, _, hT2, hpb⟩ := h.pick hj (h.lt j hj)
  exact ⟨T, hT2, hpb⟩

end TstarFacts

/-- Lemma S (a) on `[0, T*)` follows from its versions up to every `T < T*`. -/
theorem stirringAngle_of_upTo {S : SkeletonReadout}
    (h : ∀ T, T < S.Tstar → StirringAngleSmoothUpTo S T) (h2 : ∃ T, T < S.Tstar) :
        StirringAngleSmooth S := by
  obtain ⟨T0, hT0⟩ := h2
  refine ⟨?_, ?_, (h T0 hT0).2.2.1, (h T0 hT0).2.2.2⟩
  · exact ODE.contDiffOn_Ico_of_forall_lt (fun T hT ↦ (h T hT).1)
  · intro t ht
    obtain ⟨T, hT1, hT2⟩ := exists_between ht.2
    exact ODE.hasDerivWithinAt_Ico_of_lt hT1 ((h T hT2).2.1 t ⟨ht.1, hT1⟩)

/-- Lemma S (c) on `[0, T*)` follows from its versions up to every `T < T*`. -/
theorem windowClauses_of_upTo {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (hT : TstarFacts S) (h : ∀ T, T < S.Tstar → CovectorAmplitudeBoundsUpTo W P ε N1 k S T) :
      CovectorAmplitudeBounds W P ε N1 k S := by
  intro j hj
  obtain ⟨T0, hT0, hpb0⟩ := hT.pick' hj
  refine ⟨(h T0 hT0 j hj hpb0).1, fun t ht ↦ ?_⟩
  obtain ⟨T, htT, hTs, hpb⟩ := hT.pick hj ht.2
  exact (h T hTs j hj hpb).2 t ⟨ht.1, htT⟩

/-- Lemma S (d) on `[0, T*)` follows from its versions up to every `T < T*`. -/
theorem vorticityScales_of_upTo {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {S : SkeletonReadout}
    (hT : TstarFacts S) (h : ∀ T, T < S.Tstar → VorticityScaleBoundsUpTo W P ε N1 S T) :
        VorticityScaleBounds W P ε N1 S := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨T, hTs, hpb⟩ := hT.pick' (show 1 ≤ n + 1 by omega)
    obtain ⟨a1, a2⟩ := (h T hTs).1 n hn (fun i hi hin ↦ hpb i hi (by omega))
    exact ⟨a1, a2 hpb⟩
  · intro j hj
    obtain ⟨T0, hT0s, hpb0⟩ := hT.pick' (show 1 ≤ j + 1 by omega)
    have hpbj : PlantedBefore S T0 j := fun i hi hij ↦ hpb0 i hi (by omega)
    obtain ⟨a1, _⟩ := (h T0 hT0s).2.1 j hj hpbj
    obtain ⟨b1, b2, _, _⟩ := a1 hpb0
    refine ⟨b1, b2, ?_, ?_, ?_⟩
    · apply ODE.monotoneOn_Ico_of_forall_lt
      intro T hTs
      rcases le_or_gt T T0 with hle | hlt
      · obtain ⟨_, _, b3, _⟩ := a1 hpb0
        exact b3.mono (Ico_subset_Ico le_rfl hle)
      · have hpb1 : PlantedBefore S T (j + 1) := hpb0.mono hlt.le
        obtain ⟨c1, _⟩ := (h T hTs).2.1 j hj (fun i hi hij ↦ hpb1 i hi (by omega))
        obtain ⟨_, _, c3, _⟩ := c1 hpb1
        exact c3
    · intro t ht
      obtain ⟨T, htT, hTs, hpb1⟩ := hT.pick (show 1 ≤ j + 1 by omega) ht.2
      obtain ⟨c1, _⟩ := (h T hTs).2.1 j hj (fun i hi hij ↦ hpb1 i hi (by omega))
      obtain ⟨_, _, _, c4⟩ := c1 hpb1
      exact c4 t ⟨ht.1, htT⟩
    · intro t ht
      obtain ⟨T, htT, hTs, hpb1⟩ := hT.pick hj ht.2
      exact ((h T hTs).2.1 j hj hpb1).2 t ⟨ht.1, htT⟩
  · intro n hn
    obtain ⟨T, hTs, hpb⟩ := hT.pick' (show 1 ≤ n by omega)
    exact (h T hTs).2.2.1 n hn hpb
  · intro j hj
    obtain ⟨T0, hT0s, hpb0⟩ := hT.pick' hj
    obtain ⟨a1, a2, a3, a4, _, a6, a7⟩ := (h T0 hT0s).2.2.2.1 j hj hpb0
    refine ⟨a1, a2, a3, a4, fun t ht ↦ ?_, a6, a7⟩
    obtain ⟨T, htT, hTs, hpb⟩ := hT.pick hj ht.2
    exact ((h T hTs).2.2.2.1 j hj hpb).2.2.2.2.1 t ⟨ht.1, htT⟩
  · obtain ⟨T, hTs, _⟩ := hT.pick' (le_refl 1)
    exact (h T hTs).2.2.2.2.1
  · intro j
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · obtain ⟨T, hTs, _⟩ := hT.pick' (le_refl 1)
      subst h0
      exact (h T hTs).2.2.2.2.2 0 (fun i hi hi0 ↦ absurd hi0 (by omega))
    · obtain ⟨T, hTs, hpb⟩ := hT.pick' hpos
      exact (h T hTs).2.2.2.2.2 j hpb

/-- A function that is `C^n` on `(a, T)` for every `T < b` is `C^n` on `(a, b)`. -/
private theorem contDiffOn_Ioo_of_forall_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {f : ℝ → F} {n : WithTop ℕ∞}
    (h : ∀ T, T < b → ContDiffOn ℝ n f (Ioo a T)) : ContDiffOn ℝ n f (Ioo a b) := by
  intro x hx
  obtain ⟨T, hT1, hT2⟩ := exists_between hx.2
  have hc := h T hT2 x ⟨hx.1, hT1⟩
  apply hc.mono_of_mem_nhdsWithin
  have : Iio T ∈ 𝓝 x := Iio_mem_nhds hT1
  filter_upwards [inter_mem_nhdsWithin (Ioo a b) this] with y hy
  exact ⟨hy.1.1, hy.2⟩

/-- Lemma S (e) on `[0, T*)` follows from its versions up to every `T < T*`. -/
theorem angles_of_upTo {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (hT : TstarFacts S) (h : ∀ T, T < S.Tstar → AngleBoundsUpTo W P ε N1 k S T) :
      AngleBounds W P ε N1 k S := by
  obtain ⟨T0, hT0s, hpb2⟩ := hT.pick' (show 1 ≤ 2 by norm_num)
  obtain ⟨_, _, _, _, _, e6, _, _, e9, _, _⟩ := h T0 hT0s
  refine ⟨?_, ?_, ?_, ?_, ?_, e6, ?_, ?_, e9 hpb2, ?_, ?_⟩
  · intro t ht
    obtain ⟨T, htT, hTs, _⟩ := hT.pick (le_refl 1) ht.2
    exact (h T hTs).1 t ⟨ht.1, htT⟩
  · intro l hl t ht
    obtain ⟨T, htT, hTs, hpb⟩ := hT.pick (show 1 ≤ l by omega) ht.2
    exact (h T hTs).2.1 l hl hpb t ⟨ht.1, htT⟩
  · intro i l hi hl t hti htl
    obtain ⟨T, htT, hTs, hpb⟩ := hT.pick (show 1 ≤ max i l from le_max_of_le_left hi) hti.2
    exact (h T hTs).2.2.1 i l hi hl (fun q hq hqi ↦ hpb q hq (hqi.trans (le_max_left _ _)))
      (fun q hq hql ↦ hpb q hq (hql.trans (le_max_right _ _))) t
      ⟨hti.1, htT⟩ ⟨htl.1, htT⟩
  · intro l hl t ht
    obtain ⟨T, htT, hTs, hpb⟩ := hT.pick hl ht.2
    exact (h T hTs).2.2.2.1 l hl hpb t ⟨ht.1, htT⟩
  · intro t ht
    obtain ⟨T, htT, hTs, _⟩ := hT.pick (le_refl 1) ht.2
    exact (h T hTs).2.2.2.2.1 t ⟨ht.1, htT⟩
  · intro t ht
    obtain ⟨T, htT, hTs, _⟩ := hT.pick (le_refl 1) ht.2
    exact (h T hTs).2.2.2.2.2.2.1 t ⟨ht.1, htT⟩
  · intro t ht
    obtain ⟨T, htT, hTs, _⟩ := hT.pick (le_refl 1) ht.2
    exact (h T hTs).2.2.2.2.2.2.2.1 t ⟨ht.1, htT⟩
  · intro t ht
    obtain ⟨T, htT, hTs, _⟩ := hT.pick (le_refl 1) ht.2
    exact (h T hTs).2.2.2.2.2.2.2.2.2.1 t ⟨ht.1, htT⟩
  · intro q hq t ht
    obtain ⟨T, htT, hTs, hpb⟩ := hT.pick hq ht.2
    exact (h T hTs).2.2.2.2.2.2.2.2.2.2 q hq hpb t ⟨ht.1, htT⟩

/-- Lemma S (f), the flow map bounds, on `[0, T*)` follows from its versions up to every
`T < T*`. -/
theorem flowMaps_of_upTo {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (hT : TstarFacts S) (h : ∀ T, T < S.Tstar → FlowMapBoundsUpTo W P N1 k S T) : FlowMapBounds
        W P N1 k S := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj t ht
    obtain ⟨T, htT, hTs, hpb⟩ := hT.pick hj ht.2
    exact (h T hTs).1 j hj hpb t ⟨ht.1, htT⟩
  · intro t ht
    obtain ⟨T, htT, hTs, _⟩ := hT.pick (le_refl 1) ht.2
    exact (h T hTs).2.1 t ⟨ht.1, htT⟩
  · intro m hm
    obtain ⟨T0, hT0s, hpb0⟩ := hT.pick' (show 1 ≤ m by omega)
    obtain ⟨a1, a2, _⟩ := (h T0 hT0s).2.2 m hm hpb0
    refine ⟨a1, a2, fun t ht ↦ ?_⟩
    obtain ⟨T, htT, hTs, hpb⟩ := hT.pick (show 1 ≤ m by omega) ht.2
    exact ((h T hTs).2.2 m hm hpb).2.2 t ⟨ht.1, htT⟩

/-- The per-stage clauses `LandingBounds` on `[0, T*)` follow from their versions up to every
`T < T*`. -/
theorem landingClauses_of_upTo {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (hT : TstarFacts S) (h : ∀ T, T < S.Tstar → LandingBoundsUpTo W P ε N1 k S T) :
    LandingBounds W P ε N1 k S := by
  intro m hm
  obtain ⟨T, hTs, hpb⟩ := hT.pick' hm
  exact h T hTs m hm hpb

/-- The landing vorticity clause `CoreVorticityLowerBound` on `[0, T*)` follows from its versions up
to every `T < T*` together with the loop equations up to every such `T`. -/
theorem landingVorticity_of_upTo {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (hT : TstarFacts S) (h : ∀ T, T < S.Tstar → CoreVorticityLowerBoundUpTo W P ε N1 k S T)
    (hl : ∀ T, T < S.Tstar → LoopEquationsUpTo P N1 k S T) : CoreVorticityLowerBound W
        P ε N1 k S := by
  intro n hn
  obtain ⟨T, hTs, hpb⟩ := hT.pick' (show 1 ≤ n + 1 by omega)
  have hpbn : PlantedBefore S T n := fun i hi hin ↦ hpb i hi (by omega)
  obtain ⟨w1, w2⟩ := h T hTs n hn hpbn
  have hhold := ((hl T hTs).2.2 n (by omega) hpbn).2.2.2.1 hpb
  have htA := (hT.tA_mem (n + 1) (by omega)).1
  have heq : S.psidot (S.tB n) = S.feedback P N1 k n (S.tB n) :=
    hhold (S.tB n) ⟨le_rfl, by rw [hT.tB_eq n (by omega)]; exact htA⟩
  rw [heq]; exact ⟨w1, w2⟩

/-- The ramp-up clause `RampUpBounds` on `[0, T*)` follows from its versions up to every
`T < T*`. -/
theorem ramp_of_upTo {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (hT : TstarFacts S) (h : ∀ T, T < S.Tstar → RampUpBoundsUpTo P ε N1 k S T) :
      RampUpBounds P ε N1 k S := by
  intro m hm
  obtain ⟨T, hTs, hpb⟩ := hT.pick' hm
  exact h T hTs m hm hpb

/-- The smoothness and hit clause `JunctionRegularity` on `[0, T*)` follows from its versions up to
every `T < T*`. -/
theorem junctions_of_upTo {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (hT : TstarFacts S) (h : ∀ T, T < S.Tstar → JunctionRegularityUpTo P N1 k S T) :
        JunctionRegularity P N1 k S := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have key : ∀ (g : ℝ → Mat2) (_ : ∀ T, T < S.Tstar → PlantedBefore S T j →
        ContDiffOn ℝ ∞ g (Ico (S.tIn j) T)), ContDiffOn ℝ ∞ g (S.Iwin j) := by
      intro g sel
      apply ODE.contDiffOn_Ico_of_forall_lt
      intro T hTs
      rcases lt_or_ge T (S.tIn j) with hlt | _
      · intro x hx; exact absurd (hx.1.trans_lt hx.2) (not_lt.2 hlt.le)
      · obtain ⟨T', hTT', hT's, hpb⟩ := hT.pick hj hTs
        exact (sel T' hT's hpb).mono (Ico_subset_Ico le_rfl hTT'.le)
    have keyR : ∀ (g : ℝ → ℝ) (_ : ∀ T, T < S.Tstar → PlantedBefore S T j →
        ContDiffOn ℝ ∞ g (Ico (S.tIn j) T)), ContDiffOn ℝ ∞ g (S.Iwin j) := by
      intro g sel
      apply ODE.contDiffOn_Ico_of_forall_lt
      intro T hTs
      obtain ⟨T', hTT', hT's, hpb⟩ := hT.pick hj hTs
      exact (sel T' hT's hpb).mono (Ico_subset_Ico le_rfl hTT'.le)
    have keyV : ∀ (g : ℝ → R2) (_ : ∀ T, T < S.Tstar → PlantedBefore S T j →
        ContDiffOn ℝ ∞ g (Ico (S.tIn j) T)), ContDiffOn ℝ ∞ g (S.Iwin j) := by
      intro g sel
      apply ODE.contDiffOn_Ico_of_forall_lt
      intro T hTs
      obtain ⟨T', hTT', hT's, hpb⟩ := hT.pick hj hTs
      exact (sel T' hT's hpb).mono (Ico_subset_Ico le_rfl hTT'.le)
    exact ⟨key _ fun T hTs hpb ↦ ((h T hTs).1 j hj hpb).1,
      key _ fun T hTs hpb ↦ ((h T hTs).1 j hj hpb).2.1,
      keyV _ fun T hTs hpb ↦ ((h T hTs).1 j hj hpb).2.2.1,
      keyR _ fun T hTs hpb ↦ ((h T hTs).1 j hj hpb).2.2.2.1,
      keyR _ fun T hTs hpb ↦ ((h T hTs).1 j hj hpb).2.2.2.2.1,
      keyR _ fun T hTs hpb ↦ ((h T hTs).1 j hj hpb).2.2.2.2.2⟩
  · exact ODE.contDiffOn_Ico_of_forall_lt (fun T hTs ↦ (h T hTs).2.1)
  · intro m hm
    constructor
    · apply contDiffOn_Ioo_of_forall_lt
      intro T hTs
      obtain ⟨T', hTT', hT's, hpb⟩ := hT.pick hm hTs
      exact ((h T' hT's).2.2.1 m hm hpb).1.mono (Ioo_subset_Ioo le_rfl hTT'.le)
    · apply contDiffOn_Ioo_of_forall_lt
      intro T hTs
      obtain ⟨T', hTT', hT's, hpb⟩ := hT.pick hm hTs
      exact ((h T' hT's).2.2.1 m hm hpb).2.mono (Ioo_subset_Ioo le_rfl hTT'.le)
  · intro m hm
    obtain ⟨htinA, htA⟩ := hT.tA_mem m hm
    obtain ⟨T, hAT, hTs, hpb⟩ := hT.pick hm htA
    obtain ⟨a1, a2, d, hd, hder⟩ := (h T hTs).2.2.2 m hm hpb
    exact ⟨a1, a2, d, hd, ODE.hasDerivWithinAt_Ico_of_lt hAT hder⟩

end StageAnalysis
end AffineCore
