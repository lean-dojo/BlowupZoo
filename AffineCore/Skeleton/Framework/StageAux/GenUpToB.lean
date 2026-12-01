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
# The (+) and (H4) statements up to a time

`LandingBoundsUpTo` and `CoefficientBoundsUpTo` quantify over the layers planted before a time `T`.
They unfold into items (`landingClausesUpTo_iff`, `coeffBoundsUpTo_iff`, with the rows `H4Static`
and `H4Tail`), and they extend from one time to a later one once the newly planted layers are
checked (`plus_upTo_extend`, `H4_upTo_extend`), in particular across one stage
(`plus_upTo_succ_of_items`, `H4_upTo_succ_of_items`).
-/

public section

noncomputable section

open Set MeasureTheory


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToB


/-- `LandingBoundsUpTo` up to `T` holds exactly when every layer planted before `T` satisfies
`PlusItem`. -/
private theorem landingClausesUpTo_iff (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (T : ℝ) :
    StageAnalysis.LandingBoundsUpTo W P ε N1 k S T ↔
      ∀ m : ℕ, 1 ≤ m → StageAnalysis.PlantedBefore S T m → StageAnalysis.PlusItem W P ε N1 k S m :=
  Iff.rfl

/-- The static (H4) clauses of stage `m`: positive coefficients, rate, slope and eigen windows and
coefficient rates on the growth window, the hit time, the planted slope, and the steer masses. -/
@[expose] def H4Static (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (m : ℕ) : Prop :=
  (∀ t ∈ S.Gwin m,
    0 < S.acoef P N1 k m t ∧ 0 < S.bcoef P N1 m t ∧
    (Window.relTol ε).MemScaled (S.Gam P N1 k m)
      (Real.sqrt (S.acoef P N1 k m t * S.bcoef P N1 m t)) ∧
    (Window.relTol ε).Mem
      (S.slope m t / Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t)) ∧
    (Window.relTol ε).Mem
      ((N P N1 m / S.sigma (m - 1)) / Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t)) ∧
    ∃ da db : ℝ, HasDerivWithinAt (S.acoef P N1 k m) da (S.Gwin m) t ∧
      HasDerivWithinAt (S.bcoef P N1 m) db (S.Gwin m) t ∧
      |da / S.acoef P N1 k m t| + |db / S.bcoef P N1 m t| ≤ ε * S.Gam P N1 k m / logGain P N1 k m ∧
      (m ≤ 2 → da = 0 ∧ db = 0)) ∧
  S.tA m - S.tIn m ≤ (1 + ε) * logGain P N1 k m / S.Gam P N1 k m ∧
  S.Omega m (S.tIn m) =
    Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m)) * S.Theta m (S.tIn m) ∧
  (Window.relTol ε).Mem
    ((N P N1 m / S.sigma (m - 1)) /
      Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m))) ∧
  (m = 1 → N P N1 m / S.sigma (m - 1) =
    Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m))) ∧
  IntegrableOn (fun t ↦ |S.ahat P N1 k m t| + |S.bhat m t|) (Icc (S.tA m) (S.tB m)) ∧
  ∫ t in Icc (S.tA m) (S.tB m), (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ W.Cst

/-- The tail (H4) clauses of stage `m` up to `T`: the parked layer on its hold, and the masses of
`ahat` and `bhat` after it. -/
@[expose]
def H4Tail (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (T : ℝ) (m : ℕ) : Prop :=
  (∀ t ∈ Icc (S.tB m) (S.tA (m + 1)), (S.zeta m t) 0 = 0 ∧ S.Omega m t = 0 ∧ S.bhat m t = 0) ∧
  IntegrableOn (fun t ↦ |S.ahat P N1 k m t|) (Icc (S.tB m) (S.tA (m + 1))) ∧
  ∫ t in Icc (S.tB m) (S.tA (m + 1)), |S.ahat P N1 k m t| ≤ W.Ch ∧
  ∫ t in Icc (S.tB m) (S.tA (m + 1)), |S.ahat P N1 k m t| ≤
    (1 + ε) * Real.sin (S.sTilt P N1 k m) ∧
  IntegrableOn (fun t ↦ |S.ahat P N1 k m t| + |S.bhat m t|)
    (Ico (S.tA (m + 1)) T) ∧
  ∫ t in Ico (S.tA (m + 1)) T, (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ ε ∧
  ∫ t in Ico (S.tA (m + 1)) T, (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ W.Ctl

/-- `CoefficientBoundsUpTo` up to `T` holds exactly when every layer planted before `T` has its
static row and, once the next layer is planted, its tail row. -/
private theorem coeffBoundsUpTo_iff (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (T : ℝ) :
    StageAnalysis.CoefficientBoundsUpTo W P ε N1 k S T ↔
      ∀ m : ℕ, 1 ≤ m → StageAnalysis.PlantedBefore S T m →
        H4Static W P ε N1 k S m ∧
            (StageAnalysis.PlantedBefore S T (m + 1) → H4Tail W P ε N1 k S T m) := by
  constructor
  · intro h m hm hp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h m hm hp
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩
  · intro h m hm hp
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h m hm hp
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Layers below a planted layer are planted. -/
theorem plantedBefore_of_le {S : SkeletonReadout} {T : ℝ} {m i : ℕ}
    (h : StageAnalysis.PlantedBefore S T m)
    (hi : i ≤ m) : StageAnalysis.PlantedBefore S T i :=
  fun l hl hli ↦ h l hl (hli.trans hi)

/-- With the earlier layers planted by `tIn (j + 1)` and a nondegenerate stage `j + 1`, a layer is
planted before `tB (j + 1)` exactly when its index is at most `j + 1`. -/
theorem plantedBefore_tB_iff (S : SkeletonReadout) (j : ℕ)
    (hchain : StageAnalysis.PlantedBefore S (S.tIn (j + 1)) j)
    (hnondeg : S.tIn (j + 1) < S.tB (j + 1)) (hnext : S.tB (j + 1) ≤ S.tIn (j + 2)) (m : ℕ) :
    StageAnalysis.PlantedBefore S (S.tB (j + 1)) m ↔ m ≤ j + 1 := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact absurd (h (j + 2) (by omega) hlt) (not_lt.2 hnext)
  · intro hm i hi him
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact (hchain i hi (by omega)).trans hnondeg
    · have : i = j + 1 := by omega
      rw [this]; exact hnondeg

/-- Extends `LandingBoundsUpTo` from `T₀` to `T₁` by checking `PlusItem` for the layers planted
between them. -/
private theorem plus_upTo_extend {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {T₀ T₁ : ℝ} (hprev : StageAnalysis.LandingBoundsUpTo W P ε N1 k S T₀)
    (hnew : ∀ m : ℕ, 1 ≤ m → StageAnalysis.PlantedBefore S T₁ m → ¬
        StageAnalysis.PlantedBefore S T₀ m →
      StageAnalysis.PlusItem W P ε N1 k S m) :
    StageAnalysis.LandingBoundsUpTo W P ε N1 k S T₁ := by
  rw [landingClausesUpTo_iff] at hprev ⊢
  intro m hm hp
  by_cases h0 : StageAnalysis.PlantedBefore S T₀ m
  · exact hprev m hm h0
  · exact hnew m hm hp h0

/-- Extends `CoefficientBoundsUpTo` from `T₀` to `T₁` by checking the static rows of the new layers
and the tail rows up to `T₁`. -/
private theorem H4_upTo_extend {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {T₀ T₁ : ℝ} (hprev : StageAnalysis.CoefficientBoundsUpTo W P ε N1 k S T₀)
    (hnew : ∀ m : ℕ, 1 ≤ m → StageAnalysis.PlantedBefore S T₁ m → ¬
        StageAnalysis.PlantedBefore S T₀ m →
      H4Static W P ε N1 k S m)
    (htail : ∀ m : ℕ, 1 ≤ m → StageAnalysis.PlantedBefore S T₁ (m + 1) → H4Tail W P ε N1 k S T₁ m) :
    StageAnalysis.CoefficientBoundsUpTo W P ε N1 k S T₁ := by
  rw [coeffBoundsUpTo_iff] at hprev ⊢
  intro m hm hp
  refine ⟨?_, htail m hm⟩
  by_cases h0 : StageAnalysis.PlantedBefore S T₀ m
  · exact (hprev m hm h0).1
  · exact hnew m hm hp h0

/-- Extends `LandingBoundsUpTo` across stage `j + 1` from its `PlusItem`. -/
theorem plus_upTo_succ_of_items {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {j : ℕ}
    (hprev : StageAnalysis.LandingBoundsUpTo W P ε N1 k S (S.tIn (j + 1)))
    (hchain : StageAnalysis.PlantedBefore S (S.tIn (j + 1)) j)
    (hnondeg : S.tIn (j + 1) < S.tB (j + 1)) (hnext : S.tB (j + 1) ≤ S.tIn (j + 2))
    (hnew : StageAnalysis.PlusItem W P ε N1 k S (j + 1)) :
    StageAnalysis.LandingBoundsUpTo W P ε N1 k S (S.tB (j + 1)) := by
  refine plus_upTo_extend hprev (fun m hm hp h0 ↦ ?_)
  have hle := (plantedBefore_tB_iff S j hchain hnondeg hnext m).1 hp
  rcases Nat.lt_or_ge m (j + 1) with hlt | hge
  · exact (h0 (plantedBefore_of_le hchain (by omega))).elim
  · have : m = j + 1 := by omega
    subst this; exact hnew

/-- Extends `CoefficientBoundsUpTo` across stage `j + 1` from its static row and the tail rows of
the earlier stages. -/
theorem H4_upTo_succ_of_items {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {j : ℕ}
    (hprev : StageAnalysis.CoefficientBoundsUpTo W P ε N1 k S (S.tIn (j + 1)))
    (hchain : StageAnalysis.PlantedBefore S (S.tIn (j + 1)) j)
    (hnondeg : S.tIn (j + 1) < S.tB (j + 1)) (hnext : S.tB (j + 1) ≤ S.tIn (j + 2))
    (hnew : H4Static W P ε N1 k S (j + 1))
    (htail : ∀ m : ℕ, 1 ≤ m → m ≤ j → H4Tail W P ε N1 k S (S.tB (j + 1)) m) :
    StageAnalysis.CoefficientBoundsUpTo W P ε N1 k S (S.tB (j + 1)) := by
  refine H4_upTo_extend hprev (fun m hm hp h0 ↦ ?_) (fun m hm hp ↦ ?_)
  · have hle := (plantedBefore_tB_iff S j hchain hnondeg hnext m).1 hp
    rcases Nat.lt_or_ge m (j + 1) with hlt | hge
    · exact (h0 (plantedBefore_of_le hchain (by omega))).elim
    · have : m = j + 1 := by omega
      subst this; exact hnew
  · have hle := (plantedBefore_tB_iff S j hchain hnondeg hnext (m + 1)).1 hp
    exact htail m hm (by omega)

end GenUpToB
end StageAux
end Skeleton
end AffineCore
