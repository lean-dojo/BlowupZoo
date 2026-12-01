/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.PlantBridge
import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.GrowthAdequate
import AffineCore.Skeleton.Framework.StageAux.GenSlots
import AffineCore.Skeleton.Framework.StageAux.GenDict
import AffineCore.Skeleton.Framework.StageAux.GenStandingOf
public import AffineCore.Skeleton.Framework.StageAux.GenBoxSlots
import AffineCore.Skeleton.Framework.StageAux.GenGrowthSlots
import AffineCore.Skeleton.Framework.StageAux.Us0OfLetters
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
# The box-side slot from the planted slope

We prove the slot `GenBoxSlots.BoxSideSlot`, the box facts of a generic stage that only need the
pre-standing assumptions `GenPreStanding`, from the slot `Us0Slot` that the planted growing-mode
slope `u*₀` lies within `1 ± kGyr εs` of `N / σ` (`boxSideSlot_of`). The positivity of the seed
amplitude and of `u*₀` comes from the same assumptions. `boxSideSlot_of_pre` closes the slot from
the schedule slot `GenStandingOf.GenSchedSlot`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace BoxSideSeed

open Protocol Protocol.StageSetup Leaves

/-- Under the pre-standing assumptions at stage `n`, the planted amplitude `seedAmpAt` is
positive. -/
private theorem seedAmpAt_pos_of_pre {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    0 < BoxesGeneric.seedAmpAt (protocolData W.CS P N1 k) n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := s.hn; omega⟩
  change 0 < Readings.Pamp (Readout.stageSetup (protocolData W.CS P N1 k) (n' + 1)).x0
      (Fin.last (n' + 1))
  rw [Protocol.stageSetup_succ_x0, Protocol.Pamp_plantState_last]
  exact neg_pos.mpr (GrowthPlanting.seed_neg (GenGrowthSlots.preStanding_of_pre s))

/-- Under the pre-standing assumptions and `Us0Facts`, the planted slope `ustarAt` is positive. -/
private theorem ustarAt_pos_of_us0 {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenPreStanding W L P ε εs N1 k n)
    (hu : GrowthAdequate.Us0Facts W P N1 k n (4 * L.kGyr * εs)) :
    0 < BoxesGeneric.ustarAt (protocolData W.CS P N1 k) n := by
  have hlo := hu.us0_lo
  have hg : 0 < 1 - 4 * L.kGyr * εs / 4 := by
    have := s.hsmall.gyr_small
    linarith
  have hN : 0 < N P N1 (n + 1) :=
    one_pos.trans (GrowthPlanting.one_lt_N_of_pre
      (GenGrowthSlots.preStanding_of_pre s) (n + 1) (by omega))
  have hσ : 0 < Readout.sigma (protocolData W.CS P N1 k) (n - 1) := by
    have h := (GenDict.scales_of_pre s).2.1 (n - 1) (by have := s.hn; omega)
    exact h
  exact lt_of_lt_of_le (mul_pos hg (div_pos hN hσ)) hlo

/-- The slot that at every stage in pre-standing the planted slope satisfies `Us0Facts` with
tolerance `4 kGyr εs`: `u*₀` is within a factor `1 ± kGyr εs` of `N_{n+1} / σ_{n-1}`. -/
def Us0Slot : Prop :=
  ∀ (W : StageWindows) (L : StageAnalysis.StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ),
    GenSlots.GenPreStanding W L P ε εs N1 k n → GrowthAdequate.Us0Facts W P N1 k n (4 * L.kGyr * εs)

/-- The box-side slot `GenBoxSlots.BoxSideSlot` follows from `Us0Slot`. -/
private theorem boxSideSlot_of (hUs0 : Us0Slot) : GenBoxSlots.BoxSideSlot :=
  fun W L P ε εs N1 k n s ↦
    { ustar_pos := ustarAt_pos_of_us0 s (hUs0 W L P ε εs N1 k n s)
      seedAmp_pos := seedAmpAt_pos_of_pre s }

/-- Under the pre-standing assumptions at stage `n`, the amplitudes of the old layers at planting
satisfy `GrowthPlanting.OldAmpsAtPlanting` for the generic leaf data. -/
private theorem oldAmps_of_pre {W : StageWindows} {L : StageAnalysis.StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {n : ℕ} (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    GrowthPlanting.OldAmpsAtPlanting (GenStandingOf.genLeafData W L P ε εs N1 k n) :=
  GrowthPlanting.oldAmpsAtPlanting_of_pre (GenGrowthSlots.preStanding_of_pre s)
    (GrowthPlanting.oldAmps_lines_of_pre (GenGrowthSlots.preStanding_of_pre s) s.hL s.hDom rfl)
    s.hL.kARate_pos.le

/-- Under the schedule slot and the pre-standing assumptions, the planted slope satisfies
`Us0Facts`. -/
private theorem us0_of_pre (hS : GenStandingOf.GenSchedSlot) {W : StageWindows}
    {L : StageAnalysis.StageLetters} {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenPreStanding W L P ε εs N1 k n) :
    GrowthAdequate.Us0Facts W P N1 k n (4 * L.kGyr * εs) :=
  Us0OfLetters.us0Facts_ofLetters (GenStandingOf.genLeafData W L P ε εs N1 k n)
    (GenGrowthSlots.preStanding_of_pre s) rfl s.hL s.hDom s.hεle
    (GenStandingOf.idxIn_of_pre s (hS W L P ε εs N1 k n s).2) (oldAmps_of_pre s)

/-- `Us0Slot` follows from the schedule slot `GenStandingOf.GenSchedSlot`. -/
private theorem us0Slot_of_pre (hS : GenStandingOf.GenSchedSlot) : Us0Slot :=
  fun _ _ _ _ _ _ _ _ s ↦ us0_of_pre hS s

/-- The box-side slot follows from the schedule slot `GenStandingOf.GenSchedSlot`. -/
theorem boxSideSlot_of_pre (hS : GenStandingOf.GenSchedSlot) : GenBoxSlots.BoxSideSlot :=
  boxSideSlot_of (us0Slot_of_pre hS)

end BoxSideSeed
end StageAux
end Skeleton
end AffineCore
