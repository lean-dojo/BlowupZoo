/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.CloseInstancesB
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
# The stretch of the older covectors up to the top steer

`stretch_at_top` bounds the length of every covector `ζ_{j'}` with `1 ≤ j' ≤ j + 1` between
`1 - kZetaLen εs` and `3/2 + kZetaLen εs` from its planting time up to the end of the steer of layer
`j + 1`. Each time in that range lies in the window of some stage (`window_of_mem`), where the facts
of Lemma S up to `tIn (j + 1)` and the closing statements give the bound.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace StretchBelow

open Protocol Leaves StageAnalysis

/-- If the stages from `j'` to `J` are chained, `tB n = tIn (n + 1)`, every time in `[tIn j', tB J]`
lies in the stage window `Wwin n` of some `n` between `j'` and `J`. -/
private theorem window_of_mem (S : SkeletonReadout) {j' J : ℕ} (hj : j' ≤ J)
    (hchain : ∀ n : ℕ, j' ≤ n → n < J → S.tB n = S.tIn (n + 1)) {t : ℝ}
    (ht : t ∈ Icc (S.tIn j') (S.tB J)) :
    ∃ n : ℕ, j' ≤ n ∧ n ≤ J ∧ t ∈ S.Wwin n := by
  induction J, hj using Nat.le_induction generalizing t with
  | base => exact ⟨j', le_rfl, le_rfl, ht⟩
  | succ J hJ ih =>
    by_cases hle : t ≤ S.tB J
    · obtain ⟨n, h1, h2, hn⟩ :=
        ih (fun n hn1 hn2 ↦ hchain n hn1 (Nat.lt_succ_of_lt hn2)) ⟨ht.1, hle⟩
      exact ⟨n, h1, Nat.le_succ_of_le h2, hn⟩
    · refine ⟨J + 1, Nat.le_succ_of_le hJ, le_rfl, ?_, ht.2⟩
      rw [← hchain J hJ (Nat.lt_succ_self J)]
      exact (not_le.1 hle).le

/-- In standing, with the stage conclusions, the stage index `j + 1` at the next planting, the
closed statements and the facts of Lemma S up to `tIn (j + 1)`, every covector `ζ_{j'}` with
`1 ≤ j' ≤ j + 1` has length in `[1 - kZetaLen εs, 3/2 + kZetaLen εs]` on `[tIn j', tB (j + 1)]`. -/
theorem stretch_at_top (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((R d).runData d.pd d.j))
    (hidxB : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hCS : CloseStatements)
    (hF : ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1))) :
    ∀ j' : ℕ, 1 ≤ j' → j' ≤ d.j + 1 →
      ∀ t ∈ Icc (d.S.tIn j') (d.S.tB (d.j + 1)),
        1 - d.L.kZetaLen * d.epsS ≤ ‖d.S.zeta j' t‖ ∧
          ‖d.S.zeta j' t‖ ≤ 3 / 2 + d.L.kZetaLen * d.epsS := by
  intro j' h1 hj t ht
  have hj1 := hst.one_le
  have hkZ : 0 ≤ d.L.kZetaLen * d.epsS := mul_nonneg hst.hL.kZetaLen_pos.le hst.hεs.le
  have hvi : ∀ n : ℕ, 2 ≤ n → n ≤ d.j + 1 → j' ≤ n → ∀ u ∈ d.S.Wwin n,
      1 - d.L.kZetaLen * d.epsS ≤ ‖d.S.zeta j' u‖ ∧
        ‖d.S.zeta j' u‖ ≤ 3 / 2 + d.L.kZetaLen * d.epsS := by
    intro n h2 hn hjn u hu
    have up : CloseInstancesB.UpperAt d n := by
      rcases Nat.lt_or_ge n (d.j + 1) with hlt | hge
      · exact CloseInstancesB.upperAt_below d hst hCS h2 (by omega)
      · have : n = d.j + 1 := le_antisymm hn hge
        rw [this]
        exact CloseInstancesB.upperAt_top d hst hC hidxB hCS
    exact (up.holdLengths.2.1 j' h1 hjn u hu).1
  by_cases htop : d.S.tIn (d.j + 1) ≤ t
  · exact hvi (d.j + 1) (by omega) le_rfl hj t ⟨htop, ht.2⟩
  · have hT : t < d.S.tIn (d.j + 1) := not_le.1 htop
    rcases Nat.lt_or_ge j' 2 with hj2 | hj2
    · have hj' : j' = 1 := by omega
      subst hj'
      have hpb : PlantedBefore d.S (d.S.tIn (d.j + 1)) 1 := by
        intro i hi1 hi2
        have : i = 1 := by omega
        subst this
        exact lt_of_le_of_lt ht.1 hT
      have h := (hF.c 1 le_rfl hpb).2 t ⟨ht.1, hT⟩
      have h1eq : ‖d.S.zeta 1 t‖ = 1 := h.2.2.2.2.2.2.1 rfl
      rw [h1eq]
      constructor <;> linarith
    · have hchain : ∀ n : ℕ, j' ≤ n → n < d.j → d.S.tB n = d.S.tIn (n + 1) :=
        fun n hn1 hn2 ↦ (hst.hH.times n (by omega) (by omega)).2.2.2
      have hjj : j' ≤ d.j := by
        by_contra hcon
        have : j' = d.j + 1 := by omega
        subst this
        exact absurd ht.1 (not_le.2 hT)
      have htB : d.S.tB d.j = d.S.tIn (d.j + 1) := (hst.hH.times d.j hj1 (Nat.lt_succ_self _)).2.2.2
      obtain ⟨n, hn1, hn2, htn⟩ := window_of_mem d.S hjj hchain ⟨ht.1, by rw [htB]; exact hT.le⟩
      exact hvi n (by omega) (by omega) hn1 t htn

end StretchBelow
end StageAux
end Skeleton
end AffineCore
