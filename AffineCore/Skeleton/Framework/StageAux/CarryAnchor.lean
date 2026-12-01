/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Carrying the anchored increments of `HypH` to the next stage

The induction hypothesis `HypH` at stage `m` bounds the increments of the old layers since their
landing time (vorticity, `ρ`, `log Pamp`, gradient ratio) by a rate times the elapsed time. If the
same rate bound holds on the new stage window `[tIn m, tIn (m + 1)]`, it holds from the landing time
up to `tIn (m + 1)`, which is the form needed at stage `m + 1`. One lemma for each quantity.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace CarryAnchor

open StageAnalysis

/-- From `HypH` at stage `m` and the rate bound for `Ω_j - Ω_j(tB (j + 1))` on the new window, the
bound holds on `[tB (j + 1), tIn (m + 1)]` for every `j ≤ m - 1`. -/
theorem Omega_incr_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m) (hB : S.tB m = S.tIn (m + 1))
    (hnew : ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      S.Omega j t - S.Omega j (S.tB (j + 1)) ≤
        C.omegaRate S.sigma (S.sTilt P N1 k) j * (t - S.tB (j + 1))) :
    ∀ j, 1 ≤ j → j ≤ m + 1 - 2 → ∀ t ∈ Icc (S.tB (j + 1)) (S.tIn (m + 1)),
      S.Omega j t - S.Omega j (S.tB (j + 1)) ≤
        C.omegaRate S.sigma (S.sTilt P N1 k) j * (t - S.tB (j + 1)) := by
  intro j hj1 hjm t ht
  have h2 := H.two_le
  rcases Nat.lt_or_ge (j + 1) m with hjlt | hjge
  · rcases le_or_gt t (S.tIn m) with hle | hgt
    · exact H.Omega_incr j hj1 (by omega) t ⟨ht.1, hle⟩
    · exact hnew j hj1 (by omega) t ⟨hgt.le, ht.2⟩
  · have hj : j + 1 = m := by omega
    rw [hj, hB] at ht ⊢
    have htt : t = S.tIn (m + 1) := le_antisymm ht.2 ht.1
    rw [htt, sub_self, sub_self, mul_zero]

/-- From `HypH` at stage `m` and the rate bound for the increment of `ρ_j` on the new window, the
bound holds on `[tB j, tIn (m + 1)]`. -/
theorem rho_incr_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m)
    (hnew : ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      S.rho j t - S.rho j (S.tB j) ≤ C.rhoRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j)) :
    ∀ j, 1 ≤ j → j ≤ m + 1 - 2 → ∀ t ∈ Icc (S.tB j) (S.tIn (m + 1)),
      S.rho j t - S.rho j (S.tB j) ≤ C.rhoRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j) :=
  CloseCarry.forall_Icc_tB_succ H H.rho_incr hnew

/-- From `HypH` at stage `m` and the rate bound for `|log (Pamp_j / Pamp_j(tB j))|` on the new
window, the bound holds on `[tB j, tIn (m + 1)]`. -/
theorem logP_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m)
    (hnew : ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤
        C.logPRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j)) :
    ∀ j, 1 ≤ j → j ≤ m + 1 - 2 → ∀ t ∈ Icc (S.tB j) (S.tIn (m + 1)),
      |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤
        C.logPRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j) :=
  CloseCarry.forall_Icc_tB_succ H H.logP hnew

/-- From `HypH` at stage `m` and the rate bound for the change of the gradient ratio `Aamp_j / σ_j²`
on the new window, the bound holds on `[tB j, tIn (m + 1)]`. -/
theorem Aratio_old_succ {C : HypConsts} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} (H : HypH C P N1 k S m)
    (hnew : ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn m) (S.tIn (m + 1)),
      |S.Aamp P N1 j t / S.sigma j ^ 2 - S.Aamp P N1 j (S.tB j) / S.sigma j ^ 2| ≤
        C.aRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j)) :
    ∀ j, 1 ≤ j → j ≤ m + 1 - 2 → ∀ t ∈ Icc (S.tB j) (S.tIn (m + 1)),
      |S.Aamp P N1 j t / S.sigma j ^ 2 - S.Aamp P N1 j (S.tB j) / S.sigma j ^ 2| ≤
        C.aRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j) :=
  CloseCarry.forall_Icc_tB_succ H H.Aratio_old hnew

end CarryAnchor
end StageAux
end Skeleton
end AffineCore
