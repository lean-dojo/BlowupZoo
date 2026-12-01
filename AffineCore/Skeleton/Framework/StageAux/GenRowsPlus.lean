/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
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
# The (+) item of a generic stage from its statements

`plusItem_of_statements`: the (+) item `StageAnalysis.PlusItem` of Lemma S at stage `m ≥ 2` from the
closure, the root and landing statements and the bound on the top pair.
-/

public section

noncomputable section

open Set MeasureTheory


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenRowsPlus

/-- The (+) item of Lemma S at stage `m ≥ 2` from the plus statements of the stage. -/
theorem plusItem_of_statements (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (hm : 2 ≤ m)
    (hSE : StageAnalysis.SmallEnough W L P ε εs)
    (htimes : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tA m ∧
      (Protocol.readout W P N1 k).tA m ≤ (Protocol.readout W P N1 k).tOne m ∧
      (Protocol.readout W P N1 k).tOne m ≤ (Protocol.readout W P N1 k).tB m)
    (hσ : 0 < (Protocol.readout W P N1 k).sigma (m - 1))
    (hϖ : 0 ≤ (Protocol.readout W P N1 k).varpi P N1 k m)
    (hLs : 0 ≤ logGain P N1 k m * Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k m))
    (hN : 0 ≤ N P N1 m) (hcv : 0 ≤ W.cv) (hs0 : 0 ≤ (Protocol.readout W P N1 k).sTilt P N1 k m)
    (hcl : StageAnalysis.Closure W L P ε εs N1 k m) (hfam : StageAnalysis.FamilyAtLam W P N1 k m)
    (hroot : StageAnalysis.Root W L P εs N1 k m)
    (hlv : StageAnalysis.LandingValues W L P εs N1 k (Protocol.readout W P N1 k) m)
    (htop : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tOne m),
      (Protocol.readout W P N1 k).Theta m t < 0 ∧
      |(Protocol.readout W P N1 k).Omega m t| ≤ (1 + L.kTopPair * εs) * N P N1 m *
        (Protocol.readout W P N1 k).Pamp m t / (Protocol.readout W P N1 k).sigma (m - 1)) :
    StageAnalysis.PlusItem W P ε N1 k (Protocol.readout W P N1 k) m := by
  have hm1 : m ≠ 1 := by omega
  obtain ⟨h01, h12, h23⟩ := htimes
  obtain ⟨-, -, -, -, ⟨hlam, -, -⟩, hmu, -⟩ := hroot
  obtain ⟨-, hblend, hsteer⟩ := hcl _ hlam
  have htr : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).phi m t =
        (Protocol.readout W P N1 k).phi m t ∧
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).phi (m - 1) t =
        (Protocol.readout W P N1 k).phi (m - 1) t ∧
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Theta m t =
        (Protocol.readout W P N1 k).Theta m t ∧
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Omega m t =
        (Protocol.readout W P N1 k).Omega m t ∧
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Omega (m - 1) t =
        (Protocol.readout W P N1 k).Omega (m - 1) t := by
    intro t ht
    obtain ⟨-, hj⟩ := hfam.2 t ht
    obtain ⟨-, -, -, hφ, hΘ, hΩ⟩ := hj m (by omega) le_rfl
    obtain ⟨-, -, -, hφ', -, hΩ'⟩ := hj (m - 1) (by omega) (Nat.sub_le m 1)
    exact ⟨hφ, hφ', hΘ, hΩ, hΩ'⟩
  have hPamp : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)).Pamp m t =
        (Protocol.readout W P N1 k).Pamp m t := by
    intro t ht; unfold SkeletonReadout.Pamp; rw [(htr t ht).2.2.1]
  have htA_mem : (Protocol.readout W P N1 k).tA m ∈
      Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m) :=
    ⟨h01, h12.trans h23⟩
  have hphiW := hSE.phi_window
  have hphiP := hSE.phiPrev_window
  have hGall := hSE.gainAll_window
  have hOmAll := hSE.omegaAll_window
  have hTP := hSE.topPair_window
  have hvst := hSE.vsteer_eps
  have hbp := hSE.blendPrev_eps
  have hmu_eps := hSE.mu_eps
  have hgw := hSE.gain_window
  have hge := hSE.gain_eps
  have hre := hSE.rhoLand_eps
  have htpe := hSE.topPair_eps
  have hS : ∀ t ∈ (Protocol.readout W P N1 k).Swin m,
      |(Protocol.readout W P N1 k).phi m t| ≤ W.Cphi * (Protocol.readout W P N1 k).varpi P N1 k m ∧
      |(Protocol.readout W P N1 k).phi (m - 1) t| ≤
          (W.Cphi + W.Cvth) * (Protocol.readout W P N1 k).varpi P N1 k m ∧
      (Protocol.readout W P N1 k).Theta m t < 0 ∧ 0 < (Protocol.readout W P N1 k).Pamp m t ∧
      0 < (Protocol.readout W P N1 k).Pamp m ((Protocol.readout W P N1 k).tA m) ∧
      W.GallLo ≤ Real.log ((Protocol.readout W P N1 k).Pamp m t / (Protocol.readout W P N1 k).Pamp m
          ((Protocol.readout W P N1 k).tA m)) ∧
      Real.log ((Protocol.readout W P N1 k).Pamp m t / (Protocol.readout W P N1 k).Pamp m
          ((Protocol.readout W P N1 k).tA m)) ≤ W.GallHi ∧
      (Protocol.readout W P N1 k).Omega (m - 1) t ≤
          W.CWall * (Protocol.readout W P N1 k).sigma (m - 1) ∧
      |(Protocol.readout W P N1 k).Omega m t| ≤
          W.COmHat * N P N1 m * (Protocol.readout W P N1 k).Pamp m t /
        (Protocol.readout W P N1 k).sigma (m - 1) ∧
      |(Protocol.readout W P N1 k).Omega m t| ≤
          (1 + ε) * W.cv * N P N1 m * (Protocol.readout W P N1 k).Pamp m t /
        (Protocol.readout W P N1 k).sigma (m - 1) := by
    intro t ht
    have htW : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m) :=
      ⟨(h01.trans h12).trans ht.1, ht.2⟩
    obtain ⟨hφ, hφ', hΘ, hΩ, hΩ'⟩ := htr t htW
    obtain ⟨-, -, cφ, cφ', -, cΘ, cP, cPa, ⟨cgl, cgh⟩, ⟨-, cΩ'⟩, cΩ⟩ := hsteer t ht
    rw [hφ] at cφ; rw [hφ'] at cφ'; rw [hΘ] at cΘ; rw [hPamp t htW] at cP cgl cgh cΩ
    rw [hPamp _ htA_mem] at cPa cgl cgh; rw [hΩ'] at cΩ'; rw [hΩ] at cΩ
    have hNP : 0 ≤ N P N1 m * (Protocol.readout W P N1 k).Pamp m t := mul_nonneg hN cP.le
    refine ⟨cφ.trans (mul_le_mul_of_nonneg_right hphiW hϖ),
        cφ'.trans (mul_le_mul_of_nonneg_right (by linarith) hϖ),
      cΘ, cP, cPa, hGall.1.trans cgl, cgh.trans hGall.2,
        cΩ'.trans (mul_le_mul_of_nonneg_right hOmAll hσ.le), ?_, ?_⟩
    · rw [le_div_iff₀ hσ]
      calc |(Protocol.readout W P N1 k).Omega m t| * (Protocol.readout W P N1 k).sigma (m - 1)
          ≤ W.cv * (1 + L.kVsteer * εs) * N P N1 m * (Protocol.readout W P N1 k).Pamp m t := cΩ
        _ = W.cv * (1 + L.kVsteer * εs) *
            (N P N1 m * (Protocol.readout W P N1 k).Pamp m t) := by ring
        _ ≤ W.COmHat * (N P N1 m * (Protocol.readout W P N1 k).Pamp m t) :=
          mul_le_mul_of_nonneg_right hTP.1 hNP
        _ = W.COmHat * N P N1 m * (Protocol.readout W P N1 k).Pamp m t := by ring
    · rw [le_div_iff₀ hσ]
      calc |(Protocol.readout W P N1 k).Omega m t| * (Protocol.readout W P N1 k).sigma (m - 1)
          ≤ W.cv * (1 + L.kVsteer * εs) * N P N1 m * (Protocol.readout W P N1 k).Pamp m t := cΩ
        _ = W.cv * (1 + L.kVsteer * εs) *
            (N P N1 m * (Protocol.readout W P N1 k).Pamp m t) := by ring
        _ ≤ W.cv * (1 + ε) * (N P N1 m * (Protocol.readout W P N1 k).Pamp m t) := by
            apply mul_le_mul_of_nonneg_right _ hNP
            exact mul_le_mul_of_nonneg_left (by linarith) hcv
        _ = (1 + ε) * W.cv * N P N1 m * (Protocol.readout W P N1 k).Pamp m t := by ring
  have hGB : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tOne m),
      0 ≤ N P N1 m * (Protocol.readout W P N1 k).Pamp m t /
        (Protocol.readout W P N1 k).sigma (m - 1) ∧
      |(Protocol.readout W P N1 k).Omega m t| ≤ (1 + L.kTopPair * εs) *
        (N P N1 m * (Protocol.readout W P N1 k).Pamp m t /
          (Protocol.readout W P N1 k).sigma (m - 1)) := by
    intro t ht
    obtain ⟨hΘ, hΩ⟩ := htop t ht
    have hP : 0 < (Protocol.readout W P N1 k).Pamp m t := by unfold SkeletonReadout.Pamp; linarith
    refine ⟨div_nonneg (mul_nonneg hN hP.le) hσ.le, ?_⟩
    calc |(Protocol.readout W P N1 k).Omega m t| ≤ _ := hΩ
      _ = _ := by ring
  obtain ⟨⟨lΩ, lζ, lφ⟩, -, ⟨lρ1, lρ2⟩, -, ⟨-, -, lg1, lg2, -, -⟩⟩ := hlv
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun _ t ht ↦ ?_, hlam, fun _ ↦
      ?_, fun h1 ↦ absurd h1 hm1,
    hgw.1.trans lg1, lg2.trans hgw.2, fun _ ↦ ⟨by linarith, by linarith⟩, fun h1 ↦ absurd h1 hm1,
    lφ, lζ, lΩ, by linarith, by linarith⟩
  · obtain ⟨a1, a2, a3, -, -, a6, a7, a8, a9, a10⟩ := hS t ht
    exact ⟨fun _ ↦ ⟨a1, a2⟩, fun h1 ↦ absurd h1 hm1, a3, a6, a7, fun _ ↦ a8, a9, fun _ ↦
        a10, fun h1 ↦ absurd h1 hm1⟩
  · have ht' : t ∈ Icc ((Protocol.readout W P N1 k).tIn m)
        ((Protocol.readout W P N1 k).tOne m) := by
      rcases ht with h | h
      · exact ⟨h.1, h.2.trans h12⟩
      · exact ⟨h01.trans h.1, h.2⟩
    obtain ⟨hnn, hb⟩ := hGB t ht'
    calc |(Protocol.readout W P N1 k).Omega m t| ≤ _ := hb
      _ ≤ (1 + ε) * (N P N1 m * (Protocol.readout W P N1 k).Pamp m t /
          (Protocol.readout W P N1 k).sigma (m - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = _ := by ring
  · rcases le_or_gt t ((Protocol.readout W P N1 k).tOne m) with hle | hgt
    · obtain ⟨hnn, hb⟩ := hGB t ⟨ht.1, hle⟩
      calc |(Protocol.readout W P N1 k).Omega m t| ≤ _ := hb
        _ ≤ W.COmHat * (N P N1 m * (Protocol.readout W P N1 k).Pamp m t /
            (Protocol.readout W P N1 k).sigma (m - 1)) :=
            mul_le_mul_of_nonneg_right hTP.2 hnn
        _ = _ := by ring
    · exact (hS t ⟨hgt.le, ht.2⟩).2.2.2.2.2.2.2.2.1
  · have htW : t ∈ Icc ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m) :=
      ⟨h01.trans ht.1, ht.2.trans h23⟩
    obtain ⟨-, hφ', -, -, hΩ'⟩ := htr t htW
    obtain ⟨bφ, bΩ, -⟩ := hblend t ht
    rw [hφ'] at bφ; rw [hΩ'] at bΩ
    exact ⟨bφ.trans (mul_le_mul_of_nonneg_right hbp hs0),
        bΩ.trans (mul_le_mul_of_nonneg_right hbp hσ.le)⟩
  · obtain ⟨hlo, hhi⟩ := hmu
    refine ⟨le_trans ?_ hlo, hhi⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hLs

end GenRowsPlus
end StageAux
end Skeleton
end AffineCore
