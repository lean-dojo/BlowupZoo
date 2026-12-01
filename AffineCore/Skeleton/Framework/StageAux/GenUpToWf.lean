/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.StageAux.UpToGlue
public import AffineCore.Skeleton.Framework.StageAux.GenUpToWd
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
import Mathlib.Topology.Sheaves.Init

/-!
# Lemma S (f) across a generic stage

Part (f) of Lemma S bounds the flow maps: `M M⁻¹ = id`, `det M = 1`, `‖M‖, ‖M⁻¹‖ ≤ CK / s` and the
gauge and cell bounds. `f_continue` extends its induction form `FlowMapBoundsUpTo` from
`tIn (j + 1)` to `tB (j + 1)` from the frame step `HoldFlowMaps`, with the constants of the schedule
(`f_consts`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace GenUpToWf

open StageAnalysis

/-- A time of `[a, T')` lies in `[a, T)` or in `[T, T')`. -/
theorem f_mem_Ico_cases {a T T' t : ℝ} (ht : t ∈ Ico a T') : t ∈ Ico a T ∨ (T ≤ t ∧ t < T') :=
  (lt_or_ge t T).elim (fun h ↦ Or.inl ⟨ht.1, h⟩) (fun h ↦ Or.inr ⟨h, ht.2⟩)

/-- A property on `[T, T']` holds on `[T, T')`. -/
private theorem f_forall_Ico_of_Icc {p : ℝ → Prop} {T T' : ℝ} (h : ∀ t ∈ Icc T T', p t) :
    ∀ t ∈ Ico T T', p t := fun t ht ↦ h t ⟨ht.1, ht.2.le⟩

/-- For stages `2 ≤ m ≤ j + 1`: `s_m > 0`, `CK / s_m ≤ σ_{m-1} ≤ gaugePi`, `(CK / s_m)² ≤ gaugePi`,
and `CK ell / s_m ≤ 1/4`. -/
private theorem f_consts {W : StageWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {j : ℕ}
    (hschedF : ScheduleFacts W P εs N1 k S.sigma) (hclk : SchedClockLaw W P N1 S.sigma j)
    {m : ℕ} (hm : 2 ≤ m) (hmj : m ≤ j + 1) :
    0 < S.sTilt P N1 k m ∧ W.CK / S.sTilt P N1 k m ≤ S.sigma (m - 1) ∧
      S.sigma (m - 1) ≤ gaugePi P N1 m ∧ (W.CK / S.sTilt P N1 k m) ^ 2 ≤ gaugePi P N1 m ∧
      0 ≤ ell P N1 m ∧ W.CK / S.sTilt P N1 k m * ell P N1 m ≤ 1 / 4 := by
  have hc : SchedClockLaw W P N1 S.sigma (j + 1 - 1) := by rw [Nat.add_sub_cancel]; exact hclk
  have hS3 := hschedF.S3 hc
  have hS8 := hschedF.S8 hc
  have e : tiltAlong P N1 k S.sigma m = S.sTilt P N1 k m := rfl
  have hs : 0 < S.sTilt P N1 k m := by rw [← e]; exact hS3.s_pos hm hmj
  have hCK : W.CK ≤ S.sTilt P N1 k m * S.sigma (m - 1) := by
    rw [← e]; exact hS8.CK_le_s_sigma hm hmj
  have hCK2 : W.CK ^ 2 ≤ S.sTilt P N1 k m ^ 2 * gaugePi P N1 m := by
    rw [← e]; exact hS8.CK_sq_le hm hmj
  have hσ : W.CK / S.sTilt P N1 k m ≤ S.sigma (m - 1) := by
    rw [div_le_iff₀ hs, mul_comm]; exact hCK
  have hell0 : 0 ≤ ell P N1 m := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    change 0 ≤ N P N1 (m' + 1) ^ (-suppExp)
    exact Real.rpow_nonneg (hS8.N_pos (by omega)).le _
  refine ⟨hs, hσ, hS8.sigma_le_gauge hm hmj, ?_, hell0, ?_⟩
  · rw [div_pow, div_le_iff₀ (pow_pos hs 2), mul_comm]; exact hCK2
  · exact (mul_le_mul_of_nonneg_right hσ hell0).trans (hS8.sigma_ell_le_quarter hm hmj)

/-- Extends `FlowMapBoundsUpTo` across stage `j + 1` from the frame step `HoldFlowMaps`. -/
theorem f_continue {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {C : HypConsts} {j : ℕ}
    (hH : HypH C P N1 k (Protocol.readout W P N1 k) (j + 1))
    (hnew : (Protocol.readout W P N1 k).tIn (j + 1) < (Protocol.readout W P N1 k).tA (j + 1) ∧
      (Protocol.readout W P N1 k).tA (j + 1) < (Protocol.readout W P N1 k).tOne (j + 1) ∧
      (Protocol.readout W P N1 k).tOne (j + 1) < (Protocol.readout W P N1 k).tB (j + 1) ∧
      (Protocol.readout W P N1 k).tB (j + 1) = (Protocol.readout W P N1 k).tIn (j + 1 + 1))
    (hschedF : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (hclk : C.clockLo = W.cSig ∧ C.clockHi = W.CSig)
    (hK : HoldFlowMaps W L P ε εs N1 k (Protocol.readout W P N1 k) (j + 1))
    (hprev : FlowMapBoundsUpTo W P N1 k (Protocol.readout W P N1 k)
      ((Protocol.readout W P N1 k).tIn (j + 1))) :
    FlowMapBoundsUpTo W P N1 k (Protocol.readout W P N1 k)
        ((Protocol.readout W P N1 k).tB (j + 1)) := by
  set S := Protocol.readout W P N1 k
  obtain ⟨hF1, hF2, hF3⟩ := hprev
  obtain ⟨hK5, -⟩ := hK
  refine ⟨?_, ?_, ?_⟩
  · intro j' hj' hpb t ht
    rcases f_mem_Ico_cases (T := S.tIn (j + 1)) ht with hold | ⟨h1, h2⟩
    · rcases UpToGlue.plantedBefore_tB_cases hH hnew hpb with h0 | rfl
      · exact hF1 j' hj' h0 t hold
      · exact absurd hold.2 (not_lt.2 hold.1)
    · have hle := (UpToGlue.plantedBefore_tB_iff_of_hypH hH hnew).1 hpb
      obtain ⟨hdet, hc1, hc2, -⟩ := hK5 j' hj' hle t ⟨h1, h2.le⟩
      exact ⟨hc1, hc2, hdet⟩
  · intro t ht
    rcases f_mem_Ico_cases (T := S.tIn (j + 1)) ht with hold | ⟨h1, h2⟩
    · exact hF2 t hold
    · obtain ⟨-, -, -, heq, h1eq, -⟩ := hK5 1 le_rfl (by omega) t ⟨h1, h2.le⟩
      exact ⟨h1eq rfl, by rw [← heq]; exact h1eq rfl⟩
  · intro m hm hpb
    have hle := (UpToGlue.plantedBefore_tB_iff_of_hypH hH hnew).1 hpb
    obtain ⟨hs, c1, c2, c3, hell0, c4⟩ := f_consts hschedF (GenUpToWd.d_clockLaw hH hclk) hm hle
    have hnewt : ∀ t ∈ Icc (S.tIn (j + 1)) (S.tB (j + 1)),
        ‖S.M m t‖ ≤ W.CK / S.sTilt P N1 k m ∧ ‖S.Minv m t‖ ≤ W.CK / S.sTilt P N1 k m ∧
        ‖S.M m t‖ ^ 2 ≤ gaugePi P N1 m ∧ ‖S.Minv m t‖ ^ 2 ≤ gaugePi P N1 m ∧
        ‖S.M m t‖ * ell P N1 m ≤ 1 / 4 ∧ ‖S.Minv m t‖ * ell P N1 m ≤ 1 / 4 := by
      intro t ht
      obtain ⟨-, -, -, -, -, nM, nMi⟩ := hK5 m (by omega) hle t ht
      rw [ite_eq_right (by omega)] at nM nMi
      exact ⟨nM, nMi, (pow_le_pow_left₀ (norm_nonneg _) nM 2).trans c3,
        (pow_le_pow_left₀ (norm_nonneg _) nMi 2).trans c3,
        (mul_le_mul_of_nonneg_right nM hell0).trans c4,
        (mul_le_mul_of_nonneg_right nMi hell0).trans c4⟩
    rcases UpToGlue.plantedBefore_tB_cases hH hnew hpb with h0 | rfl
    · obtain ⟨-, -, hts⟩ := hF3 m hm h0
      exact ⟨c1, c2, GenUpToWd.d_forall_Ico_extend hts hnewt⟩
    · exact ⟨c1, c2, f_forall_Ico_of_Icc hnewt⟩

end GenUpToWf
end StageAux
end Skeleton
end AffineCore
