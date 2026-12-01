/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.Conclusions

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
public import AffineCore.Skeleton.Framework.StageSchema
public import AffineCore.Skeleton.Framework.StageAux.CarryRates
import AffineCore.Framework.ODE.ElementaryBounds
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The shear mass of the layer below the newest

`shearMass_of_statements`: from the closed statements of Section 4, `|Omega j|` is integrable on
`[tIn, tB]` of stage `j + 1`, and its integral times `sin sTilt` is at most `1 / 2 + kDsym εs`
over the steer `[tOne, tB]` and at most `kDsym εs` over the growth and blend `[tIn, tOne]`.
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ShearMass

open StageAnalysis Protocol Protocol.StageSetup

/-- The shear mass of layer `j` in stage `j + 1`: `|Omega j|` is integrable on `[tIn, tB]`, and
`(∫ |Omega j|) * sin sTilt` is at most `1 / 2 + kDsym εs` over the steer `[tOne, tB]` and at most
`kDsym εs` over the growth and blend `[tIn, tOne]`. -/
theorem shearMass_of_statements (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) {D : StageRunData j}
    (hC : StageConclusions (CarryRates.pdL W P N1 k).pr (CarryRates.pdL W P N1 k).th
      (CarryRates.ssL W P N1 k j) D)
    (hidx : ∀ t ∈ Ico (Readout.tIn (CarryRates.pdL W P N1 k) j)
      (Readout.tIn (CarryRates.pdL W P N1 k) (j + 1)),
      Readout.stageIndex (CarryRates.pdL W P N1 k) t = j)
    (hidxb : Readout.stageIndex (CarryRates.pdL W P N1 k)
      (Readout.tIn (CarryRates.pdL W P N1 k) (j + 1)) = j + 1)
    (hroot : Root W L P εs N1 k (j + 1)) (hSM : SteerMasses W L P εs N1 k (j + 1))
    (hCl : Closure W L P ε εs N1 k (j + 1))
    (hiii : HoldLayerBelow W L P εs N1 k (Protocol.readout W P N1 k) (j + 1))
    (htimes : (Protocol.readout W P N1 k).tIn (j + 1) ≤ (Protocol.readout W P N1 k).tA (j + 1) ∧
      (Protocol.readout W P N1 k).tA (j + 1) ≤ (Protocol.readout W P N1 k).tOne (j + 1) ∧
      (Protocol.readout W P N1 k).tOne (j + 1) ≤ (Protocol.readout W P N1 k).tB (j + 1))
    (hblend : (Protocol.readout W P N1 k).tOne (j + 1) - (Protocol.readout W P N1 k).tA (j + 1) =
      ((Protocol.readout W P N1 k).Gam P N1 k (j + 1))⁻¹)
    (hΓ : 0 < (Protocol.readout W P N1 k).Gam P N1 k (j + 1))
    (hσ : 0 < (Protocol.readout W P N1 k).sigma j) (hεs : 0 ≤ εs) (hdom : L.kBlendPrev ≤ L.kDsym) :
    IntervalIntegrable (fun u ↦ |(Protocol.readout W P N1 k).Omega (j + 1 - 1) u|) volume
        ((Protocol.readout W P N1 k).tIn (j + 1)) ((Protocol.readout W P N1 k).tB (j + 1)) ∧
      (∫ u in ((Protocol.readout W P N1 k).tOne (j + 1))..((Protocol.readout W P N1 k).tB (j + 1)),
          |(Protocol.readout W P N1 k).Omega (j + 1 - 1) u|) *
          Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k (j + 1)) ≤
        1 / 2 + L.kDsym * εs ∧
      (∫ u in ((Protocol.readout W P N1 k).tIn (j + 1))..((Protocol.readout W P N1 k).tOne (j + 1)),
          |(Protocol.readout W P N1 k).Omega (j + 1 - 1) u|) *
          Real.sin ((Protocol.readout W P N1 k).sTilt P N1 k (j + 1)) ≤
        L.kDsym * εs := by
  set S : SkeletonReadout := Protocol.readout W P N1 k with hS
  have hjj : j + 1 - 1 = j := Nat.succ_sub_one j
  rw [hjj]
  obtain ⟨h1, h2, h3⟩ := htimes
  obtain ⟨hwin1, hwin2⟩ := CarryRates.readout_window_eq W P N1 k j
  have hBeq : S.tB (j + 1) = S.tIn (j + 1 + 1) :=
    ReadoutNumbering.readout_tB_eq_tIn_next W P N1 k (Nat.succ_pos j)
  have hdict := CarryRates.readout_Omega_eq_on_window W P N1 k hidx hidxb ⟨j - 1, by omega⟩
  have hjv : (⟨j - 1, by omega⟩ : Fin (j + 1)).val + 1 = j := by grind
  rw [hjv] at hdict
  have hcont : ContinuousOn (S.Omega j) (Icc (S.tIn (j + 1)) (S.tB (j + 1))) := by
    rw [hBeq, hwin1, hwin2]
    exact (Along.continuousOn_Omega (traj_solves hC) ⟨j - 1, by omega⟩).congr
      (fun t ht ↦ hdict t ht)
  have hII : ∀ a b, S.tIn (j + 1) ≤ a → a ≤ b → b ≤ S.tB (j + 1) →
      IntervalIntegrable (fun u ↦ |S.Omega j u|) volume a b := by
    intro a b ha hab hb
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (hcont.mono (Icc_subset_Icc ha hb)).abs
  obtain ⟨_, _, _, _, hr4, _, hfam⟩ := hroot
  have hlam : S.lam (j + 1) ∈ Icc 0 (S.lamMax P N1 k (j + 1)) := hr4.1
  have heq : ∀ t ∈ Icc (S.tIn (j + 1)) (S.tB (j + 1)),
      (Protocol.familyReadout W P N1 k (j + 1) (S.lam (j + 1))).Omega j t = S.Omega j t := by
    intro t ht
    exact ((hfam.2 t ht).2 j hj (Nat.le_succ j)).2.2.2.2.2
  refine ⟨hII _ _ le_rfl (h1.trans (h2.trans h3)) le_rfl, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, hmass⟩ := hSM (S.lam (j + 1)) hlam
    have hcongr : (∫ u in (S.tOne (j + 1))..(S.tB (j + 1)),
        |(Protocol.familyReadout W P N1 k (j + 1) (S.lam (j + 1))).Omega j u|) =
        ∫ u in (S.tOne (j + 1))..(S.tB (j + 1)), |S.Omega j u| := by
      refine intervalIntegral.integral_congr (fun t ht ↦ ?_)
      rw [uIcc_of_le h3] at ht
      show |_| = |_|
      rw [heq t ⟨h1.trans (h2.trans ht.1), ht.2⟩]
    rw [← hcongr]
    exact hmass
  · obtain ⟨_, hblendCl, _⟩ := hCl (S.lam (j + 1)) hlam
    have hgrowth : ∀ t ∈ Icc (S.tIn (j + 1)) (S.tA (j + 1)), S.Omega j t = 0 := by
      intro t ht
      have := (hiii.2.1 t ht).1
      rwa [hjj] at this
    have hblendS : ∀ t ∈ Icc (S.tA (j + 1)) (S.tOne (j + 1)),
        |S.Omega j t| ≤ L.kBlendPrev * εs * S.sigma j := by
      intro t ht
      have hb := (hblendCl t ht).2.1
      rw [hjj] at hb
      rwa [heq t ⟨h1.trans ht.1, ht.2.trans h3⟩] at hb
    have hsplit : (∫ u in (S.tIn (j + 1))..(S.tOne (j + 1)), |S.Omega j u|) =
        (∫ u in (S.tIn (j + 1))..(S.tA (j + 1)), |S.Omega j u|) +
          ∫ u in (S.tA (j + 1))..(S.tOne (j + 1)), |S.Omega j u| :=
      (intervalIntegral.integral_add_adjacent_intervals (hII _ _ le_rfl h1 (h2.trans h3))
        (hII _ _ h1 h2 h3)).symm
    have hzero : (∫ u in (S.tIn (j + 1))..(S.tA (j + 1)), |S.Omega j u|) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ ?_)]
      · simp
      · rw [uIcc_of_le h1] at ht
        change |S.Omega j t| = 0
        rw [hgrowth t ht, abs_zero]
    have hbl : (∫ u in (S.tA (j + 1))..(S.tOne (j + 1)), |S.Omega j u|) ≤
        L.kBlendPrev * εs * S.sigma j * (S.tOne (j + 1) - S.tA (j + 1)) :=
      ODE.integral_le_of_abs_le_const h2 fun t ht ↦ (abs_abs _).trans_le (hblendS t ht)
    rw [hblend] at hbl
    rw [hsplit, hzero, zero_add]
    have hGam : S.Gam P N1 k (j + 1) = S.sigma j * Real.sin (S.sTilt P N1 k (j + 1)) := by rfl
    have hsin : 0 < Real.sin (S.sTilt P N1 k (j + 1)) := by
      rw [hGam] at hΓ
      exact (mul_pos_iff_of_pos_left hσ).mp hΓ
    calc (∫ u in (S.tA (j + 1))..(S.tOne (j + 1)), |S.Omega j u|) *
          Real.sin (S.sTilt P N1 k (j + 1))
        ≤ L.kBlendPrev * εs * S.sigma j * (S.Gam P N1 k (j + 1))⁻¹ *
            Real.sin (S.sTilt P N1 k (j + 1)) :=
          mul_le_mul_of_nonneg_right hbl hsin.le
      _ = L.kBlendPrev * εs := by
          rw [hGam]; field_simp
      _ ≤ L.kDsym * εs := mul_le_mul_of_nonneg_right hdom hεs

end ShearMass
end StageAux
end Skeleton
end AffineCore
