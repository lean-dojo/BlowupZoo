/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.StageAux.Stage1GainFloor
import CAS.Continuum.Interval.Inclusion.Elementary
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Step H (vi) on the older layers

`old_from_ii` treats the older layers `j ≤ m - 1` on the window of stage `m`. From Step H (ii) and
the gain anchors of (H), `Θ_j < 0`, `P_j` lies between `N_j^{-7/8}` and
`e^{1 + v̄ + ε + (kGain + kGainAll + kBlendGain) εs} N_j^{-7/8}`, `|ζ_j| ≥ 1 - kZetaLen εs` and
`A_j ≥ (1 - kZetaLen εs) N_j^β`. The last bound is `Aamp_floor`, the floor of the layer gradient
`A_j = N_j |ζ_j| P_j`, since `N_j N_j^{-7/8} = N_j^{1/8}`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace StageAnalysis

namespace HoldLengthsStatement

/-- Floor of the layer gradient. If `|ζ_j| ≥ 1 - kZetaLen εs` and `P_j ≥ N_j^{-7/8}` with `N_j > 0`,
then `A_j = N_j |ζ_j| P_j ≥ (1 - kZetaLen εs) N_j^β`, since `N_j N_j^{-7/8} = N_j^{1/8}`. -/
theorem Aamp_floor (L : StageLetters) (P : DesignParams) (εs N1 : ℝ)
    (S : SkeletonReadout) {j : ℕ} {t : ℝ} (hj : 1 ≤ j) (hN : 0 < N P N1 j)
    (hlen : 1 - L.kZetaLen * εs ≤ ‖S.zeta j t‖) (hP : N P N1 j ^ (-(7 : ℝ) / 8) ≤ S.Pamp j t)
    (hP0 : 0 ≤ S.Pamp j t) :
    (1 - L.kZetaLen * εs) * N P N1 j ^ beta ≤ S.Aamp P N1 j t := by
  have hA : S.Aamp P N1 j t = N P N1 j * ‖S.zeta j t‖ * S.Pamp j t := by
    change (if j = 0 then P.A0 else _) = _
    rw [ite_eq_right (by omega)]
  rw [hA]
  have hb : N P N1 j ^ beta = N P N1 j * N P N1 j ^ (-(7 : ℝ) / 8) := by
    rw [show beta = 1 + (-(7 : ℝ) / 8) by delta beta; norm_num, Real.rpow_add hN, Real.rpow_one]
  rw [hb]
  have hNj : 0 ≤ N P N1 j ^ (-(7 : ℝ) / 8) := (Real.rpow_pos_of_pos hN _).le
  rcases le_or_gt 0 (1 - L.kZetaLen * εs) with _ | hz
  · calc (1 - L.kZetaLen * εs) * (N P N1 j * N P N1 j ^ (-(7 : ℝ) / 8))
        = N P N1 j * (1 - L.kZetaLen * εs) * N P N1 j ^ (-(7 : ℝ) / 8) := by ring
      _ ≤ N P N1 j * ‖S.zeta j t‖ * S.Pamp j t :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlen hN.le) hP hNj (mul_nonneg hN.le (norm_nonneg _))
  · have : (1 - L.kZetaLen * εs) * (N P N1 j * N P N1 j ^ (-(7 : ℝ) / 8)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hz.le (mul_nonneg hN.le hNj)
    exact this.trans (mul_nonneg (mul_nonneg hN.le (norm_nonneg _)) hP0)

/-- The older layers `j ≤ m - 1` on the window of stage `m`. From Step H (ii) and the gain anchors
of (H), `Θ_j < 0`, `P_j` lies between `N_j^{-7/8}` and
`e^{1 + v̄ + ε + (kGain + kGainAll + kBlendGain) εs} N_j^{-7/8}`, `|ζ_j| ≥ 1 - kZetaLen εs` and
`A_j ≥ (1 - kZetaLen εs) N_j^β`. -/
theorem old_from_ii (W : StageWindows) (L : StageLetters)
    (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (hm : 2 ≤ m) (hL : L.Valid)
    (hεs : 0 ≤ εs) (hε4 : ε ≤ 1 / 4) (hsmall : SmallEnough W L P ε εs)
    (hii : HoldOlderLayers W L P ε εs N1 k S m) (hH : hypH W L P ε εs N1 k S m)
    (hN : ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 < N P N1 j)
    (hexp' : ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 →
      0 ≤ L.kLogPHold * εs * S.sTilt P N1 k j ∧ L.kLogPHold * εs * S.sTilt P N1 k j ≤ ε)
    (hW : S.tIn m ≤ S.tB m)
    (hz : ∀ t ∈ S.Wwin m, ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → S.zeta j t ≠ 0) :
    ∀ t ∈ S.Wwin m, ∀ j : ℕ, 1 ≤ j → j ≤ m - 1 →
      S.Theta j t < 0 ∧
      (N P N1 j ^ (-(7 : ℝ) / 8) ≤ S.Pamp j t ∧
        S.Pamp j t ≤ Real.exp (1 + W.vbar + ε + (L.kGain + L.kGainAll + L.kBlendGain) * εs) *
          N P N1 j ^ (-(7 : ℝ) / 8)) ∧
      1 - L.kZetaLen * εs ≤ ‖S.zeta j t‖ ∧
      (1 - L.kZetaLen * εs) * N P N1 j ^ beta ≤ S.Aamp P N1 j t := by
  intro t ht j hj1 hjm
  obtain ⟨-, hrho, -, -⟩ := hii
  obtain ⟨hρmono, hρt⟩ := hrho j hj1 hjm
  obtain ⟨-, -, -, hPt, hPb, -, hhold, -, -, -⟩ := hρt t ht
  have hNj : 0 < N P N1 j ^ (-(7 : ℝ) / 8) := Real.rpow_pos_of_pos (hN j hj1 (by omega)) _
  obtain ⟨hlo, hhi⟩ := hH.1.gain_anchor j hj1 (by omega)
  change Real.exp (1 + I0 - L.kGain * εs) * N P N1 j ^ (-(7 : ℝ) / 8) ≤ S.Pamp j (S.tB j) at hlo
  change S.Pamp j (S.tB j) ≤ Real.exp (1 + W.vbar + L.kGain * εs) * N P N1 j ^ (-(7 : ℝ) / 8) at hhi
  obtain ⟨_, hexp⟩ := hexp' j hj1 hjm
  have hlog := abs_le.1 hhold
  have hratio : S.Pamp j t / S.Pamp j (S.tB j) =
      Real.exp (Real.log (S.Pamp j t / S.Pamp j (S.tB j))) := (Real.exp_log (div_pos hPt hPb)).symm
  have hPlo : N P N1 j ^ (-(7 : ℝ) / 8) ≤ S.Pamp j t := by
    have h1 : Real.exp (-(L.kLogPHold * εs * S.sTilt P N1 k j)) ≤ S.Pamp j t / S.Pamp j (S.tB j)
        := by
      rw [hratio]; exact Real.exp_le_exp.2 hlog.1
    rw [le_div_iff₀ hPb] at h1
    have h2 : N P N1 j ^ (-(7 : ℝ) / 8) ≤
        Real.exp (-(L.kLogPHold * εs * S.sTilt P N1 k j)) *
          (Real.exp (1 + I0 - L.kGain * εs) * N P N1 j ^ (-(7 : ℝ) / 8)) := by
      rw [← mul_assoc, ← Real.exp_add]
      have : 0 ≤ -(L.kLogPHold * εs * S.sTilt P N1 k j) + (1 + I0 - L.kGain * εs) := by
        have hI := Skeleton.StageAux.Stage1GainFloor.I0_pos_le.1
        linarith [hsmall.gain_eps, hexp]
      calc N P N1 j ^ (-(7 : ℝ) / 8) = 1 * N P N1 j ^ (-(7 : ℝ) / 8) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_le_exp this) hNj.le
    exact h2.trans ((mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le).trans h1)
  have hPhi : S.Pamp j t ≤ Real.exp (1 + W.vbar + ε + (L.kGain + L.kGainAll + L.kBlendGain) * εs) *
      N P N1 j ^ (-(7 : ℝ) / 8) := by
    have h1 : S.Pamp j t / S.Pamp j (S.tB j) ≤ Real.exp (L.kLogPHold * εs * S.sTilt P N1 k j) := by
      rw [hratio]; exact Real.exp_le_exp.2 hlog.2
    rw [div_le_iff₀ hPb] at h1
    have h2 : Real.exp (L.kLogPHold * εs * S.sTilt P N1 k j) *
        (Real.exp (1 + W.vbar + L.kGain * εs) * N P N1 j ^ (-(7 : ℝ) / 8)) ≤
        Real.exp (1 + W.vbar + ε + (L.kGain + L.kGainAll + L.kBlendGain) * εs) *
          N P N1 j ^ (-(7 : ℝ) / 8) := by
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hNj.le
      have : 0 ≤ (L.kGainAll + L.kBlendGain) * εs :=
        mul_nonneg (add_pos hL.kGainAll_pos hL.kBlendGain_pos).le hεs
      nlinarith [hexp]
    exact h1.trans ((mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le).trans h2)
  obtain ⟨hzlo, -⟩ := hH.1.zeta_len j hj1 (by omega)
  change 1 - L.kZetaLen * εs ≤ ‖S.zeta j (S.tIn m)‖ at hzlo
  have hρle : S.rho j (S.tIn m) ≤ S.rho j t := hρmono ⟨le_rfl, hW⟩ ht ht.1
  have hlen : 1 - L.kZetaLen * εs ≤ ‖S.zeta j t‖ := by
    have hz0 : 0 < ‖S.zeta j (S.tIn m)‖ := norm_pos_iff.2 (hz _ ⟨le_rfl, hW⟩ j hj1 hjm)
    have hzt : 0 < ‖S.zeta j t‖ := norm_pos_iff.2 (hz t ht j hj1 hjm)
    exact hzlo.trans ((Real.log_le_log_iff hz0 hzt).1 hρle)
  refine ⟨by have : S.Pamp j t = -S.Theta j t := rfl; linarith, ⟨hPlo, hPhi⟩, hlen,
    Aamp_floor L P εs N1 S hj1 (hN j hj1 (by omega)) hlen hPlo hPt.le⟩

end HoldLengthsStatement
end StageAnalysis
end AffineCore
