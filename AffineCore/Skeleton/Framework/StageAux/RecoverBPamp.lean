/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.TopPairSign
public import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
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
import Mathlib.Topology.Sheaves.Init

/-!
# Recovering the amplitude box of the newest layer during the blend

During the blend the amplitude `Pamp` of the newest layer starts at the target with both amplitudes
negative (`blendStart_signs`). With nonnegative coefficients it does not fall (`PampTop_lower`), and
with log rate at most `hi` it grows by at most `e^{hi · blendLen / Gam}` (`PampTop_upper`), which
gives the two edges of its recovered band.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverBPamp

open Protocol TopPairSign

/-- The blend lasts `blendLen / Gam`. -/
private theorem t1_sub_ta (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : StageSetup m) :
    S.t1 pr th - S.ta pr th = S.inp.blendLen / S.inp.Gam := by
  unfold StageSetup.t1; ring

/-- At the start of the blend, with `Pamp` equal to a positive target and positive slope, both
`Theta` and `Omega` of the newest layer are negative. -/
theorem blendStart_signs {m : ℕ} (x : StageState (m + 1)) {target : ℝ} (htarget : 0 < target)
    (hP : Readings.Pamp x (Fin.last m) = target) (hu : 0 < Readings.slope x (Fin.last m)) :
    x.Theta (Fin.last m) < 0 ∧ x.Omega (Fin.last m) < 0 := by
  have hΘ : x.Theta (Fin.last m) < 0 := by
    unfold Readings.Pamp at hP; linarith
  exact ⟨hΘ, Omega_neg_of_slope_pos x _ hΘ hu⟩

/-- Lower recovery of the amplitude of the newest layer on `[ta, c]`, from nonnegative coefficients
along the run and `pTopLoR ≤ 1`. -/
theorem PampTop_lower (cB : BoxesGeneric.BlendBoxConsts) (pd : ProtocolData) (j : ℕ) {c : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((Readout.stageSetup pd j).preField pd.pr pd.th)
      ((Readout.stageSetup pd j).U pd.th)
      ((Readout.stageSetup pd j).ta pd.pr pd.th) c x)
    (hPa : Readings.Pamp (x ((Readout.stageSetup pd j).ta pd.pr pd.th)) (Fin.last j) =
      (Readout.stageSetup pd j).inp.target)
    (htarget : 0 < (Readout.stageSetup pd j).inp.target)
    (hua : 0 < Readings.slope (x ((Readout.stageSetup pd j).ta pd.pr pd.th)) (Fin.last j))
    (hac : ∀ t ∈ Ioo ((Readout.stageSetup pd j).ta pd.pr pd.th) c,
      0 < Readings.acoef pd.pr.eta (Readout.stageSetup pd j).P t (x t) (Fin.last j))
    (hbc : ∀ t ∈ Ioo ((Readout.stageSetup pd j).ta pd.pr pd.th) c,
      0 ≤ Readings.bcoef (Readout.stageSetup pd j).P (x t) (Fin.last j))
    (hlo : cB.pTopLoR ≤ 1) :
    ∀ t ∈ Icc ((Readout.stageSetup pd j).ta pd.pr pd.th) c,
      (BoxesGeneric.specPampTopB cB pd j).lo' ≤ (BoxesGeneric.specPampTopB cB pd j).f (x t) := by
  obtain ⟨ hΘ0, hΩ0 ⟩ := blendStart_signs _ htarget hPa hua
  intro t ht
  change cB.pTopLoR ≤ Readings.Pamp (x t) (Fin.last j) / (Readout.stageSetup pd j).inp.target
  exact Pamp_div_ge_of_left hx (Fin.last j) hac hbc hΘ0 hΩ0 htarget (by rw [hPa]; nlinarith) t ht

/-- Upper recovery of the amplitude of the newest layer on `[ta, c]`, when its log rate is at most
`hi` and `e^{hi · blendLen / Gam} ≤ pTopHiR`. -/
theorem PampTop_upper (cB : BoxesGeneric.BlendBoxConsts) (pd : ProtocolData) (j : ℕ) {c hi : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hc : c ∈ Icc ((Readout.stageSetup pd j).ta pd.pr pd.th)
      ((Readout.stageSetup pd j).t1 pd.pr pd.th))
    (hx : ODE.SolvesOn ((Readout.stageSetup pd j).preField pd.pr pd.th)
      ((Readout.stageSetup pd j).U pd.th)
      ((Readout.stageSetup pd j).ta pd.pr pd.th) c x)
    (hPa : Readings.Pamp (x ((Readout.stageSetup pd j).ta pd.pr pd.th)) (Fin.last j) =
      (Readout.stageSetup pd j).inp.target)
    (htarget : 0 < (Readout.stageSetup pd j).inp.target)
    (hua : 0 < Readings.slope (x ((Readout.stageSetup pd j).ta pd.pr pd.th)) (Fin.last j))
    (hac : ∀ t ∈ Ioo ((Readout.stageSetup pd j).ta pd.pr pd.th) c,
      0 < Readings.acoef pd.pr.eta (Readout.stageSetup pd j).P t (x t) (Fin.last j))
    (hbc : ∀ t ∈ Ioo ((Readout.stageSetup pd j).ta pd.pr pd.th) c,
      0 ≤ Readings.bcoef (Readout.stageSetup pd j).P (x t) (Fin.last j))
    (hhi : 0 ≤ hi)
    (hrate : ∀ t ∈ Ioo ((Readout.stageSetup pd j).ta pd.pr pd.th) c,
      Readings.acoef pd.pr.eta (Readout.stageSetup pd j).P t (x t) (Fin.last j) *
        Readings.slope (x t) (Fin.last j) ≤ hi)
    (hcap : Real.exp (hi * ((Readout.stageSetup pd j).inp.blendLen /
      (Readout.stageSetup pd j).inp.Gam)) ≤
      cB.pTopHiR) :
    ∀ t ∈ Icc ((Readout.stageSetup pd j).ta pd.pr pd.th) c,
      (BoxesGeneric.specPampTopB cB pd j).f (x t) ≤ (BoxesGeneric.specPampTopB cB pd j).hi' := by
  obtain ⟨ hΘ0, hΩ0 ⟩ := blendStart_signs _ htarget hPa hua
  have hP : ∀ t ∈ Icc ((Readout.stageSetup pd j).ta pd.pr pd.th) c, 0 <
      Readings.Pamp (x t) (Fin.last j) :=
    fun t ht ↦ (pair_neg_of_solvesOn hx (Fin.last j) hac hbc hΘ0 hΩ0 t ht).2.2.1
  have hlen : c - (Readout.stageSetup pd j).ta pd.pr pd.th ≤
      (Readout.stageSetup pd j).inp.blendLen / (Readout.stageSetup pd j).inp.Gam := by
    rw [← t1_sub_ta pd.pr pd.th]; linarith [hc.2]
  have hcap' : Readings.Pamp (x ((Readout.stageSetup pd j).ta pd.pr pd.th)) (Fin.last j) /
      (Readout.stageSetup pd j).inp.target *
        Real.exp (hi * (c - (Readout.stageSetup pd j).ta pd.pr pd.th)) ≤
      cB.pTopHiR := by
    rw [hPa, div_self htarget.ne', one_mul]
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlen hhi)).trans hcap
  intro t ht
  change Readings.Pamp (x t) (Fin.last j) / (Readout.stageSetup pd j).inp.target ≤ cB.pTopHiR
  exact Pamp_div_le_of_rate hx (Fin.last j) hP hhi htarget hrate hcap' t ht

end RecoverBPamp
end StageAux
end Skeleton
end AffineCore
