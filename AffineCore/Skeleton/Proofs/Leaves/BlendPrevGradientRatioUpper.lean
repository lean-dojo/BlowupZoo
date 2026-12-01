/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting
import AffineCore.Framework.ODE.Propagator

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.BlendRates
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevLogLengthDriftLower
import AffineCore.Skeleton.Construction.OrderChoice
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
# Upper recovery of blend box 6: the gradient ratio `Aamp / σ_{j-1}^2` of the previous layer

We prove `BlendPrevGradientRatioUpperStatement`, the stage-schema leaf for the upper edge of blend
box 6 at every generic stage. The box is the gradient ratio `Aamp / σ_{j-1}^2` of the previous
layer, recovered in `1 ± aPrevTolR`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace BlendPrevGradientRatioUpperStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.BlendRates

/-- `‖Gbelow‖ ≤ |A₀| + ∑ |Aamp_i|` over the layers below, for a smooth step with values in `[0,
1]`. -/
private theorem norm_Gbelow_le {m : ℕ} {P0 : DesignParams} (P : Planting m)
    (heta : ∀ s, 0 ≤ P0.eta s ∧ P0.eta s ≤ 1) (t : ℝ) (x : StageState m) (jj : ℕ) :
    ‖Readings.Gbelow P0.eta P t x jj‖ ≤
      |P.A0| + ∑ i : Fin m, if i.val + 1 < jj then |Readings.Aamp P x i| else 0 := by
  unfold Readings.Gbelow
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, norm_smul, Real.norm_eq_abs, Readings.baseDir_eq,
        Stage1Basics.norm_unitAt, mul_one]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    split_ifs with hi
    · rw [norm_smul, Real.norm_eq_abs]
      unfold Readings.Aamp Readings.Pamp Readings.ramp
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (norm_nonneg _)]
      obtain ⟨h0, h1⟩ := heta (P.Gam i * (t - P.tin i))
      have hw : |P0.eta (P.Gam i * (t - P.tin i))| ≤ 1 := abs_le.2 ⟨by linarith, h1⟩
      have hrest : 0 ≤ |x.Theta i| * |P.Nlay i| * ‖Readings.zeta P x i‖ := by positivity
      calc |P0.eta (P.Gam i * (t - P.tin i))| * |x.Theta i| * |P.Nlay i| * ‖Readings.zeta P x i‖
          = |P0.eta (P.Gam i * (t - P.tin i))| *
              (|x.Theta i| * |P.Nlay i| * ‖Readings.zeta P x i‖) := by ring
        _ ≤ 1 * (|x.Theta i| * |P.Nlay i| * ‖Readings.zeta P x i‖) :=
            mul_le_mul_of_nonneg_right hw hrest
        _ = |P.Nlay i| * ‖Readings.zeta P x i‖ * |x.Theta i| := by ring
    · rw [norm_zero]

/-- In the assumed blend bands the gradient below the previous layer is at most `gOldCeilB`. -/
private theorem norm_Gbelow_prev_le {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows}
    {N1 : ℝ} {k : ℕ → ℕ} (c : BlendBoxConsts) (j : ℕ) (hold : c.carried.aOldTolA ≤ 1)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) i)
    (t : ℝ) {x : StageState (j + 1)}
    (hA : (blendBoxes c (protocolData W.CS P N1 k) j).InAssumed x) :
    ‖Readings.Gbelow P.eta (setupAt (protocolData W.CS P N1 k) j).P t x ((prevIdx j).val + 1)‖ ≤
      gOldCeilB c (protocolData W.CS P N1 k) j := by
  refine (norm_Gbelow_le _
      (RecoverGParentCore.eta_mem_unit hP) t x _).trans ?_
  unfold gOldCeilB
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  have hiff : (i.val + 1 < (prevIdx j).val + 1) ↔ (i < prevIdx j) := by norm_num
  by_cases hi : i < prevIdx j
  · rw [ite_eq_left (hiff.2 hi), ite_eq_left hi]
    have hi2 : i.val + 2 ≤ j := by
      have := hi; rw [Fin.lt_def] at this; simp only [prevIdx] at this; omega
    have hb := bound_of_inAssumed_blend hA
      (spec_AratioOld_mem_blend c (protocolData W.CS P N1 k) j ⟨i.val, by omega⟩)
    simp only [spec_AratioOld] at hb
    have hii : (⟨i.val, by omega⟩ : Fin (j + 1)) = i := Fin.eta i _
    rw [hii] at hb
    have hσ2 : 0 < sigAt (protocolData W.CS P N1 k) i.val ^ 2 := pow_pos (hσ i.val hi2) 2
    obtain ⟨hlo, hhi⟩ := hb
    rw [le_div_iff₀ hσ2] at hlo
    rw [div_le_iff₀ hσ2] at hhi
    have hA0 : 0 ≤ Readings.Aamp (setupAt (protocolData W.CS P N1 k) j).P x i :=
      le_trans (mul_nonneg (by linarith) hσ2.le) hlo
    rw [abs_of_nonneg hA0]
    exact hhi
  · rw [ite_eq_right (fun h ↦ hi (hiff.1 h)), ite_eq_right hi]

/-- In the assumed blend bands the log rate `a Ω / Θ` of the previous layer's amplitude is at most
`logPPrevRateB`. -/
private theorem abs_logPrate_le {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows}
    {N1 : ℝ} {k : ℕ → ℕ} (c : BlendBoxConsts) (j : ℕ) (hold : c.carried.aOldTolA ≤ 1)
    (hprev : c.carried.aPrevTolA < 1)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) i)
    (hσp : 0 < sigAt (protocolData W.CS P N1 k) (j - 1))
    (hN : 0 < (setupAt (protocolData W.CS P N1 k) j).P.Nlay (prevIdx j)) (t : ℝ)
    {x : StageState (j + 1)} (hA : (blendBoxes c (protocolData W.CS P N1 k) j).InAssumed x)
    (hζ : Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P x (prevIdx j) ≠ 0) :
    |Readings.acoef P.eta (setupAt (protocolData W.CS P N1 k) j).P t x (prevIdx j) *
        x.Omega (prevIdx j) / x.Theta (prevIdx j)| ≤
          logPPrevRateB c (protocolData W.CS P N1 k) j := by
  set pd := protocolData W.CS P N1 k
  set Pl := (setupAt pd j).P
  set z := Readings.zeta Pl x (prevIdx j)
  set σ := sigAt pd (j - 1) with hσdef
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hζ
  have hΩ : |x.Omega (prevIdx j)| ≤ c.omPrevA * σ := by
    have hb := bound_of_inAssumed_blend hA (spec_OmegaPrevB_mem c pd j)
    simp only [specOmegaPrevB] at hb
    exact abs_le.2 ⟨by linarith [hb.1], hb.2⟩
  have hAmp : (1 - c.carried.aPrevTolA) * σ ^ 2 ≤ Readings.Aamp Pl x (prevIdx j) := by
    have hb := bound_of_inAssumed_blend hA (spec_AratioPrev_mem_blend c pd j)
    simp only [specAratioPrev] at hb
    have hσ2 : 0 < σ ^ 2 := pow_pos hσp 2
    exact (le_div_iff₀ hσ2).1 hb.1
  have hAmp_pos : 0 < Readings.Aamp Pl x (prevIdx j) :=
    lt_of_lt_of_le (mul_pos (by linarith) (pow_pos hσp 2)) hAmp
  have hNz : 0 < Pl.Nlay (prevIdx j) * ‖z‖ := mul_pos hN hzpos
  have htol : 0 < 1 - c.carried.aPrevTolA := by linarith
  have hPeq : Readings.Pamp x (prevIdx j) =
      Readings.Aamp Pl x (prevIdx j) / (Pl.Nlay (prevIdx j) * ‖z‖) := by
    rw [eq_div_iff hNz.ne']
    unfold Readings.Aamp
    ring
  have hPpos : 0 < Readings.Pamp x (prevIdx j) := by rw [hPeq]; exact div_pos hAmp_pos hNz
  have hΘ : |x.Theta (prevIdx j)| = Readings.Pamp x (prevIdx j) := by
    unfold Readings.Pamp at hPpos ⊢
    rw [abs_of_neg (by linarith)]
  have hG := norm_Gbelow_prev_le (W := W) (N1 := N1)
      (k := k) hP c j hold hσ t hA
  have ha : |Readings.acoef P.eta Pl t x (prevIdx j)| ≤
      gOldCeilB c pd j / (Pl.Nlay (prevIdx j) * ‖z‖) := by
    unfold Readings.acoef
    rw [abs_div, abs_neg, abs_of_pos (mul_pos hN (pow_pos hzpos 2))]
    have hinner : |inner ℝ (Mat2.perp z)
        (Readings.Gbelow P.eta Pl t x ((prevIdx j).val + 1))| ≤ ‖z‖ * gOldCeilB c pd j := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [Mat2.norm_perp_eq]
      exact mul_le_mul_of_nonneg_left hG (norm_nonneg _)
    rw [div_le_iff₀ (mul_pos hN (pow_pos hzpos 2))]
    calc |inner ℝ (Mat2.perp z) (Readings.Gbelow P.eta Pl t x ((prevIdx j).val + 1))|
        ≤ ‖z‖ * gOldCeilB c pd j := hinner
      _ = gOldCeilB c pd j / (Pl.Nlay (prevIdx j) * ‖z‖) * (Pl.Nlay (prevIdx j) * ‖z‖ ^ 2) := by cas
  have hG0 : 0 ≤ gOldCeilB c pd j := (norm_nonneg _).trans hG
  have hω0 : 0 ≤ c.omPrevA * σ := (abs_nonneg _).trans hΩ
  rw [abs_div, abs_mul, hΘ, hPeq, div_le_iff₀ (div_pos hAmp_pos hNz)]
  calc |Readings.acoef P.eta Pl t x (prevIdx j)| * |x.Omega (prevIdx j)|
      ≤ gOldCeilB c pd j / (Pl.Nlay (prevIdx j) * ‖z‖) * (c.omPrevA * σ) :=
        mul_le_mul ha hΩ (abs_nonneg _) (div_nonneg hG0 hNz.le)
    _ = logPPrevRateB c pd j *
        ((1 - c.carried.aPrevTolA) * σ ^ 2 / (Pl.Nlay (prevIdx j) * ‖z‖)) := by
        unfold logPPrevRateB
        rw [← hσdef]
        field_simp [htol.ne', hσp.ne', hNz.ne']
    _ ≤ logPPrevRateB c pd j * (Readings.Aamp Pl x (prevIdx j) / (Pl.Nlay (prevIdx j) * ‖z‖)) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hAmp hNz.le) ?_
        unfold logPPrevRateB
        have hω : 0 ≤ c.omPrevA := le_of_mul_le_mul_right (by rw [zero_mul]; exact hω0) hσp
        exact div_nonneg (mul_nonneg hω hG0) (mul_nonneg (by linarith) hσp.le)

/-- In the assumed blend bands the amplitude `-Θ` of the previous layer is positive. -/
private theorem Pamp_prev_pos {P : DesignParams} {W : StageWindows}
    {N1 : ℝ} {k : ℕ → ℕ}
    (c : BlendBoxConsts) (j : ℕ) (hprev : c.carried.aPrevTolA < 1)
    (hσp : 0 < sigAt (protocolData W.CS P N1 k) (j - 1))
    (hN : 0 < (setupAt (protocolData W.CS P N1 k) j).P.Nlay (prevIdx j))
    {x : StageState (j + 1)} (hA : (blendBoxes c (protocolData W.CS P N1 k) j).InAssumed x)
    (hζ : Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P x (prevIdx j) ≠ 0) :
    0 < Readings.Pamp x (prevIdx j) := by
  have hb := bound_of_inAssumed_blend hA (spec_AratioPrev_mem_blend c (protocolData W.CS P N1 k) j)
  simp only [specAratioPrev] at hb
  have hσ2 : 0 < sigAt (protocolData W.CS P N1 k) (j - 1) ^ 2 := pow_pos hσp 2
  have hAmp : (1 - c.carried.aPrevTolA) * sigAt (protocolData W.CS P N1 k) (j - 1) ^ 2 ≤
      Readings.Aamp (setupAt (protocolData W.CS P N1 k) j).P x (prevIdx j) :=
        (le_div_iff₀ hσ2).1 hb.1
  have hApos : 0 < Readings.Aamp (setupAt (protocolData W.CS P N1 k) j).P x (prevIdx j) :=
    lt_of_lt_of_le (mul_pos (by linarith) hσ2) hAmp
  unfold Readings.Aamp at hApos
  have hNz : 0 < (setupAt (protocolData W.CS P N1 k) j).P.Nlay (prevIdx j) *
      ‖Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P x (prevIdx j)‖ :=
    mul_pos hN (norm_pos_iff.2 hζ)
  by_contra hP0
  push Not at hP0
  have : (setupAt (protocolData W.CS P N1 k) j).P.Nlay (prevIdx j) *
      ‖Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P x (prevIdx j)‖ *
      Readings.Pamp x (prevIdx j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hNz.le hP0
  linarith

/-- Along a blend run in the assumed bands, `log(-Θ)` of the previous layer drifts from its value at
`t_a` by at most `logPPrevRateB (t - t_a)`. -/
private theorem logP_drift {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows} {N1 : ℝ}
    {k : ℕ → ℕ} (c : BlendBoxConsts) (j : ℕ) (hold : c.carried.aOldTolA ≤ 1)
    (hprev : c.carried.aPrevTolA < 1)
    (hth : 0 ≤ (protocolData W.CS P N1 k).th.lenLo)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 < sigAt (protocolData W.CS P N1 k) i)
    (hσp : 0 < sigAt (protocolData W.CS P N1 k) (j - 1))
    (hN : 0 < (setupAt (protocolData W.CS P N1 k) j).P.Nlay (prevIdx j))
    {ta cc : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt (protocolData W.CS P N1 k) j).preField
      (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ((setupAt (protocolData W.CS P N1 k) j).U
      (protocolData W.CS P N1 k).th) ta cc x)
    (hA : ∀ t ∈ Icc ta cc, (blendBoxes c (protocolData W.CS P N1 k) j).InAssumed (x t)) :
    ∀ t ∈ Icc ta cc,
      |Real.log (Readings.Pamp (x t) (prevIdx j)) - Real.log (Readings.Pamp (x ta) (prevIdx j))| ≤
        logPPrevRateB c (protocolData W.CS P N1 k) j * (t - ta) := by
  have hne : ∀ s ∈ Icc ta cc,
      Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P (x s) (prevIdx j) ≠ 0 := by
    intro s hs h0
    have h := (hx.mem s hs (prevIdx j)).2.1
    rw [h0, norm_zero] at h
    exact absurd (hth.trans_lt h) (lt_irrefl _)
  have hPpos : ∀ s ∈ Icc ta cc, 0 < Readings.Pamp (x s) (prevIdx j) := fun s hs ↦
    Pamp_prev_pos c j hprev hσp hN (hA s hs) (hne s hs)
  change ODE.SolvesOn (StageField.fieldWith (protocolData W.CS P N1 k).pr.eta
    (setupAt (protocolData W.CS P N1 k) j).P
    (StageField.control (protocolData W.CS P N1 k).pr (setupAt (protocolData W.CS P N1 k) j).P
      (setupAt (protocolData W.CS P N1 k) j).clock
      ((setupAt (protocolData W.CS P N1 k) j).frozenWith (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th 0 0 0)))
    ((setupAt (protocolData W.CS P N1 k) j).U (protocolData W.CS P N1 k).th) ta cc x at hx
  have hcont : ContinuousOn (fun s ↦ Real.log (Readings.Pamp (x s) (prevIdx j))) (Icc ta cc) :=
    (Along.continuousOn_Pamp hx (prevIdx j)).log fun s hs ↦ (hPpos s hs).ne'
  have hder := fun t (ht : t ∈ Ioo ta cc) ↦
    Along.hasDerivAt_logP hx ht (prevIdx j) (by
      have := hPpos t (Ioo_subset_Icc_self ht); unfold Readings.Pamp at this; linarith)
  have hrate := fun t (ht : t ∈ Ioo ta cc) ↦
    abs_logPrate_le hP c j hold hprev hσ hσp hN t
      (hA t (Ioo_subset_Icc_self ht))
      (hne t (Ioo_subset_Icc_self ht))
  exact RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hcont hder hrate

/-- The gradient amplitude at one state is that at another times `exp` of the change of `ρ` plus the
change of `log(-Θ)`, so the gradient ratio drifts by the two drifts together. -/
private theorem Aamp_eq_mul_exp {m : ℕ} (P : Planting m)
    (x y : StageState m) (i : Fin m)
    (hx : Readings.zeta P x i ≠ 0) (hy : Readings.zeta P y i ≠ 0)
    (hPx : 0 < Readings.Pamp x i) (hPy : 0 < Readings.Pamp y i) :
    Readings.Aamp P y i = Readings.Aamp P x i *
      Real.exp ((Readings.rho P y i - Readings.rho P x i) +
        (Real.log (Readings.Pamp y i) - Real.log (Readings.Pamp x i))) := by
  unfold Readings.Aamp
  have ex : ‖Readings.zeta P x i‖ = Real.exp (Readings.rho P x i) := by
    unfold Readings.rho; rw [Real.exp_log (norm_pos_iff.2 hx)]
  have ey : ‖Readings.zeta P y i‖ = Real.exp (Readings.rho P y i) := by
    unfold Readings.rho; rw [Real.exp_log (norm_pos_iff.2 hy)]
  rw [ex, ey, Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hPx, Real.exp_log hPy]
  have h1 : Real.exp (Readings.rho P x i) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- On a pre-field curve inside the assumed blend boxes, the previous-layer amplitude ratio stays
  between its two blend bounds. -/
theorem aratioPrev_bounds_of_blendAssumed (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (hprev : cB.carried.aPrevTolA < 1) (hold : cB.carried.aOldTolA ≤ 1)
    (hbudLo : 1 - cB.carried.aPrevTolR ≤
      (1 - cG.box.aPrevR) * Real.exp
      (-((rhoPrevRateB cB (Protocol.protocolData W.CS P N1 k) (j + 1) +
        logPPrevRateB cB (Protocol.protocolData W.CS P N1 k) (j + 1)) *
      (1 / (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).inp.Gam))))
    (hbudHi : (1 + cG.box.aPrevR) *
      Real.exp ((rhoPrevRateB cB (Protocol.protocolData W.CS P N1 k) (j + 1) +
        logPPrevRateB cB (Protocol.protocolData W.CS P N1 k) (j + 1)) *
      (1 / (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).inp.Gam)) ≤
      1 + cB.carried.aPrevTolR) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 6 < (blendList cB pd (j + 1)).length,
    (∀ t ∈ Icc Sset.tin Sset.thor, (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
      (BoxesGrowth.growthC cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
      ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
      x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, (blendBoxes cB pd (j + 1)).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, ((blendList cB pd (j + 1)).get ⟨6, hn⟩).lo' ≤
        ((blendList cB pd (j + 1)).get ⟨6, hn⟩).f (x t) ∧
        ((blendList cB pd (j + 1)).get ⟨6, hn⟩).f (x t) ≤
          ((blendList cB pd (j + 1)).get ⟨6, hn⟩).hi' := by
  intro pd Sset hn hG _hGsol _hhit cc hcc x hx hx0 hA t ht
  have hsig := hst.boxFacts.scales.sig
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hGam := hst.sched.Gam_pos
  have hth : 0 ≤ pd.th.lenLo := hst.thNonneg.len
  dsimp only [LeafData.S] at hGam
  set ta : ℝ := Sset.ta pd.pr pd.th
  change 1 - cB.carried.aPrevTolR ≤ Readings.Aamp Sset.P (x t) (prevIdx (j + 1)) /
      sigAt pd (j + 1 - 1) ^ 2 ∧
    Readings.Aamp Sset.P (x t) (prevIdx (j + 1)) / sigAt pd (j + 1 - 1) ^ 2 ≤
      1 + cB.carried.aPrevTolR
  have hσ : ∀ i : ℕ, i + 2 ≤ j + 1 → 0 < sigAt pd i :=
    fun i hi ↦ hsig i (show i + 1 ≤ j + 1 by omega)
  have hσ' : ∀ i : ℕ, i + 2 ≤ j + 1 → 0 ≤ sigAt pd i := fun i hi ↦ (hσ i hi).le
  have hσp : 0 < sigAt pd (j + 1 - 1) := hsig (j + 1 - 1) (show j + 1 - 1 + 1 ≤ j + 1 by omega)
  have hN : 0 < Sset.P.Nlay (prevIdx (j + 1)) := by
    rw [show Sset.P.Nlay (prevIdx (j + 1)) = N P N1 ((prevIdx (j + 1)).val + 1) from
      ReadoutAlong.stageSetup_P_Nlay W P N1 k (j + 1) (prevIdx (j + 1))]
    exact AffineCore.Construction.Cascade.OrderChoice.N_pos P
        (zero_lt_one.trans hst.hN1) _
        (by simp [prevIdx])
  have hne : ∀ s ∈ Icc ta cc, Readings.zeta Sset.P (x s) (prevIdx (j + 1)) ≠ 0 := by
    intro s hs h0
    have h := (hx.mem s hs (prevIdx (j + 1))).2.1
    rw [h0, norm_zero] at h
    exact absurd (hth.trans_lt h) (lt_irrefl _)
  have hPpos : ∀ s ∈ Icc ta cc, 0 < Readings.Pamp (x s) (prevIdx (j + 1)) := fun s hs ↦
    Pamp_prev_pos (W := W) (N1 := N1)
      (k := k) cB (j + 1) hprev hσp hN (hA s hs) (hne s hs)
  have hta0 : ta ∈ Icc ta cc := ⟨le_rfl, ht.1.trans ht.2⟩
  have hdρ : |Readings.rho Sset.P (x t) (prevIdx (j + 1)) -
      Readings.rho Sset.P (x ta) (prevIdx (j + 1))| ≤
      rhoPrevRateB cB pd (j + 1) * (t - ta) :=
    Leaves.BlendPrevLogLengthDriftLowerStatement.drift (W := W) (N1 := N1)
      (k := k) hst.hP cB (j + 1) hth hσ' hx hA t ht
  have hdP : |Real.log (Readings.Pamp (x t) (prevIdx (j + 1))) -
      Real.log (Readings.Pamp (x ta) (prevIdx (j + 1)))| ≤ logPPrevRateB cB pd (j + 1) * (t - ta) :=
    logP_drift (W := W) (N1 := N1)
      (k := k) hst.hP cB (j + 1) hold hprev hth hσ hσp hN hx hA t ht
  have hta_mem : ta ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  have hrec := (BoxesGrowth.inRecovered_iff cG.box Sset.P
    (BoxesGrowth.Frozen.ofStage cG.cap pd (j + 1)) _).1 (hG ta hta_mem)
  obtain ⟨-, -, -, -, -, -, -, hAr, -⟩ := hrec
  change 1 - cG.box.aPrevR ≤
      Readings.Aamp Sset.P (Sset.virtualGrowth pd.pr pd.th ta) (prevIdx (j + 1)) /
      sigAt pd j ^ 2 ∧
    Readings.Aamp Sset.P (Sset.virtualGrowth pd.pr pd.th ta) (prevIdx (j + 1)) / sigAt pd j ^ 2 ≤
      1 + cG.box.aPrevR at hAr
  rw [← hx0] at hAr
  have hlen : t - ta ≤ 1 / Sset.inp.Gam := by
    have h1 : cc ≤ Sset.t1 pd.pr pd.th := hcc.2
    have h2 : Sset.t1 pd.pr pd.th = ta + Sset.inp.blendLen / Sset.inp.Gam := rfl
    have h3 : Sset.inp.blendLen = 1 := Skeleton.ReadoutDict.inputs_blendLen W P N1 k (j + 1)
    rw [h3] at h2
    linarith [ht.2]
  set D := (rhoPrevRateB cB pd (j + 1) + logPPrevRateB cB pd (j + 1)) * (1 / Sset.inp.Gam) with hD
  have hR5 : 0 ≤ rhoPrevRateB cB pd (j + 1) := rhoPrevRateB_nonneg cB pd (j + 1) hσ'
  have hR6 : 0 ≤ logPPrevRateB cB pd (j + 1) := by
    have := (abs_nonneg _).trans hdP
    rcases eq_or_lt_of_le ht.1 with _ | h
    · unfold logPPrevRateB gOldCeilB
      have hb := bound_of_inAssumed_blend (hA t ht) (spec_OmegaPrevB_mem cB pd (j + 1))
      simp only [specOmegaPrevB] at hb
      have hω0 : 0 ≤ cB.omPrevA * sigAt pd (j + 1 - 1) := by linarith [hb.1, hb.2]
      have hω : 0 ≤ cB.omPrevA := le_of_mul_le_mul_right (by rw [zero_mul]; exact hω0) hσp
      refine div_nonneg (mul_nonneg hω (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun q _ ↦ ?_)))
        (mul_nonneg (by linarith) hσp.le)
      split_ifs with hq
      · have hq' : q.val + 2 ≤ j + 1 := by
          have := hq; rw [Fin.lt_def] at this; simp only [prevIdx] at this; omega
        have hb' := bound_of_inAssumed_blend (hA t ht)
          (spec_AratioOld_mem_blend cB pd (j + 1) ⟨q.val, by omega⟩)
        simp only [spec_AratioOld] at hb'
        exact mul_nonneg (by linarith) (sq_nonneg _)
      · exact le_rfl
    · exact le_of_mul_le_mul_right (by rw [zero_mul]; exact this) (by linarith)
  have hdrift : |(Readings.rho Sset.P (x t) (prevIdx (j + 1)) -
      Readings.rho Sset.P (x ta) (prevIdx (j + 1))) +
      (Real.log (Readings.Pamp (x t) (prevIdx (j + 1))) -
        Real.log (Readings.Pamp (x ta) (prevIdx (j + 1))))| ≤ D := by
    refine (abs_add_le _ _).trans ?_
    have h1 : rhoPrevRateB cB pd (j + 1) * (t - ta) ≤
        rhoPrevRateB cB pd (j + 1) * (1 / Sset.inp.Gam) :=
      mul_le_mul_of_nonneg_left hlen hR5
    have h2 : logPPrevRateB cB pd (j + 1) * (t - ta) ≤
        logPPrevRateB cB pd (j + 1) * (1 / Sset.inp.Gam) :=
      mul_le_mul_of_nonneg_left hlen hR6
    rw [hD]
    linarith
  obtain ⟨hdlo, hdhi⟩ := abs_le.1 hdrift
  have hEq := Aamp_eq_mul_exp Sset.P (x ta) (x t) (prevIdx (j + 1))
      (hne ta hta0) (hne t ht)
    (hPpos ta hta0) (hPpos t ht)
  have hσ2j : sigAt pd (j + 1 - 1) = sigAt pd j := by rw [Nat.add_sub_cancel]
  have haG : cG.box.aPrevR ≤ 1 := by
    have h1 : cG.box.aPrevR ≤ cB.carried.aPrevTolR := hst.initBS.b_aPrev
    have h2 : cB.carried.aPrevTolR < cB.carried.aPrevTolA := hst.boxFacts.strictB.carried.aPrev
    linarith
  have hA0 : 0 ≤ Readings.Aamp Sset.P (x ta) (prevIdx (j + 1)) / sigAt pd j ^ 2 :=
    le_trans (by linarith) hAr.1
  rw [hσ2j, hEq, mul_div_right_comm]
  have hlo' : 1 - cB.carried.aPrevTolR ≤ (1 - cG.box.aPrevR) * Real.exp (-D) := hbudLo
  have hhi' : (1 + cG.box.aPrevR) * Real.exp D ≤ 1 + cB.carried.aPrevTolR := hbudHi
  constructor
  · calc 1 - cB.carried.aPrevTolR ≤ (1 - cG.box.aPrevR) * Real.exp (-D) := hlo'
      _ ≤ Readings.Aamp Sset.P (x ta) (prevIdx (j + 1)) / sigAt pd j ^ 2 * Real.exp _ :=
          mul_le_mul hAr.1 (Real.exp_le_exp.2 hdlo) (Real.exp_pos _).le hA0
  · calc Readings.Aamp Sset.P (x ta) (prevIdx (j + 1)) / sigAt pd j ^ 2 * Real.exp _
        ≤ (1 + cG.box.aPrevR) * Real.exp D :=
          mul_le_mul hAr.2 (Real.exp_le_exp.2 hdhi) (Real.exp_pos _).le (by linarith)
      _ ≤ 1 + cB.carried.aPrevTolR := hhi'

end BlendPrevGradientRatioUpperStatement

open Leaves.BlendPrevGradientRatioUpperStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the gradient ratio `Aamp / σ_{j-1}^2` of the previous layer stays at or below the upper edge
of its recovered band `1 ± aPrevTolR`. -/
theorem BlendPrevGradientRatioUpperStatement.proof : BlendPrevGradientRatioUpperStatement := by
  intro d hst
  have hprev := hst.initBS.b1_aPrevTolA_lt_one
  have hold := hst.initBS.b1_aOldTolA_le_one
  have hbudLo := hst.initBS.b1_aPrev_drift_lo
  have hbudHi := hst.initBS.b1_aPrev_drift_hi
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (aratioPrev_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst hprev hold
    hbudLo hbudHi hn hG hGsol hhit c hc x hx hx0 hA t ht).2

end AffineCore.Leaves

end
