/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.BoxesGeneric
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Framework.ODE.Stage1Basics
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
# The clock size from the steer boxes

At the end of a stage the clock size `σ` is defined by `σ² = |Gbelow|`, the length of the full
temperature gradient. In the recovered steer bands the top layer dominates that gradient: the old
layers contribute at most `oldTermBound` each (`old_terms_le_of_boxes`), so `|Gbelow|` lies within
`|A0| + Σ oldTermBound` of the top layer's gradient (`abs_norm_Gbelow_sub_le`,
`norm_Gbelow_ge_of_boxes`, `norm_Gbelow_le_of_top_product`). `sigma_succ_sq_ge` gives the lower
bound `σ_{j+1}² ≥ (lenLoR pTopLoR / 2) N target` used for the clock window and its positivity.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ClockPos

open Protocol Protocol.StageSetup

/-- The norm of a sum over `Fin (n + 1)` is within `∑ B` of the norm of its last term when every
other term `v i` has norm at most `B i`. -/
private theorem abs_norm_sum_sub_norm_last_le {n : ℕ} (v : Fin (n + 1) → R2) (B : Fin (n + 1) → ℝ)
    (hB : ∀ i : Fin (n + 1), i ≠ Fin.last n → ‖v i‖ ≤ B i) :
    |‖∑ i : Fin (n + 1), v i‖ - ‖v (Fin.last n)‖| ≤ ∑ i ∈ Finset.univ.erase (Fin.last n), B i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n))]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_left]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ hB i (Finset.ne_of_mem_erase hi))

/-- The norm of `Gbelow` at the top index is within `|A0| + ∑ B` of the norm of its top layer term
when every older layer term is at most `B i`. -/
private theorem abs_norm_Gbelow_sub_le {n : ℕ} (eta : ℝ → ℝ) (Q : Planting (n + 1)) (t : ℝ)
    (x : StageState (n + 1)) (B : Fin (n + 1) → ℝ)
    (hB : ∀ i : Fin (n + 1), i ≠ Fin.last n →
      |Readings.ramp eta Q t i * x.Theta i * Q.Nlay i| * ‖Readings.zeta Q x i‖ ≤ B i) :
    |‖Readings.Gbelow eta Q t x (n + 2)‖ -
        |Readings.ramp eta Q t (Fin.last n) * x.Theta (Fin.last n) * Q.Nlay (Fin.last n)| *
          ‖Readings.zeta Q x (Fin.last n)‖| ≤
            |Q.A0| + ∑ i ∈ Finset.univ.erase (Fin.last n), B i := by
  unfold Readings.Gbelow
  have hterm : ∀ i : Fin (n + 1), (if i.val + 1 < n + 2 then
      (Readings.ramp eta Q t i * x.Theta i * Q.Nlay i) • Readings.zeta Q x i else 0) =
      (Readings.ramp eta Q t i * x.Theta i * Q.Nlay i) • Readings.zeta Q x i :=
    fun i ↦ ite_eq_left (by omega)
  simp only [hterm]
  have h1 := abs_norm_sum_sub_norm_last_le
    (fun i ↦ (Readings.ramp eta Q t i * x.Theta i * Q.Nlay i) • Readings.zeta Q x i)
    B (fun i hi ↦ by rw [norm_smul, Real.norm_eq_abs]; exact hB i hi)
  simp only [norm_smul, Real.norm_eq_abs] at h1
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ h1)
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_right, norm_neg, norm_smul, Real.norm_eq_abs, Readings.baseDir_eq,
      Stage1Basics.norm_unitAt,
    mul_one]

/-- If `A / s²` lies in `[1 - tol, 1 + tol]` with `s > 0`, then `|A| ≤ (1 + tol) s²`. -/
private theorem abs_le_of_ratio_window {A s tol : ℝ} (hs : 0 < s) (hlo : 1 - tol ≤ A / s ^ 2)
    (hhi : A / s ^ 2 ≤ 1 + tol) : |A| ≤ (1 + tol) * s ^ 2 := by
  have hs2 : 0 < s ^ 2 := by positivity
  have h1 := (le_div_iff₀ hs2).1 hlo
  have h2 := (div_le_iff₀ hs2).1 hhi
  rw [abs_le]
  constructor <;> nlinarith

/-- Bound on the gradient of an old layer `i` at the end of stage `j`: `(1 + aPrevTolR) σ_{j-1}²`
for the previous layer and `(1 + aOldTolR) σ_i²` for the older ones. -/
@[expose] def oldTermBound (cS : BoxesGeneric.SteerBoxConsts) (pd : ProtocolData) (j : ℕ)
    (i : Fin (j + 1)) : ℝ :=
  if i.val + 1 = j then (1 + cS.carried.aPrevTolR) * BoxesGeneric.sigAt pd (j - 1) ^ 2
  else (1 + cS.carried.aOldTolR) * BoxesGeneric.sigAt pd i ^ 2

/-- In the recovered steer bands, `|Gbelow|` is at least the top layer's floor
`N lenLoR pTopLoR target` minus `|A0|` and the old-layer bounds. -/
private theorem norm_Gbelow_ge_of_boxes (cS : BoxesGeneric.SteerBoxConsts) (pd : ProtocolData)
    {j : ℕ} {x : StageState (j + 1)} (hx : (BoxesGeneric.steerBoxes cS pd j).InRecovered x) {t : ℝ}
    (hw : Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t (Fin.last j) = 1)
    (hramp : ∀ i : Fin (j + 1), 0 ≤ Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t i ∧
      Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t i ≤ 1)
    (hN : 0 ≤ (BoxesGeneric.setupAt pd j).P.Nlay (Fin.last j))
    (hsig : ∀ i : ℕ, i < j → 0 < BoxesGeneric.sigAt pd i)
    (htarget : 0 < (BoxesGeneric.setupAt pd j).inp.target) (hp0 : 0 ≤ cS.pTopLoR) :
    (BoxesGeneric.setupAt pd j).P.Nlay (Fin.last j) * cS.lenLoR *
      (cS.pTopLoR * (BoxesGeneric.setupAt pd j).inp.target) -
        |(BoxesGeneric.setupAt pd j).P.A0| - ∑ i ∈ Finset.univ.erase (Fin.last j),
            oldTermBound cS pd j i ≤
      ‖Readings.Gbelow pd.pr.eta (BoxesGeneric.setupAt pd j).P t x (j + 2)‖ := by
  unfold BoxesGeneric.steerBoxes at hx
  rw [Boxes.ofList_inRecovered] at hx
  obtain ⟨-, hbox⟩ := hx
  have blen := hbox _ (BoxesGeneric.spec_zetaLenTopS_mem cS pd j)
  have bP := hbox _ (BoxesGeneric.spec_PampTop_mem cS pd j)
  have baP := hbox _ (BoxesGeneric.spec_AratioPrev_mem_steer cS pd j)
  dsimp only [BoxesGeneric.specZetaLenTopS, BoxesGeneric.specPampTop,
      BoxesGeneric.specAratioPrev] at blen bP baP
  have hB : ∀ i : Fin (j + 1), i ≠ Fin.last j →
      |Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t i * x.Theta i *
          (BoxesGeneric.setupAt pd j).P.Nlay i| *
        ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x i‖ ≤ oldTermBound cS pd j i := by
    intro i hi
    have hiv : i.val < j := by grind
    have hle : |Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t i * x.Theta i *
          (BoxesGeneric.setupAt pd j).P.Nlay i| *
            ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x i‖ ≤
        |Readings.Aamp (BoxesGeneric.setupAt pd j).P x i| := by
      unfold Readings.Aamp Readings.Pamp
      rw [abs_mul, abs_mul, abs_of_nonneg (hramp i).1]
      rw [show |(BoxesGeneric.setupAt pd j).P.Nlay i * ‖Readings.zeta (BoxesGeneric.setupAt pd j).P
          x i‖ * -x.Theta i| =
          |x.Theta i| * |(BoxesGeneric.setupAt pd j).P.Nlay i| *
              ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x i‖ by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (norm_nonneg _)]; ring]
      have h0 : 0 ≤ |x.Theta i| * |(BoxesGeneric.setupAt pd j).P.Nlay i| *
          ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x i‖ := by positivity
      nlinarith [(hramp i).2, h0]
    refine hle.trans ?_
    unfold oldTermBound
    by_cases hpar : i.val + 1 = j
    · rw [ite_eq_left hpar]
      have hpi : i = BoxesGeneric.prevIdx j := Fin.ext (by change i.val = j - 1; omega)
      rw [hpi]
      exact abs_le_of_ratio_window (hsig (j - 1) (by omega)) baP.1 baP.2
    · rw [ite_eq_right hpar]
      have hio : i.val < j - 1 := by omega
      have bO := hbox _ (BoxesGeneric.spec_AratioOld_mem_steer cS pd j ⟨i.val, hio⟩)
      dsimp only [BoxesGeneric.spec_AratioOld] at bO
      have hii : (⟨i.val, by omega⟩ : Fin (j + 1)) = i := Fin.ext rfl
      rw [hii] at bO
      exact abs_le_of_ratio_window (hsig i.val hiv) bO.1 bO.2
  have hG := (abs_le.1 (abs_norm_Gbelow_sub_le pd.pr.eta (BoxesGeneric.setupAt pd j).P t x
    (oldTermBound cS pd j) hB)).1
  have htop : (BoxesGeneric.setupAt pd j).P.Nlay (Fin.last j) * cS.lenLoR *
        (cS.pTopLoR * (BoxesGeneric.setupAt pd j).inp.target) ≤
      |Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t (Fin.last j) * x.Theta (Fin.last j) *
          (BoxesGeneric.setupAt pd j).P.Nlay (Fin.last j)| *
            ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x (Fin.last j)‖ := by
    rw [hw, one_mul, abs_mul, abs_of_nonneg hN]
    have hP : cS.pTopLoR * (BoxesGeneric.setupAt pd j).inp.target ≤ |x.Theta (Fin.last j)| := by
      have h := (le_div_iff₀ htarget).1 bP.1
      unfold Readings.Pamp at h
      exact h.trans (neg_le_abs _)
    have hp : 0 ≤ cS.pTopLoR * (BoxesGeneric.setupAt pd j).inp.target := mul_nonneg hp0 htarget.le
    rcases le_or_gt 0 cS.lenLoR with hl | hl
    · calc (BoxesGeneric.setupAt pd j).P.Nlay (Fin.last j) * cS.lenLoR * (cS.pTopLoR *
          (BoxesGeneric.setupAt pd j).inp.target)
          = (cS.pTopLoR * (BoxesGeneric.setupAt pd j).inp.target) *
            (BoxesGeneric.setupAt pd j).P.Nlay (Fin.last j) *
              cS.lenLoR := by ring
        _ ≤ |x.Theta (Fin.last j)| * (BoxesGeneric.setupAt pd j).P.Nlay (Fin.last j) *
              ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x (Fin.last j)‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hP hN) blen.1 hl (mul_nonneg (abs_nonneg _) hN)
    · have h1 : (BoxesGeneric.setupAt pd j).P.Nlay (Fin.last j) * cS.lenLoR *
          (cS.pTopLoR * (BoxesGeneric.setupAt pd j).inp.target) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hN hl.le) hp
      exact h1.trans (mul_nonneg (mul_nonneg (abs_nonneg _) hN) (norm_nonneg _))
  linarith

/-- At the end of stage `j`, when the floor of the top gradient beats the base and the old layers by
a factor two, `σ_{j+1}² ≥ (lenLoR pTopLoR / 2) N target`. -/
theorem sigma_succ_sq_ge (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (cS : BoxesGeneric.SteerBoxConsts) {j : ℕ}
    (hx : (BoxesGeneric.steerBoxes cS (Protocol.protocolData W.CS P N1 k) j).InRecovered
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).traj
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)))
    (hw : Readings.ramp P.eta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
          (Fin.last j) = 1)
    (hramp : ∀ i : Fin (j + 1),
      0 ≤ Readings.ramp P.eta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) i ∧
      Readings.ramp P.eta (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).tb
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) i ≤ 1)
    (hN : 0 ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P.Nlay (Fin.last j))
    (hsig : ∀ i : ℕ, i < j → 0 < Protocol.Readout.sigma (Protocol.protocolData W.CS P N1 k) i)
    (htarget : 0 < (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.target)
    (hp0 : 0 ≤ cS.pTopLoR)
    (hdom : |(Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P.A0| +
        ∑ i ∈ Finset.univ.erase (Fin.last j),
          oldTermBound cS (Protocol.protocolData W.CS P N1 k) j i ≤
      (cS.lenLoR * cS.pTopLoR / 2) *
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P.Nlay (Fin.last j) *
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.target)) :
    (cS.lenLoR * cS.pTopLoR / 2) *
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P.Nlay (Fin.last j) *
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.target) ≤
      (Protocol.readout W P N1 k).sigma (j + 1) ^ 2 := by
  rw [Bridge.readout_sigma_succ]
  change _ ≤ Real.sqrt _ ^ 2
  rw [Real.sq_sqrt (norm_nonneg _)]
  have h := norm_Gbelow_ge_of_boxes cS (Protocol.protocolData W.CS P N1 k) hx hw hramp hN
      hsig htarget hp0
  refine le_trans ?_ h
  change (cS.lenLoR * cS.pTopLoR / 2) *
        ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P.Nlay (Fin.last j) *
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).inp.target) ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P.Nlay
        (Fin.last j) * cS.lenLoR *
          (cS.pTopLoR * (Protocol.Readout.stageSetup
            (Protocol.protocolData W.CS P N1 k) j).inp.target) -
        |(Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) j).P.A0| -
        ∑ i ∈ Finset.univ.erase (Fin.last j),
            oldTermBound cS (Protocol.protocolData W.CS P N1 k) j i
  linarith

/-- In the recovered steer bands, each old layer's gradient `|ramp Θ N| |ζ|` is at most its
`oldTermBound`. -/
private theorem old_terms_le_of_boxes (cS : BoxesGeneric.SteerBoxConsts) (pd : ProtocolData) {j : ℕ}
    {x : StageState (j + 1)} (hx : (BoxesGeneric.steerBoxes cS pd j).InRecovered x) {t : ℝ}
    (hramp : ∀ i : Fin (j + 1), 0 ≤ Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t i ∧
      Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t i ≤ 1)
    (hsig : ∀ i : ℕ, i < j → 0 < BoxesGeneric.sigAt pd i) :
    ∀ i : Fin (j + 1), i ≠ Fin.last j →
      |Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t i * x.Theta i *
          (BoxesGeneric.setupAt pd j).P.Nlay i| *
        ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x i‖ ≤ oldTermBound cS pd j i := by
  unfold BoxesGeneric.steerBoxes at hx
  rw [Boxes.ofList_inRecovered] at hx
  obtain ⟨-, hbox⟩ := hx
  have baP := hbox _ (BoxesGeneric.spec_AratioPrev_mem_steer cS pd j)
  dsimp only [BoxesGeneric.specAratioPrev] at baP
  intro i hi
  have hiv : i.val < j := by grind
  have hle : |Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t i * x.Theta i *
        (BoxesGeneric.setupAt pd j).P.Nlay i| * ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x i‖ ≤
      |Readings.Aamp (BoxesGeneric.setupAt pd j).P x i| := by
    unfold Readings.Aamp Readings.Pamp
    rw [abs_mul, abs_mul, abs_of_nonneg (hramp i).1]
    rw [show |(BoxesGeneric.setupAt pd j).P.Nlay i * ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x
        i‖ * -x.Theta i| =
        |x.Theta i| * |(BoxesGeneric.setupAt pd j).P.Nlay i| *
            ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x i‖ by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (norm_nonneg _)]; ring]
    have h0 : 0 ≤ |x.Theta i| * |(BoxesGeneric.setupAt pd j).P.Nlay i| *
        ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x i‖ := by positivity
    nlinarith [(hramp i).2, h0]
  refine hle.trans ?_
  unfold oldTermBound
  by_cases hpar : i.val + 1 = j
  · rw [ite_eq_left hpar]
    have hpi : i = BoxesGeneric.prevIdx j := Fin.ext (by change i.val = j - 1; omega)
    rw [hpi]
    exact abs_le_of_ratio_window (hsig (j - 1) (by omega)) baP.1 baP.2
  · rw [ite_eq_right hpar]
    have hio : i.val < j - 1 := by omega
    have bO := hbox _ (BoxesGeneric.spec_AratioOld_mem_steer cS pd j ⟨i.val, hio⟩)
    dsimp only [BoxesGeneric.spec_AratioOld] at bO
    have hii : (⟨i.val, by omega⟩ : Fin (j + 1)) = i := Fin.ext rfl
    rw [hii] at bO
    exact abs_le_of_ratio_window (hsig i.val hiv) bO.1 bO.2

/-- In the recovered steer bands, if the top gradient `N Pamp |ζ|` is at most `M`, then
`|Gbelow| ≤ M + |A0| + Σ oldTermBound`. -/
theorem norm_Gbelow_le_of_top_product (cS : BoxesGeneric.SteerBoxConsts) (pd : ProtocolData) {j : ℕ}
    {x : StageState (j + 1)} (hx : (BoxesGeneric.steerBoxes cS pd j).InRecovered x) {t : ℝ}
    (hw : Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t (Fin.last j) = 1)
    (hramp : ∀ i : Fin (j + 1), 0 ≤ Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t i ∧
      Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t i ≤ 1)
    (hN : 0 ≤ (BoxesGeneric.setupAt pd j).P.Nlay (Fin.last j))
    (hsig : ∀ i : ℕ, i < j → 0 < BoxesGeneric.sigAt pd i)
    (hTheta : x.Theta (Fin.last j) ≤ 0) {M : ℝ}
    (hM : (BoxesGeneric.setupAt pd j).P.Nlay (Fin.last j) * Readings.Pamp x (Fin.last j) *
      ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x (Fin.last j)‖ ≤ M) :
    ‖Readings.Gbelow pd.pr.eta (BoxesGeneric.setupAt pd j).P t x (j + 2)‖ ≤
      M + |(BoxesGeneric.setupAt pd j).P.A0| + ∑ i ∈ Finset.univ.erase (Fin.last j),
        oldTermBound cS pd j i := by
  have hB := old_terms_le_of_boxes cS pd hx hramp hsig
  have hle := (abs_le.1 (abs_norm_Gbelow_sub_le pd.pr.eta (BoxesGeneric.setupAt pd j).P t x
    (oldTermBound cS pd j) hB)).2
  have htop : |Readings.ramp pd.pr.eta (BoxesGeneric.setupAt pd j).P t (Fin.last j) *
      x.Theta (Fin.last j) *
        (BoxesGeneric.setupAt pd j).P.Nlay (Fin.last j)| *
          ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x (Fin.last j)‖ =
      (BoxesGeneric.setupAt pd j).P.Nlay (Fin.last j) * Readings.Pamp x (Fin.last j) *
        ‖Readings.zeta (BoxesGeneric.setupAt pd j).P x (Fin.last j)‖ := by
    rw [hw, one_mul, abs_mul, abs_of_nonneg hN, abs_of_nonpos hTheta]
    unfold Readings.Pamp
    ring
  rw [htop] at hle
  linarith

end ClockPos
end StageAux
end Skeleton
end AffineCore
