/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.RecoverG
public import AffineCore.Skeleton.Framework.StageAux.OldStrainSteer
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
# Drifts of the layer below the newest during the steer

During the steer of a later stage, the layer below the newest keeps its covector length and gradient
amplitude close to their values at the planting. `rho` of that layer drifts by at most
`rhoDriftPrevR` (`rhoDriftPrev_steer_of_boxes`), and its gradient amplitude, which is `Pamp` times
`N ‖ζ‖`, stays within `1 ± aPrevTolR` of `sigma (j - 1)^2` (`AratioPrev_steer_of_boxes`). Both start
from the recovered blend boxes at `t1` and integrate rate bounds over the steer length
`(1 + 1/Lam) / Gam`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverSDrift

open BoxesGeneric Protocol Protocol.StageSetup

/-- A function with `|f'| ≤ R` on `(a, b)` and `b - a ≤ L` drifts by at most `R L`. -/
private theorem abs_drift_le {f f' : ℝ → ℝ} {a b R L : ℝ} (hfc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (habs : ∀ t ∈ Ioo a b, |f' t| ≤ R) (hR : 0 ≤ R)
    (hL : b - a ≤ L) : ∀ t ∈ Icc a b, |f t - f a| ≤ R * L := fun t ht ↦
  (RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hfc hf habs t ht).trans
    (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hR)

/-- The gradient amplitude in one state is that in another times `e^{Δ rho}` times
`e^{Δ log Pamp}`. -/
private theorem Aamp_eq_mul_exp_exp {m : ℕ} (P : Planting m) (x y : StageState m) (i : Fin m)
    (hx : Readings.zeta P x i ≠ 0) (hy : Readings.zeta P y i ≠ 0) (hPx : 0 < Readings.Pamp x i)
    (hPy : 0 < Readings.Pamp y i) :
    Readings.Aamp P y i = Readings.Aamp P x i * Real.exp (Readings.rho P y i - Readings.rho P x i) *
      Real.exp (Real.log (Readings.Pamp y i) - Real.log (Readings.Pamp x i)) := by
  unfold Readings.Aamp
  rw [RecoverG.Readings.norm_zeta_eq_exp_rho P x i hx,
      RecoverG.Readings.norm_zeta_eq_exp_rho P y i hy, Real.exp_sub, Real.exp_sub,
    Real.exp_log hPx, Real.exp_log hPy]
  have h1 : Real.exp (Readings.rho P x i) ≠ 0 := (Real.exp_pos _).ne'
  have h2 : Readings.Pamp x i ≠ 0 := hPx.ne'
  field_simp

/-- A value in `[alo, ahi]` times `e^d` with `|d| ≤ D` lies in `[alo e^{-D}, ahi e^D]`. -/
private theorem mul_exp_window {v alo ahi d D : ℝ} (hv : alo ≤ v ∧ v ≤ ahi) (halo : 0 ≤ alo)
    (hd : |d| ≤ D) : alo * Real.exp (-D) ≤ v * Real.exp d ∧ v * Real.exp d ≤ ahi * Real.exp D := by
  have hv0 : 0 ≤ v := halo.trans hv.1
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  exact ⟨mul_le_mul hv.1 (Real.exp_le_exp.2 hd1) (Real.exp_pos _).le hv0,
    mul_le_mul hv.2 (Real.exp_le_exp.2 hd2) (Real.exp_pos _).le (hv0.trans hv.2)⟩

/-- If `rho` of the layer below the newest drifts at rate at most `R` over a steer of length at most
`L`, starting within the blend allowance, it stays within `rhoDriftPrevR` of its planted value. -/
private theorem rhoDriftPrev_recoverS_of {cB : BlendBoxConsts} {cS : SteerBoxConsts}
    {pd : ProtocolData} {j : ℕ} {t1 c R L : ℝ} {x : ℝ → StageState (j + 1)}
    (hanch : |Readings.rho (setupAt pd j).P (x t1) (prevIdx j) -
        Readings.rho (setupAt pd j).P (setupAt pd j).x0 (prevIdx j)| ≤ cB.carried.rhoDriftPrevR)
{r : ℝ → ℝ}
    (hder : ∀ t ∈ Ioo t1 c, HasDerivAt (fun s ↦ Readings.rho (setupAt pd j).P (x s) (prevIdx j))
      (r t) t)
    (hrate : ∀ t ∈ Ioo t1 c, |r t| ≤ R) (hR : 0 ≤ R) (hL : c - t1 ≤ L)
    (hcont : ContinuousOn (fun s ↦ Readings.rho (setupAt pd j).P (x s) (prevIdx j)) (Icc t1 c))
    (hbud : cB.carried.rhoDriftPrevR + R * L ≤ cS.carried.rhoDriftPrevR) :
    ∀ t ∈ Icc t1 c,
      -cS.carried.rhoDriftPrevR ≤ Readings.rho (setupAt pd j).P (x t) (prevIdx j) -
          Readings.rho (setupAt pd j).P (setupAt pd j).x0 (prevIdx j) ∧
        Readings.rho (setupAt pd j).P (x t) (prevIdx j) -
          Readings.rho (setupAt pd j).P (setupAt pd j).x0 (prevIdx j) ≤
            cS.carried.rhoDriftPrevR := by
  intro t ht
  have hdrift := abs_drift_le hcont hder hrate hR hL t ht
  have h := abs_le.1 (le_trans (abs_sub_le _ (Readings.rho (setupAt pd j).P (x t1) (prevIdx j)) _)
    (add_le_add hdrift hanch))
  constructor <;> linarith [h.1, h.2, hbud]

/-- If the gradient amplitude ratio of the layer below the newest starts in the recovered blend band
and its log changes by at most `D`, it stays within `1 ± aPrevTolR` during the steer. -/
private theorem AratioPrev_recoverS_of {cB : BlendBoxConsts} {cS : SteerBoxConsts}
    {pd : ProtocolData} {j : ℕ} {t1 c D : ℝ} {x : ℝ → StageState (j + 1)}
    (hanch : 1 - cB.carried.aPrevTolR ≤
        Readings.Aamp (setupAt pd j).P (x t1) (prevIdx j) / sigAt pd (j - 1) ^ 2 ∧
      Readings.Aamp (setupAt pd j).P (x t1) (prevIdx j) / sigAt pd (j - 1) ^ 2 ≤
        1 + cB.carried.aPrevTolR)
    (htolB : cB.carried.aPrevTolR ≤ 1)
    (hζ : ∀ t ∈ Icc t1 c, Readings.zeta (setupAt pd j).P (x t) (prevIdx j) ≠ 0)
    (hP : ∀ t ∈ Icc t1 c, 0 < Readings.Pamp (x t) (prevIdx j))
    (hdrift : ∀ t ∈ Icc t1 c,
      |(Readings.rho (setupAt pd j).P (x t) (prevIdx j) -
          Readings.rho (setupAt pd j).P (x t1) (prevIdx j)) +
        (Real.log (Readings.Pamp (x t) (prevIdx j)) -
          Real.log (Readings.Pamp (x t1) (prevIdx j)))| ≤ D)
    (hbud_hi : (1 + cB.carried.aPrevTolR) * Real.exp D ≤ 1 + cS.carried.aPrevTolR)
    (hbud_lo : 1 - cS.carried.aPrevTolR ≤ (1 - cB.carried.aPrevTolR) * Real.exp (-D))
    {t : ℝ} (ht : t ∈ Icc t1 c) :
    1 - cS.carried.aPrevTolR ≤
        Readings.Aamp (setupAt pd j).P (x t) (prevIdx j) / sigAt pd (j - 1) ^ 2 ∧
      Readings.Aamp (setupAt pd j).P (x t) (prevIdx j) / sigAt pd (j - 1) ^ 2 ≤
        1 + cS.carried.aPrevTolR := by
  have ht1 : t1 ∈ Icc t1 c := left_mem_Icc.2 (ht.1.trans ht.2)
  have hA := Aamp_eq_mul_exp_exp (setupAt pd j).P (x t1) (x t) (prevIdx j) (hζ t1 ht1) (hζ t ht)
    (hP t1 ht1) (hP t ht)
  have hratio : Readings.Aamp (setupAt pd j).P (x t) (prevIdx j) / sigAt pd (j - 1) ^ 2 =
      Readings.Aamp (setupAt pd j).P (x t1) (prevIdx j) / sigAt pd (j - 1) ^ 2 *
        Real.exp ((Readings.rho (setupAt pd j).P (x t) (prevIdx j) -
            Readings.rho (setupAt pd j).P (x t1) (prevIdx j)) +
          (Real.log (Readings.Pamp (x t) (prevIdx j)) -
            Real.log (Readings.Pamp (x t1) (prevIdx j)))) := by
    rw [hA, Real.exp_add]
    ring
  rw [hratio]
  have hw := mul_exp_window hanch (by linarith) (hdrift t ht)
  exact ⟨hbud_lo.trans hw.1, hw.2.trans hbud_hi⟩

/-- Along a solution of the stage field, the covector of the layer below the newest is nonzero. -/
private theorem zeta_prev_ne_zero {pd : ProtocolData} (hth : pd.th.Nonneg) {j : ℕ} {l a b : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).fieldAt pd.pr pd.th l) ((setupAt pd j).U pd.th) a b x) :
    ∀ s ∈ Icc a b, Readings.zeta (setupAt pd j).P (x s) (prevIdx j) ≠ 0 := by
  intro s hs h0
  have h := (hx.mem s hs (prevIdx j)).2.1
  rw [h0, norm_zero] at h
  exact absurd h (not_lt.2 hth.len)

/-- Along a solution of the stage field, the flow map of the layer below the newest is
invertible. -/
private theorem det_prev_ne_zero {pd : ProtocolData} (hth : pd.th.Nonneg) {j : ℕ} {l a b : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).fieldAt pd.pr pd.th l) ((setupAt pd j).U pd.th) a b x) :
    ∀ s ∈ Icc a b, Mat2.det ((x s).M (prevIdx j)) ≠ 0 := fun s hs ↦
  ne_of_gt (lt_of_le_of_lt hth.det (hx.mem s hs (prevIdx j)).1)

/-- Along a solution, `rho` of the layer below the newest is continuous. -/
private theorem continuousOn_rho_prev {pd : ProtocolData} (hth : pd.th.Nonneg) {j : ℕ} {l a b : ℝ}
    {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).fieldAt pd.pr pd.th l) ((setupAt pd j).U pd.th) a b x) :
    ContinuousOn (fun s ↦ Readings.rho (setupAt pd j).P (x s) (prevIdx j)) (Icc a b) := by
  have hz := Along.continuousOn_zeta hx (prevIdx j) (det_prev_ne_zero hth hx)
  unfold Readings.rho
  exact (hz.norm).log fun s hs ↦ norm_ne_zero_iff.2 (zeta_prev_ne_zero hth hx s hs)

/-- A state in the recovered blend boxes gives the anchors at `t1`: the `rho` drift and the gradient
amplitude ratio of the layer below the newest are in their recovered blend bands. -/
theorem anchors_of_blendRecovered {cB : BlendBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hB : (blendBoxes cB pd j).InRecovered y) :
    |Readings.rho (setupAt pd j).P y (prevIdx j) -
        Readings.rho (setupAt pd j).P (setupAt pd j).x0 (prevIdx j)| ≤ cB.carried.rhoDriftPrevR ∧
      (1 - cB.carried.aPrevTolR ≤
          Readings.Aamp (setupAt pd j).P y (prevIdx j) / sigAt pd (j - 1) ^ 2 ∧
        Readings.Aamp (setupAt pd j).P y (prevIdx j) / sigAt pd (j - 1) ^ 2 ≤
          1 + cB.carried.aPrevTolR) := by
  have h := (Boxes.ofList_inRecovered (blendList cB pd j) (blendC cB pd j) y).1 hB
  have h5 := h.2 _ (spec_rhoDriftPrev_mem_blend cB pd j)
  have h6 := h.2 _ (spec_AratioPrev_mem_blend cB pd j)
  simp only [specRhoDriftPrev, specAratioPrev] at h5 h6
  exact ⟨abs_le.2 ⟨h5.1, h5.2⟩, h6⟩

/-- A time `c` in the steer is at most `steerLen / Gam` after `t1`. -/
private theorem steer_window_length {m : ℕ} (S : StageSetup m) (pr : SteerProfiles)
    (th : StageField.Thresholds) {c : ℝ} (hc : c ∈ Icc (S.t1 pr th) (S.tb pr th)) :
    c - S.t1 pr th ≤ S.inp.steerLen / S.inp.Gam := by
  have h : S.tb pr th = S.t1 pr th + S.inp.steerLen / S.inp.Gam := rfl
  linarith [hc.2]

/-- In the assumed steer boxes with `aPrevTolA < 1`, the layer below the newest has positive
`Pamp`. -/
private theorem Pamp_prev_pos_of_inAssumed {cS : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {y : StageState (j + 1)} (hA : (steerBoxes cS pd j).InAssumed y)
    (htol : cS.carried.aPrevTolA < 1) (hσ : 0 < sigAt pd (j - 1))
    (hN : 0 < (setupAt pd j).P.Nlay (prevIdx j)) : 0 < Readings.Pamp y (prevIdx j) := by
  have hb := (SteerBoxesState.Aratio_box hA).1
  have hσ2 : 0 < sigAt pd (j - 1) ^ 2 := by positivity
  have hApos : 0 < Readings.Aamp (setupAt pd j).P y (prevIdx j) := by
    have := (div_pos_iff_of_pos_right hσ2).1 (lt_of_lt_of_le (by linarith) hb)
    exact this
  unfold Readings.Aamp at hApos
  have hz : 0 ≤ ‖Readings.zeta (setupAt pd j).P y (prevIdx j)‖ := norm_nonneg _
  by_contra hP
  rw [not_lt] at hP
  have : (setupAt pd j).P.Nlay (prevIdx j) * ‖Readings.zeta (setupAt pd j).P y (prevIdx j)‖ *
      Readings.Pamp y (prevIdx j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hN.le hz) hP
  linarith

/-- Along a steer run with rate bounds `Rrho` on `rho` and `RP` on `log Pamp`, the gradient
amplitude ratio of the layer below the newest stays within `1 ± aPrevTolR`. -/
private theorem AratioPrev_steer_of {cB : BlendBoxConsts} {cS : SteerBoxConsts} {pd : ProtocolData}
    (hth : pd.th.Nonneg) {j : ℕ} {l c Rrho RP : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).fieldAt pd.pr pd.th l) ((setupAt pd j).U pd.th)
      ((setupAt pd j).t1 pd.pr pd.th) c x)
    (hc : c ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) ((setupAt pd j).tb pd.pr pd.th))
    (hB : (blendBoxes cB pd j).InRecovered (x ((setupAt pd j).t1 pd.pr pd.th)))
    (hass : ∀ t ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c, (steerBoxes cS pd j).InAssumed (x t))
    (htolA : cS.carried.aPrevTolA < 1) (hσ : 0 < sigAt pd (j - 1))
    (hN : 0 < (setupAt pd j).P.Nlay (prevIdx j))
    (hrateρ : ∀ t ∈ Ioo ((setupAt pd j).t1 pd.pr pd.th) c,
      |-(inner ℝ (Readings.Dbelow pd.pr.eta (setupAt pd j).P t (x t)
          (StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
            ((setupAt pd j).frozenAt pd.pr pd.th l) t (x t))
          ((prevIdx j).val + 1) (Readings.zeta (setupAt pd j).P (x t) (prevIdx j)))
          (Readings.zeta (setupAt pd j).P (x t) (prevIdx j))) /
        ‖Readings.zeta (setupAt pd j).P (x t) (prevIdx j)‖ ^ 2| ≤ Rrho)
    (hrateP : ∀ t ∈ Ioo ((setupAt pd j).t1 pd.pr pd.th) c,
      |Readings.acoef pd.pr.eta (setupAt pd j).P t (x t) (prevIdx j) * (x t).Omega (prevIdx j) /
        (x t).Theta (prevIdx j)| ≤ RP)
    (hR : 0 ≤ Rrho + RP) (htolB : cB.carried.aPrevTolR ≤ 1)
    (hbud_hi : (1 + cB.carried.aPrevTolR) *
        Real.exp ((Rrho + RP) * ((setupAt pd j).inp.steerLen / (setupAt pd j).inp.Gam)) ≤
      1 + cS.carried.aPrevTolR)
    (hbud_lo : 1 - cS.carried.aPrevTolR ≤ (1 - cB.carried.aPrevTolR) *
        Real.exp (-((Rrho + RP) * ((setupAt pd j).inp.steerLen / (setupAt pd j).inp.Gam)))) :
    ∀ t ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c,
      1 - cS.carried.aPrevTolR ≤
          Readings.Aamp (setupAt pd j).P (x t) (prevIdx j) / sigAt pd (j - 1) ^ 2 ∧
        Readings.Aamp (setupAt pd j).P (x t) (prevIdx j) / sigAt pd (j - 1) ^ 2 ≤
          1 + cS.carried.aPrevTolR := by
  intro t ht
  have hx' : ODE.SolvesOn (StageField.fieldWith pd.pr.eta (setupAt pd j).P
      (StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
        ((setupAt pd j).frozenAt pd.pr pd.th l))) ((setupAt pd j).U pd.th)
      ((setupAt pd j).t1 pd.pr pd.th) c x := hx
  have hζ := zeta_prev_ne_zero hth hx
  have hPpos : ∀ s ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c, 0 < Readings.Pamp (x s) (prevIdx j) :=
    fun s hs ↦ Pamp_prev_pos_of_inAssumed (hass s hs) htolA hσ hN
  have hΘneg : ∀ s ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c, (x s).Theta (prevIdx j) < 0 := by
    intro s hs
    have h := hPpos s hs
    unfold Readings.Pamp at h
    linarith
  have hcont : ContinuousOn (fun s ↦ Readings.rho (setupAt pd j).P (x s) (prevIdx j) +
      Real.log (Readings.Pamp (x s) (prevIdx j))) (Icc ((setupAt pd j).t1 pd.pr pd.th) c) :=
    (continuousOn_rho_prev hth hx).add (SteerAlong.continuousOn_logPamp_state hx' (prevIdx j) hΘneg)
  have hder : ∀ s ∈ Ioo ((setupAt pd j).t1 pd.pr pd.th) c, HasDerivAt
      (fun s ↦ Readings.rho (setupAt pd j).P (x s) (prevIdx j) +
        Real.log (Readings.Pamp (x s) (prevIdx j)))
      (-(inner ℝ (Readings.Dbelow pd.pr.eta (setupAt pd j).P s (x s)
          (StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
            ((setupAt pd j).frozenAt pd.pr pd.th l) s (x s))
          ((prevIdx j).val + 1) (Readings.zeta (setupAt pd j).P (x s) (prevIdx j)))
          (Readings.zeta (setupAt pd j).P (x s) (prevIdx j))) /
        ‖Readings.zeta (setupAt pd j).P (x s) (prevIdx j)‖ ^ 2 +
        Readings.acoef pd.pr.eta (setupAt pd j).P s (x s) (prevIdx j) * (x s).Omega (prevIdx j) /
          (x s).Theta (prevIdx j)) s := fun s hs ↦
    (Along.hasDerivAt_rho hx' hs (prevIdx j) (hζ s (Ioo_subset_Icc_self hs))).add
      (Along.hasDerivAt_logP hx' hs (prevIdx j) (hΘneg s (Ioo_subset_Icc_self hs)))
  have hrate : ∀ s ∈ Ioo ((setupAt pd j).t1 pd.pr pd.th) c,
      |-(inner ℝ (Readings.Dbelow pd.pr.eta (setupAt pd j).P s (x s)
          (StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
            ((setupAt pd j).frozenAt pd.pr pd.th l) s (x s))
          ((prevIdx j).val + 1) (Readings.zeta (setupAt pd j).P (x s) (prevIdx j)))
          (Readings.zeta (setupAt pd j).P (x s) (prevIdx j))) /
        ‖Readings.zeta (setupAt pd j).P (x s) (prevIdx j)‖ ^ 2 +
        Readings.acoef pd.pr.eta (setupAt pd j).P s (x s) (prevIdx j) * (x s).Omega (prevIdx j) /
          (x s).Theta (prevIdx j)| ≤ Rrho + RP := fun s hs ↦
    (abs_add_le _ _).trans (add_le_add (hrateρ s hs) (hrateP s hs))
  have hdrift := abs_drift_le hcont hder hrate hR (steer_window_length _ _ _ hc)
  refine AratioPrev_recoverS_of (anchors_of_blendRecovered hB).2 htolB hζ hPpos ?_ hbud_hi hbud_lo
    ht
  intro s hs
  have h := hdrift s hs
  refine le_of_eq_of_le ?_ h
  congr 1
  ring

/-- Recovery of the `rho` drift box of the layer below the newest during the steer, from the
boxes. -/
theorem rhoDriftPrev_steer_of_boxes {cB : BlendBoxConsts} {cS : SteerBoxConsts} {pd : ProtocolData}
    (hth : pd.th.Nonneg) {j : ℕ} {l c : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).fieldAt pd.pr pd.th l) ((setupAt pd j).U pd.th)
      ((setupAt pd j).t1 pd.pr pd.th) c x)
    (hc : c ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) ((setupAt pd j).tb pd.pr pd.th))
    (hB : (blendBoxes cB pd j).InRecovered (x ((setupAt pd j).t1 pd.pr pd.th)))
    (hass : ∀ t ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c, (steerBoxes cS pd j).InAssumed (x t))
    (hchart : ∀ t ∈ Ioo ((setupAt pd j).t1 pd.pr pd.th) c, ∀ k : Fin (j + 1), k ≤ prevIdx j →
      0 < Readings.zeta (setupAt pd j).P (x t) k 1)
    (hramp : ∀ t ∈ Ioo ((setupAt pd j).t1 pd.pr pd.th) c, ∀ k : Fin (j + 1), k < prevIdx j →
      |Readings.ramp pd.pr.eta (setupAt pd j).P t k| ≤ 1)
    (hvlo : 0 ≤ cS.carried.vthOldLoA) (hs : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    (hbud : cB.carried.rhoDriftPrevR + OldStrainSteer.rhoRatePrev cS pd j *
        ((setupAt pd j).inp.steerLen / (setupAt pd j).inp.Gam) ≤ cS.carried.rhoDriftPrevR) :
    ∀ t ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c,
      -cS.carried.rhoDriftPrevR ≤ Readings.rho (setupAt pd j).P (x t) (prevIdx j) -
          Readings.rho (setupAt pd j).P (setupAt pd j).x0 (prevIdx j) ∧
        Readings.rho (setupAt pd j).P (x t) (prevIdx j) -
          Readings.rho (setupAt pd j).P (setupAt pd j).x0 (prevIdx j) ≤
            cS.carried.rhoDriftPrevR := by
  have hx' : ODE.SolvesOn (StageField.fieldWith pd.pr.eta (setupAt pd j).P
      (StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
        ((setupAt pd j).frozenAt pd.pr pd.th l))) ((setupAt pd j).U pd.th)
      ((setupAt pd j).t1 pd.pr pd.th) c x := hx
  have hR : 0 ≤ OldStrainSteer.rhoRatePrev cS pd j := by
    rcases lt_or_ge ((setupAt pd j).t1 pd.pr pd.th) c with hlt | _
    · obtain ⟨t, ht⟩ : ∃ t, t ∈ Ioo ((setupAt pd j).t1 pd.pr pd.th) c :=
        ⟨((setupAt pd j).t1 pd.pr pd.th + c) / 2, by constructor <;> linarith⟩
      exact (abs_nonneg _).trans
          (OldStrainSteer.abs_rhoRate_prev_le (hass t (Ioo_subset_Icc_self ht))
        pd.pr.eta t (hchart t ht) (hramp t ht) hvlo hs)
    · have h1 : ((setupAt pd j).t1 pd.pr pd.th) ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c :=
        left_mem_Icc.2 hc.1
      unfold OldStrainSteer.rhoRatePrev
      refine Finset.sum_nonneg fun k _ ↦ ?_
      split_ifs
      · refine mul_nonneg (mul_nonneg (OldStrainSteer.omOldMax_nonneg _) (abs_nonneg _))
          (Finset.sum_nonneg fun l _ ↦ ?_)
        split_ifs with h
        · have hlv : l.val < j := by have := Fin.le_def.1 h.2; simp [prevIdx] at this; omega
          have hw := OldStrainSteer.relTilt_window (hass _ h1) ⟨l.val, hlv⟩
          exact le_trans (mul_nonneg hvlo (hs l.val hlv.le)) (hw.1.trans hw.2)
        · exact le_rfl
      · exact le_rfl
  exact rhoDriftPrev_recoverS_of (anchors_of_blendRecovered hB).1
    (fun t ht ↦ Along.Pointwise.hasDerivAt_rho_ehat (hx'.derivAt t ht) (prevIdx j)
      (zeta_prev_ne_zero hth hx t (Ioo_subset_Icc_self ht)))
    (fun t ht ↦ by
      rw [abs_neg]
      exact OldStrainSteer.abs_rhoRate_prev_le (hass t (Ioo_subset_Icc_self ht)) pd.pr.eta t
        (hchart t ht) (hramp t ht) hvlo hs)
    hR (steer_window_length _ _ _ hc) (continuousOn_rho_prev hth hx) hbud

/-- Recovery of the gradient amplitude ratio box of the layer below the newest during the steer,
from the boxes. -/
theorem AratioPrev_steer_of_boxes {cB : BlendBoxConsts} {cS : SteerBoxConsts} {pd : ProtocolData}
    (hth : pd.th.Nonneg) {j : ℕ} {l c : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).fieldAt pd.pr pd.th l) ((setupAt pd j).U pd.th)
      ((setupAt pd j).t1 pd.pr pd.th) c x)
    (hc : c ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) ((setupAt pd j).tb pd.pr pd.th))
    (hB : (blendBoxes cB pd j).InRecovered (x ((setupAt pd j).t1 pd.pr pd.th)))
    (hass : ∀ t ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c, (steerBoxes cS pd j).InAssumed (x t))
    (hchart : ∀ t ∈ Ioo ((setupAt pd j).t1 pd.pr pd.th) c, ∀ k : Fin (j + 1), k ≤ prevIdx j →
      0 < Readings.zeta (setupAt pd j).P (x t) k 1)
    (hramp : ∀ t ∈ Ioo ((setupAt pd j).t1 pd.pr pd.th) c, ∀ k : Fin (j + 1), k < prevIdx j →
      |Readings.ramp pd.pr.eta (setupAt pd j).P t k| ≤ 1)
    (hvlo : 0 ≤ cS.carried.vthOldLoA) (hs : ∀ l : ℕ, l ≤ j → 0 ≤ tiltScaleAt pd l)
    (hj : 1 ≤ j) (hσ : ∀ i : ℕ, i + 1 ≤ j → 0 < sigAt pd i) (htolA : cS.carried.aPrevTolA < 1)
    (hN : 0 < (setupAt pd j).P.Nlay (prevIdx j)) (htolB : cB.carried.aPrevTolR ≤ 1)
    (hbud_hi : (1 + cB.carried.aPrevTolR) *
        Real.exp ((OldStrainSteer.rhoRatePrev cS pd j +
            OldStrainSteer.logPRatePrev cS pd j (setupAt pd j).P.A0) *
          ((setupAt pd j).inp.steerLen / (setupAt pd j).inp.Gam)) ≤ 1 + cS.carried.aPrevTolR)
    (hbud_lo : 1 - cS.carried.aPrevTolR ≤ (1 - cB.carried.aPrevTolR) *
        Real.exp (-((OldStrainSteer.rhoRatePrev cS pd j +
            OldStrainSteer.logPRatePrev cS pd j (setupAt pd j).P.A0) *
          ((setupAt pd j).inp.steerLen / (setupAt pd j).inp.Gam)))) :
    ∀ t ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c,
      1 - cS.carried.aPrevTolR ≤
          Readings.Aamp (setupAt pd j).P (x t) (prevIdx j) / sigAt pd (j - 1) ^ 2 ∧
        Readings.Aamp (setupAt pd j).P (x t) (prevIdx j) / sigAt pd (j - 1) ^ 2 ≤
          1 + cS.carried.aPrevTolR := by
  have h1 : ((setupAt pd j).t1 pd.pr pd.th) ∈ Icc ((setupAt pd j).t1 pd.pr pd.th) c :=
    left_mem_Icc.2 hc.1
  have hRP0 : 0 ≤ OldStrainSteer.logPRatePrev cS pd j (setupAt pd j).P.A0 := by
    unfold OldStrainSteer.logPRatePrev
    refine div_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun k _ ↦ ?_))
      (mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (abs_nonneg _)))
      (mul_nonneg (by linarith) (sq_nonneg _))
    split_ifs
    · exact mul_nonneg (by positivity) (sq_nonneg _)
    · exact le_rfl
  have hRρ0 : 0 ≤ OldStrainSteer.rhoRatePrev cS pd j := by
    unfold OldStrainSteer.rhoRatePrev
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs
    · refine mul_nonneg (mul_nonneg (OldStrainSteer.omOldMax_nonneg _) (abs_nonneg _))
        (Finset.sum_nonneg fun l _ ↦ ?_)
      split_ifs with h
      · have hlv : l.val < j := by have := Fin.le_def.1 h.2; simp [prevIdx] at this; omega
        have hw := OldStrainSteer.relTilt_window (hass _ h1) ⟨l.val, hlv⟩
        exact le_trans (mul_nonneg hvlo (hs l.val hlv.le)) (hw.1.trans hw.2)
      · exact le_rfl
    · exact le_rfl
  have hx' : ODE.SolvesOn (StageField.fieldWith pd.pr.eta (setupAt pd j).P
      (StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
        ((setupAt pd j).frozenAt pd.pr pd.th l))) ((setupAt pd j).U pd.th)
      ((setupAt pd j).t1 pd.pr pd.th) c x := hx
  refine AratioPrev_steer_of hth hx hc hB hass htolA (hσ (j - 1) (by omega)) hN ?_ ?_
    (add_nonneg hRρ0 hRP0) htolB hbud_hi hbud_lo
  · intro t ht
    have hζ := zeta_prev_ne_zero hth hx t (Ioo_subset_Icc_self ht)
    have hd1 := Along.hasDerivAt_rho hx' ht (prevIdx j) hζ
    have hd2 := Along.Pointwise.hasDerivAt_rho_ehat (hx'.derivAt t ht) (prevIdx j) hζ
    rw [hd1.unique hd2, abs_neg]
    exact OldStrainSteer.abs_rhoRate_prev_le (hass t (Ioo_subset_Icc_self ht)) pd.pr.eta t
      (hchart t ht) (hramp t ht) hvlo hs
  · intro t ht
    exact OldStrainSteer.abs_logPRate_prev_le hj (hass t (Ioo_subset_Icc_self ht)) pd.pr.eta t
      (hchart t ht) (hramp t ht) hσ htolA hN

end RecoverSDrift
end StageAux
end Skeleton
end AffineCore
