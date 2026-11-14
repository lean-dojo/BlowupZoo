/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Solution
import AffineCore.Skeleton.Framework.StageAux.TopPairSign

import AffineCore.Skeleton.Framework.StageAux.SlopeSurrogate
import AffineCore.Skeleton.Framework.StageAux.Conclusions
import AffineCore.Skeleton.Framework.StageAux.HitsFromBoxes
import AffineCore.Skeleton.Framework.StageAux.GrowthAcoefCeiling
public import AffineCore.Skeleton.Leaves.R05
import AffineCore.Skeleton.Framework.StageAux.ReadoutNumbering
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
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
# Growth lasts at least the ramp time

Lemma S (c) asks that every growth phase last at least `1 / Gam`, so the ramp of the new layer is
complete before the hit. `tin_add_inv_Gam_le_ta_of_envelope` proves `tin + 1/Gam ≤ ta` whenever the
growth amplitude stays below `A e^{κ Gam (t - tin)}` with `A e^κ` below the target. The envelope
comes from a ceiling on the log rate `acoef · slope` (`growthAmp_le_mul_exp`), which in turn comes
from the slope ratio or from the growth boxes. `ramp_done_of_record` states the result on the
readout for the box record.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RampDone

open Protocol Protocol.StageSetup SlopeRatio

/-- If the growth amplitude stays below `A e^{κ Gam (t - tin)}` up to `ta` and `A e^κ` is below the
target, the hit comes no sooner than `tin + 1/Gam`. -/
private theorem tin_add_inv_Gam_le_ta_of_envelope {pr : SteerProfiles} {th : StageField.Thresholds}
    {m : ℕ}
    {S : StageSetup m} {D : StageRunData m} (hC : StageConclusions pr th S D) (hΓ : 0 < S.inp.Gam)
    {A κ : ℝ} (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (henv : ∀ t ∈ Icc S.tin (S.ta pr th),
      S.growthAmp pr th t ≤ A * Real.exp (κ * S.inp.Gam * (t - S.tin)))
    (hgap : A * Real.exp κ < S.inp.target) :
    S.tin + S.inp.Gam⁻¹ ≤ S.ta pr th := by
  by_contra hlt
  have hta : S.tin ≤ S.ta pr th := (tin_lt_ta hC).le
  have h1 := henv (S.ta pr th) ⟨hta, le_rfl⟩
  rw [hC.hit] at h1
  have h2 : S.inp.Gam * (S.ta pr th - S.tin) ≤ 1 := by
    have h : S.ta pr th - S.tin < S.inp.Gam⁻¹ := by linarith
    have := mul_lt_mul_of_pos_left h hΓ
    rw [mul_inv_cancel₀ hΓ.ne'] at this
    exact this.le
  have h3 : κ * S.inp.Gam * (S.ta pr th - S.tin) ≤ κ := by nlinarith
  have h4 : A * Real.exp (κ * S.inp.Gam * (S.ta pr th - S.tin)) ≤ A * Real.exp κ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) hA
  linarith

/-- Along the virtual growth run, a positive amplitude whose log rate `acoef · slope` is at most
`hi` grows at most like `e^{hi (t - tin)}`. -/
private theorem growthAmp_le_mul_exp {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    (S : StageSetup m) {b : ℝ}
    (hx : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin b (S.virtualGrowth pr th))
    (hP : ∀ t ∈ Icc S.tin b, 0 < S.growthAmp pr th t) {hi : ℝ}
    (hrate : ∀ t ∈ Ioo S.tin b,
      Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m) *
        Readings.slope (S.virtualGrowth pr th t) (Fin.last m) ≤ hi)
    {t : ℝ} (ht : t ∈ Icc S.tin b) :
    S.growthAmp pr th t ≤ S.growthAmp pr th S.tin * Real.exp (hi * (t - S.tin)) :=
  Pamp_le_mul_exp_of_solvesOn hx (Fin.last m) hP hrate ht

/-- The ramp bound from a ceiling on the slope ratio: with the seed `-S0`, a negative initial
vorticity, `aHi rHi us0 ≤ κ Gam` and `S0 e^κ` below the target, the hit comes no sooner than
`tin + 1/Gam`. -/
private theorem tin_add_inv_Gam_le_ta_of_ratio_ceiling (pr : SteerProfiles)
    (th : StageField.Thresholds)
    {m : ℕ} (S : StageSetup m) {D : StageRunData m} (hC : StageConclusions pr th S D)
    {us0 S0 rHi aHi κ : ℝ} (hus0 : 0 < us0) (hS0 : 0 < S0) (hκ : 0 ≤ κ) (hΓ : 0 < S.inp.Gam)
    (hr : ∀ t ∈ Icc S.tin (S.ta pr th),
      slopeRatio us0 S0 (Fin.last m) (S.virtualGrowth pr th t) ≤ rHi)
    (hac : ∀ t ∈ Ioo S.tin (S.ta pr th),
      0 < Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m))
    (ha : ∀ t ∈ Ioo S.tin (S.ta pr th),
      Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m) ≤ aHi)
    (hb : ∀ t ∈ Ioo S.tin (S.ta pr th),
      0 ≤ Readings.bcoef S.P (S.virtualGrowth pr th t) (Fin.last m))
    (hΘ0 : (S.virtualGrowth pr th S.tin).Theta (Fin.last m) = -S0)
    (hΩ0 : (S.virtualGrowth pr th S.tin).Omega (Fin.last m) < 0)
    (hfit : aHi * (rHi * us0) ≤ κ * S.inp.Gam) (hgap : S0 * Real.exp κ < S.inp.target) :
    S.tin + S.inp.Gam⁻¹ ≤ S.ta pr th := by
  have hx : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.ta pr th)
      (S.virtualGrowth pr th) := hC.growth_solves.mono le_rfl (ta_le_thor hC)
  have hΘneg : (S.virtualGrowth pr th S.tin).Theta (Fin.last m) < 0 := by rw [hΘ0]; linarith
  have hsg := TopPairSign.pair_neg_of_solvesOn hx (Fin.last m) hac hb hΘneg hΩ0
  have hmono := TopPairSign.Pamp_monotoneOn hx (Fin.last m) hac hb hΘneg hΩ0
  have htin : S.tin ∈ Icc S.tin (S.ta pr th) := ⟨le_rfl, (tin_lt_ta hC).le⟩
  have hP0 : S.growthAmp pr th S.tin = S0 := by
    change Readings.Pamp (S.virtualGrowth pr th S.tin) (Fin.last m) = S0
    unfold Readings.Pamp; rw [hΘ0, neg_neg]
  have hP : ∀ t ∈ Icc S.tin (S.ta pr th), 0 < S.growthAmp pr th t := fun t ht ↦ (hsg t ht).2.2.1
  have hrate : ∀ t ∈ Ioo S.tin (S.ta pr th),
      Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m) *
        Readings.slope (S.virtualGrowth pr th t) (Fin.last m) ≤ κ * S.inp.Gam := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hPfloor : S0 ≤ Readings.Pamp (S.virtualGrowth pr th t) (Fin.last m) := by
      have h := hmono htin ht' ht'.1
      have h0 : Readings.Pamp (S.virtualGrowth pr th S.tin) (Fin.last m) = S0 := hP0
      simpa only [h0] using h
    have hΘ : (S.virtualGrowth pr th t).Theta (Fin.last m) ≤ -(S0 / 2) := by
      unfold Readings.Pamp at hPfloor
      linarith
    have hu : Readings.slope (S.virtualGrowth pr th t) (Fin.last m) ≤ rHi * us0 := by
      have h := hr t ht'
      rw [SlopeSurrogate.slopeRatio_eq_of_le (Fin.last m) hΘ, div_le_iff₀ hus0] at h
      exact h
    have haHi : 0 ≤ aHi := (hac t ht).le.trans (ha t ht)
    calc Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m) *
          Readings.slope (S.virtualGrowth pr th t) (Fin.last m) ≤ aHi * (rHi * us0) :=
        mul_le_mul (ha t ht) hu (hsg t ht').2.2.2.le haHi
      _ ≤ κ * S.inp.Gam := hfit
  refine tin_add_inv_Gam_le_ta_of_envelope hC hΓ hS0.le hκ (fun t ht ↦ ?_) hgap
  have h := growthAmp_le_mul_exp S hx hP hrate ht
  rwa [hP0] at h

/-- The ramp bound from the growth boxes: if the run stays in the boxes up to `ta`, with the
coefficient and ratio ceilings fitting in `κ Gam` and `seedAmp e^κ` below the target, then
`tin + 1/Gam ≤ ta`. -/
private theorem tin_add_inv_Gam_le_ta_of_boxes (pr : SteerProfiles) (th : StageField.Thresholds)
    {n : ℕ} (S : StageSetup n) {D : StageRunData n} (hC : StageConclusions pr th S D)
    (c : BoxesGrowth.Consts) (F : BoxesGrowth.Frozen n)
    (hboxes : ∀ t ∈ Icc S.tin (S.ta pr th),
      (BoxesGrowth.growthBoxes c S.P F).InRecovered (S.virtualGrowth pr th t))
    (hn : 1 ≤ n) (hη : ∀ τ : ℝ, 0 ≤ pr.eta τ ∧ pr.eta τ ≤ 1) (hN : 0 < S.P.Nlay (Fin.last n))
    (hchiLo : 0 < c.chiLoR)
    (hsig : ∀ k : Fin (n + 1), k.val + 1 ≤ n → 0 < F.sig k)
    (hS0 : 0 < F.seedAmp) (hus0 : 0 < F.ustar0)
    (hac : ∀ t ∈ Ioo S.tin (S.ta pr th),
      0 < Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last n))
    (hb : ∀ t ∈ Ioo S.tin (S.ta pr th),
      0 ≤ Readings.bcoef S.P (S.virtualGrowth pr th t) (Fin.last n))
    (hΘ0 : (S.virtualGrowth pr th S.tin).Theta (Fin.last n) = -F.seedAmp)
    (hΩ0 : (S.virtualGrowth pr th S.tin).Omega (Fin.last n) < 0)
    (hlo0 : 0 ≤ c.vthTopLoR * F.s (Fin.last n)) (hhi : c.vthTopHiR * F.s (Fin.last n) ≤ Real.pi / 2)
    {κ : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 < S.inp.Gam)
    (hfit : GrowthAdequate.acoefHiBox c S.P F * (c.rHiR * F.ustar0) ≤ κ * S.inp.Gam)
    (hgap : F.seedAmp * Real.exp κ < S.inp.target) :
    S.tin + S.inp.Gam⁻¹ ≤ S.ta pr th := by
  refine tin_add_inv_Gam_le_ta_of_ratio_ceiling pr th S hC hus0 hS0 hκ hΓ (fun t ht ↦ ?_) hac
    (fun t ht ↦ ?_) hb hΘ0 hΩ0 hfit hgap
  · exact ((BoxesGrowth.inRecovered_iff c S.P F _).1 (hboxes t ht)).2.2.2.2.2.2.2.2.1.2
  · exact HitsFromBoxes.acoef_top_le_box_of_inRecovered c S.P F pr.eta t _ hn hη hN hchiLo hsig
      hlo0 hhi (hboxes t (Ioo_subset_Icc_self ht))

/-- The ramp bound on the setup of stage `j` gives it on the readout: `Gam > 0` and
`tIn + 1/Gam ≤ tA` for layer `j + 1`. -/
private theorem readout_ramp_done_of_setup (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (j : ℕ)
    (hΓ : 0 < (Readout.stageSetup (protocolData W.CS P N1 k) j).inp.Gam)
    (h : (Readout.stageSetup (protocolData W.CS P N1 k) j).tin +
        ((Readout.stageSetup (protocolData W.CS P N1 k) j).inp.Gam)⁻¹ ≤
      (Readout.stageSetup (protocolData W.CS P N1 k) j).ta (protocolData W.CS P N1 k).pr
        (protocolData W.CS P N1 k).th) :
    0 < (readout W P N1 k).Gam P N1 k (j + 1) ∧
      (readout W P N1 k).tIn (j + 1) + ((readout W P N1 k).Gam P N1 k (j + 1))⁻¹ ≤
        (readout W P N1 k).tA (j + 1) := by
  rw [ReadoutDict.readout_Gam_succ, ReadoutNumbering.readout_tIn_setup W P N1 k (Nat.succ_pos j),
    ReadoutNumbering.readout_tA_setup W P N1 k (Nat.succ_pos j), Nat.succ_sub_one]
  exact ⟨hΓ, h⟩

/-- For a later stage of the box record with its conclusions, the readout has `Gam > 0` and
`tIn + 1/Gam ≤ tA` for layer `d.j + 1`, given the fitting conditions on the frozen constants. -/
theorem ramp_done_of_record (d : Leaves.LeafData) (hj : 1 ≤ d.j)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((Leaves.recordOf d).runData d.pd d.j))
    (hη : ∀ τ : ℝ, 0 ≤ d.pd.pr.eta τ ∧ d.pd.pr.eta τ ≤ 1)
    (hN : 0 < (Readout.stageSetup d.pd d.j).P.Nlay (Fin.last d.j))
    (hchiLo : 0 < d.cG.box.chiLoR)
    (hsig : ∀ k : Fin (d.j + 1), k.val + 1 ≤ d.j →
      0 < (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).sig k)
    (hus0 : 0 < (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0)
    (hac : ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
      0 < Readings.acoef d.pd.pr.eta (Readout.stageSetup d.pd d.j).P t
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j))
    (hb : ∀ t ∈ Ioo (Readout.stageSetup d.pd d.j).tin
        ((Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th),
      0 ≤ Readings.bcoef (Readout.stageSetup d.pd d.j).P
        ((Readout.stageSetup d.pd d.j).virtualGrowth d.pd.pr d.pd.th t) (Fin.last d.j))
    (hΘx0 : (Readout.stageSetup d.pd d.j).x0.Theta (Fin.last d.j) < 0)
    (hΩx0 : (Readout.stageSetup d.pd d.j).x0.Omega (Fin.last d.j) < 0)
    (hlo0 :
      0 ≤ d.cG.box.vthTopLoR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j))
    (hhi : d.cG.box.vthTopHiR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).s (Fin.last d.j) ≤
      Real.pi / 2)
    {κ : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 < (Readout.stageSetup d.pd d.j).inp.Gam)
    (hfit : GrowthAdequate.acoefHiBox d.cG.box (Readout.stageSetup d.pd d.j).P
        (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j) *
        (d.cG.box.rHiR * (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).ustar0) ≤
      κ * (Readout.stageSetup d.pd d.j).inp.Gam)
    (hgap : (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).seedAmp * Real.exp κ <
      (Readout.stageSetup d.pd d.j).inp.target) :
    0 < d.S.Gam d.P d.N1 d.k (d.j + 1) ∧
      d.S.tIn (d.j + 1) + (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ ≤ d.S.tA (d.j + 1) := by
  have hvG := Protocol.StageSetup.StageLeaves.virtualGrowth_self (pr := d.pd.pr) (th := d.pd.th)
    (S := Readout.stageSetup d.pd d.j)
  have hS0 : (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j).seedAmp =
      -(Readout.stageSetup d.pd d.j).x0.Theta (Fin.last d.j) := rfl
  refine readout_ramp_done_of_setup d.W d.P d.N1 d.k d.j hΓ ?_
  refine tin_add_inv_Gam_le_ta_of_boxes d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) hC d.cG.box
    (BoxesGrowth.Frozen.ofStage d.cG.cap d.pd d.j) (fun t ht ↦ ?_) hj hη hN hchiLo hsig
    (by rw [hS0]; linarith) hus0 hac hb (by rw [hvG, hS0, neg_neg]) (by rw [hvG]; exact hΩx0) hlo0
    hhi hκ hΓ hfit hgap
  have h := hC.growth_recovered t ⟨ht.1, ht.2.trans (ta_le_thor hC)⟩
  rw [← HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj]
  exact (Boxes.toRunData_recovered _ _).1 h

end RampDone
end StageAux
end Skeleton
end AffineCore
