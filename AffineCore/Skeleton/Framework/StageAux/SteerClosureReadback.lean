/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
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
# Reading the recovered steer boxes on the readout

We translate the recovered steer boxes of stage `n + 1` into windows on the family readout of layer
`n + 2` during its steer `[tOne, tB]`. `steer_closure_windows_of_recovered` gives the windows in
terms of the box constants: the length of the top covector and its ratio to the value at `tOne`, the
top and previous tilts, the tilt gap `vartheta` and the vorticity of the previous layer.
`steer_closure_windows_ofLetters` evaluates them for the constants `SteerBoxConsts.ofLetters`. The
other lemmas match the readout quantities `sTilt`, `varpi`, `sigma` and `vartheta` with their
protocol counterparts.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SteerClosureReadback

open Protocol Protocol.StageSetup BoxesGeneric StageAnalysis

/-- A state in the recovered steer boxes has each listed observable within its recovered band. -/
theorem recovered_bounds_of_mem {c : SteerBoxConsts} {pd : ProtocolData} {j : ℕ}
    {x : StageState (j + 1)} (h : (steerBoxes c pd j).InRecovered x) {b : Boxes.BoxSpec j}
    (hb : b ∈ steerList c pd j) : b.lo' ≤ b.f x ∧ b.f x ≤ b.hi' :=
  ((Boxes.ofList_inRecovered _ _ _).1 h).2 b hb

/-- The scheduled tilt of readout layer `n + 2` is the tilt scale of stage `n + 1`. -/
private theorem readout_sTilt_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) :
    (Protocol.readout W P N1 k).sTilt P N1 k (n + 2) =
      tiltScaleAt (Protocol.protocolData W.CS P N1 k) (n + 1) := by
  rw [ReadoutDict.readout_sTilt_succ]
  rfl

/-- The readout `varpi` of layer `n + 2` is `varpiAt` of stage `n + 1`. -/
private theorem readout_varpi_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) :
    (Protocol.readout W P N1 k).varpi P N1 k (n + 2) =
      varpiAt (Protocol.protocolData W.CS P N1 k) (n + 1) :=
  ReadoutDict.readout_varpi_succ W P N1 k (J := n + 1) (by omega)

/-- The readout clock `sigma (n + 1)` is `sigAt` of stage `n`. -/
theorem readout_sigma_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    (Protocol.readout W P N1 k).sigma (n + 1) = sigAt (Protocol.protocolData W.CS P N1 k) n :=
  Bridge.readout_sigma_succ W P N1 k n

/-- On the stage window `[tIn, tB]`, the tilt gap of the top layer `n + 2` in the family readout is
the tilt gap `varthetaIdx` of the top layer of the stage state. -/
private theorem familyReadout_vartheta_top_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (l : ℝ) {n : ℕ} {t : ℝ}
    (hw : Readout.tIn (Protocol.protocolData W.CS P N1 k) (n + 1) ≤ t ∧
      t ≤ Readout.tB (Protocol.protocolData W.CS P N1 k) (n + 1)) :
    (Protocol.familyReadout W P N1 k (n + 2) l).vartheta (n + 2) t =
      varthetaIdx (setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).P
        ((setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t)
        (Fin.last (n + 1)) := by
  set pd := Protocol.protocolData W.CS P N1 k
  have hφ1 := Bridge.familyReadout_phi_eq W P N1 k l hw ⟨n + 1, by omega⟩
  have hφ0 := Bridge.familyReadout_phi_eq W P N1 k l hw ⟨n, by omega⟩
  have e1 : (Protocol.familyReadout W P N1 k (n + 2) l).phi (n + 1 + 1) t =
      tiltIdx (setupAt pd (n + 1)).P ((setupAt pd (n + 1)).family pd.pr pd.th l t)
        ⟨n + 1, by omega⟩ := hφ1
  have e0 : (Protocol.familyReadout W P N1 k (n + 2) l).phi (n + 1) t =
      tiltIdx (setupAt pd (n + 1)).P ((setupAt pd (n + 1)).family pd.pr pd.th l t)
        ⟨n, by omega⟩ := hφ0
  unfold varthetaIdx
  rw [dite_eq_right (show (Fin.last (n + 1)).val ≠ 0 from Nat.succ_ne_zero n),
      Bridge.vartheta_succ_succ, e1, e0]
  rfl

/-- If every member state of the family stays in the recovered steer boxes on `[t1, tb]` and starts
the steer at the pre-steer state, then on the readout steer window `[tOne, tB]` of layer `n + 2`:
the top length lies in `[lenLoR, lenHiR]` and within `[chiRatLoR, chiRatHiR]` times its value at
`tOne`, the top tilt is at most `phiTopVarpiR ϖ + phiTopSR s`, the previous tilt at most
`phiPrevR ϖ`, the gap lies in `[vthTopLoR s, vthTopHiR s]` and the previous vorticity in
`[omPrevLoR σ, omPrevHiR σ]`. -/
private theorem steer_closure_windows_of_recovered (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (c : SteerBoxConsts) (n : ℕ) (l : ℝ)
    (hrec : ∀ t ∈ Icc ((setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (steerBoxes c (Protocol.protocolData W.CS P N1 k) (n + 1)).InRecovered
        ((setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t))
    (hpre : (setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l
        ((setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
      (setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).preSteer
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
    (hχ1 : 0 < steerChi1 (Protocol.protocolData W.CS P N1 k) (n + 1))
    (ht1 : (setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).tin ≤
      (setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne (n + 2)) ((Protocol.readout W P N1 k).tB (n + 2)),
      (c.lenLoR ≤ ‖(Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2) t‖ ∧
        ‖(Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2) t‖ ≤ c.lenHiR) ∧
      (c.chiRatLoR * ‖(Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2)
        ((Protocol.readout W P N1 k).tOne (n + 2))‖ ≤
          ‖(Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2) t‖ ∧
        ‖(Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2) t‖ ≤
          c.chiRatHiR * ‖(Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2)
            ((Protocol.readout W P N1 k).tOne (n + 2))‖) ∧
      |(Protocol.familyReadout W P N1 k (n + 2) l).phi (n + 2) t| ≤
        c.phiTopVarpiR * (Protocol.readout W P N1 k).varpi P N1 k (n + 2) +
          c.phiTopSR * (Protocol.readout W P N1 k).sTilt P N1 k (n + 2) ∧
      |(Protocol.familyReadout W P N1 k (n + 2) l).phi (n + 1) t| ≤
        c.phiPrevR * (Protocol.readout W P N1 k).varpi P N1 k (n + 2) ∧
      (c.vthTopLoR * (Protocol.readout W P N1 k).sTilt P N1 k (n + 2) ≤
          (Protocol.familyReadout W P N1 k (n + 2) l).vartheta (n + 2) t ∧
        (Protocol.familyReadout W P N1 k (n + 2) l).vartheta (n + 2) t ≤
          c.vthTopHiR * (Protocol.readout W P N1 k).sTilt P N1 k (n + 2)) ∧
      (c.omPrevLoR * (Protocol.readout W P N1 k).sigma (n + 1) ≤
          (Protocol.familyReadout W P N1 k (n + 2) l).Omega (n + 1) t ∧
        (Protocol.familyReadout W P N1 k (n + 2) l).Omega (n + 1) t ≤
          c.omPrevHiR * (Protocol.readout W P N1 k).sigma (n + 1)) := by
  set pd := Protocol.protocolData W.CS P N1 k
  set R := Protocol.familyReadout W P N1 k (n + 2) l
  intro t ht
  have htOne : (Protocol.readout W P N1 k).tOne (n + 2) = (setupAt pd (n + 1)).t1 pd.pr pd.th := by
    rw [Bridge.readout_tOne_succ]; exact (Bridge.stage_times_eq pd (n + 1)).2.2.1
  have htB : (Protocol.readout W P N1 k).tB (n + 2) = (setupAt pd (n + 1)).tb pd.pr pd.th := by
    rw [Bridge.readout_tB_succ]; exact (Bridge.stage_times_eq pd (n + 1)).2.2.2.1
  have htIn : Readout.tIn pd (n + 1) = (setupAt pd (n + 1)).tin :=
    (Bridge.stage_times_eq pd (n + 1)).1
  have ht' : t ∈ Icc ((setupAt pd (n + 1)).t1 pd.pr pd.th)
      ((setupAt pd (n + 1)).tb pd.pr pd.th) := by
    rw [← htOne, ← htB]; exact ht
  have hw : Readout.tIn pd (n + 1) ≤ t ∧ t ≤ Readout.tB pd (n + 1) := by
    refine ⟨?_, ?_⟩
    · rw [htIn]; exact ht1.trans ht'.1
    · rw [← Bridge.readout_tB_succ W P N1 k (n + 1)]; exact ht.2
  have hw1 : Readout.tIn pd (n + 1) ≤ (setupAt pd (n + 1)).t1 pd.pr pd.th ∧
      (setupAt pd (n + 1)).t1 pd.pr pd.th ≤ Readout.tB pd (n + 1) := by
    refine ⟨by rw [htIn]; exact ht1, ?_⟩
    rw [← Bridge.readout_tB_succ W P N1 k (n + 1), htB]; exact ht'.1.trans ht'.2
  have hx := hrec t ht'
  set x := (setupAt pd (n + 1)).family pd.pr pd.th l t
  obtain ⟨hlenLo, hlenHi⟩ := recovered_bounds_of_mem hx (spec_zetaLenTopS_mem c pd (n + 1))
  obtain ⟨hratLo, hratHi⟩ := recovered_bounds_of_mem hx (spec_chiRatio_mem c pd (n + 1))
  obtain ⟨hφTlo, hφThi⟩ := recovered_bounds_of_mem hx (spec_phiTopS_mem c pd (n + 1))
  obtain ⟨hφPlo, hφPhi⟩ := recovered_bounds_of_mem hx (spec_phiPrevS_mem c pd (n + 1))
  obtain ⟨hϑlo, hϑhi⟩ := recovered_bounds_of_mem hx (spec_varthetaTopS_mem c pd (n + 1))
  obtain ⟨hΩlo, hΩhi⟩ := recovered_bounds_of_mem hx (spec_OmegaPrevS_mem c pd (n + 1))
  have ezeta : R.zeta (n + 2) t = Readings.zeta (setupAt pd (n + 1)).P x (Fin.last (n + 1)) := by
    have h := Bridge.familyReadout_zeta_eq W P N1 k l hw (Fin.last (n + 1))
    rw [Fin.val_last] at h
    exact h
  have ezeta1 : R.zeta (n + 2) ((Protocol.readout W P N1 k).tOne (n + 2)) =
      Readings.zeta (setupAt pd (n + 1)).P ((setupAt pd (n + 1)).preSteer pd.pr pd.th
        ((setupAt pd (n + 1)).t1 pd.pr pd.th)) (Fin.last (n + 1)) := by
    rw [htOne, ← hpre]
    have h := Bridge.familyReadout_zeta_eq W P N1 k l hw1 (Fin.last (n + 1))
    rw [Fin.val_last] at h
    exact h
  have eχ1 : ‖R.zeta (n + 2) ((Protocol.readout W P N1 k).tOne (n + 2))‖ =
      steerChi1 pd (n + 1) := by
    rw [ezeta1]; rfl
  have ephiT : R.phi (n + 2) t = tiltIdx (setupAt pd (n + 1)).P x (Fin.last (n + 1)) := by
    have h := Bridge.familyReadout_phi_eq W P N1 k l hw (Fin.last (n + 1))
    rw [Fin.val_last] at h
    exact h
  have ephiP : R.phi (n + 1) t = tiltIdx (setupAt pd (n + 1)).P x (prevIdx (n + 1)) :=
    Bridge.familyReadout_phi_eq W P N1 k l hw ⟨n, by omega⟩
  have evth : R.vartheta (n + 2) t = varthetaIdx (setupAt pd (n + 1)).P x (Fin.last (n + 1)) :=
    familyReadout_vartheta_top_eq W P N1 k l hw
  have eOm : R.Omega (n + 1) t = x.Omega (prevIdx (n + 1)) :=
    Bridge.familyReadout_Omega_eq W P N1 k l hw ⟨n, by omega⟩
  have es : (Protocol.readout W P N1 k).sTilt P N1 k (n + 2) = tiltScaleAt pd (n + 1) :=
    readout_sTilt_eq W P N1 k n
  have eϖ : (Protocol.readout W P N1 k).varpi P N1 k (n + 2) = varpiAt pd (n + 1) :=
    readout_varpi_eq W P N1 k n
  have eσ : (Protocol.readout W P N1 k).sigma (n + 1) = sigAt pd (n + 1 - 1) := by
    rw [show n + 1 - 1 = n from rfl]; exact readout_sigma_eq W P N1 k n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ezeta]; exact ⟨hlenLo, hlenHi⟩
  · rw [eχ1, ezeta]
    change c.chiRatLoR ≤ ‖Readings.zeta (setupAt pd (n + 1)).P x (Fin.last (n + 1))‖ /
        steerChi1 pd (n + 1) at hratLo
    change ‖Readings.zeta (setupAt pd (n + 1)).P x (Fin.last (n + 1))‖ / steerChi1 pd (n + 1) ≤
        c.chiRatHiR at hratHi
    rw [le_div_iff₀ hχ1] at hratLo
    rw [div_le_iff₀ hχ1] at hratHi
    exact ⟨hratLo, hratHi⟩
  · rw [ephiT, eϖ, es]
    change -(c.phiTopVarpiR * varpiAt pd (n + 1) + c.phiTopSR * tiltScaleAt pd (n + 1)) ≤ _ at hφTlo
    change _ ≤ c.phiTopVarpiR * varpiAt pd (n + 1) + c.phiTopSR * tiltScaleAt pd (n + 1) at hφThi
    exact abs_le.2 ⟨hφTlo, hφThi⟩
  · rw [ephiP, eϖ]
    change -(c.phiPrevR * varpiAt pd (n + 1)) ≤ _ at hφPlo
    change _ ≤ c.phiPrevR * varpiAt pd (n + 1) at hφPhi
    exact abs_le.2 ⟨hφPlo, hφPhi⟩
  · rw [evth, es]; exact ⟨hϑlo, hϑhi⟩
  · rw [eOm, eσ]; exact ⟨hΩlo, hΩhi⟩

/-- The windows of `steer_closure_windows_of_recovered` for the constants `ofLetters`: top length in
`[1 - 3 kChi εs, 3/2 + 4 kChi εs]`, length ratio in `[1 - kChi εs, 3/2 + kChi εs]`, top tilt at most
`cLam H2 (1 + kPhiSteer εs) ϖ`, previous tilt at most `(Cphi + Cvth) ϖ`, positive gap in
`[(2/3 - kVarthetaFloor εs) s, (1 + kVarthetaHi εs) s]` and previous vorticity in
`[-kOmegaPrev εs σ, (1 + cLam + kOmegaPrev εs) σ]`. -/
theorem steer_closure_windows_ofLetters (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (l : ℝ)
    (hrec : ∀ t ∈ Icc ((setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
      ((setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th),
      (steerBoxes (SteerBoxConsts.ofLetters W L P ε εs)
        (Protocol.protocolData W.CS P N1 k) (n + 1)).InRecovered
        ((setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).family
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l t))
    (hpre : (setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).family
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th l
        ((setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th) =
      (setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).preSteer
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
        ((setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
          (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th))
    (hχ1 : 0 < steerChi1 (Protocol.protocolData W.CS P N1 k) (n + 1))
    (ht1 : (setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).tin ≤
      (setupAt (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th)
    (hspos : 0 < (2 / 3 - L.kVarthetaFloor * εs) *
      (Protocol.readout W P N1 k).sTilt P N1 k (n + 2)) :
    ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne (n + 2)) ((Protocol.readout W P N1 k).tB (n + 2)),
      (1 - 3 * (L.kChi * εs) ≤ ‖(Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2) t‖ ∧
        ‖(Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2) t‖ ≤ 3 / 2 + 4 * (L.kChi * εs)) ∧
      ((1 - L.kChi * εs) * ‖(Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2)
        ((Protocol.readout W P N1 k).tOne (n + 2))‖ ≤
          ‖(Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2) t‖ ∧
        ‖(Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2) t‖ ≤
          (3 / 2 + L.kChi * εs) * ‖(Protocol.familyReadout W P N1 k (n + 2) l).zeta (n + 2)
            ((Protocol.readout W P N1 k).tOne (n + 2))‖) ∧
      |(Protocol.familyReadout W P N1 k (n + 2) l).phi (n + 2) t| ≤
        P.cLam * P.H2 * (1 + L.kPhiSteer * εs) * (Protocol.readout W P N1 k).varpi P N1 k (n + 2) ∧
      |(Protocol.familyReadout W P N1 k (n + 2) l).phi (n + 2 - 1) t| ≤
        (W.Cphi + W.Cvth) * (Protocol.readout W P N1 k).varpi P N1 k (n + 2) ∧
      (0 < (Protocol.familyReadout W P N1 k (n + 2) l).vartheta (n + 2) t ∧
        (2 / 3 - L.kVarthetaFloor * εs) * (Protocol.readout W P N1 k).sTilt P N1 k (n + 2) ≤
          (Protocol.familyReadout W P N1 k (n + 2) l).vartheta (n + 2) t ∧
        (Protocol.familyReadout W P N1 k (n + 2) l).vartheta (n + 2) t ≤
          (1 + L.kVarthetaHi * εs) * (Protocol.readout W P N1 k).sTilt P N1 k (n + 2)) ∧
      (-(L.kOmegaPrev * εs) * (Protocol.readout W P N1 k).sigma (n + 2 - 1) ≤
          (Protocol.familyReadout W P N1 k (n + 2) l).Omega (n + 2 - 1) t ∧
        (Protocol.familyReadout W P N1 k (n + 2) l).Omega (n + 2 - 1) t ≤
          (1 + P.cLam + L.kOmegaPrev * εs) * (Protocol.readout W P N1 k).sigma (n + 2 - 1)) := by
  intro t ht
  obtain ⟨hlen, hrat, hφT, hφP, hϑ, hΩ⟩ :=
    steer_closure_windows_of_recovered W P N1 k (SteerBoxConsts.ofLetters W L P ε εs) n l hrec
      hpre hχ1 ht1 t ht
  rw [show n + 2 - 1 = n + 1 from rfl]
  refine ⟨hlen, hrat, ?_, hφP, ⟨hspos.trans_le hϑ.1, hϑ⟩, hΩ⟩
  have h0 : (SteerBoxConsts.ofLetters W L P ε εs).phiTopSR = 0 := rfl
  rw [h0, zero_mul, add_zero] at hφT
  exact hφT

end SteerClosureReadback
end StageAux
end Skeleton
end AffineCore
