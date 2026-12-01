/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.ClosureGlue
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The closure statement from its parts

`closure_of_parts` proves the closure statement `Closure` of Lemma S at stage `m ≥ 2` from the steer
windows at every kick, the blend facts on the previous layer (`BlendParent`), the end of the blend
(`blend_end_facts`), the model facts of the steer (`steer_model_facts`) and the time condition
`BootBJ`. The narrow steer band `bootBS_rec` follows from the steer windows.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ClosureOfParts

open Protocol StageAnalysis ClosureGlue

/-- On the blend `[tA m, tOne m]` of the family readout, the tilt and vorticity of the previous
layer are at most `kBlendPrev εs s` and `kBlendPrev εs σ`, and both vanish when `m = 2`. -/
@[expose] def BlendParent (W : StageWindows) (L : StageLetters) (P : DesignParams) (εs N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (lam : ℝ) : Prop :=
  ∀ t ∈ Icc ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tOne m),
    |(Protocol.familyReadout W P N1 k m lam).phi (m - 1) t| ≤
        L.kBlendPrev * εs * (Protocol.readout W P N1 k).sTilt P N1 k m ∧
      |(Protocol.familyReadout W P N1 k m lam).Omega (m - 1) t| ≤
        L.kBlendPrev * εs * (Protocol.readout W P N1 k).sigma (m - 1) ∧
      (m = 2 → (Protocol.familyReadout W P N1 k m lam).phi (m - 1) t = 0 ∧
        (Protocol.familyReadout W P N1 k m lam).Omega (m - 1) t = 0)

/-- The steer windows give the narrow steer band `bootBS_rec` up to `tB m`. -/
private theorem bootBS_rec_of_windows (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (lam : ℝ) (hwin : SteerWindows W L P εs N1 k m lam)
    (hchi : 0 ≤ L.kChi * εs) (hom : 0 ≤ L.kOmegaPrev * εs)
    (hσ : 0 < (Protocol.readout W P N1 k).sigma (m - 1)) :
    bootBS_rec L εs (Protocol.familyReadout W P N1 k m lam) m
      ((Protocol.readout W P N1 k).tB m) := by
  intro t ht
  obtain ⟨-, hrel, -, -, hOm⟩ := hwin t ht
  have hχ1 : 0 ≤ chiOne (Protocol.familyReadout W P N1 k m lam) m := norm_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · have := hrel.1
    change (1 - L.kChi * εs) * chiOne _ m ≤ chi _ m t at this
    nlinarith
  · have := hrel.2
    change chi _ m t ≤ (3 / 2 + L.kChi * εs) * chiOne _ m at this
    nlinarith
  · change -(2 * L.kOmegaPrev * εs) ≤ _ / (Protocol.readout W P N1 k).sigma (m - 1)
    rw [le_div_iff₀ hσ]
    nlinarith [hOm.1]

/-- Facts at the end of the blend of the family readout: positive amplitude at `tA` and the log gain
over the blend within `kBlendGain εs` of its target. -/
private theorem blend_end_facts (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (lam : ℝ) (hsmall : SmallEnough W L P ε εs) (hm : 2 ≤ m)
    (hHR : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m)
    (hbootTB : BootB W P ε N1 k (Protocol.familyReadout W P N1 k m lam) m
      ((Protocol.readout W P N1 k).tB m))
    (hblendR : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tOne m),
      |(Protocol.familyReadout W P N1 k m lam).phi (m - 1) t| ≤
          L.kBlendPrev * εs * (Protocol.readout W P N1 k).sTilt P N1 k m ∧
        |(Protocol.familyReadout W P N1 k m lam).Omega (m - 1) t| ≤
          L.kBlendPrev * εs * (Protocol.readout W P N1 k).sigma (m - 1))
    (hB : ∀ t'' : ℝ, BlendBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t'')
    (hGain : ∀ t'' : ℝ, BlendGain W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t'')
    (hJ : BootBJ W (Protocol.readout W P N1 k) m ((Protocol.readout W P N1 k).tB m))
    (hord : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tA m ∧
      (Protocol.readout W P N1 k).tA m ≤ (Protocol.readout W P N1 k).tOne m ∧
      (Protocol.readout W P N1 k).tOne m ≤ (Protocol.readout W P N1 k).tB m)
    (hspos : 0 ≤ (Protocol.readout W P N1 k).sTilt P N1 k m)
    (hσ : 0 < (Protocol.readout W P N1 k).sigma (m - 1)) :
    0 < (Protocol.familyReadout W P N1 k m lam).Pamp m ((Protocol.readout W P N1 k).tA m) ∧
    (Window.relTol (L.kBlendGain * εs)).Mem
      (Real.log ((Protocol.familyReadout W P N1 k m lam).Pamp m
            ((Protocol.readout W P N1 k).tOne m) /
        (Protocol.familyReadout W P N1 k m lam).Pamp m ((Protocol.readout W P N1 k).tA m))) := by
  set S := Protocol.readout W P N1 k
  set R := Protocol.familyReadout W P N1 k m lam
  have hboot : ∀ t'' : ℝ, t'' ≤ S.tB m → BootB W P ε N1 k R m t'' :=
    fun t'' h ↦ HypHTransport.bootB_mono hbootTB h
  have h1ord : S.tIn m ≤ S.tOne m := hord.1.trans hord.2.1
  have hJ' : ∀ t'' : ℝ, S.tIn m ≤ t'' → t'' ≤ S.tB m → BootBJ W R m t'' :=
    fun t'' h1 h2 ↦ bootB_J_mono W S m hJ h1 h2
  have hsub : ∀ t ∈ Icc (S.tA m) (S.tOne m),
      |R.phi (m - 1) t| ≤ blendScale W * S.sTilt P N1 k m ∧
        |R.Omega (m - 1) t| ≤ blendScale W * S.sigma (m - 1) := by
    intro t ht
    obtain ⟨hφ, hΩ⟩ := hblendR t ht
    have hstrict := hsmall.blend_strict
    exact ⟨hφ.trans (mul_le_mul_of_nonneg_right hstrict.le hspos),
      hΩ.trans (mul_le_mul_of_nonneg_right hstrict.le hσ.le)⟩
  have htrack := (hB (S.tOne m)).2.2.1 hm (hJ' _ h1ord hord.2.2) hHR (hboot _ hord.2.2) hord.2.1
    le_rfl (fun t ht ↦ hsub t ht)
  have hgain := hGain (S.tOne m) hm (hJ' _ h1ord hord.2.2) hHR (hboot _ hord.2.2) hord.2.1
    le_rfl (fun t ht ↦ hsub t ht) rfl
  obtain ⟨-, -, hΘA, -⟩ := htrack (S.tA m) ⟨le_rfl, hord.2.1⟩
  refine ⟨?_, hgain⟩
  change 0 < -R.Theta m (S.tA m)
  linarith

/-- Facts of the steer model for the family readout: the log gain of the stage within its windows
and `|Ω_m| σ_{m-1} ≤ cv (1 + kVsteer εs) N Pamp`. -/
private theorem steer_model_facts (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (lam t : ℝ) (hW : W.Valid) (hL : L.Valid)
    (hDom : L.Dominates W P) (hPW : P.Compatible W) (hεs : 0 < εs)
    (hsmall : SmallEnough W L P ε εs) (ml : ModelLinks W L P εs)
    (hhyp : SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t)
    (hmodel : SteerReductionModel W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t)
    (hsigns : SteerReductionSigns W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t)
    (ht1 : (Protocol.readout W P N1 k).tOne m ≤ t)
    (hGam : 0 < (Protocol.readout W P N1 k).Gam P N1 k m)
    (hσ : 0 < (Protocol.readout W P N1 k).sigma (m - 1)) (hN : 0 < N P N1 m)
    (hPA : 0 < (Protocol.familyReadout W P N1 k m lam).Pamp m ((Protocol.readout W P N1 k).tA m))
    (hgainB : (Window.relTol (L.kBlendGain * εs)).Mem
      (Real.log ((Protocol.familyReadout W P N1 k m lam).Pamp m
        ((Protocol.readout W P N1 k).tOne m) /
        (Protocol.familyReadout W P N1 k m lam).Pamp m ((Protocol.readout W P N1 k).tA m)))) :
    (Protocol.familyReadout W P N1 k m lam).Theta m t < 0 ∧
    0 < (Protocol.familyReadout W P N1 k m lam).Pamp m t ∧
    (1 - L.kGainAll * εs ≤
        Real.log ((Protocol.familyReadout W P N1 k m lam).Pamp m t /
          (Protocol.familyReadout W P N1 k m lam).Pamp m ((Protocol.readout W P N1 k).tA m)) ∧
      Real.log ((Protocol.familyReadout W P N1 k m lam).Pamp m t /
          (Protocol.familyReadout W P N1 k m lam).Pamp m ((Protocol.readout W P N1 k).tA m)) ≤
        1 + W.vbar + L.kGainAll * εs) ∧
    |(Protocol.familyReadout W P N1 k m lam).Omega m t| *
        (Protocol.readout W P N1 k).sigma (m - 1) ≤
      W.cv * (1 + L.kVsteer * εs) * N P N1 m *
        (Protocol.familyReadout W P N1 k m lam).Pamp m t := by
  set S := Protocol.readout W P N1 k
  set R := Protocol.familyReadout W P N1 k m lam
  have hRt1 : R.tOne m = S.tOne m := rfl
  have hRσ : R.sigma (m - 1) = S.sigma (m - 1) := rfl
  have hRGam : R.Gam P N1 k m = S.Gam P N1 k m := rfl
  obtain ⟨hΘ, hP, hslope, -⟩ := hsigns hhyp t ⟨by rw [hRt1]; exact ht1, le_rfl⟩
  obtain ⟨-, hPt1, -, -⟩ := hsigns hhyp (R.tOne m) ⟨le_rfl, by rw [hRt1]; exact ht1⟩
  have hM : (steerSystemOf P N1 k R m lam t).ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam
      ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) := hmodel hhyp
  have hδpos : 0 < (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs :=
    mul_pos (by linarith [hL.kRed_pos, hL.kChi1_pos, hL.kW0_pos, hL.kV0_pos]) hεs
  have hτend : (steerSystemOf P N1 k R m lam t).tauEnd = S.Gam P N1 k m * (t - S.tOne m) := rfl
  have hτ0 : 0 ≤ (steerSystemOf P N1 k R m lam t).tauEnd := by nlinarith
  have hτmem : (steerSystemOf P N1 k R m lam t).tauEnd ∈
      Icc 0 (steerSystemOf P N1 k R m lam t).tauEnd := ⟨hτ0, le_rfl⟩
  have hlogEnd : (steerSystemOf P N1 k R m lam t).logP (steerSystemOf P N1 k R m lam t).tauEnd =
      Real.log (R.Pamp m t) :=
    SteerClosedFacts.steerSystemOf_logP_tauEnd lam t (by rw [hRGam]; exact hGam.ne')
  have hlog0 : (steerSystemOf P N1 k R m lam t).logP 0 = Real.log (R.Pamp m (S.tOne m)) :=
    SteerClosedFacts.steerSystemOf_logP_zero P N1 k R m lam t
  have hvEnd : (steerSystemOf P N1 k R m lam t).v (steerSystemOf P N1 k R m lam t).tauEnd =
      vsh P N1 R m t := by
    change vsh P N1 R m (steerTime P N1 k R m (steerSystemOf P N1 k R m lam t).tauEnd) = _
    rw [hτend, ← hRGam, ← hRt1,
      SteerClosedFacts.steerTime_of P N1 k R m (by rw [hRGam]; exact hGam.ne')]
  obtain ⟨-, _, -, -, -, -, -, -, -, -, -, hchi1, -, -, _, -, -, -, -, -⟩ := hhyp
  have hχ1lo : 1 - L.kChi1 * εs ≤ chiOne R m := hchi1.1
  have hχ1hi : chiOne R m ≤ 1 + L.kChi1 * εs := hchi1.2
  have hχ1pos : 0 < chiOne R m := by linarith [hsmall.halfChi1]
  refine ⟨hΘ, hP, ?_, ?_⟩
  · obtain ⟨K, δ₀, _, _, hrow, -, hdomAll, -, hBδ⟩ := ml.landingGain
    obtain ⟨hlo, hhi⟩ := (hrow _ hδpos hBδ _ hM).1 _ hτmem
    rw [hlogEnd, hlog0] at hlo hhi
    have hsplit : Real.log (R.Pamp m t / R.Pamp m (S.tA m)) =
        (Real.log (R.Pamp m t) - Real.log (R.Pamp m (S.tOne m))) +
          Real.log (R.Pamp m (S.tOne m) / R.Pamp m (S.tA m)) := by
      rw [Real.log_div hP.ne' hPA.ne',
          Real.log_div (x := R.Pamp m (S.tOne m)) hPt1.ne' hPA.ne']; ring
    rw [hsplit]
    obtain ⟨hg1, hg2⟩ := hgainB
    change 1 - L.kBlendGain * εs ≤ _ at hg1
    change _ ≤ 1 + L.kBlendGain * εs at hg2
    have hdom' : K * ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs) + L.kBlendGain * εs ≤
        L.kGainAll * εs := by
      have := mul_le_mul_of_nonneg_right hdomAll hεs.le
      nlinarith
    constructor <;> linarith
  · have hcv : max W.vbar (P.cLam - 1 / 2) < W.cv := hPW.cv_gt
    have hcv0 : 0 < W.cv :=
      lt_of_le_of_lt (le_trans (by linarith [hW.vbar_gt]) (le_max_left _ _)) hcv
    have hvlt : |vsh P N1 R m t| < W.cv := by
      rcases le_or_gt ((steerSystemOf P N1 k R m lam t).tauEnd) 1 with hτ1 | hτ1
      · have hsl : 0 < R.slope m t := hslope (by rw [hRGam, hRt1]; rw [hτend] at hτ1; exact hτ1)
        have hvpos : 0 < vsh P N1 R m t := by
          unfold vsh; rw [hRσ]
          exact div_pos (mul_pos hσ hsl) (mul_pos hN hχ1pos)
        obtain ⟨δ₀, _, hrow7, hBδ7⟩ := ml.C7
        have h7 := (hrow7 _ hδpos hBδ7 _ hM).2 _ hτmem hτ1
        rw [hvEnd] at h7
        rw [abs_of_pos hvpos]
        exact lt_of_le_of_lt (h7.trans (le_max_left _ _)) hcv
      · obtain ⟨K13, δ₀, -, _, hrow13, -, -, -, hBδ13⟩ := ml.C13
        have h13 := (hrow13 _ hδpos hBδ13 _ hM).2.2 _ ⟨hτ1.le, le_rfl⟩
        rw [hvEnd] at h13
        exact h13.2.2
    have hΘP : R.Theta m t = -R.Pamp m t := by simp [SkeletonReadout.Pamp]
    have hvId : vsh P N1 R m t * (N P N1 m * chiOne R m * R.Pamp m t) =
        -(R.Omega m t * S.sigma (m - 1)) := by
      unfold vsh SkeletonReadout.slope
      rw [hRσ, hΘP]
      field_simp
    have hNχP : 0 < N P N1 m * chiOne R m * R.Pamp m t := by positivity
    have habs : |R.Omega m t| * S.sigma (m - 1) =
        |vsh P N1 R m t| * (N P N1 m * chiOne R m * R.Pamp m t) := by
      have h1 : |R.Omega m t| * S.sigma (m - 1) = |-(R.Omega m t * S.sigma (m - 1))| := by
        rw [abs_neg, abs_mul, abs_of_pos hσ]
      rw [h1, ← hvId, abs_mul, abs_of_pos hNχP]
    rw [habs]
    have hε0 : 0 ≤ εs := hεs.le
    have hNP : 0 ≤ N P N1 m * R.Pamp m t := by positivity
    calc |vsh P N1 R m t| * (N P N1 m * chiOne R m * R.Pamp m t)
        ≤ W.cv * (N P N1 m * chiOne R m * R.Pamp m t) :=
          mul_le_mul_of_nonneg_right hvlt.le hNχP.le
      _ = W.cv * chiOne R m * (N P N1 m * R.Pamp m t) := by ring
      _ ≤ W.cv * (1 + L.kVsteer * εs) * (N P N1 m * R.Pamp m t) := by
          apply mul_le_mul_of_nonneg_right _ hNP
          apply mul_le_mul_of_nonneg_left _ hcv0.le
          have := mul_le_mul_of_nonneg_right hDom.kChi1_le_kVsteer hε0
          linarith
      _ = W.cv * (1 + L.kVsteer * εs) * N P N1 m * R.Pamp m t := by ring

/-- The closure statement `closure` at stage `m ≥ 2` from its parts: the steer windows at every
kick, the blend and steer facts and `BootBJ` at `tB m`. -/
theorem closure_of_parts (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (hm : 2 ≤ m) (hW : W.Valid) (hL : L.Valid)
    (hDom : L.Dominates W P)
    (hP : P.Admissible) (hPW : P.Compatible W) (hεle : ε ≤ min (min (1 / 4) P.sStar) W.Ctl)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs) (ml : ModelLinks W L P εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m)
    (hB : ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m), ∀ t' : ℝ,
      BlendBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t')
    (hGain : ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m), ∀ t' : ℝ,
      BlendGain W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t')
    (hZ : ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m),
      ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne m) ((Protocol.readout W P N1 k).tB m),
        ((Protocol.familyReadout W P N1 k m lam).zeta m t) 0 =
          (Protocol.familyReadout W P N1 k m lam).ZsteerAt P N1 k m lam t)
    (h13 : ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m), ∀ t' : ℝ,
      OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t')
    (h14 : ∀ lam t' : ℝ,
      SteerReduction W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t')
    (hmodel : ∀ lam t' : ℝ,
      SteerReductionModel W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t')
    (hsigns : ∀ lam t' : ℝ,
      SteerReductionSigns W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t')
    (hbootB : ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m),
      BootB W P ε N1 k (Protocol.familyReadout W P N1 k m lam) m
        ((Protocol.readout W P N1 k).tB m))
    (hblend : ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m),
      BlendParent W L P εs N1 k m lam)
    (hsteer : ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m),
      SteerWindows W L P εs N1 k m lam)
    (hJ : BootBJ W (Protocol.readout W P N1 k) m ((Protocol.readout W P N1 k).tB m)) :
    Closure W L P ε εs N1 k m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  set S := Protocol.readout W P N1 k
  intro lam hlam
  set R := Protocol.familyReadout W P N1 k (n + 2) lam
  obtain ⟨hσ, hGam, hs, _, _, hord1, hord2, hord3, hord4⟩ :=
    ClosureGlue.stage_kit W L P ε εs N1 k n hsmall hsched hH
  have hlt : S.tIn (n + 2) < S.tB (n + 2) := lt_of_le_of_lt (hord1.trans hord2) (hord3.trans hord4)
  have hord : S.tIn (n + 2) ≤ S.tA (n + 2) ∧ S.tA (n + 2) ≤ S.tOne (n + 2) ∧
      S.tOne (n + 2) ≤ S.tB (n + 2) := ⟨hord1, hord2, (hord3.trans hord4).le⟩
  have hσ' : 0 < S.sigma (n + 2 - 1) := hσ
  have hε4 : ε ≤ 1 / 4 := le_trans hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hN : 0 < N P N1 (n + 2) := by
    have hclk0 : SchedClockLaw W P N1 S.sigma (1 - 1) :=
      ⟨hH.1.sigma_zero, fun j hj hj0 ↦ absurd hj0 (by omega)⟩
    have hN1 : 1 < N1 := sched_S15.one_lt_N (ScheduleFacts.S15 hsched hclk0) le_rfl le_rfl
    have h0 : 1 ≤ P.N0 := ScheduleAux.one_le_N0 P hP.one_le_A0
    exact lt_of_lt_of_le one_pos (ScheduleAux.one_le_N P N1 h0 hN1.le (n + 2))
  have hHR : hypH W L P ε εs N1 k R (n + 2) :=
    HypHTransport.hypH_familyReadout_of_readout_of_lt W L P ε εs N1 k lam hlt hH
  have hbootTB := hbootB lam hlam
  have hblendR : ∀ t ∈ Icc (S.tA (n + 2)) (S.tOne (n + 2)),
      |R.phi (n + 2 - 1) t| ≤ L.kBlendPrev * εs * S.sTilt P N1 k (n + 2) ∧
        |R.Omega (n + 2 - 1) t| ≤ L.kBlendPrev * εs * S.sigma (n + 2 - 1) :=
    fun t ht ↦ ⟨(hblend lam hlam t ht).1, (hblend lam hlam t ht).2.1⟩
  have hwin := hsteer lam hlam
  have hBS : bootBS P R (n + 2) (S.tB (n + 2)) :=
    bootBS_of_windows W L P εs N1 k (n + 2) lam hwin hsmall.half_chi.le
      ((hsmall.omPrev_eps.trans hε4).trans (by norm_num)) hσ'
  have hBSrec : bootBS_rec L εs R (n + 2) (S.tB (n + 2)) :=
    bootBS_rec_of_windows W L P εs N1 k (n + 2) lam hwin
      (mul_nonneg hL.kChi_pos.le hεs.le) (mul_nonneg hL.kOmegaPrev_pos.le hεs.le) hσ'
  obtain ⟨hPA, hgainB⟩ := blend_end_facts W L P ε εs N1 k (n + 2) lam hsmall (by omega) hHR hbootTB
    hblendR (hB lam hlam) (hGain lam hlam) hJ hord hs.1.le hσ'
  refine ⟨hbootTB, hblend lam hlam, fun t ht ↦ ?_⟩
  have hhyp : SteerReductionHyp W L P ε εs N1 k R (n + 2) lam t :=
    steerReductionHyp_of_inputs W L P ε εs N1 k (n + 2) lam t hlam hsmall (by omega) hHR
      hbootTB hblendR
      hBS (hB lam hlam) (fun s hs ↦ hZ lam hlam s ⟨hs.1, hs.2.trans ht.2⟩) (h13 lam hlam) hJ hord
      hs.1.le hσ' ⟨ht.1, ht.2⟩
  obtain ⟨hΘ, hPt, hgain, hOm⟩ := steer_model_facts W L P ε εs N1 k (n + 2) lam t hW hL hDom hPW hεs
    hsmall ml hhyp (hmodel lam t) (hsigns lam t) ht.1 hGam hσ' hN hPA hgainB
  have hBSrec' : bootBS_rec L εs R (n + 2) t := fun s hs ↦ hBSrec s ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨-, -, -, hφprev, -, -, -⟩ := (h14 lam t).1 hhyp hBSrec' t ⟨ht.1, le_rfl⟩
  obtain ⟨c1, c2, c3, c5, c8⟩ := hwin t ht
  refine ⟨c1, c2, c3, ?_, c5, hΘ, hPt, hPA, hgain, c8, hOm⟩
  have : (P.cLam * P.H2 + 1) * (1 + L.kPhiSteer * εs) * R.varpi P N1 k (n + 2) =
      (P.cLam * P.H2 * (1 + L.kPhiSteer * εs) + 1 + L.kPhiSteer * εs) * S.varpi P N1 k (n + 2) := by
    have hv : R.varpi P N1 k (n + 2) = S.varpi P N1 k (n + 2) := rfl
    rw [hv]; ring
  rw [← this]
  exact hφprev

end ClosureOfParts
end StageAux
end Skeleton
end AffineCore
