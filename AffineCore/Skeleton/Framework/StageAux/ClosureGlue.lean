/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
public import AffineCore.Skeleton.Framework.StageAux.SteerClosedFacts
import AffineCore.Skeleton.Framework.StageAux.SelectedSteer
import AffineCore.Skeleton.Framework.StageAux.HypHTransport
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
# Glue for the closure of a stage

Pieces of the closure argument of Lemma S at a stage `m` that are not tied to one box. The bootstrap
statements are monotone in their end time (`bootBS_mono`, `bootB_J_mono`).
`SteerWindows` collects the windows of the steer for a family readout, and they give the steer
bootstrap `bootBS` (`bootBS_of_windows`). `SteerReductionInputs` bundles the inputs of the
hypothesis `SteerReductionHyp` of Lemma 4.14 on the family readouts. The `stage_kit` lemmas read
the stage structure (times, rates, horizon) off the clock law, and `controls_of_head_family` and
`bootB_J_tB_family` give the growth control and the time bound `BootBJ` at the selected kick.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.ClosureGlue

open AffineCore.StageAnalysis

/-- The steer bootstrap `bootBS` up to `t₂` implies it up to every `t₁ ≤ t₂`. -/
private theorem bootBS_mono (P : DesignParams) (S : SkeletonReadout) (m : ℕ) {t₁ t₂ : ℝ}
    (h : bootBS P S m t₂) (h12 : t₁ ≤ t₂) : bootBS P S m t₁ :=
  fun t ht ↦ h t ⟨ht.1, ht.2.trans h12⟩

/-- The time condition `BootBJ` at `t₂` implies it at every `t₁ ∈ [tIn m, t₂]`. -/
theorem bootB_J_mono (W : StageWindows) (S : SkeletonReadout) (m : ℕ) {t₁ t₂ : ℝ}
    (h : BootBJ W S m t₂) (h1 : S.tIn m ≤ t₁) (h12 : t₁ ≤ t₂) : BootBJ W S m t₁ :=
  ⟨h1, h12.trans h.2.1, by linarith [h.2.2]⟩

/-- The hypotheses of Lemma 4.14 at `t'` follow from the boot, blend, steer and Lemma 4.13 facts
of the stage. -/
theorem steerReductionHyp_of_inputs (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (lam t' : ℝ)
    (hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m))
    (hsmall : SmallEnough W L P ε εs) (hm : 2 ≤ m)
    (hHR : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m)
    (hbootTB : BootB W P ε N1 k (Protocol.familyReadout W P N1 k m lam) m
      ((Protocol.readout W P N1 k).tB m))
    (hblendR : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tA m) ((Protocol.readout W P N1 k).tOne m),
      |(Protocol.familyReadout W P N1 k m lam).phi (m - 1) t| ≤
          L.kBlendPrev * εs * (Protocol.readout W P N1 k).sTilt P N1 k m ∧
        |(Protocol.familyReadout W P N1 k m lam).Omega (m - 1) t| ≤
          L.kBlendPrev * εs * (Protocol.readout W P N1 k).sigma (m - 1))
    (hBS : bootBS P (Protocol.familyReadout W P N1 k m lam) m ((Protocol.readout W P N1 k).tB m))
    (hB : ∀ t'' : ℝ, BlendBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t'')
    (hZ : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne m) t',
      ((Protocol.familyReadout W P N1 k m lam).zeta m t) 0 =
        (Protocol.familyReadout W P N1 k m lam).ZsteerAt P N1 k m lam t)
    (h13 : ∀ t'' : ℝ, OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t'')
    (hJ : BootBJ W (Protocol.readout W P N1 k) m ((Protocol.readout W P N1 k).tB m))
    (hord : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tA m ∧
      (Protocol.readout W P N1 k).tA m ≤ (Protocol.readout W P N1 k).tOne m ∧
      (Protocol.readout W P N1 k).tOne m ≤ (Protocol.readout W P N1 k).tB m)
    (hspos : 0 ≤ (Protocol.readout W P N1 k).sTilt P N1 k m)
    (hσ : 0 < (Protocol.readout W P N1 k).sigma (m - 1))
    (ht' : (Protocol.readout W P N1 k).tOne m ≤ t' ∧ t' ≤ (Protocol.readout W P N1 k).tB m) :
    SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t' := by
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
  obtain ⟨hchi1, hW0, hv0, hkap, hz1, he4⟩ :=
    (hB (S.tOne m)).2.2.2 hm (hJ' _ h1ord hord.2.2) hHR (hboot _ hord.2.2) hsub
  have htrack := (hB (S.tOne m)).2.2.1 hm (hJ' _ h1ord hord.2.2) hHR (hboot _ hord.2.2) hord.2.1
    le_rfl (fun t ht ↦ hsub t ht)
  obtain ⟨-, -, hΘ1, hΩ1, -⟩ := htrack (S.tOne m) ⟨hord.2.1, le_rfl⟩
  have h13d := (h13 t').2.2.2 hm (hJ' t' (h1ord.trans ht'.1) ht'.2) hHR (hboot t' ht'.2)
  have hBS' : bootBS P R m t' := bootBS_mono P R m hBS ht'.2
  refine ⟨hsmall, hm, hHR, hboot t' ht'.2, hJ' t' (h1ord.trans ht'.1) ht'.2, ht'.1, ht'.2, hBS',
    hlam.1, hlam.2, hZ, hchi1, hW0, hv0, hkap, hz1, he4, hΘ1, hΩ1, ?_⟩
  intro t ht
  obtain ⟨-, -, -, -, -, -, hepsA, hk1, hk2⟩ := h13d t ht
  exact ⟨hk1, hk2, hepsA⟩

/-- Windows on the steer `[tOne m, tB m]` of the family readout at kick `lam`: the covector length
of the new layer near `[1, 3/2]` and near `[1, 3/2] chi1`, its tilt at most
`cLam H2 (1 + kPhiSteer εs) ϖ`, its relative tilt near `[2/3, 1] s`, and the previous vorticity in
`[-kOmegaPrev εs, 1 + cLam] σ`. -/
@[expose] def SteerWindows (W : StageWindows) (L : StageLetters) (P : DesignParams) (εs N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (lam : ℝ) : Prop :=
  ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne m) ((Protocol.readout W P N1 k).tB m),
    (1 - L.kZetaLen * εs ≤ ‖(Protocol.familyReadout W P N1 k m lam).zeta m t‖ ∧
      ‖(Protocol.familyReadout W P N1 k m lam).zeta m t‖ ≤ 3 / 2 + L.kZetaLen * εs) ∧
    ((1 - L.kChi * εs) * ‖(Protocol.familyReadout W P N1 k m lam).zeta m
      ((Protocol.readout W P N1 k).tOne m)‖ ≤
        ‖(Protocol.familyReadout W P N1 k m lam).zeta m t‖ ∧
      ‖(Protocol.familyReadout W P N1 k m lam).zeta m t‖ ≤
        (3 / 2 + L.kChi * εs) * ‖(Protocol.familyReadout W P N1 k m lam).zeta m
          ((Protocol.readout W P N1 k).tOne m)‖) ∧
    |(Protocol.familyReadout W P N1 k m lam).phi m t| ≤
      P.cLam * P.H2 * (1 + L.kPhiSteer * εs) * (Protocol.readout W P N1 k).varpi P N1 k m ∧
    (0 < (Protocol.familyReadout W P N1 k m lam).vartheta m t ∧
      (2 / 3 - L.kVarthetaFloor * εs) * (Protocol.readout W P N1 k).sTilt P N1 k m ≤
        (Protocol.familyReadout W P N1 k m lam).vartheta m t ∧
      (Protocol.familyReadout W P N1 k m lam).vartheta m t ≤
        (1 + L.kVarthetaHi * εs) * (Protocol.readout W P N1 k).sTilt P N1 k m) ∧
    (-(L.kOmegaPrev * εs) * (Protocol.readout W P N1 k).sigma (m - 1) ≤
        (Protocol.familyReadout W P N1 k m lam).Omega (m - 1) t ∧
      (Protocol.familyReadout W P N1 k m lam).Omega (m - 1) t ≤
        (1 + P.cLam + L.kOmegaPrev * εs) * (Protocol.readout W P N1 k).sigma (m - 1))

/-- The steer windows give the steer bootstrap `bootBS` up to `tB m`, when `kChi εs ≤ 1/2` and
`kOmegaPrev εs ≤ 1`. -/
theorem bootBS_of_windows (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (lam : ℝ) (hwin : SteerWindows W L P εs N1 k m lam)
    (hchi : L.kChi * εs ≤ 1 / 2) (hom : L.kOmegaPrev * εs ≤ 1)
    (hσ : 0 < (Protocol.readout W P N1 k).sigma (m - 1)) :
    bootBS P (Protocol.familyReadout W P N1 k m lam) m ((Protocol.readout W P N1 k).tB m) := by
  intro t ht
  obtain ⟨-, hrel, -, -, hOm⟩ := hwin t ht
  have hχ1 : 0 ≤ chiOne (Protocol.familyReadout W P N1 k m lam) m := norm_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · change _ / 2 ≤ ‖_‖
    have := hrel.1
    change (1 - L.kChi * εs) * chiOne _ m ≤ ‖_‖ at this
    nlinarith
  · change ‖_‖ ≤ 2 * _
    have := hrel.2
    change ‖_‖ ≤ (3 / 2 + L.kChi * εs) * chiOne _ m at this
    nlinarith
  · change -1 ≤ _ / (Protocol.readout W P N1 k).sigma (m - 1)
    rw [le_div_iff₀ hσ]
    nlinarith [hOm.1]
  · change _ / (Protocol.readout W P N1 k).sigma (m - 1) ≤ 2 + P.cLam
    rw [div_le_iff₀ hσ]
    nlinarith [hOm.2]

/-- The steer bootstrap `bootBS` of the family readout up to `tB m`, from the closure statement and
the steer windows. -/
private theorem bootBS_family_of_closure_all (W : StageWindows) (L : StageLetters)
    (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (lam : ℝ) (hclo : Closure W L P ε εs N1 k m)
    (hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m))
    (hchi : L.kChi * εs ≤ 1 / 2) (hom : L.kOmegaPrev * εs ≤ 1)
    (hσ : 0 < (Protocol.readout W P N1 k).sigma (m - 1)) :
    bootBS P (Protocol.familyReadout W P N1 k m lam) m
      ((Protocol.readout W P N1 k).tB m) := by
  obtain ⟨-, -, hsteer⟩ := hclo _ hlam
  refine bootBS_of_windows W L P εs N1 k m lam (fun t ht ↦ ?_) hchi hom hσ
  obtain ⟨hz, hrel, hphi, -, hv, -, -, -, -, hOm, -⟩ := hsteer t ht
  exact ⟨hz, hrel, hphi, hv, hOm⟩

/-- The stage facts from which the hypotheses of Lemma 4.14 follow at `t'` for the family member
with kick `lam`. -/
structure SteerReductionInputs (W : StageWindows) (L : StageLetters)
    (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (lam t' : ℝ) : Prop where
  /-- The stage letters satisfy all required smallness conditions. -/
  hsmall : SmallEnough W L P ε εs
  /-- The global error size is at most one quarter. -/
  hε4 : ε ≤ 1 / 4
  /-- The reduction is applied from stage two onward. -/
  hm : 2 ≤ m
  /-- The family readout satisfies the induction hypothesis at the chosen stage. -/
  hHR : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m
  /-- The stage closure supplies the closed construction and its consequences. -/
  hclo : Closure W L P ε εs N1 k m
  /-- The blend-box bounds hold for every trial terminal time. -/
  hB : ∀ t'' : ℝ, BlendBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t''
  /-- The steering bounds hold for every trial terminal time. -/
  hS : ∀ t'' : ℝ, SteerPrescription W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k m lam) m lam t''
  /-- The older-layer strain estimate holds for every trial terminal time. -/
  h13 : ∀ t'' : ℝ, OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t''
  /-- The total stage duration through landing satisfies the bootstrap time bound. -/
  hJ : BootBJ W (Protocol.readout W P N1 k) m ((Protocol.readout W P N1 k).tB m)
  /-- The steering-angle derivative follows the feedback law on the trial interval. -/
  hctrl : ∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne m) t',
    (Protocol.familyReadout W P N1 k m lam).psidot t =
      (Protocol.familyReadout W P N1 k m lam).feedback P N1 k m t -
        (Protocol.familyReadout W P N1 k m lam).ZdotAt P N1 k m lam t /
          ((Protocol.familyReadout W P N1 k m lam).zeta m t) 1
  /-- The planting, growth, steering and landing times occur in order. -/
  hord : (Protocol.readout W P N1 k).tIn m ≤ (Protocol.readout W P N1 k).tA m ∧
    (Protocol.readout W P N1 k).tA m ≤ (Protocol.readout W P N1 k).tOne m ∧
    (Protocol.readout W P N1 k).tOne m ≤ (Protocol.readout W P N1 k).tB m
  /-- The steering tilt of the stage is nonnegative. -/
  hspos : 0 ≤ (Protocol.readout W P N1 k).sTilt P N1 k m
  /-- The previous clock scale is positive. -/
  hσ : 0 < (Protocol.readout W P N1 k).sigma (m - 1)
  /-- The trial terminal time lies between the start of steering and landing. -/
  ht' : (Protocol.readout W P N1 k).tOne m ≤ t' ∧ t' ≤ (Protocol.readout W P N1 k).tB m

/-- The hypothesis `SteerReductionHyp` of Lemma 4.14 on the family readout at every kick in
`[0, lamMax]`, from `SteerReductionInputs`. -/
theorem steerReductionHyp_family (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (lam t' : ℝ)
    (hlam : lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m))
    (h : SteerReductionInputs W L P ε εs N1 k m lam t') :
    SteerReductionHyp W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t' := by
  obtain ⟨hsmall, hε4, hm, hHR, hclo, hB, hS, h13, hJ, hctrl, hord, hspos, hσ, ht'⟩ := h
  obtain ⟨hbootTB, hblendR, -⟩ := hclo lam hlam
  have hJ' : BootBJ W (Protocol.familyReadout W P N1 k m lam) m t' :=
    bootB_J_mono W _ m hJ ((hord.1.trans hord.2.1).trans ht'.1) ht'.2
  have hBS := bootBS_family_of_closure_all W L P ε εs N1 k m lam hclo hlam hsmall.half_chi.le
    ((hsmall.omPrev_eps.trans hε4).trans (by norm_num)) hσ
  have hsteer := hS t' hm hJ' hHR (HypHTransport.bootB_mono hbootTB ht'.2) ht'.1
    ht'.2 hlam hctrl (bootBS_mono P _ m hBS ht'.2)
  exact steerReductionHyp_of_inputs W L P ε εs N1 k m lam t' hlam hsmall hm hHR hbootTB
    (fun t ht ↦ ⟨(hblendR t ht).1, (hblendR t ht).2.1⟩) hBS hB (fun t ht ↦ (hsteer t ht).1) h13 hJ
    hord hspos hσ ht'

/-- The hypothesis of Lemma 4.14 on the family readout at the selected kick. -/
theorem steerReductionHyp_selected (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (t' : ℝ)
    (hroot : Root W L P εs N1 k m)
    (h : SteerReductionInputs W L P ε εs N1 k m ((Protocol.readout W P N1 k).lam m) t') :
    SteerReductionHyp W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k m ((Protocol.readout W P N1 k).lam m)) m
      ((Protocol.readout W P N1 k).lam m) t' :=
  steerReductionHyp_family W L P ε εs N1 k m _ t' hroot.2.2.2.2.1.1 h

/-- The stage kit at stage `n + 2` from the clock law up to stage `n + 1` and positive scales
below `n + 2`. -/
private theorem stage_kit_of_clockLaw (W : StageWindows) (L : StageLetters)
    (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (hclk : SchedClockLaw W P N1 (Protocol.readout W P N1 k).sigma (n + 1))
    (hσpos : ∀ j : ℕ, j < n + 2 → 0 < (Protocol.readout W P N1 k).sigma j) :
    0 < (Protocol.readout W P N1 k).sigma (n + 1) ∧
    0 < (Protocol.readout W P N1 k).Gam P N1 k (n + 2) ∧
    (0 < (Protocol.readout W P N1 k).sTilt P N1 k (n + 2) ∧
      (Protocol.readout W P N1 k).sTilt P N1 k (n + 2) ≤ 1 / 2) ∧
    0 < sinTilt P N1 k (Protocol.readout W P N1 k) (n + 2) ∧
    0 < SkeletonReadout.Lam P N1 k (n + 2) ∧
    ((Protocol.readout W P N1 k).tIn (n + 2) ≤ (Protocol.readout W P N1 k).tA (n + 2) ∧
      (Protocol.readout W P N1 k).tA (n + 2) ≤ (Protocol.readout W P N1 k).tOne (n + 2) ∧
      (Protocol.readout W P N1 k).tOne (n + 2) <
        (Protocol.readout W P N1 k).tOne (n + 2) +
          ((Protocol.readout W P N1 k).Gam P N1 k (n + 2))⁻¹ ∧
      (Protocol.readout W P N1 k).tOne (n + 2) +
          ((Protocol.readout W P N1 k).Gam P N1 k (n + 2))⁻¹ <
        (Protocol.readout W P N1 k).tB (n + 2)) := by
  set S := Protocol.readout W P N1 k
  set pd := Protocol.protocolData W.CS P N1 k
  have hσ : 0 < S.sigma (n + 1) := hσpos (n + 1) (by omega)
  obtain ⟨-, -, hS3, -, hS5, -⟩ := hsched (n + 2) hclk
  have hs : 0 < S.sTilt P N1 k (n + 2) ∧ S.sTilt P N1 k (n + 2) ≤ εs := by
    have h := hS3.1 (n + 2) (by omega) le_rfl
    exact ⟨h.1, h.2.1⟩
  have hs2 : S.sTilt P N1 k (n + 2) ≤ 1 / 2 := hs.2.trans hsmall.epss_le_half
  have hsin : 0 < sinTilt P N1 k S (n + 2) := by
    unfold sinTilt
    exact Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [Real.pi_gt_three])
  have hGam : S.Gam P N1 k (n + 2) = S.sigma (n + 1) * sinTilt P N1 k S (n + 2) := by rfl
  have hGam0 : 0 < S.Gam P N1 k (n + 2) := by rw [hGam]; exact mul_pos hσ hsin
  have hLam : 0 < SkeletonReadout.Lam P N1 k (n + 2) := by
    have hL5 := hS5.1 (n + 2) (by omega) le_rfl
    unfold SkeletonReadout.Lam steerRate
    rw [ite_eq_right (by omega)]
    exact hL5.1
  have hinpGam : (Protocol.Readout.inputs pd (n + 1)).Gam = S.Gam P N1 k (n + 2) :=
    (ReadoutDict.readout_Gam_succ W P N1 k (n + 1)).symm
  have hinpBl : (Protocol.Readout.inputs pd (n + 1)).blendLen = 1 := by rfl
  have hinpSt : (Protocol.Readout.inputs pd (n + 1)).steerLen =
      1 + 1 / steerRate P (n + 2) (logGain P N1 k (n + 2)) := by rfl
  have hinpHor : (Protocol.Readout.inputs pd (n + 1)).horizon = W.CS / S.sigma n := by
    rw [ReadoutDict.inputs_eq_scheduleOf]
    unfold Protocol.scheduleOf
    dsimp only
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have hsteerRate :
      steerRate P (n + 2) (logGain P N1 k (n + 2)) = SkeletonReadout.Lam P N1 k (n + 2) := rfl
  have hCS : 0 ≤ W.CS := by
    have h1 := hsmall.reach_CS
    have h2 := hsmall.hit_prod1
    have h3 := hsmall.epss_le_half
    by_contra hneg
    have ha : 0 < (1 - L.kGrowthRate * εs) * (1 - εs) := mul_pos (by linarith) (by linarith)
    nlinarith [mul_neg_of_pos_of_neg ha (not_le.mp hneg)]
  have hhor' : 0 ≤ (Protocol.Readout.inputs pd (n + 1)).horizon := by
    rw [hinpHor]
    exact div_nonneg hCS (hσpos n (by omega)).le
  have hbl' : 0 ≤ (Protocol.Readout.inputs pd (n + 1)).blendLen /
      (Protocol.Readout.inputs pd (n + 1)).Gam := by cas
  have hst' : 0 ≤ (Protocol.Readout.inputs pd (n + 1)).steerLen /
      (Protocol.Readout.inputs pd (n + 1)).Gam := by
    rw [hinpSt, hinpGam, hsteerRate]; positivity
  have hwin := Bridge.tIn_le_tB pd (n + 1) hhor' hbl' hst'
  rw [← Bridge.readout_tIn_succ, ← Bridge.readout_tA_succ, ← Bridge.readout_tOne_succ,
    ← Bridge.readout_tB_succ] at hwin
  have htb : S.tB (n + 2) = S.tOne (n + 2) +
      (Protocol.Readout.inputs pd (n + 1)).steerLen / (Protocol.Readout.inputs pd (n + 1)).Gam := by
    rfl
  refine ⟨hσ, hGam0, ⟨hs.1, hs2⟩, hsin, hLam, hwin.1, hwin.2.1, ?_, ?_⟩
  · have : 0 < (S.Gam P N1 k (n + 2))⁻¹ := inv_pos.2 hGam0
    linarith
  · rw [htb, hinpSt, hinpGam, hsteerRate]
    have hΓ := hGam0
    have h1 : (S.Gam P N1 k (n + 2))⁻¹ = 1 / S.Gam P N1 k (n + 2) := (one_div _).symm
    rw [h1]
    have : 1 / S.Gam P N1 k (n + 2) <
        (1 + 1 / SkeletonReadout.Lam P N1 k (n + 2)) / S.Gam P N1 k (n + 2) := by
      rw [div_lt_div_iff_of_pos_right hΓ]
      have : 0 < 1 / SkeletonReadout.Lam P N1 k (n + 2) := by positivity
      linarith
    linarith

/-- The structure of stage `n + 2` from the clock law: positive rate, ordered times, ramp done
before `tA`, and the blend and steer lengths. -/
theorem stage_kit (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 2)) :
    0 < (Protocol.readout W P N1 k).sigma (n + 1) ∧
    0 < (Protocol.readout W P N1 k).Gam P N1 k (n + 2) ∧
    (0 < (Protocol.readout W P N1 k).sTilt P N1 k (n + 2) ∧
      (Protocol.readout W P N1 k).sTilt P N1 k (n + 2) ≤ 1 / 2) ∧
    0 < sinTilt P N1 k (Protocol.readout W P N1 k) (n + 2) ∧
    0 < SkeletonReadout.Lam P N1 k (n + 2) ∧
    ((Protocol.readout W P N1 k).tIn (n + 2) ≤ (Protocol.readout W P N1 k).tA (n + 2) ∧
      (Protocol.readout W P N1 k).tA (n + 2) ≤ (Protocol.readout W P N1 k).tOne (n + 2) ∧
      (Protocol.readout W P N1 k).tOne (n + 2) <
        (Protocol.readout W P N1 k).tOne (n + 2) +
          ((Protocol.readout W P N1 k).Gam P N1 k (n + 2))⁻¹ ∧
      (Protocol.readout W P N1 k).tOne (n + 2) +
          ((Protocol.readout W P N1 k).Gam P N1 k (n + 2))⁻¹ <
        (Protocol.readout W P N1 k).tB (n + 2)) :=
  stage_kit_of_clockLaw W L P ε εs N1 k n hsmall hsched
    ⟨hH.1.sigma_zero, fun j hj1 hjn ↦ ⟨hH.1.sigma_pos j (by omega),
      (hH.1.clock_all j hj1 (by omega)).1, (hH.1.clock_all j hj1 (by omega)).2⟩⟩
    hH.1.sigma_pos

/-- The setup facts of protocol stage `n + 1`: regular inputs, `Γ > 0`, ordered times up to `thor`,
the horizon `CS / σ_n`, and nonzero frequencies. -/
theorem stage_setup_kit (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (n : ℕ) (hW : W.Valid) (hP : P.Admissible) (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 2)) :
    Protocol.StageSetup.RegularInputs (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)) ∧
    0 < (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).Gam ∧
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).t1
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tb
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th ∧
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).tin ≤
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).thor ∧
    (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).horizon =
      W.CS / (Protocol.readout W P N1 k).sigma n ∧
    (∀ j : ℕ, 1 ≤ j → N P N1 j ≠ 0) := by
  set S := Protocol.readout W P N1 k
  set pd := Protocol.protocolData W.CS P N1 k
  have hHH := hH.1
  have hσpos : ∀ j : ℕ, j < n + 2 → 0 < S.sigma j := hHH.sigma_pos
  have hσ : 0 < S.sigma (n + 1) := hσpos (n + 1) (by omega)
  have hclk : SchedClockLaw W P N1 S.sigma (n + 1) := by
    refine ⟨hHH.sigma_zero, fun j hj1 hjn ↦ ⟨hσpos j (by omega), ?_, ?_⟩⟩
    · exact (hHH.clock_all j hj1 (by omega)).1
    · exact (hHH.clock_all j hj1 (by omega)).2
  obtain ⟨-, -, hS3, -, hS5, -⟩ := hsched (n + 2) hclk
  have hs : 0 < S.sTilt P N1 k (n + 2) ∧ S.sTilt P N1 k (n + 2) ≤ εs := by
    have h := hS3.1 (n + 2) (by omega) le_rfl
    exact ⟨h.1, h.2.1⟩
  have hsin : 0 < sinTilt P N1 k S (n + 2) := by
    unfold sinTilt
    have hs2 : S.sTilt P N1 k (n + 2) ≤ 1 / 2 := hs.2.trans hsmall.epss_le_half
    exact Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [Real.pi_gt_three])
  have hGam : S.Gam P N1 k (n + 2) = S.sigma (n + 1) * sinTilt P N1 k S (n + 2) := by rfl
  have hGam0 : 0 < S.Gam P N1 k (n + 2) := by rw [hGam]; exact mul_pos hσ hsin
  have hL5 := hS5.1 (n + 2) (by omega) le_rfl
  have hLam : 0 < SkeletonReadout.Lam P N1 k (n + 2) := by
    unfold SkeletonReadout.Lam steerRate
    rw [ite_eq_right (by omega)]
    exact hL5.1
  have hN1 : N P N1 1 ≠ 0 := by
    intro h0
    have h := (hS5.1 1 le_rfl (by omega)).1
    unfold logGain at h
    rw [h0, Real.log_zero, mul_zero] at h
    exact lt_irrefl _ h
  have hN := SteerClosedFacts.N_ne_zero_of_one hN1
  have hinpGam : (Protocol.Readout.inputs pd (n + 1)).Gam = S.Gam P N1 k (n + 2) :=
    (ReadoutDict.readout_Gam_succ W P N1 k (n + 1)).symm
  have hinpLam : (Protocol.Readout.inputs pd (n + 1)).Lam = SkeletonReadout.Lam P N1 k (n + 2) :=
    (ReadoutDict.readout_Lam_succ W P N1 k (n + 1)).symm
  have hinpBl : (Protocol.Readout.inputs pd (n + 1)).blendLen = 1 := by rfl
  have hinpSt : (Protocol.Readout.inputs pd (n + 1)).steerLen =
      1 + 1 / steerRate P (n + 2) (logGain P N1 k (n + 2)) := by rfl
  have hinpHor : (Protocol.Readout.inputs pd (n + 1)).horizon = W.CS / S.sigma n := by
    rw [ReadoutDict.inputs_eq_scheduleOf]
    unfold Protocol.scheduleOf
    dsimp only
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have hsteerRate :
      steerRate P (n + 2) (logGain P N1 k (n + 2)) = SkeletonReadout.Lam P N1 k (n + 2) := rfl
  have hΓ' : 0 ≤ (Protocol.Readout.stageSetup pd (n + 1)).inp.Gam := by
    change 0 ≤ (Protocol.Readout.inputs pd (n + 1)).Gam
    rw [hinpGam]; exact hGam0.le
  have hΛ' : 0 ≤ (Protocol.Readout.stageSetup pd (n + 1)).inp.Lam := hLam.le
  have hbl' : 0 ≤ (Protocol.Readout.stageSetup pd (n + 1)).inp.blendLen /
      (Protocol.Readout.stageSetup pd (n + 1)).inp.Gam := by
    change 0 ≤ (Protocol.Readout.inputs pd (n + 1)).blendLen /
      (Protocol.Readout.inputs pd (n + 1)).Gam
    rw [hinpBl, hinpGam]; exact div_nonneg zero_le_one hGam0.le
  have hst' : 0 ≤ (Protocol.Readout.inputs pd (n + 1)).steerLen /
      (Protocol.Readout.inputs pd (n + 1)).Gam := by
    rw [hinpSt, hinpGam, hsteerRate]; positivity
  have hhor' : 0 ≤ (Protocol.Readout.inputs pd (n + 1)).horizon := by
    rw [hinpHor]
    exact div_nonneg (by linarith [hW.CS_gt]) (hσpos n (by omega)).le
  refine ⟨ReadoutAlong.regularInputs_protocolData W hP N1 k (n + 1) hN hΓ' hΛ' hbl', ?_, ?_, ?_,
    hinpHor, hN⟩
  · rw [hinpGam]; exact hGam0
  · change _ ≤ _ + (Protocol.Readout.inputs pd (n + 1)).steerLen /
      (Protocol.Readout.inputs pd (n + 1)).Gam
    linarith
  · change (Protocol.Readout.stageSetup pd (n + 1)).tin ≤
      (Protocol.Readout.stageSetup pd (n + 1)).tin + (Protocol.Readout.inputs pd (n + 1)).horizon
    linarith

/-- On the growth window of stage `n + 2`, the control of the readout and of the family readout at
the selected kick is the feedback of layer `n + 1`. -/
theorem controls_of_head_family (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (hW : W.Valid) (hP : P.Admissible)
    (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (hND : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 2))
    (hclo : Closure W L P ε εs N1 k (n + 2)) (hroot : Root W L P εs N1 k (n + 2)) :
    (∀ t ∈ Icc ((Protocol.readout W P N1 k).tOne (n + 2)) ((Protocol.readout W P N1 k).tB (n + 2)),
      (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2))).psidot t =
        (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2))).feedback
            P N1 k (n + 2) t -
          (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2))).ZdotAt
              P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2)) t /
            ((Protocol.familyReadout W P N1 k (n + 2)
              ((Protocol.readout W P N1 k).lam (n + 2))).zeta (n + 2) t) 1) ∧
    (∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn (n + 2)) ((Protocol.readout W P N1 k).tA (n + 2)),
      (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2))).psidot t =
        (Protocol.familyReadout W P N1 k (n + 2) ((Protocol.readout W P N1 k).lam (n + 2))).feedback
          P N1 k (n + 1) t) := by
  set S := Protocol.readout W P N1 k
  have hlam : S.lam (n + 2) ∈ Icc 0 (S.lamMax P N1 k (n + 2)) := hroot.2.2.2.2.1.1
  obtain ⟨H, hΓ, h1b, -, -, -⟩ :=
    stage_setup_kit W L P ε εs N1 k n hW hP hsmall hsched hH
  have hlam' : S.lam (n + 2) ∈
      Icc 0
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)).inp.lamMax := by
    refine ⟨hlam.1, ?_⟩
    change S.lam (n + 2) ≤
      (Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) (n + 1)).lamMax
    rw [← Skeleton.ReadoutDict.readout_lamMax_succ W P N1 k (n + 1)]
    exact hlam.2
  obtain ⟨hbootTB, -, -⟩ := hclo (S.lam (n + 2)) hlam
  obtain ⟨hord1, hord2, hord3⟩ :=
    (stage_kit W L P ε εs N1 k n hsmall hsched hH).2.2.2.2.2
  have hchartAll : ∀ t ∈ Icc (S.tIn (n + 2)) (S.tB (n + 2)), ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 →
      0 < ((Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2))).zeta j t) 1 := by
    intro t ht j hj1 hjn
    have h := ((hbootTB.2 t ht).2.1 j hj1 (by omega)).2.2
    exact lt_trans (by norm_num) h
  constructor
  · have h := Skeleton.StageAux.SelectedSteer.family_steer_control W hP N1 k (n + 1) H hND hΓ h1b
      hlam'
      (fun t ht i hi ↦ hchartAll t ⟨(hord1.trans hord2).trans ht.1, ht.2⟩ (i.val + 1) (by omega)
        (by have := Fin.lt_def.1 hi; simp at this; omega))
    exact h
  · have h := Skeleton.StageAux.SelectedSteer.family_growth_control W hP N1 k (n + 1) H h1b
      (S.lam (n + 2)) (j := ⟨n, by omega⟩) rfl
      (fun t ht i hi ↦ hchartAll t ⟨ht.1, (ht.2.trans hord2).trans (hord3.1.le.trans hord3.2.le)⟩
        (i.val + 1) (by omega) (by have := Fin.lt_def.1 hi; simp at this; omega))
    exact h

/-- From the closure, the root statement and the hit box at stage `n + 2`, the time condition
`BootBJ` holds at `tB (n + 2)`. -/
theorem bootB_J_tB_family (W : StageWindows) (L : StageLetters) (P : DesignParams)
    (ε εs N1 : ℝ) (k : ℕ → ℕ) (n : ℕ) (hW : W.Valid) (hP : P.Admissible)
    (hsmall : SmallEnough W L P ε εs)
    (hsched : ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma)
    (hND : Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n + 1)))
    (hH : hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (n + 2))
    (hHR : hypH W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2)
      ((Protocol.readout W P N1 k).lam (n + 2))) (n + 2))
    (hclo : Closure W L P ε εs N1 k (n + 2)) (hroot : Root W L P εs N1 k (n + 2))
    (hGhit : GrowthHitBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 2)
      ((Protocol.readout W P N1 k).lam (n + 2))) (n + 2)) :
    BootBJ W (Protocol.readout W P N1 k) (n + 2) ((Protocol.readout W P N1 k).tB (n + 2)) := by
  set S := Protocol.readout W P N1 k
  set R := Protocol.familyReadout W P N1 k (n + 2) (S.lam (n + 2))
  set pd := Protocol.protocolData W.CS P N1 k
  obtain ⟨_, _, _, _, _, hord1, hord2, hord3, hord4⟩ :=
    stage_kit W L P ε εs N1 k n hsmall hsched hH
  obtain ⟨_, _, _, htinthor, hHor, _⟩ :=
    stage_setup_kit W L P ε εs N1 k n hW hP hsmall hsched hH
  have hlam : S.lam (n + 2) ∈ Icc 0 (S.lamMax P N1 k (n + 2)) := hroot.2.2.2.2.1.1
  have hAB : S.tA (n + 2) < S.tB (n + 2) := lt_of_le_of_lt hord2 (hord3.trans hord4)
  have hJa : BootBJ W S (n + 2) (S.tA (n + 2)) := by
    refine ⟨hord1, hAB.le, ?_⟩
    have hta : (Protocol.Readout.stageSetup pd (n + 1)).ta pd.pr pd.th ≤
        (Protocol.Readout.stageSetup pd (n + 1)).thor :=
      (ODE.hitTime_mem (P := (Protocol.Readout.stageSetup pd (n + 1)).growthAmp pd.pr pd.th)
        (c := (Protocol.Readout.stageSetup pd (n + 1)).inp.target) htinthor).2
    have e1 : S.tA (n + 2) = (Protocol.Readout.stageSetup pd (n + 1)).ta pd.pr pd.th :=
      Bridge.readout_tA_succ W P N1 k (n + 1)
    have e2 : S.tIn (n + 2) = (Protocol.Readout.stageSetup pd (n + 1)).tin :=
      Bridge.readout_tIn_succ W P N1 k (n + 1)
    rw [e1, e2, show n + 2 - 2 = n from rfl, ← hHor]
    change (Protocol.Readout.stageSetup pd (n + 1)).ta pd.pr pd.th ≤
      (Protocol.Readout.stageSetup pd (n + 1)).tin +
      (Protocol.Readout.inputs pd (n + 1)).horizon at hta
    linarith
  obtain ⟨-, hgctrl⟩ :=
    controls_of_head_family W L P ε εs N1 k n hW hP hsmall hsched hND hH hclo hroot
  have hbootA := HypHTransport.bootB_mono (hclo (S.lam (n + 2)) hlam).1 hAB.le
  have h := hGhit (by omega) hJa hHR hbootA hgctrl
  exact ⟨hord1.trans hAB.le, le_rfl, h.2.2.1⟩

end AffineCore.Skeleton.StageAux.ClosureGlue
