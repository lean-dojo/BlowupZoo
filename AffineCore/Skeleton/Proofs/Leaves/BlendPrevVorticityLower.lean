/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.Angles
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.RecoverBLeaves
import AffineCore.Skeleton.Proofs.Leaves.BlendPrevTiltLower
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
import Mathlib.Topology.Sheaves.Init

/-!
# Lower recovery of blend box 3: the vorticity `Ω` of the previous layer

We prove `BlendPrevVorticityLowerStatement`, the stage-schema leaf for the lower edge of blend box 3
at every generic stage. The box is the vorticity `Ω` of the previous layer, recovered in
`±omPrevR σ_{j-1}`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace BlendPrevVorticityLowerStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric

/-- `|b_i Θ_i| ≤ |Aamp_i| · |tilt_i|`, which bounds the rate `Ω_i' = b_i Θ_i` of a vorticity by the
gradient amplitude times the tilt. -/
private theorem abs_bcoef_mul_Theta_le {m : ℕ} (P : Planting (m + 1))
    (x : StageState (m + 1)) (i : Fin (m + 1)) :
    |Readings.bcoef P x i * x.Theta i| ≤ |Readings.Aamp P x i| * |tiltIdx P x i| := by
  have h1 := Angles.abs_zeta_one_le_norm_mul_abs_tilt P x i
  unfold Readings.bcoef Readings.Aamp Readings.Pamp tiltIdx
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), abs_neg]
  have hΘ : 0 ≤ |x.Theta i| := abs_nonneg _
  have hN : 0 ≤ |P.Nlay i| := abs_nonneg _
  calc |P.Nlay i| * |Readings.zeta P x i 0| * |x.Theta i|
      ≤ |P.Nlay i| * (‖Readings.zeta P x i‖ * |Real.arcsin (Readings.ehat P x i 0)|) *
          |x.Theta i| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hN) hΘ
    _ = |P.Nlay i| * ‖Readings.zeta P x i‖ * |x.Theta i| *
        |Real.arcsin (Readings.ehat P x i 0)| := by ring

/-- Along a blend run in the assumed bands on which the tilt of the previous layer satisfies
`|tilt| ≤ Φ`, its vorticity moves from its value at `t_a` by at most
`(1 + aPrevTolA) σ_{j-1}^2 Φ (t - t_a)`. -/
private theorem drift (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ)
    {ta cc Φ : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th) ta cc x)
    (hA : ∀ t ∈ Icc ta cc, (blendBoxes c pd j).InAssumed (x t))
    (hΦ : ∀ t ∈ Icc ta cc, |tiltIdx (setupAt pd j).P (x t) (prevIdx j)| ≤ Φ)
    (hσ : 0 < sigAt pd (j - 1)) :
    ∀ t ∈ Icc ta cc, |(x t).Omega (prevIdx j) - (x ta).Omega (prevIdx j)| ≤
      (1 + c.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Φ * (t - ta) := by
  change ODE.SolvesOn (StageField.fieldWith pd.pr.eta (setupAt pd j).P
    (StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
      ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0))) ((setupAt pd j).U pd.th) ta cc x at hx
  have hcont := Along.continuousOn_Omega hx (prevIdx j)
  have hder : ∀ t ∈ Ioo ta cc, HasDerivAt (fun s ↦ (x s).Omega (prevIdx j))
      (Readings.bcoef (setupAt pd j).P (x t) (prevIdx j) * (x t).Theta (prevIdx j)) t :=
    fun t ht ↦ Along.hasDerivAt_Omega hx ht (prevIdx j)
  have hrate : ∀ t ∈ Ioo ta cc,
      |Readings.bcoef (setupAt pd j).P (x t) (prevIdx j) * (x t).Theta (prevIdx j)| ≤
        (1 + c.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 * Φ := by
    intro t ht
    have ht' : t ∈ Icc ta cc := Ioo_subset_Icc_self ht
    have h1 := abs_bcoef_mul_Theta_le (setupAt pd j).P (x t)
      (prevIdx j)
    have h2 := RecoverBLeaves.abs_Aamp_prev_le (hA t ht') hσ
    exact h1.trans (mul_le_mul h2 (hΦ t ht') (abs_nonneg _) ((abs_nonneg _).trans h2))
  exact RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hcont hder hrate

/-- The rate of stage `j + 1` is `Γ = σ_j sin s_{j+1}`, by definition. -/
private theorem Gam_eq (W : StageWindows) (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (j : ℕ) :
    (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).inp.Gam =
      sigAt (Protocol.protocolData W.CS P N1 k) j *
        Real.sin (tiltScaleAt (Protocol.protocolData W.CS P N1 k) (j + 1)) := by rfl

/-- `σ s ≤ 2 σ sin s` for `0 ≤ s ≤ π/2`, which converts the drift over the blend, of length `1/Γ`,
into a multiple of `σ_{j-1}`. -/
private theorem scale {σ s : ℝ} (hσ : 0 ≤ σ) (hs0 : 0 ≤ s)
    (hs : s ≤ Real.pi / 2) : σ * s ≤ 2 * (σ * Real.sin s) := by
  have h := Real.mul_le_sin hs0 hs
  have hπ : Real.pi ≤ 4 := Real.pi_le_four
  have hsin : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith)
  have : s ≤ 2 * Real.sin s := by
    have : 2 / Real.pi * s ≤ Real.sin s := h
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at this
    nlinarith
  nlinarith

/-- On a pre-field curve inside the assumed blend boxes, the previous-layer Omega stays between its
  two blend bounds. -/
theorem omegaPrevB_bounds_of_blendAssumed (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 3 < (blendList cB pd (j + 1)).length,
    (∀ t ∈ Icc Sset.tin Sset.thor, (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
      (BoxesGrowth.growthC cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
      ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
      x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, (blendBoxes cB pd (j + 1)).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c,
        ((blendList cB pd (j + 1)).get ⟨3, hn⟩).lo' ≤
            ((blendList cB pd (j + 1)).get ⟨3, hn⟩).f (x t) ∧
          ((blendList cB pd (j + 1)).get ⟨3, hn⟩).f (x t) ≤
            ((blendList cB pd (j + 1)).get ⟨3, hn⟩).hi' := by
  intro pd Sset hn hG hGsol hhit cc hcc x hx hx0 hA t ht
  have hbud : max cG.box.OmPrevLoR cG.box.OmPrevHiR + 2 * (1 + cB.carried.aPrevTolA) * cB.phiPrevR ≤
      cB.omPrevR := hst.initBS.b1_omPrev_drift
  have h0u' := BlendPrevTiltUpperStatement.proof _ hst
  have h0l' := BlendPrevTiltLowerStatement.proof _ hst
  have hsig := hst.boxFacts.scales.sig
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hGam := hst.sched.Gam_pos
  have hs0 := hst.sched.sTilt_pos
  have hsπ := hst.sched.sTilt_lt
  have hφR := hst.boxFacts.blend.phiPrevR_nonneg
  dsimp only [LeafData.S] at hGam hs0 hsπ
  set ta : ℝ := Sset.ta pd.pr pd.th
  change -(cB.omPrevR * sigAt pd (j + 1 - 1)) ≤ (x t).Omega (prevIdx (j + 1)) ∧
    (x t).Omega (prevIdx (j + 1)) ≤ cB.omPrevR * sigAt pd (j + 1 - 1)
  rw [Nat.add_sub_cancel]
  have hσ : 0 < sigAt pd j := hsig j le_rfl
  have hn0 : 0 < (blendList cB pd (j + 1)).length := lt_trans (by norm_num) hn
  have hΦ : ∀ s ∈ Icc ta cc, |tiltIdx Sset.P (x s) (prevIdx (j + 1))| ≤
      cB.phiPrevR * tiltScaleAt pd (j + 1) := by
    intro s hs
    have hu : tiltIdx Sset.P (x s) (prevIdx (j + 1)) ≤ cB.phiPrevR * tiltScaleAt pd (j + 1) :=
      h0u' hn0 hG hGsol hhit cc hcc x hx hx0 hA s hs
    have hl : -(cB.phiPrevR * tiltScaleAt pd (j + 1)) ≤ tiltIdx Sset.P (x s) (prevIdx (j + 1)) :=
      h0l' hn0 hG hGsol hhit cc hcc x hx hx0 hA s hs
    exact abs_le.2 ⟨hl, hu⟩
  have hσ' : 0 < sigAt pd (j + 1 - 1) := by rw [Nat.add_sub_cancel]; exact hσ
  have hd := drift cB pd (j + 1) hx hA hΦ hσ' t ht
  rw [Nat.add_sub_cancel] at hd
  have hta_mem : ta ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  have hrec := (BoxesGrowth.inRecovered_iff cG.box Sset.P
    (BoxesGrowth.Frozen.ofStage cG.cap pd (j + 1)) _).1 (hG ta hta_mem)
  obtain ⟨-, -, -, -, hOm, -⟩ := hrec
  change -(cG.box.OmPrevLoR * sigAt pd j) ≤
      (Sset.virtualGrowth pd.pr pd.th ta).Omega (prevIdx (j + 1)) ∧
    (Sset.virtualGrowth pd.pr pd.th ta).Omega (prevIdx (j + 1)) ≤
      cG.box.OmPrevHiR * sigAt pd j at hOm
  rw [← hx0] at hOm
  have hGam_eq : Sset.inp.Gam = sigAt pd j * Real.sin (tiltScaleAt pd (j + 1)) :=
    Gam_eq W P N1 k j
  have hGam' : 0 < Sset.inp.Gam := by
    have := hGam
    rwa [Skeleton.ReadoutDict.readout_Gam_succ] at this
  have hs_eq : (Protocol.readout W P N1 k).sTilt P N1 k (j + 1 + 1) = tiltScaleAt pd (j + 1) :=
    Skeleton.ReadoutDict.readout_sTilt_succ W P N1 k (j + 1)
  have hs0' : 0 < tiltScaleAt pd (j + 1) := by rw [← hs_eq]; exact hs0
  have hsπ' : tiltScaleAt pd (j + 1) < Real.pi / 2 := by rw [← hs_eq]; exact hsπ
  have hlen : t - ta ≤ 1 / Sset.inp.Gam := by
    have h1 : cc ≤ Sset.t1 pd.pr pd.th := hcc.2
    have h2 : Sset.t1 pd.pr pd.th = ta + Sset.inp.blendLen / Sset.inp.Gam := rfl
    have h3 : Sset.inp.blendLen = 1 := Skeleton.ReadoutDict.inputs_blendLen W P N1 k (j + 1)
    rw [h3] at h2
    linarith [ht.2]
  have hscale : sigAt pd j * tiltScaleAt pd (j + 1) * (t - ta) ≤ 2 := by
    have h1 := scale hσ.le hs0'.le hsπ'.le
    rw [← hGam_eq] at h1
    have h2 : sigAt pd j * tiltScaleAt pd (j + 1) * (t - ta) ≤
        2 * Sset.inp.Gam * (1 / Sset.inp.Gam) :=
      mul_le_mul h1 hlen (by linarith [ht.1]) (by positivity)
    rw [mul_one_div, mul_div_assoc, div_self hGam'.ne', mul_one] at h2
    exact h2
  have htol : 0 ≤ 1 + cB.carried.aPrevTolA := by
    have hb := RecoverBLeaves.abs_Aamp_prev_le (hA t ht) hσ'
    rw [Nat.add_sub_cancel] at hb
    have h0 : 0 ≤ (1 + cB.carried.aPrevTolA) * sigAt pd j ^ 2 := (abs_nonneg _).trans hb
    by_contra hneg
    push Not at hneg
    have : (1 + cB.carried.aPrevTolA) * sigAt pd j ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hneg (by positivity)
    linarith
  have hdrift : (1 + cB.carried.aPrevTolA) * sigAt pd j ^ 2 *
      (cB.phiPrevR * tiltScaleAt pd (j + 1)) * (t - ta) ≤
      2 * (1 + cB.carried.aPrevTolA) * cB.phiPrevR * sigAt pd j := by
    have : (1 + cB.carried.aPrevTolA) * sigAt pd j ^ 2 * (cB.phiPrevR * tiltScaleAt pd (j + 1)) *
        (t - ta) = (1 + cB.carried.aPrevTolA) * cB.phiPrevR * sigAt pd j *
          (sigAt pd j * tiltScaleAt pd (j + 1) * (t - ta)) := by ring
    rw [this]
    have hc : 0 ≤ (1 + cB.carried.aPrevTolA) * cB.phiPrevR * sigAt pd j :=
      mul_nonneg (mul_nonneg htol hφR) hσ.le
    nlinarith
  have hbσ := mul_le_mul_of_nonneg_right hbud hσ.le
  have hd' := abs_le.1 hd
  constructor
  · have hmax : cG.box.OmPrevLoR * sigAt pd j ≤
        max cG.box.OmPrevLoR cG.box.OmPrevHiR * sigAt pd j :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hσ.le
    nlinarith [hOm.1, hd'.1, hdrift, hmax, hbσ]
  · have hmax : cG.box.OmPrevHiR * sigAt pd j ≤
        max cG.box.OmPrevLoR cG.box.OmPrevHiR * sigAt pd j :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hσ.le
    nlinarith [hOm.2, hd'.2, hdrift, hmax, hbσ]

end BlendPrevVorticityLowerStatement

open Leaves.BlendPrevVorticityLowerStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the vorticity `Ω` of the previous layer stays at or above the lower edge of its recovered
band `±omPrevR σ_{j-1}`. It is derived from `BlendPrevTiltUpperStatement.proof` and
`BlendPrevTiltLowerStatement.proof`. -/
theorem BlendPrevVorticityLowerStatement.proof : BlendPrevVorticityLowerStatement := by
  intro d hst
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (omegaPrevB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst
    hn hG hGsol hhit c hc x hx hx0 hA t ht).1

end AffineCore.Leaves
