/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Hitting
import AffineCore.Skeleton.Framework.StageAux.BlendTiltPrevRate

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.BlendRates
import AffineCore.Skeleton.Framework.StageAux.BlendCaps
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.OldStrainBlend
import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Lower recovery of blend box 4: the drift of `ρ` of the top layer since the start of the blend

We prove `BlendTopLogLengthDriftLowerStatement`, the stage-schema leaf for the lower edge of blend
box 4 at every generic stage. The box is the drift of `ρ` of the top layer since the start of the
blend, recovered in `±rhoTopDriftR`. `GenHeadsRec.proof` collects it for Lemma S.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace BlendTopLogLengthDriftLowerStatement

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGeneric AffineCore.Skeleton.StageAux.BlendRates

/-- In the assumed blend bands the relative tilt `ϑ` of the top layer satisfies `|ϑ| ≤ V` whenever
its value at the start of the blend lies in `[lo, hi]` and `max |lo| |hi| + vthTopDriftA s ≤ V`. -/
theorem abs_vartheta_le {c : BlendBoxConsts} {pd : ProtocolData}
    {j : ℕ} {lo hi V : ℝ}
    (h0 : lo ≤ varthetaIdx (setupAt pd j).P (blendStart pd j) (Fin.last j) ∧
      varthetaIdx (setupAt pd j).P (blendStart pd j) (Fin.last j) ≤ hi)
    (hV : max |lo| |hi| + c.vthTopDriftA * tiltScaleAt pd j ≤ V)
    {x : StageState (j + 1)} (hA : (blendBoxes c pd j).InAssumed x) :
    |varthetaIdx (setupAt pd j).P x (Fin.last j)| ≤ V := by
  have hb := bound_of_inAssumed_blend hA (spec_varthetaTopB_mem c pd j)
  simp only [specVarthetaTopB] at hb
  have h1 : |varthetaIdx (setupAt pd j).P (blendStart pd j) (Fin.last j)| ≤ max |lo| |hi| := by
    grind
  obtain ⟨h1l, h1u⟩ := abs_le.1 h1
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

/-- The shear sum that drives `ρ` of the top layer is bounded by `rhoPrevRateB` plus `omPrevA
σ_{j-1} V` in the assumed blend bands, the rate bound for blend box 4. -/
private theorem abs_topSum_le {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows}
    {N1 : ℝ} {k : ℕ → ℕ} (c : BlendBoxConsts) (j : ℕ) (hj : 1 ≤ j)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 ≤ sigAt (protocolData W.CS P N1 k) i) (t : ℝ) {V : ℝ}
    {x : StageState (j + 1)} (hA : (blendBoxes c (protocolData W.CS P N1 k) j).InAssumed x)
    (hV : |varthetaIdx (setupAt (protocolData W.CS P N1 k) j).P x (Fin.last j)| ≤ V)
    (hzp : 0 < Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P x (prevIdx j) 1)
    (hzt : 0 < Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P x (Fin.last j) 1) :
    |∑ q : Fin (j + 1), if q < Fin.last j then
        Readings.ramp (protocolData W.CS P N1 k).pr.eta
            (setupAt (protocolData W.CS P N1 k) j).P t q *
          x.Omega q *
          (inner ℝ (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P x q)
              (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P x (Fin.last j)) *
            inner ℝ (Mat2.perp (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P x q))
              (Readings.ehat (setupAt (protocolData W.CS P N1 k) j).P x (Fin.last j)))
        else 0| ≤ rhoPrevRateB c (protocolData W.CS P N1 k) j +
              c.omPrevA * sigAt (protocolData W.CS P N1 k) (j - 1) * V := by
  set pd := protocolData W.CS P N1 k
  set Pl := (setupAt pd j).P
  have hsplit := OldStrainBlend.rhoSum_eq_strainE2_add pd.pr.eta Pl t x (p := prevIdx j)
      (i := Fin.last j)
    (by simp [prevIdx]; omega)
  unfold OldStrainBlend.rhoSum at hsplit
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold OldStrainBlend.strainE2
    exact BlendTiltPrevRate.abs_oldSum_le hP c j hσ t (Fin.last j) hA
  · have hw : |Readings.ramp pd.pr.eta Pl t (prevIdx j)| ≤ 1 := by
      unfold Readings.ramp
      obtain ⟨h0, h1⟩ :=
        RecoverGParentCore.eta_mem_unit hP (Pl.Gam (prevIdx j) * (t - Pl.tin (prevIdx j)))
      exact abs_le.2 ⟨by change -1 ≤ P.eta _; linarith, h1⟩
    have hΩ : |x.Omega (prevIdx j)| ≤ c.omPrevA * sigAt pd (j - 1) := by
      have hb := bound_of_inAssumed_blend hA (spec_OmegaPrevB_mem c pd j)
      simp only [specOmegaPrevB] at hb
      exact abs_le.2 ⟨by linarith [hb.1], hb.2⟩
    have hζk : Readings.zeta Pl x (prevIdx j) ≠ 0 := fun h ↦ by
      have := hzp; rw [h] at this; simp at this
    have hζi : Readings.zeta Pl x (Fin.last j) ≠ 0 := fun h ↦ by
      have := hzt; rw [h] at this; simp at this
    have h1 := OldStrainState.abs_inner_ehat_ehat_le_one Pl x (prevIdx j) (Fin.last j) hζk hζi
    have h2 : |inner ℝ (Mat2.perp (Readings.ehat Pl x (prevIdx j)))
        (Readings.ehat Pl x (Fin.last j))| ≤ V := by
      refine (OldStrainState.abs_inner_perp_ehat_ehat_le Pl x (prevIdx j)
          (Fin.last j) hzp hzt).trans ?_
      rw [BlendTiltPrevRate.thetaIdx_prev_last hj]; exact hV
    have hΩ0 : 0 ≤ c.omPrevA * sigAt pd (j - 1) := (abs_nonneg _).trans hΩ
    rw [abs_mul, abs_mul, abs_mul]
    calc |Readings.ramp pd.pr.eta Pl t (prevIdx j)| * |x.Omega (prevIdx j)| *
          (|inner ℝ (Readings.ehat Pl x (prevIdx j)) (Readings.ehat Pl x (Fin.last j))| *
            |inner ℝ (Mat2.perp (Readings.ehat Pl x (prevIdx j)))
                (Readings.ehat Pl x (Fin.last j))|)
        ≤ 1 * (c.omPrevA * sigAt pd (j - 1)) * (1 * V) :=
          mul_le_mul (mul_le_mul hw hΩ (abs_nonneg _) zero_le_one)
                (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = c.omPrevA * sigAt pd (j - 1) * V := by ring

/-- Along a blend run in the assumed bands on which the top relative tilt satisfies `|ϑ| ≤ V`,
`ρ` of the top layer drifts from its value at `t_a` by at most
`(rhoPrevRateB + omPrevA σ_{j-1} V) (t - t_a)`. -/
private theorem top_drift {P : DesignParams} (hP : P.Admissible)
    {W : StageWindows} {N1 : ℝ}
    {k : ℕ → ℕ} (c : BlendBoxConsts) (j : ℕ) (hj : 1 ≤ j)
    (hthl : 0 ≤ (protocolData W.CS P N1 k).th.lenLo) (hthz : 0 ≤ (protocolData W.CS P N1 k).th.z2Lo)
    (hσ : ∀ i : ℕ, i + 2 ≤ j → 0 ≤ sigAt (protocolData W.CS P N1 k) i) {V : ℝ}
    {ta cc : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt (protocolData W.CS P N1 k) j).preField
      (protocolData W.CS P N1 k).pr
      (protocolData W.CS P N1 k).th) ((setupAt (protocolData W.CS P N1 k) j).U
      (protocolData W.CS P N1 k).th) ta cc x)
    (hA : ∀ t ∈ Icc ta cc, (blendBoxes c (protocolData W.CS P N1 k) j).InAssumed (x t))
    (hV : ∀ t ∈ Icc ta cc, |varthetaIdx (setupAt (protocolData W.CS P N1 k) j).P
      (x t) (Fin.last j)| ≤ V) :
    ∀ t ∈ Icc ta cc,
      |Readings.rho (setupAt (protocolData W.CS P N1 k) j).P (x t) (Fin.last j) -
        Readings.rho (setupAt (protocolData W.CS P N1 k) j).P (x ta) (Fin.last j)| ≤
        (rhoPrevRateB c (protocolData W.CS P N1 k) j +
          c.omPrevA * sigAt (protocolData W.CS P N1 k) (j - 1) * V) * (t - ta) := by
  have hne : ∀ s ∈ Icc ta cc,
      Readings.zeta (setupAt (protocolData W.CS P N1 k) j).P (x s) (Fin.last j) ≠ 0 := fun s hs ↦
    RecoverBLeaves.zeta_ne_zero_of_mem_U hthl (hx.mem s hs) (Fin.last j)
  have hzp := fun s (hs : s ∈ Icc ta cc) ↦ RecoverBLeaves.zeta_prev_two_pos hj hthz (hx.mem s hs)
  have hzt := fun s (hs : s ∈ Icc ta cc) ↦ RecoverBLeaves.zeta_top_two_pos hthz (hx.mem s hs)
  rw [RecoverBLeaves.preField_eq_fieldWith] at hx
  have hcont := Along.continuousOn_rho hx (Fin.last j) hne
  have hder := fun t ht ↦
    Along.hasDerivAt_rho_ehat hx ht (Fin.last j) (hne t (Ioo_subset_Icc_self ht))
  have hrate := fun t (ht : t ∈ Ioo ta cc) ↦ (abs_neg _).trans_le
    (abs_topSum_le hP c j hj hσ t (hA t (Ioo_subset_Icc_self ht))
      (hV t (Ioo_subset_Icc_self ht))
      (hzp t (Ioo_subset_Icc_self ht)) (hzt t (Ioo_subset_Icc_self ht)))
  exact RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hcont hder hrate

/-- On a pre-field curve inside the assumed blend boxes, the top-layer rho drift stays between its
  two blend bounds. -/
theorem rhoDriftTopB_bounds_of_blendAssumed (W : StageWindows) (L : StageAnalysis.StageLetters)
    (P : DesignParams) (eps epsS dev N1 : ℝ) (k : ℕ → ℕ) (C : StageAnalysis.HypConsts)
    (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts) (cS : SteerBoxConsts) (K : CoreConsts)
    (k1 : BoxesStage1.FirstStageLetters) (j : ℕ)
    (hst : GenStanding ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j + 1⟩)
    (hbud : (rhoPrevRateB cB (Protocol.protocolData W.CS P N1 k) (j + 1) +
        cB.omPrevA * sigAt (Protocol.protocolData W.CS P N1 k) (j + 1 - 1) *
          BlendCaps.vthTopCap cG cB (Protocol.protocolData W.CS P N1 k) (j + 1)) *
        (1 / (setupAt (Protocol.protocolData W.CS P N1 k) (j + 1)).inp.Gam) ≤ cB.rhoTopDriftR) :
    let pd := Protocol.protocolData W.CS P N1 k
    let Sset := Readout.stageSetup pd (j + 1)
    ∀ hn : 4 < (blendList cB pd (j + 1)).length,
    (∀ t ∈ Icc Sset.tin Sset.thor, (Boxes.ofList (BoxesGrowth.growthList cG pd (j + 1))
      (BoxesGrowth.growthC cG pd (j + 1))).InRecovered (Sset.virtualGrowth pd.pr pd.th t)) →
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin Sset.thor
      (Sset.virtualGrowth pd.pr pd.th) →
    Sset.growthAmp pd.pr pd.th (Sset.ta pd.pr pd.th) = Sset.inp.target →
    ∀ c ∈ Icc (Sset.ta pd.pr pd.th) (Sset.t1 pd.pr pd.th), ∀ x : ℝ → StageState (j + 1 + 1),
      ODE.SolvesOn (Sset.preField pd.pr pd.th) (Sset.U pd.th) (Sset.ta pd.pr pd.th) c x →
      x (Sset.ta pd.pr pd.th) = Sset.virtualGrowth pd.pr pd.th (Sset.ta pd.pr pd.th) →
      (∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, (blendBoxes cB pd (j + 1)).InAssumed (x t)) →
      ∀ t ∈ Icc (Sset.ta pd.pr pd.th) c, ((blendList cB pd (j + 1)).get ⟨4, hn⟩).lo' ≤
        ((blendList cB pd (j + 1)).get ⟨4, hn⟩).f (x t) ∧
        ((blendList cB pd (j + 1)).get ⟨4, hn⟩).f (x t) ≤
          ((blendList cB pd (j + 1)).get ⟨4, hn⟩).hi' := by
  intro pd Sset hn hG _hGsol _hhit cc hcc x hx hx0 hA t ht
  have hsig := hst.boxFacts.scales.sig
  have htil : Sset.tin ≤ Sset.thor := hst.initBS.b_tin_le_thor
  have hGam := hst.sched.Gam_pos
  have hthl : 0 ≤ pd.th.lenLo := hst.thNonneg.len
  have hthz : 0 ≤ pd.th.z2Lo := hst.thNonneg.z2
  dsimp only [LeafData.S] at hGam
  set ta : ℝ := Sset.ta pd.pr pd.th
  change -cB.rhoTopDriftR ≤
      Readings.rho Sset.P (x t) (Fin.last (j + 1)) - Readings.rho Sset.P (blendStart pd (j + 1))
        (Fin.last (j + 1)) ∧
    Readings.rho Sset.P (x t) (Fin.last (j + 1)) - Readings.rho Sset.P (blendStart pd (j + 1))
      (Fin.last (j + 1)) ≤
      cB.rhoTopDriftR
  have hσ' : ∀ i : ℕ, i + 2 ≤ j + 1 → 0 ≤ sigAt pd i := fun i hi ↦
    (hsig i (show i + 1 ≤ j + 1 by omega)).le
  have hta_mem : ta ∈ Icc Sset.tin Sset.thor := ODE.hitTime_mem htil
  have hrec := (BoxesGrowth.inRecovered_iff cG.box Sset.P
    (BoxesGrowth.Frozen.ofStage cG.cap pd (j + 1)) _).1 (hG ta hta_mem)
  obtain ⟨-, -, -, hvth, -⟩ := hrec
  change cG.box.vthTopLoR * tiltScaleAt pd (j + 1) ≤
      varthetaIdx Sset.P (blendStart pd (j + 1)) (Fin.last (j + 1)) ∧
    varthetaIdx Sset.P (blendStart pd (j + 1)) (Fin.last (j + 1)) ≤
      cG.box.vthTopHiR * tiltScaleAt pd (j + 1) at hvth
  set V := (max |cG.box.vthTopLoR| |cG.box.vthTopHiR| + cB.vthTopDriftA) *
      tiltScaleAt pd (j + 1) with hVdef
  have hs0 : 0 ≤ tiltScaleAt pd (j + 1) := (hst.boxFacts.scales.tilt (j + 1) le_rfl).le
  have hVcap : ∀ s ∈ Icc ta cc, |varthetaIdx Sset.P (x s) (Fin.last (j + 1))| ≤ V := by
    intro s hs
    refine abs_vartheta_le hvth ?_ (hA s hs)
    rw [hVdef, abs_mul, abs_mul, abs_of_nonneg hs0, ← max_mul_of_nonneg _ _ hs0]
    linarith
  have hd : |Readings.rho Sset.P (x t) (Fin.last (j + 1)) -
      Readings.rho Sset.P (x ta) (Fin.last (j + 1))| ≤
      (rhoPrevRateB cB pd (j + 1) + cB.omPrevA * sigAt pd (j + 1 - 1) * V) * (t - ta) :=
    top_drift (W := W) (N1 := N1)
      (k := k) hst.hP cB (j + 1) (by omega) hthl hthz hσ' hx hA hVcap t ht
  have hbs : blendStart pd (j + 1) = x ta := by rw [hx0]; rfl
  rw [hbs]
  have hlen : t - ta ≤ 1 / Sset.inp.Gam := by
    have h1 : cc ≤ Sset.t1 pd.pr pd.th := hcc.2
    have h2 : Sset.t1 pd.pr pd.th = ta + Sset.inp.blendLen / Sset.inp.Gam := rfl
    have h3 : Sset.inp.blendLen = 1 := Skeleton.ReadoutDict.inputs_blendLen W P N1 k (j + 1)
    rw [h3] at h2
    linarith [ht.2]
  have hD0 : 0 ≤ rhoPrevRateB cB pd (j + 1) + cB.omPrevA * sigAt pd (j + 1 - 1) * V := by
    rcases eq_or_lt_of_le ht.1 with _ | h
    · have hb := bound_of_inAssumed_blend (hA t ht) (spec_OmegaPrevB_mem cB pd (j + 1))
      simp only [specOmegaPrevB] at hb
      have hω0 : 0 ≤ cB.omPrevA * sigAt pd (j + 1 - 1) := by linarith [hb.1, hb.2]
      exact add_nonneg (rhoPrevRateB_nonneg cB pd (j + 1) hσ')
        (mul_nonneg hω0 ((abs_nonneg _).trans (hVcap t ht)))
    · exact le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans hd) (by linarith)
  have hincr := mul_le_mul_of_nonneg_left hlen hD0
  have hbud' : (rhoPrevRateB cB pd (j + 1) + cB.omPrevA * sigAt pd (j + 1 - 1) * V) *
      (1 / Sset.inp.Gam) ≤
      cB.rhoTopDriftR := by rw [hVdef]; exact hbud
  have h1 := abs_le.1 hd
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

end BlendTopLogLengthDriftLowerStatement

open Leaves.BlendTopLogLengthDriftLowerStatement in
/-- At every generic stage, given a growth run in its recovered bands that reaches the target at
`t_a`, along any blend-phase solution from that state that stays in the assumed blend bands up to `c
≤ t₁`, the drift of `ρ` of the top layer since the start of the blend stays at or above the lower
edge of its recovered band `±rhoTopDriftR`. -/
theorem BlendTopLogLengthDriftLowerStatement.proof : BlendTopLogLengthDriftLowerStatement := by
  intro d hst
  have hbud := hst.initBS.b1_rhoTop_drift
  obtain ⟨W, L, P, eps, epsS, dev, N1, k, C, cG, cB, cS, K, k1, j⟩ := d
  rcases j with _ | j
  · exact absurd hst.one_le (by simp)
  intro hn hG hGsol hhit c hc x hx hx0 hA t ht
  exact (rhoDriftTopB_bounds_of_blendAssumed W L P eps epsS dev N1 k C cG cB cS K k1 j hst hbud
    hn hG hGsol hhit c hc x hx hx0 hA t ht).1

end AffineCore.Leaves

end
