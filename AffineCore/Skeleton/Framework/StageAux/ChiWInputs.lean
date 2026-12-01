/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets

public import AffineCore.Skeleton.Framework.StageAux.SteerCoreBudgets
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersUpper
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
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Schedule inputs of the steer for the covector and vorticity boxes

Values of the steer inputs of stage `j` for leaf data in standing: `Λ = logGain`, `1/Λ ≤ εs`,
`ϖ = Λ s ≤ εs`, `lamMax = cLam Λ sin s` and the steer length `1 + 1/Λ`. With them, the drift rate
`E2hiSt` of the old layers' strain in the steer is at most `12 CW Cvth εs σ_{j-1} s_j`, and after
dividing by `Γ` at most `16 CW Cvth εs` (`E2hiSt_div_Gam_le`). These are inputs of the steer boxes
for the covector ratio `chi` and the normalised vorticity `W`.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ChiWInputs

open BoxesGeneric OldStrainSteer SteerRateBounds SteerCoreBudgets Leaves Protocol

/-- For leaf data in standing, the steer rate `Λ` of stage `j` is the log gain of stage `j + 1`. -/
private theorem inp_Lam_eq (d : LeafData) (hst : GenStanding d) :
    (Readout.stageSetup d.pd d.j).inp.Lam = logGain d.P d.N1 d.k (d.j + 1) :=
  SteerCoreBudgets.inp_Lam_eq d hst.one_le

/-- For leaf data in standing, `1/Λ ≤ εs`. -/
theorem inv_Lam_le_eps (d : LeafData) (hst : GenStanding d) :
    1 / (Readout.stageSetup d.pd d.j).inp.Lam ≤ d.epsS := by
  rw [div_le_iff₀ (inp_Lam_pos d hst)]
  linarith [one_le_eps_Lam d hst]

/-- The steering scale is `ϖ = Λ s` by definition. -/
theorem varpi_eq (d : LeafData) :
    varpiAt d.pd d.j = (Readout.stageSetup d.pd d.j).inp.Lam * tiltScaleAt d.pd d.j := by rfl

/-- For leaf data in standing, `varpiAt` agrees with the readout `varpi` at stage `j + 1`. -/
private theorem varpi_eq_record (d : LeafData) (hst : GenStanding d) :
    varpiAt d.pd d.j = d.S.varpi d.P d.N1 d.k (d.j + 1) := by
  have hj := hst.one_le
  rw [varpi_eq, inp_Lam_eq d hst, ← Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq]
  unfold SkeletonReadout.varpi SkeletonReadout.sTilt tiltAmplitude
  rw [ite_eq_right (by omega)]

/-- For leaf data in standing, `ϖ ≤ εs`. -/
theorem varpi_le_eps (d : LeafData) (hst : GenStanding d) : varpiAt d.pd d.j ≤ d.epsS := by
  have h := ((sched_S3_rec d hst).1 (d.j + 1) (by have := hst.one_le; omega) le_rfl).2.2.2.1
  rwa [← varpi_eq_record d hst] at h

/-- For leaf data in standing, the largest kick of stage `j` is `cLam Λ sin s`. -/
theorem lamMax_eq (d : LeafData) (hst : GenStanding d) :
    (Readout.stageSetup d.pd d.j).inp.lamMax =
      d.P.cLam * (Readout.stageSetup d.pd d.j).inp.Lam * Real.sin (tiltScaleAt d.pd d.j) := by
  have hj := hst.one_le
  rw [inp_Lam_eq d hst, ← Leaves.SteerOlderLayersUpperStatement.stC_sTilt_eq]
  change (Readout.inputs d.pd d.j).lamMax = _
  unfold LeafData.pd LeafData.S
  rw [← ReadoutDict.readout_lamMax_succ]
  unfold SkeletonReadout.lamMax SkeletonReadout.sTilt steerRange
  rw [ite_eq_right (by omega)]

/-- The steer length of every stage is `1 + 1/Λ`. -/
theorem steerLen_eq (d : LeafData) :
    (Readout.stageSetup d.pd d.j).inp.steerLen = 1 + 1 / (Readout.stageSetup d.pd d.j).inp.Lam := by
  rfl

/-- For leaf data in standing, the assumed upper edge of the steer relative tilt box is `2 Cvth`. -/
theorem vthTopHiA_steer_ofLetters (d : LeafData) (hst : GenStanding d) :
    d.cS.vthTopHiA = 2 * d.W.Cvth := by
  rw [hst.hcSeq]; rfl

/-- `E2hiSt`, the strain drift rate of the old layers in the steer, written as the rate of `ρ` of
the previous layer plus the old vorticities times the top relative tilt cap. -/
private theorem E2hiSt_eq (c : SteerBoxConsts) (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j) :
    E2hiSt c pd j = rhoRatePrev c pd j +
      (∑ k : Fin (j + 1), if k < prevIdx j then omOldMax c.carried * |sigAt pd k| else 0) *
        (c.vthTopHiA * tiltScaleAt pd j) := by
  unfold E2hiSt rhoRatePrev
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k < prevIdx j
  · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, ← mul_add]
    congr 1
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast : (if k < Fin.last j ∧
        Fin.last j ≤ Fin.last j then relTiltHi c pd j (Fin.last j) else 0) =
        c.vthTopHiA * tiltScaleAt pd j := by
      rw [ite_eq_left ⟨lt_of_lt_of_le hk (Fin.le_last _), le_rfl⟩]
      unfold relTiltHi
      rw [ite_eq_left (Fin.val_last j)]
    have hlast' : (if k < Fin.last j ∧ Fin.last j ≤ prevIdx j then
        c.carried.vthOldHiA * tiltScaleAt pd (Fin.last j) else 0) = 0 := by
      rw [ite_eq_right]
      rintro ⟨-, h⟩
      rw [Fin.le_def] at h
      simp [prevIdx, Fin.val_last] at h
      omega
    rw [hlast, hlast', add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (i.castSucc ≤ Fin.last j) := Fin.le_last _
    have h2 : (i.castSucc ≤ prevIdx j) := by
      rw [Fin.le_def]; simp [prevIdx]; omega
    have h3 : relTiltHi c pd j i.castSucc = c.carried.vthOldHiA * tiltScaleAt pd i.castSucc := by
      unfold relTiltHi
      rw [ite_eq_right (by simp; omega)]
    simp only [h1, h2, and_true, h3]
  · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, zero_mul, add_zero]

/-- For leaf data in standing with `j ≥ 2`, `(1 - εs) Σ_{k < j - 1} σ_k ≤ σ_{j-2}`. -/
private theorem sigma_sum_le (d : LeafData) (hst : GenStanding d) (hj : 2 ≤ d.j) :
    (1 - d.epsS) * ∑ k ∈ Finset.range (d.j - 1), sigAt d.pd k ≤ sigAt d.pd (d.j - 2) := by
  have h := SchedS1.sum_sigma (sched_S1_rec d hst) (q := d.j - 1) (by omega)
  have hσ : d.S.sigma (d.j - 1) = sigAt d.pd (d.j - 2) := by
    rw [show d.j - 1 = (d.j - 2) + 1 by omega, Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq]
  rw [hσ] at h
  refine le_trans ?_ h
  have hε : 0 ≤ 1 - d.epsS := by
    linarith [Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le d hst]
  refine mul_le_mul_of_nonneg_left ?_ hε
  rw [show d.j - 1 + 1 = (d.j - 1) + 1 by rfl, Finset.sum_range_succ']
  simp only [Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq]
  linarith [S_sigma_nonneg d hst (n := 0) (by omega)]

/-- For leaf data in standing, `E2hiSt ≤ 12 CW Cvth εs σ_{j-1} s_j`. -/
private theorem E2hiSt_le (d : LeafData) (hst : GenStanding d) :
    E2hiSt d.cS d.pd d.j ≤
      12 * d.W.CW * d.W.Cvth * d.epsS * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hε4 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le d hst
  have hCW : 0 ≤ d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 0 ≤ d.W.Cvth := by linarith [hst.hW.Cvth_gt]
  have hσ' : 0 < sigAt d.pd (d.j - 1) := hst.boxFacts.scales.sig _ (by omega)
  have hs : 0 < tiltScaleAt d.pd d.j := hst.boxFacts.scales.tilt _ le_rfl
  rw [E2hiSt_eq d.cS d.pd d.j hj, vthTopHiA_steer_ofLetters d hst]
  rcases Nat.lt_or_ge d.j 2 with hj1 | hj2
  · have hz1 : rhoRatePrev d.cS d.pd d.j = 0 := by
      unfold rhoRatePrev
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right (by rw [Fin.lt_def]; simp [prevIdx]; omega)]
    have hz2 : (∑ k : Fin (d.j + 1), if k < prevIdx d.j then
        omOldMax d.cS.carried * |sigAt d.pd k| else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right (by rw [Fin.lt_def]; simp [prevIdx]; omega)]
    rw [hz1, hz2, zero_mul, add_zero]
    positivity
  · have hrho := rhoRatePrev_le d hst
    have hmix := mixed_step d hst hj2
    have hsep : sigAt d.pd (d.j - 2) ≤ d.epsS * sigAt d.pd (d.j - 1) := by
      have h := (SchedS1.sep (sched_S1_rec d hst) (j := d.j) (by omega) le_rfl).2
      have e1 : d.S.sigma (d.j - 1) = sigAt d.pd (d.j - 2) := by
        rw [show d.j - 1 = (d.j - 2) + 1 by omega,
            Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq]
      have e2 : d.S.sigma d.j = sigAt d.pd (d.j - 1) := by
        have := Leaves.SteerOlderLayersUpperStatement.stC_sigma_eq d (d.j - 1)
        rwa [show d.j - 1 + 1 = d.j by omega] at this
      rw [e1, e2] at h
      exact h
    have hσ'' : 0 ≤ sigAt d.pd (d.j - 2) := (hst.boxFacts.scales.sig _ (by omega)).le
    have hsum : (∑ k : Fin (d.j + 1), if k < prevIdx d.j then
        omOldMax d.cS.carried * |sigAt d.pd k| else 0) ≤
            2 * d.W.CW * (sigAt d.pd (d.j - 2) / (1 - d.epsS)) := by
      have heq : (∑ k : Fin (d.j + 1), if k < prevIdx d.j then
          omOldMax d.cS.carried * |sigAt d.pd k| else 0) =
          omOldMax d.cS.carried * ∑ k ∈ Finset.range (d.j - 1), sigAt d.pd k := by
        have h1 : (∑ k : Fin (d.j + 1), if k < prevIdx d.j then
            omOldMax d.cS.carried * |sigAt d.pd k| else 0) =
            ∑ k ∈ Finset.range (d.j + 1),
                (if k < d.j - 1 then omOldMax d.cS.carried * |sigAt d.pd k| else 0) := by
          rw [Finset.sum_range (fun k ↦
              if k < d.j - 1 then omOldMax d.cS.carried * |sigAt d.pd k| else 0)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk : (k < prevIdx d.j) ↔ (k.val < d.j - 1) := by rw [Fin.lt_def]; simp [prevIdx]
          simp only [hk]
        rw [h1, Finset.mul_sum, ← Finset.sum_filter]
        have hf : (Finset.range (d.j + 1)).filter (fun k ↦ k < d.j - 1) =
            Finset.range (d.j - 1) := by
          grind
        rw [hf]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : 0 ≤ sigAt d.pd k := (hst.boxFacts.scales.sig k (by simp at hk; omega)).le
        rw [abs_of_nonneg hk0]
      rw [heq]
      have h1e : 0 < 1 - d.epsS := by linarith
      have hS : ∑ k ∈ Finset.range (d.j - 1), sigAt d.pd k ≤
          sigAt d.pd (d.j - 2) / (1 - d.epsS) := by
        rw [le_div_iff₀ h1e]; linarith [sigma_sum_le d hst hj2]
      have hS0 : 0 ≤ ∑ k ∈ Finset.range (d.j - 1), sigAt d.pd k :=
        Finset.sum_nonneg fun k hk ↦ (hst.boxFacts.scales.sig k (by simp at hk; omega)).le
      exact mul_le_mul (omOldMax_ofLetters_le d hst) hS hS0 (by positivity)
    have h1e : 0 < 1 - d.epsS := by linarith
    set X := sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j with hX
    have hA : rhoRatePrev d.cS d.pd d.j ≤
        4 * d.W.CW * d.W.Cvth * ((1 + d.epsS) / (1 - d.epsS)) * (d.epsS * X) := by
      refine hrho.trans ?_
      rw [mul_assoc (4 * d.W.CW * d.W.Cvth * ((1 + d.epsS) / (1 - d.epsS)))]
      exact mul_le_mul_of_nonneg_left hmix (by positivity)
    have hB : (∑ k : Fin (d.j + 1), if k < prevIdx d.j then
        omOldMax d.cS.carried * |sigAt d.pd k| else 0) * (2 * d.W.Cvth * tiltScaleAt d.pd d.j) ≤
        2 * d.W.CW * (d.epsS * sigAt d.pd (d.j - 1) / (1 - d.epsS)) *
            (2 * d.W.Cvth * tiltScaleAt d.pd d.j) := by
      refine mul_le_mul_of_nonneg_right (hsum.trans ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_right hsep h1e.le
    have hfrac1 : (1 + d.epsS) / (1 - d.epsS) ≤ 5 / 3 := by rw [div_le_iff₀ h1e]; linarith
    have hfrac2 : d.epsS * sigAt d.pd (d.j - 1) / (1 - d.epsS) ≤
        4 / 3 * (d.epsS * sigAt d.pd (d.j - 1)) := by
      rw [div_le_iff₀ h1e]; nlinarith [mul_pos hεs hσ']
    calc rhoRatePrev d.cS d.pd d.j +
          (∑ k : Fin (d.j + 1), if k <
            prevIdx d.j then omOldMax d.cS.carried * |sigAt d.pd k| else 0) *
            (2 * d.W.Cvth * tiltScaleAt d.pd d.j)
        ≤ 4 * d.W.CW * d.W.Cvth * (5 / 3) * (d.epsS * X) +
          2 * d.W.CW * (4 / 3 * (d.epsS * sigAt d.pd (d.j - 1))) *
            (2 * d.W.Cvth * tiltScaleAt d.pd d.j) := by
            refine add_le_add (hA.trans ?_) (hB.trans ?_)
            · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac1 (by positivity))
                (by positivity)
            · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac2 (by positivity))
                (by positivity)
      _ = 12 * d.W.CW * d.W.Cvth * d.epsS * X := by rw [hX]; ring

/-- For leaf data in standing, `E2hiSt / Γ ≤ 16 CW Cvth εs`. -/
theorem E2hiSt_div_Gam_le (d : LeafData) (hst : GenStanding d) :
    E2hiSt d.cS d.pd d.j / (Readout.stageSetup d.pd d.j).inp.Gam ≤
      16 * d.W.CW * d.W.Cvth * d.epsS := by
  have hj := hst.one_le
  have hεs := hst.hεs
  have hε4 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le d hst
  have hCW : 0 ≤ d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 0 ≤ d.W.Cvth := by linarith [hst.hW.Cvth_gt]
  have hσ' : 0 < sigAt d.pd (d.j - 1) := hst.boxFacts.scales.sig _ (by omega)
  have hs : 0 < tiltScaleAt d.pd d.j := hst.boxFacts.scales.tilt _ le_rfl
  have hG := Gam_ge' d hst
  have hX0 : 0 < sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j := by positivity
  have hG0 : 0 < (Readout.stageSetup d.pd d.j).inp.Gam := lt_of_lt_of_le (by nlinarith) hG
  rw [div_le_iff₀ hG0]
  have hE := E2hiSt_le d hst
  have hCC : 0 ≤ d.W.CW * d.W.Cvth := mul_nonneg hCW hCv
  have hG' : 3 / 4 * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) ≤
      (Readout.stageSetup d.pd d.j).inp.Gam :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hX0.le) hG
  calc E2hiSt d.cS d.pd d.j ≤
        12 * d.W.CW * d.W.Cvth * d.epsS * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j) := hE
    _ = 16 * d.W.CW * d.W.Cvth * d.epsS *
        (3 / 4 * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j)) := by ring
    _ ≤ 16 * d.W.CW * d.W.Cvth * d.epsS * (Readout.stageSetup d.pd d.j).inp.Gam :=
        mul_le_mul_of_nonneg_left hG' (by nlinarith [mul_nonneg hCC hεs.le])

end ChiWInputs
end StageAux
end Skeleton
end AffineCore
