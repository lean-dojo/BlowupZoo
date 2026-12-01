/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.OldTerms.Windows

import AffineCore.Skeleton.Framework.StageAux.TrackLettersRate
import AffineCore.Skeleton.Construction.StageAnalysis.RecoverBCompactSchedAux
import AffineCore.Skeleton.Framework.StageAux.RateSharpLineB
public import AffineCore.Skeleton.Framework.StageAux.BlendGammaOfStanding
import CAS.CEGA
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
# Size of the sharp blend rate

In standing at a later stage, bounds the sharp blend rate `raBlendSharp` of the layer below the
newest by `εs sigma (j - 1) tiltScale` times the constant
`130 CW + 25 CW Cvth + 55 kBlendPrev + H1p` (`raBlendSharp_le`). The bound is put together from the
contributions of the older layers (`old_line_le`, `old_lines_le`), the ceiling `GhiSharpB_le` and
the floor `GloB_floor`, each evaluated from the blend box constants of the leaf datum.
-/

public section

noncomputable section

open Set

namespace AffineCore.Skeleton.StageAux.RaBlendSharpSize

open Leaves Protocol BoxesGeneric BlendRates BlendAcoefRate TrackLettersOfStanding TrackLettersRate

/-- In standing, the assumed tolerance `aOldTolA` for the older gradient amplitudes lies in
`[0, 1/2]`. -/
private theorem aOldTolA_window (d : LeafData) (hst : GenStanding d) :
    0 ≤ d.cB.carried.aOldTolA ∧ d.cB.carried.aOldTolA ≤ 1 / 2 := by
  have h : d.cB.carried.aOldTolA = 2 * d.eps := by rw [cB_eq d hst]; rfl
  have h4 : d.eps ≤ 1 / 4 := (hst.hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  rw [h]
  exact ⟨by linarith [hst.hε.le], by linarith⟩

/-- In standing, the rate `Gam` of every layer below the layer under the newest is at most
`εs tiltScale sigma (j - 1)`. -/
private theorem P_Gam_old_le (d : LeafData) (hst : GenStanding d) (kk : Fin (d.j + 1))
    (hk : kk < prevIdx d.j) :
    |(setupAt d.pd d.j).P.Gam kk| ≤ d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1)) := by
  have hj := hst.one_le
  have hk' : kk.val + 2 ≤ d.j := by rw [Fin.lt_def] at hk; simp [prevIdx] at hk; omega
  have h1 : (setupAt d.pd d.j).P.Gam kk = (Readout.inputs d.pd kk.val).Gam := by
    have := ReadoutDict.stageOut_P_Gam_eq d.pd d.j kk.val kk.isLt
    rw [(Bridge.stage_times_eq d.pd d.j).2.2.2.2.2.2] at this
    exact this
  have h2 : (Readout.inputs d.pd kk.val).Gam =
      d.S.sigma kk.val * Real.sin (d.S.sTilt d.P d.N1 d.k (kk.val + 1)) := by
    rw [← Gam_succ_eq d kk.val]
    exact (ReadoutDict.readout_Gam_succ d.W d.P d.N1 d.k kk.val).symm
  rw [h1, h2]
  have hσ0 : 0 ≤ d.S.sigma kk.val := (hst.hH.sigma_pos kk.val (by omega)).le
  have hmono : d.S.sigma kk.val ≤ d.S.sigma (kk.val + 1) :=
    RecoverGTop.sigmaClock_mono d hst (p := kk.val) (q := kk.val + 1) (by omega) (by omega)
  have hs := (sigAt_old_le d hst kk hk).2
  rw [Construction.StageAnalysis.RecoverBCompactSchedAux.rbcs_sigAt_eq] at hs
  rw [abs_mul, abs_of_nonneg hσ0]
  calc d.S.sigma kk.val * |Real.sin (d.S.sTilt d.P d.N1 d.k (kk.val + 1))|
      ≤ d.S.sigma kk.val * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hσ0
    _ ≤ d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1)) := by
      rw [mul_one]; exact hmono.trans hs

/-- In standing, the upper band `vthOldHiA` for the older relative tilts is nonnegative. -/
private theorem vthOldHiA_nonneg (d : LeafData) (hst : GenStanding d) :
    0 ≤ d.cB.carried.vthOldHiA := by
  rw [vthOldHiA_val d hst]; linarith [hst.hW.Cvth_gt]

/-- In standing, the angle caps `thetaCapB` of the blend are nonnegative. -/
private theorem thetaCapB_nonneg (d : LeafData) (hst : GenStanding d) (kk : Fin (d.j + 1)) :
    0 ≤ thetaCapB d.cG d.cB d.pd d.j kk := by
  unfold thetaCapB
  exact add_nonneg (oldTiltSumB_nonneg d.cB d.pd d.j (vthOldHiA_nonneg d hst)
    (fun l hl ↦ (tiltScaleAt_pos_all d hst l hl).le) kk) (vthTopCap_window d hst).1

/-- In standing, the sharp old rotation rate bound `rhoOldRateSharpB` is nonnegative. -/
private theorem rhoOldRateSharpB_zero_nonneg (d : LeafData) (hst : GenStanding d) :
    0 ≤ rhoOldRateSharpB d.cB d.pd d.j 0 :=
  rhoOldRateSharpB_nonneg d.cB d.pd d.j
    (fun i hi ↦ (sigAt_old_le d hst ⟨i, by omega⟩ (by rw [Fin.lt_def]; simp [prevIdx]; omega)).1.le)
    (vthOldHiA_nonneg d hst) (fun l hl ↦ (tiltScaleAt_pos_all d hst l hl).le) le_rfl

/-- In standing, the contribution of one older layer `kk` to the sharp blend rate is at most an
explicit multiple of `sigAt kk ^ 2` built from the blend box constants. -/
private theorem old_line_le (d : LeafData) (hst : GenStanding d) (kk : Fin (d.j + 1))
    (hk : kk < prevIdx d.j) :
    AcapB d.cB d.pd d.j kk * (omegaB d.P d.pd d.j kk * thetaCapB d.cG d.cB d.pd d.j kk +
        alphaSharpB d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) kk *
          thetaCapB d.cG d.cB d.pd d.j kk +
        sigDiffCapB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) kk) ≤
      (sigAt d.pd kk.val * thetaCapB d.cG d.cB d.pd d.j kk) *
          (2 * (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) ^ 2 * d.P.H1p +
            3 / 2 * rhoOldRateSharpB d.cB d.pd d.j 0 *
              (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) +
            3 * gOldCeilB d.cB d.pd d.j * omOldAbsB d.cB) +
        sigAt d.pd kk.val ^ 2 *
          (3 / 2 * (rhoOldRateSharpB d.cB d.pd d.j 0 +
            SigCapSharpB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)))) := by
  set σ := sigAt d.pd (d.j - 1)
  set s := tiltScaleAt d.pd d.j
  set ε := d.epsS
  set Wp := d.cB.omPrevR * sigAt d.pd (d.j - 1)
  set X := ε * (s * σ) with hXdef
  set ρ0 := rhoOldRateSharpB d.cB d.pd d.j 0
  set G := gOldCeilB d.cB d.pd d.j
  set Om := omOldAbsB d.cB
  set SC := SigCapSharpB d.cG d.cB d.pd d.j Wp
  set θ := thetaCapB d.cG d.cB d.pd d.j kk
  set σk := sigAt d.pd kk.val
  have hkp : kk ≠ prevIdx d.j := ne_of_lt hk
  obtain ⟨hσk0, hσk⟩ := sigAt_old_le d hst kk hk
  have hθ0 : 0 ≤ θ := thetaCapB_nonneg d hst kk
  obtain ⟨haO0, haO⟩ := aOldTolA_window d hst
  obtain ⟨hom0, -⟩ := RateSharpSched.omOldAbsB_le d hst
  obtain ⟨hg0, -⟩ := gOldCeilB_le d hst
  obtain ⟨hSC0, -⟩ := SigCapSharpB_le d hst
  have hρ00 : 0 ≤ ρ0 := rhoOldRateSharpB_zero_nonneg d hst
  have hH1 : 0 ≤ d.P.H1p := (abs_nonneg _).trans (hst.hP.eta_deriv_bound 0)
  have hX0 : 0 ≤ X := by
    rw [hXdef]; exact mul_nonneg hst.hεs.le
        (mul_nonneg (scale_window d hst).1.le (sigAt_prev_pos d hst).le)
  have hAcap : AcapB d.cB d.pd d.j kk = (1 + d.cB.carried.aOldTolA) * σk ^ 2 := by
    unfold AcapB; rw [ite_eq_right hkp]
  have hω : omegaB d.P d.pd d.j kk ≤ X * d.P.H1p := by
    unfold omegaB; rw [ite_eq_right hkp]
    exact mul_le_mul_of_nonneg_right (P_Gam_old_le d hst kk hk) hH1
  have hω0 : 0 ≤ omegaB d.P d.pd d.j kk := by unfold omegaB; rw [ite_eq_right hkp]; positivity
  have hα : alphaSharpB d.cB d.pd d.j Wp kk =
      ρ0 + G * (Om * σk) / ((1 - d.cB.carried.aOldTolA) * σk ^ 2) := by
    unfold alphaSharpB WcapB LfloorB; rw [ite_eq_right hkp, ite_eq_right hkp]
  have hD : sigDiffCapB d.cG d.cB d.pd d.j Wp kk = ρ0 + SC := by
    unfold sigDiffCapB; rw [ite_eq_right hkp]
  have h1a : 0 < 1 - d.cB.carried.aOldTolA := by linarith
  have hratio : (1 + d.cB.carried.aOldTolA) / (1 - d.cB.carried.aOldTolA) ≤ 3 := by cega
  have h1p : 1 + d.cB.carried.aOldTolA ≤ 3 / 2 := by linarith
  rw [hAcap, hα, hD]
  have hσkne : σk ≠ 0 := hσk0.ne'
  have hαprod : (1 + d.cB.carried.aOldTolA) * σk ^ 2 *
      ((ρ0 + G * (Om * σk) / ((1 - d.cB.carried.aOldTolA) * σk ^ 2)) * θ) =
      (1 + d.cB.carried.aOldTolA) * ρ0 * σk * (σk * θ) +
        (1 + d.cB.carried.aOldTolA) / (1 - d.cB.carried.aOldTolA) * G * Om * (σk * θ) := by grind
  have hσkθ0 : 0 ≤ σk * θ := mul_nonneg hσk0.le hθ0
  have hT1 : (1 + d.cB.carried.aOldTolA) * σk ^ 2 * (omegaB d.P d.pd d.j kk * θ) ≤
      (σk * θ) * (2 * X ^ 2 * d.P.H1p) := by
    have e : (1 + d.cB.carried.aOldTolA) * σk ^ 2 * (omegaB d.P d.pd d.j kk * θ) =
        (σk * θ) * ((1 + d.cB.carried.aOldTolA) * (σk * omegaB d.P d.pd d.j kk)) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hσkθ0
    have hso : σk * omegaB d.P d.pd d.j kk ≤ X * (X * d.P.H1p) := mul_le_mul hσk hω hω0 hX0
    have hso' : σk * omegaB d.P d.pd d.j kk ≤ X ^ 2 * d.P.H1p := by linarith
    have hXX : 0 ≤ X ^ 2 * d.P.H1p := mul_nonneg (sq_nonneg X) hH1
    calc (1 + d.cB.carried.aOldTolA) * (σk * omegaB d.P d.pd d.j kk) ≤ 3 / 2 * (X ^ 2 * d.P.H1p) :=
          mul_le_mul h1p hso' (mul_nonneg hσk0.le hω0) (by norm_num)
      _ ≤ 2 * X ^ 2 * d.P.H1p := by linarith
  have hT2 : (1 + d.cB.carried.aOldTolA) * σk ^ 2 *
      ((ρ0 + G * (Om * σk) / ((1 - d.cB.carried.aOldTolA) * σk ^ 2)) * θ) ≤
      (σk * θ) * (3 / 2 * ρ0 * X + 3 * G * Om) := by
    rw [hαprod]
    have hA1 : (1 + d.cB.carried.aOldTolA) * ρ0 * σk * (σk * θ) ≤ 3 / 2 * ρ0 * X * (σk * θ) := by
      refine mul_le_mul_of_nonneg_right ?_ hσkθ0
      have hρσ : 0 ≤ ρ0 * σk := mul_nonneg hρ00 hσk0.le
      calc (1 + d.cB.carried.aOldTolA) * ρ0 * σk =
            (1 + d.cB.carried.aOldTolA) * (ρ0 * σk) := by ring
        _ ≤ 3 / 2 * (ρ0 * σk) := mul_le_mul_of_nonneg_right h1p hρσ
        _ ≤ 3 / 2 * (ρ0 * X) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσk hρ00) (by norm_num)
        _ = 3 / 2 * ρ0 * X := by ring
    have hA2 : (1 + d.cB.carried.aOldTolA) / (1 - d.cB.carried.aOldTolA) * G * Om * (σk * θ) ≤
        3 * G * Om * (σk * θ) := by
      have h0 : 0 ≤ G * Om * (σk * θ) := mul_nonneg (mul_nonneg hg0 hom0) hσkθ0
      calc (1 + d.cB.carried.aOldTolA) / (1 - d.cB.carried.aOldTolA) * G * Om * (σk * θ)
          = (1 + d.cB.carried.aOldTolA) / (1 - d.cB.carried.aOldTolA) *
            (G * Om * (σk * θ)) := by ring
        _ ≤ 3 * (G * Om * (σk * θ)) := mul_le_mul_of_nonneg_right hratio h0
        _ = 3 * G * Om * (σk * θ) := by ring
    calc _ ≤ 3 / 2 * ρ0 * X * (σk * θ) + 3 * G * Om * (σk * θ) := add_le_add hA1 hA2
      _ = (σk * θ) * (3 / 2 * ρ0 * X + 3 * G * Om) := by ring
  have hT3 : (1 + d.cB.carried.aOldTolA) * σk ^ 2 * (ρ0 + SC) ≤ σk ^ 2 * (3 / 2 * (ρ0 + SC)) := by
    have h0 : 0 ≤ σk ^ 2 * (ρ0 + SC) := mul_nonneg (sq_nonneg _) (add_nonneg hρ00 hSC0)
    calc (1 + d.cB.carried.aOldTolA) * σk ^ 2 * (ρ0 + SC) =
          (1 + d.cB.carried.aOldTolA) * (σk ^ 2 * (ρ0 + SC)) := by ring
      _ ≤ 3 / 2 * (σk ^ 2 * (ρ0 + SC)) := mul_le_mul_of_nonneg_right h1p h0
      _ = σk ^ 2 * (3 / 2 * (ρ0 + SC)) := by ring
  have hsplit : (1 + d.cB.carried.aOldTolA) * σk ^ 2 *
      (omegaB d.P d.pd d.j kk * θ +
        (ρ0 + G * (Om * σk) / ((1 - d.cB.carried.aOldTolA) * σk ^ 2)) * θ + (ρ0 + SC)) =
      (1 + d.cB.carried.aOldTolA) * σk ^ 2 * (omegaB d.P d.pd d.j kk * θ) +
      (1 + d.cB.carried.aOldTolA) * σk ^ 2 *
        ((ρ0 + G * (Om * σk) / ((1 - d.cB.carried.aOldTolA) * σk ^ 2)) * θ) +
      (1 + d.cB.carried.aOldTolA) * σk ^ 2 * (ρ0 + SC) := by ring
  rw [hsplit]
  linarith [hT1, hT2, hT3]

/-- In standing, the summed contribution of the older layers to the sharp blend rate is at most the
same explicit bound with `sigAt kk ^ 2` summed into `εs sigma (j - 1)^2 tiltScale`. -/
private theorem old_lines_le (d : LeafData) (hst : GenStanding d) :
    (∑ kk : Fin (d.j + 1), if kk < prevIdx d.j then
      AcapB d.cB d.pd d.j kk * (omegaB d.P d.pd d.j kk * thetaCapB d.cG d.cB d.pd d.j kk +
        alphaSharpB d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) kk *
          thetaCapB d.cG d.cB d.pd d.j kk +
        sigDiffCapB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) kk) else 0) ≤
      4 / 3 * (d.epsS * (sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j)) *
          (2 * (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) ^ 2 * d.P.H1p +
            3 / 2 * rhoOldRateSharpB d.cB d.pd d.j 0 *
              (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) +
            3 * gOldCeilB d.cB d.pd d.j * omOldAbsB d.cB) +
        d.epsS * (sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j) *
          (3 / 2 * (rhoOldRateSharpB d.cB d.pd d.j 0 +
            SigCapSharpB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)))) := by
  set A := 2 * (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) ^ 2 * d.P.H1p +
      3 / 2 * rhoOldRateSharpB d.cB d.pd d.j 0 *
        (d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1))) +
      3 * gOldCeilB d.cB d.pd d.j * omOldAbsB d.cB with hAdef
  set B := 3 / 2 * (rhoOldRateSharpB d.cB d.pd d.j 0 +
      SigCapSharpB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1))) with hBdef
  have hH1 : 0 ≤ d.P.H1p := (abs_nonneg _).trans (hst.hP.eta_deriv_bound 0)
  have hX0 : 0 ≤ d.epsS * (tiltScaleAt d.pd d.j * sigAt d.pd (d.j - 1)) :=
    mul_nonneg hst.hεs.le (mul_nonneg (scale_window d hst).1.le (sigAt_prev_pos d hst).le)
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    refine add_nonneg (add_nonneg (by positivity) ?_) ?_
    · exact mul_nonneg (mul_nonneg (by norm_num) (rhoOldRateSharpB_zero_nonneg d hst)) hX0
    · exact mul_nonneg (mul_nonneg (by norm_num) (gOldCeilB_le d hst).1)
          (RateSharpSched.omOldAbsB_le d hst).1
  have hB0 : 0 ≤ B := by
    rw [hBdef]; exact mul_nonneg (by norm_num)
        (add_nonneg (rhoOldRateSharpB_zero_nonneg d hst) (SigCapSharpB_le d hst).1)
  have hper : ∀ kk : Fin (d.j + 1),
      (if kk < prevIdx d.j then
        AcapB d.cB d.pd d.j kk * (omegaB d.P d.pd d.j kk * thetaCapB d.cG d.cB d.pd d.j kk +
          alphaSharpB d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) kk *
            thetaCapB d.cG d.cB d.pd d.j kk +
          sigDiffCapB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) kk) else 0) ≤
      (if kk < prevIdx d.j then sigAt d.pd kk.val * thetaCapB d.cG d.cB d.pd d.j kk else 0) * A +
        (if kk < prevIdx d.j then sigAt d.pd kk.val ^ 2 else 0) * B := by
    intro kk
    split_ifs with hk
    · exact old_line_le d hst kk hk
    · simp
  refine (Finset.sum_le_sum fun kk _ ↦ hper kk).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have h1 := sum_sigma_thetaCap_le d hst
  have h2 := sum_sigma_sq_old_le d hst
  have := mul_le_mul_of_nonneg_right h1 hA0
  have := mul_le_mul_of_nonneg_right h2 hB0
  linarith

/-- In standing, the sharp ceiling `GhiSharpB` of the blend is at most
`εs sigma (j - 1)^3 tiltScale^2` times an explicit polynomial in the letters and `εs`. -/
private theorem GhiSharpB_le (d : LeafData) (hst : GenStanding d) :
    GhiSharpB d.P d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) ≤
      d.epsS * sigAt d.pd (d.j - 1) ^ 3 * tiltScaleAt d.pd d.j ^ 2 *
        (d.epsS * (23 / 5 * d.W.CW * d.W.Cvth * d.epsS + 21 / 8 * d.W.CW +
          25 / 16 * d.L.kBlendPrev * tiltScaleAt d.pd d.j) +
          3 / 2 * (5 / 4 * d.epsS * (23 / 5 * d.W.CW * d.W.Cvth + 4 * d.L.kBlendPrev) +
            (25 / 16 * d.L.kBlendPrev + 12 * d.W.CW * d.W.Cvth * d.epsS + 7 / 2 * d.W.CW)) +
          (8 / 3 * d.epsS ^ 2 * tiltScaleAt d.pd d.j * d.P.H1p +
            46 / 5 * d.W.CW * d.W.Cvth * d.epsS ^ 3 * tiltScaleAt d.pd d.j + 16 * d.W.CW * d.epsS +
            3 / 2 * d.epsS * (23 / 5 * d.W.CW * d.W.Cvth * d.epsS +
              (23 / 5 * d.W.CW * d.W.Cvth * d.epsS + 21 / 8 * d.W.CW + 25 / 16 * d.L.kBlendPrev *
                tiltScaleAt d.pd d.j)))) := by
  have hj := hst.one_le
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  have hσ := sigAt_prev_pos d hst
  have hε0 : 0 ≤ d.epsS := hst.hεs.le
  set σ := sigAt d.pd (d.j - 1)
  set s := tiltScaleAt d.pd d.j
  set ε := d.epsS
  set Wp := d.cB.omPrevR * sigAt d.pd (d.j - 1)
  set X := ε * (s * σ) with hXdef
  set ρ0 := rhoOldRateSharpB d.cB d.pd d.j 0
  set G := gOldCeilB d.cB d.pd d.j
  set Om := omOldAbsB d.cB
  set SC := SigCapSharpB d.cG d.cB d.pd d.j Wp
  set PSC := 23 / 5 * d.W.CW * d.W.Cvth * ε + 21 / 8 * d.W.CW +
      25 / 16 * d.L.kBlendPrev * s with hPSCdef
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  obtain ⟨_, hA0⟩ := A0_le d hst
  obtain ⟨hSC0, hSC⟩ := SigCapSharpB_le d hst
  obtain ⟨hom0, hom⟩ := RateSharpSched.omOldAbsB_le d hst
  obtain ⟨_, hg⟩ := gOldCeilB_le d hst
  have hρ0 := rhoOldRateSharpB_le d hst (Vv := 0) le_rfl
  have hρ0' : ρ0 ≤ 23 / 5 * d.W.CW * d.W.Cvth * ε * X := by linarith
  have hpar := parent_line_le d hst
  have hold := old_lines_le d hst
  unfold GhiSharpB
  rw [sum_lt_last_eq hj]
  have hT0 : |(setupAt d.pd d.j).P.A0| * SC ≤ ε * (σ ^ 2 * s) * (ε * σ * s * PSC) :=
    mul_le_mul hA0 hSC hSC0 (by positivity)
  have hG2 : G * Om ≤ 2 * (ε * (σ ^ 2 * s)) * (2 * d.W.CW) := mul_le_mul hg hom hom0 (by positivity)
  have hO1 : 4 / 3 * (ε * (σ * s)) * (2 * X ^ 2 * d.P.H1p + 3 / 2 * ρ0 * X + 3 * G * Om) ≤
      ε * σ ^ 3 * s ^ 2 * (8 / 3 * ε ^ 2 * s * d.P.H1p + 46 / 5 * d.W.CW * d.W.Cvth * ε ^
        3 * s + 16 * d.W.CW * ε) := by
    have e1 : 4 / 3 * (ε * (σ * s)) * (2 * X ^ 2 * d.P.H1p) =
        ε * σ ^ 3 * s ^ 2 * (8 / 3 * ε ^ 2 * s * d.P.H1p) := by
      ring
    have e2 : 4 / 3 * (ε * (σ * s)) * (3 / 2 * (23 / 5 * d.W.CW * d.W.Cvth * ε * X) * X) =
        ε * σ ^ 3 * s ^ 2 * (46 / 5 * d.W.CW * d.W.Cvth * ε ^ 3 * s) := by rw [hXdef]; ring
    have e3 : 4 / 3 * (ε * (σ * s)) * (3 * (2 * (ε * (σ ^ 2 * s)) * (2 * d.W.CW))) =
        ε * σ ^ 3 * s ^ 2 * (16 * d.W.CW * ε) := by ring
    have hεσs : 0 ≤ 4 / 3 * (ε * (σ * s)) := by positivity
    have i2 : 3 / 2 * ρ0 * X ≤ 3 / 2 * (23 / 5 * d.W.CW * d.W.Cvth * ε * X) * X := by
      have := mul_le_mul_of_nonneg_right hρ0' hX0
      linarith
    calc 4 / 3 * (ε * (σ * s)) * (2 * X ^ 2 * d.P.H1p + 3 / 2 * ρ0 * X + 3 * G * Om)
        ≤ 4 / 3 * (ε * (σ * s)) *
          (2 * X ^ 2 * d.P.H1p + 3 / 2 * (23 / 5 * d.W.CW * d.W.Cvth * ε * X) * X +
            3 * (2 * (ε * (σ ^ 2 * s)) * (2 * d.W.CW))) := by
          refine mul_le_mul_of_nonneg_left ?_ hεσs; linarith
      _ = _ := by rw [mul_add, mul_add, e1, e2, e3]; ring
  have hO2 : ε * (σ ^ 2 * s) * (3 / 2 * (ρ0 + SC)) ≤
      ε * σ ^ 3 * s ^ 2 * (3 / 2 * ε * (23 / 5 * d.W.CW * d.W.Cvth * ε + PSC)) := by
    have i : ρ0 + SC ≤ ε * σ * s * (23 / 5 * d.W.CW * d.W.Cvth * ε + PSC) := by grind
    calc ε * (σ ^ 2 * s) * (3 / 2 * (ρ0 + SC)) ≤
          ε * (σ ^ 2 * s) * (3 / 2 * (ε * σ * s * (23 / 5 * d.W.CW * d.W.Cvth * ε + PSC))) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hsum := hold.trans (add_le_add hO1 hO2)
  have e0 : ε * (σ ^ 2 * s) * (ε * σ * s * PSC) = ε * σ ^ 3 * s ^ 2 * (ε * PSC) := by ring
  have epar : 3 / 2 * (ε * σ ^ 3 * s ^ 2) *
      (5 / 4 * ε * (23 / 5 * d.W.CW * d.W.Cvth + 4 * d.L.kBlendPrev) +
        (25 / 16 * d.L.kBlendPrev + 12 * d.W.CW * d.W.Cvth * ε + 7 / 2 * d.W.CW)) =
      ε * σ ^ 3 * s ^ 2 * (3 / 2 * (5 / 4 * ε * (23 / 5 * d.W.CW * d.W.Cvth + 4 * d.L.kBlendPrev) +
        (25 / 16 * d.L.kBlendPrev + 12 * d.W.CW * d.W.Cvth * ε + 7 / 2 * d.W.CW))) := by ring
  have htot := add_le_add hT0 (add_le_add hsum hpar)
  refine htot.trans (le_of_eq ?_)
  rw [e0, epar, hPSCdef]
  ring

/-- In standing, the blend floor `GloB` is positive and at least
`sigma (j - 1)^2 tiltScale / 19`. -/
private theorem GloB_floor (d : LeafData) (hst : GenStanding d) :
    0 < GloB d.cG d.cB d.pd d.j ∧
      sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j ≤ 19 * GloB d.cG d.cB d.pd d.j := by
  obtain ⟨hs0, _, _⟩ := scale_window d hst
  have hσ := sigAt_prev_pos d hst
  have hG := GloB_ge d hst
  rw [Gam_eq_sigma_mul_sin d hst] at hG
  have hsin := BlendGammaOfStanding.sin_scale_ge' d hst
  have h1 : sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j ≤ 19 * GloB d.cG d.cB d.pd d.j := by
    nlinarith
  refine ⟨?_, h1⟩
  have : 0 < sigAt d.pd (d.j - 1) ^ 2 * tiltScaleAt d.pd d.j := by positivity
  linarith

/-- In standing, the sharp blend rate is at most
`εs sigma (j - 1) tiltScale (130 CW + 25 CW Cvth + 55 kBlendPrev + H1p)`. -/
theorem raBlendSharp_le (d : LeafData) (hst : GenStanding d) :
    raBlendSharp d.P d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) ≤
      d.epsS * sigAt d.pd (d.j - 1) * tiltScaleAt d.pd d.j *
        (130 * d.W.CW + 25 * d.W.CW * d.W.Cvth + 55 * d.L.kBlendPrev + 1 * d.P.H1p) := by
  obtain ⟨hs0, hsε, h28⟩ := scale_window d hst
  have hσ := sigAt_prev_pos d hst
  have hε0 : 0 ≤ d.epsS := hst.hεs.le
  have hCW := (CW_pos d hst).le
  have hCv : 0 ≤ d.W.Cvth := by linarith [hst.hW.Cvth_gt]
  have hH1 : 0 ≤ d.P.H1p := (abs_nonneg _).trans (hst.hP.eta_deriv_bound 0)
  have hkBP : 0 ≤ d.L.kBlendPrev := hst.hL.kBlendPrev_pos.le
  obtain ⟨hG0, hGfl⟩ := GloB_floor d hst
  have hGhi := GhiSharpB_le d hst
  have hR := RhoCapSharpB_le d hst
  set σ := sigAt d.pd (d.j - 1)
  set s := tiltScaleAt d.pd d.j with hsdef
  set ε := d.epsS with hεdef
  set Q := ε * (23 / 5 * d.W.CW * d.W.Cvth * ε + 21 / 8 * d.W.CW + 25 / 16 * d.L.kBlendPrev * s) +
      3 / 2 * (5 / 4 * ε * (23 / 5 * d.W.CW * d.W.Cvth + 4 * d.L.kBlendPrev) +
        (25 / 16 * d.L.kBlendPrev + 12 * d.W.CW * d.W.Cvth * ε + 7 / 2 * d.W.CW)) +
      (8 / 3 * ε ^ 2 * s * d.P.H1p + 46 / 5 * d.W.CW * d.W.Cvth * ε ^ 3 * s + 16 * d.W.CW * ε +
        3 / 2 * ε * (23 / 5 * d.W.CW * d.W.Cvth * ε +
          (23 / 5 * d.W.CW * d.W.Cvth * ε + 21 / 8 * d.W.CW +
            25 / 16 * d.L.kBlendPrev * s))) with hQdef
  set PR := 23 / 5 * d.W.CW * d.W.Cvth * ε + 21 / 8 * d.W.CW + 5 / 4 * d.L.kBlendPrev with hPRdef
  have hdiv : GhiSharpB d.P d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) /
      GloB d.cG d.cB d.pd d.j ≤
      19 * (ε * σ * s) * Q := by
    rw [div_le_iff₀ hG0]
    have h1 : GhiSharpB d.P d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) ≤
        ε * σ ^ 3 * s ^ 2 * Q := hGhi
    have h2 : ε * σ ^ 3 * s ^ 2 * Q = (ε * σ * s) * Q * (σ ^ 2 * s) := by ring
    rw [h2] at h1
    have h3 : (ε * σ * s) * Q * (σ ^ 2 * s) ≤ (ε * σ * s) * Q * (19 * GloB d.cG d.cB d.pd d.j) :=
      mul_le_mul_of_nonneg_left hGfl (by positivity)
    calc _ ≤ _ := h1.trans h3
      _ = 19 * (ε * σ * s) * Q * GloB d.cG d.cB d.pd d.j := by ring
  have htot : raBlendSharp d.P d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) ≤
      (ε * σ * s) * (19 * Q + PR) := by
    unfold raBlendSharp
    have hR' : RhoCapSharpB d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) ≤
        ε * σ * s * PR := hR
    have := add_le_add hdiv hR'
    linarith
  have hε28 : ε ≤ 1 / 28 := by rw [hεdef]; linarith
  have hs28 : s ≤ 1 / 28 := by rw [hsdef]; linarith
  have hpoly : 19 * Q + PR ≤ 130 * d.W.CW + 25 * d.W.CW * d.W.Cvth + 55 * d.L.kBlendPrev +
      1 * d.P.H1p := by
    rw [hQdef, hPRdef]
    have hCWCv : 0 ≤ d.W.CW * d.W.Cvth := mul_nonneg hCW hCv
    have hεs : ε * s ≤ 1 / 784 := by cega
    have hε2 : ε ^ 2 ≤ 1 / 784 := by cega
    have hε2s : ε ^ 2 * s ≤ 1 / 784 := by cega
    have hε3s : ε ^ 3 * s ≤ 1 / 784 := by cega
    have m1 : d.W.CW * ε ≤ d.W.CW * (1 / 28) := mul_le_mul_of_nonneg_left hε28 hCW
    have m2 : d.W.CW * d.W.Cvth * ε ≤ d.W.CW * d.W.Cvth * (1 / 28) :=
      mul_le_mul_of_nonneg_left hε28 hCWCv
    have m3 : d.W.CW * d.W.Cvth * ε ^ 2 ≤ d.W.CW * d.W.Cvth * (1 / 784) :=
      mul_le_mul_of_nonneg_left hε2 hCWCv
    have m4 : d.W.CW * d.W.Cvth * (ε ^ 3 * s) ≤ d.W.CW * d.W.Cvth * (1 / 784) :=
      mul_le_mul_of_nonneg_left hε3s hCWCv
    have m5 : d.L.kBlendPrev * ε ≤ d.L.kBlendPrev * (1 / 28) := mul_le_mul_of_nonneg_left hε28 hkBP
    have m6 : d.L.kBlendPrev * s ≤ d.L.kBlendPrev * (1 / 28) := mul_le_mul_of_nonneg_left hs28 hkBP
    have m7 : d.L.kBlendPrev * (ε * s) ≤ d.L.kBlendPrev * (1 / 784) :=
      mul_le_mul_of_nonneg_left hεs hkBP
    have m8 : d.P.H1p * (ε ^ 2 * s) ≤ d.P.H1p * (1 / 784) := mul_le_mul_of_nonneg_left hε2s hH1
    linarith [m1, m2, m3, m4, m5, m6, m7, m8]
  calc raBlendSharp d.P d.cG d.cB d.pd d.j (d.cB.omPrevR * sigAt d.pd (d.j - 1)) ≤
        (ε * σ * s) * (19 * Q + PR) := htot
    _ ≤ (ε * σ * s) * (130 * d.W.CW + 25 * d.W.CW * d.W.Cvth + 55 * d.L.kBlendPrev + 1 * d.P.H1p) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = _ := by ring

end AffineCore.Skeleton.StageAux.RaBlendSharpSize

end
