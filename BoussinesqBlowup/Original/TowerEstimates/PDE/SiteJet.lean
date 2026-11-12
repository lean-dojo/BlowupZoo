/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic

import BoussinesqBlowup.Original.Layer.Objects
public import BoussinesqBlowup.Original.TowerData.Base
import CAS.CEGA
import BoussinesqBlowup.Original.Lit.PotentialTheory
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation
import Mathlib.Algebra.Order.Archimedean.Real.Hom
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
import Mathlib.RingTheory.SimpleRing.Principal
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
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# The site jet row

`R1primeRow_above` gives the site jet row `R1primeRow`: once the frequency is large, each built
layer vanishes at the origin with its velocity and vorticity gradient, so it does not disturb the
site. Above a frequency threshold, each layer built under the stage and gauge hypotheses has
differentiable temperature and velocity, both zero at the origin (`R1primeRow_above_auxStruct`),
because the Biot-Savart velocity of a smooth, compactly supported, even vorticity vanishes at the
origin (`R1primeRow_above_auxBS0`).
-/

public section

noncomputable section
open Real Set MeasureTheory Finset

namespace BoussinesqBlowup
namespace TowerEstimates

open Layer Tower

/-- For a layer of a tower realised by the recipe `R`, the stored frequency, wave vector,
temperature amplitude and vorticity amplitude are those of `R`, with the sign convention of the
tower. -/
private theorem R1primeRow_above_auxKin {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr)
    (i : ℕ) (hi : 1 ≤ i)
    (s t' : ℝ) (R : RecipeKin κ (T'.P i).M (T'.bg i s)) (hK : T'.IsKinOn i s R)
    (ht' : t' ∈ Icc (T'.tIn i) s) :
    T'.N i = (T'.P i).N ∧
    T'.xi i t' = R.xi (T'.P i).N t' ∧
    T'.Theta i t' = -(R.Theta (Layer.ramp Pr (T'.bg i s) (T'.N (i - 1))) (T'.P i).thetaSeed t') ∧
    T'.Omega i t' = -(R.Omega (T'.P i).N (Layer.ramp Pr (T'.bg i s) (T'.N (i - 1)))
      (T'.P i).thetaSeed t') := by
  have hi0 : i ≠ 0 := by omega
  have hle : T'.tIn i ≤ s := ht'.1.trans ht'.2
  have htIn : T'.tIn i ∈ Icc (T'.tIn i) s := left_mem_Icc.2 hle
  have hN : T'.N i = (T'.P i).N := by simp [TowerData.N, hi0]
  have hgrowth : R.growth t' = T'.growth i t' := by
    change R.Rhat t' (T'.tIn i) (e 0) 0 = T'.Rhat i t' (T'.tIn i) (e 0) 0
    rw [hK.Rhat_eq _ htIn _ ht']
  have hwhat : R.whatD t' = T'.whatD i t' := by
    change R.Rhat t' (T'.tIn i) (e 0) 1 = T'.Rhat i t' (T'.tIn i) (e 0) 1
    rw [hK.Rhat_eq _ htIn _ ht']
  have hramp : Layer.ramp Pr (T'.bg i s) (T'.N (i - 1)) t' = T'.ramp i t' := rfl
  have hX : R.X t' = T'.X i t' := funext (hK.X_eq t' ht')
  have hxiN : R.xiN t' = T'.xiN i t' := by
    have h := fderiv_poly_eval_zero_e (R.Xt t')
    have h0 : pd 0 (T'.X i t') 0 = R.xiN t' 0 := by rw [← hX]; exact h.1
    have h1 : pd 1 (T'.X i t') 0 = R.xiN t' 1 := by rw [← hX]; exact h.2
    unfold TowerData.xiN
    rw [ite_eq_right hi0, h0, h1]
    exact eq_smul_e_add_smul_e _
  have hTh : (T'.bg i s).Th (T'.tIn i) = (T'.bg i (T'.tIn i)).Th (T'.tIn i) := by
    change T'.Thlt i (min (T'.tIn i) s) = T'.Thlt i (min (T'.tIn i) (T'.tIn i))
    rw [min_eq_left hle, min_self]
  have hAflat : (T'.bg i s).Aflat = T'.Aflat4 i := by
    change ‖(T'.bg i s).G (T'.tIn i)‖ = ‖(T'.bg i (T'.tIn i)).G (T'.tIn i)‖
    simp only [Background.G, hTh]
  have hnu : (T'.bg i s).nu κ (T'.P i).N = T'.nu i := by
    unfold Background.nu TowerData.nu; rw [hAflat, hN]
  refine ⟨hN, ?_, ?_, ?_⟩
  · change T'.N i • T'.xiN i t' = (T'.P i).N • R.xiN t'
    rw [hN, hxiN]
  · unfold TowerData.Theta RecipeKin.Theta TowerData.sgnAmp
    rw [ite_eq_right hi0, hgrowth, hramp]; ring
  · unfold TowerData.Omega RecipeKin.Omega TowerData.sgnAmp
    rw [ite_eq_right hi0, hwhat, hramp, hnu]; ring

/-- The shear map of `ξ` is `x ↦ (ξ̂ · x) ξ̂^⊥` with `ξ̂ = ξ / |ξ|`. -/
theorem R1primeRow_above_auxCLM (ξ : R2) :
    ContinuousLinearMap.smulRight (innerSL ℝ (‖ξ‖⁻¹ • ξ)) (perp (‖ξ‖⁻¹ • ξ)) = shearCLM ξ := by
  ext v k
  simp only [shearCLM, perp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_smul_left,
    smul_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e,
    PiLp.single_apply]
  fin_cases k <;> simp <;> ring

/-- The Biot–Savart velocity of a smooth, compactly supported, even vorticity vanishes at the
origin. -/
private theorem R1primeRow_above_auxBS0 (ζ : R2 → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hc : HasCompactSupport ζ) (he : ∀ x, ζ (-x) = ζ x) : biotSavart ζ 0 = 0 := by
  have hP := Lit.potential_theory_R2
  rw [biotSavart_kernel hP ζ hζ hc 0]
  have hK : ∀ y : R2, Kker (-y) = -Kker y := by
    intro y
    ext j
    fin_cases j <;> simp [Kker, Jrot, gradG, norm_neg, e]
  have hodd : ∀ y : R2, ζ (-y) • Kker (0 - -y) = -(ζ y • Kker (0 - y)) := by
    intro y; rw [he, zero_sub, zero_sub, neg_neg, hK, smul_neg, neg_neg]
  have h := integral_neg_eq_self (fun y ↦ ζ y • Kker (0 - y)) (volume : Measure R2)
  simp only [hodd, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ y, ζ y • Kker (0 - y) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Above a frequency threshold, each layer built under the stage and gauge hypotheses has
differentiable temperature and velocity, both zero at the origin, and vorticity with zero gradient
at the origin. -/
private theorem R1primeRow_above_auxStruct (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ t ∈ Icc B.tIn B.τ,
        Differentiable ℝ (thetaLayer Pr p R Nprev t) ∧ Differentiable ℝ (uLayer Pr p R Nprev t) ∧
        thetaLayer Pr p R Nprev t 0 = 0 ∧ uLayer Pr p R Nprev t 0 = 0 ∧
        fderiv ℝ (omegaLayer Pr p R Nprev t) 0 = 0 := by
  have hP := Lit.potential_theory_R2
  obtain ⟨N0, h0⟩ := piece_smooth Pr β Cg
  obtain ⟨Ns, hs⟩ := uLayer_decay_smooth_aux Pr β Cg
  refine ⟨max N0 Ns, fun p hpβ hpN κ B R K Nprev hG hH t ht ↦ ?_⟩
  have hN0 : N0 ≤ p.N := (le_max_left _ _).trans hpN
  have hNs : Ns ≤ p.N := (le_max_right _ _).trans hpN
  have hsm := h0 p hpβ hN0 R K Nprev hG hH
  obtain ⟨-, hωs, hωz⟩ := hs p hpβ hNs R K Nprev hG hH t ht
  have hXd : Differentiable ℝ (R.X t) := (uLayer_decay_X_aux R t).differentiable (by simp)
  have hpar := (layer_pieces_parity Pr p R K Nprev hH t ht).1
  have hDj : ∀ j, Differentiable ℝ (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [(piece_succ Pr p R Nprev).1]
      exact differentiable_realTh R.X p.N _ t hXd fun _ _ ↦ differentiable_const (0 : ℝ)
    · exact differentiable_realTh R.X p.N _ t hXd fun l q ↦
        (hsm j hj t ht l q).1.1.differentiable (by simp)
  have hθfun : thetaLayer Pr p R Nprev t =
      fun y ↦ ∑ j ∈ Finset.range (p.M + 1), Pres2.realTh R.X p.N (piece Pr p R Nprev j) t y := rfl
  have hθd : Differentiable ℝ (thetaLayer Pr p R Nprev t) := by
    rw [hθfun]; exact Differentiable.fun_sum fun j _ ↦ hDj j
  have hθ0 : thetaLayer Pr p R Nprev t 0 = 0 := by
    change ∑ j ∈ Finset.range (p.M + 1), Pres2.realTh R.X p.N (piece Pr p R Nprev j) t 0 = 0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [piece, pieceFam, Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
    · have h := (hpar j hj).1 0
      rw [neg_zero] at h
      linarith
  have heven : ∀ x, omegaLayer Pr p R Nprev t (-x) = omegaLayer Pr p R Nprev t x := by
    intro x
    have hpieces : omegaPieces Pr p R Nprev t (-x) = omegaPieces Pr p R Nprev t x := by
      unfold omegaPieces
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
      · exact (hpar j hj).2.1 x
    unfold omegaLayer
    rw [hpieces, Pr.hχc.even]
  have hωc : HasCompactSupport (omegaLayer Pr p R Nprev t) :=
    HasCompactSupport.intro ((isCompact_closedBall (0 : R2) _).union Pr.hχc.compact) hωz
  have hud : Differentiable ℝ (uLayer Pr p R Nprev t) :=
    (biotSavart_contDiff hP _ hωs hωc).differentiable (by simp)
  have hu0 : uLayer Pr p R Nprev t 0 = 0 := R1primeRow_above_auxBS0 _ hωs hωc heven
  have hL : fderiv ℝ (omegaLayer Pr p R Nprev t) 0 = 0 := by
    set g := omegaLayer Pr p R Nprev t
    have hd : DifferentiableAt ℝ g 0 := (hωs.differentiable (by simp)) 0
    have h1 : HasFDerivAt g (fderiv ℝ g 0) 0 := hd.hasFDerivAt
    have h1' : HasFDerivAt g (fderiv ℝ g 0) (-0) := by rw [neg_zero]; exact h1
    have h2 : HasFDerivAt (fun x ↦ g (-x)) ((fderiv ℝ g 0).comp (-ContinuousLinearMap.id ℝ R2)) 0 :=
      h1'.comp (0 : R2) (hasFDerivAt_id (0 : R2)).neg
    have hfun : (fun x ↦ g (-x)) = g := funext heven
    rw [hfun] at h2
    have heq := h1.unique h2
    ext v
    have := congrArg (fun T : R2 →L[ℝ] ℝ ↦ T v) heq
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg] at this
    simp only [zero_apply]
    linarith
  exact ⟨hθd, hud, hθ0, hu0, hL⟩

/-- The site jet row holds. For every gauge exponent `Cg ≥ 1` there is an error exponent `Cε ≥ Cg`
and a threshold `N₁` such that `Tower.R1primeRow Cg Cε Nrow` holds for every `Nrow ≥ N₁`. -/
theorem R1primeRow_above {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (hCg : ∀ β, 1 ≤ Cg β) :
    ∃ Cε : ℝ → ℝ, (∀ β, Cg β ≤ Cε β) ∧
      ∃ N₁ : ℝ → ℝ, ∀ Nrow : ℝ → ℝ, (∀ β, N₁ β ≤ Nrow β) → Tower.R1primeRow (κ := κ)
      (Pr := Pr) Cg Cε Nrow := by
  classical
  have hG' := fun β ↦ norm_siteGrad_thetaLayer_add_le Pr β (Cg β)
  have hS' := fun β ↦ norm_fderiv_uLayer_add_le Pr β (Cg β)
  have hZ' := fun β ↦ R1primeRow_above_auxStruct Pr β (Cg β)
  choose Ng Cgr hCgr0 hgrad using hG'
  choose Nsh Csh hCsh0 hshear using hS'
  choose Nz hstruct using hZ'
  refine ⟨fun β ↦ 2 * Cgr β + 2 * Csh β + Cg β + 1, fun β ↦ by linarith [hCgr0 β, hCsh0 β],
    fun β ↦ max (max (Ng β) (Nsh β)) (max (Nz β) (Real.exp (Real.exp 1))), ?_⟩
  intro Nrow hNrow T' i s t' R K hi hβ0 hβ1 hNr hNprev ht' hramp hKin hH hG _ hA _ hθ hu hω _ hνΘ _
  obtain ⟨hNi, hxi, hTheta, hOmega⟩ := R1primeRow_above_auxKin T' i hi s t' R hKin ht'
  have hi0 : i ≠ 0 := by omega
  have hN : max (max (Ng (T'.P i).β) (Nsh (T'.P i).β))
      (max (Nz (T'.P i).β) (Real.exp (Real.exp 1))) ≤ (T'.P i).N := by
    rw [← hNi]; exact (hNrow (T'.P i).β).trans hNr
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNg, hNsh⟩, hNz, hNee⟩ := hN
  have ht : t' ∈ Icc (T'.bg i s).tIn (T'.bg i s).τ := ht'
  have hgradI := hgrad (T'.P i).β (T'.P i) rfl hNg R K (T'.N (i - 1)) hG hH hA t' ht
  have hshearI := hshear (T'.P i).β (T'.P i) rfl hNsh R K (T'.N (i - 1)) hG hH hA t' ht
  obtain ⟨hθd, hud, hθ0, hu0, hωL⟩ :=
    hstruct (T'.P i).β (T'.P i) rfl hNz R K (T'.N (i - 1)) hG hH t' ht
  have hNpos : 0 < (T'.P i).N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
  have hN1 : 1 ≤ (T'.P i).N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hLe : Real.exp 1 ≤ Real.log (T'.P i).N := by
    rw [Real.le_log_iff_exp_le hNpos]; exact hNee
  have hL1 : 1 ≤ Real.log (T'.P i).N :=
    le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hLe
  have hL0 : 0 ≤ Real.log (T'.P i).N := zero_le_one.trans hL1
  have hw : Layer.ramp Pr (T'.bg i s) (T'.N (i - 1)) t' = 1 :=
    (ramp_flat Pr (T'.bg i s) (T'.N (i - 1)) hNprev t').2 hramp
  have hgr : 0 ≤ R.growth t' := (hA t' ht).1
  have hΘs : 0 < (T'.P i).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
  have hRTheta : R.Theta (Layer.ramp Pr (T'.bg i s) (T'.N (i - 1))) (T'.P i).thetaSeed t' =
      R.growth t' * (T'.P i).thetaSeed := by
    unfold RecipeKin.Theta; rw [hw]; ring
  have hGT0 : 0 ≤ R.growth t' * (T'.P i).thetaSeed := mul_nonneg hgr hΘs.le
  have habsΘ : |T'.Theta i t'| = R.growth t' * (T'.P i).thetaSeed := by
    rw [hTheta, abs_neg, hRTheta, abs_of_nonneg hGT0]
  have hσ0 : 0 ≤ T'.sigmaFlat i := Real.sqrt_nonneg _
  have habsorb : ∀ C : ℝ, 0 ≤ C → C * Real.log (T'.P i).N ^ C ≤ Real.log (T'.P i).N ^ (2 * C) := by
    intro C hC
    have h1 : C ≤ Real.log (T'.P i).N ^ C :=
      calc C ≤ C + 1 := by linarith
        _ ≤ Real.exp C := Real.add_one_le_exp C
        _ = Real.exp 1 ^ C := by rw [Real.exp_one_rpow]
        _ ≤ Real.log (T'.P i).N ^ C := Real.rpow_le_rpow (Real.exp_pos 1).le hLe hC
    calc C * Real.log (T'.P i).N ^ C ≤ Real.log (T'.P i).N ^ C * Real.log (T'.P i).N ^ C :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL0 _)
      _ = Real.log (T'.P i).N ^ (2 * C) := by rw [← Real.rpow_add (by linarith)]; ring_nf
  have hε : T'.epsJ (fun β ↦ 2 * Cgr β + 2 * Csh β + Cg β + 1) i =
      (T'.P i).N ^ (-(3 * (T'.P i).β / 2)) * Real.log (T'.P i).N ^
        (2 * Cgr (T'.P i).β + 2 * Csh (T'.P i).β + Cg (T'.P i).β + 1) := by
    unfold TowerData.epsJ TowerData.gaugeJ; rw [ite_eq_right hi0, hNi]
  have hCg0 : 0 ≤ Cg (T'.P i).β := zero_le_one.trans (hCg _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : T'.θL i t' = thetaLayer Pr (T'.P i) R (T'.N (i - 1)) t' := funext hθ
    rw [this]; exact hθd 0
  · rw [hu]; exact hud 0
  · have hfun : T'.θL i t' = thetaLayer Pr (T'.P i) R (T'.N (i - 1)) t' := funext hθ
    have hlhs : ((pd 0 (T'.θL i t') 0) • e 0 + (pd 1 (T'.θL i t') 0) • e 1) -
        T'.Theta i t' • T'.xi i t' =
        siteGrad (thetaLayer Pr (T'.P i) R (T'.N (i - 1)) t') +
          R.Theta (Layer.ramp Pr (T'.bg i s) (T'.N (i - 1))) (T'.P i).thetaSeed t' •
          R.xi (T'.P i).N t' := by
      rw [hfun, hTheta, hxi, neg_smul, sub_neg_eq_add]; unfold siteGrad; rfl
    rw [hlhs]
    refine hgradI.trans ?_
    have hAg : T'.Agrad i t' = R.growth t' * (T'.P i).thetaSeed * ‖R.xi (T'.P i).N t'‖ := by
      unfold TowerData.Agrad; rw [habsΘ, hxi]
    rw [hAg, hε]
    have hQ0 : 0 ≤ R.growth t' * (T'.P i).thetaSeed * ‖R.xi (T'.P i).N t'‖ :=
      mul_nonneg hGT0 (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ hQ0
    have h1 : Cgr (T'.P i).β * Real.log (T'.P i).N ^ Cgr (T'.P i).β ≤
        Real.log (T'.P i).N ^ (2 * Cgr (T'.P i).β + 2 * Csh (T'.P i).β + Cg (T'.P i).β + 1) :=
      (habsorb _ (hCgr0 _)).trans
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hCsh0 (T'.P i).β]))
    have h2 : (T'.P i).N ^ (-(2 * (T'.P i).β)) ≤ (T'.P i).N ^ (-(3 * (T'.P i).β / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T'.P i).β_pos])
    calc Cgr (T'.P i).β * Real.log (T'.P i).N ^ Cgr (T'.P i).β * (T'.P i).N ^ (-(2 * (T'.P i).β))
        ≤ Real.log (T'.P i).N ^ (2 * Cgr (T'.P i).β + 2 * Csh (T'.P i).β + Cg (T'.P i).β + 1) *
          (T'.P i).N ^ (-(3 * (T'.P i).β / 2)) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hL0 _)
      _ = (T'.P i).N ^ (-(3 * (T'.P i).β / 2)) * Real.log (T'.P i).N ^
          (2 * Cgr (T'.P i).β + 2 * Csh (T'.P i).β + Cg (T'.P i).β + 1) := by ring
  · have hlhs2 : fderiv ℝ (T'.uL i t') 0 - T'.Omega i t' •
        ContinuousLinearMap.smulRight (innerSL ℝ (‖T'.xi i t'‖⁻¹ • T'.xi i t'))
          (perp (‖T'.xi i t'‖⁻¹ • T'.xi i t')) =
        fderiv ℝ (uLayer Pr (T'.P i) R (T'.N (i - 1)) t') 0 +
          R.Omega (T'.P i).N (Layer.ramp Pr (T'.bg i s) (T'.N (i - 1))) (T'.P i).thetaSeed t' •
            shearCLM (R.xi (T'.P i).N t') := by
      rw [R1primeRow_above_auxCLM, hu, hxi, hOmega, neg_smul, sub_neg_eq_add]
    rw [hlhs2]
    refine hshearI.trans ?_
    rw [hε]
    have hνGT : (T'.bg i s).nu κ (T'.P i).N * (R.growth t' * (T'.P i).thetaSeed) ≤
        (T'.P i).N ^ ((T'.P i).β / 2) * Real.log (T'.P i).N ^ Cg (T'.P i).β * T'.sigmaFlat i := by
      have h := hνΘ
      unfold TowerData.gaugeJ at h
      rw [habsΘ, hNi] at h
      exact h
    have h1 : Csh (T'.P i).β * Real.log (T'.P i).N ^ Csh (T'.P i).β * Real.log (T'.P i).N ^
        Cg (T'.P i).β ≤
        Real.log (T'.P i).N ^ (2 * Cgr (T'.P i).β + 2 * Csh (T'.P i).β + Cg (T'.P i).β + 1) := by
      calc Csh (T'.P i).β * Real.log (T'.P i).N ^ Csh (T'.P i).β *
            Real.log (T'.P i).N ^ Cg (T'.P i).β
          ≤ Real.log (T'.P i).N ^ (2 * Csh (T'.P i).β) * Real.log (T'.P i).N ^ Cg (T'.P i).β :=
            mul_le_mul_of_nonneg_right (habsorb _ (hCsh0 _)) (Real.rpow_nonneg hL0 _)
        _ = Real.log (T'.P i).N ^ (2 * Csh (T'.P i).β + Cg (T'.P i).β) := by
          rw [← Real.rpow_add (by linarith)]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hCgr0 (T'.P i).β])
    have h2 : (T'.P i).N ^ (-(2 * (T'.P i).β)) * (T'.P i).N ^ ((T'.P i).β / 2) =
        (T'.P i).N ^ (-(3 * (T'.P i).β / 2)) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    calc Csh (T'.P i).β * Real.log (T'.P i).N ^ Csh (T'.P i).β * (T'.P i).N ^ (-(2 * (T'.P i).β)) *
          ((T'.bg i s).nu κ (T'.P i).N * (R.growth t' * (T'.P i).thetaSeed))
        ≤ Csh (T'.P i).β * Real.log (T'.P i).N ^ Csh (T'.P i).β * (T'.P i).N ^ (-(2 * (T'.P i).β)) *
          ((T'.P i).N ^ ((T'.P i).β / 2) * Real.log (T'.P i).N ^ Cg (T'.P i).β * T'.sigmaFlat i) :=
          mul_le_mul_of_nonneg_left hνGT (mul_nonneg (mul_nonneg (hCsh0 _) (Real.rpow_nonneg hL0 _))
            (Real.rpow_nonneg hNpos.le _))
      _ = (Csh (T'.P i).β * Real.log (T'.P i).N ^ Csh (T'.P i).β *
          Real.log (T'.P i).N ^ Cg (T'.P i).β) *
          ((T'.P i).N ^ (-(2 * (T'.P i).β)) * (T'.P i).N ^ ((T'.P i).β / 2)) *
          T'.sigmaFlat i := by ring
      _ ≤ Real.log (T'.P i).N ^ (2 * Cgr (T'.P i).β + 2 * Csh (T'.P i).β + Cg (T'.P i).β + 1) *
          ((T'.P i).N ^ (-(2 * (T'.P i).β)) * (T'.P i).N ^ ((T'.P i).β / 2)) *
          T'.sigmaFlat i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (by rw [h2]; exact Real.rpow_nonneg hNpos.le _)) hσ0
      _ = (T'.P i).N ^ (-(3 * (T'.P i).β / 2)) * Real.log (T'.P i).N ^
          (2 * Cgr (T'.P i).β + 2 * Csh (T'.P i).β + Cg (T'.P i).β + 1) * T'.sigmaFlat i := by
          rw [h2]; ring
  · refine ⟨by rw [hθ]; exact hθ0, by rw [hu]; exact hu0, ?_⟩
    have : T'.omL i t' = omegaLayer Pr (T'.P i) R (T'.N (i - 1)) t' := funext hω
    rw [this]; exact hωL

/-- A partial derivative of `c sin(ξ · x) + d cos(ξ · x)` is a function of the same form, with
coefficients `-d ξᵢ` and `c ξᵢ`. -/
theorem backgroundRows_above_aux_pd_trig (ξ : R2) (c d : ℝ) (i : Fin 2) :
    ∂[i] (fun x : R2 ↦ c * Real.sin (inner ℝ ξ x) + d * Real.cos (inner ℝ ξ x)) =
      fun x ↦ (-(d * ξ i)) * Real.sin (inner ℝ ξ x) + (c * ξ i) * Real.cos (inner ℝ ξ x) := by
  funext x
  unfold PDE.partialDeriv
  have hI : HasFDerivAt (fun x : R2 ↦ inner ℝ ξ x) (innerSL ℝ ξ) x := (innerSL ℝ ξ).hasFDerivAt
  have hs : HasFDerivAt (fun x : R2 ↦ Real.sin (inner ℝ ξ x))
      (Real.cos (inner ℝ ξ x) • innerSL ℝ ξ) x := (Real.hasDerivAt_sin _).comp_hasFDerivAt x hI
  have hc : HasFDerivAt (fun x : R2 ↦ Real.cos (inner ℝ ξ x))
      (-(Real.sin (inner ℝ ξ x)) • innerSL ℝ ξ) x := (Real.hasDerivAt_cos _).comp_hasFDerivAt x hI
  have h : HasFDerivAt (fun x : R2 ↦ c * Real.sin (inner ℝ ξ x) + d * Real.cos (inner ℝ ξ x))
      (c • (Real.cos (inner ℝ ξ x) • innerSL ℝ ξ) +
        d • (-(Real.sin (inner ℝ ξ x)) • innerSL ℝ ξ)) x :=
    (hs.const_mul c).add (hc.const_mul d)
  rw [h.fderiv]
  have he : inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) = ξ i := by
    simp [EuclideanSpace.inner_single_right]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul, he]
  ring

end TowerEstimates
end BoussinesqBlowup
