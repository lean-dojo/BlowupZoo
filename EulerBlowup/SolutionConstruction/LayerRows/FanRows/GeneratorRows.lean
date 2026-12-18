/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import BoussinesqBlowup.Kit.ParamLinearOp
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth

public import EulerBlowup.SolutionConstruction.FanRing.Identity
import PDE.FDeriv.PartialDeriv
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Prod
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Generator rows from the fan bounds

From the fan bounds and the rows of the base swirl gradient error, the generators of the ring tower
have the time rows `GenRows n` (`genRows_of_fan_ring`), through the generator-row facts of the
planar tower (`genRowsFacts_ring`) and the bound on the time derivatives of the amplitude rates
(`genRows_of_fan_ring_s_unq_4_aux_aGen`). For `1 ≤ m < i` the power `N i ^ (d + c β_i)` is at most
`N m ^ (-2 + 7 / 4 β_m)` (`N_rpow_le_N_rpow_of_lt`). The Hadamard integral does not increase the
`C^k` norms of time derivatives on a ball (`siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
open PDE

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- The wave vector and the planar swirl gradient of layer `l'` are smooth, with
`|ξ| ≥ 2^(-1/2)`. -/
private theorem genRows_of_fan_ring_s_unq_4_aux_kin (NStar Cr Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → (R2 → R2))
    (hKop : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr Kop hKop χ₀ hχ η b) Kop NStar Cr Cg b T)
    (hThr : ThresholdsR NStar Cr Cg Kop hKop χ₀ hχ b T)
    (k : ℕ) (hk : 1 ≤ k) (l' : ℕ) (hl1 : 1 ≤ l') (hl : l' ≤ k + 1) :
    ContDiffOn ℝ ∞ (T.pl.Theta l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) ∧
    ContDiffOn ℝ ∞ (T.pl.xiN l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) ∧
    ContDiffOn ℝ ∞ (T.pl.Glt l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) ∧
    (∀ u ∈ Icc (T.pl.tIn l') (T.pl.t (k + 1)), T.pl.xiN l' u ≠ 0 ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN l' u‖) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmono := hSF.t_strictMono.monotone
  have hk12 : T.pl.t (k + 1) < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
  have hIk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hk12.le⟩
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hThr.nring
  obtain ⟨-, -, hΘ', -, -, -, -⟩ :=
    fanBridge_G_pack NStar Cr Cg Kop hKop χ₀ hχ η T hT hThr thr4 Kc hKc hNring
    hThr.cg hThr.cutR (k + 1) (by omega) l' hl1 hl
  have hΘ : ContDiffOn ℝ ∞ (T.pl.Theta l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
    hΘ'.mono (Icc_subset_Icc le_rfl (hmono (by omega)))
  obtain ⟨-, hst, hx, -, -, -⟩ :=
    fanBridge_kin_facts NStar Cr Cg Kop hKop χ₀ hχ η T hT hThr.core l' (k + 1) hl1 hl _ hIk1
  have hD := (fanBridge_bg_coeff_smooth NStar Cr Cg Kop hKop χ₀ hχ η T hT hThr thr4 Kc hKc hNring
    hThr.cg hThr.cutR l' (k + 1) hl _ hIk1).2
  have hG : ContDiffOn ℝ ∞ (T.pl.Glt l') (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
    hD.congr fun u hu ↦ (genRows_of_fan_aux_bgG_eq T.pl l' _ u hu.2).symm
  refine ⟨hΘ, hx, hG, fun u hu ↦ ⟨fun h0 ↦ ?_, hst u hu⟩⟩
  have h := hst u hu
  rw [h0, norm_zero] at h
  exact absurd h (not_le.2 (Real.rpow_pos_of_pos (by norm_num) _))

/-- The planar swirl gradient `Glt l` is the sum of the site swirl gradients of the layers below
`l`. -/
theorem genRows_of_fan_ring_s_unq_4_aux_split (NStar Cr Cg : ℝ → ℝ) (Kop : (R2 → ℝ) → (R2 → R2))
    (hKop : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr Kop hKop χ₀ hχ η b) Kop NStar Cr Cg b T)
    (l : ℕ) (u : ℝ)
    (hu : ∀ i, i < l → T.pl.t i ≤ u) (huT : u < T.pl.Tstar) :
    T.pl.Glt l u = ∑ i ∈ Finset.range l, Reg.siteG T.pl i u := by
  obtain ⟨Cε, -, hjets⟩ := hT.jets
  have hdiff : ∀ i ∈ Finset.range l, DifferentiableAt ℝ (T.pl.θL i u) 0 := fun i hi ↦
    (hjets i u (hu i (Finset.mem_range.1 hi)) huT).diffθ
  have hTh : (T.pl.bg l u).Th u = fun x ↦ ∑ i ∈ Finset.range l, T.pl.θL i u x := by
    funext x; simp only [TowerData.bg, min_self, TowerData.Thlt]
  have hpd : ∀ j : Fin 2, pd j ((T.pl.bg l u).Th u) 0 = ∑ i ∈ Finset.range l,
      pd j (T.pl.θL i u) 0 := by
    intro j; unfold pd; rw [hTh, fderiv_fun_sum hdiff, sum_apply]
  unfold TowerData.Glt Background.G
  rw [hpd 0, hpd 1, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Reg.siteG, Layer.siteGrad]

/-- The gradient amplitudes are positive inside each stage. -/
private theorem genRows_of_fan_ring_s_pot_8_aux_Apos_stage (NStar Cr Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → (R2 → R2)) (hKop : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr Kop hKop χ₀ hχ η b) Kop NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : u ∈ Icc (T.pl.t k) (T.pl.t (k + 1))) (l : ℕ) (hl : l ≤ k) :
    0 < T.pl.Agrad l u := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmono := hSF.t_strictMono.monotone
  have hI : u ∈ T.pl.I k := hu
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl u).2.2.1];
        linarith [T.pl.base.A0_ge]
  · have hAf : 0 < T.pl.Aflat l := (hT.state k hk).1.Aflat_pos l hl
    have htIn : T.pl.tIn l ≤ u := (hmono (show l - 1 ≤ k by omega)).trans hu.1
    have h :=
      ((hT.older k hk u hI l hl1 hl).1.L.A_window u ⟨htIn, le_rfl⟩ ((hmono hl).trans hu.1)).1
    linarith

/-- `A_flat(l - 1) ≤ 2 Aflat4 l`. -/
private theorem genRows_of_fan_ring_s_pot_8_aux_aflat4 (NStar Cr Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → (R2 → R2))
    (hKop : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr Kop hKop χ₀ hχ η b) Kop NStar Cr Cg b T)
    (l : ℕ) (hl1 : 1 ≤ l) : T.pl.Aflat (l - 1) ≤ 2 * T.pl.Aflat4 l := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmonoT := hSF.t_strictMono.monotone
  set u₀ : ℝ := T.pl.t (l - 1) with hu₀
  have hu₀T : u₀ < T.pl.Tstar := hSF.t_lt _
  have hsplit := genRows_of_fan_ring_s_unq_4_aux_split NStar Cr Cg Kop hKop χ₀ hχ η T hT l u₀
      (fun i hi ↦ hmonoT (by omega)) hu₀T
  have hA4 : T.pl.Aflat4 l = ‖T.pl.Glt l u₀‖ := rfl
  obtain ⟨Cε, habs, hjets, hε00, hε0b⟩ := fanBridge_eps0_small NStar Cr Cg Kop hKop χ₀ hχ η T hT
  have hε : ∀ i, i < l → 0 ≤ T.epsJRing Cε i ∧ T.epsJRing Cε i ≤ 1e-4 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · have hψS :=
        ((Tower.schedule_sizes_ring (Tower.PDEIface.ofPDE g κc Pr Kop hKop χ₀ hχ η b) T Cg 1
        (hT.state 1 le_rfl)).2.1 1 le_rfl (by omega))
      have he1 : Real.exp (-0.05) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have h1 : 0 ≤ Real.exp (-0.05) * T.pl.psi0Sched 1 := mul_nonneg (Real.exp_pos _).le hψS.1.le
      have h2 : Real.exp (-0.05) * T.pl.psi0Sched 1 ≤ 1 * 0.0069 :=
        mul_le_mul he1 hψS.2 hψS.1.le zero_le_one
      have h3 : (Real.exp (-0.05) * T.pl.psi0Sched 1) ^ 2 ≤ (1 * 0.0069) ^ 2 :=
        pow_le_pow_left₀ h1 h2 2
      exact ⟨hε00, hε0b.trans (by nlinarith)⟩
    · obtain ⟨h1, h2⟩ := habs l hl1
      have ha := (h1 i (by omega)).1
      have hb := h2 i (by omega)
      have : (2 : ℝ) ^ (-((i : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (by have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith)
      have hi0 : i ≠ 0 := by omega
      have heq : T.epsJRing Cε i = T.pl.epsJ Cε i := by
        simp [Tower.TowerData.epsJRing, Tower.TowerData.epsJ, Tower.TowerData.gaugeJ,
            Tower.TowerData.gaugeL,
            Layer.LayerParams.gauge,
          Tower.TowerData.N, hi0]
      rw [heq]
      exact ⟨ha, by nlinarith⟩
  have hsj : ∀ i, i < l → Tower.SiteJetBoundsRing T (T.epsJRing Cε) i u₀ :=
    fun i hi ↦ hjets i u₀ (hmonoT (by omega)) hu₀T
  have hAnorm : ∀ i, ‖T.pl.Theta i u₀ • T.pl.xi i u₀‖ = T.pl.Agrad i u₀ := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs]; rfl
  have hmain : (1 - 1e-4) * T.pl.Aflat (l - 1) ≤ ‖Reg.siteG T.pl (l - 1) u₀‖ := by
    have hth := (hsj (l - 1) (by omega)).theta
    have hAeq : T.pl.Agrad (l - 1) u₀ = T.pl.Aflat (l - 1) := rfl
    have hA0 : 0 ≤ T.pl.Aflat (l - 1) := by rw [← hAeq, ← hAnorm]; exact norm_nonneg _
    have h1 : ‖T.pl.Theta (l - 1) u₀ • T.pl.xi (l - 1) u₀‖ - ‖Reg.siteG T.pl (l - 1) u₀ -
        T.pl.Theta (l - 1) u₀ • T.pl.xi (l - 1) u₀‖ ≤
        ‖Reg.siteG T.pl (l - 1) u₀‖ := by
      have := norm_sub_norm_le (T.pl.Theta (l - 1) u₀ • T.pl.xi (l - 1) u₀)
          (Reg.siteG T.pl (l - 1) u₀)
      rw [← norm_neg (T.pl.Theta (l - 1) u₀ • T.pl.xi (l - 1) u₀ - Reg.siteG T.pl (l - 1) u₀),
          neg_sub] at this
      linarith
    have h2 : ‖Reg.siteG T.pl (l - 1) u₀ - T.pl.Theta (l - 1) u₀ • T.pl.xi (l - 1) u₀‖ ≤
        1e-4 * T.pl.Aflat (l - 1) := by
      change ‖Reg.siteG T.pl (l - 1) u₀ - T.pl.Theta (l - 1) u₀ • T.pl.xi (l - 1) u₀‖ ≤
          T.epsJRing Cε (l - 1) * T.pl.Agrad (l - 1) u₀ at hth
      rw [hAeq] at hth
      exact hth.trans (mul_le_mul_of_nonneg_right (hε (l - 1) (by omega)).2 hA0)
    rw [hAnorm, hAeq] at h1
    linarith
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · have hl : l = 1 := by omega
    subst hl
    rw [hA4, hsplit, Finset.sum_range_one]
    simp only [Nat.sub_self] at hmain ⊢
    have hA0 : 0 ≤ T.pl.Aflat 0 := by
      change 0 ≤ T.pl.Agrad 0 (T.pl.t 0); rw [← hAnorm]; exact norm_nonneg _
    linarith
  · have hk1 : 1 ≤ l - 1 := by omega
    have hSR := (hT.state (l - 1) hk1).1
    have hI : u₀ ∈ T.pl.I (l - 1) := ⟨le_rfl, hmonoT (by omega)⟩
    have hAi : ∀ i, i < l - 1 → T.pl.Agrad i u₀ ≤ 8 * T.pl.Aflat i := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl u₀).2.2.1]
        have : T.pl.Aflat 0 = T.pl.base.A0 :=
          (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl _).2.2.1
        rw [this]; linarith [T.pl.base.A0_ge]
      · have hIL := (hT.older (l - 1) hk1 u₀ hI i hi1 (by omega)).1
        exact (hIL.L.A_window u₀ ⟨hmonoT (by change i - 1 ≤ l - 1; omega), le_rfl⟩
            (hmonoT (by omega))).2
    have hpos : ∀ i, i ≤ l - 1 → 0 < T.pl.Aflat i := fun i hi ↦ hSR.Aflat_pos i (by omega)
    have hsum := Tower.propN_aux_sum T.pl (l - 1) hpos (fun i hi1 hi2 ↦ hSR.S7_rho i hi1 (by omega))
        (l - 1) hk1 le_rfl
    have holder : ‖∑ i ∈ Finset.range (l - 1), Reg.siteG T.pl i u₀‖ ≤
        (1 + 1e-4) * 8 * (2e-10 * T.pl.Aflat (l - 1)) := by
      calc ‖∑ i ∈ Finset.range (l - 1), Reg.siteG T.pl i u₀‖
          ≤ ∑ i ∈ Finset.range (l - 1), ‖Reg.siteG T.pl i u₀‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (l - 1), (1 + 1e-4) * 8 * T.pl.Aflat i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' := Finset.mem_range.1 hi
            have hth := (hsj i (by omega)).theta
            change ‖Reg.siteG T.pl i u₀ - T.pl.Theta i u₀ • T.pl.xi i u₀‖ ≤
                T.epsJRing Cε i * T.pl.Agrad i u₀ at hth
            have hA0 : 0 ≤ T.pl.Agrad i u₀ := by rw [← hAnorm]; exact norm_nonneg _
            calc ‖Reg.siteG T.pl i u₀‖
                = ‖(Reg.siteG T.pl i u₀ - T.pl.Theta i u₀ • T.pl.xi i u₀) +
                  T.pl.Theta i u₀ • T.pl.xi i u₀‖ := by rw [sub_add_cancel]
              _ ≤ ‖Reg.siteG T.pl i u₀ - T.pl.Theta i u₀ • T.pl.xi i u₀‖ +
                  ‖T.pl.Theta i u₀ • T.pl.xi i u₀‖ := norm_add_le _ _
              _ ≤ T.epsJRing Cε i * T.pl.Agrad i u₀ + T.pl.Agrad i u₀ := by rw [hAnorm]; linarith
              _ ≤ (1 + 1e-4) * T.pl.Agrad i u₀ := by nlinarith [(hε i (by omega)).2]
              _ ≤ (1 + 1e-4) * 8 * T.pl.Aflat i := by nlinarith [hAi i hi']
        _ = (1 + 1e-4) * 8 * ∑ i ∈ Finset.range (l - 1), T.pl.Aflat i := by rw [Finset.mul_sum]
        _ ≤ (1 + 1e-4) * 8 * (2e-10 * T.pl.Aflat (l - 1)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
    have hsplit' : T.pl.Glt l u₀ = Reg.siteG T.pl (l - 1) u₀ + ∑ i ∈ Finset.range (l - 1),
        Reg.siteG T.pl i u₀ := by
      rw [hsplit, show l = l - 1 + 1 by omega, Finset.sum_range_succ, Nat.add_sub_cancel]; abel
    rw [hA4, hsplit']
    have h3 := norm_sub_norm_le (Reg.siteG T.pl (l - 1) u₀)
        (-(∑ i ∈ Finset.range (l - 1), Reg.siteG T.pl i u₀))
    rw [sub_neg_eq_add, norm_neg] at h3
    have hA0 : 0 ≤ T.pl.Aflat (l - 1) := (hpos (l - 1) le_rfl).le
    linarith

/-- `∑ A_flat ψ₀` over the layers below `l` is at most `C A_flat(l - 1) ψ₀(l)`. -/
private theorem genRows_of_fan_ring_s_pot_8_aux_aflat_sum (NStar Cr Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → (R2 → R2))
    (hKop : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing
      (Tower.PDEIface.ofPDE g κc Pr Kop hKop χ₀ hχ η b) Kop NStar Cr Cg b T) :
    ∃ C : ℝ, ∀ l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.pl.Aflat l' * T.pl.psi0 (l' + 1) ≤
      C * (T.pl.Aflat (l - 1) * T.pl.psi0 l) := by
  refine ⟨4 / 3, fun l hl ↦ ?_⟩
  have h0 : ∀ m, 0 ≤ T.pl.Aflat m * T.pl.psi0 (m + 1) := fun m ↦
    mul_nonneg (SolutionConstruction.staircase_facts_Apos_aux NStar T.pl hT.toCore m).le
      (SolutionConstruction.fan_sched_aux_pos NStar T.pl hT.toCore m).1.le
  have key := fan_currency_aux_revgeom (fun m ↦ T.pl.Aflat m * T.pl.psi0 (m + 1)) (1 / 4)
      (by norm_num) h0
    (fun m ↦ (SolutionConstruction.aflat_mul_psi0_le_quarter NStar T.pl hT.toCore m).1) l hl
  have e : l - 1 + 1 = l := Nat.sub_add_cancel hl
  have key' : (1 - 1 / 4) * ∑ l' ∈ Finset.range l, T.pl.Aflat l' * T.pl.psi0 (l' + 1) ≤
      T.pl.Aflat (l - 1) * T.pl.psi0 (l - 1 + 1) := key
  rw [e] at key'
  linarith

/-- The ring tower with fan bounds gives the generator-row facts of its planar tower. -/
private theorem genRowsFacts_ring (NStar Cr Cg : ℝ → ℝ) (Kop : (R2 → ℝ) → (R2 → R2))
    (hKop : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr Kop hKop χ₀ hχ η b) Kop NStar Cr Cg b T)
    (hThr : ThresholdsR NStar Cr Cg Kop hKop χ₀ hχ b T)
    (n : ℕ) (hfan : FanBoundsR T n) :
    SolutionConstruction.GenRowsFacts NStar T.pl n where
  core := hT.toCore
  stair := staircase_facts_ring NStar Cr Cg T hT
  older := fun k hk t' ht m h1 h2 ↦ (hT.older k hk t' ht m h1 h2).1.L
  Apos := genRows_of_fan_ring_s_pot_8_aux_Apos_stage NStar Cr Cg Kop hKop χ₀ hχ η T hT
  kin := genRows_of_fan_ring_s_unq_4_aux_kin NStar Cr Cg Kop hKop χ₀ hχ η T hT hThr
  split := genRows_of_fan_ring_s_unq_4_aux_split NStar Cr Cg Kop hKop χ₀ hχ η T hT
  logA := hfan.logA
  xinorm := hfan.xinorm
  smooth := hfan.smooth
  errG := let ⟨C, h⟩ := hfan.err
    ⟨C, fun i hi k hk l' h1 h2 t' ht hT' ↦ (h i hi k hk l' h1 h2 t' ht hT').2⟩

/-- Weighted rows of the base swirl gradient error. -/
private theorem genRows_of_fan_ring_s_unq_4_aux_err0 (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr}
    {Kop : (R2 → ℝ) → (R2 → R2)}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T) (n : ℕ)
    (herr0 : (∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Icc 0 (T.pl.t (k + 1)))) ∧
      ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
          C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k l : ℕ) (b : ℝ), 1 ≤ k → 1 ≤ l → l ≤ k → T.pl.t k < b →
    b < T.pl.t (k + 1) →
      ContDiffOn ℝ ∞ (fun u ↦ Reg.siteG T.pl 0 u - T.pl.Theta 0 u • T.pl.xi 0 u)
        (Icc (T.pl.t (k - 1)) (T.pl.t (k + 1))) ∧
      ∀ j : Fin 2, Kit.Weight.Bdd (C * (T.pl.psi0 (0 + 1) ^ 2 * T.pl.Aflat 0)) (fun i ↦
        T.pl.Ufan (l - 1) k i) n
        (fun u ↦ (Reg.siteG T.pl 0 u - T.pl.Theta 0 u • T.pl.xi 0 u) j) (Icc (T.pl.t k) b) := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmonoT := hSF.t_strictMono.monotone
  obtain ⟨hsm, C0, hC0⟩ := herr0
  obtain ⟨Cm, hCm⟩ := hFS.U_mono
  set Cm' : ℝ := max Cm 0
  have hCm'0 : 0 ≤ Cm' := le_max_right _ _
  set C0' : ℝ := max C0 0
  have hC0'0 : 0 ≤ C0' := le_max_right _ _
  refine ⟨C0' * Cm', mul_nonneg hC0'0 hCm'0, fun k l b hk hl1 hlk hab hb2 ↦ ?_⟩
  have htk0 : 0 ≤ T.pl.t (k - 1) := by rw [← hSF.t_zero]; exact hmonoT (Nat.zero_le _)
  have htkk : T.pl.t (k - 1) < T.pl.t k := hSF.t_strictMono (by omega)
  have hbT : b < T.pl.Tstar := hb2.trans (hSF.t_lt _)
  have hEs : ContDiffOn ℝ ∞ (fun u ↦ Reg.siteG T.pl 0 u - T.pl.Theta 0 u • T.pl.xi 0 u)
      (Icc (T.pl.t (k - 1)) (T.pl.t (k + 1))) :=
    (hsm k hk).mono (Icc_subset_Icc htk0 le_rfl)
  refine ⟨hEs, fun j i hi x hx ↦ ?_⟩
  have hsubN : Icc (T.pl.t k) b ⊆ Icc (T.pl.t (k - 1)) (T.pl.t (k + 1)) :=
    Icc_subset_Icc htkk.le hb2.le
  have h1 := genRows_of_fan_aux_coord hab (hEs.mono hsubN) j i x hx
  have h2 := hC0 i hi k hk x ⟨hx.1, hx.2.trans_lt hb2⟩ (hx.2.trans_lt hbT)
  rw [← genRows_of_fan_aux_read hEs htk0 htkk hab hb2 i x hx] at h2
  have hA : T.pl.Agrad 0 x = T.pl.Aflat 0 := by
    rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl x).2.2.1,
        BoussinesqBlowup.TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
  have hA0 : 0 ≤ T.pl.Aflat 0 := by
    rw [BoussinesqBlowup.TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
    exact (lt_of_lt_of_le one_pos T.pl.base.A0_ge).le
  have hψ2 : 0 ≤ T.pl.psi0 1 ^ 2 := sq_nonneg _
  have hU0 := (hFS.U_pos 0 k i (Nat.zero_le _)).le
  have hm : T.pl.Ufan 0 k i ≤ Cm' * T.pl.Ufan (l - 1) k i :=
    (hCm 0 (l - 1) k i (Nat.zero_le _) (by omega)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hFS.U_pos (l - 1) k i (by omega)).le)
  calc |iteratedDerivWithin i (fun u ↦ (Reg.siteG T.pl 0 u - T.pl.Theta 0 u • T.pl.xi 0 u) j)
        (Icc (T.pl.t k) b) x|
      ≤ ‖iteratedDerivWithin i (fun u ↦ Reg.siteG T.pl 0 u - T.pl.Theta 0 u • T.pl.xi 0 u)
        (Icc (T.pl.t k) b) x‖ := h1
    _ ≤ C0 * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 x * T.pl.Ufan 0 k i := h2
    _ = C0 * T.pl.psi0 1 ^ 2 * T.pl.Aflat 0 * T.pl.Ufan 0 k i := by rw [hA]
    _ ≤ C0' * T.pl.psi0 1 ^ 2 * T.pl.Aflat 0 * T.pl.Ufan 0 k i := by
        have h0 : 0 ≤ T.pl.psi0 1 ^ 2 * T.pl.Aflat 0 * T.pl.Ufan 0 k i :=
          mul_nonneg (mul_nonneg hψ2 hA0) hU0
        nlinarith [le_max_left C0 0]
    _ ≤ C0' * T.pl.psi0 1 ^ 2 * T.pl.Aflat 0 * (Cm' * T.pl.Ufan (l - 1) k i) :=
        mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg hC0'0 hψ2) hA0)
    _ = C0' * Cm' * (T.pl.psi0 (0 + 1) ^ 2 * T.pl.Aflat 0) * T.pl.Ufan (l - 1) k i := by ring

/-- Weighted rows of the terms `⟨ξ_l^⊥, siteG l'⟩ / |ξ_l|` of the amplitude rate. -/
private theorem genRows_of_fan_ring_s_unq_4_aux_terms (NStar Cr Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → (R2 → R2))
    (hKop : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr Kop hKop χ₀ hχ η b) Kop NStar Cr Cg b T)
    (hThr : ThresholdsR NStar Cr Cg Kop hKop χ₀ hχ b T)
    (n : ℕ)
    (hfan : FanBoundsR T n)
    (herr0 : (∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Icc 0 (T.pl.t (k + 1)))) ∧
      ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
          C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ (k l : ℕ) (b : ℝ), 1 ≤ k → 1 ≤ l → l ≤ k → T.pl.t k < b →
    b < T.pl.t (k + 1) →
      ∀ l', l' < l →
        ContDiffOn ℝ ∞ (fun u ↦ inner ℝ (perp (T.pl.xiN l u))
          (Reg.siteG T.pl l' u) / ‖T.pl.xiN l u‖) (Icc (T.pl.t (k - 1)) (T.pl.t (k + 1))) ∧
        Kit.Weight.Bdd (T.pl.Aflat l' * T.pl.psi0 (l' + 1) * Γ) (fun i ↦ T.pl.Ufan (l - 1) k i) n
          (fun u ↦ inner ℝ (perp (T.pl.xiN l u)) (Reg.siteG T.pl l' u) / ‖T.pl.xiN l u‖)
            (Icc (T.pl.t k) b) := by
  have hFS0 := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨CU0, hCU0⟩ := hFS0.U_submult
  set K : ℝ := max CU0 1
  have h2K : 0 ≤ 2 ^ n * K := by positivity
  have hψmono : ∀ l, T.pl.psi0 (l + 1) ≤ T.pl.psi0 1 := by
    intro l
    induction l with
    | zero => exact le_rfl
    | succ l ih => exact (hFS0.psi_mono l).trans ih
  obtain ⟨CS, hCS0, hMS⟩ :=
    genRows_of_fan_aux_trig T.pl n (SolutionConstruction.fan_sched NStar T.pl hT.toCore)
        (staircase_facts_ring NStar Cr Cg T hT) hfan.tilt
    hfan.smooth
  obtain ⟨CB, hCB0, hMB⟩ :=
    SolutionConstruction.genRows_of_fan_aux_amps T.pl n
        (genRowsFacts_ring NStar Cr Cg Kop hKop χ₀ hχ η T hT hThr n hfan)
  obtain ⟨CE1, hCE10, hME⟩ :=
    SolutionConstruction.genRows_of_fan_aux_errs T.pl n
        (genRowsFacts_ring NStar Cr Cg Kop hKop χ₀ hχ η T hT hThr n hfan)
  obtain ⟨CE0, _, hME0⟩ := genRows_of_fan_ring_s_unq_4_aux_err0 NStar Cr Cg T hT n herr0
  obtain ⟨CE, hCEdef⟩ : ∃ CE : ℝ, CE = max CE1 CE0 := ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := hCE10.trans (hCEdef ▸ le_max_left _ _)
  have hCE1le : CE1 ≤ CE := hCEdef ▸ le_max_left _ _
  have hCE0le : CE0 ≤ CE := hCEdef ▸ le_max_right _ _
  refine ⟨2 ^ n * K * CB * CS + 2 * (2 ^ n * K * CS * CE * T.pl.psi0 1), by
    have := (hFS0.pos 0).1.le; positivity, fun k l b hk hl1 hlk hab hb2 l' hl' ↦ ?_⟩
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmonoT := hSF.t_strictMono.monotone
  have htkk : T.pl.t (k - 1) < T.pl.t k := hSF.t_strictMono (by omega)
  have hsubN : Icc (T.pl.t k) b ⊆ Icc (T.pl.t (k - 1)) (T.pl.t (k + 1)) :=
    Icc_subset_Icc htkk.le hb2.le
  have hlk' : l - 1 ≤ k := by omega
  have hWpos : ∀ i, 0 < T.pl.Ufan (l - 1) k i := fun i ↦ hFS.U_pos (l - 1) k i hlk'
  have hWsub : Kit.Weight.SubMult K (fun i ↦ T.pl.Ufan (l - 1) k i) :=
    ⟨hWpos, fun i j ↦ (hCU0 (l - 1) k i j hlk').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hWpos (i + j)).le)⟩
  obtain ⟨hS, hcoss, hcosB, hsins, hsinB⟩ := hMS k l b hk hl1 hlk hab hb2
  obtain ⟨hB, _, _, hnel⟩ := hMB k l b hk hl1 hlk hab hb2
  obtain ⟨hsiteGs, hE⟩ := hME k l b hk hl1 hlk hab hb2
  obtain ⟨-, hxl, -, _⟩ := genRows_of_fan_ring_s_unq_4_aux_kin NStar Cr Cg Kop hKop χ₀ hχ η T hT
      hThr k hk l hl1 (by omega)
  have hsubl : Icc (T.pl.t (k - 1)) (T.pl.t (k + 1)) ⊆ Icc (T.pl.tIn l) (T.pl.t (k + 1)) :=
    Icc_subset_Icc (show T.pl.t (l - 1) ≤ T.pl.t (k - 1) from hmonoT (by omega)) le_rfl
  have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hperps : ContDiffOn ℝ ∞ (fun u ↦ perp (T.pl.xiN l u))
      (Icc (T.pl.t (k - 1)) (T.pl.t (k + 1))) :=
    fan_order0_aux_perp_smooth.comp_contDiffOn (hxl.mono hsubl)
  have hxnl : ContDiffOn ℝ ∞ (fun u ↦ ‖T.pl.xiN l u‖) (Icc (T.pl.t (k - 1)) (T.pl.t (k + 1))) :=
    (hxl.mono hsubl).norm ℝ fun u hu ↦ hnel u hu
  have hfs : ContDiffOn ℝ ∞ (fun u ↦
      inner ℝ (perp (T.pl.xiN l u)) (Reg.siteG T.pl l' u) / ‖T.pl.xiN l u‖)
      (Icc (T.pl.t (k - 1)) (T.pl.t (k + 1))) :=
    (hperps.inner ℝ (hsiteGs l' hl')).div hxnl fun u hu ↦ norm_ne_zero_iff.2 (hnel u hu)
  refine ⟨hfs, ?_⟩
  have hne'' : ∀ u ∈ Icc (T.pl.t k) b, T.pl.xiN l' u ≠ 0 := by
    intro u hu
    rcases Nat.eq_zero_or_pos l' with h0 | h1
    · subst h0
      have h := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl u).1
      intro hz; rw [hz, norm_zero] at h; exact zero_ne_one h
    · have hkn :=
        (genRows_of_fan_ring_s_unq_4_aux_kin NStar Cr Cg Kop hKop χ₀ hχ η T hT hThr
            k hk l' h1 (by omega)).2.2.2 u
        ⟨(hmonoT (show l' - 1 ≤ k by omega)).trans hu.1, hu.2.trans hb2.le⟩
      exact hkn.1
  have hA0 : 0 ≤ T.pl.Aflat l' :=
    (SolutionConstruction.staircase_facts_Apos_aux NStar T.pl hT.toCore l').le
  have hψ'0 : 0 ≤ T.pl.psi0 (l' + 1) := (hFS.pos l').1.le
  obtain ⟨hSs, hSB⟩ := hS l' hl'
  obtain ⟨hBs, hBB⟩ := hB l' hl'
  have hBS := Kit.Weight.Bdd.mul hab hWsub (hBs.of_le hn) (hSs.of_le hn) hBB hSB
  have hBSle : 2 ^ n * K * (T.pl.Aflat l' * CB) * (CS * T.pl.psi0 (l' + 1)) ≤
      T.pl.Aflat l' * T.pl.psi0 (l' + 1) * (2 ^ n * K * CB * CS) := le_of_eq (by ring)
  have hE' : ContDiffOn ℝ ∞ (fun u ↦ Reg.siteG T.pl l' u - T.pl.Theta l' u • T.pl.xi l' u)
      (Icc (T.pl.t (k - 1)) (T.pl.t (k + 1))) ∧
      ∀ j : Fin 2, Kit.Weight.Bdd (CE * (T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l')) (fun i ↦
        T.pl.Ufan (l - 1) k i) n
        (fun u ↦ (Reg.siteG T.pl l' u - T.pl.Theta l' u • T.pl.xi l' u) j) (Icc (T.pl.t k) b) := by
    rcases Nat.eq_zero_or_pos l' with h0 | h1
    · subst h0
      obtain ⟨hs, hb⟩ := hME0 k l b hk hl1 hlk hab hb2
      exact ⟨hs, fun j ↦
          (hb j).mono le_rfl (mul_le_mul_of_nonneg_right hCE0le
            (mul_nonneg (sq_nonneg _) hA0)) hWsub⟩
    · obtain ⟨hs, hb⟩ := hE l' h1 hl'
      exact ⟨hs, fun j ↦
          (hb j).mono le_rfl (mul_le_mul_of_nonneg_right hCE1le
            (mul_nonneg (sq_nonneg _) hA0)) hWsub⟩
  obtain ⟨hEs, hEB⟩ := hE'
  have hE0s : ContDiffOn ℝ ∞ (fun u ↦ (Reg.siteG T.pl l' u - T.pl.Theta l' u • T.pl.xi l' u) 0)
      (Icc (T.pl.t k) b) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hEs.mono hsubN)
  have hE1s : ContDiffOn ℝ ∞ (fun u ↦ (Reg.siteG T.pl l' u - T.pl.Theta l' u • T.pl.xi l' u) 1)
      (Icc (T.pl.t k) b) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hEs.mono hsubN)
  have he0 := Kit.Weight.Bdd.mul hab hWsub (hcoss.of_le hn) (hE0s.of_le hn) hcosB (hEB 0)
  have he1 := Kit.Weight.Bdd.mul hab hWsub (hsins.of_le hn) (hE1s.of_le hn) hsinB (hEB 1)
  have he := Kit.Weight.Bdd.add hab ((hcoss.mul hE0s).of_le hn) ((hsins.mul hE1s).of_le hn) he0 he1
  have hne :=
    Kit.Weight.Bdd.const_mul hab (-1) (((hcoss.mul hE0s).add (hsins.mul hE1s)).of_le hn) he
  have htot := Kit.Weight.Bdd.add hab ((hBs.mul hSs).of_le hn)
    ((contDiffOn_const.mul ((hcoss.mul hE0s).add (hsins.mul hE1s))).of_le hn) hBS hne
  have heq :
      EqOn (fun u ↦ T.pl.Theta l' u * ‖T.pl.xi l' u‖ *
        Real.sin (T.pl.tauTilt l' u - T.pl.tauTilt l u) +
      -1 * (Real.cos (T.pl.tauTilt l u) * (Reg.siteG T.pl l' u - T.pl.Theta l' u • T.pl.xi l' u) 0 +
        Real.sin (T.pl.tauTilt l u) * (Reg.siteG T.pl l' u - T.pl.Theta l' u • T.pl.xi l' u) 1))
      (fun u ↦ inner ℝ (perp (T.pl.xiN l u)) (Reg.siteG T.pl l' u) / ‖T.pl.xiN l u‖)
        (Icc (T.pl.t k) b) := by
    intro u hu
    have h := genRows_of_fan_aux_term_eq T.pl l l' u (hnel u (hsubN hu)) (hne'' u hu)
        (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl l')
    change _ = inner ℝ (perp (T.pl.xiN l u)) (Reg.siteG T.pl l' u) / ‖T.pl.xiN l u‖
    rw [h]; ring
  intro i hi x hx
  rw [← iteratedDerivWithin_congr heq hx]
  refine (htot i hi x hx).trans (mul_le_mul_of_nonneg_right ?_ (hWpos i).le)
  simp only [abs_neg, abs_one, one_mul]
  have hψsq : T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l' ≤
      T.pl.psi0 1 * T.pl.psi0 (l' + 1) * T.pl.Aflat l' := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hψmono l') hψ'0) hA0
  have h0 : 0 ≤ 2 ^ n * K * CS * CE := mul_nonneg (mul_nonneg h2K hCS0) hCE0
  have hele : 2 ^ n * K * CS * (CE * (T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l')) +
      2 ^ n * K * CS * (CE * (T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l')) ≤
      T.pl.Aflat l' * T.pl.psi0 (l' + 1) * (2 * (2 ^ n * K * CS * CE * T.pl.psi0 1)) := by
    have := mul_le_mul_of_nonneg_left hψsq h0
    linarith [this]
  linarith [hBSle, hele]

/-- The time derivatives of the amplitude rates are at most `Ca ∑ ψ₀ varpiS^a`. -/
private theorem genRows_of_fan_ring_s_unq_4_aux_aGen (NStar Cr Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → (R2 → R2))
    (hKop : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr Kop hKop χ₀ hχ η b) Kop NStar Cr Cg b T)
    (hThr : ThresholdsR NStar Cr Cg Kop hKop χ₀ hχ b T)
    (n : ℕ)
    (hfan : FanBoundsR T n)
    (herr0 : (∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Icc 0 (T.pl.t (k + 1)))) ∧
      ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
          C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i) :
    ∃ Ca : ℝ, ∀ a ≤ n, ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
        |iteratedDerivWithin a (T.pl.aGen l) (Ici 0) t'| ≤ Ca * ∑ m ∈ Finset.Icc (l - 1) k,
            T.pl.psi0 (m + 1) * T.pl.varpiS m ^ a := by
  have hFS0 := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨CU0, hCU0⟩ := hFS0.U_submult
  set K : ℝ := max CU0 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have h2K : 0 ≤ 2 ^ n * K := by positivity
  obtain ⟨Γ, hΓ0, hMF⟩ := genRows_of_fan_ring_s_unq_4_aux_terms NStar Cr Cg Kop hKop χ₀ hχ η T hT
      hThr n hfan herr0
  obtain ⟨CB, hCB0, hMB⟩ :=
    SolutionConstruction.genRows_of_fan_aux_amps T.pl n
        (genRowsFacts_ring NStar Cr Cg Kop hKop χ₀ hχ η T hT hThr n hfan)
  obtain ⟨CE, -, hME⟩ :=
    SolutionConstruction.genRows_of_fan_aux_errs T.pl n
        (genRowsFacts_ring NStar Cr Cg Kop hKop χ₀ hχ η T hT hThr n hfan)
  obtain ⟨Cs, hCs⟩ := genRows_of_fan_ring_s_pot_8_aux_aflat_sum NStar Cr Cg Kop hKop χ₀ hχ η T hT
  have hCs0 : 0 ≤ Cs := by
    have h := hCs 1 le_rfl
    rw [Finset.sum_range_one] at h
    simp only [Nat.sub_self, zero_add] at h
    have hpos : 0 < T.pl.Aflat 0 * T.pl.psi0 1 :=
      mul_pos (SolutionConstruction.staircase_facts_Apos_aux NStar T.pl hT.toCore 0) (hFS0.pos 0).1
    nlinarith
  refine ⟨2 * (2 ^ n * K * CB * (Γ * Cs)), fun a ha k hk l hl1 hlk t' ht' _ ↦ ?_⟩
  set b : ℝ := (t' + T.pl.t (k + 1)) / 2 with hb
  have hb1 : t' < b := by rw [hb]; linarith [ht'.2]
  have hb2 : b < T.pl.t (k + 1) := by rw [hb]; linarith [ht'.2]
  have hab : T.pl.t k < b := lt_of_le_of_lt ht'.1 hb1
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmonoT := hSF.t_strictMono.monotone
  have htkk : T.pl.t (k - 1) < T.pl.t k := hSF.t_strictMono (by omega)
  have htk0 : 0 ≤ T.pl.t (k - 1) := by rw [← hSF.t_zero]; exact hmonoT (Nat.zero_le _)
  have hsubN : Icc (T.pl.t k) b ⊆ Icc (T.pl.t (k - 1)) (T.pl.t (k + 1)) :=
    Icc_subset_Icc htkk.le hb2.le
  have huTN : ∀ u ∈ Icc (T.pl.t (k - 1)) (T.pl.t (k + 1)), u < T.pl.Tstar :=
    fun u hu ↦ hu.2.trans_lt (hSF.t_lt _)
  have hlk' : l - 1 ≤ k := by omega
  have hWpos : ∀ i, 0 < T.pl.Ufan (l - 1) k i := fun i ↦ hFS.U_pos (l - 1) k i hlk'
  have hψl : 0 < T.pl.psi0 l := by have := (hFS.pos (l - 1)).1; rwa [Nat.sub_add_cancel hl1] at this
  have hsumW : ∀ i, ∑ m ∈ Finset.Icc (l - 1) k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i =
      T.pl.psi0 l * T.pl.Ufan (l - 1) k i := by
    intro i
    change _ = T.pl.psi0 l * ((∑ m ∈ Finset.Icc (l - 1) k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i) /
        T.pl.psi0 (l - 1 + 1))
    rw [Nat.sub_add_cancel hl1, mul_div_cancel₀ _ hψl.ne']
  have hWsub : Kit.Weight.SubMult K (fun i ↦ T.pl.Ufan (l - 1) k i) :=
    ⟨hWpos, fun i j ↦ (hCU0 (l - 1) k i j hlk').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hWpos (i + j)).le)⟩
  have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hf := hMF k l b hk hl1 hlk hab hb2
  obtain ⟨-, hqs, hqB, hnel⟩ := hMB k l b hk hl1 hlk hab hb2
  obtain ⟨_, -⟩ := hME k l b hk hl1 hlk hab hb2
  set f : ℕ → ℝ → ℝ := fun l' u ↦
      inner ℝ (perp (T.pl.xiN l u)) (Reg.siteG T.pl l' u) / ‖T.pl.xiN l u‖
  have hsum := fan_kit_aux_sum hab (Finset.range l) f (fun l' ↦
      T.pl.Aflat l' * T.pl.psi0 (l' + 1) * Γ)
    (fun l' hl' ↦ ((hf l' (Finset.mem_range.1 hl')).1).mono hsubN) (fun l' hl' ↦
      (hf l' (Finset.mem_range.1 hl')).2)
  have hsumF : ∑ l' ∈ Finset.range l, T.pl.Aflat l' * T.pl.psi0 (l' + 1) * Γ ≤
      Γ * Cs * (T.pl.Aflat (l - 1) * T.pl.psi0 l) := by
    rw [← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right (hCs l hl1) hΓ0
    linarith
  have hsumS : ContDiffOn ℝ ∞ (fun u ↦ ∑ l' ∈ Finset.range l, f l' u)
      (Icc (T.pl.t (k - 1)) (T.pl.t (k + 1))) :=
    ContDiffOn.sum fun l' hl' ↦ (hf l' (Finset.mem_range.1 hl')).1
  have hsum' : Kit.Weight.Bdd (Γ * Cs * (T.pl.Aflat (l - 1) * T.pl.psi0 l)) (fun i ↦
      T.pl.Ufan (l - 1) k i) n
      (fun u ↦ ∑ l' ∈ Finset.range l, f l' u) (Icc (T.pl.t k) b) := hsum.mono le_rfl hsumF hWsub
  have hprod := Kit.Weight.Bdd.mul hab hWsub ((hqs.mono hsubN).of_le hn)
      ((hsumS.mono hsubN).of_le hn) hqB hsum'
  have hfin := Kit.Weight.Bdd.const_mul hab (-(1 / T.pl.Aflat4 l))
      (((hqs.mono hsubN).mul (hsumS.mono hsubN)).of_le hn) hprod
  have hti₁ : ∀ u ∈ Icc (T.pl.t (k - 1)) (T.pl.t (k + 1)), ∀ i, i < l → T.pl.t i ≤ u :=
    fun u hu i hi ↦
    (hmonoT (show i ≤ k - 1 by omega)).trans hu.1
  have hsplitu : ∀ u ∈ Icc (T.pl.t (k - 1)) (T.pl.t (k + 1)), T.pl.Glt l u = ∑ l' ∈ Finset.range l,
      Reg.siteG T.pl l' u :=
    fun u hu ↦ genRows_of_fan_ring_s_unq_4_aux_split NStar Cr Cg Kop hKop χ₀ hχ η T hT l u
      (hti₁ u hu) (huTN u hu)
  have haeq : EqOn (fun u ↦
      -(1 / T.pl.Aflat4 l) * (‖T.pl.xiN l u‖⁻¹ * ∑ l' ∈ Finset.range l, f l' u)) (T.pl.aGen l)
      (Icc (T.pl.t (k - 1)) (T.pl.t (k + 1))) := by
    intro u hu
    rw [genRows_of_fan_aux_aGen_eq T.pl l u (hsplitu u hu), one_div (‖T.pl.xiN l u‖)]
  have haGs : ContDiffOn ℝ ∞ (T.pl.aGen l) (Icc (T.pl.t (k - 1)) (T.pl.t (k + 1))) :=
    (contDiffOn_const.mul (hqs.mul hsumS)).congr fun u hu ↦ (haeq hu).symm
  have hAfl : 0 < T.pl.Aflat (l - 1) :=
    SolutionConstruction.staircase_facts_Apos_aux NStar T.pl hT.toCore (l - 1)
  have hA4pos : 0 < T.pl.Aflat4 l := by
    have := genRows_of_fan_ring_s_pot_8_aux_aflat4 NStar Cr Cg Kop hKop χ₀ hχ η T hT l hl1
    nlinarith
  have hA4ne : T.pl.Aflat4 l ≠ 0 := hA4pos.ne'
  have hratio : T.pl.Aflat (l - 1) / T.pl.Aflat4 l ≤ 2 := by
    rw [div_le_iff₀ hA4pos]
    linarith [genRows_of_fan_ring_s_pot_8_aux_aflat4 NStar Cr Cg Kop hKop χ₀ hχ η T hT l hl1]
  have ht'I : t' ∈ Icc (T.pl.t k) b := ⟨ht'.1, hb1.le⟩
  rw [← genRows_of_fan_aux_read haGs htk0 htkk hab hb2 a t' ht'I,
      ← iteratedDerivWithin_congr (haeq.mono hsubN) ht'I, hsumW a]
  refine (hfin a ha t' ht'I).trans ?_
  rw [abs_neg, abs_of_pos (one_div_pos.2 hA4pos)]
  have hW0' := (hWpos a).le
  have hrest : 0 ≤ 2 ^ n * K * CB * (Γ * Cs) :=
    mul_nonneg (mul_nonneg h2K hCB0) (mul_nonneg hΓ0 hCs0)
  have hψW : 0 ≤ T.pl.psi0 l * T.pl.Ufan (l - 1) k a := mul_nonneg hψl.le hW0'
  calc 1 / T.pl.Aflat4 l * (2 ^ n * K * CB * (Γ * Cs * (T.pl.Aflat (l - 1) * T.pl.psi0 l))) *
        T.pl.Ufan (l - 1) k a
      = (T.pl.Aflat (l - 1) / T.pl.Aflat4 l) * (2 ^ n * K * CB * (Γ * Cs)) *
        (T.pl.psi0 l * T.pl.Ufan (l - 1) k a) := by
        ring
    _ ≤ 2 * (2 ^ n * K * CB * (Γ * Cs)) * (T.pl.psi0 l * T.pl.Ufan (l - 1) k a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio hrest) hψW

/-- From the fan bounds and the base swirl gradient error rows, the generators of the ring tower
have the time rows `GenRows n`. -/
theorem genRows_of_fan_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ)
    (hfan : FanBoundsR T n)
    (herr0 : (∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Icc 0 (T.pl.t (k + 1)))) ∧
      ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      ‖iteratedDerivWithin i (fun s ↦
        Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
        C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i) : T.pl.GenRows n := by
  obtain ⟨Cb, hb⟩ :=
    genRows_of_fan_aux_bGen T.pl n (SolutionConstruction.fan_sched NStar T.pl hT.toCore)
      (staircase_facts_ring NStar Cr Cg T hT) hfan.tilt
    hfan.smooth
  obtain ⟨Ca, ha⟩ := genRows_of_fan_ring_s_unq_4_aux_aGen NStar Cr Cg K hK χ₀ hχ η T hT
      hΘ n hfan herr0
  have hpos := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).pos
  have hnn : ∀ (s : Finset ℕ) (a : ℕ), 0 ≤ ∑ m ∈ s, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ a :=
    fun s a ↦
    Finset.sum_nonneg fun m _ ↦ (mul_pos (hpos m).1 (pow_pos (hpos m).2 a)).le
  refine ⟨max Cb Ca, fun a ha' k hk l hl1 hlk t' ht' htT ↦ ⟨?_, ?_⟩⟩
  · exact (hb a ha' k hk l hl1 hlk t' ht' htT).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn _ _))
  · exact (ha a ha' k hk l hl1 hlk t' ht' htT).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hnn _ _))

/-- The recipe gauge is between 0 and the tower gauge, which is at least 1. -/
theorem timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (l : ℕ) (hl : 1 ≤ l) :
    0 ≤ (T.pl.P l).gauge (Cr (T.pl.P l).β) ∧ (T.pl.P l).gauge (Cr (T.pl.P l).β) ≤ T.gaugeL Cg l ∧
    1 ≤ T.gaugeL Cg l := by
  obtain ⟨_, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
  obtain ⟨-, hlog1, hg1, -⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg l hl
  have hNleq : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
  have hβ := (T.pl.P l).β_pos
  rw [hNleq] at hlog1
  refine ⟨Real.rpow_nonneg (by linarith) _, ?_, hg1⟩
  unfold TowerData.gaugeL LayerParams.gauge
  exact Real.rpow_le_rpow_of_exponent_le hlog1 (hCrle _ hβ (T.pl.P l).β_le)

/-- Arithmetic bound of the amplitude error constant by `2^(2n²+4n+2) Y^(2n+1)`. -/
theorem timeReg_layer_ampRows_ring_s_cyl_6_aux_CE_le (n : ℕ) (X Y : ℝ) (hX0 : 0 ≤ X) (hY1 : 1 ≤ Y)
    (hXY : X ≤ Y) :
    (2 ^ n * 1 * (2 ^ n * 1 * X + 2 ^ n * 1 * X) *
        ((max 1 (2 ^ n * 1 * (2 ^ n * 1 * X * X + 2 ^ n * 1 * X * X) /
          ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) ^ n /
          ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2)) ≤ 2 ^ (2 * n * n + 4 * n + 2) * Y ^ (2 * n + 1) := by
  have hc : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by cas
  rw [hc]
  have hY0 : 0 ≤ Y := by linarith
  have hinner : max 1 (2 ^ n * 1 * (2 ^ n * 1 * X * X + 2 ^ n * 1 * X * X) / (1 / 2)) ≤
      2 ^ (2 * n + 2) * Y ^ 2 := by
    apply max_le
    · calc (1 : ℝ) ≤ 2 ^ (2 * n + 2) := one_le_pow₀ (by norm_num)
        _ = 2 ^ (2 * n + 2) * 1 := (mul_one _).symm
        _ ≤ 2 ^ (2 * n + 2) * Y ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hY1) (by positivity)
    · have hXX : X * X ≤ Y * Y := mul_le_mul hXY hXY hX0 hY0
      calc 2 ^ n * 1 * (2 ^ n * 1 * X * X + 2 ^ n * 1 * X * X) / (1 / 2) =
            2 ^ n * 2 ^ n * 2 ^ 2 * (X * X) := by ring
        _ ≤ 2 ^ n * 2 ^ n * 2 ^ 2 * (Y * Y) := mul_le_mul_of_nonneg_left hXX (by positivity)
        _ = 2 ^ (2 * n + 2) * Y ^ 2 := by rw [← pow_add, ← pow_add]; ring_nf
  have hinner0 : 0 ≤ max 1 (2 ^ n * 1 * (2 ^ n * 1 * X * X + 2 ^ n * 1 * X * X) / (1 / 2)) :=
    le_trans zero_le_one (le_max_left _ _)
  have hpow : (max 1 (2 ^ n * 1 * (2 ^ n * 1 * X * X + 2 ^ n * 1 * X * X) / (1 / 2))) ^ n ≤
      (2 ^ (2 * n + 2) * Y ^ 2) ^ n :=
    pow_le_pow_left₀ hinner0 hinner n
  have hfront : 2 ^ n * 1 * (2 ^ n * 1 * X + 2 ^ n * 1 * X) ≤ 2 ^ (2 * n + 1) * Y := by
    calc 2 ^ n * 1 * (2 ^ n * 1 * X + 2 ^ n * 1 * X) = 2 ^ n * 2 ^ n * 2 * X := by ring
      _ ≤ 2 ^ n * 2 ^ n * 2 * Y := mul_le_mul_of_nonneg_left hXY (by positivity)
      _ = 2 ^ (2 * n + 1) * Y := by rw [← pow_add, pow_succ]; ring_nf
  calc 2 ^ n * 1 * (2 ^ n * 1 * X + 2 ^ n * 1 * X) *
        ((max 1 (2 ^ n * 1 * (2 ^ n * 1 * X * X + 2 ^ n * 1 * X * X) / (1 / 2))) ^ n / (1 / 2))
      = 2 * (2 ^ n * 1 * (2 ^ n * 1 * X + 2 ^ n * 1 * X)) *
        (max 1 (2 ^ n * 1 * (2 ^ n * 1 * X * X + 2 ^ n * 1 * X * X) / (1 / 2))) ^ n := by ring
    _ ≤ 2 * (2 ^ (2 * n + 1) * Y) * (2 ^ (2 * n + 2) * Y ^ 2) ^ n := by
        apply mul_le_mul (by linarith) hpow (pow_nonneg hinner0 n) (by positivity)
    _ = 2 ^ (2 * n * n + 4 * n + 2) * Y ^ (2 * n + 1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have h1 : (2 : ℝ) * (2 ^ (2 * n + 1) * Y) * (2 ^ ((2 * n + 2) * n) * Y ^ (2 * n)) =
            (2 * 2 ^ (2 * n + 1) * 2 ^ ((2 * n + 2) * n)) * (Y * Y ^ (2 * n)) := by ring
        rw [h1, ← pow_succ', ← pow_succ', ← pow_add]
        ring_nf

/-- `m0β β · β + β ≤ 1/8 + β`. -/
theorem timeReg_layer_ampRows_ring_s_cyl_6_aux_m0β_mul (β : ℝ) (hβ : 0 < β) :
    ((Tower.m0β β : ℕ) : ℝ) * β + β ≤ 1 / 8 + β := by
  have h1 : ((Tower.m0β β : ℕ) : ℝ) ≤ 1 / (8 * β) := by
    unfold Tower.m0β
    have hfl : ((Nat.floor (1 / (8 * β)) : ℕ) : ℝ) ≤ 1 / (8 * β) := Nat.floor_le (by positivity)
    have hsub : ((Nat.floor (1 / (8 * β)) - 10 : ℕ) : ℝ) ≤ ((Nat.floor (1 / (8 * β)) : ℕ) : ℝ) := by
      norm_num
    exact hsub.trans hfl
  have h2 : ((Tower.m0β β : ℕ) : ℝ) * β ≤ 1 / (8 * β) * β := mul_le_mul_of_nonneg_right h1 hβ.le
  have h3 : 1 / (8 * β) * β = 1 / 8 := by field_simp
  linarith

/-- The layer constants can be raised to the gauge `P` while keeping the recipe and global
hypotheses. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise {p : Layer.LayerParams} {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev C : ℝ)
    (hH : Layer.RecipeHyp p R K Nprev C) (hGl : Layer.S4GlobalHypRing B p K) :
    ∃ K' : Layer.S4Const, K'.P = p.gauge C ∧ K'.CR' = K.CR' ∧ K'.Tera = K.Tera ∧ K'.CX = K.CX ∧
      Layer.RecipeHyp p R K' Nprev C ∧ Layer.S4GlobalHypRing B p K' ∧ Nprev ≤ K'.P := by
  have hG := hH.gauge
  have hP1 : 1 ≤ K.P := K.P_one
  have hPg : K.P ≤ p.gauge C := hG.P
  have hg1 : 1 ≤ p.gauge C := hP1.trans hPg
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hpow : ∀ k : ℕ, ENNReal.ofReal (K.P ^ (k + 1)) ≤
      ENNReal.ofReal (p.gauge C ^ (k + 1)) := fun k ↦
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hP0 hPg _)
  refine ⟨⟨K.CR', p.gauge C, K.Tera, K.CX, K.CR'_pos, hg1, K.Tera_pos, K.CX_pos⟩, rfl, rfl, rfl,
      rfl, ?_, ?_, hG.Nprev.2⟩
  · exact
      { wf := hH.wf
        phase := hH.phase
        deform := hH.deform
        stretch := hH.stretch
        taylorU := fun t ht i k hk ↦ (hH.taylorU t ht i k hk).trans (hpow k)
        taylorTh := fun t ht k hk ↦ (hH.taylorTh t ht k hk).trans (hpow k)
        taylorOm := fun t ht k hk ↦ (hH.taylorOm t ht k hk).trans (hpow k)
        propagator := hH.propagator
        eraLength := hH.eraLength
        coefSmooth := hH.coefSmooth
        imu_le := hH.imu_le
        exact := hH.exact
        growth_pos := hH.growth_pos
        gauge :=
          { N_ge := hG.N_ge
            psi0_le := hG.psi0_le
            CR' := hG.CR'
            P := le_rfl
            Tera := hG.Tera
            CX := hG.CX
            gammaStar := hG.gammaStar
            psi0_pos := hG.psi0_pos
            Aflat := hG.Aflat
            kappa := hG.kappa
            Nprev := hG.Nprev }
        r0_gauge := hH.r0_gauge
        mu_gauge := hH.mu_gauge }
  · exact
      { thSupp := hGl.thSupp
        omSupp := hGl.omSupp
        thGlobal := fun t ht k hk ↦ (hGl.thGlobal t ht k hk).trans (hpow k)
        omGlobal := fun t ht k hk ↦ (hGl.omGlobal t ht k hk).trans (hpow k)
        uGlobal := fun t ht i k hk ↦ (hGl.uGlobal t ht i k hk).trans (hpow k) }

/-- The spatial derivative at `x₀` of `F s`, for `F` jointly smooth on `Icc a b ×ˢ U`, is smooth in
`s`. -/
theorem contDiffOn_fderiv_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ}
    (hab : a < b) {U : Set R2}
    (hU : IsOpen U) {x₀ : R2} (hx₀ : x₀ ∈ U) (F : ℝ → R2 → V)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (F s) x₀) (Icc a b) := by
  have hUq : UniqueDiffOn ℝ (Icc a b ×ˢ U) := (uniqueDiffOn_Icc hab).prod hU.uniqueDiffOn
  have hD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      fderivWithin ℝ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ U) z) (Icc a b ×ˢ U) :=
    hF.fderivWithin hUq (by norm_cast)
  have hcomp : ContDiffOn ℝ ∞ (fun s ↦
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ U) (s, x₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ R2)) (Icc a b) := by
    have h1 : ContDiffOn ℝ ∞ (fun s ↦
        fderivWithin ℝ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ U) (s, x₀)) (Icc a b) :=
      hD.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, hx₀⟩)
    exact ((ContinuousLinearMap.precomp V
        (ContinuousLinearMap.inr ℝ ℝ R2)).contDiff).comp_contDiffOn h1
  refine hcomp.congr (fun s hs ↦ ?_)
  have hz : (s, x₀) ∈ Icc a b ×ˢ U := ⟨hs, hx₀⟩
  have hd : HasFDerivWithinAt (fun z : ℝ × R2 ↦ F z.1 z.2)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ U) (s, x₀)) (Icc a b ×ˢ U) (s, x₀) :=
    (hF.differentiableOn (by simp) (s, x₀) hz).hasFDerivWithinAt
  have hι : HasFDerivAt (fun y : R2 ↦ ((s, y) : ℝ × R2)) (ContinuousLinearMap.inr ℝ ℝ R2) x₀ :=
    hasFDerivAt_prodMk_right s x₀
  have hmaps : MapsTo (fun y : R2 ↦ ((s, y) : ℝ × R2)) U (Icc a b ×ˢ U) := fun y hy ↦ ⟨hs, hy⟩
  have hc := (hd.comp x₀ hι.hasFDerivWithinAt hmaps).hasFDerivAt (hU.mem_nhds hx₀)
  change fderiv ℝ (F s) x₀ = _
  rw [show F s =
      ((fun z : ℝ × R2 ↦ F z.1 z.2) ∘ fun y : R2 ↦ ((s, y) : ℝ × R2)) from rfl, hc.fderiv]

/-- A partial derivative at a point of a jointly smooth family is smooth in time. -/
theorem timeReg_layer_ampRows_ring_s_pot_12_aux_pdSlice {a b : ℝ} (hab : a < b) {U : Set R2}
    (hU : IsOpen U) {x₀ : R2} (hx₀ : x₀ ∈ U)
    (F : ℝ → R2 → ℝ) (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ U)) (c : Fin 2) :
    ContDiffOn ℝ ∞ (fun s ↦ pd c (F s) x₀) (Icc a b) :=
  (contDiffOn_fderiv_slice hab hU hx₀ F hF).clm_apply contDiffOn_const

/-- For `1 ≤ m < i`, the power `N i ^ (d + c β_i)` with `d ≤ -3 / 2` and `0 ≤ c ≤ 100` is at most
`N m ^ (-2 + 7 / 4 β_m)`. -/
theorem N_rpow_le_N_rpow_of_lt (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (d c : ℝ) (hd : d ≤ -3 / 2) (hc0 : 0 ≤ c) (hc : c ≤ 100) :
    ∀ m i : ℕ, 1 ≤ m → m < i → T.pl.N i ^ (d + c * (T.pl.P i).β) ≤
      T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) := by
  have hroom := fun m hm ↦ Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hN1 : ∀ m, 1 ≤ m → 1 ≤ T.pl.N m := fun m hm ↦ by
    obtain ⟨hNe, -⟩ := hroom m hm
    exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hmono : ∀ m j : ℕ, 1 ≤ m → T.pl.N m ≤ T.pl.N (m + j) := by
    intro m j hm
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨-, -, -, -, hprev, -⟩ := hroom (m + j + 1) (by omega)
      have h1 : T.pl.N (m + j + 1 - 1) ≤ T.pl.N (m + j + 1) := by
        refine hprev.trans ?_
        calc T.pl.N (m + j + 1) ^ ((T.pl.P (m + j + 1)).β / 4) ≤ T.pl.N (m + j + 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (hN1 _ (by omega))
                (by linarith [(T.pl.P (m + j + 1)).β_le])
          _ = T.pl.N (m + j + 1) := Real.rpow_one _
      rw [show m + j + 1 - 1 = m + j by omega] at h1
      rw [show m + (j + 1) = m + j + 1 by omega]
      exact ih.trans h1
  intro m i hm hmi
  obtain ⟨-, -, -, -, hprev, -⟩ := hroom i (by omega)
  have hβ := (T.pl.P i).β_pos
  have hβle := (T.pl.P i).β_le
  have hNm := hN1 m hm
  have hNi := hN1 i (by omega)
  have hNi0 : 0 < T.pl.N i := by linarith
  have h1 : T.pl.N m ≤ T.pl.N i ^ ((T.pl.P i).β / 4) := by
    have := hmono m (i - 1 - m) hm
    rw [show m + (i - 1 - m) = i - 1 by omega] at this
    exact this.trans hprev
  have h2 : T.pl.N m ^ (4 / (T.pl.P i).β) ≤ T.pl.N i := by
    have h := Real.rpow_le_rpow (by linarith) h1 (show (0 : ℝ) ≤ 4 / (T.pl.P i).β by positivity)
    rw [← Real.rpow_mul hNi0.le, show (T.pl.P i).β / 4 * (4 / (T.pl.P i).β) =
        1 by field_simp, Real.rpow_one] at h
    exact h
  have hneg : d + c * (T.pl.P i).β ≤ 0 := by nlinarith
  have hpow0 : 0 < T.pl.N m ^ (4 / (T.pl.P i).β) := Real.rpow_pos_of_pos (by linarith) _
  calc T.pl.N i ^ (d + c * (T.pl.P i).β) ≤
        (T.pl.N m ^ (4 / (T.pl.P i).β)) ^ (d + c * (T.pl.P i).β) :=
        Real.rpow_le_rpow_of_nonpos hpow0 h2 hneg
    _ = T.pl.N m ^ (4 / (T.pl.P i).β * (d + c * (T.pl.P i).β)) := by
      rw [← Real.rpow_mul (by linarith)]
    _ ≤ T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) := by
        apply Real.rpow_le_rpow_of_exponent_le hNm
        have hbm := (T.pl.P m).β_pos
        rw [div_mul_eq_mul_div, div_le_iff₀ hβ]
        nlinarith

/-- Differentiation under the integral `∫₀¹ Ψ(s, θ) dθ`. -/
private theorem siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows_dInt {a b : ℝ} (hab : a < b)
    (Ψ : ℝ → ℝ → ℝ)
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ Ψ z.1 z.2) (Icc a b ×ˢ Icc 0 1)) (t : ℝ)
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ ∫ θ in (0 : ℝ)..1, Ψ s θ)
      (∫ θ in (0 : ℝ)..1, derivWithin (fun s ↦ Ψ s θ) (Icc a b) t) (Icc a b) t := by
  set S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 1
  set D : ℝ × ℝ → ℝ := fun z ↦ fderivWithin ℝ (fun z : ℝ × ℝ ↦ Ψ z.1 z.2) S z (1, 0)
  have hU : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc zero_lt_one)
  have hK : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have h1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ Ψ z.1 z.2) S := hΨ.of_le (by exact_mod_cast le_top)
  have hDc : ContinuousOn D S :=
    (h1.continuousOn_fderivWithin hU le_rfl).clm_apply continuousOn_const
  have hΨc : ContinuousOn (fun z : ℝ × ℝ ↦ Ψ z.1 z.2) S := hΨ.continuousOn
  have hslice : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b,
      HasDerivWithinAt (fun s ↦ Ψ s θ) (D (s, θ)) (Icc a b) s := by
    intro θ hθ s hs
    have hF : HasFDerivWithinAt (fun z : ℝ × ℝ ↦ Ψ z.1 z.2)
        (fderivWithin ℝ (fun z : ℝ × ℝ ↦ Ψ z.1 z.2) S (s, θ)) S (s, θ) :=
      ((h1.differentiableOn (by norm_num)) (s, θ) ⟨hs, hθ⟩).hasFDerivWithinAt
    have hι : HasDerivWithinAt (fun s : ℝ ↦ ((s, θ) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) (Icc a b) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const _ _ _)
    have hm : MapsTo (fun s : ℝ ↦ ((s, θ) : ℝ × ℝ)) (Icc a b) S := fun s hs ↦ ⟨hs, hθ⟩
    exact hF.comp_hasDerivWithinAt s hι hm
  have hθc : ∀ s ∈ Icc a b, ContinuousOn (fun θ ↦ Ψ s θ) (Icc 0 1) := fun s hs ↦
    hΨc.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ ↦ ⟨hs, hθ⟩)
  have hθcD : ∀ s ∈ Icc a b, ContinuousOn (fun θ ↦ D (s, θ)) (Icc 0 1) := fun s hs ↦
    hDc.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ ↦ ⟨hs, hθ⟩)
  have hint : ∀ s ∈ Icc a b, IntervalIntegrable (fun θ ↦ Ψ s θ) volume 0 1 := fun s hs ↦
    (hθc s hs).intervalIntegrable_of_Icc zero_le_one
  have hintD : ∀ s ∈ Icc a b, IntervalIntegrable (fun θ ↦ D (s, θ)) volume 0 1 := fun s hs ↦
    (hθcD s hs).intervalIntegrable_of_Icc zero_le_one
  have hDW : ∀ θ ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ Ψ s θ) (Icc a b) t = D (t, θ) := fun θ hθ ↦
    (hslice θ hθ t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
  rw [intervalIntegral.integral_congr (g := fun θ ↦ D (t, θ)) (fun θ hθ ↦
      hDW θ (by rwa [uIcc_of_le zero_le_one] at hθ))]
  have hUC := Metric.uniformContinuousOn_iff_le.1 (hK.uniformContinuousOn_of_continuous hDc)
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := hUC ε hε
  have hball : ∀ᶠ s in 𝓝[Icc a b] t, s ∈ Icc a b ∧ dist s t ≤ δ := by
    refine Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_)
    exact Metric.closedBall_mem_nhds t hδ
  filter_upwards [hball] with s hs
  obtain ⟨hsI, hst⟩ := hs
  have hpt : ∀ θ ∈ Icc (0 : ℝ) 1, ‖Ψ s θ - Ψ t θ - (s - t) * D (t, θ)‖ ≤ ε * ‖s - t‖ := by
    intro θ hθ
    have hseg : uIcc t s ⊆ Icc a b := uIcc_subset_Icc ht hsI
    have hder : ∀ u ∈ uIcc t s,
        HasDerivWithinAt (fun u ↦ Ψ u θ - u * D (t, θ)) (D (u, θ) - D (t, θ)) (uIcc t s) u := by
      intro u hu
      have hm := ((hasDerivWithinAt_id u (uIcc t s)).mul_const (D (t, θ)))
      rw [one_mul] at hm
      exact ((hslice θ hθ u (hseg hu)).mono hseg).sub hm
    have hbd : ∀ u ∈ uIcc t s, ‖D (u, θ) - D (t, θ)‖ ≤ ε := by
      intro u hu
      have huI := hseg hu
      have hdu : dist ((u, θ) : ℝ × ℝ) (t, θ) ≤ δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        have : dist u t ≤ dist s t := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases le_total t s with h | h
          · rw [uIcc_of_le h] at hu; rw [abs_of_nonneg (by linarith [hu.1]),
                abs_of_nonneg (by linarith)]; linarith [hu.2]
          · rw [uIcc_of_ge h] at hu; rw [abs_of_nonpos (by linarith [hu.2]),
                abs_of_nonpos (by linarith)]; linarith [hu.1]
        exact this.trans hst
      have := hδε (u, θ) ⟨huI, hθ⟩ (t, θ) ⟨ht, hθ⟩ hdu
      rwa [Real.dist_eq] at this
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_uIcc t s)
      (left_mem_uIcc) (right_mem_uIcc)
    have e : Ψ s θ - s * D (t, θ) - (Ψ t θ - t * D (t, θ)) =
        Ψ s θ - Ψ t θ - (s - t) * D (t, θ) := by ring
    rw [e] at hmv
    exact hmv
  have hlin : (∫ θ in (0 : ℝ)..1, Ψ s θ) - (∫ θ in (0 : ℝ)..1, Ψ t θ) -
      (s - t) • (∫ θ in (0 : ℝ)..1, D (t, θ)) =
      ∫ θ in (0 : ℝ)..1, (Ψ s θ - Ψ t θ - (s - t) * D (t, θ)) := by
    rw [intervalIntegral.integral_sub ((hint s hsI).sub (hint t ht))
        ((hintD t ht).const_mul (s - t)),
      intervalIntegral.integral_sub (hint s hsI) (hint t ht),
        intervalIntegral.integral_const_mul, smul_eq_mul]
  rw [hlin]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε * ‖s - t‖)
    (f := fun θ ↦ Ψ s θ - Ψ t θ - (s - t) * D (t, θ)) (fun θ hθ ↦ hpt θ (by grind))
  simpa using h

/-- Iterated time derivatives commute with the Hadamard integral `∫₀¹ G(s, θ x) dθ`. -/
private theorem siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows_tcomm {a b : ℝ} (hab : a < b)
    (G : ℝ → R2 → ℝ)
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ univ)) (x : R2) :
    ∀ p : ℕ, ∀ t ∈ Icc a b, iteratedDerivWithin p (fun s ↦
      ∫ θ in (0 : ℝ)..1, G s (θ • x)) (Icc a b) t =
      ∫ θ in (0 : ℝ)..1, iteratedDerivWithin p (fun s ↦ G s (θ • x)) (Icc a b) t := by
  have hU := uniqueDiffOn_Icc hab
  intro p
  induction p with
  | zero => intro t _; simp
  | succ p ih =>
    intro t ht
    have hj := Kit.contDiffOn_iteratedDerivWithin_slab hab hG p
    have hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦
        iteratedDerivWithin p (fun s ↦ G s (z.2 • x)) (Icc a b) z.1) (Icc a b ×ˢ Icc 0 1) := by
      have hm : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ ((z.1, z.2 • x) : ℝ × R2))
          (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
        (contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)).contDiffOn
      exact hj.comp hm (fun z hz ↦ ⟨hz.1, mem_univ _⟩)
    have hD := siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows_dInt hab
      (fun s θ ↦ iteratedDerivWithin p (fun s' ↦ G s' (θ • x)) (Icc a b) s) hΨ t ht
    rw [iteratedDerivWithin_succ]
    have hcongr :
        derivWithin (iteratedDerivWithin p (fun s ↦ ∫ θ in (0 : ℝ)..1, G s (θ • x)) (Icc a b))
        (Icc a b) t =
        derivWithin (fun s ↦ ∫ θ in (0 : ℝ)..1,
          iteratedDerivWithin p (fun s' ↦ G s' (θ • x)) (Icc a b) s) (Icc a b) t :=
      derivWithin_congr (fun s hs ↦ ih s hs) (ih t ht)
    rw [hcongr, hD.derivWithin (hU t ht)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [iteratedDerivWithin_succ]

/-- A spatial partial of `∫₀¹ θ^n k(θ y) dθ` raises the power of `θ`. -/
private theorem siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows_xstep (k : R2 → ℝ)
    (hk : ContDiff ℝ ∞ k)
    (n : ℕ) (d : Fin 2) (x : R2) :
    ∂[d] (fun y ↦ ∫ θ in (0 : ℝ)..1, θ ^ n * k (θ • y)) x =
      ∫ θ in (0 : ℝ)..1, θ ^ (n + 1) * ∂[d] k (θ • x) := by
  set Φ : R2 → ℝ := fun y ↦ ∫ θ in (0 : ℝ)..1, θ ^ n * k (θ • y)
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × R2 ↦ z.2.1 ^ n * k (z.2.1 • z.2.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) :=
    (((contDiff_fst.comp contDiff_snd).pow n).mul
      (hk.comp ((contDiff_fst.comp contDiff_snd).smul (contDiff_snd.comp contDiff_snd)))).contDiffOn
  have hP := Kit.parametricPrimitive_contDiffOn (X := R2)
      (E := ℝ) 0 1 zero_le_one (fun (_ : ℝ) (θ : ℝ) (y : R2) ↦ θ ^ n * k (θ • y)) hF
  have hΦs : ContDiff ℝ ∞ Φ := by
    have hcomp : ContDiffOn ℝ ∞ ((fun z : ℝ × R2 ↦ ∫ s in (0 : ℝ)..z.1, s ^ n * k (s • z.2)) ∘
        fun y : R2 ↦ ((1 : ℝ), y)) univ :=
      hP.comp (contDiffOn_const.prodMk contDiffOn_id) fun y _ ↦ ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩
    exact contDiffOn_univ.1 hcomp
  have hΦd : DifferentiableAt ℝ Φ x := (hΦs.differentiable (by simp)) x
  have hline : HasDerivAt (fun τ : ℝ ↦ Φ (x + τ • EuclideanSpace.single d (1 : ℝ)))
      (fderiv ℝ Φ x (EuclideanSpace.single d (1 : ℝ))) 0 := by
    have hℓ : HasDerivAt (fun τ : ℝ ↦ x + τ • EuclideanSpace.single d (1 : ℝ))
        (EuclideanSpace.single d (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single d (1 : ℝ))).const_add x
    exact hΦd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ (by simp)
  have hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦
      z.2 ^ n * k (z.2 • (x + z.1 • EuclideanSpace.single d (1 : ℝ)))) (Icc (-1 : ℝ)
        1 ×ˢ Icc 0 1) :=
    ((contDiff_snd.pow n).mul
      (hk.comp (contDiff_snd.smul
        (contDiff_const.add (contDiff_fst.smul contDiff_const))))).contDiffOn
  have hD := siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows_dInt (by norm_num : (-1 : ℝ) < 1)
    (fun τ θ ↦ θ ^ n * k (θ • (x + τ • EuclideanSpace.single d (1 : ℝ)))) hΨ 0
      ⟨by norm_num, by norm_num⟩
  have hD' : HasDerivAt (fun τ : ℝ ↦ Φ (x + τ • EuclideanSpace.single d (1 : ℝ)))
      (∫ θ in (0 : ℝ)..1, derivWithin (fun τ ↦
        θ ^ n * k (θ • (x + τ • EuclideanSpace.single d (1 : ℝ)))) (Icc (-1 : ℝ) 1) 0) 0 :=
    hD.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have heq := hline.unique hD'
  have hinner : ∀ θ : ℝ, derivWithin (fun τ ↦
      θ ^ n * k (θ • (x + τ • EuclideanSpace.single d (1 : ℝ)))) (Icc (-1 : ℝ) 1) 0 =
      θ ^ (n + 1) * ∂[d] k (θ • x) := by
    intro θ
    have hm : HasDerivAt (fun τ : ℝ ↦ θ • (x + τ • EuclideanSpace.single d (1 : ℝ)))
        (θ • EuclideanSpace.single d (1 : ℝ)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ x + τ • EuclideanSpace.single d (1 : ℝ))
          (EuclideanSpace.single d (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
            (EuclideanSpace.single d (1 : ℝ))).const_add x
      exact h1.const_smul θ
    have hkd : HasFDerivAt k (fderiv ℝ k (θ • x))
        (θ • (x + (0 : ℝ) • EuclideanSpace.single d (1 : ℝ))) := by
      rw [zero_smul, add_zero]; exact ((hk.differentiable (by simp)) _).hasFDerivAt
    have hc : HasDerivAt (fun τ : ℝ ↦ k (θ • (x + τ • EuclideanSpace.single d (1 : ℝ))))
        (fderiv ℝ k (θ • x) (θ • EuclideanSpace.single d (1 : ℝ))) 0 := hkd.comp_hasDerivAt 0 hm
    have hfull : HasDerivAt (fun τ : ℝ ↦ θ ^ n * k (θ • (x + τ • EuclideanSpace.single d (1 : ℝ))))
        (θ ^ n * fderiv ℝ k (θ • x) (θ • EuclideanSpace.single d (1 : ℝ))) 0 :=
      hc.const_mul (θ ^ n)
    rw [(hfull.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc (by norm_num) 0 ⟨by norm_num, by norm_num⟩),
      ContinuousLinearMap.map_smul]
    unfold PDE.partialDeriv
    rw [smul_eq_mul, pow_succ]
    ring
  unfold PDE.partialDeriv at hinner ⊢
  rw [heq]
  exact intervalIntegral.integral_congr fun θ _ ↦ hinner θ

/-- Iterated partials of the Hadamard integral are Hadamard integrals of the partials with weight
`θ^|w|`. -/
private theorem siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows_xcomm (h : R2 → ℝ)
    (hh : ContDiff ℝ ∞ h) :
    ∀ w : List (Fin 2), iteratedPartialDeriv w (fun y ↦ ∫ θ in (0 : ℝ)..1, h (θ • y)) =
      fun x ↦ ∫ θ in (0 : ℝ)..1, θ ^ w.length * iteratedPartialDeriv w h (θ • x)
  | [] => by funext x; simp [iteratedPartialDeriv_word]
  | d :: w => by
      have ih := siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows_xcomm h hh w
      change ∂[d] (iteratedPartialDeriv w (fun y ↦ ∫ θ in (0 : ℝ)..1, h (θ • y))) = _
      rw [ih]
      funext x
      rw [siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows_xstep _
          (contDiff_top_iteratedPartialDeriv hh w) w.length d x]
      simp only [List.length_cons]
      rfl

/-- The Hadamard integral does not increase the `C^k` norms of the time derivatives on a ball. -/
theorem siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows {a b : ℝ} (hab : a < b) (G : ℝ → R2 → ℝ)
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∫ θ in (0 : ℝ)..1, G z.1 (θ • z.2)) (Icc a b ×ˢ univ) ∧
    ∀ (r : ℝ), 0 < r → ∀ (p k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) r) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ ∫ θ in (0 : ℝ)..1, G s (θ • x)) (Icc a b) t) ≤
        Analysis.cnormOn (Metric.ball (0 : R2) r) k (fun x ↦
          iteratedDerivWithin p (fun s ↦ G s x) (Icc a b) t) := by
  refine ⟨?_, ?_⟩
  · have hF : ContDiffOn ℝ ∞ (fun z : (ℝ × R2) × ℝ ↦ G z.1.1 (z.2 • z.1.2))
        ((Icc a b ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) := by
      have hm : ContDiff ℝ ∞ (fun z : (ℝ × R2) × ℝ ↦ ((z.1.1, z.2 • z.1.2) : ℝ × R2)) :=
        (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
      exact hG.comp hm.contDiffOn (fun z hz ↦ ⟨hz.1.1, mem_univ _⟩)
    have hP := Kit.parametricPrimitive_core_contDiffOn (X := R2) (E := ℝ) 0 1 a b zero_le_one
      (fun s x θ ↦ G s (θ • x)) hF
    have hcomp := hP.comp ((contDiffOn_const (c := (1 : ℝ))).prodMk contDiffOn_id)
      (fun z hz ↦ ⟨⟨zero_le_one, le_rfl⟩, hz⟩)
    exact hcomp
  · intro r _ p k t ht
    set h : R2 → ℝ := fun y ↦ iteratedDerivWithin p (fun s ↦ G s y) (Icc a b) t
    have hhs : ContDiff ℝ ∞ h := by
      have hj := Kit.contDiffOn_iteratedDerivWithin_slab hab hG p
      have hc :
          ContDiffOn ℝ ∞ ((fun z : ℝ × R2 ↦ iteratedDerivWithin p (fun s ↦ G s z.2) (Icc a b) z.1) ∘
            fun y : R2 ↦ ((t, y) : ℝ × R2))
          univ := hj.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ ↦ ⟨ht, mem_univ _⟩)
      exact contDiffOn_univ.1 hc
    have hK : (fun x ↦ iteratedDerivWithin p (fun s ↦ ∫ θ in (0 : ℝ)..1, G s (θ • x)) (Icc a b) t) =
        fun x ↦ ∫ θ in (0 : ℝ)..1, h (θ • x) := by
      funext x
      exact siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows_tcomm hab G hG x p t ht
    rw [hK]
    set M := Analysis.cnormOn (Metric.ball (0 : R2) r) k h with hM
    rcases eq_or_ne M ⊤ with htop | htop
    · rw [htop]; exact le_top
    unfold Analysis.cnormOn
    refine iSup₂_le fun w hw ↦ iSup₂_le fun x hx ↦ ?_
    have hsup : ∀ y ∈ Metric.ball (0 : R2) r, |iteratedPartialDeriv w h y| ≤ M.toReal := by
      intro y hy
      have hle : (‖iteratedPartialDeriv w h y‖₊ : ℝ≥0∞) ≤ M := by
        rw [hM]; unfold Analysis.cnormOn
        exact le_iSup₂_of_le w hw (le_iSup₂_of_le y hy le_rfl)
      have := ENNReal.toReal_mono htop hle
      rw [ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs] at this
      exact this
    rw [siteRows_of_nodeRows_ring_s_unq_2_aux_hadamardRows_xcomm h hhs w]
    have hint : ‖∫ θ in (0 : ℝ)..1, θ ^ w.length * iteratedPartialDeriv w h (θ • x)‖ ≤
        M.toReal * |1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
      rw [uIoc_of_le zero_le_one] at hθ
      have hθ0 : 0 ≤ θ := hθ.1.le
      have hθ1 : θ ^ w.length ≤ 1 := pow_le_one₀ hθ0 hθ.2
      have hball : θ • x ∈ Metric.ball (0 : R2) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x) hθ.2) hx
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hθ0 _), Real.norm_eq_abs]
      nlinarith [hsup _ hball, abs_nonneg (iteratedPartialDeriv w h (θ • x))]
    rw [sub_zero, abs_one, mul_one] at hint
    calc (‖∫ θ in (0 : ℝ)..1, θ ^ w.length * iteratedPartialDeriv w h (θ • x)‖₊ : ℝ≥0∞)
        = ENNReal.ofReal ‖∫ θ in (0 : ℝ)..1, θ ^ w.length * iteratedPartialDeriv w h (θ • x)‖ :=
          (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal M.toReal := ENNReal.ofReal_le_ofReal hint
      _ = M := ENNReal.ofReal_toReal htop

/-- Properties of the fan weights: positive, at least 1 at order 0, absorbing one factor
`varpiS`. -/
theorem siteRows_of_nodeRows_ring_s_unq_2_aux_fanWeight {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    ∃ Kw : ℝ, 1 ≤ Kw ∧ ∀ l k : ℕ, l ≤ k →
      Kit.Weight.SubMult Kw (fun a ↦ T.pl.Ufan l k a) ∧
      (∀ a, 0 < T.pl.Ufan l k a) ∧ 1 ≤ T.pl.Ufan l k 0 ∧
      (∀ l' ≤ l, ∀ i, T.pl.varpiS l' * T.pl.Ufan l k i ≤ T.pl.Ufan l k (i + 1)) ∧
      (0 < T.pl.varpiS l ∧ 0 < T.pl.psi0 (l + 1)) := by
  obtain ⟨-, -, hpos, -, -, ⟨C, hC⟩, hcur_eq, _, hshift, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  refine ⟨max C 1, le_max_right _ _, fun l k hlk ↦ ?_⟩
  have hS := hC l k hlk
  have hS' : Kit.Weight.SubMult (max C 1) (fun a ↦ T.pl.Ufan l k a) :=
    ⟨hS.pos, fun m n' ↦ (hS.mul_le m n').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hS.pos _).le)⟩
  refine ⟨hS', hS.pos, ?_, fun l' hl' i ↦ hshift l' l k i hl' hlk, ⟨(hpos l).2.1, (hpos l).1⟩⟩
  have hψ := (hpos l).1
  have h := hcur_eq l k 0 hlk
  have hs : T.pl.psi0 (l + 1) * T.pl.varpiS l ^ 0 ≤ ∑ m ∈ Finset.Icc l k,
      T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0 :=
    Finset.single_le_sum (f := fun m ↦ T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0)
      (fun m _ ↦ by have := (hpos m).1; positivity) (Finset.mem_Icc.2 ⟨le_rfl, hlk⟩)
  rw [← h, pow_zero, mul_one] at hs
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact hs) hψ

/-- The centre stays within `r₀ / 16` of the middle of the core. -/
theorem siteRows_of_nodeRows_ring_s_unq_2_aux_siteSmall {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {hK : Ring3D.KaxiFacts g.r₀ K} {χ₀ : R2 → ℝ} {hχ : Layer.IsCorrectorBumpN g χ₀}
    (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) :
    ∀ t ∈ Ico 0 T.pl.Tstar, ‖T.xc t‖ ≤ g.r₀ / 16 := by
  intro t ht
  have hex := fanBridge_base_jointSmooth_aux_horizon NStar Cr Cg T hT t ht
  classical
  let n := Nat.find hex
  have hn : t < T.pl.t (n + 1) := Nat.find_spec hex
  have hlow : T.pl.t n ≤ t := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, (hT.state 1 le_rfl).1.t_zero]; exact ht.1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hmin := Nat.find_min hex (show m < n by omega)
      rw [hm]; exact le_of_not_gt hmin
  have hI : t ∈ T.pl.I n := ⟨hlow, hn.le⟩
  have hd := hT.dtot n t hI
  have hsm : ContDiffOn ℝ 1 T.xc (Icc 0 t) :=
    (hΘ.xc.mono (t := Icc 0 t) (fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩)).of_le (by norm_num)
  have h1 := (Tower.site_within_dTot T t ht.1 (hT.state 1 le_rfl).1.xc_zero hsm).1
  have hcore := hΘ.core0
  have hl := b.ell0_le
  have hR := g.R₀_le
  have hr := g.r₀_pos
  linarith

/-- The amplitude rates are smooth on each later stage. -/
theorem siteRows_of_nodeRows_ring_s_unq_2_aux_aGenSmooth {K : (R2 → ℝ) → R2 → R2}
    {hK : Ring3D.KaxiFacts g.r₀ K}
    {χ₀ : R2 → ℝ} {hχ : Layer.IsCorrectorBumpN g χ₀} {η : ℝ → ℝ}
    (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) :
    ∀ l, 1 ≤ l → ∀ k, l ≤ k → ContDiffOn ℝ ∞ (T.pl.aGen l) (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
  intro l hl k hlk
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hk : 1 ≤ k := hl.trans hlk
  obtain ⟨-, hxl, hGl, hne⟩ :=
    genRows_of_fan_ring_s_unq_4_aux_kin NStar Cr Cg K hK χ₀ hχ η T hT hΘ k hk l hl (by omega)
  have hsub : Icc (T.pl.t k) (T.pl.t (k + 1)) ⊆ Icc (T.pl.tIn l) (T.pl.t (k + 1)) :=
    Icc_subset_Icc (show T.pl.t (l - 1) ≤ T.pl.t k from hSF.t_strictMono.monotone (by omega)) le_rfl
  have hxl' := hxl.mono hsub
  have hGl' := hGl.mono hsub
  have hA4 : 0 < T.pl.Aflat4 l := by
    have h1 := genRows_of_fan_ring_s_pot_8_aux_aflat4 NStar Cr Cg K hK χ₀ hχ η T hT l hl
    have h2 := SolutionConstruction.staircase_facts_Apos_aux NStar T.pl hT.toCore (l - 1)
    linarith
  have hperp : ContDiffOn ℝ ∞ (fun u ↦ Layer.perp (T.pl.xiN l u))
      (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
    SolutionConstruction.fan_order0_aux_perp_smooth.comp_contDiffOn hxl'
  have hnorm : ContDiffOn ℝ ∞ (fun u ↦ ‖T.pl.xiN l u‖) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
    hxl'.norm ℝ fun u hu ↦ (hne u (hsub hu)).1
  have hden : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ‖T.pl.xiN l u‖ ^ 2 * T.pl.Aflat4 l ≠
      0 := fun u hu ↦
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hne u (hsub hu)).1)) hA4.ne'
  have h : ContDiffOn ℝ ∞ (fun u ↦
      -(inner ℝ (Layer.perp (T.pl.xiN l u)) (T.pl.Glt l u)) / (‖T.pl.xiN l u‖ ^ 2 * T.pl.Aflat4 l))
      (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
    ((hperp.inner ℝ hGl').neg).div ((hnorm.pow 2).mul contDiffOn_const) hden
  exact h.congr fun u _ ↦ rfl

end SolutionConstruction
end Ring
end EulerBlowup
