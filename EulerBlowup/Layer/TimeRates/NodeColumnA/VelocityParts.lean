/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import EulerBlowup.Layer.Recipe.NodeColumnG4.BeyondFrozen
import EulerBlowup.Layer.Stage.NodeVorticity.Gradient
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows

import EulerBlowup.Layer.TimeRates.NodePieces
public import EulerBlowup.Layer.TimeRates.RowsO7O9O10
import BoussinesqBlowup.Layer.TimeRates.Shear.NodeShear
import CAS.CEGA
public import EulerBlowup.Layer.Velocity.Bounds

/-!
# Node time rows of the packet velocity parts

Helpers for `timeRows_nodeColumn_ring`: the node time rows of the truncated amplitude of the
vorticity envelopes of a piece (`timeRows_nodeColumn_ring_s_unq_4_aux_AKpkgMT`) and of the parallel
and perpendicular parts of the packet velocity at the node. At the node the beyond-frozen `sin`
coefficient splits into these parts (`timeRows_nodeColumn_ring_s_asm_3_aux_wS_node`). The ratio `Θ`
of consecutive amplitude terms is at most `1/2` (`timeRows_nodeColumn_ring_s_unq_4_aux_ThetaGen`),
and node rows of order 0 give bounds on the value at the node
(`timeRows_nodeColumn_ring_s_asm_3_aux_readNode`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- Comparisons between the rates of the node time rows used in the node column argument, all at
least 1 and ordered. -/
private theorem timeRows_nodeColumn_ring_s_unq_4_aux_gradingsE (g : RingGeom) {c : ℝ} (hc : 2 ≤ c)
    (p : Layer.LayerParams)
    (hN1 : 1 ≤ p.N) (hlog : 1 ≤ Real.log p.N) {MX P : ℝ} (hMX : 1 ≤ MX) (hP : 1 ≤ P) (E : ℕ) :
    1 ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) ∧ 1 ≤ 2 * MX * P ∧
    2 * MX * P ≤ (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) ∧
    1 ≤ (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1) ∧
    (c * Real.log p.N ^ c * Layer.lamPow p 1) ≤
      ((c * Real.log p.N ^ c * Layer.lamPow p 1) * (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1)) ∧
      (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) ≤
      ((c * Real.log p.N ^ c * Layer.lamPow p 1) * (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1)) ∧
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1) ≤
      ((c * Real.log p.N ^ c * Layer.lamPow p 1) * (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1)) ∧
    (1 : ℝ) ≤ ((c * Real.log p.N ^ c * Layer.lamPow p 1) * (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1)) := by
  have hc0 : 0 ≤ c := by linarith
  have hlam1 : 1 ≤ Layer.lamPow p 1 := by
    unfold Layer.lamPow; exact Real.one_le_rpow hN1 (by have := p.β_pos; positivity)
  have hlogc : 1 ≤ Real.log p.N ^ c := Real.one_le_rpow hlog hc0
  have hkw := Layer.shearDecomp_node_rows_ring_s_for_3_aux_kw_one g
  have hc12 : (1 : ℝ) ≤ c ^ 12 := one_le_pow₀ (by linarith)
  have hc18 : (1 : ℝ) ≤ c ^ 18 := one_le_pow₀ (by linarith)
  have h4 : (1 : ℝ) ≤ 4 ^ (E) := one_le_pow₀ (by norm_num)
  have hg : 1 ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) := by
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ c * Real.log p.N ^ c * Layer.lamPow p 1 :=
        mul_le_mul (mul_le_mul (by linarith) hlogc zero_le_one hc0) hlam1 zero_le_one
          (by positivity)
  have hφ : 1 ≤ 2 * MX * P := by nlinarith
  have hr : 2 * MX * P ≤ (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) := by
    have h1 : (1 : ℝ) ≤ 432 * c ^ 18 * 4 ^ (E) := by nlinarith
    have h2 : 0 ≤ 2 * MX * P := by linarith
    calc 2 * MX * P = 1 * (2 * MX * P) := by ring
      _ ≤ 432 * c ^ 18 * 4 ^ (E) * (2 * MX * P) := mul_le_mul_of_nonneg_right h1 h2
  have hw : 1 ≤ (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1) := by
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by ring
      _ ≤ 36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1 := by
        apply mul_le_mul _ le_rfl zero_le_one (by positivity)
        apply mul_le_mul _ h4 zero_le_one (by positivity)
        apply mul_le_mul _ hkw zero_le_one (by positivity)
        nlinarith
  have hr1 : 1 ≤ (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) := hφ.trans hr
  refine ⟨hg, hφ, hr, hw, ?_, ?_, ?_, ?_⟩
  · calc (c * Real.log p.N ^ c * Layer.lamPow p 1) = (c * Real.log p.N ^ c * Layer.lamPow p 1) *
          1 * 1 := by ring
      _ ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) * (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr1 (by linarith)) hw zero_le_one (by nlinarith)
  · calc (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) =
          1 * (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) * 1 := by ring
      _ ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) * (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hg (by linarith)) hw zero_le_one (by nlinarith)
  · calc (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1) =
          (1 * 1) * (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1) := by ring
      _ ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) * (432 * c ^ 18 * 4 ^ (E) * (2 * MX * P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (E) * 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hg hr1 zero_le_one (by linarith)) (by linarith)
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hg hr1) hw

/-- Node time rows of the truncated amplitude of a smooth envelope family `gE` after `t₁`, summing
the terms `A₀ Θ ^ k`. -/
private theorem timeRows_nodeColumn_ring_s_asm_3_aux_AKpkgE (g : RingGeom)
    (Pr : Layer.Profiles) (Cg : ℝ)
    (c : ℝ) (hc : 2 ≤ c) (K : ℕ)
    (p : Layer.LayerParams) {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
    (K' : Layer.S4Const) (Nprev : ℝ)
    (hH : Layer.RecipeHyp p R K' Nprev Cg) (i : ℕ) (L : ℝ) (hbg : Layer.BgTimeDataRing κ p B K' i L)
    (hPL : K'.P ≤ L)
    (t₁ bbar : ℝ) (ht₁ : B.tIn + Nprev⁻¹ ≤ t₁) (ht₁τ : t₁ < B.τ)
    (hamp : ∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a)
    (MT : ℕ) (MX : ℝ)
    (hX : ContDiffOn ℝ ∞ R.Xt (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc t₁ B.τ) ∧ 1 ≤ MX ∧
      (∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ ≤
          Layer.rowG c j' * L ^ j' * ‖R.xiN t‖) ∧
      ∀ (mt : ℕ) (d : Fin 2), Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) (i + 1) mt
        (fun j m t ↦ ‖R.xiN t‖ * (2 * MX * K'.P) ^ m * (Layer.rowG c j * (L + K'.P ^ 2) ^ j)))
    (hGr : (∀ t ∈ Icc t₁ B.τ, Layer.gradSq (R.X t) 0 = ‖R.xiN t‖ ^ 2 ∧ 0 < ‖R.xiN t‖) ∧
      (∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
        Layer.gradSq (R.X t) x ≠ 0) ∧
      ∀ (l : ℕ), 1 ≤ l → ∀ (mt : ℕ),
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
          (p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X t y) x)⁻¹) (i + 1) mt
          (fun j m t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
            (432 * c ^ 18 * 4 ^ mt * (2 * MX * K'.P)) ^ m *
            (Layer.rowG c j * (18 * c ^ 12 * (L + K'.P ^ 2)) ^ j)))
    (hXi : ∀ s ∈ Icc B.tIn B.τ,
      R.X s 0 = 0 ∧ Layer.gradV (R.X s) 0 = R.xiN s ∧ p.N • Layer.gradV (R.X s) 0 = R.xi p.N s ∧
      ContDiff ℝ ∞ (R.X s) ∧
      Layer.PhaseRegimeRing g (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell) ∧ 1 ≤ p.N ∧
      ∀ n, 1 ≤ n → ∀ (l : ℕ) (q : Fin 2),
        ContDiff ℝ ∞ ((Layer.piece Pr p R Nprev n).om.g l q s) ∧
        tsupport ((Layer.piece Pr p R Nprev n).om.g l q s) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell))
    (gE : ℝ → R2 → ℝ) (hgE : ∀ t ∈ Icc t₁ B.τ, ContDiff ℝ ∞ (gE t)) (l : ℕ) (hl : 1 ≤ l)
    (ag : ℝ → ℝ) (hag0 : ∀ t, 0 ≤ ag t) (Λg Rg : ℝ) (hΛg : 1 ≤ Λg) (hRg0 : 0 ≤ Rg)
    (hRgle : Rg ≤ c * (L + bbar * B.sigma κ))
    (hPiece : Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) (MT + 2 * K)
        (fun j m t ↦ ag t * Λg ^ m * (Layer.rowG c j * Rg ^ j)))
    (Λc Rc : ℝ)
    (hΛc : Λc = (Λg * (432 * c ^ 18 * 4 ^ (MT + 2 * K) * (2 * MX * K'.P)) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (MT + 2 * K) * 1)))
    (hRc : Rc = (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ)))
    (aφ ρr ρw ρrad A₀ Θ : ℝ → ℝ)
    (haφ : aφ = fun t ↦ (l : ℝ) * ‖R.xiN t‖)
    (hρr : ρr = fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹)
    (hρw : ρw = fun _ ↦ (g.r₀ / 2)⁻¹) (hρrad : ρrad = fun _ ↦ 9 * g.r₀ / 8 + 1)
    (hA₀ : A₀ = fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t))
    (hΘ : Θ = fun t ↦ ρr t * (4 * 8 ^ K * Λc + 9 * c ^ 6 * p.N * aφ t) *
      (6 * c ^ 6 * (4 * 8 ^ K * Λc) + 9 * c ^ 12 * ρw t)) :
    1 ≤ Λc ∧ 0 ≤ Rc ∧ (∀ t, 0 ≤ ag t) ∧ (∀ t, 0 ≤ aφ t) ∧ (∀ t, 0 ≤ ρr t) ∧ (∀ t, 0 ≤ A₀ t) ∧
    (∀ t, 0 ≤ Θ t) ∧
    (∀ k ≤ K,
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
        (Layer.aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) k x).re)
        (i + 1) (MT + 2 * (K - k)) (fun j m t ↦
          (A₀ t * Θ t ^ k) * (4 * 8 ^ k * Λc) ^ m * (Layer.rowG c j * Rc ^ j)) ∧
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
        (Layer.aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) k x).im)
        (i + 1) (MT + 2 * (K - k)) (fun j m t ↦
          (A₀ t * Θ t ^ k) * (4 * 8 ^ k * Λc) ^ m * (Layer.rowG c j * Rc ^ j))) ∧
    (Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      (Layer.ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) K x).re)
        (i + 1) MT (fun j m t ↦ (∑ k ∈ Finset.range (K + 1), A₀ t * Θ t ^ k) * (4 * 8 ^ K * Λc) ^
          m * (Layer.rowG c j * Rc ^ j)) ∧
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
        (Layer.ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) K x).im)
        (i + 1) MT (fun j m t ↦ (∑ k ∈ Finset.range (K + 1), A₀ t * Θ t ^ k) * (4 * 8 ^ K * Λc) ^
          m * (Layer.rowG c j * Rc ^ j))) := by
  have hG := hH.gauge
  have hwf := hH.wf
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hNp1 : 1 ≤ Nprev := hG.Nprev.1
  have htIn : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith))) ht₁
  have hJsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hP2L : K'.P ^ 2 ≤ L := hbg.planar.P2_le
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  obtain ⟨-, -, hMX1, -, hXrows⟩ := hX
  obtain ⟨_, hgradne, hwrows⟩ := hGr
  have hr0 := g.r₀_pos
  obtain ⟨-, hLφ1, hLφr, hLw1, -, -, -, -⟩ :=
    timeRows_nodeColumn_ring_s_unq_4_aux_gradingsE g hc p hN1 hlog hMX1 hP1 (MT + 2 * K)
  have hLg1 : 1 ≤ Λg := hΛg
  have hL432 : 1 ≤ 432 * c ^ 18 * 4 ^ (MT + 2 * K) * (2 * MX * K'.P) := hLφ1.trans hLφr
  have hLgc : Λg ≤ (Λg * (432 * c ^ 18 * 4 ^ (MT + 2 * K) * (2 * MX * K'.P)) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (MT + 2 * K) * 1)) := by
    have h1 : Λg ≤ Λg * (432 * c ^ 18 * 4 ^ (MT + 2 * K) * (2 * MX * K'.P)) :=
      le_mul_of_one_le_right (by linarith) hL432
    exact h1.trans (le_mul_of_one_le_right (by nlinarith) hLw1)
  have hLrc : 432 * c ^ 18 * 4 ^ (MT + 2 * K) * (2 * MX * K'.P) ≤
      (Λg * (432 * c ^ 18 * 4 ^ (MT + 2 * K) * (2 * MX * K'.P)) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (MT + 2 * K) * 1)) := by
    have h1 : 432 * c ^ 18 * 4 ^ (MT + 2 * K) * (2 * MX * K'.P) ≤
        Λg * (432 * c ^ 18 * 4 ^ (MT + 2 * K) * (2 * MX * K'.P)) :=
      le_mul_of_one_le_left (by linarith) hLg1
    exact h1.trans (le_mul_of_one_le_right (by nlinarith) hLw1)
  have hLwc : 36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (MT + 2 * K) * 1 ≤
      (Λg * (432 * c ^ 18 * 4 ^ (MT + 2 * K) * (2 * MX * K'.P)) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (MT + 2 * K) * 1)) :=
    le_mul_of_one_le_left (by linarith) (by nlinarith)
  have hLc1 : (1 : ℝ) ≤ (Λg * (432 * c ^ 18 * 4 ^ (MT + 2 * K) * (2 * MX * K'.P)) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (MT + 2 * K) * 1)) :=
    hLg1.trans hLgc
  obtain ⟨hRc0, hRg, hRφ, hRr, hRrad, hRw⟩ :=
    Layer.shearDecomp_node_rows_ring_s_for_3_aux_rates g hc hL1 hP2L hbbar hσ0 (σ := B.sigma κ)
  rw [← hΛc] at hLgc hLrc hLwc hLc1
  rw [← hRc] at hRc0 hRg hRφ hRr hRrad hRw
  have hLφc : 2 * MX * K'.P ≤ Λc := hLφr.trans hLrc
  have haφt : ∀ t, aφ t = (l : ℝ) * ‖R.xiN t‖ := fun t ↦ by rw [haφ]
  have hρrt : ∀ t, ρr t = (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ := fun t ↦ by rw [hρr]
  have hρwt : ∀ t, ρw t = (g.r₀ / 2)⁻¹ := fun t ↦ by rw [hρw]
  have hρradt : ∀ t, ρrad t = 9 * g.r₀ / 8 + 1 := fun t ↦ by rw [hρrad]
  have haφ0 : ∀ t, 0 ≤ aφ t := fun t ↦ by rw [haφt]; positivity
  have hρr0 : ∀ t, 0 ≤ ρr t := fun t ↦ by rw [hρrt]; positivity
  have hρw0 : ∀ t, 0 ≤ ρw t := fun t ↦ by rw [hρwt]; positivity
  have hρrad0 : ∀ t, 0 ≤ ρrad t := fun t ↦ by rw [hρradt]; positivity
  have hA₀0 : ∀ t, 0 ≤ A₀ t := fun t ↦ by
    have e : A₀ t = 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t) := by rw [hA₀]
    rw [e]; have := hρrad0 t; have := hag0 t; have := hρr0 t; positivity
  have hΘ0 : ∀ t, 0 ≤ Θ t := fun t ↦ by
    have e : Θ t = ρr t * (4 * 8 ^ K * Λc + 9 * c ^ 6 * p.N * aφ t) *
        (6 * c ^ 6 * (4 * 8 ^ K * Λc) + 9 * c ^ 12 * ρw t) := by rw [hΘ]
    rw [e]; have := hρr0 t; have := haφ0 t; have := hρw0 t; have :=
      zero_le_one.trans hLc1; positivity
  have hg : Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) (MT + 2 * K)
      (fun j m t ↦ ag t * Λc ^ m * (Layer.rowG c j * Rc ^ j)) :=
    Layer.nodeRows_shp_regrade hc hag0 (fun _ _ ↦ le_rfl) (zero_le_one.trans hLg1) hLgc hRg0
      (hRgle.trans hRg) hPiece
  have hXs : ∀ t ∈ Icc t₁ B.τ, ContDiff ℝ ∞ (R.X t) := fun t ht ↦ (hXi t (hJsub ht)).2.2.2.1
  have hφrow : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      pd d (Layer.phiL l (R.X t)) x)
      (i + 1) (MT + 2 * K)
      (fun j m t ↦ aφ t * Λc ^ m * (Layer.rowG c j * Rc ^ j)) := by
    intro d
    have h1 := Layer.nodeRows_const_mul ht₁τ (hXrows (MT + 2 * K) d) (l : ℝ)
    have h2 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (l : ℝ) * pd d (R.X t) x)
        (i + 1) (MT + 2 * K)
        (fun j m t ↦ aφ t * (2 * MX * K'.P) ^ m * (Layer.rowG c j * (L + K'.P ^ 2) ^ j)) := by
      refine Layer.nodeRows_mono h1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
      rw [haφt, abs_of_nonneg (Nat.cast_nonneg l)]; ring
    have hR20 : 0 ≤ L + K'.P ^ 2 := by positivity
    have h3 := Layer.nodeRows_shp_regrade hc haφ0 (fun _ _ ↦ le_rfl) (zero_le_one.trans hLφ1)
        hLφc hR20 hRφ h2
    exact Layer.nodeRows_congr h3 one_pos fun t ht x _ ↦
        (Layer.shearDecomp_node_rows_aux_phiL l (R.X t) (hXs t ht) d x).1.symm
  have hw0 := hwrows l hl (MT + 2 * K)
  have hr : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      (p.N ^ 2 * Layer.gradSq (Layer.phiL l (R.X t)) x)⁻¹)
      (i + 1) (MT + 2 * K)
      (fun j m t ↦ ρr t * Λc ^ m * (Layer.rowG c j * Rc ^ j)) := by
    have h2 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
        (p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X t y) x)⁻¹) (i + 1) (MT + 2 * K)
        (fun j m t ↦ ρr t * (432 * c ^ 18 * 4 ^ (MT + 2 * K) * (2 * MX * K'.P)) ^ m *
          (Layer.rowG c j * (18 * c ^ 12 * (L + K'.P ^ 2)) ^ j)) := by
      grind
    have h3 := Layer.nodeRows_shp_regrade hc hρr0 (fun _ _ ↦ le_rfl)
        (zero_le_one.trans (hLφ1.trans hLφr)) hLrc (by positivity) hRr h2
    exact h3
  have hrad1 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ g.radN (B.xc t) x) (i + 1) (MT + 2 * K)
      (fun j m t ↦ ρrad t * (1 : ℝ) ^ m * (Layer.rowG c j * L ^ j)) :=
    Layer.nodeRows_mono (Layer.shearDecomp_node_rows_ring_s_for_3_aux_DRows hbg hwf hPL hc
      htIn ht₁τ (MT + 2 * K)) le_rfl le_rfl
      fun j _ m _ t _ ↦ le_of_eq (by rw [hρradt])
  have hrad := Layer.nodeRows_shp_regrade hc hρrad0 (fun _ _ ↦ le_rfl) zero_le_one hLc1
      (by linarith) hRrad hrad1
  have hw1 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (g.radN (B.xc t) x)⁻¹) (i + 1) (MT + 2 * K)
      (fun j m t ↦
        ρw t * (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (MT + 2 * K) * 1) ^ m *
        (Layer.rowG c j * (3 * c ^ 6 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * L) ^ j)) :=
    Layer.nodeRows_mono (Layer.shearDecomp_node_rows_ring_s_for_3_aux_weightRows hbg hwf hPL hc
      htIn ht₁τ (MT + 2 * K)) le_rfl le_rfl
      fun j _ m _ t _ ↦ le_of_eq (by rw [hρwt])
  have hwt := Layer.nodeRows_shp_regrade hc hρw0 (fun _ _ ↦ le_rfl) (zero_le_one.trans hLw1) hLwc
      (by positivity) hRw hw1
  obtain ⟨ρ, hρ, hρℓ, hρ4⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 2 * (p.gammaStar * p.ell) ∧ ρ ≤ g.r₀ / 4 :=
    ⟨min (2 * (p.gammaStar * p.ell)) (g.r₀ / 4), lt_min (by
      have := (hXi t₁ ⟨htIn, ht₁τ.le⟩).2.2.2.2.1.ℓ'_pos; linarith) (by positivity), min_le_left _ _,
          min_le_right _ _⟩
  have hφs : ∀ t ∈ Icc t₁ B.τ, ContDiffOn ℝ ∞ (Layer.phiL l (R.X t)) (Metric.ball 0 ρ) := fun t ht ↦
    (contDiff_const.mul (hXs t ht)).contDiffOn
  have hgs : ∀ t ∈ Icc t₁ B.τ, ContDiffOn ℝ ∞ (gE t) (Metric.ball 0 ρ) :=
    fun t ht ↦ (hgE t ht).contDiffOn
  have hne : ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) ρ,
      p.N ^ 2 * Layer.gradSq (Layer.phiL l (R.X t)) x ≠ 0 := by
    intro t ht x hx
    rw [(Layer.shearDecomp_node_rows_aux_phiL l (R.X t) (hXs t ht) 0 x).2]
    have h1 := hgradne t ht x (Metric.ball_subset_ball hρℓ hx)
    have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    exact mul_ne_zero (pow_ne_zero _ hNpos.ne') (mul_ne_zero (pow_ne_zero _ hl0) h1)
  have hnode1 : ∀ t ∈ Icc t₁ B.τ, |B.xc t 1| ≤ g.r₀ / 8 := by
    intro t ht
    have hnode : ‖B.xc t‖ ≤ g.R₀ / 2 := hwf.node_ok t (hJsub ht)
    have h1 : |B.xc t 1| ≤ ‖B.xc t‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (B.xc t) 1
    linarith [g.R₀_le]
  have hrne : ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) ρ, g.radN (B.xc t) x ≠ 0 := by
    intro t ht x hx
    have hx' : ‖x‖ < g.r₀ / 4 := by
      rw [Metric.mem_ball, dist_zero_right] at hx; exact lt_of_lt_of_le hx hρ4
    have h1 : |x 1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x 1
    have h2 := abs_le.1 (hnode1 t ht); have h3 := abs_le.1 h1
    change g.r₀ + (B.xc t + x) 1 ≠ 0
    rw [PiLp.add_apply]; linarith
  have hmain := Layer.shearDecomp_node_rows_ring_s_for_3_aux_nodeRows_aRing g B.xc ht₁τ hc hLc1 hRc0
      hNpos.le hag0 haφ0 hρr0 hρw0 hρrad0
    hρ hφs hgs hne hrne K MT A₀ Θ hA₀ hΘ hg (hφrow 0) (hφrow 1) hr hrad hwt
  have hsum := Layer.shearDecomp_node_rows_ring_s_for_3_aux_nodeRows_ARing g B.xc ht₁τ hc (K := K)
      (mt := MT) (N := p.N) hLc1 hRc0 hA₀0 hΘ0
    fun k hk ↦ by
      obtain ⟨h1, h2⟩ := hmain k hk
      exact ⟨Layer.nodeRows_mono h1 le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl,
        Layer.nodeRows_mono h2 le_rfl (by omega) fun _ _ _ _ _ _ ↦ le_rfl⟩
  exact ⟨hLc1, hRc0, hag0, haφ0, hρr0, hA₀0, hΘ0, hmain, hsum⟩

/-- Node time rows of the truncated amplitude of the vorticity envelopes of piece `n`. -/
theorem timeRows_nodeColumn_ring_s_unq_4_aux_AKpkgMT (g : RingGeom) (Pr : Layer.Profiles) (Cg : ℝ)
    (c : ℝ) (hc : 2 ≤ c) (K : ℕ)
    (p : Layer.LayerParams) {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
    (K' : Layer.S4Const) (Nprev : ℝ)
    (hH : Layer.RecipeHyp p R K' Nprev Cg) (i : ℕ) (L : ℝ) (hbg : Layer.BgTimeDataRing κ p B K' i L)
    (hPL : K'.P ≤ L)
    (t₁ bbar : ℝ) (ht₁ : B.tIn + Nprev⁻¹ ≤ t₁) (ht₁τ : t₁ < B.τ)
    (hamp : ∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a)
    (MT : ℕ) (hK : MT + 2 * K ≤ 2 * p.M + 3) (MX : ℝ)
    (hX : ContDiffOn ℝ ∞ R.Xt (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc t₁ B.τ) ∧ 1 ≤ MX ∧
      (∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ ≤
          Layer.rowG c j' * L ^ j' * ‖R.xiN t‖) ∧
      ∀ (mt : ℕ) (d : Fin 2), Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) (i + 1) mt
        (fun j m t ↦ ‖R.xiN t‖ * (2 * MX * K'.P) ^ m * (Layer.rowG c j * (L + K'.P ^ 2) ^ j)))
    (hGr : (∀ t ∈ Icc t₁ B.τ, Layer.gradSq (R.X t) 0 = ‖R.xiN t‖ ^ 2 ∧ 0 < ‖R.xiN t‖) ∧
      (∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
        Layer.gradSq (R.X t) x ≠ 0) ∧
      ∀ (l : ℕ), 1 ≤ l → ∀ (mt : ℕ),
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
          (p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X t y) x)⁻¹) (i + 1) mt
          (fun j m t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
            (432 * c ^ 18 * 4 ^ mt * (2 * MX * K'.P)) ^ m *
            (Layer.rowG c j * (18 * c ^ 12 * (L + K'.P ^ 2)) ^ j)))
    (hXi : ∀ s ∈ Icc B.tIn B.τ,
      R.X s 0 = 0 ∧ Layer.gradV (R.X s) 0 = R.xiN s ∧ p.N • Layer.gradV (R.X s) 0 = R.xi p.N s ∧
      ContDiff ℝ ∞ (R.X s) ∧
      Layer.PhaseRegimeRing g (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell) ∧ 1 ≤ p.N ∧
      ∀ n, 1 ≤ n → ∀ (l : ℕ) (q : Fin 2),
        ContDiff ℝ ∞ ((Layer.piece Pr p R Nprev n).om.g l q s) ∧
        tsupport ((Layer.piece Pr p R Nprev n).om.g l q s) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell))
    (n : ℕ) (hn : 1 ≤ n) (l : ℕ) (hl : 1 ≤ l) (q : Fin 2)
    (hPiece : ∀ mt ≤ 2 * p.M + 3,
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Layer.piece Pr p R Nprev n).om.g l q) (i + 1) mt
        (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * Layer.envScale p R n t) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))))
    (Λc Rc : ℝ)
    (hΛc : Λc = ((c * Real.log p.N ^ c * Layer.lamPow p 1) *
      (432 * c ^ 18 * 4 ^ (MT + 2 * K) * (2 * MX * K'.P)) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (MT + 2 * K) * 1)))
    (hRc : Rc = (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ)))
    (ag aφ ρr ρw ρrad A₀ Θ : ℝ → ℝ)
    (hag : ag = fun t ↦ |B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (Layer.envScale p R n t)))
    (haφ : aφ = fun t ↦ (l : ℝ) * ‖R.xiN t‖)
    (hρr : ρr = fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹)
    (hρw : ρw = fun _ ↦ (g.r₀ / 2)⁻¹) (hρrad : ρrad = fun _ ↦ 9 * g.r₀ / 8 + 1)
    (hA₀ : A₀ = fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t))
    (hΘ : Θ = fun t ↦ ρr t * (4 * 8 ^ K * Λc + 9 * c ^ 6 * p.N * aφ t) *
      (6 * c ^ 6 * (4 * 8 ^ K * Λc) + 9 * c ^ 12 * ρw t)) :
    1 ≤ Λc ∧ 0 ≤ Rc ∧ (∀ t, 0 ≤ ag t) ∧ (∀ t, 0 ≤ aφ t) ∧ (∀ t, 0 ≤ ρr t) ∧ (∀ t, 0 ≤ A₀ t) ∧
    (∀ t, 0 ≤ Θ t) ∧
    (∀ k ≤ K,
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
        (Layer.aRing g (B.xc t) p.N (Layer.phiL l (R.X t))
          ((Layer.piece Pr p R Nprev n).om.g l q t) k x).re)
        (i + 1) (MT + 2 * (K - k)) (fun j m t ↦
          (A₀ t * Θ t ^ k) * (4 * 8 ^ k * Λc) ^ m * (Layer.rowG c j * Rc ^ j)) ∧
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
        (Layer.aRing g (B.xc t) p.N (Layer.phiL l (R.X t))
          ((Layer.piece Pr p R Nprev n).om.g l q t) k x).im)
        (i + 1) (MT + 2 * (K - k)) (fun j m t ↦
          (A₀ t * Θ t ^ k) * (4 * 8 ^ k * Λc) ^ m * (Layer.rowG c j * Rc ^ j))) ∧
    (Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      (Layer.ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
        ((Layer.piece Pr p R Nprev n).om.g l q t) K x).re)
        (i + 1) MT (fun j m t ↦ (∑ k ∈ Finset.range (K + 1), A₀ t * Θ t ^ k) * (4 * 8 ^ K * Λc) ^
          m * (Layer.rowG c j * Rc ^ j)) ∧
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
        (Layer.ARing g (B.xc t) p.N (Layer.phiL l (R.X t))
          ((Layer.piece Pr p R Nprev n).om.g l q t) K x).im)
        (i + 1) MT (fun j m t ↦ (∑ k ∈ Finset.range (K + 1), A₀ t * Θ t ^ k) * (4 * 8 ^ K * Λc) ^
          m * (Layer.rowG c j * Rc ^ j))) := by
  have hNe : Real.exp 1 ≤ p.N := hH.gauge.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hNp1 : 1 ≤ Nprev := hH.gauge.Nprev.1
  have htIn : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith))) ht₁
  have hJsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hL1 : 1 ≤ L := K'.P_one.trans hPL
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hLg1 :=
    (timeRows_nodeColumn_ring_s_unq_4_aux_gradingsE g hc p hN1 hlog hX.2.2.1
        K'.P_one (MT + 2 * K)).1
  have hagt : ∀ t, ag t = |B.nu κ p.N * l| *
      (c * Real.log p.N ^ c * max 0 (Layer.envScale p R n t)) := fun t ↦ by rw [hag]
  have hag0 : ∀ t, 0 ≤ ag t := fun t ↦ by
    rw [hagt]; have := le_max_left 0 (Layer.envScale p R n t); positivity
  have hg : Layer.NodeTimeRows (Icc t₁ B.τ) ((Layer.piece Pr p R Nprev n).om.g l q)
      (i + 1) (MT + 2 * K)
      (fun j m t ↦ ag t * (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) := by
    refine Layer.nodeRows_mono (hPiece (MT + 2 * K) hK) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    rw [hagt]
    have h2 : Layer.envScale p R n t ≤ max 0 (Layer.envScale p R n t) := le_max_right _ _
    have h3 : 0 ≤ |B.nu κ p.N * ↑l| * (c * Real.log p.N ^ c) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j) := by
      unfold Layer.rowG; positivity
    calc |B.nu κ p.N * ↑l| * (c * Real.log p.N ^ c * Layer.envScale p R n t *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))
        = (|B.nu κ p.N * ↑l| * (c * Real.log p.N ^ c) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) * Layer.envScale p R n t := by ring
      _ ≤ (|B.nu κ p.N * ↑l| * (c * Real.log p.N ^ c) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) * max 0 (Layer.envScale p R n
            t) := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring
  exact timeRows_nodeColumn_ring_s_asm_3_aux_AKpkgE g Pr Cg c hc K p R K' Nprev hH i L hbg hPL t₁
      bbar ht₁ ht₁τ hamp
    MT MX hX hGr hXi ((Layer.piece Pr p R Nprev n).om.g l q) (fun t ht ↦
      ((hXi t (hJsub ht)).2.2.2.2.2.2 n hn l q).1)
    l hl ag hag0 (c * Real.log p.N ^ c * Layer.lamPow p 1) (c * (L + bbar * B.sigma κ)) hLg1
      (by positivity) le_rfl hg
    Λc Rc hΛc hRc aφ ρr ρw ρrad A₀ Θ haφ hρr hρw hρrad hA₀ hΘ

/-- The perpendicular velocity parts in components, through `1 / r` and the derivatives of the real
and imaginary amplitude. -/
theorem timeRows_nodeColumn_ring_s_asm_3_aux_envComp (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ)
    (X g : R2 → ℝ) (K : ℕ) (x : R2) :
    (vParSRing rg xc N l X g K x 0 =
      ((rg.radN xc x)⁻¹ * ((N * l) * (ARing rg xc N (Layer.phiL l X) g K x).re)) * (-pd 1 X x) ∧
      vParSRing rg xc N l X g K x 1 =
        ((rg.radN xc x)⁻¹ * ((N * l) * (ARing rg xc N (Layer.phiL l X) g K x).re)) * pd 0 X x) ∧
    (vParCRing rg xc N l X g K x 0 =
      ((rg.radN xc x)⁻¹ * ((N * l) * (ARing rg xc N (Layer.phiL l X) g K x).im)) * (-pd 1 X x) ∧
      vParCRing rg xc N l X g K x 1 =
        ((rg.radN xc x)⁻¹ * ((N * l) * (ARing rg xc N (Layer.phiL l X) g K x).im)) * pd 0 X x) ∧
    (vPerpSRing rg xc N l X g K x 0 =
      (rg.radN xc x)⁻¹ * (-pd 1 (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) x) ∧
      vPerpSRing rg xc N l X g K x 1 =
        (rg.radN xc x)⁻¹ * pd 0 (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) x) ∧
    (vPerpCRing rg xc N l X g K x 0 =
      -((rg.radN xc x)⁻¹ * (-pd 1 (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) x)) ∧
      vPerpCRing rg xc N l X g K x 1 =
        -((rg.radN xc x)⁻¹ * pd 0 (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) x)) := by
  obtain ⟨hX0, hX1⟩ := BoussinesqBlowup.perpGrad_apply X x
  obtain ⟨hI0, hI1⟩ := BoussinesqBlowup.perpGrad_apply (fun y ↦
      (ARing rg xc N (Layer.phiL l X) g K y).im) x
  obtain ⟨hR0, hR1⟩ := BoussinesqBlowup.perpGrad_apply (fun y ↦
      (ARing rg xc N (Layer.phiL l X) g K y).re) x
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [vParSRing, vParCRing, vPerpSRing, vPerpCRing, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, hX0, hX1, hI0, hI1, hR0, hR1]

/-- Node time rows of a parallel velocity part `r⁻¹ N l Re A (±∂_d X)`. -/
private theorem timeRows_nodeColumn_ring_s_asm_3_aux_parCore {a b : ℝ} (hab : a < b)
    {c : ℝ} (hc : 2 ≤ c)
    (rg : RingGeom) (xc : ℝ → R2)
    (N : ℝ) (l : ℕ) (X Are : ℝ → R2 → ℝ) {jm mt : ℕ} {aA aX aw : ℝ → ℝ} (haA : ∀ t, 0 ≤ aA t)
    (haX : ∀ t, 0 ≤ aX t)
    (haw : ∀ t, 0 ≤ aw t) {ΛA ΛX Λw Λ R : ℝ} (hΛA : 0 ≤ ΛA) (hΛA' : ΛA ≤ Λ) (hΛX : 0 ≤ ΛX)
    (hΛX' : ΛX ≤ Λ)
    (hΛw : 0 ≤ Λw) (hΛw' : Λw ≤ Λ) (hΛ1 : 1 ≤ Λ) (hR : 0 ≤ R)
    (hAre : Layer.NodeTimeRows (Icc a b) Are jm mt (fun j m t ↦
      aA t * ΛA ^ m * (Layer.rowG c j * R ^ j)))
    (hX : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun s x ↦ pd d (X s) x) jm mt (fun j m t ↦
      aX t * ΛX ^ m * (Layer.rowG c j * R ^ j)))
    (hW : Layer.NodeTimeRows (Icc a b) (fun s x ↦ (rg.radN (xc s) x)⁻¹) jm mt (fun j m t ↦
      aw t * Λw ^ m * (Layer.rowG c j * R ^ j)))
    (σX : ℝ) (hσ : σX = 1 ∨ σX = -1) (dX : Fin 2) :
    Layer.NodeTimeRows (Icc a b) (fun s x ↦
      ((rg.radN (xc s) x)⁻¹ * ((N * l) * Are s x)) * (σX * pd dX (X s) x)) jm mt
      (fun j m t ↦ (9 * c ^ 12 * |N * l| * (aw t * aA t * aX t)) * (4 * Λ) ^ m *
        (Layer.rowG c j * R ^ j)) := by
  have h1 := Layer.nodeRows_const_mul hab hAre (N * l)
  have h1' : Layer.NodeTimeRows (Icc a b) (fun s x ↦ (N * l) * Are s x) jm mt
      (fun j m t ↦ (|N * l| * aA t) * ΛA ^ m * (Layer.rowG c j * R ^ j)) :=
    Layer.nodeRows_mono h1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
  have h2 := Layer.nodeRows_shp_mul hab hc haw (fun t ↦
      mul_nonneg (abs_nonneg _) (haA t)) hΛw hΛw' hΛA
      hΛA' hR le_rfl hR le_rfl hW h1'
  have h3 := Layer.nodeRows_const_mul hab (hX dX) σX
  have hσ1 : |σX| = 1 := by rcases hσ with h | h <;> simp [h]
  have h3' : Layer.NodeTimeRows (Icc a b) (fun s x ↦ σX * pd dX (X s) x) jm mt (fun j m t ↦
      aX t * ΛX ^ m * (Layer.rowG c j * R ^ j)) :=
    Layer.nodeRows_mono h3 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by rw [hσ1]; ring)
  have hΛ2 : ΛX ≤ 2 * Λ := hΛX'.trans (by linarith)
  have h4 := Layer.nodeRows_shp_mul hab hc (fun t ↦ by have := haw t; have := haA t; positivity) haX
    (by positivity) le_rfl hΛX hΛ2 hR le_rfl hR le_rfl h2 h3'
  refine Layer.nodeRows_mono h4 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
  ring

/-- At the node the beyond-frozen `sin` coefficient is the parallel part of the amplitude beyond
`a₀` plus the perpendicular part. -/
theorem timeRows_nodeColumn_ring_s_asm_3_aux_wS_node (rg : RingGeom) (xc : R2) (N : ℝ) (hN : N ≠ 0)
    (l : ℕ) (hl : 1 ≤ l)
    (X g : R2 → ℝ) (hX : ContDiff ℝ ∞ X) (hgs : Layer.gradSq X 0 ≠ 0) (hr : rg.radN xc 0 ≠ 0)
    (K : ℕ) (k : Fin 2) :
    wSRing rg xc N l X g K 0 k =
      ((rg.radN xc 0)⁻¹ * ((N * l) * ((ARing rg xc N (Layer.phiL l X) g K 0).re -
        (aRing rg xc N (Layer.phiL l X) g 0 0).re))) *
          perpGrad X 0 k +
        vPerpSRing rg xc N l X g K 0 k := by
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  obtain ⟨_, hGS⟩ := Layer.shearDecomp_node_rows_aux_phiL l X hX 0 (0 : R2)
  have ha0 : (aRing rg xc N (Layer.phiL l X) g 0 0).re =
      rg.radN xc 0 * g 0 / (N ^ 2 * Layer.gradSq (Layer.phiL l X) 0) := by
    change (((rg.radN xc 0 * g 0 : ℝ) : ℂ) /
        ((N ^ 2 * Layer.gradSq (Layer.phiL l X) 0 : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  have hnorm : ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2 =
      (l : ℝ) ^ 2 * (N ^ 2 * Layer.gradSq X 0) := by
    rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Layer.gradV, Layer.gradSq, e, sq_abs]
  have hperp : ∀ k : Fin 2, Layer.perp ((l : ℝ) • (N • Layer.gradV X 0)) k =
      (l : ℝ) * N * perpGrad X 0 k := by
    intro k
    obtain ⟨hp0, hp1⟩ := BoussinesqBlowup.perpGrad_apply X 0
    fin_cases k <;> simp [Layer.perp, Layer.gradV, e, hp0, hp1] <;> ring
  obtain ⟨⟨_, _⟩, -, -, -⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_envComp rg xc N l X g K 0
  have hvS : wSRing rg xc N l X g K 0 k = vParSRing rg xc N l X g K 0 k +
      vPerpSRing rg xc N l X g K 0 k -
      (g 0 / ‖(l : ℝ) • (N • Layer.gradV X 0)‖ ^ 2) *
        Layer.perp ((l : ℝ) • (N • Layer.gradV X 0)) k := by
    rfl
  rw [hvS, hnorm, hperp k]
  have hvP : vParSRing rg xc N l X g K 0 k =
      ((rg.radN xc 0)⁻¹ * ((N * l) * (ARing rg xc N (Layer.phiL l X) g K 0).re)) *
        perpGrad X 0 k := by
    rfl
  rw [hvP, ha0, hGS]
  field_simp
  ring

/-- For the first piece, crude node time rows give rows with only the order-0 term, since its
envelope is flat at the node. -/
theorem timeRows_nodeColumn_ring_s_asm_3_aux_pass1Rows (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) {t₁ : ℝ} {i mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (hA0 : ∀ j m, ∀ t ∈ Icc t₁ B.τ, 0 ≤ A j m t) (l : ℕ) (q : Fin 2)
    (hcrude : Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev 1).om.g l q) (i + 1) mt A) :
    Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev 1).om.g l q) (i + 1) mt (fun j m t ↦
      A j 0 t * (1 : ℝ) ^ m) := by
  refine ⟨hcrude.1, fun w hw j' hj' t ht ↦ ?_⟩
  change _ ≤ A j' 0 t * (1 : ℝ) ^ w.length
  rw [one_pow, mul_one]
  by_cases hw0 : w = []
  · subst hw0
    exact hcrude.2 [] (by simp) j' hj' t ht
  · have hz : ∀ s, iteratedPartialDeriv w ((piece Pr p R Nprev 1).om.g l q s) 0 = 0 := by
      intro s
      by_cases hlq : (l, q) = (1, (0 : Fin 2))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlq
        exact piece_one_om_flat Pr p R Nprev s w hw0
      · have hzero : (piece Pr p R Nprev 1).om.g l q s = fun _ ↦ 0 :=
          funext fun x ↦ (node_column_ring_s_pot_1_aux_mainPiece Pr p R Nprev s x).2.2 l q hlq
        rw [hzero, Analysis.iterPartial_const 0 w hw0]
    have hfun : (fun s ↦ iteratedPartialDeriv w ((piece Pr p R Nprev 1).om.g l q s) 0) = fun _ ↦
        (0 : ℝ) := funext hz
    rw [hfun]
    have : iteratedDerivWithin j' (fun _ : ℝ ↦ (0 : ℝ)) (Icc t₁ B.τ) t = 0 := by norm_num
    rw [this, abs_zero]; exact hA0 _ _ _ ht

/-- Node time rows of the perpendicular velocity parts from those of the weight and of the amplitude
derivatives. -/
private theorem timeRows_nodeColumn_ring_s_asm_3_aux_envCore2 {a b : ℝ} (hab : a < b)
    {c : ℝ} (hc : 2 ≤ c)
    (rg : RingGeom) (xc : ℝ → R2)
    (N : ℝ) (l : ℕ) (X g : ℝ → R2 → ℝ) (K : ℕ) {jm mt : ℕ} {aA aD aX aw : ℝ → ℝ}
    (haA : ∀ t, 0 ≤ aA t) (haD : ∀ t, 0 ≤ aD t)
    (haX : ∀ t, 0 ≤ aX t) (haw : ∀ t, 0 ≤ aw t) {ΛA ΛX Λw Λ R : ℝ} (hΛA : 0 ≤ ΛA) (hΛA' : ΛA ≤ Λ)
    (hΛX : 0 ≤ ΛX) (hΛX' : ΛX ≤ Λ)
    (hΛw : 0 ≤ Λw) (hΛw' : Λw ≤ Λ) (hΛ1 : 1 ≤ Λ) (hR : 0 ≤ R)
    (hRA : Layer.NodeTimeRows (Icc a b) (fun s x ↦
      (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).re) jm mt
      (fun j m t ↦ aA t * ΛA ^ m * (Layer.rowG c j * R ^ j)))
    (hIA : Layer.NodeTimeRows (Icc a b) (fun s x ↦
      (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K x).im) jm mt
      (fun j m t ↦ aA t * ΛA ^ m * (Layer.rowG c j * R ^ j)))
    (hdR : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun s x ↦
      pd d (fun y ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K y).re) x) jm mt
      (fun j m t ↦ aD t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hdI : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun s x ↦
      pd d (fun y ↦ (ARing rg (xc s) N (Layer.phiL l (X s)) (g s) K y).im) x) jm mt
      (fun j m t ↦ aD t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hX : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun s x ↦ pd d (X s) x) jm mt (fun j m t ↦
      aX t * ΛX ^ m * (Layer.rowG c j * R ^ j)))
    (hW : Layer.NodeTimeRows (Icc a b) (fun s x ↦ (rg.radN (xc s) x)⁻¹) jm mt (fun j m t ↦
      aw t * Λw ^ m * (Layer.rowG c j * R ^ j))) :
    ∀ k : Fin 2,
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ vParSRing rg (xc s) N l (X s) (g s) K x k) jm mt
        (fun j m t ↦ (9 * c ^ 12 * |N * l| * (aw t * aA t * aX t)) * (4 * Λ) ^ m *
          (Layer.rowG c j * R ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ vParCRing rg (xc s) N l (X s) (g s) K x k) jm mt
        (fun j m t ↦ (9 * c ^ 12 * |N * l| * (aw t * aA t * aX t)) * (4 * Λ) ^ m *
          (Layer.rowG c j * R ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ vPerpSRing rg (xc s) N l (X s) (g s) K x k) jm mt
        (fun j m t ↦ (3 * c ^ 6 * (aw t * aD t)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ vPerpCRing rg (xc s) N l (X s) (g s) K x k) jm mt
        (fun j m t ↦ (3 * c ^ 6 * (aw t * aD t)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hpar := fun (Are : ℝ → R2 → ℝ) (hAre : Layer.NodeTimeRows (Icc a b) Are jm mt (fun j m t ↦
      aA t * ΛA ^ m * (Layer.rowG c j * R ^ j)))
    (σX : ℝ) (dX : Fin 2) (hσ : σX = 1 ∨ σX = -1) ↦
    timeRows_nodeColumn_ring_s_asm_3_aux_parCore hab hc rg xc N l X Are haA haX haw hΛA hΛA' hΛX
      hΛX' hΛw hΛw' hΛ1 hR hAre hX hW σX hσ dX
  have hperp : ∀ (dA : ℝ → R2 → ℝ), Layer.NodeTimeRows (Icc a b) dA jm mt (fun j m t ↦
      aD t * Λ ^ m * (Layer.rowG c j * R ^ j)) →
      ∀ (σ τ : ℝ), (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) →
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ τ * ((rg.radN (xc s) x)⁻¹ * (σ * dA s x))) jm mt
        (fun j m t ↦ (3 * c ^ 6 * (aw t * aD t)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) := by
    intro dA hdA σ τ hσ hτ
    have hσ1 : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    have hτ1 : |τ| = 1 := by rcases hτ with h | h <;> simp [h]
    have h1 := Layer.nodeRows_const_mul hab hdA σ
    have h1' : Layer.NodeTimeRows (Icc a b) (fun s x ↦ σ * dA s x) jm mt (fun j m t ↦
        aD t * Λ ^ m * (Layer.rowG c j * R ^ j)) :=
      Layer.nodeRows_mono h1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by rw [hσ1]; ring)
    have h2 := Layer.nodeRows_shp_mul hab hc haw haD hΛw hΛw' hΛ0 le_rfl hR le_rfl hR le_rfl hW h1'
    have h3 := Layer.nodeRows_const_mul hab h2 τ
    exact Layer.nodeRows_mono h3 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by rw [hτ1]; ring)
  intro k
  have hcomp := fun s x ↦ timeRows_nodeColumn_ring_s_asm_3_aux_envComp rg (xc s) N l (X s) (g s) K x
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Layer.nodeRows_congr (hpar _ hRA (-1) 1 (Or.inr rfl)) one_pos fun s _ x _ ↦ ?_
      rw [(hcomp s x).1.1]; ring
    · refine Layer.nodeRows_congr (hpar _ hIA (-1) 1 (Or.inr rfl)) one_pos fun s _ x _ ↦ ?_
      rw [(hcomp s x).2.1.1]; ring
    · refine Layer.nodeRows_congr (hperp _ (hdI 1) (-1) 1 (Or.inr rfl) (Or.inl rfl)) one_pos
          fun s _ x _ ↦ ?_
      rw [(hcomp s x).2.2.1.1]; ring
    · refine Layer.nodeRows_congr (hperp _ (hdR 1) (-1) (-1) (Or.inr rfl) (Or.inr rfl)) one_pos
          fun s _ x _ ↦ ?_
      rw [(hcomp s x).2.2.2.1]; ring
  · simp only [Fin.mk_one, Fin.isValue]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Layer.nodeRows_congr (hpar _ hRA 1 0 (Or.inl rfl)) one_pos fun s _ x _ ↦ ?_
      rw [(hcomp s x).1.2]; ring
    · refine Layer.nodeRows_congr (hpar _ hIA 1 0 (Or.inl rfl)) one_pos fun s _ x _ ↦ ?_
      rw [(hcomp s x).2.1.2]; ring
    · refine Layer.nodeRows_congr (hperp _ (hdI 0) 1 1 (Or.inl rfl) (Or.inl rfl)) one_pos
          fun s _ x _ ↦ ?_
      rw [(hcomp s x).2.2.1.2]; ring
    · refine Layer.nodeRows_congr (hperp _ (hdR 0) 1 (-1) (Or.inl rfl) (Or.inr rfl)) one_pos
          fun s _ x _ ↦ ?_
      rw [(hcomp s x).2.2.2.2]; ring

/-- Node time rows of order 0 give smoothness and time-derivative bounds for the value at the node.
-/
theorem timeRows_nodeColumn_ring_s_asm_3_aux_readNode {a b : ℝ} {F : ℝ → R2 → ℝ} {jm : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ}
    (hF : Layer.NodeTimeRows (Icc a b) F jm 0 A) :
    ContDiffOn ℝ ∞ (fun s ↦ F s 0) (Icc a b) ∧ ∀ j ≤ jm, ∀ t ∈ Icc a b,
      |iteratedDerivWithin j (fun s ↦ F s 0) (Icc a b) t| ≤ A j 0 t := by
  obtain ⟨⟨ρ, hρ, hsm⟩, hrows⟩ := hF
  refine ⟨?_, fun j hj t ht ↦ ?_⟩
  · have hg0 : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2))
        (Icc a b) := contDiffOn_id.prodMk contDiffOn_const
    have h := hsm.comp hg0 (fun s hs ↦ Set.mk_mem_prod hs (Metric.mem_ball_self hρ))
    simpa only [Function.comp_def] using h
  · have h := hrows [] (by simp) j hj t ht
    simpa [iteratedPartialDeriv_word] using h

/-- Node time rows of the parallel `cos` part of the velocity of an envelope family, with the
amplitude beyond `a₀`. -/
theorem timeRows_nodeColumn_ring_s_asm_3_aux_F12envW (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (Kd : ℕ) :
    ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∀ (c : ℝ), c₀ ≤ c → ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K' Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K' i L → K'.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      1 + 2 * Kd ≤ 2 * p.M + 3 →
      ∀ (gE : ℝ → R2 → ℝ), (∀ t ∈ Icc t₁ B.τ, ContDiff ℝ ∞ (gE t)) →
      ∀ (l : ℕ), 1 ≤ l → ∀ (k : Fin 2),
      ∀ (ag agR : ℝ → ℝ) (Λg Λr Rg : ℝ), (∀ t, 0 ≤ ag t) → (∀ t, 0 ≤ agR t) → 1 ≤ Λg →
      1 ≤ Λr → 0 ≤ Rg →
        Rg ≤ c * (L + bbar * B.sigma κ) →
        Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) (1 + 2 * Kd) (fun j m t ↦
          ag t * Λg ^ m * (Layer.rowG c j * Rg ^ j)) →
        Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) 1 (fun j m t ↦
          agR t * Λr ^ m * (Layer.rowG c j * Rg ^ j)) →
      ∀ (Λc Λc0 Rc : ℝ), Λc =
        (Λg * (432 * c ^ 18 * 4 ^ (1 + 2 * Kd) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Kd) * 1)) →
        Λc0 = (Λr * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) →
        Rc = (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ)) →
      ∀ (aφ ρr ρw ρrad A₀ A₀R Θ : ℝ → ℝ),
        aφ = (fun t ↦ (l : ℝ) * ‖R.xiN t‖) →
        ρr = (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) →
        ρw = (fun _ ↦ (g.r₀ / 2)⁻¹) → ρrad = (fun _ ↦ 9 * g.r₀ / 8 + 1) →
        A₀ = (fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t)) →
        A₀R = (fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * agR t) * ρr t)) →
        Θ = (fun t ↦ ρr t * (4 * 8 ^ Kd * Λc + 9 * c ^ 6 * p.N * aφ t) *
          (6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * ρw t)) →
      ∀ (Λ : ℝ), Λ = max (max (4 * 8 ^ Kd * Λc) (4 * Λc0)) (max (2 * (p.gauge Cg ^ 2) * K'.P)
          (max (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ 0 * 1) 1)) →
        Layer.NodeTimeRows (Icc t₁ B.τ)
            (fun s x ↦ vParSRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) (i + 1) 0
            (fun j m t ↦
              (9 * c ^ 12 * |p.N * l| *
                ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.range (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)) *
              (4 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ)
            (fun s x ↦ vParCRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) (i + 1) 0
            (fun j m t ↦
              (9 * c ^ 12 * |p.N * l| *
                ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.range (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)) *
              (4 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ)
            (fun s x ↦ vPerpSRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) (i + 1) 0
            (fun j m t ↦ (3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
                (A₀R t * (4 * Λc0) + (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') *
                  (4 * 8 ^ Kd * Λc)))) *
              (2 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ)
            (fun s x ↦ vPerpCRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) (i + 1) 0
            (fun j m t ↦ (3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
                (A₀R t * (4 * Λc0) + (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') *
                  (4 * 8 ^ Kd * Λc)))) *
              (2 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) ∧
        (ContDiffOn ℝ ∞ (fun s ↦ wSRing g (B.xc s) p.N l (R.X s) (gE s) Kd 0 k) (Icc t₁ B.τ) ∧
          ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
            |iteratedDerivWithin j' (fun s ↦ wSRing g (B.xc s) p.N l (R.X s) (gE s) Kd 0 k)
                (Icc t₁ B.τ) t| ≤
              (9 * c ^ 12 * |p.N * l| *
                ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖) +
                3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
                  (A₀R t * (4 * Λc0) + (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') *
                    (4 * 8 ^ Kd * Λc)))) *
              (Layer.rowG c j' * Rc ^ j')) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ)
            (fun s x ↦ vParCRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) (i + 1) 0
            (fun j m t ↦
                (9 * c ^ 12 * |p.N * l| *
                  ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)) *
              (4 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
  classical
  by_cases hβr : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨2, le_rfl, fun c _ ↦ ⟨0, ?_⟩⟩
    intro p hpβ; intros
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβr
  obtain ⟨c₁, hc₁, N₁, hdX⟩ := nodeRows_dX_recipe_split_ring g β Cg
  obtain ⟨c₂, hc₂, N₂, hgs⟩ := nodeRows_gradSqInv_recipe_split_ring g β Cg
  obtain ⟨c₅, _, N₅, -, _⟩ := nodeRows_piece_ring g Pr β Cg hCg
  refine ⟨max (max c₁ c₂) (max c₅ 2), (le_max_right _ _).trans (le_max_right _ _), fun c hc0 ↦
      ⟨max (max N₁ N₂) N₅, ?_⟩⟩
  have hc2 : 2 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc0
  have hc1c : c₁ ≤ c := ((le_max_left _ _).trans (le_max_left _ _)).trans hc0
  have hc2c : c₂ ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc0
  intro p hpβ hN κ B R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp hK gE hgE l hl k ag agR Λg
      Λr Rg hag0 hagR0 hΛg hΛr hRg0 hRgle
    hGEN hREF Λc Λc0 Rc hΛc hΛc0 hRc aφ ρr ρw ρrad A₀ A₀R Θ haφ hρr hρw hρrad hA₀ hA₀R hΘ Λ hΛ
  have hN1 : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hNp1 : 1 ≤ Nprev := hG.Nprev.1
  have htIn : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith))) ht₁
  have hJsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hg1 : 1 ≤ p.gauge Cg := le_trans hG.Aflat.1 hG.Aflat.2
  have hMXb : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 :=
    Xt_le_gauge_ring g Cg p R K' Nprev hH
  have hMX1 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hg1
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hL0 : 0 ≤ L := le_trans (zero_le_one.trans hP1) hPL
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hX := shearDecomp_node_rows_ring_s_pot_3_aux_bridgeX p R K' (by linarith : (1 : ℝ) ≤ c₁)
      hc1c hMX1 hP1 hL0
    (hdX p hpβ hN1 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp _ hMXb hMX1)
  have hGr := shearDecomp_node_rows_ring_s_pot_3_aux_bridgeGrad p R K' (by linarith : (1 : ℝ) ≤ c₂)
      hc2c hMX1 hP1 hL0
    (hgs p hpβ hN2 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp _ hMXb hMX1)
  have hXi := shearDecomp_node_rows_ring_s_pot_3_aux_bridgeXi Pr β Cg p hpβ R K' Nprev hH
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  obtain ⟨hΛc1, hRc0, -, _, _, hA₀0, hΘ0, hk, hRe, hIm⟩ :=
    timeRows_nodeColumn_ring_s_asm_3_aux_AKpkgE g Pr Cg c hc2 Kd p R K' Nprev hH i L hbg hPL
      t₁ bbar ht₁ ht₁τ
      hamp 1 _ hX hGr hXi gE hgE l hl ag hag0 Λg Rg hΛg hRg0 hRgle hGEN Λc Rc hΛc hRc aφ ρr ρw ρrad
        A₀ Θ haφ hρr hρw hρrad hA₀ hΘ
  obtain ⟨_, ΘR, hΘR⟩ : ∃ (x : Unit) (ΘR : ℝ → ℝ), ΘR = fun t ↦
      ρr t * (4 * 8 ^ 0 * Λc0 + 9 * c ^ 6 * p.N * aφ t) *
      (6 * c ^ 6 * (4 * 8 ^ 0 * Λc0) + 9 * c ^ 12 * ρw t) := ⟨(), _, rfl⟩
  obtain ⟨hΛc01, -, -, -, -, hA₀R0, -, hk0, -, -⟩ :=
    timeRows_nodeColumn_ring_s_asm_3_aux_AKpkgE g Pr Cg c hc2 0 p R K' Nprev hH i L hbg hPL
      t₁ bbar ht₁ ht₁τ
      hamp 1 _ hX hGr hXi gE hgE l hl agR hagR0 Λr Rg hΛr hRg0 hRgle hREF Λc0 Rc hΛc0 hRc aφ ρr ρw
        ρrad A₀R ΘR haφ hρr hρw hρrad hA₀R hΘR
  obtain ⟨ha0Re, ha0Im⟩ := hk0 0 le_rfl
  simp only [pow_zero, mul_one, Nat.sub_zero, mul_zero, add_zero] at ha0Re ha0Im
  have htail : ∀ (reim : ℂ → ℝ), (reim = Complex.re ∨ reim = Complex.im) →
      Layer.NodeTimeRows (Icc t₁ B.τ)
        (fun t x ↦ ∑ k' ∈ Finset.Ico 1 (Kd + 1),
          reim (aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) k' x))
        (i + 1) 1 (fun j m t ↦ (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc) ^
          m * (Layer.rowG c j * Rc ^ j)) := by
    intro reim hreim
    have h1 := Layer.nodeRows_sum ht₁τ (Finset.Ico 1 (Kd + 1)) (jm := i + 1) (mt := 1)
      (f := fun k' t x ↦ reim (aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) k' x))
      (A := fun k' j m t ↦ (A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc) ^ m * (Layer.rowG c j * Rc ^ j))
      (fun k' hk' ↦ by
        have hk'K : k' ≤ Kd := by have := (Finset.mem_Ico.mp hk').2; omega
        have hmono : ∀ j m t, (A₀ t * Θ t ^ k') * (4 * 8 ^ k' * Λc) ^ m *
            (Layer.rowG c j * Rc ^ j) ≤
            (A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc) ^ m * (Layer.rowG c j * Rc ^ j) := by
          intro j m t
          have h8 : (4 * 8 ^ k' * Λc) ^ m ≤ (4 * 8 ^ Kd * Λc) ^ m :=
            pow_le_pow_left₀ (by have := zero_le_one.trans hΛc1; positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk'K) (by norm_num))
                (zero_le_one.trans hΛc1)) m
          have h0 : 0 ≤ (A₀ t * Θ t ^ k') * (Layer.rowG c j * Rc ^ j) := by
            have := hA₀0 t; have := hΘ0 t; unfold Layer.rowG; positivity
          nlinarith
        rcases hreim with h | h <;> subst h
        · exact Layer.nodeRows_mono (hk k' hk'K).1 le_rfl (by omega) fun j _ m _ t _ ↦ hmono j m t
        · exact Layer.nodeRows_mono (hk k' hk'K).2 le_rfl (by omega) fun j _ m _ t _ ↦ hmono j m t)
    refine Layer.nodeRows_mono h1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
    simp only [Finset.sum_mul]
  have hsplit : ∀ t x (reim : ℂ → ℝ), (reim = Complex.re ∨ reim = Complex.im) →
      reim (ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) Kd x) =
        reim (aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) 0 x) +
        ∑ k' ∈ Finset.Ico 1 (Kd + 1),
          reim (aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) k' x) := by
    intro t x reim hreim
    have hsum : ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) Kd x =
        aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) 0 x +
        ∑ k' ∈ Finset.Ico 1 (Kd + 1), aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) k' x := by
      rw [ARing, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1)
          (by omega : 1 ≤ Kd + 1),
        Finset.sum_Ico_succ_top (Nat.le_refl 0), Finset.Ico_self, Finset.sum_empty, zero_add]
    rcases hreim with h | h <;> subst h <;> rw [hsum] <;> simp [Complex.re_sum, Complex.im_sum]
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hΛA : 4 * 8 ^ Kd * Λc ≤ Λ := by rw [hΛ]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hΛ0c : 4 * Λc0 ≤ Λ := by rw [hΛ]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hΛX : 2 * (p.gauge Cg ^ 2) * K'.P ≤ Λ := by
    rw [hΛ]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hΛw0 : 36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ 0 * 1 ≤ Λ := by
    rw [hΛ]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have haT0 : ∀ t, 0 ≤ ∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k' := fun t ↦
    Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hA₀0 t) (pow_nonneg (hΘ0 t) _)
  have haA0 : ∀ t, 0 ≤ ∑ k' ∈ Finset.range (Kd + 1), A₀ t * Θ t ^ k' := fun t ↦
    Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hA₀0 t) (pow_nonneg (hΘ0 t) _)
  have hD : ∀ (reim : ℂ → ℝ), (reim = Complex.re ∨ reim = Complex.im) → ∀ d : Fin 2,
      Layer.NodeTimeRows (Icc t₁ B.τ)
        (fun s x ↦ pd d (fun y ↦ reim (ARing g (B.xc s) p.N (Layer.phiL l (R.X s)) (gE s) Kd y)) x)
        (i + 1) 0 (fun j m t ↦
          (A₀R t * (4 * Λc0) + (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') *
            (4 * 8 ^ Kd * Λc)) *
          Λ ^ m * (Layer.rowG c j * Rc ^ j)) := by
    intro reim hreim d
    have ha0 : Layer.NodeTimeRows (Icc t₁ B.τ)
        (fun t x ↦ reim (aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) 0 x)) (i + 1) 1
        (fun j m t ↦ A₀R t * (4 * Λc0) ^ m * (Layer.rowG c j * Rc ^ j)) := by
      rcases hreim with h | h <;> subst h
      · exact Layer.nodeRows_mono ha0Re le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
      · exact Layer.nodeRows_mono ha0Im le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
    have hsumRows := Layer.nodeRows_add ht₁τ ha0 (htail reim hreim)
    have hAK : Layer.NodeTimeRows (Icc t₁ B.τ)
        (fun s y ↦ reim (ARing g (B.xc s) p.N (Layer.phiL l (R.X s)) (gE s) Kd y)) (i + 1) (0 + 1)
        (fun j m t ↦ A₀R t * (4 * Λc0) ^ m * (Layer.rowG c j * Rc ^ j) +
          (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc) ^ m *
            (Layer.rowG c j * Rc ^ j)) :=
      Layer.nodeRows_congr hsumRows one_pos fun t _ x _ ↦ (hsplit t x reim hreim).symm
    have hpd := Layer.nodeRows_pd ht₁τ hAK d
    refine Layer.nodeRows_mono hpd le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    have hr0 : 0 ≤ Layer.rowG c j * Rc ^ j := by unfold Layer.rowG; positivity
    have h1 : (4 * Λc0) ^ (m + 1) ≤ (4 * Λc0) * Λ ^ m := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by have := zero_le_one.trans hΛc01; positivity) hΛ0c m)
        (by have := zero_le_one.trans hΛc01; positivity)
    have h2 : (4 * 8 ^ Kd * Λc) ^ (m + 1) ≤ (4 * 8 ^ Kd * Λc) * Λ ^ m := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by have := zero_le_one.trans hΛc1; positivity) hΛA m)
        (by have := zero_le_one.trans hΛc1; positivity)
    have := hA₀R0 t; have := haT0 t
    calc A₀R t * (4 * Λc0) ^ (m + 1) * (Layer.rowG c j * Rc ^ j) +
          (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc) ^ (m + 1) *
            (Layer.rowG c j * Rc ^ j)
        ≤ A₀R t * ((4 * Λc0) * Λ ^ m) * (Layer.rowG c j * Rc ^ j) +
          (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ((4 * 8 ^ Kd * Λc) * Λ ^ m) *
            (Layer.rowG c j * Rc ^ j) := by
          gcongr
      _ = _ := by ring
  have hRe0 := Layer.nodeRows_mono hRe le_rfl (Nat.zero_le 1) fun _ _ _ _ _ _ ↦ le_rfl
  have hIm0 := Layer.nodeRows_mono hIm le_rfl (Nat.zero_le 1) fun _ _ _ _ _ _ ↦ le_rfl
  have hP2L : K'.P ^ 2 ≤ L := hbg.planar.P2_le
  obtain ⟨-, -, hRφ, -, -, hRw⟩ :=
    shearDecomp_node_rows_ring_s_for_3_aux_rates g hc2 hL1 hP2L hbbar hσ0 (σ := B.sigma κ)
  have hkw0 : 0 ≤ 2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1) := by have := g.r₀_pos; positivity
  have hW : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (g.radN (B.xc t) x)⁻¹) (i + 1) 0
      (fun j m t ↦ (g.r₀ / 2)⁻¹ * (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ 0 * 1) ^
        m * (Layer.rowG c j * Rc ^ j)) := by
    refine Layer.nodeRows_mono (shearDecomp_node_rows_ring_s_for_3_aux_weightRows hbg
        hH.wf hPL hc2 htIn ht₁τ 0) le_rfl le_rfl
      fun j _ m _ t _ ↦ ?_
    have h1 : (3 * c ^ 6 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * L) ^ j ≤ Rc ^ j :=
      pow_le_pow_left₀ (by positivity) (by rw [hRc]; exact hRw) j
    have h0 : 0 ≤ (g.r₀ / 2)⁻¹ * (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ 0 * 1) ^ m *
        Layer.rowG c j := by
      have := g.r₀_pos; unfold Layer.rowG; positivity
    calc (g.r₀ / 2)⁻¹ * (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ 0 * 1) ^ m *
          (Layer.rowG c j * (3 * c ^ 6 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * L) ^ j)
        = ((g.r₀ / 2)⁻¹ * (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ 0 * 1) ^
          m * Layer.rowG c j) *
          (3 * c ^ 6 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * L) ^ j := by ring
      _ ≤ ((g.r₀ / 2)⁻¹ * (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ 0 * 1) ^ m *
          Layer.rowG c j) * Rc ^ j :=
          mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring
  have hXr : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) (i + 1) 0
      (fun j m t ↦ ‖R.xiN t‖ * (2 * (p.gauge Cg ^ 2) * K'.P) ^ m * (Layer.rowG c j * Rc ^ j)) := by
    intro d
    refine Layer.nodeRows_mono (hX.2.2.2.2 0 d) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    have h1 : (L + K'.P ^ 2) ^ j ≤ Rc ^ j :=
      pow_le_pow_left₀ (by positivity) (by rw [hRc]; exact hRφ) j
    have h0 : 0 ≤ ‖R.xiN t‖ * (2 * (p.gauge Cg ^ 2) * K'.P) ^ m * Layer.rowG c j := by
      unfold Layer.rowG; positivity
    calc ‖R.xiN t‖ * (2 * (p.gauge Cg ^ 2) * K'.P) ^ m * (Layer.rowG c j * (L + K'.P ^ 2) ^ j)
        = (‖R.xiN t‖ * (2 * (p.gauge Cg ^ 2) * K'.P) ^ m * Layer.rowG c j) *
          (L + K'.P ^ 2) ^ j := by ring
      _ ≤ (‖R.xiN t‖ * (2 * (p.gauge Cg ^ 2) * K'.P) ^ m * Layer.rowG c j) * Rc ^ j :=
        mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring
  have hcore := timeRows_nodeColumn_ring_s_asm_3_aux_envCore2 ht₁τ hc2 g (fun s ↦ B.xc s) p.N l
      (fun s ↦ R.X s)
    (fun s ↦ gE s) Kd (mt := 0) haA0
    (fun t ↦ by
      have := hA₀R0 t; have := haT0 t; have := zero_le_one.trans hΛc01;
          have := zero_le_one.trans hΛc1; positivity)
    (fun t ↦ norm_nonneg (R.xiN t)) (fun _ ↦ by have := g.r₀_pos; positivity)
    (by have := zero_le_one.trans hΛc1; positivity) hΛA (by positivity) hΛX (by positivity) hΛw0
      hΛ1 hRc0 hRe0 hIm0
    (hD Complex.re (Or.inl rfl)) (hD Complex.im (Or.inr rfl)) hXr hW k
  obtain ⟨h1, h2, h3, h4⟩ := hcore
  have hW0 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ (g.radN (B.xc t) x)⁻¹) (i + 1) 0
      (fun j m t ↦ (g.r₀ / 2)⁻¹ * (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ 0 * 1) ^
        m * (Layer.rowG c j * Rc ^ j)) := hW
  have hparT : ∀ (reim : ℂ → ℝ), (reim = Complex.re ∨ reim = Complex.im) → ∀ (σX : ℝ) (dX : Fin 2),
      (σX = 1 ∨ σX = -1) →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun s x ↦ ((g.radN (B.xc s) x)⁻¹ * ((p.N * l) *
        (∑ k' ∈ Finset.Ico 1 (Kd + 1),
          reim (aRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (gE s) k' x)))) *
          (σX * pd dX (R.X s) x)) (i + 1) 0
        (fun j m t ↦
          (9 * c ^ 12 * |p.N * l| *
            ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)) *
          (4 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
    intro reim hreim σX dX hσ
    have ht0 := Layer.nodeRows_mono (htail reim hreim) le_rfl (Nat.zero_le 1)
        fun _ _ _ _ _ _ ↦ le_rfl
    have h := timeRows_nodeColumn_ring_s_asm_3_aux_parCore ht₁τ hc2 g (fun s ↦ B.xc s) p.N l
        (fun s ↦ R.X s) _ haT0
      (fun t ↦ norm_nonneg (R.xiN t)) (fun _ ↦ by have := g.r₀_pos; positivity)
        (by have := zero_le_one.trans hΛc1; positivity) hΛA
      (by positivity) hΛX (by positivity) hΛw0 hΛ1 hRc0 ht0 hXr hW0 σX hσ dX
    exact Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
  have hIm0 : ∀ t x, (aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) 0 x).im = 0 := by
    intro t x
    change (((g.radN (B.xc t) x * gE t x : ℝ) : ℂ) /
        ((p.N ^ 2 * Layer.gradSq (Layer.phiL l (R.X t)) x : ℝ) : ℂ)).im = 0
    rw [← Complex.ofReal_div, Complex.ofReal_im]
  have hImTail : ∀ t x, (ARing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) Kd x).im =
      ∑ k' ∈ Finset.Ico 1 (Kd + 1),
        (aRing g (B.xc t) p.N (Layer.phiL l (R.X t)) (gE t) k' x).im := by
    intro t x; rw [hsplit t x Complex.im (Or.inr rfl), hIm0, zero_add]
  have hf : Layer.NodeTimeRows (Icc t₁ B.τ) (fun s x ↦
      vParCRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) (i + 1) 0
      (fun j m t ↦
        (9 * c ^ 12 * |p.N * l| *
          ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)) *
        (4 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
    have hcomp := fun s x ↦ timeRows_nodeColumn_ring_s_asm_3_aux_envComp g (B.xc s) p.N l
        (R.X s) (gE s) Kd x
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      refine Layer.nodeRows_congr (hparT Complex.im (Or.inr rfl) (-1) 1 (Or.inr rfl)) one_pos
          fun s _ x _ ↦ ?_
      rw [(hcomp s x).2.1.1, hImTail]; ring
    · simp only [Fin.mk_one, Fin.isValue]
      refine Layer.nodeRows_congr (hparT Complex.im (Or.inr rfl) 1 0 (Or.inl rfl)) one_pos
          fun s _ x _ ↦ ?_
      rw [(hcomp s x).2.1.2, hImTail]; ring
  have hnode : ∀ s ∈ Icc t₁ B.τ, wSRing g (B.xc s) p.N l (R.X s) (gE s) Kd 0 k =
      ((g.radN (B.xc s) 0)⁻¹ * ((p.N * l) *
        (∑ k' ∈ Finset.Ico 1 (Kd + 1),
          (aRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (gE s) k' 0).re))) *
          perpGrad (R.X s) 0 k +
        vPerpSRing g (B.xc s) p.N l (R.X s) (gE s) Kd 0 k := by
    intro s hs
    obtain ⟨-, hgradV, -, hXsm, -, -, -⟩ := hXi s (hJsub hs)
    have hξlo := (hH.stretch s (hJsub hs)).1
    have hgs : Layer.gradSq (R.X s) 0 ≠ 0 := by
      have e : Layer.gradSq (R.X s) 0 = ‖R.xiN s‖ ^ 2 := by cas
      rw [e]; have : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      exact pow_ne_zero 2 (by linarith)
    have hr : g.radN (B.xc s) 0 ≠ 0 :=
      (radN_pos_of_norm_le_half g (B.xc s) (hH.wf.node_ok s (hJsub hs)) 0
        (by rw [norm_zero]; have := g.R₀_pos; positivity)).ne'
    rw [timeRows_nodeColumn_ring_s_asm_3_aux_wS_node g (B.xc s) p.N hNpos.ne' l hl
        (R.X s) _ hXsm hgs hr Kd k]
    congr 2
    rw [hsplit s 0 Complex.re (Or.inl rfl)]; ring
  have hFe : Layer.NodeTimeRows (Icc t₁ B.τ) (fun s x ↦
      ((g.radN (B.xc s) x)⁻¹ * ((p.N * l) *
        (∑ k' ∈ Finset.Ico 1 (Kd + 1),
          (aRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (gE s) k' x).re))) *
          perpGrad (R.X s) x k +
        vPerpSRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) (i + 1) 0
      (fun j m t ↦
        ((9 * c ^ 12 * |p.N * l| *
          ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)) *
          (4 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) +
        ((3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
          (A₀R t * (4 * Λc0) + (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') *
            (4 * 8 ^ Kd * Λc)))) *
          (2 * Λ) ^ m * (Layer.rowG c j * Rc ^ j))) := by
    have h3' : Layer.NodeTimeRows (Icc t₁ B.τ) (fun s x ↦
        vPerpSRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) (i + 1) 0
        (fun j m t ↦
          (3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
            (A₀R t * (4 * Λc0) + (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') *
              (4 * 8 ^ Kd * Λc)))) *
          (2 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) := Layer.nodeRows_mono h3 le_rfl le_rfl
            fun j _ m _ t _ ↦ le_of_eq (by ring)
    refine Layer.nodeRows_add ht₁τ ?_ h3'
    fin_cases k
    · refine Layer.nodeRows_congr (hparT Complex.re (Or.inl rfl) (-1) 1 (Or.inr rfl)) one_pos
          fun s _ x _ ↦ ?_
      simp only [Fin.zero_eta, Fin.isValue]
      rw [(BoussinesqBlowup.perpGrad_apply (R.X s) x).1]; ring
    · refine Layer.nodeRows_congr (hparT Complex.re (Or.inl rfl) 1 0 (Or.inl rfl)) one_pos
          fun s _ x _ ↦ ?_
      simp only [Fin.mk_one, Fin.isValue]
      rw [(BoussinesqBlowup.perpGrad_apply (R.X s) x).2]; ring
  obtain ⟨hFe0, hFeR⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_readNode hFe
  have hEq : EqOn (fun s ↦ wSRing g (B.xc s) p.N l (R.X s) (gE s) Kd 0 k) (fun s ↦ (fun x ↦
      ((g.radN (B.xc s) x)⁻¹ * ((p.N * l) *
        (∑ k' ∈ Finset.Ico 1 (Kd + 1),
          (aRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (gE s) k' x).re))) *
          perpGrad (R.X s) x k +
        vPerpSRing g (B.xc s) p.N l (R.X s) (gE s) Kd x k) 0) (Icc t₁ B.τ) := fun s hs ↦ hnode s hs
  refine ⟨Layer.nodeRows_mono h1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring),
    Layer.nodeRows_mono h2 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring),
    Layer.nodeRows_mono h3 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring),
    Layer.nodeRows_mono h4 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring),
    ⟨hFe0.congr hEq, fun j' hj' t ht ↦ ?_⟩, hf⟩
  rw [iteratedDerivWithin_congr hEq ht]
  refine (hFeR j' hj' t ht).trans (le_of_eq ?_)
  simp only [pow_zero, mul_one]
  ring

/-- The spatial rate `Λc` of the node rows is at most a constant times `(log N) ^ (c + 3 Cg) Q`. -/
theorem timeRows_nodeColumn_ring_s_asm_3_aux_LamcBoundQ (g : RingGeom) (c Cg : ℝ)
    (hc : 2 ≤ c) (Kd : ℕ)
    (p : Layer.LayerParams) (hlg : 1 ≤ Real.log p.N) (P Q : ℝ) (hP : P ≤ p.gauge Cg) (hQ : 0 ≤ Q) :
    ((c * Real.log p.N ^ c * Q) * (432 * c ^ 18 * 4 ^ (1 + 2 * Kd) * (2 * (p.gauge Cg ^ 2) * P)) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Kd) * 1)) ≤
      (c * (432 * c ^ 18 * 4 ^ (1 + 2 * Kd) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Kd) * 1)) *
        Real.log p.N ^ (c + 3 * Cg) * Q := by
  have hr0 := g.r₀_pos
  have hlg0 : 0 ≤ Real.log p.N := by linarith
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hsplit : Real.log p.N ^ (c + 3 * Cg) = Real.log p.N ^ c * (Real.log p.N ^ Cg) ^ 3 := by cas
  rw [hsplit, hgauge]
  have hlc0 : 0 ≤ Real.log p.N ^ c := Real.rpow_nonneg hlg0 _
  have key : (Real.log p.N ^ Cg) ^ 2 * P ≤ (Real.log p.N ^ Cg) ^ 3 := by nlinarith
  have e :
      ((c * Real.log p.N ^ c * Q) *
        (432 * c ^ 18 * 4 ^ (1 + 2 * Kd) * (2 * (Real.log p.N ^ Cg) ^ 2 * P)) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Kd) * 1)) =
      (c * (432 * c ^ 18 * 4 ^ (1 + 2 * Kd) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Kd) * 1)) *
        (Real.log p.N ^ c * ((Real.log p.N ^ Cg) ^ 2 * P)) * Q := by ring
  rw [e]
  have hK0 :
      0 ≤ (c * (432 * c ^ 18 * 4 ^ (1 + 2 * Kd) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Kd) * 1)) := by
    positivity
  exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hlc0) hK0) hQ

/-- `Rc ^ j ≤ max 1 (...) ^ (m0 + 1) (L + b σ) ^ j` for `j ≤ m0 + 1`. -/
theorem timeRows_nodeColumn_ring_s_unq_4_aux_RcPow (g : RingGeom) (c L bσ Rc : ℝ) (hc : 0 ≤ c)
    (hLb : 0 ≤ L + bσ)
    (hRc : Rc = (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bσ))) (m0 j : ℕ)
    (hj : j ≤ m0 + 1) :
    Rc ^ j ≤ (max 1 (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)))) ^ (m0 + 1) *
      (L + bσ) ^ j := by
  have hr₀ := g.r₀_pos
  have hk0 : 0 ≤ 36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) := by positivity
  rw [hRc, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hLb _)
  calc (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1))) ^ j ≤
        (max 1 (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)))) ^ j :=
        pow_le_pow_left₀ hk0 (le_max_right _ _) j
    _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hj

set_option maxHeartbeats 800000 in
-- 321783 heartbeats: 32 `positivity`, 8 `linarith`; 151-line proof, 16-line statement
/-- The ratio `Θ` of consecutive amplitude terms at the node is at most `1/2`, at most
`CΘ (log N) ^ (2 eΛ) Q / (N l)`, and `Θ` times the spatial rate is at most `CΘ (log N) ^ (3 eΛ)`. -/
theorem timeRows_nodeColumn_ring_s_unq_4_aux_ThetaGen (g : RingGeom) (c CΛ eΛ β : ℝ) (hc : 2 ≤ c)
    (hCΛ : 0 ≤ CΛ) (heΛ : 0 ≤ eΛ) (hβ : 0 < β) (hβ' : β ≤ 1 / 80)
    (Kd : ℕ) :
    ∃ CΘ : ℝ, 0 ≤ CΘ ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
    1 ≤ Real.log p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (l : ℕ), 1 ≤ l →
      ∀ (Q : ℝ), 1 ≤ Q → Q ≤ p.N ^ (2 * p.β) → ∀ (Λc : ℝ), 0 ≤ Λc →
      Λc ≤ CΛ * Real.log p.N ^ eΛ * Q →
      ∀ (aφ ρr ρw Θ : ℝ → ℝ), aφ = (fun t ↦ (l : ℝ) * ‖R.xiN t‖) →
      ρr = (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) →
        ρw = (fun _ ↦ (g.r₀ / 2)⁻¹) →
        Θ = (fun t ↦ ρr t * (4 * 8 ^ Kd * Λc + 9 * c ^ 6 * p.N * aφ t) *
          (6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * ρw t)) →
      ∀ (t : ℝ), (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ →
        Θ t ≤ 1 / 2 ∧ Θ t ≤ CΘ * Real.log p.N ^ (2 * eΛ) * Q * p.N⁻¹ * (l : ℝ)⁻¹ ∧
        Θ t * (4 * 8 ^ Kd * Λc) ≤ CΘ * Real.log p.N ^ (3 * eΛ) := by
  have hr₀ := g.r₀_pos
  set A : ℝ := 4 * 8 ^ Kd * CΛ with hA
  set w : ℝ := 9 * c ^ 12 * (g.r₀ / 2)⁻¹
  have hA0 : 0 ≤ A := by positivity
  have hw0 : 0 ≤ w := by positivity
  set C1 : ℝ := 24 * c ^ 6 * A ^ 2 + 4 * A * w + 108 * c ^ 12 * A + 18 * c ^ 6 * w
  have hC10 : 0 ≤ C1 := by positivity
  set CΘ : ℝ := C1 * (1 + A) with hCΘ
  have hCΘ0 : 0 ≤ CΘ := by positivity
  have hC1le : C1 ≤ CΘ := by rw [hCΘ]; nlinarith
  obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb (2 * C1) (2 * eΛ) (1 - 2 * β) (by linarith)
  refine ⟨CΘ, hCΘ0, max N₀ 1, ?_⟩
  intro p hpβ hpN hlg κ B R l hl Q hQ1 hQN Λc hΛc0 hΛcb aφ ρr ρw Θ haφ hρr hρw hΘ t hξ
  set lg : ℝ := Real.log p.N
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (le_max_right _ _).trans hpN
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hl1 : 1 ≤ (l : ℝ) := by exact_mod_cast hl
  have hξhalf : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hξpos : 0 < ‖R.xiN t‖ := lt_of_lt_of_le hξhalf hξ
  have hlg0 : 0 < lg := by linarith
  have hlg1e : ∀ e : ℝ, 0 ≤ e → 1 ≤ lg ^ e := fun e he ↦ Real.one_le_rpow hlg he
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ1
  have hNinv0 : 0 ≤ p.N⁻¹ := inv_nonneg.2 hNpos.le
  have hNinv1 : p.N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hlinv1 : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1
  have hlinv0 : 0 ≤ (l : ℝ)⁻¹ := inv_nonneg.2 hl0.le
  have hN2β : p.N ^ (2 * p.β) * p.N⁻¹ ≤ 1 := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos]
    calc p.N ^ (2 * p.β + -1) ≤
          p.N ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hpβ]; linarith)
      _ = 1 := Real.rpow_zero _
  have hQN1 : Q * p.N⁻¹ ≤ 1 := (mul_le_mul_of_nonneg_right hQN hNinv0).trans hN2β
  set X : ℝ := p.N * (l : ℝ) * ‖R.xiN t‖ with hX
  have hXpos : 0 < X := by positivity
  have hXge : p.N * l * (1 / 2) ≤ X := by
    rw [hX]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ hξ
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hinvX : X⁻¹ ≤ 2 * (p.N⁻¹ * (l : ℝ)⁻¹) := by
    calc X⁻¹ ≤ (p.N * l * (1 / 2))⁻¹ := by
          rw [inv_le_inv₀ hXpos (by positivity)]; exact hXge
      _ = 2 * (p.N⁻¹ * (l : ℝ)⁻¹) := by rw [mul_inv, mul_inv]; norm_num; ring
  have hinvX2 : (X ^ 2)⁻¹ ≤ 4 * (p.N⁻¹ * (l : ℝ)⁻¹) * p.N⁻¹ := by
    have h1 : (X ^ 2)⁻¹ = X⁻¹ * X⁻¹ := by rw [sq, mul_inv]
    have hX0 : 0 ≤ X⁻¹ := inv_nonneg.2 hXpos.le
    rw [h1]
    calc X⁻¹ * X⁻¹ ≤ (2 * (p.N⁻¹ * (l : ℝ)⁻¹)) * (2 * (p.N⁻¹ * (l : ℝ)⁻¹)) := mul_le_mul hinvX hinvX
          hX0 (by positivity)
      _ = 4 * (p.N⁻¹ * (l : ℝ)⁻¹) * p.N⁻¹ * (l : ℝ)⁻¹ := by ring
      _ ≤ 4 * (p.N⁻¹ * (l : ℝ)⁻¹) * p.N⁻¹ * 1 := mul_le_mul_of_nonneg_left hlinv1 (by positivity)
      _ = _ := mul_one _
  set a : ℝ := 4 * 8 ^ Kd * Λc with ha
  have ha0 : 0 ≤ a := by positivity
  have hab : a ≤ A * lg ^ eΛ * Q := by
    rw [ha, hA]
    calc 4 * 8 ^ Kd * Λc ≤ 4 * 8 ^ Kd * (CΛ * lg ^ eΛ * Q) := mul_le_mul_of_nonneg_left hΛcb
          (by positivity)
      _ = _ := by ring
  have hΘt : Θ t = 6 * c ^ 6 * a ^ 2 * (X ^ 2)⁻¹ + a * w * (X ^ 2)⁻¹ + 54 * c ^ 12 * a * X⁻¹ +
      9 * c ^ 6 * w * X⁻¹ := by
    grind
  have hS0 : 0 ≤ Q * p.N⁻¹ * (l : ℝ)⁻¹ := by positivity
  have hlg2 : lg ^ eΛ ≤ lg ^ (2 * eΛ) := Real.rpow_le_rpow_of_exponent_le hlg (by linarith)
  have hlg2e : lg ^ eΛ * lg ^ eΛ = lg ^ (2 * eΛ) := by rw [← Real.rpow_add hlg0]; ring_nf
  have hlg2e0 : 0 ≤ lg ^ (2 * eΛ) := Real.rpow_nonneg hlg0.le _
  have hT1 : 6 * c ^ 6 * a ^ 2 * (X ^ 2)⁻¹ ≤
      (24 * c ^ 6 * A ^ 2) * lg ^ (2 * eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) := by
    have h1 : a ^ 2 ≤ (A * lg ^ eΛ * Q) ^ 2 := pow_le_pow_left₀ ha0 hab 2
    calc 6 * c ^ 6 * a ^ 2 * (X ^ 2)⁻¹ ≤
          6 * c ^ 6 * (A * lg ^ eΛ * Q) ^ 2 * (4 * (p.N⁻¹ * (l : ℝ)⁻¹) * p.N⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hinvX2 (by positivity)
            (by positivity)
      _ = (24 * c ^ 6 * A ^ 2) * (lg ^ eΛ * lg ^ eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) *
          (Q * p.N⁻¹) := by ring
      _ ≤ (24 * c ^ 6 * A ^ 2) * (lg ^ eΛ * lg ^ eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left hQN1 (by positivity)
      _ = _ := by rw [hlg2e, mul_one]
  have hT2 : a * w * (X ^ 2)⁻¹ ≤ (4 * A * w) * lg ^ (2 * eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) := by
    calc a * w * (X ^ 2)⁻¹ ≤ (A * lg ^ eΛ * Q) * w * (4 * (p.N⁻¹ * (l : ℝ)⁻¹) * p.N⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hab hw0) hinvX2 (by positivity) (by positivity)
      _ = (4 * A * w) * lg ^ eΛ * (Q * p.N⁻¹ * (l : ℝ)⁻¹) * p.N⁻¹ := by ring
      _ ≤ (4 * A * w) * lg ^ (2 * eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) * 1 := by
          apply mul_le_mul _ hNinv1 hNinv0 (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlg2 (by positivity)) hS0
      _ = _ := mul_one _
  have hT3 : 54 * c ^ 12 * a * X⁻¹ ≤
      (108 * c ^ 12 * A) * lg ^ (2 * eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) := by
    calc 54 * c ^ 12 * a * X⁻¹ ≤ 54 * c ^ 12 * (A * lg ^ eΛ * Q) * (2 * (p.N⁻¹ * (l : ℝ)⁻¹)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hab (by positivity)) hinvX (inv_nonneg.2 hXpos.le)
            (by positivity)
      _ = (108 * c ^ 12 * A) * lg ^ eΛ * (Q * p.N⁻¹ * (l : ℝ)⁻¹) := by ring
      _ ≤ (108 * c ^ 12 * A) * lg ^ (2 * eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlg2 (by positivity)) hS0
  have hT4 : 9 * c ^ 6 * w * X⁻¹ ≤ (18 * c ^ 6 * w) * lg ^ (2 * eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) := by
    have hQ1' : p.N⁻¹ * (l : ℝ)⁻¹ ≤ lg ^ (2 * eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) := by
      calc p.N⁻¹ * (l : ℝ)⁻¹ = 1 * (1 * (p.N⁻¹ * (l : ℝ)⁻¹)) := by ring
        _ ≤ lg ^ (2 * eΛ) * (Q * (p.N⁻¹ * (l : ℝ)⁻¹)) :=
            mul_le_mul (hlg1e _ (by linarith)) (mul_le_mul_of_nonneg_right hQ1 (by positivity))
              (by positivity) hlg2e0
        _ = _ := by ring
    calc 9 * c ^ 6 * w * X⁻¹ ≤
          9 * c ^ 6 * w * (2 * (p.N⁻¹ * (l : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hinvX
          (by positivity)
      _ = (18 * c ^ 6 * w) * (p.N⁻¹ * (l : ℝ)⁻¹) := by ring
      _ ≤ (18 * c ^ 6 * w) * (lg ^ (2 * eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hQ1' (by positivity)
      _ = _ := by ring
  have hΘb : Θ t ≤ C1 * lg ^ (2 * eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) := by linarith
  have hΘb' : Θ t ≤ CΘ * lg ^ (2 * eΛ) * Q * p.N⁻¹ * (l : ℝ)⁻¹ := by
    calc Θ t ≤ C1 * lg ^ (2 * eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) := hΘb
      _ ≤ CΘ * lg ^ (2 * eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1le hlg2e0) hS0
      _ = _ := by ring
  refine ⟨?_, hΘb', ?_⟩
  · have hN₀' := hN₀ p.N ((le_max_left _ _).trans hpN)
    have hQle : Q * p.N⁻¹ * (l : ℝ)⁻¹ ≤ p.N ^ (2 * p.β) * p.N⁻¹ := by
      calc Q * p.N⁻¹ * (l : ℝ)⁻¹ ≤ Q * p.N⁻¹ := mul_le_of_le_one_right (by positivity) hlinv1
        _ ≤ p.N ^ (2 * p.β) * p.N⁻¹ := mul_le_mul_of_nonneg_right hQN hNinv0
    have h1 : Θ t ≤ C1 * lg ^ (2 * eΛ) * (p.N ^ (2 * p.β) * p.N⁻¹) :=
      hΘb.trans (mul_le_mul_of_nonneg_left hQle (by positivity))
    have h2 : C1 * lg ^ (2 * eΛ) * (p.N ^ (2 * p.β) * p.N⁻¹) =
        (2 * C1 * lg ^ (2 * eΛ)) * p.N ^ (-(1 - 2 * β)) / 2 := by
      rw [hpβ, ← Real.rpow_neg_one, ← Real.rpow_add hNpos, show 2 * β + -1 =
          -(1 - 2 * β) by ring]; ring
    have h3 : (2 * C1 * lg ^ (2 * eΛ)) * p.N ^ (-(1 - 2 * β)) ≤ 1 := by
      rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
      exact hN₀'
    rw [h2] at h1; linarith
  · have hlg3 : lg ^ (2 * eΛ) * lg ^ eΛ = lg ^ (3 * eΛ) := by rw [← Real.rpow_add hlg0]; ring_nf
    have h4β : p.N ^ (2 * p.β) * p.N⁻¹ * p.N ^ (2 * p.β) ≤ 1 := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      calc p.N ^ (2 * p.β + -1 + 2 * p.β) ≤
            p.N ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hpβ]; linarith)
        _ = 1 := Real.rpow_zero _
    have hN4 : Q * p.N⁻¹ * Q ≤ 1 := by
      calc Q * p.N⁻¹ * Q ≤ p.N ^ (2 * p.β) * p.N⁻¹ * p.N ^ (2 * p.β) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hQN hNinv0) hQN hQ0 (by positivity)
        _ ≤ 1 := h4β
    calc Θ t * (4 * 8 ^ Kd * Λc) = Θ t * a := by rw [ha]
      _ ≤ (C1 * lg ^ (2 * eΛ) * (Q * p.N⁻¹ * (l : ℝ)⁻¹)) * (A * lg ^ eΛ * Q) :=
        mul_le_mul hΘb hab ha0 (by positivity)
      _ = (C1 * A) * (lg ^ (2 * eΛ) * lg ^ eΛ) * ((Q * p.N⁻¹ * Q) * (l : ℝ)⁻¹) := by ring
      _ ≤ (C1 * A) * (lg ^ (2 * eΛ) * lg ^ eΛ) * (1 * 1) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul hN4 hlinv1 hlinv0 zero_le_one) (by positivity)
      _ = (C1 * A) * lg ^ (3 * eΛ) := by rw [hlg3]; ring
      _ ≤ CΘ * lg ^ (3 * eΛ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlg0.le _)
          rw [hCΘ]; nlinarith

/-- Closing arithmetic of the node column bound into `|ν| Cv lg ^ Cv rate ^ a E / N ^ d`. -/
theorem timeRows_nodeColumn_ring_s_asm_3_aux_closeArith
    (C e Cv cpow κpow M1 Cnt lg ν E N rate rG Rca extra : ℝ) (d a : ℕ)
    (hC : 0 ≤ C) (hK : C * cpow * κpow * M1 ≤ Cv) (he : e ≤ Cv) (hlg : 1 ≤ lg)
    (hE : 0 ≤ E) (hN : 0 < N) (hrate : 0 ≤ rate) (hcpow : 0 ≤ cpow)
    (hrG : 0 ≤ rG) (hrG' : rG ≤ cpow) (hRca : 0 ≤ Rca) (hRca' : Rca ≤ κpow * rate ^ a)
    (hCnt : 0 ≤ Cnt) (hCnt' : Cnt ≤ M1)
    (hx0 : 0 ≤ extra) (hx1 : extra ≤ 1) :
    C * lg ^ e * |ν| * (Cnt * E) * ((N⁻¹) ^ d * extra) * (rG * Rca) ≤
      |ν| * (Cv * lg ^ Cv * rate ^ a * E) / N ^ d := by
  have hlgE : lg ^ e ≤ lg ^ Cv := Real.rpow_le_rpow_of_exponent_le hlg he
  have hlg0 : 0 ≤ lg ^ e := Real.rpow_nonneg (by linarith) _
  have hinv : (N⁻¹) ^ d * extra ≤ (N ^ d)⁻¹ := by cas
  have h1 : rG * Rca ≤ cpow * (κpow * rate ^ a) := mul_le_mul hrG' hRca' hRca hcpow
  have h2 : Cnt * E ≤ M1 * E := mul_le_mul_of_nonneg_right hCnt' hE
  have hA : C * lg ^ e * |ν| ≤ C * lg ^ Cv * |ν| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlgE hC) (abs_nonneg ν)
  have hA0 : 0 ≤ C * lg ^ Cv * |ν| := by have := hlg0.trans hlgE; positivity
  have hX0 : 0 ≤ (N⁻¹) ^ d * extra := by positivity
  calc C * lg ^ e * |ν| * (Cnt * E) * ((N⁻¹) ^ d * extra) * (rG * Rca)
      ≤ C * lg ^ Cv * |ν| * (M1 * E) * (N ^ d)⁻¹ * (cpow * (κpow * rate ^ a)) := by
        have s1 : C * lg ^ e * |ν| * (Cnt * E) ≤ C * lg ^ Cv * |ν| * (M1 * E) :=
          mul_le_mul hA h2 (by positivity) hA0
        have s2 : C * lg ^ e * |ν| * (Cnt * E) * ((N⁻¹) ^ d * extra) ≤
            C * lg ^ Cv * |ν| * (M1 * E) * (N ^ d)⁻¹ :=
          mul_le_mul s1 hinv hX0 (by have := hCnt.trans hCnt'; positivity)
        exact mul_le_mul s2 h1 (by positivity) (by have := hCnt.trans hCnt'; positivity)
  _ = (C * cpow * κpow * M1) * lg ^ Cv * rate ^ a * E * |ν| / N ^ d := by ring
  _ ≤ Cv * lg ^ Cv * rate ^ a * E * |ν| / N ^ d := by
        have : 0 ≤ lg ^ Cv * rate ^ a * E * |ν| / N ^ d := by positivity
        have h3 := mul_le_mul_of_nonneg_right hK this
        calc (C * cpow * κpow * M1) * lg ^ Cv * rate ^ a * E * |ν| / N ^ d
            = (C * cpow * κpow * M1) * (lg ^ Cv * rate ^ a * E * |ν| / N ^ d) := by ring
          _ ≤ Cv * (lg ^ Cv * rate ^ a * E * |ν| / N ^ d) := h3
          _ = _ := by ring
  _ = |ν| * (Cv * lg ^ Cv * rate ^ a * E) / N ^ d := by ring

end Layer
end Ring
end EulerBlowup
