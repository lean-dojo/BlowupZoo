/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.TimeRates.Shear.StructuredShear
import EulerBlowup.Layer.Recipe.RowsG5O12.QuadraticSources
import EulerBlowup.Layer.TimeRates.NodeColumnB.NodeRows
import EulerBlowup.SolutionConstruction.LayerRows.SiteGradJets
import PDE.Analysis.Normed.PiLp.CompareExp

public import EulerBlowup.SolutionConstruction.LayerRows.SiteGradTaylor
import CAS.CEGA

/-!
# Time rows of the node normal pairing

The layer velocity splits into the packet velocities, the remainder of the velocity law and the mean
correction (`timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_Udec0`), and each part has rows of its
component along `ξ` at the node. Together they bound the time derivatives of `⟨ξ, vLayer(0)⟩` on
windows after the switch on (`timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_main`). We also prove
`timeRows_inner_xi_ring`, which turns rows of a vector field carrying an envelope into rows of the
pairing `⟪ξ, V⟫`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer EulerBlowup.Ring.Tower

variable {g : RingGeom} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- At the node, the component along `ξ` of the ring packet velocity splits into its sine and cosine
parts. -/
private theorem timeRows_vLayer_nodeNormal_ring_s_asm_3_aux_vKnormal_node (rg : RingGeom) (xc : R2)
    (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : Layer.PhaseRegimeRing rg X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (K : ℕ) (ϑ : ℝ)
    (hX0 : X 0 = 0) (ξ : R2) (hξ : N • Layer.gradV X 0 = ξ) :
    inner ℝ ξ (Layer.vKRing rg xc N (Layer.phiL l X) ϑ g K 0) =
      Real.sin ϑ * inner ℝ ξ (Layer.vPerpSRing rg xc N l X g K 0) +
        Real.cos ϑ * inner ℝ ξ (Layer.vPerpCRing rg xc N l X g K 0) := by
  rw [Layer.vK_ring_eq_sin_add_cos rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ 0]
  have hΦ : Layer.phaseΦ N l X ϑ 0 = ϑ := by simp [Layer.phaseΦ, Layer.phiL, hX0]
  rw [hΦ]
  have hperp0 : inner ℝ ξ (perpGrad X 0) = 0 := by
    rw [← hξ]
    have hp0 : perpGrad X 0 0 = -pd 1 X 0 := by simp [perpGrad, e]
    have hp1 : perpGrad X 0 1 = pd 0 X 0 := by simp [perpGrad, e]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, Layer.gradV, e, hp0, hp1]
    ring
  have hparS : inner ℝ ξ (Layer.vParSRing rg xc N l X g K 0) = 0 := by
    unfold Layer.vParSRing; rw [inner_smul_right, hperp0, mul_zero]
  have hparC : inner ℝ ξ (Layer.vParCRing rg xc N l X g K 0) = 0 := by
    unfold Layer.vParCRing; rw [inner_smul_right, hperp0, mul_zero]
  simp only [Layer.vSRing, Layer.vCRing, inner_add_right, inner_smul_right,
      hparS, hparC, zero_add]

/-- Decomposition of the layer velocity into the packet velocities, the remainder of the velocity
law and the mean correction velocity. -/
theorem timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_Udec0 (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev Cg : ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (hH : Layer.RecipeHyp p R K' Nprev Cg) (Kd : ℕ) (c' : Fin 2) (s : ℝ) (hs' : s ∈ Icc B.tIn B.τ) :
    ∀ x ∈ Metric.ball (0 : R2) (g.R₀ / 2),
    Layer.vLayer Kop Pr p R Nprev χ₀ s x c' =
      (∑ j ∈ Finset.range p.M,
        ∑ lq ∈ Finset.range ((Layer.piece Pr p R Nprev (j + 1)).om.L +
          1) ×ˢ (Finset.univ : Finset (Fin 2)),
        (if 1 ≤ lq.1 then
          (Layer.vKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
            ((Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) Kd x) c' +
          (KN Kop (B.xc s) (fun y ↦
            Layer.rKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
              ((Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) Kd y /
              g.radN (B.xc s) y) x) c'
         else 0)) +
      (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) c' := by
  classical
  intro x hx
  set N := p.N
  have hwf := hH.wf
  have hN1 : 1 ≤ N := by have := hH.gauge.N_ge; linarith [Real.add_one_le_exp (1 : ℝ)]
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((Layer.piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ
      (Finset.univ : Finset (Fin 2)) with hsj
  set gq : ℕ → ℕ × Fin 2 → ℝ → R2 → ℝ :=
    fun j lq s ↦ (Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s with hgq
  have hxc : g.NodeOK (B.xc s) := hwf.node_ok s hs'
  have hph : Layer.PhaseRegimeRing g (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell) :=
    hH.phase s hs'
  obtain ⟨hvel, -, -, -⟩ :=
    Layer.timeRows_shearDecomp_ring_s_asm_5_aux_C5b g Kop hK Pr p R K' Nprev Cg χ₀ hχ hH s hs'
  set U0 : Set R2 := Metric.ball (0 : R2) (g.R₀ / 2)
  have hU0H : U0 ⊆ Layer.halfPlaneN g (B.xc s) := fun x hx ↦
    (Layer.radN_pos_mem_halfPlane g (B.xc s) hxc).1 x
      (Metric.ball_subset_ball (by linarith [g.R₀_pos]) hx)
  have hxH : x ∈ Layer.halfPlaneN g (B.xc s) := hU0H hx
  have hgd : ∀ j, ∀ lq : ℕ × Fin 2, ContDiff ℝ ∞ (gq j lq s) ∧ tsupport (gq j lq s) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro j lq
    have hsm :=
      (Layer.piece_smooth_ring Pr (p.β) Cg p rfl R K' Nprev hH (j + 1)
          (Nat.succ_pos j) s hs' lq.1 lq.2).2.1
    refine ⟨hsm.1, ?_⟩
    have hsp :=
      ((Layer.layer_tsupport_subset_seedSupp_ring Pr p R K' Nprev Cg hH s hs').1 (j + 1)
          (Nat.succ_pos j) lq.1 lq.2).2.1
    exact hsp.trans (Layer.layer_tsupport_subset_seedSupp_ring Pr p R K' Nprev Cg hH s hs').2
  have hfun : Layer.vLayer Kop Pr p R Nprev χ₀ s x c' =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
        (KN Kop (B.xc s) (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s)) x)
          c') +
      (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) c' := by
    rw [hvel, PiLp.add_apply, R2.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsj, Finset.sum_product, R2.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [R2.sum_apply]
  rw [hfun]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun lq _ ↦ ?_
  by_cases hl : 1 ≤ lq.1
  · simp only [hl, ite_true]
    obtain ⟨hgc, hgs⟩ := hgd j lq
    have hid := Layer.KN_packet_sub_vK_ring g Kop hK (B.xc s) hxc (R.X s) p.M
        p.gammaStar K'.CX _ hph N
        hN1 lq.1 hl (gq j lq s)
      hgc hgs Kd (Analysis.slotPhase lq.2)
    have := hid x hxH
    rw [← this]
    (rw [PiLp.sub_apply]; ring)
  · simp only [hl, ite_false]
    have hl0 : lq.1 = 0 := by omega
    have hg0 : gq j lq s = fun _ ↦ 0 := by
      simp only [hgq, hl0]
      exact (Layer.piece_bands_ring Pr p R Nprev (j + 1) (Nat.succ_pos j)).2.2.2.2.2.1 lq.2 s
    rw [hg0, Layer.timeRows_shearDecomp_ring_s_asm_4_aux_KN_zero g Kop hK]
    simp only [PiLp.zero_apply]

/-- The same decomposition of the component along `ξ` at the node. -/
private theorem timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_pairDec (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev Cg : ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (hH : Layer.RecipeHyp p R K' Nprev Cg) (Kd : ℕ) (ξ : ℝ → R2) (s : ℝ) (hs' : s ∈ Icc B.tIn B.τ) :
    inner ℝ (ξ s) (Layer.vLayer Kop Pr p R Nprev χ₀ s 0) =
      (∑ j ∈ Finset.range p.M,
        ∑ lq ∈ Finset.range ((Layer.piece Pr p R Nprev (j + 1)).om.L +
          1) ×ˢ (Finset.univ : Finset (Fin 2)),
        (if 1 ≤ lq.1 then
          inner ℝ (ξ s) (Layer.vKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s))
              (Analysis.slotPhase lq.2)
            ((Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) Kd 0) +
          inner ℝ (ξ s) (KN Kop (B.xc s) (fun y ↦
            Layer.rKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
              ((Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) Kd y /
              g.radN (B.xc s) y) 0)
         else 0)) +
      inner ℝ (ξ s) (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s 0) := by
  classical
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (g.R₀ / 2) :=
    Metric.mem_ball_self (by linarith [g.R₀_pos])
  have hvec : Layer.vLayer Kop Pr p R Nprev χ₀ s 0 =
      (∑ j ∈ Finset.range p.M,
        ∑ lq ∈ Finset.range ((Layer.piece Pr p R Nprev (j + 1)).om.L +
          1) ×ˢ (Finset.univ : Finset (Fin 2)),
        (if 1 ≤ lq.1 then
          Layer.vKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
            ((Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) Kd 0 +
          KN Kop (B.xc s) (fun y ↦
            Layer.rKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
              ((Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) Kd y /
              g.radN (B.xc s) y) 0
         else 0)) +
      Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s 0 := by
    ext c'
    rw [timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_Udec0 g Kop hK Pr p R K' Nprev Cg χ₀ hχ hH
        Kd c' s hs' 0 h0,
      PiLp.add_apply, R2.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [R2.sum_apply]
    refine Finset.sum_congr rfl fun lq _ ↦ ?_
    split_ifs <;> simp [PiLp.add_apply]
  rw [hvec, inner_add_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun lq _ ↦ ?_
  split_ifs
  · rw [inner_add_right]
  · rw [inner_zero_right]

/-- Rows of the remainder velocity at the node. -/
theorem timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_rem0 (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (Kd : ℕ) :
    ∃ Cu : ℕ → ℝ, (∀ n, 0 ≤ Cu n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K' : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K' Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K' i L → K'.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      Nprev ≤ L → 0 ≤ bbar → (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q jc : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ (KN Kop (B.xc s) (fun y ↦
            Layer.rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
              ((Layer.piece Pr p R Nprev n).om.g l q s) Kd y /
              g.radN (B.xc s) y) 0) jc) (Icc t₁ B.τ) ∧
        ∀ (j' : ℕ), j' ≤ i + 1 → 2 * j' + 6 ≤ Kd → ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦ (KN Kop (B.xc s) (fun y ↦
              Layer.rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
                ((Layer.piece Pr p R Nprev n).om.g l q s) Kd y /
                g.radN (B.xc s) y) 0) jc) (Icc t₁ B.τ) t| ≤
            Cu j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 : ℝ)) *
              (B.nu κ p.N * Layer.envScale p R n t) := by
  obtain ⟨Cu, hCu0, Nthr, h⟩ := timeRows_iterPartial_KN_rK_ring g Kop hK Pr β Cg hCg Kd 0
  refine ⟨fun j' ↦ Cu j' 0, fun j' ↦
      hCu0 j' 0, Nthr, fun p hp hN κ B R K' Nprev hRH hAmp i L hBg hPL' t₁ bbar ht₁ ht₁τ
    hNL hb0 hrows n hn1 hnM l hl q jc ↦ ?_⟩
  exact h p hp hN R K' Nprev hRH hAmp i L hBg hPL' t₁ bbar ht₁ ht₁τ hNL hb0 hrows
    (by have := p.β_le; rw [hp] at this; norm_num; linarith) n hn1 hnM l hl q jc [] (by simp)

/-- Rows of the mean correction velocity at the node. -/
theorem timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_corr0 (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∃ Cc : ℕ → ℝ, (∀ a, 0 ≤ Cc a) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K' : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K' Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K' i L → K'.P ≤ L → i ≤ p.m0 →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ → Nprev ≤ L → 0 ≤ bbar →
      (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (jc : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s 0) jc)
          (Icc t₁ B.τ) ∧
        ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦
              (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s 0) jc) (Icc t₁ B.τ) t| ≤
            Cc j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 : ℝ)) *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  obtain ⟨Cc, hCc0, Nthr, h⟩ := timeRows_iterPartial_corrVelR_ring g Kop hK Pr β Cg hCg χ₀ hχ 0
  exact ⟨Cc, hCc0, Nthr,
      fun p hp hN κ B R K' Nprev hRH hAmp i L hBg hPL him t₁ bbar ht₁ ht₁τ hNL hb0 hrows jc ↦
    h p hp hN R K' Nprev hRH hAmp i L hBg hPL him t₁ bbar ht₁ ht₁τ hNL hb0 hrows jc [] (by simp)⟩

/-- Rows of `⟨ξ, V⟩` from rows of `ξ` and of the components of `V`. -/
theorem timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_pair {a b : ℝ} (hab : a < b) (ξ V : ℝ → R2)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b)
    (hξs : ContDiffOn ℝ ∞ ξ (Icc a b))
    (hVs : ∀ jc : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ V s jc) (Icc a b))
    {cξ cV : ℕ → ℝ} {Rξ RV R Xξ XV : ℝ} (hcξ : ∀ k, 0 ≤ cξ k) (hcV : ∀ k, 0 ≤ cV k)
    (hXξ : 0 ≤ Xξ) (hXV : 0 ≤ XV)
    (hRξ : 0 ≤ Rξ) (hRV : 0 ≤ RV) (hRξR : Rξ ≤ R) (hRVR : RV ≤ R)
    (hξr : ∀ k ≤ n, ‖iteratedDerivWithin k ξ (Icc a b) t‖ ≤ cξ k * Rξ ^ k * Xξ)
    (hVr : ∀ jc : Fin 2, ∀ k ≤ n,
      |iteratedDerivWithin k (fun s ↦ V s jc) (Icc a b) t| ≤ cV k * RV ^ k * XV) :
    ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (ξ s) (V s)) (Icc a b) ∧
    |iteratedDerivWithin n (fun s ↦ inner ℝ (ξ s) (V s)) (Icc a b) t| ≤
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * cξ k * (2 * cV (n - k))) * R ^ n *
        (Xξ * XV) := by
  have hVs' : ContDiffOn ℝ ∞ V (Icc a b) := contDiffOn_euclidean.2 hVs
  set Bi : R2 →L[ℝ] R2 →L[ℝ] ℝ := innerSL ℝ (E := R2) with hBi
  have hBin : ‖Bi‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, hBi, innerSL_apply_norm]
  have hfun : (fun s ↦ inner ℝ (ξ s) (V s)) = fun s ↦ Bi (ξ s) (V s) := by rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact (Bi.contDiff.comp_contDiffOn hξs).clm_apply hVs'
  have hVb : ∀ k ≤ n, ‖iteratedDerivWithin k V (Icc a b) t‖ ≤ (2 * cV k) * RV ^ k * XV := by
    intro k hk
    set v : R2 := iteratedDerivWithin k V (Icc a b) t with hv
    have hcomp : ∀ jc : Fin 2, v jc = iteratedDerivWithin k (fun s ↦ V s jc) (Icc a b) t :=
      fun jc ↦ by
      rw [hv, BoussinesqBlowup.Layer.duhamelNodeVec_rows_aux_coord hab V hVs' jc k ht]
    have hnorm : ‖v‖ ≤ |v 0| + |v 1| := (PiLp.norm_le_sum_norm v).trans_eq (Fin.sum_univ_two _)
    have h0 := hVr 0 k hk
    have h1 := hVr 1 k hk
    rw [← hcomp 0] at h0
    rw [← hcomp 1] at h1
    calc ‖v‖ ≤ |v 0| + |v 1| := hnorm
      _ ≤ cV k * RV ^ k * XV + cV k * RV ^ k * XV := add_le_add h0 h1
      _ = (2 * cV k) * RV ^ k * XV := by ring
  have h := Layer.timeRows_siteShear_aux_leib hab Bi hBin hξs hVs' n ht (cf := cξ)
      (cg := fun k ↦ 2 * cV k)
    hcξ (fun k ↦ by have := hcV k; positivity) hXξ hXV hRξ hRV hRξR hRVR hξr hVb
  rw [hfun, ← Real.norm_eq_abs]
  exact h

/-- Rows of the component along `ξ` of each packet velocity at the node. -/
private theorem timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_perpRows (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Cp : ℝ, 1 ≤ Cp ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ l ∈ Finset.range ((Layer.piece Pr p R Nprev n).om.L + 1), 1 ≤
        l → ∀ (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (R.xi p.N s)
          (Layer.vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
            ((Layer.piece Pr p R Nprev n).om.g l q s) p.M 0)) (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦
              inner ℝ (R.xi p.N s) (Layer.vKRing g (B.xc s) p.N (Layer.phiL l (R.X s))
                (Analysis.slotPhase q)
              ((Layer.piece Pr p R Nprev n).om.g l q s) p.M 0)) (Icc t₁ B.τ) t| ≤
            Cp * Real.log p.N ^ Cp * (L + bbar * B.sigma κ) ^ a *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-1 : ℝ) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨Cv, hCv1, Nv, hV⟩ := Layer.timeRows_nodeColumn_ring_s_unq_1_aux_F12final' g Pr β Cg hCg
  obtain ⟨Cx1, Cb1, hCxb, _, Nk, hkin⟩ := Layer.timeRows_kin_ring g β Cg hCg
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Cxm : ℝ := ∑ k ∈ Finset.range (m0β + 2), Cx1 k
  have hCx0 : ∀ k, 0 ≤ Cx1 k := fun k ↦ zero_le_one.trans (hCxb k).1
  have hCxm1 : 1 ≤ Cxm :=
    le_trans (hCxb 0).1 (Finset.single_le_sum (f := Cx1) (fun k _ ↦ hCx0 k)
        (Finset.mem_range.2 (by omega)))
  have hCxle : ∀ k ≤ m0β + 1, Cx1 k ≤ Cxm := fun k hk ↦
    Finset.single_le_sum (f := Cx1) (fun k _ ↦ hCx0 k) (Finset.mem_range.2 (by omega))
  set Cp : ℝ := 2 ^ (m0β + 4) * Cxm * Cv + Cxm + Cv with hCp
  have hprod0 : 0 ≤ 2 ^ (m0β + 4) * Cxm * Cv := by positivity
  have hCp1 : 1 ≤ Cp := by rw [hCp]; linarith
  refine ⟨Cp, hCp1, max Nv Nk, ?_⟩
  intro p hp hN κ B R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp n hn1 hnM l hl hl1 q
  have hNv : Nv ≤ p.N := (le_max_left _ _).trans hN
  have hNk : Nk ≤ p.N := (le_max_right _ _).trans hN
  set N := p.N with hNdef
  set J' := Icc t₁ B.τ
  have hG := hH.gauge
  have hNpos : 0 < N := by rw [hNdef]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hlog1 : 1 ≤ Real.log N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hm0 : p.m0 = m0β := by rw [hm0β]; unfold Layer.LayerParams.m0; rw [hp]
  have ht₁0 : B.tIn ≤ t₁ := by
    have : 0 < Nprev⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos hG.Nprev.1); linarith
  have hJ'J : J' ⊆ Icc B.tIn B.τ := Icc_subset_Icc ht₁0 le_rfl
  have hL1 : 1 ≤ L := hG.Nprev.1.trans hNL
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hb0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hν0 : 0 ≤ B.nu κ N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hU' : UniqueDiffOn ℝ J' := uniqueDiffOn_Icc ht₁τ
  obtain ⟨hxiF, -, -⟩ := hkin p hp hNk R K Nprev hH hA i L hBg
  obtain ⟨hxiS', hxiEq, -⟩ := Layer.funTimeRows_restrict ht₁τ ht₁0 le_rfl (fun s ↦ R.xiN s) hxiF.1
  set ξ : ℝ → R2 := fun s ↦ R.xi p.N s
  have hξeq : ξ = fun s ↦ N • R.xiN s := by funext s; rfl
  have hξs : ContDiffOn ℝ ∞ ξ J' := by rw [hξeq]; exact hxiS'.const_smul N
  have hξr : ∀ t ∈ J', ∀ k ≤ i + 1, ‖iteratedDerivWithin k ξ J' t‖ ≤
      (Cxm * Real.log N ^ Cxm) * L ^ k * N := by
    intro t ht k hk
    have hc : ContDiffWithinAt ℝ k (fun s ↦ R.xiN s) J' t :=
      (hxiS' t ht).of_le (by exact_mod_cast le_top)
    rw [hξeq, show (fun s ↦ N • R.xiN s) = N • (fun s ↦ R.xiN s) from rfl,
      iteratedDerivWithin_const_smul ht hU' N hc, norm_smul, Real.norm_eq_abs,
        abs_of_pos hNpos, hxiEq k t ht]
    have h1 := hxiF.2 k hk t (hJ'J ht)
    have h2 : Cx1 k * Real.log N ^ Cx1 k ≤ Cxm * Real.log N ^ Cxm :=
      mul_le_mul (hCxle k (by omega)) (Real.rpow_le_rpow_of_exponent_le hlog1 (hCxle k (by omega)))
        (Real.rpow_nonneg hlog0 _)
        (by linarith [hCxm1])
    calc N * ‖iteratedDerivWithin k (fun s ↦ R.xiN s) (Icc B.tIn B.τ) t‖ ≤
          N * (Cx1 k * Real.log N ^ Cx1 k * L ^ k) :=
          mul_le_mul_of_nonneg_left h1 hNpos.le
      _ ≤ N * (Cxm * Real.log N ^ Cxm * L ^ k) := by gcongr
      _ = (Cxm * Real.log N ^ Cxm) * L ^ k * N := by ring
  have hF := hV p hp hNv R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp n hn1 hnM
      (Layer.piece Pr p R Nprev n).om
    (Set.mem_insert _ _) l hl q
  set g₁ : ℝ → R2 → ℝ := fun s ↦ (Layer.piece Pr p R Nprev n).om.g l q s
  set VS : ℝ → R2 := fun s ↦ Layer.vPerpSRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0
  set VC : ℝ → R2 := fun s ↦ Layer.vPerpCRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0
  have hXV0 : ∀ t ∈ J', 0 ≤ |B.nu κ N| * Layer.envScale p R 1 t / N ^ 2 := by
    intro t ht
    have : 0 ≤ Layer.envScale p R 1 t := by
      unfold Layer.envScale
      exact mul_nonneg (mul_nonneg (hA t (hJ'J ht)).1
          (by positivity))
        (Real.rpow_nonneg hNpos.le _)
    positivity
  have hrowS : ∀ t ∈ J', ∀ jc : Fin 2, ∀ k ≤ i + 1, |iteratedDerivWithin k (fun s ↦ VS s jc) J' t| ≤
      (Cv * Real.log N ^ Cv) * (L + bbar * B.sigma κ) ^ k *
        (|B.nu κ N| * Layer.envScale p R 1 t / N ^ 2) := by
    intro t ht jc k hk
    have h := ((hF jc).2.2.2.2 k hk t ht).2.2.1
    refine h.trans (le_of_eq ?_)
    ring
  have hrowC : ∀ t ∈ J', ∀ jc : Fin 2, ∀ k ≤ i + 1, |iteratedDerivWithin k (fun s ↦ VC s jc) J' t| ≤
      (Cv * Real.log N ^ Cv) * (L + bbar * B.sigma κ) ^ k *
        (|B.nu κ N| * Layer.envScale p R 1 t / N ^ 2) := by
    intro t ht jc k hk
    have h := ((hF jc).2.2.2.2 k hk t ht).2.2.2
    refine h.trans (le_of_eq ?_)
    ring
  have hVSs : ∀ jc : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ VS s jc) J' := fun jc ↦ (hF jc).2.2.1
  have hVCs : ∀ jc : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ VC s jc) J' := fun jc ↦ (hF jc).2.2.2.1
  have hRate : L ≤ L + bbar * B.sigma κ := by nlinarith
  have hpairS : ∀ a ≤ i + 1, ∀ t ∈ J', ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (ξ s) (VS s)) J' ∧
      |iteratedDerivWithin a (fun s ↦ inner ℝ (ξ s) (VS s)) J' t| ≤
        (∑ k ∈ Finset.range (a + 1), (a.choose k : ℝ) * (Cxm * Real.log N ^ Cxm) *
          (2 * (Cv * Real.log N ^ Cv))) *
          (L + bbar * B.sigma κ) ^ a * (N * (|B.nu κ N| * Layer.envScale p R 1 t / N ^ 2)) := by
    intro a ha t ht
    exact timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_pair ht₁τ ξ VS a ht hξs hVSs (cξ := fun _ ↦
        Cxm * Real.log N ^ Cxm)
      (cV := fun _ ↦ Cv * Real.log N ^ Cv) (fun _ ↦ by positivity) (fun _ ↦ by positivity) hNpos.le
        (hXV0 t ht) hL0
      (by positivity) hRate le_rfl (fun k hk ↦ hξr t ht k (hk.trans ha)) (fun jc k hk ↦
        hrowS t ht jc k (hk.trans ha))
  have hpairC : ∀ a ≤ i + 1, ∀ t ∈ J', ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (ξ s) (VC s)) J' ∧
      |iteratedDerivWithin a (fun s ↦ inner ℝ (ξ s) (VC s)) J' t| ≤
        (∑ k ∈ Finset.range (a + 1), (a.choose k : ℝ) * (Cxm * Real.log N ^ Cxm) *
          (2 * (Cv * Real.log N ^ Cv))) *
          (L + bbar * B.sigma κ) ^ a * (N * (|B.nu κ N| * Layer.envScale p R 1 t / N ^ 2)) := by
    intro a ha t ht
    exact timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_pair ht₁τ ξ VC a ht hξs hVCs (cξ := fun _ ↦
        Cxm * Real.log N ^ Cxm)
      (cV := fun _ ↦ Cv * Real.log N ^ Cv) (fun _ ↦ by positivity) (fun _ ↦ by positivity) hNpos.le
        (hXV0 t ht) hL0
      (by positivity) hRate le_rfl (fun k hk ↦ hξr t ht k (hk.trans ha)) (fun jc k hk ↦
        hrowC t ht jc k (hk.trans ha))
  have ht₁J : t₁ ∈ J' := ⟨le_rfl, ht₁τ.le⟩
  have hPSs : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (ξ s) (VS s)) J' :=
    (hpairS 0 (Nat.zero_le _) t₁ ht₁J).1
  have hPCs : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (ξ s) (VC s)) J' :=
    (hpairC 0 (Nat.zero_le _) t₁ ht₁J).1
  set ϑ : ℝ := Analysis.slotPhase q
  have hid : ∀ s ∈ J', inner ℝ (R.xi p.N s)
      (Layer.vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
      ((Layer.piece Pr p R Nprev n).om.g l q s) p.M 0) = Real.sin ϑ * inner ℝ (ξ s) (VS s) +
        Real.cos ϑ * inner ℝ (ξ s) (VC s) := by
    intro s hs
    obtain ⟨hX0, -, hNξ, -, hph, hN1', hpk⟩ :=
      Layer.shearDecomp_node_rows_ring_s_pot_3_aux_bridgeXi Pr β Cg p hp R K Nprev hH s (hJ'J hs)
    obtain ⟨hgc, hgs⟩ := hpk n hn1 l q
    exact timeRows_vLayer_nodeNormal_ring_s_asm_3_aux_vKnormal_node g (B.xc s)
        (hH.wf.node_ok s (hJ'J hs)) (R.X s) p.M
      p.gammaStar K.CX (p.gammaStar * p.ell) hph N hN1' l hl1 _ hgc hgs p.M ϑ hX0 (R.xi p.N s) hNξ
  have hfun : ContDiffOn ℝ ∞ (fun s ↦
      Real.sin ϑ * inner ℝ (ξ s) (VS s) + Real.cos ϑ * inner ℝ (ξ s) (VC s)) J' :=
    (contDiffOn_const.mul hPSs).add (contDiffOn_const.mul hPCs)
  refine ⟨hfun.congr hid, fun a ha t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr (fun s hs ↦ hid s hs) ht]
  have c1 : ContDiffWithinAt ℝ a (fun s ↦ Real.sin ϑ * inner ℝ (ξ s) (VS s)) J' t :=
    ((contDiffOn_const.mul hPSs) t ht).of_le (by exact_mod_cast le_top)
  have c2 : ContDiffWithinAt ℝ a (fun s ↦ Real.cos ϑ * inner ℝ (ξ s) (VC s)) J' t :=
    ((contDiffOn_const.mul hPCs) t ht).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_fun_add ht hU' c1 c2,
    iteratedDerivWithin_const_mul ht hU' (Real.sin ϑ)
      ((hPSs t ht).of_le (by exact_mod_cast le_top)),
    iteratedDerivWithin_const_mul ht hU' (Real.cos ϑ)
      ((hPCs t ht).of_le (by exact_mod_cast le_top))]
  obtain ⟨-, bS⟩ := hpairS a ha t ht
  obtain ⟨-, bC⟩ := hpairC a ha t ht
  have hbin : (∑ k ∈ Finset.range (a + 1), (a.choose k : ℝ) * (Cxm * Real.log N ^ Cxm) *
      (2 * (Cv * Real.log N ^ Cv))) =
      2 ^ a * (2 * Cxm * Cv) * (Real.log N ^ Cxm * Real.log N ^ Cv) := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have : (∑ k ∈ Finset.range (a + 1), (a.choose k : ℝ)) = 2 ^ a := by
      exact_mod_cast Nat.sum_range_choose a
    rw [this]; ring
  have hlg : Real.log N ^ Cxm * Real.log N ^ Cv ≤ Real.log N ^ Cp := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hCp]; linarith)
  have h2a : (2 : ℝ) ^ a ≤ 2 ^ (m0β + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have henv : Layer.envScale p R 1 t = R.growth t * p.thetaSeed := by
    unfold Layer.envScale; simp
  have hXeq : N * (|B.nu κ N| * Layer.envScale p R 1 t / N ^ 2) =
      (B.nu κ N * (R.growth t * p.thetaSeed)) * N ^ (-1 : ℝ) := by
    rw [abs_of_nonneg hν0, henv, Real.rpow_neg hNpos.le, Real.rpow_one]
    field_simp
  have hX0 : 0 ≤ (B.nu κ N * (R.growth t * p.thetaSeed)) * N ^ (-1 : ℝ) := by
    rw [← hXeq]; exact mul_nonneg hNpos.le (hXV0 t ht)
  have hrate0 : 0 ≤ (L + bbar * B.sigma κ) ^ a := by positivity
  set Q : ℝ := (L + bbar * B.sigma κ) ^ a *
      ((B.nu κ N * (R.growth t * p.thetaSeed)) * N ^ (-1 : ℝ)) with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg hrate0 hX0
  have hconst : 2 ^ a * (2 * Cxm * Cv) * (Real.log N ^ Cxm * Real.log N ^ Cv) ≤
      (Cp / 2) * Real.log N ^ Cp := by
    have h1 : 2 ^ a * (2 * Cxm * Cv) ≤ Cp / 2 := by
      have h3 : 2 ^ a * (2 * Cxm * Cv) ≤ 2 ^ (m0β + 2) * (2 * Cxm * Cv) :=
        mul_le_mul_of_nonneg_right h2a (by positivity)
      have e : (2 : ℝ) ^ (m0β + 4) * Cxm * Cv = 2 * (2 ^ (m0β + 2) * (2 * Cxm * Cv)) := by ring
      have e2 : Cp / 2 = 2 ^ (m0β + 2) * (2 * Cxm * Cv) + (Cxm + Cv) / 2 := by rw [hCp, e]; ring
      rw [e2]; linarith
    exact mul_le_mul h1 hlg (by positivity) (by positivity)
  have hRHS : (∑ k ∈ Finset.range (a + 1), (a.choose k : ℝ) * (Cxm * Real.log N ^ Cxm) *
      (2 * (Cv * Real.log N ^ Cv))) *
        (L + bbar * B.sigma κ) ^ a * (N * (|B.nu κ N| * Layer.envScale p R 1 t / N ^ 2)) =
      (2 ^ a * (2 * Cxm * Cv) * (Real.log N ^ Cxm * Real.log N ^ Cv)) * Q := by
    rw [hbin, hXeq, hQ]; ring
  have bS' : |iteratedDerivWithin a (fun s ↦ inner ℝ (ξ s) (VS s)) J' t| ≤
      (Cp / 2) * Real.log N ^ Cp * Q := by
    refine bS.trans ?_
    rw [hRHS]
    exact mul_le_mul_of_nonneg_right hconst hQ0
  have bC' : |iteratedDerivWithin a (fun s ↦ inner ℝ (ξ s) (VC s)) J' t| ≤
      (Cp / 2) * Real.log N ^ Cp * Q := by
    refine bC.trans ?_
    rw [hRHS]
    exact mul_le_mul_of_nonneg_right hconst hQ0
  have hsin : |Real.sin ϑ| ≤ 1 := Real.abs_sin_le_one _
  have hcos : |Real.cos ϑ| ≤ 1 := Real.abs_cos_le_one _
  calc |Real.sin ϑ * iteratedDerivWithin a (fun s ↦ inner ℝ (ξ s) (VS s)) J' t +
          Real.cos ϑ * iteratedDerivWithin a (fun s ↦ inner ℝ (ξ s) (VC s)) J' t|
      ≤ |Real.sin ϑ| * |iteratedDerivWithin a (fun s ↦ inner ℝ (ξ s) (VS s)) J' t| +
          |Real.cos ϑ| * |iteratedDerivWithin a (fun s ↦ inner ℝ (ξ s) (VC s)) J' t| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * ((Cp / 2) * Real.log N ^ Cp * Q) + 1 * ((Cp / 2) * Real.log N ^ Cp * Q) :=
        add_le_add (mul_le_mul hsin bS' (abs_nonneg _) zero_le_one)
          (mul_le_mul hcos bC' (abs_nonneg _) zero_le_one)
    _ = Cp * Real.log N ^ Cp * (L + bbar * B.sigma κ) ^ a *
        (B.nu κ N * (R.growth t * p.thetaSeed)) * N ^ (-1 : ℝ) := by
        ring

/-- Time rows of the node normal pairing `⟪ξ, V⟫` for a velocity `V` whose time rows carry an
envelope `E` below the seed growth. -/
private theorem timeRows_inner_xi_ring (g : RingGeom) (β Cg : ℝ) (hCg : 0 ≤ Cg) (Cu : ℕ → ℝ)
    (hCu0 : ∀ k, 0 ≤ Cu k) :
    ∃ Cr : ℝ, 1 ≤ Cr ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (V : ℝ → R2) (E : ℝ → ℝ), (∀ t ∈ Icc B.tIn B.τ, 0 ≤ E t ∧ E t ≤ R.growth t * p.thetaSeed) →
      (∀ bbarE, 0 ≤ bbarE → (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
            bbarE * L ^ a) →
        ∀ jc : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ V s jc) (Icc t₁ B.τ) ∧ ∀ k ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin k (fun s ↦ V s jc) (Icc t₁ B.τ) t| ≤
            Cu k * (L + bbarE * B.sigma κ) ^ k * p.N ^ (-(2 : ℝ)) * (B.nu κ p.N * E t)) →
        ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (R.xi p.N s) (V s)) (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ inner ℝ (R.xi p.N s) (V s)) (Icc t₁ B.τ) t| ≤
            Cr * Real.log p.N ^ Cr * ((Cr * Real.log p.N ^ Cr) * (L + bbar * B.sigma κ)) ^ a *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-1 : ℝ) := by
  obtain ⟨Cx1, Cb1, hCxb, hCbmono, Nk, hkin⟩ := Layer.timeRows_kin_ring g β Cg hCg
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Cxm : ℝ := ∑ k ∈ Finset.range (m0β + 2), Cx1 k
  have hCx0 : ∀ k, 0 ≤ Cx1 k := fun k ↦ zero_le_one.trans (hCxb k).1
  have hCxm1 : 1 ≤ Cxm :=
    le_trans (hCxb 0).1 (Finset.single_le_sum (f := Cx1) (fun k _ ↦ hCx0 k)
        (Finset.mem_range.2 (by omega)))
  have hCxle : ∀ k ≤ m0β + 1, Cx1 k ≤ Cxm := fun k hk ↦
    Finset.single_le_sum (f := Cx1) (fun k _ ↦ hCx0 k) (Finset.mem_range.2 (by omega))
  set Cbm : ℝ := Cb1 m0β
  have hCbm1 : 1 ≤ Cbm := (hCxb m0β).2
  set Cum : ℝ := ∑ k ∈ Finset.range (m0β + 2), Cu k
  have hCum0 : 0 ≤ Cum := Finset.sum_nonneg fun k _ ↦ hCu0 k
  have hCule : ∀ k ≤ m0β + 1, Cu k ≤ Cum := fun k hk ↦
    Finset.single_le_sum (f := Cu) (fun k _ ↦ hCu0 k) (Finset.mem_range.2 (by omega))
  set Cr : ℝ := 2 ^ (m0β + 3) * Cxm * (Cum + 1) + Cxm + Cbm + Cg + 1 with hCr
  have hprod0 : 0 ≤ 2 ^ (m0β + 3) * Cxm * (Cum + 1) := by positivity
  have hCr1 : 1 ≤ Cr := by rw [hCr]; linarith
  refine ⟨Cr, hCr1, Nk, ?_⟩
  intro p hp hN κ B R K Nprev hH hA i L hBg him _ t₁ bbar ht₁ ht₁τ hamp V E hE hV
  set N := p.N with hNdef
  set J' := Icc t₁ B.τ
  have hG := hH.gauge
  have hNpos : 0 < N := by rw [hNdef]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hlog1 : 1 ≤ Real.log N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hm0 : p.m0 = m0β := by rw [hm0β]; unfold Layer.LayerParams.m0; rw [hp]
  have him' : i ≤ m0β := hm0 ▸ him
  have ht₁0 : B.tIn ≤ t₁ := by
    have : 0 < Nprev⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos hG.Nprev.1); linarith
  have hJ'J : J' ⊆ Icc B.tIn B.τ := Icc_subset_Icc ht₁0 le_rfl
  have hPL : K.P ≤ L := hBg.planar.P_le
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hb0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hν0 : 0 ≤ B.nu κ N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hU' : UniqueDiffOn ℝ J' := uniqueDiffOn_Icc ht₁τ
  obtain ⟨hxiF, -, hampEra⟩ := hkin p hp hN R K Nprev hH hA i L hBg
  set bbarE : ℝ := Cbm * Real.log N ^ Cbm * L with hbbarE
  have hbbarE0 : 0 ≤ bbarE := by positivity
  have hampE : ∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
      bbarE * L ^ a := by
    intro a ha s hs
    refine (hampEra a ha s hs).trans ?_
    have h1 : Cb1 a ≤ Cbm := hCbmono a m0β (ha.trans him')
    have h2 : Real.log N ^ Cb1 a ≤ Real.log N ^ Cbm := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    have h3 : 0 ≤ Cb1 a := by linarith [(hCxb a).2]
    calc Cb1 a * Real.log N ^ Cb1 a * L ^ (a + 1) =
          (Cb1 a * Real.log N ^ Cb1 a * L) * L ^ a := by ring
      _ ≤ (Cbm * Real.log N ^ Cbm * L) * L ^ a := by gcongr
  obtain ⟨hxiS', hxiEq, -⟩ := Layer.funTimeRows_restrict ht₁τ ht₁0 le_rfl (fun s ↦ R.xiN s) hxiF.1
  set ξ : ℝ → R2 := fun s ↦ R.xi p.N s
  have hξeq : ξ = fun s ↦ N • R.xiN s := by funext s; rfl
  have hξs : ContDiffOn ℝ ∞ ξ J' := by rw [hξeq]; exact hxiS'.const_smul N
  have hξr : ∀ t ∈ J', ∀ k ≤ i + 1, ‖iteratedDerivWithin k ξ J' t‖ ≤
      (Cxm * Real.log N ^ Cxm) * L ^ k * N := by
    intro t ht k hk
    have hc : ContDiffWithinAt ℝ k (fun s ↦ R.xiN s) J' t :=
      (hxiS' t ht).of_le (by exact_mod_cast le_top)
    rw [hξeq, show (fun s ↦ N • R.xiN s) = N • (fun s ↦ R.xiN s) from rfl,
      iteratedDerivWithin_const_smul ht hU' N hc, norm_smul, Real.norm_eq_abs,
        abs_of_pos hNpos, hxiEq k t ht]
    have h1 := hxiF.2 k hk t (hJ'J ht)
    have h2 : Cx1 k * Real.log N ^ Cx1 k ≤ Cxm * Real.log N ^ Cxm :=
      mul_le_mul (hCxle k (by omega)) (Real.rpow_le_rpow_of_exponent_le hlog1 (hCxle k (by omega)))
        (Real.rpow_nonneg hlog0 _)
        (by linarith [hCxm1])
    calc N * ‖iteratedDerivWithin k (fun s ↦ R.xiN s) (Icc B.tIn B.τ) t‖ ≤
          N * (Cx1 k * Real.log N ^ Cx1 k * L ^ k) :=
          mul_le_mul_of_nonneg_left h1 hNpos.le
      _ ≤ N * (Cxm * Real.log N ^ Cxm * L ^ k) := by gcongr
      _ = (Cxm * Real.log N ^ Cxm) * L ^ k * N := by ring
  have hu := hV bbarE hbbarE0 hampE
  have hVs : ∀ jc : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ V s jc) J' := fun jc ↦ (hu jc).1
  have hVr : ∀ t ∈ J', ∀ jc : Fin 2, ∀ k ≤ i + 1, |iteratedDerivWithin k (fun s ↦ V s jc) J' t| ≤
      Cum * (L + bbarE * B.sigma κ) ^ k * (N ^ (-(2 : ℝ)) * (B.nu κ N * E t)) := by
    intro t ht jc k hk
    have h := (hu jc).2 k hk t ht
    refine h.trans ?_
    have hE0 : 0 ≤ N ^ (-(2 : ℝ)) * (B.nu κ N * E t) := by
      have := (hE t (hJ'J ht)).1
      have : 0 ≤ N ^ (-(2 : ℝ)) := Real.rpow_nonneg hNpos.le _
      positivity
    have hr0 : 0 ≤ (L + bbarE * B.sigma κ) ^ k := by positivity
    calc Cu k * (L + bbarE * B.sigma κ) ^ k * N ^ (-(2 : ℝ)) * (B.nu κ N * E t)
        = Cu k * ((L + bbarE * B.sigma κ) ^ k * (N ^ (-(2 : ℝ)) * (B.nu κ N * E t))) := by ring
      _ ≤ Cum * ((L + bbarE * B.sigma κ) ^ k * (N ^ (-(2 : ℝ)) * (B.nu κ N * E t))) :=
          mul_le_mul_of_nonneg_right (hCule k (by omega)) (mul_nonneg hr0 hE0)
      _ = _ := by ring
  set Rt : ℝ := L + (bbar + bbarE) * B.sigma κ with hRt
  have hRt1 : L ≤ Rt := by rw [hRt]; have := mul_nonneg (add_nonneg hb0 hbbarE0) hσ0; linarith
  have hRt2 : L + bbarE * B.sigma κ ≤ Rt := by rw [hRt]; have := mul_nonneg hb0 hσ0; nlinarith
  have hRE0 : 0 ≤ L + bbarE * B.sigma κ := by positivity
  have hpair : ∀ a ≤ i + 1, ∀ t ∈ J', ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (ξ s) (V s)) J' ∧
      |iteratedDerivWithin a (fun s ↦ inner ℝ (ξ s) (V s)) J' t| ≤
        (∑ k ∈ Finset.range (a + 1), (a.choose k : ℝ) * (Cxm * Real.log N ^ Cxm) * (2 * Cum)) *
          Rt ^ a * (N * (N ^ (-(2 : ℝ)) * (B.nu κ N * E t))) := by
    intro a ha t ht
    have hE0 : 0 ≤ N ^ (-(2 : ℝ)) * (B.nu κ N * E t) := by
      have := (hE t (hJ'J ht)).1
      have : 0 ≤ N ^ (-(2 : ℝ)) := Real.rpow_nonneg hNpos.le _
      positivity
    exact timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_pair ht₁τ ξ V a ht hξs hVs (cξ := fun _ ↦
        Cxm * Real.log N ^ Cxm)
      (cV := fun _ ↦ Cum) (fun _ ↦ by positivity) (fun _ ↦ hCum0) hNpos.le hE0 hL0 hRE0 hRt1 hRt2
      (fun k hk ↦ hξr t ht k (hk.trans ha)) (fun jc k hk ↦ hVr t ht jc k (hk.trans ha))
  have ht₁J : t₁ ∈ J' := ⟨le_rfl, ht₁τ.le⟩
  refine ⟨(hpair 0 (Nat.zero_le _) t₁ ht₁J).1, fun a ha t ht ↦ ((hpair a ha t ht).2).trans ?_⟩
  have hbin : (∑ k ∈ Finset.range (a + 1),
      (a.choose k : ℝ) * (Cxm * Real.log N ^ Cxm) * (2 * Cum)) =
      2 ^ a * (2 * Cxm * Cum) * Real.log N ^ Cxm := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have : (∑ k ∈ Finset.range (a + 1), (a.choose k : ℝ)) = 2 ^ a := by
      exact_mod_cast Nat.sum_range_choose a
    rw [this]; ring
  have hgauge : p.gauge Cg = Real.log N ^ Cg := rfl
  have hσg : B.sigma κ ≤ p.gauge Cg := by
    have hk := hG.kappa; have hAf := hG.Aflat
    unfold Layer.Background.sigma
    calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
          Real.sqrt_le_sqrt (mul_le_mul hk.2.1 hAf.2 (by linarith [hAf.1]) (by linarith [hk.1]))
      _ = p.gauge Cg := Real.sqrt_mul_self (by linarith [hk.1, hk.2.1])
  set Pf : ℝ := 1 + Cbm * Real.log N ^ Cbm * p.gauge Cg with hPf
  have hPf0 : 0 ≤ Pf := by rw [hPf, hgauge]; positivity
  have hrate := time_rates_site_grad_disp_ring_s_asm_4_aux_ratePoly (lg := Real.log N ^ Cbm)
      (G := p.gauge Cg)
    hL0 hb0 hσ0 hσg (zero_le_one.trans hCbm1) (by positivity) a
  have hPfle : Pf ≤ Cr * Real.log N ^ Cr := by
    have hlgC : Real.log N ^ Cbm * Real.log N ^ Cg = Real.log N ^ (Cbm + Cg) := by
      rw [← Real.rpow_add (by linarith)]
    have h1' : (1 : ℝ) ≤ Real.log N ^ (Cbm + Cg) := Real.one_le_rpow hlog1 (by linarith)
    have h2' : Real.log N ^ (Cbm + Cg) ≤ Real.log N ^ Cr :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hCr]; linarith)
    rw [hPf, hgauge, mul_assoc, hlgC]
    nlinarith
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hstep1 : Rt ^ a ≤ ((Cr * Real.log N ^ Cr) * (L + bbar * B.sigma κ)) ^ a := by
    have h0 : Rt ^ a = (L + (bbar + Cbm * Real.log N ^ Cbm * L) * B.sigma κ) ^ a := by
      rw [hRt, hbbarE]
    rw [h0]
    refine hrate.trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hPf0 hΘ0) (mul_le_mul_of_nonneg_right hPfle hΘ0) _
  have h2a : (2 : ℝ) ^ a ≤ 2 ^ (m0β + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hconst : 2 ^ a * (2 * Cxm * Cum) * Real.log N ^ Cxm ≤ Cr * Real.log N ^ Cr := by
    have h1 : 2 ^ a * (2 * Cxm * Cum) ≤ Cr := by
      have h3 : 2 ^ a * (2 * Cxm * Cum) ≤ 2 ^ (m0β + 2) * (2 * Cxm * Cum) :=
        mul_le_mul_of_nonneg_right h2a (by positivity)
      have e : (2 : ℝ) ^ (m0β + 3) * Cxm * (Cum + 1) = 2 ^ (m0β + 2) * (2 * Cxm * Cum) +
          2 ^ (m0β + 3) * Cxm := by ring
      have : 0 ≤ (2 : ℝ) ^ (m0β + 3) * Cxm := by positivity
      rw [hCr]; linarith
    exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hCr]; linarith))
        (by positivity) (by linarith)
  have hXle : N * (N ^ (-(2 : ℝ)) * (B.nu κ N * E t)) ≤ (B.nu κ N * (R.growth t * p.thetaSeed)) *
      N ^ (-1 : ℝ) := by
    have hNN : N * N ^ (-(2 : ℝ)) = N ^ (-1 : ℝ) := by
      rw [show (-(2 : ℝ)) = (-1 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hNpos, ← mul_assoc,
        show N * N ^ (-1 : ℝ) = 1 by rw [Real.rpow_neg_one, mul_inv_cancel₀ hNpos.ne'], one_mul]
    calc N * (N ^ (-(2 : ℝ)) * (B.nu κ N * E t)) =
          (N * N ^ (-(2 : ℝ))) * (B.nu κ N * E t) := by ring
      _ = N ^ (-1 : ℝ) * (B.nu κ N * E t) := by rw [hNN]
      _ ≤ N ^ (-1 : ℝ) * (B.nu κ N * (R.growth t * p.thetaSeed)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hE t (hJ'J ht)).2 hν0)
            (Real.rpow_nonneg hNpos.le _)
      _ = _ := by ring
  have hX0 : 0 ≤ N * (N ^ (-(2 : ℝ)) * (B.nu κ N * E t)) := by
    have := (hE t (hJ'J ht)).1
    have : 0 ≤ N ^ (-(2 : ℝ)) := Real.rpow_nonneg hNpos.le _
    positivity
  rw [hbin]
  calc 2 ^ a * (2 * Cxm * Cum) * Real.log N ^ Cxm * Rt ^ a * (N *
      (N ^ (-(2 : ℝ)) * (B.nu κ N * E t)))
      ≤ (Cr * Real.log N ^ Cr) * ((Cr * Real.log N ^ Cr) * (L + bbar * B.sigma κ)) ^ a *
          ((B.nu κ N * (R.growth t * p.thetaSeed)) * N ^ (-1 : ℝ)) := by
        gcongr
    _ = _ := by ring

/-- Rows of the component along `ξ` of the remainder velocity at the node. -/
private theorem timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_remRows (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Cr : ℝ, 1 ≤ Cr ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (R.xi p.N s) (KN Kop (B.xc s) (fun y ↦
            Layer.rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
              ((Layer.piece Pr p R Nprev n).om.g l q s) p.M y /
              g.radN (B.xc s) y) 0)) (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ inner ℝ (R.xi p.N s) (KN Kop (B.xc s) (fun y ↦
            Layer.rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
              ((Layer.piece Pr p R Nprev n).om.g l q s) p.M y /
              g.radN (B.xc s) y) 0)) (Icc t₁ B.τ) t| ≤
            Cr * Real.log p.N ^ Cr * ((Cr * Real.log p.N ^ Cr) * (L + bbar * B.sigma κ)) ^ a *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-1 : ℝ) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨Cu, hCu0, Nu, hU⟩ :=
    timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_rem0 g Kop hK Pr β Cg hCg (Nat.ceil (1 / β ^ 2))
  obtain ⟨Cr, hCr1, Nk, h⟩ := timeRows_inner_xi_ring g β Cg hCg Cu hCu0
  refine ⟨Cr, hCr1, max Nu Nk,
      fun p hp hN κ B R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp n hn1 hnM l hl1 q ↦ ?_⟩
  have hM : p.M = Nat.ceil (1 / β ^ 2) := by unfold Layer.LayerParams.M; rw [hp]
  have him' : i ≤ Nat.floor (1 / (8 * β)) - 10 := by
    unfold Layer.LayerParams.m0 at him; rwa [hp] at him
  have hb := time_rates_site_grad_disp_ring_s_asm_4_aux_budget hβ (hp ▸ p.β_le)
      (i := 0) (Nat.zero_le _)
  have hN1 : 1 ≤ p.N := by have := hH.gauge.N_ge; linarith [Real.add_one_le_exp (1 : ℝ)]
  refine h p hp ((le_max_right _ _).trans hN) R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp
      _ (Layer.envScale p R n)
    (fun t ht ↦ (Layer.envScale_le_envScale_one_ring p R t (hA t ht).1 hN1 n hn1).imp_right
      fun hle ↦ hle.trans_eq (by unfold Layer.envScale; norm_num)) fun bbarE hb0 hampE jc ↦ ?_
  have hu := hU p hp ((le_max_left _ _).trans hN) R K Nprev hH hA i L hBg hBg.planar.P_le t₁ bbarE
      ht₁ ht₁τ hNL hb0 hampE
    n hn1 hnM l hl1 q
  rw [← hM] at hu
  exact ⟨(hu jc).1, fun k hk t ht ↦ (hu jc).2 k hk (by omega) t ht⟩

/-- Rows of the component along `ξ` of the mean correction velocity at the node. -/
private theorem timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_corrRows (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∃ Cr : ℝ, 1 ≤ Cr ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
        ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (R.xi p.N s)
          (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s 0)) (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦
              inner ℝ (R.xi p.N s) (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s 0))
              (Icc t₁ B.τ) t| ≤
            Cr * Real.log p.N ^ Cr * ((Cr * Real.log p.N ^ Cr) * (L + bbar * B.sigma κ)) ^ a *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-1 : ℝ) := by
  obtain ⟨Cu, hCu0, Nu, hU⟩ :=
    timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_corr0 g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨Cr, hCr1, Nk, h⟩ := timeRows_inner_xi_ring g β Cg hCg Cu hCu0
  refine ⟨Cr, hCr1, max Nu Nk,
      fun p hp hN κ B R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp ↦ ?_⟩
  have hθs0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  exact h p hp ((le_max_right _ _).trans hN) R K Nprev hH hA i L hBg him hNL t₁ bbar
      ht₁ ht₁τ hamp _ _
    (fun t ht ↦ ⟨mul_nonneg (hA t ht).1 hθs0, le_rfl⟩) fun bbarE hb0 hampE ↦
      hU p hp ((le_max_left _ _).trans hN) R K Nprev hH hA i L hBg hBg.planar.P_le him t₁ bbarE ht₁
        ht₁τ hNL hb0 hampE

/-- Core of `nodeNormalRing_spec`: rows of `⟨ξ, vLayer(0)⟩` on windows after the switch on. -/
theorem timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_main (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      C * Real.log p.N ^ C ≤ p.N ^ (p.β / 16) ∧
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦
            inner ℝ (R.xi p.N s) (Layer.vLayer Kop Pr p R Nprev χ₀ s 0))
            (Icc t₁ B.τ) t| ≤
          C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
            p.N ^ (-1 : ℝ) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨Cp, hCp1, Np, hP⟩ := timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_perpRows g Pr β Cg hCg
  obtain ⟨Cr1, hCr11, Nr1, hR1⟩ :=
    timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_remRows g Kop hK Pr β Cg hCg
  obtain ⟨Cr2, hCr21, Nr2, hR2⟩ :=
    timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_corrRows g Kop hK Pr β Cg hCg χ₀ hχ
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Kβ : ℝ := (Mβ : ℝ) * (((2 : ℝ) ^ Mβ + 1) * 2) with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  set Cst : ℝ := Cp + Cr1 + Cr2 with hCst
  have hCst1 : 1 ≤ Cst := by rw [hCst]; linarith
  have hCpCst : Cp ≤ Cst := by rw [hCst]; linarith
  have hCr1Cst : Cr1 ≤ Cst := by rw [hCst]; linarith
  have hCr2Cst : Cr2 ≤ Cst := by rw [hCst]; linarith
  set C : ℝ := (2 * Kβ + 1) * Cst ^ (m0β + 3) * ((m0β : ℝ) + 3) with hC
  have hCstpow1 : 1 ≤ Cst ^ (m0β + 3) := one_le_pow₀ hCst1
  have hC1 : 1 ≤ C := by
    rw [hC]
    have h1 : (1 : ℝ) ≤ 2 * Kβ + 1 := by linarith
    have h2 : (1 : ℝ) ≤ (m0β : ℝ) + 3 := by have : (0 : ℝ) ≤ m0β := Nat.cast_nonneg _; linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hCstpow1) h2
  obtain ⟨Na, hNa⟩ := Layer.polylog_absorb C C (β / 16) (by linarith)
  refine ⟨C, hC1, max (max (max Np Nr1) Nr2) Na, ?_⟩
  intro p hp hN
  have hNp : Np ≤ p.N :=
    le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hN
  have hNr1 : Nr1 ≤ p.N :=
    le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hN
  have hNr2 : Nr2 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hN
  have hNa' : Na ≤ p.N := le_trans (le_max_right _ _) hN
  refine ⟨by have := hNa p.N hNa'; rw [hp]; exact this, ?_⟩
  intro κ B R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  set N := p.N with hNdef
  set J' := Icc t₁ B.τ
  have hG := hH.gauge
  have hNpos : 0 < N := by rw [hNdef]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hlog1 : 1 ≤ Real.log N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hm0 : p.m0 = m0β := by rw [hm0β]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have ht₁0 : B.tIn ≤ t₁ := by
    have : 0 < Nprev⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos hG.Nprev.1); linarith
  have hJ'J : J' ⊆ Icc B.tIn B.τ := Icc_subset_Icc ht₁0 le_rfl
  have hL1 : 1 ≤ L := hG.Nprev.1.trans hNL
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hb0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hν0 : 0 ≤ B.nu κ N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hθs0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hU' : UniqueDiffOn ℝ J' := uniqueDiffOn_Icc ht₁τ
  have hp' := hP p hp hNp R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp
  have hr1 := hR1 p hp hNr1 R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp
  have hr2 := hR2 p hp hNr2 R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp
  set Θ : ℝ := L + bbar * B.sigma κ
  set lg : ℝ := Cst * Real.log N ^ Cst with hlg
  have hlg1 : 1 ≤ lg := by
    rw [hlg]; exact one_le_mul_of_one_le_of_one_le hCst1 (Real.one_le_rpow hlog1 (by linarith))
  set bnd : ℕ → ℝ → ℝ := fun a s ↦
      lg * (lg * Θ) ^ a * ((B.nu κ N * (R.growth s * p.thetaSeed)) * N ^ (-1 : ℝ)) with hbnd
  have hX0 : ∀ s ∈ J', 0 ≤ (B.nu κ N * (R.growth s * p.thetaSeed)) * N ^ (-1 : ℝ) := fun s hs ↦
    mul_nonneg (mul_nonneg hν0 (mul_nonneg (hA s (hJ'J hs)).1 hθs0)) (Real.rpow_nonneg hNpos.le _)
  have hbnd0 : ∀ a, ∀ s ∈ J', 0 ≤ bnd a s := fun a s hs ↦ by
    simp only [hbnd]; exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (hX0 s hs)
  have hmono : ∀ (Cq : ℝ), 1 ≤ Cq → Cq ≤ Cst → ∀ a, ∀ s ∈ J',
      Cq * Real.log N ^ Cq * ((Cq * Real.log N ^ Cq) * Θ) ^ a *
        (B.nu κ N * (R.growth s * p.thetaSeed)) * N ^ (-1 : ℝ) ≤ bnd a s := by
    intro Cq hCq1 hCqle a s hs
    have h1 : Cq * Real.log N ^ Cq ≤ lg := by
      rw [hlg]; exact mul_le_mul hCqle (Real.rpow_le_rpow_of_exponent_le hlog1 hCqle)
          (by positivity) (by linarith)
    have h0 : 0 ≤ Cq * Real.log N ^ Cq := by positivity
    simp only [hbnd]
    have hX := hX0 s hs
    rw [mul_assoc (Cq * Real.log N ^ Cq * ((Cq * Real.log N ^ Cq) * Θ) ^ a)]
    gcongr
  have hmono0 : ∀ (Cq : ℝ), 1 ≤ Cq → Cq ≤ Cst → ∀ a, ∀ s ∈ J',
      Cq * Real.log N ^ Cq * Θ ^ a * (B.nu κ N * (R.growth s * p.thetaSeed)) * N ^
        (-1 : ℝ) ≤ bnd a s := by
    intro Cq hCq1 hCqle a s hs
    refine le_trans ?_ (hmono Cq hCq1 hCqle a s hs)
    have h0 : 0 ≤ Cq * Real.log N ^ Cq := by positivity
    have h1 : Θ ^ a ≤ ((Cq * Real.log N ^ Cq) * Θ) ^ a := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hCq1 (Real.one_le_rpow hlog1 (by linarith))))
    have := hX0 s hs
    have : 0 ≤ B.nu κ N * (R.growth s * p.thetaSeed) :=
      mul_nonneg hν0 (mul_nonneg (hA s (hJ'J hs)).1 hθs0)
    gcongr
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((Layer.piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ
      (Finset.univ : Finset (Fin 2)) with hsj
  set PP : ℕ → ℕ × Fin 2 → ℝ → ℝ := fun j lq s ↦
    inner ℝ (R.xi p.N s) (Layer.vKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s))
      (Analysis.slotPhase lq.2)
      ((Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) p.M 0)
  set PR : ℕ → ℕ × Fin 2 → ℝ → ℝ := fun j lq s ↦
    inner ℝ (R.xi p.N s) (KN Kop (B.xc s) (fun y ↦
      Layer.rKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
        ((Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) p.M y /
        g.radN (B.xc s) y) 0)
  set CR : ℝ → ℝ := fun s ↦
      inner ℝ (R.xi p.N s) (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s 0)
  set PK : ℕ → ℕ × Fin 2 → ℝ → ℝ :=
    fun j lq s ↦ if 1 ≤ lq.1 then PP j lq s + PR j lq s else 0 with hPK
  have hdec : ∀ s ∈ J', inner ℝ (R.xi p.N s) (Layer.vLayer Kop Pr p R Nprev χ₀ s 0) =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq s) + CR s := fun s hs ↦
    timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_pairDec g Kop hK Pr p R K Nprev Cg χ₀ hχ hH p.M
      (fun s ↦ R.xi p.N s) s (hJ'J hs)
  have hPKs : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j, ContDiffOn ℝ ∞ (PK j lq) J' ∧
      ∀ a ≤ i + 1, ∀ s ∈ J', |iteratedDerivWithin a (PK j lq) J' s| ≤ 2 * bnd a s := by
    intro j hj lq hlq
    have hjM : j + 1 ≤ p.M := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    have hl : lq.1 ∈ Finset.range ((Layer.piece Pr p R Nprev (j + 1)).om.L + 1) :=
      (Finset.mem_product.1 hlq).1
    by_cases hl1 : 1 ≤ lq.1
    · obtain ⟨h1s, h1r⟩ := hp' (j + 1) (Nat.succ_pos j) hjM lq.1 hl hl1 lq.2
      obtain ⟨h2s, h2r⟩ := hr1 (j + 1) (Nat.succ_pos j) hjM lq.1 hl1 lq.2
      have hPKeq : PK j lq = fun s ↦ PP j lq s + PR j lq s := by
        funext s; simp only [hPK, hl1, ite_true]
      refine ⟨by rw [hPKeq]; exact h1s.add h2s, fun a ha s hs ↦ ?_⟩
      rw [hPKeq]
      have c1 : ContDiffWithinAt ℝ a (PP j lq) J' s := (h1s s hs).of_le (by exact_mod_cast le_top)
      have c2 : ContDiffWithinAt ℝ a (PR j lq) J' s := (h2s s hs).of_le (by exact_mod_cast le_top)
      rw [iteratedDerivWithin_fun_add hs hU' c1 c2]
      have b1 := (h1r a ha s hs).trans (hmono0 Cp hCp1 hCpCst a s hs)
      have b2 := (h2r a ha s hs).trans (hmono Cr1 hCr11 hCr1Cst a s hs)
      exact (abs_add_le _ _).trans (by linarith)
    · have hPK0 : PK j lq = fun _ ↦ 0 := by funext s; simp only [hPK, hl1, ite_false]
      refine ⟨by rw [hPK0]; exact contDiffOn_const, fun a ha s hs ↦ ?_⟩
      rw [hPK0]
      have : iteratedDerivWithin a (fun _ : ℝ ↦ (0 : ℝ)) J' s = 0 := by norm_num
      rw [this, abs_zero]; exact mul_nonneg zero_le_two (hbnd0 a s hs)
  have hcard : ∀ j ∈ Finset.range p.M, ((sj j).card : ℝ) ≤ ((2 : ℝ) ^ Mβ + 1) * 2 := by
    intro j hj
    have hjM : j + 1 ≤ p.M := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    rw [hsj, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
    have h2 := (Layer.piece_bands_ring Pr p R Nprev (j + 1) (Nat.succ_pos j)).2.1
    have h3 : (Layer.piece Pr p R Nprev (j + 1)).om.L ≤ 2 ^ Mβ :=
      h2.trans (hM ▸ Nat.pow_le_pow_right (by norm_num) hjM)
    have : (((Layer.piece Pr p R Nprev (j + 1)).om.L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Mβ + 1 := by
      exact_mod_cast Nat.add_le_add_right h3 1
    push_cast at this ⊢
    linarith
  have hin : ∀ j ∈ Finset.range p.M, ContDiffOn ℝ ∞ (fun s ↦ ∑ lq ∈ sj j, PK j lq s) J' ∧
      ∀ a ≤ i + 1, ∀ s ∈ J', |iteratedDerivWithin a (fun s ↦ ∑ lq ∈ sj j, PK j lq s) J' s| ≤
        (((2 : ℝ) ^ Mβ + 1) * 2) * (2 * bnd a s) := by
    intro j hj
    obtain ⟨hs1, hb1⟩ := Layer.timeRows_nodeColumn_ring_s_cyl_3_aux_sum_rows ht₁τ (sj j)
        (fun lq ↦ PK j lq) (i + 1)
      (fun _ m s ↦ 2 * bnd m s) (fun lq hlq ↦ (hPKs j hj lq hlq).1) (fun lq hlq m hm s hs ↦
        (hPKs j hj lq hlq).2 m hm s hs)
    refine ⟨hs1, fun a ha s hs ↦ (hb1 a ha s hs).trans ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcard j hj) (mul_nonneg zero_le_two (hbnd0 a s hs))
  obtain ⟨houtS, houtB⟩ := Layer.timeRows_nodeColumn_ring_s_cyl_3_aux_sum_rows ht₁τ
      (Finset.range p.M)
    (fun j s ↦ ∑ lq ∈ sj j, PK j lq s) (i + 1) (fun _ m s ↦
      (((2 : ℝ) ^ Mβ + 1) * 2) * (2 * bnd m s))
    (fun j hj ↦ (hin j hj).1) (fun j hj m hm s hs ↦ (hin j hj).2 m hm s hs)
  obtain ⟨hCRs, hCRr⟩ := hr2
  rw [iteratedDerivWithin_congr (fun s hs ↦ hdec s hs) ht]
  have c1 : ContDiffWithinAt ℝ j' (fun s ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq s) J' t :=
    (houtS t ht).of_le (by exact_mod_cast le_top)
  have c2 : ContDiffWithinAt ℝ j' CR J' t := (hCRs t ht).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_fun_add ht hU' c1 c2]
  have bsum := houtB j' hj' t ht
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at bsum
  have bcr := (hCRr j' hj' t ht).trans (hmono Cr2 hCr21 hCr2Cst j' t ht)
  have htot : |iteratedDerivWithin j' (fun s ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq s) J'
      t + iteratedDerivWithin j' CR J' t| ≤
      (2 * Kβ + 1) * bnd j' t := by
    refine (abs_add_le _ _).trans ?_
    have e : (p.M : ℝ) * ((2 ^ Mβ + 1) * 2 * (2 * bnd j' t)) = 2 * Kβ * bnd j' t := by
      rw [hM, hKβ]; ring
    rw [e] at bsum
    linarith
  refine htot.trans ?_
  simp only [hbnd]
  have hlgpow : lg * (lg * Θ) ^ j' = lg ^ (j' + 1) * Θ ^ j' := by rw [mul_pow]; ring
  rw [hlgpow]
  have hj'' : j' + 1 ≤ m0β + 3 := by omega
  have hlgj : lg ^ (j' + 1) ≤ lg ^ (m0β + 3) := pow_le_pow_right₀ hlg1 hj''
  have hlgm : lg ^ (m0β + 3) = Cst ^ (m0β + 3) * Real.log N ^ (Cst * ((m0β : ℝ) + 3)) := by
    rw [hlg, mul_pow, ← Real.rpow_natCast (Real.log N ^ Cst), ← Real.rpow_mul hlog0]
    norm_num
  have hexp : Real.log N ^ (Cst * ((m0β : ℝ) + 3)) ≤ Real.log N ^ C := by
    refine Real.rpow_le_rpow_of_exponent_le hlog1 ?_
    rw [hC]
    have h1 : (1 : ℝ) ≤ 2 * Kβ + 1 := by linarith
    have h3 : (0 : ℝ) ≤ (m0β : ℝ) + 3 := by have : (0 : ℝ) ≤ m0β := Nat.cast_nonneg _; linarith
    have hCstle : Cst ≤ Cst ^ (m0β + 3) := by
      calc Cst = Cst ^ 1 := (pow_one _).symm
        _ ≤ Cst ^ (m0β + 3) := pow_le_pow_right₀ hCst1 (by omega)
    calc Cst * ((m0β : ℝ) + 3) ≤
          Cst ^ (m0β + 3) * ((m0β : ℝ) + 3) := mul_le_mul_of_nonneg_right hCstle h3
      _ = 1 * Cst ^ (m0β + 3) * ((m0β : ℝ) + 3) := by ring
      _ ≤ (2 * Kβ + 1) * Cst ^ (m0β + 3) * ((m0β : ℝ) + 3) := by gcongr
  have hcoef : (2 * Kβ + 1) * Cst ^ (m0β + 3) ≤ C := by
    rw [hC]
    have h3 : (1 : ℝ) ≤ (m0β : ℝ) + 3 := by have : (0 : ℝ) ≤ m0β := Nat.cast_nonneg _; linarith
    exact le_mul_of_one_le_right (by positivity) h3
  have hXt := hX0 t ht
  calc (2 * Kβ + 1) * (lg ^ (j' + 1) * Θ ^ j' *
      (B.nu κ N * (R.growth t * p.thetaSeed) * N ^ (-1 : ℝ)))
      ≤ (2 * Kβ + 1) * (lg ^ (m0β + 3) * Θ ^ j' *
        (B.nu κ N * (R.growth t * p.thetaSeed) * N ^ (-1 : ℝ))) := by gcongr
    _ = ((2 * Kβ + 1) * Cst ^ (m0β + 3)) * Real.log N ^ (Cst * ((m0β : ℝ) + 3)) * Θ ^ j' *
          (B.nu κ N * (R.growth t * p.thetaSeed) * N ^ (-1 : ℝ)) := by rw [hlgm]; ring
    _ ≤ C * Real.log N ^ C * Θ ^ j' *
        (B.nu κ N * (R.growth t * p.thetaSeed) * N ^ (-1 : ℝ)) := by gcongr
    _ = _ := by ring

end SolutionConstruction
end Ring
end EulerBlowup
