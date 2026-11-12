/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.TimeRates.Shear.NodeShear
import EulerBlowup.Layer.Recipe.NodeColumnG4.BeyondFrozen
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.NodeColumn

public import EulerBlowup.SolutionConstruction.LayerRows.NodeNormal.Pairing

/-!
# Time rows of the layer velocity at the node

The components of the layer velocity `vLayer` at the node have time rows on windows after the
switch on (`timeRows_vLayer_nodeValue_ring_s_lit3_6_aux_main`), and with the pairing along `xi`
this gives `nodeNormalRing_spec`, with the constants `CNodeNormalRing` and `NthrNodeNormalRing`.
We also prove `timeRows_of_envelope_ring`, which turns rows carrying an envelope into rows of a
scalar. The rows of the pairing `⟨ξ, vLayer(0)⟩` are in
`EulerBlowup.SolutionConstruction.LayerRows.NodeNormal.Pairing`.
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
open PDE
variable {g : RingGeom} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- At the node the head of the sine packet velocity minus its frozen part is
`N l g(0) |N ∇φ|^(-2) ∇^⊥X(0)`. -/
private theorem timeRows_vLayer_nodeValue_ring_s_asm_3_aux_a0head_id (rg : RingGeom)
    (xc : R2) (N : ℝ)
    (hN : N ≠ 0) (l : ℕ) (hl : 1 ≤ l)
    (X g : R2 → ℝ) (hX : ContDiff ℝ ∞ X) (hgs : Layer.gradSq X 0 ≠ 0) (hr : rg.radN xc 0 ≠ 0)
    (K : ℕ) (k : Fin 2) :
    Layer.vSRing rg xc N l X g K 0 k - Layer.wSRing rg xc N l X g K 0 k =
      ((N * l) * g 0) * (N ^ 2 * Layer.gradSq (Layer.phiL l X) 0)⁻¹ * perpGrad X 0 k := by
  rw [Layer.timeRows_nodeColumn_ring_s_asm_3_aux_wS_node rg xc N hN l hl X g hX hgs hr K k]
  obtain ⟨_, hGS⟩ := Layer.shearDecomp_node_rows_aux_phiL l X hX 0 (0 : R2)
  have hGS0 : Layer.gradSq (Layer.phiL l X) 0 ≠ 0 := by rw [hGS]; positivity
  have ha0 : (Layer.aRing rg xc N (Layer.phiL l X) g 0 0).re =
      rg.radN xc 0 * g 0 / (N ^ 2 * Layer.gradSq (Layer.phiL l X) 0) := by
    change (((rg.radN xc 0 * g 0 : ℝ) : ℂ) /
        ((N ^ 2 * Layer.gradSq (Layer.phiL l X) 0 : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  have hcomp := Layer.timeRows_nodeColumn_ring_s_asm_3_aux_envComp rg xc N l X g K 0
  obtain ⟨hp0, hp1⟩ := perpGrad_apply X 0
  have hvS : ∀ k : Fin 2, Layer.vSRing rg xc N l X g K 0 k = Layer.vParSRing rg xc N l X g K 0 k +
      Layer.vPerpSRing rg xc N l X g K 0 k := fun k ↦ by
    rfl
  rw [hvS, ha0]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [hcomp.1.1, hp0]; field_simp; ring
  · simp only [Fin.mk_one, Fin.isValue]
    rw [hcomp.1.2, hp1]; field_simp; ring

set_option maxHeartbeats 800000 in
-- 223573 heartbeats: 23 `positivity`, 11 `linarith`; 311-line proof, 26-line statement
/-- Rows of that head term. -/
private theorem timeRows_vLayer_nodeValue_ring_s_asm_3_aux_a0head (g : RingGeom)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ Layer.vSRing g (B.xc s) p.N l (R.X s)
          ((Layer.piece Pr p R Nprev n).om.g l 1 s) p.M 0 k -
          Layer.wSRing g (B.xc s) p.N l (R.X s) ((Layer.piece Pr p R Nprev n).om.g l 1 s) p.M 0
            k) (Icc t₁ B.τ) ∧
        ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦
              Layer.vSRing g (B.xc s) p.N l (R.X s)
                ((Layer.piece Pr p R Nprev n).om.g l 1 s) p.M 0 k -
              Layer.wSRing g (B.xc s) p.N l (R.X s)
                ((Layer.piece Pr p R Nprev n).om.g l 1 s) p.M 0 k)
                (Icc t₁ B.τ) t| ≤
            C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) := by
  classical
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  by_cases hβr : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨1, le_rfl, 0, ?_⟩
    intro p hpβ; intros
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβr
  obtain ⟨hβ0, hβ1⟩ := hβr
  obtain ⟨c₁, hc₁, N₁, hdX⟩ := Layer.nodeRows_dX_recipe_split_ring g β Cg
  obtain ⟨c₂, hc₂, N₂, hgs⟩ := Layer.nodeRows_gradSqInv_recipe_split_ring g β Cg
  obtain ⟨c₅, _, N₅, -, hnp⟩ := Layer.nodeRows_piece_ring g Pr β Cg hCg
  obtain ⟨C₀, hC₀, N₀, hcol⟩ := Layer.timeRows_nodeColumn_ring g Pr β Cg hCg
  set c : ℝ := max (max c₁ c₂) 2
  have hc2 : 2 ≤ c := le_max_right _ _
  have hc1c : c₁ ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hc2c : c₂ ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hc0 : 0 ≤ c := by linarith
  have hr0 := g.r₀_pos
  obtain ⟨cpow, hcpow⟩ : ∃ cpow : ℝ, cpow = c ^ ((m0β + 3) ^ 2) := ⟨_, rfl⟩
  obtain ⟨κpow, hκpow⟩ : ∃ κpow : ℝ, κpow =
      (max 1 (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)))) ^ (m0β + 1) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max (9 * c ^ 12 * 2 * C₀ * cpow * κpow) (max C₀ 1) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, hC1, max (max N₁ N₂) (max N₅ N₀), ?_⟩
  intro p hpβ hN κ B R K' Nprev hH hA i L hbg hi hNL t₁ bbar ht₁ ht₁τ hamp n hn hnM l hl k
  have hN1 : N₁ ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN5 : N₅ ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN0 : N₀ ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hm0 : p.m0 = m0β := by rw [hm0β, Layer.LayerParams.m0, hpβ]
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlg0 : 0 ≤ Real.log p.N := by linarith
  have hPL : K'.P ≤ L := hbg.planar.P_le
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hP2L : K'.P ^ 2 ≤ L := hbg.planar.P2_le
  have htIn : B.tIn ≤ t₁ :=
    le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith [hG.Nprev.1]))) ht₁
  have hJsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hν : 0 ≤ B.nu κ p.N := (Layer.piece_size_om_aux_nu p B.toBackground K' Nprev Cg hG).1
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLb : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hMXb : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 :=
    Layer.Xt_le_gauge_ring g Cg p R K' Nprev hH
  have hg1 : 1 ≤ p.gauge Cg := le_trans hG.Aflat.1 hG.Aflat.2
  have hMX1 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hg1
  have hX := Layer.shearDecomp_node_rows_ring_s_pot_3_aux_bridgeX p R K'
      (by linarith : (1 : ℝ) ≤ c₁)
      hc1c hMX1 hP1 hL0
    (hdX p hpβ hN1 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp _ hMXb hMX1)
  have hGr := Layer.shearDecomp_node_rows_ring_s_pot_3_aux_bridgeGrad p R K'
      (by linarith : (1 : ℝ) ≤ c₂) hc2c hMX1 hP1 hL0
    (hgs p hpβ hN2 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp _ hMXb hMX1)
  have hXi := Layer.shearDecomp_node_rows_ring_s_pot_3_aux_bridgeXi Pr β Cg p hpβ R K' Nprev hH
  have henv1 : ∀ t ∈ Icc t₁ B.τ, 0 ≤ Layer.envScale p R 1 t := by
    intro t ht
    have h1 : 0 ≤ R.growth t := (hA t (hJsub ht)).1
    have h2 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    unfold Layer.envScale
    exact mul_nonneg (mul_nonneg h1 h2) (Real.rpow_nonneg hNpos.le _)
  obtain ⟨hRc0, -, hRφ, hRgs, hRL, -⟩ :=
    Layer.shearDecomp_node_rows_ring_s_for_3_aux_rates g hc2 hL1 hP2L hbbar hσ0 (σ := B.sigma κ)
  set Rc : ℝ := (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ)) with hRc
  set gn : ℝ → R2 → ℝ := (Layer.piece Pr p R Nprev n).om.g l 1 with hgn
  set ag : ℝ → ℝ := fun t ↦
      B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ *
        max 0 (Layer.envScale p R 1 t) * p.N ^ (-1 + p.β)) with hag
  have hlogC0 : 0 ≤ Real.log p.N ^ C₀ := Real.rpow_nonneg hlg0 _
  have hag0 : ∀ t, 0 ≤ ag t := fun t ↦ by
    rw [hag]; have := le_max_left 0 (Layer.envScale p R 1 t); positivity
  obtain ⟨⟨ρ, hρ, hsmg⟩, -⟩ :=
    (hnp p hpβ hN5 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp n hn hnM
        l 1 0 (Nat.zero_le _)).1.2
  have hval : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      |iteratedDerivWithin j' (fun s ↦ gn s 0) (Icc t₁ B.τ) t| ≤
      B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * (L + bbar * B.sigma κ) ^ j' *
        Layer.envScale p R 1 t * p.N ^ (-1 + p.β)) := by
    intro j' hj' t ht
    by_cases hn1 : n = 1
    · have hz : (fun s ↦ gn s 0) = fun _ ↦ (0 : ℝ) := by
        funext s; rw [hgn, hn1]
        exact (Layer.node_column_ring_s_pot_1_aux_mainPiece Pr p R Nprev s 0).2.2 l 1 (by simp)
      rw [hz]
      have : iteratedDerivWithin j' (fun _ : ℝ ↦ (0 : ℝ)) (Icc t₁ B.τ) t = 0 := by norm_num
      rw [this, abs_zero]
      have := henv1 t ht; positivity
    · have hn2 : 2 ≤ n := by omega
      exact (hcol p hpβ hN0 R K' Nprev hH hA i L hbg hi hNL t₁ bbar ht₁ ht₁τ hamp n
          hn2 hnM l 1 j' hj' t ht).2
  have hrate : (L + bbar * B.sigma κ) ≤ Rc := by
    have h2 : c * (L + bbar * B.sigma κ) ≤ Rc := by
      rw [hRc]; exact (Layer.shearDecomp_node_rows_ring_s_for_3_aux_rates g hc2 hL1 hP2L hbbar
          hσ0 (σ := B.sigma κ)).2.1
    nlinarith
  have hFg0 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun s _ ↦ gn s 0) (i + 1) 0 (fun j m t ↦
      ag t * (1 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
    refine ⟨⟨ρ, hρ, ?_⟩, fun w hw j' hj' t ht ↦ ?_⟩
    · have h0 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, (0 : R2)) : ℝ × R2))
          (Icc t₁ B.τ ×ˢ Metric.ball (0 : R2) ρ) :=
        contDiffOn_fst.prodMk contDiffOn_const
      have h := hsmg.comp h0 (fun z hz ↦
          Set.mk_mem_prod (Set.mem_prod.mp hz).1 (Metric.mem_ball_self hρ))
      simpa only [Function.comp_def] using h
    · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
      subst hw0
      have hfun : (fun s ↦ iteratedPartialDeriv [] (fun _ : R2 ↦ gn s 0) 0) = fun s ↦ gn s 0 := by
        rfl
      rw [hfun]
      refine (hval j' hj' t ht).trans ?_
      simp only [hag, List.length_nil, pow_zero, mul_one]
      have e1 : Layer.envScale p R 1 t ≤ max 0 (Layer.envScale p R 1 t) := le_max_right _ _
      have hrG : (1 : ℝ) ≤ Layer.rowG c j' := by unfold Layer.rowG; exact one_le_pow₀ (by linarith)
      have hpow : (L + bbar * B.sigma κ) ^ j' ≤ Rc ^ j' := pow_le_pow_left₀ hLb hrate j'
      have := henv1 t ht
      calc B.nu κ p.N * ↑l * (C₀ * Real.log p.N ^ C₀ * (L + bbar * B.sigma κ) ^ j' *
          Layer.envScale p R 1 t * p.N ^ (-1 + p.β))
          = (B.nu κ p.N * ↑l * (C₀ * Real.log p.N ^ C₀ * Layer.envScale p R 1
            t * p.N ^ (-1 + p.β))) *
            (1 * (L + bbar * B.sigma κ) ^ j') := by ring
        _ ≤ (B.nu κ p.N * ↑l * (C₀ * Real.log p.N ^ C₀ *
            max 0 (Layer.envScale p R 1 t) * p.N ^ (-1 + p.β))) * (Layer.rowG c j' * Rc ^ j') := by
            apply mul_le_mul
            · gcongr
            · exact mul_le_mul hrG hpow (by positivity) (by unfold Layer.rowG; positivity)
            · positivity
            · have := le_max_left 0 (Layer.envScale p R 1 t); positivity
  have hΛw0 : 0 ≤ 432 * c ^ 18 * 4 ^ 0 * (2 * (p.gauge Cg ^ 2) * K'.P) := by positivity
  have hΛX0 : 0 ≤ 2 * (p.gauge Cg ^ 2) * K'.P := by positivity
  set Λ : ℝ := max (432 * c ^ 18 * 4 ^ 0 * (2 * (p.gauge Cg ^ 2) * K'.P))
      (max (2 * (p.gauge Cg ^ 2) * K'.P) 1)
  have hΛ1 : 1 ≤ Λ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hΛw' : 432 * c ^ 18 * 4 ^ 0 * (2 * (p.gauge Cg ^ 2) * K'.P) ≤ Λ := le_max_left _ _
  have hΛX' : 2 * (p.gauge Cg ^ 2) * K'.P ≤ Λ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hW : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      (p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X t y) x)⁻¹) (i + 1) 0
      (fun j m t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
        (432 * c ^ 18 * 4 ^ 0 * (2 * (p.gauge Cg ^ 2) * K'.P)) ^ m *
        (Layer.rowG c j * Rc ^ j)) := by
    refine Layer.nodeRows_mono (hGr.2.2 l hl 0) le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    have h1 : (18 * c ^ 12 * (L + K'.P ^ 2)) ^ j ≤ Rc ^ j :=
      pow_le_pow_left₀ (by positivity) (by rw [hRc]; exact hRgs) j
    have h0 : 0 ≤ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
        (432 * c ^ 18 * 4 ^ 0 * (2 * (p.gauge Cg ^ 2) * K'.P)) ^ m * Layer.rowG c j := by
      unfold Layer.rowG; positivity
    calc (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
          (432 * c ^ 18 * 4 ^ 0 * (2 * (p.gauge Cg ^ 2) * K'.P)) ^ m *
          (Layer.rowG c j * (18 * c ^ 12 * (L + K'.P ^ 2)) ^ j)
        = ((p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
          (432 * c ^ 18 * 4 ^ 0 * (2 * (p.gauge Cg ^ 2) * K'.P)) ^ m * Layer.rowG c j) *
          (18 * c ^ 12 * (L + K'.P ^ 2)) ^ j := by ring
      _ ≤ ((p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
          (432 * c ^ 18 * 4 ^ 0 * (2 * (p.gauge Cg ^ 2) * K'.P)) ^ m * Layer.rowG c j) * Rc ^ j :=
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
  have hprod : ∀ (σX : ℝ) (dX : Fin 2), (σX = 1 ∨ σX = -1) →
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun s x ↦
        ((p.N * l) * gn s 0) * (p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X s y) x)⁻¹ *
        (σX * pd dX (R.X s) x)) (i + 1) 0
        (fun j m t ↦
          (9 * c ^ 12 * (|p.N * l| * ag t *
            (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ * ‖R.xiN t‖)) *
          (4 * Λ) ^ m * (Layer.rowG c j * Rc ^ j)) := by
    intro σX dX hσ
    have h1 := Layer.nodeRows_const_mul ht₁τ hFg0 (p.N * l)
    have h1' : Layer.NodeTimeRows (Icc t₁ B.τ) (fun s _ ↦ (p.N * l) * gn s 0) (i + 1) 0
        (fun j m t ↦ (|p.N * l| * ag t) * (1 : ℝ) ^ m * (Layer.rowG c j * Rc ^ j)) :=
      Layer.nodeRows_mono h1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
    have h2 := Layer.nodeRows_shp_mul ht₁τ hc2 (fun t ↦ mul_nonneg (abs_nonneg _) (hag0 t))
        (fun t ↦ by positivity)
      zero_le_one hΛ1 hΛw0 hΛw' hRc0 le_rfl hRc0 le_rfl h1' hW
    have h3 := Layer.nodeRows_const_mul ht₁τ (hXr dX) σX
    have hσ1 : |σX| = 1 := by rcases hσ with h | h <;> simp [h]
    have h3' : Layer.NodeTimeRows (Icc t₁ B.τ) (fun s x ↦ σX * pd dX (R.X s) x) (i + 1) 0
        (fun j m t ↦ ‖R.xiN t‖ * (2 * (p.gauge Cg ^ 2) * K'.P) ^ m * (Layer.rowG c j * Rc ^ j)) :=
      Layer.nodeRows_mono h3 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by rw [hσ1]; ring)
    have hΛ2 : 2 * (p.gauge Cg ^ 2) * K'.P ≤ 2 * Λ := hΛX'.trans (by linarith)
    have h4 := Layer.nodeRows_shp_mul ht₁τ hc2 (fun t ↦ by have := hag0 t; positivity) (fun t ↦
        norm_nonneg (R.xiN t))
      (by positivity) le_rfl hΛX0 hΛ2 hRc0 le_rfl hRc0 le_rfl h2 h3'
    refine Layer.nodeRows_mono h4 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
    ring
  obtain ⟨σX, dX, hσ, hcompk⟩ : ∃ (σX : ℝ) (dX : Fin 2), (σX = 1 ∨ σX = -1) ∧
      ∀ X : R2 → ℝ, ∀ x, perpGrad X x k = σX * pd dX X x := by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    · exact ⟨-1, 1, Or.inr rfl, fun X x ↦ by rw [(perpGrad_apply X x).1]; ring⟩
    · exact ⟨1, 0, Or.inl rfl, fun X x ↦ by rw [(perpGrad_apply X x).2]; ring⟩
  have hP := hprod σX dX hσ
  obtain ⟨hP0, hPR⟩ := Layer.timeRows_nodeColumn_ring_s_asm_3_aux_readNode hP
  have hEq :
      EqOn (fun s ↦ Layer.vSRing g (B.xc s) p.N l (R.X s)
        ((Layer.piece Pr p R Nprev n).om.g l 1 s) p.M 0 k -
        Layer.wSRing g (B.xc s) p.N l (R.X s) ((Layer.piece Pr p R Nprev n).om.g l 1 s) p.M 0 k)
      (fun s ↦
        (fun x ↦ ((p.N * l) * gn s 0) * (p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X s y) x)⁻¹ *
          (σX * pd dX (R.X s) x)) 0)
      (Icc t₁ B.τ) := by
    intro s hs
    obtain ⟨-, hgradV, -, hXsm, -, -, -⟩ := hXi s (hJsub hs)
    have hξlo := (hH.stretch s (hJsub hs)).1
    have hgsq : Layer.gradSq (R.X s) 0 ≠ 0 := by
      have e : Layer.gradSq (R.X s) 0 = ‖R.xiN s‖ ^ 2 := by cas
      rw [e]; have : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      exact pow_ne_zero 2 (by linarith)
    have hr : g.radN (B.xc s) 0 ≠ 0 :=
      (Layer.radN_pos_of_norm_le_half g (B.xc s) (hH.wf.node_ok s (hJsub hs)) 0
        (by rw [norm_zero]; have := g.R₀_pos; positivity)).ne'
    change Layer.vSRing g (B.xc s) p.N l (R.X s) (gn s) p.M 0 k -
        Layer.wSRing g (B.xc s) p.N l (R.X s) (gn s) p.M 0 k =
      ((p.N * l) * gn s 0) * (p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X s y) 0)⁻¹ *
        (σX * pd dX (R.X s) 0)
    rw [timeRows_vLayer_nodeValue_ring_s_asm_3_aux_a0head_id g (B.xc s) p.N hNpos.ne' l hl (R.X s) _
        hXsm hgsq hr p.M k, hcompk]
    rfl
  refine ⟨hP0.congr hEq, fun j' hj' t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr hEq ht]
  refine (hPR j' hj' t ht).trans ?_
  have hξ := (hH.stretch t (hJsub ht)).1
  have hξpos : 0 < ‖R.xiN t‖ := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hξ
  have hi1 : i + 1 ≤ m0β + 1 := by rw [← hm0]; omega
  have hrowG : Layer.rowG c j' ≤ cpow := by
    rw [hcpow]; unfold Layer.rowG; exact pow_le_pow_right₀ (by linarith)
        (Nat.pow_le_pow_left (by omega) 2)
  have hRcPow : Rc ^ j' ≤ κpow * (L + bbar * B.sigma κ) ^ j' := by
    rw [hκpow]; exact Layer.timeRows_nodeColumn_ring_s_unq_4_aux_RcPow g c L
        (bbar * B.sigma κ) _ hc0
        hLb hRc m0β j' (hj'.trans hi1)
  have hcpow0 : 0 ≤ cpow := by rw [hcpow]; positivity
  have henv1t : 0 ≤ Layer.envScale p R 1 t := henv1 t ht
  have henvE : Layer.envScale p R 1 t = R.growth t * p.thetaSeed := by
    unfold Layer.envScale; norm_num
  have hmax : max 0 (Layer.envScale p R 1 t) = Layer.envScale p R 1 t := max_eq_right henv1t
  have hlgC : Real.log p.N ^ C₀ ≤ Real.log p.N ^ C :=
    Real.rpow_le_rpow_of_exponent_le hlog
        (by rw [hC]; exact le_trans (le_max_left _ _) (le_max_right _ _))
  have hKC : 9 * c ^ 12 * 2 * C₀ * cpow * κpow ≤ C := by rw [hC]; exact le_max_left _ _
  have hξinv : ‖R.xiN t‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hξpos (by norm_num)]
    refine le_trans ?_ hξ
    rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hNsplit : p.N ^ (-1 + p.β) * p.N⁻¹ = p.N ^ (-2 + p.β) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos]; congr 1; ring
  simp only [hag, hmax, pow_zero, mul_one]
  have key :
      9 * c ^ 12 * (|p.N * ↑l| *
        (B.nu κ p.N * ↑l * (C₀ * Real.log p.N ^ C₀ * Layer.envScale p R 1 t * p.N ^ (-1 + p.β))) *
        (p.N ^ 2 * ↑l ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ * ‖R.xiN t‖) * (Layer.rowG c j' * Rc ^ j') =
      (9 * c ^ 12 * C₀) * Real.log p.N ^ C₀ * (B.nu κ p.N * Layer.envScale p R 1 t) *
        (p.N ^ (-1 + p.β) * p.N⁻¹) * ‖R.xiN t‖⁻¹ *
        (Layer.rowG c j' * Rc ^ j') := by
    rw [abs_of_pos (by positivity : 0 < p.N * (l : ℝ))]
    field_simp
  rw [key, hNsplit, henvE]
  have hA0 : 0 ≤ (9 * c ^ 12 * C₀) * Real.log p.N ^ C₀ * (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
      p.N ^ (-2 + p.β) := by
    have : 0 ≤ R.growth t * p.thetaSeed := by rw [← henvE]; exact henv1t
    have : 0 ≤ p.N ^ (-2 + p.β) := Real.rpow_nonneg hNpos.le _
    positivity
  calc (9 * c ^ 12 * C₀) * Real.log p.N ^ C₀ * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^
        (-2 + p.β) * ‖R.xiN t‖⁻¹ *
        (Layer.rowG c j' * Rc ^ j')
      ≤ (9 * c ^ 12 * C₀) * Real.log p.N ^ C₀ * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^
        (-2 + p.β) * 2 *
        (cpow * (κpow * (L + bbar * B.sigma κ) ^ j')) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hξinv hA0)
            (mul_le_mul hrowG hRcPow (pow_nonneg hRc0 _) hcpow0)
          (by unfold Layer.rowG; positivity) (by positivity)
    _ = (9 * c ^ 12 * 2 * C₀ * cpow * κpow) * Real.log p.N ^ C₀ * (L + bbar * B.sigma κ) ^ j' *
        (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) := by ring
    _ ≤ C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
        (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) := by
        have h0 : 0 ≤ (L + bbar * B.sigma κ) ^ j' * (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
            p.N ^ (-2 + p.β) := by
          have : 0 ≤ R.growth t * p.thetaSeed := by rw [← henvE]; exact henv1t
          have : 0 ≤ p.N ^ (-2 + p.β) := Real.rpow_nonneg hNpos.le _
          positivity
        have h1 : (9 * c ^ 12 * 2 * C₀ * cpow * κpow) * Real.log p.N ^ C₀ ≤ C * Real.log p.N ^ C :=
          mul_le_mul hKC hlgC hlogC0 (by linarith)
        calc (9 * c ^ 12 * 2 * C₀ * cpow * κpow) * Real.log p.N ^ C₀ * (L + bbar * B.sigma κ) ^ j' *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β)
            = ((9 * c ^ 12 * 2 * C₀ * cpow * κpow) * Real.log p.N ^ C₀) *
              ((L + bbar * B.sigma κ) ^ j' *
                (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β)) := by ring
          _ ≤ (C * Real.log p.N ^ C) *
              ((L + bbar * B.sigma κ) ^ j' *
                (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β)) :=
              mul_le_mul_of_nonneg_right h1 h0
          _ = _ := by ring

/-- Time rows of a scalar function whose time rows carry an envelope `E` below the seed growth, with
the slow gauge folded into the rate. -/
private theorem timeRows_of_envelope_ring (g : RingGeom) (β Cg : ℝ) (hCg : 0 ≤ Cg) (Cu : ℕ → ℝ)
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
      ∀ (f E : ℝ → ℝ), (∀ t ∈ Icc B.tIn B.τ, 0 ≤ E t ∧ E t ≤ R.growth t * p.thetaSeed) →
      (∀ bbarE, 0 ≤ bbarE → (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
            bbarE * L ^ a) →
        ContDiffOn ℝ ∞ f (Icc t₁ B.τ) ∧ ∀ k ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin k f (Icc t₁ B.τ) t| ≤
            Cu k * (L + bbarE * B.sigma κ) ^ k * p.N ^ (-(2 : ℝ)) * (B.nu κ p.N * E t)) →
        ContDiffOn ℝ ∞ f (Icc t₁ B.τ) ∧ ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a f (Icc t₁ B.τ) t| ≤
            Cr * Real.log p.N ^ Cr * ((Cr * Real.log p.N ^ Cr) * (L + bbar * B.sigma κ)) ^ a *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) := by
  obtain ⟨Cx1, Cb1, hCxb, hCbmono, Nk, hkin⟩ := Layer.timeRows_kin_ring g β Cg hCg
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Cbm : ℝ := Cb1 m0β
  have hCbm1 : 1 ≤ Cbm := (hCxb m0β).2
  set Cum : ℝ := ∑ k ∈ Finset.range (m0β + 2), Cu k
  have hCum0 : 0 ≤ Cum := Finset.sum_nonneg fun k _ ↦ hCu0 k
  have hCule : ∀ k ≤ m0β + 1, Cu k ≤ Cum := fun k hk ↦
    Finset.single_le_sum (f := Cu) (fun k _ ↦ hCu0 k) (Finset.mem_range.2 (by omega))
  set Cr : ℝ := Cum + Cbm + Cg + 1 with hCr
  have hCr1 : 1 ≤ Cr := by rw [hCr]; linarith
  refine ⟨Cr, hCr1, Nk, ?_⟩
  intro p hp hN κ B R K Nprev hH hA i L hBg him _ t₁ bbar ht₁ ht₁τ hamp f E hE hf
  set N := p.N with hNdef
  set J' := Icc t₁ B.τ
  have hG := hH.gauge
  have hNpos : 0 < N := by rw [hNdef]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hN1 : 1 ≤ N := by have := hG.N_ge; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log N := hG.one_le_log_N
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
  obtain ⟨-, -, hampEra⟩ := hkin p hp hN R K Nprev hH hA i L hBg
  set bbarE : ℝ := Cbm * Real.log N ^ Cbm * L with hbbarE
  have hbbarE0 : 0 ≤ bbarE := by positivity
  have hampE : ∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
      bbarE * L ^ a := by
    intro a ha s hs
    refine (hampEra a ha s hs).trans ?_
    have h1 : Cb1 a ≤ Cbm := hCbmono a m0β (ha.trans him')
    have h2 : Real.log N ^ Cb1 a ≤ Real.log N ^ Cbm := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    calc Cb1 a * Real.log N ^ Cb1 a * L ^ (a + 1) =
          (Cb1 a * Real.log N ^ Cb1 a * L) * L ^ a := by ring
      _ ≤ (Cbm * Real.log N ^ Cbm * L) * L ^ a := by gcongr
  have hu := hf bbarE hbbarE0 hampE
  refine ⟨hu.1, fun a ha t ht ↦ ?_⟩
  have h := hu.2 a ha t ht
  refine h.trans ?_
  have hgauge : p.gauge Cg = Real.log N ^ Cg := rfl
  have hσg : B.sigma κ ≤ p.gauge Cg := by
    have hk := hG.kappa; have hAf := hG.Aflat
    unfold Layer.Background.sigma
    calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
          Real.sqrt_le_sqrt (mul_le_mul hk.2.1 hAf.2 (by linarith [hAf.1]) (by linarith [hk.1]))
      _ = p.gauge Cg := Real.sqrt_mul_self (by linarith [hk.1, hk.2.1])
  set Pf : ℝ := 1 + Cbm * Real.log N ^ Cbm * p.gauge Cg with hPf
  have hPf0 : 0 ≤ Pf := by rw [hPf, hgauge]; positivity
  have hrate0 := time_rates_site_grad_disp_ring_s_asm_4_aux_ratePoly (lg := Real.log N ^ Cbm)
      (G := p.gauge Cg) (bbar := 0)
    hL0 le_rfl hσ0 hσg (zero_le_one.trans hCbm1) (by positivity) a
  have hPfle : Pf ≤ Cr * Real.log N ^ Cr := by
    have hlgC : Real.log N ^ Cbm * Real.log N ^ Cg = Real.log N ^ (Cbm + Cg) := by
      rw [← Real.rpow_add (by linarith)]
    have h1' : (1 : ℝ) ≤ Real.log N ^ (Cbm + Cg) := Real.one_le_rpow hlog1 (by linarith)
    have h2' : Real.log N ^ (Cbm + Cg) ≤ Real.log N ^ Cr :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hCr]; linarith)
    rw [hPf, hgauge, mul_assoc, hlgC]
    nlinarith
  have hstep1 : (L + bbarE * B.sigma κ) ^ a ≤
      ((Cr * Real.log N ^ Cr) * (L + bbar * B.sigma κ)) ^ a := by
    have h0 : (L + bbarE * B.sigma κ) ^ a = (L + (0 + Cbm * Real.log N ^ Cbm * L) * B.sigma κ) ^
        a := by rw [hbbarE, zero_add]
    rw [h0]
    refine hrate0.trans ?_
    rw [zero_mul, add_zero, ← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg hPf0 hL0) ?_ _
    calc Pf * L ≤ (Cr * Real.log N ^ Cr) * L := mul_le_mul_of_nonneg_right hPfle hL0
      _ ≤ (Cr * Real.log N ^ Cr) * (L + bbar * B.sigma κ) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hEle : E t ≤ R.growth t * p.thetaSeed := (hE t (hJ'J ht)).2
  have hN2β : N ^ (-(2 : ℝ)) ≤ N ^ (-2 + p.β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_pos])
  have hCu : Cu a ≤ Cr * Real.log N ^ Cr := by
    calc Cu a ≤ Cum := hCule a (by omega)
      _ ≤ Cr := by rw [hCr]; linarith
      _ = Cr * 1 := (mul_one _).symm
      _ ≤ Cr * Real.log N ^ Cr :=
        mul_le_mul_of_nonneg_left (Real.one_le_rpow hlog1 (by linarith)) (by linarith)
  have hE0 := (hE t (hJ'J ht)).1
  calc Cu a * (L + bbarE * B.sigma κ) ^ a * N ^ (-(2 : ℝ)) * (B.nu κ N * E t)
      ≤ (Cr * Real.log N ^ Cr) * ((Cr * Real.log N ^ Cr) * (L + bbar * B.sigma κ)) ^ a *
        N ^ (-2 + p.β) *
          (B.nu κ N * (R.growth t * p.thetaSeed)) := by
        have := hCu0 a
        have : 0 ≤ N ^ (-(2 : ℝ)) := Real.rpow_nonneg hNpos.le _
        gcongr
    _ = _ := by ring

/-- Rows of the components of the remainder velocity at the node. -/
private theorem timeRows_vLayer_nodeValue_ring_s_lit3_6_aux_remK (g : RingGeom)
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
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q jc : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ (KN Kop (B.xc s) (fun y ↦
            Layer.rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
              ((Layer.piece Pr p R Nprev n).om.g l q s) p.M y /
              g.radN (B.xc s) y) 0) jc) (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ (KN Kop (B.xc s) (fun y ↦
            Layer.rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
              ((Layer.piece Pr p R Nprev n).om.g l q s) p.M y /
              g.radN (B.xc s) y) 0) jc) (Icc t₁ B.τ) t| ≤
            Cr * Real.log p.N ^ Cr * ((Cr * Real.log p.N ^ Cr) * (L + bbar * B.sigma κ)) ^ a *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨Cu, hCu0, Nu, hU⟩ :=
    timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_rem0 g Kop hK Pr β Cg hCg (Nat.ceil (1 / β ^ 2))
  obtain ⟨Cr, hCr1, Nk, h⟩ := timeRows_of_envelope_ring g β Cg hCg Cu hCu0
  refine ⟨Cr, hCr1, max Nu Nk,
      fun p hp hN κ B R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp n
      hn1 hnM l hl1 q jc ↦ ?_⟩
  have hM : p.M = Nat.ceil (1 / β ^ 2) := by unfold Layer.LayerParams.M; rw [hp]
  have him' : i ≤ Nat.floor (1 / (8 * β)) - 10 := by
    unfold Layer.LayerParams.m0 at him; rwa [hp] at him
  have hb := time_rates_site_grad_disp_ring_s_asm_4_aux_budget hβ (hp ▸ p.β_le)
      (i := 0) (Nat.zero_le _)
  have hN1 : 1 ≤ p.N := by have := hH.gauge.N_ge; linarith [Real.add_one_le_exp (1 : ℝ)]
  refine h p hp ((le_max_right _ _).trans hN) R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp
      _ (Layer.envScale p R n)
    (fun t ht ↦ (Layer.envScale_le_envScale_one_ring p R t (hA t ht).1 hN1 n hn1).imp_right
      fun hle ↦ hle.trans_eq (by unfold Layer.envScale; norm_num)) fun bbarE hb0 hampE ↦ ?_
  have hu := hU p hp ((le_max_left _ _).trans hN) R K Nprev hH hA i L hBg hBg.planar.P_le t₁ bbarE
      ht₁ ht₁τ hNL hb0 hampE
    n hn1 hnM l hl1 q jc
  rw [← hM] at hu
  exact ⟨hu.1, fun k hk t ht ↦ hu.2 k hk (by omega) t ht⟩

/-- Rows of the components of the mean correction velocity at the node. -/
private theorem timeRows_vLayer_nodeValue_ring_s_lit3_6_aux_corrK (g : RingGeom)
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
      ∀ (jc : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s 0) jc)
          (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦
              (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s 0) jc) (Icc t₁ B.τ) t| ≤
            Cr * Real.log p.N ^ Cr * ((Cr * Real.log p.N ^ Cr) * (L + bbar * B.sigma κ)) ^ a *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) := by
  obtain ⟨Cu, hCu0, Nu, hU⟩ :=
    timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_corr0 g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨Cr, hCr1, Nk, h⟩ := timeRows_of_envelope_ring g β Cg hCg Cu hCu0
  refine ⟨Cr, hCr1, max Nu Nk,
      fun p hp hN κ B R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp jc ↦ ?_⟩
  have hθs0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  exact h p hp ((le_max_right _ _).trans hN) R K Nprev hH hA i L hBg him hNL t₁ bbar
      ht₁ ht₁τ hamp _ _
    (fun t ht ↦ ⟨mul_nonneg (hA t ht).1 hθs0, le_rfl⟩) fun bbarE hb0 hampE ↦
      hU p hp ((le_max_left _ _).trans hN) R K Nprev hH hA i L hBg hBg.planar.P_le him t₁ bbarE ht₁
        ht₁τ hNL hb0 hampE jc

/-- Rows of the components of each packet velocity at the node. -/
private theorem timeRows_vLayer_nodeValue_ring_s_lit3_6_aux_pkt (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Cq : ℝ, 1 ≤ Cq ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦
          (Layer.vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
            ((Layer.piece Pr p R Nprev n).om.g l q s) p.M 0) k) (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦
              (Layer.vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
              ((Layer.piece Pr p R Nprev n).om.g l q s) p.M 0) k) (Icc t₁ B.τ) t| ≤
            Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^ a *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨Cw, hCw1, Nw, hW⟩ := Layer.timeRows_nodeColumn_ring_s_asm_3_aux_wSCclosed' g Pr β Cg hCg
  obtain ⟨Ca, hCa1, Na, hHa⟩ := timeRows_vLayer_nodeValue_ring_s_asm_3_aux_a0head g Pr β Cg hCg
  set Cq : ℝ := Cw + Ca with hCq
  have hCq1 : 1 ≤ Cq := by rw [hCq]; linarith
  refine ⟨Cq, hCq1, max Nw Na, ?_⟩
  intro p hp hN κ B R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp n hn1 hnM l hl1 q k
  have hNw : Nw ≤ p.N := (le_max_left _ _).trans hN
  have hNa : Na ≤ p.N := (le_max_right _ _).trans hN
  set N := p.N with hNdef
  set J' := Icc t₁ B.τ
  have hG := hH.gauge
  have hNpos : 0 < N := by rw [hNdef]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hlog1 : 1 ≤ Real.log N := hG.one_le_log_N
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
  obtain ⟨hwSs, hwCs, hwr⟩ :=
    hW p hp hNw R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp n hn1 hnM l hl1 q k
  obtain ⟨hHs, hHr⟩ := hHa p hp hNa R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp n
      hn1 hnM l hl1 k
  set g₁ : ℝ → R2 → ℝ := fun s ↦ (Layer.piece Pr p R Nprev n).om.g l q s with hg₁
  have hid :
      ∀ s ∈ J',
        (Layer.vKRing g (B.xc s) N (Layer.phiL l (R.X s)) (Analysis.slotPhase q) (g₁ s) p.M 0) k =
      Real.sin (Analysis.slotPhase q) * (Layer.vSRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0) k +
        Real.cos (Analysis.slotPhase q) *
          (Layer.vCRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0) k := by
    intro s hs
    obtain ⟨hX0, -, -, -, hph, hN1', hpk⟩ :=
      Layer.shearDecomp_node_rows_ring_s_pot_3_aux_bridgeXi Pr β Cg p hp R K Nprev hH s (hJ'J hs)
    obtain ⟨hgc, hgs⟩ := hpk n hn1 l q
    have h := Layer.vK_ring_eq_sin_add_cos g (B.xc s) (hH.wf.node_ok s (hJ'J hs)) (R.X s) p.M
        p.gammaStar K.CX
      (p.gammaStar * p.ell) hph N hN1' l hl1 _ hgc hgs p.M (Analysis.slotPhase q) 0
    have hΦ : Layer.phaseΦ N l (R.X s) (Analysis.slotPhase q) 0 = Analysis.slotPhase q := by
      simp [Layer.phaseΦ, Layer.phiL, hX0]
    rw [hΦ] at h
    have := congrArg (fun v : R2 ↦ v k) h
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hNβ : N ^ p.β / N ^ 2 = N ^ (-2 + p.β) := by
    rw [show (-2 + p.β) = p.β + (-(2 : ℝ)) by ring, Real.rpow_add hNpos, Real.rpow_neg hNpos.le,
      show (2 : ℝ) = ((2 : ℕ):ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  have hwbnd : ∀ a, ∀ t ∈ J',
      |B.nu κ N| * (Cw * Real.log N ^ Cw * (L + bbar * B.sigma κ) ^ a * Layer.envScale p R 1 t) *
      N ^ p.β / N ^ 2 =
      Cw * Real.log N ^ Cw * (L + bbar * B.sigma κ) ^ a * (B.nu κ N * (R.growth t * p.thetaSeed)) *
        N ^ (-2 + p.β) := by
    intro a t _
    have he : Layer.envScale p R 1 t = R.growth t * p.thetaSeed := by unfold Layer.envScale; simp
    rw [abs_of_nonneg hν0, he, mul_div_assoc, hNβ]; ring
  have hlgw : Cw * Real.log N ^ Cw ≤ Cq * Real.log N ^ Cq :=
    mul_le_mul (by rw [hCq]; linarith)
      (Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hCq]; linarith)) (by positivity) (by linarith)
  have hq : q = 0 ∨ q = 1 := by fin_cases q <;> simp
  rcases hq with rfl | rfl
  · have hs0 : Real.sin (Analysis.slotPhase 0) = 0 := by simp [Analysis.slotPhase]
    have hc0 : Real.cos (Analysis.slotPhase 0) = 1 := by simp [Analysis.slotPhase]
    have hid0 :
        ∀ s ∈ J',
          (Layer.vKRing g (B.xc s) N (Layer.phiL l (R.X s))
            (Analysis.slotPhase 0) (g₁ s) p.M 0) k =
        (Layer.wCRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0) k := by
      intro s hs; rw [hid s hs, hs0, hc0, zero_mul, zero_add, one_mul]; rfl
    refine ⟨hwCs.congr hid0, fun a ha t ht ↦ ?_⟩
    rw [iteratedDerivWithin_congr (fun s hs ↦ hid0 s hs) ht]
    refine ((hwr a ha t ht).2).trans ?_
    rw [hwbnd a t ht]
    have := (hA t (hJ'J ht)).1
    gcongr
  · have hs1 : Real.sin (Analysis.slotPhase 1) = 1 := by
      simp [Analysis.slotPhase, Real.sin_pi_div_two]
    have hc1 : Real.cos (Analysis.slotPhase 1) = 0 := by
      simp [Analysis.slotPhase, Real.cos_pi_div_two]
    have hid1 :
        ∀ s ∈ J',
          (Layer.vKRing g (B.xc s) N (Layer.phiL l (R.X s))
            (Analysis.slotPhase 1) (g₁ s) p.M 0) k =
        (Layer.wSRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0) k +
          ((Layer.vSRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0) k -
            (Layer.wSRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0) k) := by
      intro s hs; rw [hid s hs, hs1, hc1, one_mul, zero_mul, add_zero]; ring
    refine ⟨(hwSs.add hHs).congr hid1, fun a ha t ht ↦ ?_⟩
    rw [iteratedDerivWithin_congr (fun s hs ↦ hid1 s hs) ht]
    have c1 : ContDiffWithinAt ℝ a (fun s ↦
        (Layer.wSRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0) k) J' t :=
      (hwSs t ht).of_le (by exact_mod_cast le_top)
    have c2 : ContDiffWithinAt ℝ a (fun s ↦ (Layer.vSRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0) k -
        (Layer.wSRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0) k) J' t := (hHs t ht).of_le
          (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_fun_add ht hU' c1 c2]
    refine (abs_add_le _ _).trans ?_
    have b1 := (hwr a ha t ht).1
    rw [hwbnd a t ht] at b1
    have b2 := hHr a ha t ht
    have hg0 := (hA t (hJ'J ht)).1
    have hQ0 : 0 ≤ (L + bbar * B.sigma κ) ^ a * (B.nu κ N * (R.growth t * p.thetaSeed)) * N ^
        (-2 + p.β) := by positivity
    calc |iteratedDerivWithin a (fun s ↦
          (Layer.wSRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0) k) J' t| +
          |iteratedDerivWithin a (fun s ↦ (Layer.vSRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0) k -
            (Layer.wSRing g (B.xc s) N l (R.X s) (g₁ s) p.M 0) k) J' t|
        ≤ Cw * Real.log N ^ Cw * (L + bbar * B.sigma κ) ^ a *
              (B.nu κ N * (R.growth t * p.thetaSeed)) * N ^ (-2 + p.β) +
          Ca * Real.log N ^ Ca * (L + bbar * B.sigma κ) ^ a *
              (B.nu κ N * (R.growth t * p.thetaSeed)) * N ^ (-2 + p.β) :=
          add_le_add b1 b2
      _ = (Cw * Real.log N ^ Cw + Ca * Real.log N ^ Ca) *
          ((L + bbar * B.sigma κ) ^ a *
            (B.nu κ N * (R.growth t * p.thetaSeed)) * N ^ (-2 + p.β)) := by ring
      _ ≤ (Cq * Real.log N ^ Cq) *
          ((L + bbar * B.sigma κ) ^ a *
            (B.nu κ N * (R.growth t * p.thetaSeed)) * N ^ (-2 + p.β)) := by
          refine mul_le_mul_of_nonneg_right ?_ hQ0
          have : Cw * Real.log N ^ Cw + Ca * Real.log N ^ Ca = (Cw + Ca) * Real.log N ^ Cq +
              (Cw * (Real.log N ^ Cw - Real.log N ^ Cq) +
                Ca * (Real.log N ^ Ca - Real.log N ^ Cq)) := by ring
          have h1 : Real.log N ^ Cw ≤ Real.log N ^ Cq :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hCq]; linarith)
          have h2 : Real.log N ^ Ca ≤ Real.log N ^ Cq :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hCq]; linarith)
          rw [hCq]; nlinarith
      _ = _ := by ring

/-- Rows of the components of the layer velocity at the node on windows after the switch on. -/
theorem timeRows_vLayer_nodeValue_ring_s_lit3_6_aux_main (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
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
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ, ∀ k : Fin 2,
        |iteratedDerivWithin j' (fun s ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s 0 k) (Icc t₁ B.τ) t| ≤
          C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
            p.N ^ (-2 + p.β) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨Cp, hCp1, Np, hP⟩ := timeRows_vLayer_nodeValue_ring_s_lit3_6_aux_pkt g Pr β Cg hCg
  obtain ⟨Cr1, hCr11, Nr1, hR1⟩ :=
    timeRows_vLayer_nodeValue_ring_s_lit3_6_aux_remK g Kop hK Pr β Cg hCg
  obtain ⟨Cr2, hCr21, Nr2, hR2⟩ :=
    timeRows_vLayer_nodeValue_ring_s_lit3_6_aux_corrK g Kop hK Pr β Cg hCg χ₀ hχ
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
  intro κ B R K Nprev hH hA i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp j' hj' t ht k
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
      lg * (lg * Θ) ^ a * ((B.nu κ N * (R.growth s * p.thetaSeed)) * N ^ (-2 + p.β)) with hbnd
  have hX0 : ∀ s ∈ J', 0 ≤ (B.nu κ N * (R.growth s * p.thetaSeed)) * N ^ (-2 + p.β) := fun s hs ↦
    mul_nonneg (mul_nonneg hν0 (mul_nonneg (hA s (hJ'J hs)).1 hθs0)) (Real.rpow_nonneg hNpos.le _)
  have hbnd0 : ∀ a, ∀ s ∈ J', 0 ≤ bnd a s := fun a s hs ↦ by
    simp only [hbnd]; exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (hX0 s hs)
  have hmono : ∀ (Cq : ℝ), 1 ≤ Cq → Cq ≤ Cst → ∀ a, ∀ s ∈ J',
      Cq * Real.log N ^ Cq * ((Cq * Real.log N ^ Cq) * Θ) ^ a *
        (B.nu κ N * (R.growth s * p.thetaSeed)) * N ^ (-2 + p.β) ≤ bnd a s := by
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
        (-2 + p.β) ≤ bnd a s := by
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
    (Layer.vKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
      ((Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) p.M 0) k
  set PR : ℕ → ℕ × Fin 2 → ℝ → ℝ := fun j lq s ↦
    (KN Kop (B.xc s) (fun y ↦
      Layer.rKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
        ((Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) p.M y /
        g.radN (B.xc s) y) 0) k
  set CR : ℝ → ℝ := fun s ↦ (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s 0) k
  set PK : ℕ → ℕ × Fin 2 → ℝ → ℝ :=
    fun j lq s ↦ if 1 ≤ lq.1 then PP j lq s + PR j lq s else 0 with hPK
  have h0b : (0 : R2) ∈ Metric.ball (0 : R2) (g.R₀ / 2) :=
    Metric.mem_ball_self (by linarith [g.R₀_pos])
  have hdec : ∀ s ∈ J', Layer.vLayer Kop Pr p R Nprev χ₀ s 0 k =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq s) + CR s := fun s hs ↦
    timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_Udec0 g Kop hK Pr p R K Nprev Cg χ₀ hχ hH p.M k s
      (hJ'J hs) 0 h0b
  have hPKs : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j, ContDiffOn ℝ ∞ (PK j lq) J' ∧
      ∀ a ≤ i + 1, ∀ s ∈ J', |iteratedDerivWithin a (PK j lq) J' s| ≤ 2 * bnd a s := by
    intro j hj lq _
    have hjM : j + 1 ≤ p.M := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    by_cases hl1 : 1 ≤ lq.1
    · obtain ⟨h1s, h1r⟩ := hp' (j + 1) (Nat.succ_pos j) hjM lq.1 hl1 lq.2 k
      obtain ⟨h2s, h2r⟩ := hr1 (j + 1) (Nat.succ_pos j) hjM lq.1 hl1 lq.2 k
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
  obtain ⟨hCRs, hCRr⟩ := hr2 k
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
      (B.nu κ N * (R.growth t * p.thetaSeed) * N ^ (-2 + p.β)))
      ≤ (2 * Kβ + 1) * (lg ^ (m0β + 3) * Θ ^ j' *
        (B.nu κ N * (R.growth t * p.thetaSeed) * N ^ (-2 + p.β))) := by gcongr
    _ = ((2 * Kβ + 1) * Cst ^ (m0β + 3)) * Real.log N ^ (Cst * ((m0β : ℝ) + 3)) * Θ ^ j' *
          (B.nu κ N * (R.growth t * p.thetaSeed) * N ^ (-2 + p.β)) := by rw [hlgm]; ring
    _ ≤ C * Real.log N ^ C * Θ ^ j' *
        (B.nu κ N * (R.growth t * p.thetaSeed) * N ^ (-2 + p.β)) := by gcongr
    _ = _ := by ring

/-- The constant of the node normal rows. -/
def CNodeNormalRing (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
      ℝ :=
      Classical.choose (timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_main g Kop
          hK Pr β Cg hCg χ₀ hχ)

/-- The frequency threshold of the node normal rows. -/
def NthrNodeNormalRing (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
      ℝ :=
      Classical.choose (Classical.choose_spec
          (timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_main g Kop hK Pr β Cg hCg χ₀ hχ)).2

/-- Node normal rows: beyond `NthrNodeNormalRing`, the time derivatives of `⟨ξ, vLayer(0)⟩` are
bounded with the constant `CNodeNormalRing`. -/
theorem nodeNormalRing_spec (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    1 ≤ CNodeNormalRing g Kop hK Pr β Cg hCg χ₀ hχ ∧
    ∀ (p : Layer.LayerParams), p.β = β → NthrNodeNormalRing g Kop hK Pr β Cg hCg χ₀ hχ ≤ p.N →
      CNodeNormalRing g Kop hK Pr β Cg hCg χ₀ hχ * Real.log p.N ^ CNodeNormalRing g Kop hK Pr β Cg
        hCg χ₀ hχ ≤ p.N ^ (p.β / 16) ∧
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
          CNodeNormalRing g Kop hK Pr β Cg hCg χ₀ hχ * Real.log p.N ^ CNodeNormalRing g Kop hK Pr β
            Cg hCg χ₀ hχ * (L + bbar * B.sigma κ) ^ j' * (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
            p.N ^ (-1 : ℝ) :=
  ⟨(Classical.choose_spec (timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_main g Kop
            hK Pr β Cg hCg χ₀ hχ)).1,
    Classical.choose_spec (Classical.choose_spec
            (timeRows_vLayer_nodeNormal_ring_s_lit3_6_aux_main g Kop hK Pr β Cg hCg χ₀ hχ)).2⟩

end SolutionConstruction
end Ring
end EulerBlowup
