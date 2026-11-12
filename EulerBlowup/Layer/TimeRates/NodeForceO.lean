/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.TimeRates.NodesB.ErrorRows
import EulerBlowup.Layer.TimeRates.ModelVelocity
import EulerBlowup.Layer.TimeRates.NodeForceG.BackgroundSplit

public import EulerBlowup.Layer.TimeRates.NodeForceO.Terms

/-!
# Node rows of the vorticity force

Node rows of the vorticity part `FtO` of the force of piece `n` after `t₁`, past a threshold in `N`
(`nodeRowsFt_O_ring`), and of both parts together with the bounds of `nodeRowsFt_G_ring`
(`nodeRowsFt_all_ring`). The node rows of the single terms are in
`EulerBlowup.Layer.TimeRates.NodeForceO.Terms`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer
variable {g : RingGeom}

set_option maxHeartbeats 1000000 in
-- 525072 heartbeats: 109 `positivity`, 40 `linarith`, 31 `omega`; 699-line proof, 33-line statement
/-- Node rows of the vorticity force of piece `n` after `t₁`: past a threshold in `N`, the vorticity
part of the force has node time rows of order at most 1 with constant
`(|ν l| + N) c ^ k₀ (log N) ^ (c ^ k₀) envScale n N ^ (-2β)`. -/
private theorem nodeRowsFt_O_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (c : ℝ), c₀ ≤ c → c * Real.log p.N ^ c * Layer.lamPow p 1 ≤ p.N →
      ∀ (n : ℕ), 1 ≤ n → n < p.M →
      ∀ (mt : ℕ), mt ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2) →
      (∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').th.g l q) i (mt + 2 * p.M + 2)
            (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').om.g l q) i (mt + 2 * p.M + 2)
            (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
                (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)))) →
      ∀ (l : ℕ) (q : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev n).om.g l q) i mt
            (fun j m t ↦ (|B.nu κ p.N * l| + p.N) *
              ((c ^ k₀ * Real.log p.N ^ (c ^ k₀) * envScale p R (n + 1) t) *
              (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * Layer.lamPow p 1) ^ m *
                (Layer.rowG (c ^ k₀) j * (c ^ k₀ * (L + bbar * B.sigma κ)) ^ j))) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev n).om.g l q) i (min mt 1)
            (fun j m t ↦ (|B.nu κ p.N * l| + p.N) *
              ((c ^ k₀ * Real.log p.N ^ (c ^ k₀) * (envScale p R n t * p.N ^ (-(2 * p.β)))) *
              (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * Layer.lamPow p 1) ^ m *
                (Layer.rowG (c ^ k₀) j * (c ^ k₀ * (L + bbar * B.sigma κ)) ^ j))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨k1, hk1, c1, hc1two, N1, hW⟩ := nodeRows_weights_ring g β Cg
  obtain ⟨k2, hk2, c2, _, N2, hBG⟩ := nodeRows_bgSplit_ring g β Cg
  obtain ⟨k3, hk3, c3, _, N3, hVM⟩ := nodeRows_vM_recipe_ring g β Cg
  obtain ⟨cX, hcX2, NX, hDX⟩ := nodeRows_dX_recipe_split_ring g β Cg
  obtain ⟨cD, hcD2, ND, hDN⟩ := nodeRows_dX_node_split_ring g β Cg
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨kk, hkk⟩ : ∃ kk : ℕ, kk = k1 + k2 + k3 + 2 := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = 40 * kk + 6 * M₀ + 80 := ⟨_, rfl⟩
  refine ⟨k₀, by omega, max (max (max c1 c2) (max c3 (max cX cD))) (3 * |Cg| + 16),
    le_max_of_le_right (by linarith [abs_nonneg Cg]), max (max N1 N2) (max N3 (max NX ND)), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hc hΛN n hn
      hnM mt hmt hIH l q
  simp only [max_le_iff] at hc hpN
  obtain ⟨⟨⟨hc1', hc2'⟩, hc3', hcX', hcD'⟩, hcCg⟩ := hc
  obtain ⟨⟨hN1', hN2'⟩, hN3', hNX', hND'⟩ := hpN
  have hc2 : 2 ≤ c := by linarith [abs_nonneg Cg]
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hG := hH.gauge
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ), hG.N_ge]
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 < Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := by linarith
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hGg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hGg0 : 0 ≤ p.gauge Cg := by linarith
  have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hMX := Xt_le_gauge_ring g Cg p R K Nprev hH
  have hMX1 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hGg1
  have hlam1 : 1 ≤ Layer.lamPow p 1 := by
    unfold Layer.lamPow; exact Real.one_le_rpow hN1 (by have := p.β_pos; positivity)
  have hlam0 : 0 ≤ Layer.lamPow p 1 := by linarith
  have hseed : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv0 : ∀ k' t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R k' t := fun k' t ht ↦
    mul_nonneg (mul_nonneg (hA t (hera ht)).1 hseed.le) (Real.rpow_nonneg hNpos.le _)
  have hν0 : 0 ≤ B.nu κ p.N := mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hM : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  obtain ⟨A, hA'⟩ : ∃ A : ℝ, A = c * Real.log p.N ^ c := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hA']; exact one_le_mul_of_one_le_of_one_le hc1 (Real.one_le_rpow hlog hc0)
  obtain ⟨ΛP, hΛP⟩ : ∃ ΛP : ℝ, ΛP = c * Real.log p.N ^ c * Layer.lamPow p 1 := ⟨_, rfl⟩
  have hΛP1 : Layer.lamPow p 1 ≤ ΛP := by
    rw [hΛP]; exact le_mul_of_one_le_left hlam0 (by rw [← hA']; exact hA1)
  have hΛP0 : 0 ≤ ΛP := hlam0.trans hΛP1
  have hΛPone : 1 ≤ ΛP := hlam1.trans hΛP1
  have hΛPN : ΛP ≤ p.N := by rw [hΛP]; exact hΛN
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = c ^ kk := ⟨_, rfl⟩
  have hkk1 : 1 ≤ kk := by omega
  have hcc' : c ≤ c' := by rw [hc']; exact le_self_pow₀ hc1 (by omega)
  have hc'2 : 2 ≤ c' := hc2.trans hcc'
  have hc'1 : 1 ≤ c' := by linarith
  have hc'0 : 0 ≤ c' := by linarith
  have hck1 : c ^ k1 ≤ c' := by rw [hc']; exact pow_le_pow_right₀ hc1 (by omega)
  have hck2 : c ^ k2 ≤ c' := by rw [hc']; exact pow_le_pow_right₀ hc1 (by omega)
  have hck3 : c ^ k3 ≤ c' := by rw [hc']; exact pow_le_pow_right₀ hc1 (by omega)
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = c' * Real.log p.N ^ c' := ⟨_, rfl⟩
  have hCc1 : 1 ≤ Cc := by
    rw [hCc]; exact one_le_mul_of_one_le_of_one_le hc'1 (Real.one_le_rpow hlog hc'0)
  have hCc0 : 0 ≤ Cc := by linarith
  have hpowlog : ∀ a b : ℝ, a ≤ b → Real.log p.N ^ a ≤ Real.log p.N ^ b :=
    fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hlog h
  have hCck : ∀ kx : ℕ, kx ≤ kk → c ^ kx * Real.log p.N ^ (c ^ kx) ≤ Cc := by
    intro kx hkx
    rw [hCc, hc']
    have h1 : c ^ kx ≤ c ^ kk := pow_le_pow_right₀ hc1 hkx
    exact mul_le_mul h1 (hpowlog _ _ h1) (Real.rpow_nonneg hlog0.le _) (by positivity)
  have hCc3' : c ^ k3 * Real.log p.N ^ (c ^ k3) ≤ Cc := hCck k3 (by omega)
  have hACc : A ≤ Cc := by simpa only [pow_one, hA'] using hCck 1 (by omega)
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = c' * (c * (L + bbar * B.sigma κ)) := ⟨_, rfl⟩
  have hRP : L + K.P ^ 2 ≤ c * (L + bbar * B.sigma κ) := by
    have := mul_nonneg hc0 (mul_nonneg hbbar hσ)
    linarith [hBT.planar.P2_le, mul_le_mul_of_nonneg_right hc2 hL0]
  have hRr0 : 0 ≤ Rr := by rw [hRr]; positivity
  have hRPRr : c * (L + bbar * B.sigma κ) ≤ Rr := by
    rw [hRr]; exact le_mul_of_one_le_left (by positivity) hc'1
  have hXRr : L + K.P ^ 2 ≤ Rr := hRP.trans hRPRr
  have hLX : L ≤ L + K.P ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hckL : ∀ kx : ℕ, kx ≤ kk → c ^ kx * L ≤ Rr := by
    intro kx hkx
    rw [hRr, hc']
    have h1 : c ^ kx ≤ c ^ kk := pow_le_pow_right₀ hc1 hkx
    exact mul_le_mul h1 (hLX.trans hRP) hL0 (by positivity)
  obtain ⟨Λs, hΛs⟩ : ∃ Λs : ℝ, Λs = c' * Cc * ΛP := ⟨_, rfl⟩
  have hc'Cc1 : 1 ≤ c' * Cc := one_le_mul_of_one_le_of_one_le hc'1 hCc1
  have hΛs1 : 1 ≤ Λs := by rw [hΛs]; exact one_le_mul_of_one_le_of_one_le hc'Cc1 hΛPone
  have hΛs0 : 0 < Λs := by linarith
  have hΛPΛs : ΛP ≤ Λs := by rw [hΛs]; exact le_mul_of_one_le_left hΛP0 hc'Cc1
  have hc'CcΛs : c' * Cc ≤ Λs := by rw [hΛs]; exact le_mul_of_one_le_right (by positivity) hΛPone
  have hCcΛs : Cc ≤ Λs := le_trans (le_mul_of_one_le_left hCc0 hc'1) hc'CcΛs
  have hc'Λs : c' ≤ Λs := le_trans (le_mul_of_one_le_right hc'0 hCc1) hc'CcΛs
  have hG3Cc : 2 * p.gauge Cg ^ 3 ≤ Cc := by
    rw [hCc, hGdef, ← Real.rpow_natCast, ← Real.rpow_mul hlog0.le]
    exact mul_le_mul hc'2 (hpowlog _ _ (by push_cast; linarith [le_abs_self Cg]))
      (Real.rpow_nonneg hlog0.le _) hc'0
  have hGCc : p.gauge Cg ≤ Cc := by
    linarith [pow_nonneg hGg0 3, le_self_pow₀ hGg1 (by norm_num : 3 ≠ 0)]
  have hPCc : K.P ≤ Cc := hG.P.trans hGCc
  have hP3Cc : K.P ^ 3 ≤ Cc := by linarith [pow_nonneg hGg0 3, pow_le_pow_left₀ hP0 hG.P 3]
  have hPΛs : K.P ≤ Λs := hPCc.trans hCcΛs
  have hXΛs : 2 * p.gauge Cg ^ 2 * K.P ≤ Λs :=
    ((mul_le_mul_of_nonneg_left hG.P (by positivity)).trans_eq (by ring)).trans (hG3Cc.trans hCcΛs)
  have hrow' : ∀ j, 0 ≤ Layer.rowG c' j := fun j ↦ by unfold Layer.rowG; positivity
  obtain ⟨hEc, hLp, hSc⟩ := nodeRowsFt_G_ring_aux_env Pr R K hH hA hBT ht₁ ht₁τ hbbar hc2 (c' := c)
    (R' := c * (L + bbar * B.sigma κ)) le_rfl le_rfl (mt + 2 * p.M + 2) hIH
  obtain ⟨hE', -, hS'⟩ := nodeRowsFt_G_ring_aux_env Pr R K hH hA hBT ht₁ ht₁τ hbbar hc2 (c' := c')
      (R' := Rr)
    hcc' hRPRr (mt + 2 * p.M + 2) hIH
  have hmt1 : mt + 1 ≤ mt + 2 * p.M + 2 := by omega
  have hmtU : mt + 1 + 2 * p.M ≤ mt + 2 * p.M + 2 := by omega
  set Z : ℕ → Layer.Pres2 := pieceFam Pr p R Nprev n
  obtain ⟨LB, hLB⟩ : ∃ LB : ℕ, LB = 2 ^ (n + 1) := ⟨_, rfl⟩
  have hLBle : ∀ a k, k ≤ n + 1 → a ≤ 2 ^ k → a ≤ LB := fun a k hk h ↦ by
    rw [hLB]; exact h.trans (Nat.pow_le_pow_right two_pos hk)
  have hLBn : (Z n).th.L ≤ LB ∧ (Z n).om.L ≤ LB :=
    ⟨hLBle _ _ (by omega) (hLp n hn le_rfl).1, hLBle _ _ (by omega) (hLp n hn le_rfl).2⟩
  have hLBs : (sumTo Z n).th.L ≤ LB ∧ (sumTo Z n).om.L ≤ LB ∧
      (sumTo Z (n - 1)).th.L ≤ LB ∧ (sumTo Z (n - 1)).om.L ≤ LB :=
    ⟨hLBle _ _ (by omega) (hSc n le_rfl).1, hLBle _ _ (by omega) (hSc n le_rfl).2.1,
      hLBle _ _ (by omega) (hSc (n - 1) (by omega)).1,
      hLBle _ _ (by omega) (hSc (n - 1) (by omega)).2.1⟩
  obtain ⟨aZ, haZ⟩ : ∃ aZ : ℝ → ℝ, aZ = fun t ↦ A * max (envScale p R n t) 0 := ⟨_, rfl⟩
  have haZ0 : ∀ t, 0 ≤ aZ t := fun t ↦ by rw [haZ]; positivity
  have haZeq : ∀ t ∈ Icc t₁ B.τ, aZ t = c * Real.log p.N ^ c * envScale p R n t := fun t ht ↦ by
    cas
  obtain ⟨aZω, haZω⟩ : ∃ aZω : ℝ → ℝ, aZω = fun t ↦ |B.nu κ p.N| * 2 ^ n * aZ t := ⟨_, rfl⟩
  have haZω0 : ∀ t, 0 ≤ aZω t := fun t ↦ by rw [haZω]; have := haZ0 t; positivity
  obtain ⟨aSθ, haSθ⟩ : ∃ aSθ : ℝ, aSθ = (n : ℝ) * (c * Real.log p.N ^ c * (32 * p.thetaPark)) :=
    ⟨_, rfl⟩
  have hTpark : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have haSθ0 : 0 ≤ aSθ := by rw [haSθ]; positivity
  obtain ⟨aSω, haSω⟩ : ∃ aSω : ℝ, aSω = |B.nu κ p.N| * 2 ^ (n + 1) * aSθ := ⟨_, rfl⟩
  have haSω0 : 0 ≤ aSω := by rw [haSω]; positivity
  have hrowc : ∀ j, 0 ≤ Layer.rowG c j := fun j ↦ by unfold Layer.rowG; positivity
  have hZθ1 : ∀ (l' : ℕ) (q' : Fin 2), Layer.NodeTimeRows (Icc t₁ B.τ) ((Z n).th.g l' q') i (mt + 1)
      (fun j m t ↦ aZ t * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)) := fun l' q' ↦
    Layer.nodeRows_mono (hE' n hn le_rfl l' q').1 le_rfl hmt1 fun j _ m _ t ht ↦
      le_of_eq (by rw [haZeq t ht, hΛP])
  have hZθ1b : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z n).th.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Z n).th.g l' q') i (mt + 1)
      (fun j m t ↦ aZ t * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)) := fun l' q' _ ↦ hZθ1 l' q'
  have hZθ0b : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z n).th.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Z n).th.g l' q') i mt
      (fun j m t ↦ aZ t * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)) := fun l' q' _ ↦
    Layer.nodeRows_mono (hZθ1 l' q') le_rfl (Nat.le_succ mt) fun _ _ _ _ _ _ ↦ le_rfl
  have hZωu1 : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z n).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Z n).om.g l' q') i (mt + 1)
      (fun j m t ↦ aZω t * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)) := fun l' q' hl' ↦
    Layer.nodeRows_mono ((hE' n hn le_rfl l' q').2.2 hl') le_rfl hmt1 fun j _ m _ t ht ↦
      le_of_eq (by rw [haZω]; simp only; rw [haZeq t ht, hΛP])
  have hZωu0 : ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (Z n).om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Z n).om.g l' q') i mt
      (fun j m t ↦ aZω t * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)) := fun l' q' hl' ↦
    Layer.nodeRows_mono (hZωu1 l' q' hl') le_rfl (Nat.le_succ mt) fun _ _ _ _ _ _ ↦ le_rfl
  have hSθ1 : ∀ (n'' : ℕ), n'' ≤ n → ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (sumTo Z n'').th.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((sumTo Z n'').th.g l' q') i (mt + 1)
      (fun j m _ ↦ aSθ * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)) := fun n'' hn'' l' q' _ ↦
    Layer.nodeRows_mono ((hS' n'' hn'').2.2 l' q').1 le_rfl hmt1 fun j _ m _ t _ ↦ by
      have := hrow' j; rw [hΛP, haSθ]; gcongr
  have hSωle : ∀ (n'' : ℕ), n'' ≤ n → ∀ (X : ℝ), 0 ≤ X →
      |B.nu κ p.N| * 2 ^ n'' * ((n'' : ℝ) * (c * Real.log p.N ^ c * (32 * p.thetaPark))) *
          X ≤ aSω * X := by
    intro n'' hn'' X hX
    have h2 : (2 : ℝ) ^ n'' ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [haSω, haSθ]
    gcongr
  have hSωu1 : ∀ (n'' : ℕ), n'' ≤ n → ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (sumTo Z n'').om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((sumTo Z n'').om.g l' q') i (mt + 1)
      (fun j m _ ↦ aSω * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)) := fun n'' hn'' l' q' hl' ↦
    Layer.nodeRows_mono (((hS' n'' hn'').2.2 l' q').2.2 hl') le_rfl hmt1 fun j _ m _ t _ ↦ by
      rw [hΛP, mul_assoc, mul_assoc aSω]; exact hSωle n'' hn'' _ (by have := hrow' j; positivity)
  have hSωu0 : ∀ (n'' : ℕ), n'' ≤ n → ∀ (l' : ℕ) (q' : Fin 2), l' ≤ (sumTo Z n'').om.L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((sumTo Z n'').om.g l' q') i mt
      (fun j m _ ↦ aSω * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)) := fun n'' hn'' l' q' hl' ↦
    Layer.nodeRows_mono (hSωu1 n'' hn'' l' q' hl') le_rfl (Nat.le_succ mt) fun _ _ _ _ _ _ ↦ le_rfl
  have hV1 := fun (l' : ℕ) (hl' : l' ≤ (Z n).om.L) (d s' : Fin 2) ↦
    hVM p hpβ hN3' R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hc3' (Z n).om i (Nat.le_succ i)
      mt hmt l' aZω haZω0 ΛP (c * (L + bbar * B.sigma κ)) hΛP1 hΛPN hRP
      (fun q' ↦ Layer.nodeRows_mono ((hEc n hn le_rfl l' q').2.2 hl') le_rfl hmtU fun j _ m _ t ht ↦
        le_of_eq (by rw [haZω]; simp only; rw [haZeq t ht, hΛP])) d s'
  have hV2 := fun (l' : ℕ) (hl' : l' ≤ (sumTo Z (n - 1)).om.L) (d s' : Fin 2) ↦
    hVM p hpβ hN3' R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hc3'
      (sumTo Z (n - 1)).om i (Nat.le_succ i)
      mt hmt l' (fun _ ↦ aSω) (fun _ ↦ haSω0) ΛP (c * (L + bbar * B.sigma κ)) hΛP1 hΛPN hRP
      (fun q' ↦ Layer.nodeRows_mono (((hSc (n - 1) (by omega)).2.2 l' q').2.2 hl') le_rfl hmtU
        fun j _ m _ t _ ↦ by
        rw [hΛP, mul_assoc, mul_assoc aSω]
        exact hSωle (n - 1) (by omega) _ (by have := hrowc j; positivity)) d s'
  have hN0 : 0 ≤ p.N⁻¹ := inv_nonneg.mpr hNpos.le
  have hlift3 : ∀ (g' : ℝ → R2 → ℝ) (a : ℝ → ℝ), (∀ t, 0 ≤ a t) →
      Layer.NodeTimeRows (Icc t₁ B.τ) g' i mt
        (fun j m t ↦ (c ^ k3 * Real.log p.N ^ (c ^ k3) * p.N⁻¹ * a t) *
          (c ^ k3 * Real.log p.N ^ (c ^ k3) * ΛP) ^ m *
          (Layer.rowG (c ^ k3) j * (c ^ k3 * (c * (L + bbar * B.sigma κ))) ^ j)) →
      Layer.NodeTimeRows (Icc t₁ B.τ) g' i mt (fun j m t ↦
        (Cc * p.N⁻¹ * a t) * Λs ^ m * (Layer.rowG c' j * Rr ^ j)) := by
    intro g' a ha h
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦
      nodeRowsFt_O_ring_aux_dom j m (by have := ha t; positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCc3' hN0) (ha t)) (by positivity)
        ((mul_le_mul_of_nonneg_right hCc3' hΛP0).trans (by
          rw [hΛs]; exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hCc0 hc'1) hΛP0))
        (by positivity) (by rw [hRr]; exact mul_le_mul_of_nonneg_right hck3 (by positivity))
        (one_le_pow₀ hc1) hck3
  -- the velocity terms of `Z n` (index 1) and of the partial sum `Z (n - 1)` (index 2)
  have hVtot1 := fun d l' s' hl' ↦ hlift3 _ _ haZω0 (hV1 l' hl' d s').1
  have hVlead1 := fun d l' s' hl' ↦ hlift3 _ _ haZω0 (hV1 l' hl' d s').2.1
  have hVsub1 := fun d l' s' hl' ↦ hlift3 _ (fun t ↦ (ΛP * p.N⁻¹) * aZω t)
    (fun t ↦ by have := haZω0 t; positivity)
    (Layer.nodeRows_mono (hV1 l' hl' d s').2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring))
  have hVfr1 := fun d l' s' hl' ↦ hlift3 _ _ haZω0 (hV1 l' hl' d s').2.2.2.2
  have hVtot2 := fun d l' s' hl' ↦ hlift3 _ (fun _ ↦ aSω) (fun _ ↦ haSω0) (hV2 l' hl' d s').1
  have hVlead2 := fun d l' s' hl' ↦ hlift3 _ (fun _ ↦ aSω) (fun _ ↦ haSω0) (hV2 l' hl' d s').2.1
  have hVsub2 := fun d l' s' hl' ↦ hlift3 _ (fun _ ↦ (ΛP * p.N⁻¹) * aSω) (fun _ ↦ by positivity)
    (Layer.nodeRows_mono (hV2 l' hl' d s').2.2.1 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring))
  have hBGd := fun (d : Fin 2) ↦
      hBG p hpβ hN2' R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hc2' i le_rfl mt hmt d
  have hmtW : mt ≤ 4 * p.M + 4 + p.M * (2 * p.M + 2) := by linarith
  obtain ⟨hWinvR, hWrc, hWinvR3, -⟩ :=
    hW p hpβ hN1' R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hc1' i
    (Nat.le_succ i) mt hmtW
  obtain ⟨G2, hG2⟩ : ∃ G2 : ℝ, G2 = c ^ k2 * K.P := ⟨_, rfl⟩
  have hG2_0 : 0 ≤ G2 := by rw [hG2]; positivity
  have hG2Λs : G2 ≤ Λs := by
    rw [hG2]; exact (mul_le_mul hck2 hPCc (by positivity) hc'0).trans hc'CcΛs
  have hc'Cc' : c' ≤ Cc := by
    rw [hCc]; exact le_mul_of_one_le_right hc'0 (Real.one_le_rpow hlog hc'0)
  have hC2Cc : c ^ k2 * K.P ^ 3 ≤ Cc * Cc :=
    mul_le_mul (hck2.trans hc'Cc') hP3Cc (by positivity) hCc0
  have hC1Cc : c ^ k1 ≤ Cc := hck1.trans hc'Cc'
  have hk1Λs : c ^ k1 ≤ Λs := hck1.trans hc'Λs
  have hCc2_0 : 0 ≤ Cc * Cc := by positivity
  have h1k1 : (1 : ℝ) ≤ c ^ k1 := one_le_pow₀ hc1
  have h1k2 : (1 : ℝ) ≤ c ^ k2 := one_le_pow₀ hc1
  have hck2L := hckL k2 (by omega)
  have hck1L := hckL k1 (by omega)
  have plain2 : ∀ (f : ℝ → R2 → ℝ), Layer.NodeTimeRows (Icc t₁ B.τ) f i mt
      (fun j m _ ↦ (c ^ k2 * K.P ^ 3) * (c ^ k2 * K.P) ^ m *
        (Layer.rowG (c ^ k2) j * (c ^ k2 * L) ^ j)) →
      Layer.NodeTimeRows (Icc t₁ B.τ) f i mt (fun j m _ ↦
        (Cc * Cc) * G2 ^ m * (Layer.rowG c' j * Rr ^ j)) := fun f h ↦
    Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ by
      rw [hG2]
      exact nodeRowsFt_O_ring_aux_dom j m (by positivity) hC2Cc (by positivity) le_rfl
        (by positivity) hck2L h1k2 hck2
  have const2 : ∀ (f : ℝ → R2 → ℝ), Layer.NodeTimeRows (Icc t₁ B.τ) f i mt
      (fun j m _ ↦
        if m = 0 then (c ^ k2 * K.P ^ 3) * (Layer.rowG (c ^ k2) j * (c ^ k2 * L) ^ j) else 0) →
      Layer.NodeTimeRows (Icc t₁ B.τ) f i mt (fun j m _ ↦
        (Cc * Cc) * ΛP ^ m * (Layer.rowG c' j * Rr ^ j)) := by
    intro f h
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    split_ifs with hm
    · subst hm
      simpa only [pow_zero, mul_one] using nodeRowsFt_O_ring_aux_dom (Λ := ΛP) j 0 (by positivity)
        hC2Cc hΛP0 le_rfl (by positivity) hck2L h1k2 hck2
    · have := hrow' j; positivity
  have gated2 : ∀ (f : ℝ → R2 → ℝ) (v : ℕ), Layer.NodeTimeRows (Icc t₁ B.τ) f i mt
      (fun j m _ ↦
        if v ≤ m then
        (c ^ k2 * K.P ^ 3) * (c ^ k2 * K.P) ^ m *
            (Layer.rowG (c ^ k2) j * (c ^ k2 * L) ^ j) else 0) →
      Layer.NodeTimeRows (Icc t₁ B.τ) f i mt (fun j m _ ↦
        ((Cc * Cc) * (G2 / Λs) ^ v) * Λs ^ m * (Layer.rowG c' j * Rr ^ j)) := fun f v h ↦
    Layer.nodeRows_gain hc'1 (a := fun _ ↦ Cc * Cc) (fun _ ↦ hCc2_0) v hG2_0 hG2Λs hΛs0
      (by positivity) hck2L (Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ by
        split_ifs
        · rw [hG2]
          exact nodeRowsFt_O_ring_aux_dom j m (by positivity) hC2Cc (by positivity) le_rfl
            (by positivity) le_rfl h1k2 hck2
        · exact le_rfl)
  have plain1 : ∀ (f : ℝ → R2 → ℝ), Layer.NodeTimeRows (Icc t₁ B.τ) f i mt
      (fun j m _ ↦ (c ^ k1) * (c ^ k1) ^ m * (Layer.rowG (c ^ k1) j * (c ^ k1 * L) ^ j)) →
      Layer.NodeTimeRows (Icc t₁ B.τ) f i mt (fun j m _ ↦
        Cc * (c ^ k1) ^ m * (Layer.rowG c' j * Rr ^ j)) := fun f h ↦
    Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦
      nodeRowsFt_O_ring_aux_dom j m (by positivity) hC1Cc (by positivity) le_rfl (by positivity)
        hck1L h1k1 hck1
  have gated1 : ∀ (f : ℝ → R2 → ℝ), Layer.NodeTimeRows (Icc t₁ B.τ) f i mt
      (fun j m _ ↦
        if 1 ≤ m then (c ^ k1) * (c ^ k1) ^ m * (Layer.rowG (c ^ k1) j * (c ^ k1 * L) ^ j) else 0) →
      Layer.NodeTimeRows (Icc t₁ B.τ) f i mt (fun j m _ ↦
        (Cc * (c ^ k1 / Λs) ^ 1) * Λs ^ m * (Layer.rowG c' j * Rr ^ j)) := fun f h ↦
    Layer.nodeRows_gain hc'1 (a := fun _ ↦ Cc) (fun _ ↦ hCc0) 1 (by positivity) hk1Λs hΛs0
      (by positivity) hck1L (Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ by
        split_ifs
        · exact nodeRowsFt_O_ring_aux_dom j m (by positivity) hC1Cc (by positivity) le_rfl
            (by positivity) le_rfl h1k1 hck1
        · exact le_rfl)
  -- node rows of the background coefficients
  have hU2g := fun (d : Fin 2) ↦ gated2 (fun t x ↦ B.PMU p.M t x d - B.PMU 1 t x d) 2 (hBGd d).2.1
  have hPOm := fun (d : Fin 2) ↦ plain2 (fun t x ↦ pd d (B.PMOm p.M t) x) (hBGd d).2.2.1
  have hmu := const2 (fun t _ ↦ B.mu t) (hBGd 0).2.2.2.2.1
  have hkC := const2 (fun t _ ↦ B.kappaC t) (hBGd 0).2.2.2.2.2.1
  have hgz := const2 (fun t _ ↦ B.gz t) (hBGd 0).2.2.2.2.2.2.1
  have hKd := gated2 (fun t x ↦ B.PMkappa p.M t x - B.kappaC t) 1 (hBGd 0).2.2.2.2.2.2.2.1
  have hKp := plain2 (fun t x ↦ B.PMkappa p.M t x) (hBGd 0).2.2.2.2.2.2.2.2.1
  have hGz1 := gated2 (fun t x ↦ B.PMgz p.M t x - B.gz t) 1 (hBGd 0).2.2.2.2.2.2.2.2.2.1
  have hU1g := fun (d : Fin 2) ↦ gated2 (fun t x ↦ B.PMU p.M t x d) 1
    (hBGd d).2.2.2.2.2.2.2.2.2.2.1
  have hHd := fun (d : Fin 2) ↦ const2 (fun t _ ↦ B.H t d) (hBGd d).2.2.2.2.2.2.2.2.2.2.2.1
  have hOc := const2 (fun t _ ↦ B.OmC t / B.rc t) (hBGd 0).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPOR := plain2 (fun t x ↦ B.PMOmOverR p.M t x) (hBGd 0).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hinvR := plain1 (fun t x ↦ B.PMinvR p.M t x) hWinvR
  have hinvR3 := plain1 (fun t x ↦ B.PMinvR3 p.M t x) hWinvR3
  have hrcm1 := gated1 (fun t x ↦ B.PMrcOverR p.M t x - 1) hWrc
  have hξG : ∀ t ∈ Icc t₁ B.τ, ‖R.xiN t‖ ≤ p.gauge Cg := fun t ht ↦ by
    have h1 := (hH.stretch t (hera ht)).2
    have h2 : (6.5 : ℝ) / p.psi0 ≤ 10 / p.psi0 :=
      div_le_div_of_nonneg_right (by norm_num) hG.psi0_pos.le
    exact h1.trans (h2.trans hG.gammaStar)
  obtain ⟨-, -, -, -, hdX⟩ :=
    hDX p hpβ hNX' R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB (p.gauge Cg ^ 2) hMX hMX1
  have hX : ∀ d : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) i mt
      (fun j m _ ↦ p.gauge Cg * Λs ^ m * (Layer.rowG c' j * Rr ^ j)) := fun d ↦
    Layer.nodeRows_mono (hdX mt d) (Nat.le_succ i) le_rfl fun j _ m _ t ht ↦
      nodeRowsFt_O_ring_aux_dom j m (norm_nonneg _) (hξG t ht) (by positivity) hXΛs
        (by positivity) hXRr (one_le_two.trans hcX2) (hcX'.trans hcc')
  obtain ⟨-, hdXn⟩ := hDN p hpβ hND' R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB
      (p.gauge Cg ^ 2) hMX hMX1 mt
    (0 : Fin 2)
  have hxi0 : ∀ t, R.xiN t 0 = pd 0 (R.X t) 0 :=
    fun t ↦ (Layer.fderiv_poly_eval_zero_e (R.Xt t)).1.symm
  have hXn : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd 0 (R.X t) x - pd 0 (R.X t) 0) i mt
      (fun j m _ ↦ (p.gauge Cg ^ 2 * (K.P / Λs) ^ 1) * Λs ^ m * (Layer.rowG c' j * Rr ^ j)) := by
    have h := Layer.nodeRows_congr hdXn one_pos (g := fun t x ↦ pd 0 (R.X t) x - pd 0 (R.X t) 0)
      fun t _ x _ ↦ by cas
    have h' : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd 0 (R.X t) x - pd 0 (R.X t) 0) i mt
        (fun j m _ ↦
          if 1 ≤ m then
            p.gauge Cg ^ 2 * K.P ^ m * (Layer.rowG c' j * (L + K.P ^ 2) ^ j) else 0) := by
      refine Layer.nodeRows_mono h (Nat.le_succ i) le_rfl fun j _ m _ t _ ↦ ?_
      split_ifs
      · exact nodeRowsFt_O_ring_aux_dom j m (by positivity) le_rfl hP0 le_rfl (by positivity)
            le_rfl (one_le_two.trans hcD2) (hcD'.trans hcc')
      · exact le_rfl
    exact Layer.nodeRows_gain hc'1 (a := fun _ ↦ p.gauge Cg ^ 2) (fun _ ↦ by positivity)
        1 hP0 hPΛs hΛs0
      (by positivity) hXRr h'
  have hV5a := Layer.nodeRows_shp_mul ht₁τ hc'2 (fun _ ↦ by positivity) (fun _ ↦ hCc0) hΛs0.le
    le_rfl (by positivity) hk1Λs hRr0 le_rfl hRr0 le_rfl (hU1g 1) hinvR
  have hV5b := Layer.nodeRows_shp_mul ht₁τ hc'2 (fun _ ↦ hCc2_0) (fun _ ↦ by positivity) hΛP0
    hΛPΛs hΛs0.le le_rfl hRr0 le_rfl hRr0 le_rfl hmu hrcm1
  have hV5 : Layer.NodeTimeRows (Icc t₁ B.τ)
      (fun t x ↦ -(B.PMU p.M t x 1 * B.PMinvR p.M t x) - B.mu t * (B.PMrcOverR p.M t x - 1)) i mt
      (fun j m _ ↦ (3 * c' ^ 6 * (((Cc * Cc) * (G2 / Λs) ^ 1) * Cc) +
          3 * c' ^ 6 * ((Cc * Cc) * (Cc * (c ^ k1 / Λs) ^ 1))) * (2 * Λs) ^ m *
            (Layer.rowG c' j * Rr ^ j)) :=
    Layer.nodeRows_mono (Layer.nodeRows_sum_aux_sub ht₁τ (Layer.nodeRows_sum_aux_neg ht₁τ hV5a)
      hV5b) le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by ring)
  obtain ⟨Λ8, hΛ8⟩ : ∃ Λ8 : ℝ, Λ8 = 8 * Λs := ⟨_, rfl⟩
  have hΛs2 : Λs ≤ 2 * Λs := by linarith only [hΛs0]
  have h2Λ8 : 2 * Λs ≤ Λ8 := by rw [hΛ8]; linarith only [hΛs0]
  have h4Λ8 : 2 * (2 * Λs) ≤ Λ8 := by rw [hΛ8]; linarith only [hΛs0]
  have h4Λ8' : 4 * Λs ≤ Λ8 := by rw [hΛ8]; linarith only [hΛs0]
  have h8Λ8 : 2 * (2 * (2 * Λs)) ≤ Λ8 := by rw [hΛ8]; linarith only [hΛs0]
  have hΛ80 : 0 ≤ Λ8 := by rw [hΛ8]; positivity
  have hgain1 : 0 ≤ (Cc * Cc) * (G2 / Λs) ^ 1 := by positivity
  have hgain2 : 0 ≤ (Cc * Cc) * (G2 / Λs) ^ 2 := by positivity
  have hLBr : (0 : ℝ) ≤ LB := Nat.cast_nonneg _
  have hNl : ∀ l' : ℕ, l' ≤ LB → |p.N * (l' : ℝ)| ≤ p.N * LB := by
    intro l' hl'
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl') hNpos.le
  -- node rows of the terms of `FtO`, regraded to the rate `Λ8`
  have hT10 := fun l' s' (hl' : l' ≤ (Def46r.FtO_gzNodal B R p.N Z n).L) ↦
    Layer.nodeRows_shp_regrade hc'2 (fun t ↦ by have := haZ0 t; positivity) (fun t _ ↦ le_rfl)
      (by positivity) h2Λ8 hRr0 le_rfl
      (nodeRowsFt_O_ring_auxO10 R p.N Z n ht₁τ hc'2 l' s' hl' haZ0 hCc2_0 hΛP0 hΛPΛs hΛP0 hΛPΛs
        hRr0 le_rfl hRr0 le_rfl hZθ0b (Layer.nodeRows_sum_aux_neg ht₁τ hgz))
  have hT11 := fun l' s' (hl' : l' ≤ (Def46r.FtO_gzTaylor B R p.N Z n).L) ↦
    Layer.nodeRows_shp_regrade hc'2 (fun t ↦ by have := haZ0 t; positivity) (fun t _ ↦ le_rfl)
      (by positivity) h2Λ8 hRr0 le_rfl
      (nodeRowsFt_O_ring_auxO11 R p.N Z n ht₁τ hc'2 l' s' hl' haZ0 hgain1 hΛP0 hΛPΛs hΛs0.le
        le_rfl hRr0 le_rfl hRr0 le_rfl hZθ0b (Layer.nodeRows_sum_aux_neg ht₁τ hGz1))
  have hT5 := fun l' s' (hl' : l' ≤ (Def46r.FtO_stretchV B R p.N Z n).L) ↦
    Layer.nodeRows_shp_regrade hc'2 (fun t ↦ by have := haZω0 t; positivity) (fun t _ ↦ le_rfl)
      (by positivity) h4Λ8 hRr0 le_rfl
      (nodeRowsFt_O_ring_auxO5 R p.N Z n ht₁τ hc'2 l' s' hl' haZω0 (by positivity) hΛP0
        (hΛPΛs.trans hΛs2) (by positivity) le_rfl hRr0 le_rfl hRr0 le_rfl hZωu0 hV5)
  have hT9 := fun l' s' (hl' : l' ≤ (Def46r.FtO_torqueEnv B R p.N Z n).L) ↦
    Layer.nodeRows_shp_regrade hc'2 (fun t ↦ by have := haZ0 t; positivity) (fun t _ ↦ le_rfl)
      (by positivity) h2Λ8 hRr0 le_rfl
      (nodeRowsFt_O_ring_auxO9 R p.N Z n ht₁τ hc'2 l' s' hl' haZ0 hCc2_0 hΛP0 hΛPΛs hG2_0 hG2Λs
        hRr0 le_rfl hRr0 le_rfl hZθ1b hKp)
  have hT7 : ∀ (l' : ℕ) (s' : Fin 2), l' ≤ (Def46r.FtO_torqueJet B R p.N Z n).L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_torqueJet B R p.N Z n).g l' s') i mt
      (fun j m t ↦
        (2 *
          (3 * c' ^ 6 * (((Cc * Cc) * (G2 / Λs) ^ 1) *
            (3 * c' ^ 6 * (aZ t * ((p.N * LB) * p.gauge Cg)))))) *
        Λ8 ^ m * (Layer.rowG c' j * Rr ^ j)) := by
    intro l' s' hl'
    have hl'' : l' ≤ LB := le_trans hl' hLBn.1
    refine Layer.nodeRows_shp_regrade hc'2 (fun t ↦ by have := haZ0 t; positivity) (fun t _ ↦ ?_)
        (by positivity) h4Λ8
      hRr0 le_rfl
      (nodeTimeRows_sum_requad_neg_mul p.N Z n ht₁τ hc'2 l' s' hl' haZ0 hΛP0 hΛPΛs
        hΛs0.le le_rfl hΛs0.le le_rfl
        hRr0 le_rfl hRr0 le_rfl hRr0 le_rfl hZθ0b hKd (hX 0))
    have := haZ0 t; have := hNl l' hl''
    gcongr
  have hT8 : ∀ (l' : ℕ) (s' : Fin 2), l' ≤ (Def46r.FtO_torqueCurv B R p.N Z n).L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_torqueCurv B R p.N Z n).g l' s') i mt
      (fun j m t ↦ (2 * (3 * c' ^ 6 * ((Cc * Cc) * (3 * c' ^ 6 *
          (aZ t * ((p.N * LB) * (p.gauge Cg ^ 2 * (K.P / Λs) ^ 1))))))) * Λ8 ^ m *
            (Layer.rowG c' j * Rr ^ j)) := by
    intro l' s' hl'
    have hl'' : l' ≤ LB := le_trans hl' hLBn.1
    refine Layer.nodeRows_shp_regrade hc'2 (fun t ↦ by have := haZ0 t; positivity) (fun t _ ↦ ?_)
        (by positivity) h4Λ8
      hRr0 le_rfl
      (nodeTimeRows_sum_requad_neg_mul p.N Z n ht₁τ hc'2 l' s' hl' haZ0 hΛP0 hΛPΛs hΛP0
        hΛPΛs hΛs0.le le_rfl
        hRr0 le_rfl hRr0 le_rfl hRr0 le_rfl hZθ0b hkC hXn)
    have := haZ0 t; have := hNl l' hl''
    gcongr
  have hT1 := fun l' s' (hl' : l' ≤ (Def46r.FtO_transport B R p.N Z n).L) ↦
    Layer.nodeRows_shp_regrade hc'2 (fun t ↦ by have := haZω0 t; positivity) (fun t _ ↦ le_rfl)
      (by positivity) h2Λ8 hRr0 le_rfl
      (nodeRowsFt_O_ring_auxO1 R p.N Z n ht₁τ hc'2 l' s' (hl'.trans (max_le le_rfl le_rfl)) haZω0
        hgain2 hΛP0 hΛPΛs hΛs0.le le_rfl hRr0 le_rfl hRr0 le_rfl hZωu1 hU2g)
  have hT3 := fun l' s' (hl' : l' ≤ (Def46r.FtO_Hline B R p.N Z n).L) ↦
    Layer.nodeRows_shp_regrade hc'2 (fun t ↦ by have := haZω0 t; positivity) (fun t _ ↦ le_rfl)
      (by positivity) h2Λ8 hRr0 le_rfl
      (nodeRowsFt_O_ring_auxO3 R p.N Z n ht₁τ hc'2 l' s' (fun t ↦ by have := haZω0 t; positivity)
        hCc2_0 hCc2_0 hΛs0.le le_rfl hΛP0 hΛPΛs hRr0 le_rfl hRr0 le_rfl
        (fun m s'' ↦ hVfr1 m l' s'' (hl'.trans (max_le (max_le le_rfl le_rfl) le_rfl))) hHd
        (Layer.nodeRows_sum_aux_neg ht₁τ hOc))
  have hT4 := fun l' s' (hl' : l' ≤ (Def46r.FtO_advTaylor B R p.N Z n).L) ↦
    have hl'' : l' ≤ (Z n).om.L := hl'.trans (max_le (max_le (max_le le_rfl le_rfl) le_rfl)
      (max_le (max_le le_rfl le_rfl) le_rfl))
    Layer.nodeRows_shp_regrade hc'2 (fun t ↦ by have := haZω0 t; positivity) (fun t _ ↦ le_rfl)
      (by positivity) h2Λ8 hRr0 le_rfl
      (nodeRowsFt_O_ring_auxO4 R p.N Z n ht₁τ hc'2 l' s' (fun t ↦ by have := haZω0 t; positivity)
        (fun t ↦ by have := haZω0 t; positivity) hCc2_0 hCc2_0 hCc2_0 hΛs0.le le_rfl hΛs0.le
        le_rfl hΛP0 hΛPΛs hG2_0 hG2Λs hRr0 le_rfl hRr0 le_rfl hRr0 le_rfl hRr0 le_rfl
        (fun d s'' ↦ hVtot1 d l' s'' hl'') (fun m s'' ↦ hVfr1 m l' s'' hl'') hHd
        (Layer.nodeRows_sum_aux_neg ht₁τ hOc) hPOm (Layer.nodeRows_sum_aux_neg ht₁τ hPOR))
  have hT12 := fun l' s' ↦
    Layer.nodeRows_shp_regrade hc'2 (fun t ↦ by have := haZω0 t; positivity) (fun t _ ↦ le_rfl)
      (by positivity) h4Λ8' hRr0 le_rfl
      (nodeRowsFt_O_ring_auxO12 R p.N hNpos.le Z n ht₁τ hc'2 (LB := LB) hLBn.2 hLBs.2.1 hLBs.2.2.2
        (fun t ↦ by have := haZω0 t; positivity) (fun t ↦ by have := haZω0 t; positivity)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity) (fun _ ↦ haSω0) haZω0 (fun _ ↦ hGg0)
        hΛs0.le le_rfl hΛs0.le le_rfl hΛP0 hΛPΛs hΛs0.le le_rfl hRr0 hVlead1 hVsub1 hVlead2 hVsub2
        (hSωu1 n le_rfl) hZωu1 hX l' s')
  have hT13 := fun l' s' ↦
    Layer.nodeRows_shp_regrade hc'2 (fun t ↦ by have := haZω0 t; positivity) (fun t _ ↦ le_rfl)
      (by positivity) h4Λ8 hRr0 le_rfl
      (nodeRowsFt_O_ring_auxO13 R p.N Z n ht₁τ hc'2 l' s' (LZ := LB) (LS := LB)
        (LS1 := LB) hLBn.2 hLBs.2.1 hLBs.2.2.2
        haZω0 (fun _ ↦ haSω0) (fun t ↦ by have := haZω0 t; positivity) (fun _ ↦ by positivity) hCc0
        hΛP0 hΛPΛs hΛs0.le le_rfl (by positivity) hk1Λs hRr0 le_rfl hRr0 le_rfl hRr0 le_rfl
        hZωu0 (hSωu0 n le_rfl) (fun l₁ q h ↦ hVtot1 1 l₁ q h) (fun l₁ q h ↦ hVtot2 1 l₁ q h)
        (Layer.nodeRows_sum_aux_neg ht₁τ hinvR))
  have hT14 : ∀ (l' : ℕ) (s' : Fin 2), l' ≤ (Def46r.FtO_bilinear B R p.N Z n).L →
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtO_bilinear B R p.N Z n).g l' s') i mt
      (fun j m t ↦
        (3 * c' ^ 6 *
          (Cc * ((2 * ((LB : ℝ) + 1) * ((LB : ℝ) + 1) * (3 * c' ^ 6 * (aZ t * (aSθ + aSθ)))) *
          (2 * Λs + 3 * c' ^ 6 * p.N * ((LB : ℝ) + ((LB : ℝ) + LB)) * p.gauge Cg)))) * Λ8 ^ m *
            (Layer.rowG c' j * Rr ^ j)) := by
    intro l' s' hl'
    have hl3 : (l' : ℝ) ≤ (LB : ℝ) + ((LB : ℝ) + LB) := by
      have h1 : l' ≤ (Z n).th.L + max (sumTo Z (n - 1)).th.L (sumTo Z n).th.L := hl'
      have h2 : l' ≤ LB + (LB + LB) :=
        h1.trans (Nat.add_le_add hLBn.1 ((max_le hLBs.2.2.1 hLBs.1).trans (Nat.le_add_right _ _)))
      exact_mod_cast h2
    refine Layer.nodeRows_shp_regrade hc'2 (fun t ↦ by have := haZ0 t; positivity) (fun t _ ↦ ?_)
        (by positivity) h8Λ8
      hRr0 le_rfl
      (nodeRowsFt_O_ring_auxO14 R p.N hNpos.le Z n ht₁τ hc'2 l' s' (LZ := LB)
        (LS := LB) hLBn.1 hLBs.1 hLBs.2.2.1
        haZ0 (fun _ ↦ haSθ0) (fun _ ↦ haSθ0) hGg0 hCc0 hΛP0 hΛPΛs hΛs0.le le_rfl
          (by positivity) hk1Λs
        hRr0 le_rfl hRr0 le_rfl hRr0 le_rfl hZθ1b (hSθ1 n le_rfl) (hSθ1 (n - 1) (by omega))
          (hX 0) (Layer.nodeRows_sum_aux_neg ht₁τ hinvR3))
    have := haZ0 t
    gcongr
  obtain ⟨cT, hcTdef⟩ : ∃ cT : ℝ, cT = c ^ k₀ := ⟨_, rfl⟩
  obtain ⟨LT, hLTdef⟩ : ∃ LT : ℝ, LT = Real.log p.N ^ (c ^ k₀) := ⟨_, rfl⟩
  have hLT1 : 1 ≤ LT := by rw [hLTdef]; exact Real.one_le_rpow hlog (by positivity)
  have hLT0 : 0 ≤ LT := zero_le_one.trans hLT1
  have hcT1 : 1 ≤ cT := by rw [hcTdef]; exact one_le_pow₀ hc1
  have hcT0 : 0 ≤ cT := zero_le_one.trans hcT1
  have hc'T : c' ≤ cT := by rw [hc', hcTdef]; exact pow_le_pow_right₀ hc1 (by omega)
  have hRrT : Rr ≤ cT * (L + bbar * B.sigma κ) := by
    rw [hRr, hc', hcTdef, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 (by omega)) hΘ0
  have h8 : (8 : ℝ) ≤ c ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hc2 3)
  have hΛ8T : Λ8 ≤ cT * LT * Layer.lamPow p 1 := by
    rw [hΛ8, hΛs, hCc, hΛP, hc', hcTdef, hLTdef]
    have e :
        8 * (c ^ kk * (c ^ kk * Real.log p.N ^ (c ^ kk)) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1))
        = (8 * (c ^ kk * c ^ kk * c)) * Real.log p.N ^ (c ^ kk + c) * Layer.lamPow p 1 := by
      rw [Real.rpow_add hlog0]; ring
    rw [e]
    have h1 : 8 * (c ^ kk * c ^ kk * c) ≤ c ^ k₀ :=
      ((mul_le_mul_of_nonneg_right h8 (by positivity)).trans_eq (by ring)).trans
        (pow_le_pow_right₀ hc1 (by omega : 2 * kk + 4 ≤ k₀))
    have h2 : Real.log p.N ^ (c ^ kk + c) ≤ Real.log p.N ^ (c ^ k₀) := hpowlog _ _ (by
      have h3 : c ^ kk * c ≤ c ^ k₀ := by rw [← pow_succ]; exact pow_le_pow_right₀ hc1 (by omega)
      linarith [le_self_pow₀ hc1 (by omega : kk ≠ 0),
        mul_le_mul_of_nonneg_right hc2 (pow_nonneg hc0 kk)])
    exact mul_le_mul (mul_le_mul h1 h2 (Real.rpow_nonneg hlog0.le _) (by positivity)) le_rfl hlam0
        (by positivity)
  have hsqrtG : Real.sqrt (p.gauge Cg) ≤ p.gauge Cg := Real.sqrt_le_self_iff.2 (Or.inr hGg1)
  have hνNG : |B.nu κ p.N| ≤ p.N * Cc := by
    rw [abs_of_nonneg hν0]
    change p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * Cc
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hG.kappa.1.le hG.Aflat.1).trans hG.kappa.2.1
    exact ((Real.sqrt_le_sqrt h1).trans hsqrtG).trans hGCc
  have hlam1' : Layer.lamPow p 1 = p.N ^ (2 * p.β) := by unfold Layer.lamPow; simp
  have hΛPA : ΛP = A * p.N ^ (2 * p.β) := by rw [hΛP, hA', hlam1']
  have hΛPle : ΛP ≤ Cc * p.N ^ (2 * p.β) := by
    rw [hΛPA]; exact mul_le_mul_of_nonneg_right hACc (by positivity)
  have hNpw : ∀ a b : ℝ, p.N ^ a * p.N ^ b = p.N ^ (a + b) :=
    fun a b ↦ (Real.rpow_add hNpos a b).symm
  have hNle : ∀ a b : ℝ, a ≤ b → p.N ^ a ≤ p.N ^ b :=
    fun a b h ↦ Real.rpow_le_rpow_of_exponent_le hN1 h
  have hΛPinv : ΛP⁻¹ ≤ p.N ^ (-(2 * p.β)) := by
    have h : p.N ^ (2 * p.β) ≤ ΛP := by rw [← hlam1']; exact hΛP1
    rw [Real.rpow_neg hNpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _) h
  have hΛP0' : 0 < ΛP := lt_of_lt_of_le zero_lt_one hΛPone
  have hdivΛs : ∀ X, X ≤ c' * Cc → X / Λs ≤ ΛP⁻¹ := fun X h ↦ by
    rw [div_le_iff₀ hΛs0, hΛs]; exact h.trans_eq (by field_simp)
  have hrG2 : G2 / Λs ≤ ΛP⁻¹ := hdivΛs _ (by rw [hG2]; exact mul_le_mul hck2 hPCc hP0 hc'0)
  have hrk1 : c ^ k1 / Λs ≤ ΛP⁻¹ := hdivΛs _ (hck1.trans (le_mul_of_one_le_right hc'0 hCc1))
  have hrP : K.P / Λs ≤ ΛP⁻¹ := hdivΛs _ (hPCc.trans (le_mul_of_one_le_left hCc0 hc'1))
  have hG2le : p.gauge Cg ^ 2 ≤ Cc := by
    linarith only [pow_le_pow_right₀ hGg1 (by norm_num : 2 ≤ 3), pow_nonneg hGg0 3, hG3Cc]
  have haSθ' : aSθ = (n : ℝ) * (A * (32 * p.N ^ (-1 + p.β))) := by
    rw [haSθ, hA']; unfold Layer.LayerParams.thetaPark; ring
  have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htn : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hLB1 : (1 : ℝ) ≤ (LB : ℝ) + 1 := le_add_of_nonneg_left hLBr
  have hq9 : p.N ^ (-1 + p.β) * p.N = p.N ^ p.β := by
    rw [← Real.rpow_add_one hNpos.ne']; ring_nf
  have haSωle : aSω ≤ 64 * 2 ^ n * n * (Cc * Cc) * p.N ^ p.β := by
    rw [haSω, haSθ', pow_succ, ← hq9]
    calc |B.nu κ p.N| * (2 ^ n * 2) * ((n : ℝ) * (A * (32 * p.N ^ (-1 + p.β))))
        ≤ p.N * Cc * (2 ^ n * 2) * ((n : ℝ) * (Cc * (32 * p.N ^ (-1 + p.β)))) := by gcongr
      _ = _ := by ring
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = 12800 * c' ^ 18 * ((LB : ℝ) + 1) ^ 3 * 4 ^ n * n * Cc ^ 7 :=
    ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by rw [hJ]; positivity
  have hβle : p.β ≤ 1 / 80 := p.β_le
  have hβ0 : 0 < p.β := p.β_pos
  obtain ⟨Nt, hNt⟩ : ∃ Nt : ℝ, Nt = p.N ^ (1 - 2 * p.β) := ⟨_, rfl⟩
  have hNt1 : 1 ≤ Nt := by rw [hNt]; exact Real.one_le_rpow hN1 (by linarith only [hβle])
  have hq1 : p.N⁻¹ * p.N = 1 := inv_mul_cancel₀ hNpos.ne'
  have hq2 : p.N ^ (2 * p.β) ≤ Nt := by rw [hNt]; exact hNle _ _ (by linarith only [hβle])
  have hq3 : p.N ^ p.β ≤ Nt := by rw [hNt]; exact hNle _ _ (by linarith only [hβle, hβ0])
  have hq4 : p.N ^ p.β * p.N ^ (2 * p.β) ≤ Nt := by
    rw [hNpw, hNt]; exact hNle _ _ (by linarith only [hβle, hβ0])
  have hq5 : p.N ^ (-(2 * p.β)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [hβ0])
  have hq6 : ΛP⁻¹ * p.N ≤ Nt := (mul_le_mul_of_nonneg_right hΛPinv hNpos.le).trans_eq (by
    rw [← Real.rpow_add_one hNpos.ne', hNt]; ring_nf)
  have hq7 : ΛP⁻¹ ≤ 1 := hΛPinv.trans hq5
  have hq8 : p.N ^ (2 * p.β) ≤ p.N := by linarith
  have hΛPΛ : ΛP⁻¹ * ΛP = 1 := inv_mul_cancel₀ hΛP0'.ne'
  have hΛPCcN : ΛP ≤ Cc * p.N := hΛPle.trans (mul_le_mul_of_nonneg_left hq8 hCc0)
  have hc'6 : 0 ≤ c' ^ 6 := pow_nonneg hc'0 6
  have bBr : ΛP + 3 * c' ^ 6 * p.N * LB * p.gauge Cg ≤
      4 * c' ^ 6 * ((LB : ℝ) + 1) * Cc * p.N := by
    have h2 : 3 * c' ^ 6 * p.N * LB * p.gauge Cg ≤ 3 * c' ^ 6 * p.N * LB * Cc := by gcongr
    have h3 := le_mul_of_one_le_left (mul_nonneg hCc0 hNpos.le)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 6) hc'1) hLB1)
    linarith [mul_nonneg (mul_nonneg hc'6 hCc0) hNpos.le]
  have hS2 : aSθ + aSθ ≤ 64 * n * Cc * p.N ^ (-1 + p.β) := by
    have := mul_le_mul_of_nonneg_left hACc (by positivity : (0 : ℝ) ≤ n * p.N ^ (-1 + p.β))
    rw [haSθ']; linarith
  have hbr : 2 * Λs + 3 * c' ^ 6 * p.N * ((LB : ℝ) + ((LB : ℝ) + LB)) * p.gauge Cg ≤
      11 * c' ^ 6 * ((LB : ℝ) + 1) * (Cc * Cc) * p.N := by
    have hCCN : 0 ≤ Cc * Cc * p.N := by positivity
    have h1 : Λs ≤ c' * Cc * (Cc * p.N) := by
      rw [hΛs]; exact mul_le_mul_of_nonneg_left hΛPCcN (by positivity)
    have h2 : 3 * c' ^ 6 * p.N * ((LB : ℝ) + ((LB : ℝ) + LB)) * p.gauge Cg ≤
        3 * c' ^ 6 * p.N * (3 * ((LB : ℝ) + 1)) * (Cc * Cc) := by
      gcongr
      · linarith only [hLBr]
      · exact hGCc.trans (le_mul_of_one_le_left hCc0 hCc1)
    linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hc'1 (by norm_num : 6 ≠ 0)) hCCN,
      mul_nonneg (mul_nonneg hc'6 hCCN) hLBr]
  -- the sum of the term constants is at most `12 J E Nt` (`nodeRowsFt_O_ring_aux_abs`)
  have hF : ∀ (l' : ℕ) (s' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Def46r.FtOTrig B R p.N Z n).g l' s') i mt
        (fun j m t ↦ (12 * J) * (envScale p R n t * Nt) * Λ8 ^ m * (Layer.rowG c' j * Rr ^ j)) := by
    intro l' s'
    have s1 := Layer.nodeRows_presAdd_bands ht₁τ _ _ s' (fun l _ ↦ hT12 l s') fun l _ ↦ hT13 l s'
    have s2 := Layer.nodeRows_presAdd_bands ht₁τ _ _ s' (fun l _ ↦ s1 l) (hT3 · s')
    have s3 := Layer.nodeRows_presAdd_bands ht₁τ _ _ s' (fun l _ ↦ s2 l) (hT4 · s')
    have s4 := Layer.nodeRows_presAdd_bands ht₁τ _ _ s' (fun l _ ↦ s3 l) (hT1 · s')
    have s5 := Layer.nodeRows_presAdd_bands ht₁τ _ _ s' (fun l _ ↦ s4 l) (hT5 · s')
    have s6 := Layer.nodeRows_presAdd_bands ht₁τ _ _ s' (fun l _ ↦ s5 l) (hT7 · s')
    have s7 := Layer.nodeRows_presAdd_bands ht₁τ _ _ s' (fun l _ ↦ s6 l) (hT8 · s')
    have s8 := Layer.nodeRows_presAdd_bands ht₁τ _ _ s' (fun l _ ↦ s7 l) (hT9 · s')
    have s9 := Layer.nodeRows_presAdd_bands ht₁τ _ _ s' (fun l _ ↦ s8 l) (hT10 · s')
    have s10 := Layer.nodeRows_presAdd_bands ht₁τ _ _ s' (fun l _ ↦ s9 l) (hT11 · s')
    have s11 := Layer.nodeRows_presAdd_bands ht₁τ _ _ s' (fun l _ ↦ s10 l) (hT14 · s')
    unfold Def46r.FtOTrig
    refine Layer.nodeRows_mono (s11 l') le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    have hE0 : 0 ≤ envScale p R n t := henv0 n t ht
    have haZt : aZ t = A * envScale p R n t := by rw [haZeq t ht, hA']
    have bZω : aZω t ≤ p.N * Cc * 2 ^ n * (Cc * envScale p R n t) := by
      rw [haZω]; simp only; rw [haZt]; gcongr
    have bZ : aZ t ≤ Cc * envScale p R n t := by
      rw [haZt]; exact mul_le_mul_of_nonneg_right hACc hE0
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (nodeRowsFt_O_ring_aux_abs hc'1 hCc1 hNpos hE0 hNt1 (Real.rpow_nonneg hNpos.le _)
        (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _) hΛP0' hΛs0 hG2_0 hP0 hGg0
        (haZ0 t) (haZω0 t) haSθ0 haSω0 hnr hJ hq1 hq2 hq3 hq4 hq6 hq7 hq9 hΛPΛ hrG2 hrk1 hrP bZω bZ
        haSωle hΛPle bBr hGCc hG2le hS2 hbr) (pow_nonneg hΛ80 m))
      (mul_nonneg (hrow' j) (pow_nonneg hRr0 j)))
    ring
  have hFom : ∀ (s' : Fin 2), Layer.NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev n).om.g l s') i
      mt _ := fun s' ↦
    Layer.nodeRows_trigToOm ht₁τ (Def46r.FtOTrig B R p.N Z n) l s' (hF l 0) (hF l 1)
  have h4n : (2 : ℝ) ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
  have hLBR : (LB : ℝ) = 2 ^ (n + 1) := by rw [hLB]; push_cast; ring
  have hLB4 : (LB : ℝ) + 1 ≤ 4 * 2 ^ n := by rw [hLBR, pow_succ]; linarith only [htn]
  have hn2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hCc7 : Cc ^ 7 = c' ^ 7 * Real.log p.N ^ (7 * c') := by
    rw [hCc, mul_pow, ← Real.rpow_natCast (Real.log p.N ^ c') 7, ← Real.rpow_mul hlog0.le]
    push_cast; ring_nf
  have h7c : 7 * c' ≤ c ^ k₀ :=
    calc 7 * c' ≤ c ^ 3 * c ^ kk := by
          rw [hc']; exact mul_le_mul_of_nonneg_right (by linarith only [h8]) (by positivity)
      _ = c ^ (kk + 3) := by ring
      _ ≤ c ^ k₀ := pow_le_pow_right₀ hc1 (by omega)
  have hlog7 : Real.log p.N ^ (7 * c') ≤ LT := by rw [hLTdef]; exact hpowlog _ _ h7c
  have hcpart : 12 * (12800 * c' ^ 18 * ((LB : ℝ) + 1) ^ 3 * 4 ^ n * n) * c' ^ 7 ≤ cT := by
    calc 12 * (12800 * c' ^ 18 * ((LB : ℝ) + 1) ^ 3 * 4 ^ n * n) * c' ^ 7
        ≤ 12 * (12800 * c' ^ 18 * (4 * 2 ^ n) ^ 3 * 4 ^ n * 2 ^ n) * c' ^ 7 := by gcongr
      _ = 9830400 * (c ^ kk) ^ 25 * ((2 : ℝ) ^ n) ^ 6 := by rw [hc', ← h4n]; ring
      _ ≤ 2 ^ 24 * (c ^ kk) ^ 25 * ((2 : ℝ) ^ n) ^ 6 := by gcongr; norm_num
      _ ≤ c ^ 24 * (c ^ kk) ^ 25 * (c ^ n) ^ 6 := by gcongr
      _ = c ^ (24 + 25 * kk + 6 * n) := by ring
      _ ≤ c ^ k₀ := pow_le_pow_right₀ hc1 (by omega)
      _ = cT := hcTdef.symm
  have h12J : 12 * J ≤ cT * LT := by
    have e : 12 * J = (12 * (12800 * c' ^ 18 * ((LB : ℝ) + 1) ^ 3 * 4 ^ n * n) * c' ^ 7) *
        Real.log p.N ^ (7 * c') := by
      rw [hJ, hCc7]; ring
    rw [e]
    exact mul_le_mul hcpart hlog7 (Real.rpow_nonneg hlog0.le _) hcT0
  have henvS : ∀ t, envScale p R (n + 1) t = envScale p R n t * p.N ^ (-p.β) := by
    intro t; unfold envScale
    rw [show (-(p.β * (((n + 1 : ℕ) : ℝ) - 1))) = -(p.β * ((n : ℝ) - 1)) +
        (-p.β) by push_cast; ring,
      Real.rpow_add hNpos]
    ring
  have hW0 : ∀ t ∈ Icc t₁ B.τ, 0 ≤ |B.nu κ p.N * l| + p.N := fun _ _ ↦ by positivity
  have hNW : p.N ≤ |B.nu κ p.N * l| + p.N := le_add_of_nonneg_left (abs_nonneg _)
  have hNt' : Nt = p.N * p.N ^ (-(2 * p.β)) := by
    rw [hNt, mul_comm p.N, ← Real.rpow_add_one hNpos.ne']; ring_nf
  have hb2 : p.N ^ (-(2 * p.β)) ≤ p.N ^ (-p.β) := hNle _ _ (by linarith only [hβ0])
  have hfin2 : ∀ t ∈ Icc t₁ B.τ, (12 * J) * (envScale p R n t * Nt) ≤
      (|B.nu κ p.N * l| + p.N) * (cT * LT * (envScale p R n t * p.N ^ (-(2 * p.β)))) := by
    intro t ht
    have hE0 := henv0 n t ht
    rw [hNt']
    calc _ = p.N * ((12 * J) * (envScale p R n t * p.N ^ (-(2 * p.β)))) := by ring
      _ ≤ _ := mul_le_mul hNW (mul_le_mul_of_nonneg_right h12J (by positivity)) (by positivity)
          (hW0 t ht)
  have hfin1 : ∀ t ∈ Icc t₁ B.τ, (12 * J) * (envScale p R n t * Nt) ≤
      (|B.nu κ p.N * l| + p.N) * (cT * LT * envScale p R (n + 1) t) := by
    intro t ht
    have hE0 := henv0 n t ht
    refine (hfin2 t ht).trans ?_
    rw [henvS]
    exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 hE0) (by positivity))
      (hW0 t ht)
  subst hcTdef hLTdef
  exact ⟨Layer.nodeRowsFt_all_aux_shape hc'1 hc'T hW0 (henv0 (n + 1)) hLT0 hlam0 hΘ0 hΛ80 hΛ8T
      hRr0 hRrT hfin1 (hFom q),
    Layer.nodeRowsFt_all_aux_shape hc'1 hc'T hW0 (fun t ht ↦ by have := henv0 n t ht; positivity)
      hLT0 hlam0 hΘ0 hΛ80 hΛ8T hRr0 hRrT hfin2
      (Layer.nodeRows_mono (hFom q) le_rfl (Nat.min_le_left mt 1) fun _ _ _ _ _ _ ↦ le_rfl)⟩

/-- Node rows of both parts of the force of piece `n` together, with the bounds of
`nodeRowsFt_G_ring` and `nodeRowsFt_O_ring`. -/
theorem nodeRowsFt_all_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (c : ℝ), c₀ ≤ c → c * Real.log p.N ^ c * Layer.lamPow p 1 ≤ p.N →
      ∀ (n : ℕ), 1 ≤ n → n < p.M →
      ∀ (mt : ℕ), mt ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2) →
      (∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').th.g l q) i (mt + 2 * p.M + 2)
            (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').om.g l q) i (mt + 2 * p.M + 2)
            (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
                (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)))) →
      ∀ (l : ℕ) (q : Fin 2),
        (Layer.NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev n).th.g l q) i mt
            (fun j m t ↦ (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * envScale p R (n + 1) t) *
              (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * Layer.lamPow p 1) ^ m *
              (Layer.rowG (c ^ k₀) j * (c ^ k₀ * (L + bbar * B.sigma κ)) ^ j)) ∧
          Layer.NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev n).om.g l q) i mt
            (fun j m t ↦ (|B.nu κ p.N * l| + p.N) *
              ((c ^ k₀ * Real.log p.N ^ (c ^ k₀) * envScale p R (n + 1) t) *
              (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * Layer.lamPow p 1) ^ m *
                (Layer.rowG (c ^ k₀) j * (c ^ k₀ * (L + bbar * B.sigma κ)) ^ j)))) ∧
        (Layer.NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev n).th.g l q) i (min mt 1)
            (fun j m t ↦
              (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * (envScale p R n t * p.N ^ (-(2 * p.β)))) *
              (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * Layer.lamPow p 1) ^ m *
              (Layer.rowG (c ^ k₀) j * (c ^ k₀ * (L + bbar * B.sigma κ)) ^ j)) ∧
          Layer.NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev n).om.g l q) i (min mt 1)
            (fun j m t ↦ (|B.nu κ p.N * l| + p.N) *
              ((c ^ k₀ * Real.log p.N ^ (c ^ k₀) * (envScale p R n t * p.N ^ (-(2 * p.β)))) *
              (c ^ k₀ * Real.log p.N ^ (c ^ k₀) * Layer.lamPow p 1) ^ m *
                (Layer.rowG (c ^ k₀) j * (c ^ k₀ * (L + bbar * B.sigma κ)) ^ j)))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨k₁, hk₁, c₁, hc₁, N₁, hG⟩ := nodeRowsFt_G_ring g Pr β Cg
  obtain ⟨k₂, _, c₂, _, N₂, hO⟩ := nodeRowsFt_O_ring g Pr β Cg
  refine ⟨max k₁ k₂, hk₁.trans (le_max_left _ _), max c₁ c₂,
      hc₁.trans (le_max_left _ _), max N₁ N₂, ?_⟩
  intro p hpβ hpN κ B R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hc hΛN n hn
      hnM mt hmt hIH l q
  have hc1c : c₁ ≤ c := (le_max_left _ _).trans hc
  have hc2c : c₂ ≤ c := (le_max_right _ _).trans hc
  have hN1 : N₁ ≤ p.N := (le_max_left _ _).trans hpN
  have hN2 : N₂ ≤ p.N := (le_max_right _ _).trans hpN
  obtain ⟨hG1, hG2⟩ := hG p hpβ hN1 R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hc1c hΛN n hn
      hnM mt hmt hIH l q
  obtain ⟨hO1, hO2⟩ := hO p hpβ hN2 R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hc2c hΛN n hn
      hnM mt hmt hIH l q
  have hgauge := hRH.gauge
  have hc1 : 1 ≤ c := by linarith [le_trans hc₁ hc1c]
  have hNp : 0 < Nprev := zero_lt_one.trans_le hgauge.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hgauge.one_le_log_N
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hL0 : 0 ≤ L := hP0.trans hPL
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hlam0 : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have henv0 : ∀ k'' t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R k'' t := by
    intro k'' t ht
    unfold envScale
    have := (hA t (hera ht)).1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    have : 0 ≤ p.N ^ (-(p.β * ((k'' : ℝ) - 1))) := Real.rpow_nonneg hNpos.le _
    positivity
  have hNβ0 : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hν0 : ∀ l', 0 ≤ |B.nu κ p.N * l'| + p.N := fun l' ↦ by positivity
  have dom : ∀ (k' : ℕ), k' ≤ max k₁ k₂ → ∀ (W E : ℝ) (j m : ℕ), 0 ≤ W → 0 ≤ E →
      W * ((c ^ k' * Real.log p.N ^ (c ^ k') * E) *
        (c ^ k' * Real.log p.N ^ (c ^ k') * Layer.lamPow p 1) ^ m *
        (Layer.rowG (c ^ k') j * (c ^ k' * (L + bbar * B.sigma κ)) ^ j)) ≤
      W * ((c ^ max k₁ k₂ * Real.log p.N ^ (c ^ max k₁ k₂) * E) *
        (c ^ max k₁ k₂ * Real.log p.N ^ (c ^ max k₁ k₂) * Layer.lamPow p 1) ^ m *
        (Layer.rowG (c ^ max k₁ k₂) j * (c ^ max k₁ k₂ * (L + bbar * B.sigma κ)) ^ j)) := by
    intro k' hk' W E j m hW hE
    have hck : c ^ k' ≤ c ^ max k₁ k₂ := pow_le_pow_right₀ hc1 hk'
    have hcL : c ^ k' * Real.log p.N ^ (c ^ k') ≤
        c ^ max k₁ k₂ * Real.log p.N ^ (c ^ max k₁ k₂) :=
      mul_le_mul hck (Real.rpow_le_rpow_of_exponent_le hlog hck) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (nodeRowsFt_O_ring_aux_dom j m (by positivity)
      (mul_le_mul_of_nonneg_right hcL hE) (by positivity) (mul_le_mul_of_nonneg_right hcL hlam0)
      (by positivity) (mul_le_mul_of_nonneg_right hck hΘ0) (one_le_pow₀ hc1) hck) hW
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine Layer.nodeRows_mono hG1 le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    have := dom k₁ (le_max_left _ _) 1 (envScale p R (n + 1) t) j m zero_le_one (henv0 _ t ht)
    simpa only [one_mul] using this
  · refine Layer.nodeRows_mono hO1 le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    exact dom k₂ (le_max_right _ _) _ (envScale p R (n + 1) t) j m (hν0 l) (henv0 _ t ht)
  · refine Layer.nodeRows_mono hG2 le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    have := dom k₁ (le_max_left _ _) 1 (envScale p R n t * p.N ^ (-(2 * p.β))) j m zero_le_one
      (mul_nonneg (henv0 _ t ht) hNβ0)
    simpa only [one_mul] using this
  · refine Layer.nodeRows_mono hO2 le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    exact dom k₂ (le_max_right _ _) _ (envScale p R n t * p.N ^ (-(2 * p.β))) j m (hν0 l)
        (mul_nonneg (henv0 _ t ht) hNβ0)

end Layer
end Ring
end EulerBlowup
