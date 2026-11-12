/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.TimeRates.Force.Leak.VelocityErrorRows
import EulerBlowup.Layer.Recipe.NodeColumn.Skeleton
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.NodePieces

public import EulerBlowup.Layer.TimeRates.NodeColumnB.Jets

/-!
# Node rows of the pieces and the closed form

Helpers for `timeRows_nodeColumn_ring`. The swirl and vorticity envelopes of each piece and of
their partial sums have node time rows of order 1
(`timeRows_nodeColumn_ring_s_unq_1_aux_pieceNodeRows`,
`timeRows_nodeColumn_ring_s_unq_1_aux_sumToNodeRows`), and past a threshold in `N` the
perpendicular velocity parts at the node are bounded
(`timeRows_nodeColumn_ring_s_unq_1_aux_F12final`). The Duhamel and source contributions combine
into the closed form of the node column bound (`timeRows_nodeColumn_ring_s_unq_4_aux_closedForm`).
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

open PDE
variable {g : RingGeom}

/-- Node time rows give smoothness and time-derivative bounds for the value at the node. -/
private theorem timeRows_nodeColumn_ring_s_unq_1_aux_jet0 {a b : ℝ} (hab : a < b) (g : ℝ → R2 → ℝ)
    (jm mt : ℕ) (A : ℕ → ℕ → ℝ → ℝ)
    (h : Layer.NodeTimeRows (Icc a b) g jm mt A) :
    ContDiffOn ℝ ∞ (fun s ↦ g s 0) (Icc a b) ∧
    ∀ j' ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j' (fun s ↦ g s 0) (Icc a b) t| ≤ A j' 0 t := by
  obtain ⟨⟨ρ, hρ, hsm⟩, hrows⟩ := h
  have hV : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) ρ := Metric.mem_ball_self hρ
  refine ⟨?_, fun j' hj' t ht ↦ hrows [] (by simp) j' hj' t ht⟩
  have e0 : (fun s ↦ g s 0) = fun s ↦ Analysis.mixedPartial 0 0 (g s) 0 := by funext s; rfl
  rw [e0]; exact (contDiffOn_iteratedPartialDeriv_jets g a b hab _ hV h0 hsm []).2 0 0

/-- The phase gradient at the node is smooth in time with derivatives at most `C (log N) ^ C L ^ a`.
-/
theorem timeRows_nodeColumn_ring_s_unq_1_aux_dXnode (g : RingGeom) (β Cg : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (m : Fin 2), ContDiffOn ℝ ∞ (fun s ↦ pd m (R.X s) 0) (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ pd m (R.X s) 0) (Icc t₁ B.τ) t| ≤
              C * Real.log p.N ^ C * L ^ a := by
  classical
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ0⟩
  obtain ⟨c, hc2, Nd, hD⟩ := nodeRows_dX_recipe_split_ring g β Cg
  obtain ⟨mβ, hmβ⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by linarith
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x =
      c ^ ((mβ + 3) ^ 2) * 2 ^ (mβ + 1) * ((max Cg 0 + 1) * ((mβ : ℝ) + 2)) := ⟨_, rfl⟩
  have hC1a : (1 : ℝ) ≤ c ^ ((mβ + 3) ^ 2) * 2 ^ (mβ + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (one_le_pow₀ (by norm_num))
  have hC1b : (1 : ℝ) ≤ (max Cg 0 + 1) * ((mβ : ℝ) + 2) :=
    one_le_mul_of_one_le_of_one_le (by linarith [le_max_right Cg 0])
      (by linarith [(Nat.cast_nonneg mβ : (0 : ℝ) ≤ mβ)])
  have hC1 : 1 ≤ C := by rw [hC]; exact one_le_mul_of_one_le_of_one_le hC1a hC1b
  refine ⟨C, hC1, max Nd (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hi _ t₁ bbar ht₁ ht₁τ hamp m
  have hNd : Nd ≤ p.N := (le_max_left _ _).trans hpN
  have hNe : Real.exp 1 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := p.N_pos
  have hlg : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hm0 : p.m0 = mβ := by rw [(Layer.layerParams_orders p).1, hpβ, hmβ]
  have hG := hH.gauge
  have hP1 : 1 ≤ K.P := K.P_one
  have hΓ1 : 1 ≤ p.gauge Cg := hP1.trans hG.P
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ (max Cg 0) :=
    Real.rpow_le_rpow_of_exponent_le hlg (le_max_left _ _)
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁in : B.tIn ≤ t₁ := by have := inv_pos.2 hNp; linarith
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge_ring g Cg p R K Nprev hH
  have hMX1 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hΓ1
  obtain ⟨-, -, -, -, hX⟩ :=
    hD p hpβ hNd R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp (p.gauge Cg ^ 2) hMX hMX1
  obtain ⟨hCd, hrows⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_jet0 ht₁τ _ _ _ _ (hX 0 m)
  refine ⟨hCd, fun a ha t ht ↦ (hrows a ha t ht).trans ?_⟩
  have hξ : ‖R.xiN t‖ ≤ p.gauge Cg := by
    have h1 := (hH.stretch t ⟨ht₁in.trans ht.1, ht.2⟩).2
    have h2 : 6.5 / p.psi0 ≤ p.gammaStar := by
      unfold Layer.LayerParams.gammaStar; exact div_le_div_of_nonneg_right
          (by norm_num) hG.psi0_pos.le
    exact h1.trans (h2.trans hG.gammaStar)
  have hrow : Layer.rowG c a ≤ c ^ ((mβ + 3) ^ 2) := by
    unfold Layer.rowG; exact pow_le_pow_right₀ hc1 (by nlinarith [show a ≤ mβ + 1 by omega])
  have hLP : L + K.P ^ 2 ≤ (2 * p.gauge Cg) * L := by
    have h1 : K.P ^ 2 ≤ L * p.gauge Cg := by
      rw [sq]; exact mul_le_mul hPL hG.P (by linarith) (by linarith)
    nlinarith
  have hLPa : (L + K.P ^ 2) ^ a ≤ (2 * p.gauge Cg) ^ (mβ + 1) * L ^ a := by
    calc (L + K.P ^ 2) ^ a ≤ ((2 * p.gauge Cg) * L) ^ a := pow_le_pow_left₀ (by positivity) hLP a
      _ = (2 * p.gauge Cg) ^ a * L ^ a := mul_pow _ _ _
      _ ≤ (2 * p.gauge Cg) ^ (mβ + 1) * L ^ a :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
  have hgpow : p.gauge Cg * (2 * p.gauge Cg) ^ (mβ + 1) ≤
      2 ^ (mβ + 1) * Real.log p.N ^ ((max Cg 0) * ((mβ : ℝ) + 2)) := by
    rw [mul_pow]
    have h1 : p.gauge Cg * p.gauge Cg ^ (mβ + 1) = p.gauge Cg ^ (mβ + 2) := by ring
    have h2 : p.gauge Cg ^ (mβ + 2) ≤ (Real.log p.N ^ (max Cg 0)) ^ (mβ + 2) :=
      pow_le_pow_left₀ (by linarith) hΓG _
    have h3 : (Real.log p.N ^ (max Cg 0)) ^ (mβ + 2) =
        Real.log p.N ^ ((max Cg 0) * ((mβ : ℝ) + 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
    calc p.gauge Cg * (2 ^ (mβ + 1) * p.gauge Cg ^ (mβ + 1)) =
          2 ^ (mβ + 1) * (p.gauge Cg * p.gauge Cg ^ (mβ + 1)) := by ring
      _ ≤ 2 ^ (mβ + 1) * Real.log p.N ^ ((max Cg 0) * ((mβ : ℝ) + 2)) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
  have hlgC : Real.log p.N ^ ((max Cg 0) * ((mβ : ℝ) + 2)) ≤ Real.log p.N ^ C := by
    apply Real.rpow_le_rpow_of_exponent_le hlg
    rw [hC]
    have : (max Cg 0) * ((mβ : ℝ) + 2) ≤ (max Cg 0 + 1) * ((mβ : ℝ) + 2) := by nlinarith
    nlinarith [hC1a]
  have hlg0 : 0 ≤ Real.log p.N ^ C := Real.rpow_nonneg (by linarith) _
  calc ‖R.xiN t‖ * (2 * p.gauge Cg ^ 2 * K.P) ^ 0 * (Layer.rowG c a * (L + K.P ^ 2) ^ a)
      = ‖R.xiN t‖ * (Layer.rowG c a * (L + K.P ^ 2) ^ a) := by rw [pow_zero, mul_one]
    _ ≤ p.gauge Cg * (c ^ ((mβ + 3) ^ 2) * ((2 * p.gauge Cg) ^ (mβ + 1) * L ^ a)) :=
        mul_le_mul hξ (mul_le_mul hrow hLPa (by positivity) (by positivity))
          (by unfold Layer.rowG; positivity) (by linarith)
    _ = c ^ ((mβ + 3) ^ 2) * (p.gauge Cg * (2 * p.gauge Cg) ^ (mβ + 1)) * L ^ a := by ring
    _ ≤ c ^ ((mβ + 3) ^ 2) * (2 ^ (mβ + 1) * Real.log p.N ^ C) * L ^ a := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left
            (hgpow.trans (mul_le_mul_of_nonneg_left hlgC (by positivity))) (by positivity)
    _ = (c ^ ((mβ + 3) ^ 2) * 2 ^ (mβ + 1)) * Real.log p.N ^ C * L ^ a := by ring
    _ ≤ C * Real.log p.N ^ C * L ^ a := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hlg0
        rw [hC]; exact le_mul_of_one_le_right (by positivity) hC1b

/-- Node time rows of order 1 of the sums of the pieces, with the factor `cnt`. -/
private theorem timeRows_nodeColumn_ring_s_unq_1_aux_sumToNodeRows (g : RingGeom)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M → ∀ cnt ≤ j, ∀ (l₁ : ℕ) (q' : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ) ((sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₁ q')
          (i + 1) (1 + 2 * p.M)
          (fun j' m t ↦
            ((cnt : ℝ) * (|B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R 1 t))) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((sumTo (pieceFam Pr p R Nprev j) cnt).th.g l₁ q')
          (i + 1) (1 + 2 * p.M)
          (fun j' m t ↦ ((cnt : ℝ) * (c * Real.log p.N ^ c * envScale p R 1 t)) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ)
          ((sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₁ q') (i + 1) 1
          (fun j' m t ↦
            ((cnt : ℝ) * (|B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R 1 t))) *
            (c * Real.log p.N ^ c) ^ m * (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ)
          ((sumTo (pieceFam Pr p R Nprev j) cnt).th.g l₁ q') (i + 1) 1
          (fun j' m t ↦ ((cnt : ℝ) * (c * Real.log p.N ^ c * envScale p R 1 t)) *
            (c * Real.log p.N ^ c) ^ m *
              (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by
  classical
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ0⟩
  obtain ⟨c, hc2, Nc, _, hpc⟩ := nodeRows_piece_ring g Pr β Cg hCg
  refine ⟨c, hc2, max Nc (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT _ _ t₁ bbar ht₁ ht₁τ hamp j hj hjM cnt hcnt l₁ q'
  have hNc : Nc ≤ p.N := (le_max_left _ _).trans hpN
  have hNe : Real.exp 1 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := p.N_pos
  have hlg : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hG := hH.gauge
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁in : B.tIn ≤ t₁ := by have := inv_pos.2 hNp; linarith
  have hPL : K.P ≤ L := hBT.planar.P_le
  obtain ⟨hσ0, -⟩ := Layer.time_rates_force_good_leak_aux_sigma p B.toBackground K Nprev Cg hG
  have hbbar0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    nlinarith [norm_nonneg (iteratedDerivWithin 0 (fun s ↦
        Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) t₁)]
  have hR0 : 0 ≤ L + bbar * B.sigma κ := by nlinarith
  have hE0 : ∀ n' t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R n' t := fun n' t ht ↦ by
    unfold envScale; have := (hA t ⟨ht₁in.trans ht.1, ht.2⟩).1
    have hθs : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hEmono : ∀ n', 1 ≤ n' → ∀ t ∈ Icc t₁ B.τ, envScale p R n' t ≤ envScale p R 1 t := by
    intro n' hn' t ht
    unfold envScale
    have h1 : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
    rw [h1, mul_one]
    have h2 : p.N ^ (-(p.β * ((n' : ℝ) - 1))) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.add_one_le_exp (1 : ℝ), hNe])
      have : (1 : ℝ) ≤ n' := by exact_mod_cast hn'
      have := p.β_pos; nlinarith
    have hθs : 0 < p.thetaSeed := p.thetaSeed_pos
    have h3 : 0 ≤ R.growth t * p.thetaSeed := mul_nonneg (hA t ⟨ht₁in.trans ht.1, ht.2⟩).1 hθs.le
    nlinarith
  have hcancel : p.N ^ (-(2 * p.β)) * Layer.lamPow p 1 = 1 := by
    unfold Layer.lamPow; rw [← Real.rpow_add hNpos]; norm_num
  have hN2β : p.N ^ (-(2 * p.β)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.add_one_le_exp (1 : ℝ), hNe])
      (by have := p.β_pos; nlinarith)
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev j
  set G : ℕ → ℝ → R2 → ℝ := fun n s x ↦
    if l₁ ≤ (piece Pr p R Nprev (n + 1)).om.L then
      (piece Pr p R Nprev (n + 1)).om.g l₁ q' s x else 0 with hG'
  set GT : ℕ → ℝ → R2 → ℝ := fun n s x ↦
    if l₁ ≤ (piece Pr p R Nprev (n + 1)).th.L then
      (piece Pr p R Nprev (n + 1)).th.g l₁ q' s x else 0 with hGT'
  have hsumO : ∀ s x, (sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₁ q' s x =
      ∑ n ∈ Finset.range cnt, G n s x := by
    intro s x
    have h :=
      (Layer.pres2_sum_coef (fun n ↦ pieceFam Pr p R Nprev j (n + 1)) l₁ q' s x cnt).2
    rw [show sumTo (pieceFam Pr p R Nprev j) cnt =
        Layer.Pres2.sum (fun n ↦ pieceFam Pr p R Nprev j (n + 1)) cnt from rfl, h]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnj : n + 1 ≤ j := by have := Finset.mem_range.mp hn; omega
    rw [(hstab (n + 1)).1 hnj, hG']; rfl
  have hsumT : ∀ s x, (sumTo (pieceFam Pr p R Nprev j) cnt).th.g l₁ q' s x =
      ∑ n ∈ Finset.range cnt, GT n s x := by
    intro s x
    have h :=
      (Layer.pres2_sum_coef (fun n ↦ pieceFam Pr p R Nprev j (n + 1)) l₁ q' s x cnt).1
    rw [show sumTo (pieceFam Pr p R Nprev j) cnt =
        Layer.Pres2.sum (fun n ↦ pieceFam Pr p R Nprev j (n + 1)) cnt from rfl, h]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnj : n + 1 ≤ j := by have := Finset.mem_range.mp hn; omega
    rw [(hstab (n + 1)).1 hnj, hGT']; rfl
  have hSomgen : ∀ n ∈ Finset.range cnt, Layer.NodeTimeRows (Icc t₁ B.τ) (G n) (i + 1) (1 + 2 * p.M)
      (fun j' m t ↦ (|B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R 1 t)) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by
    intro n hn
    have hnj : n + 1 ≤ j := by have := Finset.mem_range.mp hn; omega
    have hbud : 1 + 2 * p.M ≤ 2 * p.M + 3 + (p.M - (n + 1)) * (2 * p.M + 2) := by omega
    have hpk :=
      (hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp (n + 1) (by omega)
          (hnj.trans hjM) l₁ q'
      (1 + 2 * p.M) hbud).1.2
    have hprof : ∀ j' ≤ i + 1, ∀ m ≤ 1 + 2 * p.M, ∀ t ∈ Icc t₁ B.τ,
        |B.nu κ p.N * l₁| * ((c * Real.log p.N ^ c * envScale p R (n + 1) t) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) ≤
        (|B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R 1 t)) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') := by
      intro j' _ m _ t ht
      have h1 : c * Real.log p.N ^ c * envScale p R (n + 1) t ≤
          c * Real.log p.N ^ c * envScale p R 1 t :=
        mul_le_mul_of_nonneg_left (hEmono (n + 1) (by omega) t ht) (by positivity)
      have h2 : 0 ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') := by
        unfold Layer.rowG Layer.lamPow; positivity
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      calc |B.nu κ p.N * l₁| * ((c * Real.log p.N ^ c * envScale p R (n + 1) t) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))
          = |B.nu κ p.N * l₁| * ((c * Real.log p.N ^ c * envScale p R (n + 1) t) *
            ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))) := by ring
        _ ≤ |B.nu κ p.N * l₁| * ((c * Real.log p.N ^ c * envScale p R 1 t) *
            ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))) := mul_le_mul_of_nonneg_left
              h3 (abs_nonneg _)
        _ = _ := by ring
    by_cases hl : l₁ ≤ (piece Pr p R Nprev (n + 1)).om.L
    · have e' : G n = (piece Pr p R Nprev (n + 1)).om.g l₁ q' := by funext s x; simp [hG', hl]
      rw [e']; exact Layer.nodeRows_mono hpk le_rfl le_rfl hprof
    · have e' : G n = fun _ _ ↦ (0 : ℝ) := by funext s x; simp [hG', hl]
      rw [e']
      refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_zero _ _ _) le_rfl le_rfl
          fun j' _ m _ t ht ↦ ?_
      have := hE0 1 t ht; unfold Layer.rowG Layer.lamPow; positivity
  have hSomref : ∀ n ∈ Finset.range cnt, Layer.NodeTimeRows (Icc t₁ B.τ) (G n) (i + 1) 1
      (fun j' m t ↦ (|B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R 1 t)) *
        (c * Real.log p.N ^ c) ^ m * (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by
    intro n hn
    have hnj : n + 1 ≤ j := by have := Finset.mem_range.mp hn; omega
    have hbud : 1 ≤ 2 * p.M + 3 + (p.M - (n + 1)) * (2 * p.M + 2) := by omega
    have hP0 : ∀ j' m t, t ∈ Icc t₁ B.τ →
        0 ≤ (|B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R 1 t)) *
        (c * Real.log p.N ^ c) ^ m * (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') :=
          fun j' m t ht ↦ by
      have := hE0 1 t ht; unfold Layer.rowG; positivity
    by_cases hl : l₁ ≤ (piece Pr p R Nprev (n + 1)).om.L
    swap
    · have e' : G n = fun _ _ ↦ (0 : ℝ) := by funext s x; simp [hG', hl]
      rw [e']
      exact Layer.nodeRows_mono (Layer.nodeRows_sum_aux_zero _ _ _) le_rfl le_rfl
          fun j' _ m _ t ht ↦
          hP0 j' m t ht
    have e' : G n = (piece Pr p R Nprev (n + 1)).om.g l₁ q' := by funext s x; simp [hG', hl]
    rw [e']
    have hrow0 : ∀ j', 0 ≤ Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j' := fun j' ↦ by
      unfold Layer.rowG; positivity
    by_cases hn0 : n = 0
    · subst hn0
      simp only [zero_add]
      have hpk :=
        (hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp 1 le_rfl
            (by omega) l₁ q' 1 hbud).1.2
      refine ⟨hpk.1, fun w hw j' hj' t ht ↦ ?_⟩
      rcases Nat.eq_zero_or_pos w.length with hw0 | hw1
      · have hwn : w = [] := List.length_eq_zero_iff.mp hw0
        subst hwn
        refine (hpk.2 [] (by simp) j' hj' t ht).trans (le_of_eq ?_)
        (try simp only [List.length_nil, pow_zero, mul_one]); (try ring)
      · have hz : (fun s ↦ iteratedPartialDeriv w ((piece Pr p R Nprev 1).om.g l₁ q' s) 0) =
            fun _ ↦ (0 : ℝ) := by
          funext s; exact (node_column_ring_s_for_2_aux_flat Pr p R Nprev s l₁ q' w hw1).2.2.2.1
        rw [hz, iteratedDerivWithin_const]
        have h0 := hP0 j' w.length t ht
        split_ifs <;> simpa using h0
    · have hn2 : 2 ≤ n + 1 := by omega
      have hpk :=
        ((hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp (n + 1) (by omega)
            (hnj.trans hjM) l₁ q'
        1 hbud).2 hn2).2
      refine Layer.nodeRows_mono hpk le_rfl (le_of_eq (by norm_num)) fun j' _ m hm t ht ↦ ?_
      have hEn : envScale p R (n + 1 - 1) t ≤ envScale p R 1 t := hEmono (n + 1 - 1) (by omega) t ht
      have hEn0 : 0 ≤ envScale p R (n + 1 - 1) t := hE0 _ t ht
      have key : (c * Real.log p.N ^ c * (envScale p R (n + 1 - 1) t * p.N ^ (-(2 * p.β)))) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m ≤
          (c * Real.log p.N ^ c * envScale p R 1 t) * (c * Real.log p.N ^ c) ^ m := by
        interval_cases m
        · simp only [pow_zero, mul_one]
          calc c * Real.log p.N ^ c * (envScale p R (n + 1 - 1) t * p.N ^ (-(2 * p.β)))
              ≤ c * Real.log p.N ^ c * (envScale p R (n + 1 - 1) t * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2β hEn0) (by positivity)
            _ ≤ c * Real.log p.N ^ c * envScale p R 1 t := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hEn (by positivity)
        · simp only [pow_one]
          have e1 : (c * Real.log p.N ^ c * (envScale p R (n + 1 - 1) t * p.N ^ (-(2 * p.β)))) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) =
              (c * Real.log p.N ^ c * envScale p R (n + 1 - 1) t) * (c * Real.log p.N ^ c) *
                (p.N ^ (-(2 * p.β)) * Layer.lamPow p 1) := by ring
          rw [e1, hcancel, mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEn (by positivity))
              (by positivity)
      calc |B.nu κ p.N * l₁| * ((c * Real.log p.N ^ c *
          (envScale p R (n + 1 - 1) t * p.N ^ (-(2 * p.β)))) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))
          = |B.nu κ p.N * l₁| *
            (((c * Real.log p.N ^ c * (envScale p R (n + 1 - 1) t * p.N ^ (-(2 * p.β)))) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m) *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by ring
        _ ≤ |B.nu κ p.N * l₁| *
            (((c * Real.log p.N ^ c * envScale p R 1 t) * (c * Real.log p.N ^ c) ^ m) *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right key (hrow0 j')) (abs_nonneg _)
        _ = _ := by ring
  have hTomgen := Layer.nodeRows_sum ht₁τ (Finset.range cnt) hSomgen
  have hTomref := Layer.nodeRows_sum ht₁τ (Finset.range cnt) hSomref
  have hFomgen := Layer.nodeRows_sum_aux_congr hTomgen (fun s x ↦ (hsumO s x).symm)
  have hFomref := Layer.nodeRows_sum_aux_congr hTomref (fun s x ↦ (hsumO s x).symm)
  have hSthgen : ∀ n ∈ Finset.range cnt,
      Layer.NodeTimeRows (Icc t₁ B.τ) (GT n) (i + 1) (1 + 2 * p.M)
      (fun j' m t ↦ ((c * Real.log p.N ^ c * envScale p R 1 t)) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by
    intro n hn
    have hnj : n + 1 ≤ j := by have := Finset.mem_range.mp hn; omega
    have hbud : 1 + 2 * p.M ≤ 2 * p.M + 3 + (p.M - (n + 1)) * (2 * p.M + 2) := by omega
    have hpk :=
      (hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp (n + 1) (by omega)
          (hnj.trans hjM) l₁ q'
      (1 + 2 * p.M) hbud).1.1
    have hprof : ∀ j' ≤ i + 1, ∀ m ≤ 1 + 2 * p.M, ∀ t ∈ Icc t₁ B.τ,
        ((c * Real.log p.N ^ c * envScale p R (n + 1) t) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) ≤
        ((c * Real.log p.N ^ c * envScale p R 1 t)) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') := by
      intro j' _ m _ t ht
      have h1 : c * Real.log p.N ^ c * envScale p R (n + 1) t ≤
          c * Real.log p.N ^ c * envScale p R 1 t :=
        mul_le_mul_of_nonneg_left (hEmono (n + 1) (by omega) t ht) (by positivity)
      have h2 : 0 ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') := by
        unfold Layer.rowG Layer.lamPow; positivity
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      calc ((c * Real.log p.N ^ c * envScale p R (n + 1) t) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))
          = ((c * Real.log p.N ^ c * envScale p R (n + 1) t) *
            ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))) := by ring
        _ ≤ ((c * Real.log p.N ^ c * envScale p R 1 t) *
            ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))) := h3
        _ = _ := by ring
    by_cases hl : l₁ ≤ (piece Pr p R Nprev (n + 1)).th.L
    · have e' : GT n = (piece Pr p R Nprev (n + 1)).th.g l₁ q' := by funext s x; simp [hGT', hl]
      rw [e']; exact Layer.nodeRows_mono hpk le_rfl le_rfl hprof
    · have e' : GT n = fun _ _ ↦ (0 : ℝ) := by funext s x; simp [hGT', hl]
      rw [e']
      refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_zero _ _ _) le_rfl le_rfl
          fun j' _ m _ t ht ↦ ?_
      have := hE0 1 t ht; unfold Layer.rowG Layer.lamPow; positivity
  have hSthref : ∀ n ∈ Finset.range cnt, Layer.NodeTimeRows (Icc t₁ B.τ) (GT n) (i + 1) 1
      (fun j' m t ↦ ((c * Real.log p.N ^ c * envScale p R 1 t)) *
        (c * Real.log p.N ^ c) ^ m * (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by
    intro n hn
    have hnj : n + 1 ≤ j := by have := Finset.mem_range.mp hn; omega
    have hbud : 1 ≤ 2 * p.M + 3 + (p.M - (n + 1)) * (2 * p.M + 2) := by omega
    have hP0 : ∀ j' m t, t ∈ Icc t₁ B.τ → 0 ≤ ((c * Real.log p.N ^ c * envScale p R 1 t)) *
        (c * Real.log p.N ^ c) ^ m * (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') :=
          fun j' m t ht ↦ by
      have := hE0 1 t ht; unfold Layer.rowG; positivity
    by_cases hl : l₁ ≤ (piece Pr p R Nprev (n + 1)).th.L
    swap
    · have e' : GT n = fun _ _ ↦ (0 : ℝ) := by funext s x; simp [hGT', hl]
      rw [e']
      exact Layer.nodeRows_mono (Layer.nodeRows_sum_aux_zero _ _ _) le_rfl le_rfl
          fun j' _ m _ t ht ↦
          hP0 j' m t ht
    have e' : GT n = (piece Pr p R Nprev (n + 1)).th.g l₁ q' := by funext s x; simp [hGT', hl]
    rw [e']
    have hrow0 : ∀ j', 0 ≤ Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j' := fun j' ↦ by
      unfold Layer.rowG; positivity
    by_cases hn0 : n = 0
    · subst hn0
      simp only [zero_add]
      have hpk :=
        (hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp 1 le_rfl
            (by omega) l₁ q' 1 hbud).1.1
      refine ⟨hpk.1, fun w hw j' hj' t ht ↦ ?_⟩
      rcases Nat.eq_zero_or_pos w.length with hw0 | hw1
      · have hwn : w = [] := List.length_eq_zero_iff.mp hw0
        subst hwn
        refine (hpk.2 [] (by simp) j' hj' t ht).trans (le_of_eq ?_)
        (try simp only [List.length_nil, pow_zero, mul_one])
      · have hz : (fun s ↦ iteratedPartialDeriv w ((piece Pr p R Nprev 1).th.g l₁ q' s) 0) =
            fun _ ↦ (0 : ℝ) := by
          funext s; exact (node_column_ring_s_for_2_aux_flat Pr p R Nprev s l₁ q' w hw1).2.2.1
        rw [hz, iteratedDerivWithin_const]
        have h0 := hP0 j' w.length t ht
        split_ifs <;> simpa using h0
    · have hn2 : 2 ≤ n + 1 := by omega
      have hpk :=
        ((hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp (n + 1) (by omega)
            (hnj.trans hjM) l₁ q'
        1 hbud).2 hn2).1
      refine Layer.nodeRows_mono hpk le_rfl (le_of_eq (by norm_num)) fun j' _ m hm t ht ↦ ?_
      have hEn : envScale p R (n + 1 - 1) t ≤ envScale p R 1 t := hEmono (n + 1 - 1) (by omega) t ht
      have hEn0 : 0 ≤ envScale p R (n + 1 - 1) t := hE0 _ t ht
      have key : (c * Real.log p.N ^ c * (envScale p R (n + 1 - 1) t * p.N ^ (-(2 * p.β)))) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m ≤
          (c * Real.log p.N ^ c * envScale p R 1 t) * (c * Real.log p.N ^ c) ^ m := by
        interval_cases m
        · simp only [pow_zero, mul_one]
          calc c * Real.log p.N ^ c * (envScale p R (n + 1 - 1) t * p.N ^ (-(2 * p.β)))
              ≤ c * Real.log p.N ^ c * (envScale p R (n + 1 - 1) t * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2β hEn0) (by positivity)
            _ ≤ c * Real.log p.N ^ c * envScale p R 1 t := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hEn (by positivity)
        · simp only [pow_one]
          have e1 : (c * Real.log p.N ^ c * (envScale p R (n + 1 - 1) t * p.N ^ (-(2 * p.β)))) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) =
              (c * Real.log p.N ^ c * envScale p R (n + 1 - 1) t) * (c * Real.log p.N ^ c) *
                (p.N ^ (-(2 * p.β)) * Layer.lamPow p 1) := by ring
          rw [e1, hcancel, mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEn (by positivity))
              (by positivity)
      calc ((c * Real.log p.N ^ c * (envScale p R (n + 1 - 1) t * p.N ^ (-(2 * p.β)))) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))
          = (((c * Real.log p.N ^ c * (envScale p R (n + 1 - 1) t * p.N ^ (-(2 * p.β)))) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m) *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by ring
        _ ≤ (((c * Real.log p.N ^ c * envScale p R 1 t) * (c * Real.log p.N ^ c) ^ m) *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := mul_le_mul_of_nonneg_right key
              (hrow0 j')
        _ = _ := by ring
  have hTthgen := Layer.nodeRows_sum ht₁τ (Finset.range cnt) hSthgen
  have hTthref := Layer.nodeRows_sum ht₁τ (Finset.range cnt) hSthref
  have hFthgen := Layer.nodeRows_sum_aux_congr hTthgen (fun s x ↦ (hsumT s x).symm)
  have hFthref := Layer.nodeRows_sum_aux_congr hTthref (fun s x ↦ (hsumT s x).symm)
  refine ⟨Layer.nodeRows_mono hFomgen le_rfl le_rfl fun j' _ m _ t _ ↦ le_of_eq ?_,
    Layer.nodeRows_mono hFthgen le_rfl le_rfl fun j' _ m _ t _ ↦ le_of_eq ?_,
    Layer.nodeRows_mono hFomref le_rfl le_rfl fun j' _ m _ t _ ↦ le_of_eq ?_,
    Layer.nodeRows_mono hFthref le_rfl le_rfl fun j' _ m _ t _ ↦ le_of_eq ?_⟩ <;>
    (rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)

/-- The vorticity envelopes of the sums of the pieces are smooth and supported in the ball of radius
`γ* ℓ`. -/
private theorem timeRows_nodeColumn_ring_s_unq_1_aux_sumToSupp {g : RingGeom}
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (p : Layer.LayerParams) (hpβ : p.β = β)
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ)
    (hH : RecipeHyp p R K Nprev Cg)
    (j cnt : ℕ) (hcnt : cnt ≤ j) (l₁ : ℕ) (q' : Fin 2) :
    ∀ s ∈ Icc B.tIn B.τ, ContDiff ℝ ∞ ((sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₁ q' s) ∧
      tsupport ((sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₁ q' s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
  classical
  intro s hs
  have hX :=
    (shearDecomp_node_rows_ring_s_pot_3_aux_bridgeXi (g := g) Pr β Cg p
        hpβ R K Nprev hH s hs).2.2.2.2.2.2
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev j
  set G : ℕ → R2 → ℝ := fun n x ↦
    if l₁ ≤ (piece Pr p R Nprev (n + 1)).om.L then
      (piece Pr p R Nprev (n + 1)).om.g l₁ q' s x else 0 with hG'
  have hfun : (sumTo (pieceFam Pr p R Nprev j) cnt).om.g l₁ q' s = fun x ↦
      ∑ n ∈ Finset.range cnt, G n x := by
    funext x
    have h :=
      (Layer.pres2_sum_coef (fun n ↦ pieceFam Pr p R Nprev j (n + 1)) l₁ q' s x cnt).2
    rw [show sumTo (pieceFam Pr p R Nprev j) cnt =
        Layer.Pres2.sum (fun n ↦ pieceFam Pr p R Nprev j (n + 1)) cnt from rfl, h]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnj : n + 1 ≤ j := by have := Finset.mem_range.mp hn; omega
    rw [(hstab (n + 1)).1 hnj, hG']; rfl
  have hGs : ∀ n, ContDiff ℝ ∞ (G n) ∧
      tsupport (G n) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro n
    by_cases hl : l₁ ≤ (piece Pr p R Nprev (n + 1)).om.L
    · have e' : G n = (piece Pr p R Nprev (n + 1)).om.g l₁ q' s := by funext x; simp [hG', hl]
      rw [e']; exact hX (n + 1) (by omega) l₁ q'
    · have e' : G n = fun _ ↦ (0 : ℝ) := by funext x; simp [hG', hl]
      rw [e']; exact ⟨contDiff_const, by simp⟩
  rw [hfun]
  refine ⟨ContDiff.sum fun n _ ↦ (hGs n).1, ?_⟩
  have hT : IsClosed (⋃ n ∈ Finset.range cnt, tsupport (G n)) :=
    Set.Finite.isClosed_biUnion (Finset.range cnt).finite_toSet fun n _ ↦ isClosed_tsupport _
  refine (closure_minimal (fun x hx ↦ ?_) hT).trans (Set.iUnion₂_subset fun n _ ↦ (hGs n).2)
  by_contra hxU
  apply hx
  refine Finset.sum_eq_zero fun n hn ↦ image_eq_zero_of_notMem_tsupport fun hxn ↦ hxU ?_
  exact Set.mem_biUnion (Finset.mem_coe.mpr hn) hxn

/-- The four packet velocity parts of the zeroth harmonic vanish. -/
private theorem timeRows_nodeColumn_ring_s_unq_1_aux_band0 (rg : RingGeom) (xc : R2)
    (N : ℝ) (X g : R2 → ℝ)
    (K : ℕ) (x : R2) :
    vParSRing rg xc N 0 X g K x = 0 ∧ vParCRing rg xc N 0 X g K x = 0 ∧
    vPerpSRing rg xc N 0 X g K x = 0 ∧ vPerpCRing rg xc N 0 X g K x = 0 := by
  have hA : ARing rg xc N (Layer.phiL 0 X) g K = fun _ ↦ 0 := by
    funext y
    change ∑ k ∈ Finset.range (K + 1), aRing rg xc N (Layer.phiL 0 X) g k y = 0
    exact Finset.sum_eq_zero fun k _ ↦ by rw [src_rows_smooth_ring_aux_aRing_zero rg xc X N g k]
  have hpg : ∀ c : ℝ, perpGrad (fun _ : R2 ↦ c) x = 0 := fun c ↦ by
    simp [perpGrad, pd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold vParSRing; simp
  · unfold vParCRing; simp
  · unfold vPerpSRing; rw [hA]; simp [hpg]
  · unfold vPerpCRing; rw [hA]; simp [hpg]

/-- Node time rows of order 1 of the swirl and vorticity envelopes of each piece. -/
private theorem timeRows_nodeColumn_ring_s_unq_1_aux_pieceNodeRows (g : RingGeom)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l₁ : ℕ) (q' : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).om.g l₁ q') (i + 1) (1 + 2 * p.M)
          (fun j' m t ↦
            ((1 : ℝ) * (|B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R 1 t))) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).th.g l₁ q') (i + 1) (1 + 2 * p.M)
          (fun j' m t ↦ ((1 : ℝ) * (c * Real.log p.N ^ c * envScale p R 1 t)) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).om.g l₁ q') (i + 1) 1
          (fun j' m t ↦
            ((1 : ℝ) * (|B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R 1 t))) *
            (c * Real.log p.N ^ c) ^ m * (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).th.g l₁ q') (i + 1) 1
          (fun j' m t ↦ ((1 : ℝ) * (c * Real.log p.N ^ c * envScale p R 1 t)) *
            (c * Real.log p.N ^ c) ^ m *
              (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by
  classical
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ0⟩
  obtain ⟨c, hc2, Nc, _, hpc⟩ := nodeRows_piece_ring g Pr β Cg hCg
  refine ⟨c, hc2, max Nc (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT _ _ t₁ bbar ht₁ ht₁τ hamp n hn hnM l₁ q'
  have hNc : Nc ≤ p.N := (le_max_left _ _).trans hpN
  have hNe : Real.exp 1 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := p.N_pos
  have hlg : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hG := hH.gauge
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁in : B.tIn ≤ t₁ := by have := inv_pos.2 hNp; linarith
  have hPL : K.P ≤ L := hBT.planar.P_le
  obtain ⟨hσ0, -⟩ := Layer.time_rates_force_good_leak_aux_sigma p B.toBackground K Nprev Cg hG
  have hbbar0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    nlinarith [norm_nonneg (iteratedDerivWithin 0 (fun s ↦
        Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) t₁)]
  have hR0 : 0 ≤ L + bbar * B.sigma κ := by nlinarith
  have hE0 : ∀ n' t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R n' t := fun n' t ht ↦ by
    unfold envScale; have := (hA t ⟨ht₁in.trans ht.1, ht.2⟩).1
    have hθs : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hEmono : ∀ n', 1 ≤ n' → ∀ t ∈ Icc t₁ B.τ, envScale p R n' t ≤ envScale p R 1 t := by
    intro n' hn' t ht
    unfold envScale
    have h1 : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
    rw [h1, mul_one]
    have h2 : p.N ^ (-(p.β * ((n' : ℝ) - 1))) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.add_one_le_exp (1 : ℝ), hNe])
      have : (1 : ℝ) ≤ n' := by exact_mod_cast hn'
      have := p.β_pos; nlinarith
    have hθs : 0 < p.thetaSeed := p.thetaSeed_pos
    have h3 : 0 ≤ R.growth t * p.thetaSeed := mul_nonneg (hA t ⟨ht₁in.trans ht.1, ht.2⟩).1 hθs.le
    nlinarith
  have hcancel : p.N ^ (-(2 * p.β)) * Layer.lamPow p 1 = 1 := by
    unfold Layer.lamPow; rw [← Real.rpow_add hNpos]; norm_num
  have hN2β : p.N ^ (-(2 * p.β)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.add_one_le_exp (1 : ℝ), hNe])
      (by have := p.β_pos; nlinarith)
  have hPomgen : Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).om.g l₁ q')
      (i + 1) (1 + 2 * p.M)
      (fun j' m t ↦ ((1 : ℝ) * (|B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R 1 t))) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by
    have hbud : 1 + 2 * p.M ≤ 2 * p.M + 3 + (p.M - n) * (2 * p.M + 2) := by omega
    have hpk :=
      (hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp n hn hnM l₁
          q' (1 + 2 * p.M) hbud).1.2
    refine Layer.nodeRows_mono hpk le_rfl le_rfl fun j' _ m _ t ht ↦ ?_
    have h1 : c * Real.log p.N ^ c * envScale p R n t ≤ c * Real.log p.N ^ c * envScale p R 1 t :=
      mul_le_mul_of_nonneg_left (hEmono n hn t ht) (by positivity)
    have h2 : 0 ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') := by
      unfold Layer.rowG Layer.lamPow; positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc |B.nu κ p.N * l₁| * ((c * Real.log p.N ^ c * envScale p R n t) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))
        = |B.nu κ p.N * l₁| * ((c * Real.log p.N ^ c * envScale p R n t) *
          ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))) := by ring
      _ ≤ |B.nu κ p.N * l₁| * ((c * Real.log p.N ^ c * envScale p R 1 t) *
          ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))) := mul_le_mul_of_nonneg_left
            h3 (abs_nonneg _)
      _ = _ := by ring
  have hPomref : Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).om.g l₁ q') (i + 1) 1
      (fun j' m t ↦ ((1 : ℝ) * (|B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R 1 t))) *
        (c * Real.log p.N ^ c) ^ m * (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by
    have hbud : 1 ≤ 2 * p.M + 3 + (p.M - n) * (2 * p.M + 2) := by omega
    have hP0 : ∀ j' m t, t ∈ Icc t₁ B.τ →
        0 ≤ ((1 : ℝ) * (|B.nu κ p.N * l₁| * (c * Real.log p.N ^ c * envScale p R 1 t))) *
        (c * Real.log p.N ^ c) ^ m * (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') :=
          fun j' m t ht ↦ by
      have := hE0 1 t ht; unfold Layer.rowG; positivity
    have hrow0 : ∀ j', 0 ≤ Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j' := fun j' ↦ by
      unfold Layer.rowG; positivity
    by_cases hn1 : n = 1
    · subst hn1
      have hpk :=
        (hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp 1 le_rfl
            (by omega) l₁ q' 1 hbud).1.2
      refine ⟨hpk.1, fun w hw j' hj' t ht ↦ ?_⟩
      rcases Nat.eq_zero_or_pos w.length with hw0 | hw1
      · have hwn : w = [] := List.length_eq_zero_iff.mp hw0
        subst hwn
        refine (hpk.2 [] (by simp) j' hj' t ht).trans (le_of_eq ?_)
        (try simp only [List.length_nil, pow_zero, mul_one]); (try ring)
      · have hz : (fun s ↦ iteratedPartialDeriv w ((piece Pr p R Nprev 1).om.g l₁ q' s) 0) =
            fun _ ↦ (0 : ℝ) := by
          funext s; exact (node_column_ring_s_for_2_aux_flat Pr p R Nprev s l₁ q' w hw1).2.2.2.1
        rw [hz, iteratedDerivWithin_const]
        have h0 := hP0 j' w.length t ht
        split_ifs <;> simpa using h0
    · have hn2 : 2 ≤ n := by omega
      have hpk :=
        ((hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp
            n hn hnM l₁ q' 1 hbud).2 hn2).2
      refine Layer.nodeRows_mono hpk le_rfl (le_of_eq (by norm_num)) fun j' _ m hm t ht ↦ ?_
      have hEn : envScale p R (n - 1) t ≤ envScale p R 1 t := hEmono (n - 1) (by omega) t ht
      have hEn0 : 0 ≤ envScale p R (n - 1) t := hE0 _ t ht
      have key : (c * Real.log p.N ^ c * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m ≤
          (c * Real.log p.N ^ c * envScale p R 1 t) * (c * Real.log p.N ^ c) ^ m := by
        interval_cases m
        · simp only [pow_zero, mul_one]
          calc c * Real.log p.N ^ c * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))
              ≤ c * Real.log p.N ^ c * (envScale p R (n - 1) t * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2β hEn0) (by positivity)
            _ ≤ c * Real.log p.N ^ c * envScale p R 1 t := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hEn (by positivity)
        · simp only [pow_one]
          have e1 : (c * Real.log p.N ^ c * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) =
              (c * Real.log p.N ^ c * envScale p R (n - 1) t) * (c * Real.log p.N ^ c) *
                (p.N ^ (-(2 * p.β)) * Layer.lamPow p 1) := by ring
          rw [e1, hcancel, mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEn (by positivity))
              (by positivity)
      calc |B.nu κ p.N * l₁| * ((c * Real.log p.N ^ c *
          (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))
          = |B.nu κ p.N * l₁| *
            (((c * Real.log p.N ^ c * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m) *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by ring
        _ ≤ |B.nu κ p.N * l₁| *
            (((c * Real.log p.N ^ c * envScale p R 1 t) * (c * Real.log p.N ^ c) ^ m) *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right key (hrow0 j')) (abs_nonneg _)
        _ = _ := by ring
  have hPthgen : Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).th.g l₁ q')
      (i + 1) (1 + 2 * p.M)
      (fun j' m t ↦ ((1 : ℝ) * ((c * Real.log p.N ^ c * envScale p R 1 t))) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by
    have hbud : 1 + 2 * p.M ≤ 2 * p.M + 3 + (p.M - n) * (2 * p.M + 2) := by omega
    have hpk :=
      (hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp n hn hnM l₁
          q' (1 + 2 * p.M) hbud).1.1
    refine Layer.nodeRows_mono hpk le_rfl le_rfl fun j' _ m _ t ht ↦ ?_
    have h1 : c * Real.log p.N ^ c * envScale p R n t ≤ c * Real.log p.N ^ c * envScale p R 1 t :=
      mul_le_mul_of_nonneg_left (hEmono n hn t ht) (by positivity)
    have h2 : 0 ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') := by
      unfold Layer.rowG Layer.lamPow; positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc ((c * Real.log p.N ^ c * envScale p R n t) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))
        = ((c * Real.log p.N ^ c * envScale p R n t) *
          ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))) := by ring
      _ ≤ ((c * Real.log p.N ^ c * envScale p R 1 t) *
          ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))) := h3
      _ = _ := by ring
  have hPthref : Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).th.g l₁ q') (i + 1) 1
      (fun j' m t ↦ ((1 : ℝ) * ((c * Real.log p.N ^ c * envScale p R 1 t))) *
        (c * Real.log p.N ^ c) ^ m * (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by
    have hbud : 1 ≤ 2 * p.M + 3 + (p.M - n) * (2 * p.M + 2) := by omega
    have hP0 : ∀ j' m t, t ∈ Icc t₁ B.τ →
        0 ≤ ((1 : ℝ) * ((c * Real.log p.N ^ c * envScale p R 1 t))) *
        (c * Real.log p.N ^ c) ^ m * (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') :=
          fun j' m t ht ↦ by
      have := hE0 1 t ht; unfold Layer.rowG; positivity
    have hrow0 : ∀ j', 0 ≤ Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j' := fun j' ↦ by
      unfold Layer.rowG; positivity
    by_cases hn1 : n = 1
    · subst hn1
      have hpk :=
        (hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp 1 le_rfl
            (by omega) l₁ q' 1 hbud).1.1
      refine ⟨hpk.1, fun w hw j' hj' t ht ↦ ?_⟩
      rcases Nat.eq_zero_or_pos w.length with hw0 | hw1
      · have hwn : w = [] := List.length_eq_zero_iff.mp hw0
        subst hwn
        refine (hpk.2 [] (by simp) j' hj' t ht).trans (le_of_eq ?_)
        (try simp only [List.length_nil, pow_zero, mul_one]); (try ring)
      · have hz : (fun s ↦ iteratedPartialDeriv w ((piece Pr p R Nprev 1).th.g l₁ q' s) 0) =
            fun _ ↦ (0 : ℝ) := by
          funext s; exact (node_column_ring_s_for_2_aux_flat Pr p R Nprev s l₁ q' w hw1).2.2.1
        rw [hz, iteratedDerivWithin_const]
        have h0 := hP0 j' w.length t ht
        split_ifs <;> simpa using h0
    · have hn2 : 2 ≤ n := by omega
      have hpk :=
        ((hpc p hpβ hNc R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp
            n hn hnM l₁ q' 1 hbud).2 hn2).1
      refine Layer.nodeRows_mono hpk le_rfl (le_of_eq (by norm_num)) fun j' _ m hm t ht ↦ ?_
      have hEn : envScale p R (n - 1) t ≤ envScale p R 1 t := hEmono (n - 1) (by omega) t ht
      have hEn0 : 0 ≤ envScale p R (n - 1) t := hE0 _ t ht
      have key : (c * Real.log p.N ^ c * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m ≤
          (c * Real.log p.N ^ c * envScale p R 1 t) * (c * Real.log p.N ^ c) ^ m := by
        interval_cases m
        · simp only [pow_zero, mul_one]
          calc c * Real.log p.N ^ c * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))
              ≤ c * Real.log p.N ^ c * (envScale p R (n - 1) t * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2β hEn0) (by positivity)
            _ ≤ c * Real.log p.N ^ c * envScale p R 1 t := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hEn (by positivity)
        · simp only [pow_one]
          have e1 : (c * Real.log p.N ^ c * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) =
              (c * Real.log p.N ^ c * envScale p R (n - 1) t) * (c * Real.log p.N ^ c) *
                (p.N ^ (-(2 * p.β)) * Layer.lamPow p 1) := by ring
          rw [e1, hcancel, mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEn (by positivity))
              (by positivity)
      calc ((c * Real.log p.N ^ c * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j'))
          = (((c * Real.log p.N ^ c * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m) *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := by ring
        _ ≤ (((c * Real.log p.N ^ c * envScale p R 1 t) * (c * Real.log p.N ^ c) ^ m) *
            (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')) := mul_le_mul_of_nonneg_right key
              (hrow0 j')
        _ = _ := by ring
  simp only [one_mul] at hPomgen hPthgen hPomref hPthref ⊢
  exact ⟨hPomgen, hPthgen, hPomref, hPthref⟩

/-- Raising the grade constant `c₁ ≤ c` in a node row bound. -/
private theorem timeRows_nodeColumn_ring_s_unq_1_aux_regradeGen (c₁ c lg E lam R A : ℝ) (j m : ℕ)
    (hc₁ : 1 ≤ c₁) (hc : c₁ ≤ c) (hlg : 1 ≤ lg) (hE : 0 ≤ E)
    (hlam : 0 ≤ lam) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    (A * (c₁ * lg ^ c₁ * E)) * (c₁ * lg ^ c₁ * lam) ^ m * (Layer.rowG c₁ j * (c₁ * R) ^ j) ≤
      (A * (c * lg ^ c * E)) * (c * lg ^ c * lam) ^ m * (Layer.rowG c j * (c * R) ^ j) := by
  have hc0 : 0 ≤ c₁ := by linarith
  have hlgc : lg ^ c₁ ≤ lg ^ c := Real.rpow_le_rpow_of_exponent_le hlg hc
  have hlg0 : 0 ≤ lg ^ c₁ := Real.rpow_nonneg (by linarith) _
  have h1 : c₁ * lg ^ c₁ ≤ c * lg ^ c := mul_le_mul hc hlgc hlg0 (by linarith)
  have h2 : Layer.rowG c₁ j ≤ Layer.rowG c j := by
    unfold Layer.rowG; exact pow_le_pow_left₀ hc0 hc _
  have h3 : (c₁ * R) ^ j ≤ (c * R) ^ j :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc hR) _
  have h4 : (c₁ * lg ^ c₁ * lam) ^ m ≤ (c * lg ^ c * lam) ^ m :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 hlam) _
  have hcc0 : 0 ≤ c := hc0.trans hc
  have hrowc : 0 ≤ Layer.rowG c j := by unfold Layer.rowG; exact pow_nonneg hcc0 _
  have hlgc0 : 0 ≤ lg ^ c := Real.rpow_nonneg (by linarith) _
  have h5 : Layer.rowG c₁ j * (c₁ * R) ^ j ≤ Layer.rowG c j * (c * R) ^ j :=
    mul_le_mul h2 h3 (pow_nonneg (mul_nonneg hc0 hR) _) hrowc
  have h6 : A * (c₁ * lg ^ c₁ * E) ≤ A * (c * lg ^ c * E) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hE) hA
  have h7 : 0 ≤ A * (c * lg ^ c * E) := mul_nonneg hA (mul_nonneg (mul_nonneg hcc0 hlgc0) hE)
  have h8 : 0 ≤ (c * lg ^ c * lam) ^ m := pow_nonneg (mul_nonneg (mul_nonneg hcc0 hlgc0) hlam) _
  exact mul_le_mul (mul_le_mul h6 h4 (pow_nonneg (mul_nonneg (mul_nonneg hc0 hlg0) hlam) _) h7) h5
    (mul_nonneg (by unfold Layer.rowG; exact pow_nonneg hc0 _) (pow_nonneg (mul_nonneg hc0 hR) _))
      (mul_nonneg h7 h8)

/-- The same with a count factor. -/
private theorem timeRows_nodeColumn_ring_s_unq_1_aux_regradeGen' (c₁ c lg E lam R A Cnt : ℝ)
    (j m : ℕ)
    (hc₁ : 1 ≤ c₁) (hc : c₁ ≤ c) (hlg : 1 ≤ lg) (hE : 0 ≤ E)
    (hlam : 0 ≤ lam) (hR : 0 ≤ R) (hA : 0 ≤ A) (hCnt : 0 ≤ Cnt) :
    (Cnt * (A * (c₁ * lg ^ c₁ * E))) * (c₁ * lg ^ c₁ * lam) ^ m * (Layer.rowG c₁ j * (c₁ * R) ^ j) ≤
      (Cnt * (A * (c * lg ^ c * E))) * (c * lg ^ c * lam) ^ m * (Layer.rowG c j * (c * R) ^ j) := by
  have h := timeRows_nodeColumn_ring_s_unq_1_aux_regradeGen c₁ c lg E lam R (Cnt * A) j m hc₁ hc hlg
      hE hlam hR (mul_nonneg hCnt hA)
  calc (Cnt * (A * (c₁ * lg ^ c₁ * E))) * (c₁ * lg ^ c₁ * lam) ^ m *
        (Layer.rowG c₁ j * (c₁ * R) ^ j)
      = (Cnt * A * (c₁ * lg ^ c₁ * E)) * (c₁ * lg ^ c₁ * lam) ^ m *
        (Layer.rowG c₁ j * (c₁ * R) ^ j) := by ring
    _ ≤ (Cnt * A * (c * lg ^ c * E)) * (c * lg ^ c * lam) ^ m * (Layer.rowG c j * (c * R) ^ j) := h
    _ = _ := by ring

/-- The same without the `λ` factor. -/
private theorem timeRows_nodeColumn_ring_s_unq_1_aux_regradeRef' (c₁ c lg E R A Cnt : ℝ) (j m : ℕ)
    (hc₁ : 1 ≤ c₁) (hc : c₁ ≤ c) (hlg : 1 ≤ lg) (hE : 0 ≤ E)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (hCnt : 0 ≤ Cnt) :
    (Cnt * (A * (c₁ * lg ^ c₁ * E))) * (c₁ * lg ^ c₁) ^ m * (Layer.rowG c₁ j * (c₁ * R) ^ j) ≤
      (Cnt * (A * (c * lg ^ c * E))) * (c * lg ^ c) ^ m * (Layer.rowG c j * (c * R) ^ j) := by
  have h := timeRows_nodeColumn_ring_s_unq_1_aux_regradeGen' c₁ c lg E 1 R A Cnt j m hc₁ hc hlg hE
      zero_le_one hR hA hCnt
  simpa only [mul_one] using h

/-- Final bound for the perpendicular velocity parts of every presentation of the pieces at the
node, under explicit hypotheses. -/
theorem timeRows_nodeColumn_ring_s_unq_1_aux_F12final' (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Cv : ℝ, 1 ≤ Cv ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M →
      (∀ P ∈ ({(piece Pr p R Nprev j).om, (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om} : Set
        Analysis.Pres),
        ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦
              vPerpSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k) (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2 ∧
          |iteratedDerivWithin a (fun s ↦
              vPerpCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k) (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2) := by
  classical
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ0⟩
  obtain ⟨c₁, hc₁, N1, hP1⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_pieceNodeRows g Pr β Cg hCg
  obtain ⟨c₂, hc₂, N2, hP2⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_sumToNodeRows g Pr β Cg hCg
  obtain ⟨c₀, _, hF⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_F12closed g Pr β Cg hCg
  obtain ⟨c, hcdef⟩ : ∃ x : ℝ, x = max c₀ (max c₁ c₂) := ⟨_, rfl⟩
  have hcc₀ : c₀ ≤ c := by rw [hcdef]; exact le_max_left _ _
  have hcc₁ : c₁ ≤ c := by rw [hcdef]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hcc₂ : c₂ ≤ c := by rw [hcdef]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cv, hCv, N3, hcl⟩ := hF c hcc₀
  refine ⟨Cv, hCv, max (max N1 N2) (max N3 (Real.exp 1)), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hamp j hj hjM
  have hN1 : N1 ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hN2 : N2 ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hN3 : N3 ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hNe : Real.exp 1 ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN
  have hNpos : 0 < p.N := p.N_pos
  have hlg : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hG := hH.gauge
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁in : B.tIn ≤ t₁ := by have := inv_pos.2 hNp; linarith
  have hJ : ∀ s ∈ Icc t₁ B.τ, s ∈ Icc B.tIn B.τ := fun s hs ↦ ⟨ht₁in.trans hs.1, hs.2⟩
  obtain ⟨hσ0, -⟩ := Layer.time_rates_force_good_leak_aux_sigma p B.toBackground K Nprev Cg hG
  have hbbar0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    nlinarith [norm_nonneg (iteratedDerivWithin 0 (fun s ↦
        Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) t₁)]
  have hR0 : 0 ≤ L + bbar * B.sigma κ := by
    have : 0 ≤ L := le_trans (le_trans zero_le_one K.P_one) hPL
    positivity
  have hE0 : ∀ t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R 1 t := fun t ht ↦ by
    unfold envScale; have := (hA t (hJ t ht)).1
    have hθs : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hlam0 : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have hclosed := hcl p hpβ hN3 R K Nprev hH hA i L hBT hPL hi t₁ bbar ht₁ ht₁τ hamp
  have core : ∀ (gE : ℝ → R2 → ℝ) (l₁ : ℕ) (Cnt c' : ℝ), 1 ≤ l₁ → 1 ≤ c' → c' ≤ c → 0 ≤ Cnt →
      Cnt ≤ p.M + 1 →
      (∀ s ∈ Icc B.tIn B.τ, ContDiff ℝ ∞ (gE s)) →
      Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) (1 + 2 * p.M)
        (fun j' m t ↦ (Cnt * (|B.nu κ p.N * l₁| * (c' * Real.log p.N ^ c' * envScale p R 1 t))) *
          (c' * Real.log p.N ^ c' * Layer.lamPow p 1) ^ m *
            (Layer.rowG c' j' * (c' * (L + bbar * B.sigma κ)) ^ j')) →
      Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) 1
        (fun j' m t ↦ (Cnt * (|B.nu κ p.N * l₁| * (c' * Real.log p.N ^ c' * envScale p R 1 t))) *
          (c' * Real.log p.N ^ c') ^ m * (Layer.rowG c' j' * (c' * (L + bbar * B.sigma κ)) ^ j')) →
      ∀ (k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpSRing g (B.xc s) p.N l₁ (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpCRing g (B.xc s) p.N l₁ (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (gE s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (gE s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦ vPerpSRing g (B.xc s) p.N l₁ (R.X s) (gE s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2 ∧
          |iteratedDerivWithin a (fun s ↦ vPerpCRing g (B.xc s) p.N l₁ (R.X s) (gE s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2 := by
    intro gE l₁ Cnt c' hl₁ hc'1 hc'c hCnt hCntM hgE hGen hRef k
    have hGen' := Layer.nodeRows_mono hGen le_rfl le_rfl (fun j' _ m _ t ht ↦
      timeRows_nodeColumn_ring_s_unq_1_aux_regradeGen' c' c (Real.log p.N) (envScale p R 1 t)
        (Layer.lamPow p 1) (L + bbar * B.sigma κ) |B.nu κ p.N * l₁| Cnt j' m
        hc'1 hc'c hlg (hE0 t ht) hlam0 hR0 (abs_nonneg _) hCnt)
    have hRef' := Layer.nodeRows_mono hRef le_rfl le_rfl (fun j' _ m _ t ht ↦
      timeRows_nodeColumn_ring_s_unq_1_aux_regradeRef' c' c (Real.log p.N) (envScale p R 1 t)
        (L + bbar * B.sigma κ) |B.nu κ p.N * l₁| Cnt j' m
        hc'1 hc'c hlg (hE0 t ht) hR0 (abs_nonneg _) hCnt)
    obtain ⟨h1, h2, h3, h4, hrows⟩ :=
      hclosed gE (fun t ht ↦ hgE t (hJ t ht)) l₁ hl₁ Cnt hCnt hCntM hGen' hRef' k
    exact ⟨h1, h2, h3, h4, fun a ha t ht ↦ hrows a ha t ht⟩
  have zero : ∀ (gE : ℝ → R2 → ℝ) (k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ vParSRing g (B.xc s) p.N 0 (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vParCRing g (B.xc s) p.N 0 (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpSRing g (B.xc s) p.N 0 (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpCRing g (B.xc s) p.N 0 (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ vParSRing g (B.xc s) p.N 0 (R.X s) (gE s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦ vParCRing g (B.xc s) p.N 0 (R.X s) (gE s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦ vPerpSRing g (B.xc s) p.N 0 (R.X s) (gE s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2 ∧
          |iteratedDerivWithin a (fun s ↦ vPerpCRing g (B.xc s) p.N 0 (R.X s) (gE s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2 := by
    intro gE k
    have h := fun s ↦ timeRows_nodeColumn_ring_s_unq_1_aux_band0 g (B.xc s) p.N (R.X s) (gE s) p.M 0
    have e1 : (fun s ↦ vParSRing g (B.xc s) p.N 0 (R.X s) (gE s) p.M 0 k) = fun _ ↦ (0 : ℝ) := by
      funext s; rw [(h s).1]; rfl
    have e2 : (fun s ↦ vParCRing g (B.xc s) p.N 0 (R.X s) (gE s) p.M 0 k) = fun _ ↦ (0 : ℝ) := by
      funext s; rw [(h s).2.1]; rfl
    have e3 : (fun s ↦ vPerpSRing g (B.xc s) p.N 0 (R.X s) (gE s) p.M 0 k) = fun _ ↦ (0 : ℝ) := by
      funext s; rw [(h s).2.2.1]; rfl
    have e4 : (fun s ↦ vPerpCRing g (B.xc s) p.N 0 (R.X s) (gE s) p.M 0 k) = fun _ ↦ (0 : ℝ) := by
      funext s; rw [(h s).2.2.2]; rfl
    have hz : ∀ a' t, |iteratedDerivWithin a' (fun _ : ℝ ↦ (0 : ℝ)) (Icc t₁ B.τ) t| = 0 := by
      norm_num
    have hnn : ∀ (a : ℕ) t, t ∈ Icc t₁ B.τ →
        0 ≤ |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
          a * envScale p R 1 t) := by
      intro a t ht
      have := hE0 t ht; have : 0 ≤ Real.log p.N := by linarith
      positivity
    rw [e1, e2, e3, e4]
    refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const,
        contDiffOn_const, fun a _ t ht ↦ ?_⟩
    rw [hz]
    exact ⟨div_nonneg (hnn a t ht) hNpos.le, div_nonneg (hnn a t ht) hNpos.le,
      div_nonneg (hnn a t ht) (pow_nonneg hNpos.le _),
        div_nonneg (hnn a t ht) (pow_nonneg hNpos.le _)⟩
  intro P hP l₁ _ q k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  rcases Nat.eq_zero_or_pos l₁ with hl0 | hl1
  · subst hl0
    rcases hP with rfl | rfl <;> exact zero _ k
  rcases hP with rfl | rfl
  · obtain ⟨hg1, -, hg2, -⟩ :=
      hP1 p hpβ hN1 R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hamp j hj hjM l₁ q
    have hsm : ∀ s ∈ Icc B.tIn B.τ, ContDiff ℝ ∞ ((piece Pr p R Nprev j).om.g l₁ q s) := fun s hs ↦
      ((shearDecomp_node_rows_ring_s_pot_3_aux_bridgeXi (g := g) Pr β Cg p
        hpβ R K Nprev hH s hs).2.2.2.2.2.2 j hj l₁ q).1
    exact core _ l₁ 1 c₁ hl1 (by linarith) hcc₁ zero_le_one
        (by have : (0 : ℝ) ≤ p.M := Nat.cast_nonneg _; linarith) hsm hg1 hg2 k
  · obtain ⟨hg1, -, hg2, -⟩ :=
      hP2 p hpβ hN2 R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hamp j hj hjM (j - 1)
          (by omega) l₁ q
    have hsm :=
      fun s hs ↦
          (timeRows_nodeColumn_ring_s_unq_1_aux_sumToSupp Pr β Cg p hpβ R K Nprev hH j (j - 1)
            (by omega) l₁ q s hs).1
    have hCntM : ((j - 1 : ℕ) : ℝ) ≤ p.M + 1 := by
      have : ((j - 1 : ℕ) : ℝ) ≤ (p.M : ℝ) := by exact_mod_cast (show j - 1 ≤ p.M by omega)
      linarith
    exact core _ l₁ ((j - 1 : ℕ) : ℝ) c₂ hl1 (by linarith) hcc₂ (Nat.cast_nonneg _)
        hCntM hsm hg1 hg2 k

/-- Past a threshold in `N`, the perpendicular velocity parts at the node have `a`-th time
derivatives at most `|ν| Cv (log N) ^ Cv (L + b σ) ^ a envScale 1 / N²`. -/
theorem timeRows_nodeColumn_ring_s_unq_1_aux_F12final (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Cv : ℝ, 1 ≤ Cv ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M →
      (∀ P ∈ ({(piece Pr p R Nprev j).om, (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om} : Set
        Analysis.Pres),
        ∀ l₁ ∈ Finset.range (P.L + 1), ∀ (q k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ vPerpCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
          (Icc t₁ B.τ) ∧
        ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦ vParSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦ vParCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ∧
          |iteratedDerivWithin a (fun s ↦
              vPerpSRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k) (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2 ∧
          |iteratedDerivWithin a (fun s ↦
              vPerpCRing g (B.xc s) p.N l₁ (R.X s) (P.g l₁ q s) p.M 0 k) (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cv * Real.log p.N ^ Cv * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) / p.N ^ 2) := by
  obtain ⟨Cv, hCv, Nthr, h⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_F12final' g Pr β Cg hCg
  refine ⟨Cv, hCv, Nthr, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ hamp j hj hjM P hP l₁ hl₁ q k
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    h p hpβ hpN R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ hamp j hj hjM P hP l₁ hl₁ q k
  exact ⟨h1, h2, h3, h4, fun a ha ↦ h5 a (by omega)⟩

/-- Closed form of the node column bound: the Duhamel and source contributions combine into
`C (log N) ^ C (L + b σ) ^ n E N ^ (-1 + β)`. -/
theorem timeRows_nodeColumn_ring_s_unq_4_aux_closedForm (p : Layer.LayerParams) (K : Layer.S4Const)
    (Cg c Crow : ℝ) (hCg : 0 ≤ Cg) (hc : 2 ≤ c) (hCrow : 0 ≤ Crow)
    (hlg : 1 ≤ Real.log p.N) (hTera : K.Tera ≤ p.gauge Cg) (hCR : |K.CR'| ≤ p.gauge Cg)
    {L bσ g S Sω aH aHω νinv γpow Λpow A Θ E : ℝ} (hL1 : 1 ≤ L) (hbσ : 0 ≤ bσ) (hg0 : 0 ≤ g)
    (hS0 : 0 ≤ S) (hSω0 : 0 ≤ Sω)
    (haH0 : 0 ≤ aH) (hν0 : 0 ≤ νinv) (hγ0 : 0 ≤ γpow) (hγ1 : γpow ≤ 1) (hΛ0 : 0 ≤ Λpow)
    (hΛ1 : Λpow ≤ 1)
    (hA0 : 0 ≤ A) (hA5 : A ≤ 5) (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ (c + 1) * (L + bσ)) (hE0 : 0 ≤ E)
    (hS : g * S ≤ Crow * Real.log p.N ^ Crow * E * p.N ^ (-1 + p.β))
    (hSω : νinv * (g * Sω) ≤ Crow * Real.log p.N ^ Crow * E * p.N ^ (-1 + p.β))
    (haH : aH ≤ Crow * Real.log p.N ^ Crow * E * p.N ^ (-1 + p.β))
    (haHω : νinv * aHω ≤ Crow * Real.log p.N ^ Crow * E * p.N ^ (-1 + p.β))
    (m0 n : ℕ) (hn : n ≤ m0 + 1) :
    (K.Tera * (|K.CR'| * g * γpow * (S + νinv * Sω)) + (aH + νinv * aHω) * Λpow) *
      Layer.rowG c n * (A * Θ) ^ n ≤
      (max (4 * Crow * c ^ ((m0 + 3) ^ 2) * (5 * (c + 1)) ^ (m0 + 1)) (2 * Cg + Crow)) *
        Real.log p.N ^
        (max (4 * Crow * c ^ ((m0 + 3) ^ 2) * (5 * (c + 1)) ^ (m0 + 1)) (2 * Cg + Crow)) *
          (L + bσ) ^ n * E * p.N ^ (-1 + p.β) := by
  set lg : ℝ := Real.log p.N with hlgdef
  set W : ℝ := Crow * lg ^ Crow * E * p.N ^ (-1 + p.β) with hW
  set C' : ℝ := max (4 * Crow * c ^ ((m0 + 3) ^ 2) * (5 * (c + 1)) ^ (m0 + 1)) (2 * Cg + Crow)
  have hNpos : 0 < p.N := p.N_pos
  have hlg0 : 0 ≤ lg := by linarith
  have hG : p.gauge Cg = lg ^ Cg := by unfold Layer.LayerParams.gauge; rw [hlgdef]
  have hG1 : 1 ≤ p.gauge Cg := by rw [hG]; exact Real.one_le_rpow hlg hCg
  have hc1 : 1 ≤ c := by linarith
  have hLb0 : 0 ≤ L + bσ := by linarith
  have h1 : K.Tera * (|K.CR'| * g * γpow * (S + νinv * Sω)) ≤ 2 * p.gauge Cg ^ 2 * W := by
    have hin : g * γpow * (S + νinv * Sω) ≤ 2 * W := by
      have e : g * γpow * (S + νinv * Sω) = γpow * (g * S + νinv * (g * Sω)) := by ring
      rw [e]
      calc γpow * (g * S + νinv * (g * Sω)) ≤ 1 * (W + W) :=
            mul_le_mul hγ1 (add_le_add hS hSω) (by positivity) zero_le_one
        _ = 2 * W := by ring
    calc K.Tera * (|K.CR'| * g * γpow * (S + νinv * Sω)) =
          K.Tera * |K.CR'| * (g * γpow * (S + νinv * Sω)) := by ring
      _ ≤ p.gauge Cg * p.gauge Cg * (2 * W) :=
          mul_le_mul (mul_le_mul hTera hCR (abs_nonneg _) (zero_le_one.trans hG1)) hin
            (by positivity) (by positivity)
      _ = 2 * p.gauge Cg ^ 2 * W := by ring
  have h2 : (aH + νinv * aHω) * Λpow ≤ 2 * W := by
    calc (aH + νinv * aHω) * Λpow ≤
          (W + W) * 1 := mul_le_mul (add_le_add haH haHω) hΛ1 hΛ0 (by positivity)
      _ = 2 * W := by ring
  have hbr : K.Tera * (|K.CR'| * g * γpow * (S + νinv * Sω)) + (aH + νinv * aHω) * Λpow ≤
      4 * lg ^ (2 * Cg) * W := by
    have hG2 : p.gauge Cg ^ 2 = lg ^ (2 * Cg) := by
      rw [hG, ← Real.rpow_natCast, ← Real.rpow_mul hlg0]; ring_nf
    have hG21 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hG1
    calc _ ≤ 2 * p.gauge Cg ^ 2 * W + 2 * W := add_le_add h1 h2
      _ ≤ 2 * p.gauge Cg ^ 2 * W + 2 * p.gauge Cg ^ 2 * W := by nlinarith
      _ = 4 * lg ^ (2 * Cg) * W := by rw [hG2]; ring
  have hrow : Layer.rowG c n ≤ c ^ ((m0 + 3) ^ 2) := by
    unfold Layer.rowG; exact pow_le_pow_right₀ hc1 (by nlinarith)
  have hrow0 : 0 ≤ Layer.rowG c n := by unfold Layer.rowG; positivity
  have hAΘ : (A * Θ) ^ n ≤ (5 * (c + 1)) ^ (m0 + 1) * (L + bσ) ^ n := by
    have h1 : A * Θ ≤ (5 * (c + 1)) * (L + bσ) := by
      calc A * Θ ≤ 5 * ((c + 1) * (L + bσ)) := mul_le_mul hA5 hΘ hΘ0 (by norm_num)
        _ = (5 * (c + 1)) * (L + bσ) := by ring
    have h51 : (1 : ℝ) ≤ 5 * (c + 1) := by linarith
    calc (A * Θ) ^ n ≤ ((5 * (c + 1)) * (L + bσ)) ^ n := pow_le_pow_left₀ (mul_nonneg hA0 hΘ0) h1 n
      _ = (5 * (c + 1)) ^ n * (L + bσ) ^ n := mul_pow _ _ _
      _ ≤ (5 * (c + 1)) ^ (m0 + 1) * (L + bσ) ^ n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h51 hn) (pow_nonneg hLb0 _)
  have hcoef : 4 * Crow * c ^ ((m0 + 3) ^ 2) * (5 * (c + 1)) ^ (m0 + 1) ≤ C' := le_max_left _ _
  have hexpo : lg ^ (2 * Cg) * lg ^ Crow ≤ lg ^ C' := by
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < lg)]
    exact Real.rpow_le_rpow_of_exponent_le hlg (le_max_right _ _)
  have hC'0 : 0 ≤ C' := le_trans (by positivity) hcoef
  calc (K.Tera * (|K.CR'| * g * γpow * (S + νinv * Sω)) + (aH + νinv * aHω) * Λpow) *
        Layer.rowG c n * (A * Θ) ^ n
      ≤ (4 * lg ^ (2 * Cg) * W) * c ^ ((m0 + 3) ^ 2) * ((5 * (c + 1)) ^ (m0 + 1) * (L + bσ) ^ n) :=
        mul_le_mul (mul_le_mul hbr hrow hrow0 (by positivity)) hAΘ
          (pow_nonneg (mul_nonneg hA0 hΘ0) _) (by positivity)
    _ = (4 * Crow * c ^ ((m0 + 3) ^ 2) * (5 * (c + 1)) ^ (m0 + 1)) * (lg ^ (2 * Cg) * lg ^ Crow) *
          ((L + bσ) ^ n * E * p.N ^ (-1 + p.β)) := by rw [hW]; ring
    _ ≤ C' * lg ^ C' * ((L + bσ) ^ n * E * p.N ^ (-1 + p.β)) :=
        mul_le_mul (mul_le_mul hcoef hexpo (by positivity) hC'0) le_rfl (by positivity)
          (by positivity)
    _ = C' * lg ^ C' * (L + bσ) ^ n * E * p.N ^ (-1 + p.β) := by ring

end Layer
end Ring
end EulerBlowup
