/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.NodeJets
import EulerBlowup.Layer.Recipe.NodeColumnG4

public import EulerBlowup.Layer.Stage.NodeVorticity.Gradient

/-!
# Proposition 4.9 (iv) at the node

At the node, the gradient of the layer velocity is the rotation `Omega` times the shear of `xi` up
to a small error, and the velocity itself is small (`vLayer_node_bounds_ring`). The velocity of the
pieces is the sum of the recentred packet velocities (`velUpTo_eq_sum_packets`), each small at the
node, so the layer velocity at the node is at most a polylog multiple of `σ_next N ^ (-2 + 3β/2)`
(`norm_vLayer_zero_le`). The node amplitude is bounded by the gauge (`nodeAmp_le_gauge_ring`). The
gradient at the node, `fderiv_vLayer_approx_of_le`, is in
`EulerBlowup.Layer.Stage.NodeVorticity.Gradient`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The realized vorticity is the sum over modes of packets. -/
private theorem prop49_iv_node_ring_s_pot_5_aux_D2a (X : ℝ → R2 → ℝ) (N : ℝ)
    (P : Layer.Pres2) (t : ℝ) :
    Layer.Pres2.realOm X N P t = ∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2,
      Layer.packet N l (X t) (Analysis.slotPhase q) (P.om.g l q t) := by
  funext x
  simp only [Layer.Pres2.realOm, Layer.packet, Layer.phaseΦ, Layer.phiL, Layer.Pres2.phase,
      Finset.sum_apply, mul_assoc]

/-- The recentred velocity law of a finite sum of admissible translated sources is the sum,
pointwise. -/
private theorem prop49_iv_node_ring_s_pot_5_aux_D2b {r₀ : ℝ} {K : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts r₀ K)
    (xc : R2) {ι : Type*} (s : Finset ι) (f : ι → R2 → ℝ)
    (hf : ∀ i ∈ s, Ring3D.AdmSrc r₀ (fun y ↦ f i (y - xc))) (x : R2) :
    KN K xc (∑ i ∈ s, f i) x = ∑ i ∈ s, KN K xc (f i) x := by
  obtain ⟨hsum, -⟩ := velocity_law_finset_sum hK s (fun i ↦ fun y ↦ f i (y - xc)) hf
  have hfun : (fun y ↦ (∑ i ∈ s, f i) (y - xc)) = ∑ i ∈ s, (fun y ↦ f i (y - xc)) := by
    funext y; simp only [Finset.sum_apply]
  unfold KN
  rw [hfun, hsum, Finset.sum_apply]

/-- The packets of the pieces are supported in the disc of radius `R₀ / 2` and admissible after
translation. -/
private theorem prop49_iv_node_ring_s_pot_5_aux_D2c (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (l : ℕ) (q : Fin 2) :
    ContDiff ℝ ∞ (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
      ((piece Pr p R Nprev j).om.g l q t)) ∧
      tsupport (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev j).om.g l q t)) ⊆
        Metric.closedBall (0 : R2) (g.R₀ / 2) ∧
      Ring3D.AdmSrc g.r₀
        (fun y ↦ Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev j).om.g l q t) (y - B.xc t)) := by
  have hph := hH.phase t ht
  have hXs : ContDiff ℝ ∞ (R.X t) := contDiff_of_phaseHypRing _ _ _ _ _ hph.hx
  have hℓ : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    hph.ℓ'_le.trans (by unfold ell0Ring; exact (min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hsup, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  obtain ⟨-, ⟨hs, -⟩, -, -⟩ := piece_smooth_ring Pr p.β Cg p rfl R K Nprev hH j hj t ht l q
  have hzero : ∀ y, y ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev j).om.g l q t) y = 0 := by
    intro y hy
    have : (piece Pr p R Nprev j).om.g l q t y = 0 :=
      image_eq_zero_of_notMem_tsupport fun hh ↦ hy (hseed ((hsup j hj l q).2.1 hh))
    simp [Layer.packet, this]
  have hsm :
      ContDiff ℝ ∞ (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev j).om.g l q t)) := by
    unfold Layer.packet Layer.phaseΦ Layer.phiL
    exact hs.mul (Real.contDiff_cos.comp
        ((contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const))
  have hsub :
      tsupport (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev j).om.g l q t)) ⊆
      Metric.closedBall (0 : R2) (g.R₀ / 2) :=
    (closure_minimal (fun y (hy : _ ≠ 0) ↦ by_contra fun hn ↦
        hy (hzero y fun hb ↦ hn (Metric.ball_subset_closedBall hb)))
          Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_closedBall hℓ)
  exact ⟨hsm, hsub, admSrc_comp_sub_node g (B.xc t) (hH.wf.node_ok t ht) hsm hsub⟩

/-- The velocity of the pieces is the sum over pieces and modes of the recentred packet velocities.
-/
theorem velUpTo_eq_sum_packets (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (x : R2) :
    velUpTo Kop Pr p R Nprev p.M t x =
      ∑ j ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
        ∑ q : Fin 2,
        KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (j + 1)).om.g l q t)) x := by
  unfold velUpTo
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hq : ∀ l : ℕ, ∀ q ∈ (Finset.univ : Finset (Fin 2)), Ring3D.AdmSrc g.r₀
      (fun y ↦ Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev (j + 1)).om.g l q t) (y - B.xc t)) :=
    fun l q _ ↦
      (prop49_iv_node_ring_s_pot_5_aux_D2c g Pr p R K Nprev Cg hH (j + 1) (by omega) t ht l q).2.2
  have hl : ∀ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), Ring3D.AdmSrc g.r₀
      (fun y ↦ (∑ q : Fin 2,
        Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (j + 1)).om.g l q t)) (y
          - B.xc t)) := by
    intro l _
    have h := (velocity_law_finset_sum hK Finset.univ _ (hq l)).2
    have hfun : (∑ q : Fin 2, fun y ↦
        Layer.packet p.N l (R.X t) (Analysis.slotPhase q) ((piece Pr p R Nprev (j + 1)).om.g l q t)
          (y - B.xc t)) =
        fun y ↦ (∑ q : Fin 2,
          Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
            ((piece Pr p R Nprev (j + 1)).om.g l q t)) (y
            - B.xc t) := by
      rfl
    rwa [hfun] at h
  rw [prop49_iv_node_ring_s_pot_5_aux_D2a, prop49_iv_node_ring_s_pot_5_aux_D2b hK (B.xc t) _ _ hl]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact prop49_iv_node_ring_s_pot_5_aux_D2b hK (B.xc t) _ _ (hq l) x

/-- Arithmetic of the packet velocity at the node, ending in
`(|CA| L ^ |CA| + 8 |C3| L ^ |C3| G⁴) X N ^ (-2 + β)`. -/
private theorem prop49_iv_node_ring_s_pot_5_aux_arith2 (N L G X g0 G0 lam hs r s l β CA C3 : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hβ' : β ≤ 1 / 80) (hL : 1 ≤ L) (hG : 1 ≤ G) (hl : 1 ≤ l) (hX : 0 ≤ X)
    (hs01 : 0 ≤ s ∧ s ≤ 1) (hg0 : 0 ≤ g0 ∧ g0 ≤ l * (CA * L ^ CA * X * N ^ (-1 + β)))
    (hG0 : 0 ≤ G0 ∧ G0 ≤ l * (C3 * L ^ C3 * X * N ^ (-β)))
    (hlam : lam = N ^ (2 * β) * G) (hhs : 0 ≤ hs ∧ hs ≤ 4 * G) (hr : 0 ≤ r ∧ r ≤ G) :
    s * g0 / (N * l) + G0 * ((lam + hs + r) / (N * l) ^ 2 + 2 * N * l * (lam / (N * l)) ^ (4 : ℕ)) ≤
      (|CA| * L ^ |CA| + 8 * |C3| * L ^ |C3| * G ^ (4 : ℕ)) * X * N ^ (-2 + β) := by
  have hN0 : 0 < N := by linarith
  have hl0 : 0 < l := by linarith
  have hG0' : 0 ≤ G := by linarith
  have hNl : 0 < N * l := mul_pos hN0 hl0
  have hXN : 0 ≤ X * N ^ (-2 + β) := mul_nonneg hX (Real.rpow_nonneg hN0.le _)
  have hCA : CA * L ^ CA ≤ |CA| * L ^ |CA| :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (max_le (le_abs_self CA) (abs_nonneg CA)) hL
  have hC3 : C3 * L ^ C3 ≤ |C3| * L ^ |C3| :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (max_le (le_abs_self C3) (abs_nonneg C3)) hL
  have hA0 : 0 ≤ |CA| * L ^ |CA| := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have hB0 : 0 ≤ |C3| * L ^ |C3| := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
  have e1 : N ^ (-1 + β) / N = N ^ (-2 + β) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one N, ← Real.rpow_add hN0]
    congr 1; ring
  have e2 : N ^ (-β) * N ^ (2 * β) / N ^ (2 : ℕ) = N ^ (-2 + β) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_natCast N 2, div_eq_mul_inv, ← Real.rpow_neg hN0.le,
      ← Real.rpow_add hN0]
    congr 1; push_cast; ring
  have e3 : N ^ (-β) * N * (N ^ (2 * β)) ^ (4 : ℕ) / N ^ (4 : ℕ) = N ^ (-3 + 7 * β) := by
    rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_natCast N 4, div_eq_mul_inv,
        ← Real.rpow_neg hN0.le,
      ← Real.rpow_add_one hN0.ne' (-β), ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1; push_cast; ring
  have e4 : N ^ (-3 + 7 * β) ≤ N ^ (-2 + β) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have t1 : s * g0 / (N * l) ≤ |CA| * L ^ |CA| * X * N ^ (-2 + β) := by
    have h1 : s * g0 ≤ g0 := by nlinarith [hs01.1, hs01.2, hg0.1]
    have h2 : g0 ≤ l * (|CA| * L ^ |CA| * X * N ^ (-1 + β)) :=
      hg0.2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA hX)
          (Real.rpow_nonneg hN0.le _)) hl0.le)
    calc s * g0 / (N * l) ≤ l * (|CA| * L ^ |CA| * X * N ^ (-1 + β)) / (N * l) :=
          div_le_div_of_nonneg_right (h1.trans h2) hNl.le
      _ = |CA| * L ^ |CA| * X * (N ^ (-1 + β) / N) := by field_simp
      _ = |CA| * L ^ |CA| * X * N ^ (-2 + β) := by rw [e1]
  have hsum : lam + hs + r ≤ 6 * (N ^ (2 * β) * G) := by
    have hN2 : 1 ≤ N ^ (2 * β) := Real.one_le_rpow hN (by linarith)
    have : G ≤ N ^ (2 * β) * G := le_mul_of_one_le_left hG0' hN2
    rw [hlam]; linarith [hhs.2, hr.2]
  have hsum0 : 0 ≤ lam + hs + r := by linarith
  have hG0b : G0 ≤ l * (|C3| * L ^ |C3| * X * N ^ (-β)) :=
    hG0.2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 hX)
        (Real.rpow_nonneg hN0.le _)) hl0.le)
  have t2 : G0 * ((lam + hs + r) / (N * l) ^ 2) ≤ 6 * (|C3| * L ^ |C3|) * G * X * N ^ (-2 + β) := by
    have h1 : G0 * ((lam + hs + r) / (N * l) ^ 2) ≤
        l * (|C3| * L ^ |C3| * X * N ^ (-β)) * (6 * (N ^ (2 * β) * G) / (N * l) ^ 2) :=
      mul_le_mul hG0b (div_le_div_of_nonneg_right hsum (by positivity)) (by positivity)
        (by positivity)
    have h2 : l * (|C3| * L ^ |C3| * X * N ^ (-β)) * (6 * (N ^ (2 * β) * G) / (N * l) ^ 2) =
        6 * (|C3| * L ^ |C3|) * G * X * (N ^ (-β) * N ^ (2 * β) / N ^ (2 : ℕ)) * (1 / l) := by
      field_simp
    have h3 : 6 * (|C3| * L ^ |C3|) * G * X * (N ^ (-β) * N ^ (2 * β) / N ^ (2 : ℕ)) * (1 / l) ≤
        6 * (|C3| * L ^ |C3|) * G * X * (N ^ (-β) * N ^ (2 * β) / N ^ (2 : ℕ)) := by
      have hl1 : 1 / l ≤ 1 := by rw [div_le_one hl0]; exact hl
      have hnn : 0 ≤ 6 * (|C3| * L ^ |C3|) * G * X * (N ^ (-β) * N ^ (2 * β) / N ^ (2 : ℕ)) := by
        positivity
      exact mul_le_of_le_one_right hnn hl1
    rw [e2] at h3 h2
    linarith [h1, h2.le, h2.ge, h3]
  have t3 : G0 * (2 * N * l * (lam / (N * l)) ^ (4 : ℕ)) ≤ 2 * (|C3| * L ^ |C3|) * G ^ (4 : ℕ) * X *
      N ^ (-2 + β) := by
    have h1 : G0 * (2 * N * l * (lam / (N * l)) ^ (4 : ℕ)) ≤
        l * (|C3| * L ^ |C3| * X * N ^ (-β)) * (2 * N * l * (lam / (N * l)) ^ (4 : ℕ)) :=
      mul_le_mul_of_nonneg_right hG0b (by rw [hlam]; positivity)
    have h2 : l * (|C3| * L ^ |C3| * X * N ^ (-β)) * (2 * N * l * (lam / (N * l)) ^ (4 : ℕ)) =
        2 * (|C3| * L ^ |C3|) * G ^ (4 : ℕ) * X *
          (N ^ (-β) * N * (N ^ (2 * β)) ^ (4 : ℕ) / N ^ (4 : ℕ)) *
          (1 / l ^ (2 : ℕ)) := by
      rw [hlam]; field_simp
    have hl2 : 1 / l ^ (2 : ℕ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hl
    have hnn : 0 ≤ 2 * (|C3| * L ^ |C3|) * G ^ (4 : ℕ) * X *
        (N ^ (-β) * N * (N ^ (2 * β)) ^ (4 : ℕ) / N ^ (4 : ℕ)) := by
      positivity
    have h3 := mul_le_of_le_one_right hnn hl2
    rw [e3] at h3 hnn
    have h4 : 2 * (|C3| * L ^ |C3|) * G ^ (4 : ℕ) * X * N ^ (-3 + 7 * β) ≤
        2 * (|C3| * L ^ |C3|) * G ^ (4 : ℕ) * X * N ^ (-2 + β) :=
      mul_le_mul_of_nonneg_left e4 (by positivity)
    rw [e3] at h2
    linarith [h1, h2.le, h3, h4]
  have hG4 : G ≤ G ^ (4 : ℕ) := le_self_pow₀ hG (by norm_num)
  have t2' : 6 * (|C3| * L ^ |C3|) * G * X * N ^ (-2 + β) ≤
      6 * (|C3| * L ^ |C3|) * G ^ (4 : ℕ) * X * N ^ (-2 + β) := by
    have := mul_le_mul_of_nonneg_left hG4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hB0)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hX)
        (Real.rpow_nonneg hN0.le _)
  have htot : s * g0 / (N * l) +
      G0 * ((lam + hs + r) / (N * l) ^ 2 + 2 * N * l * (lam / (N * l)) ^ (4 : ℕ))
      = s * g0 / (N * l) + G0 * ((lam + hs + r) / (N * l) ^ 2) +
        G0 * (2 * N * l * (lam / (N * l)) ^ (4 : ℕ)) := by
    linarith
  rw [htot]
  nlinarith [t1, t2, t3, t2', hA0, hB0, hXN]

/-- Packets of pieces `j ≥ 2` have recentred velocity at the node at most `CJ (2 gauge) ^ e` times a
constant times `ν growth θ_seed N ^ (-2 + β)`. -/
private theorem prop49_iv_node_ring_s_pot_5_aux_pkt2 (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (hjet : ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
      ∀ (xc : R2), g.NodeOK xc →
      ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing g X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (f : R2 → ℝ) (G0 lam : ℝ),
        EnvHypRing g f ℓ' G0 lam (N * l) imax →
        ∀ (K : ℕ), 2 * K + 3 ≤ imax → ∀ (ϑ : ℝ),
          ‖KN Kop xc (Layer.packet N l X ϑ f) 0‖ ≤
            C * (γ + CX) ^ e' *
              (|Real.sin ϑ| * |f 0| / (N * l) +
                G0 * ((lam + hessSize X + g.r₀⁻¹) / (N * l) ^ 2 +
                  (2 * N * l) * (lam / (N * l)) ^ (K + 1)))) :
    ∀ j : ℕ, 2 ≤ j → ∃ Nthr CJ CA C3 : ℝ, ∃ e : ℕ, 0 ≤ CJ ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ‖KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev j).om.g l q t)) 0‖ ≤
          CJ * (2 * p.gauge Cg) ^ e *
            ((|CA| * Real.log p.N ^ |CA| + 8 * |C3| * Real.log p.N ^ |C3| * p.gauge Cg ^ (4 : ℕ)) *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β)) := by
  intro j hj
  obtain ⟨CJ, hCJ0, e, hJ⟩ := hjet 9
  obtain ⟨NthrA, hA⟩ := node_column_ring_s_asm_5_aux_main g Pr β Cg
  obtain ⟨CA, hCA⟩ := hA j hj
  obtain ⟨Nthr3, C3, h3⟩ := piece_om_envHypRing g Pr β Cg hCg 9
  refine ⟨max NthrA Nthr3, CJ, CA, C3, e, hCJ0, ?_⟩
  intro p hpβ hN κ B R K Nprev hH hAmp hjM t ht l q hl
  have hNA : NthrA ≤ p.N := (le_max_left _ _).trans hN
  have hN3 : Nthr3 ≤ p.N := (le_max_right _ _).trans hN
  have hNe : Real.exp 1 ≤ p.N := hH.gauge.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hgauge : 1 ≤ p.gauge Cg := by
    unfold Layer.LayerParams.gauge; exact Real.one_le_rpow hlog hCg
  have hβ0 : 0 < p.β := p.β_pos
  have hph := hH.phase t ht
  have hxc := hH.wf.node_ok t ht
  have hEnv := h3 p hpβ hN3 R K Nprev hH hAmp j (by omega) hjM t ht l q hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hJ' := hJ (B.xc t) hxc (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph p.N hN1 l hl
    ((piece Pr p R Nprev j).om.g l q t) _ _ hEnv 3 (by norm_num) (Analysis.slotPhase q)
  norm_num only [show (3 : ℕ) + 1 = 4 from rfl] at hJ'
  have hnode := (hCA p hpβ hNA R K Nprev hH hAmp (by omega) t ht l q).2
  have hes1 : envScale p R 1 t = R.growth t * p.thetaSeed := by
    unfold envScale; norm_num
  rw [hes1] at hnode
  have hν : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hX : 0 ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) := by
    unfold Layer.LayerParams.thetaSeed
    exact mul_nonneg hν (mul_nonneg (hAmp t ht).1 (Real.rpow_nonneg hNpos.le _))
  have hgt : 0 ≤ R.growth t * p.thetaSeed := by
    unfold Layer.LayerParams.thetaSeed; exact mul_nonneg (hAmp t ht).1 (Real.rpow_nonneg hNpos.le _)
  have hesj : envScale p R j t ≤ R.growth t * p.thetaSeed * p.N ^ (-p.β) := by
    unfold envScale
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) hgt
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith
  have hesj0 : 0 ≤ envScale p R j t := by
    unfold envScale; exact mul_nonneg hgt (Real.rpow_nonneg hNpos.le _)
  have hC3abs : C3 * Real.log p.N ^ C3 ≤ |C3| * Real.log p.N ^ |C3| :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (max_le (le_abs_self _) (abs_nonneg _)) hlog
  have hG0 : B.nu κ p.N * l * (C3 * Real.log p.N ^ C3 * envScale p R j t) ≤
      l * (|C3| * Real.log p.N ^ |C3| *
        (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-p.β)) := by
    have h1 : C3 * Real.log p.N ^ C3 * envScale p R j t ≤
        |C3| * Real.log p.N ^ |C3| * (R.growth t * p.thetaSeed * p.N ^ (-p.β)) :=
      (mul_le_mul_of_nonneg_right hC3abs hesj0).trans
        (mul_le_mul_of_nonneg_left hesj
            (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)))
    calc B.nu κ p.N * l * (C3 * Real.log p.N ^ C3 * envScale p R j t)
        ≤ B.nu κ p.N * l * (|C3| * Real.log p.N ^ |C3| *
          (R.growth t * p.thetaSeed * p.N ^ (-p.β))) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hν (by linarith))
      _ = l * (|C3| * Real.log p.N ^ |C3| *
          (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-p.β)) := by
          linarith
  have hg0 : |(piece Pr p R Nprev j).om.g l q t 0| ≤
      l * (CA * Real.log p.N ^ CA *
        (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-1 + p.β)) := by
    linarith
  have hhess : hessSize (R.X t) ≤ 4 * K.CX := node_column_ring_s_asm_3_aux_hess g hph
  have hhess0 : 0 ≤ hessSize (R.X t) := by
    unfold hessSize; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCX : K.CX ≤ p.gauge Cg := hH.gauge.CX
  have hγ : p.gammaStar ≤ p.gauge Cg := hH.gauge.gammaStar
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hCX0 : 0 < K.CX := hph.CX_pos
  have hr0 : 0 ≤ g.r₀⁻¹ := inv_nonneg.mpr g.r₀_pos.le
  have harith := prop49_iv_node_ring_s_pot_5_aux_arith2 p.N (Real.log p.N) (p.gauge Cg)
    (B.nu κ p.N * (R.growth t * p.thetaSeed)) (|(piece Pr p R Nprev j).om.g l q t 0|)
    (B.nu κ p.N * l * (C3 * Real.log p.N ^ C3 * envScale p R j t)) (p.N ^ (2 * p.β) * p.gauge Cg)
    (hessSize (R.X t)) g.r₀⁻¹ (|Real.sin (Analysis.slotPhase q)|) l p.β CA |C3|
    hN1 hβ0 p.β_le hlog hgauge hl1 hX ⟨abs_nonneg _, Real.abs_sin_le_one _⟩ ⟨abs_nonneg _, hg0⟩
    ⟨hEnv.G0_nonneg, by simpa only [abs_abs] using hG0⟩ rfl ⟨hhess0, hhess.trans (by linarith)⟩
      ⟨hr0, hH.r0_gauge.2⟩
  simp only [abs_abs] at harith
  have hpre : (p.gammaStar + K.CX) ^ e ≤ (2 * p.gauge Cg) ^ e :=
    pow_le_pow_left₀ (by linarith) (by linarith) e
  have hbr0 : 0 ≤ |Real.sin (Analysis.slotPhase q)| * |(piece Pr p R Nprev j).om.g l q t
      0| / (p.N * l) +
      B.nu κ p.N * l * (C3 * Real.log p.N ^ C3 * envScale p R j t) *
        ((p.N ^ (2 * p.β) * p.gauge Cg + hessSize (R.X t) + g.r₀⁻¹) / (p.N * l) ^ 2 +
          2 * p.N * l * (p.N ^ (2 * p.β) * p.gauge Cg / (p.N * l)) ^ (4 : ℕ)) := by
    have := hEnv.G0_nonneg
    positivity
  calc ‖KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev j).om.g l q t)) 0‖
      ≤ CJ * (p.gammaStar + K.CX) ^ e *
          (|Real.sin (Analysis.slotPhase q)| * |(piece Pr p R Nprev j).om.g l q t 0| / (p.N * l) +
            B.nu κ p.N * l * (C3 * Real.log p.N ^ C3 * envScale p R j t) *
              ((p.N ^ (2 * p.β) * p.gauge Cg + hessSize (R.X t) + g.r₀⁻¹) / (p.N * l) ^ 2 +
                2 * p.N * l * (p.N ^ (2 * p.β) * p.gauge Cg / (p.N * l)) ^ (4 : ℕ))) := hJ'
    _ ≤ CJ * (2 * p.gauge Cg) ^ e *
          ((|CA| * Real.log p.N ^ |CA| + 8 * |C3| * Real.log p.N ^ |C3| * p.gauge Cg ^ (4 : ℕ)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpre hCJ0) harith hbr0 (by positivity)

/-- Absorbing the constants of `prop49_iv_node_ring_s_pot_5_aux_pkt2` into one `C L ^ C`. -/
private theorem prop49_iv_node_ring_s_pot_5_aux_absorb (L Cg CJ CA C3 : ℝ) (e : ℕ)
    (hL : 1 ≤ L) (hCg : 0 ≤ Cg)
    (hCJ : 0 ≤ CJ) :
    CJ * (2 * L ^ Cg) ^ e * (|CA| * L ^ |CA| + 8 * |C3| * L ^ |C3| * (L ^ Cg) ^ (4 : ℕ)) ≤
      (CJ * 2 ^ e * (|CA| + 8 * |C3|) + (Cg * e + |CA| + |C3| + 4 * Cg) + 1) *
        L ^ (CJ * 2 ^ e * (|CA| + 8 * |C3|) + (Cg * e + |CA| + |C3| + 4 * Cg) + 1) := by
  set D : ℝ := CJ * 2 ^ e * (|CA| + 8 * |C3|) + (Cg * e + |CA| + |C3| + 4 * Cg) + 1 with hD
  have hL0 : 0 < L := by linarith
  have hA : 0 ≤ |CA| := abs_nonneg _
  have hB : 0 ≤ |C3| := abs_nonneg _
  have h2e : (0 : ℝ) ≤ 2 ^ e := by positivity
  have hcoef : 0 ≤ CJ * 2 ^ e * (|CA| + 8 * |C3|) := by positivity
  have hexp : 0 ≤ Cg * e + |CA| + |C3| + 4 * Cg := by positivity
  have hD1 : CJ * 2 ^ e * (|CA| + 8 * |C3|) ≤ D := by rw [hD]; linarith
  have hLD : 0 ≤ L ^ D := Real.rpow_nonneg hL0.le _
  have m1 : (2 * L ^ Cg) ^ e * L ^ |CA| = 2 ^ e * L ^ (Cg * e + |CA|) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hL0.le, Real.rpow_add hL0]; ring
  have m2 : (2 * L ^ Cg) ^ e * (L ^ |C3| * (L ^ Cg) ^ (4 : ℕ)) =
      2 ^ e * L ^ (Cg * e + |C3| + 4 * Cg) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_mul_natCast hL0.le, Real.rpow_add hL0,
      Real.rpow_add hL0]; push_cast; ring_nf
  have x1 : L ^ (Cg * e + |CA|) ≤ L ^ D :=
    Real.rpow_le_rpow_of_exponent_le hL (by rw [hD]; nlinarith [hcoef, hB, hCg])
  have x2 : L ^ (Cg * e + |C3| + 4 * Cg) ≤ L ^ D :=
    Real.rpow_le_rpow_of_exponent_le hL (by rw [hD]; nlinarith [hcoef, hA])
  have lhs : CJ * (2 * L ^ Cg) ^ e * (|CA| * L ^ |CA| + 8 * |C3| * L ^ |C3| * (L ^ Cg) ^ (4 : ℕ)) =
      CJ * |CA| * (2 ^ e * L ^ (Cg * e + |CA|)) +
        CJ * (8 * |C3|) * (2 ^ e * L ^ (Cg * e + |C3| + 4 * Cg)) := by
    grind
  rw [lhs]
  have y1 : CJ * |CA| * (2 ^ e * L ^ (Cg * e + |CA|)) ≤ CJ * |CA| * (2 ^ e * L ^ D) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x1 h2e) (mul_nonneg hCJ hA)
  have y2 : CJ * (8 * |C3|) * (2 ^ e * L ^ (Cg * e + |C3| + 4 * Cg)) ≤
      CJ * (8 * |C3|) * (2 ^ e * L ^ D) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left x2 h2e) (by positivity)
  have y4 : CJ * 2 ^ e * (|CA| + 8 * |C3|) * L ^ D ≤ D * L ^ D := mul_le_mul_of_nonneg_right hD1 hLD
  linarith

/-- The packet of the zero envelope has zero velocity. -/
theorem KN_packet_zero {r₀ : ℝ} {K : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts r₀ K) (xc : R2) (N : ℝ) (l : ℕ) (X : R2 → ℝ) (ϑ : ℝ) (x : R2) :
    KN K xc (Layer.packet N l X ϑ (fun _ ↦ 0)) x = 0 := by
  have hp : (fun y ↦ Layer.packet N l X ϑ (fun _ ↦ (0 : ℝ)) (y - xc)) = (0 : R2 → ℝ) := by
    funext y; simp [Layer.packet]
  have h0 := hK.linear 0 0 0 0 (admSrc_zero r₀)
      (admSrc_zero r₀)
  simp only [smul_zero, add_zero, zero_smul] at h0
  unfold KN
  rw [hp, h0]
  rfl

/-- Every packet of every piece has recentred velocity at the node at most
`C (log N) ^ C ν growth θ_seed N ^ (-2 + β)`. -/
private theorem prop49_iv_node_ring_s_pot_5_aux_pkt2' (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (hjet : ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
      ∀ (xc : R2), g.NodeOK xc →
      ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing g X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (f : R2 → ℝ) (G0 lam : ℝ),
        EnvHypRing g f ℓ' G0 lam (N * l) imax →
        ∀ (K : ℕ), 2 * K + 3 ≤ imax → ∀ (ϑ : ℝ),
          ‖KN Kop xc (Layer.packet N l X ϑ f) 0‖ ≤
            C * (γ + CX) ^ e' *
              (|Real.sin ϑ| * |f 0| / (N * l) +
                G0 * ((lam + hessSize X + g.r₀⁻¹) / (N * l) ^ 2 +
                  (2 * N * l) * (lam / (N * l)) ^ (K + 1)))) :
    ∀ j : ℕ, 2 ≤ j → ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ‖KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev j).om.g l q t)) 0‖ ≤
          C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) := by
  intro j hj
  obtain ⟨Nthr, CJ, CA, C3, e, hCJ0, h⟩ :=
    prop49_iv_node_ring_s_pot_5_aux_pkt2 g Kop Pr β Cg hCg hjet j hj
  set D : ℝ := CJ * 2 ^ e * (|CA| + 8 * |C3|) + (Cg * e + |CA| + |C3| + 4 * Cg) + 1 with hD
  refine ⟨Nthr, D, by rw [hD]; positivity, ?_⟩
  intro p hpβ hN κ B R K Nprev hH hAmp hjM t ht l q hl
  have hb := h p hpβ hN R K Nprev hH hAmp hjM t ht l q hl
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hX : 0 ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) := by
    have hν : 0 ≤ B.nu κ p.N := by
      change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
    unfold Layer.LayerParams.thetaSeed
    exact mul_nonneg hν (mul_nonneg (hAmp t ht).1 (Real.rpow_nonneg hNpos.le _))
  have habs := prop49_iv_node_ring_s_pot_5_aux_absorb (Real.log p.N) Cg CJ CA C3 e hlog hCg hCJ0
  rw [← hD] at habs
  have hg : p.gauge Cg = Real.log p.N ^ Cg := rfl
  rw [hg] at hb
  calc _ ≤ _ := hb
    _ = CJ * (2 * Real.log p.N ^ Cg) ^ e *
          (|CA| * Real.log p.N ^ |CA| + 8 * |C3| * Real.log p.N ^ |C3| *
            (Real.log p.N ^ Cg) ^ (4 : ℕ)) *
          ((B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β)) := by ring
    _ ≤ D * Real.log p.N ^ D * ((B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β)) :=
        mul_le_mul_of_nonneg_right habs (mul_nonneg hX (Real.rpow_nonneg hNpos.le _))
    _ = D * Real.log p.N ^ D * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^
        (-2 + p.β) := by ring

/-- The layer velocity at the node is at most `C (log N) ^ C ν growth θ_seed N ^ (-2 + β)`. -/
theorem nvl_s_lit3_5_auxp_site_vel_X (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀)
    (hjet : ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
      ∀ (xc : R2), g.NodeOK xc →
      ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing g X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (f : R2 → ℝ) (G0 lam : ℝ),
        EnvHypRing g f ℓ' G0 lam (N * l) imax →
        ∀ (K : ℕ), 2 * K + 3 ≤ imax → ∀ (ϑ : ℝ),
          ‖KN Kop xc (Layer.packet N l X ϑ f) 0‖ ≤
            C * (γ + CX) ^ e' *
              (|Real.sin ϑ| * |f 0| / (N * l) +
                G0 * ((lam + hessSize X + g.r₀⁻¹) / (N * l) ^ 2 +
                  (2 * N * l) * (lam / (N * l)) ^ (K + 1))))
    (hP1 : ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → ∀ t ∈ Icc B.tIn B.τ,
        ‖KN Kop (B.xc t) (Layer.packet p.N 1 (R.X t) (Analysis.slotPhase 0)
          ((piece Pr p R Nprev 1).om.g 1 0 t)) 0‖ ≤
          C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β))
    (hoff : ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
      (R : NodeRecipeKin κ p.M B) (Nprev : ℝ)
      (l : ℕ) (q : Fin 2), ¬ (l = 1 ∧ q = 0) → ∀ (t : ℝ) (x : R2),
        (piece Pr p R Nprev 1).om.g l q t x = 0) :
    ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖vLayer Kop Pr p R Nprev χ₀ t 0‖ ≤
          C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, le_rfl, fun p hpβ _ ↦ ?_⟩
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨N1, C1, h1⟩ := hP1
  have h2 : ∀ j : ℕ, ∃ Nthr C : ℝ, 2 ≤ j →
      (0 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ‖KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev j).om.g l q t)) 0‖ ≤
          C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β)) := by
    intro j
    by_cases hj : 2 ≤ j
    · obtain ⟨Nthr, C, hC⟩ := prop49_iv_node_ring_s_pot_5_aux_pkt2' g Kop Pr β Cg hCg hjet j hj
      exact ⟨Nthr, C, fun _ ↦ hC⟩
    · exact ⟨0, 0, fun h ↦ absurd h hj⟩
  choose Nf Cf hf using h2
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Cbig : ℝ := ∑ j ∈ Finset.range (Mβ + 2), |Cf j|
  set Nbig : ℝ := ∑ j ∈ Finset.range (Mβ + 2), |Nf j|
  have hCbig0 : 0 ≤ Cbig := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCle : ∀ j ≤ Mβ + 1, Cf j ≤ Cbig := fun j hj ↦
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j' ↦ |Cf j'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (by omega)))
  have hNle : ∀ j ≤ Mβ + 1, Nf j ≤ Nbig := fun j hj ↦
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j' ↦ |Nf j'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (by omega)))
  obtain ⟨Cχ, hCχ0, hCχ⟩ := layer_node_census_s_cyl_3_xP5_corr_d g hK χ₀ hχ
  obtain ⟨Nc, hc⟩ := corrector_small_N g Pr β Cg hCg 3
  set Call : ℝ := |C1| + Cbig + 1 with hCall
  have hCall0 : 0 ≤ Call := by rw [hCall]; positivity
  set Tβ : ℝ := (Mβ : ℝ) * ((2 : ℝ) ^ Mβ + 1) * 2 with hTβ
  have hTβ0 : 0 ≤ Tβ := by rw [hTβ]; positivity
  set Cfin : ℝ := (Tβ * Call + Cχ) + Call with hCfin
  refine ⟨max (max N1 Nbig) Nc, Cfin,
      add_nonneg (add_nonneg (mul_nonneg hTβ0 hCall0) hCχ0) hCall0, ?_⟩
  intro p hpβ hN κ B R K Nprev hH hAmp t ht
  have hN1' : N1 ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNb : Nbig ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNc : Nc ≤ p.N := (le_max_right _ _).trans hN
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hNe : Real.exp 1 ≤ p.N := hH.gauge.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hxc := hH.wf.node_ok t ht
  set X : ℝ := B.nu κ p.N * (R.growth t * p.thetaSeed) with hXdef
  have hX : 0 ≤ X := by
    have hν : 0 ≤ B.nu κ p.N := by
      change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
    rw [hXdef]; unfold Layer.LayerParams.thetaSeed
    exact mul_nonneg hν (mul_nonneg (hAmp t ht).1 (Real.rpow_nonneg hNpos.le _))
  set b : ℝ := Call * Real.log p.N ^ Call * X * p.N ^ (-2 + p.β) with hb
  have hLC : 0 ≤ Real.log p.N ^ Call := Real.rpow_nonneg (by linarith) _
  have hNp : 0 ≤ p.N ^ (-2 + p.β) := Real.rpow_nonneg hNpos.le _
  have hb0 : 0 ≤ b := by rw [hb]; exact mul_nonneg (mul_nonneg (mul_nonneg hCall0 hLC) hX) hNp
  have hterm : ∀ j ∈ Finset.range p.M, ∀ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
      ∀ q : Fin 2,
      ‖KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev (j + 1)).om.g l q t)) 0‖ ≤ b := by
    intro j hj l _ q
    have hjM : j + 1 ≤ p.M := by have := Finset.mem_range.mp hj; omega
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hlq : l = 1 ∧ q = 0
      · obtain ⟨rfl, rfl⟩ := hlq
        have hm := h1 p hpβ hN1' R K Nprev hH hAmp t ht
        refine hm.trans ?_
        rw [hb]
        have hmono : C1 * Real.log p.N ^ C1 ≤ Call * Real.log p.N ^ Call :=
          BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le
            (max_le (by rw [hCall]; linarith [le_abs_self C1]) hCall0) hlog
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hX) hNp
      · have hz : (piece Pr p R Nprev 1).om.g l q t = fun _ ↦ 0 := funext (hoff p R Nprev l q hlq t)
        rw [show (0 : ℕ) + 1 = 1 from rfl, hz,
            KN_packet_zero hK, norm_zero]
        exact hb0
    · have hj2 : 2 ≤ j + 1 := by omega
      by_cases hl0 : l = 0
      · subst hl0
        have hz : (piece Pr p R Nprev (j + 1)).om.g 0 q t = fun _ ↦ 0 :=
          (piece_bands_ring Pr p R Nprev (j + 1) (by omega)).2.2.2.2.2.1 q t
        rw [hz, KN_packet_zero hK, norm_zero]
        exact hb0
      · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
        obtain ⟨_, hfj⟩ := hf (j + 1) hj2
        have hNj : Nf (j + 1) ≤ p.N := (hNle (j + 1) (by omega)).trans hNb
        have hm := hfj p hpβ hNj R K Nprev hH hAmp hjM t ht l q hl1
        refine hm.trans ?_
        rw [hb]
        have hmono : Cf (j + 1) * Real.log p.N ^ Cf (j + 1) ≤ Call * Real.log p.N ^ Call :=
          BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le
            (max_le ((hCle (j + 1) (by omega)).trans (by rw [hCall]; linarith [abs_nonneg C1]))
              hCall0) hlog
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hX) hNp
  have hsum : ‖velUpTo Kop Pr p R Nprev p.M t 0‖ ≤ Tβ * b := by
    rw [velUpTo_eq_sum_packets g Kop hK Pr p R K Nprev Cg hH t ht 0]
    refine (norm_sum_le _ _).trans ?_
    have hinner : ∀ j ∈ Finset.range p.M,
        ‖∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
            KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
              ((piece Pr p R Nprev (j + 1)).om.g l q t)) 0‖ ≤
          ((2 : ℝ) ^ Mβ + 1) * 2 * b := by
      intro j hj
      have hjM : j + 1 ≤ Mβ := by have := Finset.mem_range.mp hj; omega
      refine (norm_sum_le _ _).trans ?_
      have hq : ∀ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
          ‖∑ q : Fin 2, KN Kop (B.xc t)
              (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
                ((piece Pr p R Nprev (j + 1)).om.g l q t))
                0‖ ≤ 2 * b := by
        intro l hl
        refine (norm_sum_le _ _).trans ?_
        calc ∑ q : Fin 2, ‖KN Kop (B.xc t)
                (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
                  ((piece Pr p R Nprev (j + 1)).om.g l q t)) 0‖
            ≤ ∑ _q : Fin 2, b := Finset.sum_le_sum fun q _ ↦ hterm j hj l hl q
          _ = 2 * b := by simp [Finset.sum_const]
      calc ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
            ‖∑ q : Fin 2, KN Kop (B.xc t)
              (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
                ((piece Pr p R Nprev (j + 1)).om.g l q t)) 0‖
          ≤ ∑ _l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), 2 * b :=
            Finset.sum_le_sum hq
        _ = (((piece Pr p R Nprev (j + 1)).om.L + 1 : ℕ) : ℝ) * (2 * b) := by norm_num
        _ ≤ ((2 : ℝ) ^ Mβ + 1) * (2 * b) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have hL := (piece_bands_ring Pr p R Nprev (j + 1) (by omega)).2.1
            have hpow : (2 : ℝ) ^ (j + 1) ≤ 2 ^ Mβ := pow_le_pow_right₀ (by norm_num) hjM
            have : (((piece Pr p R Nprev (j + 1)).om.L : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by
              exact_mod_cast hL
            push_cast; linarith
        _ = ((2 : ℝ) ^ Mβ + 1) * 2 * b := by ring
    calc ∑ j ∈ Finset.range p.M, ‖∑ l ∈
          Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
            KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
              ((piece Pr p R Nprev (j + 1)).om.g l q t)) 0‖
        ≤ ∑ _j ∈ Finset.range p.M, ((2 : ℝ) ^ Mβ + 1) * 2 * b := Finset.sum_le_sum hinner
      _ = (p.M : ℝ) * (((2 : ℝ) ^ Mβ + 1) * 2 * b) := by simp [Finset.sum_const, Finset.card_range]
      _ = Tβ * b := by rw [hM, hTβ]; ring
  have hcorr : ‖corrCoeffN Pr p R Nprev t • corrVelR Kop B χ₀ t 0‖ ≤ Cχ * X * p.N ^ (-2 + p.β) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcc := (hc p hpβ hNc R K Nprev hH hAmp t ht).1
    have hv : ‖corrVelR Kop B χ₀ t 0‖ ≤ Cχ := by
      unfold corrVelR velFormRing; exact hCχ (B.xc t) hxc 0 (by rw [norm_zero]; linarith [g.R₀_pos])
    have h3 : p.N ^ (-((3 : ℕ) : ℝ)) ≤ p.N ^ (-2 + p.β) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith [p.β_pos])
    calc |corrCoeffN Pr p R Nprev t| * ‖corrVelR Kop B χ₀ t 0‖
        ≤ (X * p.N ^ (-((3 : ℕ) : ℝ))) * Cχ := mul_le_mul hcc hv (norm_nonneg _)
            (mul_nonneg hX (Real.rpow_nonneg hNpos.le _))
      _ ≤ (X * p.N ^ (-2 + p.β)) * Cχ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hX) hCχ0
      _ = Cχ * X * p.N ^ (-2 + p.β) := by ring
  have hsplit := vLayer_eq g Kop hK Pr p R K Nprev Cg χ₀ hχ hH t ht 0
  have hstep1 : ‖vLayer Kop Pr p R Nprev χ₀ t 0‖ ≤ (Tβ * Call + Cχ) * Real.log p.N ^ Call *
      (X * p.N ^ (-2 + p.β)) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hCχ' : Cχ * X * p.N ^ (-2 + p.β) ≤ Cχ * Real.log p.N ^ Call * (X * p.N ^ (-2 + p.β)) := by
      have : Cχ ≤ Cχ * Real.log p.N ^ Call :=
        le_mul_of_one_le_right hCχ0 (Real.one_le_rpow hlog hCall0)
      calc Cχ * X * p.N ^ (-2 + p.β) = Cχ * (X * p.N ^ (-2 + p.β)) := by ring
        _ ≤ Cχ * Real.log p.N ^ Call * (X * p.N ^ (-2 + p.β)) :=
            mul_le_mul_of_nonneg_right this (mul_nonneg hX hNp)
    have hT' : Tβ * b = Tβ * Call * Real.log p.N ^ Call * (X * p.N ^ (-2 + p.β)) := by rw [hb]; ring
    calc ‖velUpTo Kop Pr p R Nprev p.M t 0‖ + ‖corrCoeffN Pr p R Nprev t • corrVelR Kop B χ₀ t 0‖
        ≤ Tβ * b + Cχ * X * p.N ^ (-2 + p.β) := add_le_add hsum hcorr
      _ ≤ Tβ * Call * Real.log p.N ^ Call * (X * p.N ^ (-2 + p.β)) +
            Cχ * Real.log p.N ^ Call * (X * p.N ^ (-2 + p.β)) := by rw [hT']; linarith
      _ = (Tβ * Call + Cχ) * Real.log p.N ^ Call * (X * p.N ^ (-2 + p.β)) := by ring
  have hcoef0 : 0 ≤ (Tβ * Call + Cχ) := add_nonneg (mul_nonneg hTβ0 hCall0) hCχ0
  have hmono : (Tβ * Call + Cχ) * Real.log p.N ^ Call ≤ Cfin * Real.log p.N ^ Cfin := by
    have hle1 : Tβ * Call + Cχ ≤ Cfin := by rw [hCfin]; linarith
    have hle2 : Call ≤ Cfin := by rw [hCfin]; linarith
    have hCfin0 : 0 ≤ Cfin := hCall0.trans hle2
    calc (Tβ * Call + Cχ) * Real.log p.N ^ Call ≤ Cfin * Real.log p.N ^ Call :=
          mul_le_mul_of_nonneg_right hle1 hLC
      _ ≤ Cfin * Real.log p.N ^ Cfin :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog hle2) hCfin0
  calc ‖vLayer Kop Pr p R Nprev χ₀ t 0‖
      ≤ (Tβ * Call + Cχ) * Real.log p.N ^ Call * (X * p.N ^ (-2 + p.β)) := hstep1
    _ ≤ Cfin * Real.log p.N ^ Cfin * (X * p.N ^ (-2 + p.β)) :=
      mul_le_mul_of_nonneg_right hmono (mul_nonneg hX hNp)
    _ = Cfin * Real.log p.N ^ Cfin * X * p.N ^ (-2 + p.β) := by ring

/-- The layer velocity at the node is at most `C (log N) ^ C σ_next N ^ (-2 + 3β/2)`. -/
theorem norm_vLayer_zero_le (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) (Cσ : ℝ) (hCσ : 1 ≤ Cσ)
    (hjet : ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
      ∀ (xc : R2), g.NodeOK xc →
      ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing g X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (f : R2 → ℝ) (G0 lam : ℝ),
        EnvHypRing g f ℓ' G0 lam (N * l) imax →
        ∀ (K : ℕ), 2 * K + 3 ≤ imax → ∀ (ϑ : ℝ),
          ‖KN Kop xc (Layer.packet N l X ϑ f) 0‖ ≤
            C * (γ + CX) ^ e' *
              (|Real.sin ϑ| * |f 0| / (N * l) +
                G0 * ((lam + hessSize X + g.r₀⁻¹) / (N * l) ^ 2 +
                  (2 * N * l) * (lam / (N * l)) ^ (K + 1))))
    (hP1 : ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → ∀ t ∈ Icc B.tIn B.τ,
        ‖KN Kop (B.xc t) (Layer.packet p.N 1 (R.X t) (Analysis.slotPhase 0)
          ((piece Pr p R Nprev 1).om.g 1 0 t)) 0‖ ≤
          C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β))
    (hP2 : ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
      (K : Layer.S4Const)
      (Nprev T : ℝ), RecipeHyp p R K Nprev Cg → AmpBound p R → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T →
      T ≤ B.τ → ∀ t ∈ Icc B.tIn B.τ,
        B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-2 + p.β) ≤
          Cσ * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 3 * p.β / 2))
    (hoff : ∀ (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
      (R : NodeRecipeKin κ p.M B) (Nprev : ℝ)
      (l : ℕ) (q : Fin 2), ¬ (l = 1 ∧ q = 0) → ∀ (t : ℝ) (x : R2),
        (piece Pr p R Nprev 1).om.g l q t x = 0) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
      (Nprev tv T δ : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → HabSelDip R tv T δ → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T → T ≤ B.τ →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖vLayer Kop Pr p R Nprev χ₀ t 0‖ ≤
          C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 3 * p.β / 2) := by
  obtain ⟨Nthr, C, hC0, h⟩ := nvl_s_lit3_5_auxp_site_vel_X g Kop hK Pr β Cg hCg χ₀ hχ hjet hP1 hoff
  refine ⟨Nthr, Cσ * C, ?_⟩
  intro p hpβ hpN κ B R K Nprev tv T δ hH hA _ hΛ hT1 hT2 t ht
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hL0 : 0 ≤ C * Real.log p.N ^ C :=
    mul_nonneg hC0 (Real.rpow_nonneg (zero_le_one.trans hlog) C)
  have hS0 : 0 ≤ sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 3 * p.β / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Real.exp_pos _).le _)
  have hCC : C ≤ Cσ * C := le_mul_of_one_le_left hC0 hCσ
  calc _ ≤ C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-2 + p.β) :=
        h p hpβ hpN R K Nprev hH hA t ht
    _ = C * Real.log p.N ^ C *
        (B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-2 + p.β)) := by ring
    _ ≤ C * Real.log p.N ^ C * (Cσ * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 3 * p.β / 2)) :=
        mul_le_mul_of_nonneg_left (hP2 p R K Nprev T hH hA hΛ hT1 hT2 t ht) hL0
    _ = Cσ * C * Real.log p.N ^ C *
        (sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 3 * p.β / 2)) := by ring
    _ ≤ Cσ * C * Real.log p.N ^ (Cσ * C) *
        (sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 3 * p.β / 2)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hC0.trans hCC)) hS0
        exact Real.rpow_le_rpow_of_exponent_le hlog hCC
    _ = Cσ * C * Real.log p.N ^ (Cσ * C) * sigmaNext κ Pr p R Nprev T * p.N ^
        (-2 + 3 * p.β / 2) := by ring

/-- Proposition 4.9 (iv) at the node on the ring: past a threshold in `N`, after the landing time
`T` the layer velocity gradient at the node is minus the shear `Ω shear(ξ)` up to
`C (log N) ^ C σ_next N ^ (-3β/2)`, and at every time the layer velocity at the node is at most
`C (log N) ^ C σ_next N ^ (-2 + 3β/2)`. -/
theorem vLayer_node_bounds_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
      (Nprev tv T δ : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → HabSelDip R tv T δ → ReadsOffLambdaR p R T →
      B.tIn + Nprev⁻¹ ≤ T → T ≤ B.τ →
      (∀ t ∈ Icc T B.τ,
        ‖fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) 0 +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t)‖ ≤
          C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (-(3 * p.β / 2))) ∧
      (∀ t ∈ Icc B.tIn B.τ,
        ‖vLayer Kop Pr p R Nprev χ₀ t 0‖ ≤
          C * Real.log p.N ^ C * sigmaNext κ Pr p R Nprev T * p.N ^ (-2 + 3 * p.β / 2)) := by
  obtain ⟨N1, C1, h1⟩ := fderiv_vLayer_approx_of_le g Kop hK Pr β Cg hCg χ₀ hχ
  obtain ⟨N2, C2, h2⟩ := norm_vLayer_zero_le g Kop hK Pr β Cg hCg χ₀ hχ
      96 (by norm_num)
    (ivnd_s_lit3_5_aux_hjet g Kop hK) (norm_KN_main_packet_zero_le g Kop hK Pr β Cg hCg)
    (fun p {κ} {B} R K Nprev T hH hA hΛ h1 h2 t ht ↦ by
      have hs := nu_growth_le_sigmaNext Pr p R K Nprev Cg T hH hA hΛ h1 h2 t ht
      exact hs)
    (fun p {κ} {B} R Nprev l q h t x ↦
          (layer_node_census_s_cyl_3_xL5_main_coef Pr p R Nprev t x).2.1 l q
          (fun heq ↦ h (Prod.mk.inj heq)))
  refine ⟨max N1 N2, max (max C1 C2) 0, ?_⟩
  intro p hpβ hpN κ B R K Nprev tv T δ hH hA hsel hΛ hramp hTτ
  have hN1' : N1 ≤ p.N := (le_max_left _ _).trans hpN
  have hN2' : N2 ≤ p.N := (le_max_right _ _).trans hpN
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hσ0 : 0 ≤ sigmaNext κ Pr p R Nprev T := Real.sqrt_nonneg _
  have hNpos : 0 < p.N := p.N_pos
  have hCL1 : C1 * Real.log p.N ^ C1 ≤ max (max C1 C2) 0 * Real.log p.N ^ (max (max C1 C2) 0) :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (max_le_max (le_max_left _ _) le_rfl) hlog
  have hCL2 : C2 * Real.log p.N ^ C2 ≤ max (max C1 C2) 0 * Real.log p.N ^ (max (max C1 C2) 0) :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (max_le_max (le_max_right _ _) le_rfl) hlog
  constructor
  · intro t ht
    refine (h1 p hpβ hN1' R K Nprev tv T δ hH hA hsel hΛ hramp hTτ t ht).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL1 hσ0)
        (Real.rpow_nonneg hNpos.le _)
  · intro t ht
    refine (h2 p hpβ hN2' R K Nprev tv T δ hH hA hsel hΛ hramp hTτ t ht).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL2 hσ0)
        (Real.rpow_nonneg hNpos.le _)

/-- The displaced site jets of every packet of the pieces, with the constants of the node census. -/
theorem layer_node_census_s_cyl_3_aux_inst (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (K : ℕ) :
    ∃ Nthr C₁ C₃ : ℝ, ∃ e : ℕ, 0 ≤ C₁ ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K' Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l → ∀ d : ℝ, 0 ≤ d →
        d ≤ p.gammaStar * p.ell →
        DisplacedSiteJets g Kop (B.xc t) (R.X t) p.N l (Analysis.slotPhase q)
          ((piece Pr p R Nprev j).om.g l q t)
          (p.N ^ (2 * p.β) * p.gauge Cg)
          (C₁ * (p.gammaStar + K'.CX) ^ e *
            (B.nu κ p.N * l * (C₃ * Real.log p.N ^ C₃ * envScale p R j t)))
          (C₁ * (p.gammaStar + K'.CX) ^ e)
          ((2 * p.N * l) * ((p.N ^ (2 * p.β) * p.gauge Cg) / (p.N * l)) ^ (K + 1)) d
          (2 * K + 4) (2 * K + 4 - 2 * K - 2) := by
  obtain ⟨C₁, hC₁, e, hJ⟩ := displacedSiteJets_ring g Kop hK (2 * K + 4)
  obtain ⟨Nthr₃, C₃, hD3⟩ := piece_om_envHypRing g Pr β Cg hCg (2 * K + 4)
  refine ⟨max Nthr₃ (Real.exp 1), C₁, C₃, e, hC₁, ?_⟩
  intro p hpβ hN κ B R K' Nprev hH hA j hj hjM t ht l q hl d hd0 hdℓ
  have hN3 : Nthr₃ ≤ p.N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ p.N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hH.gauge.N_ge
  have hEnv := hD3 p hpβ hN3 R K' Nprev hH hA j hj hjM t ht l q hl
  exact hJ (B.xc t) (hH.wf.node_ok t ht) (R.X t) p.M p.gammaStar K'.CX (p.gammaStar * p.ell)
      (hH.phase t ht)
    p.N hN1 l hl _ _ _ hEnv K (by omega) (Analysis.slotPhase q) d hd0 hdℓ

/-- `ν growth θ_seed ≤ 64 sqrt(κ / A_flat) N ^ β`, `sqrt(κ / A_flat) ≤ sqrt κ ≤ sqrt gauge`. -/
private theorem nvl_s_lit3_5_aux_X_le {g : RingGeom} {κ : ℝ} {B : NodeBackground g}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    (hA : AmpBound p R) :
    ∀ u ∈ Icc B.tIn B.τ,
      B.nu κ p.N * (R.growth u * p.thetaSeed) ≤ 64 * Real.sqrt (κ / B.Aflat) * p.N ^ p.β ∧
      Real.sqrt (κ / B.Aflat) ≤ Real.sqrt κ ∧ Real.sqrt κ ≤ Real.sqrt (p.gauge Cg) := by
  intro u hu
  have hNpos : 0 < p.N := p.N_pos
  obtain ⟨hk0, hkg, -⟩ := hH.gauge.kappa
  obtain ⟨hA1, -⟩ := hH.gauge.Aflat
  have hGT : R.growth u * p.thetaSeed ≤ 64 * p.N ^ (-1 + p.β) := by
    have h := (hA u hu).2
    have h0 : (0 : ℝ) < p.N ^ (-1 + p.β) := Real.rpow_pos_of_pos hNpos _
    unfold Layer.LayerParams.thetaPark at h
    linarith
  refine ⟨?_, Real.sqrt_le_sqrt (div_le_self hk0.le hA1), Real.sqrt_le_sqrt hkg⟩
  unfold Layer.Background.nu
  have hs0 : 0 ≤ Real.sqrt (κ / B.Aflat) := Real.sqrt_nonneg _
  have h2 : p.N * p.N ^ (-1 + p.β) = p.N ^ p.β := by cas
  calc p.N * Real.sqrt (κ / B.Aflat) * (R.growth u * p.thetaSeed)
      ≤ p.N * Real.sqrt (κ / B.Aflat) * (64 * p.N ^ (-1 + p.β)) :=
        mul_le_mul_of_nonneg_left hGT (mul_nonneg hNpos.le hs0)
    _ = 64 * Real.sqrt (κ / B.Aflat) * (p.N * p.N ^ (-1 + p.β)) := by ring
    _ = 64 * Real.sqrt (κ / B.Aflat) * p.N ^ p.β := by rw [h2]

/-- A polylog multiple of the node amplitude is at most a polylog multiple of `N ^ β` times the
gauge. -/
theorem nodeAmp_le_gauge_ring {g : RingGeom} (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg C : ℝ) (hCg : 0 ≤ Cg)
    (hH : RecipeHyp p R K Nprev Cg) (hA : AmpBound p R) {u : ℝ} (hu : u ∈ Icc B.tIn B.τ) :
    C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth u * p.thetaSeed)) ≤
      max (64 * max C 0) (max C 0) * Real.log p.N ^ max (64 * max C 0) (max C 0) *
        (p.N ^ p.β * p.gauge Cg) := by
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  obtain ⟨hX1, hX2, hX3⟩ := nvl_s_lit3_5_aux_X_le p R K Nprev Cg hH hA u hu
  have hGg1 : 1 ≤ p.gauge Cg := by unfold Layer.LayerParams.gauge; exact Real.one_le_rpow hlog hCg
  have hsq : Real.sqrt (p.gauge Cg) ≤ p.gauge Cg := by cas
  have hXle : B.nu κ p.N * (R.growth u * p.thetaSeed) ≤ 64 * (p.N ^ p.β * p.gauge Cg) := by
    have h1 : Real.sqrt (κ / B.Aflat) ≤ p.gauge Cg := (hX2.trans hX3).trans hsq
    calc B.nu κ p.N * (R.growth u * p.thetaSeed) ≤ 64 * Real.sqrt (κ / B.Aflat) * p.N ^ p.β := hX1
      _ ≤ 64 * p.gauge Cg * p.N ^ p.β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
            (Real.rpow_nonneg hNpos.le _)
      _ = 64 * (p.N ^ p.β * p.gauge Cg) := by ring
  set Cu : ℝ := max (64 * max C 0) (max C 0) with hCu
  have hClg : C * Real.log p.N ^ C ≤ max C 0 * Real.log p.N ^ Cu :=
    (BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le le_rfl hlog).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hlog (by rw [hCu]; exact le_max_right _ _))
        (le_max_right _ _))
  have h0 : 0 ≤ max C 0 * Real.log p.N ^ Cu :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hlog0 _)
  have hX0 : 0 ≤ B.nu κ p.N * (R.growth u * p.thetaSeed) := by
    have hnu : 0 ≤ B.nu κ p.N := by
      unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
    exact mul_nonneg hnu (mul_nonneg (hA u hu).1 (Real.rpow_pos_of_pos hNpos _).le)
  calc C * Real.log p.N ^ C * (B.nu κ p.N * (R.growth u * p.thetaSeed))
      ≤ (max C 0 * Real.log p.N ^ Cu) * (64 * (p.N ^ p.β * p.gauge Cg)) :=
        mul_le_mul hClg hXle hX0 h0
    _ = (64 * max C 0) * Real.log p.N ^ Cu * (p.N ^ p.β * p.gauge Cg) := by ring
    _ ≤ Cu * Real.log p.N ^ Cu * (p.N ^ p.β * p.gauge Cg) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlog0 _)) (by positivity)

end EulerBlowup.Ring.Layer
