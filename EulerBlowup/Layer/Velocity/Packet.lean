/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.Velocity.Remainder

public import EulerBlowup.Layer.Velocity.Packet.StreamFunction

/-!
# The velocity of a ring packet

The size estimates of Lemma 4.2 for the ring: on the ball of radius `2 ℓ'` the amplitude terms
satisfy `‖a_k‖_{C^j} ≤ C (γ + CX) ^ e G0 / (N l)² (λ / (N l)) ^ k λ ^ j`
(`exists_cnormOnC_aRing_le`), and the remainder `r_K` is small in `C^j` (`lemma42ring_size_rK`). So
the recentred velocity of the packet differs from `vKRing` by a small field on the half-plane
`r > 0` (`exists_cnormVOn_KN_packet_sub_vK_ring_le`). The explicit velocity splits as
`sin Φ vSRing + cos Φ vCRing` (`vK_ring_eq_sin_add_cos`), with parts vanishing off the support of
the envelope. The definitions, the operator identity and the smoothness of the amplitudes are in
`EulerBlowup.Layer.Velocity.Packet.StreamFunction`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

/-- Base case of `lemma42ring_size_ak_ind_aux`: the bound on the derivatives of the real and
imaginary parts of `a_0`. -/
private theorem lemma42ring_size_ak_ind_aux_zero (rg : RingGeom) (imax : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' → 0 ≤ G0 → 1 ≤ lam → lam ≤ N * l →
      (∀ i ≤ imax, Analysis.cnorm i g ≤ ENNReal.ofReal (G0 * lam ^ i)) →
      ∀ w : List (Fin 2), w.length + 2 * 0 ≤ imax → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ (aRing rg xc N (Layer.phiL l X) g 0 x).re) y| ≤
            C * (γ + CX) ^ e * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ 0) * lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ (aRing rg xc N (Layer.phiL l X) g 0 x).im) y| ≤
            C * (γ + CX) ^ e * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ 0) * lam ^ w.length := by
  obtain ⟨Qt, hQt0, et, hset⟩ := exists_smooth_inv_gradSq_ring rg imax
  obtain ⟨R, hR1, hRw⟩ := exists_radN_inv_bounds rg imax
  refine ⟨2 ^ imax * 2 ^ imax * R * Qt, by positivity, et,
    fun xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hgs hgsupp hG0 hlam1 _ hgbd w hw y _ ↦ ?_⟩
  obtain ⟨qt, hqts, hqtV, hqtB⟩ := hset X M γ CX ℓ' h
  have hℓ := h.ℓ'_pos
  have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hrads, hradb, ri, _, _, _⟩ := hRw xc hxc ℓ' hℓ hℓR
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hN0 : 0 < N := by linarith
  have hNne : N ≠ 0 := hN0.ne'
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : 0 < (l : ℝ) := by linarith
  have hlne : (l : ℝ) ≠ 0 := hl0.ne'
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨hXs, -⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h
  have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
  set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
  have hTV : tsupport g ⊆ V := hgsupp.trans (Metric.ball_subset_ball (by linarith))
  have hVS : V ⊆ Metric.ball (0 : R2) (2 * ℓ') := Metric.ball_subset_ball (by linarith)
  have hpos := one_ninth_le_gradSq_ring rg X M γ CX ℓ' h
  obtain ⟨-, -, hreT, -⟩ :=
    contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hgs hgsupp 0
  have hgsφ := Layer.gradSq_phiL hXd l
  have hu0V : ∀ z ∈ V, (aRing rg xc N (Layer.phiL l X) g 0 z).re =
      (1 / (N * l) ^ 2) * (qt z * (rg.radN xc z * g z)) := by
    intro z hz
    have hne : Layer.gradSq X z ≠ 0 := by have := hpos z (hVS hz); linarith
    change (((rg.radN xc z * g z : ℝ) : ℂ) /
        ((N ^ 2 * Layer.gradSq (Layer.phiL l X) z : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_div, Complex.ofReal_re, hgsφ, hqtV z hz]
    field_simp
  have hv0 : (fun x ↦ (aRing rg xc N (Layer.phiL l X) g 0 x).im) = fun _ ↦ (0 : ℝ) := by
    funext z
    change (((rg.radN xc z * g z : ℝ) : ℂ) /
        ((N ^ 2 * Layer.gradSq (Layer.phiL l X) z : ℝ) : ℂ)).im = 0
    rw [← Complex.ofReal_div, Complex.ofReal_im]
  have hgb : ∀ v : List (Fin 2), v.length ≤ imax → ∀ z ∈ V,
      |iteratedPartialDeriv v g z| ≤ G0 * lam ^ v.length := by
    intro v hv z _
    have hr : 0 ≤ G0 * lam ^ v.length := by positivity
    exact Analysis.abs_iterPartial_le_of_cnorm_le hr (hgbd v.length hv) v le_rfl z
  have hrg := Layer.abs_iteratedPartialDeriv_mul_le_pow V imax (rg.radN xc) g R G0 lam hrads
      hgs hR0 hG0 hlam1
    (fun v hv z hz ↦ hradb v hv z (hVS hz)) hgb
  have hprod := Layer.abs_iteratedPartialDeriv_mul_le_pow V imax qt (fun z ↦ rg.radN xc z * g z)
    (Qt * (γ + CX) ^ et) (2 ^ imax * R * G0) lam hqts (hrads.mul hgs)
    (by positivity) (by positivity) hlam1 hqtB hrg
  have hRHS : 0 ≤ 2 ^ imax * 2 ^ imax * R * Qt * (γ + CX) ^ et *
      (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ 0) * lam ^ w.length := by positivity
  refine ⟨Layer.abs_iterPartial_le_of_eqOn_mul Metric.isOpen_ball hu0V (hreT.trans hTV) w
      (fun z hz ↦ ?_) hRHS y,
    by rw [hv0, Analysis.iterPartial_zero, abs_zero]; exact hRHS⟩
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N * l) ^ 2)]
  calc 1 / (N * l) ^ 2 * |iteratedPartialDeriv w (fun z ↦ qt z * (rg.radN xc z * g z)) z|
      ≤ 1 / (N * l) ^ 2 * (2 ^ imax * (Qt * (γ + CX) ^ et) *
        (2 ^ imax * R * G0) * lam ^ w.length) :=
        mul_le_mul_of_nonneg_left (hprod w (by omega) z hz) (by positivity)
    _ = 2 ^ imax * 2 ^ imax * R * Qt * (γ + CX) ^ et *
        (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ 0) *
          lam ^ w.length := by ring

/-- Induction for `exists_cnormOnC_aRing_le`: the derivatives of order `|w|` of the real and
imaginary parts of `a_k` are at most `C (γ + CX) ^ e G0 / (N l)² (λ / (N l)) ^ k λ ^ |w|`. -/
private theorem lemma42ring_size_ak_ind_aux (rg : RingGeom) (imax : ℕ) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' → 0 ≤ G0 → 1 ≤ lam → lam ≤ N * l →
      (∀ i ≤ imax, Analysis.cnorm i g ≤ ENNReal.ofReal (G0 * lam ^ i)) →
      ∀ w : List (Fin 2), w.length + 2 * k ≤ imax → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).re) y| ≤
            C * (γ + CX) ^ e * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k) * lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).im) y| ≤
            C * (γ + CX) ^ e * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k) * lam ^ w.length
  | 0 => lemma42ring_size_ak_ind_aux_zero rg imax
  | k + 1 => by
      obtain ⟨Qt, hQt0, et, hset⟩ := exists_smooth_inv_gradSq_ring rg imax
      obtain ⟨R, hR1, hRw⟩ := exists_radN_inv_bounds rg imax
      obtain ⟨C, hC0, e, hC⟩ := lemma42ring_size_ak_ind_aux rg imax k
      refine ⟨32 * 2 ^ imax * 4 ^ imax * R * C * Qt, by positivity, e + et + 1,
        fun xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hgs hgsupp hG0 hlam1 hlamN hgbd w hw y hy ↦ ?_⟩
      obtain ⟨qt, hqts, hqtV, hqtB⟩ := hset X M γ CX ℓ' h
      have hℓ := h.ℓ'_pos
      have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      obtain ⟨_, hradb, ri, hris, hriS, hrib⟩ := hRw xc hxc ℓ' hℓ hℓR
      have hγ := h.one_le_γ
      have hCX := h.CX_pos
      have hN0 : 0 < N := by linarith
      have hNne : N ≠ 0 := hN0.ne'
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have hl0 : 0 < (l : ℝ) := by linarith
      have hlne : (l : ℝ) ≠ 0 := hl0.ne'
      obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h
      have hXd : Differentiable ℝ X := hXs.differentiable (by simp)
      set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
      set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
      have hTV : tsupport g ⊆ V := hgsupp.trans (Metric.ball_subset_ball (by linarith))
      have hVS : V ⊆ S := Metric.ball_subset_ball (by linarith)
      have hpos := one_ninth_le_gradSq_ring rg X M γ CX ℓ' h
      set φl := Layer.phiL l X
      have hφs : ContDiff ℝ (⊤ : ℕ∞) φl := contDiff_const.mul hXs
      obtain ⟨huks, hvks, -, -⟩ :=
        contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hgs hgsupp k
      obtain ⟨-, -, hreT, himT⟩ :=
        contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hgs hgsupp (k + 1)
      set uk : R2 → ℝ := fun x ↦ (aRing rg xc N φl g k x).re
      set vk : R2 → ℝ := fun x ↦ (aRing rg xc N φl g k x).im
      have hak : ContDiff ℝ ∞ (aRing rg xc N φl g k) := by
        have h' : ContDiff ℝ ∞ (fun x ↦ ((uk x : ℝ) : ℂ) + ((vk x : ℝ) : ℂ) * Complex.I) :=
          (Complex.ofRealCLM.contDiff.comp huks).add
            ((Complex.ofRealCLM.contDiff.comp hvks).mul contDiff_const)
        have : aRing rg xc N φl g k = fun x ↦ ((uk x : ℝ) : ℂ) + ((vk x : ℝ) : ℂ) * Complex.I :=
          funext fun x ↦ (Complex.re_add_im _).symm
        rw [this]; exact h'
      set IHC : ℝ := C * (γ + CX) ^ e * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k) with hIHC
      have hIHC0 : 0 ≤ IHC := by positivity
      have IH := hC xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hgs hgsupp hG0 hlam1 hlamN hgbd
      have hub : ∀ v : List (Fin 2), v.length ≤ w.length + 2 → ∀ z ∈ S,
          |iteratedPartialDeriv v uk z| ≤ IHC * lam ^ v.length := fun v hv z hz ↦
        (IH v (by omega) z hz).1
      have hvb : ∀ v : List (Fin 2), v.length ≤ w.length + 2 → ∀ z ∈ S,
          |iteratedPartialDeriv v vk z| ≤ IHC * lam ^ v.length := fun v hv z hz ↦
        (IH v (by omega) z hz).2
      set B : ℝ := 2 * (γ + CX) with hB
      have hB1 : 1 ≤ B := by linarith
      have hφ0s : ContDiff ℝ (⊤ : ℕ∞) (pd 0 φl) := contDiff_top_iteratedPartialDeriv hφs [0]
      have hφ1s : ContDiff ℝ (⊤ : ℕ∞) (pd 1 φl) := contDiff_top_iteratedPartialDeriv hφs [1]
      have hlapf : ∀ {f : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (Layer.lap f) := by
        intro f hf
        have : Layer.lap f = fun z ↦
            iteratedPartialDeriv [0, 0] f z + iteratedPartialDeriv [1, 1] f z :=
          funext fun _ ↦ rfl
        rw [this]; exact (contDiff_top_iteratedPartialDeriv hf _).add
            (contDiff_top_iteratedPartialDeriv hf _)
      have hLs : ContDiff ℝ (⊤ : ℕ∞) (Layer.lap φl) := hlapf hφs
      obtain ⟨hφib, hLb⟩ := Layer.phiL_pd_lap_iterPartial_le (S := S) (B := B) l hXs fun u hu z hz ↦
        (hXb u hu z hz).trans (by linarith)
      set RT : R2 → ℝ := fun z ↦
          (Layer.lap uk z + (-2) * N * (pd 0 φl z * pd 0 vk z + pd 1 φl z * pd 1 vk z)
          + (-1) * N * (vk z * Layer.lap φl z)) + ri z * ((-1) * pd 1 uk z +
            1 * N * (pd 1 φl z * vk z)) with hRT
      set IT : R2 → ℝ := fun z ↦
          (Layer.lap vk z + 2 * N * (pd 0 φl z * pd 0 uk z + pd 1 φl z * pd 1 uk z)
          + 1 * N * (uk z * Layer.lap φl z)) + ri z * ((-1) * pd 1 vk z +
            (-1) * N * (pd 1 φl z * uk z)) with hIT
      have hRTeq : ∀ z ∈ S, (TLop rg xc N φl (aRing rg xc N φl g k) z).re = RT z := fun z hz ↦ by
        rw [(TLop_re_im rg xc N φl hak z).1,
            (Layer.parT_re_im N φl hak z).1,
          ← hriS z hz]
        simp only [hRT]
        ring
      have hITeq : ∀ z ∈ S, (TLop rg xc N φl (aRing rg xc N φl g k) z).im = IT z := fun z hz ↦ by
        rw [(TLop_re_im rg xc N φl hak z).2,
            (Layer.parT_re_im N φl hak z).2,
          ← hriS z hz]
        simp only [hIT]
        ring
      have hRTs : ContDiff ℝ (⊤ : ℕ∞) RT := by
        rw [hRT]
        exact (((hlapf huks).add (contDiff_const.mul
            ((hφ0s.mul (contDiff_top_iteratedPartialDeriv hvks [0])).add
          (hφ1s.mul (contDiff_top_iteratedPartialDeriv hvks [1]))))).add (contDiff_const.mul
            (hvks.mul hLs))).add
          (hris.mul ((contDiff_const.mul (contDiff_top_iteratedPartialDeriv huks [1])).add
            (contDiff_const.mul (hφ1s.mul hvks))))
      have hITs : ContDiff ℝ (⊤ : ℕ∞) IT := by
        rw [hIT]
        exact (((hlapf hvks).add (contDiff_const.mul
            ((hφ0s.mul (contDiff_top_iteratedPartialDeriv huks [0])).add
          (hφ1s.mul (contDiff_top_iteratedPartialDeriv huks [1]))))).add (contDiff_const.mul
            (huks.mul hLs))).add
          (hris.mul ((contDiff_const.mul (contDiff_top_iteratedPartialDeriv hvks [1])).add
            (contDiff_const.mul (hφ1s.mul huks))))
      set ART : ℝ := IHC * (N * l) * lam * (16 * 4 ^ w.length * R * B) with hART
      have hART0 : 0 ≤ ART := by positivity
      have hribw : ∀ v : List (Fin 2), v.length ≤ w.length →
          ∀ z ∈ S, |iteratedPartialDeriv v ri z| ≤ R :=
        fun v hv z hz ↦ hrib v (by omega) z hz
      have hRTb := abs_iteratedPartialDeriv_TLop_expr_le S w.length N l lam IHC B R (-2) (-1) (-1) 1
          uk vk (pd 0 φl)
        (pd 1 φl) (Layer.lap φl) ri huks hvks hφ0s hφ1s hLs hris hN hl1 hlam1 hlamN hIHC0 hB1
          hR1 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hub (fun v hv z hz ↦ hvb v (by omega) z hz)
        (fun v _ ↦ hφib 0 v) (fun v _ ↦ hφib 1 v) (fun v _ ↦ hLb v) hribw
      have hITb := abs_iteratedPartialDeriv_TLop_expr_le S w.length N l lam IHC B R 2 1 (-1) (-1)
          vk uk (pd 0 φl)
        (pd 1 φl) (Layer.lap φl) ri hvks huks hφ0s hφ1s hLs hris hN hl1 hlam1 hlamN hIHC0 hB1
          hR1 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hvb (fun v hv z hz ↦ hub v (by omega) z hz)
        (fun v _ ↦ hφib 0 v) (fun v _ ↦ hφib 1 v) (fun v _ ↦ hLb v) hribw
      have hgsφ : ∀ z, Layer.gradSq φl z = (l : ℝ) ^ 2 * Layer.gradSq X z := Layer.gradSq_phiL hXd l
      have hreV : ∀ z ∈ V, (aRing rg xc N φl g (k + 1) z).re =
          (1 / (N * l) ^ 2) * (qt z * RT z) := by
        intro z hz
        have hne : Layer.gradSq X z ≠ 0 := by have := hpos z (hVS hz); linarith
        change (TLop rg xc N φl (aRing rg xc N φl g k) z /
            ((N ^ 2 * Layer.gradSq φl z : ℝ) : ℂ)).re = _
        rw [Complex.div_ofReal_re, hRTeq z (hVS hz), hgsφ, hqtV z hz]
        field_simp
      have himV : ∀ z ∈ V, (aRing rg xc N φl g (k + 1) z).im =
          (1 / (N * l) ^ 2) * (qt z * IT z) := by
        intro z hz
        have hne : Layer.gradSq X z ≠ 0 := by have := hpos z (hVS hz); linarith
        change (TLop rg xc N φl (aRing rg xc N φl g k) z /
            ((N ^ 2 * Layer.gradSq φl z : ℝ) : ℂ)).im = _
        rw [Complex.div_ofReal_im, hITeq z (hVS hz), hgsφ, hqtV z hz]
        field_simp
      have hqtB' : ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ V,
          |iteratedPartialDeriv v qt z| ≤ Qt * (γ + CX) ^ et :=
            fun v hv z hz ↦ hqtB v (by omega) z hz
      have hpR := Layer.abs_iteratedPartialDeriv_mul_le_pow V w.length qt RT (Qt * (γ + CX) ^ et)
          ART lam hqts hRTs
        (by positivity) hART0 hlam1 hqtB' (fun v hv z hz ↦ hRTb v hv z (hVS hz))
      have hpI := Layer.abs_iteratedPartialDeriv_mul_le_pow V w.length qt IT (Qt * (γ + CX) ^ et)
          ART lam hqts hITs
        (by positivity) hART0 hlam1 hqtB' (fun v hv z hz ↦ hITb v hv z (hVS hz))
      have hfin : 1 / (N * l) ^ 2 * (2 ^ w.length * (Qt * (γ + CX) ^ et) * ART * lam ^ w.length) ≤
          32 * 2 ^ imax * 4 ^ imax * R * C * Qt * (γ + CX) ^ (e + et + 1) *
            (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length := by
        have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
        have h4w : (4 : ℝ) ^ w.length ≤ 4 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
        have heq : 1 / (N * l) ^ 2 * (2 ^ imax * (Qt * (γ + CX) ^ et) *
            (IHC * (N * l) * lam * (16 * 4 ^ imax * R * B)) * lam ^ w.length) =
            32 * 2 ^ imax * 4 ^ imax * R * C * Qt * (γ + CX) ^ (e + et + 1) *
              (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length := by
          rw [hIHC, hB, pow_succ (lam / (N * l)) k]
          set rk : ℝ := (lam / (N * l)) ^ k
          field_simp
          ring
        rw [← heq]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hART]
        have : 0 ≤ Qt * (γ + CX) ^ et := by positivity
        have : 0 ≤ IHC * (N * l) * lam := by positivity
        gcongr
      have hRHS : 0 ≤ 32 * 2 ^ imax * 4 ^ imax * R * C * Qt * (γ + CX) ^ (e + et + 1) *
          (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (k + 1)) * lam ^ w.length := by positivity
      have hc : |1 / (N * l) ^ 2| = 1 / (N * l) ^ 2 := abs_of_nonneg (by positivity)
      exact ⟨Layer.abs_iterPartial_le_of_eqOn_mul Metric.isOpen_ball hreV (hreT.trans hTV)
          w (fun z hz ↦ by
          rw [hc]; exact (mul_le_mul_of_nonneg_left (hpR w le_rfl z hz) (by positivity)).trans
              hfin) hRHS y,
        Layer.abs_iterPartial_le_of_eqOn_mul Metric.isOpen_ball himV (himT.trans hTV)
              w (fun z hz ↦ by
          rw [hc]; exact (mul_le_mul_of_nonneg_left (hpI w le_rfl z hz) (by positivity)).trans
              hfin) hRHS y⟩

/-- Lemma 4.2 on the ring, sizes of the amplitude terms: on the ball of radius `2 ℓ'`,
`‖a_k‖_{C^j} ≤ C (γ + CX) ^ e G0 / (N l)² (λ / (N l)) ^ k λ ^ j` whenever `j + 2 k ≤ imax`. -/
theorem exists_cnormOnC_aRing_le : ∀ (rg : RingGeom) (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ j k : ℕ, j + 2 * k ≤ imax →
        Layer.cnormOnC (Metric.ball (0 : R2) (2 * ℓ')) j (aRing rg xc N (Layer.phiL l X) g k) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e' *
            (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j)) := by
  intro rg imax
  choose Cf hCf0 ef hCf using lemma42ring_size_ak_ind_aux rg imax
  set ρ : ℝ := max 1 rg.r₀
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hCs0 : 0 ≤ ∑ k ∈ Finset.range (imax + 1), Cf k := Finset.sum_nonneg fun k _ ↦ hCf0 k
  refine ⟨ρ ^ imax * ∑ k ∈ Finset.range (imax + 1), Cf k, by positivity,
    ∑ k ∈ Finset.range (imax + 1), ef k, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hEnv j k hjk
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hb1 : 1 ≤ γ + CX := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl1 : 1 ≤ N * l := by nlinarith
  have hG0 := hEnv.G0_nonneg
  have hr0 := rg.r₀_pos
  have hlam0 : 0 < lam := lt_of_lt_of_le (inv_pos.mpr hr0) hEnv.r0inv_le_lam
  set Λ : ℝ := max 1 lam
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hlamΛ : lam ≤ Λ := le_max_right _ _
  have hΛN : Λ ≤ N * l := max_le hNl1 hEnv.lam_le
  have hΛρ : Λ ≤ ρ * lam := by
    refine max_le ?_ ?_
    · have h1 : 1 ≤ rg.r₀ * lam := by
        have := mul_le_mul_of_nonneg_left hEnv.r0inv_le_lam hr0.le
        rwa [mul_inv_cancel₀ hr0.ne'] at this
      calc (1 : ℝ) ≤ rg.r₀ * lam := h1
        _ ≤ ρ * lam := mul_le_mul_of_nonneg_right (le_max_right _ _) hlam0.le
    · calc lam = 1 * lam := (one_mul _).symm
        _ ≤ ρ * lam := mul_le_mul_of_nonneg_right hρ1 hlam0.le
  have hbd : ∀ i ≤ imax, Analysis.cnorm i g ≤ ENNReal.ofReal (G0 * Λ ^ i) := fun i hi ↦
    (hEnv.bound i hi).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam0.le hlamΛ i) hG0))
  have hind := hCf k xc hxc X M γ CX ℓ' h N hN l hl g G0 Λ hEnv.smooth hEnv.supp hG0 hΛ1 hΛN hbd
  have hk : k ∈ Finset.range (imax + 1) := Finset.mem_range.mpr (by omega)
  have hle : Cf k * (γ + CX) ^ ef k ≤
      (∑ k ∈ Finset.range (imax + 1), Cf k) * (γ + CX) ^ (∑ k ∈ Finset.range (imax + 1), ef k) :=
    mul_le_mul (Finset.single_le_sum (fun k _ ↦ hCf0 k) hk)
      (pow_le_pow_right₀ hb1 (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (ef k)) hk))
      (by positivity) hCs0
  have key : ∀ w : List (Fin 2), w.length ≤ j →
      Cf k * (γ + CX) ^ ef k * (G0 / (N * l) ^ 2 * (Λ / (N * l)) ^ k) * Λ ^ w.length ≤
        ρ ^ imax * (∑ k ∈ Finset.range (imax + 1), Cf k) *
          (γ + CX) ^ (∑ k ∈ Finset.range (imax + 1), ef k) *
          (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j) := by
    intro w hw
    have hΛw : Λ ^ w.length ≤ Λ ^ j := pow_le_pow_right₀ hΛ1 hw
    have hΛj : Λ ^ j ≤ ρ ^ j * lam ^ j := by rw [← mul_pow]; gcongr
    have hΛk : (Λ / (N * l)) ^ k ≤ ρ ^ k * (lam / (N * l)) ^ k := by
      rw [← mul_pow, ← mul_div_assoc]; gcongr
    have hρjk : ρ ^ j * ρ ^ k ≤ ρ ^ imax := by
      rw [← pow_add]; exact pow_le_pow_right₀ hρ1 (by omega)
    have hP : 0 ≤ (∑ k ∈ Finset.range (imax + 1), Cf k) *
        (γ + CX) ^ (∑ k ∈ Finset.range (imax + 1), ef k) *
        (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j) := by positivity
    calc Cf k * (γ + CX) ^ ef k * (G0 / (N * l) ^ 2 * (Λ / (N * l)) ^ k) * Λ ^ w.length
        ≤ ((∑ k ∈ Finset.range (imax + 1), Cf k) * (γ + CX) ^
          (∑ k ∈ Finset.range (imax + 1), ef k)) *
            (G0 / (N * l) ^ 2 * (ρ ^ k * (lam / (N * l)) ^ k)) * (ρ ^ j * lam ^ j) :=
          mul_le_mul (mul_le_mul hle (mul_le_mul_of_nonneg_left hΛk (by positivity)) (by positivity)
            (by positivity)) (hΛw.trans hΛj) (by positivity) (by positivity)
      _ = (ρ ^ j * ρ ^ k) * ((∑ k ∈ Finset.range (imax + 1), Cf k) *
            (γ + CX) ^ (∑ k ∈ Finset.range (imax + 1), ef k) *
            (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^ j)) := by ring
      _ ≤ ρ ^ imax * ((∑ k ∈ Finset.range (imax + 1), Cf k) *
            (γ + CX) ^ (∑ k ∈ Finset.range (imax + 1), ef k) *
            (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ k * lam ^
              j)) := mul_le_mul_of_nonneg_right hρjk hP
      _ = _ := by ring
  unfold Layer.cnormOnC
  refine max_le ?_ ?_
  · exact BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw y hy ↦
        ((hind w (by omega) y hy).1).trans (key w hw)
  · exact BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw y hy ↦
        ((hind w (by omega) y hy).2).trans (key w hw)

/-- Size of the remainder: `‖r_K‖_{C^j} ≤ C (γ + CX) ^ e G0 (2 N l) ^ j (λ / (N l)) ^ (K + 1)`
whenever `j + 2 K + 2 ≤ imax`. -/
private theorem lemma42ring_size_rK : ∀ (rg : RingGeom) (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ (j K : ℕ) (ϑ : ℝ), j + 2 * K + 2 ≤ imax →
        Analysis.cnorm j (rKRing rg xc N (Layer.phiL l X) ϑ g K) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e' *
            (G0 * (2 * N * l) ^ j * (lam / (N * l)) ^ (K + 1))) := by
  intro rg imax
  obtain ⟨Cak, hCak0, eak, hCak⟩ := exists_cnormOnC_aRing_le rg imax
  obtain ⟨A45, hA450, hA45⟩ := Layer.exists_abs_deriv_sin_cos_phase_le imax
  refine ⟨2 * A45 * 4 ^ imax * (2 ^ (imax + 3) * Cak), by positivity, imax + (eak + 2), ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hEnv j K ϑ hjK
  have hℓ := h.ℓ'_pos
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl1 : 1 ≤ N * l := one_le_mul_of_one_le_of_one_le hN hl1
  have hG0 := hEnv.G0_nonneg
  have hlam0 : 0 ≤ lam := by nlinarith [hEnv.lam_ell]
  have hlamN := hEnv.lam_le
  have hj : j ≤ imax := by omega
  set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  set φl := Layer.phiL l X
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' h
  obtain ⟨hus, hvs, huT, hvT⟩ :=
    contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hEnv.smooth hEnv.supp (K + 1)
  set u : R2 → ℝ := fun x ↦ (aRing rg xc N φl g (K + 1) x).re with hu
  set v : R2 → ℝ := fun x ↦ (aRing rg xc N φl g (K + 1) x).im with hv
  have huv : ∀ i, i ≤ j → ∀ w : List (Fin 2), w.length ≤ i → ∀ z ∈ S,
      |iteratedPartialDeriv w u z| ≤
          Cak * (γ + CX) ^ eak * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1) * lam ^ i) ∧
        |iteratedPartialDeriv w v z| ≤
          Cak * (γ + CX) ^ eak * (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1) * lam ^ i) := by
    intro i hi w hw z hz
    have hb := hCak xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hEnv i (K + 1) (by omega)
    have h0 : 0 ≤ Cak * (γ + CX) ^ eak *
        (G0 / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1) * lam ^ i) := by
      positivity
    exact ⟨Analysis.abs_iteratedPartialDeriv_le_of_cnormOn h0
        ((le_max_left _ _).trans hb) w hw z hz,
      Analysis.abs_iteratedPartialDeriv_le_of_cnormOn h0 ((le_max_right _ _).trans hb) w hw z hz⟩
  obtain ⟨hbRs, hbSs, hbRsupp, hbSsupp, hsR, hsS⟩ :=
    Layer.rK_amplitude_bounds imax j hj X l g u v hγ hCX hℓ hN
    hl hlam0 hlamN hCak0 hG0 hXs hXb hEnv.supp hus hvs huT hvT huv
  set bR : R2 → ℝ := fun y ↦ N ^ 2 * Layer.gradSq φl y * u y
  set bS : R2 → ℝ := fun y ↦ (-1 : ℝ) * (N ^ 2 * Layer.gradSq φl y * v y)
  set Wb : ℝ := 2 ^ (imax + 3) * Cak * (γ + CX) ^ (eak + 2) *
      (G0 * (lam / (N * l)) ^ (K + 1)) with hWb
  have hrK : rKRing rg xc N φl ϑ g K = fun y ↦ bR y * Real.cos (Layer.phaseΦ N l X ϑ y) +
      bS y * Real.sin (Layer.phaseΦ N l X ϑ y) := by
    funext y
    change (Complex.exp (Complex.I * ((N * φl y + ϑ : ℝ) : ℂ)) *
        ((N ^ 2 * Layer.gradSq φl y : ℝ) : ℂ) *
      aRing rg xc N φl g (K + 1) y).re = N ^ 2 * Layer.gradSq φl y * u y * Real.cos (N * φl y + ϑ) +
        (-1) * (N ^ 2 * Layer.gradSq φl y * v y) * Real.sin (N * φl y + ϑ)
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, hu, hv]
    ring
  have hΦs : ContDiff ℝ (⊤ : ℕ∞) (Layer.phaseΦ N l X ϑ) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ N * ((l : ℝ) * X y) + ϑ)
    exact (contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const
  have hpt : ∀ v : List (Fin 2), v.length ≤ j → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun y ↦ Real.sin (Layer.phaseΦ N l X ϑ y)) y| ≤
          A45 * (γ + CX) ^ imax * (N * l) ^ v.length ∧
      |iteratedPartialDeriv v (fun y ↦ Real.cos (Layer.phaseΦ N l X ϑ y)) y| ≤
          A45 * (γ + CX) ^ imax * (N * l) ^ v.length :=
    fun v hv y hy ↦ hA45 X γ CX ℓ' hγ hCX hXs hXb N hN l hl ϑ v (by omega) y hy
  have hK45 : 0 ≤ A45 * (γ + CX) ^ imax := by positivity
  have h45c := Layer.cnorm_mul_le_of_deriv_bound j bR _ ℓ' _ _ hbRs hbRsupp hΦs.cos hK45 hNl1
    (fun v hv y hy ↦ (hpt v hv y hy).2)
  have h45s := Layer.cnorm_mul_le_of_deriv_bound j bS _ ℓ' _ _ hbSs hbSsupp hΦs.sin hK45 hNl1
    (fun v hv y hy ↦ (hpt v hv y hy).1)
  set Wj : ℝ := 2 ^ j * (A45 * (γ + CX) ^ imax) * (2 ^ j * Wb * (2 * N * l) ^ j) with hWj
  have hWj0 : 0 ≤ Wj := by positivity
  have hcos : Analysis.cnorm j (fun x ↦ bR x * Real.cos (Layer.phaseΦ N l X ϑ x)) ≤
      ENNReal.ofReal Wj :=
    h45c.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsR (by positivity)))
  have hsin : Analysis.cnorm j (fun x ↦ bS x * Real.sin (Layer.phaseΦ N l X ϑ x)) ≤
      ENNReal.ofReal Wj :=
    h45s.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsS (by positivity)))
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ bR x * Real.cos (Layer.phaseΦ N l X ϑ x)) :=
    hbRs.mul hΦs.cos
  have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ bS x * Real.sin (Layer.phaseΦ N l X ϑ x)) :=
    hbSs.mul hΦs.sin
  have hfinal : 2 * Wj ≤ 2 * A45 * 4 ^ imax * (2 ^ (imax + 3) * Cak) * (γ + CX) ^
      (imax + (eak + 2)) *
      (G0 * (2 * N * l) ^ j * (lam / (N * l)) ^ (K + 1)) := by
    have h3 : (2 : ℝ) ^ j * 2 ^ j ≤ 4 ^ imax := by
      rw [← mul_pow]; norm_num
      exact pow_le_pow_right₀ (by norm_num) hj
    have heq : 2 * A45 * 4 ^ imax * (2 ^ (imax + 3) * Cak) * (γ + CX) ^ (imax + (eak + 2)) *
        (G0 * (2 * N * l) ^ j * (lam / (N * l)) ^ (K + 1)) =
        2 * (4 ^ imax * (A45 * (γ + CX) ^ imax) * ((2 ^ (imax + 3) * Cak * (γ + CX) ^ (eak + 2) *
          (G0 * (lam / (N * l)) ^ (K + 1))) * (2 * N * l) ^ j)) := by ring
    have heq2 :
        2 * Wj = 2 * ((2 ^ j * 2 ^ j) * (A45 * (γ + CX) ^ imax) * (Wb * (2 * N * l) ^ j)) := by
      linarith
    rw [heq, heq2, hWb]
    have : 0 ≤ 2 ^ (imax + 3) * Cak * (γ + CX) ^ (eak + 2) * (G0 * (lam / (N * l)) ^ (K + 1)) := by
      positivity
    gcongr
  rw [hrK]
  refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
  rw [Analysis.iterPartial_add (hc1.of_le (by exact_mod_cast le_top))
      (hc2.of_le (by exact_mod_cast le_top)) w le_rfl]
  have e1 := Analysis.abs_iterPartial_le_of_cnorm_le hWj0 hcos w hw y
  have e2 := Analysis.abs_iterPartial_le_of_cnorm_le hWj0 hsin w hw y
  calc |iteratedPartialDeriv w (fun x ↦ bR x * Real.cos (Layer.phaseΦ N l X ϑ x)) y +
        iteratedPartialDeriv w (fun x ↦ bS x * Real.sin (Layer.phaseΦ N l X ϑ x)) y|
      ≤ Wj + Wj := (abs_add_le _ _).trans (add_le_add e1 e2)
    _ = 2 * Wj := by ring
    _ ≤ _ := hfinal

/-- Iterated partial derivatives commute with translation by `a`. -/
theorem iteratedPartialDeriv_comp_const_add (F : R2 → ℝ) (a : R2) :
    ∀ (w : List (Fin 2)) (x : R2), iteratedPartialDeriv w (fun y ↦ F (a + y)) x =
      iteratedPartialDeriv w F (a + x)
  | [], x => rfl
  | i :: w, x => by
    change fderiv ℝ (iteratedPartialDeriv w (fun y ↦ F (a + y))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ (iteratedPartialDeriv w F) (a + x) (EuclideanSpace.single i (1 : ℝ))
    have e1 : iteratedPartialDeriv w (fun y ↦ F (a + y)) = fun y ↦
        iteratedPartialDeriv w F (a + y) :=
      funext (iteratedPartialDeriv_comp_const_add F a w)
    rw [e1, fderiv_comp_add_left]

/-- The `C^j` norm on `S` of a translate is at most the norm on any set containing the translated
`S`. -/
theorem cnormOn_comp_const_add_le {S T : Set R2} (a : R2) (hST : ∀ x ∈ S, a + x ∈ T)
    (j : ℕ) (F : R2 → ℝ) :
    Analysis.cnormOn S j (fun x ↦ F (a + x)) ≤ Analysis.cnormOn T j F := by
  unfold Analysis.cnormOn
  refine iSup₂_le fun w hw ↦ iSup₂_le fun x hx ↦ ?_
  rw [iteratedPartialDeriv_comp_const_add F a w]
  exact le_iSup₂_of_le w hw (le_iSup₂_of_le (a + x) (hST x hx) le_rfl)

/-- The remainder `r_K` is smooth and supported in the support of the envelope. -/
theorem contDiff_rK_ring_tsupport_subset (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ)
    (hN : 1 ≤ N) (l : ℕ)
    (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ)
    (ϑ : ℝ) :
    ContDiff ℝ ∞ (rKRing rg xc N (Layer.phiL l X) ϑ g K) ∧
      tsupport (rKRing rg xc N (Layer.phiL l X) ϑ g K) ⊆ tsupport g := by
  obtain ⟨G, hG⟩ := h.hx.poly
  have hXG : X = Analysis.Poly.eval G := funext hG
  have hXs : ContDiff ℝ ∞ X := by rw [hXG]; exact (Layer.poly_eval_high_deriv_eq_zero G).1
  have hφ : ContDiff ℝ ∞ (Layer.phiL l X) := contDiff_const.mul hXs
  obtain ⟨h1, h2, h3, h4⟩ :=
    contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp (K + 1)
  have hA : ContDiff ℝ ∞ (aRing rg xc N (Layer.phiL l X) g (K + 1)) :=
    Layer.contDiff_of_re_im h1 h2
  have hE : ContDiff ℝ ∞ (fun y ↦ Complex.exp (Complex.I * ((N * Layer.phiL l X y + ϑ : ℝ) : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul hφ).add contDiff_const))).cexp
  have hpd : ∀ i, ContDiff ℝ ∞ (pd i (Layer.phiL l X)) :=
    fun i ↦ contDiff_top_iteratedPartialDeriv hφ [i]
  have hgsq : ContDiff ℝ ∞ (fun y ↦ ((N ^ 2 * Layer.gradSq (Layer.phiL l X) y : ℝ) : ℂ)) := by
    refine Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ?_)
    unfold Layer.gradSq
    exact ((hpd 0).pow 2).add ((hpd 1).pow 2)
  refine ⟨Complex.reCLM.contDiff.comp ((hE.mul hgsq).mul hA),
    Layer.tsupport_subset_of_eq_zero_off (isClosed_tsupport g) ?_⟩
  intro x hx
  have ha0 : aRing rg xc N (Layer.phiL l X) g (K + 1) x = 0 := by
    apply Complex.ext
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (aRing rg xc N (Layer.phiL l X) g (K + 1) x).re)
        fun h' ↦ hx (h3 h')
    · exact image_eq_zero_of_notMem_tsupport (f := fun x ↦
          (aRing rg xc N (Layer.phiL l X) g (K + 1) x).im)
        fun h' ↦ hx (h4 h')
  change (_ * aRing rg xc N (Layer.phiL l X) g (K + 1) x).re = 0
  rw [ha0]; simp

/-- The velocity error `KN K packet - vKRing` on the half-plane `r > 0` has `C^j` norm at most a
constant times the `C^j` norm of the remainder `r_K`, from the facts `KaxiFacts` of the velocity
law. -/
private theorem lemma42ring_size_conv (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ), ContDiff ℝ ∞ g →
      tsupport g ⊆ Metric.ball (0 : R2) ℓ' → ∀ (K : ℕ) (ϑ : ℝ),
        cnormVOn (halfPlaneN rg xc) j (fun x ↦
          KN Kop xc (Layer.packet N l X ϑ g) x - vKRing rg xc N (Layer.phiL l X) ϑ g K x) ≤
          ENNReal.ofReal C * Analysis.cnorm j (rKRing rg xc N (Layer.phiL l X) ϑ g K) := by
  have hR : rg.R₀ < rg.r₀ := by linarith [rg.R₀_le, rg.r₀_pos]
  obtain ⟨C, hC⟩ := hK.cbound_div rg.R₀ hR j
  refine ⟨C, C.val_nonneg, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ
  set r := rKRing rg xc N (Layer.phiL l X) ϑ g K
  obtain ⟨hrs, hrT⟩ := contDiff_rK_ring_tsupport_subset rg xc hxc X M γ CX ℓ' h N hN l
      hl g hg hsupp K ϑ
  have hsuppr : tsupport r ⊆ Metric.ball (0 : R2) ℓ' := hrT.trans hsupp
  have hℓR : ℓ' ≤ rg.R₀ / 2 := h.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  set hh : R2 → ℝ := fun y ↦ r (y - xc) with hhh
  have hhs : ContDiff ℝ ∞ hh := hrs.comp (contDiff_id.sub contDiff_const)
  have hhT : tsupport hh ⊆ Metric.closedBall (0 : R2) rg.R₀ := by
    refine Layer.tsupport_subset_of_eq_zero_off Metric.isClosed_closedBall fun y hy ↦ ?_
    have hy' : rg.R₀ < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hxc' : ‖xc‖ ≤ rg.R₀ / 2 := hxc
    have hn : y - xc ∉ Metric.ball (0 : R2) ℓ' := by
      intro hm
      rw [Metric.mem_ball, dist_zero_right] at hm
      have := norm_sub_norm_le y xc
      linarith
    change r (y - xc) = 0
    exact image_eq_zero_of_notMem_tsupport (f := r) fun hm ↦ hn (hsuppr hm)
  have hhc : HasCompactSupport hh :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) rg.R₀) (isClosed_tsupport hh) hhT
  have hSS : IsSmoothSupportedIn (Metric.closedBall (0 : R2) rg.R₀) hh := ⟨hhs, hhc, hhT⟩
  have hopen : IsOpen (halfPlaneN rg xc) := by
    have hc : Continuous (fun x : R2 ↦ rg.radN xc x) := by
      unfold RingGeom.radN RingGeom.rad Ring3D.rr
      fun_prop
    exact isOpen_lt continuous_const hc
  have hmem : ∀ x ∈ halfPlaneN rg xc, xc + x ∈ Ring3D.halfPlane rg.r₀ := by
    intro x hx
    have hx' : 0 < rg.r₀ + (xc + x) 1 := hx
    change -rg.r₀ < (xc + x) 1
    linarith
  have hEq : ∀ i : Fin 2, EqOn (fun x ↦
      (KN Kop xc (Layer.packet N l X ϑ g) x - vKRing rg xc N (Layer.phiL l X) ϑ g K x) i)
      (fun x ↦ Kop (fun y ↦ hh y / Ring3D.rr rg.r₀ y) (xc + x) i) (halfPlaneN rg xc) := by
    intro i x hx
    change (KN Kop xc (Layer.packet N l X ϑ g) x - vKRing rg xc N (Layer.phiL l X) ϑ g K x) i = _
    rw [KN_packet_sub_vK_ring rg Kop hK xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ x hx]
    change Kop (fun y ↦ r (y - xc) / rg.radN xc (y - xc)) (xc + x) i =
        Kop (fun y ↦ hh y / Ring3D.rr rg.r₀ y) (xc + x) i
    have hfun : (fun y ↦ r (y - xc) / rg.radN xc (y - xc)) = fun y ↦ hh y / Ring3D.rr rg.r₀ y := by
      funext y
      simp only [hhh, RingGeom.radN, RingGeom.rad, add_sub_cancel]
    rw [hfun]
  have hcn : BoussinesqBlowup.cnorm j hh ≤ Analysis.cnorm j r := by
    change Analysis.cnormOn univ j hh ≤ _
    rw [← Analysis.cnormOn_univ]
    have hfun : hh = fun y ↦ r (-xc + y) := by funext y; simp only [hhh, sub_eq_neg_add]
    rw [hfun]
    exact cnormOn_comp_const_add_le (-xc) (fun x _ ↦ Set.mem_univ _) j r
  have hcomp : ∀ i : Fin 2,
      Analysis.cnormOn (halfPlaneN rg xc) j (fun x ↦
        (KN Kop xc (Layer.packet N l X ϑ g) x - vKRing rg xc N (Layer.phiL l X) ϑ g K x) i) ≤
        ENNReal.ofReal C * Analysis.cnorm j r := by
    intro i
    rw [Evolution.cnormOn_congr hopen (hEq i) j, ENNReal.ofReal_coe_nnreal]
    calc Analysis.cnormOn (halfPlaneN rg xc) j (fun x ↦
        Kop (fun y ↦ hh y / Ring3D.rr rg.r₀ y) (xc + x) i)
        ≤ Analysis.cnormOn (Ring3D.halfPlane rg.r₀) j (fun x ↦
          Kop (fun y ↦ hh y / Ring3D.rr rg.r₀ y) x i) :=
          cnormOn_comp_const_add_le xc hmem j (fun x ↦
            Kop (fun y ↦ hh y / Ring3D.rr rg.r₀ y) x i)
      _ ≤ C * BoussinesqBlowup.cnorm j hh := hC hh hSS i
      _ ≤ C * Analysis.cnorm j r := by gcongr
  unfold cnormVOn
  exact max_le (hcomp 0) (hcomp 1)

/-- Lemma 4.2 on the ring, the velocity error: on the half-plane `r > 0` the recentred velocity of
the packet differs from `vKRing` by at most `C (γ + CX) ^ e G0 (2 N l) ^ j (λ / (N l)) ^ (K + 1)`
in `C^j`, so each extra term of the expansion gains a factor `λ / (N l)`. -/
theorem exists_cnormVOn_KN_packet_sub_vK_ring_le :
    ∀ (rg : RingGeom) (Kop : (R2 → ℝ) → R2 → R2), Ring3D.KaxiFacts rg.r₀ Kop →
    ∀ (imax : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e' : ℕ,
    ∀ (xc : R2), rg.NodeOK xc →
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHypRing rg g ℓ' G0 lam (N * l) imax →
      ∀ (j K : ℕ) (ϑ : ℝ), j + 2 * K + 2 ≤ imax →
        cnormVOn (halfPlaneN rg xc) j (fun x ↦
          KN Kop xc (Layer.packet N l X ϑ g) x - vKRing rg xc N (Layer.phiL l X) ϑ g K x) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e' *
            (G0 * (2 * N * l) ^ j * (lam / (N * l)) ^ (K + 1))) := by
  intro rg Kop hK imax
  obtain ⟨C, hC0, e, hC⟩ := lemma42ring_size_rK rg imax
  choose Cc hCc0 hCc using fun j ↦ lemma42ring_size_conv rg Kop hK j
  have hCs0 : 0 ≤ ∑ k ∈ Finset.range (imax + 1), Cc k := Finset.sum_nonneg fun k _ ↦ hCc0 k
  refine ⟨(∑ k ∈ Finset.range (imax + 1), Cc k) * C, by positivity, e, ?_⟩
  intro xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hEnv j K ϑ hjK
  have h1 := hCc j xc hxc X M γ CX ℓ' h N hN l hl g hEnv.smooth hEnv.supp K ϑ
  have h2 := hC xc hxc X M γ CX ℓ' h N hN l hl g G0 lam hEnv j K ϑ hjK
  have hj : Cc j ≤ ∑ k ∈ Finset.range (imax + 1), Cc k :=
    Finset.single_le_sum (fun k _ ↦ hCc0 k) (Finset.mem_range.mpr (by omega))
  calc cnormVOn (halfPlaneN rg xc) j
        (fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x - vKRing rg xc N (Layer.phiL l X) ϑ g K x)
      ≤ ENNReal.ofReal (Cc j) * Analysis.cnorm j (rKRing rg xc N (Layer.phiL l X) ϑ g K) := h1
    _ ≤ ENNReal.ofReal (∑ k ∈ Finset.range (imax + 1), Cc k) *
          ENNReal.ofReal (C * (γ + CX) ^ e * (G0 * (2 * N * l) ^ j * (lam / (N * l)) ^ (K + 1))) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hj) h2
    _ = _ := by rw [← ENNReal.ofReal_mul hCs0]; congr 1; ring

/-- A phase satisfying the ring phase hypotheses is smooth. -/
theorem contDiff_of_phaseHypRing (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHypRing X M γ CX ℓ') : ContDiff ℝ ∞ X := by
  obtain ⟨G, hG⟩ := h.poly
  have hXG : X = Analysis.Poly.eval G := funext hG
  have hrepr : Analysis.Poly.eval G = fun x ↦ ∑ ij : Analysis.Idx M,
      (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        Analysis.monom ij.val.1 ij.val.2 x := by
    funext x; unfold Analysis.Poly.eval Analysis.monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hXG, hrepr]; exact ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _

/-- The truncated amplitude `A_K` is smooth. -/
theorem contDiff_ARing (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    ContDiff ℝ ∞ (ARing rg xc N (Layer.phiL l X) g K) := by
  have hA : ∀ k, ContDiff ℝ ∞ (aRing rg xc N (Layer.phiL l X) g k) := fun k ↦ by
    obtain ⟨h1, h2, -, -⟩ := contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact Layer.contDiff_of_re_im h1 h2
  change ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.range (K + 1), aRing rg xc N (Layer.phiL l X) g k x)
  exact ContDiff.sum fun k _ ↦ hA k

/-- Partial derivatives of the truncated stream function: the derivatives of the real and imaginary
amplitude against `cos` and `sin`, minus `N l` times the amplitude times `∂_i X`. -/
theorem pd_PsiK_ring (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (K : ℕ) (ϑ : ℝ)
    (i : Fin 2) (x : R2) :
    pd i (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K) x =
      pd i (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) x * Real.cos (Layer.phaseΦ N l X ϑ x)
        - pd i (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) x *
          Real.sin (Layer.phaseΦ N l X ϑ x)
        - N * l * ((ARing rg xc N (Layer.phiL l X) g K x).re * Real.sin (Layer.phaseΦ N l X ϑ x)
            + (ARing rg xc N (Layer.phiL l X) g K x).im *
              Real.cos (Layer.phaseΦ N l X ϑ x)) * pd i X x := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hXd : Differentiable ℝ X :=
    (contDiff_of_phaseHypRing X M γ CX ℓ' h.hx).differentiable hinf
  have hAd : Differentiable ℝ (ARing rg xc N (Layer.phiL l X) g K) :=
    (contDiff_ARing rg xc hxc X M γ CX ℓ' h N
      hN l hl g hg hsupp K).differentiable hinf
  have hφd : DifferentiableAt ℝ (Layer.phiL l X) x := (hXd x).const_mul (l : ℝ)
  obtain ⟨hEd, hEp⟩ := Layer.pdC_exp_I_mul_add i N ϑ hφd
  have hφp : pd i (Layer.phiL l X) x = l * pd i X x := pd_const_mul (l : ℝ) _ i _
  have hre := Layer.pd_re_apply_eq_re_pdC (hAd x) i
  have him := Layer.pd_im_apply_eq_im_pdC (hAd x) i
  have hprod : DifferentiableAt ℝ (fun y ↦ ARing rg xc N (Layer.phiL l X) g K y *
      Complex.exp (Complex.I * ((N * Layer.phiL l X y + ϑ : ℝ) : ℂ))) x := (hAd x).fun_mul hEd
  unfold PsiK_ring
  rw [Layer.pd_re_apply_eq_re_pdC hprod i,
    Layer.pdC_mul_apply i (hAd x) hEd, hEp, hφp]
  have hE : Complex.exp (Complex.I * ((N * Layer.phiL l X x + ϑ : ℝ) : ℂ)) =
      (Real.cos (Layer.phaseΦ N l X ϑ x) : ℂ) + (Real.sin (Layer.phaseΦ N l X ϑ x) : ℂ) *
        Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; rfl
  rw [hE]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [← hre, ← him]
  ring

/-- The explicit velocity splits as `sin Φ vSRing + cos Φ vCRing`, the structure of the packet
velocity used by the stage. -/
theorem vK_ring_eq_sin_add_cos (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (K : ℕ) (ϑ : ℝ) :
    ∀ x, vKRing rg xc N (Layer.phiL l X) ϑ g K x =
      Real.sin (Layer.phaseΦ N l X ϑ x) • vSRing rg xc N l X g K x +
        Real.cos (Layer.phaseΦ N l X ϑ x) • vCRing rg xc N l X g K x := by
  intro x
  have h0 := pd_PsiK_ring rg xc hxc X M γ CX ℓ' h N hN l hl g
      hg hsupp K ϑ 0 x
  have h1 := pd_PsiK_ring rg xc hxc X M γ CX ℓ' h N hN l hl g
      hg hsupp K ϑ 1 x
  unfold vKRing perpGrad
  rw [h0, h1]
  unfold vSRing vCRing vParSRing vParCRing vPerpSRing vPerpCRing perpGrad
  ext j
  fin_cases j <;> simp [e] <;> ring

/-- The truncated amplitude vanishes off the support of the envelope. -/
private theorem lemma42ring_structure_support_AK_aux (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    ∀ y, y ∉ tsupport g →
      (ARing rg xc N (Layer.phiL l X) g K y).re = 0 ∧
      (ARing rg xc N (Layer.phiL l X) g K y).im = 0 := by
  intro y hy
  have hk : ∀ k, (aRing rg xc N (Layer.phiL l X) g k y).re = 0 ∧
      (aRing rg xc N (Layer.phiL l X) g k y).im = 0 := by
    intro k
    obtain ⟨-, -, h3, h4⟩ := contDiff_aRing_re_im rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp k
    exact ⟨image_eq_zero_of_notMem_tsupport (f := fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).re)
        (fun hx ↦ hy (h3 hx)),
      image_eq_zero_of_notMem_tsupport (f := fun x ↦ (aRing rg xc N (Layer.phiL l X) g k x).im)
        (fun hx ↦ hy (h4 hx))⟩
  unfold ARing
  rw [Complex.re_sum, Complex.im_sum]
  exact ⟨Finset.sum_eq_zero fun k _ ↦ (hk k).1, Finset.sum_eq_zero fun k _ ↦ (hk k).2⟩

/-- The four parts of the packet velocity vanish off the support of the envelope. -/
theorem vParts_ring_eq_zero_of_notMem (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    ∀ x, x ∉ tsupport g →
      vParSRing rg xc N l X g K x = 0 ∧ vParCRing rg xc N l X g K x = 0 ∧
        vPerpSRing rg xc N l X g K x = 0 ∧ vPerpCRing rg xc N l X g K x = 0 := by
  have hAK := lemma42ring_structure_support_AK_aux rg xc hxc X M γ CX ℓ' h N hN l hl g hg hsupp K
  have hV : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
  have hre0 : ∀ i, ∀ y ∈ (tsupport g)ᶜ,
      pd i (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).re) y = 0 :=
    fun i ↦ Layer.pd_eq_zero_of_eqOn_zero hV (fun y hy ↦ (hAK y hy).1) i
  have him0 : ∀ i, ∀ y ∈ (tsupport g)ᶜ,
      pd i (fun y ↦ (ARing rg xc N (Layer.phiL l X) g K y).im) y = 0 :=
    fun i ↦ Layer.pd_eq_zero_of_eqOn_zero hV (fun y hy ↦ (hAK y hy).2) i
  intro x hx
  obtain ⟨hre, him⟩ := hAK x hx
  unfold vParSRing vParCRing vPerpSRing vPerpCRing perpGrad
  rw [hre, him, hre0 0 x hx, hre0 1 x hx, him0 0 x hx, him0 1 x hx]
  simp

/-- Offsets within `R₀` of an admissible node are at positive distance from the axis. -/
theorem radN_pos_of_mem_ball (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc) :
    ∀ y ∈ Metric.ball (0 : R2) rg.R₀, 0 < rg.radN xc y := by
  intro y hy
  have hR := rg.R₀_pos
  have hRr := rg.R₀_le
  have hy' : ‖y‖ < rg.R₀ := by simpa using hy
  have h1 : |y 1| ≤ ‖y‖ := by
    have := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at this
  have h2 : |xc 1| ≤ ‖xc‖ := by
    have := PiLp.norm_apply_le xc 1; rwa [Real.norm_eq_abs] at this
  have h3 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
  have e1 : rg.radN xc y = (rg.r₀ + xc 1) + y 1 := by cas
  rw [e1]
  have := abs_le.mp (h1.trans hy'.le)
  have := abs_le.mp (h2.trans h3)
  linarith

end Layer
end Ring
end EulerBlowup
