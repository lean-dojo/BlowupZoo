/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.TimeRates.Shear.NonlocalShear
import EulerBlowup.Layer.TimeRates.Amplitudes
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.MovingNode
import EulerBlowup.Layer.TimeRates.NonlocalShear.Corrector

public import EulerBlowup.SolutionConstruction.LayerRows.SiteGradJets.PacketVelocity

/-!
# Time rows of the kernel jets at the node

Time rows of a spatial jet `∂^v`, taken at the node, of the kernel response `KN` to one slot source
of the ring piece (`timeRows_iterPartial_KN_rK_ring`). The proof uses the mixed rows of the
phase-modulated amplitude (`time_rates_site_grad_disp_ring_s_pot_1_aux_hhrows`).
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

/-- Mixed rows of the phase-modulated amplitude. -/
private theorem time_rates_site_grad_disp_ring_s_pot_1_aux_hhrows (rg : RingGeom)
    (jm imax K kx : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, Layer.PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      jm + kx + 2 * (K + 1) ≤ imax →
    ∀ (ϑ : ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        Layer.rKRing rg (xc z.1) N (Layer.phiL l (X z.1)) ϑ (g z.1) K z.2) (Icc a b ×ˢ univ) ∧
      (∀ s ∈ Icc a b, tsupport (fun y ↦
        Layer.rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K y) ⊆
        Metric.ball (0 : R2) ℓ') ∧
      ∀ (Gc Θ₂ : ℝ), 0 ≤ Gc → μ * Θ ≤ Θ₂ →
      (∀ n ≤ jm, ∀ t ∈ Icc a b, Layer.phaseConv G (μ * Θ) n t ≤ Gc * Θ₂ ^ n) →
      ∀ n ≤ jm, ∀ w : List (Fin 2), n + w.length ≤ jm + kx → ∀ t ∈ Icc a b, ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ Layer.rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K x) (Icc a b) t) y| ≤
          (C * (γ + CX + Ξ₀ + Ξc) ^ e * Gc * (lam / (N * l)) ^ (K + 1)) *
            (2 * ((1 + 4 * N * l * Ξ₀ * ℓ') * Θ₂)) ^ n *
              (2 * (lam + N * l * (2 * γ + CX + Ξ₀))) ^ w.length := by
  obtain ⟨CT, hCT0, eT, hT⟩ := Layer.timeRows_rK_envelope_ring_s_asm_5_aux_main rg jm imax K
  refine ⟨2 * 2 ^ ((jm + kx) ^ 2) * CT, by positivity, eT, ?_⟩
  intro a b hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hrate N hN l hl g G lam hg
      hμlam hr0lam hKi ϑ
  obtain ⟨_, hlam1, hlamN, _, _, -, -⟩ := Layer.timeRows_parA_aux_grows hab hg
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hℓ : 0 < ℓ' := (hX a ha).ℓ'_pos
  have hγ := (hX a ha).one_le_γ
  have hCX := (hX a ha).CX_pos
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hNl : 0 < N * l := mul_pos hN0 hl0
  have hlam0 : 0 ≤ lam := by linarith
  have hΘ0 : 0 ≤ Θ := by linarith
  have hX0 : ∀ s ∈ Icc a b, X s 0 = 0 := fun s hs ↦ (hX s hs).hx.zero
  obtain ⟨hTrs, hTis, _, hTrows⟩ :=
    hT hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hrate N hN l hl g G lam hg hμlam hr0lam
  set Tr : ℝ → R2 → ℝ := fun s x ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
    (Layer.aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (K + 1) x).re with hTr
  set Ti : ℝ → R2 → ℝ := fun s x ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
    (Layer.aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (K + 1) x).im with hTi
  set Cf : ℝ → R2 → ℝ := fun s y ↦ Real.cos ((N * l) * X s y + ϑ) with hCfd
  set Sf : ℝ → R2 → ℝ := fun s y ↦ Real.sin ((N * l) * X s y + ϑ) with hSfd
  set om : ℝ → R2 → ℝ := fun s y ↦
      Layer.rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K y with hom
  have homeq : ∀ s y, om s y = Cf s y * Tr s y - Sf s y * Ti s y := by
    intro s y
    simp only [hom, hTr, hTi, hCfd, hSfd,
        Layer.shearDecomp_nonlocal_rows_ring_s_pot_1_aux_rK_re, Layer.phiL]
    ring_nf
  have homfun : om = fun s y ↦ Cf s y * Tr s y + (-1) * (Sf s y * Ti s y) := by
    funext s y; rw [homeq]; ring
  have hphase : Layer.EnvSmooth (Icc a b) (fun s y ↦ (N * l) * X s y + ϑ) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (N * l) * X z.1 z.2 + ϑ) (Icc a b ×ˢ univ)
    exact (contDiffOn_const.mul hXs).add contDiffOn_const
  have hCfs : Layer.EnvSmooth (Icc a b) Cf := hphase.cos
  have hSfs : Layer.EnvSmooth (Icc a b) Sf := hphase.sin
  have homs : Layer.EnvSmooth (Icc a b) om := by
    rw [homfun]; exact (hCfs.mul hTrs).add (contDiffOn_const.mul (hSfs.mul hTis))
  have hgsl := fun s hs ↦ Layer.timeRows_parA_aux_gslice hg s hs
  have hsupp : ∀ s ∈ Icc a b, tsupport (om s) ⊆ Metric.ball (0 : R2) ℓ' := by
    intro s hs
    have hks :=
      (Layer.contDiff_aRing_tsupport_subset rg (xc s) (hxc s hs) (X s) M γ CX ℓ' (hX s hs)
          N hN l hl (g s)
      (hgsl s hs).1 (hgsl s hs).2 (K + 1)).2
    refine (closure_mono ?_).trans (hks.trans (hgsl s hs).2)
    intro y hy
    rw [Function.mem_support] at hy ⊢
    intro h0
    apply hy
    change Layer.rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K y = 0
    unfold Layer.rKRing; rw [h0, mul_zero, Complex.zero_re]
  refine ⟨homs, hsupp, ?_⟩
  intro Gc Θ₂ hGc0 hΘ₂ hGgeo n hn w hnw t ht y
  have hΘΘ : Θ ≤ Θ₂ := le_trans (by nlinarith) hΘ₂
  have hΘ20 : 0 ≤ Θ₂ := hΘ0.trans hΘΘ
  set Λ : ℝ := lam + N * l * (2 * γ + CX + Ξ₀) with hΛ
  set τ : ℝ := (1 + 4 * N * l * Ξ₀ * ℓ') * Θ₂ with hτ
  have hΛlam : lam ≤ Λ := by
    have h0 : 0 ≤ N * l * (2 * γ + CX + Ξ₀) := by positivity
    rw [hΛ]; linarith
  have hΛ1 : 1 ≤ Λ := hlam1.trans hΛlam
  have hΛ0 : 0 ≤ Λ := by linarith
  have hμΛ : μ ≤ Λ := hμlam.trans hΛlam
  have hτΘ : Θ₂ ≤ τ := by
    have h0 : 0 ≤ 4 * N * l * Ξ₀ * ℓ' * Θ₂ := by positivity
    rw [hτ]; linarith
  have hτ0 : 0 ≤ τ := hΘ20.trans hτΘ
  set A : ℝ := CT * (γ + CX + Ξ₀ + Ξc) ^ eT * Gc * (lam / (N * l)) ^ (K + 1) with hA
  set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  have hSo : IsOpen S := Metric.isOpen_ball
  have hrowX1 : ∀ m, 1 ≤ m → m ≤ jm → ∀ (i : Fin 2), ∀ z ∈ S,
      |iteratedPartialDeriv [i] (fun x ↦ iteratedDerivWithin m (fun s' ↦ X s' x) (Icc a b) t) z| ≤
          Ξ₀ * Θ ^ m := by
    intro m hm1 hm i z hz
    have h := hXr.2.2.2.2 m hm1 hm t ht [i] z hz
    simpa using h
  have hDt : ∀ m, 1 ≤ m → m ≤ jm → ∀ (v : List (Fin 2)), ∀ z ∈ S,
      |(N * l) * iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin m (fun s' ↦ X s' x) (Icc a b) t) z| ≤
        1 * τ ^ m * Λ ^ v.length := by
    intro m hm1 hm v z hz
    rw [abs_mul, abs_of_pos hNl, one_mul]
    have hτm : (4 * N * l * Ξ₀ * ℓ') * Θ₂ ^ m ≤ τ ^ m := by
      rw [hτ, mul_pow]
      have h1 : 4 * N * l * Ξ₀ * ℓ' ≤ (1 + 4 * N * l * Ξ₀ * ℓ') ^ m := by
        calc 4 * N * l * Ξ₀ * ℓ' ≤ (1 + 4 * N * l * Ξ₀ * ℓ') ^ 1 := by rw [pow_one]; linarith
          _ ≤ (1 + 4 * N * l * Ξ₀ * ℓ') ^ m :=
              pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ 4 * N * l * Ξ₀ * ℓ' by positivity]) hm1
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    rcases v with _ | ⟨i, v'⟩
    · have hnode := Layer.shearDecomp_nonlocal_rows_aux_node hab X hXs hX0 m t ht (2 * ℓ')
          (Ξ₀ * Θ ^ m) (by linarith)
        (by positivity) (hrowX1 m hm1 hm) z hz
      simp only [iteratedPartialDeriv_word, List.length_nil, pow_zero, mul_one]
      calc N * l * |iteratedDerivWithin m (fun s' ↦ X s' z) (Icc a b) t| ≤
            N * l * (2 * (Ξ₀ * Θ ^ m) * (2 * ℓ')) :=
            mul_le_mul_of_nonneg_left hnode hNl.le
        _ = (4 * N * l * Ξ₀ * ℓ') * Θ ^ m := by ring
        _ ≤ (4 * N * l * Ξ₀ * ℓ') * Θ₂ ^ m := by gcongr
        _ ≤ τ ^ m := hτm
    · have hb := hXr.2.2.2.2 m hm1 hm t ht (i :: v') z hz
      simp only [List.length_cons, Nat.add_sub_cancel] at hb
      have hΘm : Θ ^ m ≤ τ ^ m := pow_le_pow_left₀ hΘ0 (hΘΘ.trans hτΘ) m
      have hNlΞ : N * l * Ξ₀ ≤ Λ := by rw [hΛ]; nlinarith [hlam0, hγ, hCX.le, hNl.le]
      calc N * l * |iteratedPartialDeriv (i :: v') (fun x ↦
            iteratedDerivWithin m (fun s' ↦ X s' x) (Icc a b) t) z|
          ≤ N * l * (Ξ₀ * μ ^ v'.length * Θ ^ m) := mul_le_mul_of_nonneg_left hb hNl.le
        _ = (N * l * Ξ₀) * μ ^ v'.length * Θ ^ m := by ring
        _ ≤ Λ * Λ ^ v'.length * τ ^ m := by
            have hμv : μ ^ v'.length ≤ Λ ^ v'.length := pow_le_pow_left₀ (by linarith) hμΛ _
            gcongr
        _ = τ ^ m * Λ ^ (i :: v').length := by rw [List.length_cons, pow_succ]; ring
  have hDx : ∀ (v : List (Fin 2)), 1 ≤ v.length → ∀ z ∈ S,
      |(N * l) * iteratedPartialDeriv v (fun x ↦ X t x) z| ≤ 1 * Λ ^ v.length := by
    intro v hv z hz
    rw [abs_mul, abs_of_pos hNl, one_mul]
    have hb := (Layer.timeRows_aRing_ring_aux_phase0 rg X M γ CX ℓ' hX t ht).2.1 v hv z hz
    have h1 : N * l * (2 * γ + CX) ≤ Λ := by rw [hΛ]; nlinarith [hlam0, hΞ, hNl.le]
    calc N * l * |iteratedPartialDeriv v (X t) z| ≤
          N * l * (2 * γ + CX) := mul_le_mul_of_nonneg_left hb hNl.le
      _ ≤ Λ := h1
      _ ≤ Λ ^ v.length := by
          calc Λ = Λ ^ 1 := (pow_one Λ).symm
            _ ≤ Λ ^ v.length := pow_le_pow_right₀ hΛ1 hv
  have htrig := Layer.timeRows_realPacket_aux_trig hab S X hXs (N * l) ϑ ht hΛ1 hτ0
      (fun _ ↦ (1 : ℝ))
      (fun _ ↦ le_rfl)
    (fun _ _ _ ↦ le_rfl) jm hDt hDx (jm + kx)
  have hKeq : ((2 : ℝ) ^ (jm + kx) * 1) ^ (jm + kx) = 2 ^ ((jm + kx) ^ 2) := by
    rw [mul_one, ← pow_mul, pow_two]
  have hCfb : ∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s' ↦ Cf s' x) (Icc a b) t) z| ≤
        (2 ^ ((jm + kx) ^ 2) * τ ^ m) * Λ ^ v.length := by
    intro m hm v hv z hz
    have h := (htrig m (hm.trans hn) v (by omega) z hz).2
    rw [hKeq] at h
    simpa [hCfd, mul_assoc] using h
  have hSfb : ∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s' ↦ Sf s' x) (Icc a b) t) z| ≤
        (2 ^ ((jm + kx) ^ 2) * τ ^ m) * Λ ^ v.length := by
    intro m hm v hv z hz
    have h := (htrig m (hm.trans hn) v (by omega) z hz).1
    rw [hKeq] at h
    simpa [hSfd, mul_assoc] using h
  have hTb : ∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s' ↦ Tr s' x) (Icc a b) t) z| ≤
          (A * Θ₂ ^ m) * Λ ^ v.length ∧
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s' ↦ Ti s' x) (Icc a b) t) z| ≤
          (A * Θ₂ ^ m) * Λ ^ v.length := by
    intro m hm v hv z hz
    obtain ⟨h1, h2⟩ := hTrows m (hm.trans hn) t ht v (by omega) z hz
    have hpc := hGgeo m (hm.trans hn) t ht
    have hbound : CT * (γ + CX + Ξ₀ + Ξc) ^ eT *
        (Layer.phaseConv G (μ * Θ) m t * (lam / (N * l)) ^ (K + 1)) * lam ^ v.length ≤
        (A * Θ₂ ^ m) * Λ ^ v.length := by
      have hlw : lam ^ v.length ≤ Λ ^ v.length := pow_le_pow_left₀ hlam0 hΛlam _
      have hc0 : 0 ≤ CT * (γ + CX + Ξ₀ + Ξc) ^ eT := by positivity
      have hr0 : 0 ≤ (lam / (N * l)) ^ (K + 1) := by positivity
      calc CT * (γ + CX + Ξ₀ + Ξc) ^ eT *
            (Layer.phaseConv G (μ * Θ) m t * (lam / (N * l)) ^ (K + 1)) * lam ^ v.length
          ≤ CT * (γ + CX + Ξ₀ + Ξc) ^ eT * ((Gc * Θ₂ ^ m) * (lam / (N * l)) ^ (K + 1)) *
            Λ ^ v.length :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpc hr0) hc0) hlw
              (pow_nonneg hlam0 _) (by positivity)
        _ = (A * Θ₂ ^ m) * Λ ^ v.length := by rw [hA]; ring
    exact ⟨h1.trans hbound, h2.trans hbound⟩
  have hprod : ∀ (P T : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) P → Layer.EnvSmooth (Icc a b) T →
      (∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
        |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s' ↦ P s' x) (Icc a b) t) z| ≤
          (2 ^ ((jm + kx) ^ 2) * τ ^ m) * Λ ^ v.length) →
      (∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
        |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s' ↦ T s' x) (Icc a b) t) z| ≤
          (A * Θ₂ ^ m) * Λ ^ v.length) →
      ∀ z ∈ S, |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s' ↦ P s' x * T s' x) (Icc a b) t) z| ≤
        (2 ^ ((jm + kx) ^ 2) * A) * (2 * τ) ^ n * (2 * Λ) ^ w.length := by
    intro P T hPs hTs hPb hTb' z hz
    have hL := Layer.timeRows_quad_pres_aux_leib2 hab hSo P T hPs hTs n w.length (fun m ↦
        2 ^ ((jm + kx) ^ 2) * τ ^ m)
      (fun m ↦ A * Θ₂ ^ m) Λ t ht hPb hTb' w le_rfl z hz
    refine hL.trans ?_
    have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 ^ ((jm + kx) ^ 2) * τ ^ i) *
        (A * Θ₂ ^ (n - i)) ≤
        2 ^ ((jm + kx) ^ 2) * A * (2 * τ) ^ n := by
      have e : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 ^ ((jm + kx) ^ 2) * τ ^ i) *
          (A * Θ₂ ^ (n - i)) =
          2 ^ ((jm + kx) ^ 2) * A * ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * τ ^ i * Θ₂ ^ (n - i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left
          (Layer.shearDecomp_nonlocal_rows_ring_s_pot_1_aux_binom n τ Θ₂ hΘ20 hτΘ) (by positivity)
    calc 2 ^ w.length * (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (2 ^ ((jm + kx) ^ 2) * τ ^ i) * (A * Θ₂ ^ (n - i))) *
          Λ ^ w.length
        ≤ 2 ^ w.length * (2 ^ ((jm + kx) ^ 2) * A * (2 * τ) ^ n) * Λ ^ w.length := by gcongr
      _ = (2 ^ ((jm + kx) ^ 2) * A) * (2 * τ) ^ n * (2 * Λ) ^ w.length := by rw [mul_pow 2 Λ]; ring
  have hP1 := hprod Cf Tr hCfs hTrs hCfb (fun m hm v hv z hz ↦ (hTb m hm v hv z hz).1)
  have hP2 := hprod Sf Ti hSfs hTis hSfb (fun m hm v hv z hz ↦ (hTb m hm v hv z hz).2)
  have hRHS0 : 0 ≤ (2 * 2 ^ ((jm + kx) ^ 2) * CT * (γ + CX + Ξ₀ + Ξc) ^ eT * Gc *
      (lam / (N * l)) ^ (K + 1)) *
      (2 * ((1 + 4 * N * l * Ξ₀ * ℓ') * Θ₂)) ^ n * (2 * (lam + N * l * (2 * γ + CX + Ξ₀))) ^
        w.length := by positivity
  have hom0 : ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → om s x = 0 := fun s hs x hx ↦
    image_eq_zero_of_notMem_tsupport (f := om s) fun h' ↦ hx (hsupp s hs h')
  by_cases hyV : y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ')
  swap
  · rw [show (fun x ↦ iteratedDerivWithin n (fun s ↦
        Layer.rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n (fun s ↦ om s x) (Icc a b) t from rfl,
      Layer.timeRows_parA_aux_offV om ℓ' hℓ hom0 n t ht w y hyV, abs_zero]
    exact hRHS0
  have hyS : y ∈ S := Metric.ball_subset_ball (by linarith) hyV
  rw [show (fun x ↦ iteratedDerivWithin n (fun s ↦
      Layer.rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ om s x) (Icc a b) t from rfl, homfun,
    Layer.timeRows_aRing_ring_aux_add2 hab (fun s x ↦ Cf s x * Tr s x) (fun s x ↦
      (-1) * (Sf s x * Ti s x))
      (hCfs.mul hTrs) (show Layer.EnvSmooth (Icc a b) (fun s x ↦ (-1) * (Sf s x * Ti s x)) from
        contDiffOn_const.mul (hSfs.mul hTis)) n t ht w y,
    Layer.timeRows_parA_aux_cmul]
  calc |iteratedPartialDeriv w (fun x ↦
        iteratedDerivWithin n (fun s ↦ Cf s x * Tr s x) (Icc a b) t) y +
        -1 * iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ Sf s x * Ti s x) (Icc a b) t) y|
      ≤ |iteratedPartialDeriv w (fun x ↦
        iteratedDerivWithin n (fun s ↦ Cf s x * Tr s x) (Icc a b) t) y| +
          |iteratedPartialDeriv w (fun x ↦
              iteratedDerivWithin n (fun s ↦ Sf s x * Ti s x) (Icc a b) t) y| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_neg, abs_one, one_mul]
    _ ≤ (2 ^ ((jm + kx) ^ 2) * A) * (2 * τ) ^ n * (2 * Λ) ^ w.length +
          (2 ^ ((jm + kx) ^ 2) * A) * (2 * τ) ^ n * (2 * Λ) ^ w.length :=
            add_le_add (hP1 y hyS) (hP2 y hyS)
    _ = _ := by rw [hA, hτ, hΛ]; ring

/-- Arithmetic bound `A (L + bs)^j' N^(-2)`. -/
private theorem time_rates_site_grad_disp_ring_s_pot_1_aux_arith2 (β : ℝ) (hβ : 0 < β)
    (Cg c : ℝ) (hc : 1 ≤ c)
    (Kd j' m eB : ℕ) (CB CΩ : ℝ) (hCB : 0 ≤ CB) (hCΩ : 0 ≤ CΩ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N γ CX MX P L bs : ℝ) (l : ℕ), β ≤ 1 / 80 → 2 * j' + m + 6 ≤ Kd →
    (m : ℝ) * (2 * β) ≤ 1 - 2 * β →
      Real.exp 1 ≤ N →
      1 ≤ γ → γ ≤ Real.log N ^ Cg → 0 < CX → CX ≤ Real.log N ^ Cg → 0 ≤ MX →
      MX ≤ (Real.log N ^ Cg) ^ 2 →
      1 ≤ P → P ≤ Real.log N ^ Cg → P ^ 2 ≤ L → 0 ≤ bs → 1 ≤ l →
      CB * (γ + CX + c * (1 + |MX|) + 1) ^ eB *
        ((((j' : ℝ) + 1) * l * CΩ * Real.log N ^ CΩ) *
          (N ^ (2 * β) / (N * l)) ^ (Kd + 1) *
          (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|)))) ^ (m + 1) *
          ((1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))))) ^ 2 *
            (2 * ((1 + 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) *
              ((L + bs) * N ^ (2 * β) + P * (Layer.rowG c (j' - 1 + 1) * (L + P ^ 2)))))) ^ j') ≤
      A * (L + bs) ^ j' * N ^ (-(2 : ℝ)) := by
  obtain ⟨C₁, hC₁1, hC₁⟩ :=
    Layer.shearDecomp_nonlocal_rows_aux_logpow
      (Cg * ((2 * eB + 2 * m + 2 + 8 * j' : ℕ) : ℝ)) 1 one_pos
  obtain ⟨C₂, hC₂1, hC₂⟩ := Layer.shearDecomp_nonlocal_rows_aux_logpow CΩ 1 one_pos
  set r : ℝ := Layer.rowG c (j' - 1 + 1) with hr
  have hr1 : 1 ≤ r := by rw [hr]; unfold Layer.rowG; exact one_le_pow₀ hc
  set D : ℝ := 4 * (8 + 4 * c) ^ 2 * (6 * r * (1 + 8 * c)) with hD
  set A : ℝ := CB * (3 + 2 * c) ^ eB * (((j' : ℝ) + 1) * CΩ) * (8 + 4 * c) ^ (m + 1) * D ^ j' *
      C₁ * C₂ with hA
  refine ⟨A, by positivity, ?_⟩
  intro N γ CX MX P L bs l hβ' hKd hmβ hN hγ1 hγg hCX0 hCXg hMX0 hMXg hP1 hPg hPL hbs hl
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  set g : ℝ := Real.log N ^ Cg with hg
  have hg1 : 1 ≤ g := hP1.trans hPg
  have hg0 : 0 ≤ g := by linarith
  have hlog1 : 1 ≤ Real.log N := by rw [Real.le_log_iff_exp_le hN0]; exact hN
  have hlog0 : 0 ≤ Real.log N := by linarith
  set n2 : ℝ := N ^ (2 * β) with hn2
  set mN : ℝ := N ^ (1 - 2 * β) with hmN
  have hn2_1 : 1 ≤ n2 := Real.one_le_rpow hN1 (by linarith)
  have hmN_1 : 1 ≤ mN := Real.one_le_rpow hN1 (by linarith)
  have hn2_0 : 0 < n2 := by linarith
  have hL1 : 1 ≤ L := le_trans (one_le_pow₀ hP1) hPL
  have hNℓ : N * (γ * N ^ (-(2 * β))) = γ * mN := by
    rw [hmN, Real.rpow_sub hN0, Real.rpow_one, Real.rpow_neg hN0.le]; ring
  have hmn : mN * n2 = N := by
    rw [hmN, hn2, ← Real.rpow_add hN0]; norm_num
  have hgg : g ≤ g ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hg0 hg1
  have hg2_1 : 1 ≤ g ^ 2 := one_le_pow₀ hg1
  have hΞ : c * (1 + |MX|) ≤ 2 * c * g ^ 2 := by
    rw [abs_of_nonneg hMX0]
    have h1 : 1 + MX ≤ 2 * g ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ c)
    linarith
  have hΞ0 : 0 ≤ c * (1 + |MX|) := by positivity
  have hG1 : γ + CX + c * (1 + |MX|) + 1 ≤ (3 + 2 * c) * g ^ 2 := by linarith
  have hG1e : (γ + CX + c * (1 + |MX|) + 1) ^ eB ≤ (3 + 2 * c) ^ eB * (g ^ 2) ^ eB := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hG1 eB
  have hS : 2 * γ + CX + c * (1 + |MX|) ≤ (3 + 2 * c) * g ^ 2 := by linarith
  have hn2N : n2 ≤ N * l := by
    calc n2 ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N * 1 := by rw [Real.rpow_one, mul_one]
      _ ≤ N * l := mul_le_mul_of_nonneg_left hl1 hN0.le
  have hΛ : 2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))) ≤
      N * l * ((8 + 4 * c) * g ^ 2) := by
    rw [← hn2]
    have h1 : N * l * (2 * γ + CX + c * (1 + |MX|)) ≤ N * l * ((3 + 2 * c) * g ^ 2) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have h2 : n2 ≤ N * l * g ^ 2 := hn2N.trans (by
      have := mul_le_mul_of_nonneg_left hg2_1 (show (0 : ℝ) ≤ N * l by positivity)
      simpa using this)
    calc 2 * (n2 + N * l * (2 * γ + CX + c * (1 + |MX|))) ≤
          2 * (N * l * g ^ 2 + N * l * ((3 + 2 * c) * g ^ 2)) := by
          linarith
      _ = N * l * ((8 + 4 * c) * g ^ 2) := by ring
  have hΛ0 : 0 ≤ 2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))) := by positivity
  have hΛm : (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|)))) ^ (m + 1) ≤
      (N * l * ((8 + 4 * c) * g ^ 2)) ^ (m + 1) :=
    pow_le_pow_left₀ hΛ0 hΛ (m + 1)
  have hsq : (1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))))) ^ 2 ≤
      4 * ((8 + 4 * c) * g ^ 2) ^ 2 := by
    have h1 : (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|)))) ≤
        (8 + 4 * c) * g ^ 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]; exact hΛ
    have h0 : 0 ≤ (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|)))) := by
      positivity
    have h2 : 1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|)))) ≤
        2 * ((8 + 4 * c) * g ^ 2) := by
      linarith
    calc _ ≤ (2 * ((8 + 4 * c) * g ^ 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      _ = _ := by ring
  have h5 : (L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2)) ≤ (L + bs) * ((3 * r) * g * n2) := by
    have hPL2 : P * (r * (L + P ^ 2)) ≤ g * (r * (2 * (L + bs))) := by
      have : L + P ^ 2 ≤ 2 * (L + bs) := by linarith
      gcongr
    have hn : (L + bs) * n2 ≤ (L + bs) * (r * g * n2) := by
      have : n2 ≤ r * g * n2 :=
        le_mul_of_one_le_left hn2_0.le (one_le_mul_of_one_le_of_one_le hr1 hg1)
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have hn' : g * (r * (2 * (L + bs))) ≤ (L + bs) * (2 * r * g * n2) := by
      have : g * (r * (2 * (L + bs))) = (L + bs) * (2 * r * g) * 1 := by ring
      rw [this]
      have : (L + bs) * (2 * r * g * n2) = (L + bs) * (2 * r * g) * n2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hn2_1 (by positivity)
    calc (L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2)) =
          (L + bs) * n2 + P * (r * (L + P ^ 2)) := by rw [hn2]
      _ ≤ (L + bs) * (r * g * n2) + (L + bs) * (2 * r * g * n2) := add_le_add hn (hPL2.trans hn')
      _ = (L + bs) * ((3 * r) * g * n2) := by ring
  have h3 : 1 + 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β))) ≤
      l * ((1 + 8 * c) * g ^ 3) * mN := by
    have heq : 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β))) =
        4 * l * (c * (1 + |MX|)) * (γ * mN) := by
      grind
    rw [heq]
    have ha : 4 * l * (c * (1 + |MX|)) * (γ * mN) ≤ 4 * l * (2 * c * g ^ 2) * (g * mN) := by gcongr
    have hb : (1 : ℝ) ≤ l * g ^ 3 * mN := by
      have : (1 : ℝ) ≤ g ^ 3 := one_le_pow₀ hg1
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ l * g ^ 3 * mN := mul_le_mul (mul_le_mul hl1 this zero_le_one (by positivity)) hmN_1
            zero_le_one (by positivity)
    have hsplit : (l : ℝ) * ((1 + 8 * c) * g ^ 3) * mN =
        l * g ^ 3 * mN + 8 * c * (l * g ^ 3 * mN) := by ring
    rw [hsplit]; linarith
  have hbase : (1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))))) ^ 2 *
      (2 * ((1 + 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) *
        ((L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2))))) ≤
      (L + bs) * (D * (g ^ 8 * (l * (mN * n2)))) := by
    calc _ ≤ (4 * ((8 + 4 * c) * g ^ 2) ^ 2) *
          (2 * ((l * ((1 + 8 * c) * g ^ 3) * mN) * ((L + bs) * ((3 * r) * g * n2)))) := by
          gcongr
      _ = (L + bs) * (D * (g ^ 8 * (l * (mN * n2)))) := by rw [hD]; ring
  have hbase0 :
      0 ≤ (1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))))) ^ 2 *
      (2 * ((1 + 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) *
        ((L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2))))) := by positivity
  have hX : ((1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))))) ^ 2 *
      (2 * ((1 + 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) *
        ((L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2)))))) ^ j' ≤
      (L + bs) ^ j' * (D ^ j' * ((g ^ 8) ^ j' * ((l : ℝ) ^ j' * (mN ^ j' * n2 ^ j')))) := by
    calc _ ≤ ((L + bs) * (D * (g ^ 8 * (l * (mN * n2))))) ^ j' := pow_le_pow_left₀ hbase0 hbase j'
      _ = _ := by simp only [mul_pow]
  set q : ℝ := N ^ (2 * β - 1) with hq
  have hlinv1 : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1
  have hlinv0 : 0 ≤ (l : ℝ)⁻¹ := by positivity
  have hlne : (l : ℝ) ≠ 0 := hl0.ne'
  have hratio : N ^ (2 * β) / (N * l) = q * (l : ℝ)⁻¹ := by
    rw [hq, Real.rpow_sub hN0, Real.rpow_one]; field_simp
  have hratio1 : N ^ (2 * β) / (N * l) ≤ 1 := by
    rw [div_le_one (by positivity)]; rw [← hn2]; exact hn2N
  have hratio0 : 0 ≤ N ^ (2 * β) / (N * l) := by positivity
  have h6 : (N ^ (2 * β) / (N * l)) ^ (Kd + 1) ≤
      q ^ (2 * j' + m + 7) * ((l : ℝ)⁻¹) ^ (j' + m + 2) := by
    calc (N ^ (2 * β) / (N * l)) ^ (Kd + 1) ≤ (N ^ (2 * β) / (N * l)) ^ (2 * j' + m + 7) :=
          pow_le_pow_of_le_one hratio0 hratio1 (by omega)
      _ = q ^ (2 * j' + m + 7) * ((l : ℝ)⁻¹) ^ (2 * j' + m + 7) := by rw [hratio, mul_pow]
      _ ≤ q ^ (2 * j' + m + 7) * ((l : ℝ)⁻¹) ^ (j' + m + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hlinv0 hlinv1 (by omega)) (by positivity)
  have hlcancel : (l : ℝ) ^ (j' + m + 2) * ((l : ℝ)⁻¹) ^ (j' + m + 2) = 1 := by cas
  have hNpow : q ^ (2 * j' + m + 7) * N ^ (m + 1) * (mN ^ j' * n2 ^ j') * N ^
      (1 : ℝ) * N ^ (1 : ℝ) =
      N ^ ((2 * β - 1) * ((2 * j' + m + 7 : ℕ) : ℕ) + ((m + 1 : ℕ) : ℕ) + (j' : ℕ) + 1 + 1) := by
    have e1 : q ^ (2 * j' + m + 7) = N ^ ((2 * β - 1) * ((2 * j' + m + 7 : ℕ) : ℕ)) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    have e2 : mN ^ j' * n2 ^ j' = N ^ ((j' : ℕ) : ℝ) := by rw [← mul_pow, hmn, Real.rpow_natCast]
    have e3 : N ^ (m + 1) = N ^ (((m + 1 : ℕ) : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    rw [e1, e2, e3]
    simp only [← Real.rpow_add hN0]
  have hgE : (g ^ 2) ^ eB * (g ^ 2) ^ (m + 1) * (g ^ 8) ^ j' ≤ C₁ * N ^ (1 : ℝ) := by
    have heq : (g ^ 2) ^ eB * (g ^ 2) ^ (m + 1) * (g ^ 8) ^ j' =
        g ^ (2 * eB + 2 * m + 2 + 8 * j') := by ring
    rw [heq, hg, ← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    exact hC₁ N hN
  have hΩ : Real.log N ^ CΩ ≤ C₂ * N ^ (1 : ℝ) := hC₂ N hN
  have hexp : N ^ ((2 * β - 1) * ((2 * j' + m + 7 : ℕ) : ℕ) +
      ((m + 1 : ℕ) : ℕ) + (j' : ℕ) + 1 + 1) ≤ N ^ (-(2 : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have hj0 : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
    have hjb : 0 ≤ (j' : ℝ) * (1 - 4 * β) := mul_nonneg hj0 (by linarith)
    have e : (2 * β - 1) * (2 * (j' : ℝ) + (m : ℝ) + 7) + ((m : ℝ) + 1) + j' + 1 + 1 ≤ -2 := by
      linarith
    push_cast
    linarith [e]
  have step1 : CB * (γ + CX + c * (1 + |MX|) + 1) ^ eB *
        ((((j' : ℝ) + 1) * l * CΩ * Real.log N ^ CΩ) *
          (N ^ (2 * β) / (N * l)) ^ (Kd + 1) *
          (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|)))) ^ (m + 1) *
          ((1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))))) ^ 2 *
            (2 * ((1 + 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) *
              ((L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2)))))) ^ j') ≤
      CB * ((3 + 2 * c) ^ eB * (g ^ 2) ^ eB) *
        ((((j' : ℝ) + 1) * l * CΩ * (C₂ * N ^ (1 : ℝ))) *
          (q ^ (2 * j' + m + 7) * ((l : ℝ)⁻¹) ^ (j' + m + 2)) *
          (N * l * ((8 + 4 * c) * g ^ 2)) ^ (m + 1) *
          ((L + bs) ^ j' * (D ^ j' * ((g ^ 8) ^ j' * ((l : ℝ) ^ j' * (mN ^ j' * n2 ^ j')))))) := by
    gcongr
  refine step1.trans ?_
  have hfinal : CB * ((3 + 2 * c) ^ eB * (g ^ 2) ^ eB) *
        ((((j' : ℝ) + 1) * l * CΩ * (C₂ * N ^ (1 : ℝ))) *
          (q ^ (2 * j' + m + 7) * ((l : ℝ)⁻¹) ^ (j' + m + 2)) *
          (N * l * ((8 + 4 * c) * g ^ 2)) ^ (m + 1) *
          ((L + bs) ^ j' * (D ^ j' * ((g ^ 8) ^ j' * ((l : ℝ) ^ j' * (mN ^ j' * n2 ^ j')))))) =
      (CB * (3 + 2 * c) ^ eB * (((j' : ℝ) + 1) * CΩ) * (8 + 4 * c) ^ (m + 1) * D ^ j' * C₂) *
        ((g ^ 2) ^ eB * (g ^ 2) ^ (m + 1) * (g ^ 8) ^ j') *
        ((l : ℝ) ^ (j' + m + 2) * ((l : ℝ)⁻¹) ^ (j' + m + 2)) *
        (q ^ (2 * j' + m + 7) * N ^ (m + 1) * (mN ^ j' * n2 ^ j') * N ^ (1 : ℝ)) *
          (L + bs) ^ j' := by
    have hpw : (N * l * ((8 + 4 * c) * g ^ 2)) ^ (m + 1) =
        N ^ (m + 1) * (l : ℝ) ^ (m + 1) * ((8 + 4 * c) ^ (m + 1) * (g ^ 2) ^ (m + 1)) := by
      cas
    have hlpw : (l : ℝ) ^ (j' + m + 2) = l * (l : ℝ) ^ (m + 1) * (l : ℝ) ^ j' := by ring
    rw [hpw, hlpw]
    ring
  rw [hfinal, hlcancel, mul_one]
  calc (CB * (3 + 2 * c) ^ eB * (((j' : ℝ) + 1) * CΩ) * (8 + 4 * c) ^ (m + 1) * D ^ j' * C₂) *
        ((g ^ 2) ^ eB * (g ^ 2) ^ (m + 1) * (g ^ 8) ^ j') *
        (q ^ (2 * j' + m + 7) * N ^ (m + 1) * (mN ^ j' * n2 ^ j') * N ^ (1 : ℝ)) * (L + bs) ^ j'
      ≤ (CB * (3 + 2 * c) ^ eB * (((j' : ℝ) + 1) * CΩ) * (8 + 4 * c) ^ (m + 1) * D ^ j' * C₂) *
        (C₁ * N ^ (1 : ℝ)) * (q ^ (2 * j' + m + 7) * N ^ (m + 1) *
          (mN ^ j' * n2 ^ j') * N ^ (1 : ℝ)) * (L + bs) ^ j' := by
          gcongr
    _ = A * (q ^ (2 * j' + m + 7) * N ^ (m + 1) * (mN ^ j' * n2 ^ j') * N ^ (1 : ℝ) * N ^ (1 : ℝ)) *
        (L + bs) ^ j' := by
          ring
    _ = A * N ^ ((2 * β - 1) * ((2 * j' + m + 7 : ℕ) : ℕ) + ((m + 1 : ℕ) : ℕ) + (j' : ℕ) + 1 + 1) *
        (L + bs) ^ j' := by rw [hNpow]
    _ ≤ A * N ^ (-(2 : ℝ)) * (L + bs) ^ j' := by gcongr
    _ = A * (L + bs) ^ j' * N ^ (-(2 : ℝ)) := by ring

set_option maxHeartbeats 800000 in
-- 322842 heartbeats: 32 `positivity`, 25 `linarith`, 15 `omega`; 412-line proof, 27-line statement
/-- Time rows of a spatial jet `∂^v`, taken at the node, of the kernel response to one slot source
of the ring piece. -/
theorem timeRows_iterPartial_KN_rK_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (Kd mx : ℕ) :
    ∃ Cu : ℕ → ℕ → ℝ, (∀ n m, 0 ≤ Cu n m) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K' : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K' Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K' i L → K'.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      Nprev ≤ L → 0 ≤ bbar → (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      (mx : ℝ) * (2 * β) ≤ 1 - 2 * β →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q jc : Fin 2) (v : List (Fin 2)),
        v.length ≤ mx + 1 →
        ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv v (fun x ↦ (KN Kop (B.xc s) (fun y ↦
            Layer.rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
              ((Layer.piece Pr p R Nprev n).om.g l q s) Kd y /
              g.radN (B.xc s) y) x) jc) 0) (Icc t₁ B.τ) ∧
        ∀ (j' : ℕ), j' ≤ i + 1 → 2 * j' + (v.length - 1) + 6 ≤ Kd → ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv v (fun x ↦ (KN Kop (B.xc s) (fun y ↦
              Layer.rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
                ((Layer.piece Pr p R Nprev n).om.g l q s) Kd y /
                g.radN (B.xc s) y) x) jc) 0) (Icc t₁ B.τ) t| ≤
            Cu j' (v.length - 1) * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 : ℝ)) *
              (B.nu κ p.N * Layer.envScale p R n t) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨c, hc1, Nα, hα⟩ := Layer.timeRows_phaseFactors_ring g β Cg
  obtain ⟨Cω, hCω0, Nω, hω⟩ := Layer.envTimeRows_pieces_ring g Pr β Cg hCg (3 * Kd + mx + 6)
  obtain ⟨Nμ, hNμ⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
  choose CH hCH0 eH hHR using fun jm ↦
      time_rates_site_grad_disp_ring_s_pot_1_aux_hhrows g jm (3 * Kd + mx + 6) Kd (mx + 1)
  choose CJ hCJ0 hJ using fun jm ↦ Layer.KN_movingNode_jets_rows g Kop hK jm (mx + 1)
  have hCΩ0 : ∀ j' : ℕ, 0 ≤ ∑ k ∈ Finset.range (j' + 1), Cω k :=
    fun j' ↦ Finset.sum_nonneg fun k _ ↦ hCω0 k
  choose A hA0 hA using fun (j' : ℕ) (m : ℕ) ↦
    time_rates_site_grad_disp_ring_s_pot_1_aux_arith2 β hβ Cg c hc1 Kd j' m (eH j') (CJ j' * CH j')
      (∑ k ∈ Finset.range (j' + 1), Cω k)
      (mul_nonneg (hCJ0 j') (hCH0 j')) (hCΩ0 j')
  refine ⟨A, hA0, max (max Nα Nω) Nμ, ?_⟩
  intro p hp hN κ B R K' Nprev hRH hAmp i L hBg hPL' t₁ bbar ht₁ ht₁τ hNL hb0 hrows hmx n hn1 hnM l
      hl q jc v hwlen
  have hNα' : Nα ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hN
  have hNω' : Nω ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hN
  have hNμ' : Nμ ≤ p.N := le_trans (le_max_right _ _) hN
  have hG := hRH.gauge
  have hwf := hRH.wf
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hPg : K'.P ≤ p.gauge Cg := hG.P
  have hg1 : 1 ≤ p.gauge Cg := hP1.trans hPg
  have hCX0 : 0 < K'.CX := K'.CX_pos
  have hCXg : K'.CX ≤ p.gauge Cg := hG.CX
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hL1 : 1 ≤ L := hP1.trans hPL'
  have hPL : K'.P ^ 2 ≤ L := hBg.planar.P2_le
  have hβ80 : β ≤ 1 / 80 := hp ▸ p.β_le
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 :=
    Layer.Xt_le_gauge_ring g Cg p R K' Nprev hRH
  have hMX0 : 0 ≤ p.gauge Cg ^ 2 := by positivity
  have hν0 : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hσ0 : 0 ≤ bbar * B.sigma κ := mul_nonneg hb0 (Real.sqrt_nonneg _)
  have hPH : ∀ s ∈ Icc B.tIn B.τ,
      Layer.PhaseRegimeRing g (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell) := hRH.phase
  have hγ1 : 1 ≤ p.gammaStar := (hPH B.tIn (left_mem_Icc.mpr hwf.tIn_lt.le)).one_le_γ
  have hℓR : p.gammaStar * p.ell ≤ g.R₀ / 2 := by
    have h1 := (hPH B.tIn (left_mem_Icc.mpr hwf.tIn_lt.le)).ℓ'_le
    unfold Layer.ell0Ring at h1
    exact h1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgN : p.gauge Cg ≤ p.N ^ (2 * p.β) := by
    have := hNμ p.N hNμ'; rw [one_mul] at this; rw [hp]; exact this
  have hμlam : K'.P ≤ p.N ^ (2 * p.β) := hPg.trans hgN
  have hr0lam : g.r₀⁻¹ ≤ p.N ^ (2 * p.β) := hRH.r0_gauge.2.trans hgN
  have htIn : B.tIn ≤ t₁ := by
    have : 0 < Nprev⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos hG.Nprev.1); linarith
  have hlampow : ∀ k : ℕ, Layer.lamPow p k = (p.N ^ (2 * p.β)) ^ k := by
    intro k; unfold Layer.lamPow; exact Real.rpow_mul_natCast hNpos.le _ _
  have hL0 : 0 ≤ L := by linarith
  have hxcOK : ∀ s ∈ Icc B.tIn B.τ, g.NodeOK (B.xc s) := hwf.node_ok
  have hxcS : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ) := hBg.smoothXc
  have hinputs : ∀ j' ≤ i + 1, ∀ a' b', a' < b' → t₁ ≤ a' → b' ≤ B.τ →
      (∀ s ∈ Icc a' b', Layer.PhaseRegimeRing g (R.X s) p.M p.gammaStar K'.CX
        (p.gammaStar * p.ell)) ∧
      Layer.PhaseTimeRows (Icc a' b') R.X (2 * (p.gammaStar * p.ell)) j'
        (c * (1 + |p.gauge Cg ^ 2|)) K'.P
        (Layer.rowG c (j' - 1 + 1) * (L + K'.P ^ 2)) ∧
      (∀ s ∈ Icc a' b', g.NodeOK (B.xc s)) ∧ ContDiffOn ℝ ∞ B.xc (Icc a' b') ∧
      (∀ m, 1 ≤ m → m ≤ j' → ∀ s ∈ Icc a' b',
        ‖iteratedDerivWithin m B.xc (Icc a' b') s‖ ≤
          1 * (Layer.rowG c (j' - 1 + 1) * (L + K'.P ^ 2)) ^ m) ∧
      (∀ m, 1 ≤ m → m ≤ j' → ∀ s ∈ Icc a' b',
        ‖iteratedDerivWithin m B.xc (Icc a' b') s‖ ≤ K'.P * L ^ (m - 1)) ∧
      Layer.EnvTimeRows (Icc a' b') ((Layer.piece Pr p R Nprev n).om.g l q) (p.gammaStar * p.ell)
        (fun k s ↦ B.nu κ p.N * l * (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
            Layer.envScale p R n s * Layer.lamPow p k)) (p.N ^ (2 * p.β)) (p.N * l) j' (3 *
              Kd + mx + 6) := by
    intro j' hj' a' b' hab' ha' hb'
    have hsub : Icc a' b' ⊆ Icc B.tIn B.τ := Icc_subset_Icc (htIn.trans ha') hb'
    have hBg' : Layer.BgTimeDataRing κ p B K' (j' - 1) L := Layer.bgTimeDataRing_mono hBg (by omega)
    have hXr := hα p hp hNα' R K' Nprev hRH hAmp (j' - 1) L hBg' (p.gauge Cg ^ 2) hMX hL1
    have hEnv := (hω p hp hNω' R K' Nprev hRH hAmp (j' - 1) L hBg' hNL bbar hb0
      (fun a ha s hs ↦ hrows a (by omega) s hs) n hn1 hnM l hl q).2
    obtain ⟨hrP, hrE⟩ := Layer.phaseTimeRows_restrict hab' (htIn.trans ha') hb'
    obtain ⟨hxc', hxcEq, -⟩ := Layer.funTimeRows_restrict hab' (htIn.trans ha') hb' B.xc hxcS
    have hdt : ∀ m, 1 ≤ m → m ≤ j' → ∀ s ∈ Icc a' b', ‖iteratedDerivWithin m B.xc (Icc a' b') s‖ ≤
        K'.P * L ^ (m - 1) := by
      intro m hm1 hm s hs
      rw [hxcEq m s hs]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := hBg.dtXc m' (by omega) s (hsub hs)
      simpa using this
    refine ⟨fun s hs ↦ hPH s (hsub hs), ?_, fun s hs ↦ hxcOK s (hsub hs), hxc', ?_, hdt, ?_⟩
    · have h := hrP _ _ _ _ _ _ hXr
      have e1 : j' - 1 + 1 = max j' 1 := by omega
      exact Layer.shearDecomp_nonlocal_rows_aux_ptrmono (jm := j' - 1 + 1) h (by omega) le_rfl
    · intro m hm1 hm s hs
      refine (hdt m hm1 hm s hs).trans ?_
      rw [one_mul]
      have hrow1 : 1 ≤ Layer.rowG c (j' - 1 + 1) := by
        unfold Layer.rowG; exact one_le_pow₀ (by nlinarith)
      have hbase : L ≤ Layer.rowG c (j' - 1 + 1) * (L + K'.P ^ 2) := by nlinarith
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      calc K'.P * L ^ m' ≤ L * L ^ m' := mul_le_mul_of_nonneg_right hPL' (by positivity)
        _ = L ^ (m' + 1) := by ring
        _ ≤ (Layer.rowG c (j' - 1 + 1) * (L + K'.P ^ 2)) ^ (m' + 1) := pow_le_pow_left₀ hL0 hbase _
    · exact Layer.shearDecomp_nonlocal_rows_aux_etrmono (hrE _ _ _ _ _ _ _ hEnv) (by omega)
          (fun _ _ _ _ ↦ le_rfl)
  obtain ⟨hPH0, hXr0, hok0, hxc0, hrt0, -, hEnv0⟩ :=
    hinputs 0 (Nat.zero_le _) t₁ B.τ ht₁τ le_rfl le_rfl
  have hθp0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hl0r : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hlogC0 : 0 ≤ Real.log p.N ^ Cω 0 := Real.rpow_nonneg hlog0 _
  have hE_le : ∀ s ∈ Icc B.tIn B.τ, Layer.envScale p R n s ≤ 64 * p.thetaPark := by
    intro s hs
    obtain ⟨hg0, hgp2⟩ := hAmp s hs
    have hgp : R.growth s * p.thetaSeed ≤ 64 * p.thetaPark := by linarith
    have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    have h1 : p.N ^ (-(p.β * ((n : ℝ) - 1))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have := p.β_pos; nlinarith)
    unfold Layer.envScale
    calc R.growth s * p.thetaSeed * p.N ^ (-(p.β * ((n : ℝ) - 1))) ≤ R.growth s * p.thetaSeed * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hg0 hts)
      _ ≤ 64 * p.thetaPark := by rw [mul_one]; exact hgp
  have hE0' : ∀ s ∈ Icc B.tIn B.τ, 0 ≤ Layer.envScale p R n s := by
    intro s hs
    unfold Layer.envScale
    exact mul_nonneg (mul_nonneg (hAmp s hs).1
        (by positivity))
      (Real.rpow_nonneg hNpos.le _)
  set hsrc : ℝ → R2 → ℝ := fun s y ↦
    Layer.rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
      ((Layer.piece Pr p R Nprev n).om.g l q s) Kd y
  set uc : ℝ → R2 → ℝ := fun s x ↦ (KN Kop (B.xc s) (fun y ↦ hsrc s y / g.radN (B.xc s) y) x) jc
  have hμΘ0 : K'.P * (Layer.rowG c (0 - 1 + 1) * (L + K'.P ^ 2)) ≤
      K'.P * (Layer.rowG c (0 - 1 + 1) * (L + K'.P ^ 2)) := le_rfl
  have hℓpos : 0 < p.gammaStar * p.ell :=
    mul_pos (by linarith [hγ1])
      (by positivity)
  have hH0 := (hHR 0) ht₁τ B.xc hok0 hxc0 R.X p.M p.gammaStar K'.CX (p.gammaStar * p.ell) _ _ _ 1
      hPH0 hXr0 le_rfl hrt0
      p.N hN1 l hl _ _ _ hEnv0 hμlam hr0lam (by omega) (Analysis.slotPhase q)
  have hsmooth : ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv v (fun x ↦ uc s x) 0)
      (Icc t₁ B.τ) := by
    have hG0 : ∀ m ≤ 0, ∀ s ∈ Icc t₁ B.τ,
        Layer.phaseConv (fun k s ↦ B.nu κ p.N * l *
          (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
            Layer.envScale p R n s * Layer.lamPow p k)) (K'.P * (Layer.rowG c (0 - 1 + 1) *
              (L + K'.P ^ 2))) m s ≤
          (B.nu κ p.N * l * (Cω 0 * Real.log p.N ^ Cω 0 * (64 * p.thetaPark))) *
            (K'.P * (Layer.rowG c (0 - 1 + 1) * (L + K'.P ^ 2))) ^ m := by
      intro m hm s hs
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      have hsera : s ∈ Icc B.tIn B.τ := ⟨htIn.trans hs.1, hs.2⟩
      unfold Layer.phaseConv
      simp only [zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one]
      rw [show Layer.lamPow p 0 = 1 by rw [hlampow 0, pow_zero], mul_one]
      have h1 := hE_le s hsera
      have h2 := hCω0 0
      have h3 : 0 ≤ Cω 0 * Real.log p.N ^ Cω 0 := mul_nonneg h2 hlogC0
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h3) (mul_nonneg hν0 hl0r)
    have hG00 : 0 ≤ B.nu κ p.N * l * (Cω 0 * Real.log p.N ^ Cω 0 * (64 * p.thetaPark)) :=
      mul_nonneg (mul_nonneg hν0 hl0r) (mul_nonneg (mul_nonneg (hCω0 0) hlogC0) (by positivity))
    have hrows0 := hH0.2.2 _ _ hG00 hμΘ0 hG0
    have hrow01 : 1 ≤ Layer.rowG c (0 - 1 + 1) := by unfold Layer.rowG; exact one_le_pow₀ hc1
    have hΘ00 : (0 : ℝ) ≤ 2 *
        ((1 + 4 * p.N * l * (c * (1 + |p.gauge Cg ^ 2|)) * (p.gammaStar * p.ell)) *
        (K'.P * (Layer.rowG c (0 - 1 + 1) * (L + K'.P ^ 2)))) := by positivity
    have hΛ01 : (1 : ℝ) ≤ 2 *
        (p.N ^ (2 * p.β) + p.N * l * (2 * p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|))) := by
      have : (0 : ℝ) ≤ p.N * l * (2 * p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|)) := by
        positivity
      have h1 : (1 : ℝ) ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
      linarith
    have hA00 : 0 ≤ CH 0 * (p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|) + 1) ^ eH 0 *
        (B.nu κ p.N * l * (Cω 0 * Real.log p.N ^ Cω 0 * (64 * p.thetaPark))) *
          (p.N ^ (2 * p.β) / (p.N * l)) ^ (Kd + 1) := by
      have := hCH0 0; positivity
    have hD := hJ 0 ht₁τ B.xc hok0 hxc0 hsrc (p.gammaStar * p.ell) hℓpos hℓR hH0.1 hH0.2.1 _ _
        _ ((p.N * l)⁻¹)
      hA00 hΘ00 hΛ01 (by positivity)
      (fun n' hn' w' hw' s hs y ↦ hrows0 n' hn' w' (by omega) s hs y)
      (fun n' hn1 hn0 ↦ absurd (hn1.trans hn0) (by norm_num)) jc
    exact (hD.2.1 v 0 (Metric.mem_ball_self (by have := g.R₀_pos; positivity))).congr fun s _ ↦ rfl
  refine ⟨hsmooth, fun j' hj' hKj t ht ↦ ?_⟩
  have htera : t ∈ Icc B.tIn B.τ := ⟨htIn.trans ht.1, ht.2⟩
  have hE0 : 0 ≤ Layer.envScale p R n t := hE0' t htera
  set E₀ : ℝ := Layer.envScale p R n t with hE₀
  change |iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv v (fun x ↦ uc s x) 0)
      (Icc t₁ B.τ) t| ≤ _
  suffices hε : ∀ ε : ℝ, 0 < ε →
      ‖iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv v (fun x ↦ uc s x) 0) (Icc t₁ B.τ) t‖ ≤
        (A j' (v.length - 1) * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 : ℝ)) * B.nu κ p.N) *
          (E₀ + ε) by
    have hc0 : 0 ≤ A j' (v.length - 1) * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 : ℝ)) *
        B.nu κ p.N := by
      have := hA0 j' (v.length - 1); positivity
    have h := Layer.shearDecomp_nonlocal_rows_aux_eps _ _ _ hc0 hε
    rw [← Real.norm_eq_abs]
    calc _ ≤ (A j' (v.length - 1) * (L + bbar * B.sigma κ) ^ j' * p.N ^
          (-(2 : ℝ)) * B.nu κ p.N) * E₀ := h
      _ = A j' (v.length - 1) * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 : ℝ)) *
          (B.nu κ p.N * Layer.envScale p R n t) := by
          linarith
  intro ε hε
  have hEε : 0 ≤ E₀ + ε := by linarith
  have hcont : ContinuousWithinAt (Layer.envScale p R n) (Icc B.tIn B.τ) t := by
    have hg := (Layer.continuousOn_growth_whatDc R hBg.smoothMu.continuousOn).1 t htera
    change ContinuousWithinAt (fun s ↦ R.growth s * p.thetaSeed * p.N ^ (-(p.β * ((n : ℝ) - 1))))
        (Icc B.tIn B.τ) t
    exact (hg.mul continuousWithinAt_const).mul continuousWithinAt_const
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
  set a' : ℝ := max t₁ (t - δ / 2) with ha'
  set b' : ℝ := min B.τ (t + δ / 2) with hb'
  have hab' : a' < b' := by
    rw [ha', hb']
    exact max_lt (lt_min ht₁τ (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
  have hta' : a' ≤ t := max_le ht.1 (by linarith)
  have htb' : t ≤ b' := le_min ht.2 (by linarith)
  have hat₁ : t₁ ≤ a' := le_max_left _ _
  have hbτ : b' ≤ B.τ := min_le_left _ _
  have htJ : t ∈ Icc a' b' := ⟨hta', htb'⟩
  have hEloc : ∀ s ∈ Icc a' b', Layer.envScale p R n s ≤ E₀ + ε := by
    intro s hs
    have hsera : s ∈ Icc B.tIn B.τ := ⟨htIn.trans (hat₁.trans hs.1), hs.2.trans hbτ⟩
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : t - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
        linarith
      · have : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
        linarith
    have h := hδε hsera hdist
    rw [Real.dist_eq] at h
    have := (abs_lt.mp h).2
    rw [hE₀]; linarith
  obtain ⟨hPHJ, hXrJ, hokJ, hxcJ, hrt1J, hrtPJ, hEnvJ⟩ := hinputs j' hj' a' b' hab' hat₁ hbτ
  set CΩ : ℝ := ∑ k ∈ Finset.range (j' + 1), Cω k
  have hCωle : ∀ k ≤ j', Cω k ≤ CΩ := fun k hk ↦
    Finset.single_le_sum (fun k _ ↦ hCω0 k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  set Gc : ℝ := B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε)) * ((j' : ℝ) + 1) with hGcdef
  have hCΩ0' : 0 ≤ CΩ := hCΩ0 j'
  have hGc0 : 0 ≤ Gc := by rw [hGcdef]; positivity
  set r : ℝ := Layer.rowG c (j' - 1 + 1) with hrdef
  have hr1 : 1 ≤ r := by rw [hrdef]; unfold Layer.rowG; exact one_le_pow₀ hc1
  set Θ₂ : ℝ := (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) + K'.P * (r * (L + K'.P ^ 2)) with hΘ₂def
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := by positivity
  have hμΘ0 : 0 ≤ K'.P * (r * (L + K'.P ^ 2)) := by positivity
  have hρ0 : 0 ≤ (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) := by positivity
  have hΘ₂0 : 0 ≤ Θ₂ := by rw [hΘ₂def]; positivity
  have hGgeo : ∀ m ≤ j', ∀ s ∈ Icc a' b',
      Layer.phaseConv (fun k s ↦ B.nu κ p.N * l *
        (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
          Layer.envScale p R n s * Layer.lamPow p k)) (K'.P * (r * (L + K'.P ^ 2))) m s ≤
            Gc * Θ₂ ^ m := by
    intro m hm s hs
    have hk : ∀ k ≤ m, B.nu κ p.N * l * (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
        Layer.envScale p R n s * Layer.lamPow p k) ≤
        (B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε))) *
          ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) ^ k := by
      intro k hk
      have hkj : k ≤ j' := hk.trans hm
      have h1 : Cω k ≤ CΩ := hCωle k hkj
      have h2 : Real.log p.N ^ Cω k ≤ Real.log p.N ^ CΩ := Real.rpow_le_rpow_of_exponent_le hlog1 h1
      have hsera : s ∈ Icc B.tIn B.τ := ⟨htIn.trans (hat₁.trans hs.1), hs.2.trans hbτ⟩
      have h3 : Layer.envScale p R n s ≤ E₀ + ε := hEloc s hs
      have hEs0 : 0 ≤ Layer.envScale p R n s := hE0' s hsera
      rw [hlampow k]
      calc B.nu κ p.N * l * (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
          Layer.envScale p R n s *
            (p.N ^ (2 * p.β)) ^ k)
          = B.nu κ p.N * l * (Cω k * Real.log p.N ^ Cω k * Layer.envScale p R n s) *
            ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) ^ k := by
            cas
        _ ≤ B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε)) *
            ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) ^ k := by
            gcongr
    have hconv := Layer.shearDecomp_nonlocal_rows_aux_convle
      (fun k s ↦ B.nu κ p.N * l *
        (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
          Layer.envScale p R n s * Layer.lamPow p k))
      (B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε)))
      ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) (K'.P * (r * (L + K'.P ^ 2))) m s
      (by positivity) hρ0 hμΘ0 hk
    refine hconv.trans ?_
    rw [hGcdef, hΘ₂def]
    have hm1 : (m : ℝ) + 1 ≤ (j' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
    have h0 : 0 ≤ B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε)) := by positivity
    have hΘ0' : 0 ≤ (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) + K'.P * (r * (L + K'.P ^ 2)) := by
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 h0) (pow_nonneg hΘ0' m)
  set Ξ₀' : ℝ := c * (1 + |p.gauge Cg ^ 2|) with hΞ₀'
  have hΞ₀'1 : 1 ≤ Ξ₀' := by
    rw [hΞ₀']; exact one_le_mul_of_one_le_of_one_le hc1 (by linarith [abs_nonneg (p.gauge Cg ^ 2)])
  set Θ' : ℝ := 2 * ((1 + 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell)) * Θ₂) with hΘ'def
  have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl1 : 1 ≤ p.N * l := one_le_mul_of_one_le_of_one_le hN1 hl1r
  have hNl0 : 0 < p.N * l := by positivity
  have hellN : p.ell * p.N ^ (2 * p.β) = 1 := by
    unfold Layer.LayerParams.ell; rw [← Real.rpow_add hNpos]; norm_num
  have hΘ'big : 8 * (p.N * l) * L ≤ Θ' := by
    have h1 : (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) ≤ Θ₂ := by rw [hΘ₂def]; linarith
    have h2 : L * p.N ^ (2 * p.β) ≤ (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) :=
      mul_le_mul_of_nonneg_right (by linarith) hlam0
    have h3 : 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell) * (L * p.N ^ (2 * p.β)) =
        4 * (p.N * l) * L * (Ξ₀' * p.gammaStar) * (p.ell * p.N ^ (2 * p.β)) := by ring
    have h4 : 1 ≤ Ξ₀' * p.gammaStar := one_le_mul_of_one_le_of_one_le hΞ₀'1 hγ1
    have h5 : 4 * (p.N * l) * L ≤ 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell) *
        (L * p.N ^ (2 * p.β)) := by
      rw [h3, hellN, mul_one]
      exact le_mul_of_one_le_right (by positivity) h4
    have h6 : 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell) * (L * p.N ^ (2 * p.β)) ≤
        (1 + 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell)) * Θ₂ := by
      have hA : 0 ≤ 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell) := by positivity
      calc 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell) * (L * p.N ^ (2 * p.β))
          ≤ 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell) * Θ₂ :=
            mul_le_mul_of_nonneg_left (h2.trans h1) hA
        _ ≤ (1 + 4 * p.N * l * Ξ₀' * (p.gammaStar * p.ell)) * Θ₂ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hΘ₂0
    rw [hΘ'def]; linarith
  have hΘ'1 : 1 ≤ Θ' :=
    le_trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hNl1) hL1) hΘ'big
  have hrate' : ∀ m, 1 ≤ m → m ≤ j' → ∀ s ∈ Icc a' b',
      ‖iteratedDerivWithin m B.xc (Icc a' b') s‖ ≤ (p.N * l)⁻¹ * Θ' ^ m := by
    intro m hm1 hm s hs
    refine (hrtPJ m hm1 hm s hs).trans ?_
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 : K'.P * L ^ m' ≤ L ^ (m' + 1) := by
      calc K'.P * L ^ m' ≤ L * L ^ m' := mul_le_mul_of_nonneg_right hPL' (pow_nonneg hL0 _)
        _ = L ^ (m' + 1) := by ring
    have h2 : L ^ (m' + 1) ≤ (p.N * l)⁻¹ * (8 * (p.N * l) * L) ^ (m' + 1) := by
      rw [mul_pow, mul_pow, pow_succ (p.N * l) m',
          show (p.N * l)⁻¹ * (8 ^ (m' + 1) * ((p.N * l) ^ m' * (p.N * l)) *
        L ^ (m' + 1)) = (8 ^ (m' + 1) * (p.N * l) ^ m') * L ^ (m' + 1) * ((p.N * l)⁻¹ *
          (p.N * l)) by ring,
        inv_mul_cancel₀ hNl0.ne', mul_one]
      have : (1 : ℝ) ≤ 8 ^ (m' + 1) * (p.N * l) ^ m' :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hNl1)
      exact le_mul_of_one_le_left (by positivity) this
    have h3 : (p.N * l)⁻¹ * (8 * (p.N * l) * L) ^ (m' + 1) ≤ (p.N * l)⁻¹ * Θ' ^ (m' + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hΘ'big _) (by positivity)
    exact h1.trans (h2.trans h3)
  have hμΘ : K'.P * (r * (L + K'.P ^ 2)) ≤ Θ₂ := by rw [hΘ₂def]; linarith
  have hHJ := (hHR j') hab' B.xc hokJ hxcJ R.X p.M p.gammaStar K'.CX (p.gammaStar * p.ell) _ _ _ 1
      hPHJ hXrJ le_rfl hrt1J
    p.N hN1 l hl _ _ _ hEnvJ hμlam hr0lam (by omega) (Analysis.slotPhase q)
  have hrowsJ := hHJ.2.2 Gc Θ₂ hGc0 hμΘ hGgeo
  have hΘ'0 : 0 ≤ Θ' := by positivity
  have hAh0 : 0 ≤ CH j' * (p.gammaStar + K'.CX + Ξ₀' + 1) ^ eH j' * Gc *
      (p.N ^ (2 * p.β) / (p.N * l)) ^ (Kd + 1) := by
    have := hCH0 j'; positivity
  have hΛh1 : (1 : ℝ) ≤ 2 * (p.N ^ (2 * p.β) + p.N * l * (2 * p.gammaStar + K'.CX + Ξ₀')) := by
    have : (0 : ℝ) ≤ p.N * l * (2 * p.gammaStar + K'.CX + Ξ₀') := by positivity
    linarith
  have hD := hJ j' hab' B.xc hokJ hxcJ hsrc (p.gammaStar * p.ell) hℓpos hℓR hHJ.1 hHJ.2.1 _ Θ'
      _ ((p.N * l)⁻¹)
    hAh0 hΘ'0 hΛh1 (by positivity) (fun n' hn' w' hw' s hs y ↦
      hrowsJ n' hn' w' hw' s hs y) hrate' jc
  have hb := hD.2.2.2 j' le_rfl v (by omega) t htJ 0
      (Metric.mem_ball_self (by have := g.R₀_pos; positivity))
  have hrestr := (Layer.funTimeRows_restrict hab' hat₁ hbτ _ hsmooth).2.1 j' t htJ
  rw [← hrestr, Real.norm_eq_abs]
  have hΛpow : (2 * (p.N ^ (2 * p.β) + p.N * l * (2 * p.gammaStar + K'.CX + Ξ₀'))) ^ v.length ≤
      (2 * (p.N ^ (2 * p.β) + p.N * l * (2 * p.gammaStar + K'.CX + Ξ₀'))) ^ (v.length - 1 + 1) :=
    pow_le_pow_right₀ hΛh1 (by omega)
  have hpre0 : 0 ≤ CJ j' * (CH j' * (p.gammaStar + K'.CX + Ξ₀' + 1) ^ eH j' * Gc *
      (p.N ^ (2 * p.β) / (p.N * l)) ^ (Kd + 1)) *
      ((1 + (p.N * l)⁻¹ * (2 * (p.N ^ (2 * p.β) + p.N * l * (2 * p.gammaStar + K'.CX + Ξ₀')))) ^
        2 * Θ') ^ j' := by
    have := hCJ0 j'; have := hAh0; have := hΘ'0; positivity
  refine (hb.trans (mul_le_mul_of_nonneg_left hΛpow hpre0)).trans ?_
  have harith := hA j' (v.length - 1) p.N p.gammaStar K'.CX (p.gauge Cg ^ 2) K'.P L
      (bbar * B.sigma κ) l hβ80 hKj
    (le_trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show v.length - 1 ≤ mx by omega)) (by positivity)) hmx) hNe
    hγ1 hγg hCX0 hCXg hMX0 (by unfold Layer.LayerParams.gauge; exact le_rfl) hP1 hPg hPL hσ0 hl
  have hνE : 0 ≤ B.nu κ p.N * (E₀ + ε) := mul_nonneg hν0 hEε
  have hell : p.gammaStar * p.ell = p.gammaStar * p.N ^ (-(2 * β)) := by
    unfold Layer.LayerParams.ell; rw [hp]
  have heq : CJ j' * (CH j' * (p.gammaStar + K'.CX + Ξ₀' + 1) ^ eH j' * Gc *
      (p.N ^ (2 * p.β) / (p.N * l)) ^ (Kd + 1)) *
      ((1 + (p.N * l)⁻¹ * (2 * (p.N ^ (2 * p.β) + p.N * l * (2 * p.gammaStar + K'.CX + Ξ₀')))) ^ 2 *
        Θ') ^ j' *
      (2 * (p.N ^ (2 * p.β) + p.N * l * (2 * p.gammaStar + K'.CX + Ξ₀'))) ^ (v.length - 1 + 1) =
      (CJ j' * CH j' * (p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|) + 1) ^ eH j' *
        ((((j' : ℝ) + 1) * l * CΩ * Real.log p.N ^ CΩ) *
          (p.N ^ (2 * β) / (p.N * l)) ^ (Kd + 1) *
          (2 * (p.N ^ (2 * β) + p.N * l * (2 * p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|)))) ^
            (v.length - 1 + 1) *
          ((1 +
            (p.N * l)⁻¹ *
            (2 * (p.N ^ (2 * β) + p.N * l *
              (2 * p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|))))) ^ 2 *
            (2 *
              ((1 + 4 * p.N * l * (c * (1 + |p.gauge Cg ^ 2|)) * (p.gammaStar * p.N ^ (-(2 * β)))) *
              ((L + bbar * B.sigma κ) * p.N ^ (2 * β) +
                K'.P * (Layer.rowG c (j' - 1 + 1) * (L + K'.P ^ 2)))))) ^ j')) *
        (B.nu κ p.N * (E₀ + ε)) := by
    rw [hΘ'def, hΞ₀', hell, hGcdef, hΘ₂def, hrdef, hp]; ring
  rw [heq]
  calc _ ≤ (A j' (v.length - 1) * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 : ℝ))) *
        (B.nu κ p.N * (E₀ + ε)) :=
        mul_le_mul_of_nonneg_right harith hνE
    _ = (A j' (v.length - 1) * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 : ℝ)) * B.nu κ p.N) *
        (E₀ + ε) := by ring

end SolutionConstruction
end Ring
end EulerBlowup
