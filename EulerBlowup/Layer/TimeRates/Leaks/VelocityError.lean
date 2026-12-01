/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.Force.Quadratic.Bilinear
import EulerBlowup.Layer.Force.Targets.PieceSums
import EulerBlowup.Layer.TimeRates.Amplitudes
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.RowsO1O14.Transport
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.Layer.TimeRates.Fields
import CAS.CEGA
import BoussinesqBlowup.Layer.TimeRates.Force.Leak.VelocityErrorRows
import EulerBlowup.Layer.TimeRates.NonlocalShear.Corrector

/-!
# The velocity error of a presentation as a cutoff source

The velocity error of a presentation, its recentred velocity law minus the sum of its explicit
packet velocities, is the recentred velocity law of a single cutoff source built from the remainder
presentation `H` (`time_rates_force_good_leakSelf_ring_s_lit3_1_aux_leakId`,
`time_rates_force_good_leakSelf_ring_s_lit3_1_aux_leakIdF`). The envelopes of `H`, the realized
remainder and the cutoff source have time rows
(`time_rates_force_good_leakSelf_ring_s_lit3_1_aux_Hrows`,
`time_rates_force_good_leakSelf_ring_s_lit3_1_aux_rsumRows`,
`time_rates_force_good_leakSelf_ring_s_lit3_1_aux_srcRows`). Smooth cutoffs turn time rows on a
ball into global ones, and the velocity law at a moving node keeps joint smoothness.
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

/-- A double sum over modes and slots rewritten as a single sum over `2 (L + 1)` indices. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_flat {α : Type*} [AddCommMonoid α]
    (f : ℕ → Fin 2 → α) (L : ℕ) :
    ∑ l ∈ Finset.range (L + 1), ∑ q : Fin 2, f l q = ∑ i ∈ Finset.range (2 * (L + 1)),
      f (i / 2) ⟨i % 2, Nat.mod_lt _ two_pos⟩ := by
  induction L with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, mul_one]
    rw [Fin.sum_univ_two, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]
    rfl
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (L + 1 + 1) = 2 * (L + 1) + 1 + 1 by ring,
        Finset.sum_range_succ,
      Finset.sum_range_succ, Fin.sum_univ_two, add_assoc]
    congr 2
    · congr 1
      · rw [show (2 * (L + 1)) / 2 = L + 1 from by omega]
      · exact Fin.ext (by simp)
    · congr 1
      · rw [show (2 * (L + 1) + 1) / 2 = L + 1 from by omega]
      · exact Fin.ext (by simp [Nat.add_mod])

/-- The velocity error of a presentation, its recentred velocity law minus the sum of its explicit
packet velocities, is the recentred velocity law of the remainders `r_K / r` summed over modes. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_leakId (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2) (hxc : g.NodeOK xc) (X : R2 → ℝ)
    (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing g X M γ CX ℓ') (hℓ : ℓ' ≤ g.R₀) (N : ℝ) (hN : 1 ≤ N)
    (P : Analysis.Pres) (t : ℝ)
    (hz : ∀ q : Fin 2, P.g 0 q t = fun _ ↦ 0)
    (hreg : ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2, ContDiff ℝ ∞ (P.g l q t) ∧ tsupport (P.g l q t) ⊆
      Metric.ball (0 : R2) ℓ') :
    ∀ x ∈ halfPlaneN g xc,
      KN Kop xc (fun y ↦ ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
          P.g l q t y * Real.cos (N * l * X y + Analysis.slotPhase q)) x -
        ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
          vKRing g xc N (fun y ↦ l * X y) (Analysis.slotPhase q) (P.g l q t) M x =
      ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
        KN Kop xc (fun y ↦ rKRing g xc N (Layer.phiL l X) (Analysis.slotPhase q)
          (P.g l q t) M y / g.radN xc y) x := by
  intro x hx
  have hreg' : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t) ∧ tsupport (P.g l q t) ⊆
      Metric.ball (0 : R2) ℓ' := by
    intro l q
    rcases Nat.eq_zero_or_pos l with h0 | hl
    · subst h0; rw [hz q]
      refine ⟨contDiff_const, ?_⟩
      have : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := by rw [tsupport_eq_empty_iff]; rfl
      rw [this]; exact Set.empty_subset _
    · exact hreg l hl q
  have hadm : ∀ (l : ℕ) (q : Fin 2),
      Ring3D.AdmSrc g.r₀ (fun y ↦
        Layer.packet N l X (Analysis.slotPhase q) (P.g l q t) (y - xc)) := by
    intro l q
    refine vDiff_ring_s_cyl_4_aux_p9_adm g xc hxc _ ((hreg' l q).1.mul ?_) ℓ' hℓ ?_
    · have hXs : ContDiff ℝ ∞ X := by
        obtain ⟨G, hG⟩ := h.hx.poly
        have hXG : X = Analysis.Poly.eval G := funext hG
        have h1 := (Layer.poly_eval_high_deriv_eq_zero G).1
        rw [← hXG] at h1
        exact h1.of_le (by exact_mod_cast le_top)
      exact (((contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const).cos)
    · exact (Layer.tsupport_subset_tsupport_of_eq_zero (g := P.g l q t) fun y hy ↦ by
        simp only [Layer.packet, image_eq_zero_of_notMem_tsupport hy, zero_mul]).trans
        ((hreg' l q).2.trans Metric.ball_subset_closedBall)
  set Ff : ℕ → R2 → ℝ := fun i ↦
      Layer.packet N (i / 2) X (Analysis.slotPhase ⟨i % 2, Nat.mod_lt _ two_pos⟩)
    (P.g (i / 2) ⟨i % 2, Nat.mod_lt _ two_pos⟩ t) with hFf
  have hFadm : ∀ i, Ring3D.AdmSrc g.r₀ (fun y ↦ Ff i (y - xc)) := fun i ↦ hadm _ _
  have hsumK := (vDiff_ring_s_cyl_4_aux_p9_KN_sum hK xc Ff hFadm (2 * (P.L + 1))).2
  have hsrc : (fun y ↦ ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
      P.g l q t y * Real.cos (N * l * X y + Analysis.slotPhase q)) = fun y ↦
        ∑ i ∈ Finset.range (2 * (P.L + 1)), Ff i y := by
    funext y
    rw [time_rates_force_good_leakSelf_ring_s_lit3_1_aux_flat (fun l q ↦
        P.g l q t y * Real.cos (N * l * X y + Analysis.slotPhase q))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hFf, Layer.packet, Layer.phaseΦ, Layer.phiL, mul_assoc]
  rw [hsrc, hsumK]
  simp only
  rw [← time_rates_force_good_leakSelf_ring_s_lit3_1_aux_flat (fun l q ↦
      KN Kop xc (Layer.packet N l X (Analysis.slotPhase q) (P.g l q t)) x),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rcases Nat.eq_zero_or_pos l with h0 | hlpos
  · subst h0
    have hg0 : P.g 0 q t = fun _ ↦ 0 := hz q
    have hp0 : Layer.packet N 0 X (Analysis.slotPhase q) (P.g 0 q t) = fun _ ↦ 0 := by
      funext y; simp [Layer.packet, hg0]
    have hr0 :
        (fun y ↦ rKRing g xc N (Layer.phiL 0 X) (Analysis.slotPhase q)
          (P.g 0 q t) M y / g.radN xc y) =
        fun _ ↦ 0 := by
      funext y
      have : rKRing g xc N (Layer.phiL 0 X) (Analysis.slotPhase q) (P.g 0 q t) M y = 0 := by
        unfold rKRing
        have hgs : Layer.gradSq (Layer.phiL 0 X) y = 0 := by
          have : Layer.phiL 0 X = fun _ ↦ (0 : ℝ) := by funext z; simp [Layer.phiL]
          rw [this]; simp [Layer.gradSq, pd]
        rw [hgs]; simp
      rw [this, zero_div]
    have hv0 : vKRing g xc N (fun y ↦ ((0 : ℕ) : ℝ) * X y) (Analysis.slotPhase q)
        (P.g 0 q t) M x = 0 := by
      have hφ : (fun y ↦ ((0 : ℕ) : ℝ) * X y) = fun _ ↦ (0 : ℝ) := by funext z; simp
      rw [hφ]
      unfold vKRing PsiK_ring
      have hgs : ∀ y : R2, Layer.gradSq (fun _ : R2 ↦ (0 : ℝ)) y = 0 := fun y ↦ by
        simp [Layer.gradSq, pd]
      have hA : ∀ k, aRing g xc N (fun _ : R2 ↦ (0 : ℝ)) (P.g 0 q t) k = fun _ ↦ 0 := by
        intro k; funext y
        cases k with
        | zero => simp [aRing, hgs y]
        | succ k => simp [aRing, hgs y]
      have hAK : ARing g xc N (fun _ : R2 ↦ (0 : ℝ)) (P.g 0 q t) M = fun _ ↦ 0 := by
        funext y; unfold ARing; exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k]
      simp only [hAK, Complex.zero_re, mul_zero, zero_mul]
      have : perpGrad (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by simp [perpGrad, pd]
      simp [perpGrad, pd]
    rw [hp0, hr0, hv0, sub_zero]
  · have hid := KN_packet_sub_vK_ring g Kop hK xc hxc X M γ CX ℓ' h N hN l hlpos (P.g l q t)
        (hreg' l q).1 (hreg' l q).2 M
      (Analysis.slotPhase q) x hx
    rw [← hid]
    rfl

/-- A function vanishing outside the ball of radius `ℓ'` with derivatives at most `A` on the ball of
radius `2 ℓ'` has `C^k` norm at most `A`. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_cnorm_of_ball {ℓ' A : ℝ}
    (hℓ : 0 < ℓ')
    (hA : 0 ≤ A) (f : R2 → ℝ)
    (hzero : ∀ y : R2, y ∉ Metric.ball (0 : R2) ℓ' → f y = 0) (k : ℕ)
    (hpt : ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w f y| ≤ A) :
    Analysis.cnorm k f ≤ ENNReal.ofReal A := by
  refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
  by_cases hy : y ∈ Metric.ball (0 : R2) (2 * ℓ')
  · exact hpt w hw y hy
  · have hout : y ∉ Metric.closedBall (0 : R2) ℓ' := by
      intro hin
      apply hy
      rw [Metric.mem_closedBall, dist_zero_right] at hin
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hV : (Metric.closedBall (0 : R2) ℓ')ᶜ ∈ 𝓝 y :=
      Metric.isClosed_closedBall.isOpen_compl.mem_nhds hout
    have hloc : f =ᶠ[𝓝 y] fun _ ↦ 0 :=
      Filter.mem_of_superset hV fun z hz ↦ hzero z fun hz' ↦ hz (Metric.ball_subset_closedBall hz')
    rw [pjw_s_pot_6_aux10_iter_congr_pt hloc w,
      Analysis.iterPartial_zero w]
    simp only [abs_zero]; exact hA

/-- Time rows of the remainder presentation `H` of a presentation `P`: its envelopes have the
time-row bound `C (...) ^ e phaseConv (G l) (μ Θ) n (λ / N) ^ (M + 1) λ ^ m`. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_Hrows (rg : RingGeom)
    (jm imax M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (Q : Layer.Pres2) (Gq : ℕ → ℝ → ℝ) (lam : ℝ),
      (∀ i t, 0 ≤ Gq i t) → μ ≤ lam →
    rg.r₀⁻¹ ≤ lam →
      (∀ (q : Fin 2) (s : ℝ), Q.om.g 0 q s = fun _ ↦ 0) →
      (∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
        Layer.EnvTimeRows (Icc a b) (Q.om.g l q) ℓ' (fun i t ↦ Gq i t * l) lam (N * l) jm imax) →
    ∃ H : Layer.Pres2, H.om.L = Q.om.L ∧ H.th.L = Q.om.L ∧
      (∀ (s : ℝ) (l : ℕ) (q : Fin 2) (x : R2), H.om.g l q s x =
        N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
          (aRing rg (xc s) N (Layer.phiL l (X s)) (Q.om.g l q s) (M + 1) x).re) ∧
      (∀ (s : ℝ) (l : ℕ) (q : Fin 2) (x : R2), H.th.g l q s x =
        (-1 : ℝ) * (N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
          (aRing rg (xc s) N (Layer.phiL l (X s)) (Q.om.g l q s) (M + 1) x).im)) ∧
      (∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc a b) (H.om.g l q) ∧
        Layer.EnvSmooth (Icc a b) (H.th.g l q)) ∧
      (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc a b,
        tsupport (H.th.g l q t) ⊆ Metric.ball (0 : R2) ℓ' ∧ tsupport (H.om.g l q t) ⊆
          Metric.ball (0 : R2) ℓ') ∧
      ∀ n ≤ jm, ∀ (m : ℕ), m + 2 * (M + 1) ≤ imax → ∀ t ∈ Icc a b, ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ H.om.g l q s x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            Layer.phaseConv (fun i t ↦ Gq i t * l) (μ * Θ) n t *
            (lam / N) ^ (M + 1) * lam ^ m) ∧
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ H.th.g l q s x) (Icc a b) t) ≤
          ENNReal.ofReal (C * (γ + CX + Ξ₀ + Ξc) ^ e *
            Layer.phaseConv (fun i t ↦ Gq i t * l) (μ * Θ) n t *
            (lam / N) ^ (M + 1) * lam ^ m) := by
  obtain ⟨C, hC0, e, hT⟩ := timeRows_rK_envelope_ring_s_asm_5_aux_main rg jm imax M
  refine ⟨C, hC0, e, ?_⟩
  intro a b hab xc hxcN hxc X γ CX ℓ' Ξ₀ μ Θ Ξc hPh hXr hΞc hpath N hN Q Gq lam hGq0 hμ hr0 _ hEnv
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hℓ : 0 < ℓ' := (hPh a ha).ℓ'_pos
  have hγ : 1 ≤ γ := (hPh a ha).one_le_γ
  have hCX := (hPh a ha).CX_pos
  have hΞ₀ : 1 ≤ Ξ₀ := hXr.2.1
  have hμ1 : 1 ≤ μ := hXr.2.2.1
  have hΘ1 : 1 ≤ Θ := hXr.2.2.2.1
  have hlam0 : 0 ≤ lam := le_trans (by linarith) hμ
  have hXs : Layer.EnvSmooth (Icc a b) X := hXr.1
  let Tre : ℕ → Fin 2 → ℝ → R2 → ℝ := fun l q s x ↦
    N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
      (aRing rg (xc s) N (Layer.phiL l (X s)) (Q.om.g l q s) (M + 1) x).re
  let Tim : ℕ → Fin 2 → ℝ → R2 → ℝ := fun l q s x ↦
    (-1 : ℝ) * (N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
      (aRing rg (xc s) N (Layer.phiL l (X s)) (Q.om.g l q s) (M + 1) x).im)
  refine ⟨⟨⟨Q.om.L, Tim⟩, ⟨Q.om.L, Tre⟩⟩, rfl, rfl, fun s l q x ↦
      rfl, fun s l q x ↦ rfl, ?_, ?_, ?_⟩
  · intro l q
    rcases Nat.eq_zero_or_pos l with h0 | hl
    · subst h0
      have hgs : ∀ s x, Layer.gradSq (Layer.phiL 0 (X s)) x = 0 := fun s x ↦ by
        have : Layer.phiL 0 (X s) = fun _ ↦ (0 : ℝ) := by funext z; simp [Layer.phiL]
        rw [this]; simp [Layer.gradSq, pd]
      have e1 : (Tre 0 q) = fun _ _ ↦ 0 := by funext s x; simp only [Tre, hgs, mul_zero, zero_mul]
      have e2 : (Tim 0 q) = fun _ _ ↦ 0 := by funext s x; simp only [Tim, hgs, mul_zero, zero_mul]
      refine ⟨?_, ?_⟩
      · change Layer.EnvSmooth (Icc a b) (Tre 0 q); rw [e1]; exact contDiffOn_const
      · change Layer.EnvSmooth (Icc a b) (Tim 0 q); rw [e2]; exact contDiffOn_const
    · obtain ⟨h1, h2, -, -⟩ := hT hab xc hxcN hxc X M γ CX ℓ' Ξ₀ μ Θ Ξc hPh hXr hΞc hpath N hN l
          hl (Q.om.g l q)
        (fun i t ↦ Gq i t * l) lam (hEnv l hl q) hμ hr0
      refine ⟨h1, ?_⟩
      change Layer.EnvSmooth (Icc a b) (Tim l q)
      exact contDiffOn_const.mul h2
  · intro l q t ht
    rcases Nat.eq_zero_or_pos l with h0 | hl
    · subst h0
      have hgs : ∀ x, Layer.gradSq (Layer.phiL 0 (X t)) x = 0 := fun x ↦ by
        have : Layer.phiL 0 (X t) = fun _ ↦ (0 : ℝ) := by funext z; simp [Layer.phiL]
        rw [this]; simp [Layer.gradSq, pd]
      have e1 : Tre 0 q t = fun _ ↦ 0 := by funext x; simp only [Tre, hgs, mul_zero, zero_mul]
      have e2 : Tim 0 q t = fun _ ↦ 0 := by funext x; simp only [Tim, hgs, mul_zero, zero_mul]
      have hemp : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := by rw [tsupport_eq_empty_iff]; rfl
      constructor
      · change tsupport (Tim 0 q t) ⊆ _; rw [e2, hemp]; exact Set.empty_subset _
      · change tsupport (Tre 0 q t) ⊆ _; rw [e1, hemp]; exact Set.empty_subset _
    · have hgE := hEnv l hl q
      have hgs : Layer.EnvSmooth (Icc a b) (Q.om.g l q) := hgE.1
      have hgsupp : ∀ t ∈ Icc a b, tsupport (Q.om.g l q t) ⊆ Metric.ball (0 : R2) ℓ' := by
        intro t' ht'
        have h0 := (hgE.2 0 (Nat.zero_le _) t' ht').supp
        simpa only [iteratedDerivWithin_zero] using h0
      obtain ⟨-, -, hsuppA⟩ := timeRows_aRing_smooth_ring hab rg xc hxcN hxc X M γ CX ℓ' hPh hXs N
          hN l hl (Q.om.g l q) hgs
        hgsupp (M + 1)
      obtain ⟨hre, him⟩ := hsuppA t ht
      constructor
      · change tsupport (Tim l q t) ⊆ _
        refine le_trans ?_ (him.trans (hgsupp t ht))
        change tsupport (fun x ↦ (-1 : ℝ) * (N ^ 2 * Layer.gradSq (Layer.phiL l (X t)) x *
          (aRing rg (xc t) N (Layer.phiL l (X t)) (Q.om.g l q t) (M + 1) x).im)) ⊆ _
        exact (tsupport_mul_subset_right (f := fun _ ↦ (-1 : ℝ))
            (g := fun x ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X t)) x *
          (aRing rg (xc t) N (Layer.phiL l (X t)) (Q.om.g l q t) (M + 1) x).im)).trans
          (tsupport_mul_subset_right (f := fun x ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X t)) x)
            (g := fun x ↦ (aRing rg (xc t) N (Layer.phiL l (X t)) (Q.om.g l q t) (M + 1) x).im))
      · change tsupport (Tre l q t) ⊆ _
        refine le_trans ?_ (hre.trans (hgsupp t ht))
        exact tsupport_mul_subset_right (f := fun x ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X t)) x)
          (g := fun x ↦ (aRing rg (xc t) N (Layer.phiL l (X t)) (Q.om.g l q t) (M + 1) x).re)
  · intro n hn m hm t ht l q
    have hphase0 : 0 ≤ Layer.phaseConv (fun i t ↦ Gq i t * l) (μ * Θ) n t := by
      unfold Layer.phaseConv
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hGq0 _ _) (Nat.cast_nonneg _))
        (pow_nonneg (mul_nonneg (by linarith) (by linarith)) _)
    have hB0 : 0 ≤ C * (γ + CX + Ξ₀ + Ξc) ^ e * Layer.phaseConv (fun i t ↦ Gq i t * l) (μ * Θ) n t *
        (lam / N) ^ (M + 1) * lam ^ m := by positivity
    rcases Nat.eq_zero_or_pos l with h0 | hl
    · subst h0
      have hgs : ∀ s x, Layer.gradSq (Layer.phiL 0 (X s)) x = 0 := fun s x ↦ by
        have : Layer.phiL 0 (X s) = fun _ ↦ (0 : ℝ) := by funext z; simp [Layer.phiL]
        rw [this]; simp [Layer.gradSq, pd]
      have e1 : ∀ s x, Tre 0 q s x = 0 := fun s x ↦ by simp only [Tre, hgs, mul_zero, zero_mul]
      have e2 : ∀ s x, Tim 0 q s x = 0 := fun s x ↦ by simp only [Tim, hgs, mul_zero, zero_mul]
      have hz1 : (fun x ↦ iteratedDerivWithin n (fun s ↦ Tre 0 q s x) (Icc a b) t) = fun _ ↦ 0 := by
        cas
      have hz2 : (fun x ↦ iteratedDerivWithin n (fun s ↦ Tim 0 q s x) (Icc a b) t) = fun _ ↦ 0 := by
        cas
      constructor
      · change Analysis.cnorm m (fun x ↦
            iteratedDerivWithin n (fun s ↦ Tre 0 q s x) (Icc a b) t) ≤ _
        rw [hz1, Analysis.cnorm_zero]; exact bot_le
      · change Analysis.cnorm m (fun x ↦
            iteratedDerivWithin n (fun s ↦ Tim 0 q s x) (Icc a b) t) ≤ _
        rw [hz2, Analysis.cnorm_zero]; exact bot_le
    · obtain ⟨_, _, hvan, hrows⟩ := hT hab xc hxcN hxc X M γ CX ℓ' Ξ₀ μ Θ Ξc hPh hXr hΞc hpath N hN
          l hl (Q.om.g l q)
        (fun i t ↦ Gq i t * l) lam (hEnv l hl q) hμ hr0
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have hNl : lam / (N * l) ≤ lam / N :=
        div_le_div_of_nonneg_left hlam0 (by linarith)
          (by nlinarith [hl1, (by linarith : (0 : ℝ) < N)])
      have hpow : (lam / (N * l)) ^ (M + 1) ≤ (lam / N) ^ (M + 1) :=
        pow_le_pow_left₀ (div_nonneg hlam0 (by positivity)) hNl _
      have hup : ∀ (w : List (Fin 2)),
          C * (γ + CX + Ξ₀ + Ξc) ^ e * (Layer.phaseConv (fun i t ↦ Gq i t * l) (μ * Θ) n t *
          (lam / (N * l)) ^ (M + 1)) * lam ^ w.length ≤ C * (γ + CX + Ξ₀ + Ξc) ^ e *
          Layer.phaseConv (fun i t ↦ Gq i t * l) (μ * Θ) n t * (lam / N) ^ (M + 1) *
            lam ^ w.length := by
        intro w
        have h0 : 0 ≤ C * (γ + CX + Ξ₀ + Ξc) ^ e := by positivity
        have h1 := mul_le_mul_of_nonneg_left hpow (mul_nonneg h0 hphase0)
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hlam0 w.length)
        calc _ = C * (γ + CX + Ξ₀ + Ξc) ^ e * Layer.phaseConv (fun i t ↦ Gq i t * ↑l) (μ * Θ) n t *
              (lam / (N * ↑l)) ^ (M + 1) *
              lam ^ w.length := by ring
          _ ≤ _ := h2
      have hlam1 : 1 ≤ lam := le_trans hμ1 hμ
      have hpre0 : 0 ≤ C * (γ + CX + Ξ₀ + Ξc) ^ e * Layer.phaseConv (fun i t ↦ Gq i t * l) (μ * Θ) n
          t * (lam / N) ^ (M + 1) := by
        positivity
      constructor
      · change Analysis.cnorm m (fun x ↦
            iteratedDerivWithin n (fun s ↦ Tre l q s x) (Icc a b) t) ≤ _
        refine time_rates_force_good_leakSelf_ring_s_lit3_1_aux_cnorm_of_ball hℓ hB0 _
            (fun y hy ↦ ?_) m (fun w hw y hy ↦ ?_)
        · exact iteratedDerivWithin_eq_zero_of_eqOn_zero ht n fun s hs ↦ (hvan s hs y hy).1
        · refine ((hrows n hn t ht w (by omega) y hy).1).trans ((hup w).trans ?_)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam1 hw) hpre0
      · change Analysis.cnorm m (fun x ↦
            iteratedDerivWithin n (fun s ↦ Tim l q s x) (Icc a b) t) ≤ _
        have hneg : ∀ x, iteratedDerivWithin n (fun s ↦ Tim l q s x) (Icc a b) t =
            (-1 : ℝ) * iteratedDerivWithin n (fun s ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
              (aRing rg (xc s) N (Layer.phiL l (X s)) (Q.om.g l q s) (M + 1) x).im)
                (Icc a b) t := by
          intro x
          have : (fun s ↦ Tim l q s x) = -(fun s ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
              (aRing rg (xc s) N (Layer.phiL l (X s)) (Q.om.g l q s) (M + 1) x).im) := by
            funext s; simp only [Tim, Pi.neg_apply, neg_mul, one_mul]
          rw [this, iteratedDerivWithin_neg]; ring
        refine time_rates_force_good_leakSelf_ring_s_lit3_1_aux_cnorm_of_ball hℓ hB0 _
            (fun y hy ↦ ?_) m (fun w hw y hy ↦ ?_)
        · rw [hneg, iteratedDerivWithin_eq_zero_of_eqOn_zero ht n fun s hs ↦ (hvan s hs y hy).2,
            mul_zero]
        · have hfun : (fun x ↦ iteratedDerivWithin n (fun s ↦ Tim l q s x) (Icc a b) t) = fun x ↦
              (-1 : ℝ) * iteratedDerivWithin n (fun s ↦
                N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
                (aRing rg (xc s) N (Layer.phiL l (X s)) (Q.om.g l q s) (M + 1) x).im) (Icc a b)
                  t := funext hneg
          rw [hfun, Analysis.iterPartial_const_mul]
          simp only [neg_mul, one_mul, abs_neg]
          refine ((hrows n hn t ht w (by omega) y hy).2).trans ((hup w).trans ?_)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam1 hw) hpre0

/-- `∑_{a ≤ n} x ^ a A y ^ (n - a) ≤ (n + 1) A (x + y) ^ n`. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_geo {x y A : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : 0 ≤ A) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), x ^ a * (A * y ^ (n - a)) ≤ ((n : ℝ) + 1) * A * (x + y) ^ n := by
  have hterm : ∀ a ∈ Finset.range (n + 1), x ^ a * (A * y ^ (n - a)) ≤ A * (x + y) ^ n := by
    intro a ha
    have han : a ≤ n := by have := Finset.mem_range.mp ha; omega
    have h1 : x ^ a ≤ (x + y) ^ a := pow_le_pow_left₀ hx (by linarith) a
    have h2 : y ^ (n - a) ≤ (x + y) ^ (n - a) := pow_le_pow_left₀ hy (by linarith) _
    calc x ^ a * (A * y ^ (n - a)) = A * (x ^ a * y ^ (n - a)) := by ring
      _ ≤ A * ((x + y) ^ a * (x + y) ^ (n - a)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (pow_nonneg hy _) (pow_nonneg (by linarith) _)) hA
      _ = A * (x + y) ^ n := by rw [← pow_add, Nat.add_sub_cancel' han]
  calc ∑ a ∈ Finset.range (n + 1), x ^ a * (A * y ^ (n - a)) ≤ ∑ _ ∈ Finset.range (n + 1),
        A * (x + y) ^ n :=
        Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * A * (x + y) ^ n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Arithmetic bounding the combined time-row rate by `(N L + ρ) LQ 6 W Γ⁵`. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_rateArith
    (N N12 L ρ LQ Γ W Wj γ P : ℝ)
    (hN : 1 ≤ N) (hN12 : N12 ≤ N) (hL : 1 ≤ L) (hρ : 0 ≤ ρ) (hLQ : 1 ≤ LQ) (hΓ : 1 ≤ Γ)
    (hW : 1 ≤ W) (hWj : Wj ≤ W) (hWj0 : 0 ≤ Wj) (hγ0 : 0 ≤ γ) (hγ : γ ≤ Γ)
    (hP1 : 1 ≤ P) (hP : P ≤ Γ) :
    N12 * LQ * γ * (Γ ^ 2 + 1) * (L + P ^ 2) + (ρ + P * (Wj * (L + P ^ 2))) ≤
      (N * L + ρ) * (LQ * (6 * W) * Γ ^ 5) := by
  have hΓ0 : 0 ≤ Γ := by linarith
  have hΓ2 : 1 ≤ Γ ^ 2 := one_le_pow₀ hΓ
  have hLP : L + P ^ 2 ≤ 2 * Γ ^ 2 * L := by nlinarith
  have hMX2 : Γ ^ 2 + 1 ≤ 2 * Γ ^ 2 := by linarith
  have h1 : N12 * LQ * γ * (Γ ^ 2 + 1) * (L + P ^ 2) ≤ N * L * (4 * LQ * Γ ^ 5) := by
    calc N12 * LQ * γ * (Γ ^ 2 + 1) * (L + P ^ 2) ≤
          N * LQ * Γ * (2 * Γ ^ 2) * (2 * Γ ^ 2 * L) := by gcongr
      _ = N * L * (4 * LQ * Γ ^ 5) := by ring
  have h2 : P * (Wj * (L + P ^ 2)) ≤ N * L * (2 * W * Γ ^ 5) := by
    calc P * (Wj * (L + P ^ 2)) ≤ Γ * (W * (2 * Γ ^ 2 * L)) := by gcongr
      _ = (1 * L) * (2 * W * Γ ^ 3) := by ring
      _ ≤ (N * L) * (2 * W * Γ ^ 5) := by
          gcongr
          · norm_num
  have h3 : N * L * (4 * LQ * Γ ^ 5) + N * L * (2 * W * Γ ^ 5) ≤ N * L * (6 * W * LQ * Γ ^ 5) := by
    have hG5 : 0 ≤ Γ ^ 5 := pow_nonneg hΓ0 5
    have hW0 : 0 ≤ W := by linarith
    have hLQ0 : 0 ≤ LQ := by linarith
    have a : LQ * Γ ^ 5 ≤ W * LQ * Γ ^ 5 := by
      have := le_mul_of_one_le_left hLQ0 hW
      exact mul_le_mul_of_nonneg_right this hG5
    have b : W * Γ ^ 5 ≤ W * LQ * Γ ^ 5 := by
      have := le_mul_of_one_le_right hW0 hLQ
      exact mul_le_mul_of_nonneg_right this hG5
    have c : 4 * LQ * Γ ^ 5 + 2 * W * Γ ^ 5 ≤ 6 * W * LQ * Γ ^ 5 := by linarith
    have hNL : 0 ≤ N * L := by positivity
    have d := mul_le_mul_of_nonneg_left c hNL
    linarith
  have h4 : ρ ≤ ρ * (LQ * (6 * W) * Γ ^ 5) :=
    le_mul_of_one_le_right hρ
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hLQ (by linarith)) (one_le_pow₀ hΓ))
  calc N12 * LQ * γ * (Γ ^ 2 + 1) * (L + P ^ 2) + (ρ + P * (Wj * (L + P ^ 2)))
      ≤ N * L * (6 * W * LQ * Γ ^ 5) + ρ * (LQ * (6 * W) * Γ ^ 5) := by linarith
    _ = (N * L + ρ) * (LQ * (6 * W) * Γ ^ 5) := by ring

/-- Arithmetic absorbing the constants of the packet time rows into one product. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_packArith
    (N L ρ LQ Γ G0 Λ₁ Crp1 Crp2 CHs Bph B2 D₀ MX1 jt1 : ℝ)
    (k j' imax jtop eHs : ℕ) (hN : 1 ≤ N) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hLQ : 1 ≤ LQ) (hΓ : 1 ≤ Γ)
    (hG0 : 0 ≤ G0) (hΛ : 0 ≤ Λ₁)
    (hC1 : 0 ≤ Crp1) (hC12 : Crp1 ≤ Crp2) (hCH : 0 ≤ CHs) (hB0 : 0 ≤ Bph)
    (hB : Bph ≤ B2 * Γ ^ 2) (hB2 : 0 ≤ B2)
    (hD : 1 ≤ D₀) (hMX0 : 0 ≤ MX1) (hMX : MX1 ≤ 2 * Γ ^ 2) (hjt : (j' : ℝ) + 1 ≤ jt1)
    (hk : k ≤ imax) (hj : j' ≤ jtop) :
    Crp1 * LQ * (N * LQ * MX1) ^ k * (((j' : ℝ) + 1) * (CHs * Bph ^ eHs * LQ * jt1 * G0 * Λ₁) *
        ((N * L + ρ) * (LQ * D₀ * Γ ^ 5)) ^ j') ≤
      (Crp2 * jt1 * jt1 * CHs * B2 ^ eHs * 2 ^ imax * D₀ ^ jtop) * Γ ^
        (2 * eHs + 2 * imax + 5 * jtop + 2) *
        LQ ^ (2 * eHs + 2 * imax + 5 * jtop + 2) * G0 * N ^ k * Λ₁ * (N * L + ρ) ^ j' := by
  have hjt0 : 0 ≤ jt1 := by have : (0 : ℝ) ≤ j' := Nat.cast_nonneg _; linarith
  have e1 : Crp1 * LQ * (N * LQ * MX1) ^ k *
      (((j' : ℝ) + 1) * (CHs * Bph ^ eHs * LQ * jt1 * G0 * Λ₁) *
      ((N * L + ρ) * (LQ * D₀ * Γ ^ 5)) ^ j') =
      (Crp1 * ((j' : ℝ) + 1) * jt1 * CHs * Bph ^ eHs * MX1 ^ k * D₀ ^ j') * (Γ ^ 5) ^ j' *
        LQ ^ (k + j' + 2) *
        G0 * N ^ k * Λ₁ * (N * L + ρ) ^ j' := by cas
  rw [e1]
  have hB' : Bph ^ eHs ≤ B2 ^ eHs * (Γ ^ 2) ^ eHs := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hB0 hB _
  have hMX' : MX1 ^ k ≤ 2 ^ imax * (Γ ^ 2) ^ k := by
    calc MX1 ^ k ≤ (2 * Γ ^ 2) ^ k := pow_le_pow_left₀ hMX0 hMX _
      _ = 2 ^ k * (Γ ^ 2) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ imax * (Γ ^ 2) ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  have hD' : D₀ ^ j' ≤ D₀ ^ jtop := pow_le_pow_right₀ hD hj
  have hC2 : 0 ≤ Crp2 := hC1.trans hC12
  have hconst : Crp1 * ((j' : ℝ) + 1) * jt1 * CHs * Bph ^ eHs * MX1 ^ k * D₀ ^ j' ≤
      (Crp2 * jt1 * jt1 * CHs * B2 ^ eHs * 2 ^ imax * D₀ ^ jtop) *
        ((Γ ^ 2) ^ eHs * (Γ ^ 2) ^ k) := by
    calc Crp1 * ((j' : ℝ) + 1) * jt1 * CHs * Bph ^ eHs * MX1 ^ k * D₀ ^ j'
        ≤ Crp2 * jt1 * jt1 * CHs * (B2 ^ eHs * (Γ ^ 2) ^ eHs) * (2 ^ imax * (Γ ^ 2) ^ k) *
          D₀ ^ jtop := by
          gcongr
      _ = _ := by ring
  have hΓpow : (Γ ^ 2) ^ eHs * (Γ ^ 2) ^ k * (Γ ^ 5) ^ j' ≤
      Γ ^ (2 * eHs + 2 * imax + 5 * jtop + 2) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hΓ (by omega)
  have hLQpow : LQ ^ (k + j' + 2) ≤ LQ ^ (2 * eHs + 2 * imax + 5 * jtop + 2) :=
    pow_le_pow_right₀ hLQ (by omega)
  calc (Crp1 * ((j' : ℝ) + 1) * jt1 * CHs * Bph ^ eHs * MX1 ^ k * D₀ ^ j') * (Γ ^ 5) ^ j' *
        LQ ^ (k + j' + 2) *
        G0 * N ^ k * Λ₁ * (N * L + ρ) ^ j'
      = (Crp1 * ((j' : ℝ) + 1) * jt1 * CHs * Bph ^ eHs * MX1 ^ k * D₀ ^ j') * (Γ ^ 5) ^ j' *
        LQ ^ (k + j' + 2) *
        (G0 * N ^ k * Λ₁ * (N * L + ρ) ^ j') := by ring
    _ ≤ ((Crp2 * jt1 * jt1 * CHs * B2 ^ eHs * 2 ^ imax * D₀ ^ jtop) *
        ((Γ ^ 2) ^ eHs * (Γ ^ 2) ^ k)) * (Γ ^ 5) ^ j' *
        LQ ^ (2 * eHs + 2 * imax + 5 * jtop + 2) * (G0 * N ^ k * Λ₁ * (N * L + ρ) ^ j') := by
          gcongr
    _ = (Crp2 * jt1 * jt1 * CHs * B2 ^ eHs * 2 ^ imax * D₀ ^ jtop) *
        ((Γ ^ 2) ^ eHs * (Γ ^ 2) ^ k * (Γ ^ 5) ^ j') *
        LQ ^ (2 * eHs + 2 * imax + 5 * jtop + 2) * (G0 * N ^ k * Λ₁ * (N * L + ρ) ^ j') := by ring
    _ ≤ (Crp2 * jt1 * jt1 * CHs * B2 ^ eHs * 2 ^ imax * D₀ ^ jtop) * Γ ^
        (2 * eHs + 2 * imax + 5 * jtop + 2) *
        LQ ^ (2 * eHs + 2 * imax + 5 * jtop + 2) * (G0 * N ^ k * Λ₁ * (N * L + ρ) ^ j') := by
          gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
-- 205308 heartbeats: 18 `linarith`, 15 `positivity`, 10 `omega`; 255-line proof, 34-line statement
/-- Time rows of the realized remainder presentation: its `j'`-th time derivatives have `C^k` norm
at most `C gauge ^ e (L + 1) ^ e G0 N ^ k (N ^ (2β) / N) ^ (M + 1) (N L + ρ) ^ j'`. -/
theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_rsumRows (g : RingGeom) (β Cg : ℝ)
    (imax Mq jtop : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β →
    Nthr ≤ p.N → p.M = Mq →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → j + 1 ≤ jtop →
      ∀ (Q : Layer.Pres2) (Gq : ℕ → ℝ → ℝ) (G0 : ℝ) (ρ : ℝ), 0 ≤ ρ → 0 ≤ G0 → (∀ i t, 0 ≤ Gq i t) →
      (∀ i ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ, Gq i t ≤ G0 * ρ ^ i) →
      (∀ (q : Fin 2) (s : ℝ), Q.om.g 0 q s = fun _ ↦ 0) →
      (∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
        Layer.EnvTimeRows (Icc B.tIn B.τ) (Q.om.g l q) (p.gammaStar * p.ell)
        (fun i t ↦ Gq i t * l) (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax) →
      Layer.EnvSmooth (Icc B.tIn B.τ) R.X ∧ ∃ H : Layer.Pres2, H.om.L = Q.om.L ∧ H.th.L = Q.om.L ∧
        (∀ (s : ℝ) (l : ℕ) (q : Fin 2) (x : R2), H.om.g l q s x =
          p.N ^ 2 * Layer.gradSq (Layer.phiL l (R.X s)) x *
          (aRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Q.om.g l q s) (Mq + 1) x).re) ∧
        (∀ (s : ℝ) (l : ℕ) (q : Fin 2) (x : R2), H.th.g l q s x =
          (-1 : ℝ) * (p.N ^ 2 * Layer.gradSq (Layer.phiL l (R.X s)) x *
          (aRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Q.om.g l q s) (Mq + 1) x).im)) ∧
        (∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) (H.om.g l q) ∧
          Layer.EnvSmooth (Icc B.tIn B.τ) (H.th.g l q)) ∧
        (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ, tsupport (H.th.g l q t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          tsupport (H.om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
        ∀ j' ≤ j + 1, ∀ (k : ℕ), k + 2 * (Mq + 1) ≤ imax → ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
            Layer.Pres2.realOm R.X p.N H s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (C * p.gauge Cg ^ e * ((Q.om.L : ℝ) + 1) ^ e * G0 * p.N ^ k *
              (p.N ^ (2 * p.β) / p.N) ^ (Mq + 1) * (p.N * L + ρ) ^ j') ∧
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
            Layer.Pres2.realTh R.X p.N H s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (C * p.gauge Cg ^ e * ((Q.om.L : ℝ) + 1) ^ e * G0 * p.N ^ k *
              (p.N ^ (2 * p.β) / p.N) ^ (Mq + 1) * (p.N * L + ρ) ^ j') := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, le_rfl, 0, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨c, hc1, Npf, hpf⟩ := timeRows_phaseFactors_ring g β Cg
  obtain ⟨Crp, hCrp1, hCrpm, Nrp, hrp⟩ := timeRows_realPacket_ring g β Cg
  choose CH hCH0 eH hHrows using fun jm ↦
      time_rates_force_good_leakSelf_ring_s_lit3_1_aux_Hrows g jm imax Mq
  obtain ⟨Na, hNa⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
  have hc0 : 0 ≤ c := by linarith
  set CHs : ℝ := ∑ jm ∈ Finset.range (jtop + 1), CH jm
  set eHs : ℕ := ∑ jm ∈ Finset.range (jtop + 1), eH jm
  have hCHs0 : 0 ≤ CHs := Finset.sum_nonneg fun jm _ ↦ hCH0 jm
  have hCHle : ∀ jm ≤ jtop, CH jm ≤ CHs := fun jm hjm ↦
    Finset.single_le_sum (fun i _ ↦ hCH0 i) (Finset.mem_range.mpr (by omega))
  have heHle : ∀ jm ≤ jtop, eH jm ≤ eHs := fun jm hjm ↦
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (eH i)) (Finset.mem_range.mpr (by omega))
  set D₀ : ℝ := 6 * Layer.rowG c jtop with hD₀
  have hrowG1 : ∀ n, 1 ≤ Layer.rowG c n := fun n ↦ one_le_pow₀ hc1
  have hD₀1 : 1 ≤ D₀ := by rw [hD₀]; linarith [hrowG1 jtop]
  set Cbig : ℝ := Crp (jtop + imax) * ((jtop : ℝ) + 1) * ((jtop : ℝ) + 1) * CHs * (3 + 2 * c) ^
      eHs * 2 ^ imax * D₀ ^ jtop
    with hCbig
  have hCbig0 : 0 ≤ Cbig := by
    have := hCrp1 (jtop + imax); rw [hCbig]; positivity
  refine ⟨Cbig, hCbig0, 2 * eHs + 2 * imax + 5 * jtop + 2,
      max (max Npf Nrp) (max Na (Real.exp 1)), ?_⟩
  intro p hpβ hpN hpM κ B R K Nprev hS hA j L hBg hjt Q Gq G0 ρ hρ hG0 hGq0 hGqle hz hEnv
  have hNpf : Npf ≤ p.N := (le_max_left _ _).trans ((le_max_left _ _).trans hpN)
  have hNrp : Nrp ≤ p.N := (le_max_right _ _).trans ((le_max_left _ _).trans hpN)
  have hNa' : Na ≤ p.N := (le_max_left _ _).trans ((le_max_right _ _).trans hpN)
  have hG := hS.gauge
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hΓ1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hΓ0 : 0 ≤ p.gauge Cg := zero_le_one.trans hΓ1
  have hP1 := K.P_one
  have hPΓ : K.P ≤ p.gauge Cg := hG.P
  have hL1 : 1 ≤ L := K.P_one.trans hBg.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hγ1 : 1 ≤ p.gammaStar := (hS.phase B.tIn (left_mem_Icc.2 hab.le)).one_le_γ
  have hγΓ : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXΓ : K.CX ≤ p.gauge Cg := hG.CX
  have hCX0 := K.CX_pos
  set lam : ℝ := p.N ^ (2 * p.β)
  have hlam1 : 1 ≤ lam := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hlamN : lam ≤ p.N := by
    calc lam ≤ p.N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_le])
      _ = p.N := Real.rpow_one _
  have hΓlam : p.gauge Cg ≤ lam := by
    have := hNa p.N hNa'; rw [one_mul, ← hpβ] at this; exact this
  have hμlam : K.P ≤ lam := hPΓ.trans hΓlam
  have hr0 : g.r₀⁻¹ ≤ lam := hS.r0_gauge.2.trans hΓlam
  set MX : ℝ := p.gauge Cg ^ 2 with hMX
  have hMXb : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX := Xt_le_gauge_ring g Cg p R K Nprev hS
  have hMX1 : 1 ≤ MX := by rw [hMX]; nlinarith
  have hXr := hpf p hpβ hNpf R K Nprev hS hA j L hBg MX hMXb hL1
  set Θph : ℝ := Layer.rowG c (j + 1) * (L + K.P ^ 2) with hΘph
  set Ξ₀ : ℝ := c * (1 + |MX|) with hΞ₀
  have hΘph1 : L ≤ Θph := by
    rw [hΘph]
    calc L = 1 * L := (one_mul L).symm
      _ ≤ Layer.rowG c (j + 1) * (L + K.P ^ 2) :=
        mul_le_mul (hrowG1 _) (by nlinarith) hL0 (zero_le_one.trans (hrowG1 _))
  have hΘph0 : 0 ≤ Θph := hL0.trans hΘph1
  have hPh : ∀ t ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X t) Mq p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun t ht ↦ s_lit3_1b_aux_castPhase hpM g (R.X t) (hS.phase t ht)
  have hxcN : ∀ t ∈ Icc B.tIn B.τ, g.NodeOK (B.xc t) := fun t ht ↦ hwf.node_ok t ht
  have hxcS : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ) := hBg.smoothXc
  have hpath : ∀ n, 1 ≤ n → n ≤ j + 1 → ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin n B.xc (Icc B.tIn B.τ) t‖ ≤ K.P * Θph ^ n := by
    intro n hn1 hn t ht
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine (hBg.dtXc m (by omega) t ht).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hP1))
    calc L ^ m ≤ Θph ^ m := pow_le_pow_left₀ hL0 hΘph1 m
      _ ≤ Θph ^ m * Θph := le_mul_of_one_le_right (pow_nonneg hΘph0 _) (hL1.trans hΘph1)
      _ = Θph ^ (m + 1) := by ring
  have hΓsq : p.gauge Cg ≤ p.gauge Cg ^ 2 := by
    have := mul_le_mul_of_nonneg_left hΓ1 hΓ0; simpa [sq] using this
  have hΞ₀le : Ξ₀ ≤ 2 * c * p.gauge Cg ^ 2 := by
    have hMX' : |MX| = p.gauge Cg ^ 2 := by rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ MX), hMX]
    rw [hΞ₀, hMX']
    have : 1 ≤ p.gauge Cg ^ 2 := hΓ1.trans hΓsq
    nlinarith [hc0, this]
  have hBphle : p.gammaStar + K.CX + Ξ₀ + K.P ≤ (3 + 2 * c) * p.gauge Cg ^ 2 := by linarith
  have hBph0 : 0 ≤ p.gammaStar + K.CX + Ξ₀ + K.P := by rw [hΞ₀]; positivity
  have hBph1 : 1 ≤ p.gammaStar + K.CX + Ξ₀ + K.P := by
    have : 0 ≤ Ξ₀ := by rw [hΞ₀]; positivity
    linarith [hγ1, hCX0, hP1]
  obtain ⟨H, hL1', hL2', hom, hth, hsm, hsuppH, hrows⟩ :=
    hHrows (j + 1) hab B.xc hxcN hxcS R.X p.gammaStar K.CX
    (p.gammaStar * p.ell) Ξ₀ K.P Θph K.P hPh hXr hP1 hpath p.N hN1 Q Gq lam hGq0 hμlam hr0 hz hEnv
  refine ⟨hXr.1, H, hL1', hL2', hom, hth, hsm, hsuppH, ?_⟩
  intro j' hj' k hk t ht
  set Bph : ℝ := p.gammaStar + K.CX + Ξ₀ + K.P
  set A₀ : ℝ := CHs * Bph ^ eHs * ((Q.om.L : ℝ) + 1) * ((jtop : ℝ) + 1) * G0 * (lam / p.N) ^
      (Mq + 1) with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  have hμΘ0 : 0 ≤ K.P * Θph := by positivity
  have hpc : ∀ i ≤ j + 1, ∀ t' ∈ Icc B.tIn B.τ, ∀ (l : ℕ), l ≤ Q.om.L →
      Layer.phaseConv (fun i t ↦ Gq i t * l) (K.P * Θph) i t' ≤
        ((Q.om.L : ℝ) + 1) * ((jtop : ℝ) + 1) *
        G0 * (ρ + K.P * Θph) ^ i := by
    intro i hi t' ht' l hl
    have hl' : (l : ℝ) ≤ (Q.om.L : ℝ) + 1 := by
      have : (l : ℝ) ≤ Q.om.L := by exact_mod_cast hl
      linarith
    unfold Layer.phaseConv
    calc ∑ i' ∈ Finset.range (i + 1), Gq i' t' * l * (K.P * Θph) ^ (i - i')
        ≤ ∑ i' ∈ Finset.range (i + 1),
          ρ ^ i' * (((Q.om.L : ℝ) + 1) * G0 * (K.P * Θph) ^ (i - i')) := by
          refine Finset.sum_le_sum fun i' hi' ↦ ?_
          have hi'' : i' ≤ j + 1 := by have := Finset.mem_range.mp hi'; omega
          have h1 := hGqle i' hi'' t' ht'
          calc Gq i' t' * l * (K.P * Θph) ^ (i - i') ≤
                (G0 * ρ ^ i') * ((Q.om.L : ℝ) + 1) * (K.P * Θph) ^ (i - i') :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul h1 hl' (Nat.cast_nonneg l) (mul_nonneg hG0 (pow_nonneg hρ _)))
                  (pow_nonneg hμΘ0 _)
            _ = ρ ^ i' * (((Q.om.L : ℝ) + 1) * G0 * (K.P * Θph) ^ (i - i')) := by ring
      _ ≤ ((i : ℝ) + 1) * (((Q.om.L : ℝ) + 1) * G0) * (ρ + K.P * Θph) ^ i :=
          time_rates_force_good_leakSelf_ring_s_lit3_1_aux_geo hρ hμΘ0
            (mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) Q.om.L; linarith) hG0) i
      _ ≤ ((jtop : ℝ) + 1) * (((Q.om.L : ℝ) + 1) * G0) * (ρ + K.P * Θph) ^ i := by
          have hij : (i : ℝ) ≤ jtop := by exact_mod_cast (hi.trans hjt)
          have : (i : ℝ) + 1 ≤ (jtop : ℝ) + 1 := by linarith
          have hLQ0 : (0 : ℝ) ≤ (Q.om.L : ℝ) + 1 := by
            have := Nat.cast_nonneg (α := ℝ) Q.om.L; linarith
          have h0 : 0 ≤ ((Q.om.L : ℝ) + 1) * G0 := mul_nonneg hLQ0 hG0
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this h0)
              (pow_nonneg (add_nonneg hρ hμΘ0) _)
      _ = _ := by ring
  set aω : ℕ → ℝ → ℝ := fun i t' ↦
      CHs * Bph ^ eHs * (((Q.om.L : ℝ) + 1) * ((jtop : ℝ) + 1) * G0 * (ρ + K.P * Θph) ^ i) *
    (lam / p.N) ^ (Mq + 1) with haω
  have haω0 : ∀ i t', 0 ≤ aω i t' := fun i _ ↦ by positivity
  have hrowsH : ∀ i ≤ j + 1, ∀ m ≤ imax - 2 * (Mq + 1), ∀ t' ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
      (l ≤ H.th.L → Analysis.cnorm m (fun x ↦
        iteratedDerivWithin i (fun s ↦ H.th.g l q s x) (Icc B.tIn B.τ) t') ≤
        ENNReal.ofReal (aω i t' * lam ^ m)) ∧
      (l ≤ H.om.L → Analysis.cnorm m (fun x ↦
        iteratedDerivWithin i (fun s ↦ H.om.g l q s x) (Icc B.tIn B.τ) t') ≤
        ENNReal.ofReal (aω i t' * lam ^ m)) := by
    intro i hi m hm t' ht' l q
    have hm' : m + 2 * (Mq + 1) ≤ imax := by omega
    obtain ⟨hO, hT⟩ := hrows i hi m hm' t' ht' l q
    have hup : ∀ (_ : l ≤ Q.om.L), CH (j + 1) * (p.gammaStar + K.CX + Ξ₀ + K.P) ^ eH (j + 1) *
        Layer.phaseConv (fun i t ↦ Gq i t * l) (K.P * Θph) i t' * (lam / p.N) ^ (Mq + 1) * lam ^ m ≤
          aω i t' * lam ^ m := by
      intro hl
      have h1 : CH (j + 1) ≤ CHs := hCHle (j + 1) hjt
      have h2 : Bph ^ eH (j + 1) ≤ Bph ^ eHs := pow_le_pow_right₀ hBph1 (heHle (j + 1) hjt)
      have h3 := hpc i hi t' ht' l hl
      have h4 : 0 ≤ Layer.phaseConv (fun i t ↦ Gq i t * l) (K.P * Θph) i t' := by
        unfold Layer.phaseConv; exact Finset.sum_nonneg fun i' _ ↦ by
          have := hGq0 i' t'; positivity
      rw [haω]
      have h5 : CH (j + 1) * Bph ^ eH (j + 1) ≤ CHs * Bph ^ eHs :=
        mul_le_mul h1 h2 (pow_nonneg hBph0 _) hCHs0
      have h6 := mul_le_mul h5 h3 h4 (by positivity)
      have hR : 0 ≤ (lam / p.N) ^ (Mq + 1) * lam ^ m :=
        mul_nonneg (pow_nonneg (div_nonneg (zero_le_one.trans hlam1) hNpos.le) _)
          (pow_nonneg (zero_le_one.trans hlam1) _)
      calc CH (j + 1) * Bph ^ eH (j + 1) * Layer.phaseConv (fun i t ↦ Gq i t * ↑l)
            (K.P * Θph) i t' *
            (lam / p.N) ^ (Mq + 1) * lam ^ m
          = (CH (j + 1) * Bph ^ eH (j + 1) *
            Layer.phaseConv (fun i t ↦ Gq i t * ↑l) (K.P * Θph) i t') *
              ((lam / p.N) ^ (Mq + 1) * lam ^ m) := by ring
        _ ≤ (CHs * Bph ^ eHs * (((Q.om.L : ℝ) + 1) * ((jtop : ℝ) + 1) * G0 * (ρ + K.P * Θph) ^ i)) *
              ((lam / p.N) ^ (Mq + 1) * lam ^ m) := mul_le_mul_of_nonneg_right h6 hR
        _ = aω i t' * lam ^ m := by simp only [haω]; ring
    constructor
    · intro hl; rw [hL2'] at hl; exact hT.trans (ENNReal.ofReal_le_ofReal (hup hl))
    · intro hl; rw [hL1'] at hl; exact hO.trans (ENNReal.ofReal_le_ofReal (hup hl))
  have hsupp' : ∀ (l : ℕ) (q : Fin 2), ∀ t' ∈ Icc B.tIn B.τ,
      tsupport (H.th.g l q t') ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧ tsupport (H.om.g l q t') ⊆
        Metric.ball 0 (p.gammaStar * p.ell) :=
    hsuppH
  have hk' : k ≤ imax - 2 * (Mq + 1) := by omega
  obtain ⟨hTh, hOm⟩ := hrp p hpβ hNrp R K Nprev hS hA j L hBg MX hMXb H (imax - 2 * (Mq + 1)) lam
      aω aω hlam1 hlamN
    haω0 haω0 (fun l q ↦ ⟨(hsm l q).2, (hsm l q).1⟩) hrowsH hsupp' j' hj' k hk' t ht
  have hLH : (H.om.L : ℝ) + 1 = (Q.om.L : ℝ) + 1 := by rw [hL1']
  have hLH' : (H.th.L : ℝ) + 1 = (Q.om.L : ℝ) + 1 := by rw [hL2']
  set LQ : ℝ := (Q.om.L : ℝ) + 1 with hLQ
  have hLQ1 : 1 ≤ LQ := by rw [hLQ]; have := Nat.cast_nonneg (α := ℝ) Q.om.L; linarith
  set Xph : ℝ := p.N ^ (1 - 2 * p.β) * LQ * p.gammaStar * (MX + 1) * (L + K.P ^ 2) with hXph
  have hXph0 : 0 ≤ Xph := by rw [hXph]; positivity
  have hsum : ∑ a ∈ Finset.range (j' + 1), Xph ^ a * aω (j' - a) t ≤
      ((j' : ℝ) + 1) * A₀ * (Xph + (ρ + K.P * Θph)) ^ j' := by
    have : ∀ a ∈ Finset.range (j' + 1), Xph ^ a * aω (j' - a) t =
        Xph ^ a * (A₀ * (ρ + K.P * Θph) ^ (j' - a)) := by
      intro a _; rw [haω, hA₀]; ring
    rw [Finset.sum_congr rfl this]
    exact time_rates_force_good_leakSelf_ring_s_lit3_1_aux_geo hXph0 (by positivity) hA₀0 j'
  have hrate : Xph + (ρ + K.P * Θph) ≤ (p.N * L + ρ) * (LQ * D₀ * p.gauge Cg ^ 5) := by
    have hN12 : p.N ^ (1 - 2 * p.β) ≤ p.N := by
      calc p.N ^ (1 - 2 * p.β) ≤
            p.N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_pos])
        _ = p.N := Real.rpow_one _
    have hrow : Layer.rowG c (j + 1) ≤ Layer.rowG c jtop := by
      unfold Layer.rowG; exact pow_le_pow_right₀ hc1 (Nat.pow_le_pow_left (by omega) 2)
    have h := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_rateArith p.N (p.N ^ (1 - 2 * p.β)) L
        ρ LQ (p.gauge Cg)
      (Layer.rowG c jtop) (Layer.rowG c (j + 1)) p.gammaStar K.P hN1 hN12 hL1 hρ hLQ1 hΓ1
      (hrowG1 jtop) hrow (zero_le_one.trans (hrowG1 _)) (by linarith) hγΓ hP1 hPΓ
    have e1 : Xph + (ρ + K.P * Θph) = p.N ^ (1 - 2 * p.β) * LQ * p.gammaStar *
        (p.gauge Cg ^ 2 + 1) * (L + K.P ^ 2) +
        (ρ + K.P * (Layer.rowG c (j + 1) * (L + K.P ^ 2))) := by rw [hXph, hΘph, hMX]
    rw [e1, hD₀]; exact h
  have hfin : ∀ (S : ℝ), S ≤ ((j' : ℝ) + 1) * A₀ * (Xph + (ρ + K.P * Θph)) ^ j' →
      Crp (j' + k) * LQ * (p.N * LQ * (MX + 1)) ^ k * S ≤
        Cbig * p.gauge Cg ^ (2 * eHs + 2 * imax + 5 * jtop + 2) * LQ ^
          (2 * eHs + 2 * imax + 5 * jtop + 2) * G0 *
          p.N ^ k * (lam / p.N) ^ (Mq + 1) * (p.N * L + ρ) ^ j' := by
    intro S hS
    have hpre : 0 ≤ Crp (j' + k) * LQ * (p.N * LQ * (MX + 1)) ^ k := by
      have := hCrp1 (j' + k); positivity
    have hS2 : S ≤ ((j' : ℝ) + 1) * A₀ * ((p.N * L + ρ) * (LQ * D₀ * p.gauge Cg ^ 5)) ^ j' :=
      hS.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hrate _) (by positivity))
    refine (mul_le_mul_of_nonneg_left hS2 hpre).trans ?_
    have h := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_packArith p.N L ρ LQ (p.gauge Cg)
        (G0) ((lam / p.N) ^ (Mq + 1))
      (Crp (j' + k)) (Crp (jtop + imax)) CHs Bph (3 + 2 * c) D₀ (MX + 1) ((jtop : ℝ) + 1) k j' imax
        jtop eHs hN1 hρ hL0 hLQ1 hΓ1
      hG0 (pow_nonneg (div_nonneg (zero_le_one.trans hlam1) hNpos.le) _)
        (zero_le_one.trans (hCrp1 _))
      (hCrpm _ _ (by omega)) hCHs0 hBph0 hBphle (by linarith) hD₀1 (by positivity)
        (by rw [hMX]; linarith [hΓ1, hΓsq])
      (by
        have : (j' : ℝ) ≤ jtop := by exact_mod_cast (hj'.trans hjt)
        linarith) (by omega) (hj'.trans hjt)
    calc Crp (j' + k) * LQ * (p.N * LQ * (MX + 1)) ^ k * (((j' : ℝ) + 1) * A₀ *
        ((p.N * L + ρ) * (LQ * D₀ * p.gauge Cg ^ 5)) ^ j')
        = Crp (j' + k) * LQ * (p.N * LQ * (MX + 1)) ^ k *
          (((j' : ℝ) + 1) * (CHs * Bph ^ eHs * LQ * ((jtop : ℝ) + 1) * G0 *
            (lam / p.N) ^ (Mq + 1)) * ((p.N * L + ρ) * (LQ * D₀ * p.gauge Cg ^ 5)) ^
              j') := by rw [hA₀]
      _ ≤ _ := h
      _ = _ := by rw [hCbig]
  have hL1c : ((H.om.L : ℝ) + 1) = LQ := by rw [hLQ, hL1']
  have hL2c : ((H.th.L : ℝ) + 1) = LQ := by rw [hLQ, hL2']
  constructor
  · refine hOm.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hL1c]
    exact hfin _ (by rw [hXph]; exact hsum)
  · refine hTh.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hL2c]
    exact hfin _ (by rw [hXph]; exact hsum)

/-- The velocity error of a presentation written as the recentred velocity law of a single cutoff
source `q₀ (∑ Hom cos + ∑ Hth sin)`. -/
theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_leakIdF (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2) (hxc : g.NodeOK xc) (X : R2 → ℝ)
    (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing g X M γ CX ℓ') (hℓ : ℓ' ≤ g.R₀) (N : ℝ) (hN : 1 ≤ N)
    (P : Analysis.Pres) (t : ℝ)
    (hz : ∀ q : Fin 2, P.g 0 q t = fun _ ↦ 0)
    (hreg : ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2, ContDiff ℝ ∞ (P.g l q t) ∧ tsupport (P.g l q t) ⊆
      Metric.ball (0 : R2) ℓ')
    (q₀ : R2 → ℝ) (hq₀ : ContDiff ℝ ∞ q₀)
    (hq₀r : ∀ y ∈ Metric.ball (0 : R2) g.R₀, q₀ y = (g.radN xc y)⁻¹)
    (Hom Hth : ℕ → Fin 2 → R2 → ℝ) (L : ℕ) (hL : L = P.L)
    (hom : ∀ (l : ℕ) (q : Fin 2) (x : R2), Hom l q x =
      N ^ 2 * Layer.gradSq (Layer.phiL l X) x *
        (aRing g xc N (Layer.phiL l X) (P.g l q t) (M + 1) x).re)
    (hth : ∀ (l : ℕ) (q : Fin 2) (x : R2), Hth l q x =
      (-1 : ℝ) * (N ^ 2 * Layer.gradSq (Layer.phiL l X) x *
        (aRing g xc N (Layer.phiL l X) (P.g l q t) (M + 1) x).im)) :
    ∀ x ∈ halfPlaneN g xc,
      KN Kop xc (fun y ↦ ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
          P.g l q t y * Real.cos (N * l * X y + Analysis.slotPhase q)) x -
        ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
          vKRing g xc N (fun y ↦ l * X y) (Analysis.slotPhase q) (P.g l q t) M x =
      KN Kop xc (fun y ↦ q₀ y * (∑ l ∈ Finset.range (L + 1), ∑ q : Fin 2,
        Hom l q y * Real.cos (N * l * X y + Analysis.slotPhase q) +
        ∑ l ∈ Finset.range (L + 1), ∑ q : Fin 2,
          Hth l q y * Real.sin (N * l * X y + Analysis.slotPhase q))) x := by
  intro x hx
  rw [time_rates_force_good_leakSelf_ring_s_lit3_1_aux_leakId g Kop hK xc hxc X M γ CX ℓ' h hℓ
      N hN P t hz hreg x hx]
  subst hL
  have hreg' : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.g l q t) ∧ tsupport (P.g l q t) ⊆
      Metric.ball (0 : R2) ℓ' := by
    intro l q
    rcases Nat.eq_zero_or_pos l with h0 | hl
    · subst h0; rw [hz q]
      refine ⟨contDiff_const, ?_⟩
      have : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := by rw [tsupport_eq_empty_iff]; rfl
      rw [this]; exact Set.empty_subset _
    · exact hreg l hl q
  have hterm : ∀ (l : ℕ) (q : Fin 2),
      (fun y ↦ rKRing g xc N (Layer.phiL l X) (Analysis.slotPhase q)
        (P.g l q t) M y / g.radN xc y) =
      fun y ↦ q₀ y * rKRing g xc N (Layer.phiL l X) (Analysis.slotPhase q) (P.g l q t) M y := by
    intro l q; funext y
    by_cases hy : y ∈ Metric.ball (0 : R2) g.R₀
    · rw [hq₀r y hy, div_eq_inv_mul]
    · have hl1 : (1 : ℕ) ≤ max l 1 := le_max_right _ _
      have hsupp :=
        (contDiff_rK_ring_tsupport_subset g xc hxc X M γ CX ℓ' h N hN (max l 1) hl1
            (P.g l q t) (hreg' l q).1
        (hreg' l q).2 M (Analysis.slotPhase q)).2
      rcases Nat.eq_zero_or_pos l with h0 | hlpos
      · subst h0
        have hgs : Layer.gradSq (Layer.phiL 0 X) y = 0 := by
          have : Layer.phiL 0 X = fun _ ↦ (0 : ℝ) := by funext z; simp [Layer.phiL]
          rw [this]; simp [Layer.gradSq, pd]
        have : rKRing g xc N (Layer.phiL 0 X) (Analysis.slotPhase q) (P.g 0 q t) M y = 0 := by
          unfold rKRing; rw [hgs]; simp
        rw [this]; simp
      · have hmax : max l 1 = l := max_eq_left hlpos
        rw [hmax] at hsupp
        have hy' :
            y ∉ tsupport (rKRing g xc N (Layer.phiL l X) (Analysis.slotPhase q) (P.g l q t) M) :=
          fun h' ↦ hy ((hreg' l q).2.trans (Metric.ball_subset_ball hℓ) (hsupp h'))
        rw [image_eq_zero_of_notMem_tsupport hy']; simp
  have hadm : ∀ (l : ℕ) (q : Fin 2), Ring3D.AdmSrc g.r₀
      (fun y ↦
        (fun z ↦ q₀ z * rKRing g xc N (Layer.phiL l X) (Analysis.slotPhase q) (P.g l q t) M z)
        (y - xc)) := by
    intro l q
    have hl1 : (1 : ℕ) ≤ max l 1 := le_max_right _ _
    obtain ⟨hsm, hsp⟩ := contDiff_rK_ring_tsupport_subset g xc hxc X M γ CX ℓ' h N hN (max l 1) hl1
        (P.g l q t) (hreg' l q).1
      (hreg' l q).2 M (Analysis.slotPhase q)
    rcases Nat.eq_zero_or_pos l with h0 | hlpos
    · subst h0
      have :
          (fun z ↦ q₀ z * rKRing g xc N (Layer.phiL 0 X) (Analysis.slotPhase q) (P.g 0 q t) M z) =
          fun _ ↦ 0 := by
        funext z
        have hgs : Layer.gradSq (Layer.phiL 0 X) z = 0 := by
          have : Layer.phiL 0 X = fun _ ↦ (0 : ℝ) := by funext w; simp [Layer.phiL]
          rw [this]; simp [Layer.gradSq, pd]
        have : rKRing g xc N (Layer.phiL 0 X) (Analysis.slotPhase q) (P.g 0 q t) M z = 0 := by
          unfold rKRing; rw [hgs]; simp
        rw [this, mul_zero]
      rw [this]; simpa using admSrc_const_zero g.r₀
    · have hmax : max l 1 = l := max_eq_left hlpos
      rw [hmax] at hsm hsp
      exact vDiff_ring_s_cyl_4_aux_p9_adm g xc hxc _ (hq₀.mul hsm) ℓ' hℓ
        ((tsupport_mul_subset_right (f := q₀)
          (g := rKRing g xc N (Layer.phiL l X) (Analysis.slotPhase q) (P.g l q t) M)).trans
          (hsp.trans ((hreg' l q).2.trans Metric.ball_subset_closedBall)))
  set Ff : ℕ → R2 → ℝ := fun i ↦ fun z ↦ q₀ z * rKRing g xc N (Layer.phiL (i / 2) X)
    (Analysis.slotPhase ⟨i % 2, Nat.mod_lt _ two_pos⟩)
      (P.g (i / 2) ⟨i % 2, Nat.mod_lt _ two_pos⟩ t) M z
  have hsumK := (vDiff_ring_s_cyl_4_aux_p9_KN_sum hK xc Ff (fun i ↦ hadm _ _) (2 * (P.L + 1))).2
  have hlhs : ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
      KN Kop xc (fun y ↦ rKRing g xc N (Layer.phiL l X) (Analysis.slotPhase q)
        (P.g l q t) M y / g.radN xc y) x =
      ∑ i ∈ Finset.range (2 * (P.L + 1)), KN Kop xc (Ff i) x := by
    rw [time_rates_force_good_leakSelf_ring_s_lit3_1_aux_flat (fun l q ↦
      KN Kop xc (fun y ↦ rKRing g xc N (Layer.phiL l X) (Analysis.slotPhase q)
        (P.g l q t) M y / g.radN xc y) x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hterm]
  rw [hlhs, show (∑ i ∈ Finset.range (2 * (P.L + 1)), KN Kop xc (Ff i) x) =
    (fun x ↦ ∑ i ∈ Finset.range (2 * (P.L + 1)), KN Kop xc (Ff i) x) x from rfl, ← hsumK]
  congr 1
  funext y
  show ∑ i ∈ Finset.range (2 * (P.L + 1)), Ff i y = _
  have e1 : ∑ i ∈ Finset.range (2 * (P.L + 1)), Ff i y =
      ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
        q₀ y * rKRing g xc N (Layer.phiL l X) (Analysis.slotPhase q) (P.g l q t) M y := by
    rw [time_rates_force_good_leakSelf_ring_s_lit3_1_aux_flat (fun l q ↦
      q₀ y * rKRing g xc N (Layer.phiL l X) (Analysis.slotPhase q) (P.g l q t) M y)]
  rw [e1]
  simp only [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [shearDecomp_nonlocal_rows_ring_s_pot_1_aux_rK_re, hom, hth]
  simp only [Layer.phiL, mul_assoc]
  ring

/-- Time rows of the cutoff source `qr (U + V)` from time rows of its factors. -/
theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_srcRows (J Kx : ℕ) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧
    ∀ {a b : ℝ}, a < b → ∀ U V qr : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc a b) U →
    Layer.EnvSmooth (Icc a b) V →
      Layer.EnvSmooth (Icc a b) qr → ∀ {ℓ' R₀ : ℝ}, 0 < ℓ' → ℓ' ≤ R₀ / 2 →
      (∀ s ∈ Icc a b, tsupport (U s) ⊆ Metric.ball (0 : R2) ℓ') →
      (∀ s ∈ Icc a b, tsupport (V s) ⊆ Metric.ball (0 : R2) ℓ') →
      ∀ {AU Aq Θ Λ : ℝ}, 0 ≤ AU → 0 ≤ Aq → 1 ≤ Θ → 1 ≤ Λ →
      (∀ j ≤ J, ∀ k, j + k ≤ J + Kx → ∀ s ∈ Icc a b,
        Analysis.cnorm k (fun y ↦ iteratedDerivWithin j (fun s' ↦ U s' y) (Icc a b) s) ≤
          ENNReal.ofReal (AU * Θ ^ j * Λ ^ k)) →
      (∀ j ≤ J, ∀ k, j + k ≤ J + Kx → ∀ s ∈ Icc a b,
        Analysis.cnorm k (fun y ↦ iteratedDerivWithin j (fun s' ↦ V s' y) (Icc a b) s) ≤
          ENNReal.ofReal (AU * Θ ^ j * Λ ^ k)) →
      (∀ n ≤ J, ∀ s ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ J + Kx →
        ∀ y ∈ Metric.ball (0 : R2) R₀,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s' ↦ qr s' x) (Icc a b) s) y| ≤
            Aq * Θ ^ n * Λ ^ w.length) →
      Layer.EnvSmooth (Icc a b) (fun s y ↦ qr s y * (U s y + V s y)) ∧
      (∀ s ∈ Icc a b, tsupport (fun y ↦ qr s y * (U s y + V s y)) ⊆
            Metric.closedBall (0 : R2) (R₀ / 2)) ∧
      ∀ j ≤ J, ∀ k, j + k ≤ J + Kx → ∀ s ∈ Icc a b,
        Analysis.cnorm k (fun y ↦ iteratedDerivWithin j (fun s' ↦
            qr s' y * (U s' y + V s' y)) (Icc a b) s) ≤
          ENNReal.ofReal (Cp * Aq * AU * Θ ^ j * Λ ^ k) := by
  refine ⟨2 ^ (J + Kx) * 2 ^ J * ((J : ℝ) + 1) * 2, by positivity, ?_⟩
  intro a b hab U V qr hU hV hqr ℓ' R₀ hℓ hℓR hsU hsV AU Aq Θ Λ hAU hAq hΘ hΛ hrU hrV hrq
  have hFs : Layer.EnvSmooth (Icc a b) (fun s y ↦ U s y + V s y) := hU.add hV
  have hzU : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ℓ' → U s x = 0 := fun s hs x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (Metric.ball_subset_closedBall (hsU s hs h))
  have hzV : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ℓ' → V s x = 0 := fun s hs x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (Metric.ball_subset_closedBall (hsV s hs h))
  have hzF : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ℓ' → U s x + V s x = 0 :=
    fun s hs x hx ↦ by
    grind
  have hmain : ∀ j ≤ J, ∀ s ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ J + Kx - j → ∀ y,
      |iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin j (fun s' ↦ (U s' x + V s' x) * qr s' x) (Icc a b) s) y| ≤
        (2 ^ (J + Kx - j) * 2 ^ j * ∑ i ∈ Finset.range (j + 1),
          (2 * AU * Θ ^ i) * (Aq * Θ ^ (j - i))) * Λ ^ u.length := by
    intro j hj
    have hUr : ∀ n ≤ j, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ J + Kx - j → ∀ y,
        |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s' ↦ U s' x) (Icc a b) t) y| ≤
            (AU * Θ ^ n) * Λ ^ u.length := by
      intro n hn t ht u hu y
      have h := hrU n (hn.trans hj) u.length (by omega) t ht
      have h' := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) h u le_rfl y
      simpa [mul_assoc] using h'
    have hVr : ∀ n ≤ j, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ J + Kx - j → ∀ y,
        |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s' ↦ V s' x) (Icc a b) t) y| ≤
            (AU * Θ ^ n) * Λ ^ u.length := by
      intro n hn t ht u hu y
      have h := hrV n (hn.trans hj) u.length (by omega) t ht
      have h' := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) h u le_rfl y
      simpa [mul_assoc] using h'
    have hFr := trow_O14_s_cyl_1_aux_T_add hab hU hV hUr hVr
    have hqr' : ∀ n ≤ j, ∀ t ∈ Icc a b, ∀ v : List (Fin 2), v.length ≤ J + Kx - j →
        ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s' ↦ qr s' x) (Icc a b) t) y| ≤
            (Aq * Θ ^ n) * Λ ^ v.length := by
      intro n hn t ht v hv y hy
      have hy' : y ∈ Metric.ball (0 : R2) R₀ := Metric.ball_subset_ball (by linarith) hy
      have h := hrq n (hn.trans hj) t ht v (by omega) y hy'
      simpa [mul_assoc] using h
    obtain ⟨-, -, hP⟩ := trow_O14_s_cyl_1_aux_T_prod hab hFs hqr hzF hΛ
      (fun n _ t _ ↦ by positivity) (fun n _ t _ ↦ by positivity) hFr hqr' hℓ
    intro s hs u hu y
    refine (hP j le_rfl s hs u hu y).trans (le_of_eq ?_)
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum : ∀ j ≤ J, 2 ^ (J + Kx - j) * 2 ^ j * ∑ i ∈ Finset.range (j + 1),
      (2 * AU * Θ ^ i) * (Aq * Θ ^ (j - i)) ≤
      (2 ^ (J + Kx) * 2 ^ J * ((J : ℝ) + 1) * 2) * Aq * AU * Θ ^ j := by
    intro j hj
    have hterm : ∀ i ∈ Finset.range (j + 1), (2 * AU * Θ ^ i) * (Aq * Θ ^ (j - i)) =
        2 * AU * Aq * Θ ^ j := by
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc (2 * AU * Θ ^ i) * (Aq * Θ ^ (j - i)) = 2 * AU * Aq * (Θ ^ i * Θ ^ (j - i)) := by ring
        _ = 2 * AU * Aq * Θ ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : (2 : ℝ) ^ (J + Kx - j) ≤ 2 ^ (J + Kx) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hj
    have h3 : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
    calc (2 : ℝ) ^ (J + Kx - j) * 2 ^ j * (((j + 1 : ℕ) : ℝ) * (2 * AU * Aq * Θ ^ j))
        ≤ 2 ^ (J + Kx) * 2 ^ J * (((J : ℝ) + 1) * (2 * AU * Aq * Θ ^ j)) := by gcongr
      _ = (2 ^ (J + Kx) * 2 ^ J * ((J : ℝ) + 1) * 2) * Aq * AU * Θ ^ j := by ring
  have hcomm : (fun s y ↦ qr s y * (U s y + V s y)) = fun s y ↦ (U s y + V s y) * qr s y := by cas
  refine ⟨?_, fun s hs ↦ ?_, fun j hj k hjk s hs ↦ ?_⟩
  · rw [hcomm]; exact hFs.mul hqr
  · refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    by_contra h
    have h' : y ∉ Metric.closedBall (0 : R2) ℓ' :=
      fun h2 ↦ h (Metric.closedBall_subset_closedBall (by linarith) h2)
    exact hy (by change qr s y * (U s y + V s y) = 0; rw [hzF s hs y h', mul_zero])
  · have e : (fun y ↦ iteratedDerivWithin j (fun s' ↦ qr s' y * (U s' y + V s' y)) (Icc a b) s) =
        fun y ↦ iteratedDerivWithin j (fun s' ↦ (U s' y + V s' y) * qr s' y) (Icc a b) s := by cas
    rw [e]
    have hC0 : 0 ≤ (2 ^ (J + Kx) * 2 ^ J * ((J : ℝ) + 1) * 2) * Aq * AU * Θ ^ j := by positivity
    refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
    refine (hmain j hj s hs w (by omega) x).trans ?_
    calc (2 ^ (J + Kx - j) * 2 ^ j * ∑ i ∈ Finset.range (j + 1),
          (2 * AU * Θ ^ i) * (Aq * Θ ^ (j - i))) * Λ ^ w.length
        ≤ ((2 ^ (J + Kx) * 2 ^ J * ((J : ℝ) + 1) * 2) * Aq * AU * Θ ^ j) * Λ ^ w.length :=
          mul_le_mul_of_nonneg_right (hsum j hj) (by positivity)
      _ ≤ ((2 ^ (J + Kx) * 2 ^ J * ((J : ℝ) + 1) * 2) * Aq * AU * Θ ^ j) * Λ ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ hw) hC0
      _ = _ := by ring

/-- The velocity law at a moving node applied to a jointly smooth source supported in the disc of
radius `R₀ / 2` is jointly smooth on the half-plane `x 1 > -3 r₀ / 4`. -/
theorem time_rates_force_good_leakSelf_ring_s_cyl_8_aux_KNsmooth (rg : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop) {a b : ℝ} (hab : a < b) (xc : ℝ → R2)
    (hxc : ContDiffOn ℝ ∞ xc (Icc a b))
    (hxcN : ∀ s ∈ Icc a b, ‖xc s‖ ≤ rg.R₀ / 2) (F : ℝ → R2 → ℝ) (hF : Layer.EnvSmooth (Icc a b) F)
    (hFs : ∀ s ∈ Icc a b, tsupport (F s) ⊆ Metric.closedBall (0 : R2) (rg.R₀ / 2)) (c : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ KN Kop (xc z.1) (F z.1) z.2 c)
      (Icc a b ×ˢ Ring3D.halfPlane (3 * rg.r₀ / 4)) := by
  have hr₀ := rg.r₀_pos
  have hR4 := rg.R₀_le
  have hR : rg.R₀ < rg.r₀ := by linarith [rg.R₀_pos]
  set Om : ℝ → R2 → ℝ := fun s y ↦ F s (y - xc s)
  have hOmE : Layer.EnvSmooth (Icc a b) Om := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (z.1, z.2 - xc z.1)) (Icc a b ×ˢ univ) :=
      contDiffOn_fst.prodMk (contDiffOn_snd.sub (hxc.comp contDiffOn_fst fun z hz ↦ hz.1))
    exact hF.comp h1 fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hOmsupp : ∀ s ∈ Icc a b, tsupport (Om s) ⊆ Metric.closedBall (0 : R2) rg.R₀ := by
    intro s hs'
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    have hy' : y - xc s ∈ tsupport (F s) := subset_tsupport _ hy
    have h1 : ‖y - xc s‖ ≤ rg.R₀ / 2 := by
      have := hFs s hs' hy'; rwa [Metric.mem_closedBall, dist_zero_right] at this
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖y‖ = ‖(y - xc s) + xc s‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - xc s‖ + ‖xc s‖ := norm_add_le _ _
      _ ≤ rg.R₀ := by linarith [hxcN s hs']
  have hKO := pjw_s_pot_6_aux2_K_closed_era rg.r₀ Kop hK a b rg.R₀ hab hR Om hOmE hOmsupp
  have hKOi : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ Kop (Om p.1) p.2 c)
      (Icc a b ×ˢ Ring3D.halfPlane rg.r₀) :=
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hKO c
  have hsh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (z.1, xc z.1 + z.2))
      (Icc a b ×ˢ Ring3D.halfPlane (3 * rg.r₀ / 4)) :=
    (contDiffOn_fst.prodMk ((hxc.comp contDiffOn_fst fun _ ↦ And.left).add contDiffOn_snd)).mono
      (prod_mono Subset.rfl (subset_univ _))
  have hmaps : MapsTo (fun z : ℝ × R2 ↦ (z.1, xc z.1 + z.2))
      (Icc a b ×ˢ Ring3D.halfPlane (3 * rg.r₀ / 4))
      (Icc a b ×ˢ Ring3D.halfPlane rg.r₀) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hx1 : -(3 * rg.r₀ / 4) < z.2 1 := hz.2
    have hc1 : |xc z.1 1| ≤ rg.R₀ / 2 := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ 1).trans (hxcN z.1 hz.1)
    change -rg.r₀ < (xc z.1 + z.2) 1
    rw [PiLp.add_apply]
    have := neg_abs_le (xc z.1 1)
    linarith
  refine (hKOi.comp hsh hmaps).congr fun z _ ↦ ?_
  change Kop (fun y ↦ F z.1 (y - xc z.1)) (xc z.1 + z.2) c = Kop (Om z.1) (xc z.1 + z.2) c
  rfl

/-- A smooth cutoff equal to 1 on the ball of radius `r₁`, zero outside the ball of radius `r₂`,
with `C^k` norms bounded up to `kTop`. -/
private theorem time_rates_force_good_leakSelf_ring_s_pot_3_aux_chi (r₁ r₂ : ℝ) (h1 : 0 < r₁)
    (h12 : r₁ < r₂) (kTop : ℕ) :
    ∃ (χ : R2 → ℝ) (Cχ : ℝ), 0 ≤ Cχ ∧ ContDiff ℝ ∞ χ ∧ (∀ y ∈ Metric.ball (0 : R2) r₁, χ y = 1) ∧
      (∀ y, y ∉ Metric.ball (0 : R2) r₂ → χ y = 0) ∧ tsupport χ ⊆ Metric.closedBall (0 : R2) r₂ ∧
      ∀ k ≤ kTop, Analysis.cnorm k χ ≤ ENNReal.ofReal Cχ := by
  let χ : ContDiffBump (0 : R2) := ⟨r₁, r₂, h1, h12⟩
  have hs : ContDiff ℝ ∞ (χ : R2 → ℝ) := χ.contDiff
  have hc : HasCompactSupport (χ : R2 → ℝ) := χ.hasCompactSupport
  have hfin : ∀ k : ℕ, Analysis.cnorm k (χ : R2 → ℝ) ≠ ⊤ := fun k ↦
    (Analysis.cnorm_lt_top (hs.of_le (by exact_mod_cast le_top)) hc).ne
  refine ⟨χ, ∑ k ∈ Finset.range (kTop + 1), (Analysis.cnorm k (χ : R2 → ℝ)).toReal,
    Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg, hs, fun y hy ↦ ?_, fun y hy ↦ ?_, ?_, ?_⟩
  · exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  · refine χ.zero_of_le_dist ?_
    rw [dist_zero_right]
    exact not_lt.mp (by rwa [Metric.mem_ball, dist_zero_right] at hy)
  · rw [χ.tsupport_eq]
  · intro k hk
    rw [← ENNReal.ofReal_toReal (hfin k)]
    exact ENNReal.ofReal_le_ofReal
        (Finset.single_le_sum (f := fun k ↦ (Analysis.cnorm k (χ : R2 → ℝ)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- A cutoff supported in the closed ball of radius `r₂ < r₃` times a field jointly smooth on the
ball of radius `r₃` is jointly smooth on the plane. -/
private theorem time_rates_force_good_leakSelf_ring_s_pot_3_aux_cutSmooth {a b : ℝ} (F : ℝ → R2 → ℝ)
    {r₂ r₃ : ℝ} (h23 : r₂ < r₃)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ Metric.ball (0 : R2) r₃))
    (χ : R2 → ℝ) (hχs : ContDiff ℝ ∞ χ) (hχT : tsupport χ ⊆ Metric.closedBall (0 : R2) r₂) :
    Layer.EnvSmooth (Icc a b) (fun t y ↦ χ y * F t y) := by
  intro z hz
  obtain ⟨hz1, -⟩ := mem_prod.mp hz
  by_cases hy : ‖z.2‖ < r₃
  · have hin : Icc a b ×ˢ Metric.ball (0 : R2) r₃ ∈ 𝓝[Icc a b ×ˢ univ] z := by
      refine mem_nhdsWithin.mpr ⟨univ ×ˢ Metric.ball (0 : R2) r₃,
          isOpen_univ.prod Metric.isOpen_ball,
        mem_prod.mpr ⟨mem_univ _, by simpa using hy⟩, ?_⟩
      intro w hw
      exact mem_prod.mpr ⟨(mem_prod.mp hw.2).1, (mem_prod.mp hw.1).2⟩
    have h1 : ContDiffWithinAt ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2 * F z.1 z.2)
        (Icc a b ×ˢ Metric.ball (0 : R2) r₃) z :=
      ((hχs.comp contDiff_snd).contDiffWithinAt).mul (hF z (mem_prod.mpr ⟨hz1, by simpa using hy⟩))
    exact h1.mono_of_mem_nhdsWithin hin
  · have hy' : z.2 ∉ Metric.closedBall (0 : R2) r₂ := fun h ↦ hy (by
      rw [mem_closedBall_zero_iff] at h; linarith)
    have hev : (fun w : ℝ × R2 ↦ χ w.2 * F w.1 w.2) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      have hopen : IsOpen ((Metric.closedBall (0 : R2) r₂)ᶜ) :=
        Metric.isClosed_closedBall.isOpen_compl
      have hmem : {w : ℝ × R2 | w.2 ∈ (Metric.closedBall (0 : R2) r₂)ᶜ} ∈ 𝓝 z :=
        (hopen.preimage continuous_snd).mem_nhds hy'
      filter_upwards [hmem] with w hw
      have : χ w.2 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hw (hχT h)
      simp [this]
    exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hev.filter_mono nhdsWithin_le_nhds)
      (hev.self_of_nhds)

/-- Time rows on the ball of radius `r₃` become global time rows after the cutoff, with constant
`2 ^ k Cχ`. -/
private theorem time_rates_force_good_leakSelf_ring_s_pot_3_aux_bump {a b : ℝ} (hab : a < b)
    (F : ℝ → R2 → ℝ) {r₁ r₂ r₃ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂)
    (h23 : r₂ < r₃)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ Metric.ball (0 : R2) r₃))
    (χ : R2 → ℝ) (Cχ : ℝ) (hCχ : 0 ≤ Cχ) (hχs : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ y ∈ Metric.ball (0 : R2) r₁, χ y = 1)
    (hχ0 : ∀ y, y ∉ Metric.ball (0 : R2) r₂ → χ y = 0)
    (hχT : tsupport χ ⊆ Metric.closedBall (0 : R2) r₂)
    (kTop : ℕ) (hχb : ∀ k ≤ kTop, Analysis.cnorm k χ ≤ ENNReal.ofReal Cχ) :
    Layer.EnvSmooth (Icc a b) (fun t y ↦ χ y * F t y) ∧
      (∀ t, ∀ y ∈ Metric.ball (0 : R2) r₁, χ y * F t y = F t y) ∧
      (∀ t y, y ∉ Metric.ball (0 : R2) r₂ → χ y * F t y = 0) ∧
      ∀ (i : ℕ), ∀ t ∈ Icc a b, ∀ k ≤ kTop, ∀ (cval : ℝ), 0 ≤ cval →
        Analysis.cnormOn (Metric.ball (0 : R2) r₃) k (fun y ↦
          iteratedDerivWithin i (fun s ↦ F s y) (Icc a b) t) ≤
          ENNReal.ofReal cval →
        Analysis.cnorm k (fun y ↦ iteratedDerivWithin i (fun s ↦ χ y * F s y) (Icc a b) t) ≤
          ENNReal.ofReal (2 ^ k * Cχ * cval) := by
  have hG : Layer.EnvSmooth (Icc a b) (fun t y ↦ χ y * F t y) :=
    time_rates_force_good_leakSelf_ring_s_pot_3_aux_cutSmooth F h23 hF χ hχs hχT
  refine ⟨hG, fun t y hy ↦ by rw [hχ1 y hy, one_mul], fun t y hy ↦ by rw [hχ0 y hy, zero_mul], ?_⟩
  intro i t ht k hk cval hcval hrow
  let χ₂ : ContDiffBump (0 : R2) := ⟨(r₂ + r₃) / 2, (r₂ + 3 * r₃) / 4, by linarith, by linarith⟩
  have hχ₂T : tsupport (χ₂ : R2 → ℝ) ⊆ Metric.closedBall (0 : R2) ((r₂ + 3 * r₃) / 4) := by
    rw [χ₂.tsupport_eq]
  have hG2 : Layer.EnvSmooth (Icc a b) (fun t y ↦ χ₂ y * F t y) :=
    time_rates_force_good_leakSelf_ring_s_pot_3_aux_cutSmooth F
      (by show (r₂ + 3 * r₃) / 4 < r₃; linarith) hF χ₂ χ₂.contDiff hχ₂T
  have hslice : ∀ (ψ : R2 → ℝ) (y : R2),
      iteratedDerivWithin i (fun s ↦ ψ y * F s y) (Icc a b) t =
        ψ y * iteratedDerivWithin i (fun s ↦ F s y) (Icc a b) t :=
    fun ψ y ↦ iteratedDerivWithin_const_mul_field (c := ψ y) (f := fun s ↦ F s y)
  have hfun : (fun y ↦ iteratedDerivWithin i (fun s ↦ χ y * F s y) (Icc a b) t) =
      fun y ↦ χ y * iteratedDerivWithin i (fun s ↦ F s y) (Icc a b) t := funext (hslice χ)
  have hfun2 : (fun y ↦ iteratedDerivWithin i (fun s ↦ (χ₂ : R2 → ℝ) y * F s y) (Icc a b) t) =
      fun y ↦ (χ₂ : R2 → ℝ) y * iteratedDerivWithin i (fun s ↦ F s y) (Icc a b) t :=
        funext (hslice χ₂)
  have hG2s : ContDiff ℝ ∞ (fun y ↦
      iteratedDerivWithin i (fun s ↦ (χ₂ : R2 → ℝ) y * F s y) (Icc a b) t) :=
    Layer.timeRows_mul_fun_aux_xsmooth hab _ hG2 i t ht
  rw [hfun2] at hG2s
  have hVs : ContDiffOn ℝ ∞ (fun y ↦ iteratedDerivWithin i (fun s ↦ F s y) (Icc a b) t)
      (Metric.ball (0 : R2) ((r₂ + r₃) / 2)) :=
    hG2s.contDiffOn.congr fun y hy ↦ by
      show _ = (χ₂ : R2 → ℝ) y * _
      rw [χ₂.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  rw [hfun, Evolution.cnorm_eq_cnormOn_ball_of_vanish (ρ := r₂)
      (r₀ := (r₂ + r₃) / 2) (by linarith) (fun y hy ↦ by
    rw [hχ0 y (by rw [Metric.mem_ball, dist_zero_right]; linarith), zero_mul]) k]
  exact Evolution.cnormOn_mul_le Metric.isOpen_ball hχs.contDiffOn hVs hCχ hcval
    ((Analysis.cnormOn_mono_set (subset_univ _) k χ).trans
      ((Analysis.cnormOn_univ k χ).le.trans (hχb k hk)))
    ((Analysis.cnormOn_mono_set (Metric.ball_subset_ball (by linarith)) k _).trans hrow)

/-- A cutoff witness `Dt` for a field `Dc` smooth on the half-plane, whose global time rows are at
most `Cw` times those of `Dc` there. -/
theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_witness (rg : RingGeom)
    (Kmax : ℕ) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧
    ∀ {a b : ℝ}, a < b → ∀ Dc : ℝ → R2 → ℝ,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Dc z.1 z.2) (Icc a b ×ˢ Ring3D.halfPlane (3 * rg.r₀ / 4)) →
      ∃ Dt : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc a b) Dt ∧
      (∀ s ∈ Icc a b, ∀ x : R2, ‖x‖ ≤ 2 * rg.R₀ → Dt s x = Dc s x) ∧
        ∀ (n k : ℕ), k ≤ Kmax → ∀ t ∈ Icc a b, ∀ (Bv : ℝ), 0 ≤ Bv →
          Analysis.cnormOn (Ring3D.halfPlane (3 * rg.r₀ / 4)) k (fun x ↦
            iteratedDerivWithin n (fun s ↦ Dc s x) (Icc a b) t) ≤
            ENNReal.ofReal Bv →
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ Dt s x) (Icc a b) t) ≤
            ENNReal.ofReal (Cw * Bv) := by
  have hR := rg.R₀_pos
  have hRr := rg.R₀_le
  obtain ⟨χ, Cχ, hCχ, hχs, hχ1, hχ0, hχT, hχb⟩ :=
    time_rates_force_good_leakSelf_ring_s_pot_3_aux_chi (9 * rg.R₀ / 4) (5 * rg.R₀ / 2)
      (by positivity) (by linarith) Kmax
  refine ⟨2 ^ Kmax * Cχ, by positivity, ?_⟩
  intro a b hab Dc hDc
  have hsub : Metric.ball (0 : R2) (3 * rg.r₀ / 4) ⊆ Ring3D.halfPlane (3 * rg.r₀ / 4) := by
    intro y hy
    have h1 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at this
    have h2 : ‖y‖ < 3 * rg.r₀ / 4 := by rwa [Metric.mem_ball, dist_zero_right] at hy
    have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
    change -(3 * rg.r₀ / 4) < y 1
    exact h3
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Dc z.1 z.2)
      (Icc a b ×ˢ Metric.ball (0 : R2) (3 * rg.r₀ / 4)) :=
    hDc.mono (prod_mono le_rfl hsub)
  have h23 : 5 * rg.R₀ / 2 < 3 * rg.r₀ / 4 := by linarith
  obtain ⟨hS, h1, -, hrows⟩ :=
    time_rates_force_good_leakSelf_ring_s_pot_3_aux_bump hab Dc (by positivity) (by linarith) h23 hF
    χ Cχ hCχ hχs hχ1 hχ0 hχT Kmax hχb
  refine ⟨fun s x ↦ χ x * Dc s x, hS, fun s _ x hx ↦
      h1 s x (by rw [Metric.mem_ball, dist_zero_right]; linarith), ?_⟩
  intro n k hk t ht Bv hBv hB
  have h := hrows n t ht k hk Bv hBv ((Analysis.cnormOn_mono_set hsub k _).trans hB)
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have : (2 : ℝ) ^ k ≤ 2 ^ Kmax := pow_le_pow_right₀ (by norm_num) hk
  calc 2 ^ k * Cχ * Bv ≤ 2 ^ Kmax * Cχ * Bv := by gcongr
    _ = _ := by ring

/-- A sum of products whose first factors are supported in the ball of radius `r` is supported
there. -/
private theorem time_rates_force_good_leakSelf_ring_s_pot_3_aux_tsupp_sum2 (S : Finset ℕ)
    (f w : ℕ → Fin 2 → R2 → ℝ)
    {r : ℝ} (h : ∀ l ∈ S, ∀ q : Fin 2, tsupport (f l q) ⊆ Metric.ball (0 : R2) r) :
    tsupport (fun y ↦ ∑ l ∈ S, ∑ q : Fin 2, f l q y * w l q y) ⊆ Metric.ball (0 : R2) r := by
  have hcl : IsClosed (⋃ l ∈ S, ⋃ q : Fin 2, tsupport (f l q)) :=
    Set.Finite.isClosed_biUnion S.finite_toSet fun l _ ↦ isClosed_iUnion_of_finite fun q ↦
      isClosed_tsupport _
  have hsub : tsupport (fun y ↦ ∑ l ∈ S, ∑ q : Fin 2, f l q y * w l q y) ⊆ ⋃ l ∈ S, ⋃ q : Fin 2,
      tsupport (f l q) := by
    refine closure_minimal (fun y hy ↦ ?_) hcl
    by_contra hy'
    apply hy
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have : f l q y = 0 := image_eq_zero_of_notMem_tsupport fun hh ↦
      hy' (Set.mem_biUnion hl (Set.mem_iUnion.mpr ⟨q, hh⟩))
    rw [this, zero_mul]
  intro y hy
  obtain ⟨l, hl, hy⟩ := Set.mem_iUnion₂.mp (hsub hy)
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hy
  exact h l hl q hq

/-- The realized swirl and vorticity of a presentation with jointly smooth envelopes supported in
the ball of radius `ℓ'` are jointly smooth and supported there. -/
theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_realSmooth {a b : ℝ}
    (X : ℝ → R2 → ℝ)
    (hX : Layer.EnvSmooth (Icc a b) X) (N : ℝ) (H : Layer.Pres2) (ℓ' : ℝ)
    (hsm : ∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc a b) (H.om.g l q) ∧
      Layer.EnvSmooth (Icc a b) (H.th.g l q))
    (hsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc a b,
      tsupport (H.th.g l q t) ⊆ Metric.ball (0 : R2) ℓ' ∧ tsupport (H.om.g l q t) ⊆
        Metric.ball (0 : R2) ℓ') :
    Layer.EnvSmooth (Icc a b) (fun s y ↦ Layer.Pres2.realOm X N H s y) ∧
    Layer.EnvSmooth (Icc a b) (fun s y ↦ Layer.Pres2.realTh X N H s y) ∧
    (∀ s ∈ Icc a b, tsupport (fun y ↦ Layer.Pres2.realOm X N H s y) ⊆ Metric.ball (0 : R2) ℓ') ∧
    (∀ s ∈ Icc a b, tsupport (fun y ↦ Layer.Pres2.realTh X N H s y) ⊆ Metric.ball (0 : R2) ℓ') := by
  obtain ⟨⟨hO, hT⟩, -⟩ := Layer.time_rates_force_good_leak_aux_real_smooth X hX N H fun l q ↦
      ⟨(hsm l q).2, (hsm l q).1⟩
  refine ⟨hO, hT, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact time_rates_force_good_leakSelf_ring_s_pot_3_aux_tsupp_sum2 (Finset.range (H.om.L + 1))
      (fun l q y ↦ H.om.g l q s y) (fun l q y ↦
        Real.cos (Layer.Pres2.phase X N l q s y)) fun l _ q ↦
        (hsupp l q s hs).2
  · exact time_rates_force_good_leakSelf_ring_s_pot_3_aux_tsupp_sum2 (Finset.range (H.th.L + 1))
      (fun l q y ↦ H.th.g l q s y) (fun l q y ↦
        Real.sin (Layer.Pres2.phase X N l q s y)) fun l _ q ↦
        (hsupp l q s hs).1

end Layer
end Ring
end EulerBlowup
