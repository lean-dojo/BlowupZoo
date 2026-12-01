/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb

public import EulerBlowup.SolutionConstruction.LayerRows.NodeVel.Constants
public import EulerBlowup.Layer.TimeRates.ShearDecomp
public import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness

/-!
# Time rows of the weighted node velocity

The weighted node velocity `cwt m • uL m` of a layer has time rows before and after the layer time
`t m` (`timeReg_layer_nodeVel_ring`). `timeReg_layer_nodeVel_ring_aux_assemble` joins the rows
before and after `t_m`, `timeReg_layer_nodeVel_ring_aux_rowClosure` extends a row bound on
`[t₁, tm)` to `tm`, and `timeReg_layer_nodeVel_ring_aux_letters` compares the scales `N^(-2+2β) P`,
`Snd`, `SndGrow` and `Rnd`.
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
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- Arithmetic of the growing node velocity size. -/
private theorem timeReg_layer_nodeVel_ring_aux_numG_real (N β G Rnd κ C SA Kn Cδ A4 : ℝ) (n : ℕ)
    (hN : Real.exp 1 ≤ N) (hβ : 0 < β) (hG : 1 ≤ G) (hRnd : 1 ≤ Rnd) (hκ : 0 < κ)
    (habs : C * Real.log N ^ C ≤ N ^ (β / 16)) (hSA0 : 0 ≤ SA) (hSA : SA ≤ N ^ (β / 8))
    (hKn : 1 ≤ Kn) (hCδ : 1 ≤ Cδ) (hA4 : 1 ≤ A4) :
    2 * (C * Real.log N ^ C * (N * Real.sqrt (κ / A4) * (32 * N ^ (-1 + β))) * N ^ (-2 + β) +
        C * Real.log N ^ C * (SA * (N * Real.sqrt (κ / A4) * (64 * N ^ (-1 + β))) +
          SA * (N * Real.sqrt (κ / A4) * (64 * N ^ (-1 + β)))) *
          (Real.sqrt 2 / N) * (Kn * (N ^ (-1 + 23 / 16 * β) * G ^ 2)) +
        (C * Real.log N ^ C) * (2 * Cδ) ^ (5 * n + 21) *
          (Kn * (Rnd * N ^ (-2 + 11 / 4 * β) * G ^ 2) * N ^ (-(13 / 8 * β))) *
            (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) ≤
      (64 * Real.sqrt κ + 256 * Real.sqrt 2 * Kn * Real.sqrt κ +
        2 * (2 * Cδ) ^ (5 * n + 21) * Kn * Real.sqrt κ) *
        ((N ^ (-2 + 2 * β) * G ^ 2) * (Rnd * N ^ (3 / 4 * β))) := by
  have hN1 : (1 : ℝ) < N := lt_of_lt_of_le (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN
  have hN0 : 0 < N := by linarith
  have hN1' : (1 : ℝ) ≤ N := hN1.le
  have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hp : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  have hmono : ∀ a b : ℝ, a ≤ b → N ^ a ≤ N ^ b :=
    fun a b hab ↦ Real.rpow_le_rpow_of_exponent_le hN1' hab
  have hadd : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have hA40 : 0 < A4 := by linarith
  have hνθ : N * Real.sqrt (κ / A4) * N ^ (-1 + β) ≤ Real.sqrt κ * N ^ β := by
    have h1 : Real.sqrt (κ / A4) ≤ Real.sqrt κ :=
      Real.sqrt_le_sqrt (by rw [div_le_iff₀ hA40]; nlinarith [hκ.le])
    have h2 : N * N ^ (-1 + β) = N ^ β := by rw [mul_comm, ← Real.rpow_add_one hN0.ne']; ring_nf
    calc N * Real.sqrt (κ / A4) * N ^ (-1 + β) = Real.sqrt (κ / A4) * (N * N ^ (-1 + β)) := by ring
      _ ≤ Real.sqrt κ * (N * N ^ (-1 + β)) :=
        mul_le_mul_of_nonneg_right h1 (by have := hp (-1 + β); positivity)
      _ = Real.sqrt κ * N ^ β := by rw [h2]
  have hνθ0 : 0 ≤ N * Real.sqrt (κ / A4) * N ^ (-1 + β) := by have := hp (-1 + β); positivity
  set Tg : ℝ := (N ^ (-2 + 2 * β) * G ^ 2) * (Rnd * N ^ (3 / 4 * β)) with hTg
  have hTgeq : Tg = Rnd * G ^ 2 * N ^ (-2 + 11 / 4 * β) := by grind
  have hG2 : 1 ≤ G ^ 2 := one_le_pow₀ hG
  have hTglo : N ^ (-2 + 11 / 4 * β) ≤ Tg := by
    rw [hTgeq]
    have h0 : 0 ≤ N ^ (-2 + 11 / 4 * β) := (hp _).le
    calc N ^ (-2 + 11 / 4 * β) = 1 * 1 * N ^ (-2 + 11 / 4 * β) := by ring
      _ ≤ Rnd * G ^ 2 * N ^ (-2 + 11 / 4 * β) := by
          apply mul_le_mul_of_nonneg_right _ h0
          exact mul_le_mul hRnd hG2 zero_le_one (by linarith)
  have hTg0 : 0 < Tg := lt_of_lt_of_le (hp _) hTglo
  have hG1 :
      2 * (C * Real.log N ^ C * (N * Real.sqrt (κ / A4) * (32 * N ^ (-1 + β))) * N ^ (-2 + β)) ≤
      64 * Real.sqrt κ * Tg := by
    have e1 : C * Real.log N ^ C * (N * Real.sqrt (κ / A4) * (32 * N ^ (-1 + β))) * N ^ (-2 + β)
        = 32 * ((C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) * N ^
          (-2 + β) := by ring
    have e2 : (C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) ≤
        N ^ (β / 16) * (Real.sqrt κ * N ^ β) :=
      mul_le_mul habs hνθ hνθ0 (hp _).le
    have e3 : N ^ (β / 16) * (Real.sqrt κ * N ^ β) * N ^ (-2 + β) =
        Real.sqrt κ * N ^ (-2 + 33 / 16 * β) := by
      grind
    have e4 : N ^ (-2 + 33 / 16 * β) ≤ N ^ (-2 + 11 / 4 * β) := hmono _ _ (by linarith)
    have e5 : ((C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) * N ^ (-2 + β) ≤
        Real.sqrt κ * Tg := by
      calc _ ≤ N ^ (β / 16) * (Real.sqrt κ * N ^ β) * N ^
            (-2 + β) := mul_le_mul_of_nonneg_right e2 (hp _).le
        _ = Real.sqrt κ * N ^ (-2 + 33 / 16 * β) := e3
        _ ≤ Real.sqrt κ * Tg := mul_le_mul_of_nonneg_left (e4.trans hTglo) hsκ.le
    rw [e1]; nlinarith [e5, hsκ.le, hTg0.le]
  have hG2' :
      2 * (C * Real.log N ^ C * (SA * (N * Real.sqrt (κ / A4) * (64 * N ^ (-1 + β))) +
        SA * (N * Real.sqrt (κ / A4) * (64 * N ^ (-1 + β)))) *
        (Real.sqrt 2 / N) * (Kn * (N ^ (-1 + 23 / 16 * β) * G ^ 2))) ≤
          256 * Real.sqrt 2 * Kn * Real.sqrt κ * Tg := by
    have hinv : Real.sqrt 2 / N = Real.sqrt 2 * N ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    have e1 :
        2 * (C * Real.log N ^ C * (SA * (N * Real.sqrt (κ / A4) * (64 * N ^ (-1 + β))) +
          SA * (N * Real.sqrt (κ / A4) * (64 * N ^ (-1 + β)))) *
        (Real.sqrt 2 / N) * (Kn * (N ^ (-1 + 23 / 16 * β) * G ^ 2)))
        = 256 * Real.sqrt 2 * Kn *
          (((C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) * SA *
            (N ^ (-1 : ℝ) * N ^ (-1 + 23 / 16 * β))) * G ^ 2 := by
      grind
    rw [e1, hadd, show (-1 : ℝ) + (-1 + 23 / 16 * β) = -2 + 23 / 16 * β by ring]
    have e2 : (C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) ≤
        N ^ (β / 16) * (Real.sqrt κ * N ^ β) :=
      mul_le_mul habs hνθ hνθ0 (hp _).le
    have e3 : ((C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) * SA * N ^
        (-2 + 23 / 16 * β) ≤
        (N ^ (β / 16) * (Real.sqrt κ * N ^ β)) * N ^ (β / 8) * N ^ (-2 + 23 / 16 * β) := by
      have := mul_le_mul e2 hSA hSA0 (by have := hp (β/16); have := hp β; positivity)
      exact mul_le_mul_of_nonneg_right this (hp _).le
    have e4 : (N ^ (β / 16) * (Real.sqrt κ * N ^ β)) * N ^ (β / 8) * N ^ (-2 + 23 / 16 * β) =
        Real.sqrt κ * N ^ (-2 + 21 / 8 * β) := by
      have : N ^ (β / 16) * N ^ β * N ^ (β / 8) * N ^ (-2 + 23 / 16 * β) =
          N ^ (-2 + 21 / 8 * β) := by rw [hadd, hadd, hadd]; ring_nf
      calc _ = Real.sqrt κ * (N ^ (β / 16) * N ^ β * N ^ (β / 8) *
            N ^ (-2 + 23 / 16 * β)) := by ring
        _ = _ := by rw [this]
    have e5 : ((C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) * SA * N ^
        (-2 + 23 / 16 * β) * G ^ 2 ≤ Real.sqrt κ * Tg := by
      rw [hTgeq]
      have a := mul_le_mul_of_nonneg_right (e3.trans e4.le) (show 0 ≤ G ^ 2 by positivity)
      have e45 : N ^ (-2 + 21 / 8 * β) ≤ N ^ (-2 + 11 / 4 * β) := hmono _ _ (by linarith)
      calc _ ≤ Real.sqrt κ * N ^ (-2 + 21 / 8 * β) * G ^ 2 := a
        _ ≤ Real.sqrt κ * N ^ (-2 + 11 / 4 * β) * G ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e45 hsκ.le) (by positivity)
        _ = Real.sqrt κ * (1 * G ^ 2 * N ^ (-2 + 11 / 4 * β)) := by ring
        _ ≤ Real.sqrt κ * (Rnd * G ^ 2 * N ^ (-2 + 11 / 4 * β)) := by
            apply mul_le_mul_of_nonneg_left _ hsκ.le
            exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hRnd (by positivity)) (hp _).le
    have h0 : 0 ≤ 256 * Real.sqrt 2 * Kn := by positivity
    calc 256 * Real.sqrt 2 * Kn *
          (((C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) * SA *
            N ^ (-2 + 23 / 16 * β)) * G ^ 2
        = 256 * Real.sqrt 2 * Kn *
          ((((C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) * SA *
            N ^ (-2 + 23 / 16 * β)) * G ^ 2) := by ring
      _ ≤ 256 * Real.sqrt 2 * Kn * (Real.sqrt κ * Tg) := mul_le_mul_of_nonneg_left e5 h0
      _ = _ := by ring
  have hG3 : 2 * ((C * Real.log N ^ C) * (2 * Cδ) ^ (5 * n + 21) *
        (Kn * (Rnd * N ^ (-2 + 11 / 4 * β) * G ^ 2) * N ^ (-(13 / 8 * β))) *
          (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) ≤
      2 * (2 * Cδ) ^ (5 * n + 21) * Kn * Real.sqrt κ * Tg := by
    have e2 : (C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β)) ≤
        N ^ (β / 16) * (Real.sqrt κ * N ^ β) :=
      mul_le_mul habs hνθ hνθ0 (hp _).le
    have e3 : ((C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) *
        (N ^ (-2 + 11 / 4 * β) * N ^ (-(13 / 8 * β))) ≤
        (N ^ (β / 16) * (Real.sqrt κ * N ^ β)) * (N ^ (-2 + 11 / 4 * β) * N ^ (-(13 / 8 * β))) :=
      mul_le_mul_of_nonneg_right e2
        (by have := hp (-2 + 11/4*β); have := hp (-(13/8*β)); positivity)
    have e4 : (N ^ (β / 16) * (Real.sqrt κ * N ^ β)) *
        (N ^ (-2 + 11 / 4 * β) * N ^ (-(13 / 8 * β))) = Real.sqrt κ * N ^ (-2 + 35 / 16 * β) := by
      have : N ^ (β / 16) * N ^ β * (N ^ (-2 + 11 / 4 * β) * N ^ (-(13 / 8 * β))) =
          N ^ (-2 + 35 / 16 * β) := by rw [hadd, hadd, hadd]; ring_nf
      calc _ =
            Real.sqrt κ * (N ^ (β / 16) * N ^ β *
              (N ^ (-2 + 11 / 4 * β) * N ^ (-(13 / 8 * β)))) := by ring
        _ = _ := by rw [this]
    have e5 : N ^ (-2 + 35 / 16 * β) ≤ N ^ (-2 + 11 / 4 * β) := hmono _ _ (by linarith)
    have e6 : ((C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) *
        (N ^ (-2 + 11 / 4 * β) * N ^ (-(13 / 8 * β))) * (Rnd * G ^ 2)
        ≤ Real.sqrt κ * Tg := by
      rw [hTgeq]
      have a := mul_le_mul_of_nonneg_right (e3.trans e4.le) (show 0 ≤ Rnd * G ^ 2 by positivity)
      calc _ ≤ Real.sqrt κ * N ^ (-2 + 35 / 16 * β) * (Rnd * G ^ 2) := a
        _ ≤ Real.sqrt κ * N ^ (-2 + 11 / 4 * β) * (Rnd * G ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e5 hsκ.le) (by positivity)
        _ = _ := by ring
    calc 2 * ((C * Real.log N ^ C) * (2 * Cδ) ^ (5 * n + 21) *
          (Kn * (Rnd * N ^ (-2 + 11 / 4 * β) * G ^ 2) * N ^ (-(13 / 8 * β))) *
            (N * Real.sqrt (κ / A4) * N ^ (-1 + β)))
        = 2 * (2 * Cδ) ^ (5 * n + 21) * Kn *
            (((C * Real.log N ^ C) * (N * Real.sqrt (κ / A4) * N ^ (-1 + β))) *
              (N ^ (-2 + 11 / 4 * β) * N ^ (-(13 / 8 * β))) * (Rnd * G ^ 2)) := by ring
      _ ≤ 2 * (2 * Cδ) ^ (5 * n + 21) * Kn * (Real.sqrt κ * Tg) :=
        mul_le_mul_of_nonneg_left e6 (by positivity)
      _ = _ := by ring
  have e : (64 * Real.sqrt κ + 256 * Real.sqrt 2 * Kn * Real.sqrt κ +
      2 * (2 * Cδ) ^ (5 * n + 21) * Kn * Real.sqrt κ) * Tg =
      64 * Real.sqrt κ * Tg + 256 * Real.sqrt 2 * Kn * Real.sqrt κ * Tg +
        2 * (2 * Cδ) ^ (5 * n + 21) * Kn * Real.sqrt κ * Tg := by ring
  rw [e]
  linarith [hG1, hG2', hG3]

/-- A row bound on `[t₁, tm)` extends to `tm` for a function smooth there. -/
private theorem timeReg_layer_nodeVel_ring_aux_rowClosure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F)
    (a₀ t₁ tm B : ℝ) (a : ℕ) (h01 : a₀ ≤ t₁) (h : t₁ < tm)
    (hf : ∀ s ∈ Icc t₁ tm, ContDiffAt ℝ ∞ f s)
    (hrow : ∀ s ∈ Ico t₁ tm, ‖iteratedDerivWithin a f (Ici a₀) s‖ ≤ B) :
    ‖iteratedDerivWithin a f (Ici a₀) tm‖ ≤ B := by
  set g : ℝ → F := iteratedDerivWithin a f (Icc t₁ tm)
  have hfOn : ContDiffOn ℝ ∞ f (Icc t₁ tm) := fun s hs ↦ (hf s hs).contDiffWithinAt
  have hgc : ContinuousOn g (Icc t₁ tm) :=
    hfOn.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc h)
  have heq : ∀ s ∈ Icc t₁ tm, g s = iteratedDerivWithin a f (Ici a₀) s := fun s hs ↦
    timeReg_layer_nodeVel_ring_aux_IciIcc' h01 h f s hs (hf s hs) a
  have htm : tm ∈ Icc t₁ tm := ⟨h.le, le_rfl⟩
  rw [← heq tm htm]
  have hcont : Filter.Tendsto (fun s ↦ ‖g s‖) (nhdsWithin tm (Ico t₁ tm)) (nhds ‖g tm‖) :=
    ((hgc tm htm).norm.tendsto).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
  have hev : ∀ᶠ s in nhdsWithin tm (Ico t₁ tm), ‖g s‖ ≤ B :=
    eventually_nhdsWithin_of_forall fun s hs ↦ by
      rw [heq s (Ico_subset_Icc_self hs)]; exact hrow s hs
  have : (nhdsWithin tm (Ico t₁ tm)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h.ne]; exact htm
  exact le_of_tendsto hcont hev

/-- Assembly of the node velocity rows before and after `t_m`. -/
private theorem timeReg_layer_nodeVel_ring_aux_assemble (c : ℝ → ℝ) (u : ℝ → R2)
    (tIn t₁ t₁' tm Tst Cw Bv BvG LvP LvG : ℝ) (n : ℕ)
    (h0 : 0 ≤ tIn) (ht₁ : tIn < t₁) (ht₁' : t₁ ≤ t₁') (htm : t₁' < tm) (hT : tm < Tst)
    (hCw : 0 ≤ Cw) (hBv : 0 ≤ Bv) (hBvG : 0 ≤ BvG) (hLvP : 0 ≤ LvP) (hLvG : 0 ≤ LvG)
    (hvan : ∀ t ∈ Ico 0 Tst, t < t₁' →
      ∀ j ≤ n, iteratedDerivWithin j (fun s ↦ c s • u s) (Ici 0) t = 0)
    (hcs : ∀ s ∈ Ioo 0 Tst, ContDiffAt ℝ ∞ c s) (hus : ∀ s ∈ Ioo tIn Tst, ContDiffAt ℝ ∞ u s)
    (hcr : ∀ j ≤ n, ∀ s ∈ Ioo tIn Tst, |iteratedDerivWithin j c (Ici 0) s| ≤ Cw ^ j)
    (hP : ∀ t ∈ Ico tm Tst, ∃ τ', t < τ' ∧ τ' < Tst ∧ ∀ j ≤ n, ∀ s ∈ Icc tm τ',
      ‖iteratedDerivWithin j u (Icc tm τ') s‖ ≤ Bv ^ j * LvP)
    (hG : ∀ j ≤ n, ∀ s ∈ Icc t₁ tm, ‖iteratedDerivWithin j u (Icc t₁ tm) s‖ ≤ BvG ^ j * LvG) :
    ∀ j ≤ n, ∀ t ∈ Ico 0 Tst, tIn < t →
      (tm ≤ t → ‖iteratedDerivWithin j (fun s ↦ c s • u s) (Ici 0) t‖ ≤ (2 * (Cw + Bv)) ^ j * LvP) ∧
      (t < tm → ‖iteratedDerivWithin j (fun s ↦ c s • u s) (Ici 0) t‖ ≤
        (2 * (Cw + BvG)) ^ j * LvG) := by
  intro j hj t ht _
  have htm0 : 0 ≤ tm := by linarith
  have ht₁0 : 0 ≤ t₁ := by linarith
  refine ⟨fun hmt ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨τ', h1, h2, hrows⟩ := hP t ⟨hmt, ht.2⟩
    have hw : tm < τ' := lt_of_le_of_lt hmt h1
    have hwin : ∀ s ∈ Icc tm τ', s ∈ Ioo tIn Tst :=
      fun s hs ↦ ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 h2⟩
    have h := timeReg_layer_nodeVel_ring_aux_glueWin c u tm τ' Cw Bv LvP n htm0 hw hCw hBv hLvP
      (fun s hs ↦ hcs s ⟨by linarith [(hwin s hs).1], (hwin s hs).2⟩) (fun s hs ↦ hus s (hwin s hs))
      (fun i hi s hs ↦ hcr i hi s (hwin s hs)) hrows j hj t ⟨hmt, h1.le⟩
    rw [mul_pow]; exact h
  · by_cases hz : t < t₁'
    · rw [hvan t ht hz j hj, norm_zero]; positivity
    · push Not at hz
      have hw : t₁ < tm := by linarith
      have hwin : ∀ s ∈ Icc t₁ tm, s ∈ Ioo tIn Tst :=
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h := timeReg_layer_nodeVel_ring_aux_glueWin c u t₁ tm Cw BvG LvG n ht₁0 hw hCw hBvG hLvG
        (fun s hs ↦ hcs s ⟨by linarith [(hwin s hs).1], (hwin s hs).2⟩)
          (fun s hs ↦ hus s (hwin s hs))
        (fun i hi s hs ↦ hcr i hi s (hwin s hs)) hG j hj t ⟨by linarith, hlt.le⟩
      rw [mul_pow]; exact h

/-- The letters of the node velocity rows: comparisons between `N^(-2+2β) P`, `Snd`, `SndGrow`,
`Rnd` and `RndGrow`. -/
private theorem timeReg_layer_nodeVel_ring_aux_letters {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    (NStar Cr Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n m : ℕ) (hm : 1 ≤ m) (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hG1 : 1 ≤ T.gaugeL Cg m) (hN1 : 1 ≤ T.pl.N m) :
    0 ≤ Snd Cg T n m ∧ 0 ≤ SndN T m ∧ 0 ≤ SndGrow Cg T n m ∧ 0 ≤ SndNGrow Cg T m ∧
      T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤ Kn * Snd Cg T n m ∧
      T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤ Kn * SndGrow Cg T n m ∧
      1 ≤ RndGrow Cg T n m ∧ Rnd Cg T n m ≤ RndGrow Cg T n m := by
  have henv := timeReg_layer_nodeVel_ring_aux_one_le_envU NStar Cr Cg T hT hCg n m hm
  have hRnd := one_le_Rnd NStar Cr Cg T hT hCg n m hm
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hσ : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hN0 : 0 < T.pl.N m := by linarith
  have hG0 : 0 ≤ T.gaugeL Cg m := by linarith
  have hp : ∀ a b : ℝ, a ≤ b → T.pl.N m ^ a ≤ T.pl.N m ^ b :=
    fun a b hab ↦ Real.rpow_le_rpow_of_exponent_le hN1 hab
  have hp0 : ∀ a : ℝ, 0 ≤ T.pl.N m ^ a := fun a ↦ Real.rpow_nonneg hN0.le a
  have hp1 : ∀ a : ℝ, 0 ≤ a → 1 ≤ T.pl.N m ^ a := fun a ha ↦ Real.one_le_rpow hN1 ha
  have hρ0 := hp0 (-2 + 2 * (T.pl.P m).β)
  have hGG : T.gaugeL Cg m ≤ T.gaugeL Cg m ^ 2 := by nlinarith
  have hR0 : 0 ≤ Rnd Cg T n m := by linarith
  have hRG1 : 1 ≤ RndGrow Cg T n m := by
    unfold RndGrow; exact one_le_mul_of_one_le_of_one_le hRnd (hp1 _ (by positivity))
  have hRG : Rnd Cg T n m ≤ RndGrow Cg T n m := by
    unfold RndGrow; exact le_mul_of_one_le_right hR0 (hp1 _ (by positivity))
  have hSnd0 : 0 ≤ Snd Cg T n m := by
    unfold Snd
    have := hp0 (-2 + 7 / 4 * (T.pl.P m).β); have : 0 ≤ envU Cg T n m := by linarith
    positivity
  refine ⟨hSnd0, by unfold SndN; exact mul_nonneg (pow_nonneg hσ 2) (hp0 _),
    by unfold SndGrow; exact mul_nonneg (mul_nonneg hR0 (hp0 _)) (pow_nonneg hG0 2),
    by unfold SndNGrow; exact mul_nonneg (hp0 _) (pow_nonneg hG0 2), ?_, ?_, hRG1, hRG⟩
  · unfold Snd
    have h0 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m := mul_nonneg hρ0 hG0
    have h1 : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
        envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m := by
      nlinarith
    have h2 : 0 ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m :=
      mul_nonneg (mul_nonneg hσ (hp0 _)) hG0
    have h3 : envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ≤
        Kn * (envU Cg T n m * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m +
          T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m) :=
      le_mul_of_one_le_left (by linarith [h1, h0]) hKn
    linarith
  · unfold SndGrow
    have e1 : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) ≤ T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) :=
      hp _ _ (by linarith)
    have h0 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m := mul_nonneg hρ0 hG0
    have h1 : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
        Rnd Cg T n m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 := by
      calc T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
            T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 :=
            mul_le_mul e1 hGG hG0 (hp0 _)
        _ = 1 * (T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) := (one_mul _).symm
        _ ≤ Rnd Cg T n m * (T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) :=
            mul_le_mul_of_nonneg_right hRnd (mul_nonneg (hp0 _) (pow_nonneg hG0 2))
        _ = _ := by ring
    have h2 : 0 ≤ Rnd Cg T n m * T.pl.N m ^ (-2 + 11 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 :=
      le_trans h0 h1
    exact h1.trans (le_mul_of_one_le_left h2 hKn)

/-- A vector `N • v` with `N > 0` and `2^(-1/2) ≤ ‖v‖` has `‖N • v‖⁻¹ ≤ √2 / N`. -/
private theorem inv_norm_smul_le_sqrt_two_div {N : ℝ} (hN : 0 < N) {v : R2}
    (hv : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖v‖) : ‖N • v‖⁻¹ ≤ Real.sqrt 2 / N := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hsq : Real.sqrt 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN,
    inv_le_comm₀ (mul_pos hN (h2.trans_le hv)) (div_pos (Real.sqrt_pos.2 (by norm_num)) hN)]
  have : (Real.sqrt 2 / N)⁻¹ = N * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [inv_div]; field_simp; linarith [hsq]
  rw [this]
  exact mul_le_mul_of_nonneg_left hv hN.le

set_option maxHeartbeats 1000000 in
-- 247314 heartbeats: 49 `linarith`, 29 `positivity`, 28 `omega`; 805-line proof, 82-line statement
/-- Time rows of the weighted node velocity `cwt m uL m` of each layer, before and after `t_m`. -/
theorem timeReg_layer_nodeVel_ring (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (n : ℕ)
    (hthr : ∀ m, 1 ≤ m → NthrDispValRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (max (Cg (T.pl.P m).β) 0) (le_max_right _ _) (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ (T.pl.P m).N)
    (hthrA : ∀ m, 1 ≤ m → n ≤ (T.pl.P m).m0 →
      NthrSiteAmpsRing g Pr (T.pl.P m).β (Cr (T.pl.P m).β) (T.pl.P m).β_pos n ≤ (T.pl.P m).N)
    (hramp85 : ∀ m, 1 ≤ m → T.pl.slow (m - 1) (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) ≤ 8 / 5)
    (hnode : ∀ j' ≤ n + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C) :
    ∀ (Kn : ℝ), 1 ≤ Kn → ∀ (Cδ : ℝ), 1 ≤ Cδ → ∀ (KS : ℝ), 1 ≤ KS → ∀ (KΩ : ℝ), 0 ≤ KΩ →
    ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ (m : ℕ), 1 ≤ m → n ≤ (T.pl.P m).m0 →
      Kn * Snd Cg T n m ≤ Cδ * (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) *
        (T.pl.P m).gauge (Cg (T.pl.P m).β)) →
      Kn * SndGrow Cg T n m ≤ Cδ *
        (T.pl.N m ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) * (T.pl.P m).gauge (Cg (T.pl.P m).β)) →
      Kn * Snd Cg T n m ≤ KS → Kn * SndGrow Cg T n m ≤ KS →
      T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤ min (1 / 8) (g.R₀ / 16) →
      (∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 → ∀ t ∈ Ico 0 T.pl.Tstar,
        T.pl.tIn m ≤ t →
          (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
            (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
          (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
            (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1))) →
      (∀ a ≤ n + 1, ∀ k₁, 1 ≤ k₁ → m ≤ k₁ → ∀ s ∈ Ico (T.pl.t k₁) (T.pl.t (k₁ + 1)),
        s < T.pl.Tstar →
          |iteratedDerivWithin a (T.pl.Omega m) (Ici 0) s| ≤
              KΩ * T.pl.sigmaFlat m * T.pl.Ufan m k₁ a) →
      ∀ (L : ℝ), (SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
              ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
              T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
              (Cr (T.pl.P m).β) → Layer.AmpBound (T.pl.P m) R →
              Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
              Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L) →
      ∀ (bbar bbar' : ℝ), 0 ≤ bbar → 0 ≤ bbar' →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
              ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
              T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
              Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ n, ∀ s ∈ Icc (T.pl.t m) t',
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) t') s‖ ≤
              bbar * L ^ a) →
        (∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
              ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
              T.IsKinOnRing m t' R →
          Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
              Layer.AmpBound (T.pl.P m) R →
          Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
          ∀ a ≤ n, ∀ s ∈ Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m),
            ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
              (Icc (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) (T.pl.t m)) s‖ ≤ bbar' * L ^ a) →
        (n ≤ (T.pl.P m).m0 + 1 → ∀ j', j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
              ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
            (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
              (Ici (T.pl.tIn m)) t| ≤
              (Kn * SndN T m) *
                (Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m)) ^ j') ∧
            (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
              (Ici (T.pl.tIn m)) t| ≤
              (Kn * SndNGrow Cg T m) * (Kn *
                (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m)) ^ j')) →
        ∃ Ls Ls' Lv Lv' : ℝ, 1 ≤ Ls ∧ 1 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
          Ls ≤ Kv * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) +
              Rnd Cg T n m + T.pl.varpiS (m - 1)) ∧
          Ls' ≤ Kv * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) +
              RndGrow Cg T n m + T.pl.varpiS (m - 1)) ∧
          Lv ≤ Kv * LvPin Cg T m ∧ Lv' ≤ Kv * LvGrow Cg T m ∧
          ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
            (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0)
              (Ici 0) t‖ ≤ Ls ^ j' * Lv) ∧
            (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
              Ls' ^ (j' + 1) * Lv') := by
  classical
  have hκ : 0 < κc := hT.kpos
  obtain ⟨Cχ, hCχ0, hcwt⟩ := cwt_rows_ring NStar Cr Cg T hT (n + 1)
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hnode' : ∀ j', ∃ C : ℝ, j' ≤ n + 1 → ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m →
      T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C := by
    intro j'
    by_cases h : j' ≤ n + 1
    · obtain ⟨C, hC⟩ := hnode j' h; exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose Cn hCn using hnode'
  set Cn0 : ℝ := ∑ j' ∈ Finset.range (n + 2), |Cn j'|
  have hCnle : ∀ j' ≤ n + 1, Cn j' ≤ Cn0 := fun j' hj' ↦
    (le_abs_self _).trans (Finset.single_le_sum (fun j'' _ ↦ abs_nonneg (Cn j''))
      (Finset.mem_range.2 (by omega)))
  have hU' : ∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.pl.Ufan l k a ≤ C * T.pl.varpiS l ^ a :=
    fun a ↦ hFS.U_varpi a
  choose CU hCU using hU'
  set CU0 : ℝ := ∑ a ∈ Finset.range (n + 2), |CU a|
  have hCU0 : 0 ≤ CU0 := Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  have hCUle : ∀ a ≤ n + 1, CU a ≤ CU0 := fun a ha ↦
    (le_abs_self _).trans (Finset.single_le_sum (fun a' _ ↦ abs_nonneg (CU a'))
      (Finset.mem_range.2 (by omega)))
  set Acf : ℝ := 9 / 7 + 8 * Cn0 / (7 * g.r₀) with hAcf
  have hAcf0 : 0 ≤ Acf := by have := g.r₀_pos; rw [hAcf]; positivity
  intro Kn hKn Cδ hCδ KS _ KΩ hKΩ
  obtain ⟨cσ, hcσ, hσlo⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_sigma_lower NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨Kσ, hKσ0, hσsharp⟩ :=
    Snd_scale4_ring_aux_sigma_sharp NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle hCg
  obtain ⟨U, hU1, hunit⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  set cΩ : ℝ := 2 ^ (n + 1) * Acf * KΩ * CU0 * 1.07 ^ (n + 1) with hcΩ
  have hcΩ0 : 0 ≤ cΩ := by rw [hcΩ]; positivity
  set KvP : ℝ := 1 + (64 * Real.sqrt κc / cσ + 4 * Real.sqrt 2 * cΩ * Kn * Kσ ^ 2 +
    2 * (2 * Cδ) ^ (5 * n + 21) * Kn * (Real.sqrt κc + U * Real.sqrt κc / cσ)) with hKvP
  have hKvPc : 0 ≤ 64 * Real.sqrt κc / cσ + 4 * Real.sqrt 2 * cΩ * Kn * Kσ ^ 2 +
      2 * (2 * Cδ) ^ (5 * n + 21) * Kn * (Real.sqrt κc + U * Real.sqrt κc / cσ) := by positivity
  have hKvP1 : 1 ≤ KvP := by rw [hKvP]; linarith
  set KvG : ℝ := 1 + (64 * Real.sqrt κc + 256 * Real.sqrt 2 * Kn * Real.sqrt κc +
      2 * (2 * Cδ) ^ (5 * n + 21) * Kn * Real.sqrt κc) with hKvG
  refine ⟨4 * max (max Cχ Kn) (max KvP KvG), ?_, ?_⟩
  · have : (1 : ℝ) ≤ max (max Cχ Kn) (max KvP KvG) := le_max_of_le_right (le_max_of_le_left hKvP1)
    linarith
  intro m hm hcap hva hvaG _ _ hvc hi_rows hvi L hlic bbar bbar' hbbar hbbar' hampP hampG hii_rows
  have hm0 : m ≠ 0 := by omega
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hβle : (T.pl.P m).β ≤ 1 / 80 := (T.pl.P m).β_le
  have hNm : T.pl.N m = (T.pl.P m).N := by
    change (if m = 0 then T.pl.base.N0 else (T.pl.P m).N) = _; rw [ite_eq_right hm0]
  have hNP0 : 0 < (T.pl.P m).N := Real.exp_pos _
  have hcapβ : n + 1 ≤ Tower.m0β (T.pl.P m).β + 2 := by
    have : (T.pl.P m).m0 = Tower.m0β (T.pl.P m).β := rfl
    omega
  have hmaxr : max (Cr (T.pl.P m).β) 0 = Cr (T.pl.P m).β := max_eq_left (hCr0 _ hβ).le
  have hmaxg : max (Cg (T.pl.P m).β) 0 = Cg (T.pl.P m).β := max_eq_left (hCg _ hβ).le
  obtain ⟨hC1, hDVall⟩ := dispValRing_spec g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (max (Cg (T.pl.P m).β) 0) (le_max_right _ _) (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ)
  obtain ⟨habsD, hDV⟩ := hDVall (T.pl.P m) rfl (hthr m hm)
  set CD := CDispValRing g K hK Pr (T.pl.P m).β (max (Cr (T.pl.P m).β) 0)
      (max (Cg (T.pl.P m).β) 0) (le_max_right _ _) (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ)
  have habsD' : CD * Real.log (T.pl.N m) ^ CD ≤ T.pl.N m ^ ((T.pl.P m).β / 16) := by
    rw [hNm]; exact habsD
  have hNprev : 0 < T.pl.N (m - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (m - 1)
  have hϖ : 0 < T.pl.varpiS (m - 1) :=
    (SolutionConstruction.fan_sched_aux_pos NStar T.pl hT.toCore (m - 1)).2
  obtain ⟨hzone, htmT⟩ := nodeVelW2_prefix_zone NStar Cr Cg T hT m hm
  have hSRm : T.StateRed Cg (m + 1) := (hT.state (m + 1) (by omega)).1
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1)
    rw [← hSRm.t_zero]; exact hSRm.t_mono.monotoneOn (by simp) (by simp; omega) (by omega)
  have htIntm : T.pl.tIn m < T.pl.t m := by
    change T.pl.t (m - 1) < T.pl.t m
    exact hSRm.t_mono (show m - 1 ∈ {i | i ≤ m + 1} by simp; omega) (show m ∈
        {i | i ≤ m + 1} by simp) (by omega)
  set t₁ := T.pl.tIn m + (T.pl.N (m - 1))⁻¹ with ht₁
  set t₁' := T.pl.manStart m + (8 / 5) / T.pl.varpiS (m - 1) with ht₁'
  have hN1inv : 0 < (T.pl.N (m - 1))⁻¹ := inv_pos.2 hNprev
  have ht₁lt : T.pl.tIn m < t₁ := by rw [ht₁]; linarith only [hN1inv]
  have ht₁t₁' : t₁ ≤ t₁' := by
    have h85 := hramp85 m hm
    have hsl : T.pl.slow (m - 1) (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) =
        T.pl.varpiS (m - 1) * (T.pl.tIn m + (T.pl.N (m - 1))⁻¹ - T.pl.manStart (m - 1 + 1)) := by
      rfl
    rw [show m - 1 + 1 = m by omega] at hsl
    rw [hsl] at h85
    have h1 : T.pl.tIn m + (T.pl.N (m - 1))⁻¹ - T.pl.manStart m ≤
        (8 / 5) / T.pl.varpiS (m - 1) := by
      rw [le_div_iff₀ hϖ]; linarith only [h85]
    rw [ht₁, ht₁']; linarith only [h1]
  obtain ⟨hcC, -, hcR⟩ := hcwt m hm
  have hcs : ∀ s ∈ Ioo 0 T.pl.Tstar, ContDiffAt ℝ ∞ (T.cwt m) s := fun s hs ↦
    (hcC s ⟨hs.1.le, hs.2⟩).contDiffAt (Ico_mem_nhds hs.1 hs.2) |> fun _ ↦ by fun_prop
  have hcr : ∀ j ≤ n + 1, ∀ s ∈ Ioo (T.pl.tIn m) T.pl.Tstar,
      |iteratedDerivWithin j (T.cwt m) (Ici 0) s| ≤ (Cχ * T.pl.varpiS (m - 1)) ^ j :=
    fun j hj s hs ↦ by rw [mul_pow]; exact hcR j hj s ⟨hs.1.le, hs.2⟩
  have hus := nodeVelW2_prefix_uL_contDiffAt NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm
  have hvan : ∀ t ∈ Ico 0 T.pl.Tstar, t < t₁' →
      ∀ j ≤ n + 1, iteratedDerivWithin j (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t = 0 :=
    fun t _ ht j _ ↦ nodeVelW2_vanish_below T m hm hϖ (fun s ↦ T.pl.uL m s 0) t ht j
  set Lg : ℝ := L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) +
      Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m) with hLg
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hG0 : 0 ≤ T.gaugeL Cg m :=
    (Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm).2.2.2
  have hNm0 : 0 < T.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  have hRnd1 : 1 ≤ Rnd Cg T n m := one_le_Rnd NStar Cr Cg T hT hCg n m hm
  have hKR1 : 1 ≤ Kn * Rnd Cg T n m := one_le_mul_of_one_le_of_one_le hKn hRnd1
  have hRKR : Rnd Cg T n m ≤ Kn * Rnd Cg T n m :=
    le_mul_of_one_le_left (le_trans zero_le_one hRnd1) hKn
  have hN1 := (Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm)
  have hL0 : 0 ≤ L := by
    refine le_trans ?_ hlic.1
    unfold SolutionConstruction.Reg.rate Tower.TowerData.gaugeJ
    exact add_nonneg (Real.rpow_nonneg (by linarith only [hN1.2.1]) _) (Real.sqrt_nonneg _)
  have hb0 : 0 ≤ bbar * Real.sqrt (κc * T.pl.Aflat4 m) := by positivity
  have hb0' : 0 ≤ bbar' * Real.sqrt (κc * T.pl.Aflat4 m) := by positivity
  have hRd1 : 1 ≤ (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m) := by
    linarith only [hRnd1, hL0, hb0]
  have hRRd : Rnd Cg T n m ≤ (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m) := by
    linarith only [hL0, hb0]
  have hKRd1 : 1 ≤ Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m) :=
    one_le_mul_of_one_le_of_one_le hKn hRd1
  have hKRRd : Kn * Rnd Cg T n m ≤
      Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m) :=
    mul_le_mul_of_nonneg_left hRRd (le_trans zero_le_one hKn)
  have hLg1 : 1 ≤ Lg := by rw [hLg]; linarith only [hKRd1, hL0, hb0]
  have hLg0 : 0 ≤ Lg := le_trans zero_le_one hLg1
  obtain ⟨hSd0P, hSdN0P, hSdG0, hSdNG0, hδ01P, hδ01G, hRG1, _⟩ :=
    timeReg_layer_nodeVel_ring_aux_letters NStar Cr Cg T hT hCg n m hm Kn hKn hN1.2.2.1
    (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]) hN1.1)
  have hKRG1 : 1 ≤ Kn * RndGrow Cg T n m := one_le_mul_of_one_le_of_one_le hKn hRG1
  have hPin0 : 0 ≤ LvPin Cg T m := by unfold LvPin; positivity
  have hGrow0 : 0 ≤ LvGrow Cg T m := by unfold LvGrow; positivity
  have hLvP0 : 0 ≤ KvP * LvPin Cg T m := by positivity
  have hRdG1 : 1 ≤ (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m) := by
    linarith only [hRG1, hL0, hb0']
  have hRGRd : RndGrow Cg T n m ≤
      (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m) := by
    linarith only [hL0, hb0']
  have hKRdG1 : 1 ≤ Kn * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m) :=
    one_le_mul_of_one_le_of_one_le hKn hRdG1
  have hKRGRd : Kn * RndGrow Cg T n m ≤
      Kn * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m) :=
    mul_le_mul_of_nonneg_left hRGRd (le_trans zero_le_one hKn)
  set LgG : ℝ := L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) +
      Kn * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m) with hLgG
  have hwinG : ∀ j ≤ n + 1, ∀ s ∈ Icc t₁ (T.pl.t m),
      ‖iteratedDerivWithin j (fun s ↦ T.pl.uL m s 0) (Icc t₁ (T.pl.t m)) s‖ ≤
        LgG ^ j * (KvG * (LvGrow Cg T m * RndGrow Cg T n m)) := by
    have htm1 : T.pl.t m < T.pl.t (m + 1) :=
      hSRm.t_mono (show m ∈ {i | i ≤ m + 1} by simp) (show m + 1 ∈
        {i | i ≤ m + 1} by simp) (by omega)
    have hI : T.pl.t m ∈ T.pl.I m := ⟨le_rfl, htm1.le⟩
    have hτ'I : T.pl.t m ∈ Ioo (T.pl.tIn m) T.pl.Tstar := ⟨htIntm, htmT⟩
    obtain ⟨-, -, hst, -, -⟩ := hT.older m hm (T.pl.t m) hI m hm le_rfl
    obtain ⟨R, hRkin, hAmp, Kc0, hRH0, hGlob0, -⟩ := hst
    obtain ⟨Kc, _, -, -, -, hRH, hGlob, hNP⟩ :=
      timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise R Kc0 (T.pl.N (m - 1))
        (Cr (T.pl.P m).β) hRH0 hGlob0
    have hBg := hlic.2 m le_rfl (T.pl.t m) hI R Kc hRkin hRH hAmp hGlob hNP
    have hNL : T.pl.N (m - 1) ≤ L := hNP.trans hBg.planar.P_le
    have hampW := hampG m le_rfl (T.pl.t m) hI R Kc hRkin hRH hAmp hGlob hNP
    obtain ⟨R', hR'kin, -, -, hu', -⟩ :=
      nodeVelW2_prefix_realisedAt NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm (T.pl.t m) hτ'I
    have hreal : ∀ s ∈ Icc (T.pl.tIn m) (T.pl.t m), ∀ x,
        T.pl.uL m s x = Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s
          (x - T.nodeRel m s) := by
      intro s hs x
      rw [hu' s hs x]
      exact ((Tower.layerR_congr_of_isKinOnRing K T m (T.pl.t m) (T.pl.N (m - 1))
          χ₀ R' R hR'kin hRkin) s hs _).2.2.1
    have hxi : ∀ s ∈ Icc (T.pl.tIn m) (T.pl.t m), T.pl.xi m s = R.xi (T.pl.P m).N s := fun s hs ↦ by
      rw [← hNm]; exact Tower.K0b_xi_eq T m (T.pl.t m) R hRkin s hs
    have hRHmax : Layer.RecipeHyp (T.pl.P m) R Kc (T.pl.N (m - 1)) (max (Cr (T.pl.P m).β) 0) := by
      rw [hmaxr]; exact hRH
    have hτ : t₁ < T.pl.t m := by linarith
    have hDVw := hDV R Kc (T.pl.N (m - 1)) hRHmax hAmp n L hBg hcap hNL t₁ bbar' le_rfl
        hτ hbbar' hampW
    obtain ⟨hcA1, hSAall, hSAabs⟩ :=
      siteAmpsRing_spec g Pr (T.pl.P m).β (Cr (T.pl.P m).β) (T.pl.P m).β_pos n
    obtain ⟨habsA, hSA⟩ := hSAall (T.pl.P m) rfl (hthrA m hm hcap)
    have hSAw :=
      (hSA R Kc (T.pl.N (m - 1)) hRH hAmp n L hBg hBg.planar.P_le t₁ bbar' le_rfl hτ hampW).2
    set cA := CSiteAmpsRing g Pr (T.pl.P m).β (Cr (T.pl.P m).β)
    obtain ⟨hAf, hσeq, hνeq⟩ :=
      nodeVelW2_prefix_nbgAflat NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm (T.pl.t m) hτ'I
    set νm : ℝ := T.pl.N m * Real.sqrt (κc / T.pl.Aflat4 m) with hνm
    have hνm0 : 0 ≤ νm := mul_nonneg hNm0.le (Real.sqrt_nonneg _)
    have hν : (T.nbg m (T.pl.t m)).nu κc (T.pl.P m).N ≤ νm := by rw [hνeq, ← hNm]
    have hθp0 : 0 ≤ (T.pl.P m).thetaPark := (T.pl.P m).thetaPark_pos.le
    have hθs0 : 0 ≤ (T.pl.P m).thetaSeed := (T.pl.P m).thetaSeed_pos.le
    have hlog0 : 0 ≤ Real.log (T.pl.P m).N := by rw [← hNm]; linarith only [hN1.2.1]
    have hCR0 : 0 ≤ Kc.CR' := Kc.CR'_pos.le
    have hXsup : ∀ t ∈ Icc t₁ (T.pl.t m), ‖R.Rhat t (T.nbg m (T.pl.t m)).tIn (e 0)‖ *
        (T.pl.P m).thetaSeed ≤
        32 * Kc.CR' * (T.pl.P m).thetaPark := by
      intro s hs
      have hsE : s ∈ Icc (T.nbg m (T.pl.t m)).tIn (T.nbg m (T.pl.t m)).τ :=
        ⟨ht₁lt.le.trans hs.1, hs.2⟩
      have htInE : (T.nbg m (T.pl.t m)).tIn ∈ Icc (T.nbg m (T.pl.t m)).tIn (T.nbg m (T.pl.t m)).τ :=
        ⟨le_rfl, hsE.1.trans hsE.2⟩
      have hg1 : R.growth (T.nbg m (T.pl.t m)).tIn = 1 := by
        change (R.Rhat (T.nbg m (T.pl.t m)).tIn (T.nbg m (T.pl.t m)).tIn (e 0)) 0 = 1
        rw [R.prop.init _ htInE]; simp [e]
      have hRh : ‖R.Rhat s (T.nbg m (T.pl.t m)).tIn‖ ≤ Kc.CR' * R.growth s := by
        have h := hRH.propagator _ htInE s hsE hsE.1
        rwa [hg1, mul_one] at h
      have h2 : ‖R.Rhat s (T.nbg m (T.pl.t m)).tIn (e 0)‖ ≤
          ‖R.Rhat s (T.nbg m (T.pl.t m)).tIn‖ := by
        have h := (R.Rhat s (T.nbg m (T.pl.t m)).tIn).le_opNorm (e 0)
        rwa [show ‖(e 0 : R2)‖ = 1 by simp [e], mul_one] at h
      calc ‖R.Rhat s (T.nbg m (T.pl.t m)).tIn (e 0)‖ * (T.pl.P m).thetaSeed ≤
            Kc.CR' * R.growth s * (T.pl.P m).thetaSeed :=
            mul_le_mul_of_nonneg_right (h2.trans hRh) hθs0
        _ = Kc.CR' * (R.growth s * (T.pl.P m).thetaSeed) := by ring
        _ ≤ Kc.CR' * (32 * (T.pl.P m).thetaPark) := mul_le_mul_of_nonneg_left (hAmp s hsE).2 hCR0
        _ = 32 * Kc.CR' * (T.pl.P m).thetaPark := by ring
    set ΩbG : ℝ := (∑ j' ∈ Finset.range (n + 2), Layer.rowG cA j') * Real.log (T.pl.P m).N ^ cA *
        ((T.nbg m (T.pl.t m)).nu κc (T.pl.P m).N * (32 * Kc.CR' * (T.pl.P m).thetaPark)) with hΩbG
    have hν0 : 0 ≤ (T.nbg m (T.pl.t m)).nu κc (T.pl.P m).N := by
      rw [hνeq]; exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    have hrowG0 : ∀ j', 0 ≤ Layer.rowG cA j' := fun j' ↦ by
      unfold Layer.rowG; exact pow_nonneg (le_trans zero_le_one hcA1) _
    have hΩbG0 : 0 ≤ ΩbG := by
      rw [hΩbG]; have := Real.rpow_nonneg hlog0 cA; have :=
        Finset.sum_nonneg (fun j' (_ : j' ∈ Finset.range (n + 2)) ↦ hrowG0 j'); positivity
    have hrowGle : ∀ j' ≤ n + 1, Layer.rowG cA j' ≤ ∑ j'' ∈ Finset.range (n + 2),
        Layer.rowG cA j'' := fun j' hj' ↦
      Finset.single_le_sum (fun j'' _ ↦ hrowG0 j'') (Finset.mem_range.2 (by omega))
    have hσbg0 : 0 ≤ (T.nbg m (T.pl.t m)).sigma κc := Real.sqrt_nonneg _
    have hrate0 : 0 ≤ L + bbar' * (T.nbg m (T.pl.t m)).sigma κc :=
      add_nonneg hL0 (mul_nonneg hbbar' hσbg0)
    have hrateLg : ∀ a : ℕ, (L + bbar' * (T.nbg m (T.pl.t m)).sigma κc) ^ a ≤
        (L + bbar' * (T.nbg m (T.pl.t m)).sigma κc +
          Kn * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m)) ^ a :=
      fun a ↦ pow_le_pow_left₀ hrate0 (by linarith [hKRdG1]) a
    have hOmG : ∀ a ≤ n + 1, ∀ s ∈ Icc t₁ (T.pl.t m),
        |iteratedDerivWithin a (fun s ↦
            R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m (T.pl.t m)) (T.pl.N (m - 1)))
            (T.pl.P m).thetaSeed s)
          (Icc t₁ (T.pl.t m)) s| ≤ ΩbG * (L + bbar' * (T.nbg m (T.pl.t m)).sigma κc +
            Kn * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m)) ^ a := by
      intro a ha s hs
      have h := (hSAw a ha s hs).2.2.2
      refine h.trans ?_
      have hX := hXsup s hs
      have hlc : 0 ≤ Real.log (T.pl.P m).N ^ cA := Real.rpow_nonneg hlog0 _
      calc Layer.rowG cA a * Real.log (T.pl.P m).N ^ cA *
            (L + bbar' * (T.nbg m (T.pl.t m)).sigma κc) ^ a *
            ((T.nbg m (T.pl.t m)).nu κc (T.pl.P m).N *
              (‖R.Rhat s (T.nbg m (T.pl.t m)).tIn (e 0)‖ * (T.pl.P m).thetaSeed))
          ≤ (∑ j' ∈ Finset.range (n + 2), Layer.rowG cA j') * Real.log (T.pl.P m).N ^ cA *
            (L + bbar' * (T.nbg m (T.pl.t m)).sigma κc +
              Kn * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m)) ^ a *
            ((T.nbg m (T.pl.t m)).nu κc (T.pl.P m).N * (32 * Kc.CR' * (T.pl.P m).thetaPark)) := by
            have e1 : Layer.rowG cA a * Real.log (T.pl.P m).N ^ cA ≤
                (∑ j' ∈ Finset.range (n + 2), Layer.rowG cA j') * Real.log (T.pl.P m).N ^ cA :=
              mul_le_mul_of_nonneg_right (hrowGle a ha) hlc
            have e2 := mul_le_mul e1 (hrateLg a) (pow_nonneg hrate0 a) (by
              have :=
                Finset.sum_nonneg (fun j' (_ : j' ∈ Finset.range (n + 2)) ↦ hrowG0 j'); positivity)
            have e3 : (T.nbg m (T.pl.t m)).nu κc (T.pl.P m).N *
                (‖R.Rhat s (T.nbg m (T.pl.t m)).tIn (e 0)‖ * (T.pl.P m).thetaSeed) ≤
                (T.nbg m (T.pl.t m)).nu κc (T.pl.P m).N * (32 * Kc.CR' * (T.pl.P m).thetaPark) :=
                  mul_le_mul_of_nonneg_left hX hν0
            exact mul_le_mul e2 e3 (mul_nonneg hν0 (mul_nonneg (norm_nonneg _) hθs0)) (by
              have := Finset.sum_nonneg (fun j' (_ : j' ∈ Finset.range (n + 2)) ↦ hrowG0 j');
                  have :=
                pow_nonneg (le_trans hrate0
                    (by linarith [hKRdG1] : L + bbar' * (T.nbg m (T.pl.t m)).sigma κc ≤
                         L + bbar' * (T.nbg m (T.pl.t m)).sigma κc + Kn * RndGrow Cg T n m)) a;
                    positivity)
        _ = ΩbG * (L + bbar' * (T.nbg m (T.pl.t m)).sigma κc +
            Kn * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m)) ^ a := by
          rw [hΩbG]; ring
    have hOm0G : ∀ s ∈ Icc t₁ (T.pl.t m),
        |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m (T.pl.t m)) (T.pl.N (m - 1)))
            (T.pl.P m).thetaSeed s| ≤ ΩbG := by
      intro s hs
      have h := hOmG 0 (by omega) s hs
      rw [iteratedDerivWithin_zero, pow_zero, mul_one] at h; exact h
    have hxiinv : ∀ s ∈ Icc t₁ (T.pl.t m), ‖R.xi (T.pl.P m).N s‖⁻¹ ≤
        Real.sqrt 2 / (T.pl.P m).N := fun s hs ↦
      inv_norm_smul_le_sqrt_two_div hNP0 (hRH.stretch s ⟨ht₁lt.le.trans hs.1, hs.2⟩).1
    have hgr : ∀ a, 1 ≤ a → a ≤ n + 1 → ∀ s ∈ Ico t₁ (T.pl.t m),
        ‖iteratedDerivWithin a (T.nodeRel m) (Ici (T.pl.tIn m)) s‖ ≤
          Kn * SndGrow Cg T n m * (Kn * RndGrow Cg T n m) ^ (a - 1) := by
      intro a h1 ha s hs
      have hsI : s ∈ Ico 0 T.pl.Tstar := ⟨htIn0.trans (ht₁lt.le.trans hs.1), hs.2.trans htmT⟩
      exact (hi_rows a h1 ha (by omega) s hsI (ht₁lt.le.trans hs.1)).2 hs.2
    have hnR : ∀ a, 1 ≤ a → a ≤ n + 1 → ∀ s ∈ Icc t₁ (T.pl.t m),
        ‖iteratedDerivWithin a (T.nodeRel m) (Ici (T.pl.tIn m)) s‖ ≤
          Kn * SndGrow Cg T n m * (Kn * RndGrow Cg T n m) ^ (a - 1) := by
      intro a h1 ha s hs
      rcases lt_or_eq_of_le hs.2 with hlt | heq
      · exact hgr a h1 ha s ⟨hs.1, hlt⟩
      · rw [heq]
        exact timeReg_layer_nodeVel_ring_aux_rowClosure (T.nodeRel m) (T.pl.tIn m) t₁ (T.pl.t m) _ a
            ht₁lt.le (by linarith only [hτ])
          (fun s hs ↦ nodeVelW2_prefix_nodeRel_contDiffAt NStar Cr Cg T hT hΘ m s
            ⟨ht₁lt.trans_le hs.1, lt_of_le_of_lt hs.2 htmT⟩)
          (hgr a h1 ha)
    have hgrN : ∀ a, a ≤ n + 1 → ∀ s ∈ Ico t₁ (T.pl.t m),
        ‖iteratedDerivWithin a (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s)) (Ici (T.pl.tIn m))
          s‖ ≤ Kn * SndNGrow Cg T m *
          (Kn * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m)) ^ a := by
      intro a ha s hs
      have hsI : s ∈ Ico 0 T.pl.Tstar := ⟨htIn0.trans (ht₁lt.le.trans hs.1), hs.2.trans htmT⟩
      rw [Real.norm_eq_abs]
      exact (hii_rows (by omega) a ha (by omega) s hsI (ht₁lt.le.trans hs.1)).2 hs.2
    have hnRN : ∀ a, a ≤ n + 1 → ∀ s ∈ Icc t₁ (T.pl.t m),
        |iteratedDerivWithin a (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s)) (Ici (T.pl.tIn m))
            s| ≤ Kn * SndNGrow Cg T m *
            (Kn * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m)) ^ a := by
      intro a ha s hs
      rw [← Real.norm_eq_abs]
      rcases lt_or_eq_of_le hs.2 with hlt | heq
      · exact hgrN a ha s ⟨hs.1, hlt⟩
      · rw [heq]
        exact timeReg_layer_nodeVel_ring_aux_rowClosure (fun s ↦
            inner ℝ (T.pl.xi m s) (T.nodeRel m s)) (T.pl.tIn m) t₁ (T.pl.t m) _ a ht₁lt.le
            (by linarith only [hτ])
          (fun s hs ↦
            (nodeVelW2_prefix_xiOffset_Omega_contDiffAt NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm s
              ⟨ht₁lt.trans_le hs.1, lt_of_le_of_lt hs.2 htmT⟩).1)
          (hgrN a ha)
    have habsG : Kn * SndGrow Cg T n m ≤
        Cδ * ((T.pl.P m).N ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) *
          (T.pl.P m).gauge (max (Cg (T.pl.P m).β) 0)) := by
      have h := hvaG
      rw [hNm] at h
      rw [hmaxg]
      exact h
    have hW := timeReg_layer_nodeVel_ring_aux_window K χ₀ (max (Cr (T.pl.P m).β) 0)
        (max (Cg (T.pl.P m).β) 0) T m n t₁ (T.pl.t m) CD hC1 le_rfl
      R Kc L bbar' hRHmax hAmp hNL hτ hbbar' hreal hxi
      (fun Lg' hLg1 hLgr d δ δ₁ δN Ωbar hd hδ0 hδm hdsup hδ₁0 hδδ₁ Cδ' hCδ' habs' hdr hδN hNr hΩ hΩr
        j' hj' t ht k ↦
        (hDVw Lg' hLg1 hLgr d δ δ₁ δN Ωbar hd hδ0 hδm hdsup hδ₁0 hδδ₁ Cδ' hCδ' habs' hdr hδN
          hNr hΩ hΩr j' hj' t ht).2 k)
      Kn (SndGrow Cg T n m) (SndNGrow Cg T m)
        (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m) ΩbG ΩbG
        (Real.sqrt 2 / (T.pl.P m).N) νm Cδ hKn hSdG0 hSdNG0 hRdG1 hΩbG0 hΩbG0 hCδ
      hνm0
      (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)
        (mul_nonneg (Real.rpow_nonneg hNm0.le _) hG0) hvc hδ01G habsG
      (fun s hs ↦ by
        have h := nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm s ⟨hs.1,
            lt_of_le_of_lt hs.2 htmT⟩; exact h)
      (fun s hs ↦ nodeVelW2_prefix_nodeRel_contDiffAt NStar Cr Cg T hT hΘ m s ⟨ht₁lt.trans_le hs.1,
        lt_of_le_of_lt hs.2 htmT⟩)
      (fun a h1 ha s hs ↦ (hnR a h1 ha s hs).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one hKRG1) hKRGRd _)
          (mul_nonneg (le_trans zero_le_one hKn) hSdG0)))
      (fun s hs ↦ (nodeVelW2_prefix_xiOffset_Omega_contDiffAt NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm
        s ⟨ht₁lt.trans_le hs.1, lt_of_le_of_lt hs.2 htmT⟩).1)
      hnRN hOmG hOm0G hxiinv hν hNprev
      (fun s hs ↦ hus s ⟨ht₁lt.trans_le hs.1, lt_of_le_of_lt hs.2 htmT⟩)
    intro j hj s hs
    refine (hW j hj s hs).trans ?_
    rw [hσeq]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith only [hL0, hb0', hKRdG1]) _)
    have hA4 : 1 ≤ T.pl.Aflat4 m := by rw [← hAf]; exact hRH.gauge.Aflat.1
    have hNm' : (T.pl.P m).N = T.pl.N m := hNm.symm
    have hSA0 : 0 ≤ (∑ j' ∈ Finset.range (n + 2), Layer.rowG cA j') * Real.log (T.pl.N m) ^ cA := by
      have := Finset.sum_nonneg (fun j' (_ : j' ∈ Finset.range (n + 2)) ↦ hrowG0 j'); have :=
        Real.rpow_nonneg (by linarith only [hN1.2.1] : 0 ≤ Real.log (T.pl.N m)) cA; positivity
    have hSAc0 : 0 ≤ (∑ j' ∈ Finset.range (n + 2), Layer.rowG cA j') * Real.log (T.pl.N m) ^ cA *
        (Kc.CR' / 2) := mul_nonneg hSA0 (by linarith only [hCR0])
    have habsAc : (∑ j' ∈ Finset.range (n + 2), Layer.rowG cA j') * Real.log (T.pl.N m) ^ cA *
        (Kc.CR' / 2) ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := by
      have hab := hSAabs (T.pl.P m) rfl (hthrA m hm hcap)
      rw [← hNm] at hab
      have hlogpos : 0 < Real.log (T.pl.N m) := by linarith only [hN1.2.1]
      have hCRg : Kc.CR' ≤ Real.log (T.pl.N m) ^ Cr (T.pl.P m).β := by rw [hNm]; exact hRH.gauge.CR'
      have hsplit : Real.log (T.pl.N m) ^ (cA + Cr (T.pl.P m).β) =
          Real.log (T.pl.N m) ^ cA * Real.log (T.pl.N m) ^ Cr (T.pl.P m).β :=
        Real.rpow_add hlogpos _ _
      have hS0 : 0 ≤ (∑ j' ∈ Finset.range (n + 2), Layer.rowG cA j') *
          Real.log (T.pl.N m) ^ cA := hSA0
      calc (∑ j' ∈ Finset.range (n + 2), Layer.rowG cA j') * Real.log (T.pl.N m) ^ cA * (Kc.CR' / 2)
          ≤ (∑ j' ∈ Finset.range (n + 2), Layer.rowG cA j') * Real.log (T.pl.N m) ^ cA *
            Real.log (T.pl.N m) ^ Cr (T.pl.P m).β :=
            mul_le_mul_of_nonneg_left (by linarith only [hCRg, hCR0]) hS0
        _ = (∑ j' ∈ Finset.range (n + 2), Layer.rowG cA j') * Real.log (T.pl.N m) ^
            (cA + Cr (T.pl.P m).β) := by rw [hsplit]; ring
        _ ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := hab
    have key := timeReg_layer_nodeVel_ring_aux_numG_real (T.pl.N m) (T.pl.P m).β (T.gaugeL Cg m)
        (Rnd Cg T n m) κc CD
      ((∑ j' ∈ Finset.range (n + 2), Layer.rowG cA j') *
        Real.log (T.pl.N m) ^ cA * (Kc.CR' / 2)) Kn Cδ
        (T.pl.Aflat4 m) n
      hN1.1 hβ hN1.2.2.1 hRnd1 hκ habsD' hSAc0 habsAc hKn hCδ hA4
    have hTg0 : 0 ≤ (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) *
        (Rnd Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) := by
      positivity
    rw [hΩbG]
    unfold LvGrow RndGrow SndGrow SndNGrow Layer.LayerParams.thetaPark
    simp only [hνeq]
    simp only [hNm', hνm]
    refine le_trans (le_of_eq (by ring)) (key.trans ?_)
    rw [hKvG, one_add_mul]
    exact le_add_of_nonneg_left hTg0
  have hwinP : ∀ t ∈ Ico (T.pl.t m) T.pl.Tstar, ∃ τ', t < τ' ∧ τ' < T.pl.Tstar ∧
      ∀ j ≤ n + 1, ∀ s ∈ Icc (T.pl.t m) τ',
      ‖iteratedDerivWithin j (fun s ↦ T.pl.uL m s 0) (Icc (T.pl.t m) τ') s‖ ≤
        Lg ^ j * (KvP * LvPin Cg T m) := by
    intro t ht
    obtain ⟨k₁, _, hk₁'⟩ := nodeVelW2_prefix_aux_locate NStar Cr Cg T hT t
        ⟨(htIn0.trans htIntm.le).trans ht.1, ht.2⟩
    have hSRk : ∀ k, T.StateRed Cg (k + 1) := fun k ↦ (hT.state (k + 1) (by omega)).1
    have hmono : ∀ i j : ℕ, i ≤ j → T.pl.t i ≤ T.pl.t j := fun i j hij ↦
      (hSRk j).t_mono.monotoneOn (by simp; omega) (by simp) hij
    have hmk : m ≤ k₁ := by
      by_contra h
      push Not at h
      have : T.pl.t (k₁ + 1) ≤ T.pl.t m := hmono _ _ (by omega)
      linarith only [this, ht.1, hk₁']
    have hk₁1 : 1 ≤ k₁ := hm.trans hmk
    set τ' := T.pl.t (k₁ + 1)
    have hτ'T : τ' < T.pl.Tstar := (nodeVelW2_prefix_zone NStar Cr Cg T hT (k₁ + 1) (by omega)).2
    have hI : τ' ∈ T.pl.I k₁ := ⟨hmono _ _ (by omega), le_rfl⟩
    have hτ'I : τ' ∈ Ioo (T.pl.tIn m) T.pl.Tstar :=
      ⟨htIntm.trans_le ((hmono _ _ (by omega)).trans hI.1) |> fun h ↦ by
        linarith [ht.1, hk₁'], hτ'T⟩
    have htmτ : T.pl.t m < τ' := lt_of_le_of_lt ht.1 hk₁'
    refine ⟨τ', hk₁', hτ'T, ?_⟩
    obtain ⟨-, -, hst, -, -⟩ := hT.older k₁ hk₁1 τ' hI m hm hmk
    obtain ⟨R, hRkin, hAmp, Kc0, hRH0, hGlob0, -⟩ := hst
    obtain ⟨Kc, _, -, -, -, hRH, hGlob, hNP⟩ :=
      timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise R Kc0 (T.pl.N (m - 1))
        (Cr (T.pl.P m).β) hRH0 hGlob0
    have hBg := hlic.2 k₁ hmk τ' hI R Kc hRkin hRH hAmp hGlob hNP
    have hNL : T.pl.N (m - 1) ≤ L := hNP.trans hBg.planar.P_le
    have hampW : ∀ a ≤ n, ∀ s ∈ Icc (T.pl.t m) τ',
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc (T.pl.t m) τ') s‖ ≤
          bbar * L ^ a :=
      hampP k₁ hmk τ' hI R Kc hRkin hRH hAmp hGlob hNP
    obtain ⟨R', hR'kin, -, -, hu', -⟩ :=
      nodeVelW2_prefix_realisedAt NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm τ' hτ'I
    have hreal : ∀ s ∈ Icc (T.pl.tIn m) τ', ∀ x,
        T.pl.uL m s x = Layer.vLayer K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s
          (x - T.nodeRel m s) := by
      intro s hs x
      rw [hu' s hs x]
      exact ((Tower.layerR_congr_of_isKinOnRing K T m τ' (T.pl.N (m - 1))
          χ₀ R' R hR'kin hRkin) s hs _).2.2.1
    have hxi : ∀ s ∈ Icc (T.pl.tIn m) τ', T.pl.xi m s = R.xi (T.pl.P m).N s := fun s hs ↦ by
      rw [← hNm]; exact Tower.K0b_xi_eq T m τ' R hRkin s hs
    have hRHmax : Layer.RecipeHyp (T.pl.P m) R Kc (T.pl.N (m - 1)) (max (Cr (T.pl.P m).β) 0) := by
      rw [hmaxr]; exact hRH
    have hw0 : t₁ ≤ T.pl.t m := by linarith
    have hDVw := hDV R Kc (T.pl.N (m - 1)) hRHmax hAmp n L hBg hcap hNL (T.pl.t m) bbar hw0
        htmτ hbbar hampW
    have hOmP : ∃ ΩbP : ℝ, 0 ≤ ΩbP ∧
        (∀ a ≤ n + 1, ∀ s ∈ Icc (T.pl.t m) τ',
          |iteratedDerivWithin a (fun s ↦
              R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
              (T.pl.P m).thetaSeed s)
            (Icc (T.pl.t m) τ') s| ≤ ΩbP *
              (L + bbar * (T.nbg m τ').sigma κc +
                Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m)) ^ a) ∧
        (∀ s ∈ Icc (T.pl.t m) τ',
              |R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
              (T.pl.P m).thetaSeed s| ≤ ΩbP) ∧
        ΩbP = cΩ * T.pl.sigmaFlat m := by
      have hwin : ∀ s ∈ Icc (T.pl.t m) τ', s ∈ Ioo (T.pl.tIn m) T.pl.Tstar :=
        fun s hs ↦ ⟨htIntm.trans_le hs.1, lt_of_le_of_lt hs.2 hτ'T⟩
      set Lg' : ℝ := L + bbar * (T.nbg m τ').sigma κc +
          Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m) with hLg'
      have hσbg0 : 0 ≤ (T.nbg m τ').sigma κc := Real.sqrt_nonneg _
      have hLg'1 : 1 ≤ Lg' := by rw [hLg']; linarith only [hKRd1, hL0, mul_nonneg hbbar hσbg0]
      have hRLg : Rnd Cg T n m ≤ Lg' := by
        rw [hLg']; linarith only [hRKR, hKRRd, hL0, mul_nonneg hbbar hσbg0]
      have hdict := nodeVelW2_prefix_Omega_dict NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm
          τ' hτ'I R hRkin
      have hid : ∀ s ∈ Icc (T.pl.t m) τ',
          R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
            (T.pl.P m).thetaSeed s =
          Tower.TowerData.sgnAmp * (T.conjFactor m s * T.pl.Omega m s) := by
        intro s hs
        rw [hdict s ⟨htIntm.le.trans hs.1, hs.2⟩,
            conjFactor_eq_exp_imu_fan NStar Cr Cg K hK χ₀ hχ η T hT m s τ'
            (htIntm.le.trans hs.1) hs.2 hτ'T]
        ring
      have hsgn : |Tower.TowerData.sgnAmp| ≤ 1 := by unfold Tower.TowerData.sgnAmp; norm_num
      have hnodeOK : ∀ s ∈ Icc (T.pl.tIn m) τ', ‖T.node m s‖ ≤ g.R₀ / 2 := by
        intro s hs
        have h := hRH.wf.node_ok s hs
        have hxc : (T.nbg m τ').xc s = T.node m s := by
          simp only [Tower.TowerData.nbg, min_eq_left hs.2, max_eq_left hs.1,
              sub_self, zero_smul, add_zero]
        rw [← hxc]; exact h
      have hr0 := g.r₀_pos
      have hR₀ := g.R₀_le
      have hradlo : ∀ s ∈ Icc (T.pl.tIn m) τ', 7 * g.r₀ / 8 ≤ g.rad (T.node m s) := by
        intro s hs
        have h1 : |T.node m s 1| ≤ ‖T.node m s‖ := by
          have := PiLp.norm_apply_le (T.node m s) 1; rwa [Real.norm_eq_abs] at this
        have h2 := hnodeOK s hs
        change 7 * g.r₀ / 8 ≤ g.r₀ + T.node m s 1
        linarith only [(abs_le.mp (h1.trans h2)).1, hR₀]
      have hradhi : ∀ s ∈ Icc (T.pl.tIn m) τ', g.rad (T.node m s) ≤ 9 * g.r₀ / 8 := by
        intro s hs
        have h1 : |T.node m s 1| ≤ ‖T.node m s‖ := by
          have := PiLp.norm_apply_le (T.node m s) 1; rwa [Real.norm_eq_abs] at this
        have h2 := hnodeOK s hs
        change g.r₀ + T.node m s 1 ≤ 9 * g.r₀ / 8
        linarith only [(abs_le.mp (h1.trans h2)).2, hR₀]
      set c0 := g.rad (T.node m (T.pl.tIn m)) with hc0
      have hc0lo : 7 * g.r₀ / 8 ≤ c0 := hradlo _ ⟨le_rfl, hτ'I.1.le⟩
      have hc0pos : 0 < c0 := by linarith only [hc0lo, hr0]
      have hnodeC : ∀ s ∈ Icc (T.pl.t m) τ', ContDiffAt ℝ ∞ (T.node m) s := fun s hs ↦
        (hΘ.node m).contDiffAt (mem_nhds_iff.2 ⟨Ioo (T.pl.tIn m) T.pl.Tstar, fun x hx ↦
          ⟨hx.1.le, hx.2⟩, isOpen_Ioo, hwin s hs⟩)
      have hcFeq : T.conjFactor m = fun s ↦ c0⁻¹ * (g.r₀ + (T.node m s) 1) := by
        funext s; change g.rad (T.node m s) / g.rad (T.node m (T.pl.tIn m)) = _
        rw [← hc0, div_eq_inv_mul]; rfl
      have hn1C : ∀ s ∈ Icc (T.pl.t m) τ', ContDiffAt ℝ ∞ (fun s ↦ (T.node m s) 1) s := fun s hs ↦
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.contDiffAt.comp s (hnodeC s hs)
      have hcFC : ∀ s ∈ Icc (T.pl.t m) τ', ContDiffAt ℝ ∞ (T.conjFactor m) s := fun s hs ↦ by
        rw [hcFeq]; exact contDiffAt_const.mul (contDiffAt_const.add (hn1C s hs))
      have hcF : ContDiffOn ℝ ∞ (T.conjFactor m) (Icc (T.pl.t m) τ') :=
        fun s hs ↦ (hcFC s hs).contDiffWithinAt
      have hUw : UniqueDiffOn ℝ (Icc (T.pl.t m) τ') := uniqueDiffOn_Icc htmτ
      have hcFr : ∀ a ≤ n + 1, ∀ s ∈ Icc (T.pl.t m) τ',
          |iteratedDerivWithin a (T.conjFactor m) (Icc (T.pl.t m) τ') s| ≤ Acf * Lg' ^ a := by
        intro a ha s hs
        have hLga : 1 ≤ Lg' ^ a := one_le_pow₀ hLg'1
        rcases Nat.eq_zero_or_pos a with h0 | h1
        · subst h0
          rw [iteratedDerivWithin_zero, pow_zero, mul_one]
          have hv : |T.conjFactor m s| ≤ 9 / 7 := by
            change |g.rad (T.node m s) / g.rad (T.node m (T.pl.tIn m))| ≤ 9 / 7
            rw [← hc0, abs_div, abs_of_pos
                (lt_of_lt_of_le (by linarith only [hr0]) (hradlo s ⟨htIntm.le.trans hs.1, hs.2⟩)),
                abs_of_pos hc0pos,
              div_le_iff₀ hc0pos]
            have := hradhi s ⟨htIntm.le.trans hs.1, hs.2⟩
            linarith only [this, hc0lo]
          rw [hAcf]; have : 0 ≤ 8 * Cn0 / (7 * g.r₀) := by positivity
          linarith only [hv, this]
        · have hsplit : iteratedDerivWithin a (T.conjFactor m) (Icc (T.pl.t m) τ') s =
              c0⁻¹ * iteratedDerivWithin a (fun s ↦ (T.node m s) 1) (Icc (T.pl.t m) τ') s := by
            rw [hcFeq, iteratedDerivWithin_const_mul hs hUw c0⁻¹
                ((contDiffAt_const.add (hn1C s hs)).contDiffWithinAt.of_le
                  (by exact_mod_cast le_top))]
            congr 1
            exact iteratedDerivWithin_const_add h1 g.r₀ (f := fun s ↦ (T.node m s) 1)
          rw [hsplit, abs_mul, abs_of_pos (inv_pos.2 hc0pos)]
          have hsI : s ∈ Ico 0 T.pl.Tstar :=
            ⟨(htIn0.trans htIntm.le).trans hs.1, lt_of_le_of_lt hs.2 hτ'T⟩
          have hcomp := timeReg_layer_nodeVel_ring_aux_comp (T.node m)
              (Icc (T.pl.t m) τ') hUw a s hs
            (fun x hx ↦ ((hnodeC x hx).contDiffWithinAt).of_le (by exact_mod_cast le_top)) 1
          rw [hcomp]
          have h1' : |(iteratedDerivWithin a (T.node m) (Icc (T.pl.t m) τ') s) 1| ≤
              ‖iteratedDerivWithin a (T.node m) (Icc (T.pl.t m) τ') s‖ := by
            have := PiLp.norm_apply_le (iteratedDerivWithin a (T.node m) (Icc (T.pl.t m) τ') s) 1;
                rwa [Real.norm_eq_abs] at this
          have h2' : ‖iteratedDerivWithin a (T.node m) (Icc (T.pl.t m) τ') s‖ ≤ Cn0 := by
            rw [timeReg_layer_nodeVel_ring_aux_IciIcc' htIntm.le htmτ (T.node m)
                s hs (hnodeC s hs) a]
            exact (hCn a ha s hsI m hm (htIntm.le.trans hs.1)).trans (hCnle a ha)
          have h3 : c0⁻¹ ≤ 8 / (7 * g.r₀) := by
            calc c0⁻¹ = 1 / c0 := inv_eq_one_div _
              _ ≤ 1 / (7 * g.r₀ / 8) := one_div_le_one_div_of_le (by positivity) hc0lo
              _ = 8 / (7 * g.r₀) := by field_simp
          calc c0⁻¹ * |(iteratedDerivWithin a (T.node m) (Icc (T.pl.t m) τ') s) 1| ≤
                (8 / (7 * g.r₀)) * Cn0 :=
                mul_le_mul h3 (h1'.trans h2') (abs_nonneg _) (by positivity)
            _ ≤ Acf * Lg' ^ a := by
                rw [hAcf]
                have e1 : (8 / (7 * g.r₀)) * Cn0 = 8 * Cn0 / (7 * g.r₀) := by ring
                have e2 : 9 / 7 + 8 * Cn0 / (7 * g.r₀) ≤ (9 / 7 + 8 * Cn0 / (7 * g.r₀)) * Lg' ^ a :=
                  le_mul_of_one_le_right hAcf0 hLga
                have : 0 ≤ (9 : ℝ) / 7 := by norm_num
                linarith
      have hΩC : ∀ s ∈ Icc (T.pl.t m) τ', ContDiffAt ℝ ∞ (T.pl.Omega m) s := fun s hs ↦
        (nodeVelW2_prefix_xiOffset_Omega_contDiffAt NStar Cr Cg K hK χ₀ hχ η T hT
          hΘ m hm s (hwin s hs)).2
      have hΩT : ContDiffOn ℝ ∞ (T.pl.Omega m) (Icc (T.pl.t m) τ') :=
        fun s hs ↦ (hΩC s hs).contDiffWithinAt
      obtain ⟨ρ, hρlo, hρhi, -, -, hϖeq⟩ :=
        SolutionConstruction.fan_sched_aux_bridge NStar T.pl hT.toCore m
      have hexp : Real.exp (0.123 * (1 / 6)) ^ 3 ≤ 1.07 := by cega
      have hρ0 : 0 ≤ ρ := le_trans (Real.exp_pos _).le hρlo
      have hϖle : T.pl.varpiS m ≤ 1.07 * Lg' := by
        rw [hϖeq]
        have hψ0 : 0 ≤ T.pl.psi0 (m + 1) :=
          (SolutionConstruction.fan_sched_aux_pos NStar T.pl hT.toCore m).1.le
        have h1 : ρ ^ 3 ≤ 1.07 := (pow_le_pow_left₀ hρ0 hρhi 3).trans hexp
        have h2 : T.pl.sigmaFlat m * T.pl.psi0 (m + 1) ≤ Lg' := by
          have : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ Rnd Cg T n m := by
            unfold Rnd
            have : 0 ≤ envU Cg T n m := by
              unfold envU Layer.Kreg
              have h1 : 0 ≤ Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg n
                  (T.pl.P m).β :=
                Real.rpow_nonneg (by linarith only [hN1.2.1]) _
              have h2 : 0 ≤ T.pl.N (m - 1) ^ 3 := pow_nonneg hNprev.le 3
              positivity
            linarith only [this]
          linarith only [this, hRLg, mul_comm (T.pl.sigmaFlat m) (T.pl.psi0 (m + 1))]
        have h3 : 0 ≤ T.pl.sigmaFlat m * T.pl.psi0 (m + 1) := mul_nonneg hσ0 hψ0
        calc ρ ^ 3 * (T.pl.sigmaFlat m * T.pl.psi0 (m + 1)) ≤
              1.07 * (T.pl.sigmaFlat m * T.pl.psi0 (m + 1)) :=
              mul_le_mul_of_nonneg_right h1 h3
          _ ≤ 1.07 * Lg' := by linarith only [h2]
      set BΩ : ℝ := KΩ * T.pl.sigmaFlat m * CU0 * 1.07 ^ (n + 1) with hBΩ
      have hBΩ0 : 0 ≤ BΩ := by rw [hBΩ]; positivity
      have hΩTr : ∀ a ≤ n + 1, ∀ s ∈ Icc (T.pl.t m) τ',
          |iteratedDerivWithin a (T.pl.Omega m) (Icc (T.pl.t m) τ') s| ≤ BΩ * Lg' ^ a := by
        intro a ha s hs
        have hsI : s ∈ Ico 0 T.pl.Tstar :=
          ⟨(htIn0.trans htIntm.le).trans hs.1, lt_of_le_of_lt hs.2 hτ'T⟩
        obtain ⟨k', hk', hk''⟩ := nodeVelW2_prefix_aux_locate NStar Cr Cg T hT s hsI
        have hmk' : m ≤ k' := by
          by_contra h
          push Not at h
          have : T.pl.t (k' + 1) ≤ T.pl.t m := hmono _ _ (by omega)
          linarith only [this, hs.1, hk'']
        have hrow := hvi a ha k' (hm.trans hmk') hmk' s ⟨hk', hk''⟩ hsI.2
        rw [timeReg_layer_nodeVel_ring_aux_IciIcc (htIn0.trans htIntm.le) htmτ
            (T.pl.Omega m) s hs (hΩC s hs) a]
        refine hrow.trans ?_
        have hU1 := hCU a m k' hmk'
        have hϖ0 : 0 ≤ T.pl.varpiS m := (cwt_rows_ring_aux_varpiS_nonneg NStar Cr Cg T hT m)
        have hU2 : T.pl.Ufan m k' a ≤ CU0 * T.pl.varpiS m ^ a :=
          hU1.trans (mul_le_mul_of_nonneg_right (hCUle a ha) (pow_nonneg hϖ0 a))
        have hU3 : T.pl.varpiS m ^ a ≤ 1.07 ^ (n + 1) * Lg' ^ a := by
          have e1 : T.pl.varpiS m ^ a ≤ (1.07 * Lg') ^ a := pow_le_pow_left₀ hϖ0 hϖle a
          rw [mul_pow] at e1
          have e2 : (1.07 : ℝ) ^ a ≤ 1.07 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) ha
          have : 0 ≤ Lg' ^ a := by positivity
          exact e1.trans (mul_le_mul_of_nonneg_right e2 this)
        have hKσ : 0 ≤ KΩ * T.pl.sigmaFlat m := mul_nonneg hKΩ hσ0
        calc KΩ * T.pl.sigmaFlat m * T.pl.Ufan m k' a ≤
              KΩ * T.pl.sigmaFlat m * (CU0 * (1.07 ^ (n + 1) * Lg' ^ a)) :=
              mul_le_mul_of_nonneg_left (hU2.trans (mul_le_mul_of_nonneg_left hU3 hCU0)) hKσ
          _ = BΩ * Lg' ^ a := by rw [hBΩ]; ring
      have hprod := timeReg_layer_nodeVel_ring_aux_OmegaR
        (fun s ↦ R.Omega (T.pl.P m).N (Layer.ramp Pr (T.nbg m τ') (T.pl.N (m - 1)))
          (T.pl.P m).thetaSeed s)
        (T.pl.Omega m) (T.conjFactor m) (T.pl.t m) τ' Tower.TowerData.sgnAmp Acf BΩ Lg' (n + 1) htmτ
          hLg'1 hAcf0 hBΩ0 hsgn
        hid hcF hΩT hcFr hΩTr
      refine ⟨2 ^ (n + 1) * Acf * BΩ, by positivity, fun a ha s hs ↦ hprod a ha s hs, fun s hs ↦
          ?_, by rw [hBΩ, hcΩ]; ring⟩
      have h := hprod 0 (by omega) s hs
      rw [iteratedDerivWithin_zero, pow_zero, mul_one] at h
      exact h
    obtain ⟨ΩbP, hΩbP0, hOmRows, hOm0, hΩbPeq⟩ := hOmP
    obtain ⟨hAf, hσeq, hνeq⟩ :=
      nodeVelW2_prefix_nbgAflat NStar Cr Cg K hK χ₀ hχ η T hT hΘ m hm τ' hτ'I
    set νm : ℝ := T.pl.N m * Real.sqrt (κc / T.pl.Aflat4 m) with hνm
    have hνm0 : 0 ≤ νm := mul_nonneg hNm0.le (Real.sqrt_nonneg _)
    have hν : (T.nbg m τ').nu κc (T.pl.P m).N ≤ νm := by rw [hνeq, ← hNm]
    have hnR : ∀ a, 1 ≤ a → a ≤ n + 1 → ∀ s ∈ Icc (T.pl.t m) τ',
        ‖iteratedDerivWithin a (T.nodeRel m) (Ici (T.pl.tIn m)) s‖ ≤
          Kn * Snd Cg T n m * (Kn * Rnd Cg T n m) ^ (a - 1) := by
      intro a h1 ha s hs
      have hsI : s ∈ Ico 0 T.pl.Tstar :=
        ⟨(htIn0.trans htIntm.le).trans hs.1, lt_of_le_of_lt hs.2 hτ'T⟩
      exact (hi_rows a h1 ha (by omega) s hsI (htIntm.le.trans hs.1)).1 hs.1
    have hnRN : ∀ a, a ≤ n + 1 → ∀ s ∈ Icc (T.pl.t m) τ',
        |iteratedDerivWithin a (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s)) (Ici (T.pl.tIn m))
            s| ≤
            Kn * SndN T m *
            (Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m)) ^ a := by
      intro a ha s hs
      have hsI : s ∈ Ico 0 T.pl.Tstar :=
        ⟨(htIn0.trans htIntm.le).trans hs.1, lt_of_le_of_lt hs.2 hτ'T⟩
      exact (hii_rows (by omega) a ha (by omega) s hsI (htIntm.le.trans hs.1)).1 hs.1
    have habsP : Kn * Snd Cg T n m ≤
        Cδ * ((T.pl.P m).N ^ (-(2 : ℝ) + 4 * (T.pl.P m).β) *
          (T.pl.P m).gauge (max (Cg (T.pl.P m).β) 0)) := by
      have h := hva
      rw [hNm] at h
      rw [hmaxg]
      exact h
    have hxiinv : ∀ s ∈ Icc (T.pl.t m) τ', ‖R.xi (T.pl.P m).N s‖⁻¹ ≤
        Real.sqrt 2 / (T.pl.P m).N := fun s hs ↦
      inv_norm_smul_le_sqrt_two_div hNP0 (hRH.stretch s ⟨htIntm.le.trans hs.1, hs.2⟩).1
    have hwin : ∀ s ∈ Icc (T.pl.t m) τ', s ∈ Ioo (T.pl.tIn m) T.pl.Tstar :=
      fun s hs ↦ ⟨htIntm.trans_le hs.1, lt_of_le_of_lt hs.2 hτ'T⟩
    have hW := timeReg_layer_nodeVel_ring_aux_window K χ₀ (max (Cr (T.pl.P m).β) 0)
        (max (Cg (T.pl.P m).β) 0) T m n (T.pl.t m) τ' CD hC1 hw0
      R Kc L bbar hRHmax hAmp hNL htmτ hbbar hreal hxi
      (fun Lg' hLg1 hLgr d δ δ₁ δN Ωbar hd hδ0 hδm hdsup hδ₁0 hδδ₁ Cδ' hCδ' habs' hdr hδN hNr hΩ hΩr
        j' hj' t ht k ↦
        (hDVw Lg' hLg1 hLgr d δ δ₁ δN Ωbar hd hδ0 hδm hdsup hδ₁0 hδδ₁ Cδ' hCδ' habs' hdr hδN
          hNr hΩ hΩr j' hj' t ht).2 k)
      Kn (Snd Cg T n m) (SndN T m) (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m) ΩbP
        ΩbP (Real.sqrt 2 / (T.pl.P m).N) νm Cδ hKn hSd0P hSdN0P hRd1 hΩbP0 hΩbP0 hCδ
      hνm0
      (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)
        (mul_nonneg (Real.rpow_nonneg hNm0.le _) hG0) hvc hδ01P habsP
      (fun s hs ↦ by
        have h := nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm s ⟨hs.1,
            lt_of_le_of_lt hs.2 hτ'T⟩; exact h)
      (fun s hs ↦ nodeVelW2_prefix_nodeRel_contDiffAt NStar Cr Cg T hT hΘ m s (hwin s hs))
      (fun a h1 ha s hs ↦ (hnR a h1 ha s hs).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_trans zero_le_one hKR1) hKRRd _)
          (mul_nonneg (le_trans zero_le_one hKn) hSd0P)))
      (fun s hs ↦
        (nodeVelW2_prefix_xiOffset_Omega_contDiffAt NStar Cr Cg K hK χ₀ hχ η T hT
          hΘ m hm s (hwin s hs)).1)
      hnRN hOmRows hOm0 hxiinv hν hNprev
      (fun s hs ↦ hus s (hwin s hs))
    intro j hj s hs
    refine (hW j hj s hs).trans ?_
    rw [hσeq]
    have hσbg0 : 0 ≤ Real.sqrt (κc * T.pl.Aflat4 m) := Real.sqrt_nonneg _
    refine mul_le_mul_of_nonneg_left ?_
        (pow_nonneg (by linarith only [hKRd1, hL0, mul_nonneg hbbar hσbg0]) _)
    have hψG : 10 / T.pl.psi0 m ≤ T.gaugeL Cg m := by
      have h1 : (T.pl.P m).gammaStar ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := hRH.gauge.gammaStar
      have h2 :=
        (timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ η T hT
            hNreg hCrle hCg m hm).2.1
      unfold Layer.LayerParams.gammaStar at h1
      exact h1.trans h2
    have hA4 : 1 ≤ T.pl.Aflat4 m := by rw [← hAf]; exact hRH.gauge.Aflat.1
    have henv1 := timeReg_layer_nodeVel_ring_aux_one_le_envU NStar Cr Cg T hT hCg n m hm
    have henvU : envU Cg T n m ≤ U * T.pl.N m ^ ((T.pl.P m).β / 8) := by
      have := hunit m hm 1 (by omega); rwa [pow_one] at this
    have key := timeReg_layer_nodeVel_ring_aux_numP_real (T.pl.N m) (T.pl.P m).β (T.gaugeL Cg m)
        (T.pl.sigmaFlat m) κc
      (envU Cg T n m) CD Kσ U Kn Cδ cΩ (T.pl.Aflat4 m) cσ n hcσ hN1.1 hβ hβle hN1.2.2.1 hκ
        (hσlo m hm) (hσsharp m hm hψG) hKσ0
      henv1 henvU hU1 habsD' hKn hCδ hcΩ0 hA4
    rw [hΩbPeq]
    have hNm' : (T.pl.P m).N = T.pl.N m := hNm.symm
    have hLv0 : 0 ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m := by
      positivity
    unfold LvPin Snd SndN Layer.LayerParams.thetaPark
    simp only [hNm', hνm]
    refine le_trans (le_of_eq (by ring)) (key.trans ?_)
    rw [hKvP, one_add_mul]
    exact le_add_of_nonneg_left hLv0
  have hLgG1 : 1 ≤ LgG := by rw [hLgG]; linarith only [hKRdG1, hL0, hb0']
  have hLgG0 : 0 ≤ LgG := le_trans zero_le_one hLgG1
  have hLvG0' : 0 ≤ KvG * (LvGrow Cg T m * RndGrow Cg T n m) := by positivity
  have hA := timeReg_layer_nodeVel_ring_aux_assemble (T.cwt m) (fun s ↦ T.pl.uL m s 0) (T.pl.tIn m)
      t₁ t₁' (T.pl.t m) T.pl.Tstar
    (Cχ * T.pl.varpiS (m - 1)) Lg LgG (KvP * LvPin Cg T m)
      (KvG * (LvGrow Cg T m * RndGrow Cg T n m)) (n + 1) htIn0 ht₁lt ht₁t₁' hzone htmT
    (by positivity) hLg0 hLgG0 hLvP0 hLvG0' hvan hcs hus hcr hwinP hwinG
  set Mx := max (max Cχ Kn) (max KvP KvG)
  have hMxC : Cχ ≤ Mx := le_max_of_le_left (le_max_left _ _)
  have hMxK : Kn ≤ Mx := le_max_of_le_left (le_max_right _ _)
  have hMxP : KvP ≤ Mx := le_max_of_le_right (le_max_left _ _)
  have hMxG : KvG ≤ Mx := le_max_of_le_right (le_max_right _ _)
  have hMx1 : (1 : ℝ) ≤ Mx := hKn.trans hMxK
  have hR0 : 0 ≤ Rnd Cg T n m := le_trans zero_le_one hRnd1
  have hRG0 : 0 ≤ RndGrow Cg T n m := le_trans zero_le_one hRG1
  have hRd0 : 0 ≤ (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m) :=
    le_trans zero_le_one hRd1
  have hRdG0 : 0 ≤ (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m) :=
    le_trans zero_le_one hRdG1
  have hLsle : ∀ x r : ℝ, 0 ≤ r → 0 ≤ x + r →
      2 * (Cχ * T.pl.varpiS (m - 1) + (x + Kn * (x + r))) ≤
        4 * Mx * (x + r + T.pl.varpiS (m - 1)) := fun x r hr hxr ↦ by
    have e1 := mul_le_mul_of_nonneg_right hMxC hϖ.le
    have e2 := mul_le_mul_of_nonneg_right hMxK hxr
    linarith only [e1, e2, le_mul_of_one_le_left hxr hMx1,
      mul_nonneg (zero_le_one.trans hMx1) hϖ.le, hr, hϖ.le, hxr]
  have hLs'ge : RndGrow Cg T n m ≤ 2 * (Cχ * T.pl.varpiS (m - 1) + LgG) := by
    rw [hLgG]
    have h1 : RndGrow Cg T n m ≤ Kn * RndGrow Cg T n m := le_mul_of_one_le_left hRG0 hKn
    have h2 : 0 ≤ Cχ * T.pl.varpiS (m - 1) := by positivity
    linarith only [hKRGRd, hL0, hb0', h1, h2, hRG0]
  refine ⟨2 * (Cχ * T.pl.varpiS (m - 1) + Lg), 2 * (Cχ * T.pl.varpiS (m - 1) + LgG),
      KvP * LvPin Cg T m, KvG * LvGrow Cg T m,
    ?_, ?_, hLvP0, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ Cχ * T.pl.varpiS (m - 1) := by positivity
    linarith
  · have : 0 ≤ Cχ * T.pl.varpiS (m - 1) := by positivity
    linarith
  · rw [hLg]; exact hLsle _ _ hR0 hRd0
  · rw [hLgG]; exact hLsle _ _ hRG0 hRdG0
  · have h2 : Mx ≤ 4 * Mx := by linarith only [hMx1]
    exact mul_le_mul_of_nonneg_right (hMxP.trans h2) hPin0
  · have h2 : Mx ≤ 4 * Mx := by linarith only [hMx1]
    exact mul_le_mul_of_nonneg_right (hMxG.trans h2) hGrow0
  · intro j' hj' t ht htIn
    obtain ⟨hPk, hGk⟩ := hA j' hj' t ht htIn
    refine ⟨hPk, fun hlt ↦ (hGk hlt).trans ?_⟩
    have hCϖ0 : 0 ≤ Cχ * T.pl.varpiS (m - 1) := by positivity
    have h0 : 0 ≤ (2 * (Cχ * T.pl.varpiS (m - 1) + LgG)) ^ j' :=
      pow_nonneg (by linarith only [hCϖ0, hLgG1]) _
    have hKL : 0 ≤ KvG * LvGrow Cg T m := by positivity
    calc (2 * (Cχ * T.pl.varpiS (m - 1) + LgG)) ^ j' * (KvG * (LvGrow Cg T m * RndGrow Cg T n m))
        = (2 * (Cχ * T.pl.varpiS (m - 1) + LgG)) ^ j' * RndGrow Cg T n m *
          (KvG * LvGrow Cg T m) := by ring
      _ ≤ (2 * (Cχ * T.pl.varpiS (m - 1) + LgG)) ^ j' * (2 * (Cχ * T.pl.varpiS (m - 1) + LgG)) *
          (KvG * LvGrow Cg T m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLs'ge h0) hKL
      _ = (2 * (Cχ * T.pl.varpiS (m - 1) + LgG)) ^ (j' + 1) * (KvG * LvGrow Cg T m) := by
        rw [pow_succ]

end SolutionConstruction
end Ring
end EulerBlowup
