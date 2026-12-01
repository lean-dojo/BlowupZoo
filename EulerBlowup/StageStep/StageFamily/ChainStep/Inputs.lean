/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.Layer.Stage.NodeLip
import EulerBlowup.StageStep.NextStage.NodeBackgrounds
import EulerBlowup.StageStep.NextStage.NodeRows
import EulerBlowup.StageStep.NextStage.OlderLayerInputs
import EulerBlowup.StageStep.NextStage.RunDressed
import EulerBlowup.StageStep.NextStage.StandingFacts
import EulerBlowup.StageStep.NextStage.StandingFacts.AngleBound

public import EulerBlowup.StageStep.StageFamily.ChainStep.Hessian

/-!
# Inputs to the ring Theorem H

We collect the hypotheses of the ring Theorem H at a time of a run. The velocity of the new layer is
Lipschitz near the centre (`hCH_of_chain_at_aux_vlip`) and the three Hessian bounds along node
segments hold (`hCH_of_chain_at_aux_hessAt`). The thresholds, gauges, base bounds, speed and phase
are read from the stage hypotheses (`hCH_of_chain_at_aux_feedA`), and the Hessian bounds hold at
every time of the run under the stage records (`hCH_of_chain_at_aux_feedB`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer

/-- Arithmetic for the Taylor remainders: `N^(-2+2β) P ≤ N^(-2+9β/4)` and the second-order
remainders `8 G³ x L` stay below `1/4` for offsets `x ≤ N^(-2+2β) P`. -/
theorem hCH_of_chain_at_aux_T12arith (N β Gr Gn L : ℝ) (hN : 0 < N) (hlog : 4 ≤ Real.log N)
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 80)
    (hGr0 : 0 ≤ Gr) (hGr : Gr ≤ N ^ (β / 4)) (hGn : Gn ≤ N ^ (β / 4)) (hL0 : 0 ≤ L) (hL : L ≤ 1.2) :
    (N ^ (-2 + 2 * β) * Gn ≤ N ^ (-2 + 9 / 4 * β)) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ N ^ (-2 + 2 * β) * Gn → 8 * Gr ^ 3 * x * L ≤ 1 / 4) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ N ^ (-2 + 9 / 4 * β) →
      8 * Gr ^ 3 * x ≤ 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * β)) := by
  have hA : 0 ≤ N ^ (β / 4) := Real.rpow_nonneg hN.le _
  have hB : 0 ≤ N ^ (-2 + 2 * β) := Real.rpow_nonneg hN.le _
  have hC : 0 ≤ N ^ (-2 + 9 / 4 * β) := Real.rpow_nonneg hN.le _
  have hrad : N ^ (-2 + 2 * β) * Gn ≤ N ^ (-2 + 9 / 4 * β) := by
    refine (mul_le_mul_of_nonneg_left hGn hB).trans (le_of_eq ?_)
    rw [← Real.rpow_add hN]; congr 1; ring
  have hN1 : 1 ≤ N := not_lt.mp fun h ↦ by
    have := Real.log_neg hN h
    linarith
  have hNβ : N ^ (-2 + 3 * β) ≤ 1 / 50 := by
    have h1 : N ^ (-2 + 3 * β) ≤ N ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h3 : Real.exp 4 ≤ N := by
      calc Real.exp 4 ≤ Real.exp (Real.log N) := Real.exp_le_exp.2 hlog
        _ = N := Real.exp_log hN
    have h4 : (50 : ℝ) ≤ Real.exp 4 := by cega
    have h50 : (50 : ℝ) ≤ N := h4.trans h3
    exact h1.trans (by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h50)
  have hG3 : Gr ^ 3 ≤ (N ^ (β / 4)) ^ 3 := pow_le_pow_left₀ hGr0 hGr 3
  have hprod : (N ^ (β / 4)) ^ 3 * (N ^ (-2 + 2 * β) * N ^ (β / 4)) = N ^ (-2 + 3 * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_add hN, ← Real.rpow_add hN]
    congr 1; push_cast; ring
  refine ⟨hrad, fun x hx0 hx ↦ ?_, fun x hx0 hx ↦ ?_⟩
  · have hx' : x ≤ N ^ (-2 + 2 * β) * N ^ (β / 4) := hx.trans (mul_le_mul_of_nonneg_left hGn hB)
    have h1 : 8 * Gr ^ 3 * x ≤ 8 * (N ^ (β / 4)) ^ 3 * (N ^ (-2 + 2 * β) * N ^ (β / 4)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hG3 (by norm_num)) hx' hx0
        (mul_nonneg (by norm_num) (pow_nonneg hA 3))
    have h2 :=
      mul_le_mul h1 hL hL0 (mul_nonneg
          (mul_nonneg (by norm_num) (pow_nonneg hA 3)) (mul_nonneg hB hA))
    refine h2.trans ?_
    rw [show (8 : ℝ) * (N ^ (β / 4)) ^ 3 * (N ^ (-2 + 2 * β) * N ^ (β / 4)) * 1.2 =
        9.6 * ((N ^ (β / 4)) ^ 3 * (N ^ (-2 + 2 * β) * N ^ (β / 4))) by ring,
      hprod]
    linarith
  · have hG3nn : 0 ≤ Gr ^ 3 := pow_nonneg hGr0 3
    nlinarith [hx, hG3nn, hx0, hC]

/-- From `√(κ A) ≤ L ≤ L'` with `A ≥ 1`, and `2x ≤ log N` with `x ≥ 4`: `κ ≤ L'²` and `e⁶ ≤ N`. -/
theorem hCH_of_chain_at_aux_sigwArith (κ A L L' Nn x : ℝ) (hκ : 0 < κ) (hA : 1 ≤ A)
    (h : Real.sqrt (κ * A) ≤ L) (hL : 0 ≤ L)
    (hLL : L ≤ L') (hNn : 0 < Nn) (h2 : 2 * x ≤ Real.log Nn) (h4 : 4 ≤ x) : κ ≤ L' ^ 2 ∧
    Real.exp 6 ≤ Nn := by
  refine ⟨?_, ?_⟩
  · have h2' : κ ≤ κ * A := le_mul_of_one_le_right hκ.le hA
    have h4' : κ * A ≤ L ^ 2 := by
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (mul_nonneg hκ.le (zero_le_one.trans hA))] at hh
    exact h2'.trans (h4'.trans (pow_le_pow_left₀ hL hLL 2))
  · have h8 : (6 : ℝ) ≤ Real.log Nn := by linarith
    calc Real.exp 6 ≤ Real.exp (Real.log Nn) := Real.exp_le_exp.2 h8
      _ = Nn := Real.exp_log hNn

/-- Lipschitz form of the velocity of layer `k + 1` near the centre: for offsets `‖δ‖ ≤ N^(-2+9β/4)`
the velocity minus its value at 0 and the shear `ω ξ̂^⊥⟨ξ̂, δ⟩` is at most a gauge times
`N^(-3β/2) ‖δ‖ + N^(1+β/2) ‖δ‖²`, with `|ω| ≤ 6 N^(β/2) P · ...`. -/
private theorem hCH_of_chain_at_aux_vlip {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (Cr : ℝ → ℝ) (T T' : TowerData g κc Pr) (k : ℕ) (w : ℝ)
    (htIn : T'.pl.tIn (k + 1) = T.pl.t k)
    (hCr0 : 0 ≤ Cr (T'.pl.P (k + 1)).β)
    (hthr' : NvlNthrRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀
      hχ ≤ (T'.pl.P (k + 1)).N)
    (hpde : T'.StagePDEAtRing Cr (k + 1) w) (hreal : T'.RealisedAtRing K χ₀ (k + 1) w) :
    ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w),
      T'.IsKinOnRing (k + 1) w R →
      (∀ u ∈ Icc (T.pl.t k) w, ∀ x : R2, T'.pl.uL (k + 1) u x =
        Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u (x - T'.nodeRel (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) w, ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0‖ ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
            (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + 3 / 2 * (T'.pl.P (k + 1)).β)) ∧
        (∀ u ∈ Icc (T.pl.t k) w, ∀ δ : R2, ‖δ‖ ≤
          T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
          |inner ℝ ((‖R.xi (T'.pl.P (k + 1)).N u‖)⁻¹ • R.xi (T'.pl.P (k + 1)).N u)
            (Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ)| ≤
          NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ (-2 + (T'.pl.P (k + 1)).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.t k) w, |ωk1 u| ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
              T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) *
            (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T.pl.t k) w, ∀ δ : R2, ‖δ‖ ≤
              T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
            ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ -
              Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight
                  (innerSL ℝ (Tower.unitVec (T'.pl.xi (k + 1) u)))
                  (Layer.perp (Tower.unitVec (T'.pl.xi (k + 1) u))) δ‖ ≤
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
                (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
                  Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
                  (Cr (T'.pl.P (k + 1)).β) χ₀ hχ) *
                (T'.pl.N (k + 1) ^ (-(3 / 2 * (T'.pl.P (k + 1)).β)) * ‖δ‖ +
                  T'.pl.N (k + 1) ^ (1 + (T'.pl.P (k + 1)).β / 2) * ‖δ‖ ^ 2))) := by
  intro R hKin
  classical
  have h4 := stage_nodeVel_lipschitz_ring K hK χ₀ hχ T' Cr (k + 1) w (by omega) hCr0
      hthr' hpde R hKin
  simp only [Nat.add_sub_cancel] at h4
  rw [htIn] at h4
  obtain ⟨R₀, hKin₀, hAmp, Kc, hRec, -, -⟩ := hpde
  simp only [Nat.add_sub_cancel] at hRec
  have hNm : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by rfl
  have hNpos : 0 < (T'.pl.P (k + 1)).N := (T'.pl.P (k + 1)).N_pos
  have hκ : 0 < κc := hRec.gauge.kappa.1
  have hCrm : max (Cr (T'.pl.P (k + 1)).β) 0 = Cr (T'.pl.P (k + 1)).β := max_eq_left hCr0
  have hGL : T'.gaugeL Cr (k + 1) = (T'.pl.P (k + 1)).gauge (max (Cr (T'.pl.P (k + 1)).β) 0) := by
    rw [hCrm]; rfl
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Layer.vLayer_nodeLip_struct_ring g K hK Pr (T'.pl.P (k + 1)).β (max (Cr (T'.pl.P (k + 1)).β) 0)
      (le_max_right (Cr (T'.pl.P (k + 1)).β) 0) χ₀ hχ))
  have h := hspec (T'.pl.P (k + 1)) rfl hthr' R₀ Kc (T'.pl.N k)
    (Layer.targets_ring_s_cyl_8_aux_recipeMono _ R₀ Kc _ (le_max_left _ 0) hRec) hAmp
  have hcong₀ := layerR_congr_of_isKinOnRing K T' (k + 1) w (T'.pl.N k) χ₀ R₀ R hKin₀ hKin
  obtain ⟨R₁, hKin₁, -, -, huL, -⟩ := hreal
  simp only [Nat.add_sub_cancel] at huL
  have hcong₁ := layerR_congr_of_isKinOnRing K T' (k + 1) w (T'.pl.N k) χ₀ R₁ R hKin₁ hKin
  set NC : ℝ := NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ
  refine ⟨?_, ?_, ?_, h4⟩
  · intro u hu x
    have huI : u ∈ Icc (T'.pl.tIn (k + 1)) w := by rw [htIn]; exact hu
    rw [huL u huI x]
    exact (hcong₁ u huI (x - T'.nodeRel (k + 1) u)).2.2.1
  · intro u hu
    have huI : u ∈ Icc (T'.pl.tIn (k + 1)) w := by rw [htIn]; exact hu
    have hu' : u ∈ Icc (T'.nbg (k + 1) w).tIn (T'.nbg (k + 1) w).τ := huI
    obtain ⟨-, hr2, -, -⟩ := h u hu'
    rw [← (hcong₀ u huI 0).2.2.1]
    refine hr2.trans ?_
    have hx0 : 0 ≤ NC * Real.log (T'.pl.P (k + 1)).N ^ NC *
        ((T'.pl.P (k + 1)).N ^ (T'.pl.P (k + 1)).β *
        (T'.pl.P (k + 1)).gauge (max (Cr (T'.pl.P (k + 1)).β) 0)) * (T'.pl.P (k + 1)).N ^ (-2 +
          (T'.pl.P (k + 1)).β) :=
      (norm_nonneg _).trans hr2
    rw [hNm, hGL]
    have hprod : (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 2) * (T'.pl.P (k + 1)).N ^
        (-2 + 3 / 2 * (T'.pl.P (k + 1)).β) =
        (T'.pl.P (k + 1)).N ^ (T'.pl.P (k + 1)).β * (T'.pl.P (k + 1)).N ^
          (-2 + (T'.pl.P (k + 1)).β) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; ring_nf
    calc NC * Real.log (T'.pl.P (k + 1)).N ^ NC * ((T'.pl.P (k + 1)).N ^ (T'.pl.P (k + 1)).β *
          (T'.pl.P (k + 1)).gauge (max (Cr (T'.pl.P (k + 1)).β) 0)) * (T'.pl.P (k + 1)).N ^ (-2 +
            (T'.pl.P (k + 1)).β)
        ≤ 6 * (NC * Real.log (T'.pl.P (k + 1)).N ^ NC * ((T'.pl.P (k + 1)).N ^ (T'.pl.P (k + 1)).β *
          (T'.pl.P (k + 1)).gauge (max (Cr (T'.pl.P (k + 1)).β) 0)) * (T'.pl.P (k + 1)).N ^ (-2 +
            (T'.pl.P (k + 1)).β)) := by linarith
      _ = 6 * (NC * Real.log (T'.pl.P (k + 1)).N ^ NC * (T'.pl.P (k + 1)).gauge
          (max (Cr (T'.pl.P (k + 1)).β) 0)) *
          ((T'.pl.P (k + 1)).N ^ (T'.pl.P (k + 1)).β * (T'.pl.P (k + 1)).N ^
            (-2 + (T'.pl.P (k + 1)).β)) := by ring
      _ = 6 * (NC * Real.log (T'.pl.P (k + 1)).N ^ NC * (T'.pl.P (k + 1)).gauge
          (max (Cr (T'.pl.P (k + 1)).β) 0)) *
          ((T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 2) * (T'.pl.P (k + 1)).N ^
            (-2 + 3 / 2 * (T'.pl.P (k + 1)).β)) := by rw [hprod]
      _ = NC * Real.log (T'.pl.P (k + 1)).N ^ NC * 6 *
          ((T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 2) *
          (T'.pl.P (k + 1)).gauge (max (Cr (T'.pl.P (k + 1)).β) 0)) * (T'.pl.P (k + 1)).N ^ (-2 +
            3 / 2 * (T'.pl.P (k + 1)).β) := by ring
  · intro u hu δ hδ
    have huI : u ∈ Icc (T'.pl.tIn (k + 1)) w := by rw [htIn]; exact hu
    have hu' : u ∈ Icc (T'.nbg (k + 1) w).tIn (T'.nbg (k + 1) w).τ := huI
    obtain ⟨-, -, hr3, -⟩ := h u hu'
    rw [hNm] at hδ
    have hxi : R.xi (T'.pl.P (k + 1)).N u = R₀.xi (T'.pl.P (k + 1)).N u := by
      change (T'.pl.P (k + 1)).N • R.xiN u = (T'.pl.P (k + 1)).N • R₀.xiN u
      rw [← hKin.xiN_eq u huI, ← hKin₀.xiN_eq u huI]
    rw [hxi, ← (hcong₀ u huI δ).2.2.1]
    refine (hr3 δ hδ).trans ?_
    have hx0 : 0 ≤ NC * Real.log (T'.pl.P (k + 1)).N ^ NC *
        ((T'.pl.P (k + 1)).N ^ (T'.pl.P (k + 1)).β *
        (T'.pl.P (k + 1)).gauge (max (Cr (T'.pl.P (k + 1)).β) 0)) *
          (T'.pl.P (k + 1)).N ^ (-2 : ℝ) :=
      (abs_nonneg _).trans (hr3 δ hδ)
    rw [hNm, hGL]
    have hprod : (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 2) * (T'.pl.P (k + 1)).N ^
        (-2 + (T'.pl.P (k + 1)).β / 2) =
        (T'.pl.P (k + 1)).N ^ (T'.pl.P (k + 1)).β * (T'.pl.P (k + 1)).N ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; ring_nf
    calc NC * Real.log (T'.pl.P (k + 1)).N ^ NC * ((T'.pl.P (k + 1)).N ^ (T'.pl.P (k + 1)).β *
          (T'.pl.P (k + 1)).gauge (max (Cr (T'.pl.P (k + 1)).β) 0)) * (T'.pl.P (k + 1)).N ^ (-2 : ℝ)
        ≤ 6 * (NC * Real.log (T'.pl.P (k + 1)).N ^ NC * ((T'.pl.P (k + 1)).N ^ (T'.pl.P (k + 1)).β *
          (T'.pl.P (k + 1)).gauge (max (Cr (T'.pl.P (k + 1)).β) 0)) * (T'.pl.P (k + 1)).N ^ (-2 :
            ℝ)) := by linarith
      _ = 6 * (NC * Real.log (T'.pl.P (k + 1)).N ^ NC * (T'.pl.P (k + 1)).gauge
          (max (Cr (T'.pl.P (k + 1)).β) 0)) *
          ((T'.pl.P (k + 1)).N ^ (T'.pl.P (k + 1)).β * (T'.pl.P (k + 1)).N ^ (-2 : ℝ)) := by ring
      _ = 6 * (NC * Real.log (T'.pl.P (k + 1)).N ^ NC * (T'.pl.P (k + 1)).gauge
          (max (Cr (T'.pl.P (k + 1)).β) 0)) *
          ((T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 2) * (T'.pl.P (k + 1)).N ^
            (-2 + (T'.pl.P (k + 1)).β / 2)) := by rw [hprod]
      _ = NC * Real.log (T'.pl.P (k + 1)).N ^ NC * 6 *
          ((T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 2) *
          (T'.pl.P (k + 1)).gauge (max (Cr (T'.pl.P (k + 1)).β) 0)) * (T'.pl.P (k + 1)).N ^ (-2 +
            (T'.pl.P (k + 1)).β / 2) := by ring

/-- For a ring tower `T` in the reduced state through stage `k`, a continuation `T'` of `T` has
nonincreasing exponents `β_m ≤ β_{m-1}` for `2 ≤ m ≤ k`: `β_{m-1}` is `β_m` times a power of 2
(`StateCore.beta_dyadic`). -/
private theorem beta_le_beta_pred_of_stateRed {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {T T' : TowerData g κc Pr} {Cg : ℝ → ℝ} {k : ℕ} (hS : T.StateRed Cg k)
    (hag : T.pl.AgreesUpTo T'.pl k) :
    ∀ m, 2 ≤ m → m ≤ k → (T'.pl.P m).β ≤ (T'.pl.P (m - 1)).β := by
  intro m hm2 hmk
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hag hS.t_mono
  rw [(hsc m hmk).2.2.1, (hsc (m - 1) (by omega)).2.2.1]
  obtain ⟨_, -, e, he⟩ := hS.beta_dyadic (m - 1) m (by omega) (by omega) hmk
  have h2 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have hβm : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  rw [he]; nlinarith

/-- For a ring tower `T` in the reduced state through stage `k`, a continuation `T'` of `T` has
`N_{m-1} ≤ (log N_m / (2 β_m)) ^ (4 / β_{m-1})` for `2 ≤ m ≤ k` (`StateCore.S7_gauge`). -/
private theorem N_pred_le_of_stateRed {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {T T' : TowerData g κc Pr} {Cg : ℝ → ℝ} {k : ℕ} (hS : T.StateRed Cg k)
    (hag : T.pl.AgreesUpTo T'.pl k) :
    ∀ m, 2 ≤ m → m ≤ k → T'.pl.N (m - 1) ≤ (Real.log (T'.pl.N m) / (2 * (T'.pl.P m).β)) ^
      (4 / (T'.pl.P (m - 1)).β) := by
  intro m hm2 hmk
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hag hS.t_mono
  have h := (hS.S7_gauge (m - 1) (by omega) (by omega)).2.1
  rw [show m - 1 + 1 = m by omega] at h
  rw [(hsc (m - 1) (by omega)).2.2.2.1, (hsc m hmk).2.2.2.1, (hsc m hmk).2.2.1,
      (hsc (m - 1) (by omega)).2.2.1]; exact h

/-- The three Hessian bounds along node segments used by the node rows: for `Vlt m` from the centre
to node `m`, for `Vlt (m - 1)` between consecutive nodes, and for the velocity of layer `m - 1` from
the centre to node `m`. -/
theorem hCH_of_chain_at_aux_hessAt {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hCrCn : ∀ β : ℝ, Cr β ≤ Cn β) (hCn3 : ∀ β : ℝ, 3 * Cr β + 4 ≤ Cn β)
    (hslackCn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.gaugeL Cn j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4))
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁)
    (hlamR : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hlogN4' : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j))
    (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) w, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T
      T' k s ∧ StageCarried Cn T T' k s) :
    (∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      (DifferentiableAt ℝ (T'.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x‖ ≤ T'.gaugeL Cn m) ∧
      (DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤ T'.gaugeL Cn m)) ∧
    (∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w,
      (∀ x ∈ segment ℝ (T'.nodeRel (m - 1) u) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.Vlt (m - 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x‖ ≤ T'.gaugeL Cn (m - 1)) ∧
      (∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.pl.uL (m - 1) u) x ∧
      DifferentiableAt ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x‖ ≤ T'.gaugeL Cn m)) := by
  have hrunW : ∀ w ∈ Icc (T.pl.t k) t₁, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'
      k c βnext Λnext aPrevNext w :=
    Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun hD.state.1.t_mono.monotoneOn
      hD.state.1.t_zero
  have hregW : ∀ w ∈ Icc (T.pl.t k) t₁, T'.RunRegular k w := fun w hw ↦ hreg.mono hw.2
  have hNsq : ∀ n, 1 ≤ n → n ≤ k → T'.pl.N n ^ 2 ≤ T'.pl.N (n + 1) :=
    hD.state.1.N_sq_le_succ hrun.1.pl hlamR.2.1
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j :=
    hD.nStar_le_N_succ hrun.1.pl hrun.2.1 hlamR.1
  have hslackCnA : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.gaugeL Cn m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4) :=
    fun m hm hmk ↦ hslackCn T' m hm (hNst m hm hmk)
  have hslackCrA : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.gaugeL Cr m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4) :=
    fun m hm hmk ↦ (T'.gaugeL_le_gaugeL (m := m) (by omega) (by linarith [hlogN4' m hm hmk])
      (hCrCn _)).trans (hslackCnA m hm hmk)
  have hβmono : ∀ m, 2 ≤ m → m ≤ k → (T'.pl.P m).β ≤ (T'.pl.P (m - 1)).β :=
    beta_le_beta_pred_of_stateRed hD.state.1 hrun.1.pl
  have hNsq2 : ∀ m, 2 ≤ m → m ≤ k → T'.pl.N (m - 1) ^ 2 ≤ T'.pl.N m := fun m hm2 hmk ↦ by grind
  have htInmono : ∀ m, 2 ≤ m → m ≤ k → T'.pl.tIn (m - 1) ≤ T'.pl.tIn m :=
    fun m hm2 hmk ↦ hreg.tIn_mono (m - 1) m (by omega) (by omega)
  have hS7b : ∀ m, 2 ≤ m → m ≤ k → T'.pl.N (m - 1) ≤ (Real.log (T'.pl.N m) / (2 * (T'.pl.P m).β)) ^
      (4 / (T'.pl.P (m - 1)).β) :=
    N_pred_le_of_stateRed hD.state.1 hrun.1.pl
  have hHessW : ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u) →
      ((∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
          DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
          ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤ T'.gaugeL Cn m) ∧
        (∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w,
          ∀ x ∈ segment ℝ (T'.nodeRel (m - 1) u) (T'.nodeRel m u),
          DifferentiableAt ℝ (T'.Vlt (m - 1) u) x ∧
          DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x ∧
          ‖fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x‖ ≤ T'.gaugeL Cn (m - 1))) ∧
      (∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
          DifferentiableAt ℝ (T'.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m u)) x ∧
          ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x‖ ≤ T'.gaugeL Cn m) ∧
      (∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
          DifferentiableAt ℝ (T'.pl.uL (m - 1) u) x ∧
          DifferentiableAt ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x ∧
          ‖fderiv ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x‖ ≤ T'.gaugeL Cn m) := by
    intro w hw hcar hrows
    have hpdeA : ∀ m, 1 ≤ m → m ≤ k → T'.StagePDEAtRing Cr m w :=
      fun m hm hmk ↦ ((hrows w ⟨hw.1, le_rfl⟩).1 m hm hmk).1
    have hdistA : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ‖T'.nodeRel m u‖ ≤
        T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m :=
      fun m hm hmk u hu ↦ ((hcar w ⟨hw.1, le_rfl⟩).2.1 m hm hmk).dist u hu
    have hOB := olderBackground_C2_along_run_of_rows (hD := hD) (hNR := hNR) (c := c) (T' := T')
        (t₁ := w) (hrun := hrunW w hw) (hB' := hB')
      (hreg := hregW w hw) (hcar := hcar) (hpre := hrows) (hlam := hlamR) (hlogN4 := hlogN4')
    have hV := hCH_of_chain_at_aux_hessV Cr Cn T' k w (fun m hm hmk ↦
        hOB m hm (by omega) (fun h ↦ absurd h (by omega)))
      hdistA (fun m hm hmk ↦ hslackCnA m hm (by omega)) hCn3 (fun m hm hmk ↦
        hlogN4' m hm (by omega)) hNsq2 hβmono htInmono
    refine ⟨hV, fun m hm hmk ↦ ?_, fun m hm2 hmk ↦ ?_⟩
    · exact hCH_of_chain_at_aux_hessGam2 Cr Cn T' m w hm (hpdeA m hm hmk) (hdistA m hm hmk) (hCn3 _)
        (hslackCnA m hm (by omega)) (hslackCrA m hm (by omega)) (hlogN4' m hm (by omega))
    · exact hCH_of_chain_at_aux_hessU Cr Cn T' m w hm2 (hpdeA m (by omega) hmk)
          (hpdeA (m - 1) (by omega) (by omega))
        (hdistA m (by omega) hmk) (hdistA (m - 1) (by omega) (by omega)) (htInmono m hm2 hmk)
        (hslackCnA m (by omega) (by omega)) (hslackCnA (m - 1) (by omega) (by omega))
        (hslackCrA m (by omega) (by omega)) (hslackCrA (m - 1) (by omega) (by omega))
        (hNsq2 m hm2 hmk) (hβmono m hm2 hmk) (hlogN4' m (by omega) (by omega))
          (hlogN4' (m - 1) (by omega) (by omega))
        hD.cg hCn3 (hS7b m hm2 hmk)
  have hcarW : ∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s := fun s hs ↦ (hrec s hs).2
  have H := hHessW w hw hcarW (fun u hu ↦ ⟨(hrec u hu).1.2.2.1, (hrec u hu).1.2.2.2.1⟩)
  obtain ⟨⟨hV, hP⟩, hG, hU⟩ := H
  exact ⟨fun m hm hmk u hu x hx ↦ ⟨hG m hm hmk u hu x hx, hV m hm hmk u hu x hx⟩,
    fun m hm2 hmk u hu ↦ ⟨fun x hx ↦ hP m hm2 hmk u hu x hx, fun x hx ↦ hU m hm2 hmk u hu x hx⟩⟩

section StageLrChain

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext : ℝ)
  (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
    (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
  (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
  (hlam : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ),
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
    NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) ∧
    T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
    Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
    T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
    5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
  (CM : ℕ → ℝ)
  (hthr : RingThresholdHyps κc Pr K hK χ₀ hχ η NStar Cr Cn Cε En EnFloor b CM)
  (hhalf : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j →
    T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
  (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
  (hR : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ),
    T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
    T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
    (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) →
    t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
      3.75 / (T.pl.steerSched (k + 1) *
        (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
    ∀ s ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ s → aPrev' = T'.pl.frakAman k) →
    (∀ s' ∈ Icc (T.pl.t k) s, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
      s' ∧ StageCarried Cn T T' k s') →
    TowerEstimates.TowerData.ClassFacts T'.pl k s → WindowsEvalRing Cn T'.pl k s)
  (pn : LayerParams) (hpnβ : pn.β = βnext) (hpnΛ : pn.Λ = Λnext)
  (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
    pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
  (c : Tower.ControlMember Tower.flatScheme)

include hK hχ hD hNR hlam hthr hhalf hlogN4 hR hpnβ hpnΛ hpa

set_option maxHeartbeats 800000 in
-- 326191 heartbeats: 15 `omega`, 7 `linarith`, 6 `simp`; 339-line proof, 184-line statement
/-- First batch of inputs to the ring Theorem H at a time of the run, read from the stage
hypotheses: thresholds, gauges, base bounds, speed and phase of the centre, the `ψ₀` gauges, window
lengths `w - t_in(j) ≤ 2 log N_j`, the core size condition and the steering jet constant. -/
theorem hCH_of_chain_at_aux_feedA
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁)
    (hlenS : t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)))) :
    ∃ (ρ μB LO LI : ℝ),
      (NStar pn.β ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
      (∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T.pl.t k) t₁, T'.cwt m u = 1) ∧
      (t₁ - T.pl.t k ≤ 2) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.gaugeL Cn j / 2) ∧
      (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β) ∧
      (Tower.StageCond T.pl T'.pl k (T.pl.t k) ∧ StageCarried Cn T T' k (T.pl.t k) ∧
        TowerEstimates.TowerData.ClassFacts T'.pl k (T.pl.t k) ∧
        T'.LnodeGrow En (k + 1) (T'.pl.tIn (k + 1)) (T.pl.t k) ∧
        T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) (T.pl.t k)) ∧
      (0 < ρ) ∧
      (∀ y : R2, ‖y‖ ≤ ρ → Pr.f y = 1) ∧
      (3 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ≤ ρ * b.ell0 ∧
        2 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)) ≤ g.R₀ / 2) ∧
      (16 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * (1 + t₁) ≤ T'.gaugeL Cn 1) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Ico (T.pl.t k) w, StageCarried Cn T T' k s) → Tower.StageCond T.pl T'.pl k w →
        (T'.pl.manStart (k + 1) ≤ w → pn.aPrev = T'.pl.frakAman k) →
        (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
        ∀ t' ∈ Icc (T.pl.t k) w, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
        (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| ≤ 1.35 * T'.pl.psi0 (k + 1))) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
        (T'.pl.manStart (k + 1) ≤ w → pn.aPrev = T'.pl.frakAman k) →
        (∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0) →
        ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) w) →
        (∀ u ∈ Icc (T.pl.t k) w, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6) →
        (T'.pl.manStart (k + 1) ≤ w → ∀ u ∈ Ioo (T.pl.t k) w, HasDerivAt (T'.pl.Omega k)
        (κc * T'.pl.Agrad k u * Real.sin (T'.pl.tauTilt k u) *
          ((T'.nbg k u).kappaC u / (κc * T'.conjFactor k u))) u) →
        (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
        ∀ t' ∈ Icc (T.pl.t k) w, 0 ≤ T'.pl.Omega k t' ∧
        T'.pl.Omega k t' ≤ 3.0 * T'.pl.sigmaFlat k) ∧
      (0 ≤ LO) ∧
      (0 ≤ LI) ∧
      (LO ≤ 4) ∧
      (LI ≤ 12 / (T'.pl.P (k + 1)).psi0) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
        ∀ u ∈ Icc (T.pl.t k) w, (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|) *
          (w - T.pl.t k) ≤ LO) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
        TowerEstimates.TowerData.ClassFacts T'.pl k w →
        (∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0) →
        ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) w) →
        ContinuousOn (T'.conjFactor k) (Icc (T.pl.t k) w) →
        ∃ Λk : ℝ → ℝ, Λk (T.pl.t k) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t k) w) ∧
        (∀ u ∈ Icc (T.pl.t k) w, HasDerivWithinAt Λk |T'.conjFactor k u *
          T'.pl.Omega k u| (Icc (T.pl.t k) w) u) ∧ Λk w ≤ LI) ∧
      ((T'.epsJRing Cε k * T'.pl.sigmaFlat k + 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^
        (-2 + 9 / 4 * (T'.pl.P k).β)) *
        (t₁ - T.pl.t k) * (T'.pl.P k).gammaStar ≤ 1 / 2) ∧
      ((2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k +
        16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β)) *
        (t₁ - T.pl.t k) * (1 + LO + LI) * (T'.pl.P k).gammaStar ≤ 1 / 16) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
        T.pl.t k < w → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
        ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w),
          T'.IsKinOnRing (k + 1) w R →
        (∀ u ∈ Icc (T.pl.t k) w, ∀ x : R2, T'.pl.uL (k + 1) u x =
          Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u (x - T'.nodeRel (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) w, ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0‖ ≤
        NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
          Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
          (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
        6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) * T'.pl.N (k + 1) ^
          (-2 + 3 / 2 * (T'.pl.P (k + 1)).β)) ∧
        (∀ u ∈ Icc (T.pl.t k) w, ∀ δ : R2, ‖δ‖ ≤
          T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
        |inner ℝ ((‖R.xi (T'.pl.P (k + 1)).N u‖)⁻¹ • R.xi (T'.pl.P (k + 1)).N u)
        (Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ)| ≤
        NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
            (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
        6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) * T'.pl.N (k + 1) ^
            (-2 + (T'.pl.P (k + 1)).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
        (∀ u ∈ Icc (T.pl.t k) w, |ωk1 u| ≤
            6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
            T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) *
        (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
            Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
            (Cr (T'.pl.P (k + 1)).β) χ₀ hχ)) ∧
        (∀ u ∈ Icc (T.pl.t k) w, ∀ δ : R2, ‖δ‖ ≤
            T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
        ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ -
            Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0 -
        (ωk1 u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi (k + 1) u)))
        (Layer.perp (Tower.unitVec (T'.pl.xi (k + 1) u))) δ‖ ≤
        6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
            (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ) *
        (T'.pl.N (k + 1) ^ (-(3 / 2 * (T'.pl.P (k + 1)).β)) * ‖δ‖ +
            T'.pl.N (k + 1) ^ (1 + (T'.pl.P (k + 1)).β / 2) * ‖δ‖ ^ 2)))) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
            StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
            Tower.StageH2 T'.pl k u) →
        T.pl.t k < w →
        ∀ ts' ∈ Icc (T.pl.t k) w, ∀ u ∈ Icc (T.pl.t k) ts', HasDerivWithinAt (T'.pl.xi (k + 1))
        (-(ContinuousLinearMap.adjoint (fderiv ℝ (T'.Vlt (k + 1) u) (T'.nodeRel (k + 1) u)))
            (T'.pl.xi (k + 1) u)) (Icc (T.pl.t k) ts') u) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
            StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
            Tower.StageH2 T'.pl k u) →
        ∀ u ∈ Icc (T.pl.t k) w, (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u| *
        |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))|) * (w -
            T.pl.t k) ≤ 1 / 4) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
            StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
            Tower.StageH2 T'.pl k u) →
        ∀ u ∈ Icc (T.pl.t k) w, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k u‖ ∧
            ‖T'.pl.xiN k u‖ ≤ 6.5 / (T'.pl.P k).psi0) ∧
      ((T'.pl.P (k + 1)).psi0 ≤ (T'.pl.P k).psi0) ∧
      (t₁ - T.pl.t k ≤ T.pl.varsigma k) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
            StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
            Tower.StageH2 T'.pl k u) →
        ∀ u ∈ Icc (T.pl.t k) w, ∀ j, j < k →
        |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))| ≤
            0.7 * T'.pl.psi0 (j + 1)) ∧
      (∀ u ∈ Icc (T.pl.t k) t₁, HasFDerivAt (T'.vStS u) ((deriv T'.pl.ψ u) • Tower.Jop) 0) ∧
      (ContinuousOn (T'.pl.growth (k + 1)) (Icc (T.pl.t k) t₁)) ∧
      (ContinuousOn (fun u ↦ ‖T'.pl.xi (k + 1) u‖) (Icc (T.pl.t k) t₁)) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
            StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
            Tower.StageH2 T'.pl k u) →
        T.pl.t k < w → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
        (∀ u ∈ Icc (T.pl.t k) w, ∀ j, 1 ≤ j → j ≤ k →
            (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j u) →
        (∀ u ∈ Icc (T.pl.t k) w, T'.Lnode0 Cn 0 u) →
        ∀ ts' ∈ Ioc (T.pl.t k) w, ∀ u ∈ Icc (T.pl.t k) ts', |(T'.nbg k ts').mu u| ≤ μB ∧
            |(T'.nbg (k + 1) ts').mu u| ≤ μB) ∧
      (1 ≤ k → T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
            T'.gaugeL Cn (k + 1)) + μB ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) ∧
      (∀ u ∈ Icc 0 (T.pl.t k), ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) *
            T'.gaugeL (speedLetter En) 1 ^ 2) ∧
      (T'.gaugeL (excLetter En) 1 ≤ T'.gaugeL Cn 1 / 2) ∧
      (∀ u ∈ Icc 0 (T.pl.t k),
        |T'.basePhaseOff u| ≤ u *
            (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁, ∀ j, 1 ≤ j → j ≤ k → w - T'.pl.tIn j ≤ 2 * Real.log (T'.pl.N j)) ∧
      (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2)) ∧
      (steerSiteJetsConstR g η (T'.pl.P 1).M + b.Gbar0 + 1 ≤ T'.gaugeL En 1) := by
  obtain ⟨-, _, hhalfExc, -, -, hCrCn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hStR, hSnR,
      -, -, -, -, -, hcoreL0R, -, hL0coreR,
    hL0roomR, hμthrR, -, hthrvlR, hvlCR, hstJR⟩ := id hthr
  subst hpnβ hpnΛ
  have hlamR := hlam pn.aPrev c T' t₁ hrun
  have hrunW : ∀ w ∈ Icc (T.pl.t k) t₁, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'
      k c pn.β pn.Λ pn.aPrev w :=
    Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun hD.state.1.t_mono.monotoneOn
      hD.state.1.t_zero
  have hregW : ∀ w ∈ Icc (T.pl.t k) t₁, T'.RunRegular k w := fun w hw ↦ hreg.mono hw.2
  obtain ⟨ρ, μB, hρ, hlogN4', hcwtOld, hlen2, hera, hf1, hL0core, hL0room, hspeed0, hphase0, hψmono,
      hγ, hlife, -, -, hcoreCn, hstJ, hsteer, hcontG, hcontXi, hthrE, hmu_of⟩ :=
    chainAt_binders_of_hyps (hD := hD) (hNR := hNR) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (hB' := hB') (hreg := hreg)
      (hlam := hlamR) (hpa := hpa)
      (hlogN4T := hlogN4)
      (hlenS := hlenS) (hcoreL0R := hcoreL0R) (hL0coreR := hL0coreR) (hL0roomR := hL0roomR)
      (hμthrR := hμthrR) (hthrvlR := hthrvlR) (hvlCR := hvlCR) (hstJR := hstJR)
  have htIn_le : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m _ hmk ↦
    hD.state.1.tIn_le_t hrun.1.pl m hmk
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j :=
    hD.nStar_le_N_succ hrun.1.pl hrun.2.1 hlamR.1
  have hhalfR : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.gaugeL Cn j / 2 :=
    fun j hj1 hjk ↦ hhalf T' j hj1 hjk (hNst j hj1 hjk)
  have hhalfExcR : T'.gaugeL (excLetter En) 1 ≤ T'.gaugeL Cn 1 / 2 :=
    hhalfExc T' (hNst 1 le_rfl (by omega))
  have hCr : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β := fun β h0 h1 ↦ hD.cg β h0 h1
  obtain ⟨LO, hLOdef⟩ : ∃ LO : ℝ, LO = 4 := ⟨4, rfl⟩
  obtain ⟨LI, hLIdef⟩ : ∃ LI : ℝ, LI = 12 / (T'.pl.P (k + 1)).psi0 := ⟨_, rfl⟩
  have hLO0 : 0 ≤ LO := by rw [hLOdef]; norm_num
  have hLO : LO ≤ 4 := hLOdef.le
  have hLI : LI ≤ 12 / (T'.pl.P (k + 1)).psi0 := hLIdef.le
  have hk : 1 ≤ k := hD.hk
  obtain ⟨hκ, -, _, -, -, -, _, -, -, _, -, -, hψ0, _, -, -⟩ :=
    chainR_drive_window_aux_consts (hD := hD) (c := c) (T' := T') (t₁ := t₁) (ts := t₁)
      (hrun := hrun) (hts := ⟨hrun.2.2.2.1, le_rfl⟩)
  have hLI0 : 0 ≤ LI := by
    rw [hLIdef]; exact div_nonneg (by norm_num) (le_of_lt (by exact hψ0))
  have hpark : Tower.StageCond T.pl T'.pl k (T.pl.t k) ∧ StageCarried Cn T T' k (T.pl.t k) ∧
      TowerEstimates.TowerData.ClassFacts T'.pl k (T.pl.t k) ∧
    T'.LnodeGrow En (k + 1) (T'.pl.tIn (k + 1)) (T.pl.t k) ∧
      T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) (T.pl.t k) := by
    have hpark0 := stageCarried_at_park_ring (hD := hD) (c := c) (T' := T')
        (t₁ := t₁) (hrun := hrun)
      (hhalfExc := hhalfExcR) (hNe := hlamR.2.2.2.1)
    have hclassP : TowerEstimates.TowerData.ClassFacts T'.pl k (T.pl.t k) :=
      classFactsRing_at_park _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) K Cn T T' k c pn.β
        pn.Λ pn.aPrev t₁ hk hD.state hrun
    have htk' : T'.pl.t k = T.pl.t k := (hrun.1.pl.times k le_rfl).1
    have hLg : ∀ Cx : ℝ → ℝ, T.pl.t k < T'.pl.t (k + 1) →
        T'.LnodeGrow Cx (k + 1) (T'.pl.tIn (k + 1)) (T.pl.t k) := by
      intro Cx hlt
      refine lnodeGrow_at_insertion T' Cx k (T.pl.t k)
          (by change T'.pl.t (k + 1 - 1) = _; simpa using htk') hlt ?_ ?_
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnk, -⟩ := id hrun
        have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
          change T'.pl.t (k + 1 - 1) = _; simpa using htk'
        have := hnk.insert (k + 1) (by omega) le_rfl (by rw [htIn]; exact hrun.2.2.2.1)
        rwa [htIn] at this
      · have := hlamR.2.2.2.1; have h1 := Real.add_one_le_exp (1 : ℝ); linarith
    by_cases hlt : T.pl.t k < T'.pl.t (k + 1)
    · exact ⟨hpark0.2, hpark0.1, hclassP, hLg En hlt, hLg Cd hlt⟩
    · exact absurd (by rw [← htk']; exact hreg.t_next) hlt
  have hexc_of : ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Ico (T.pl.t k) w, StageCarried Cn T T' k s) → Tower.StageCond T.pl T'.pl k w →
      (T'.pl.manStart (k + 1) ≤ w → pn.aPrev = T'.pl.frakAman k) →
      (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
      ∀ t' ∈ Icc (T.pl.t k) w, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
        (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| ≤ 1.35 * T'.pl.psi0 (k + 1)) :=
    fun w hw hcar hcond haman hdm ↦ lever_exc_of_dressed_ring (hD := hD) (c := c) (T' := T')
      (t₁ := t₁) (w := w) (hrun := hrun)
      (hreg := hreg) (hw := hw) (hcar := hcar) (hcond := hcond) (haman := haman) (hdm := hdm)
  have hclock_of : ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      (T'.pl.manStart (k + 1) ≤ w → pn.aPrev = T'.pl.frakAman k) →
      (∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0) →
      ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) w) →
      (∀ u ∈ Icc (T.pl.t k) w, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6) →
      (T'.pl.manStart (k + 1) ≤ w → ∀ u ∈ Ioo (T.pl.t k) w, HasDerivAt (T'.pl.Omega k)
        (κc * T'.pl.Agrad k u * Real.sin (T'.pl.tauTilt k u) *
          ((T'.nbg k u).kappaC u / (κc * T'.conjFactor k u))) u) →
      (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
      ∀ t' ∈ Icc (T.pl.t k) w, 0 ≤ T'.pl.Omega k t' ∧ T'.pl.Omega k t' ≤ 3.0 * T'.pl.sigmaFlat k :=
    fun w hw hcar _ haman hΩwin hΩc hκC hlever hdm ↦ lever_clock_of_dressed_ring (hD := hD) (c := c)
      (T' := T') (t₁ := t₁) (w := w)
      (hrun := hrun) (hreg := hreg) (hw := hw) (hcar := hcar) (haman := haman) (hΩwin := hΩwin)
      (hΩc := hΩc) (hκC := hκC)
      (hlever := hlever) (hdm := hdm)
  have hΩolder_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    ∀ u ∈ Icc (T.pl.t k) w, (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|) *
      (w - T.pl.t k) ≤ LO := fun w hw hcar hpre u hu ↦
    (((stage_conjOmega_older_ring (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (hera := hera)) w hw hcar hpre u hu).trans (by rw [hLOdef]; norm_num))
  have hΛk_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    TowerEstimates.TowerData.ClassFacts T'.pl k w →
    (∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0) →
    ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) w) →
      ContinuousOn (T'.conjFactor k) (Icc (T.pl.t k) w) →
    ∃ Λk : ℝ → ℝ, Λk (T.pl.t k) = 0 ∧ MonotoneOn Λk (Icc (T.pl.t k) w) ∧
    (∀ u ∈ Icc (T.pl.t k) w, HasDerivWithinAt Λk |T'.conjFactor k u *
      T'.pl.Omega k u| (Icc (T.pl.t k) w) u) ∧ Λk w ≤ LI := by
    intro w hw hcar hpre hcf hΩ0 hΩc hcjc
    obtain ⟨Λk, hmono, h0, hder, hbd⟩ :=
      (stage_conjOmega_prim_ring (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)) w
          hw hcar hpre hcf
      hΩ0 hΩc hcjc
    refine ⟨Λk, h0, hmono, hder, hbd.trans ?_⟩
    rw [hLIdef]; exact le_of_eq rfl
  have hσ1 : ∀ m, m ≤ k → 1 ≤ T.pl.sigmaFlat m := hD.state.1.one_le_sigmaFlat
  have hStSn :
      ((T'.epsJRing Cε k * T'.pl.sigmaFlat k + 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^
        (-2 + 9 / 4 * (T'.pl.P k).β)) *
      (t₁ - T.pl.t k) * (T'.pl.P k).gammaStar ≤ 1 / 2) ∧
      ((2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k +
      16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β)) *
      (t₁ - T.pl.t k) * (1 + LO + LI) * (T'.pl.P k).gammaStar ≤ 1 / 16) := by
    obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl
        hD.state.1.t_mono
    have ek := hsc k le_rfl
    have hposNk : 0 < T'.pl.N k := by
      have : T'.pl.N k = (T'.pl.P k).N := by simp [Tower.TowerData.N, show k ≠ 0 by omega]
      rw [this]; exact Real.exp_pos _
    obtain ⟨hψpos, hγ, hNe⟩ :=
      rInputsRing_at_ofPDE_aux_gauge T Cn Cn (fun _ ↦ le_rfl) k hk (T.pl.t k)
      (hD.state.2.recipes k hk le_rfl).1
    have hψpos' : 0 < T'.pl.psi0 k := by rw [ek.2.2.2.2.2.2.2.2]; exact hψpos
    have hNm : T.pl.N k = (T.pl.P k).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hγ' : 10 / T'.pl.psi0 k ≤ T'.gaugeL Cn k := by
      unfold TowerData.gaugeL Layer.LayerParams.gauge
      rw [ek.2.2.2.2.2.2.2.2, ek.2.2.1, ← hNm]; exact hγ
    have hρ : T'.pl.rho k ≤ 364.8 * T'.pl.N k ^ (T'.pl.P k).β / T'.pl.psi0 k := by
      obtain ⟨-, -, -, -, -, -, -, hwin⟩ := hD.state.2.birth32 k hk le_rfl
      have hg0 : 0 ≤ T.pl.growth k (T.pl.t k) := (Real.exp_pos _).le.trans hwin.1
      have hNp : 0 < (T.pl.P k).N := by unfold Layer.LayerParams.N; positivity
      have hpk : 0 ≤ (T.pl.P k).thetaPark := by
        unfold Layer.LayerParams.thetaPark; exact Real.rpow_nonneg hNp.le _
      have hup : T.pl.growth k (T.pl.t k) * (T.pl.P k).thetaSeed ≤ 64 * (T.pl.P k).thetaPark := by
        linarith [hwin.2]
      have h :=
        (rInputsRing_of_run_aux_rho (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
            k hk le_rfl hNe hg0 hup).1
      rw [ek.2.2.2.2.2.2.1, ek.2.2.2.1, ek.2.2.1, ek.2.2.2.2.2.2.2.2]; exact h
    have hσk1' : 1 ≤ T'.pl.sigmaFlat k := by rw [ek.2.2.2.2.2.2.2.1]; exact hσ1 k le_rfl
    have ht0' : 0 ≤ t₁ - T'.pl.t k := by rw [ek.1]; linarith [hrun.2.2.2.1]
    have hlife : T'.pl.sigmaFlat k * (t₁ - T'.pl.t k) ≤ 1.2 * Real.sqrt (T'.pl.rho k) := by
      rw [ek.2.2.2.2.2.2.2.1, ek.1, ek.2.2.2.2.2.2.1]
      have hsz :=
        (schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T
            Cn k hD.state).2.2.2.2.2.2.2.2.2.2
        k hk le_rfl
      have hσ0 : 0 ≤ T.pl.sigmaFlat k := by linarith [hσ1 k le_rfl]
      rw [Real.sqrt_eq_rpow]
      calc T.pl.sigmaFlat k * (t₁ - T.pl.t k) ≤
            T.pl.sigmaFlat k * T.pl.varsigma k := mul_le_mul_of_nonneg_left hera hσ0
        _ ≤ 1.2 * T.pl.rho k ^ (1 / 2 : ℝ) := hsz.2.2
    have hLIle : LI ≤ 12 * (T'.pl.N k ^ ((T'.pl.P k).β / 2) * T'.pl.gaugeJ Cn k) := by
      have hCn1 : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 3 ≤ Cn β := fun β h0 h1 ↦ by
        have := hD.cg β h0 h1; have := hCrCn β; have : 0 < 8 / β := by positivity
        linarith
      have hψk := psi0_next_floor_k (hD := hD) (c := c) (T' := T') (t₁ := t₁)
          (hrun := hrun) (hpa := hpa)
        (hψk := by unfold Tower.TowerData.gaugeJ; exact hγ) (C := Cn) (hC := hCn1)
      have hpow : 0 < T'.pl.N k ^ ((T'.pl.P k).β / 2) := Real.rpow_pos_of_pos hposNk _
      have h1 : 1 ≤ T'.pl.N k ^ ((T'.pl.P k).β / 2) * (T'.pl.psi0 (k + 1) * T'.pl.gaugeJ Cn k) := by
        have h := mul_le_mul_of_nonneg_left hψk hpow.le
        rwa [← Real.rpow_add hposNk, show (T'.pl.P k).β / 2 + -((T'.pl.P k).β / 2) =
            0 by ring, Real.rpow_zero] at h
      have hψe : T'.pl.psi0 (k + 1) = (T'.pl.P (k + 1)).psi0 := rfl
      have hψ0' : 0 < (T'.pl.P (k + 1)).psi0 := hψ0
      rw [hLIdef, div_le_iff₀ hψ0']
      rw [hψe] at h1
      nlinarith [h1, hψ0']
    constructor
    · have h := hStR T' k t₁ hk (hNst k hk (by omega)) hσk1' hψpos' hρ hγ' ht0' hlife
      rw [ek.1] at h; exact h
    · have h := hSnR T' k t₁ LO LI hk (hNst k hk (by omega)) hσk1' hψpos' hρ hγ' ht0' hlife
          hLO0 hLO hLI0 hLIle
      rw [ek.1] at h; exact h
  have hSt := hStSn.1
  have hSn := hStSn.2
  have hvlip_of : ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      T.pl.t k < w → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
      ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w),
        T'.IsKinOnRing (k + 1) w R →
        (∀ u ∈ Icc (T.pl.t k) w, ∀ x : R2, T'.pl.uL (k + 1) u x =
          Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u (x - T'.nodeRel (k + 1) u)) ∧
          (∀ u ∈ Icc (T.pl.t k) w, ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0‖ ≤
            NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
              (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
                T'.pl.N (k + 1) ^ (-2 + 3 / 2 * (T'.pl.P (k + 1)).β)) ∧
          (∀ u ∈ Icc (T.pl.t k) w, ∀ δ : R2, ‖δ‖ ≤
            T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
            |inner ℝ ((‖R.xi (T'.pl.P (k + 1)).N u‖)⁻¹ • R.xi (T'.pl.P (k + 1)).N u)
              (Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ)| ≤
            NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
                Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
                (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
              6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
                T'.pl.N (k + 1) ^ (-2 + (T'.pl.P (k + 1)).β / 2)) ∧
          (∃ ωk1 : ℝ → ℝ,
            (∀ u ∈ Icc (T.pl.t k) w, |ωk1 u| ≤
                6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
                T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) *
              (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
                Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
                (Cr (T'.pl.P (k + 1)).β) χ₀ hχ)) ∧
            (∀ u ∈ Icc (T.pl.t k) w, ∀ δ : R2, ‖δ‖ ≤
                T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) →
              ‖Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u δ -
                Layer.vLayer K Pr (T'.pl.P (k + 1)) R (T'.pl.N k) χ₀ u 0 -
                  (ωk1 u) • ContinuousLinearMap.smulRight
                    (innerSL ℝ (Tower.unitVec (T'.pl.xi (k + 1) u)))
                    (Layer.perp (Tower.unitVec (T'.pl.xi (k + 1) u))) δ‖ ≤
                6 * (T'.pl.N (k + 1) ^ ((T'.pl.P (k + 1)).β / 2) * T'.gaugeL Cr (k + 1)) *
                  (NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ *
                    Real.log (T'.pl.N (k + 1)) ^ NvlCRingOf g K hK Pr (T'.pl.P (k + 1)).β
                    (Cr (T'.pl.P (k + 1)).β) χ₀ hχ) *
                  (T'.pl.N (k + 1) ^ (-(3 / 2 * (T'.pl.P (k + 1)).β)) * ‖δ‖ +
                    T'.pl.N (k + 1) ^ (1 + (T'.pl.P (k + 1)).β / 2) * ‖δ‖ ^ 2))) := by
    intro w hw _ _ _ hp49 R hR
    have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
      change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, (hrun.1.pl.times k le_rfl).1]
    have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
    have hβ0 := (T'.pl.P (k + 1)).β_pos
    have hβ1 := (T'.pl.P (k + 1)).β_le
    have hCr0 : 0 < Cr (T'.pl.P (k + 1)).β :=
      lt_of_lt_of_le (add_pos (div_pos (by norm_num) hβ0) (by norm_num)) (hCr _ hβ0 hβ1)
    have hthr' : NvlNthrRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cr (T'.pl.P (k + 1)).β) χ₀ hχ ≤
        (T'.pl.P (k + 1)).N := by
      rw [← hNk1]; exact hthrvlR T' (k + 1) (by omega) (hNst (k + 1) (by omega) le_rfl)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := hrunW w hw
    have hrealW : T'.RealisedAtRing K χ₀ (k + 1) w := hreal (k + 1) (by omega) le_rfl
    exact hCH_of_chain_at_aux_vlip K hK χ₀ hχ Cr T T' k w htIn hCr0.le hthr' hp49.1 hrealW R hR
  have hxiT_of : ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      T.pl.t k < w →
      ∀ ts' ∈ Icc (T.pl.t k) w, ∀ u ∈ Icc (T.pl.t k) ts', HasDerivWithinAt (T'.pl.xi (k + 1))
      (-(ContinuousLinearMap.adjoint (fderiv ℝ (T'.Vlt (k + 1) u) (T'.nodeRel (k + 1) u)))
        (T'.pl.xi (k + 1) u)) (Icc (T.pl.t k) ts') u := by
    intro w hw _ _ _
    exact chainAt_binders_of_hyps_aux_xiT K hK χ₀ hχ η b T T' k c pn.β pn.Λ pn.aPrev w
        (hrunW w hw) (hregW w hw)
  have hT3_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    ∀ u ∈ Icc (T.pl.t k) w, (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u| *
    |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))|) * (w -
        T.pl.t k) ≤ 1 / 4 :=
    stage_crossAngle_sum_ring (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (hera := hera)
  have hstretch_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    ∀ u ∈ Icc (T.pl.t k) w, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k u‖ ∧
      ‖T'.pl.xiN k u‖ ≤ 6.5 / (T'.pl.P k).psi0 := by
    intro w hw _ hrows u hu
    have hpde : T'.StagePDEAtRing Cr k w := ((hrows w ⟨hw.1, le_rfl⟩).1 k hk le_rfl).1
    obtain ⟨R, hKin, -, Kc, hRec, -, -⟩ := hpde
    have htIn : T'.pl.tIn k ≤ u := (htIn_le k hk (by omega)).trans hu.1
    have h := hRec.stretch u ⟨htIn, hu.2⟩
    rw [← hKin.xiN_eq u ⟨htIn, hu.2⟩] at h
    exact h
  have hfanAng_of : ∀ w ∈ Icc (T.pl.t k) t₁,
    (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
    (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
      Tower.StageH2 T'.pl k u) →
    ∀ u ∈ Icc (T.pl.t k) w, ∀ j, j < k →
    |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))| ≤
        0.7 * T'.pl.psi0 (j + 1) :=
    stage_fan_angle_ring (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
  exact ⟨ρ, μB, LO, LI, hlamR, hcwtOld, hlen2, hlogN4', hhalfR, hCr, hpark, hρ, hf1, hL0core,
      hL0room, hexc_of, hclock_of, hLO0, hLI0, hLO, hLI, hΩolder_of, hΛk_of, hSt, hSn, hvlip_of,
      hxiT_of, hT3_of, hstretch_of, hψmono, hera, hfanAng_of, hsteer, hcontG, hcontXi, hmu_of,
      hthrE, hspeed0, hhalfExcR, hphase0, hγ, hlife, hcoreCn, hstJ⟩

omit hhalf in
/-- Second batch of inputs to the ring Theorem H: the Hessian bounds along node segments at every
time of the run, under the stage records. -/
theorem hCH_of_chain_at_aux_feedB
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁)
    (hlenS : t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)))) :
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
        T.pl.t k < w →
        ∀ u ∈ Icc (T.pl.t k) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel (k + 1) u),
        DifferentiableAt ℝ (T'.Vlt (k + 1) u) x ∧
        DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (k + 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.Vlt (k + 1) u)) x‖ ≤ T'.gaugeL Cn (k + 1)) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
        ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
        (DifferentiableAt ℝ (T'.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x‖ ≤ T'.gaugeL Cn m) ∧
        (DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤ T'.gaugeL Cn m)) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
        T.pl.t k < w → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
        ∀ u ∈ Icc (T.pl.t k) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel (k + 1) u),
        DifferentiableAt ℝ (T'.GamFlat (k + 1) u) x ∧
        DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) x‖ ≤ T'.gaugeL Cn (k + 1)) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁,
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
        ∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w,
        (∀ x ∈ segment ℝ (T'.nodeRel (m - 1) u) (T'.nodeRel m u),
        DifferentiableAt ℝ (T'.Vlt (m - 1) u) x ∧
        DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x‖ ≤ T'.gaugeL Cn (m - 1)) ∧
        (∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
        DifferentiableAt ℝ (T'.pl.uL (m - 1) u) x ∧
        DifferentiableAt ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x‖ ≤ T'.gaugeL Cn m)) := by
  obtain ⟨-, _, _, -, -, hCrCn, hCn3, -, -, -, -, -, -, -, -, -, -, hslackCn, -, -, -, -, -, -, -,
      -, -, -, -, hcoreL0R, -,
    hL0coreR, hL0roomR, hμthrR, -, hthrvlR, hvlCR, hstJR⟩ := id hthr
  subst hpnβ hpnΛ
  have hlamR := hlam pn.aPrev c T' t₁ hrun
  have hrunW : ∀ w ∈ Icc (T.pl.t k) t₁, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'
      k c pn.β pn.Λ pn.aPrev w :=
    Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun hD.state.1.t_mono.monotoneOn
      hD.state.1.t_zero
  have hregW : ∀ w ∈ Icc (T.pl.t k) t₁, T'.RunRegular k w := fun w hw ↦ hreg.mono hw.2
  obtain ⟨ρ, μB, _, hlogN4', hcwtOld, hlen2, hera, _, _, _, hspeed0, hphase0, hψmono, hγ, hlife, -,
      -, _, _, hsteer, hcontG, hcontXi, hthrE, hmu_of⟩ :=
    chainAt_binders_of_hyps (hD := hD) (hNR := hNR) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (hB' := hB') (hreg := hreg)
      (hlam := hlamR) (hpa := hpa)
      (hlogN4T := hlogN4)
      (hlenS := hlenS) (hcoreL0R := hcoreL0R) (hL0coreR := hL0coreR) (hL0roomR := hL0roomR)
      (hμthrR := hμthrR) (hthrvlR := hthrvlR) (hvlCR := hvlCR) (hstJR := hstJR)
  have hposN : ∀ j, 1 ≤ j → 0 < T'.pl.N j := fun j _ ↦
    TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl j
  have hlog2 : ∀ n, 1 ≤ n → n ≤ k → 2 * Real.log (T'.pl.N n) ≤ Real.log (T'.pl.N (n + 1)) :=
    hD.state.1.two_mul_log_N_le_succ hrun.1.pl hlamR.2.1
  have hNsq : ∀ n, 1 ≤ n → n ≤ k → T'.pl.N n ^ 2 ≤ T'.pl.N (n + 1) :=
    hD.state.1.N_sq_le_succ hrun.1.pl hlamR.2.1
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j :=
    hD.nStar_le_N_succ hrun.1.pl hrun.2.1 hlamR.1
  have hslackCnA : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.gaugeL Cn m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4) :=
    fun m hm hmk ↦ hslackCn T' m hm (hNst m hm hmk)
  have hslackCrA : ∀ m, 1 ≤ m → m ≤ k + 1 → T'.gaugeL Cr m ≤ T'.pl.N m ^ ((T'.pl.P m).β / 4) :=
    fun m hm hmk ↦ (T'.gaugeL_le_gaugeL (m := m) (by omega) (by linarith [hlogN4' m hm hmk])
      (hCrCn _)).trans (hslackCnA m hm hmk)
  have hβmono : ∀ m, 2 ≤ m → m ≤ k → (T'.pl.P m).β ≤ (T'.pl.P (m - 1)).β :=
    beta_le_beta_pred_of_stateRed hD.state.1 hrun.1.pl
  have hNsq2 : ∀ m, 2 ≤ m → m ≤ k → T'.pl.N (m - 1) ^ 2 ≤ T'.pl.N m := fun m hm2 hmk ↦ by
    have h := hNsq (m - 1) (by omega) (by omega); rwa [show m - 1 + 1 = m by omega] at h
  have htInmono : ∀ m, 2 ≤ m → m ≤ k → T'.pl.tIn (m - 1) ≤ T'.pl.tIn m :=
    fun m hm2 hmk ↦ hreg.tIn_mono (m - 1) m (by omega) (by omega)
  have hS7b : ∀ m, 2 ≤ m → m ≤ k → T'.pl.N (m - 1) ≤ (Real.log (T'.pl.N m) / (2 * (T'.pl.P m).β)) ^
      (4 / (T'.pl.P (m - 1)).β) :=
    N_pred_le_of_stateRed hD.state.1 hrun.1.pl
  have hHessW : ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      ((∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
          DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
          ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤ T'.gaugeL Cn m) ∧
        (∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w,
          ∀ x ∈ segment ℝ (T'.nodeRel (m - 1) u) (T'.nodeRel m u),
          DifferentiableAt ℝ (T'.Vlt (m - 1) u) x ∧
          DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x ∧
          ‖fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x‖ ≤ T'.gaugeL Cn (m - 1))) ∧
      (∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
          DifferentiableAt ℝ (T'.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m u)) x ∧
          ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x‖ ≤ T'.gaugeL Cn m) ∧
      (∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
          DifferentiableAt ℝ (T'.pl.uL (m - 1) u) x ∧
          DifferentiableAt ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x ∧
          ‖fderiv ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x‖ ≤ T'.gaugeL Cn m) := by
    intro w hw hcar hrows
    have hpdeA : ∀ m, 1 ≤ m → m ≤ k → T'.StagePDEAtRing Cr m w :=
      fun m hm hmk ↦ ((hrows w ⟨hw.1, le_rfl⟩).1 m hm hmk).1
    have hdistA : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ‖T'.nodeRel m u‖ ≤
        T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m :=
      fun m hm hmk u hu ↦ ((hcar w ⟨hw.1, le_rfl⟩).2.1 m hm hmk).dist u hu
    have hOB := olderBackground_C2_along_run_of_rows (hD := hD) (hNR := hNR) (c := c) (T' := T')
        (t₁ := w) (hrun := hrunW w hw) (hB' := hB')
      (hreg := hregW w hw) (hcar := hcar) (hpre := fun s hs ↦ ⟨(hrows s hs).1, (hrows s hs).2.1⟩)
        (hlam := hlamR) (hlogN4 := hlogN4')
    have hV := hCH_of_chain_at_aux_hessV Cr Cn T' k w (fun m hm hmk ↦
        hOB m hm (by omega) (fun h ↦ absurd h (by omega)))
      hdistA (fun m hm hmk ↦ hslackCnA m hm (by omega)) hCn3 (fun m hm hmk ↦
        hlogN4' m hm (by omega)) hNsq2 hβmono htInmono
    refine ⟨hV, fun m hm hmk ↦ ?_, fun m hm2 hmk ↦ ?_⟩
    · exact hCH_of_chain_at_aux_hessGam2 Cr Cn T' m w hm (hpdeA m hm hmk) (hdistA m hm hmk) (hCn3 _)
        (hslackCnA m hm (by omega)) (hslackCrA m hm (by omega)) (hlogN4' m hm (by omega))
    · exact hCH_of_chain_at_aux_hessU Cr Cn T' m w hm2 (hpdeA m (by omega) hmk)
          (hpdeA (m - 1) (by omega) (by omega))
        (hdistA m (by omega) hmk) (hdistA (m - 1) (by omega) (by omega)) (htInmono m hm2 hmk)
        (hslackCnA m (by omega) (by omega)) (hslackCnA (m - 1) (by omega) (by omega))
        (hslackCrA m (by omega) (by omega)) (hslackCrA (m - 1) (by omega) (by omega))
        (hNsq2 m hm2 hmk) (hβmono m hm2 hmk) (hlogN4' m (by omega) (by omega))
          (hlogN4' (m - 1) (by omega) (by omega))
        hD.cg hCn3 (hS7b m hm2 hmk)
  have hhess1_of : ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      T.pl.t k < w →
      ∀ u ∈ Icc (T.pl.t k) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel (k + 1) u),
      DifferentiableAt ℝ (T'.Vlt (k + 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (k + 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt (k + 1) u)) x‖ ≤ T'.gaugeL Cn (k + 1) := by
    intro w hw hcar hrows hlt u hu x hx
    have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
      change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, (hrun.1.pl.times k le_rfl).1]
    have hOB := olderBackground_C2_along_run_of_rows (hD := hD) (hNR := hNR) (c := c) (T' := T')
        (t₁ := w) (hrun := hrunW w hw) (hB' := hB')
      (hreg := hregW w hw) (hcar := hcar) (hpre := fun s hs ↦ ⟨(hrows s hs).1, (hrows s hs).2.1⟩)
        (hlam := hlamR) (hlogN4 := hlogN4')
    have hC2 : ∀ v ∈ Icc (T.pl.t k) w,
        ∀ y ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β)),
        DifferentiableAt ℝ (T'.Vlt (k + 1) v) y ∧
        DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (k + 1) v)) y ∧
        ‖fderiv ℝ (T'.Vlt (k + 1) v) y‖ ≤ 4 * T'.gaugeL Cr (k + 1) ^ 2 ∧
        ‖fderiv ℝ (fderiv ℝ (T'.Vlt (k + 1) v)) y‖ ≤ 8 * T'.gaugeL Cr (k + 1) ^ 3 :=
      fun v hv ↦ hOB (k + 1) (by omega) le_rfl (fun _ ↦ hlt) v (by rw [htIn]; exact hv)
    have hdist : ∀ v ∈ Icc (T.pl.t k) w, ‖T'.nodeRel (k + 1) v‖ ≤
        2 * T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) := by
      intro v hv
      have h := (hcar w ⟨hw.1, le_rfl⟩).2.2.1 v (by rw [htIn]; exact hv)
      have hs := hslackCnA (k + 1) (by omega) le_rfl
      have hNpos := hposN (k + 1) (by omega)
      have hpow : 0 ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) := Real.rpow_nonneg hNpos.le _
      have e : T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.pl.N (k + 1) ^
          ((T'.pl.P (k + 1)).β / 4) =
          T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) := by
        rw [← Real.rpow_add hNpos, show T'.betaL (k + 1) = (T'.pl.P (k + 1)).β from rfl]; ring_nf
      calc ‖T'.nodeRel (k + 1) v‖ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) *
            T'.gaugeL Cn (k + 1) := h
        _ ≤ T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.pl.N (k + 1) ^
            ((T'.pl.P (k + 1)).β / 4) :=
            mul_le_mul_of_nonneg_left hs hpow
        _ = T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) := e
        _ ≤ 2 * T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) := by
            linarith [Real.rpow_nonneg hNpos.le (-2 + 9 / 4 * (T'.pl.P (k + 1)).β)]
    have hlog2 : 2 ≤ Real.log (T'.pl.N (k + 1)) := by linarith [hlogN4' (k + 1) (by omega) le_rfl]
    exact chainAt_binders_of_hyps_aux_hessian Cr Cn T T' k w hC2 hdist hCn3 hlog2 u hu x hx
  have hhess_of : ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      (DifferentiableAt ℝ (T'.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x‖ ≤ T'.gaugeL Cn m) ∧
      (DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤ T'.gaugeL Cn m) := by
    intro w hw hcar hrows m hm hmk u hu x hx
    obtain ⟨⟨hV, -⟩, hG, -⟩ := hHessW w hw hcar hrows
    exact ⟨hG m hm hmk u hu x hx, hV m hm hmk u hu x hx⟩
  have hhessC_of : ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      T.pl.t k < w → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
      ∀ u ∈ Icc (T.pl.t k) w, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel (k + 1) u),
      DifferentiableAt ℝ (T'.GamFlat (k + 1) u) x ∧
      DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) x‖ ≤ T'.gaugeL Cn (k + 1) := by
    intro w hw hcar _ _ hGR u hu x hx
    have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
      change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel, (hrun.1.pl.times k le_rfl).1]
    have hu' : u ∈ Icc (T'.pl.tIn (k + 1)) w := by rw [htIn]; exact hu
    exact hCH_of_chain_at_aux_hessGam2 Cr Cn T' (k + 1) w (by omega) hGR.1
      (fun v hv ↦ (hcar w ⟨hw.1, le_rfl⟩).2.2.1 v hv) (hCn3 _) (hslackCnA (k + 1) (by omega) le_rfl)
      (hslackCrA (k + 1) (by omega) le_rfl) (hlogN4' (k + 1) (by omega) le_rfl) u hu' x hx
  have hhessPar_of : ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      ∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) w,
      (∀ x ∈ segment ℝ (T'.nodeRel (m - 1) u) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.Vlt (m - 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x‖ ≤ T'.gaugeL Cn (m - 1)) ∧
      (∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.pl.uL (m - 1) u) x ∧
      DifferentiableAt ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x‖ ≤ T'.gaugeL Cn m) := by
    intro w hw hcar hrows m hm2 hmk u hu
    obtain ⟨⟨-, hP⟩, -, hU⟩ := hHessW w hw hcar hrows
    exact ⟨fun x hx ↦ hP m hm2 hmk u hu x hx, fun x hx ↦ hU m hm2 hmk u hu x hx⟩
  exact ⟨hhess1_of, hhess_of, hhessC_of, hhessPar_of⟩

end StageLrChain
end Tower
end EulerBlowup.Ring
