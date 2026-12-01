/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.TimeRates.Shear.StructuredShear
import EulerBlowup.SolutionConstruction.LayerRows.SiteGradJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import EulerBlowup.SolutionConstruction.LayerRows.NodeNormal
import CAS.CEGA
import EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp.DisplacedSite

/-!
# Rows of the leading part at the displaced site

The jets at 0 of the layer velocity components are smooth in time with rows
(`timeRows_vLayer_dispValue_ring_s_lit3_6_aux_jets2`). Rows of `D(s) d(s)`, `⟨ξ, D d⟩`,
`ξ^⊥ / |ξ|²` and of the shear term `Ω nd ξ^⊥ / |ξ|²` give the rows of the leading part of the layer
velocity at the displaced site (`timeRows_vLayer_dispValue_ring_s_asm_4_aux_V0`). The second-order
Taylor remainder of a field read along a path has rows, also from clocked rows of the jets of order
at least 2 (`timeRows_vLayer_dispValue_ring_s_tr_5_aux_siteRead2`,
`timeRows_vLayer_dispValue_ring_s_tr_5_aux_siteRead2_clock`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring.Tower
open PDE

variable {g : RingGeom} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- The jets at 0 of the layer velocity components are smooth in time with rows. -/
theorem timeRows_vLayer_dispValue_ring_s_lit3_6_aux_jets2 (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (Kx : ℕ) :
    ∃ Cu : ℝ, 1 ≤ Cu ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → K.P ≤ L → i ≤ p.m0 → Nprev ≤ L →
      4 * p.m0 + 3 * Kx + 21 ≤ 2 * p.M + 3 → ((Kx : ℝ) + 1) * (2 * p.β) ≤ 1 - 2 * p.β →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (c' : Fin 2) (w : List (Fin 2)), 2 ≤ w.length → w.length ≤ Kx + 1 →
        ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (fun x ↦
          Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0) (Icc t₁ B.τ) ∧
        ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦
              iteratedPartialDeriv w (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0)
              (Icc t₁ B.τ) t| ≤
            Cu * Real.log p.N ^ Cu * ((Cu * Real.log p.N ^ Cu) * (L + bbar * B.sigma κ)) ^ j' *
              (Cu * p.N) ^ (w.length - 1) *
              (B.nu κ p.N * p.thetaPark) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨Cu, hCu1, Nu, hU⟩ :=
    time_rates_site_grad_disp_ring_s_pot_1_aux_Ucell g Kop hK Pr β Cg hCg χ₀ hχ Kx
  obtain ⟨Cx1, Cb1, hCxb, hCbmono, Nk, hkin⟩ := Layer.timeRows_kin_ring g β Cg hCg
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Cbm : ℝ := Cb1 m0β
  have hCbm1 : 1 ≤ Cbm := (hCxb m0β).2
  set Cu' : ℝ := Cu + Cbm + Cg + 1 with hCu'
  have hCu'1 : 1 ≤ Cu' := by rw [hCu']; linarith
  have hCuCu' : Cu ≤ Cu' := by rw [hCu']; linarith
  refine ⟨Cu', hCu'1, max Nu Nk, ?_⟩
  intro p hp hN κ B R K Nprev hH hA i L hBg hPL him hNL hbud hbud2 t₁ bbar ht₁ ht₁τ
      hamp c' w hw2 hwK
  have hNu : Nu ≤ p.N := (le_max_left _ _).trans hN
  have hNk : Nk ≤ p.N := (le_max_right _ _).trans hN
  have hG := hH.gauge
  set N := p.N with hNdef
  have hNpos : 0 < N := by rw [hNdef]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hN1 : 1 ≤ N := by have := hG.N_ge; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hm0 : p.m0 = m0β := by rw [hm0β]; unfold Layer.LayerParams.m0; rw [hp]
  have him' : i ≤ m0β := hm0 ▸ him
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  obtain ⟨-, -, hampEra⟩ := hkin p hp hNk R K Nprev hH hA i L hBg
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
  have hne : w ≠ [] := by intro h; rw [h] at hw2; simp at hw2
  have hsplit : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
  have hlen : w.dropLast.length = w.length - 1 := List.length_dropLast
  have h1 : 1 ≤ w.dropLast.length := by rw [hlen]; omega
  have hK' : w.dropLast.length ≤ Kx := by rw [hlen]; omega
  have h := hU p hp hNu R K Nprev hH hA i L hBg hPL him hNL hbud hbud2 t₁ bbar ht₁ ht₁τ hamp bbarE
      hbbarE0 hampE (w.getLast hne) c'
    w.dropLast h1 hK'
  rw [hsplit, hlen] at h
  refine ⟨h.1, fun j' hj' t ht ↦ (h.2 j' hj' t ht).trans ?_⟩
  have hgauge : p.gauge Cg = Real.log N ^ Cg := rfl
  have hσg : B.sigma κ ≤ p.gauge Cg := by
    have hk := hG.kappa; have hAf := hG.Aflat
    unfold Layer.Background.sigma
    calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
          Real.sqrt_le_sqrt (mul_le_mul hk.2.1 hAf.2 (by linarith [hAf.1]) (by linarith [hk.1]))
      _ = p.gauge Cg := Real.sqrt_mul_self (by linarith [hk.1, hk.2.1])
  set Pf : ℝ := 1 + Cbm * Real.log N ^ Cbm * p.gauge Cg with hPf
  have hrate := time_rates_site_grad_disp_ring_s_asm_4_aux_ratePoly (lg := Real.log N ^ Cbm)
      (G := p.gauge Cg)
    hL0 hbbar0 hσ0 hσg (zero_le_one.trans hCbm1) (by positivity) j'
  have hPfle : Pf ≤ Cu' * Real.log N ^ Cu' := by
    have hlgC : Real.log N ^ Cbm * Real.log N ^ Cg = Real.log N ^ (Cbm + Cg) := by
      rw [← Real.rpow_add (by linarith)]
    have h1' : (1 : ℝ) ≤ Real.log N ^ (Cbm + Cg) := Real.one_le_rpow hlog1 (by linarith)
    have h2' : Real.log N ^ (Cbm + Cg) ≤ Real.log N ^ Cu' :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hCu']; linarith)
    rw [hPf, hgauge, mul_assoc, hlgC]
    nlinarith
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hPf0 : 0 ≤ Pf := by rw [hPf, hgauge]; positivity
  have hstep1 : (L + (bbar + bbarE) * B.sigma κ) ^ j' ≤
      ((Cu' * Real.log N ^ Cu') * (L + bbar * B.sigma κ)) ^ j' := by
    refine hrate.trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hPf0 hΘ0) (mul_le_mul_of_nonneg_right hPfle hΘ0) _
  have hlgCu : Real.log N ^ Cu ≤ Real.log N ^ Cu' := Real.rpow_le_rpow_of_exponent_le hlog1 hCuCu'
  have hX0 : 0 ≤ B.nu κ N * p.thetaPark := by
    have hν : 0 ≤ B.nu κ N := by
      unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
    have : 0 ≤ p.thetaPark := p.thetaPark_pos.le
    exact mul_nonneg hν this
  have hCN : (Cu * N) ^ (w.length - 1) ≤ (Cu' * N) ^ (w.length - 1) :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCuCu' hNpos.le) _
  have hc1 : Cu * Real.log N ^ Cu ≤ Cu' * Real.log N ^ Cu' :=
    mul_le_mul hCuCu' hlgCu (by positivity) (by linarith)
  calc Cu * Real.log N ^ Cu * (L + (bbar + bbarE) * B.sigma κ) ^ j' * (Cu * N) ^ (w.length - 1) *
        (B.nu κ N * p.thetaPark)
      ≤ (Cu' * Real.log N ^ Cu') * ((Cu' * Real.log N ^ Cu') * (L + bbar * B.sigma κ)) ^ j' *
        (Cu' * N) ^ (w.length - 1) *
          (B.nu κ N * p.thetaPark) := by
        gcongr

/-- Rows of `D(s) d(s)` from rows of the operator `D` and the displacement `d`. -/
private theorem timeRows_vLayer_dispValue_ring_s_asm_4_aux_clmApplyRows {a b : ℝ} (hab : a < b)
    (D : ℝ → (R2 →L[ℝ] R2)) (d : ℝ → R2) (hD : ContDiffOn ℝ ∞ D (Icc a b))
    (hd : ContDiffOn ℝ ∞ d (Icc a b))
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (X δ₁ Cθ Kw : ℝ) (hX : 0 ≤ X) (hδ₁ : 0 ≤ δ₁) (hCθ : 0 ≤ Cθ)
    (W : ℕ → ℝ) (hW : Kit.Weight.SubMult Kw W) (hW0 : ∀ m, 0 ≤ W m) (ρ : ℕ → ℝ)
    (hDrows : ∀ m ≤ n, ‖iteratedDerivWithin m D (Icc a b) t‖ ≤ X * ρ m)
    (hρ : ∀ m ≤ n, ρ m ≤ Cθ * W m)
    (hdrows : ∀ m ≤ n, ‖iteratedDerivWithin m d (Icc a b) t‖ ≤ δ₁ * W m) :
    ‖iteratedDerivWithin n (fun s ↦ (D s) (d s)) (Icc a b) t‖ ≤ 2 ^ n * Cθ * Kw * X * δ₁ * W n := by
  have hU := uniqueDiffOn_Icc hab
  have h :=
    norm_iteratedFDerivWithin_clm_apply
        (hD.of_le (WithTop.coe_le_coe.mpr (le_top (a := ((n : ℕ) : ℕ∞)))))
    (hd.of_le (WithTop.coe_le_coe.mpr (le_top (a := ((n : ℕ) : ℕ∞))))) hU ht (n := n) le_rfl
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  refine h.trans ?_
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (n.choose m : ℝ) * ‖iteratedFDerivWithin ℝ m D (Icc a b) t‖ *
      ‖iteratedFDerivWithin ℝ (n - m) d (Icc a b) t‖ ≤
        (n.choose m : ℝ) * (Cθ * Kw * X * δ₁ * W n) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
        norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    have h1 := hDrows m hmn
    have h2 := hdrows (n - m) (by omega)
    have h3 : X * ρ m ≤ X * (Cθ * W m) := mul_le_mul_of_nonneg_left (hρ m hmn) hX
    have hWW : W m * W (n - m) ≤ Kw * W n := by
      have := hW.mul_le m (n - m); rwa [Nat.add_sub_cancel' hmn] at this
    have hn1 := norm_nonneg (iteratedDerivWithin m D (Icc a b) t)
    have hn2 := norm_nonneg (iteratedDerivWithin (n - m) d (Icc a b) t)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖iteratedDerivWithin m D (Icc a b) t‖ * ‖iteratedDerivWithin (n - m) d (Icc a b) t‖
        ≤ (X * (Cθ * W m)) * (δ₁ * W (n - m)) :=
          mul_le_mul (h1.trans h3) h2 hn2 (by nlinarith [hW0 m])
      _ = Cθ * X * δ₁ * (W m * W (n - m)) := by ring
      _ ≤ Cθ * X * δ₁ * (Kw * W n) := mul_le_mul_of_nonneg_left hWW (by positivity)
      _ = Cθ * Kw * X * δ₁ * W n := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) = 2 ^ n := by
    rw [← Nat.cast_sum, Nat.sum_range_choose]; norm_num
  rw [hsum]
  have : 0 ≤ Cθ * Kw * X * δ₁ * W n := by
    have hKw : 0 ≤ Kw := by
      have := hW.mul_le 0 0; have := hW0 0; have := hW.pos 0; nlinarith [hW.pos 0]
    have := hW0 n; positivity
  nlinarith [this]

/-- Rows of `⟨ξ, D d⟩`. -/
private theorem timeRows_vLayer_dispValue_ring_s_asm_4_aux_innerClmApplyRows {a b : ℝ} (hab : a < b)
    (ξ : ℝ → R2) (D : ℝ → (R2 →L[ℝ] R2)) (d : ℝ → R2) (hξ : ContDiffOn ℝ ∞ ξ (Icc a b))
    (hD : ContDiffOn ℝ ∞ D (Icc a b))
    (hd : ContDiffOn ℝ ∞ d (Icc a b))
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (X δ₁ Cθ Kw Aξ L₁ : ℝ) (hX : 0 ≤ X) (hδ₁ : 0 ≤ δ₁)
    (hCθ : 0 ≤ Cθ) (hA : 0 ≤ Aξ) (hL₁ : 0 ≤ L₁)
    (W : ℕ → ℝ) (hW : Kit.Weight.SubMult Kw W) (hW0 : ∀ m, 0 ≤ W m) (ρ : ℕ → ℝ)
    {c : ℝ} (hc : 2 ≤ c)
    (hξrows : ∀ m ≤ n, ‖iteratedDerivWithin m ξ (Icc a b) t‖ ≤ Aξ * Layer.rowG c m * L₁ ^ m * ‖ξ t‖)
    (hL : ∀ m ≤ n, L₁ ^ m ≤ Cθ * W m)
    (hDrows : ∀ m ≤ n, ‖iteratedDerivWithin m D (Icc a b) t‖ ≤ X * ρ m)
    (hρ : ∀ m ≤ n, ρ m ≤ Cθ * W m)
    (hdrows : ∀ m ≤ n, ‖iteratedDerivWithin m d (Icc a b) t‖ ≤ δ₁ * W m) :
    |iteratedDerivWithin n (fun s ↦ inner ℝ (ξ s) ((D s) (d s))) (Icc a b) t| ≤
      4 ^ n * Aξ * Layer.rowG c n * Cθ ^ 2 * Kw ^ 2 * ‖ξ t‖ * X * δ₁ * W n := by
  have hU := uniqueDiffOn_Icc hab
  have hDd : ContDiffOn ℝ ∞ (fun s ↦ (D s) (d s)) (Icc a b) := hD.clm_apply hd
  have hB := (innerSL ℝ (E := R2)).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (hξ.of_le (WithTop.coe_le_coe.mpr (le_top (a := ((n : ℕ) : ℕ∞)))))
    (hDd.of_le (WithTop.coe_le_coe.mpr (le_top (a := ((n : ℕ) : ℕ∞))))) hU ht (n := n) le_rfl
      (by simpa using norm_innerSL_le ℝ (E := R2))
  rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  refine hB.trans ?_
  have hrowGn : 0 ≤ Layer.rowG c n := by unfold Layer.rowG; positivity
  have hKw0 : 0 ≤ Kw := by have := hW.pos 0; have := hW.mul_le 0 0; nlinarith [hW.pos 0]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (n.choose m : ℝ) * ‖iteratedFDerivWithin ℝ m ξ (Icc a b) t‖ *
      ‖iteratedFDerivWithin ℝ (n - m) (fun s ↦ (D s) (d s)) (Icc a b) t‖ ≤
      (n.choose m : ℝ) * (Aξ * Layer.rowG c n * Cθ ^ 2 * Kw ^ 2 * ‖ξ t‖ *
        X * δ₁ * (2 ^ n * W n)) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
        norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := hξrows m hmn
    have h2 := timeRows_vLayer_dispValue_ring_s_asm_4_aux_clmApplyRows hab D d hD hd (n - m) t ht X
        δ₁ Cθ Kw hX hδ₁ hCθ W hW hW0 ρ
      (fun m' hm' ↦ hDrows m' (by omega)) (fun m' hm' ↦ hρ m' (by omega)) (fun m' hm' ↦
        hdrows m' (by omega))
    have hrowG : Layer.rowG c m ≤ Layer.rowG c n :=
      Layer.timeRows_ampGen_aux_rowG_le (by linarith) hmn
    have hrowG0 : 0 ≤ Layer.rowG c m := by unfold Layer.rowG; positivity
    have hWW : W m * W (n - m) ≤ Kw * W n := by
      have := hW.mul_le m (n - m); rwa [Nat.add_sub_cancel' hmn] at this
    have h2n : (2 : ℝ) ^ (n - m) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n m)
    have hn2 := norm_nonneg (iteratedDerivWithin (n - m) (fun s ↦ (D s) (d s)) (Icc a b) t)
    have hξt := norm_nonneg (ξ t)
    calc ‖iteratedDerivWithin m ξ (Icc a b) t‖ * ‖iteratedDerivWithin (n - m)
          (fun s ↦ (D s) (d s)) (Icc a b) t‖
        ≤ (Aξ * Layer.rowG c m * L₁ ^ m * ‖ξ t‖) * (2 ^ (n - m) * Cθ * Kw * X * δ₁ * W (n - m)) :=
          mul_le_mul h1 h2 hn2 (by positivity)
      _ ≤ (Aξ * Layer.rowG c n * (Cθ * W m) * ‖ξ t‖) * (2 ^ n * Cθ * Kw * X * δ₁ * W (n - m)) := by
          have hWnm := hW0 (n - m); have hWm := hW0 m
          refine mul_le_mul ?_ ?_ (by positivity) (by have := hW0 m; positivity)
          · have := hL m hmn
            have : Aξ * Layer.rowG c m * L₁ ^ m ≤ Aξ * Layer.rowG c n * (Cθ * W m) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrowG hA) this (pow_nonneg hL₁ _)
                (by have := hW0 m; positivity)
            exact mul_le_mul_of_nonneg_right this hξt
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2n hCθ) hKw0) hX) hδ₁) hWnm
      _ = Aξ * Layer.rowG c n * Cθ ^ 2 * Kw * ‖ξ t‖ * X * δ₁ * 2 ^ n * (W m * W (n - m)) := by ring
      _ ≤ Aξ * Layer.rowG c n * Cθ ^ 2 * Kw * ‖ξ t‖ * X * δ₁ * 2 ^ n * (Kw * W n) :=
          mul_le_mul_of_nonneg_left hWW (by positivity)
      _ = Aξ * Layer.rowG c n * Cθ ^ 2 * Kw ^ 2 * ‖ξ t‖ * X * δ₁ * (2 ^ n * W n) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) = 2 ^ n := by
    rw [← Nat.cast_sum, Nat.sum_range_choose]; norm_num
  rw [hsum]
  have h4 : (2 : ℝ) ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ n * (Aξ * Layer.rowG c n * Cθ ^ 2 * Kw ^ 2 * ‖ξ t‖ * X * δ₁ * (2 ^ n * W n))
      = 4 ^ n * Aξ * Layer.rowG c n * Cθ ^ 2 * Kw ^ 2 * ‖ξ t‖ * X * δ₁ * W n := by rw [← h4]; ring
    _ ≤ _ := le_rfl

/-- `rowG c k rowG c (n - k) ≤ c⁴ rowG c n`. -/
private theorem timeRows_vLayer_dispValue_ring_s_unq_4_aux_rowG_split {c : ℝ} (hc : 1 ≤ c)
    {n k : ℕ} (hk : k ≤ n) :
    Layer.rowG c k * Layer.rowG c (n - k) ≤ c ^ 4 * Layer.rowG c n := by
  unfold Layer.rowG
  rw [← pow_add, ← pow_add]
  apply pow_le_pow_right₀ hc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]; nlinarith

/-- Rows of `ξ^⊥ / |ξ|²` and `ξ / |ξ|²`. -/
private theorem timeRows_vLayer_dispValue_ring_s_unq_4_aux_unitRows {a b : ℝ} (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) {jm : ℕ} {A L₁ : ℝ}
    (hA : 1 ≤ A) (hL₁ : 0 ≤ L₁) (ξ : ℝ → R2) (hξs : ContDiffOn ℝ ∞ ξ (Icc a b))
    (hξ0 : ∀ t ∈ Icc a b, ξ t ≠ 0)
    (hξ : ∀ j ≤ jm, ∀ t ∈ Icc a b, ‖iteratedDerivWithin j ξ (Icc a b) t‖ ≤
      A * Layer.rowG c j * L₁ ^ j * ‖ξ t‖) (k : Fin 2) :
    ContDiffOn ℝ ∞ (fun s ↦ (‖ξ s‖ ^ 2)⁻¹ * Layer.perp (ξ s) k) (Icc a b) ∧
    ContDiffOn ℝ ∞ (fun s ↦ (‖ξ s‖ ^ 2)⁻¹ * ξ s k) (Icc a b) ∧
    ∀ j ≤ jm, ∀ t ∈ Icc a b,
      |iteratedDerivWithin j (fun s ↦ (‖ξ s‖ ^ 2)⁻¹ * Layer.perp (ξ s) k) (Icc a b) t| ≤
          ‖ξ t‖⁻¹ * (2 ^ jm * c ^ 4 * Layer.rowG c j * (18 * c ^ 12 * (A * L₁)) ^ j) ∧
      |iteratedDerivWithin j (fun s ↦ (‖ξ s‖ ^ 2)⁻¹ * ξ s k) (Icc a b) t| ≤
          ‖ξ t‖⁻¹ * (2 ^ jm * c ^ 4 * Layer.rowG c j * (18 * c ^ 12 * (A * L₁)) ^ j) := by
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hrow0 : ∀ j, 0 ≤ Layer.rowG c j := fun j ↦ by unfold Layer.rowG; positivity
  have hrow1 : ∀ j, 1 ≤ Layer.rowG c j := fun j ↦ by unfold Layer.rowG; exact one_le_pow₀ hc1
  set L : ℝ := A * L₁ with hLdef
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hL0 : 0 ≤ L := mul_nonneg hA0 hL₁
  have hnpos : ∀ t ∈ Icc a b, 0 < ‖ξ t‖ := fun t ht ↦ norm_pos_iff.2 (hξ0 t ht)
  have hξ' : ∀ j ≤ jm, ∀ t ∈ Icc a b, ‖iteratedDerivWithin j ξ (Icc a b) t‖ ≤
      Layer.rowG c j * L ^ j * ‖ξ t‖ := by
    intro j hj t ht
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      rw [iteratedDerivWithin_zero, pow_zero, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) (hrow1 0)
    · refine (hξ j hj t ht).trans ?_
      have h1 : A * L₁ ^ j ≤ L ^ j := by
        rw [hLdef, mul_pow]
        exact mul_le_mul_of_nonneg_right
            (by simpa using pow_le_pow_right₀ hA (Nat.one_le_iff_ne_zero.2 hpos.ne'))
            (pow_nonneg hL₁ _)
      calc A * Layer.rowG c j * L₁ ^ j * ‖ξ t‖ = Layer.rowG c j * (A * L₁ ^ j) * ‖ξ t‖ := by ring
        _ ≤ Layer.rowG c j * L ^ j * ‖ξ t‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (hrow0 j)) (norm_nonneg _)
  obtain ⟨⟨hqs, hqb⟩, -, -⟩ := Layer.xiShear_timeRows hab hc (jm := jm) hL0 ξ hξs hξ0 hξ'
  set q : ℝ → ℝ := fun s ↦ (‖ξ s‖ ^ 2)⁻¹ with hqdef
  have hcomp := fun j t (ht : t ∈ Icc a b) ↦ Layer.xiShear_timeRows_aux_comp hab ξ hξs k j t ht
  have hperps : ContDiffOn ℝ ∞ (fun s ↦ Layer.perp (ξ s) k) (Icc a b) :=
    (hcomp 0 a ⟨le_rfl, hab.le⟩).2.1
  have hcoms : ContDiffOn ℝ ∞ (fun s ↦ ξ s k) (Icc a b) := (hcomp 0 a ⟨le_rfl, hab.le⟩).1
  have hperpb : ∀ j ≤ jm, ∀ t ∈ Icc a b,
      ‖iteratedDerivWithin j (fun s ↦ Layer.perp (ξ s) k) (Icc a b) t‖ ≤
      Layer.rowG c j * L ^ j * ‖ξ t‖ := by
    intro j hj t ht
    rw [(hcomp j t ht).2.2.2, Real.norm_eq_abs]
    calc |Layer.perp (iteratedDerivWithin j ξ (Icc a b) t) k| ≤
          ‖Layer.perp (iteratedDerivWithin j ξ (Icc a b) t)‖ :=
          abs_apply_le_norm _ _
      _ = ‖iteratedDerivWithin j ξ (Icc a b) t‖ := frame2D_facts_aux_norm_perp _
      _ ≤ _ := hξ' j hj t ht
  have hcomb : ∀ j ≤ jm, ∀ t ∈ Icc a b, ‖iteratedDerivWithin j (fun s ↦ ξ s k) (Icc a b) t‖ ≤
      Layer.rowG c j * L ^ j * ‖ξ t‖ := by
    intro j hj t ht
    rw [(hcomp j t ht).2.2.1, Real.norm_eq_abs]
    exact (abs_apply_le_norm _ _).trans (hξ' j hj t ht)
  have hB1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have h18 : L ≤ 18 * c ^ 12 * L :=
    le_mul_of_one_le_left hL0 (by nlinarith [one_le_pow₀ (n := 12) hc1])
  have hR0 : 0 ≤ 18 * c ^ 12 * L := by positivity
  have hmain : ∀ (gf : ℝ → ℝ), ContDiffOn ℝ ∞ gf (Icc a b) →
      (∀ j ≤ jm, ∀ t ∈ Icc a b, ‖iteratedDerivWithin j gf (Icc a b) t‖ ≤
        Layer.rowG c j * L ^ j * ‖ξ t‖) →
      ContDiffOn ℝ ∞ (fun s ↦ q s * gf s) (Icc a b) ∧
      ∀ j ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j (fun s ↦ q s * gf s) (Icc a b) t| ≤
        ‖ξ t‖⁻¹ * (2 ^ jm * c ^ 4 * Layer.rowG c j * (18 * c ^ 12 * L) ^ j) := by
    intro gf hgs hgb
    refine ⟨hqs.mul hgs, fun j hj t ht ↦ ?_⟩
    have hqt0 : 0 ≤ q t := by rw [hqdef]; positivity
    have hleib := Layer.timeRows_siteShear_aux_leib hab (ContinuousLinearMap.mul ℝ ℝ)
        hB1 hqs hgs j ht
      (cf := fun i ↦ Layer.rowG c i) (cg := fun i ↦ Layer.rowG c i)
        (Rf := 18 * c ^ 12 * L) (Rg := L)
        (R := 18 * c ^ 12 * L)
      (X := q t) (Y := ‖ξ t‖) hrow0 hrow0 hqt0 (norm_nonneg _) hR0 hL0 le_rfl h18
      (fun i hi ↦ by
        rw [Real.norm_eq_abs];
            calc _ ≤ (‖ξ t‖ ^ 2)⁻¹ * (Layer.rowG c i * (18 * c ^ 12 * L) ^ i) := hqb i
                  (hi.trans hj) t ht
          _ = _ := by rw [hqdef]; ring)
      (fun i hi ↦ hgb i (hi.trans hj) t ht)
    have hfun : (fun s ↦ (ContinuousLinearMap.mul ℝ ℝ) (q s) (gf s)) = fun s ↦ q s * gf s := by
      rfl
    rw [hfun, Real.norm_eq_abs] at hleib
    refine hleib.trans ?_
    have hsum : ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * Layer.rowG c i * Layer.rowG c (j - i) ≤
        2 ^ jm * c ^ 4 * Layer.rowG c j := by
      calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Layer.rowG c i * Layer.rowG c (j - i)
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (c ^ 4 * Layer.rowG c j) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
                (timeRows_vLayer_dispValue_ring_s_unq_4_aux_rowG_split hc1 hij) (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ j * (c ^ 4 * Layer.rowG c j) := by
            rw [← Finset.sum_mul]
            congr 1
            have h := (Nat.sum_range_choose j)
            exact_mod_cast h
        _ ≤ 2 ^ jm * (c ^ 4 * Layer.rowG c j) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
              (mul_nonneg (pow_nonneg hc0 4) (hrow0 j))
        _ = _ := by ring
    have hqn : q t * ‖ξ t‖ = ‖ξ t‖⁻¹ := by grind
    calc (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Layer.rowG c i * Layer.rowG c (j - i)) *
          (18 * c ^ 12 * L) ^ j * (q t * ‖ξ t‖)
        ≤ (2 ^ jm * c ^ 4 * Layer.rowG c j) * (18 * c ^ 12 * L) ^ j * (q t * ‖ξ t‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (pow_nonneg hR0 _))
            (mul_nonneg hqt0 (norm_nonneg _))
      _ = _ := by rw [hqn, hLdef]; ring
  obtain ⟨hs1, hb1⟩ := hmain _ hperps hperpb
  obtain ⟨hs2, hb2⟩ := hmain _ hcoms hcomb
  exact ⟨hs1, hs2, fun j hj t ht ↦ ⟨hb1 j hj t ht, hb2 j hj t ht⟩⟩

/-- Rows of the shear term `Ω nd ξ^⊥ / |ξ|²`. -/
private theorem timeRows_vLayer_dispValue_ring_s_unq_4_aux_shearTermRows {a b : ℝ}
    (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) {jm : ℕ} {A L₁ : ℝ}
    (hA : 1 ≤ A) (hL₁ : 0 ≤ L₁) (ξ : ℝ → R2) (hξs : ContDiffOn ℝ ∞ ξ (Icc a b))
    (hξ0 : ∀ t ∈ Icc a b, ξ t ≠ 0)
    (hξ : ∀ j ≤ jm, ∀ t ∈ Icc a b, ‖iteratedDerivWithin j ξ (Icc a b) t‖ ≤
      A * Layer.rowG c j * L₁ ^ j * ‖ξ t‖) (k : Fin 2)
    (Ω nd : ℝ → ℝ) (hΩs : ContDiffOn ℝ ∞ Ω (Icc a b)) (hnds : ContDiffOn ℝ ∞ nd (Icc a b))
    {W : ℕ → ℝ} {Kw Cθ Ωbar δN : ℝ} (hW : Kit.Weight.SubMult Kw W) (hKw : 1 ≤ Kw) (hCθ : 1 ≤ Cθ)
    (hΩbar : 0 ≤ Ωbar) (hδN : 0 ≤ δN)
    (hnd : ∀ m ≤ jm, ∀ s ∈ Icc a b, |iteratedDerivWithin m nd (Icc a b) s| ≤ δN * W m)
    (hdomU : ∀ m ≤ jm, (18 * c ^ 12 * (A * L₁)) ^ m ≤ Cθ * W m)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hΩrows : ∀ m, 1 ≤ m → m ≤ jm → |iteratedDerivWithin m Ω (Icc a b) t| ≤ Ωbar * W m)
    (j : ℕ) (hj : j ≤ jm) :
    |iteratedDerivWithin j (fun s ↦
        Ω s * (nd s * ((‖ξ s‖ ^ 2)⁻¹ * Layer.perp (ξ s) k))) (Icc a b) t| ≤
      ‖ξ t‖⁻¹ * ((2 ^ jm * c ^ 4 * Layer.rowG c jm * 2 ^ jm) * Cθ * Kw * |Ω t| * (δN * W j) +
        (2 ^ jm * c ^ 4 * Layer.rowG c jm * 2 ^ jm * 2 ^ jm) * Cθ * Kw ^ 2 * Ωbar * δN *
          (if 1 ≤ j then W j else 0)) := by
  have hc1 : 1 ≤ c := by linarith
  have hrow0 : ∀ j, 0 ≤ Layer.rowG c j := fun j ↦ by unfold Layer.rowG; positivity
  have hrowmono : ∀ i n, i ≤ n → Layer.rowG c i ≤ Layer.rowG c n := fun i n h ↦ by
    unfold Layer.rowG; exact pow_le_pow_right₀ hc1 (by nlinarith)
  have hWpos := hW.pos
  have hCθ0 : 0 ≤ Cθ := zero_le_one.trans hCθ
  have hnpos : 0 < ‖ξ t‖ := norm_pos_iff.2 (hξ0 t ht)
  have hxi0 : 0 ≤ ‖ξ t‖⁻¹ := inv_nonneg.2 hnpos.le
  set Ru : ℝ := 18 * c ^ 12 * (A * L₁) with hRu
  have hRu0 : 0 ≤ Ru := by rw [hRu]; have := zero_le_one.trans hA; positivity
  set Cu : ℝ := 2 ^ jm * c ^ 4 with hCu
  have hCu0 : 0 ≤ Cu := by positivity
  obtain ⟨hus, -, hub⟩ := timeRows_vLayer_dispValue_ring_s_unq_4_aux_unitRows hab hc (jm := jm) hA
      hL₁ ξ hξs hξ0 hξ k
  set u : ℝ → ℝ := fun s ↦ (‖ξ s‖ ^ 2)⁻¹ * Layer.perp (ξ s) k
  have hub' : ∀ i ≤ jm, |iteratedDerivWithin i u (Icc a b) t| ≤
      ‖ξ t‖⁻¹ * (Cu * Layer.rowG c i * Ru ^ i) := fun i hi ↦ (hub i hi t ht).1
  have hPs : ContDiffOn ℝ ∞ (fun s ↦ nd s * u s) (Icc a b) := hnds.mul hus
  have hP : ∀ i ≤ jm, |iteratedDerivWithin i (fun s ↦ nd s * u s) (Icc a b) t| ≤
      ‖ξ t‖⁻¹ * (δN * Cu * Cθ * Kw * 2 ^ i * Layer.rowG c i) * W i := by
    intro i hi
    refine (Layer.timeRows_siteGrad_corr_aux_prod hab _ _ hnds hus i ht).trans ?_
    have hterm : ∀ r ∈ Finset.range (i + 1),
        (i.choose r : ℝ) * |iteratedDerivWithin r nd (Icc a b) t| * |iteratedDerivWithin (i - r)
        u (Icc a b) t| ≤
        (i.choose r : ℝ) * (‖ξ t‖⁻¹ * (δN * Cu * Cθ * Kw * Layer.rowG c i) * W i) := by
      intro r hr
      have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h1 := hnd r (hri.trans hi) t ht
      have h2 := hub' (i - r) (by omega)
      have h3 : Ru ^ (i - r) ≤ Cθ * W (i - r) := hdomU (i - r) (by omega)
      have h4 : W r * W (i - r) ≤ Kw * W i := by
        have := hW.mul_le r (i - r); rwa [Nat.add_sub_cancel' hri] at this
      calc |iteratedDerivWithin r nd (Icc a b) t| * |iteratedDerivWithin (i - r) u (Icc a b) t|
          ≤ (δN * W r) * (‖ξ t‖⁻¹ * (Cu * Layer.rowG c (i - r) * Ru ^ (i - r))) :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hδN (hWpos r).le)
        _ ≤ (δN * W r) * (‖ξ t‖⁻¹ * (Cu * Layer.rowG c i * (Cθ * W (i - r)))) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hδN (hWpos r).le)
            apply mul_le_mul_of_nonneg_left _ hxi0
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hrowmono _ _ (Nat.sub_le i r)) hCu0) h3
                (pow_nonneg hRu0 _)
              (mul_nonneg hCu0 (hrow0 i))
        _ = ‖ξ t‖⁻¹ * (δN * Cu * Cθ * Layer.rowG c i) * (W r * W (i - r)) := by ring
        _ ≤ ‖ξ t‖⁻¹ * (δN * Cu * Cθ * Layer.rowG c i) * (Kw * W i) :=
          mul_le_mul_of_nonneg_left h4 (by have := hrow0 i; positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hch : ∑ r ∈ Finset.range (i + 1), (i.choose r : ℝ) = 2 ^ i := by
      exact_mod_cast Nat.sum_range_choose i
    rw [hch]
    exact le_of_eq (by ring)
  refine (Layer.timeRows_siteGrad_corr_aux_prod hab _ _ hΩs hPs j ht).trans ?_
  rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
      iteratedDerivWithin_zero, Nat.sub_zero]
  have hT1 : |Ω t| * |iteratedDerivWithin j (fun s ↦ nd s * u s) (Icc a b) t| ≤
      ‖ξ t‖⁻¹ * ((2 ^ jm * c ^ 4 * Layer.rowG c jm * 2 ^ jm) * Cθ * Kw * |Ω t| * (δN * W j)) := by
    have h1 := hP j hj
    have h2 : δN * Cu * Cθ * Kw * 2 ^ j * Layer.rowG c j ≤
        δN * Cu * Cθ * Kw * 2 ^ jm * Layer.rowG c jm :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (by positivity))
        (hrowmono j jm hj) (hrow0 j) (by positivity)
    calc |Ω t| * |iteratedDerivWithin j (fun s ↦ nd s * u s) (Icc a b) t|
        ≤ |Ω t| * (‖ξ t‖⁻¹ * (δN * Cu * Cθ * Kw * 2 ^ jm * Layer.rowG c jm) * W j) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2 hxi0) (hWpos j).le)
      _ = _ := by rw [hCu]; ring
  have hT2 : ∑ m ∈ Finset.range j,
      ((j.choose (m + 1) : ℝ) * |iteratedDerivWithin (m + 1) Ω (Icc a b) t| *
        |iteratedDerivWithin (j - (m + 1)) (fun s ↦ nd s * u s) (Icc a b) t|) ≤
      ‖ξ t‖⁻¹ * ((2 ^ jm * c ^ 4 * Layer.rowG c jm * 2 ^ jm * 2 ^ jm) * Cθ * Kw ^ 2 * Ωbar * δN *
            (if 1 ≤ j then W j else 0)) := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0; simp
    rw [ite_eq_left (show 1 ≤ j from hjpos)]
    have hterm : ∀ m ∈ Finset.range j,
        (j.choose (m + 1) : ℝ) * |iteratedDerivWithin (m + 1) Ω (Icc a b) t| *
          |iteratedDerivWithin (j - (m + 1)) (fun s ↦ nd s * u s) (Icc a b) t| ≤
        (j.choose (m + 1) : ℝ) * (‖ξ t‖⁻¹ *
              (Ωbar * (δN * Cu * Cθ * Kw * 2 ^ j * Layer.rowG c j) * Kw) * W j) := by
      intro m hm
      have hmj : m + 1 ≤ j := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h1 := hΩrows (m + 1) (by omega) (hmj.trans hj)
      have h2 := hP (j - (m + 1)) (by omega)
      have h4 : W (m + 1) * W (j - (m + 1)) ≤ Kw * W j := by
        have := hW.mul_le (m + 1) (j - (m + 1)); rwa [Nat.add_sub_cancel' hmj] at this
      have h2j : (2 : ℝ) ^ (j - (m + 1)) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      have hrj : Layer.rowG c (j - (m + 1)) ≤ Layer.rowG c j := hrowmono _ _ (Nat.sub_le _ _)
      calc |iteratedDerivWithin (m + 1) Ω (Icc a b) t| * |iteratedDerivWithin (j - (m + 1))
            (fun s ↦ nd s * u s) (Icc a b) t|
          ≤ (Ωbar * W (m + 1)) * (‖ξ t‖⁻¹ *
            (δN * Cu * Cθ * Kw * 2 ^ (j - (m + 1)) * Layer.rowG c (j - (m + 1))) *
              W (j - (m + 1))) :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hΩbar (hWpos _).le)
        _ ≤ (Ωbar * W (m + 1)) * (‖ξ t‖⁻¹ *
            (δN * Cu * Cθ * Kw * 2 ^ j * Layer.rowG c j) * W (j - (m + 1))) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hΩbar (hWpos _).le)
            apply mul_le_mul_of_nonneg_right _ (hWpos _).le
            apply mul_le_mul_of_nonneg_left _ hxi0
            exact mul_le_mul (mul_le_mul_of_nonneg_left h2j (by positivity)) hrj (hrow0 _)
                (by positivity)
        _ = ‖ξ t‖⁻¹ * (Ωbar * (δN * Cu * Cθ * Kw * 2 ^ j * Layer.rowG c j)) *
            (W (m + 1) * W (j - (m + 1))) := by ring
        _ ≤ ‖ξ t‖⁻¹ * (Ωbar * (δN * Cu * Cθ * Kw * 2 ^ j * Layer.rowG c j)) * (Kw * W j) :=
            mul_le_mul_of_nonneg_left h4 (by have := hrow0 j; positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hch : ∑ m ∈ Finset.range j, (j.choose (m + 1) : ℝ) ≤ 2 ^ j := by
      have h := Nat.sum_range_choose j
      have h2 : ∑ m ∈ Finset.range j, j.choose (m + 1) ≤ ∑ m ∈ Finset.range (j + 1),
          j.choose m := by
        rw [Finset.sum_range_succ']; exact Nat.le_add_right _ _
      rw [h] at h2; exact_mod_cast h2
    have hin0 : 0 ≤ ‖ξ t‖⁻¹ * (Ωbar * (δN * Cu * Cθ * Kw * 2 ^ j * Layer.rowG c j) * Kw) * W j := by
      have := hrow0 j; have := hWpos j; positivity
    calc (∑ m ∈ Finset.range j, (j.choose (m + 1) : ℝ)) * (‖ξ t‖⁻¹ *
        (Ωbar * (δN * Cu * Cθ * Kw * 2 ^ j * Layer.rowG c j) * Kw) * W j)
        ≤ 2 ^ j * (‖ξ t‖⁻¹ * (Ωbar * (δN * Cu * Cθ * Kw * 2 ^ j * Layer.rowG c j) * Kw) * W j) :=
          mul_le_mul_of_nonneg_right hch hin0
      _ = ‖ξ t‖⁻¹ * ((Cu * Layer.rowG c j * 2 ^ j * 2 ^ j) * Cθ * Kw ^ 2 * Ωbar * δN * W j) := by
        ring
      _ ≤ ‖ξ t‖⁻¹ * ((Cu * Layer.rowG c jm * 2 ^ jm * 2 ^ jm) * Cθ * Kw ^ 2 * Ωbar * δN * W j) := by
          apply mul_le_mul_of_nonneg_left _ hxi0
          have h2 : (2 : ℝ) ^ j ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hj
          have hr := hrowmono j jm hj
          apply mul_le_mul_of_nonneg_right _ (hWpos j).le
          apply mul_le_mul_of_nonneg_right _ hδN
          apply mul_le_mul_of_nonneg_right _ hΩbar
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hCθ0
          have hrm0 : 0 ≤ Cu * Layer.rowG c jm := mul_nonneg hCu0 (hrow0 jm)
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr hCu0) h2 (by positivity) hrm0)
              h2 (by positivity)
            (mul_nonneg hrm0 (by positivity))
      _ = _ := by rw [hCu]
  have hsum0 := add_le_add hT1 hT2
  linarith [hsum0]

set_option maxHeartbeats 800000 in
-- 239250 heartbeats: 25 `positivity`, 18 `linarith`, 16 `omega`; 412-line proof, 47-line statement
/-- Rows of the leading part of the layer velocity at the displaced site. -/
theorem timeRows_vLayer_dispValue_ring_s_asm_4_aux_V0 (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg Cg' : ℝ) (hCg : 0 ≤ Cg) (hCg' : 0 ≤ Cg') (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (h : Layer.StructuredShearTimeRowsRing g Kop Pr χ₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      C * Real.log p.N ^ C ≤ p.N ^ (p.β / 4) ∧
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (d : ℝ → R2) (δ Kw : ℝ) (W : ℕ → ℝ), ContDiffOn ℝ ∞ d (Icc t₁ B.τ) → 0 ≤ δ → δ ≤ g.R₀ / 8 →
      δ ≤ min (1 / 8) (g.R₀ / 16) →
      (∀ s ∈ Icc t₁ B.τ, ‖d s‖ ≤ δ) →
      ∀ (δ₁ : ℝ), 0 ≤ δ₁ → δ ≤ δ₁ →
      (∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ, ‖iteratedDerivWithin a d (Icc t₁ B.τ) s‖ ≤ δ₁ * W a) →
      ∀ (δN : ℝ), 0 ≤ δN → (∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ inner ℝ (R.xi p.N s) (d s)) (Icc t₁ B.τ) s| ≤ δN * W a) →
      ∀ (Ωbar : ℝ), 0 ≤ Ωbar → (∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s)
            (Icc t₁ B.τ) s| ≤ Ωbar * W a) →
      Kit.Weight.SubMult Kw W → 1 ≤ Kw → (∀ a, 0 ≤ W a) → 1 ≤ W 0 →
      ∀ (Cδ : ℝ), 0 ≤ Cδ → δ₁ ≤ Cδ * p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge Cg' →
      ∀ (M : ℝ), 1 ≤ M → (∀ a ≤ i + 1, δ₁ * W a ≤ M) →
      ∀ (Cθ : ℝ), 1 ≤ Cθ → (∀ a ≤ i + 1, (L + bbar * B.sigma κ) ^ a ≤ Cθ * W a) →
      ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (Icc t₁ B.τ) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        (∀ k : Fin 2,
          |iteratedDerivWithin j' (fun s ↦
              ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (d s)) k) (Icc t₁ B.τ) t| ≤
            C * Real.log p.N ^ C * Cθ * Kw ^ (i + 2) * |R.Omega p.N (Layer.ramp Pr B Nprev)
              p.thetaSeed t| * ‖R.xi p.N t‖⁻¹ * (δN * W j') +
            C * Real.log p.N ^ C * Cθ * Kw ^ (i + 3) * Ωbar * ‖R.xi p.N t‖⁻¹ *
              (δN * (if 1 ≤ j' then W j' else 0)) +
            C * Cθ * Kw ^ (i + 2) * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^
              (-(13 / 8 * p.β)) * (δ₁ * W j')) ∧
        |iteratedDerivWithin j' (fun s ↦
            inner ℝ (R.xi p.N s) ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (d s)))
            (Icc t₁ B.τ) t| ≤
          C * Real.log p.N ^ C * Cθ ^ 2 * Kw ^ (i + 3) * ‖R.xi p.N t‖ *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
            p.N ^ (-(13 / 8 * p.β)) * (δ₁ * W j') := by
  classical
  obtain ⟨c, hc1, NthrA, hA⟩ := Layer.nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg
  obtain ⟨NthrD, hD⟩ := time_rates_site_grad_disp_ring g Kop hK Pr χ₀ hχ h β Cg Cg' hCg hCg'
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10
  set c' : ℝ := max c 2
  have hc'2 : 2 ≤ c' := le_max_right _ _
  have hcc' : c ≤ c' := le_max_left _ _
  have hc'1 : 1 ≤ c' := by linarith
  set C0 : ℝ := 4 ^ (m0β + 2) * Layer.rowG c' (m0β + 2) *
      (2 ^ (m0β + 2) * c' ^ 4 * Layer.rowG c' (m0β + 2) * 2 ^ (m0β + 2) * 2 ^ (m0β + 2)) *
    (18 * c' ^ 12) ^ (m0β + 2) with hC0
  have hrowG0 : ∀ n, 0 ≤ Layer.rowG c' n := fun n ↦ by unfold Layer.rowG; positivity
  have hrowG1 : ∀ n, 1 ≤ Layer.rowG c' n := fun n ↦ by unfold Layer.rowG; exact one_le_pow₀ hc'1
  have hrowGm : ∀ a n, a ≤ n → Layer.rowG c' a ≤ Layer.rowG c' n := fun a n h ↦ by
    unfold Layer.rowG; exact pow_le_pow_right₀ hc'1 (by nlinarith)
  have hSh1 : 1 ≤ 2 ^ (m0β + 2) * c' ^ 4 * Layer.rowG c' (m0β + 2) * 2 ^ (m0β + 2) * 2 ^
      (m0β + 2) := by
    have h2 : (1 : ℝ) ≤ 2 ^ (m0β + 2) := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ c' ^ 4 := one_le_pow₀ hc'1
    exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h2 h4) (hrowG1 _)) h2) h2
  have h18 : (1 : ℝ) ≤ 18 * c' ^ 12 := by nlinarith [one_le_pow₀ (n := 12) hc'1]
  have hC01 : 1 ≤ C0 := by
    rw [hC0]; exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hrowG1 _)) hSh1)
        (one_le_pow₀ h18)
  set C : ℝ := C0 + c' * (m0β + 3) + 1 with hCdef
  have hcm0 : (0 : ℝ) ≤ c' * ((m0β : ℝ) + 3) := by positivity
  have hC1 : 1 ≤ C := by rw [hCdef]; linarith
  have hCC0 : C0 ≤ C := by rw [hCdef]; linarith
  have hCexp : c' * ((m0β : ℝ) + 3) ≤ C := by rw [hCdef]; linarith
  rcases le_or_gt β 0 with hβ0 | hβpos
  · refine ⟨C, hC1, 0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) (not_lt.2 hβ0)⟩
  obtain ⟨Nlg, hNlg⟩ := Layer.polylog_absorb C C (β / 4) (by positivity)
  refine ⟨C, hC1, max NthrA (max NthrD (max Nlg (Real.exp 1))), fun p hpβ hpN ↦ ?_⟩
  have hNA : NthrA ≤ p.N := le_trans (le_max_left _ _) hpN
  have hND : NthrD ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hNlg' : Nlg ≤ p.N :=
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hNe : Real.exp 1 ≤ p.N :=
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hNpos : 0 < p.N := p.N_pos
  have hlg1 : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hlg0 : 0 ≤ Real.log p.N := by linarith
  have hrel : p.β = β := hpβ
  refine ⟨by rw [hrel]; exact hNlg p.N hNlg', ?_⟩
  intro κ B R K Nprev hH hAmp i L hBg hi hNL t₁ bbar ht₁ ht₁τ hamp d δ Kw W hds hδ0 hδR _ _
      δ₁ hδ₁0 _ hdrows
    δN hδN0 hnd Ωbar hΩ0 hΩrows hW hKw hW0 hW1 Cδ _ _ M hM _ Cθ hCθ hΘW hF0s j' hj' t ht
  have hJ : t₁ < B.τ := ht₁τ
  have hU := uniqueDiffOn_Icc hJ
  have hm0 : p.m0 = m0β := by unfold Layer.LayerParams.m0; rw [hpβ]
  have hj'm : j' ≤ m0β + 1 := by rw [← hm0]; omega
  have hi1m : i + 1 ≤ m0β + 2 := by rw [← hm0]; omega
  have hPL : K.P ≤ L := hBg.planar.P_le
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hKw0 : 0 ≤ Kw := by linarith
  have hCθ0 : 0 ≤ Cθ := by linarith
  have hNprev1 : 1 ≤ Nprev := hH.gauge.Nprev.1
  have htIn : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (by positivity)) ht₁
  have htI : t ∈ Icc B.tIn B.τ := ⟨htIn.trans ht.1, ht.2⟩
  have hbbar : 0 ≤ bbar := by
    have h0 := hamp 0 (Nat.zero_le _) t ht
    rw [pow_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hσ0 : 0 ≤ B.sigma κ := by simp only [Layer.Background.sigma]; exact Real.sqrt_nonneg _
  have hLL : L ≤ L + bbar * B.sigma κ := le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hν0 : 0 ≤ B.nu κ p.N := by simp only [Layer.Background.nu]; positivity
  have hθ0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hg0 : 0 ≤ R.growth t := (hH.growth_pos t htI).le
  set X : ℝ := B.nu κ p.N * (R.growth t * p.thetaSeed) with hX
  obtain ⟨⟨hξs, hRs⟩, hArows⟩ := hA p hpβ hNA R K Nprev hH hAmp i L hBg hPL t₁ bbar ht₁ ht₁τ hamp
  have hξ0 : ∀ s ∈ Icc t₁ B.τ, R.xi p.N s ≠ 0 :=
    fun s hs ↦ Layer.structuredShearTimeRows_ring_s_asm_3_aux_xi_ne R K hH s ⟨htIn.trans hs.1, hs.2⟩
  have hξrows : ∀ m ≤ i + 1, ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin m (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) s‖ ≤
        Real.log p.N ^ c' * Layer.rowG c' m * L ^ m * ‖R.xi p.N s‖ := by
    intro m hm s hs
    refine ((hArows m hm s hs).1).trans ?_
    have h1 : Layer.rowG c m ≤ Layer.rowG c' m := timeRows_solOp_aux_rowG_mono hc1 hcc' m
    have h2 : Real.log p.N ^ c ≤ Real.log p.N ^ c' := Real.rpow_le_rpow_of_exponent_le hlg1 hcc'
    have := norm_nonneg (R.xi p.N s)
    calc Layer.rowG c m * Real.log p.N ^ c * L ^ m * ‖R.xi p.N s‖ =
          Real.log p.N ^ c * Layer.rowG c m * L ^ m * ‖R.xi p.N s‖ := by ring
      _ ≤ Real.log p.N ^ c' * Layer.rowG c' m * L ^ m * ‖R.xi p.N s‖ := by
          have hr0 : 0 ≤ Layer.rowG c m := by unfold Layer.rowG; positivity
          gcongr
  set E : ℝ → (R2 →L[ℝ] R2) := fun s ↦ fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0 +
      R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi p.N s) with hE
  have hErows : ∀ m ≤ i + 1, ‖iteratedDerivWithin m E (Icc t₁ B.τ) t‖ ≤
      (X * p.N ^ (-(13 / 8 * p.β))) * (L + bbar * B.sigma κ) ^ m := by
    intro m hm
    have h0d : ∀ a ≤ i + 1, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun _ : ℝ ↦ (0 : R2)) (Icc t₁ B.τ) s‖ ≤ 0 * W a := by
      norm_num
    have h :=
      (hD p hpβ hND R K Nprev hH hAmp i L hBg hi hNL t₁ bbar ht₁ ht₁τ hamp (fun _ ↦ 0) 0 Kw W
          contDiffOn_const le_rfl
      (by linarith [g.R₀_pos]) (by refine le_min (by norm_num) (by linarith [g.R₀_pos]))
        (fun s _ ↦ by simp) 0 le_rfl le_rfl h0d
      hW hKw hW0 hW1 0 le_rfl (by simp) M hM (fun a _ ↦ by simp; linarith) Cθ hCθ hΘW m hm t ht).1
    have hfun : (fun s ↦ fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) ((fun _ : ℝ ↦ (0 : R2)) s) +
        R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi p.N s)) =
          E := by funext s; simp [hE]
    rw [hfun] at h
    refine h.trans ?_
    have : (1 + (0 : ℝ)) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
        (0 * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) *
        (B.nu κ p.N * p.thetaPark) * W m = 0 := by ring
    rw [this, add_zero, hX]; exact le_of_eq (by ring)
  have hΩs := Layer.structuredShearTimeRows_ring_s_asm_3_aux_Omega_smooth Pr R Nprev hRs
  set L₁ : ℝ := Real.log p.N ^ c' * L with hL₁
  have hLg1 : 1 ≤ Real.log p.N ^ c' := Real.one_le_rpow hlg1 (by linarith)
  have hL₁0 : 0 ≤ L₁ := by rw [hL₁]; positivity
  obtain ⟨-, -, hS⟩ := Layer.xiShear_timeRows ht₁τ hc'2 (jm := i + 1) hL₁0
      (fun s ↦ R.xi p.N s) hξs hξ0
      (fun m hm s hs ↦ by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rw [iteratedDerivWithin_zero, pow_zero, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) (hrowG1 0)
    · refine (hξrows m hm s hs).trans ?_
      rw [hL₁, mul_pow]
      have hr0 : 0 ≤ Layer.rowG c' m := hrowG0 m
      have hpow : Real.log p.N ^ c' ≤ (Real.log p.N ^ c') ^ m := le_self_pow₀ hLg1 (by omega)
      calc Real.log p.N ^ c' * Layer.rowG c' m * L ^ m * ‖R.xi p.N s‖ =
            Layer.rowG c' m * (Real.log p.N ^ c' * L ^ m) * ‖R.xi p.N s‖ := by ring
        _ ≤ Layer.rowG c' m * ((Real.log p.N ^ c') ^ m * L ^ m) * ‖R.xi p.N s‖ := by gcongr)
  have hEs : ContDiffOn ℝ ∞ E (Icc t₁ B.τ) := hF0s.add (hΩs.smul hS.1)
  have hsplit : ∀ s, fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0 =
      E s - R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi p.N s) :=
        fun s ↦ by
    cas
  have hshear_apply : ∀ s (v : R2) (k : Fin 2), (Layer.shearCLM (R.xi p.N s) v) k =
      inner ℝ (R.xi p.N s) v * ((‖R.xi p.N s‖ ^ 2)⁻¹ * Layer.perp (R.xi p.N s) k) := fun s v k ↦ by
    have h2 : (innerSL ℝ (R.xi p.N s)) v = inner ℝ (R.xi p.N s) v := by simp
    simp only [Layer.shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, h2, smul_smul,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hEd_s : ContDiffOn ℝ ∞ (fun s ↦ (E s) (d s)) (Icc t₁ B.τ) := hEs.clm_apply hds
  have hEd : ‖iteratedDerivWithin j' (fun s ↦ (E s) (d s)) (Icc t₁ B.τ) t‖ ≤
      2 ^ j' * Cθ * Kw * (X * p.N ^ (-(13 / 8 * p.β))) * δ₁ * W j' :=
    timeRows_vLayer_dispValue_ring_s_asm_4_aux_clmApplyRows hJ E d hEs hds j' t ht
      (X * p.N ^ (-(13 / 8 * p.β))) δ₁ Cθ Kw
      (by positivity) hδ₁0 hCθ0 W hW hW0 (fun m ↦ (L + bbar * B.sigma κ) ^ m)
        (fun m hm ↦ hErows m (by omega))
      (fun m hm ↦ hΘW m (by omega)) (fun m hm ↦ hdrows m (by omega) t ht)
  have hEdk : ∀ k : Fin 2, |iteratedDerivWithin j' (fun s ↦ ((E s) (d s)) k) (Icc t₁ B.τ) t| ≤
      2 ^ j' * Cθ * Kw * (X * p.N ^ (-(13 / 8 * p.β))) * δ₁ * W j' := fun k ↦ by
    rw [(Layer.xiShear_timeRows_aux_comp hJ (fun s ↦ (E s) (d s)) hEd_s k j' t ht).2.2.1]
    exact (abs_apply_le_norm _ _).trans hEd
  set nd : ℝ → ℝ := fun s ↦ inner ℝ (R.xi p.N s) (d s)
  have hnds : ContDiffOn ℝ ∞ nd (Icc t₁ B.τ) := hξs.inner ℝ hds
  set Cu : ℝ := (18 * c' ^ 12 * Real.log p.N ^ c') ^ (i + 1) * Cθ with hCu
  have h18lg : 1 ≤ 18 * c' ^ 12 * Real.log p.N ^ c' := one_le_mul_of_one_le_of_one_le h18 hLg1
  have hCu1 : 1 ≤ Cu := by rw [hCu]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h18lg) hCθ
  have hdomU : ∀ m ≤ i + 1, (18 * c' ^ 12 * (Real.log p.N ^ c' * L)) ^ m ≤ Cu * W m := by
    intro m hm
    have h1 : (18 * c' ^ 12 * (Real.log p.N ^ c' * L)) ^ m =
        (18 * c' ^ 12 * Real.log p.N ^ c') ^ m * L ^ m := by
      ring
    rw [h1, hCu]
    have h2 : (18 * c' ^ 12 * Real.log p.N ^ c') ^ m ≤
        (18 * c' ^ 12 * Real.log p.N ^ c') ^ (i + 1) := pow_le_pow_right₀ h18lg hm
    have h3 : L ^ m ≤ Cθ * W m := (pow_le_pow_left₀ hL0 hLL m).trans (hΘW m hm)
    calc (18 * c' ^ 12 * Real.log p.N ^ c') ^ m * L ^ m ≤
          (18 * c' ^ 12 * Real.log p.N ^ c') ^ (i + 1) * (Cθ * W m) :=
          mul_le_mul h2 h3 (pow_nonneg hL0 _) (by positivity)
      _ = _ := by ring
  have hshear : ∀ k : Fin 2,
      |iteratedDerivWithin j' (fun s ↦ R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s *
      (nd s * ((‖R.xi p.N s‖ ^ 2)⁻¹ * Layer.perp (R.xi p.N s) k))) (Icc t₁ B.τ) t| ≤
      ‖R.xi p.N t‖⁻¹ * ((2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1)) * Cu * Kw *
        |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| * (δN * W j') +
        (2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) * 2 ^ (i + 1)) * Cu * Kw ^
            2 * Ωbar * δN *
          (if 1 ≤ j' then W j' else 0)) := fun k ↦
    timeRows_vLayer_dispValue_ring_s_unq_4_aux_shearTermRows hJ hc'2 (jm := i + 1) hLg1 hL0
            (fun s ↦ R.xi p.N s) hξs hξ0 hξrows k
      (fun s ↦ R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s) nd hΩs hnds hW hKw hCu1 hΩ0 hδN0
      (fun m hm s hs ↦ hnd m hm s hs) hdomU ht (fun m _ hm ↦ hΩrows m hm t ht) j' hj'
  have hfun : ∀ k : Fin 2, (fun s ↦ ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (d s)) k) =
      (fun s ↦ ((E s) (d s)) k) - fun s ↦ R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s *
        (nd s * ((‖R.xi p.N s‖ ^ 2)⁻¹ * Layer.perp (R.xi p.N s) k)) := fun k ↦ by
    funext s
    rw [Pi.sub_apply, hsplit s, sub_apply, PiLp.sub_apply, smul_apply, PiLp.smul_apply,
      smul_eq_mul, hshear_apply s (d s) k]
  have hsh_s : ∀ k : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s *
      (nd s * ((‖R.xi p.N s‖ ^ 2)⁻¹ * Layer.perp (R.xi p.N s) k))) (Icc t₁ B.τ) := fun k ↦
    hΩs.mul (hnds.mul (timeRows_vLayer_dispValue_ring_s_unq_4_aux_unitRows hJ hc'2 (jm := i + 1)
      hLg1 hL0 _ hξs hξ0 hξrows k).1)
  have hEdk_s : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ ((E s) (d s)) k) (Icc t₁ B.τ) := fun k ↦
    (Layer.xiShear_timeRows_aux_comp hJ (fun s ↦ (E s) (d s)) hEd_s k 0 t ht).1
  have h2j : (2 : ℝ) ^ j' ≤ C0 := by
    have h1 : (2 : ℝ) ^ j' ≤ 4 ^ (m0β + 2) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) j').trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [hC0]
    have hrest : (1 : ℝ) ≤ Layer.rowG c' (m0β + 2) *
        (2 ^ (m0β + 2) * c' ^ 4 * Layer.rowG c' (m0β + 2) * 2 ^ (m0β + 2) * 2 ^ (m0β + 2)) *
        (18 * c' ^ 12) ^ (m0β + 2) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hrowG1 _) hSh1)
              (one_le_pow₀ h18)
    calc (2 : ℝ) ^ j' ≤ 4 ^ (m0β + 2) * 1 := by rw [mul_one]; exact h1
      _ ≤ 4 ^ (m0β + 2) * (Layer.rowG c' (m0β + 2) *
          (2 ^ (m0β + 2) * c' ^ 4 * Layer.rowG c' (m0β + 2) * 2 ^ (m0β + 2) * 2 ^ (m0β + 2)) *
        (18 * c' ^ 12) ^ (m0β + 2)) := mul_le_mul_of_nonneg_left hrest (by positivity)
      _ = _ := by ring
  have hKwi : Kw ≤ Kw ^ (i + 2) := le_self_pow₀ hKw (by omega)
  have hKwi2 : Kw ^ 2 ≤ Kw ^ (i + 3) := pow_le_pow_right₀ hKw (by omega)
  have hlgC : Real.log p.N ^ (c' * ((i : ℝ) + 1)) ≤ Real.log p.N ^ C := by
    refine Real.rpow_le_rpow_of_exponent_le hlg1 (le_trans ?_ hCexp)
    have hi' : (i : ℝ) + 1 ≤ (m0β : ℝ) + 2 := by exact_mod_cast hi1m
    have : (i : ℝ) + 1 ≤ (m0β : ℝ) + 3 := by linarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have hshC1 : (2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1)) * Cu * Kw ≤
      C * Real.log p.N ^ C * Cθ * Kw ^ (i + 2) := by
    have hA1 : (2 : ℝ) ^ (i + 1) ≤ 2 ^ (m0β + 2) := pow_le_pow_right₀ (by norm_num) hi1m
    have hA2 : Layer.rowG c' (i + 1) ≤ Layer.rowG c' (m0β + 2) := hrowGm _ _ hi1m
    have hA3 : (18 * c' ^ 12 : ℝ) ^ (i + 1) ≤ (18 * c' ^ 12) ^ (m0β + 2) :=
      pow_le_pow_right₀ h18 hi1m
    have hCu_le : Cu ≤ (18 * c' ^ 12) ^ (m0β + 2) * Real.log p.N ^ C * Cθ := by
      rw [hCu, mul_pow]
      have hlgpow : (Real.log p.N ^ c') ^ (i + 1) = Real.log p.N ^ (c' * ((i : ℝ) + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlg0]; push_cast; ring_nf
      rw [hlgpow]
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul hA3 hlgC (Real.rpow_nonneg hlg0 _) (by positivity)) hCθ0
    have hB : (2 : ℝ) ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) * (18 * c' ^ 12) ^
        (m0β + 2) ≤ C0 := by
      rw [hC0]
      have h22 : (1 : ℝ) ≤ 2 ^ (m0β + 2) := one_le_pow₀ (by norm_num)
      have h4 : (2 : ℝ) ^ (m0β + 2) ≤ 4 ^ (m0β + 2) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hr1 := hrowG1 (m0β + 2); have hr0 := hrowG0 (i + 1)
      calc (2 : ℝ) ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) *
            (18 * c' ^ 12) ^ (m0β + 2)
          ≤ 4 ^ (m0β + 2) * c' ^ 4 * Layer.rowG c' (m0β + 2) * 2 ^ (m0β + 2) * (18 * c' ^ 12) ^
            (m0β + 2) := by
            gcongr
            · exact hA1.trans h4
        _ = 4 ^ (m0β + 2) * 1 * (2 ^ (m0β + 2) * c' ^ 4 * Layer.rowG c' (m0β + 2) * 1 * 1) *
            (18 * c' ^ 12) ^ (m0β + 2) := by ring
        _ ≤ 4 ^ (m0β + 2) * Layer.rowG c' (m0β + 2) *
            (2 ^ (m0β + 2) * c' ^ 4 * Layer.rowG c' (m0β + 2) * 2 ^ (m0β + 2) * 2 ^ (m0β + 2)) *
            (18 * c' ^ 12) ^ (m0β + 2) := by gcongr
    calc (2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1)) * Cu * Kw
        ≤ (2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1)) *
          ((18 * c' ^ 12) ^ (m0β + 2) * Real.log p.N ^ C * Cθ) * Kw ^ (i + 2) := by
          have : 0 ≤ (2 : ℝ) ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) := by
            have := hrowG0 (i + 1); positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hCu_le this) hKwi hKw0 (by positivity)
      _ = (2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) *
          (18 * c' ^ 12) ^ (m0β + 2)) *
          Real.log p.N ^ C * Cθ * Kw ^ (i + 2) := by ring
      _ ≤ C0 * Real.log p.N ^ C * Cθ * Kw ^ (i + 2) := by gcongr
      _ ≤ C * Real.log p.N ^ C * Cθ * Kw ^ (i + 2) := by gcongr
  have hshC2 : (2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) * 2 ^ (i + 1)) *
      Cu * Kw ^
      2 ≤ C * Real.log p.N ^ C * Cθ * Kw ^ (i + 3) := by
    have hA1 : (2 : ℝ) ^ (i + 1) ≤ 2 ^ (m0β + 2) := pow_le_pow_right₀ (by norm_num) hi1m
    have hA2 : Layer.rowG c' (i + 1) ≤ Layer.rowG c' (m0β + 2) := hrowGm _ _ hi1m
    have hA3 : (18 * c' ^ 12 : ℝ) ^ (i + 1) ≤ (18 * c' ^ 12) ^ (m0β + 2) :=
      pow_le_pow_right₀ h18 hi1m
    have hCu_le : Cu ≤ (18 * c' ^ 12) ^ (m0β + 2) * Real.log p.N ^ C * Cθ := by
      rw [hCu, mul_pow]
      have hlgpow : (Real.log p.N ^ c') ^ (i + 1) = Real.log p.N ^ (c' * ((i : ℝ) + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlg0]; push_cast; ring_nf
      rw [hlgpow]
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul hA3 hlgC (Real.rpow_nonneg hlg0 _) (by positivity)) hCθ0
    have hB : (2 : ℝ) ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) * 2 ^ (i + 1) *
        (18 * c' ^ 12) ^ (m0β + 2) ≤ C0 := by
      rw [hC0]
      have h4 : (2 : ℝ) ^ (m0β + 2) ≤ 4 ^ (m0β + 2) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hr1 := hrowG1 (m0β + 2); have hr0 := hrowG0 (i + 1)
      calc (2 : ℝ) ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) * 2 ^ (i + 1) *
            (18 * c' ^ 12) ^ (m0β + 2)
          ≤ 4 ^ (m0β + 2) * c' ^ 4 * Layer.rowG c' (m0β + 2) * 2 ^ (m0β + 2) * 2 ^ (m0β + 2) *
            (18 * c' ^ 12) ^ (m0β + 2) := by
            gcongr
            · exact hA1.trans h4
        _ = 4 ^ (m0β + 2) * 1 * (2 ^ (m0β + 2) * c' ^ 4 *
            Layer.rowG c' (m0β + 2) * 2 ^ (m0β + 2) * 1) * (18 * c' ^ 12) ^ (m0β + 2) := by ring
        _ ≤ 4 ^ (m0β + 2) * Layer.rowG c' (m0β + 2) *
            (2 ^ (m0β + 2) * c' ^ 4 * Layer.rowG c' (m0β + 2) * 2 ^ (m0β + 2) * 2 ^ (m0β + 2)) *
            (18 * c' ^ 12) ^ (m0β + 2) := by gcongr; exact one_le_pow₀ (by norm_num)
    calc (2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) * 2 ^ (i + 1)) * Cu * Kw ^ 2
        ≤ (2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) * 2 ^ (i + 1)) *
          ((18 * c' ^ 12) ^ (m0β + 2) * Real.log p.N ^ C * Cθ) *
          Kw ^ (i + 3) := by
          have : 0 ≤ (2 : ℝ) ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) *
              2 ^ (i + 1) := by
            have := hrowG0 (i + 1); positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hCu_le this) hKwi2 (by positivity)
              (by positivity)
      _ = (2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) * 2 ^ (i + 1) *
          (18 * c' ^ 12) ^ (m0β + 2)) * Real.log p.N ^ C * Cθ *
          Kw ^ (i + 3) := by ring
      _ ≤ C0 * Real.log p.N ^ C * Cθ * Kw ^ (i + 3) := by gcongr
      _ ≤ C * Real.log p.N ^ C * Cθ * Kw ^ (i + 3) := by gcongr
  have hEC : 2 ^ j' * Cθ * Kw * (X * p.N ^ (-(13 / 8 * p.β))) * δ₁ * W j' ≤
      C * Cθ * Kw ^ (i + 2) * (B.nu κ p.N * (R.growth t * p.thetaSeed)) * p.N ^ (-(13 / 8 * p.β)) *
        (δ₁ * W j') := by
    have hw := hW0 j'
    have : 2 ^ j' * Cθ * Kw ≤ C * Cθ * Kw ^ (i + 2) := by
      calc (2 : ℝ) ^ j' * Cθ * Kw ≤ C * Cθ * Kw := by gcongr; exact h2j.trans hCC0
        _ ≤ C * Cθ * Kw ^ (i + 2) := mul_le_mul_of_nonneg_left hKwi (by positivity)
    calc 2 ^ j' * Cθ * Kw * (X * p.N ^ (-(13 / 8 * p.β))) * δ₁ * W j' =
          (2 ^ j' * Cθ * Kw) * (X * p.N ^ (-(13 / 8 * p.β)) * δ₁ * W j') := by ring
      _ ≤ (C * Cθ * Kw ^ (i + 2)) * (X * p.N ^ (-(13 / 8 * p.β)) * δ₁ * W j') :=
        mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by rw [hX]; ring
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [hfun k, iteratedDerivWithin_sub ht hU
        (((hEdk_s k).of_le (WithTop.coe_le_coe.mpr (le_top (a := ((j' : ℕ) : ℕ∞))))) t ht)
      (((hsh_s k).of_le (WithTop.coe_le_coe.mpr (le_top (a := ((j' : ℕ) : ℕ∞))))) t ht)]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (hEdk k) (hshear k)).trans ?_
    have hWj := hW0 j'
    have hT1 : ‖R.xi p.N t‖⁻¹ *
        ((2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1)) * Cu * Kw *
        |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| * (δN * W j')) ≤
        C * Real.log p.N ^ C * Cθ * Kw ^ (i + 2) * |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed
            t| * ‖R.xi p.N t‖⁻¹ * (δN * W j') := by
      calc ‖R.xi p.N t‖⁻¹ * ((2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1)) *
          Cu * Kw *
          |R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| * (δN * W j'))
          = ((2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1)) * Cu * Kw) *
            (|R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| *
              ‖R.xi p.N t‖⁻¹ * (δN * W j')) := by
              ring
        _ ≤ (C * Real.log p.N ^ C * Cθ * Kw ^ (i + 2)) *
            (|R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed t| * ‖R.xi p.N t‖⁻¹ * (δN * W j')) :=
            mul_le_mul_of_nonneg_right hshC1 (by positivity)
        _ = _ := by ring
    have hT2 : ‖R.xi p.N t‖⁻¹ *
        ((2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^ (i + 1) * 2 ^ (i + 1)) * Cu * Kw ^
          2 * Ωbar * δN *
        (if 1 ≤ j' then W j' else 0)) ≤
        C * Real.log p.N ^ C * Cθ * Kw ^ (i + 3) * Ωbar * ‖R.xi p.N t‖⁻¹ *
          (δN * (if 1 ≤ j' then W j' else 0)) := by
      calc ‖R.xi p.N t‖⁻¹ * ((2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^
          (i + 1) * 2 ^ (i + 1)) * Cu * Kw ^ 2 * Ωbar * δN *
          (if 1 ≤ j' then W j' else 0))
          = ((2 ^ (i + 1) * c' ^ 4 * Layer.rowG c' (i + 1) * 2 ^
            (i + 1) * 2 ^ (i + 1)) * Cu * Kw ^ 2) *
            (Ωbar * ‖R.xi p.N t‖⁻¹ * (δN * (if 1 ≤ j' then W j' else 0))) := by ring
        _ ≤ (C * Real.log p.N ^ C * Cθ * Kw ^ (i + 3)) *
            (Ωbar * ‖R.xi p.N t‖⁻¹ * (δN * (if 1 ≤ j' then W j' else 0))) :=
            mul_le_mul_of_nonneg_right hshC2 (by positivity)
        _ = _ := by ring
    rw [mul_add]
    linarith [hT1, hT2, hEC]
  · have hfunb :
        (fun s ↦ inner ℝ (R.xi p.N s) ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) 0) (d s))) =
        fun s ↦ inner ℝ (R.xi p.N s) ((E s) (d s)) := by
      funext s
      rw [hsplit s, sub_apply, inner_sub_right, smul_apply, inner_smul_right]
      have : inner ℝ (R.xi p.N s) ((Layer.shearCLM (R.xi p.N s)) (d s)) = 0 := by
        simp only [Layer.shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply,
            inner_smul_right,
          Tower.frame2D_facts_aux_inner_self_perp, mul_zero]
      rw [this, mul_zero, sub_zero]
    rw [hfunb]
    have hL' : ∀ m ≤ j', L ^ m ≤ Cθ * W m :=
      fun m hm ↦ (pow_le_pow_left₀ hL0 hLL m).trans (hΘW m (by omega))
    have hb := timeRows_vLayer_dispValue_ring_s_asm_4_aux_innerClmApplyRows hJ (fun s ↦ R.xi p.N s)
        E d hξs hEs hds j' t ht
      (X * p.N ^ (-(13 / 8 * p.β))) δ₁ Cθ Kw (Real.log p.N ^ c') L (by positivity) hδ₁0 hCθ0
        (by positivity) hL0 W hW hW0
      (fun m ↦ (L + bbar * B.sigma κ) ^ m) hc'2 (fun m hm ↦ hξrows m (by omega) t ht) hL'
      (fun m hm ↦ hErows m (by omega)) (fun m hm ↦ hΘW m (by omega)) (fun m hm ↦
        hdrows m (by omega) t ht)
    refine hb.trans ?_
    have hK : (4 : ℝ) ^ j' * Real.log p.N ^ c' * Layer.rowG c' j' * Cθ ^ 2 * Kw ^ 2 ≤
        C * Real.log p.N ^ C * Cθ ^ 2 * Kw ^ (i + 3) := by
      have h4 : (4 : ℝ) ^ j' ≤ 4 ^ (m0β + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hr : Layer.rowG c' j' ≤ Layer.rowG c' (m0β + 2) := hrowGm _ _ (by omega)
      have hlgc : Real.log p.N ^ c' ≤ Real.log p.N ^ C := Real.rpow_le_rpow_of_exponent_le hlg1 (by
        have : c' * 1 ≤ c' * ((m0β : ℝ) + 3) :=
          mul_le_mul_of_nonneg_left
              (by have : (0 : ℝ) ≤ m0β := Nat.cast_nonneg _; linarith) (by linarith)
        linarith)
      have h40 : (4 : ℝ) ^ j' * Layer.rowG c' j' ≤ C0 := by
        rw [hC0]
        have hr1 := hrowG1 (m0β + 2)
        calc (4 : ℝ) ^ j' * Layer.rowG c' j' ≤
              4 ^ (m0β + 2) * Layer.rowG c' (m0β + 2) := mul_le_mul h4 hr (hrowG0 _) (by positivity)
          _ = 4 ^ (m0β + 2) * Layer.rowG c' (m0β + 2) * 1 * 1 := by ring
          _ ≤ _ := by gcongr; exact one_le_pow₀ h18
      calc (4 : ℝ) ^ j' * Real.log p.N ^ c' * Layer.rowG c' j' * Cθ ^ 2 * Kw ^ 2 =
            (4 ^ j' * Layer.rowG c' j') * Real.log p.N ^ c' * Cθ ^ 2 * Kw ^ 2 := by ring
        _ ≤ C0 * Real.log p.N ^ C * Cθ ^ 2 * Kw ^ (i + 3) := by gcongr
        _ ≤ C * Real.log p.N ^ C * Cθ ^ 2 * Kw ^ (i + 3) := by gcongr
    have hrest0 : 0 ≤ ‖R.xi p.N t‖ * (X * p.N ^ (-(13 / 8 * p.β))) * δ₁ * W j' := by
      have := hW0 j'; positivity
    calc (4 : ℝ) ^ j' * Real.log p.N ^ c' * Layer.rowG c' j' * Cθ ^ 2 * Kw ^ 2 * ‖R.xi p.N t‖ *
          (X * p.N ^ (-(13 / 8 * p.β))) * δ₁ * W j'
        = (4 ^ j' * Real.log p.N ^ c' * Layer.rowG c' j' * Cθ ^ 2 * Kw ^ 2) *
          (‖R.xi p.N t‖ * (X * p.N ^ (-(13 / 8 * p.β))) * δ₁ * W j') := by ring
      _ ≤ (C * Real.log p.N ^ C * Cθ ^ 2 * Kw ^ (i + 3)) *
          (‖R.xi p.N t‖ * (X * p.N ^ (-(13 / 8 * p.β))) * δ₁ * W j') :=
          mul_le_mul_of_nonneg_right hK hrest0
      _ = _ := by rw [hX]; ring

/-- Iterated derivatives under the rescaling `u ↦ a + u / Lg`. -/
private theorem timeRows_vLayer_dispValue_ring_s_tr_5_aux_rescale {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {a b Lg : ℝ} (hab : a < b) (hLg : 0 < Lg) {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Icc a b)) (n : ℕ)
    {u : ℝ} (hu : u ∈ Icc 0 (Lg * (b - a))) :
    iteratedDerivWithin n (fun u ↦ f (a + u / Lg)) (Icc 0 (Lg * (b - a))) u =
      (Lg⁻¹) ^ n • iteratedDerivWithin n f (Icc a b) (a + u / Lg) := by
  have hT : 0 < Lg * (b - a) := mul_pos hLg (by linarith)
  have hUS : UniqueDiffOn ℝ (Icc 0 (Lg * (b - a))) := uniqueDiffOn_Icc hT
  have hUI : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hmaps : MapsTo (fun u : ℝ ↦ a + u / Lg) (Icc 0 (Lg * (b - a))) (Icc a b) := by
    intro v hv
    have h1 : 0 ≤ v / Lg := div_nonneg hv.1 hLg.le
    have h2 : v / Lg ≤ b - a := by rw [div_le_iff₀ hLg]; linarith [hv.2]
    exact ⟨by change a ≤ a + v / Lg; linarith, by change a + v / Lg ≤ b; linarith⟩
  have hφd : ∀ v, HasDerivWithinAt (fun u : ℝ ↦ a + u / Lg) (Lg⁻¹) (Icc 0 (Lg * (b - a))) v :=
    fun v ↦ by
    cas
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have h₀ : (Icc 0 (Lg * (b - a))).EqOn
        (iteratedDerivWithin n (fun u ↦ f (a + u / Lg)) (Icc 0 (Lg * (b - a))))
        (fun v ↦ (Lg⁻¹) ^ n • iteratedDerivWithin n f (Icc a b) (a + v / Lg)) := fun v hv ↦ ih hv
    have hg : DifferentiableWithinAt ℝ (iteratedDerivWithin n f (Icc a b)) (Icc a b) (a + u / Lg) :=
      hf.differentiableOn_iteratedDerivWithin (m := n) (by exact_mod_cast ENat.natCast_lt_top n)
        hUI _ (hmaps hu)
    have hcomp : HasDerivWithinAt (fun v ↦ iteratedDerivWithin n f (Icc a b) (a + v / Lg))
        ((Lg⁻¹ : ℝ) • derivWithin (iteratedDerivWithin n f (Icc a b)) (Icc a b) (a + u / Lg))
          (Icc 0 (Lg * (b - a))) u := by
      have h := hg.hasDerivWithinAt.scomp u (hφd u) hmaps
      simpa only [Function.comp_def] using h
    rw [iteratedDerivWithin_succ, derivWithin_congr h₀ (h₀ hu),
        derivWithin_fun_const_smul ((Lg⁻¹) ^ n) hcomp.differentiableWithinAt,
      hcomp.derivWithin (hUS u hu), iteratedDerivWithin_succ, smul_smul, pow_succ]

/-- Rows of the second-order Taylor remainder of a field read along a path. -/
private theorem timeRows_vLayer_dispValue_ring_s_tr_5_aux_siteRead2 (K j : ℕ) (hKj : j ≤ K)
    (hK1 : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (F : ℝ → R2 → ℝ),
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) →
    ∀ {Kw : ℝ} {W : ℕ → ℝ}, Kit.Weight.SubMult Kw W → 1 ≤ Kw → 1 ≤ W 0 →
    ∀ (ρ : ℝ), 0 < ρ → 4 * ρ ≤ 1 →
    ∀ (y : ℝ → R2), ContDiffOn ℝ ∞ y (Icc a b) → ∀ (δ : ℝ), 0 < δ → δ ≤ ρ →
    (∀ s ∈ Icc a b, ‖y s‖ ≤ δ) → ∀ (My : ℝ), 1 ≤ My →
    (∀ l, 1 ≤ l → l ≤ j → ∀ s ∈ Icc a b, ‖iteratedDerivWithin l y (Icc a b) s‖ ≤ My) →
    ∀ (δ₁ : ℝ), δ ≤ δ₁ → (∀ c : Fin 2, Kit.Weight.Bdd δ₁ W j (fun s ↦ y s c) (Icc a b)) →
    ∀ (A : ℕ → ℝ), (∀ m, 0 ≤ A m) →
    (∀ p q : ℕ, 2 ≤ p + q → p + q ≤ K →
      Kit.Weight.Bdd (A (p + q)) W j (fun s ↦ Analysis.mixedPartial p q (F s) 0) (Icc a b)) →
    ∀ (B : ℕ → ℝ), (∀ p, 0 ≤ B p) →
    (∀ p ≤ j, ∀ k ≤ K + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤ ENNReal.ofReal (B p)) →
    ∀ i ≤ j, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun s ↦ F s (y s) - Analysis.taylorTrunc 1 (F s) (y s)) (Icc a b) t| ≤
        ((K + 1) * ∑ m ∈ Finset.Icc 2 K, (2 ^ j * Kw) ^ (m + 2) * A m * δ₁ ^ m) * W i +
        C * (1 + My) ^ j * (∑ p ∈ Finset.range (j + 1), B p) * (ρ⁻¹) ^ (K + 1) * δ₁ ^ (K + 1 - j) :=
  iteratedDerivWithin_sub_taylorTrunc_le_ring K j 1 hKj hK1

/-- `F y - taylorTrunc 1 F y = F y - F 0 - DF(0) y`. -/
theorem timeRows_vLayer_dispValue_ring_s_tr_5_aux_taylorTrunc_one {F : R2 → ℝ} (y : R2) :
    F y - Analysis.taylorTrunc 1 F y = F y - F 0 - (fderiv ℝ F 0) y := by
  have hT : Analysis.taylorTrunc 1 F y = F 0 + (fderiv ℝ F 0) y := by
    unfold Analysis.taylorTrunc
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      mul_one, pow_zero, pow_one, one_mul, div_one, Nat.sub_self]
    have h00 : Analysis.mixedPartial 0 0 F 0 = F 0 := by
      simp [Analysis.mixedPartial, iteratedPartialDeriv_word]
    have h10 : Analysis.mixedPartial 1 0 F 0 = ∂[0] F 0 := by
      simp [Analysis.mixedPartial, iteratedPartialDeriv_word]
    have h01 : Analysis.mixedPartial 0 1 F 0 = ∂[1] F 0 := by
      simp [Analysis.mixedPartial, iteratedPartialDeriv_word]
    rw [h00, h10, h01]
    have hlin : (fderiv ℝ F 0) y = y 0 * ∂[0] F 0 + y 1 * ∂[1] F 0 :=
      (fderiv_apply_eq_sum_smul_partialDeriv F 0 y).trans (Fin.sum_univ_two _)
    rw [hlin]; ring
  rw [hT]; ring

/-- The same Taylor remainder rows from clocked rows of the jets of order at least 2. -/
theorem timeRows_vLayer_dispValue_ring_s_tr_5_aux_siteRead2_clock (K j : ℕ) (hKj : j ≤ K)
    (hK1 : 1 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (F : ℝ → R2 → ℝ),
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ) →
    ∀ (Lg : ℝ), 1 ≤ Lg →
    ∀ (ρ : ℝ), 0 < ρ → 4 * ρ ≤ 1 →
    ∀ (y : ℝ → R2), ContDiffOn ℝ ∞ y (Icc a b) → ∀ (δ : ℝ), 0 < δ → δ ≤ ρ →
    (∀ s ∈ Icc a b, ‖y s‖ ≤ δ) →
    ∀ (δ₁ My : ℝ), δ ≤ δ₁ → 1 ≤ My → δ₁ ≤ My →
    (∀ l, 1 ≤ l → l ≤ j → ∀ s ∈ Icc a b, ‖iteratedDerivWithin l y (Icc a b) s‖ ≤ δ₁ * Lg ^ l) →
    ∀ (A : ℕ → ℝ), (∀ m, 0 ≤ A m) →
    (∀ p q : ℕ, 2 ≤ p + q → p + q ≤ K → ∀ l ≤ j, ∀ s ∈ Icc a b,
      |iteratedDerivWithin l (fun s ↦ Analysis.mixedPartial p q (F s) 0) (Icc a b) s| ≤
          A (p + q) * Lg ^ l) →
    ∀ (B : ℕ → ℝ), (∀ p, 0 ≤ B p) →
    (∀ p ≤ j, ∀ k ≤ K + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) k (fun x ↦
          iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤ ENNReal.ofReal (B p * Lg ^ p)) →
    ∀ i ≤ j, ∀ t ∈ Icc a b,
      |iteratedDerivWithin i (fun s ↦ F s (y s) - Analysis.taylorTrunc 1 (F s) (y s)) (Icc a b) t| ≤
        Lg ^ i * (((K + 1) * ∑ m ∈ Finset.Icc 2 K, (2 ^ j) ^ (m + 2) * A m * δ₁ ^ m) +
          C * (1 + My) ^ j * (∑ p ∈ Finset.range (j + 1), B p) * (ρ⁻¹) ^ (K + 1) * δ₁ ^
            (K + 1 - j)) := by
  obtain ⟨C, hC0, hE⟩ := timeRows_vLayer_dispValue_ring_s_tr_5_aux_siteRead2 K j hKj hK1
  refine ⟨C, hC0, ?_⟩
  intro a b hab F hF Lg hLg ρ hρ hρ1 y hy δ hδ hδρ hy0 δ₁ My hδδ₁ hMy1 hδ₁1 hyrows A hA0 hjet B
      hB0 hB i hi t ht
  have hLg0 : 0 < Lg := by linarith
  have hLi0 : 0 < Lg⁻¹ := inv_pos.2 hLg0
  set T : ℝ := Lg * (b - a) with hT
  have hT0 : 0 < T := mul_pos hLg0 (by linarith)
  have hmaps : ∀ u ∈ Icc 0 T, a + u / Lg ∈ Icc a b := by
    intro u hu
    have h1 : 0 ≤ u / Lg := div_nonneg hu.1 hLg0.le
    have h2 : u / Lg ≤ b - a := by rw [div_le_iff₀ hLg0]; linarith [hu.2]
    exact ⟨by linarith, by linarith⟩
  have hφ : ContDiffOn ℝ ∞ (fun u : ℝ ↦ a + u / Lg) (Icc 0 T) :=
    (contDiffOn_const.add (contDiffOn_id.div_const _))
  set Ft : ℝ → R2 → ℝ := fun u x ↦ F (a + u / Lg) x
  set yt : ℝ → R2 := fun u ↦ y (a + u / Lg) with hyt
  have hFt_sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ft z.1 z.2) (Icc 0 T ×ˢ univ) := by
    have hψ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((a + z.1 / Lg, z.2) : ℝ × R2)) (Icc 0 T ×ˢ univ) :=
      ((contDiffOn_const.add (contDiffOn_fst.div_const _)).prodMk contDiffOn_snd)
    exact hF.comp hψ (fun z hz ↦ ⟨hmaps z.1 hz.1, mem_univ _⟩)
  have hyt_sm : ContDiffOn ℝ ∞ yt (Icc 0 T) := hy.comp hφ hmaps
  have hW : Kit.Weight.SubMult 1 (fun _ : ℕ ↦ (1 : ℝ)) := ⟨fun _ ↦ one_pos, fun _ _ ↦ by norm_num⟩
  have hyt0 : ∀ u ∈ Icc 0 T, ‖yt u‖ ≤ δ := fun u hu ↦ hy0 _ (hmaps u hu)
  have hytRows : ∀ l, 1 ≤ l → l ≤ j →
      ∀ u ∈ Icc 0 T, ‖iteratedDerivWithin l yt (Icc 0 T) u‖ ≤ δ₁ := by
    intro l hl1 hlj u hu
    rw [hyt, timeRows_vLayer_dispValue_ring_s_tr_5_aux_rescale hab hLg0 hy l hu, norm_smul,
        norm_pow, norm_inv,
      Real.norm_of_nonneg hLg0.le]
    have h := hyrows l hl1 hlj _ (hmaps u hu)
    calc Lg⁻¹ ^ l * ‖iteratedDerivWithin l y (Icc a b) (a + u / Lg)‖ ≤ Lg⁻¹ ^ l * (δ₁ * Lg ^ l) :=
          mul_le_mul_of_nonneg_left h (pow_nonneg hLi0.le _)
      _ = δ₁ := by rw [mul_comm, mul_assoc, ← mul_pow, mul_inv_cancel₀ hLg0.ne', one_pow, mul_one]
  have hytB : ∀ c : Fin 2, Kit.Weight.Bdd δ₁ (fun _ ↦ (1 : ℝ)) j (fun u ↦ yt u c) (Icc 0 T) := by
    intro c m hm u hu
    rw [mul_one, ← Layer.timeRows_quad_pres_aux_proj hT0 _ hyt_sm m _ hu c]
    have hcomp : |(iteratedDerivWithin m yt (Icc 0 T) u) c| ≤
        ‖iteratedDerivWithin m yt (Icc 0 T) u‖ := by
      have := PiLp.norm_apply_le (iteratedDerivWithin m yt (Icc 0 T) u) c
      rwa [Real.norm_eq_abs] at this
    refine hcomp.trans ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · rw [iteratedDerivWithin_zero]; exact (hyt0 u hu).trans hδδ₁
    · exact hytRows m hm1 hm u hu
  have hjetT : ∀ p q : ℕ, 2 ≤ p + q → p + q ≤ K →
      Kit.Weight.Bdd (A (p + q)) (fun _ ↦ (1 : ℝ)) j (fun u ↦ Analysis.mixedPartial p q (Ft u) 0)
        (Icc 0 T) := by
    intro p q h2 hK' m hm u hu
    have hsmJ : ContDiffOn ℝ ∞ (fun s ↦ Analysis.mixedPartial p q (F s) 0) (Icc a b) := by
      have h :=
        (Kit.iterPartial_slice_contDiffOn F a b hF (List.replicate p 0 ++ List.replicate q 1)).1
      exact h.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    have e := timeRows_vLayer_dispValue_ring_s_tr_5_aux_rescale (E := ℝ) hab hLg0 hsmJ m hu
    rw [show (fun u ↦ Analysis.mixedPartial p q (Ft u) 0) = fun u ↦
        Analysis.mixedPartial p q (F (a + u / Lg)) 0 from rfl, e,
      smul_eq_mul, abs_mul, abs_pow, abs_inv, abs_of_pos hLg0, mul_one]
    have h := hjet p q h2 hK' m hm _ (hmaps u hu)
    calc Lg⁻¹ ^ m * |iteratedDerivWithin m (fun s ↦ Analysis.mixedPartial p q (F s) 0) (Icc a b)
          (a + u / Lg)| ≤ Lg⁻¹ ^ m * (A (p + q) * Lg ^ m) :=
          mul_le_mul_of_nonneg_left h (pow_nonneg hLi0.le _)
      _ = A (p + q) := by
        rw [mul_comm, mul_assoc, ← mul_pow, mul_inv_cancel₀ hLg0.ne', one_pow, mul_one]
  have hBT : ∀ p ≤ j, ∀ k ≤ K + 1, ∀ u ∈ Icc 0 T,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * ρ)) k (fun x ↦
        iteratedDerivWithin p (fun u ↦ Ft u x) (Icc 0 T) u) ≤ ENNReal.ofReal (B p) := by
    intro p hp k hk u hu
    have heq : ∀ x ∈ Metric.ball (0 : R2) (8 * ρ),
        (Lg⁻¹ ^ p) * iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) (a + u / Lg) =
        iteratedDerivWithin p (fun u ↦ Ft u x) (Icc 0 T) u := by
      intro x _
      have hsl : ContDiffOn ℝ ∞ (fun s ↦ F s x) (Icc a b) :=
        hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
      rw [show (fun u ↦ Ft u x) = fun u ↦ F (a + u / Lg) x from rfl,
          timeRows_vLayer_dispValue_ring_s_tr_5_aux_rescale (E := ℝ) hab hLg0 hsl p hu, smul_eq_mul]
    refine timeReg_layer_ampRows_ring_s_asm_2_aux_cnormOn_congr Metric.isOpen_ball
        (fun x hx ↦ (heq x hx).symm) (hB0 p) ?_
    have h := Evolution.cnormOn_const_mul_le (S := Metric.ball (0 : R2) (8 * ρ)) (n := k) (Lg⁻¹ ^ p)
        (hB p hp k hk _ (hmaps u hu))
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [abs_pow, abs_inv, abs_of_pos hLg0, inv_pow, mul_comm (B p), ← mul_assoc,
        mul_comm ((Lg ^ p)⁻¹), mul_inv_cancel₀ (pow_ne_zero _ hLg0.ne'), one_mul]
  set u : ℝ := Lg * (t - a) with hu
  have huT : u ∈ Icc 0 T :=
    ⟨by rw [hu]; exact mul_nonneg hLg0.le (by linarith [ht.1]),
        by rw [hu, hT]; exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hLg0.le⟩
  have hut : a + u / Lg = t := by rw [hu]; field_simp; ring
  have hR := hE hT0 Ft hFt_sm hW le_rfl le_rfl ρ hρ hρ1 yt hyt_sm δ hδ hδρ hyt0 My hMy1
      (fun l hl1 hlj v hv ↦ (hytRows l hl1 hlj v hv).trans hδ₁1)
    δ₁ hδδ₁ hytB A hA0 hjetT B hB0 hBT i hi u huT
  have hG : ContDiffOn ℝ ∞ (fun s ↦ F s (y s) - Analysis.taylorTrunc 1 (F s) (y s)) (Icc a b) := by
    have hT1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Analysis.taylorTrunc 1 (F z.1) z.2)
        (Icc a b ×ˢ univ) :=
      Layer.pjw_s_pot_6_aux2_taylor_local isOpen_univ (mem_univ _) hF 1
    have hg : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, y s) : ℝ × R2)) (Icc a b) := contDiffOn_id.prodMk hy
    have hgm : Set.MapsTo (fun s : ℝ ↦ ((s, y s) : ℝ × R2)) (Icc a b) (Icc a b ×ˢ univ) :=
      fun s hs ↦ Set.mk_mem_prod hs (Set.mem_univ _)
    exact (hF.comp hg hgm).sub ((hT1.comp hg hgm).congr (fun s _ ↦ by
      simp only [Function.comp_apply]))
  have e := timeRows_vLayer_dispValue_ring_s_tr_5_aux_rescale (E := ℝ) hab hLg0 hG i huT
  rw [hut] at e
  have e2 : (fun u ↦ F (a + u / Lg) (y (a + u / Lg)) -
      Analysis.taylorTrunc 1 (F (a + u / Lg)) (y (a + u / Lg))) =
      fun u ↦ Ft u (yt u) - Analysis.taylorTrunc 1 (Ft u) (yt u) := rfl
  rw [e2] at e
  have hkey : iteratedDerivWithin i (fun s ↦
      F s (y s) - Analysis.taylorTrunc 1 (F s) (y s)) (Icc a b) t =
      Lg ^ i * iteratedDerivWithin i (fun u ↦ Ft u (yt u) - Analysis.taylorTrunc 1 (Ft u) (yt u))
        (Icc 0 T) u := by
    rw [e, smul_eq_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hLg0.ne', one_pow, one_mul]
  rw [hkey, abs_mul, abs_pow, abs_of_pos hLg0]
  refine mul_le_mul_of_nonneg_left (hR.trans (le_of_eq ?_)) (pow_nonneg hLg0.le _)
  simp only [mul_one]

end SolutionConstruction
end Ring
end EulerBlowup
