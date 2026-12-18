/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.TimeRates.Force.Leak.VelocityErrorRows
import EulerBlowup.Layer.Force.Targets.PieceSums
import EulerBlowup.Layer.Stage.Residual.CorrectorBound
import EulerBlowup.Layer.TimeRates.RowsO1O14.Transport
import EulerBlowup.Layer.TimeRates.Transport.Smoothness

import EulerBlowup.Layer.TimeRates.Leaks
import EulerBlowup.Layer.TimeRates.QuadStretch
import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import EulerBlowup.Layer.TimeRates.Remainders
import EulerBlowup.Layer.TimeRates.BraceParts

/-!
# Time rates of the quadratic and brace terms

The quadratic term of the good force has time rows on the ring
(`time_rates_force_good_quad_ring`), from a bound on the recentred velocity law. The brace term has
time rows as well (`time_rates_force_good_brace_ring`): its two time rates are polylogarithmic, and
past a threshold the brace budget splits into a Taylor remainder part and the leak slots
(`time_rates_force_good_brace_ring_s_unq_1_aux_budget`).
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

/-- If the recentred velocity law is bounded from `C^m` to the velocity norm with constant `CK` on
sources supported in the ball of radius `R₀`, the velocity norm of the velocity form of
`Q₁ + Q₂ + Q₃` is at most `CK (T₁ + T₂ + T₃)` when `T_i` bounds the `C^m` norm of `Q_i`. -/
private theorem time_rates_force_good_quad_ring_s_pot_9_aux_omega3 {g : RingGeom}
    {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (m : ℕ)
    (CK : ℝ≥0) (hCK : ∀ xc : R2, g.NodeOK xc → ∀ Q : R2 → ℝ,
      ContDiff ℝ ∞ Q → HasCompactSupport Q → tsupport Q ⊆ Metric.closedBall 0 g.R₀ →
      velCnormRing g xc m (KN Kop xc Q) ≤ CK * Analysis.cnorm m Q)
    (xc : R2) (hxc : g.NodeOK xc) (Q₁ Q₂ Q₃ : R2 → ℝ) (T₁ T₂ T₃ : ℝ) (hT₁ : 0 ≤ T₁)
    (hT₂ : 0 ≤ T₂) (hT₃ : 0 ≤ T₃)
    (h₁ : ContDiff ℝ ∞ Q₁ ∧ HasCompactSupport Q₁ ∧ tsupport Q₁ ⊆ Metric.closedBall 0 g.R₀)
    (h₂ : ContDiff ℝ ∞ Q₂ ∧ HasCompactSupport Q₂ ∧ tsupport Q₂ ⊆ Metric.closedBall 0 g.R₀)
    (h₃ : ContDiff ℝ ∞ Q₃ ∧ HasCompactSupport Q₃ ∧ tsupport Q₃ ⊆ Metric.closedBall 0 g.R₀)
    (b₁ : Analysis.cnorm m Q₁ ≤ ENNReal.ofReal T₁) (b₂ : Analysis.cnorm m Q₂ ≤ ENNReal.ofReal T₂)
    (b₃ : Analysis.cnorm m Q₃ ≤ ENNReal.ofReal T₃) :
    velCnormRing g xc m (velFormRing Kop xc (fun x ↦ Q₁ x + Q₂ x + Q₃ x)) ≤
      ENNReal.ofReal ((CK : ℝ) * (T₁ + T₂ + T₃)) := by
  have hR2 : g.R₀ ≤ 2 * g.R₀ := by linarith [g.R₀_pos]
  have a₁ := FgParts_reg_ring_aux_adm g xc hxc Q₁ h₁.1 g.R₀ hR2 h₁.2.2
  have a₂ := FgParts_reg_ring_aux_adm g xc hxc Q₂ h₂.1 g.R₀ hR2 h₂.2.2
  have a₃ := FgParts_reg_ring_aux_adm g xc hxc Q₃ h₃.1 g.R₀ hR2 h₃.2.2
  have a₁₂ : Ring3D.AdmSrc g.r₀ (fun y ↦ (fun z ↦ Q₁ z + Q₂ z) (y - xc)) :=
    admSrc_add _ _ _ a₁ a₂
  have e1 : KN Kop xc (fun x ↦ Q₁ x + Q₂ x + Q₃ x) = fun x ↦
      KN Kop xc (fun z ↦ Q₁ z + Q₂ z) x + KN Kop xc Q₃ x :=
    vDiff_ring_s_cyl_4_aux_p9_KN_add hK xc (fun z ↦ Q₁ z + Q₂ z) Q₃ a₁₂ a₃
  have e2 : KN Kop xc (fun z ↦ Q₁ z + Q₂ z) = fun x ↦ KN Kop xc Q₁ x + KN Kop xc Q₂ x :=
    vDiff_ring_s_cyl_4_aux_p9_KN_add hK xc Q₁ Q₂ a₁ a₂
  have s₁ := vDiff_ring_s_cyl_4_aux_p9_KN_smooth hK xc Q₁ a₁
  have s₂ := vDiff_ring_s_cyl_4_aux_p9_KN_smooth hK xc Q₂ a₂
  have s₃ := vDiff_ring_s_cyl_4_aux_p9_KN_smooth hK xc Q₃ a₃
  have s₁₂ : ContDiffOn ℝ ∞ (fun x ↦ KN Kop xc Q₁ x + KN Kop xc Q₂ x) (halfPlaneN g xc) := s₁.add s₂
  have v₁ := hCK xc hxc Q₁ h₁.1 h₁.2.1 h₁.2.2
  have v₂ := hCK xc hxc Q₂ h₂.1 h₂.2.1 h₂.2.2
  have v₃ := hCK xc hxc Q₃ h₃.1 h₃.2.1 h₃.2.2
  unfold velFormRing
  rw [e1, e2]
  calc velCnormRing g xc m (fun x ↦ (KN Kop xc Q₁ x + KN Kop xc Q₂ x) + KN Kop xc Q₃ x)
      ≤ velCnormRing g xc m (fun x ↦ KN Kop xc Q₁ x + KN Kop xc Q₂ x) +
        velCnormRing g xc m (KN Kop xc Q₃) :=
        vDiff_ring_s_cyl_4_aux_p9_vel_add g xc m _ _ s₁₂ s₃
    _ ≤ (velCnormRing g xc m (KN Kop xc Q₁) + velCnormRing g xc m (KN Kop xc Q₂)) +
        velCnormRing g xc m (KN Kop xc Q₃) :=
        add_le_add (vDiff_ring_s_cyl_4_aux_p9_vel_add g xc m _ _ s₁ s₂) le_rfl
    _ ≤ (CK * ENNReal.ofReal T₁ + CK * ENNReal.ofReal T₂) + CK * ENNReal.ofReal T₃ := by
        gcongr
        · exact v₁.trans (by gcongr)
        · exact v₂.trans (by gcongr)
        · exact v₃.trans (by gcongr)
    _ = ENNReal.ofReal ((CK : ℝ) * (T₁ + T₂ + T₃)) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul CK.coe_nonneg,
            ← ENNReal.ofReal_mul CK.coe_nonneg,
          ← ENNReal.ofReal_mul CK.coe_nonneg, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- Time rows of the quadratic term on the ring. Above a threshold, under the hypotheses of Lemma
4.8 and background time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀`, each
piece `1 ≤ jp ≤ M` and each time of the stage, the `j'`-th time derivative of the quadratic swirl
term has `C^(m₀ - j')` norm, plus the velocity norm of the quadratic and bilinear vorticity terms,
at most `L ^ j' N ^ (-1/4) / 8`. -/
theorem time_rates_force_good_quad_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
              velCnormRing g (B.xc t) (p.m0 - j')
                (velFormRing Kop (B.xc t) (fun x ↦
                  iteratedDerivWithin j' (fun s ↦
                    Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev jp) jp s x +
                    Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x)
                  (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨N₁, hP⟩ := cnorm_iteratedDerivWithin_quad_le_ring g Kop hK Pr β Cg hCg
  obtain ⟨Nbil, Cbl, hCbl0, hbil⟩ := time_rates_force_good_quad_ring_s_pot_3_aux_bilin g Pr β Cg hCg
  obtain ⟨N₆, hcoreOm⟩ := time_rates_force_good_smooth_ring g Kop hK Pr β Cg
  have hKN := fun m ↦ vM_ring_s_cyl_4_aux_p9_KN_cbound hK m
  choose CK hCK using hKN
  set CKS : ℝ := (∑ m ∈ Finset.range (k + 1), (CK m : ℝ)) + 1 with hCKS
  obtain ⟨N₄, hN₄f⟩ := Layer.polylog_absorb CKS 0 (1 / 28) (by norm_num)
  obtain ⟨N₅, hN₅f⟩ := Layer.polylog_absorb (64 * CKS * Cbl * (g.r₀⁻¹) ^ 3) Cbl
      (3 / 2) (by norm_num)
  refine ⟨max (max N₁ Nbil) (max (max N₄ N₅) N₆), ?_⟩
  intro p hp hN κ B R K Nprev hS hGl hA hRh hNp j L hBT hNL j' hj' hj'm t ht jp hjp hjpM
  have hN₁ : N₁ ≤ p.N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hNbil : Nbil ≤ p.N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN₄ : N₄ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) hN)
  have hN₅ : N₅ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) hN)
  have hN₆ : N₆ ≤ p.N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hG := hS.gauge
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hL0 : 0 ≤ L := zero_le_one.trans (K.P_one.trans hBT.planar.P_le)
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hmk : p.m0 - j' ≤ k := by rw [hm0]; exact Nat.sub_le _ _
  obtain ⟨⟨hθ, hQ1, hslq, hb1⟩, hQ2, hsls, hb2⟩ :=
    hP p hp hN₁ R K Nprev hS hGl hA hRh hNp j L hBT hNL j' hj' hj'm t ht jp hjp hjpM
  obtain ⟨hQ3, hb3⟩ := hbil p hp hNbil R K Nprev hS hGl hA hRh hNp j L hBT hNL j' hj' hj'm
      t ht jp hjp hjpM
  obtain ⟨-, -, -, -, -, -, -, ⟨hFBsm, -⟩, -⟩ :=
    (hcoreOm p hp hN₆ R K Nprev hS hGl hA hRh hNp).1 jp hjp hjpM
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hle : ((j' : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hslb : ∀ x, ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦
      Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x)
      (Icc B.tIn B.τ) t := fun x ↦
        ((Layer.timeRows_mul_fun_aux_tslice hab _ hFBsm x) t ht).of_le hle
  have hΩfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev jp) jp s x +
        Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦
        Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
          (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦
          Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x)
          (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦
          Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t := by
    funext x
    have e : (fun s ↦ Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev jp) jp s x +
        Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x) =
        fun s ↦ (Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x +
          Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev jp) jp) s x) +
          Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x := rfl
    rw [e, iteratedDerivWithin_fun_add ht hU ((hslq x).add (hsls x)) (hslb x),
        iteratedDerivWithin_fun_add ht hU (hslq x) (hsls x)]
  have hxc : g.NodeOK (B.xc t) := hS.wf.node_ok t ht
  have hT1 : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) * p.N ^ (-(1 / 28 : ℝ)) / 64 := by positivity
  have hr0 : 0 ≤ g.r₀⁻¹ := inv_nonneg.mpr g.r₀_pos.le
  have hlog0 : 0 ≤ Real.log p.N := Real.log_nonneg hN1
  have hT3 : 0 ≤ Cbl * Real.log p.N ^ Cbl * L ^ j' * g.r₀⁻¹ ^ 3 * p.N ^
      (-(7 / 4 : ℝ) - 16 * p.β) := by
    positivity
  have hω := time_rates_force_good_quad_ring_s_pot_9_aux_omega3 hK (p.m0 - j') (CK (p.m0 - j'))
      (hCK (p.m0 - j')) (B.xc t) hxc
    _ _ _ _ _ _ hT1 hT1 hT3 hQ1 hQ2 hQ3 hb1 hb2 hb3
  rw [hΩfun]
  have hCKle : ((CK (p.m0 - j') : ℝ≥0) : ℝ) ≤ CKS := by
    have h1 : ((CK (p.m0 - j') : ℝ≥0) : ℝ) ≤ ∑ m ∈ Finset.range (k + 1), (CK m : ℝ) :=
      Finset.single_le_sum (fun m _ ↦ (CK m).val_nonneg) (Finset.mem_range.mpr (by omega))
    rw [hCKS]; linarith only [h1]
  have hCKN : CKS ≤ p.N ^ (1 / 28 : ℝ) := by
    have h := hN₄f p.N hN₄
    rw [Real.rpow_zero, mul_one] at h
    exact h
  have hN28 : 0 < p.N ^ (1 / 28 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hCK0 : 0 ≤ ((CK (p.m0 - j') : ℝ≥0) : ℝ) := (CK (p.m0 - j')).val_nonneg
  have hA12 : ((CK (p.m0 - j') : ℝ≥0) : ℝ) *
      (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) * p.N ^ (-(1 / 28 : ℝ)) / 64) ≤
      L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 64 := by
    have h1 : ((CK (p.m0 - j') : ℝ≥0) : ℝ) * p.N ^ (-(1 / 28 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one hN28]
      exact hCKle.trans hCKN
    have h0 : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 64 := by positivity
    calc ((CK (p.m0 - j') : ℝ≥0) : ℝ) * (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) * p.N ^ (-(1 / 28 : ℝ)) / 64)
        = (((CK (p.m0 - j') : ℝ≥0) : ℝ) * p.N ^ (-(1 / 28 : ℝ))) *
          (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 64) := by ring
      _ ≤ 1 * (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 64) := mul_le_mul_of_nonneg_right h1 h0
      _ = _ := one_mul _
  have hA3 : ((CK (p.m0 - j') : ℝ≥0) : ℝ) *
      (Cbl * Real.log p.N ^ Cbl * L ^ j' * g.r₀⁻¹ ^ 3 * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) ≤
      L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 64 := by
    have h := hN₅f p.N hN₅
    have hexp : p.N ^ (3 / 2 : ℝ) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) ≤ p.N ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_pos])
    calc ((CK (p.m0 - j') : ℝ≥0) : ℝ) * (Cbl * Real.log p.N ^ Cbl * L ^ j' * g.r₀⁻¹ ^ 3 * p.N ^
        (-(7 / 4 : ℝ) - 16 * p.β))
        ≤ CKS * (Cbl * Real.log p.N ^ Cbl * L ^ j' * g.r₀⁻¹ ^ 3 * p.N ^
          (-(7 / 4 : ℝ) - 16 * p.β)) :=
          mul_le_mul_of_nonneg_right hCKle (by positivity)
      _ = ((64 * CKS * Cbl * g.r₀⁻¹ ^ 3) * Real.log p.N ^ Cbl) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) *
          L ^ j' / 64 := by ring
      _ ≤ p.N ^ (3 / 2 : ℝ) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) * L ^ j' / 64 := by gcongr
      _ ≤ p.N ^ (-(1 / 4 : ℝ)) * L ^ j' / 64 := by gcongr
      _ = L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 64 := by ring
  have hωfin : ((CK (p.m0 - j') : ℝ≥0) : ℝ) *
      (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) * p.N ^ (-(1 / 28 : ℝ)) / 64 +
      L ^ j' * p.N ^ (-(1 / 4 : ℝ)) * p.N ^ (-(1 / 28 : ℝ)) / 64 +
      Cbl * Real.log p.N ^ Cbl * L ^ j' * g.r₀⁻¹ ^ 3 * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) ≤
        L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16 := by
    have h0 : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 64 := by positivity
    linarith only [hA12, hA3, h0, hCK0]
  have hfin0 : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16 := by positivity
  calc _ ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) +
        ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 16) :=
        add_le_add hθ (hω.trans (ENNReal.ofReal_le_ofReal hωfin))
    _ = ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
        rw [← ENNReal.ofReal_add hfin0 hfin0]; congr 1; ring

/-- A smooth function supported in the closed ball of radius `2 R₀`, recentred at an admissible
node, is an admissible source for the velocity law. -/
theorem time_rates_force_good_brace_ring_s_asm_1_aux_adm_of_supp (g : RingGeom) (xc : R2)
    (hxc : g.NodeOK xc) (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) :
      Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - xc)) := by
  have hR := g.R₀_le; have hr := g.r₀_pos
  have hcs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (subset_tsupport _ |>.trans hs)
  refine ⟨hf.comp (contDiff_id.sub contDiff_const),
      hcs.comp_homeomorph (Homeomorph.subRight xc), ?_⟩
  refine (closure_minimal (t := Metric.closedBall xc (2 * g.R₀)) ?_
      Metric.isClosed_closedBall).trans ?_
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hlt
    apply hy
    have : y - xc ∉ tsupport f := fun h ↦ hlt (by simpa [Metric.mem_closedBall] using hs h)
    exact image_eq_zero_of_notMem_tsupport this
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    change -g.r₀ < y 1
    have h1 : |(y - xc) 1| ≤ ‖y - xc‖ := by
      have := PiLp.norm_apply_le (y - xc) 1; rwa [Real.norm_eq_abs] at this
    have h2 : |xc 1| ≤ ‖xc‖ := by
      have := PiLp.norm_apply_le xc 1; rwa [Real.norm_eq_abs] at this
    have h3 : (y - xc) 1 = y 1 - xc 1 := by simp
    rw [h3] at h1
    have h1' := (abs_le.mp h1).1
    have h2' := (abs_le.mp h2).1
    have h4 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    linarith

/-- The ring velocity norm of `-v` equals that of `v`. -/
private theorem time_rates_force_good_brace_ring_s_asm_1_aux_velneg (g : RingGeom) (xc : R2) (m : ℕ)
    (v : R2 → R2) :
    velCnormRing g xc m (fun x ↦ -v x) = velCnormRing g xc m v := by
  unfold velCnormRing cnormVOn Analysis.cnormOn
  have h : ∀ i : Fin 2, (fun x ↦ (-v x) i) = fun x ↦ (-1 : ℝ) * (fun x ↦ v x i) x := by norm_num
  rw [h 0, h 1]
  simp only [Analysis.iterPartial_const_mul, nnNorm_mul, nnNorm_neg, nnNorm_one, one_mul]

/-- For `F = dL + dT - dC` with smooth parts supported in the ball of radius `2 R₀`, the velocity
form of `F` splits the same way and its velocity norm is at most the sum of the three. -/
private theorem time_rates_force_good_brace_ring_s_asm_1_aux_A3 (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2) (hxc : g.NodeOK xc)
    (m : ℕ) (F dL dT dC : R2 → ℝ) (hEq : F = fun x ↦ dL x + dT x - dC x)
    (hLs : ContDiff ℝ ∞ dL) (hLsupp : tsupport dL ⊆ Metric.closedBall (0 : R2) (2 * g.R₀))
    (hTs : ContDiff ℝ ∞ dT) (hTsupp : tsupport dT ⊆ Metric.closedBall (0 : R2) (2 * g.R₀))
    (hCs : ContDiff ℝ ∞ dC) (hCsupp : tsupport dC ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) :
    (velFormRing Kop xc F = fun x ↦ velFormRing Kop xc dL x + velFormRing Kop xc dT x -
      velFormRing Kop xc dC x) ∧
    velCnormRing g xc m (velFormRing Kop xc F) ≤
      velCnormRing g xc m (velFormRing Kop xc dL) + velCnormRing g xc m (velFormRing Kop xc dT) +
        velCnormRing g xc m (velFormRing Kop xc dC) := by
  have aL := time_rates_force_good_brace_ring_s_asm_1_aux_adm_of_supp g xc hxc dL hLs hLsupp
  have aT := time_rates_force_good_brace_ring_s_asm_1_aux_adm_of_supp g xc hxc dT hTs hTsupp
  have aC := time_rates_force_good_brace_ring_s_asm_1_aux_adm_of_supp g xc hxc dC hCs hCsupp
  have aLT := admSrc_add g.r₀ _ _ aL aT
  have h1 := hK.linear _ _ 1 1 aL aT
  have h2 := hK.linear _ _ 1 (-1) aLT aC
  simp only [one_smul] at h1 h2
  have hsplit : velFormRing Kop xc F = fun x ↦ velFormRing Kop xc dL x + velFormRing Kop xc dT x -
      velFormRing Kop xc dC x := by
    funext x
    simp only [velFormRing, KN]
    have e : (fun y ↦ F (y - xc)) = (fun y ↦ dL (y - xc) + dT (y - xc)) + (-1 : ℝ) • fun y ↦
        dC (y - xc) := by
      funext y; simp only [hEq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, h2]
    have e2 : (fun y ↦ dL (y - xc) + dT (y - xc)) = (fun y ↦ dL (y - xc)) + fun y ↦
        dT (y - xc) := rfl
    rw [e2, h1]
    simp only [Pi.add_apply, Pi.neg_apply, neg_one_smul, sub_eq_add_neg]
  refine ⟨hsplit, ?_⟩
  rw [hsplit]
  have sL := corrector_residual_small_N_s_rd_1_aux_Ksmooth g hK xc aL
  have sT := corrector_residual_small_N_s_rd_1_aux_Ksmooth g hK xc aT
  have sC := corrector_residual_small_N_s_rd_1_aux_Ksmooth g hK xc aC
  have sC' : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ (-velFormRing Kop xc dC x) i) (halfPlaneN g xc) :=
    fun i ↦ by
    fun_prop
  have sLT : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦
      (velFormRing Kop xc dL x + velFormRing Kop xc dT x) i) (halfPlaneN g xc) :=
    fun i ↦ by fun_prop
  have e3 : (fun x ↦ velFormRing Kop xc dL x + velFormRing Kop xc dT x - velFormRing Kop xc dC x) =
      fun x ↦ (velFormRing Kop xc dL x + velFormRing Kop xc dT x) + (-velFormRing Kop xc dC x) := by
    rfl
  rw [e3]
  refine (velCnormRing_add g xc m _ _ sLT sC').trans ?_
  rw [time_rates_force_good_brace_ring_s_asm_1_aux_velneg]
  exact add_le_add (velCnormRing_add g xc m _ _ sL sT) le_rfl

/-- The combinatorial constant of the Leibniz and chain rules at orders `m + j' ≤ m0` is at most its
value at `m0`. -/
private theorem time_rates_force_good_brace_ring_s_asm_5_aux_C0_le (r₀ : ℝ)
    (hr : 0 < r₀) (m j' m0 : ℕ)
    (h : m + j' ≤ m0) :
    (3 + (m : ℝ)) ^ m * ((Nat.factorial j' : ℝ) *
      ((3 + (m : ℝ) + j') ^ j' * (1 + 4 / r₀) ^ (3 + m + j'))) ≤
      (3 + (m0 : ℝ)) ^ m0 * ((Nat.factorial m0 : ℝ) *
        ((3 + 2 * (m0 : ℝ)) ^ m0 * (1 + 4 / r₀) ^ (3 + 2 * m0))) := by
  have hm : (m : ℝ) ≤ m0 := by exact_mod_cast (show m ≤ m0 by omega)
  have hj : (j' : ℝ) ≤ m0 := by exact_mod_cast (show j' ≤ m0 by omega)
  have h14 : (1 : ℝ) ≤ 1 + 4 / r₀ := le_add_of_nonneg_right (by positivity)
  have h1 : (3 + (m : ℝ)) ^ m ≤ (3 + (m0 : ℝ)) ^ m0 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) m).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have h2 : (Nat.factorial j' : ℝ) ≤ Nat.factorial m0 := by
    exact_mod_cast Nat.factorial_le (by omega)
  have h3 : (3 + (m : ℝ) + j') ^ j' ≤ (3 + 2 * (m0 : ℝ)) ^ m0 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) j').trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have h4 : (1 + 4 / r₀) ^ (3 + m + j') ≤ (1 + 4 / r₀) ^ (3 + 2 * m0) :=
    pow_le_pow_right₀ h14 (by omega)
  gcongr

/-- The leak slots of the brace term. When the displacement `(Dt0, Dt1)` has `C^m` time rows
`CD gauge ^ eD LQ ^ eD G0 N ^ m (N ^ (2β) / N) ^ (Mq + 1) (N L + ρ) ^ n`, the `j'`-th time
derivative of its advection of `Θ` is bounded in `C^m`, and the velocity norm of the same for `Ω`,
with the curvature term `-D_r Ω / r`, is bounded through the velocity law constant `CKm`. -/
private theorem time_rates_force_good_brace_ring_s_asm_5_aux_leakSlots (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2) (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} (K : Layer.S4Const) (Cg : ℝ) (hwf : B.WellFormed)
    (hGl : S4GlobalHypRing B p K)
    {j : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K j L) (hL1 : 1 ≤ L)
    (hThS : Layer.EnvSmooth (Icc B.tIn B.τ) B.Th) (hOmS : Layer.EnvSmooth (Icc B.tIn B.τ) B.Om)
    (hThG : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i))
    (hN1 : 1 ≤ p.N) (j' m : ℕ) (hj' : j' ≤ j) (hmj : m + j' ≤ p.m0) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) (CKm : ℝ≥0)
    (hKN : ∀ Qf : R2 → ℝ, ContDiff ℝ ∞ Qf → HasCompactSupport Qf →
      tsupport Qf ⊆ Metric.closedBall 0 (2 * g.R₀) →
      velCnormRing g (B.xc t) m (KN Kop (B.xc t) Qf) ≤ CKm * Analysis.cnorm m Qf)
    (Dt0 Dt1 : ℝ → R2 → ℝ) (hD0s : Layer.EnvSmooth (Icc B.tIn B.τ) Dt0)
    (hD1s : Layer.EnvSmooth (Icc B.tIn B.τ) Dt1)
    (CD G0 ρ LQ : ℝ) (eD Mq : ℕ) (hCD : 0 ≤ CD) (hG0 : 0 ≤ G0) (hρ : 0 ≤ ρ) (hLQ : 0 ≤ LQ)
    (hD0rows : ∀ n ≤ j', Analysis.cnorm m (fun x ↦
      iteratedDerivWithin n (fun s ↦ Dt0 s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (CD * p.gauge Cg ^ eD * LQ ^ eD * G0 * p.N ^ m * (p.N ^ (2 * p.β) / p.N) ^
        (Mq + 1) * (p.N * L + ρ) ^ n))
    (hD1rows : ∀ n ≤ j', Analysis.cnorm m (fun x ↦
      iteratedDerivWithin n (fun s ↦ Dt1 s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (CD * p.gauge Cg ^ eD * LQ ^ eD * G0 * p.N ^ m * (p.N ^ (2 * p.β) / p.N) ^
        (Mq + 1) * (p.N * L + ρ) ^ n)) :
    Analysis.cnorm m (fun x ↦ iteratedDerivWithin j'
        (fun s ↦ advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (B.Th s) x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (2 ^ (m + j' + 1) *
        (CD * p.gauge Cg ^ eD * LQ ^ eD * G0 * p.N ^ m * (p.N ^ (2 * p.β) / p.N) ^ (Mq + 1)) *
        K.P ^ (m + 2) * (p.N * L + ρ) ^ j') ∧
    velCnormRing g (B.xc t) m (KN Kop (B.xc t) (fun x ↦ iteratedDerivWithin j'
        (fun s ↦ advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (B.Om s) x +
          (-((Dt0 s x • e 0 + Dt1 s x • e 1) 1 * (B.rad s x)⁻¹)) * B.Om s x) (Icc B.tIn B.τ) t)) ≤
      CKm * ENNReal.ofReal
        (2 ^ (m + j' + 1) * (CD * p.gauge Cg ^ eD * LQ ^ eD * G0 * p.N ^ m *
          (p.N ^ (2 * p.β) / p.N) ^ (Mq + 1)) *
            K.P ^ (m + 2) * (p.N * L + ρ) ^ j' +
          2 ^ m * (CD * p.gauge Cg ^ eD * LQ ^ eD * G0 * p.N ^ m *
            (p.N ^ (2 * p.β) / p.N) ^ (Mq + 1)) *
            (2 ^ m * ((3 + (p.m0 : ℝ)) ^ p.m0 *
              ((Nat.factorial p.m0 : ℝ) * ((3 + 2 * (p.m0 : ℝ)) ^ p.m0 *
              (1 + 4 / g.r₀) ^ (3 + 2 * p.m0)))) * 1 * K.P ^ (m + 1) * 2 ^ j') * 2 ^ j' * (p.N *
                L + ρ) ^ j') := by
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hr₀ := g.r₀_pos
  have hR₀ := g.R₀_pos
  have hR₀le := g.R₀_le
  have hP1 : 1 ≤ K.P := K.P_one
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hxcs := hBT.smoothXc
  set Uc : ℝ := CD * p.gauge Cg ^ eD * LQ ^ eD * G0 * p.N ^ m * (p.N ^ (2 * p.β) / p.N) ^ (Mq + 1)
  set X : ℝ := p.N * L + ρ
  have hgauge0 : 0 ≤ p.gauge Cg := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_nonneg (Real.log_nonneg hN1) _
  have hU0 : 0 ≤ Uc := by positivity
  have hL0 : 0 ≤ L := by linarith
  have hLX : L ≤ X := by nlinarith
  have hX1 : 1 ≤ X := hL1.trans hLX
  have hu0 : ∀ s y, (Dt0 s y • e 0 + Dt1 s y • e 1) 0 = Dt0 s y := by
    intro s y; simp [e]
  have hu1 : ∀ s y, (Dt0 s y • e 0 + Dt1 s y • e 1) 1 = Dt1 s y := by
    intro s y; simp [e]
  have huS : ∀ c : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun s y ↦
      (fun s y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) s y c) := by
    intro c; fin_cases c
    · exact hD0s.congr (fun z _ ↦ hu0 z.1 z.2)
    · exact hD1s.congr (fun z _ ↦ hu1 z.1 z.2)
  have hU0r : ∀ i ≤ j', Analysis.cnorm m (fun x ↦ iteratedDerivWithin i
      (fun s ↦ (fun s y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) s x 0) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Uc * X ^ i) := by
    intro i hi
    have :
        (fun x ↦ iteratedDerivWithin i (fun s ↦
          (fun s y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) s x 0) (Icc B.tIn B.τ) t) =
        fun x ↦ iteratedDerivWithin i (fun s ↦ Dt0 s x) (Icc B.tIn B.τ) t := by grind
    rw [this]; exact hD0rows i hi
  have hU1r : ∀ i ≤ j', Analysis.cnorm m (fun x ↦ iteratedDerivWithin i
      (fun s ↦ (fun s y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) s x 1) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Uc * X ^ i) := by
    intro i hi
    have :
        (fun x ↦ iteratedDerivWithin i (fun s ↦
          (fun s y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) s x 1) (Icc B.tIn B.τ) t) =
        fun x ↦ iteratedDerivWithin i (fun s ↦ Dt1 s x) (Icc B.tIn B.τ) t := by grind
    rw [this]; exact hD1rows i hi
  have hUrows : ∀ c : Fin 2, ∀ i ≤ j', Analysis.cnorm m (fun x ↦ iteratedDerivWithin i
      (fun s ↦ (fun s y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) s x c) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (Uc * X ^ i) := by
    intro c i hi; fin_cases c
    · exact hU0r i hi
    · exact hU1r i hi
  have hcap : m + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) :=
    le_trans (by omega) (Nat.le_add_right _ _)
  have hLXi : ∀ i : ℕ, L ^ i ≤ X ^ i := fun i ↦ pow_le_pow_left₀ hL0 hLX i
  have hTgθ : ∀ i ≤ j', Analysis.cnorm (m + 1) (fun x ↦
      iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (K.P ^ (m + 2) * X ^ i) := by
    intro i hi
    refine (hThG i (hi.trans hj') t ht (m + 1) hcap).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (hLXi i) (by positivity)
  have hTgω : ∀ k, m ≤ k → k ≤ m + 1 → ∀ i ≤ j',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal ((fun k ↦ K.P ^ (k + 1)) k * X ^ i) := by
    intro k hk1 hk2 i hi
    have hkcap : k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) :=
      le_trans (by omega) (Nat.le_add_right _ _)
    refine (hBT.dtOmG i (hi.trans hj') t ht k hkcap).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (hLXi i) (by positivity)
  have hTzO : ∀ s ∈ Icc B.tIn B.τ, ∀ y, y ∉ Metric.closedBall (0 : R2) (2 * g.R₀) → B.Om s y = 0 :=
    fun s hs y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hy (hGl.omSupp s hs h)
  set a' : ℝ := 2 * g.R₀ + g.r₀ / 16 with ha'
  obtain ⟨ψ, hψs, hψeq, hψb, hψid⟩ :=
    exists_contDiff_clamp a' (a' + g.r₀ / 16) (by positivity) (by linarith)
  have hden : ∀ s ∈ Icc B.tIn B.τ, ∀ y : ℝ, g.r₀ / 4 ≤ B.rc s + ψ y := by
    intro s hs y
    have h1 := timeRows_weights_ring_s_asm_1_aux_rc_lb B hwf s hs
    have h2 : |ψ y| ≤ a' + g.r₀ / 16 := hψb y
    have h3 := neg_abs_le (ψ y)
    rw [ha'] at h2
    linarith [hR₀le]
  have hden' : ∀ s ∈ Icc B.tIn B.τ, ∀ y : ℝ, 0 < B.rc s + ψ y :=
    fun s hs y ↦ lt_of_lt_of_le (by positivity) (hden s hs y)
  have hqrs : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ ((B.rc s + ψ (x 1)) ^ 1)⁻¹) :=
    (timeRows_weights_ring_s_asm_1_aux_H_smooth B hxcs hψs hden' 1).1
  have hD : ∀ b, 1 ≤ b → b ≤ j' → ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin b B.xc (Icc B.tIn B.τ) s‖ ≤ L ^ b := by
    intro b hb1 hbj s hs
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have h1 := hBT.dtXc b' (by omega) s hs
    calc ‖iteratedDerivWithin (b' + 1) B.xc (Icc B.tIn B.τ) s‖ ≤ K.P * L ^ b' := h1
      _ ≤ L * L ^ b' := mul_le_mul_of_nonneg_right hPL (by positivity)
      _ = L ^ (b' + 1) := by ring
  set Cr : ℝ := (3 + (m : ℝ)) ^ m *
      ((Nat.factorial j' : ℝ) * ((3 + (m : ℝ) + j') ^ j' * (1 + 4 / g.r₀) ^ (3 + m + j')))
  have hCr0 : 0 ≤ Cr := by positivity
  have hqrAf : ∀ i ≤ j', ∀ (w : List (Fin 2)), w.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) a',
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin i (fun s ↦ ((B.rc s + ψ (x 1)) ^ 1)⁻¹) (Icc B.tIn B.τ) t) y| ≤
        Cr * 1 * L ^ i := by
    intro i hi w hw y hy
    rw [mul_one]
    exact (rc_add_clamp_pow_inv_iterPartial_le B hwf hxcs L hL1 j' hD hψs (by norm_num)
        (by linarith) hψid hden
      1 (by norm_num) m i hi t ht w hw y hy).1
  obtain ⟨h1, h2⟩ := time_rates_force_good_brace_ring_s_asm_5_aux_slotsR2 hab g a' (2 * g.R₀) Kop
      (B.xc t) CKm m j' hKN
    (fun s y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (fun s x ↦ ((B.rc s + ψ (x 1)) ^ 1)⁻¹) B.Th B.Om
      huS hqrs hThS hOmS
    (2 * g.R₀) (by rw [ha']; linarith) le_rfl hTzO t ht Uc X L Cr 1 (K.P ^ (m + 2))
      (fun k ↦ K.P ^ (k + 1)) hU0 hX1 hLX hL0
    hCr0 le_rfl (by positivity) (fun k ↦ by positivity) hUrows hTgθ hTgω hqrAf
  refine ⟨h1, ?_⟩
  have hfun : (fun x ↦ iteratedDerivWithin j'
        (fun s ↦ advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (B.Om s) x +
          (-((Dt0 s x • e 0 + Dt1 s x • e 1) 1 * (B.rad s x)⁻¹)) * B.Om s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j'
        (fun s ↦ advect ((fun s y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) s) (B.Om s) x +
          (-((fun s y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) s x 1 * (fun s x ↦
            ((B.rc s + ψ (x 1)) ^ 1)⁻¹) s x)) * B.Om s x)
        (Icc B.tIn B.τ) t := by
    funext x
    refine iteratedDerivWithin_congr (fun s hs ↦ ?_) ht
    by_cases hx : x ∈ Metric.closedBall (0 : R2) (2 * g.R₀)
    · have hx1 : |x 1| ≤ a' := by
        have h1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        rw [ha']; linarith
      have hq : ((B.rc s + ψ (x 1)) ^ 1)⁻¹ = (B.rad s x)⁻¹ := by
        rw [pow_one, hψeq (x 1) hx1, row_O4_s_asm_4_aux_p6Rad B s x]
      simp only [hq]
    · simp only [hTzO s hs x hx, mul_zero]
  rw [hfun]
  refine h2.trans ?_
  have hCrB := time_rates_force_good_brace_ring_s_asm_5_aux_C0_le g.r₀ hr₀ m j' p.m0 hmj
  have hA0 : 0 ≤ 2 ^ (m + j' + 1) * Uc * K.P ^ (m + 2) * X ^ j' := by positivity
  have hB0 : 0 ≤ 2 ^ m * Uc * (2 ^ m * Cr * 1 * (fun k ↦ K.P ^ (k + 1)) m * 2 ^ j') * 2 ^
      j' * X ^ j' := by
    positivity
  rw [← ENNReal.ofReal_add hA0 hB0]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  simp only []
  gcongr

/-- The two time rates of the brace term are polylogarithmic multiples of `L` and `N L`:
`L + bbar σ ≤ (2 + Cb) lg ^ (Cb + cg) L` and
`N L + (L + bbar σ) N ^ (2β) ≤ (2 + Cb) lg ^ (Cb + cg) N L`. -/
private theorem time_rates_force_good_brace_ring_s_unq_1_aux_rates (N lg cg Γ L σ bbar Cb β : ℝ)
    (hN : 1 ≤ N) (hlg : 1 ≤ lg) (hcg : 0 ≤ cg) (hΓ : Γ ≤ lg ^ cg)
    (hL : 1 ≤ L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ Γ) (hCb : 0 ≤ Cb) (hbbar : bbar ≤ Cb * lg ^ Cb * L)
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) :
    L + bbar * σ ≤ (2 + Cb) * lg ^ (Cb + cg) * L ∧ N * L + (L + bbar * σ) * N ^ (2 * β) ≤
      (2 + Cb) * lg ^ (Cb + cg) * (N * L) := by
  have hlg0 : 0 < lg := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hN0 : 0 < N := by linarith
  have hpc : lg ^ (Cb + cg) = lg ^ Cb * lg ^ cg := Real.rpow_add hlg0 _ _
  have h1 : (1 : ℝ) ≤ lg ^ (Cb + cg) := Real.one_le_rpow hlg (by linarith)
  have hbs : bbar * σ ≤ Cb * lg ^ (Cb + cg) * L := by
    calc bbar * σ ≤ (Cb * lg ^ Cb * L) * lg ^ cg := mul_le_mul hbbar (hσ.trans hΓ) hσ0
          (by positivity)
      _ = Cb * lg ^ (Cb + cg) * L := by rw [hpc]; ring
  have hL' : L + bbar * σ ≤ (2 + Cb) * lg ^ (Cb + cg) * L := by nlinarith
  refine ⟨hL', ?_⟩
  have hlamN : N ^ (2 * β) ≤ N := by
    conv_rhs => rw [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hlam0 : 0 ≤ N ^ (2 * β) := Real.rpow_nonneg hN0.le _
  have h2 : (L + bbar * σ) * N ^ (2 * β) ≤ ((1 + Cb) * lg ^ (Cb + cg) * L) * N := by
    refine mul_le_mul ?_ hlamN hlam0 (by positivity)
    have : L ≤ 1 * lg ^ (Cb + cg) * L := by nlinarith
    nlinarith
  have h3 : N * L ≤ lg ^ (Cb + cg) * (N * L) := by nlinarith [mul_nonneg hN0.le hL0]
  nlinarith

/-- The powers of `N` in a leak slot multiply to at most `N ^ (-3)`, for `β ≤ 1/80`,
`m + j' ≤ 1 / (8β)` and `M + 1 ≥ 1 / β ^ 2`. -/
private theorem time_rates_force_good_brace_ring_s_unq_1_aux_Npow (β : ℝ) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / 80)
    (mβ Mβ m j' : ℕ) (hmj : m + j' = mβ)
    (hm0 : (mβ : ℝ) ≤ 1 / (8 * β)) (hM : 1 / β ^ 2 ≤ (Mβ : ℝ) + 1) (N : ℝ) (hN : 1 ≤ N) :
    N * N ^ (-1 + β) * N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ j' ≤ N ^ (-3 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have h := Layer.time_rates_force_good_leak_aux_Npow β hβ0 hβ mβ Mβ m j' hmj hm0 hM N hN
  have hNb : (1 : ℝ) ≤ N * N ^ (-1 + β) := by
    rw [show N * N ^ (-1 + β) =
        N ^ (1 : ℝ) * N ^ (-1 + β) by rw [Real.rpow_one], ← Real.rpow_add hN0]
    exact Real.one_le_rpow hN (by linarith)
  have hNm : (1 : ℝ) ≤ N ^ (m + 1) := one_le_pow₀ hN
  have hA0 : 0 ≤ N * N ^ (-1 + β) * N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ j' := by positivity
  calc N * N ^ (-1 + β) * N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ j'
      = (N * N ^ (-1 + β) * N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ j') * 1 * 1 := by ring
    _ ≤ (N * N ^ (-1 + β) * N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ j') * N ^ (m + 1) *
        (N * N ^ (-1 + β)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hNm hA0) hNb zero_le_one (by positivity)
    _ = N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ (m + 1) * N ^ j' * (N * N ^ (-1 + β)) *
        (N * N ^ (-1 + β)) := by ring
    _ ≤ N ^ (-3 : ℝ) := h

/-- A threshold past which the polylogarithmic constant of the brace budget is at most `N ^ (11/4)`.
-/
private theorem time_rates_force_good_brace_ring_s_unq_1_aux_budgetThr (mβ Mβ eD : ℕ)
    (cg Cb cG eG CD Cr CKs Kt et : ℝ) :
    ∃ Nthr : ℝ, ∀ N : ℝ, Nthr ≤ N →
      (8 * ((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ + (1 + CKs * (1 + 2 ^ mβ * Cr)) *
        (2 ^ (mβ + 1) * CD * (2 ^ Mβ + 1) ^ eD * cG * (2 + Cb) ^ mβ))) *
        Real.log N ^ (et + eG + cg * ((eD + 2 * mβ + 3 : ℕ) : ℝ) + (Cb + cg) * mβ) ≤
          N ^ (11 / 4 : ℝ) :=
  Layer.polylog_absorb _ _ (11 / 4) (by norm_num)

/-- The Taylor remainder part of the brace budget: `XT + CKm (XTΩ + XC)` is at most a constant times
`lg ^ (et + (Cb + cg) mβ) L ^ j' N ^ (-3)`. -/
private theorem time_rates_force_good_brace_ring_s_unq_1_aux_taylorCore
    (N lg cg Γ L σ bbar Cb β CKm CKs Kt et XT XTΩ XC : ℝ) (mβ j' : ℕ) (hjle : j' ≤ mβ)
    (hN : 1 ≤ N) (hlg : 1 ≤ lg) (hcg : 0 ≤ cg) (hΓ : Γ ≤ lg ^ cg) (hL : 1 ≤ L)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ Γ)
    (hCb : 0 ≤ Cb) (hbbar0 : 0 ≤ bbar) (hbbar : bbar ≤ Cb * lg ^ Cb * L) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / 80)
    (hCK0 : 0 ≤ CKm) (hCK : CKm ≤ CKs) (hKt : 0 ≤ Kt)
    (hXT : XT ≤ Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ))
    (hXTΩ : XTΩ ≤ Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ))
    (hXC : XC ≤ Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ)) :
    XT + CKm * (XTΩ + XC) ≤ ((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ) * lg ^
      (et + (Cb + cg) * (mβ : ℝ)) * L ^ j' * N ^ (-3 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hlg0 : 0 < lg := by linarith
  obtain ⟨hL', -⟩ := time_rates_force_good_brace_ring_s_unq_1_aux_rates N lg cg Γ L σ bbar Cb β hN
      hlg hcg hΓ hL hσ0 hσ hCb hbbar hβ0 hβ
  have hLp0 : 0 ≤ L + bbar * σ := by positivity
  have hA1 : (1 : ℝ) ≤ (2 + Cb) * lg ^ (Cb + cg) := by nlinarith
  have hLpj : (L + bbar * σ) ^ j' ≤ (2 + Cb) ^ mβ * lg ^ ((Cb + cg) * (mβ : ℝ)) * L ^ j' := by
    calc (L + bbar * σ) ^ j' ≤
          (((2 + Cb) * lg ^ (Cb + cg)) * L) ^ j' := pow_le_pow_left₀ hLp0 hL' j'
      _ = ((2 + Cb) * lg ^ (Cb + cg)) ^ j' * L ^ j' := mul_pow _ _ _
      _ ≤ ((2 + Cb) * lg ^ (Cb + cg)) ^ mβ * L ^ j' :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 hjle) (by positivity)
      _ = (2 + Cb) ^ mβ * lg ^ ((Cb + cg) * (mβ : ℝ)) * L ^ j' := by
          rw [mul_pow, ← Real.rpow_natCast (lg ^ (Cb + cg)), ← Real.rpow_mul hlg0.le]
  have hs2 : XTΩ + XC ≤ 2 * (Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ)) := by linarith
  have ha : CKm * (XTΩ + XC) ≤ CKm * (2 * (Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ))) :=
    mul_le_mul_of_nonneg_left hs2 hCK0
  have hb : CKm * (2 * (Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ))) ≤
      CKs * (2 * (Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ))) :=
    mul_le_mul_of_nonneg_right hCK (by positivity)
  have h1 : XT + CKm * (XTΩ + XC) ≤
      (1 + 2 * CKs) * (Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ)) := by linarith
  refine h1.trans ?_
  have h3 : 0 ≤ 1 + 2 * CKs := by linarith [hCK0.trans hCK]
  have h2 : Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ) ≤
      Kt * lg ^ et * ((2 + Cb) ^ mβ * lg ^ ((Cb + cg) * (mβ : ℝ)) * L ^ j') * N ^ (-3 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLpj (by positivity))
      (Real.rpow_nonneg hN0.le _)
  calc (1 + 2 * CKs) * (Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ))
      ≤ (1 + 2 * CKs) * (Kt * lg ^ et *
        ((2 + Cb) ^ mβ * lg ^ ((Cb + cg) * (mβ : ℝ)) * L ^ j') * N ^ (-3 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 h3
    _ = ((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ) * (lg ^ et * lg ^ ((Cb + cg) * (mβ : ℝ))) * L ^ j' *
        N ^ (-3 : ℝ) := by ring
    _ = _ := by rw [← Real.rpow_add hlg0]

/-- The leak part of the brace budget: one leak slot is at most a constant times a power of `lg`
times `L ^ j' N ^ (-3)`. -/
private theorem time_rates_force_good_brace_ring_s_unq_1_aux_leakCore (β : ℝ) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / 80) (mβ Mβ m j' eD : ℕ) (hmj : m + j' = mβ)
    (hm0 : (mβ : ℝ) ≤ 1 / (8 * β)) (hM : 1 / β ^ 2 ≤ (Mβ : ℝ) + 1)
    (N lg cg Γ P L σ ν bbar Cb cG eG CD LQ : ℝ)
    (hN : 1 ≤ N) (hlg : 1 ≤ lg) (hcg : 0 ≤ cg) (hΓ1 : 1 ≤ Γ) (hΓ : Γ ≤ lg ^ cg)
    (hP1 : 1 ≤ P) (hP : P ≤ Γ)
    (hL : 1 ≤ L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ Γ) (hν0 : 0 ≤ ν) (hν : ν ≤ N * Γ) (hCb : 0 ≤ Cb)
    (hbbar0 : 0 ≤ bbar)
    (hbbar : bbar ≤ Cb * lg ^ Cb * L) (hcG : 0 ≤ cG) (hCD : 0 ≤ CD) (hLQ1 : 1 ≤ LQ)
    (hLQ : LQ ≤ 2 ^ Mβ + 1) :
    (CD * Γ ^ eD * LQ ^ eD * (ν * (cG * lg ^ eG * N ^ (-1 + β))) * N ^ m *
      (N ^ (2 * β) / N) ^ (Mβ + 1)) * P ^ (m + 2) *
        (N * L + (L + bbar * σ) * N ^ (2 * β)) ^ j' ≤
      (CD * (2 ^ Mβ + 1) ^ eD * cG * (2 + Cb) ^ mβ) *
        lg ^ (cg * (eD : ℝ) + cg + eG + cg * ((mβ : ℝ) + 2) + (Cb + cg) * (mβ : ℝ)) * L ^ j' *
          N ^ (-3 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hlg0 : 0 < lg := by linarith
  have hΓ0 : 0 ≤ Γ := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hjle : j' ≤ mβ := by omega
  obtain ⟨-, hX⟩ := time_rates_force_good_brace_ring_s_unq_1_aux_rates N lg cg Γ L σ bbar Cb β hN
      hlg hcg hΓ hL hσ0 hσ hCb hbbar hβ0 hβ
  have hX0 : 0 ≤ N * L + (L + bbar * σ) * N ^ (2 * β) := by positivity
  have hA1 : (1 : ℝ) ≤ (2 + Cb) * lg ^ (Cb + cg) := by
    have : (1 : ℝ) ≤ lg ^ (Cb + cg) := Real.one_le_rpow hlg (by linarith)
    nlinarith
  have hXj : (N * L + (L + bbar * σ) * N ^ (2 * β)) ^ j' ≤
      (2 + Cb) ^ mβ * lg ^ ((Cb + cg) * (mβ : ℝ)) * (N ^ j' * L ^ j') := by
    calc (N * L + (L + bbar * σ) * N ^ (2 * β)) ^ j' ≤ (((2 + Cb) * lg ^ (Cb + cg)) * (N * L)) ^
          j' := pow_le_pow_left₀ hX0 hX j'
      _ = ((2 + Cb) * lg ^ (Cb + cg)) ^ j' * (N ^ j' * L ^ j') := by
        rw [mul_pow ((2 + Cb) * lg ^ (Cb + cg)) (N * L), mul_pow N L]
      _ ≤ ((2 + Cb) * lg ^ (Cb + cg)) ^ mβ * (N ^ j' * L ^ j') :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 hjle) (by positivity)
      _ = _ := by rw [mul_pow, ← Real.rpow_natCast (lg ^ (Cb + cg)), ← Real.rpow_mul hlg0.le]
  have hNp := time_rates_force_good_brace_ring_s_unq_1_aux_Npow β hβ0 hβ mβ Mβ m j' hmj hm0 hM N hN
  have hΓe : Γ ^ eD ≤ lg ^ (cg * (eD : ℝ)) := by
    rw [Real.rpow_mul hlg0.le, Real.rpow_natCast]; exact pow_le_pow_left₀ hΓ0 hΓ eD
  have hPm : P ^ (m + 2) ≤ lg ^ (cg * ((mβ : ℝ) + 2)) := by
    calc P ^ (m + 2) ≤ Γ ^ (m + 2) := pow_le_pow_left₀ hP0 hP _
      _ ≤ Γ ^ (mβ + 2) := pow_le_pow_right₀ hΓ1 (by omega)
      _ ≤ (lg ^ cg) ^ (mβ + 2) := pow_le_pow_left₀ hΓ0 hΓ _
      _ = lg ^ (cg * ((mβ : ℝ) + 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlg0.le]; push_cast; ring_nf
  have hLQe : LQ ^ eD ≤ (2 ^ Mβ + 1) ^ eD := pow_le_pow_left₀ (by linarith) hLQ eD
  have hν' : ν ≤ N * lg ^ cg := hν.trans (mul_le_mul_of_nonneg_left hΓ hN0.le)
  have e1 : (CD * Γ ^ eD * LQ ^ eD * (ν * (cG * lg ^ eG * N ^ (-1 + β))) * N ^ m *
      (N ^ (2 * β) / N) ^ (Mβ + 1)) * P ^ (m + 2) *
        (N * L + (L + bbar * σ) * N ^ (2 * β)) ^ j' =
      (CD * LQ ^ eD * cG) * (Γ ^ eD * lg ^ eG) * ν * P ^ (m + 2) *
        (N * L + (L + bbar * σ) * N ^ (2 * β)) ^ j' *
        (N ^ (-1 + β) * N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1)) := by ring
  rw [e1]
  calc (CD * LQ ^ eD * cG) * (Γ ^ eD * lg ^ eG) * ν * P ^ (m + 2) *
        (N * L + (L + bbar * σ) * N ^ (2 * β)) ^ j' *
        (N ^ (-1 + β) * N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1))
      ≤ (CD * (2 ^ Mβ + 1) ^ eD * cG) * (lg ^ (cg * (eD : ℝ)) * lg ^ eG) * (N * lg ^ cg) * lg ^
        (cg * ((mβ : ℝ) + 2)) *
          ((2 + Cb) ^ mβ * lg ^ ((Cb + cg) * (mβ : ℝ)) * (N ^ j' * L ^ j')) *
            (N ^ (-1 + β) * N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1)) := by
        gcongr
    _ = (CD * (2 ^ Mβ + 1) ^ eD * cG * (2 + Cb) ^ mβ) *
          (lg ^ (cg * (eD : ℝ)) * lg ^ cg * lg ^ eG * lg ^ (cg * ((mβ : ℝ) + 2)) * lg ^
            ((Cb + cg) * (mβ : ℝ))) * L ^ j' *
          (N * N ^ (-1 + β) * N ^ m * (N ^ (2 * β) / N) ^ (Mβ + 1) * N ^ j') := by ring
    _ ≤ (CD * (2 ^ Mβ + 1) ^ eD * cG * (2 + Cb) ^ mβ) *
          (lg ^ (cg * (eD : ℝ)) * lg ^ cg * lg ^ eG * lg ^ (cg * ((mβ : ℝ) + 2)) * lg ^
            ((Cb + cg) * (mβ : ℝ))) * L ^ j' * N ^ (-3 : ℝ) :=
        mul_le_mul_of_nonneg_left hNp (by positivity)
    _ = _ := by rw [← Real.rpow_add hlg0, ← Real.rpow_add hlg0, ← Real.rpow_add hlg0,
        ← Real.rpow_add hlg0]

/-- The whole brace budget: past the threshold of
`time_rates_force_good_brace_ring_s_unq_1_aux_budgetThr`, the leak and Taylor remainder terms add up
to at most `L ^ j' N ^ (-1/4) / 8`. -/
private theorem time_rates_force_good_brace_ring_s_unq_1_aux_budget
    (β : ℝ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (mβ Mβ m j' eD : ℕ) (hmj : m + j' = mβ)
    (hm0 : (mβ : ℝ) ≤ 1 / (8 * β)) (hM : 1 / β ^ 2 ≤ (Mβ : ℝ) + 1)
    (N lg cg Γ P L σ ν bbar Cb cG eG CD LQ Cr Gm CKm CKs Kt et XT XTΩ XC : ℝ)
    (hN : 1 ≤ N) (hlg : 1 ≤ lg) (hcg : 0 ≤ cg) (hΓ1 : 1 ≤ Γ) (hΓ : Γ ≤ lg ^ cg)
    (hP1 : 1 ≤ P) (hP : P ≤ Γ)
    (hL : 1 ≤ L) (hσ0 : 0 ≤ σ) (hσ : σ ≤ Γ) (hν0 : 0 ≤ ν) (hν : ν ≤ N * Γ) (hCb : 0 ≤ Cb)
    (hbbar0 : 0 ≤ bbar)
    (hbbar : bbar ≤ Cb * lg ^ Cb * L) (hcG : 0 ≤ cG) (heG : 0 ≤ eG) (hCD : 0 ≤ CD) (hLQ1 : 1 ≤ LQ)
    (hLQ : LQ ≤ 2 ^ Mβ + 1)
    (hCr : 0 ≤ Cr) (hGm1 : 1 ≤ Gm) (hGm : Gm ≤ Γ ^ mβ) (hCK0 : 0 ≤ CKm) (hCK : CKm ≤ CKs)
    (hKt : 0 ≤ Kt) (het : 0 ≤ et)
    (hXT : XT ≤ Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ))
    (hXTΩ : XTΩ ≤ Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ))
    (hXC : XC ≤ Kt * lg ^ et * (L + bbar * σ) ^ j' * N ^ (-3 : ℝ))
    (habs : (8 * ((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ +
        (1 + CKs * (1 + 2 ^ mβ * Cr)) *
          (2 ^ (mβ + 1) * CD * (2 ^ Mβ + 1) ^ eD * cG * (2 + Cb) ^ mβ))) *
        lg ^ (et + eG + cg * ((eD + 2 * mβ + 3 : ℕ) : ℝ) + (Cb + cg) * mβ) ≤ N ^ (11 / 4 : ℝ)) :
    2 ^ (m + j' + 1) * (CD * Γ ^ eD * LQ ^ eD * (ν * (cG * lg ^ eG * N ^ (-1 + β))) * N ^ m *
      (N ^ (2 * β) / N) ^ (Mβ + 1)) *
        P ^ (m + 2) * (N * L + (L + bbar * σ) * N ^ (2 * β)) ^ j' + XT +
      CKm *
        ((2 ^ (m + j' + 1) * (CD * Γ ^ eD * LQ ^ eD * (ν * (cG * lg ^ eG * N ^ (-1 + β))) * N ^ m *
          (N ^ (2 * β) / N) ^ (Mβ + 1)) *
          P ^ (m + 2) * (N * L + (L + bbar * σ) * N ^ (2 * β)) ^ j' +
        2 ^ m * (CD * Γ ^ eD * LQ ^ eD * (ν * (cG * lg ^ eG * N ^ (-1 + β))) * N ^ m *
          (N ^ (2 * β) / N) ^ (Mβ + 1)) *
          (2 ^ m * Cr * Gm * P ^ (m + 1) * 2 ^ j') * 2 ^ j' *
            (N * L + (L + bbar * σ) * N ^ (2 * β)) ^ j') + XTΩ + XC) ≤
      L ^ j' * N ^ (-(1 / 4 : ℝ)) / 8 := by
  have hN0 : 0 < N := by linarith
  have hlg0 : 0 < lg := by linarith
  have hΓ0 : 0 ≤ Γ := by linarith
  have hjle : j' ≤ mβ := by omega
  have hleak := time_rates_force_good_brace_ring_s_unq_1_aux_leakCore β hβ0 hβ mβ Mβ m j' eD hmj hm0
      hM N lg cg Γ P L σ ν bbar Cb cG eG CD LQ hN hlg hcg hΓ1 hΓ hP1 hP
    hL hσ0 hσ hν0 hν hCb hbbar0 hbbar hcG hCD hLQ1 hLQ
  have hTay := time_rates_force_good_brace_ring_s_unq_1_aux_taylorCore N lg cg Γ L σ bbar Cb β CKm
      CKs Kt et XT XTΩ XC mβ j' hjle hN hlg hcg hΓ hL hσ0 hσ
    hCb hbbar0 hbbar hβ0 hβ hCK0 hCK hKt hXT hXTΩ hXC
  obtain ⟨U, hU⟩ : ∃ x : ℝ, x = CD * Γ ^ eD * LQ ^ eD * (ν * (cG * lg ^ eG * N ^ (-1 + β))) * N ^
      m * (N ^ (2 * β) / N) ^ (Mβ + 1) := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ x : ℝ, x = N * L + (L + bbar * σ) * N ^ (2 * β) := ⟨_, rfl⟩
  obtain ⟨Cl, hCl⟩ : ∃ x : ℝ, x = CD * (2 ^ Mβ + 1) ^ eD * cG * (2 + Cb) ^ mβ := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ x : ℝ, x = cg * (eD : ℝ) + cg + eG + cg * ((mβ : ℝ) + 2) +
      (Cb + cg) * (mβ : ℝ) := ⟨_, rfl⟩
  obtain ⟨Etot, hEtot⟩ : ∃ x : ℝ, x = et + eG + cg * ((eD + 2 * mβ + 3 : ℕ) : ℝ) + (Cb + cg) * mβ :=
    ⟨_, rfl⟩
  rw [← hU, ← hXdef, ← hCl, ← hE2] at hleak
  rw [← hU, ← hXdef]
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hCl0 : 0 ≤ Cl := by rw [hCl]; positivity
  have hLN0 : 0 ≤ L ^ j' * N ^ (-3 : ℝ) := by positivity
  have hE2le : lg ^ E2 ≤ lg ^ Etot := by
    apply Real.rpow_le_rpow_of_exponent_le hlg; rw [hE2, hEtot]; push_cast
    have h1 : cg * (eD : ℝ) + cg + cg * ((mβ : ℝ) + 2) = cg * ((eD : ℝ) + 2 * (mβ : ℝ) + 3) -
        cg * (mβ : ℝ) := by ring
    have h2 : 0 ≤ cg * (mβ : ℝ) := by positivity
    linarith
  have hE3le : lg ^ (cg * (mβ : ℝ)) * lg ^ E2 ≤ lg ^ Etot := by
    rw [← Real.rpow_add hlg0]; apply Real.rpow_le_rpow_of_exponent_le hlg;
        rw [hE2, hEtot]; push_cast
    have h1 : cg * (mβ : ℝ) + (cg * (eD : ℝ) + cg + cg * ((mβ : ℝ) + 2)) =
        cg * ((eD : ℝ) + 2 * (mβ : ℝ) + 3) := by ring
    linarith
  have hE1le : lg ^ (et + (Cb + cg) * (mβ : ℝ)) ≤ lg ^ Etot := by
    apply Real.rpow_le_rpow_of_exponent_le hlg; rw [hEtot]; push_cast
    have h1 : 0 ≤ cg * ((eD : ℝ) + 2 * (mβ : ℝ) + 3) := by positivity
    linarith
  have hUPX : U * P ^ (m + 2) * X ^ j' ≤ Cl * lg ^ Etot * L ^ j' * N ^ (-3 : ℝ) := by
    refine hleak.trans ?_
    have h := mul_le_mul_of_nonneg_left hE2le hCl0
    calc Cl * lg ^ E2 * L ^ j' * N ^ (-3 : ℝ) = (Cl * lg ^ E2) * (L ^ j' * N ^ (-3 : ℝ)) := by ring
      _ ≤ (Cl * lg ^ Etot) * (L ^ j' * N ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_right h hLN0
      _ = _ := by ring
  have h2eq : (2 : ℝ) ^ (m + j' + 1) = 2 ^ (mβ + 1) := by rw [show m + j' + 1 = mβ + 1 by omega]
  have hθ : 2 ^ (m + j' + 1) * U * P ^ (m + 2) * X ^ j' ≤
      2 ^ (mβ + 1) * (Cl * lg ^ Etot * L ^ j' * N ^ (-3 : ℝ)) := by
    rw [h2eq, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_assoc]; exact hUPX
  have hPm1 : P ^ (m + 1) ≤ P ^ (m + 2) := pow_le_pow_right₀ hP1 (by omega)
  have h2pow : (2 : ℝ) ^ m * 2 ^ m * 2 ^ j' * 2 ^ j' ≤ 2 ^ (mβ + 1) * 2 ^ mβ := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; exact pow_le_pow_right₀
        (by norm_num) (by omega)
  have hlgcm : (lg ^ cg) ^ mβ = lg ^ (cg * (mβ : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlg0.le]
  have hGmle : Gm ≤ lg ^ (cg * (mβ : ℝ)) := by
    rw [← hlgcm]; exact hGm.trans (pow_le_pow_left₀ hΓ0 hΓ _)
  have hcomp : 2 ^ m * U * (2 ^ m * Cr * Gm * P ^ (m + 1) * 2 ^ j') * 2 ^ j' * X ^ j' ≤
      (2 ^ (mβ + 1) * 2 ^ mβ) * Cr * lg ^ (cg * (mβ : ℝ)) * P ^ (m + 2) * (U * X ^ j') := by
    have e : 2 ^ m * U * (2 ^ m * Cr * Gm * P ^ (m + 1) * 2 ^ j') * 2 ^ j' * X ^ j' =
        (2 ^ m * 2 ^ m * 2 ^ j' * 2 ^ j') * Cr * Gm * P ^ (m + 1) * (U * X ^ j') := by ring
    rw [e]; gcongr
  have hωin : 2 ^ (m + j' + 1) * U * P ^ (m + 2) * X ^ j' +
      2 ^ m * U * (2 ^ m * Cr * Gm * P ^ (m + 1) * 2 ^ j') * 2 ^ j' * X ^ j' ≤
      2 ^ (mβ + 1) * (1 + 2 ^ mβ * Cr * lg ^ (cg * (mβ : ℝ))) * (U * P ^ (m + 2) * X ^ j') := by
    have e1 : 2 ^ (m + j' + 1) * U * P ^ (m + 2) * X ^ j' =
        2 ^ (mβ + 1) * (U * P ^ (m + 2) * X ^ j') := by rw [h2eq]; ring
    have e2 : (2 ^ (mβ + 1) * 2 ^ mβ) * Cr * lg ^ (cg * (mβ : ℝ)) * P ^ (m + 2) * (U * X ^ j') =
        2 ^ (mβ + 1) * (2 ^ mβ * Cr * lg ^ (cg * (mβ : ℝ))) * (U * P ^ (m + 2) * X ^ j') := by ring
    rw [e1]; rw [e2] at hcomp
    have : 2 ^ (mβ + 1) * (1 + 2 ^ mβ * Cr * lg ^ (cg * (mβ : ℝ))) * (U * P ^ (m + 2) * X ^ j') =
        2 ^ (mβ + 1) * (U * P ^ (m + 2) * X ^ j') +
          2 ^ (mβ + 1) * (2 ^ mβ * Cr * lg ^ (cg * (mβ : ℝ))) *
          (U * P ^ (m + 2) * X ^ j') := by ring
    rw [this]; linarith
  have hωcore : (1 + 2 ^ mβ * Cr * lg ^ (cg * (mβ : ℝ))) * (U * P ^ (m + 2) * X ^ j') ≤
      (1 + 2 ^ mβ * Cr) * (Cl * lg ^ Etot * L ^ j' * N ^ (-3 : ℝ)) := by
    have ha : 1 + 2 ^ mβ * Cr * lg ^ (cg * (mβ : ℝ)) ≤
        (1 + 2 ^ mβ * Cr) * lg ^ (cg * (mβ : ℝ)) := by
      linarith
    calc (1 + 2 ^ mβ * Cr * lg ^ (cg * (mβ : ℝ))) * (U * P ^ (m + 2) * X ^ j')
        ≤ ((1 + 2 ^ mβ * Cr) * lg ^ (cg * (mβ : ℝ))) * (Cl * lg ^ E2 * L ^ j' * N ^ (-3 : ℝ)) :=
          mul_le_mul ha hleak (by positivity) (by positivity)
      _ = (1 + 2 ^ mβ * Cr) * Cl * (lg ^ (cg * (mβ : ℝ)) * lg ^ E2) *
          (L ^ j' * N ^ (-3 : ℝ)) := by ring
      _ ≤ (1 + 2 ^ mβ * Cr) * Cl * lg ^ Etot * (L ^ j' * N ^ (-3 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ hLN0
          exact mul_le_mul_of_nonneg_left hE3le (by positivity)
      _ = _ := by ring
  have hω : CKm * (2 ^ (m + j' + 1) * U * P ^ (m + 2) * X ^ j' +
      2 ^ m * U * (2 ^ m * Cr * Gm * P ^ (m + 1) * 2 ^ j') * 2 ^ j' * X ^ j') ≤
      CKs * (2 ^ (mβ + 1) * ((1 + 2 ^ mβ * Cr) * (Cl * lg ^ Etot * L ^ j' * N ^ (-3 : ℝ)))) := by
    have hmid : 2 ^ (mβ + 1) * (1 + 2 ^ mβ * Cr * lg ^ (cg * (mβ : ℝ))) *
        (U * P ^ (m + 2) * X ^ j') ≤
        2 ^ (mβ + 1) * ((1 + 2 ^ mβ * Cr) * (Cl * lg ^ Etot * L ^ j' * N ^ (-3 : ℝ))) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hωcore (by positivity)
    exact mul_le_mul hCK (hωin.trans hmid) (by positivity) (hCK0.trans hCK)
  have hTay' : XT + CKm * (XTΩ + XC) ≤ ((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ) * lg ^ Etot * L ^ j' *
      N ^ (-3 : ℝ) := by
    refine hTay.trans ?_
    have h3 : 0 ≤ (1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ := by have := hCK0.trans hCK; positivity
    have h := mul_le_mul_of_nonneg_left hE1le h3
    calc ((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ) * lg ^ (et + (Cb + cg) * (mβ : ℝ)) * L ^
          j' * N ^ (-3 : ℝ)
        = (((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ) * lg ^ (et + (Cb + cg) * (mβ : ℝ))) *
          (L ^ j' * N ^ (-3 : ℝ)) := by ring
      _ ≤ (((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ) * lg ^ Etot) * (L ^ j' * N ^ (-3 : ℝ)) :=
        mul_le_mul_of_nonneg_right h hLN0
      _ = _ := by ring
  have hsum : 2 ^ (m + j' + 1) * U * P ^ (m + 2) * X ^ j' + XT +
      CKm * ((2 ^ (m + j' + 1) * U * P ^ (m + 2) * X ^ j' +
        2 ^ m * U * (2 ^ m * Cr * Gm * P ^ (m + 1) * 2 ^ j') * 2 ^ j' * X ^ j') + XTΩ + XC)
      ≤ ((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ + (1 + CKs * (1 + 2 ^ mβ * Cr)) * (2 ^ (mβ + 1) * Cl)) *
        lg ^ Etot * L ^ j' * N ^ (-3 : ℝ) := by
    linarith
  refine hsum.trans ?_
  have hCeq :
      ((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ + (1 + CKs * (1 + 2 ^ mβ * Cr)) * (2 ^ (mβ + 1) * Cl)) =
      ((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ + (1 + CKs * (1 + 2 ^ mβ * Cr)) *
        (2 ^ (mβ + 1) * CD * (2 ^ Mβ + 1) ^ eD * cG * (2 + Cb) ^ mβ)) := by
    rw [hCl]; ring
  have habs' :
      8 *
      (((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ + (1 + CKs * (1 + 2 ^ mβ * Cr)) * (2 ^ (mβ + 1) * Cl)) *
        lg ^ Etot) ≤ N ^ (11 / 4 : ℝ) := by
    rw [hCeq, hEtot]; linarith [habs]
  have hN14 : N ^ (11 / 4 : ℝ) * N ^ (-3 : ℝ) = N ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hN0]; norm_num
  calc ((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ + (1 + CKs * (1 + 2 ^ mβ * Cr)) * (2 ^ (mβ + 1) * Cl)) *
        lg ^ Etot * L ^ j' * N ^ (-3 : ℝ)
      = (8 *
        (((1 + 2 * CKs) * Kt * (2 + Cb) ^ mβ +
          (1 + CKs * (1 + 2 ^ mβ * Cr)) * (2 ^ (mβ + 1) * Cl)) * lg ^ Etot)) *
          (L ^ j' * N ^ (-3 : ℝ)) / 8 := by ring
    _ ≤ N ^ (11 / 4 : ℝ) * (L ^ j' * N ^ (-3 : ℝ)) / 8 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right habs' hLN0
    _ = L ^ j' * N ^ (-(1 / 4 : ℝ)) / 8 := by rw [← hN14]; ring

/-- Each time slice of a jointly smooth function is differentiable in space. -/
private theorem time_rates_force_good_brace_ring_s_unq_1_aux_sliceDiff {a b : ℝ} (hab : a < b)
    (f : ℝ → R2 → ℝ) (hf : Layer.EnvSmooth (Icc a b) f) :
    ∀ s ∈ Icc a b, Differentiable ℝ (f s) := by
  intro s hs
  have h := Layer.timeRows_mul_fun_aux_xsmooth hab f hf 0 s hs
  simp only [iteratedDerivWithin_zero] at h
  exact h.differentiable (by simp)

/-- The advection of a jointly smooth `g` by a jointly smooth displacement `(Dt0, Dt1)` is jointly
smooth. -/
private theorem time_rates_force_good_brace_ring_s_unq_1_aux_LsG {a b : ℝ} (Dt0 Dt1 g : ℝ → R2 → ℝ)
    (hD0 : Layer.EnvSmooth (Icc a b) Dt0)
    (hD1 : Layer.EnvSmooth (Icc a b) Dt1) (hg : Layer.EnvSmooth (Icc a b) g) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦
      advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (g s) x) := by
  have hP : ∀ c : Fin 2, Layer.EnvSmooth (Icc a b) (fun s x ↦ pd c (g s) x) := fun c ↦
    (Kit.iterPartial_slice_contDiffOn g a b hg [c]).1
  have hfun : (fun s x ↦ advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (g s) x) =
      fun s x ↦ Dt0 s x * pd 0 (g s) x + Dt1 s x * pd 1 (g s) x := by
    funext s x; simp [advect, e]
  rw [hfun]; exact (hD0.mul (hP 0)).add (hD1.mul (hP 1))

/-- The advection of the background vorticity by a jointly smooth displacement, plus the curvature
term `-D_r Ω / r`, is jointly smooth. -/
private theorem time_rates_force_good_brace_ring_s_unq_1_aux_LsO {g : RingGeom}
    {p : Layer.LayerParams}
    {B : NodeBackground g} {K : Layer.S4Const}
    (hwf : B.WellFormed) (hGl : S4GlobalHypRing B p K) (hOm : Layer.EnvSmooth (Icc B.tIn B.τ) B.Om)
    (Dt0 Dt1 : ℝ → R2 → ℝ) (hD0 : Layer.EnvSmooth (Icc B.tIn B.τ) Dt0)
    (hD1 : Layer.EnvSmooth (Icc B.tIn B.τ) Dt1) :
    Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (B.Om s) x +
      (-((Dt0 s x • (e 0 : R2) + Dt1 s x • e 1) 1 * (B.rad s x)⁻¹)) * B.Om s x) := by
  have hadv := time_rates_force_good_brace_ring_s_unq_1_aux_LsG Dt0 Dt1 B.Om hD0 hD1 hOm
  have hr0 := g.r₀_pos
  have hR := g.R₀_le
  set U1 : Set R2 := Metric.ball (0 : R2) (7 * g.r₀ / 8) with hU1
  have hU1o : IsOpen U1 := Metric.isOpen_ball
  have hrad : ∀ s x, B.rad s x = g.r₀ + ((B.xc s) 1 + x 1) := by
    intro s x
    change Ring3D.rr g.r₀ (B.xc s + x) = _
    simp [Ring3D.rr, PiLp.add_apply]
  have hradS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rad z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
    have hfun : (fun z : ℝ × R2 ↦ B.rad z.1 z.2) = fun z : ℝ × R2 ↦
        g.r₀ + ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (B.xc z.1) +
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) z.2) := by
      rfl
    rw [hfun]
    have hx : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.xc z.1) (Icc B.tIn B.τ ×ˢ univ) :=
      hwf.smoothxc.comp contDiffOn_fst fun z hz ↦ (Set.mem_prod.1 hz).1
    exact contDiffOn_const.add
        (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hx).add
      ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn contDiffOn_snd))
  have hradpos : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∈ U1, 0 < B.rad s x := by
    intro s hs x hx
    rw [hrad]
    have h1 := hwf.node_ok s hs
    unfold RingGeom.NodeOK at h1
    have h2 : |(B.xc s) 1| ≤ ‖B.xc s‖ := by
      have := PiLp.norm_apply_le (B.xc s) 1; rwa [Real.norm_eq_abs] at this
    have h3 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
    rw [hU1, Metric.mem_ball, dist_zero_right] at hx
    linarith [neg_abs_le ((B.xc s) 1), neg_abs_le (x 1)]
  have hw1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (B.rad z.1 z.2)⁻¹ * B.Om z.1 z.2)
      (Icc B.tIn B.τ ×ˢ U1) := by
    refine ((hradS.mono (Set.prod_mono le_rfl (Set.subset_univ _))).inv fun z hz ↦ ?_).mul
      (hOm.mono (Set.prod_mono le_rfl (Set.subset_univ _)))
    exact (hradpos z.1 (Set.mem_prod.1 hz).1 z.2 (Set.mem_prod.1 hz).2).ne'
  have hzero : ∀ s ∈ Icc B.tIn B.τ, ∀ x : R2, x ∉ Metric.closedBall (0 : R2) (2 * g.R₀) →
      (B.rad s x)⁻¹ * B.Om s x = 0 := by
    intro s hs x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hGl.omSupp s hs h)), mul_zero]
  have hw : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ (B.rad s x)⁻¹ * B.Om s x) := by
    intro z hz
    obtain ⟨hz1, -⟩ := Set.mem_prod.1 hz
    by_cases hx : z.2 ∈ U1
    · have hmem : Icc B.tIn B.τ ×ˢ U1 ∈ 𝓝[Icc B.tIn B.τ ×ˢ univ] z := by
        refine mem_nhdsWithin.mpr ⟨univ ×ˢ U1, isOpen_univ.prod hU1o, ⟨mem_univ _, hx⟩, ?_⟩
        rintro w ⟨⟨-, hw2⟩, hw3, -⟩
        exact ⟨hw3, hw2⟩
      exact (hw1 z ⟨hz1, hx⟩).mono_of_mem_nhdsWithin hmem
    · have hfar : ∀ x : R2, x ∉ U1 → x ∉ Metric.closedBall (0 : R2) (2 * g.R₀) := by
        intro x hxU hxB
        rw [hU1, Metric.mem_ball, dist_zero_right, not_lt] at hxU
        rw [Metric.mem_closedBall, dist_zero_right] at hxB
        linarith
      have hopen : IsOpen (Metric.closedBall (0 : R2) (2 * g.R₀))ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      have hz2 : z.2 ∈ (Metric.closedBall (0 : R2) (2 * g.R₀))ᶜ := hfar z.2 hx
      have hev : (fun w : ℝ × R2 ↦ (B.rad w.1 w.2)⁻¹ * B.Om w.1 w.2) =ᶠ[𝓝[Icc B.tIn B.τ ×ˢ univ] z]
          fun _ ↦ (0 : ℝ) := by
        have h1 : {w : ℝ × R2 | w.2 ∈ (Metric.closedBall (0 : R2) (2 * g.R₀))ᶜ} ∈ 𝓝 z :=
          (hopen.preimage continuous_snd).mem_nhds hz2
        filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with w hw hwS
        exact hzero w.1 (Set.mem_prod.1 hwS).1 w.2 hw
      exact (contDiffWithinAt_const.congr_of_eventuallyEq hev (hzero z.1 hz1 z.2 hz2))
  have hfun : (fun s x ↦ advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (B.Om s) x +
      (-((Dt0 s x • (e 0 : R2) + Dt1 s x • e 1) 1 * (B.rad s x)⁻¹)) * B.Om s x) =
      fun s x ↦ advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (B.Om s) x +
        (-(Dt1 s x)) * ((B.rad s x)⁻¹ * B.Om s x) := by
    funext s x; simp [e]; ring
  rw [hfun]
  exact hadv.add (hD1.neg.mul hw)

/-- Taylor polynomials are differentiable. -/
private theorem time_rates_force_good_brace_ring_s_unq_1_aux_taylorDiff (M : ℕ) (f : R2 → ℝ) :
    Differentiable ℝ (Analysis.taylorTrunc M f) := by
  rw [← Analysis.D3_1_eval_jet]; exact Analysis.R10_propagator_aux1 _

/-- Time rows of the brace term on the ring. Above a threshold, under the hypotheses of Lemma 4.8
and background time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀`, each piece
`1 ≤ jp ≤ M` and each time of the stage, the `j'`-th time derivative of the swirl brace term has
`C^(m₀ - j')` norm, plus the velocity norm of the vorticity brace term, at most
`L ^ j' N ^ (-1/4) / 8`. -/
theorem time_rates_force_good_brace_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦
              Def46r.FgG_brace B Kop R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) +
              velCnormRing g (B.xc t) (p.m0 - j')
                (velFormRing Kop (B.xc t) (fun x ↦
                  iteratedDerivWithin j' (fun s ↦
                    Def46r.FgO_brace B Kop R p.N (pieceFam Pr p R Nprev jp) jp s x)
                  (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 8) := by
  classical
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ0⟩
  by_cases hβ1 : β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_le) hβ1⟩
  obtain ⟨mβ, hmβ⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨CD, hCD0, eD, ND, hDall⟩ :=
    time_rates_force_good_leakSelf_ring_s_lit3_1_aux_leakRows g Kop hK β Cg (2 * mβ + 2 * Mβ + 5) Mβ
        (mβ + 2) (by omega)
  obtain ⟨Cω, hCω0, Npc, hkit⟩ := rpk_s_for_2_aux_kit g Pr β Cg hCg (2 * mβ + 2 * Mβ + 5)
  obtain ⟨Nt, Kt, et, hKt, het, Cb, hCb1, htay⟩ :=
    time_rates_force_good_brace_ring_s_pot_10_aux_taylorSide g Pr β Cg hCg
  have hKNall := fun m ↦ exists_velCnormRing_KN_le (g := g) hK m
  choose CK hCK using hKNall
  obtain ⟨CKs, hCKs⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (mβ + 1), (CK i : ℝ) + 1 := ⟨_, rfl⟩
  have hCKle : ∀ m ≤ mβ, (CK m : ℝ) ≤ CKs := fun m hm ↦ by
    rw [hCKs]
    have := Finset.single_le_sum (f := fun i ↦ (CK i : ℝ)) (fun i _ ↦ (CK i).coe_nonneg)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    linarith
  obtain ⟨Cωm, hCωm⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (mβ + 3), Cω i := ⟨_, rfl⟩
  have hCωm0 : 0 ≤ Cωm := by rw [hCωm]; exact Finset.sum_nonneg fun i _ ↦ hCω0 i
  have hCωle : ∀ i ≤ mβ + 2, Cω i ≤ Cωm := fun i hi ↦ by
    rw [hCωm]; exact Finset.single_le_sum (fun k _ ↦ hCω0 k) (Finset.mem_range.mpr (by omega))
  obtain ⟨CbM, hCbM⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (mβ + 1), Cb i := ⟨_, rfl⟩
  have hCb0 : ∀ n, 0 ≤ Cb n := fun n ↦ zero_le_one.trans (hCb1 n)
  have hCbM0 : 0 ≤ CbM := by rw [hCbM]; exact Finset.sum_nonneg fun i _ ↦ hCb0 i
  have hCble : ∀ i ≤ mβ, Cb i ≤ CbM := fun i hi ↦ by
    rw [hCbM]; exact Finset.single_le_sum (fun k _ ↦ hCb0 k) (Finset.mem_range.mpr (by omega))
  obtain ⟨CrB, hCrB⟩ : ∃ x : ℝ, x =
      (3 + (mβ : ℝ)) ^ mβ * ((Nat.factorial mβ : ℝ) * ((3 + 2 * (mβ : ℝ)) ^ mβ *
    (1 + 4 / g.r₀) ^ (3 + 2 * mβ))) := ⟨_, rfl⟩
  have hCrB0 : 0 ≤ CrB := by rw [hCrB]; have := g.r₀_pos; positivity
  obtain ⟨Nbud, hbud⟩ := time_rates_force_good_brace_ring_s_unq_1_aux_budgetThr mβ Mβ eD (max Cg 0)
      CbM (64 * Cωm) Cωm CD CrB CKs Kt et
  refine ⟨max (max (max ND Npc) (max Nt Nbud)) 0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hGl hA _ _ j L hBT hNL j' hj' hj'm t ht jp hjp hjpM
  have hNa : max (max ND Npc) (max Nt Nbud) ≤ p.N := le_trans (le_max_left _ _) hpN
  have hND : ND ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNa
  have hNpc : Npc ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNa
  have hNt : Nt ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNa
  have hNbud : Nbud ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNa
  obtain ⟨hm0e, hMe, hm0le, hMle⟩ := Layer.layerParams_orders p
  have hm0 : p.m0 = mβ := by rw [hm0e, hpβ, hmβ]
  have hM : p.M = Mβ := by rw [hMe, hpβ, hMβ]
  have hm0le' : (mβ : ℝ) ≤ 1 / (8 * p.β) := by rw [← hm0]; exact hm0le
  have hMle' : 1 / p.β ^ 2 ≤ (Mβ : ℝ) + 1 := by rw [← hM]; exact hMle
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = p.m0 - j' := ⟨_, rfl⟩
  have hmj : m + j' = mβ := by omega
  have hmjle : m + j' ≤ p.m0 := by omega
  have hmle : m ≤ mβ := by omega
  rw [← hm]
  have hG := hH.gauge
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hP1 : 1 ≤ K.P := K.P_one
  have hΓ1 : 1 ≤ p.gauge Cg := hP1.trans hG.P
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ (max Cg 0) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hxc : g.NodeOK (B.xc t) := hwf.node_ok t ht
  obtain ⟨hσ0, hσΓ⟩ := Layer.time_rates_force_good_leak_aux_sigma p B.toBackground K Nprev Cg hG
  obtain ⟨hν0, hνle⟩ := Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hG
  have hBTj : BgTimeDataRing κ p B K j' L := bgTimeDataRing_mono hBT hj'
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
  have hxcC : ContinuousOn B.xc (Icc B.tIn B.τ) := hwf.smoothxc.continuousOn
  have hThS : Layer.EnvSmooth (Icc B.tIn B.τ) B.Th := by
    exact time_rates_force_good_brace_ring_s_asm_5_aux_envSmooth_of_halfPlane B.Th hxcC hwf.node_ok
        hwf.smoothTh hGl.thSupp
  have hOmS : Layer.EnvSmooth (Icc B.tIn B.τ) B.Om := by
    exact time_rates_force_good_brace_ring_s_asm_5_aux_envSmooth_of_halfPlane B.Om hxcC hwf.node_ok
      (time_rates_force_good_brace_ring_s_asm_5_aux_Om_halfPlane hab hxcC hwf.smoothU hwf.Om_eq)
        hGl.omSupp
  obtain ⟨hamp, _, ⟨hTΓs, _, hTΓ⟩, ⟨hTΩs, hTΩsupp, hTΩ⟩, ⟨hCs, hCsupp, hC⟩⟩ :=
    htay p hpβ hNt R K Nprev hH hA hGl j' L hBTj hNL hj'm jp hjp hjpM
  set bbar : ℝ := Cb j' * Real.log p.N ^ Cb j' * L with hbb
  have hbbar0 : 0 ≤ bbar := by rw [hbb]; have := hCb0 j'; positivity
  obtain ⟨_, _, hPc⟩ := hkit p hpβ hNpc R K Nprev hH hA j' L hBTj hNL bbar hbbar0 hamp
  obtain ⟨hzQ, hLQ, hETQ, -, -, -, -, -⟩ :=
    hPc jp hjp hjpM 1 (pieceFam Pr p R Nprev jp jp) (Or.inl ⟨rfl, rfl⟩)
  clear hPc hkit
  set ρ : ℝ := (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) with hρ
  have hLb0 : 0 ≤ L + bbar * B.sigma κ := add_nonneg hL0 (mul_nonneg hbbar0 hσ0)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact mul_nonneg hLb0 hlam0
  set G0 : ℝ := B.nu κ p.N * (64 * Cωm * Real.log p.N ^ Cωm * p.N ^ (-1 + p.β)) with hG0
  have hG00 : 0 ≤ G0 := by rw [hG0]; positivity
  have hϑp0 : ∀ t', 0 ≤ max (envScale p R 1 t') 0 := fun t' ↦ le_max_right _ _
  have hϑle : ∀ t' ∈ Icc B.tIn B.τ, max (envScale p R 1 t') 0 ≤ 64 * p.N ^ (-1 + p.β) := by
    intro t' ht'
    refine max_le ?_ (by positivity)
    unfold envScale
    have h1 : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
    rw [h1, mul_one]
    have h3 : p.thetaPark = p.N ^ (-1 + p.β) := by unfold Layer.LayerParams.thetaPark; ring_nf
    have hθp : 0 ≤ p.thetaPark := p.thetaPark_pos.le
    rw [← h3]
    exact ((hA t' ht').2).trans (by linarith only [hθp])
  have hGq0 : ∀ (i : ℕ) (t' : ℝ), 0 ≤
      B.nu κ p.N * (((1 : ℕ) : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
      max (envScale p R 1 t') 0 * Layer.lamPow p i)) := fun i t' ↦
    mul_nonneg hν0 (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCω0 i)
      (Real.rpow_nonneg hlog0 _)) (pow_nonneg hLb0 _)) (hϑp0 t'))
        (by positivity)))
  have hGqle : ∀ i ≤ j' + 1, ∀ t' ∈ Icc B.tIn B.τ,
      B.nu κ p.N * (((1 : ℕ) : ℝ) *
        (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
          max (envScale p R 1 t') 0 * Layer.lamPow p i)) ≤
        G0 * ρ ^ i := by
    intro i hi t' ht'
    have hA := Layer.time_rates_force_good_leak_aux_Adom p ((1 : ℕ) : ℝ) _ _ _ _ _ i
        (Nat.cast_nonneg _) (hCω0 i)
      (hCωle i (by omega)) hlog hLb0 (hϑp0 t')
    rw [hG0, hρ]
    refine (mul_le_mul_of_nonneg_left hA hν0).trans ?_
    have h2 : ((1 : ℕ) : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t') 0) ≤
        64 * Cωm * Real.log p.N ^ Cωm * p.N ^ (-1 + p.β) := by
      have := mul_le_mul_of_nonneg_left (hϑle t' ht')
          (mul_nonneg hCωm0 (Real.rpow_nonneg hlog0 Cωm))
      simp only [Nat.cast_one, one_mul]; linarith
    calc B.nu κ p.N * (((1 : ℕ) : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t') 0) *
          ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) ^ i)
        = B.nu κ p.N * (((1 : ℕ) : ℝ) * (Cωm * Real.log p.N ^ Cωm * max (envScale p R 1 t') 0)) *
          ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) ^ i := by ring
      _ ≤ B.nu κ p.N * (64 * Cωm * Real.log p.N ^ Cωm * p.N ^ (-1 + p.β)) *
          ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) ^ i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hν0)
            (pow_nonneg (mul_nonneg hLb0 hlam0) _)
  have hDc := hDall p hpβ hND hM R K Nprev hH hA j' L hBTj (by omega) (pieceFam Pr p R Nprev jp jp)
    (fun i t' ↦
      B.nu κ p.N * (((1 : ℕ) : ℝ) *
        (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t') 0 *
      Layer.lamPow p i))) G0 ρ hρ0 hG00 hGq0 hGqle (fun q s ↦ (hzQ q s).2) (fun l hl q ↦
        (hETQ l hl q).2)
  clear hDall
  obtain ⟨Dt0, hD0s, hD0eq, hD0r⟩ := hDc 0
  obtain ⟨Dt1, hD1s, hD1eq, hD1r⟩ := hDc 1
  clear hDc
  set LQ : ℝ := ((pieceFam Pr p R Nprev jp jp).om.L : ℝ) + 1 with hLQdef
  have hLQ0 : 0 ≤ LQ := by rw [hLQdef]; positivity
  have hKNm : ∀ Qf : R2 → ℝ, ContDiff ℝ ∞ Qf → HasCompactSupport Qf →
      tsupport Qf ⊆ Metric.closedBall 0 (2 * g.R₀) →
      velCnormRing g (B.xc t) m (KN Kop (B.xc t) Qf) ≤ CK m * Analysis.cnorm m Qf :=
        fun Qf h1 h2 h3 ↦ hCK m (B.xc t) hxc Qf h1 h2 h3
  have himx : m + 2 * Mβ + 2 + (j' + 1) ≤ 2 * mβ + 2 * Mβ + 5 := by omega
  have hThG : ∀ i ≤ j', ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i) := by
    intro i hi t' ht' k hk
    exact hBTj.planar.dtThG i hi t' ht' k hk
  obtain ⟨hθL, hωL⟩ := time_rates_force_good_brace_ring_s_asm_5_aux_leakSlots g Kop p K Cg hwf hGl
      hBTj hL1 hThS hOmS hThG hN1 j' m le_rfl hmjle t ht (CK m) hKNm
    Dt0 Dt1 hD0s hD1s CD G0 ρ LQ eD Mβ hCD0 hG00 hρ0 hLQ0
    (fun n hn ↦ hD0r n (by omega) m himx t ht) (fun n hn ↦ hD1r n (by omega) m himx t ht)
  have hLsG := time_rates_force_good_brace_ring_s_unq_1_aux_LsG Dt0 Dt1 B.Th hD0s hD1s hThS
  have hLsO := time_rates_force_good_brace_ring_s_unq_1_aux_LsO hwf hGl hOmS Dt0 Dt1 hD0s hD1s
  have hThd := time_rates_force_good_brace_ring_s_unq_1_aux_sliceDiff hab B.Th hThS
  have hOmd := time_rates_force_good_brace_ring_s_unq_1_aux_sliceDiff hab B.Om hOmS
  have hPdT : ∀ s ∈ Icc B.tIn B.τ, Differentiable ℝ (B.PMTh p.M s) :=
    fun s _ ↦ time_rates_force_good_brace_ring_s_unq_1_aux_taylorDiff p.M (B.Th s)
  have hPdO : ∀ s ∈ Icc B.tIn B.τ, Differentiable ℝ (B.PMOm p.M s) :=
    fun s _ ↦ time_rates_force_good_brace_ring_s_unq_1_aux_taylorDiff p.M (B.Om s)
  have hA1 := fun x ↦ time_rates_force_good_brace_ring_s_for_3_aux_decompG' Kop R
      (pieceFam Pr p R Nprev jp) jp Dt0 Dt1 (2 * g.R₀) hD0eq hD1eq
    hGl.thSupp hThd hPdT hLsG hTΓs hab j' ht x
  have hA2 := fun x ↦ time_rates_force_good_brace_ring_s_for_3_aux_decompO' Kop R
      (pieceFam Pr p R Nprev jp) jp Dt0 Dt1 (2 * g.R₀) hD0eq hD1eq
    hGl.omSupp hOmd hPdO hLsO hTΩs hCs hab j' ht x
  have hXT := hTΓ j' le_rfl t ht
  have hXTΩ := hTΩ j' le_rfl t ht
  have hXC := hC j' le_rfl t ht
  rw [← hm] at hXT hXTΩ hXC
  obtain ⟨Xr, hXr⟩ : ∃ x : ℝ, x = Kt * Real.log p.N ^ et * (L + bbar * B.sigma κ) ^ j' * p.N ^
      (-3 : ℝ) := ⟨_, rfl⟩
  rw [← hXr] at hXT hXTΩ hXC
  have hXr0 : 0 ≤ Xr := by rw [hXr]; positivity
  have hγR : 2 * (p.gammaStar * p.ell) ≤ 2 * g.R₀ := by
    have h := (hH.phase t ht).ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have := g.R₀_pos
    linarith
  have hb2 : Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) ⊆
      Metric.closedBall (0 : R2) (2 * g.R₀) :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hγR)
  have hpdz : ∀ (f : R2 → ℝ) (c : Fin 2) (y : R2), y ∉ tsupport f → pd c f y = 0 := by
    intro f c y hy
    have hev : f =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds hy) (fun z hz ↦
        image_eq_zero_of_notMem_tsupport hz)
    change (fderiv ℝ f y) (e c) = 0
    rw [hev.fderiv_eq]; simp
  have hLz : ∀ s ∈ Icc B.tIn B.τ, ∀ y, y ∉ Metric.closedBall (0 : R2) (2 * g.R₀) →
      advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (B.Om s) y +
        (-((Dt0 s y • (e 0 : R2) + Dt1 s y • e 1) 1 * (B.rad s y)⁻¹)) * B.Om s y = 0 := by
    intro s hs y hy
    have hy' : y ∉ tsupport (B.Om s) := fun h ↦ hy (hGl.omSupp s hs h)
    simp only [advect, hpdz _ 0 y hy', hpdz _ 1 y hy',
        image_eq_zero_of_notMem_tsupport hy', mul_zero, add_zero]
  have hLsl := Layer.timeRows_mul_fun_aux_xsmooth hab _ hLsO j' t ht
  have hTsl := Layer.timeRows_mul_fun_aux_xsmooth hab _ hTΩs j' t ht
  have hCsl := Layer.timeRows_mul_fun_aux_xsmooth hab _ hCs j' t ht
  have hLsupp := trow_O14_s_cyl_1_aux_T_tsupp hLz j' ht
  have hTsupp := (hTΩsupp t ht j').trans hb2
  have hCsupp := (hCsupp t ht j').trans hb2
  obtain ⟨-, hA3⟩ := time_rates_force_good_brace_ring_s_asm_1_aux_A3 g Kop hK (B.xc t) hxc m
    (fun x ↦ iteratedDerivWithin j' (fun s ↦
      Def46r.FgO_brace B Kop R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t)
    _ _ _ (funext hA2) hLsl hLsupp hTsl hTsupp hCsl hCsupp
  have hKT :=
    hKNm _ hTsl (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : R2) (2 * g.R₀))
    ((subset_tsupport _).trans hTsupp)) hTsupp
  have hKC :=
    hKNm _ hCsl (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : R2) (2 * g.R₀))
    ((subset_tsupport _).trans hCsupp)) hCsupp
  have hθfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        Def46r.FgG_brace B Kop R p.N (pieceFam Pr p R Nprev jp) jp s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦
        advect (fun y ↦ Dt0 s y • e 0 + Dt1 s y • e 1) (B.Th s) x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦
          advect (Def46r.vMf B R p.N (pieceFam Pr p R Nprev jp jp) s) (fun y ↦
            B.Th s y - B.PMTh p.M s y) x)
          (Icc B.tIn B.τ) t := funext hA1
  have hLGsl := (Layer.timeRows_mul_fun_aux_xsmooth hab _ hLsG j' t ht).of_le (m := (m : ℕ∞))
      (by exact_mod_cast le_top)
  have hTGsl := (Layer.timeRows_mul_fun_aux_xsmooth hab _ hTΓs j' t ht).of_le (m := (m : ℕ∞))
      (by exact_mod_cast le_top)
  have hθ : Analysis.cnorm m (fun x ↦
      iteratedDerivWithin j' (fun s ↦
        Def46r.FgG_brace B Kop R p.N (pieceFam Pr p R Nprev jp) jp s x)
      (Icc B.tIn B.τ) t) ≤ ENNReal.ofReal (2 ^ (m + j' + 1) *
        (CD * p.gauge Cg ^ eD * LQ ^ eD * G0 * p.N ^ m * (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1)) *
        K.P ^ (m + 2) * (p.N * L + ρ) ^ j') + ENNReal.ofReal Xr := by
    rw [hθfun]; exact (Analysis.cnorm_add_le hLGsl hTGsl).trans (add_le_add hθL hXT)
  have hω :=
    hA3.trans (add_le_add (add_le_add hωL (hKT.trans (mul_le_mul_right hXTΩ _)))
        (hKC.trans (mul_le_mul_right hXC _)))
  have hbble : bbar ≤ CbM * Real.log p.N ^ CbM * L := by
    rw [hbb]
    have h1 : Cb j' ≤ CbM := hCble j' (by omega)
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog h1)
          (Real.rpow_nonneg hlog0 _) hCbM0) hL0
  have hLQ1 : 1 ≤ LQ := by
    rw [hLQdef]; linarith [Nat.cast_nonneg (α := ℝ) (pieceFam Pr p R Nprev jp jp).om.L]
  have hLQle : LQ ≤ 2 ^ Mβ + 1 := by
    rw [hLQdef]
    have : ((pieceFam Pr p R Nprev jp jp).om.L : ℝ) ≤ 2 ^ jp := by exact_mod_cast hLQ.2
    have h2 : (2 : ℝ) ^ jp ≤ 2 ^ Mβ := pow_le_pow_right₀ (by norm_num) (hM ▸ hjpM)
    linarith
  have hGm : (1 : ℝ) ≤ p.gauge Cg ^ mβ := one_le_pow₀ hΓ1
  have hD := time_rates_force_good_brace_ring_s_unq_1_aux_budget p.β p.β_pos p.β_le mβ Mβ m j' eD
      hmj hm0le' hMle' p.N (Real.log p.N) (max Cg 0)
    (p.gauge Cg) K.P L (B.sigma κ) (B.nu κ p.N) bbar CbM (64 * Cωm) Cωm CD LQ CrB 1 (CK m)
      CKs Kt et Xr Xr Xr
    hN1 hlog (le_max_right _ _) hΓ1 hΓG hP1 hG.P hL1 hσ0 hσΓ hν0 hνle hCbM0 hbbar0 hbble
      (by positivity) hCωm0 hCD0 hLQ1 hLQle
    hCrB0 le_rfl hGm (CK m).coe_nonneg (hCKle m hmle) hKt het (by rw [hXr]) (by rw [hXr])
      (by rw [hXr]) (hbud p.N hNbud)
  have hmulE : ∀ S : ℝ, (CK m : ℝ≥0∞) * ENNReal.ofReal S = ENNReal.ofReal ((CK m : ℝ) * S) :=
    fun S ↦ by
    norm_num
  refine (add_le_add hθ hω).trans ?_
  simp only [hmulE]
  rw [hm0, ← hCrB]
  have h0a : 0 ≤ 2 ^ (m + j' + 1) *
      (CD * p.gauge Cg ^ eD * LQ ^ eD * G0 * p.N ^ m * (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1)) *
      K.P ^ (m + 2) * (p.N * L + ρ) ^ j' := by positivity
  have h0b : 0 ≤ 2 ^ (m + j' + 1) *
      (CD * p.gauge Cg ^ eD * LQ ^ eD * G0 * p.N ^ m * (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1)) *
        K.P ^ (m + 2) * (p.N * L + ρ) ^ j' +
      2 ^ m * (CD * p.gauge Cg ^ eD * LQ ^ eD * G0 * p.N ^ m * (p.N ^ (2 * p.β) / p.N) ^ (Mβ + 1)) *
        (2 ^ m * CrB * 1 * K.P ^ (m + 1) * 2 ^ j') * 2 ^ j' * (p.N * L + ρ) ^ j' := by positivity
  have hc0 := (CK m).coe_nonneg
  rw [← ENNReal.ofReal_add h0a hXr0,
      ← ENNReal.ofReal_add (mul_nonneg hc0 h0b) (mul_nonneg hc0 hXr0),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hc0 h0b) (mul_nonneg hc0 hXr0))
      (mul_nonneg hc0 hXr0),
    ← ENNReal.ofReal_add (add_nonneg h0a hXr0)
      (add_nonneg (add_nonneg (mul_nonneg hc0 h0b) (mul_nonneg hc0 hXr0)) (mul_nonneg hc0 hXr0))]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hD)
  rw [hG0, hρ]; ring

end Layer
end Ring
end EulerBlowup
