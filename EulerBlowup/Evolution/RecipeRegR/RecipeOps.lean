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
import BoussinesqBlowup.Analysis.LinearComp
import BoussinesqBlowup.Analysis.SiteIntegrals
import BoussinesqBlowup.Analysis.TimeIntegral
import BoussinesqBlowup.Kit.ParamLinearOp
import BoussinesqBlowup.Layer.Regularity.RecipeRegDuhamel
import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps

public import EulerBlowup.Evolution.RecipeRegR.Pieces
import CAS.CEGA

/-!
# The ring recipe operations

The raw ring recipe is Lipschitz in time (`raw_tlip`). With the velocity Lipschitz bound
`reg_layerR_vlip` it provides the recipe operations `recipeOps` that the tower field is built from.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution PDE

/-- Time step of `raw_tlip`: a realized slot of a presentation moves in `C^n` by at most
`Lc (βd + β' δ)` between two times when its coefficients move by `βd` and the phase by `δ`. -/
private theorem raw_tlip_s_cyl_7_aux_slotT (Pr : Profiles) (p : LayerParams)
    (κ N R γ c r₀ : ℝ) (Lmax n : ℕ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B : Layer.Background) (D : Evolution.KinData p.M) (τ : ℝ),
      Evolution.RegData Pr p κ B D τ R γ c r₀ →
      ∀ (Q : Analysis.Pres) (β' βd δ : ℝ), 0 ≤ β' → 0 ≤ βd → 0 ≤ δ → Q.L ≤ Lmax →
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B D) Q →
      Evolution.PresSize (Icc B.tIn τ) n β' Q →
      ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, ‖D.Xt t - D.Xt s‖ ≤ δ →
      (∀ (l : ℕ) (q : Fin 2), Analysis.cnorm n (fun x ↦
        Q.g l q t x - Q.g l q s x) ≤ ENNReal.ofReal βd) →
        Analysis.cnorm n (fun x ↦ (∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
            Q.g l q t x * φ (N * l * D.X t x + Analysis.slotPhase q)) -
          (∑ l ∈ Finset.range (Q.L + 1), ∑ q : Fin 2,
            Q.g l q s x * φ (N * l * D.X s x + Analysis.slotPhase q))) ≤
          ENNReal.ofReal (Lc * (βd + β' * δ)) := by
  obtain ⟨Lc, hL0, hL⟩ := Evolution.slot_sum_cnorm_sub_le p.M N R r₀ Lmax n hφ
  refine ⟨Lc, hL0, fun B D τ h Q β' βd δ hβ' hβd hδ hL' hQ hsize s hs t ht hXδ hA ↦ ?_⟩
  exact hL Q.L (fun l q ↦ Q.g l q t) (fun l q ↦ Q.g l q s) D D t s (γ * p.ell) β' βd δ hβ'
      hβd hδ hL' h.radii
    (h.Xt_bd t ht) (h.Xt_bd s hs) hXδ (fun l q ↦ (hQ.fam l q).smooth t ht) (fun l q ↦
      (hQ.fam l q).smooth s hs)
    (fun l q ↦ hsize l q s hs) hA ((Evolution.reg_realTh_pkg_aux_slot h N Q hQ hφ).2 t ht)
    ((Evolution.reg_realTh_pkg_aux_slot h N Q hQ hφ).2 s hs)

/-- The same time bound for the realized swirl of a presentation pair. -/
private theorem raw_tlip_s_cyl_7_aux_realTh (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (κc N R γ c r₀ : ℝ) (Lmax n : ℕ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ),
      RegDataR Pr p κc B D τ R γ c r₀ →
      ∀ (P : Layer.Pres2) (β' βd δ : ℝ), 0 ≤ β' → 0 ≤ βd → 0 ≤ δ → P.th.L ≤ Lmax →
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) P.th →
      Evolution.PresSize (Icc B.tIn τ) n β' P.th →
      ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, ‖D.Xt t - D.Xt s‖ ≤ δ →
      (∀ (l : ℕ) (q : Fin 2), Analysis.cnorm n (fun x ↦
        P.th.g l q t x - P.th.g l q s x) ≤ ENNReal.ofReal βd) →
        Analysis.cnorm n (fun x ↦ Layer.Pres2.realTh D.X N P t x - Layer.Pres2.realTh D.X N P s x) ≤
          ENNReal.ofReal (Lc * (βd + β' * δ)) := by
  obtain ⟨Lc, hL0, hL⟩ := raw_tlip_s_cyl_7_aux_slotT Pr p κc N R γ c r₀ Lmax n Real.contDiff_sin
  exact ⟨Lc, hL0, fun B D τ h P β' βd δ hβ' hβd hδ hLm hp hs s hs' t ht hX hA ↦
    hL B.toBackground D τ h.planar P.th β' βd δ hβ' hβd hδ hLm hp hs s hs' t ht hX hA⟩

/-- The same time bound for the realized vorticity of a presentation pair. -/
private theorem raw_tlip_s_cyl_7_aux_realOm (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (κc N R γ c r₀ : ℝ) (Lmax n : ℕ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ),
      RegDataR Pr p κc B D τ R γ c r₀ →
      ∀ (P : Layer.Pres2) (β' βd δ : ℝ), 0 ≤ β' → 0 ≤ βd → 0 ≤ δ → P.om.L ≤ Lmax →
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D) P.om →
      Evolution.PresSize (Icc B.tIn τ) n β' P.om →
      ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, ‖D.Xt t - D.Xt s‖ ≤ δ →
      (∀ (l : ℕ) (q : Fin 2), Analysis.cnorm n (fun x ↦
        P.om.g l q t x - P.om.g l q s x) ≤ ENNReal.ofReal βd) →
        Analysis.cnorm n (fun x ↦ Layer.Pres2.realOm D.X N P t x - Layer.Pres2.realOm D.X N P s x) ≤
          ENNReal.ofReal (Lc * (βd + β' * δ)) := by
  obtain ⟨Lc, hL0, hL⟩ := raw_tlip_s_cyl_7_aux_slotT Pr p κc N R γ c r₀ Lmax n Real.contDiff_cos
  exact ⟨Lc, hL0, fun B D τ h P β' βd δ hβ' hβd hδ hLm hp hs s hs' t ht hX hA ↦
    hL B.toBackground D τ h.planar P.om β' βd δ hβ' hβd hδ hLm hp hs s hs' t ht hX hA⟩

/-- Arithmetic step of `raw_tlip` for products of the ramp, a constant and a coefficient. -/
private theorem raw_tlip_s_cyl_7_aux_coefArith (wt ws rt rs cst W δ R Nd dR : ℝ)
    (h1 : |wt - ws| ≤ 2 * Nd) (hrt : |rt| ≤ R) (hrs : |rs| ≤ R) (hrd : |rt - rs| ≤ dR)
    (hws0 : 0 ≤ ws) (hws1 : ws ≤ 1) (hc : |cst| ≤ 1 + W) (hW : 0 ≤ W) (hδ : 2 * R * Nd + dR ≤ δ) :
    |wt * cst * rt - ws * cst * rs| ≤ (1 + W) * δ ∧ |ws * cst * rs| ≤ R * (1 + W) := by
  have hNd : 0 ≤ Nd := by linarith [abs_nonneg (wt - ws)]
  have hdR : 0 ≤ dR := (abs_nonneg _).trans hrd
  have hc0 : 0 ≤ |cst| := abs_nonneg _
  constructor
  · have e : wt * cst * rt - ws * cst * rs = cst * ((wt - ws) * rt + ws * (rt - rs)) := by ring
    rw [e, abs_mul]
    have hin : |(wt - ws) * rt + ws * (rt - rs)| ≤ δ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hws0]
      have ha : |wt - ws| * |rt| ≤ 2 * Nd * R := mul_le_mul h1 hrt (abs_nonneg _) (by positivity)
      have hb : ws * |rt - rs| ≤ 1 * dR := mul_le_mul hws1 hrd (abs_nonneg _) zero_le_one
      linarith
    exact mul_le_mul hc hin (abs_nonneg _) (by positivity)
  · rw [abs_mul, abs_mul, abs_of_nonneg hws0]
    calc ws * |cst| * |rs| ≤ 1 * (1 + W) * R := mul_le_mul (mul_le_mul hws1 hc hc0 zero_le_one) hrs
          (abs_nonneg _) (by positivity)
      _ = R * (1 + W) := by ring

/-- Arithmetic step of `raw_tlip`: `L₀ δ ≤ L₀ (2|R| + 1)(Nd + dR + dΦ)` for
`δ = 2 R Nd + dR + dΦ`. -/
private theorem raw_tlip_s_cyl_7_aux_final (L₀ R Nd dR dΦ δ : ℝ) (hL : 0 ≤ L₀) (hR : 0 ≤ R)
    (hNd : 0 ≤ Nd) (hdR : 0 ≤ dR)
    (hdΦ : 0 ≤ dΦ) (hδ : δ = 2 * R * Nd + dR + dΦ) :
    L₀ * δ ≤ L₀ * (2 * |R| + 1) * (Nd + dR + dΦ) := by
  rw [hδ, abs_of_nonneg hR]
  have h : 2 * R * Nd + dR + dΦ ≤ (2 * R + 1) * (Nd + dR + dΦ) := by nlinarith
  calc L₀ * (2 * R * Nd + dR + dΦ) ≤
        L₀ * ((2 * R + 1) * (Nd + dR + dΦ)) := mul_le_mul_of_nonneg_left h hL
    _ = L₀ * (2 * R + 1) * (Nd + dR + dΦ) := by ring

/-- The ramp is `2 |Nprev|`-Lipschitz in time. -/
private theorem raw_tlip_s_cyl_7_aux_rampLip (Pr : Profiles) (B : Layer.Background)
    (Nprev s t : ℝ) :
    |ramp Pr B Nprev t - ramp Pr B Nprev s| ≤ 2 * (|Nprev| * |t - s|) := by
  have hw := Pr.hw
  have hd : Differentiable ℝ Pr.wb := hw.smooth.differentiable (by simp)
  have hb : ∀ x ∈ (univ : Set ℝ), ‖deriv Pr.wb x‖ ≤ 2 := fun x _ ↦ by
    rw [Real.norm_eq_abs, abs_le]; constructor <;>
        linarith [(hw.deriv_range x).1, (hw.deriv_range x).2]
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hd.differentiableAt) hb
    (mem_univ (Nprev * (s - B.tIn))) (mem_univ (Nprev * (t - B.tIn)))
  unfold ramp
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc |Pr.wb (Nprev * (t - B.tIn)) - Pr.wb (Nprev * (s - B.tIn))| ≤ 2 * |Nprev * (t - B.tIn) -
        Nprev * (s - B.tIn)| := h
    _ = 2 * (|Nprev| * |t - s|) := by rw [← mul_sub, abs_mul]; ring_nf

/-- The coefficients of the planar main piece move in `C^n` by at most
`C (|Nprev| |t - s| + dR + dΦ)` between two times. -/
private theorem raw_tlip_s_cyl_7_aux_mainPieceT (Pr : Profiles) (p : LayerParams)
    (κ Nprev R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Layer.Background) (D : Evolution.KinData p.M) (τ : ℝ),
      Evolution.RegData Pr p κ B D τ R γ c r₀ →
      ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, ∀ (dR dΦ : ℝ),
      ‖D.Rhat t B.tIn - D.Rhat s B.tIn‖ ≤ dR → ‖D.Phi B.tIn t - D.Phi B.tIn s‖ ≤ dΦ →
      ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm n (fun x ↦
          (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B κ D Nprev).th.g l q t x -
          (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B κ D Nprev).th.g l q s x) ≤
            ENNReal.ofReal (C * (|Nprev| * |t - s| + dR + dΦ)) ∧
          Analysis.cnorm n (fun x ↦
            (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B κ D Nprev).om.g l q t x -
            (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B κ D Nprev).om.g l q s x) ≤
            ENNReal.ofReal (C * (|Nprev| * |t - s| + dR + dΦ)) := by
  obtain ⟨C₁, hC₁, hcomp⟩ := cnorm_compLinear_le n
  obtain ⟨C₂, hC₂, hsub⟩ := cnorm_compLinear_sub_le n
  obtain ⟨Cs, hCs0, hsize⟩ := reg_seedMode_size Pr p n
  obtain ⟨Cs', hCs0', hsize'⟩ := reg_seedMode_size Pr p (n + 1)
  have hNpos : 0 < p.N := p.N_pos
  have hell : 0 < p.ell := p.ell_pos
  set W : ℝ := |p.N| * Real.sqrt |κ| with hW
  have hW0 : 0 ≤ W := by positivity
  set K₁ : ℝ := C₁ * (1 + |γ|) ^ n * Cs with hK₁
  set K₂ : ℝ := C₂ * (1 + |γ| + |γ|) ^ n * (1 + |γ| * p.ell) * Cs' with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, L₀ = (1 + W) * K₁ + |R| * (1 + W) * K₂ := ⟨_, rfl⟩
  have hL₀0 : 0 ≤ L₀ := by rw [hL₀]; positivity
  refine ⟨L₀ * (2 * |R| + 1), by positivity, ?_⟩
  intro B D τ h s hs t ht dR dΦ hdR hdΦ l q
  set I := Icc B.tIn τ with hI
  have htin : B.tIn ∈ I := ⟨le_rfl, h.tIn_le⟩
  have hR0 : 0 ≤ R := h.R_nonneg
  have hRabs : |R| = R := abs_of_nonneg hR0
  have hγ0 : (0 : ℝ) ≤ γ := zero_le_one.trans h.γ_one
  have hγabs : |γ| = γ := abs_of_nonneg hγ0
  have hdR0 : 0 ≤ dR := (norm_nonneg _).trans hdR
  have hdΦ0 : 0 ≤ dΦ := (norm_nonneg _).trans hdΦ
  have hν : |B.nu κ p.N| ≤ W := by
    rw [hW]
    unfold Background.nu
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ((div_le_self h.κ_pos.le h.Aflat).trans (le_abs_self κ))) (abs_nonneg _)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 2 * R * (|Nprev| * |t - s|) + dR + dΦ := ⟨_, rfl⟩
  have hNd0 : 0 ≤ |Nprev| * |t - s| := by positivity
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδR : 2 * R * (|Nprev| * |t - s|) + dR ≤ δ := by rw [hδ]; linarith
  have hδΦ : dΦ ≤ δ := by rw [hδ]; nlinarith
  have hfinal : L₀ * δ ≤ L₀ * (2 * |R| + 1) * (|Nprev| * |t - s| + dR + dΦ) :=
    raw_tlip_s_cyl_7_aux_final L₀ R (|Nprev| * |t - s|) dR dΦ δ hL₀0 hR0 hNd0 hdR0 hdΦ0 hδ
  obtain ⟨hsθ, -⟩ := reg_seedMode_pkg Pr p I
  set G : ℕ → Fin 2 → R2 → ℝ := fun l q ↦ (seedMode Pr p).th.coef l q B.tIn with hGdef
  have hGs : ∀ l q, ContDiff ℝ ∞ (G l q) :=
    fun l q ↦ (reg_solOp_size_aux_coef hsθ (hsize I).1 hCs0 l q htin).1
  have hGb : ∀ l q, Analysis.cnorm n (G l q) ≤ ENNReal.ofReal Cs := fun l q ↦
    (reg_solOp_size_aux_coef hsθ (hsize I).1 hCs0 l q htin).2
  have hGb' : ∀ l q, Analysis.cnorm (n + 1) (G l q) ≤ ENNReal.ofReal Cs' := fun l q ↦
    (reg_solOp_size_aux_coef hsθ (hsize' I).1 hCs0' l q htin).2
  have hGsupp : ∀ l q, tsupport (G l q) ⊆ Metric.closedBall (0 : R2) p.ell := fun l q ↦
    ((reg_mainPiece_lip_aux_coefSupp _ l q _).trans (hsθ.supp l q B.tIn htin)).trans
      (reg_mainPiece_lip_aux_seedBall Pr p)
  have hmain : ∀ (a₁ a₂ : ℝ), |a₁ - a₂| ≤ (1 + W) * δ → |a₂| ≤ R * (1 + W) → ∀ (l : ℕ) (q : Fin 2),
      Analysis.cnorm n (fun x ↦ a₁ * G l q (D.Phi B.tIn t x) - a₂ * G l q (D.Phi B.tIn s x)) ≤
        ENNReal.ofReal (L₀ * δ) := by
    intro a₁ a₂ ha hb l q
    have hA₁ : ‖D.Phi B.tIn t‖ ≤ γ := h.Phi_bd B.tIn htin t ht
    have hA₂ : ‖D.Phi B.tIn s‖ ≤ γ := h.Phi_bd B.tIn htin s hs
    have hdA : ‖D.Phi B.tIn t - D.Phi B.tIn s‖ ≤ δ := hdΦ.trans hδΦ
    have hinv₁ : ∀ x : R2, ‖x‖ ≤ γ * ‖D.Phi B.tIn t x‖ := fun x ↦ reg_mainPiece_lip_aux_inv h ht x
    have hinv₂ : ∀ x : R2, ‖x‖ ≤ γ * ‖D.Phi B.tIn s x‖ := fun x ↦ reg_mainPiece_lip_aux_inv h hs x
    have hvan : ∀ x : R2, γ * p.ell < ‖x‖ → G l q (D.Phi B.tIn t x) = 0 ∧
        G l q (D.Phi B.tIn s x) = 0 :=
      fun x hx ↦ ⟨comp_eq_zero_of_support hγ0 (hGsupp l q) hinv₁ x hx,
        comp_eq_zero_of_support hγ0 (hGsupp l q) hinv₂ x hx⟩
    have h1 : Analysis.cnorm n (fun x ↦ G l q (D.Phi B.tIn t x)) ≤ ENNReal.ofReal K₁ := by
      refine (hcomp _ (hGs l q) (D.Phi B.tIn t) Cs hCs0 (hGb l q)).trans
          (ENNReal.ofReal_le_ofReal ?_)
      rw [hK₁, hγabs]; gcongr
    have h2 : Analysis.cnorm n (fun x ↦ G l q (D.Phi B.tIn t x) - G l q (D.Phi B.tIn s x)) ≤
        ENNReal.ofReal (K₂ * δ) := by
      refine (hsub _ (hGs l q) (D.Phi B.tIn t) (D.Phi B.tIn s) (γ * p.ell) Cs' (by positivity) hCs0'
        (hGb' l q) hvan).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hK₂, hγabs]
      have : C₂ * (1 + ‖D.Phi B.tIn t‖ + ‖D.Phi B.tIn s‖) ^ n * (1 + γ * p.ell) * Cs' ≤
          C₂ * (1 + γ + γ) ^ n * (1 + γ * p.ell) * Cs' := by gcongr
      exact mul_le_mul this hdA (norm_nonneg _) (by positivity)
    refine (reg_mainPiece_lip_aux_tele (hGs l q) _ _ a₁ a₂ K₁ (K₂ * δ) hK₁0
        (by positivity) h1 h2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hL₀, hRabs]
    calc |a₁ - a₂| * K₁ + |a₂| * (K₂ * δ) ≤ (1 + W) * δ * K₁ + R * (1 + W) * (K₂ * δ) := by gcongr
      _ = ((1 + W) * K₁ + R * (1 + W) * K₂) * δ := by ring
  obtain ⟨hrt0, hrt1⟩ := ramp_mem_Icc Pr B Nprev t
  obtain ⟨hrs0, hrs1⟩ := ramp_mem_Icc Pr B Nprev s
  have hramp : |ramp Pr B Nprev t - ramp Pr B Nprev s| ≤ 2 * (|Nprev| * |t - s|) :=
    raw_tlip_s_cyl_7_aux_rampLip Pr B Nprev s t
  have hent : ∀ j : Fin 2, |D.Rhat t B.tIn (e 0) j| ≤ R ∧ |D.Rhat s B.tIn (e 0) j| ≤ R ∧
      |D.Rhat t B.tIn (e 0) j - D.Rhat s B.tIn (e 0) j| ≤ dR := fun j ↦
    ⟨(cnorm_compLinear_le_aux_entry (D.Rhat t B.tIn) 0 j).trans (h.Rhat_bd t ht B.tIn htin),
      (cnorm_compLinear_le_aux_entry (D.Rhat s B.tIn) 0 j).trans (h.Rhat_bd s hs B.tIn htin),
      (reg_solOp_lip_aux_entrysub _ _ 0 j).trans hdR⟩
  have hcoef : ∀ (cst : ℝ) (j : Fin 2), |cst| ≤ 1 + W →
      |ramp Pr B Nprev t * cst * D.Rhat t B.tIn (e 0) j - ramp Pr B Nprev s * cst *
          D.Rhat s B.tIn (e 0) j| ≤ (1 + W) * δ ∧
      |ramp Pr B Nprev s * cst * D.Rhat s B.tIn (e 0) j| ≤ R * (1 + W) := by
    intro cst j hc
    obtain ⟨hrt, hrs, hrd⟩ := hent j
    exact raw_tlip_s_cyl_7_aux_coefArith _ _ _ _ cst W δ R _ dR hramp hrt hrs hrd hrs0
        hrs1 hc hW0 hδR
  constructor
  · have e1 : (fun x ↦ (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B κ D Nprev).th.g l q t x -
        (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B κ D Nprev).th.g l q s x) =
        fun x ↦ (ramp Pr B Nprev t * 1 * D.Rhat t B.tIn (e 0) 0) * G l q (D.Phi B.tIn t x) -
          (ramp Pr B Nprev s * 1 * D.Rhat s B.tIn (e 0) 0) * G l q (D.Phi B.tIn s x) := by
      rw [(reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).1]
      funext x
      beta_reduce
      rw [(reg_mainPiece_size_aux_seed Pr p l q B.tIn).1]
      simp only [hGdef]
      ring
    rw [e1]
    obtain ⟨ha, hb⟩ := hcoef 1 0 (by rw [abs_one]; linarith)
    exact (hmain _ _ ha hb l q).trans (ENNReal.ofReal_le_ofReal hfinal)
  · have e2 : (fun x ↦ (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B κ D Nprev).om.g l q t x -
        (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B κ D Nprev).om.g l q s x) =
        fun x ↦ (ramp Pr B Nprev t * (B.nu κ p.N * l) * D.Rhat t B.tIn (e 0) 1) *
          G l q (D.Phi B.tIn t x) -
          (ramp Pr B Nprev s * (B.nu κ p.N * l) * D.Rhat s B.tIn (e 0) 1) *
            G l q (D.Phi B.tIn s x) := by
      rw [(reg_mainPiece_pkg_aux_eq Pr p B κ D Nprev l q).2]
      funext x
      beta_reduce
      rw [(reg_mainPiece_size_aux_seed Pr p l q B.tIn).1]
      simp only [hGdef]
      ring
    rw [e2]
    by_cases hl : l = 1
    · subst hl
      have hc : |B.nu κ p.N * ((1 : ℕ) : ℝ)| ≤ 1 + W := by rw [Nat.cast_one, mul_one]; linarith [hν]
      obtain ⟨ha, hb⟩ := hcoef _ 1 hc
      exact (hmain _ _ ha hb 1 q).trans (ENNReal.ofReal_le_ofReal hfinal)
    · have hG0 : G l q = fun _ ↦ 0 := (reg_mainPiece_size_aux_seed Pr p l q B.tIn).2 hl
      rw [hG0]
      refine Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_
      have e0 : (fun x : R2 ↦ ramp Pr B Nprev t * (B.nu κ p.N * ↑l) * D.Rhat t B.tIn (e 0) 1 *
            (fun _ : R2 ↦ (0 : ℝ)) (D.Phi B.tIn t x) -
          ramp Pr B Nprev s * (B.nu κ p.N * ↑l) * D.Rhat s B.tIn (e 0) 1 *
            (fun _ : R2 ↦ (0 : ℝ)) (D.Phi B.tIn s x)) = fun _ ↦ 0 := by norm_num
      rw [e0, Analysis.iterPartial_zero w]
      simp only [abs_zero]
      positivity

/-- The same time bound for the main piece on a ring background. -/
private theorem raw_tlip_s_cyl_7_aux_mainPiece (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (κc Nprev R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ),
      RegDataR Pr p κc B D τ R γ c r₀ →
      ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, ∀ (dR dΦ : ℝ),
      ‖D.Rhat t B.tIn - D.Rhat s B.tIn‖ ≤ dR → ‖D.Phi B.tIn t - D.Phi B.tIn s‖ ≤ dΦ →
      ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm n (fun x ↦
          (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B.toBackground κc D Nprev).th.g l q t x -
            (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B.toBackground κc D Nprev).th.g l
              q s x) ≤
              ENNReal.ofReal (C * (|Nprev| * |t - s| + dR + dΦ)) ∧
          Analysis.cnorm n (fun x ↦
            (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B.toBackground κc D Nprev).om.g l q t x -
            (BoussinesqBlowup.Evolution.Raw.mainPiece Pr p B.toBackground κc D Nprev).om.g l
              q s x) ≤
              ENNReal.ofReal (C * (|Nprev| * |t - s| + dR + dΦ)) := by
  obtain ⟨C, hC0, hC⟩ := raw_tlip_s_cyl_7_aux_mainPieceT Pr p κc Nprev R γ c r₀ n
  exact ⟨C, hC0, fun B D τ h ↦ hC B.toBackground D τ h.planar⟩

/-- The coefficients of the solution operator move in `C^n` by at most `Lc β' (dR + dΦ)` between two
times. -/
private theorem raw_tlip_s_cyl_7_aux_solOpT (Pr : Profiles) (p : LayerParams)
    (κ N R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (B : Layer.Background) (D : Evolution.KinData p.M) (τ : ℝ),
      Evolution.RegData Pr p κ B D τ R γ c r₀ →
      ∀ (H : Layer.Pres2) (β' : ℝ), 0 ≤ β' →
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B D) H.th →
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B D) H.om →
      Evolution.PresSize (Icc B.tIn τ) (n + 1) β' H.th →
      Evolution.PresSize (Icc B.tIn τ) (n + 1) β' H.om →
      ∀ (dR dΦ : ℝ), ∀ σ ∈ Icc B.tIn τ, ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ,
      ‖D.Rhat t σ - D.Rhat s σ‖ ≤ dR → ‖D.Phi σ t - D.Phi σ s‖ ≤ dΦ → ∀ (q : Fin 2),
        Analysis.cnorm n (fun x ↦ (Evolution.Raw.solOp B κ D N σ H).th.g l q t x -
          (Evolution.Raw.solOp B κ D N σ H).th.g l q s x) ≤
            ENNReal.ofReal (Lc * β' * (dR + dΦ)) ∧
          Analysis.cnorm n (fun x ↦ (Evolution.Raw.solOp B κ D N σ H).om.g l q t x -
            (Evolution.Raw.solOp B κ D N σ H).om.g l q s x) ≤
            ENNReal.ofReal (Lc * β' * (dR + dΦ)) := by
  obtain ⟨C₁, hC₁, hcomp⟩ := cnorm_compLinear_le n
  obtain ⟨C₂, hC₂, hsub⟩ := cnorm_compLinear_sub_le n
  obtain ⟨V, hV⟩ : ∃ v : ℝ, v = (|N| * Real.sqrt (κ / (2 * R)))⁻¹ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ v : ℝ, v = |N| * Real.sqrt |κ| * l := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ v : ℝ, v = |γ| * (|γ| * |p.ell|) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ v : ℝ, v = C₁ * (1 + |γ|) ^ n := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ v : ℝ, v = C₂ * (1 + |γ| + |γ|) ^ n * (1 + ρ) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  refine ⟨(2 + V + W) * (K₁ + |R| * K₂), by positivity, ?_⟩
  intro B D τ h H β' hβ' hkt hko hst hso dR dΦ σ hσ s hs t ht hdR hdΦ q
  have hγ0 : (0 : ℝ) ≤ γ := zero_le_one.trans h.γ_one
  have hR0 : 0 ≤ R := h.R_nonneg
  have hRabs : |R| = R := abs_of_nonneg hR0
  have hγabs : |γ| = γ := abs_of_nonneg hγ0
  have hℓabs : |p.ell| = p.ell := abs_of_pos (reg_solOp_lip_aux_ell p)
  have hdR0 : 0 ≤ dR := (norm_nonneg _).trans hdR
  have hdΦ0 : 0 ≤ dΦ := (norm_nonneg _).trans hdΦ
  have hA₁ : ‖D.Phi σ t‖ ≤ γ := h.Phi_bd σ hσ t ht
  have hA₂ : ‖D.Phi σ s‖ ≤ γ := h.Phi_bd σ hσ s hs
  have hRm₂ : ‖D.Rhat s σ‖ ≤ R := h.Rhat_bd s hs σ hσ
  have hAf2 := reg_solOp_size_aux_Aflat h
  have hVl : |(B.nu κ N * l)⁻¹| ≤ V := hV ▸ reg_solOp_size_aux_nu_inv h.κ_pos h.Aflat hAf2 l
  have hWl : |B.nu κ N * l| ≤ W := hW ▸ reg_solOp_size_aux_nu h.κ_pos h.Aflat l
  obtain ⟨hH1s, hH1b'⟩ := reg_solOp_size_aux_coef hkt hst hβ' l q hσ
  obtain ⟨hH2s, hH2b'⟩ := reg_solOp_size_aux_coef hko hso hβ' l q hσ
  have hH1b := reg_solOp_lip_aux_mono hβ' hH1b'
  have hH2b := reg_solOp_lip_aux_mono hβ' hH2b'
  have hsub2 := seedSupp_subset h σ hσ
  have hH1supp : tsupport (H.th.coef l q σ) ⊆ closedBall (0 : R2) (γ * p.ell) :=
    (reg_solOp_lip_aux_coefsupp hkt l q hσ).trans hsub2
  have hH2supp : tsupport (H.om.coef l q σ) ⊆ closedBall (0 : R2) (γ * p.ell) :=
    (reg_solOp_lip_aux_coefsupp hko l q hσ).trans hsub2
  have hex₁ := reg_solOp_lip_aux_expand h hσ ht
  have hex₂ := reg_solOp_lip_aux_expand h hσ hs
  have hρ' : ρ = γ * (γ * p.ell) := by rw [hρ, hγabs, hℓabs]
  have hvan1 : ∀ x : R2, ρ < ‖x‖ → H.th.coef l q σ (D.Phi σ t x) = 0 ∧
      H.th.coef l q σ (D.Phi σ s x) = 0 :=
    fun x hx ↦ ⟨comp_eq_zero_of_support hγ0 hH1supp hex₁ x (hρ' ▸ hx),
      comp_eq_zero_of_support hγ0 hH1supp hex₂ x (hρ' ▸ hx)⟩
  have hvan2 : ∀ x : R2, ρ < ‖x‖ → H.om.coef l q σ (D.Phi σ t x) = 0 ∧
      H.om.coef l q σ (D.Phi σ s x) = 0 :=
    fun x hx ↦ ⟨comp_eq_zero_of_support hγ0 hH2supp hex₁ x (hρ' ▸ hx),
      comp_eq_zero_of_support hγ0 hH2supp hex₂ x (hρ' ▸ hx)⟩
  have hpow1 : C₁ * (1 + ‖D.Phi σ t‖) ^ n ≤ K₁ := by rw [hK₁, hγabs]; gcongr
  have hpow2 : C₂ * (1 + ‖D.Phi σ t‖ + ‖D.Phi σ s‖) ^ n * (1 + ρ) ≤ K₂ := by rw [hK₂, hγabs]; gcongr
  have g1 : Analysis.cnorm n (fun x ↦ H.th.coef l q σ (D.Phi σ t x)) ≤ ENNReal.ofReal (K₁ * β') :=
    (hcomp _ hH1s (D.Phi σ t) β' hβ' hH1b).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have g2 : Analysis.cnorm n (fun x ↦ H.om.coef l q σ (D.Phi σ t x)) ≤ ENNReal.ofReal (K₁ * β') :=
    (hcomp _ hH2s (D.Phi σ t) β' hβ' hH2b).trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have e1 : Analysis.cnorm n (fun x ↦
      H.th.coef l q σ (D.Phi σ t x) - H.th.coef l q σ (D.Phi σ t x)) ≤
      ENNReal.ofReal 0 := by
    refine Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_
    have e0 : (fun x ↦ H.th.coef l q σ (D.Phi σ t x) - H.th.coef l q σ (D.Phi σ t x)) =
        fun _ ↦ 0 := by
      norm_num
    rw [e0, Analysis.iterPartial_zero w]; simp
  have e2 : Analysis.cnorm n (fun x ↦
      H.om.coef l q σ (D.Phi σ t x) - H.om.coef l q σ (D.Phi σ t x)) ≤
      ENNReal.ofReal 0 := by
    refine Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_
    have e0 : (fun x ↦ H.om.coef l q σ (D.Phi σ t x) - H.om.coef l q σ (D.Phi σ t x)) =
        fun _ ↦ 0 := by
      norm_num
    rw [e0, Analysis.iterPartial_zero w]; simp
  have f1 : Analysis.cnorm n (fun x ↦
      H.th.coef l q σ (D.Phi σ t x) - H.th.coef l q σ (D.Phi σ s x)) ≤
      ENNReal.ofReal (K₂ * β' * dΦ) := by
    refine (hsub _ hH1s (D.Phi σ t) (D.Phi σ s) ρ β' hρ0 hβ' hH1b' hvan1).trans
        (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  have f2 : Analysis.cnorm n (fun x ↦
      H.om.coef l q σ (D.Phi σ t x) - H.om.coef l q σ (D.Phi σ s x)) ≤
      ENNReal.ofReal (K₂ * β' * dΦ) := by
    refine (hsub _ hH2s (D.Phi σ t) (D.Phi σ s) ρ β' hρ0 hβ' hH2b' hvan2).trans
        (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  have hKG0 : 0 ≤ K₁ * β' := by positivity
  have hKs0 : 0 ≤ K₂ * β' * dΦ := by positivity
  have main := (fun (d : ℝ) (i : Fin 2) ↦ reg_solOp_lip_aux_main hH1s hH2s hH1s hH2s (D.Rhat t σ)
    (D.Rhat s σ) (D.Phi σ t) (D.Phi σ s) hKG0 le_rfl hKs0 hdR g1 g2 e1 e2 f1 f2 (B.nu κ N * l) d i)
  obtain ⟨Xb, hXb⟩ : ∃ v : ℝ, v = dR * (K₁ * β') + ‖D.Rhat s σ‖ * 0 +
      ‖D.Rhat s σ‖ * (K₂ * β' * dΦ) := ⟨_, rfl⟩
  have hX0 : 0 ≤ Xb := by rw [hXb]; positivity
  have hXle : Xb ≤ (K₁ + |R| * K₂) * (β' * (dR + dΦ)) := by
    rw [hRabs, hXb, mul_zero, add_zero]
    have hsum1 : β' * dR ≤ β' * (dR + dΦ) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hdΦ0) hβ'
    have hsum2 : β' * dΦ ≤ β' * (dR + dΦ) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hdR0) hβ'
    have a1 : dR * (K₁ * β') ≤ K₁ * (β' * (dR + dΦ)) := by
      calc dR * (K₁ * β') = K₁ * (β' * dR) := by ring
        _ ≤ K₁ * (β' * (dR + dΦ)) := mul_le_mul_of_nonneg_left hsum1 hK₁0
    have a3 : ‖D.Rhat s σ‖ * (K₂ * β' * dΦ) ≤ R * K₂ * (β' * (dR + dΦ)) := by
      calc ‖D.Rhat s σ‖ * (K₂ * β' * dΦ) ≤ R * (K₂ * β' * dΦ) := by gcongr
        _ = R * K₂ * (β' * dΦ) := by ring
        _ ≤ R * K₂ * (β' * (dR + dΦ)) := mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hR0 hK₂0)
    calc dR * (K₁ * β') + ‖D.Rhat s σ‖ * (K₂ * β' * dΦ) ≤ K₁ * (β' * (dR + dΦ)) +
          R * K₂ * (β' * (dR + dΦ)) := by linarith
      _ = (K₁ + R * K₂) * (β' * (dR + dΦ)) := by ring
  have eth : (fun x ↦ (Evolution.Raw.solOp B κ D N σ H).th.g l q t x -
      (Evolution.Raw.solOp B κ D N σ H).th.g l q s x) =
      fun x ↦ (1 : ℝ) * D.Rhat t σ ((H.th.coef l q σ (D.Phi σ t x)) • e 0 +
          (H.om.coef l q σ (D.Phi σ t x) / (B.nu κ N * l)) • e 1) 0 -
        (1 : ℝ) * D.Rhat s σ ((H.th.coef l q σ (D.Phi σ s x)) • e 0 +
          (H.om.coef l q σ (D.Phi σ s x) / (B.nu κ N * l)) • e 1) 0 := by cas
  have eom : (fun x ↦ (Evolution.Raw.solOp B κ D N σ H).om.g l q t x -
      (Evolution.Raw.solOp B κ D N σ H).om.g l q s x) =
      fun x ↦ (B.nu κ N * l) * D.Rhat t σ ((H.th.coef l q σ (D.Phi σ t x)) • e 0 +
          (H.om.coef l q σ (D.Phi σ t x) / (B.nu κ N * l)) • e 1) 1 -
        (B.nu κ N * l) * D.Rhat s σ ((H.th.coef l q σ (D.Phi σ s x)) • e 0 +
          (H.om.coef l q σ (D.Phi σ s x) / (B.nu κ N * l)) • e 1) 1 := by rfl
  have hfin : ∀ κ₀ : ℝ, κ₀ ≤ 2 + V + W → 0 ≤ κ₀ →
      κ₀ * Xb ≤ (2 + V + W) * (K₁ + |R| * K₂) * β' * (dR + dΦ) := by
    intro κ₀ h1 h0
    calc κ₀ * Xb ≤ (2 + V + W) * ((K₁ + |R| * K₂) * (β' * (dR + dΦ))) := mul_le_mul h1 hXle hX0
          (by positivity)
      _ = (2 + V + W) * (K₁ + |R| * K₂) * β' * (dR + dΦ) := by ring
  constructor
  · rw [eth]
    refine (main 1 0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_one, one_mul, ← hXb]
    exact hfin _ (by linarith [hVl]) (by positivity)
  · rw [eom]
    refine (main (B.nu κ N * l) 1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hXb]
    have hprod : |B.nu κ N * ↑l| * |(B.nu κ N * ↑l)⁻¹| ≤ 1 := by
      by_cases h0 : B.nu κ N * ↑l = 0
      · rw [h0]; simp
      · rw [← abs_mul, mul_inv_cancel₀ h0, abs_one]
    have e3 : |B.nu κ N * ↑l| * (1 + |(B.nu κ N * ↑l)⁻¹|) =
        |B.nu κ N * ↑l| + |B.nu κ N * ↑l| * |(B.nu κ N * ↑l)⁻¹| := by
      linarith
    rw [e3]
    exact hfin _ (by linarith [hWl]) (by positivity)

/-- Time increments of a Duhamel integral: at most `(t - s) β + (s - a) κd` in `C^n`, from a bound
`β` on the integrand and `κd` on its increment. -/
private theorem raw_tlip_s_pot_6_aux_duhInt {F : ℝ → ℝ → R2 → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : Evolution.SmoothFam (Icc a b ×ˢ Icc a b) univ (fun p x ↦ F p.1 p.2 x)) {n : ℕ} {β κd : ℝ}
    (hβ : 0 ≤ β) (hκd : 0 ≤ κd)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hbd : ∀ t' ∈ Icc a b, ∀ σ ∈ Icc a t', Analysis.cnorm n (F t' σ) ≤ ENNReal.ofReal β)
    (hinc : ∀ σ ∈ Icc a s, Analysis.cnorm n (fun x ↦ F t σ x - F s σ x) ≤ ENNReal.ofReal κd) :
    Analysis.cnorm n (fun x ↦ (∫ σ in a..t, F t σ x) - ∫ σ in a..s, F s σ x) ≤
      ENNReal.ofReal ((t - s) * β + (s - a) * κd) := by
  have hslice : ∀ t' ∈ Icc a b, Evolution.SmoothFam (Icc a b) univ (fun σ x ↦ F t' σ x) :=
    fun t' ht' ↦
    hF.comp_param (fun σ ↦ (t', σ)) (continuousOn_const.prodMk continuousOn_id) (fun σ hσ ↦
      Set.mk_mem_prod ht' hσ)
  have hcont : ∀ t' ∈ Icc a b, ∀ x : R2, ContinuousOn (fun σ ↦ F t' σ x) (Icc a b) := by
    intro t' ht' x
    have h0 : ContinuousOn (fun q : ℝ × R2 ↦ iteratedPartialDeriv [] (fun y ↦ F t' q.1 y) q.2)
        (Icc a b ×ˢ univ) := (hslice t' ht').joint []
    exact h0.comp (continuousOn_id.prodMk continuousOn_const) (fun σ hσ ↦
        Set.mk_mem_prod hσ (mem_univ x))
  have hii : ∀ t' ∈ Icc a b, ∀ x : R2, ∀ u v, u ∈ Icc a b → v ∈ Icc a b →
      IntervalIntegrable (fun σ ↦ F t' σ x) volume u v := by
    intro t' ht' x u v hu hv
    refine ((hcont t' ht' x).mono ?_).intervalIntegrable
    exact uIcc_subset_Icc hu hv
  have hsplit : (fun x ↦ (∫ σ in a..t, F t σ x) - ∫ σ in a..s, F s σ x) =
      fun x ↦ (∫ σ in s..t, F t σ x) + ∫ σ in a..s, (F t σ x - F s σ x) := by
    funext x
    have h1 : (∫ σ in a..t, F t σ x) = (∫ σ in a..s, F t σ x) + ∫ σ in s..t, F t σ x :=
      (intervalIntegral.integral_add_adjacent_intervals (hii t ht x a s ⟨le_rfl, hab⟩ hs)
        (hii t ht x s t hs ht)).symm
    have h2 : (∫ σ in a..s, (F t σ x - F s σ x)) = (∫ σ in a..s, F t σ x) - ∫ σ in a..s, F s σ x :=
      intervalIntegral.integral_sub (hii t ht x a s ⟨le_rfl, hab⟩ hs)
        (hii s hs x a s ⟨le_rfl, hab⟩ hs)
    rw [h1, h2]; ring
  rw [hsplit]
  have hF1 : Evolution.SmoothFam (Icc s b ×ˢ Icc s b) univ (fun p x ↦ F p.1 p.2 x) :=
    ⟨fun p hp ↦ hF.smooth p ⟨⟨hs.1.trans hp.1.1, hp.1.2⟩, ⟨hs.1.trans hp.2.1, hp.2.2⟩⟩,
     fun w ↦
       (hF.joint w).mono (prod_mono
         (prod_mono (Icc_subset_Icc_left hs.1) (Icc_subset_Icc_left hs.1)) subset_rfl)⟩
  have hbd1 : ∀ t' ∈ Icc s b, ∀ σ ∈ Icc s t', Analysis.cnormOn univ n (F t' σ) ≤
      ENNReal.ofReal β := by
    intro t' ht' σ hσ
    rw [Analysis.cnormOn_univ]
    exact hbd t' ⟨hs.1.trans ht'.1, ht'.2⟩ σ ⟨hs.1.trans hσ.1, hσ.2⟩
  have h1 := Evolution.cnormOn_primitive_le (F := F) hs.2 hF1 hβ hbd1 t ⟨hst, ht.2⟩
  have hG : Evolution.SmoothFam (Icc a s) univ (fun σ x ↦ F t σ x - F s σ x) := by
    have hsub := Evolution.smoothFam_sub isOpen_univ (hslice t ht) (hslice s hs)
    exact ⟨fun σ hσ ↦ hsub.smooth σ ⟨hσ.1, hσ.2.trans hs.2⟩, fun w ↦
        (hsub.joint w).mono (prod_mono (Icc_subset_Icc_right hs.2) subset_rfl)⟩
  have hG2 : Evolution.SmoothFam (Icc a s ×ˢ Icc a s) univ (fun p x ↦
      (fun (_ : ℝ) σ x ↦ F t σ x - F s σ x) p.1 p.2 x) :=
    hG.comp_param (fun p : ℝ × ℝ ↦ p.2) continuousOn_snd (fun p hp ↦ hp.2)
  have hbd2 : ∀ t' ∈ Icc a s, ∀ σ ∈ Icc a t',
      Analysis.cnormOn univ n ((fun (_ : ℝ) σ x ↦ F t σ x - F s σ x) t' σ) ≤ ENNReal.ofReal κd := by
    intro t' ht' σ hσ
    rw [Analysis.cnormOn_univ]
    exact hinc σ ⟨hσ.1, hσ.2.trans ht'.2⟩
  have h2 := Evolution.cnormOn_primitive_le (F := fun (_ : ℝ) σ x ↦ F t σ x - F s σ x)
      hs.1 hG2 hκd hbd2
      s ⟨hs.1, le_rfl⟩
  have hc1 : ContDiffOn ℝ ∞ (fun x ↦ ∫ σ in s..t, F t σ x) univ := by
    have := (Evolution.smoothFam_primitive (F := F) hs.2 hF1).1.smooth t ⟨hst, ht.2⟩
    simpa using this
  have hc2 : ContDiffOn ℝ ∞ (fun x ↦ ∫ σ in a..s, (F t σ x - F s σ x)) univ := by
    have :=
      (Evolution.smoothFam_primitive (F := fun (_ : ℝ) σ x ↦ F t σ x - F s σ x) hs.1 hG2).1.smooth
        s ⟨hs.1, le_rfl⟩
    simpa using this
  have hadd := Evolution.cnormOn_add_le isOpen_univ hc1 hc2 (mul_nonneg (by linarith) hβ)
      (mul_nonneg (by linarith [hs.1]) hκd) h1 h2
  rw [Analysis.cnormOn_univ] at hadd
  exact hadd

/-- A size bound in `C^(n+1)` gives the same bound in `C^n`. -/
private theorem raw_tlip_s_pot_6_aux_presSize_pred {I : Set ℝ} {n : ℕ} {β : ℝ} {P : Analysis.Pres}
    (h : Evolution.PresSize I (n + 1) β P) :
    Evolution.PresSize I n β P := fun l q s hs ↦
      (Kit.integral_iteratedDerivWithin_comm_aux_mono (Nat.le_succ n) _).trans (h l q s hs)

/-- The coefficients of the Duhamel operator move in `C^n` by at most `C β' (|t - s| + dR + dΦ)`. -/
private theorem raw_tlip_s_pot_6_aux_duhT (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (κ N T R γ c r₀ : ℝ) (l n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Layer.Background) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
    Evolution.RegData Pr p κ B D τ R γ c r₀ →
      ∀ (H : Layer.Pres2) (β' : ℝ), 0 ≤ β' →
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B D) H.th →
      Evolution.PresPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B D) H.om →
      Evolution.PresSize (Icc B.tIn τ) (n + 1) β' H.th →
      Evolution.PresSize (Icc B.tIn τ) (n + 1) β' H.om →
      ∀ (dR dΦ : ℝ), 0 ≤ dR → 0 ≤ dΦ → ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, s ≤ t →
        (∀ σ ∈ Icc B.tIn s, ‖D.Rhat t σ - D.Rhat s σ‖ ≤ dR ∧ ‖D.Phi σ t - D.Phi σ s‖ ≤ dΦ) →
        ∀ q : Fin 2,
        Analysis.cnorm n (fun x ↦ (Evolution.Raw.duhamel B κ D N H).th.g l q t x -
          (Evolution.Raw.duhamel B κ D N H).th.g l q s x) ≤
            ENNReal.ofReal (C * β' * (|t - s| + dR + dΦ)) ∧
          Analysis.cnorm n (fun x ↦ (Evolution.Raw.duhamel B κ D N H).om.g l q t x -
            (Evolution.Raw.duhamel B κ D N H).om.g l q s x) ≤
            ENNReal.ofReal (C * β' * (|t - s| + dR + dΦ)) := by
  obtain ⟨C₁, hC₁, hsz⟩ := Evolution.reg_solOp_size Pr p κ N T R γ c r₀ l n
  obtain ⟨Lc, hLc, hinc⟩ := raw_tlip_s_cyl_7_aux_solOpT Pr p κ N R γ c r₀ l n
  refine ⟨C₁ + max T 0 * Lc, by positivity, ?_⟩
  intro B D τ hT h H β' hβ' hth hom hsth hsom dR dΦ hdR hdΦ s hs t ht hst hincr q
  have hsth' := raw_tlip_s_pot_6_aux_presSize_pred hsth
  have hsom' := raw_tlip_s_pot_6_aux_presSize_pred hsom
  have hsol := Evolution.reg_solOp_pkg h N H hth hom l q
  have hb := hsz B D τ hT h H β' hβ' hth hom hsth' hsom' q
  have hsT : s - B.tIn ≤ max T 0 := (sub_le_sub_right hs.2 _).trans (hT.trans (le_max_left _ _))
  have hfin : (t - s) * (C₁ * β') + (s - B.tIn) * (Lc * β' * (dR + dΦ)) ≤
      (C₁ + max T 0 * Lc) * β' * (|t - s| + dR + dΦ) := by
    have h1 : (t - s) * (C₁ * β') ≤ C₁ * β' * (|t - s| + dR + dΦ) := by
      have : t - s ≤ |t - s| + dR + dΦ := by have := le_abs_self (t - s); linarith
      nlinarith [mul_nonneg hC₁ hβ']
    have h2 : (s - B.tIn) * (Lc * β' * (dR + dΦ)) ≤ max T 0 * Lc * β' * (|t - s| + dR + dΦ) := by
      have hx : dR + dΦ ≤ |t - s| + dR + dΦ := by have := abs_nonneg (t - s); linarith
      have h0 : 0 ≤ Lc * β' := mul_nonneg hLc hβ'
      calc (s - B.tIn) * (Lc * β' * (dR + dΦ)) ≤ max T 0 * (Lc * β' * (dR + dΦ)) :=
            mul_le_mul_of_nonneg_right hsT (mul_nonneg h0 (add_nonneg hdR hdΦ))
        _ ≤ max T 0 * (Lc * β' * (|t - s| + dR + dΦ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx h0) (le_max_right _ _)
        _ = max T 0 * Lc * β' * (|t - s| + dR + dΦ) := by ring
    nlinarith
  constructor
  · have hF := Evolution.reg_duhamel_pkg_aux_swap hsol.1
    have key := raw_tlip_s_pot_6_aux_duhInt (F := fun t' σ x ↦
        (Evolution.Raw.solOp B κ D N σ H).th.g l q t' x) h.tIn_le hF
      (mul_nonneg hC₁ hβ') (by positivity : 0 ≤ Lc * β' * (dR + dΦ)) hs ht hst
      (fun t' ht' σ hσ ↦ (hb σ ⟨hσ.1, hσ.2.trans ht'.2⟩ t' ht').1)
      (fun σ hσ ↦ (hinc B D τ h H β' hβ' hth hom hsth hsom dR dΦ σ ⟨hσ.1, hσ.2.trans hs.2⟩ s hs t ht
        (hincr σ hσ).1 (hincr σ hσ).2 q).1)
    exact key.trans (ENNReal.ofReal_le_ofReal hfin)
  · have hF := Evolution.reg_duhamel_pkg_aux_swap hsol.2.1
    have key := raw_tlip_s_pot_6_aux_duhInt (F := fun t' σ x ↦
        (Evolution.Raw.solOp B κ D N σ H).om.g l q t' x) h.tIn_le hF
      (mul_nonneg hC₁ hβ') (by positivity : 0 ≤ Lc * β' * (dR + dΦ)) hs ht hst
      (fun t' ht' σ hσ ↦ (hb σ ⟨hσ.1, hσ.2.trans ht'.2⟩ t' ht').2)
      (fun σ hσ ↦ (hinc B D τ h H β' hβ' hth hom hsth hsom dR dΦ σ ⟨hσ.1, hσ.2.trans hs.2⟩ s hs t ht
        (hincr σ hσ).1 (hincr σ hσ).2 q).2)
    exact key.trans (ENNReal.ofReal_le_ofReal hfin)

/-- The coefficients of the next Duhamel piece move in `C^n` by at most `C (|t - s| + dR + dΦ)`. -/
private theorem raw_tlip_s_pot_6_aux_nextPieceT (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (κc N T R γ c r₀ : ℝ)
    (Lmax j n : ℕ) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
    RegDataR Pr p κc B D τ R γ c r₀ →
      ∀ (Z : ℕ → Layer.Pres2), Evolution.LevelsPkg (Icc B.tIn τ)
        (Evolution.Raw.seedSupp Pr p B.toBackground D) Z j →
      Evolution.LevelsBand Lmax Z j →
      Evolution.LevelsSize (Icc B.tIn τ) (n + 1 + (2 * p.M + 1)) β Z j →
      ∀ (dR dΦ : ℝ), 0 ≤ dR → 0 ≤ dΦ → ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, s ≤ t →
        (∀ σ ∈ Icc B.tIn s, ‖D.Rhat t σ - D.Rhat s σ‖ ≤ dR ∧ ‖D.Phi σ t - D.Phi σ s‖ ≤ dΦ) →
        ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm n (fun x ↦ (Raw.Def46r.nextPiece B κc D N Z j).th.g l q t x -
          (Raw.Def46r.nextPiece B κc D N Z j).th.g l q s x) ≤
            ENNReal.ofReal (C * (|t - s| + dR + dΦ)) ∧
          Analysis.cnorm n (fun x ↦ (Raw.Def46r.nextPiece B κc D N Z j).om.g l q t x -
            (Raw.Def46r.nextPiece B κc D N Z j).om.g l q s x) ≤
            ENNReal.ofReal (C * (|t - s| + dR + dΦ)) := by
  -- A size bound `β` is also a size bound `max β 0`.
  wlog hβ : 0 ≤ β generalizing β with H
  · obtain ⟨C, hC, h⟩ := H (max β 0) (le_max_right β 0)
    exact ⟨C, hC, fun B D τ hτ hR Z hZ hZb hZs ↦ h B D τ hτ hR Z hZ hZb
      ⟨fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.th i hi) (le_max_left β 0),
        fun i hi ↦ BoussinesqBlowup.Evolution.reg_aux_presSize_le (hZs.om i hi) (le_max_left β 0)⟩⟩
  obtain ⟨C₁, hC₁, h₁⟩ := reg_Ft_size g Pr p κc N T R γ c r₀ Lmax j (n + 1) β
  have hd := fun l : ℕ ↦ raw_tlip_s_pot_6_aux_duhT Pr p κc N T R γ c r₀ l n
  choose Cd hCd0 hCd using hd
  have hsum0 : 0 ≤ ∑ l ∈ Finset.range (2 * Lmax + 1), Cd l := Finset.sum_nonneg fun l _ ↦ hCd0 l
  refine ⟨(∑ l ∈ Finset.range (2 * Lmax + 1), Cd l) * C₁, mul_nonneg hsum0 hC₁, ?_⟩
  intro B D τ hT h Z hZ hB hS dR dΦ hdR hdΦ s hs t ht hst hincr l q
  have hF := reg_Ft_pkg h N hZ
  have hFs :=
    h₁ B D τ hT h Z hZ hB (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hS)
  have hnp := reg_nextPiece_pkg h N hZ
  have hnb := reg_nextPiece_band B κc D N hB
  have hK0 : 0 ≤ |t - s| + dR + dΦ := by positivity
  by_cases hl : l ≤ 2 * Lmax
  · have hle : Cd l * C₁ * (|t - s| + dR + dΦ) ≤ (∑ l ∈ Finset.range (2 * Lmax + 1), Cd l) * C₁ *
        (|t - s| + dR + dΦ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun l _ ↦ hCd0 l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
          hC₁) hK0
    have hb :=
      hCd l B.toBackground D τ hT h.planar (Layer.Pres2.neg (Raw.Def46r.Ft B κc D N Z j)) C₁
        hC₁ (Evolution.reg_neg_pkg hF.1) (Evolution.reg_neg_pkg hF.2)
      (Evolution.reg_neg_size hFs.1) (Evolution.reg_neg_size hFs.2) dR dΦ hdR hdΦ s hs
        t ht hst hincr q
    exact ⟨hb.1.trans (ENNReal.ofReal_le_ofReal hle), hb.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
  · push Not at hl
    have e1 : ∀ u ∈ Icc B.tIn τ, (Raw.Def46r.nextPiece B κc D N Z j).th.g l q u = fun _ ↦
        0 := fun u hu ↦
      funext (hnp.1.clean l (lt_of_le_of_lt hnb.1 hl) q u hu)
    have e2 : ∀ u ∈ Icc B.tIn τ, (Raw.Def46r.nextPiece B κc D N Z j).om.g l q u = fun _ ↦
        0 := fun u hu ↦
      funext (hnp.2.clean l (lt_of_le_of_lt hnb.2 hl) q u hu)
    rw [e1 t ht, e1 s hs, e2 t ht, e2 s hs]
    constructor <;>
    · change Analysis.cnorm n (fun x ↦ (0 : ℝ) - 0) ≤ _
      simp only [sub_zero, Analysis.cnorm_zero]; exact bot_le

/-- Every piece of a raw ring layer moves in `C^n` by at most `C (|t - s| + dR + dΦ)`. -/
private theorem raw_tlip_s_pot_6_aux_pieceT (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
    RegDataR Pr p κc B D τ R γ c r₀ →
      ∀ i : ℕ, i ≤ j → ∀ (dR dΦ : ℝ), 0 ≤ dR → 0 ≤ dΦ →
      ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, s ≤ t →
        (∀ σ ∈ Icc B.tIn s, ‖D.Rhat t σ - D.Rhat s σ‖ ≤ dR ∧ ‖D.Phi σ t - D.Phi σ s‖ ≤ dΦ) →
        ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm n (fun x ↦ (Raw.pieceFam Pr p B κc D Nprev j i).th.g l q t x -
          (Raw.pieceFam Pr p B κc D Nprev j i).th.g l q s x) ≤
            ENNReal.ofReal (C * (|t - s| + dR + dΦ)) ∧
          Analysis.cnorm n (fun x ↦ (Raw.pieceFam Pr p B κc D Nprev j i).om.g l q t x -
            (Raw.pieceFam Pr p B κc D Nprev j i).om.g l q s x) ≤
            ENNReal.ofReal (C * (|t - s| + dR + dΦ)) := by
  induction j with
  | zero =>
    refine ⟨0, le_rfl, fun B D τ _ _ i _ dR dΦ _ _ s _ t _ _ _ l q ↦ ?_⟩
    simp only [Raw.pieceFam]
    constructor <;>
    · change Analysis.cnorm n (fun x ↦ (0 : ℝ) - 0) ≤ _
      simp only [sub_zero, Analysis.cnorm_zero]; exact bot_le
  | succ j ih =>
    obtain ⟨C₀, hC₀, hC₀s⟩ := ih
    obtain ⟨Cm, hCm, hCms⟩ := raw_tlip_s_cyl_7_aux_mainPiece g Pr p κc Nprev R γ c r₀ n
    obtain ⟨Lb, hLb⟩ := reg_pieceFamR_band Pr p j
    obtain ⟨β, hβ, hβs⟩ := reg_pieceFamR_size g Pr p κc Nprev T R γ c r₀ j (n + 1 + (2 * p.M + 1))
    obtain ⟨Cn, hCn, hCns⟩ := raw_tlip_s_pot_6_aux_nextPieceT g Pr p κc p.N T R γ c r₀ Lb j n β
    refine ⟨max C₀ (max (Cm * (|Nprev| + 1)) Cn), le_max_of_le_left hC₀, ?_⟩
    intro B D τ hT h i hi dR dΦ hdR hdΦ s hs t ht hst hincr l q
    have hK0 : 0 ≤ |t - s| + dR + dΦ := by positivity
    simp only [Raw.pieceFam]
    split_ifs with h1 h2 h3
    · have hb := hC₀s B D τ hT h i h1 dR dΦ hdR hdΦ s hs t ht hst hincr l q
      have hle : C₀ * (|t - s| + dR + dΦ) ≤
          max C₀ (max (Cm * (|Nprev| + 1)) Cn) * (|t - s| + dR + dΦ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hK0
      exact ⟨hb.1.trans (ENNReal.ofReal_le_ofReal hle), hb.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
    · have htin : B.tIn ∈ Icc B.tIn s := ⟨le_rfl, hs.1⟩
      have hb := hCms B D τ h s hs t ht dR dΦ (hincr B.tIn htin).1 (hincr B.tIn htin).2 l q
      have hle : Cm * (|Nprev| * |t - s| + dR + dΦ) ≤
          max C₀ (max (Cm * (|Nprev| + 1)) Cn) * (|t - s| + dR + dΦ) := by
        have h1' : Cm * (|Nprev| * |t - s| + dR + dΦ) ≤
            Cm * (|Nprev| + 1) * (|t - s| + dR + dΦ) := by
          have : |Nprev| * |t - s| + dR + dΦ ≤ (|Nprev| + 1) * (|t - s| + dR + dΦ) := by
            nlinarith [abs_nonneg Nprev, abs_nonneg (t - s), hdR, hdΦ]
          nlinarith
        exact h1'.trans (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) hK0)
      exact ⟨hb.1.trans (ENNReal.ofReal_le_ofReal hle), hb.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
    · have hZ : Evolution.LevelsPkg (Icc B.tIn τ) (Evolution.Raw.seedSupp Pr p B.toBackground D)
          (Raw.pieceFam Pr p B κc D Nprev j) j :=
        reg_pieceFamR_size_s_pot_6_aux_levelsPkg h Nprev j j
      have hband : Evolution.LevelsBand Lb (Raw.pieceFam Pr p B κc D Nprev j) j :=
        ⟨fun i _ ↦ (hLb g κc B D Nprev i).1, fun i _ ↦ (hLb g κc B D Nprev i).2⟩
      have hsz : Evolution.LevelsSize (Icc B.tIn τ) (n + 1 + (2 * p.M + 1)) β
          (Raw.pieceFam Pr p B κc D Nprev j) j :=
        ⟨fun i hi ↦ (hβs B D τ hT h i hi).1, fun i hi ↦ (hβs B D τ hT h i hi).2⟩
      have hb := hCns B D τ hT h _ hZ hband hsz dR dΦ hdR hdΦ s hs t ht hst hincr l q
      have hle : Cn * (|t - s| + dR + dΦ) ≤
          max C₀ (max (Cm * (|Nprev| + 1)) Cn) * (|t - s| + dR + dΦ) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hK0
      exact ⟨hb.1.trans (ENNReal.ofReal_le_ofReal hle), hb.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
    · constructor <;>
      · change Analysis.cnorm n (fun x ↦ (0 : ℝ) - 0) ≤ _
        simp only [sub_zero, Analysis.cnorm_zero]; exact bot_le

/-- `A ∘ B - B = (A - id) ∘ B`. -/
private theorem raw_tlip_s_pot_6_aux_comp_sub_left (A B : R2 →L[ℝ] R2) :
    A.comp B - B = (A - ContinuousLinearMap.id ℝ R2).comp B := by
  rfl

/-- `A ∘ B - A = A ∘ (B - id)`. -/
private theorem raw_tlip_s_pot_6_aux_comp_sub_right (A B : R2 →L[ℝ] R2) :
    A.comp B - A = A.comp (B - ContinuousLinearMap.id ℝ R2) := by
  norm_num

/-- Increments of the propagators `Rhat` and `Phi` from `s` to `t ≥ s` in terms of their two-time
values at `(t, s)`. -/
private theorem raw_tlip_s_pot_6_aux_incr_fwd {M : ℕ} {D : Evolution.KinData M} {a τ R γ : ℝ}
    (hRb : ∀ s ∈ Icc a τ, ∀ t ∈ Icc a τ, ‖D.Rhat s t‖ ≤ R)
    (hΦb : ∀ s ∈ Icc a τ, ∀ t ∈ Icc a τ, ‖D.Phi s t‖ ≤ γ)
    (hΦc : ∀ s ∈ Icc a τ, ∀ t ∈ Icc a τ, ∀ u ∈ Icc a τ, (D.Phi s t).comp (D.Phi t u) = D.Phi s u)
    (hRc : ∀ σ ∈ Icc a τ, ∀ s ∈ Icc a τ, ∀ t ∈ Icc a τ, D.Rhat t σ = (D.Rhat t s).comp (D.Rhat s σ))
    {s t : ℝ} (hs : s ∈ Icc a τ) (ht : t ∈ Icc a τ) :
    ∀ σ ∈ Icc a s, ‖D.Rhat t σ - D.Rhat s σ‖ ≤ R * ‖D.Rhat t s - ContinuousLinearMap.id ℝ R2‖ ∧
      ‖D.Phi σ t - D.Phi σ s‖ ≤ γ * ‖D.Phi s t - ContinuousLinearMap.id ℝ R2‖ := by
  intro σ hσ
  have hσ' : σ ∈ Icc a τ := ⟨hσ.1, hσ.2.trans hs.2⟩
  constructor
  · rw [hRc σ hσ' s hs t ht, raw_tlip_s_pot_6_aux_comp_sub_left]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hRb s hs σ hσ') (norm_nonneg _)
  · rw [← hΦc σ hσ' s hs t ht, raw_tlip_s_pot_6_aux_comp_sub_right]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hΦb σ hσ' s hs) (norm_nonneg _)

/-- The same increments in the other direction, with squared constants. -/
private theorem raw_tlip_s_pot_6_aux_incr_bwd {M : ℕ} {D : Evolution.KinData M} {a τ R γ : ℝ}
    (hR : 0 ≤ R) (hγ : 0 ≤ γ)
    (hRb : ∀ s ∈ Icc a τ, ∀ t ∈ Icc a τ, ‖D.Rhat s t‖ ≤ R)
    (hΦb : ∀ s ∈ Icc a τ, ∀ t ∈ Icc a τ, ‖D.Phi s t‖ ≤ γ)
    (hΦi : ∀ t ∈ Icc a τ, D.Phi t t = ContinuousLinearMap.id ℝ R2)
    (hΦc : ∀ s ∈ Icc a τ, ∀ t ∈ Icc a τ, ∀ u ∈ Icc a τ, (D.Phi s t).comp (D.Phi t u) = D.Phi s u)
    (hRi : ∀ t ∈ Icc a τ, D.Rhat t t = ContinuousLinearMap.id ℝ R2)
    (hRc : ∀ σ ∈ Icc a τ, ∀ s ∈ Icc a τ, ∀ t ∈ Icc a τ, D.Rhat t σ = (D.Rhat t s).comp (D.Rhat s σ))
    {s t : ℝ} (hs : s ∈ Icc a τ) (ht : t ∈ Icc a τ) :
    ∀ σ ∈ Icc a t, ‖D.Rhat s σ - D.Rhat t σ‖ ≤ R * R * ‖D.Rhat t s - ContinuousLinearMap.id ℝ R2‖ ∧
      ‖D.Phi σ s - D.Phi σ t‖ ≤ γ * γ * ‖D.Phi s t - ContinuousLinearMap.id ℝ R2‖ := by
  have h1 := raw_tlip_s_pot_6_aux_incr_fwd hRb hΦb hΦc hRc ht hs
  have hRst : ‖D.Rhat s t - ContinuousLinearMap.id ℝ R2‖ ≤
      R * ‖D.Rhat t s - ContinuousLinearMap.id ℝ R2‖ := by
    have e : D.Rhat s t - ContinuousLinearMap.id ℝ R2 =
        -((D.Rhat s t).comp (D.Rhat t s - ContinuousLinearMap.id ℝ R2)) := by
      rw [← raw_tlip_s_pot_6_aux_comp_sub_right, ← hRc s hs t ht s hs, hRi s hs]; abel
    rw [e, norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hRb s hs t ht) (norm_nonneg _))
  have hΦts : ‖D.Phi t s - ContinuousLinearMap.id ℝ R2‖ ≤
      γ * ‖D.Phi s t - ContinuousLinearMap.id ℝ R2‖ := by
    have e : D.Phi t s - ContinuousLinearMap.id ℝ R2 =
        -((D.Phi t s).comp (D.Phi s t - ContinuousLinearMap.id ℝ R2)) := by
      cas
    rw [e, norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hΦb t ht s hs) (norm_nonneg _))
  intro σ hσ
  obtain ⟨a1, a2⟩ := h1 σ hσ
  exact ⟨a1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRst hR),
    a2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΦts hγ)⟩

/-- Arithmetic domination of the increment constants by one product. -/
private theorem raw_tlip_s_pot_6_aux_Wdom {R γ A a b x : ℝ} (hR : 0 ≤ R) (hγ : 0 ≤ γ) (hA : 0 ≤ A)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    A + R * a + γ * b ≤ (1 + |R| + |R| * |R|) * (1 + |γ| + |γ| * |γ|) * (A + (x + b + a)) ∧
    A + R * R * a + γ * γ * b ≤ (1 + |R| + |R| * |R|) * (1 + |γ| + |γ| * |γ|) *
      (A + (x + b + a)) := by
  rw [abs_of_nonneg hR, abs_of_nonneg hγ]
  set W := (1 + R + R * R) * (1 + γ + γ * γ) with hW
  have h1 : 1 ≤ 1 + R + R * R := by nlinarith
  have h2 : 1 ≤ 1 + γ + γ * γ := by nlinarith
  have hW1 : 1 ≤ W := by nlinarith
  have hWR : R ≤ W := by nlinarith
  have hWγ : γ ≤ W := by nlinarith
  have hWR2 : R * R ≤ W := by nlinarith
  have hWγ2 : γ * γ ≤ W := by nlinarith
  constructor
  · calc A + R * a + γ * b ≤ W * A + W * a + W * b := by nlinarith
      _ ≤ W * (A + (x + b + a)) := by nlinarith [mul_nonneg (zero_le_one.trans hW1) hx]
  · calc A + R * R * a + γ * γ * b ≤ W * A + W * a + W * b := by nlinarith
      _ ≤ W * (A + (x + b + a)) := by nlinarith [mul_nonneg (zero_le_one.trans hW1) hx]

/-- The raw layer swirl and vorticity pieces move in `C^n` by at most `C (|t - s| + kinTmod)`. -/
private theorem raw_tlip_s_pot_6_aux_layerTmod (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
    RegDataR Pr p κc B D τ R γ c r₀ →
      (∀ σ ∈ Icc B.tIn τ, ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, D.Rhat t σ =
        (D.Rhat t s).comp (D.Rhat s σ)) →
      (∀ t ∈ Icc B.tIn τ, D.Rhat t t = ContinuousLinearMap.id ℝ R2) →
      ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ,
        Analysis.cnorm n (fun x ↦ Raw.GamLayer Pr p B κc D Nprev t x -
          Raw.GamLayer Pr p B κc D Nprev s x) ≤
            ENNReal.ofReal
              (C * (|t - s| + (‖D.Xt t - D.Xt s‖ + ‖D.Phi s t - ContinuousLinearMap.id ℝ R2‖ +
              ‖D.Rhat t s - ContinuousLinearMap.id ℝ R2‖))) ∧
          Analysis.cnorm n (fun x ↦ Raw.omPieces Pr p B κc D Nprev t x -
            Raw.omPieces Pr p B κc D Nprev s x) ≤
            ENNReal.ofReal
              (C * (|t - s| + (‖D.Xt t - D.Xt s‖ + ‖D.Phi s t - ContinuousLinearMap.id ℝ R2‖ +
              ‖D.Rhat t s - ContinuousLinearMap.id ℝ R2‖))) := by
  choose Cp hCp0 hCp using fun j ↦ raw_tlip_s_pot_6_aux_pieceT g Pr p κc Nprev T R γ c r₀ j n
  choose Lb hLb using fun j ↦ reg_pieceFamR_band Pr p j
  choose β hβ0 hβ using fun j ↦ reg_pieceFamR_size g Pr p κc Nprev T R γ c r₀ j n
  choose Cr hCr0 hCr using fun j ↦ raw_tlip_s_cyl_7_aux_realTh g Pr p κc p.N R γ c r₀ (Lb j) n
  choose Co hCo0 hCo using fun j ↦ raw_tlip_s_cyl_7_aux_realOm g Pr p κc p.N R γ c r₀ (Lb j) n
  set W : ℝ := (1 + |R| + |R| * |R|) * (1 + |γ| + |γ| * |γ|) with hW
  have hW1 : 1 ≤ W := by
    have h1 : 1 ≤ 1 + |R| + |R| * |R| := by nlinarith [abs_nonneg R]
    have h2 : 1 ≤ 1 + |γ| + |γ| * |γ| := by nlinarith [abs_nonneg γ]
    nlinarith
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  refine ⟨∑ j ∈ Finset.range (p.M + 1), (Cr j + Co j) * (Cp j * W + β j),
      Finset.sum_nonneg fun j _ ↦
    mul_nonneg (add_nonneg (hCr0 j) (hCo0 j)) (add_nonneg (mul_nonneg (hCp0 j) hW0) (hβ0 j)), ?_⟩
  intro B D τ hT h hcoc hid s hs t ht
  set kin : ℝ := ‖D.Xt t - D.Xt s‖ + ‖D.Phi s t - ContinuousLinearMap.id ℝ R2‖ + ‖D.Rhat t s -
      ContinuousLinearMap.id ℝ R2‖ with hkin
  have hkin0 : 0 ≤ kin := by positivity
  have hR0 : 0 ≤ R := h.planar.R_nonneg
  have hγ0 : 0 ≤ γ := zero_le_one.trans h.planar.γ_one
  have hRa : |R| = R := abs_of_nonneg hR0
  have hγa : |γ| = γ := abs_of_nonneg hγ0
  have hpk := fun j ↦ reg_pieceFamR_pkg h Nprev j j
  have hts0 : 0 ≤ |t - s| := abs_nonneg _
  have henv : ∀ j (l : ℕ) (q : Fin 2),
      Analysis.cnorm n (fun x ↦ (Raw.piece Pr p B κc D Nprev j).th.g l q t x -
        (Raw.piece Pr p B κc D Nprev j).th.g l q s x) ≤
          ENNReal.ofReal (Cp j * W * (|t - s| + kin)) ∧
        Analysis.cnorm n (fun x ↦ (Raw.piece Pr p B κc D Nprev j).om.g l q t x -
          (Raw.piece Pr p B κc D Nprev j).om.g l q s x) ≤
          ENNReal.ofReal (Cp j * W * (|t - s| + kin)) := by
    intro j l q
    rcases le_total s t with hst | hts
    · have hinc := raw_tlip_s_pot_6_aux_incr_fwd h.planar.Rhat_bd h.planar.Phi_bd
          h.planar.Phi_cocycle hcoc hs ht
      have hb := hCp j B D τ hT h j le_rfl (R * ‖D.Rhat t s - ContinuousLinearMap.id ℝ R2‖)
          (γ * ‖D.Phi s t - ContinuousLinearMap.id ℝ R2‖)
        (by positivity) (by positivity) s hs t ht hst hinc l q
      have hle : Cp j * (|t - s| + R * ‖D.Rhat t s - ContinuousLinearMap.id ℝ R2‖ + γ * ‖D.Phi s t -
          ContinuousLinearMap.id ℝ R2‖) ≤
          Cp j * W * (|t - s| + kin) := by
        rw [mul_assoc (Cp j) W]
        exact mul_le_mul_of_nonneg_left
            (raw_tlip_s_pot_6_aux_Wdom hR0 hγ0 hts0 (norm_nonneg _) (norm_nonneg _)
              (norm_nonneg (D.Xt t - D.Xt s))).1 (hCp0 j)
      exact ⟨hb.1.trans (ENNReal.ofReal_le_ofReal hle), hb.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
    · have hinc := raw_tlip_s_pot_6_aux_incr_bwd hR0 hγ0 h.planar.Rhat_bd h.planar.Phi_bd
          h.planar.Phi_id h.planar.Phi_cocycle hid hcoc hs ht
      have hb := hCp j B D τ hT h j le_rfl (R * R * ‖D.Rhat t s - ContinuousLinearMap.id ℝ R2‖)
          (γ * γ * ‖D.Phi s t - ContinuousLinearMap.id ℝ R2‖)
        (by positivity) (by positivity) t ht s hs hts hinc l q
      have hle : Cp j * (|s - t| + R * R * ‖D.Rhat t s - ContinuousLinearMap.id ℝ R2‖ +
          γ * γ * ‖D.Phi s t - ContinuousLinearMap.id ℝ R2‖) ≤
          Cp j * W * (|t - s| + kin) := by
        rw [mul_assoc (Cp j) W, abs_sub_comm s t]
        exact mul_le_mul_of_nonneg_left
            (raw_tlip_s_pot_6_aux_Wdom hR0 hγ0 hts0 (norm_nonneg _) (norm_nonneg _)
              (norm_nonneg (D.Xt t - D.Xt s))).2 (hCp0 j)
      have e1 : (fun x ↦ (Raw.piece Pr p B κc D Nprev j).th.g l q t x -
          (Raw.piece Pr p B κc D Nprev j).th.g l q s x) =
          fun x ↦ -((Raw.piece Pr p B κc D Nprev j).th.g l q s x -
            (Raw.piece Pr p B κc D Nprev j).th.g l q t x) := by funext x; ring
      have e2 : (fun x ↦ (Raw.piece Pr p B κc D Nprev j).om.g l q t x -
          (Raw.piece Pr p B κc D Nprev j).om.g l q s x) =
          fun x ↦ -((Raw.piece Pr p B κc D Nprev j).om.g l q s x -
            (Raw.piece Pr p B κc D Nprev j).om.g l q t x) := by funext x; ring
      rw [e1, e2, Evolution.reg_neg_size_aux, Evolution.reg_neg_size_aux]
      exact ⟨hb.1.trans (ENNReal.ofReal_le_ofReal hle), hb.2.trans (ENNReal.ofReal_le_ofReal hle)⟩
  have hδ : ‖D.Xt t - D.Xt s‖ ≤ kin := by
    rw [hkin]; nlinarith [norm_nonneg (D.Phi s t - ContinuousLinearMap.id ℝ R2),
        norm_nonneg (D.Rhat t s - ContinuousLinearMap.id ℝ R2)]
  have hle : ∀ j, (Cr j + Co j) ≥ 0 → ∀ X, X ≤ Cr j + Co j → 0 ≤ X →
      X * (Cp j * W * (|t - s| + kin) + β j * kin) ≤
        (Cr j + Co j) * (Cp j * W + β j) * (|t - s| + kin) := by
    intro j _ X hX hX0
    have h1 : Cp j * W * (|t - s| + kin) + β j * kin ≤ (Cp j * W + β j) * (|t - s| + kin) := by
      nlinarith [hβ0 j, hts0, hkin0]
    calc X * (Cp j * W * (|t - s| + kin) + β j * kin) ≤ X * ((Cp j * W + β j) * (|t - s| + kin)) :=
          mul_le_mul_of_nonneg_left h1 hX0
      _ ≤ (Cr j + Co j) * ((Cp j * W + β j) * (|t - s| + kin)) :=
          mul_le_mul_of_nonneg_right hX (by have := hCp0 j; have := hβ0 j; positivity)
      _ = _ := by ring
  rw [Finset.sum_mul]
  constructor
  · change Analysis.cnorm n (fun x ↦
        (∑ j ∈ Finset.range (p.M + 1),
          Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) t x) -
        ∑ j ∈ Finset.range (p.M + 1),
          Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) s x) ≤ _
    simp only [← Finset.sum_sub_distrib]
    rw [← Analysis.cnormOn_univ]
    refine Evolution.cnormOn_sum_le isOpen_univ _ (fun j x ↦
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) t x -
        Layer.Pres2.realTh D.X p.N (Raw.piece Pr p B κc D Nprev j) s x)
      (fun j _ ↦ ((Evolution.reg_realTh_pkg h.planar p.N _ (hpk j).1).1.smooth t ht).sub
        ((Evolution.reg_realTh_pkg h.planar p.N _ (hpk j).1).1.smooth s hs)) _
      (fun j _ ↦ by have := hCr0 j; have := hCo0 j; have := hCp0 j; have := hβ0 j; positivity)
        fun j _ ↦ ?_
    rw [Analysis.cnormOn_univ]
    have hb := hCr j B D τ h _ (β j) (Cp j * W * (|t - s| + kin)) kin (hβ0 j)
        (by have := hCp0 j; positivity) hkin0
      (hLb j g κc B D Nprev j).1 (hpk j).1 (fun l q u hu ↦ (hβ j B D τ hT h j le_rfl).1 l q u hu) s
        hs t ht hδ (fun l q ↦ (henv j l q).1)
    exact hb.trans (ENNReal.ofReal_le_ofReal
        (hle j (add_nonneg (hCr0 j) (hCo0 j)) (Cr j) (le_add_of_nonneg_right (hCo0 j)) (hCr0 j)))
  · change Analysis.cnorm n (fun x ↦
        (∑ j ∈ Finset.range (p.M + 1),
          Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t x) -
        ∑ j ∈ Finset.range (p.M + 1),
          Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) s x) ≤ _
    simp only [← Finset.sum_sub_distrib]
    rw [← Analysis.cnormOn_univ]
    refine Evolution.cnormOn_sum_le isOpen_univ _ (fun j x ↦
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) t x -
        Layer.Pres2.realOm D.X p.N (Raw.piece Pr p B κc D Nprev j) s x)
      (fun j _ ↦ ((Evolution.reg_realOm_pkg h.planar p.N _ (hpk j).2).1.smooth t ht).sub
        ((Evolution.reg_realOm_pkg h.planar p.N _ (hpk j).2).1.smooth s hs)) _
      (fun j _ ↦ by have := hCr0 j; have := hCo0 j; have := hCp0 j; have := hβ0 j; positivity)
        fun j _ ↦ ?_
    rw [Analysis.cnormOn_univ]
    have hb := hCo j B D τ h _ (β j) (Cp j * W * (|t - s| + kin)) kin (hβ0 j)
        (by have := hCp0 j; positivity) hkin0
      (hLb j g κc B D Nprev j).2 (hpk j).2 (fun l q u hu ↦ (hβ j B D τ hT h j le_rfl).2 l q u hu) s
        hs t ht hδ (fun l q ↦ (henv j l q).2)
    exact hb.trans (ENNReal.ofReal_le_ofReal
        (hle j (add_nonneg (hCr0 j) (hCo0 j)) (Co j) (le_add_of_nonneg_left (hCr0 j)) (hCo0 j)))

/-- The kinematic modulus `kinTmod` is nonnegative. -/
private theorem raw_tlip_s_lit3_1_aux_kinTmod_nonneg {M : ℕ} (D : Evolution.KinData M) (s t : ℝ) :
    0 ≤ kinTmod D s t := by
  unfold kinTmod; positivity

/-- The mean correction coefficient moves by at most `C (|t - s| + kinTmod)`. -/
private theorem raw_tlip_s_lit3_1_aux_corr (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (κc Nprev T R γ c r₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ →
      (∀ σ ∈ Icc B.tIn τ, ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, D.Rhat t σ =
        (D.Rhat t s).comp (D.Rhat s σ)) →
      (∀ t ∈ Icc B.tIn τ, D.Rhat t t = ContinuousLinearMap.id ℝ R2) →
      ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ,
        |Raw.corrCoeff Pr p B κc D Nprev t - Raw.corrCoeff Pr p B κc D Nprev s| ≤
            C * (|t - s| + kinTmod D s t) := by
  obtain ⟨C0, hC0, hS⟩ := raw_tlip_s_pot_6_aux_layerTmod g Pr p κc Nprev T R γ c r₀ 0
  set V : ℝ := (MeasureTheory.volume (Metric.closedBall (0 : R2) (γ * p.ell))).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨V * C0, mul_nonneg hV0 hC0, ?_⟩
  intro B D τ hT h hcoc hid s hs t ht
  obtain ⟨-, hfam, hsup⟩ := reg_layerR_pkg h Nprev
  have hK0 : 0 ≤ C0 * (|t - s| + kinTmod D s t) :=
    mul_nonneg hC0 (add_nonneg (abs_nonneg _) (raw_tlip_s_lit3_1_aux_kinTmod_nonneg D s t))
  have hpt : ∀ y, |Raw.omPieces Pr p B κc D Nprev t y - Raw.omPieces Pr p B κc D Nprev s y| ≤
      C0 * (|t - s| + kinTmod D s t) :=
    fun y ↦ Evolution.reg_corrCoeff_aux3 hK0 (hS B D τ hT h hcoc hid s hs t ht).2 y
  have hcont : Continuous (fun y ↦
      Raw.omPieces Pr p B κc D Nprev t y - Raw.omPieces Pr p B κc D Nprev s y) :=
    (Evolution.reg_corrCoeff_aux4 hfam ht).sub (Evolution.reg_corrCoeff_aux4 hfam hs)
  have hsuppd : tsupport (fun y ↦
      Raw.omPieces Pr p B κc D Nprev t y - Raw.omPieces Pr p B κc D Nprev s y) ⊆
      Metric.closedBall (0 : R2) (γ * p.ell) :=
    (reg_uLayer_aux2 _ _).trans (union_subset (hsup t ht).2 (hsup s hs).2)
  have hint : Integrable (Raw.omPieces Pr p B κc D Nprev t) ∧
      Integrable (Raw.omPieces Pr p B κc D Nprev s) :=
    ⟨(Evolution.reg_corrCoeff_aux4 hfam ht).integrable_of_hasCompactSupport
        ((isCompact_closedBall (0 : R2) _).of_isClosed_subset (isClosed_tsupport _) (hsup t ht).2),
     (Evolution.reg_corrCoeff_aux4 hfam hs).integrable_of_hasCompactSupport
        ((isCompact_closedBall (0 : R2) _).of_isClosed_subset (isClosed_tsupport _) (hsup s hs).2)⟩
  change |-(∫ y, Raw.omPieces Pr p B κc D Nprev t y) -
      -(∫ y, Raw.omPieces Pr p B κc D Nprev s y)| ≤ _
  rw [show -(∫ y, Raw.omPieces Pr p B κc D Nprev t y) - -(∫ y, Raw.omPieces Pr p B κc D Nprev s y) =
      -(∫ y, (Raw.omPieces Pr p B κc D Nprev t y - Raw.omPieces Pr p B κc D Nprev s y)) by
    rw [integral_sub hint.1 hint.2]; ring, abs_neg]
  calc |∫ y, (Raw.omPieces Pr p B κc D Nprev t y - Raw.omPieces Pr p B κc D Nprev s y)|
      ≤ V * (C0 * (|t - s| + kinTmod D s t)) :=
        Evolution.abs_integral_le_of_support _ _ _ (Evolution.reg_corrCoeff_aux1 hsuppd) hpt
    _ = V * C0 * (|t - s| + kinTmod D s t) := by ring

/-- Time Lipschitz bound of the raw ring layer: swirl and corrected vorticity move in `C^n` by at
most `Ct (|t - s| + kinTmod D s t)`. -/
private theorem raw_tlip_s_lit3_1_main (g : RingGeom) (Pr : Layer.Profiles) (κc : ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∀ (p : LayerParams) (Nprev T R γ c r₀ : ℝ) (n : ℕ), ∃ Ct : ℝ, 0 ≤ Ct ∧
      ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ →
        (∀ σ ∈ Icc B.tIn τ, ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ, D.Rhat t σ =
          (D.Rhat t s).comp (D.Rhat s σ)) →
        (∀ t ∈ Icc B.tIn τ, D.Rhat t t = ContinuousLinearMap.id ℝ R2) →
        ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ,
          Analysis.cnorm n (fun x ↦ Raw.GamLayer Pr p B κc D Nprev t x -
            Raw.GamLayer Pr p B κc D Nprev s x) ≤
              ENNReal.ofReal (Ct * (|t - s| + kinTmod D s t)) ∧
            Analysis.cnorm n (fun x ↦ Raw.omLayer Pr p χ₀ B κc D Nprev t x -
              Raw.omLayer Pr p χ₀ B κc D Nprev s x) ≤
              ENNReal.ofReal (Ct * (|t - s| + kinTmod D s t)) := by
  intro p Nprev T R γ c r₀ n
  obtain ⟨C1, hC1, hL⟩ := raw_tlip_s_pot_6_aux_layerTmod g Pr p κc Nprev T R γ c r₀ n
  obtain ⟨Cc, hCc, hcorr⟩ := raw_tlip_s_lit3_1_aux_corr g Pr p κc Nprev T R γ c r₀
  obtain ⟨K, hK, hχK⟩ := reg_omLayerR_s_lit3_1_aux2 hχ n
  have hχs : ContDiffOn ℝ ∞ χ₀ univ := hχ.smooth.contDiffOn
  refine ⟨C1 + Cc * K, by positivity, ?_⟩
  intro B D τ hT h hcoc hid s hs t ht
  set Kst : ℝ := |t - s| + kinTmod D s t with hKst
  have hKst0 : 0 ≤ Kst := add_nonneg (abs_nonneg _) (raw_tlip_s_lit3_1_aux_kinTmod_nonneg D s t)
  obtain ⟨hG, hO⟩ := hL B D τ hT h hcoc hid s hs t ht
  change Analysis.cnorm n _ ≤ ENNReal.ofReal (C1 * Kst) at hG
  change Analysis.cnorm n _ ≤ ENNReal.ofReal (C1 * Kst) at hO
  obtain ⟨-, hfam, -⟩ := reg_layerR_pkg h Nprev
  refine ⟨hG.trans (ENNReal.ofReal_le_ofReal
      (by nlinarith [mul_nonneg (mul_nonneg hCc hK) hKst0])), ?_⟩
  have heq : (fun x ↦ Raw.omLayer Pr p χ₀ B κc D Nprev t x - Raw.omLayer Pr p χ₀ B κc D Nprev s x) =
      fun x ↦ (Raw.omPieces Pr p B κc D Nprev t x - Raw.omPieces Pr p B κc D Nprev s x) +
        (Raw.corrCoeff Pr p B κc D Nprev t - Raw.corrCoeff Pr p B κc D Nprev s) * χ₀ x := by
    funext x; simp only [Raw.omLayer]; ring
  rw [heq, ← Analysis.cnormOn_univ]
  have h1 : Analysis.cnormOn univ n (fun x ↦
      Raw.omPieces Pr p B κc D Nprev t x - Raw.omPieces Pr p B κc D Nprev s x) ≤
      ENNReal.ofReal (C1 * Kst) := by rw [Analysis.cnormOn_univ]; exact hO
  have h2 := Evolution.cnormOn_const_mul_le (Raw.corrCoeff Pr p B κc D Nprev t -
      Raw.corrCoeff Pr p B κc D Nprev s) hχK
  refine (Evolution.cnormOn_add_le isOpen_univ ((hfam.smooth t ht).sub (hfam.smooth s hs))
      (contDiffOn_const.mul hχs)
    (mul_nonneg hC1 hKst0) (mul_nonneg (abs_nonneg _) hK) h1 h2).trans (ENNReal.ofReal_le_ofReal ?_)
  have := hcorr B D τ hT h hcoc hid s hs t ht
  nlinarith [mul_nonneg hCc hKst0]

/-- Time regularity of the raw ring recipe, as `raw_tlip_s_lit3_1_main`. -/
theorem raw_tlip (g : RingGeom) (Pr : Layer.Profiles) (κc : ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∀ (p : LayerParams) (Nprev T R γ c r₀ : ℝ) (n : ℕ), ∃ Ct : ℝ, 0 ≤ Ct ∧
      ∀ (B : BgR g) (D : Evolution.KinData p.M) (τ : ℝ), τ - B.tIn ≤ T →
      RegDataR Pr p κc B D τ R γ c r₀ →
        ∀ s ∈ Icc B.tIn τ, ∀ t ∈ Icc B.tIn τ,
          Analysis.cnorm n (fun x ↦ Raw.GamLayer Pr p B κc D Nprev t x -
            Raw.GamLayer Pr p B κc D Nprev s x) ≤
              ENNReal.ofReal (Ct * (|t - s| + kinTmod D s t)) ∧
            Analysis.cnorm n (fun x ↦ Raw.omLayer Pr p χ₀ B κc D Nprev t x -
              Raw.omLayer Pr p χ₀ B κc D Nprev s x) ≤
              ENNReal.ofReal (Ct * (|t - s| + kinTmod D s t)) := by
  intro p Nprev T R γ c r₀ n
  obtain ⟨Ct, hCt, hmain⟩ := raw_tlip_s_lit3_1_main g Pr κc χ₀ hχ p Nprev T R γ c r₀ n
  exact ⟨Ct, hCt, fun B D τ hT h s hs t ht ↦
    hmain B D τ hT h (fun σ hσ s' hs' t' ht' ↦ h.Rhat_cocycle t' ht' s' hs' σ hσ)
      h.Rhat_id s hs t ht⟩

/-- The ring recipe operations the tower field is built from: the raw layer swirl and corrected
vorticity, the dressing coefficients `adOf`, `bdOf`, and their causality and Lipschitz bounds. -/
@[expose] def recipeOps (g : RingGeom) (Pr : Layer.Profiles) (κc : ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) :
    RingRecipeOps g Pr κc where
  Gam := fun p B D Nprev ↦ Raw.GamLayer Pr p B κc D Nprev
  om := fun p B D Nprev ↦ Raw.omLayer Pr p χ₀ B κc D Nprev
  ad := fun _ B D ↦ Raw.adOf B D
  bd := fun _ B D ↦ Raw.bdOf B κc D
  causal := raw_causal g Pr κc χ₀
  pkg := raw_pkg g Pr κc χ₀ hχ
  size := raw_size g Pr κc χ₀ hχ
  lip := raw_lip g Pr κc χ₀ hχ
  vlip := fun p Nprev T R γ c r₀ n ↦ reg_layerR_vlip g Pr p κc Nprev T R γ c r₀ n χ₀ hχ
  tlip := raw_tlip g Pr κc χ₀ hχ

end Evolution
end Ring
end EulerBlowup
