/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.TowerData.Transport

public import EulerBlowup.StageStep.NextStage.ChainClosed.Continuity

/-!
# Steering jets and the jet error budget

`chainR_pde_layer_aux_stJ` bounds the jets of the steering velocity: for a steering cutoff `η` and
order `M` there is a constant, recorded as `steerSiteJetsConstR`, valid with the centre in the core
and `|ψ'| ≤ 1`. Along the frequency ladder the total weighted jet error is tiny,
`∑_{j ≤ k} epsJRing Cε j · sigmaFlat j ≤ 5·10⁻⁷` (`chainR_pde_layer_aux_epsJ_budget`), and in a row
context the previous frequency is below the gauge and the parked layers stay in the amplitude
window (`chainR_pde_layer_aux_nprev`, `chainR_pde_layer_aux_ampwin`). `selfRunR_of_stageRun` turns
a stage run into a self run of the next stage. The continuity of the node and jet quantities, the
closed half `chainR_closed` and row 9 are in
`EulerBlowup.StageStep.NextStage.ChainClosed.Continuity`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Rows
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ ts : ℝ)
  (m : ℕ)

/-- With the centre in the core and `|ψ'| ≤ 1`, the swirl factor satisfies `|ψ' rc| ≤ 2 r₀`. -/
private theorem chainR_pde_layer_aux_stJ_s_pot_0_aux_rc (g : RingGeom) (xc : ℝ → R2)
    (ψ : ℝ → ℝ) (t : ℝ)
    (hxc : ‖xc t‖ ≤ min (g.R₀ / 4) (g.r₀ / 2)) (hψ : |deriv ψ t| ≤ 1) :
    |deriv ψ t * g.rc xc t| ≤ 2 * g.r₀ := by
  have hrc : g.rc xc t = g.r₀ + xc t 1 := by simp [RingGeom.rc, RingGeom.rad, Ring3D.rr]
  have h1 : |xc t 1| ≤ ‖xc t‖ := by
    have h := PiLp.norm_apply_le (xc t) 1; rwa [Real.norm_eq_abs] at h
  have hr := g.r₀_pos
  have h3 : |g.rc xc t| ≤ 2 * g.r₀ := by grind
  rw [abs_mul]
  calc |deriv ψ t| * |g.rc xc t| ≤ 1 * (2 * g.r₀) := mul_le_mul hψ h3 (abs_nonneg _) zero_le_one
    _ = 2 * g.r₀ := one_mul _

/-- Near the centre the steering velocity is `ψ' rc` times `Φ (xc + y)` times the perpendicular
gradient of the steering stream function, where `Φ y = 1 / (r₀ + y 1)` near the origin. -/
private theorem chainR_pde_layer_aux_stJ_s_pot_0_aux_repr (g : RingGeom) (η : ℝ → ℝ)
    (Hs : ContDiff ℝ ∞ (ReducedSystem.steerH η g.R₀))
    (Hz : ∀ (j : Fin 2) (x : R2), g.R₀ < ‖x‖ → pd j (ReducedSystem.steerH η g.R₀) x = 0)
    (Φ : R2 → ℝ) (hΦ : ∀ y : R2, ‖y‖ ≤ 3 / 4 * g.r₀ → Φ y = (g.r₀ + y 1)⁻¹)
    (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ) (hxc : ‖xc t‖ ≤ g.r₀ / 2) (i : Fin 2) :
    (fun y ↦ ReducedSystem.vSt g η xc ψ t (xc t + y) i) =
      fun y ↦ (deriv ψ t * g.rc xc t) *
        (Φ (xc t + y) * perpGrad (ReducedSystem.steerH η g.R₀) y i) := by
  funext y
  rw [ReducedSystem.vSt_eq_smul_perpGrad g η Hs Hz Φ hΦ xc ψ t hxc (xc t + y), PiLp.smul_apply,
      smul_eq_mul, add_sub_cancel_left]
  ring

/-- The vorticity of a velocity field seen from `a` is `∂₀ v₁ - ∂₁ v₀` of the shifted field. -/
private theorem chainR_pde_layer_aux_stJ_s_pot_0_aux_vor (v : R2 → R2) (a : R2) :
    (fun y ↦ vorPhi v (a + y)) =
      ∂[0] (fun z ↦ v (a + z) 1) - ∂[1] (fun z ↦ v (a + z) 0) := by
  funext y
  have h : ∀ (k i : Fin 2), ∂[k] (fun z ↦ v (a + z) i) y = pd k (fun z ↦ v z i) (a + y) := by
    intro k i
    change fderiv ℝ (fun z ↦ v (a + z) i) y (EuclideanSpace.single k (1 : ℝ)) =
        fderiv ℝ (fun z ↦ v z i) (a + y) (e k)
    rw [fderiv_comp_add_left (f := fun w ↦ v w i) a]
    rfl
  rw [Pi.sub_apply, h, h]
  rfl

/-- The product `s Φ (a + y) Q y` of smooth compactly supported functions is smooth, compactly
supported and has `cn (M + 1) ≤ |s| 2^(M+1) cn (M + 1) Φ cn (M + 1) Q`. -/
private theorem chainR_pde_layer_aux_stJ_s_pot_0_aux_comp (M : ℕ) (s : ℝ) (a : R2) (Φ Q : R2 → ℝ)
    (hΦs : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) (hQs : ContDiff ℝ ∞ Q)
    (hQc : HasCompactSupport Q) :
    ContDiff ℝ ∞ (fun y ↦ s * (Φ (a + y) * Q y)) ∧
    HasCompactSupport (fun y ↦ s * (Φ (a + y) * Q y)) ∧
    Analysis.cnorm (M + 1) (fun y ↦ s * (Φ (a + y) * Q y)) ≠ ⊤ ∧
    Analysis.cn (M + 1) (fun y ↦ s * (Φ (a + y) * Q y)) ≤
      |s| * (2 ^ (M + 1) * Analysis.cn (M + 1) Φ * Analysis.cn (M + 1) Q) := by
  have hΦa : ContDiff ℝ ∞ (fun y ↦ Φ (a + y)) := hΦs.comp (contDiff_const.add contDiff_id)
  have hPs : ContDiff ℝ ∞ (fun y ↦ Φ (a + y) * Q y) := hΦa.mul hQs
  have hPc : HasCompactSupport (fun y ↦ Φ (a + y) * Q y) := hQc.mul_left
  have hfs : ContDiff ℝ ∞ (fun y ↦ s * (Φ (a + y) * Q y)) := contDiff_const.mul hPs
  have hfc : HasCompactSupport (fun y ↦ s * (Φ (a + y) * Q y)) := hPc.mul_left
  have hle : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ((M + 1 : ℕ) : ℕ∞) f :=
    fun hf ↦ hf.of_le (by exact_mod_cast le_top)
  obtain ⟨hΦa_fin, hΦa_le⟩ :=
    chainR_pde_layer_aux_stJ_s_for_2_aux_cn_shift a Φ (M + 1) (hle hΦs) hΦc
  have hQfin : Analysis.cnorm (M + 1) Q ≠ ⊤ := (Analysis.cnorm_lt_top (hle hQs) hQc).ne
  have hprod := Analysis.cn_mul_le (hle hΦa) (hle hQs) hΦa_fin hQfin
  refine ⟨hfs, hfc, (Analysis.cnorm_lt_top (hle hfs) hfc).ne, ?_⟩
  rw [Analysis.cn_smul]
  refine mul_le_mul_of_nonneg_left (hprod.trans ?_) (abs_nonneg _)
  have h0 : 0 ≤ Analysis.cn (M + 1) Q := Analysis.cn_nonneg _ _
  have h1 : (0 : ℝ) ≤ 2 ^ (M + 1) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΦa_le h1) h0

/-- A bound `cn (M + 1) f ≤ K` bounds the jets of order `j ≤ M` of `f` and of its partial
derivatives at the origin by `2^M K`. -/
private theorem chainR_pde_layer_aux_stJ_s_pot_0_aux_jets (M : ℕ) (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f)
    (hfin : Analysis.cnorm (M + 1) f ≠ ⊤) (K : ℝ) (hK : Analysis.cn (M + 1) f ≤ K)
    (j : ℕ) (hj : j ≤ M) :
    ‖iteratedFDeriv ℝ j f 0‖ ≤ 2 ^ M * K ∧ ∀ k : Fin 2, ‖iteratedFDeriv ℝ j (∂[k] f) 0‖ ≤
      2 ^ M * K := by
  have h2j : (2 : ℝ) ^ j ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hj
  have hjf : ContDiff ℝ (j : ℕ∞) f := hf.of_le (by exact_mod_cast le_top)
  have hfinj : Analysis.cnorm j f ≠ ⊤ := (Analysis.cnorm_lt_top hjf hc).ne
  have hcnj : Analysis.cn j f ≤ K := (Analysis.cn_mono (by omega) hfin).trans hK
  constructor
  · have hb : Analysis.cnorm j f ≤ ENNReal.ofReal (Analysis.cn j f) :=
      (ENNReal.ofReal_toReal hfinj).ge
    have h := chainR_pde_layer_aux_stJ_s_for_2_aux_bridge j f hf _ (Analysis.cn_nonneg _ _) hb 0
    calc ‖iteratedFDeriv ℝ j f 0‖ ≤ 2 ^ j * Analysis.cn j f := h
      _ ≤ 2 ^ M * K := mul_le_mul h2j hcnj (Analysis.cn_nonneg _ _) (by positivity)
  · intro k
    obtain ⟨hpds, _, hpdfin, hpdle⟩ := chainR_pde_layer_aux_stJ_s_for_2_aux_cn_pd k f j hf hc
    have hb : Analysis.cnorm j (∂[k] f) ≤ ENNReal.ofReal (Analysis.cn j (∂[k] f)) :=
      (ENNReal.ofReal_toReal hpdfin).ge
    have h := chainR_pde_layer_aux_stJ_s_for_2_aux_bridge j _ hpds _ (Analysis.cn_nonneg _ _) hb 0
    have hcn1 : Analysis.cn (j + 1) f ≤ K := (Analysis.cn_mono (by omega) hfin).trans hK
    calc ‖iteratedFDeriv ℝ j (∂[k] f) 0‖ ≤ 2 ^ j * Analysis.cn j (∂[k] f) := h
      _ ≤ 2 ^ M * K := mul_le_mul h2j (hpdle.trans hcn1) (Analysis.cn_nonneg _ _) (by positivity)

/-- Jets of the steering velocity: for a steering cutoff `η` and order `M` there is a constant `C`
such that, with the centre in the core and `|ψ'| ≤ 1`, the steering velocity and its vorticity seen
from the centre are `C^j` with jets at most `C` for every `j ≤ M`. -/
theorem chainR_pde_layer_aux_stJ (g : RingGeom) (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ), ‖xc t‖ ≤ min (g.R₀ / 4) (g.r₀ / 2) →
    |deriv ψ t| ≤ 1 →
      ∀ j ≤ M, ContDiff ℝ j (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) ∧
        (∀ i : Fin 2, ContDiff ℝ j (fun y ↦ ReducedSystem.vSt g η xc ψ t (xc t + y) i)) ∧
        ‖iteratedFDeriv ℝ j (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) 0‖ ≤ C ∧
        ∀ i : Fin 2, ‖iteratedFDeriv ℝ j (fun y ↦
          ReducedSystem.vSt g η xc ψ t (xc t + y) i) 0‖ ≤ C := by
  obtain ⟨Hs, Hc, Hz0⟩ := ReducedSystem.steerH_contDiff_compact η hη g.R₀ g.R₀_pos
  obtain ⟨hpdH, hq⟩ := ReducedSystem.pd_perpGrad_contDiff_compact
      (ReducedSystem.steerH η g.R₀) Hs Hc g.R₀ Hz0
  have Hz : ∀ (j : Fin 2) (x : R2), g.R₀ < ‖x‖ → pd j (ReducedSystem.steerH η g.R₀) x = 0 :=
    fun j ↦ (hpdH j).2.2
  obtain ⟨Φ, hΦs, hΦc, hΦ⟩ := ReducedSystem.exists_smooth_inv_rad g
  set Q : Fin 2 → R2 → ℝ := fun i x ↦ perpGrad (ReducedSystem.steerH η g.R₀) x i
  have hQs : ∀ i, ContDiff ℝ ∞ (Q i) := fun i ↦ (hq i).1
  have hQc : ∀ i, HasCompactSupport (Q i) := fun i ↦ (hq i).2.1
  set A : ℝ := Analysis.cn (M + 1) Φ
  set B : ℝ := Analysis.cn (M + 1) (Q 0) + Analysis.cn (M + 1) (Q 1) with hB
  set K : ℝ := 2 * g.r₀ * (2 ^ (M + 1) * A * B) with hK
  have hA0 : 0 ≤ A := Analysis.cn_nonneg _ _
  have hB0 : 0 ≤ Analysis.cn (M + 1) (Q 0) := Analysis.cn_nonneg _ _
  have hB1 : 0 ≤ Analysis.cn (M + 1) (Q 1) := Analysis.cn_nonneg _ _
  have hBi : ∀ i : Fin 2, Analysis.cn (M + 1) (Q i) ≤ B := by
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [hB]; linarith
    · rw [hB]; linarith
  have hr := g.r₀_pos
  have hK0 : 0 ≤ K := by positivity
  refine ⟨2 ^ M * (2 * K), by positivity, fun xc ψ t hxc hψ j hj ↦ ?_⟩
  have hxc2 : ‖xc t‖ ≤ g.r₀ / 2 := hxc.trans (min_le_right _ _)
  set s : ℝ := deriv ψ t * g.rc xc t
  have hs2 : |s| ≤ 2 * g.r₀ := chainR_pde_layer_aux_stJ_s_pot_0_aux_rc g xc ψ t hxc hψ
  have hrepr : ∀ i : Fin 2, (fun y ↦ ReducedSystem.vSt g η xc ψ t (xc t + y) i) = fun y ↦
      s * (Φ (xc t + y) * Q i y) :=
    fun i ↦ chainR_pde_layer_aux_stJ_s_pot_0_aux_repr g η Hs Hz Φ hΦ xc ψ t hxc2 i
  have hcomp := fun i : Fin 2 ↦
      chainR_pde_layer_aux_stJ_s_pot_0_aux_comp M s (xc t) Φ (Q i) hΦs hΦc (hQs i) (hQc i)
  have hcnK : ∀ i : Fin 2, Analysis.cn (M + 1) (fun y ↦ s * (Φ (xc t + y) * Q i y)) ≤ K := by
    intro i
    have h22 : (0 : ℝ) ≤ 2 ^ (M + 1) := by positivity
    have hstep : |s| * (2 ^ (M + 1) * Analysis.cn (M + 1) Φ * Analysis.cn (M + 1) (Q i)) ≤
        (2 * g.r₀) * (2 ^ (M + 1) * A * B) :=
      mul_le_mul hs2 (mul_le_mul_of_nonneg_left (hBi i) (mul_nonneg h22 hA0))
        (mul_nonneg (mul_nonneg h22 (Analysis.cn_nonneg _ _)) (Analysis.cn_nonneg _ _))
          (by positivity)
    exact ((hcomp i).2.2.2.trans hstep).trans (le_of_eq hK.symm)
  have hjets := fun i : Fin 2 ↦
      chainR_pde_layer_aux_stJ_s_pot_0_aux_jets M _ (hcomp i).1 (hcomp i).2.1 (hcomp i).2.2.1
      K (hcnK i) j hj
  have hKC : 2 ^ M * K ≤ 2 ^ M * (2 * K) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
  have hvor := chainR_pde_layer_aux_stJ_s_pot_0_aux_vor (ReducedSystem.vSt g η xc ψ t) (xc t)
  rw [hrepr 1, hrepr 0] at hvor
  obtain ⟨hp0s, _, -, -⟩ :=
    chainR_pde_layer_aux_stJ_s_for_2_aux_cn_pd 0 _ j (hcomp 1).1 (hcomp 1).2.1
  obtain ⟨hp1s, _, -, -⟩ :=
    chainR_pde_layer_aux_stJ_s_for_2_aux_cn_pd 1 _ j (hcomp 0).1 (hcomp 0).2.1
  have hvs : ContDiff ℝ ∞ (fun y ↦ vorPhi (ReducedSystem.vSt g η xc ψ t) (xc t + y)) := by
    rw [hvor]; exact hp0s.sub hp1s
  refine ⟨hvs.of_le (by exact_mod_cast le_top), fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [hrepr i]; exact (hcomp i).1.of_le (by exact_mod_cast le_top)
  · rw [hvor]
    have hj' : (j : ℕ∞) ≤ (⊤ : ℕ∞) := le_top
    rw [iteratedFDeriv_sub_apply (hp0s.of_le (by exact_mod_cast hj')).contDiffAt
        (hp1s.of_le (by exact_mod_cast hj')).contDiffAt]
    calc ‖iteratedFDeriv ℝ j (∂[0] (fun y ↦ s * (Φ (xc t + y) * Q 1 y))) 0 -
            iteratedFDeriv ℝ j (∂[1] (fun y ↦ s * (Φ (xc t + y) * Q 0 y))) 0‖
        ≤ ‖iteratedFDeriv ℝ j (∂[0] (fun y ↦ s * (Φ (xc t + y) * Q 1 y))) 0‖ +
            ‖iteratedFDeriv ℝ j (∂[1] (fun y ↦ s * (Φ (xc t + y) * Q 0 y))) 0‖ := norm_sub_le _ _
      _ ≤ 2 ^ M * K + 2 ^ M * K := add_le_add ((hjets 1).2 0) ((hjets 0).2 1)
      _ = 2 ^ M * (2 * K) := by ring
  · rw [hrepr i]; exact ((hjets i).1).trans hKC

open Classical in
/-- The jet constant of the steering velocity chosen by `chainR_pde_layer_aux_stJ`, and 0 if `η` is
not a steering cutoff. -/
@[expose] noncomputable def steerSiteJetsConstR (g : RingGeom) (η : ℝ → ℝ) (M : ℕ) : ℝ :=
  if h : ReducedSystem.SteerCutoff η then Classical.choose (chainR_pde_layer_aux_stJ g η h M) else 0

/-- Absorbs the jet error: `σ ≤ 6 N ^ (β/2) log N ^ Cr` gives
`2 N ^ (-3β/2) log N ^ Ce · σ ≤ 1.2·10⁻⁵ N ^ (-β/2)`. -/
private theorem chainR_pde_layer_aux_epsAbsorb (N β Ce Cr σ : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hN : Real.exp 1 ≤ N)
    (habs : N ^ (-(β / 2)) * (Real.log N ^ Ce) ^ 3 * (Real.log N / β) ^ 2 ≤ 1e-6)
    (hCr0 : 0 ≤ Cr) (hCrCe : Cr ≤ Ce)
    (hσ : σ ≤ 6 * N ^ (β / 2) * Real.log N ^ Cr) :
    2 * (N ^ (-(3 * β / 2)) * Real.log N ^ Ce) * σ ≤ 1.2e-5 * N ^ (-(β / 2)) := by
  have hN0 : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ Real.log N := by rw [Real.le_log_iff_exp_le hN0]; exact hN
  have hCe0 : 0 ≤ Ce := hCr0.trans hCrCe
  have hG1 : 1 ≤ Real.log N ^ Ce := Real.one_le_rpow hL1 hCe0
  have hG0 : 0 ≤ Real.log N ^ Ce := zero_le_one.trans hG1
  have hGr : Real.log N ^ Cr ≤ Real.log N ^ Ce := Real.rpow_le_rpow_of_exponent_le hL1 hCrCe
  have hq : 1 ≤ (Real.log N / β) ^ 2 := by
    have : 1 ≤ Real.log N / β := by rw [le_div_iff₀ hβ]; linarith
    exact one_le_pow₀ this
  have hA0 : 0 ≤ N ^ (-(β / 2)) := Real.rpow_nonneg hN0.le _
  have hB0 : 0 ≤ N ^ (-(3 * β / 2)) := Real.rpow_nonneg hN0.le _
  have hC0 : 0 ≤ N ^ (β / 2) := Real.rpow_nonneg hN0.le _
  have h3 : N ^ (-(β / 2)) * (Real.log N ^ Ce) ^ 3 ≤ 1e-6 := by nlinarith
  have hG23 : (Real.log N ^ Ce) ^ 2 ≤ (Real.log N ^ Ce) ^ 3 := by nlinarith
  have he1 : N ^ (-(3 * β / 2)) * N ^ (β / 2) = N ^ (-(β / 2)) * N ^ (-(β / 2)) := by cas
  calc 2 * (N ^ (-(3 * β / 2)) * Real.log N ^ Ce) * σ
      ≤ 2 * (N ^ (-(3 * β / 2)) * Real.log N ^ Ce) * (6 * N ^ (β / 2) * Real.log N ^ Cr) :=
        mul_le_mul_of_nonneg_left hσ (mul_nonneg (by norm_num) (mul_nonneg hB0 hG0))
    _ = 12 * (N ^ (-(3 * β / 2)) * N ^ (β / 2)) * (Real.log N ^ Ce * Real.log N ^ Cr) := by ring
    _ ≤ 12 * (N ^ (-(3 * β / 2)) * N ^ (β / 2)) * (Real.log N ^ Ce * Real.log N ^ Ce) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGr hG0)
          (mul_nonneg (by norm_num) (mul_nonneg hB0 hC0))
    _ = 12 * N ^ (-(β / 2)) * (N ^ (-(β / 2)) * (Real.log N ^ Ce) ^ 2) := by rw [he1]; ring
    _ ≤ 12 * N ^ (-(β / 2)) * (N ^ (-(β / 2)) * (Real.log N ^ Ce) ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG23 hA0)
          (mul_nonneg (by norm_num) hA0)
    _ ≤ 12 * N ^ (-(β / 2)) * 1e-6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) hA0)
    _ = 1.2e-5 * N ^ (-(β / 2)) := by ring

/-- The geometric sum `∑_{i < k} 4^(-i) = 4/3 (1 - 4^(-k))`. -/
private theorem chainR_pde_layer_aux_epsGeom_aux (k : ℕ) : ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i =
    4 / 3 * (1 - (1 / 4 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Along the frequency ladder the sum `∑_{i < k} N (i + 1) ^ (-β/2)` is at most `10⁻¹⁰`. -/
private theorem chainR_pde_layer_aux_epsGeomSum (N β : ℕ → ℝ) (k : ℕ)
    (hN : ∀ j, 1 ≤ j → j ≤ k → Real.exp 1 ≤ N j)
    (hβ : ∀ j, 1 ≤ j → j ≤ k → 0 < β j ∧ β j ≤ 1 / 80)
    (habs : ∀ j, 1 ≤ j → j ≤ k → N j ^ (-(β j / 2)) * (Real.log (N j) / β j) ^ 2 ≤ 1e-6)
    (hgrow : ∀ j, 1 ≤ j → j + 1 ≤ k → N j ^ 2 ≤ N (j + 1))
    (h4 : 1 ≤ k → 4 ≤ Real.log (N 1)) :
    ∑ i ∈ Finset.range k, N (i + 1) ^ (-(β (i + 1) / 2)) ≤ 1e-10 := by
  have hlog : ∀ i, i + 1 ≤ k → 4 * (2 : ℝ) ^ i ≤ Real.log (N (i + 1)) := by
    intro i
    induction i with
    | zero => intro hk; simpa using h4 (by omega)
    | succ n ih =>
      intro hk
      have hNn : 0 < N (n + 1) := (Real.exp_pos 1).trans_le (hN (n + 1) (by omega) (by omega))
      have h2 : 2 * Real.log (N (n + 1)) ≤ Real.log (N (n + 1 + 1)) := by
        have h := Real.log_le_log (pow_pos hNn 2) (hgrow (n + 1) (by omega) (by omega))
        rw [Real.log_pow] at h; push_cast at h; linarith
      have ih' := ih (by omega)
      rw [pow_succ]; linarith
  have hterm : ∀ i ∈ Finset.range k, N (i + 1) ^ (-(β (i + 1) / 2)) ≤
      (1e-6 / 102400) * (1 / 4 : ℝ) ^ i := by
    intro i him
    rw [Finset.mem_range] at him
    obtain ⟨hβ0, hβ80⟩ := hβ (i + 1) (by omega) (by omega)
    have hL := hlog i (by omega)
    have h2pos : 0 < (2 : ℝ) ^ i := by positivity
    have hLpos : 0 < Real.log (N (i + 1)) := by linarith
    have hq0 : 0 < (Real.log (N (i + 1)) / β (i + 1)) ^ 2 := by positivity
    have ht : N (i + 1) ^ (-(β (i + 1) / 2)) ≤ 1e-6 / (Real.log (N (i + 1)) / β (i + 1)) ^ 2 := by
      rw [le_div_iff₀ hq0]; exact habs (i + 1) (by omega) (by omega)
    have hinvβ : (80 : ℝ) ≤ 1 / β (i + 1) := by rw [le_div_iff₀ hβ0]; linarith
    have hsq4 : ((2 : ℝ) ^ i) ^ 2 = 4 ^ i := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hratio : 320 * (2 : ℝ) ^ i ≤ Real.log (N (i + 1)) / β (i + 1) := by
      rw [div_eq_mul_one_div]
      calc 320 * (2 : ℝ) ^ i = (4 * 2 ^ i) * 80 := by ring
        _ ≤ Real.log (N (i + 1)) * (1 / β (i + 1)) := mul_le_mul hL hinvβ (by norm_num) hLpos.le
    have hq : 102400 * (4 : ℝ) ^ i ≤ (Real.log (N (i + 1)) / β (i + 1)) ^ 2 := by nlinarith
    calc N (i + 1) ^ (-(β (i + 1) / 2)) ≤ 1e-6 / (Real.log (N (i + 1)) / β (i + 1)) ^ 2 := ht
      _ ≤ 1e-6 / (102400 * 4 ^ i) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hq
      _ = (1e-6 / 102400) * (1 / 4 : ℝ) ^ i := by rw [one_div_pow]; field_simp
  calc ∑ i ∈ Finset.range k, N (i + 1) ^ (-(β (i + 1) / 2))
      ≤ ∑ i ∈ Finset.range k, (1e-6 / 102400) * (1 / 4 : ℝ) ^ i := Finset.sum_le_sum hterm
    _ = (1e-6 / 102400) * (4 / 3 * (1 - (1 / 4 : ℝ) ^ k)) := by
      rw [← Finset.mul_sum, chainR_pde_layer_aux_epsGeom_aux]
    _ ≤ (1e-6 / 102400) * (4 / 3 * 1) := by
        have : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
        nlinarith
    _ ≤ 1e-10 := by norm_num

/-- The total weighted jet error is tiny: `∑_{j ≤ k} epsJRing Cε j · sigmaFlat j ≤ 5·10⁻⁷`. -/
private theorem chainR_pde_layer_aux_epsJ_budget {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (Cr Cε : ℝ → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hN : ∀ j, 1 ≤ j → j ≤ k → Real.exp 1 ≤ T'.pl.N j ∧
      T'.pl.N j ^ (-((T'.pl.P j).β / 2)) * (Real.log (T'.pl.N j) ^ Cε (T'.pl.P j).β) ^ 3 *
        (Real.log (T'.pl.N j) / (T'.pl.P j).β) ^ 2 ≤ 1e-6)
    (hCr : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Cr β ∧ Cr β ≤ Cε β)
    (hgrow : ∀ j, 1 ≤ j → j + 1 ≤ k → T'.pl.N j ^ 2 ≤ T'.pl.N (j + 1))
    (h4 : 4 ≤ Real.log (T'.pl.N 1))
    (hσ6 : ∀ j, 1 ≤ j → j ≤ k → T'.pl.sigmaFlat j ≤
      6 * T'.pl.N j ^ ((T'.pl.P j).β / 2) * T'.gaugeL Cr j)
    (hσb : T'.pl.sigmaFlat 0 ≤ Real.log (T'.pl.N 1)) (hCr1 : 1 ≤ Cr (T'.pl.P 1).β) :
    ∑ j ∈ Finset.range (k + 1), T'.epsJRing Cε j * T'.pl.sigmaFlat j ≤ 5e-7 := by
  have hβ : ∀ j, 0 < (T'.pl.P j).β ∧ (T'.pl.P j).β ≤ 1 / 80 :=
    fun j ↦ ⟨(T'.pl.P j).β_pos, (T'.pl.P j).β_le⟩
  have hσ0 : ∀ j, 0 ≤ T'.pl.sigmaFlat j := fun j ↦ by
    unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  have hNj : ∀ j, 1 ≤ j → T'.pl.N j = (T'.pl.P j).N := fun j hj ↦ by
    simp [Tower.TowerData.N, show j ≠ 0 by omega]
  have hG : ∀ (X : ℝ → ℝ) (j : ℕ), 1 ≤ j → T'.gaugeL X j = Real.log (T'.pl.N j) ^ X (T'.pl.P j).β :=
    fun X j hj ↦ by
    simp only [EulerBlowup.Ring.Tower.TowerData.gaugeL,
        BoussinesqBlowup.Layer.LayerParams.gauge, hNj j hj]
  have hlayer : ∀ j, 1 ≤ j → j ≤ k → T'.epsJRing Cε j * T'.pl.sigmaFlat j ≤
      6e-6 * T'.pl.N j ^ (-((T'.pl.P j).β / 2)) := by
    intro j hj hjk
    obtain ⟨hNe, habs⟩ := hN j hj hjk
    obtain ⟨hc0, hce⟩ := hCr _ (hβ j).1 (hβ j).2
    have hA := chainR_pde_layer_aux_epsAbsorb (T'.pl.N j) (T'.pl.P j).β (Cε (T'.pl.P j).β)
        (Cr (T'.pl.P j).β) (T'.pl.sigmaFlat j)
      (hβ j).1 (by linarith [(hβ j).2]) hNe habs hc0 hce (by rw [← hG Cr j hj]; exact hσ6 j hj hjk)
    have hε : T'.epsJRing Cε j = T'.pl.N j ^ (-(3 * (T'.pl.P j).β / 2)) * Real.log (T'.pl.N j) ^
        Cε (T'.pl.P j).β := by
      rw [← hG Cε j hj]; simp only [EulerBlowup.Ring.Tower.TowerData.epsJRing, show j ≠
          0 by omega, ite_false]
    rw [hε]; linarith
  have hbase : T'.epsJRing Cε 0 * T'.pl.sigmaFlat 0 ≤
      6e-6 * T'.pl.N 1 ^ (-((T'.pl.P 1).β / 2)) := by
    obtain ⟨hNe, habs⟩ := hN 1 le_rfl hk
    obtain ⟨hc0, hce⟩ := hCr _ (hβ 1).1 (hβ 1).2
    have hN1 : 1 ≤ T'.pl.N 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have hσbase : T'.pl.sigmaFlat 0 ≤ 6 * T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1 := by
      have hL1 : 1 ≤ Real.log (T'.pl.N 1) := by linarith
      have hLG : Real.log (T'.pl.N 1) ≤ T'.gaugeL Cr 1 := by
        rw [hG Cr 1 le_rfl]
        calc Real.log (T'.pl.N 1) = Real.log (T'.pl.N 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ Real.log (T'.pl.N 1) ^ Cr (T'.pl.P 1).β := Real.rpow_le_rpow_of_exponent_le hL1 hCr1
      have hNb : 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) :=
        Real.one_le_rpow hN1 (by linarith [(hβ 1).1])
      calc T'.pl.sigmaFlat 0 ≤ T'.gaugeL Cr 1 := hσb.trans hLG
        _ = 1 * 1 * T'.gaugeL Cr 1 := by ring
        _ ≤ 6 * T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1 := by nlinarith
    have hA := chainR_pde_layer_aux_epsAbsorb (T'.pl.N 1) (T'.pl.P 1).β (Cε (T'.pl.P 1).β)
        (Cr (T'.pl.P 1).β) (T'.pl.sigmaFlat 0)
      (hβ 1).1 (by linarith [(hβ 1).2]) hNe habs hc0 hce (by rw [← hG Cr 1 le_rfl]; exact hσbase)
    have hG0 : 0 ≤ Real.log (T'.pl.N 1) ^ Cε (T'.pl.P 1).β :=
      Real.rpow_nonneg (Real.log_nonneg hN1) _
    have hexp : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) ≤ T'.pl.N 1 ^ (-(3 * (T'.pl.P 1).β / 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      simp only [EulerBlowup.Ring.Tower.TowerData.betaL]; linarith [(hβ 1).2]
    have hε0 : T'.epsJRing Cε 0 ≤ T'.pl.N 1 ^ (-(3 * (T'.pl.P 1).β / 2)) * Real.log (T'.pl.N 1) ^
        Cε (T'.pl.P 1).β := by
      have : T'.epsJRing Cε 0 = T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * Real.log (T'.pl.N 1) ^
          Cε (T'.pl.P 1).β := by
        rfl
      rw [this]; exact mul_le_mul_of_nonneg_right hexp hG0
    have := mul_le_mul_of_nonneg_right hε0 (hσ0 0)
    linarith
  have hS := chainR_pde_layer_aux_epsGeomSum (fun j ↦ T'.pl.N j) (fun j ↦ (T'.pl.P j).β) k
    (fun j hj hjk ↦ (hN j hj hjk).1) (fun j _ _ ↦ hβ j)
    (fun j hj hjk ↦ by
      obtain ⟨hNe, habs⟩ := hN j hj hjk
      have hN0 : 0 < T'.pl.N j := (Real.exp_pos 1).trans_le hNe
      have hL1 : 1 ≤ Real.log (T'.pl.N j) := by rw [Real.le_log_iff_exp_le hN0]; exact hNe
      obtain ⟨hc0, hce⟩ := hCr _ (hβ j).1 (hβ j).2
      have hG1 : 1 ≤ (Real.log (T'.pl.N j) ^ Cε (T'.pl.P j).β) ^ 3 :=
        one_le_pow₀ (Real.one_le_rpow hL1 (hc0.trans hce))
      have h0 : 0 ≤ T'.pl.N j ^ (-((T'.pl.P j).β / 2)) *
          (Real.log (T'.pl.N j) / (T'.pl.P j).β) ^ 2 :=
        mul_nonneg (Real.rpow_nonneg hN0.le _) (sq_nonneg _)
      calc T'.pl.N j ^ (-((T'.pl.P j).β / 2)) * (Real.log (T'.pl.N j) / (T'.pl.P j).β) ^ 2
          ≤ T'.pl.N j ^ (-((T'.pl.P j).β / 2)) * (Real.log (T'.pl.N j) / (T'.pl.P j).β) ^ 2 *
            (Real.log (T'.pl.N j) ^ Cε (T'.pl.P j).β) ^ 3 :=
            le_mul_of_one_le_right h0 hG1
        _ = T'.pl.N j ^ (-((T'.pl.P j).β / 2)) * (Real.log (T'.pl.N j) ^ Cε (T'.pl.P j).β) ^ 3 *
            (Real.log (T'.pl.N j) / (T'.pl.P j).β) ^ 2 := by ring
        _ ≤ 1e-6 := habs)
    hgrow (fun _ ↦ h4)
  have hfirst : T'.pl.N 1 ^ (-((T'.pl.P 1).β / 2)) ≤ ∑ i ∈ Finset.range k,
      T'.pl.N (i + 1) ^ (-((T'.pl.P (i + 1)).β / 2)) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have : 0 ≤ ∑ i ∈ Finset.range k', T'.pl.N (i + 1 + 1) ^ (-((T'.pl.P (i + 1 + 1)).β / 2)) :=
      Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg
        ((Real.exp_pos 1).trans_le
          (hN (i + 1 + 1) (by omega) (by rw [Finset.mem_range] at hi; omega)).1).le _
    linarith
  rw [Finset.sum_range_succ']
  have hsum : ∑ i ∈ Finset.range k, T'.epsJRing Cε (i + 1) * T'.pl.sigmaFlat (i + 1)
      ≤ ∑ i ∈ Finset.range k, 6e-6 * T'.pl.N (i + 1) ^ (-((T'.pl.P (i + 1)).β / 2)) :=
    Finset.sum_le_sum fun i hi ↦ hlayer (i + 1) (by omega) (by rw [Finset.mem_range] at hi; omega)
  rw [← Finset.mul_sum] at hsum
  nlinarith [hsum, hbase, hS, hfirst]

/-- The jet error budget `≤ 5·10⁻⁷` for a run that agrees with the tower up to `k`. -/
private theorem chainR_pde_layer_aux_epsJ_prefix
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (T' : TowerData g κc Pr) (hag : T.pl.AgreesUpTo T'.pl k) (h4 : 4 ≤ Real.log (T'.pl.N 1)) :
    ∑ j ∈ Finset.range (k + 1), T'.epsJRing Cε j * T'.pl.sigmaFlat j ≤ 5e-7 := by
  have hk : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hag hSR.t_mono
  have hP : ∀ i, i ≤ k → T'.pl.P i = T.pl.P i := fun i hi ↦ (hsc i hi).2.2.1
  have hN : ∀ i, i ≤ k → T'.pl.N i = T.pl.N i := fun i hi ↦ (hsc i hi).2.2.2.1
  have hG : ∀ (X : ℝ → ℝ) (i : ℕ), i ≤ k → T'.gaugeL X i = T.gaugeL X i := fun X i hi ↦ by
    simp only [EulerBlowup.Ring.Tower.TowerData.gaugeL, hP i hi]
  have hε : ∀ j, j ≤ k → T'.epsJRing Cε j = T.epsJRing Cε j := fun j hj ↦ by
    simp only [EulerBlowup.Ring.Tower.TowerData.epsJRing, EulerBlowup.Ring.Tower.TowerData.betaL,
        hP 1 hk, hN 1 hk, hP j hj, hN j hj,
      hG Cε 1 hk, hG Cε j hj]
  have htt : ∀ a c, a ≤ c → c ≤ k → T.pl.t a ≤ T.pl.t c := fun a c hac hck ↦
    (hSR.t_mono.le_iff_le (by simpa using hac.trans hck) (by simpa using hck)).2 hac
  have hB := chainR_pde_layer_aux_epsJ_budget T Cn Cε k hk
    (fun j hj hjk ↦ by
      have hβp := (T.pl.P j).β_pos
      have hβl := (T.pl.P j).β_le
      have h := Tower.nthrAbs_spec (T.pl.P j).β (Cε (T.pl.P j).β) (T.pl.N j)
          ((hD.nabs _ hβp).trans (hD.thr j hj hjk)) hβp hβl
      exact ⟨h.1, h.2.1⟩)
    (fun β hβ0 hβ1 ↦ ⟨by
        have h1 := hD.cg β hβ0 hβ1
        have h2 := hD.cn β
        have : 0 < 8 / β := div_pos (by norm_num) hβ0
        linarith, hD.ceps β⟩)
    (fun j hj hjk ↦ by
      have h2 := (hSR.S7_gauge j hj hjk).2.2.2
      have hNj : 0 < T.pl.N j := by
        unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
      have hNj1 : 0 < T.pl.N (j + 1) := by
        unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
      have e1 : T.pl.N j ^ 2 = Real.exp (2 * Real.log (T.pl.N j)) := by
        rw [← Real.log_rpow hNj, Real.exp_log (Real.rpow_pos_of_pos hNj _)]; norm_cast
      rw [e1, ← Real.exp_log hNj1]
      exact Real.exp_le_exp.2 h2)
    (by rw [← hN 1 hk]; exact h4)
    (fun j hj hjk ↦ by
      have htIn : T.pl.tIn j ≤ T.pl.t j := htt (j - 1) j (by omega) hjk
      have h := sigmaFlat_le_of_sizes K hK χ₀ hχ T Cn j (T.pl.t k) hj htIn (htt j k hjk le_rfl)
        (hD.state.2.recipes j hj hjk).2.1 (hD.state.2.recipes j hj hjk).1
      rw [mul_assoc]; exact h)
    (by
      have hA0 : T.pl.Aflat 0 = T.pl.base.A0 :=
        TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T.pl
      unfold Tower.TowerData.sigmaFlat; rw [hA0]; exact hD.basesmall.2.2.1)
    (by
      have h1 := hD.cg _ (T.pl.P 1).β_pos (T.pl.P 1).β_le
      have h2 := hD.cn (T.pl.P 1).β
      have : 0 < 8 / (T.pl.P 1).β := div_pos (by norm_num) (T.pl.P 1).β_pos
      linarith)
  calc ∑ j ∈ Finset.range (k + 1), T'.epsJRing Cε j * T'.pl.sigmaFlat j
      = ∑ j ∈ Finset.range (k + 1), T.epsJRing Cε j * T.pl.sigmaFlat j :=
        Finset.sum_congr rfl fun j hj ↦ by grind
    _ ≤ 5e-7 := hB

/-- The jet error budget `≤ 5·10⁻⁷` in a row context. -/
theorem chainR_pde_layer_aux_epsJ_ofCtx (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar
    Cr Cd Cn Cε En EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m) :
    ∑ j ∈ Finset.range (k + 1), T'.epsJRing Cε j * T'.pl.sigmaFlat j ≤ 5e-7 := by
  exact chainR_pde_layer_aux_epsJ_prefix K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      h.hyps T' h.run.1.pl (h.logN4 1 le_rfl (by have := h.hyps.hk; omega))

/-- For `N ≥ e`, `0 < β ≤ 1/80` and the absorption bound, `log N ≥ 1 / (2β)`. -/
private theorem chainR_pde_layer_aux_nprev_aux (N β C : ℝ) (hN : Real.exp 1 ≤ N) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 80) (hC : 0 ≤ C)
    (habs : N ^ (-(β / 2)) * Real.log N ^ C * (Real.log N / β) ^ 2 ≤ 1e-6) :
      1 / (2 * β) ≤ Real.log N := by
  have hN0 : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ Real.log N := by rw [Real.le_log_iff_exp_le hN0]; exact hN
  by_contra hlt
  push Not at hlt
  have hβL : β * Real.log N < 1 / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * β)).1 hlt
    linarith
  have hG1 : 1 ≤ Real.log N ^ C := Real.one_le_rpow hL1 hC
  have hq : (6400 : ℝ) ≤ (Real.log N / β) ^ 2 := by
    have h80 : 80 ≤ Real.log N / β := by rw [le_div_iff₀ hβ0]; nlinarith
    nlinarith
  have hE : 3 / 4 ≤ N ^ (-(β / 2)) := by
    rw [Real.rpow_def_of_pos hN0]
    have h := Real.add_one_le_exp (Real.log N * (-(β / 2)))
    nlinarith
  have h1 : 3 / 4 * 1 * 6400 ≤ N ^ (-(β / 2)) * Real.log N ^ C * (Real.log N / β) ^ 2 :=
    mul_le_mul (mul_le_mul hE hG1 zero_le_one (Real.rpow_nonneg hN0.le _)) hq (by norm_num)
      (mul_nonneg (Real.rpow_nonneg hN0.le _) (zero_le_one.trans hG1))
  linarith

/-- In a row context the previous frequency is below the gauge: `N (m - 1) ≤ gauge (Cr β)`. -/
theorem chainR_pde_layer_aux_nprev (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd
    Cn Cε En EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m) : T'.pl.N (m - 1) ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) := by
  have hD := h.hyps
  have hag : T.pl.AgreesUpTo T'.pl k := h.run.1.pl
  have hmk : m ≤ k := h.hm
  have hPm : T'.pl.P m = T.pl.P m := (hag.params m hmk).1
  have hNp' : T'.pl.N (m - 1) = T.pl.N (m - 1) := by
    by_cases h0 : m - 1 = 0
    · simp only [Tower.TowerData.N, h0, ite_true, hag.base]
    · have hP : T'.pl.P (m - 1) = T.pl.P (m - 1) := (hag.params (m - 1) (by omega)).1
      simp only [Tower.TowerData.N, h0, ite_false, hP]
  rw [hPm, hNp']
  have hβ0 : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hβ1 : (T.pl.P m).β ≤ 1 / 80 := (T.pl.P m).β_le
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N, show m ≠ 0 by omega]
  have hL4 : 4 ≤ Real.log (T.pl.P m).N := by
    have h4 := h.logN4 m hm1 (by omega)
    have hNm' : T'.pl.N m = T.pl.N m := by simp only [Tower.TowerData.N, hPm, hag.base]
    rwa [hNm', hNm] at h4
  have hL1 : 1 ≤ Real.log (T.pl.P m).N := by linarith
  have hL0 : 0 ≤ Real.log (T.pl.P m).N := by linarith
  have hCr : 8 / (T.pl.P m).β + 4 ≤ Cr (T.pl.P m).β := hD.cg _ hβ0 hβ1
  have h8 : 0 < 8 / (T.pl.P m).β := div_pos (by norm_num) hβ0
  unfold Layer.LayerParams.gauge
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm : m = 1 := by omega
    subst hm
    have hN0 : T.pl.N (1 - 1) = T.pl.base.N0 := by simp [Tower.TowerData.N]
    rw [hN0]
    have hb := hD.basesmall.1
    rw [hNm] at hb
    calc T.pl.base.N0 ≤ Real.log (T.pl.P 1).N := hb
      _ = Real.log (T.pl.P 1).N ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log (T.pl.P 1).N ^ Cr (T.pl.P 1).β :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn1 : 1 ≤ n := by omega
    rw [Nat.add_sub_cancel]
    have hS7 := (hD.state.1.S7_gauge n hn1 (by omega)).2.1
    rw [hNm] at hS7
    have hthr : Tower.NthrAbs (T.pl.P (n + 1)).β (Cε (T.pl.P (n + 1)).β) ≤ (T.pl.P (n + 1)).N := by
      rw [← hNm]; exact (hD.nabs _ hβ0).trans (hD.thr (n + 1) hm1 hmk)
    have hA := Tower.nthrAbs_spec _ _ _ hthr hβ0 hβ1
    have hCε : 0 ≤ Cε (T.pl.P (n + 1)).β := by
      linarith [hD.cn (T.pl.P (n + 1)).β, hD.ceps (T.pl.P (n + 1)).β]
    have h2β := chainR_pde_layer_aux_nprev_aux _ _ _ hA.1 hβ0 hβ1 hCε hA.2.2
    obtain ⟨hβn0, -, e, he⟩ := hD.state.1.beta_dyadic n (n + 1) hn1 (Nat.le_succ n) hmk
    have hββ : (T.pl.P (n + 1)).β ≤ (T.pl.P n).β := by
      rw [he]; exact le_mul_of_one_le_left hβ0.le (one_le_pow₀ (by norm_num))
    have hexp : 2 * (4 / (T.pl.P n).β) ≤ Cr (T.pl.P (n + 1)).β := by
      have h1 : 4 / (T.pl.P n).β ≤ 4 / (T.pl.P (n + 1)).β :=
        div_le_div_of_nonneg_left (by norm_num) hβ0 hββ
      have h2 : 8 / (T.pl.P (n + 1)).β = 2 * (4 / (T.pl.P (n + 1)).β) := by ring
      linarith
    have he0 : 0 ≤ 4 / (T.pl.P n).β := div_nonneg (by norm_num) hβn0.le
    set L := Real.log (T.pl.P (n + 1)).N
    have hbase : L / (2 * (T.pl.P (n + 1)).β) ≤ L * L := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h2β hL0
    have hb0 : 0 ≤ L / (2 * (T.pl.P (n + 1)).β) := div_nonneg hL0 (by positivity)
    calc T.pl.N n ≤ (L / (2 * (T.pl.P (n + 1)).β)) ^ (4 / (T.pl.P n).β) := hS7
      _ ≤ (L * L) ^ (4 / (T.pl.P n).β) := Real.rpow_le_rpow hb0 hbase he0
      _ = L ^ (2 * (4 / (T.pl.P n).β)) := by
        rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
      _ ≤ L ^ Cr (T.pl.P (n + 1)).β := Real.rpow_le_rpow_of_exponent_le hL1 hexp

/-- In a row context the parked layers keep `growth · thetaSeed ≤ 32 thetaPark` on the step. -/
theorem chainR_pde_layer_aux_ampwin (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr
    Cd Cn Cε En EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m)
    (hm1 : 1 ≤ m) : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth m u * (T'.pl.P m).thetaSeed ≤
      32 * (T'.pl.P m).thetaPark := by
  intro u hu
  have hmk : m ≤ k := h.hm
  obtain ⟨hg0, -, hr⟩ := pdeR_row4_interval_form_s_asm_2_aux_growthRatio K hK χ₀ hχ η NStar Cr Cd Cn
      Cε En EnFloor NEn NCd Nrow Kc b T T' k βnext Λnext aPrevNext c t₁ ts m h hm1 u hu
  have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k
      h.run.1 h.hyps.state
  obtain ⟨tv, -, -, -, -, -, -, -, h31⟩ := hS'.2.birth m hm1 hmk
  have hgu : T'.pl.growth m u ≤ Real.exp 2e-8 * T'.pl.growth m (T'.pl.t m) := by
    rw [div_le_iff₀ hg0] at hr; linarith
  have hseed : 0 ≤ (T'.pl.P m).thetaSeed := by
    unfold Layer.LayerParams.thetaSeed; exact Real.rpow_nonneg
        (by unfold Layer.LayerParams.N; exact (Real.exp_pos _).le) _
  have hpark : 0 ≤ (T'.pl.P m).thetaPark := by nlinarith
  have he : Real.exp 2e-8 ≤ 1 + 4e-8 := by cega
  calc T'.pl.growth m u * (T'.pl.P m).thetaSeed ≤ (Real.exp 2e-8 * T'.pl.growth m (T'.pl.t m)) *
        (T'.pl.P m).thetaSeed :=
        mul_le_mul_of_nonneg_right hgu hseed
    _ = Real.exp 2e-8 * (T'.pl.growth m (T'.pl.t m) * (T'.pl.P m).thetaSeed) := by ring
    _ ≤ (1 + 4e-8) * (31 * (T'.pl.P m).thetaPark) :=
      mul_le_mul he h31 (mul_nonneg hg0.le hseed) (by norm_num)
    _ ≤ 32 * (T'.pl.P m).thetaPark := by nlinarith

end Rows

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr) (k : ℕ)

end Chain

section Main
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles}

/-- Self run of a stage run: if `T` is in its reduced state and a self run at `k`, and `T'` is a
stage run of `T` with `psi0 (k + 1) > 0`, then for some control and some `t₁ ∈ [t k, t (k + 1))` the
tower `T'` is a regular partial run of itself at stage `k - 1` up to `t₁`. -/
theorem selfRunR_of_stageRun (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (b : RingBaseParams g) (Cn : ℝ → ℝ) (T T' : TowerData g κc Pr) (k : ℕ)
    (hSR : T.StateRed Cn k) (hself : T.SelfRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K k)
    (c : Tower.ControlMember Tower.flatScheme) (βnext Λnext aPrevNext : ℝ)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hψ0 : 0 < T'.pl.psi0 (k + 1)) :
    ∃ (c₀ : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ), T'.pl.t k ≤ t₁ ∧ t₁ < T'.pl.t (k + 1) ∧
      T'.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' (k - 1) c₀ (T'.pl.P k).β
        (T'.pl.P k).Λ (T'.pl.P k).aPrev t₁ ∧
      T'.RunRegular (k - 1) t₁ := by
  have hk : 1 ≤ k := hSR.hk
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  unfold TowerData.SelfRun at hself
  obtain ⟨c₀, hstg, -, -, -, ε, hε, hpr, hrg, -, -⟩ := hself
  have hA : T.AgreesUpTo T' k := hrun.agrees
  have hmo : StrictMonoOn T.pl.t {i | i ≤ k} := hSR.t_mono
  have h00 : 0 ≤ T.pl.t 0 := le_of_eq hSR.t_zero.symm
  have hman : ∀ m, 1 ≤ m → m ≤ k → T.pl.manStart m ≤ T.pl.t m :=
    fun m hm1 hm2 ↦ (hSR.man_mem m hm1 hm2).2.le
  have htk : T'.pl.t k = T.pl.t k := (hA.pl.times k le_rfl).1
  have hPk : T'.pl.P k = T.pl.P k := (hA.pl.params k le_rfl).1
  obtain ⟨hms1, hms2⟩ := hrun.tD_gt
  have htk1 : T.pl.t k < T'.pl.t (k + 1) := hms1.trans hms2
  have hdiff : DifferentiableAt ℝ T.pl.ψ (T.pl.t k) := by
    have h := hstg.smooth_ends.2.1
    rw [hk1] at h; exact h
  have hpr0 : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T (k - 1) c₀ (T.pl.P k).β
      (T.pl.P k).Λ (T.pl.P k).aPrev
      (T.pl.t k) := by
    have hmono : MonotoneOn T.pl.t {i | i ≤ k - 1} :=
      (hmo.monotoneOn).mono (fun i (hi : i ≤ k - 1) ↦ show i ≤ k by omega)
    have h0 : 0 ≤ T.pl.tIn 1 := by unfold Tower.TowerData.tIn; exact h00
    have hle : T.pl.t (k - 1) ≤ T.pl.t k := hmo.monotoneOn (by simp) (by simp) (Nat.sub_le k 1)
    exact Tower.isPartialRun_restrict K hK χ₀ hχ η T T b (k - 1) c₀ (T.pl.t k + ε)
        (T.pl.t k) hpr hmono h0
      ⟨hle, by linarith⟩ hdiff
  have hNK := hrun.nodeKin
  have hnhds : Icc 0 (T'.pl.t (k + 1)) ∈ 𝓝[Ici 0] (T.pl.t k) := by
    have h0k : 0 ≤ T.pl.t k := h00.trans (hmo.monotoneOn (by simp) (by simp) (Nat.zero_le k))
    exact mem_nhdsWithin.2 ⟨Iio (T'.pl.t (k + 1)), isOpen_Iio, htk1, fun u hu ↦
        ⟨hu.2, le_of_lt hu.1⟩⟩
  have hcenT : HasDerivWithinAt T'.xc
      (∑ m ∈ Finset.range (k - 1 + 2), if T'.pl.tIn m ≤
        T.pl.t k then T'.cwt m (T.pl.t k) • T'.pl.uL m (T.pl.t k) 0 else 0)
      (Ici 0) (T.pl.t k) := by
    have h0k : 0 ≤ T.pl.t k := h00.trans (hmo.monotoneOn (by simp) (by simp) (Nat.zero_le k))
    have h := hNK.centre (T.pl.t k) ⟨h0k, htk1.le⟩
    have hchi : T'.cwt (k + 1) (T.pl.t k) = 0 := by
      have hϖ : 0 ≤ T'.pl.varpiS k := by
        unfold Tower.TowerData.varpiS; exact mul_nonneg hψ0.le (Real.sqrt_nonneg _)
      have hsl : T'.pl.slow k (T.pl.t k) ≤ 0 := by
        have e : T'.pl.slow k (T.pl.t k) =
            T'.pl.varpiS k * (T.pl.t k - T'.pl.manStart (k + 1)) := by
          rfl
        rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hϖ (by linarith)
      unfold Tower.TowerData.cwt Tower.TowerData.chiK
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      exact ReducedSystem.flatStep_of_nonpos _
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    rw [show k - 1 + 2 = k + 1 by omega]
    rw [Finset.sum_range_succ, hchi] at h
    simp only [zero_smul, ite_self, add_zero] at h
    exact h.mono_of_mem_nhdsWithin hnhds
  have hnodT : ∀ j, j ≤ k - 1 + 1 → T'.pl.tIn j < T.pl.t k →
      HasDerivWithinAt (T'.node j) (T'.Vlt j (T.pl.t k) (T'.nodeRel j (T.pl.t k))) (Ici 0)
        (T.pl.t k) := by
    intro j hj hjlt
    have h := hNK.nodes j (by omega) (T.pl.t k) ⟨hjlt.le, htk1.le⟩
      (h00.trans (hmo.monotoneOn (by simp) (by simp) (Nat.zero_le k)))
    refine h.mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Ioo (T'.pl.tIn j) (T'.pl.t (k + 1)), isOpen_Ioo, ⟨hjlt, htk1⟩,
        fun u hu ↦ ⟨hu.1.1.le, hu.1.2.le⟩⟩
  have hd2T : DifferentiableAt ℝ T'.pl.ψ (T.pl.t k) := hrun.smooth_ends.1
  have hpr' := isPartialRun_of_agreesUpTo (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b)
    (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) K T T' k (k - 1) hA hmo h00 hman (by omega) c₀ _
      _ _ (T.pl.t k) le_rfl hpr0
    (.inr ⟨hd2T, hcenT, hnodT⟩)
  have hrg' : T'.RunRegular (k - 1) (T.pl.t k) :=
    selfRunR_transport_s_cyl_1_aux_reg T T' k (k - 1) hA hmo h00 (by omega) (T.pl.t k) le_rfl
      (hrg.mono (by linarith))
  refine ⟨c₀, T.pl.t k, le_of_eq htk, htk1, ?_, hrg'⟩
  rw [hPk]; exact hpr'

end Main
end Tower
end EulerBlowup.Ring
