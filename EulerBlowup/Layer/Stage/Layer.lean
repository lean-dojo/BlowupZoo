/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.CurlInversion.Basic
import BoussinesqBlowup.Basic
import EulerBlowup.Layer.Recipe.NodeColumnG4
import PDE.FDeriv.PartialDeriv.Energy

public import EulerBlowup.Layer.Stage.Layer.Fields
public import EulerBlowup.Layer.NodeJets.NormalVelocity

/-!
# The layer velocity near the node

The bounds behind the node census of the ring layer. The layer velocity is the sum over pieces and
modes of the recentred velocities of their packets plus the corrector term
(`layer_node_census_s_cyl_3_xL5_decomp`), and its gradient at the node is minus the shear of the
main piece up to a small error (`ivsh_s_lit3_5_aux_core`). The vorticity envelopes of the pieces
`2 ≤ j ≤ M` and their gradients are small at the node, and first-order Taylor bounds control the
packet velocity at displaced offsets (`layer_node_census_s_cyl_3_aux_packet_taylor`). The fields of
the layer and Proposition 4.9 (i) are in `EulerBlowup.Layer.Stage.Layer.Fields`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The layer velocity as the sum over pieces and modes of the recentred velocities of their packets
plus the corrector term. -/
theorem layer_node_census_s_cyl_3_xL5_decomp (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    vLayer Kop Pr p R Nprev χ₀ t = fun y ↦
      (∑ j ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
        ∑ q : Fin 2,
        KN Kop (B.xc t) (Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (j + 1)).om.g l q t)) y) +
      corrCoeffN Pr p R Nprev t • KN Kop (B.xc t) χ₀ y := by
  have hxc : g.NodeOK (B.xc t) := hH.wf.node_ok t ht
  have hXs := src_rows_smooth_ring_aux_X R t
  have hpk : ∀ j l q, Ring3D.AdmSrc g.r₀ (fun y ↦
      Layer.packet p.N l (R.X t) (Analysis.slotPhase q) ((piece Pr p R Nprev (j + 1)).om.g l q t)
        (y - B.xc t)) := by
    intro j l q
    obtain ⟨he, hs, hℓ⟩ := layer_node_census_s_cyl_3_xL5_env Pr p R K Nprev Cg hH t ht (j + 1)
        (Nat.succ_pos j) l q
    exact (layer_node_census_s_cyl_3_xL5_packet_adm g (B.xc t) hxc hXs he hs hℓ p.N l _).2.2
  have hχa : Ring3D.AdmSrc g.r₀ (fun y ↦ χ₀ (y - B.xc t)) :=
    admSrc_comp_sub_node g (B.xc t) hxc hχ.smooth
      (hχ.supp.trans Metric.ball_subset_closedBall)
  have hΩ : omegaPiecesR Pr p R Nprev t = fun y ↦
      ∑ j ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1),
        ∑ q : Fin 2,
        Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (j + 1)).om.g l q t) y := by
    rw [layer_node_census_s_cyl_3_xL5_omegaPieces]
    funext y
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [layer_node_census_s_cyl_3_xL5_realOm_packets]
  have hΩa : Ring3D.AdmSrc g.r₀ (fun y ↦ omegaPiecesR Pr p R Nprev t (y - B.xc t)) := by
    rw [hΩ]
    have h := layer_node_census_s_cyl_3_xL5_adm_sum hK (B.xc t) (Finset.range p.M)
      (fun j ↦ fun y ↦ ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
        Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (j + 1)).om.g l q t) y) ?_
    · simpa [Finset.sum_apply] using h
    intro j _
    have h2 := layer_node_census_s_cyl_3_xL5_adm_sum hK (B.xc t)
        (Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1))
      (fun l ↦ fun y ↦ ∑ q : Fin 2,
        Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (j + 1)).om.g l q t) y) ?_
    · simpa [Finset.sum_apply] using h2
    intro l _
    have h3 := layer_node_census_s_cyl_3_xL5_adm_sum hK (B.xc t) (Finset.univ : Finset (Fin 2))
      (fun q ↦ fun y ↦ Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev (j + 1)).om.g l q t) y)
      (fun q _ ↦ hpk j l q)
    simpa [Finset.sum_apply] using h3
  unfold vLayer velFormRing omegaLayerR omegaCorrected
  rw [show corrCoeffR (omegaPiecesR Pr p R Nprev) t = corrCoeffN Pr p R Nprev t from rfl]
  rw [layer_node_census_s_cyl_3_xL5_KN_add_smul hK (B.xc t) hΩa hχa]
  funext y
  congr 1
  rw [hΩ]
  have e1 := layer_node_census_s_cyl_3_xL5_KN_sum hK (B.xc t) (Finset.range p.M)
    (fun j ↦ fun y ↦ ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
      Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev (j + 1)).om.g l q t) y) ?_
  · rw [e1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have e2 := layer_node_census_s_cyl_3_xL5_KN_sum hK (B.xc t)
        (Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1))
      (fun l ↦ fun y ↦ ∑ q : Fin 2,
        Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (j + 1)).om.g l q t) y) ?_
    · rw [e2]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have e3 := layer_node_census_s_cyl_3_xL5_KN_sum hK (B.xc t) (Finset.univ : Finset (Fin 2))
        (fun q ↦ fun y ↦ Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
          ((piece Pr p R Nprev (j + 1)).om.g l q t) y)
        (fun q _ ↦ hpk j l q)
      rw [e3]
    intro l _
    have h3 := layer_node_census_s_cyl_3_xL5_adm_sum hK (B.xc t) (Finset.univ : Finset (Fin 2))
      (fun q ↦ fun y ↦ Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev (j + 1)).om.g l q t) y)
      (fun q _ ↦ hpk j l q)
    simpa [Finset.sum_apply] using h3
  intro j _
  have h2 := layer_node_census_s_cyl_3_xL5_adm_sum hK (B.xc t)
      (Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1))
    (fun l ↦ fun y ↦ ∑ q : Fin 2,
      Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
        ((piece Pr p R Nprev (j + 1)).om.g l q t) y) ?_
  · simpa [Finset.sum_apply] using h2
  intro l _
  have h3 := layer_node_census_s_cyl_3_xL5_adm_sum hK (B.xc t) (Finset.univ : Finset (Fin 2))
    (fun q ↦ fun y ↦ Layer.packet p.N l (R.X t) (Analysis.slotPhase q)
      ((piece Pr p R Nprev (j + 1)).om.g l q t) y)
    (fun q _ ↦ hpk j l q)
  simpa [Finset.sum_apply] using h3

/-- A uniform polylog bound on the order `m` jet norm of the node amplitudes of a recipe piece, for
`m ≤ 1`. -/
private theorem pieceOm_cnorm_le_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (m : ℕ) (hm : m ≤ 1) :
    ∃ Nthr Cr : ℝ, 0 ≤ Cr ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ j, 2 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2),
        Analysis.cnorm m ((piece Pr p R Nprev j).om.g l q t) ≤ ENNReal.ofReal (B.nu κ p.N * l *
          (Cr * Real.log p.N ^ Cr * (R.growth t * p.thetaSeed) *
            Layer.lamPow p m * p.N ^ (-(2 * p.β)))) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  obtain ⟨Nr, hr⟩ := cnorm_recipe_piece_le_prev_envScale_ring g Pr β Cg hCg
  have hrm := fun j (hj : 2 ≤ j) ↦ hr m j hm hj
  choose C hC using hrm
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Cr : ℝ := ∑ j ∈ Finset.range (Mβ + 1), (if h : 2 ≤ j then max (C j h) 0 else 0) with hCr
  have hterm0 : ∀ j, 0 ≤ (if h : 2 ≤ j then max (C j h) 0 else 0) := fun j ↦ by grind
  have hCr0 : 0 ≤ Cr := Finset.sum_nonneg fun j _ ↦ hterm0 j
  have hCj : ∀ j (h : 2 ≤ j), j ∈ Finset.range (Mβ + 1) → max (C j h) 0 ≤ Cr := by
    intro j h hj
    have h2 := Finset.single_le_sum (f := fun j' ↦ (if h : 2 ≤ j' then max (C j' h) 0 else 0))
      (fun j' _ ↦ hterm0 j') hj
    simp only [h, ↓reduceDIte] at h2
    exact h2
  clear_value Cr
  refine ⟨Nr, Cr, hCr0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht j hj hjM l q
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
    mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hE := (hC j hj p hpβ hpN R K Nprev hH hA (by omega) t ht l q).2
  have hes : envScale p R (j - 1) t ≤ R.growth t * p.thetaSeed := by
    unfold envScale
    refine mul_le_of_le_one_right hGT0 ?_
    refine Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_
    have : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
      have h2 : 1 ≤ j - 1 := by omega
      exact_mod_cast h2
    nlinarith
  have hes0 : 0 ≤ envScale p R (j - 1) t := mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
  have hmem : j ∈ Finset.range (Mβ + 1) := Finset.mem_range.2 (by omega)
  have hkey : C j hj * Real.log p.N ^ C j hj ≤ Cr * Real.log p.N ^ Cr :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (hCj j hj hmem) hlog
  have hlN : 0 ≤ Layer.lamPow p m * p.N ^ (-(2 * p.β)) :=
    mul_nonneg (by positivity)
      (Real.rpow_nonneg hNpos.le _)
  refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
  calc B.nu κ p.N * l * (C j hj * Real.log p.N ^ C j hj * envScale p R (j - 1) t *
      Layer.lamPow p m *
        p.N ^ (-(2 * p.β)))
      = B.nu κ p.N * l * (C j hj * Real.log p.N ^ C j hj * envScale p R (j - 1) t *
          (Layer.lamPow p m * p.N ^ (-(2 * p.β)))) := by ring
    _ ≤ B.nu κ p.N * l * (Cr * Real.log p.N ^ Cr * (R.growth t * p.thetaSeed) *
          (Layer.lamPow p m * p.N ^ (-(2 * p.β)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul hkey hes hes0 (mul_nonneg hCr0 (Real.rpow_nonneg hlog0 _))) hlN)
            (mul_nonneg hnu hl0)
    _ = B.nu κ p.N * l * (Cr * Real.log p.N ^ Cr * (R.growth t * p.thetaSeed) * Layer.lamPow p m *
          p.N ^ (-(2 * p.β))) := by ring

/-- Vorticity envelopes of pieces `2 ≤ j ≤ M` are at most
`ν l Cr (log N) ^ Cr growth θ_seed N ^ (-2β)`. -/
private theorem ivsh_s_lit3_5_aux_node (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr Cr : ℝ, 0 ≤ Cr ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ j, 2 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2) (y : R2),
        |(piece Pr p R Nprev j).om.g l q t y| ≤
          B.nu κ p.N * l * (Cr * Real.log p.N ^ Cr *
            (R.growth t * p.thetaSeed) * p.N ^ (-(2 * p.β))) := by
  obtain ⟨Nr, Cr, hCr0, h⟩ := pieceOm_cnorm_le_ring g Pr β Cg hCg 0 (Nat.zero_le _)
  refine ⟨Nr, Cr, hCr0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht j hj hjM l q y
  have hNpos : 0 < p.N := p.N_pos
  have hlog0 : 0 ≤ Real.log p.N :=
    Real.log_nonneg ((Real.one_lt_exp_iff.2 one_pos).le.trans hH.gauge.N_ge)
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
    mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hE := h p hpβ hpN R K Nprev hH hA t ht j hj hjM l q
  have hlam0 : Layer.lamPow p 0 = 1 := by unfold Layer.lamPow; simp
  rw [hlam0, mul_one] at hE
  have hnn : 0 ≤ B.nu κ p.N * l *
      (Cr * Real.log p.N ^ Cr * (R.growth t * p.thetaSeed) * p.N ^ (-(2 * p.β))) :=
    mul_nonneg (mul_nonneg hnu (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg hCr0 (Real.rpow_nonneg hlog0 _)) hGT0)
      (Real.rpow_nonneg hNpos.le _))
  have hval : |(piece Pr p R Nprev j).om.g l q t y| =
      |iteratedPartialDeriv [] ((piece Pr p R Nprev j).om.g l q t) y| := by
    rfl
  rw [hval]
  exact Analysis.abs_iterPartial_le_of_cnorm_le hnn hE [] (by simp) y

/-- In the ring phase regime the Hessian size of a smooth phase at the node is at most `4 CX`. -/
theorem layer_node_census_s_cyl_3_xL5_hess (rg : RingGeom) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseRegimeRing rg X M γ CX ℓ') (hXs : ContDiff ℝ ∞ X) : hessSize X ≤ 4 * CX := by
  have hn := h.hx.nonlin 2 (by omega)
  have hℓ := h.ℓ'_pos
  have hmax : max (2 - 2) 0 = 0 := by decide
  rw [hmax, pow_zero, mul_one] at hn
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (2 * ℓ') := Metric.mem_ball_self (by linarith)
  obtain ⟨hTsm, hTvan⟩ := Layer.taylorTrunc_one_high_deriv_eq_zero X
  have hfun : (fun x ↦ X x - Analysis.taylorTrunc 1 X x) = fun x ↦
      X x + (-1 : ℝ) * Analysis.taylorTrunc 1 X x := by
    grind
  have hX2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) X := (contDiff_infty.mp hXs) 2
  have hT2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (fun x ↦ (-1 : ℝ) * Analysis.taylorTrunc 1 X x) :=
    (contDiff_infty.mp (contDiff_const.mul hTsm)) 2
  have hab : ∀ a b : Fin 2, |pd a (pd b X) 0| ≤ CX := by
    intro a b
    have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn h.CX_pos.le hn [a, b] (by simp) 0 h0
    rw [hfun, Analysis.iterPartial_add hX2 hT2 [a, b] (by simp)] at hpt
    simp only [Analysis.iterPartial_const_mul, hTvan [a, b] (by simp), mul_zero, add_zero] at hpt
    exact hpt
  unfold hessSize
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  linarith [hab 0 0, hab 0 1, hab 1 0, hab 1 1]

/-- Iterated partial derivatives commute with translation. -/
private theorem ivsh_s_lit3_5_aux_iter_shift (f : R2 → ℝ) (a : R2) :
    ∀ w : List (Fin 2), iteratedPartialDeriv w (fun y ↦ f (y - a)) = fun x ↦
      iteratedPartialDeriv w f (x - a)
  | [] => rfl
  | i :: w => by
    change pd i (iteratedPartialDeriv w (fun y ↦ f (y - a))) = fun x ↦
        pd i (iteratedPartialDeriv w f) (x - a)
    rw [ivsh_s_lit3_5_aux_iter_shift f a w]
    funext x
    exact congrFun (pd_comp_sub_const _ a i) x

/-- The gradient of the bump velocity is bounded on the disc of radius `R₀ / 2`, uniformly over
admissible nodes. -/
theorem nrs_s_lit3_5_aux_corrvel_at (g : RingGeom) {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ xc : R2, g.NodeOK xc → ∀ y : R2, ‖y‖ ≤ g.R₀ / 2 →
    ‖fderiv ℝ (KN Kop xc χ₀) y‖ ≤ Cχ := by
  have hR : g.R₀ < g.r₀ := by have := g.R₀_le; have := g.r₀_pos; linarith
  obtain ⟨Cb, hCb⟩ := hK.cbound g.R₀ hR 1
  have hχc : HasCompactSupport χ₀ :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport χ₀)
      (hχ.supp.trans Metric.ball_subset_closedBall)
  obtain ⟨K₁, hK₁0, hK₁⟩ := CurlInversion.exists_bound_iteratedPartialDeriv hχ.smooth hχc 1
  refine ⟨4 * ((Cb : ℝ) * K₁), by positivity, fun xc hxc y hy ↦ ?_⟩
  have hmem : xc + y ∈ Ring3D.halfPlane g.r₀ := by
    change -g.r₀ < (xc + y) 1
    have h5 : |(xc + y) 1| ≤ ‖xc + y‖ := by
      have := PiLp.norm_apply_le (xc + y) 1; simpa using this
    have h6 : ‖xc + y‖ ≤ ‖xc‖ + ‖y‖ := norm_add_le _ _
    have h3 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have := g.R₀_le; have := g.r₀_pos; have := (abs_le.mp h5).1
    linarith
  have hadm := admSrc_comp_sub_node g xc hxc hχ.smooth
      (hχ.supp.trans Metric.ball_subset_closedBall)
  have hts : tsupport (fun y ↦ χ₀ (y - xc)) ⊆ Metric.closedBall (0 : R2) g.R₀ := by
    have hcomp : (fun y ↦ χ₀ (y - xc)) = χ₀ ∘ Homeomorph.subRight xc := by funext y; simp
    intro z hz
    rw [hcomp, tsupport, Function.support_comp_eq_preimage, ← Homeomorph.preimage_closure] at hz
    have h1 : z - xc ∈ Metric.ball (0 : R2) (g.R₀ / 2) :=
      hχ.supp (show z - xc ∈ tsupport χ₀ by simpa [tsupport] using hz)
    have h2 : ‖z - xc‖ < g.R₀ / 2 := by simpa using h1
    have h3 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have h4 : ‖z‖ ≤ ‖z - xc‖ + ‖xc‖ := by
      have := norm_add_le (z - xc) xc; rwa [sub_add_cancel] at this
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hssi : IsSmoothSupportedIn (Metric.closedBall (0 : R2) g.R₀) (fun y ↦ χ₀ (y - xc)) :=
    ⟨hadm.1, hadm.2.1, hts⟩
  have hcn : cnorm 1 (fun y ↦ χ₀ (y - xc)) ≤ ENNReal.ofReal K₁ := by
    unfold cnorm
    refine CurlInversion.cnormOn_le_of_forall_le fun w hw x _ ↦ ?_
    rw [ivsh_s_lit3_5_aux_iter_shift χ₀ xc w]
    have hb := hK₁ w hw (x - xc)
    rw [← Real.norm_eq_abs] at hb
    rw [show ((‖iteratedPartialDeriv w χ₀ (x - xc)‖₊ : ℝ≥0∞)) =
        ENNReal.ofReal ‖iteratedPartialDeriv w χ₀ (x - xc)‖ from
      (ofReal_norm _).symm]
    exact ENNReal.ofReal_le_ofReal hb
  have hpt : ∀ i k : Fin 2, |pd k (fun z ↦ KN Kop xc χ₀ z i) y| ≤ (Cb : ℝ) * K₁ := by
    intro i k
    have h1 := (hCb _ hssi i).trans (mul_le_mul_right hcn _)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg Cb)] at h1
    have h2 :=
      (CurlInversion.iteratedPartialDeriv_le_cnormOn (g := fun x ↦ Kop (fun y ↦ χ₀ (y - xc)) x i)
      [k] (by simp) (xc + y) hmem).trans h1
    have h3 : ENNReal.ofReal ‖iteratedPartialDeriv [k] (fun x ↦
        Kop (fun y ↦ χ₀ (y - xc)) x i) (xc + y)‖ ≤
        ENNReal.ofReal ((Cb : ℝ) * K₁) := by
      rw [ofReal_norm]; exact h2
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
    rw [Real.norm_eq_abs] at h4
    have hshift : pd k (fun z ↦ KN Kop xc χ₀ z i) y =
        pd k (fun x ↦ Kop (fun y ↦ χ₀ (y - xc)) x i) (xc + y) := by
      unfold pd KN
      have hc := fderiv_comp_add_left (𝕜 := ℝ)
          (f := fun x ↦ (Kop (fun y ↦ χ₀ (y - xc)) x) i) (x := y) xc
      rw [hc]
    rw [hshift]
    exact h4
  have hd := layer_node_census_s_cyl_3_xL5_KN_diffAt g hK xc hxc hadm y hy
  exact BoussinesqBlowup.norm_fderiv_le_four_mul hd (by positivity) hpt

/-- The recentred velocity law of the zero source is zero. -/
theorem layer_node_census_s_cyl_3_xL5_KN_zero {r₀ : ℝ} {K : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts r₀ K) (xc : R2) :
    KN K xc (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x
  unfold KN
  rw [show (fun y : R2 ↦ (fun _ : R2 ↦ (0 : ℝ)) (y - xc)) = fun _ ↦
      0 from rfl, velocity_law_zero hK]

/-- The packet of the zero envelope is zero. -/
theorem layer_node_census_s_cyl_3_xL5_packet_zero (N : ℝ) (l : ℕ) (X : R2 → ℝ) (ϑ : ℝ) :
    Layer.packet N l X ϑ (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x; simp [Layer.packet]

/-- `‖a‖ ≤ ‖a - b‖ + ‖b‖`. -/
private theorem ivsh_s_lit3_5_aux_norm_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
  have := norm_add_le (a - b) b
  rwa [sub_add_cancel] at this

/-- The layer velocity gradient at the node is minus the shear `Ω shear(ξ)` of the main piece up to
`Ca (γ* + CX) ^ ea (log N) ^ Ca ν growth θ_seed N ^ (-2β)`. -/
theorem ivsh_s_lit3_5_aux_core (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr Ca : ℝ, ∃ ea : ℕ, 0 ≤ Ca ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) 0 +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t)‖ ≤
          Ca * (p.gammaStar + K.CX) ^ ea * Real.log p.N ^ Ca *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) *
            p.N ^ (-(2 * p.β)) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, 0, le_rfl, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, _⟩ := hβ
  obtain ⟨C1, hC10, e1, hsite⟩ := fderiv_KN_packet_approx g Kop hK 5
  obtain ⟨Nenv, Cu, hCu0, henv⟩ := node_column_ring_s_pot_1_aux_env g Pr β Cg hCg hβ0 5
  obtain ⟨Nnode, Cr, hCr0, hnode⟩ := ivsh_s_lit3_5_aux_node g Pr β Cg hCg
  obtain ⟨Ncorr, hcorr⟩ := corrector_small_N g Pr β Cg hCg 2
  obtain ⟨Cχ, hCχ0, hCχ⟩ := nrs_s_lit3_5_aux_corrvel_at g hK χ₀ hχ
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 * 2 with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  set Cc : ℝ := 1 + 2 * C1 with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  set Cw : ℝ := Cr + Cu + 1 with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  clear_value Kβ
  set Ca : ℝ := max (5 * C1 * Cu + Kβ / 2 * (3 * Cc) * 2 ^ Mβ * Cw + Cχ) Cw
  have hCa0 : 0 ≤ Ca := le_max_of_le_right hCw0
  refine ⟨max (max Nenv Nnode) Ncorr, Ca, e1 + 4, hCa0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨hNenv, hNnode⟩, hNcorr⟩ := hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hM1 : 1 ≤ p.M := by rw [hM, hMβ]; exact Nat.one_le_ceil_iff.2 (by positivity)
  have hph := hH.phase t ht
  have hxc : g.NodeOK (B.xc t) := hH.wf.node_ok t ht
  have hXs := src_rows_smooth_ring_aux_X R t
  have hγ1 : 1 ≤ p.gammaStar := hph.one_le_γ
  have hCX0 : 0 < K.CX := hph.CX_pos
  have hPC1 : 1 ≤ p.gammaStar + K.CX := by linarith only [hγ1, hCX0]
  set GT : ℝ := R.growth t * p.thetaSeed with hGT
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  obtain ⟨hk0, -, hkinv⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hX0 : 0 ≤ B.nu κ p.N * GT := mul_nonneg hnu hGT0
  clear_value GT
  set xc : R2 := B.xc t
  set PK : ℕ → ℕ × Fin 2 → R2 → R2 := fun j lq ↦
    KN Kop xc (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
      ((piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 t)) with hPK
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)) with hsj
  have hadm : ∀ j l q, Ring3D.AdmSrc g.r₀ (fun y ↦
      Layer.packet p.N l (R.X t) (Analysis.slotPhase q) ((piece Pr p R Nprev (j + 1)).om.g l q t)
        (y - xc)) := by
    intro j l q
    obtain ⟨he, hs, hℓ⟩ := layer_node_census_s_cyl_3_xL5_env Pr p R K Nprev Cg hH t ht (j + 1)
        (Nat.succ_pos j) l q
    exact (layer_node_census_s_cyl_3_xL5_packet_adm g xc hxc hXs he hs hℓ p.N l _).2.2
  have hUfun : vLayer Kop Pr p R Nprev χ₀ t = fun y ↦
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq y) +
      corrCoeffN Pr p R Nprev t • KN Kop xc χ₀ y := by
    rw [layer_node_census_s_cyl_3_xL5_decomp g Kop hK Pr χ₀ hχ p R K Nprev Cg hH t ht]
    funext y
    simp only [hPK, hsj]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_product]
  have hPKd : ∀ j lq, DifferentiableAt ℝ (PK j lq) 0 := fun j lq ↦ by
    simp only [hPK]
    exact layer_node_census_s_cyl_3_xL5_KN_diffAt g hK xc hxc (hadm j lq.1 lq.2) 0
        (by rw [norm_zero]; linarith [g.R₀_pos])
  have hχa : Ring3D.AdmSrc g.r₀ (fun y ↦ χ₀ (y - xc)) :=
    admSrc_comp_sub_node g xc hxc hχ.smooth (hχ.supp.trans Metric.ball_subset_closedBall)
  have hCVd : DifferentiableAt ℝ (KN Kop xc χ₀) 0 :=
    layer_node_census_s_cyl_3_xL5_KN_diffAt g hK xc hxc hχa 0
      (by rw [norm_zero]; linarith [g.R₀_pos])
  have hderiv : fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) 0 =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (PK j lq) 0) +
        corrCoeffN Pr p R Nprev t • fderiv ℝ (KN Kop xc χ₀) 0 := by
    rw [hUfun]
    have h1 : HasFDerivAt (fun y ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq y)
        (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (PK j lq) 0) 0 :=
      HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun lq _ ↦ (hPKd j lq).hasFDerivAt
    have h2 := hCVd.hasFDerivAt.const_smul (corrCoeffN Pr p R Nprev t)
    exact (h1.add h2).fderiv
  obtain ⟨hg10eq, _, hLom⟩ := layer_node_census_s_cyl_3_xL5_main_coef Pr p R Nprev t (0 : R2)
  set g10 : R2 → ℝ := (piece Pr p R Nprev 1).om.g 1 0 t with hg10
  have hg10_0 : g10 0 = -R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t := by
    have hb : R.backLabel t B.tIn 0 = 0 := map_zero _
    rw [hg10eq, hb, smul_zero, Pr.hf.eq_one 0 (by simp)]
    simp only [NodeRecipeKin.Omega]; ring
  have hgzf : ∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) →
      (piece Pr p R Nprev 1).om.g l q t = fun _ ↦ 0 :=
    fun l q h ↦ funext fun y ↦ (layer_node_census_s_cyl_3_xL5_main_coef Pr p R Nprev t y).2.1 l q h
  have hE1 := henv p hpβ hNenv R K Nprev hH hA t ht 1 le_rfl hM1 1 le_rfl 0
  obtain ⟨_, hxi⟩ := layer_node_census_s_cyl_3_xL5_gradV R p.N t
  have hsl0 : Analysis.slotPhase 0 = 0 := by simp [Analysis.slotPhase]
  have hmainb := hsite xc hxc (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph p.N hN1 1
      le_rfl g10 _ _ hE1
    1 (by norm_num) (Analysis.slotPhase 0)
  rw [hsl0, Real.cos_zero, one_smul, hxi] at hmainb
  have hsum0 : ∑ lq ∈ sj 0, fderiv ℝ (PK 0 lq) 0 =
      fderiv ℝ (KN Kop xc (Layer.packet p.N 1 (R.X t) 0 g10)) 0 := by
    have hz : ∀ lq : ℕ × Fin 2, (lq.1, lq.2) ≠ (1, (0 : Fin 2)) → fderiv ℝ (PK 0 lq) 0 = 0 := by
      intro lq hne
      simp only [hPK, zero_add]
      rw [hgzf lq.1 lq.2 hne, layer_node_census_s_cyl_3_xL5_packet_zero,
          layer_node_census_s_cyl_3_xL5_KN_zero hK]
      exact fderiv_const_apply _
    simp only [hsj, zero_add, hLom]
    rw [Finset.sum_product]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two, zero_add]
    rw [hz (0, 0) (by decide), hz (0, 1) (by decide), hz (1, 1) (by decide)]
    simp only [add_zero, zero_add, hPK, hsl0, hg10]
  have hhess : hessSize (R.X t) ≤ 4 * K.CX :=
    layer_node_census_s_cyl_3_xL5_hess g (R.X t) p.M p.gammaStar K.CX _ hph hXs
  have hr0 : g.r₀⁻¹ ≤ p.N ^ (2 * p.β) := hE1.r0inv_le_lam
  have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith only [p.β_pos])
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
  have hN4 : p.N ^ (2 * p.β) * p.N ^ (2 * p.β) / p.N = p.N ^ (4 * p.β - 1) := by
    rw [← Real.rpow_add hNpos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hNpos]; ring_nf
  have hBr : ∀ l : ℕ, 1 ≤ l →
      (p.N ^ (2 * p.β) + hessSize (R.X t) + g.r₀⁻¹) / (p.N * l) +
        (2 * p.N * l) * (p.N ^ (2 * p.β) / (p.N * l)) ^ (1 + 1) ≤
          4 * (p.gammaStar + K.CX) * p.N ^ (4 * p.β - 1) := by
    intro l hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hNl : 0 < p.N * l := mul_pos hNpos (by linarith only [hl1])
    have hQ0 : 0 ≤ hessSize (R.X t) := by unfold hessSize; positivity
    have h1 : (p.N ^ (2 * p.β) + hessSize (R.X t) + g.r₀⁻¹) / (p.N * l) ≤
        (2 * p.N ^ (2 * p.β) + 4 * K.CX) / p.N := by
      rw [div_le_div_iff₀ hNl hNpos]
      have hnum : p.N ^ (2 * p.β) + hessSize (R.X t) + g.r₀⁻¹ ≤ 2 * p.N ^ (2 * p.β) + 4 * K.CX := by
        linarith
      calc (p.N ^ (2 * p.β) + hessSize (R.X t) + g.r₀⁻¹) * p.N
          ≤ (2 * p.N ^ (2 * p.β) + 4 * K.CX) * p.N := mul_le_mul_of_nonneg_right hnum hNpos.le
        _ ≤ (2 * p.N ^ (2 * p.β) + 4 * K.CX) * (p.N * l) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_mul_of_one_le_right hNpos.le hl1
    have h2 : (2 * p.N * l) * (p.N ^ (2 * p.β) / (p.N * l)) ^ (1 + 1) ≤
        2 * (p.N ^ (2 * p.β) * p.N ^ (2 * p.β) / p.N) := by
      rw [one_add_one_eq_two, div_pow, mul_pow]
      have hid : 2 * p.N * l * ((p.N ^ (2 * p.β)) ^ 2 / (p.N ^ 2 * (l : ℝ) ^ 2)) =
          2 * (p.N ^ (2 * p.β) * p.N ^ (2 * p.β) / p.N) * (1 / l) := by cas
      rw [hid]
      have : 1 / (l : ℝ) ≤ 1 := by rw [div_le_one (by linarith only [hl1])]; exact hl1
      have h0 : 0 ≤ 2 * (p.N ^ (2 * p.β) * p.N ^ (2 * p.β) / p.N) := by positivity
      calc _ ≤ 2 * (p.N ^ (2 * p.β) * p.N ^ (2 * p.β) / p.N) *
            1 := mul_le_mul_of_nonneg_left this h0
        _ = _ := mul_one _
    rw [hN4] at h2
    have h3 : (2 * p.N ^ (2 * p.β) + 4 * K.CX) / p.N ≤ (2 + 4 * K.CX) * p.N ^ (4 * p.β - 1) := by
      have hq : (2 * p.N ^ (2 * p.β) + 4 * K.CX) ≤
          (2 + 4 * K.CX) * (p.N ^ (2 * p.β) * p.N ^ (2 * p.β)) := by
        have hsq : p.N ^ (2 * p.β) ≤ p.N ^ (2 * p.β) * p.N ^ (2 * p.β) :=
          le_mul_of_one_le_right hlam0 hlam1
        have hsq1 : 1 ≤ p.N ^ (2 * p.β) * p.N ^ (2 * p.β) :=
          one_le_mul_of_one_le_of_one_le hlam1 hlam1
        have h4 := mul_le_mul_of_nonneg_left hsq1 (by positivity : (0 : ℝ) ≤ 4 * K.CX)
        have hid : (2 + 4 * K.CX) * (p.N ^ (2 * p.β) * p.N ^ (2 * p.β)) =
            2 * (p.N ^ (2 * p.β) * p.N ^ (2 * p.β)) +
              4 * K.CX * (p.N ^ (2 * p.β) * p.N ^ (2 * p.β)) := by ring
        rw [hid]
        linarith only [hsq, h4]
      calc (2 * p.N ^ (2 * p.β) + 4 * K.CX) / p.N ≤
            (2 + 4 * K.CX) * (p.N ^ (2 * p.β) * p.N ^ (2 * p.β)) / p.N :=
            div_le_div_of_nonneg_right hq hNpos.le
        _ = (2 + 4 * K.CX) * p.N ^ (4 * p.β - 1) := by rw [mul_div_assoc, hN4]
    have hN40 : 0 ≤ p.N ^ (4 * p.β - 1) := Real.rpow_nonneg hNpos.le _
    have hγe : 0 ≤ (4 * p.gammaStar - 4) * p.N ^ (4 * p.β - 1) := mul_nonneg (by linarith) hN40
    have hid2 : 4 * (p.gammaStar + K.CX) * p.N ^ (4 * p.β - 1) =
        (2 + 4 * K.CX) * p.N ^ (4 * p.β - 1) + 2 * p.N ^ (4 * p.β - 1) + (4 * p.gammaStar - 4) *
          p.N ^ (4 * p.β - 1) := by
      linarith
    rw [hid2]
    linarith only [h1, h2, h3, hγe]
  have h41 : p.N ^ (4 * p.β - 1) ≤ p.N ^ (-(4 * p.β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_le])
  have h3b : p.N ^ (-p.β) * p.N ^ (4 * p.β - 1) ≤ p.N ^ (-(2 * p.β)) := by
    rw [← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_le])
  have hes1 : envScale p R 1 t = GT := by unfold envScale; rw [← hGT]; simp
  simp only [Nat.cast_one, mul_one, hes1] at hmainb
  have hγ3 : 1 ≤ p.gammaStar ^ 3 := one_le_pow₀ hγ1
  have hN4' : 0 ≤ p.N ^ (-(4 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hmain' : ‖fderiv ℝ (KN Kop xc (Layer.packet p.N 1 (R.X t) 0 g10)) 0 -
      g10 0 • Layer.shearCLM (R.xi p.N t)‖ ≤
      C1 * (p.gammaStar + K.CX) ^ (e1 + 1) * (B.nu κ p.N * GT * (Cu * Real.log p.N ^ Cu)) *
        (5 * p.gammaStar ^ 3 * p.N ^ (-(4 * p.β))) := by
    refine hmainb.trans ?_
    have hbr := (hBr 1 le_rfl)
    simp only [Nat.cast_one, mul_one] at hbr
    have hG00 : 0 ≤ C1 * (p.gammaStar + K.CX) ^ e1 * (B.nu κ p.N * (Cu * Real.log p.N ^ Cu * GT)) :=
      mul_nonneg (mul_nonneg hC10 (pow_nonneg (by linarith only [hPC1]) _))
        (mul_nonneg hnu (mul_nonneg (mul_nonneg hCu0 (Real.rpow_nonneg hlog0 _)) hGT0))
    calc C1 * (p.gammaStar + K.CX) ^ e1 * (B.nu κ p.N * (Cu * Real.log p.N ^ Cu * GT)) *
          ((p.N ^ (2 * p.β) + hessSize (R.X t) + g.r₀⁻¹) / p.N +
            2 * p.N * (p.N ^ (2 * p.β) / p.N) ^ (1 + 1))
        ≤ C1 * (p.gammaStar + K.CX) ^ e1 * (B.nu κ p.N * (Cu * Real.log p.N ^ Cu * GT)) *
          (4 * (p.gammaStar + K.CX) * p.N ^ (4 * p.β - 1)) := mul_le_mul_of_nonneg_left hbr hG00
      _ ≤ C1 * (p.gammaStar + K.CX) ^ e1 * (B.nu κ p.N * (Cu * Real.log p.N ^ Cu * GT)) *
          ((p.gammaStar + K.CX) * (5 * p.gammaStar ^ 3 * p.N ^ (-(4 * p.β)))) := by
          apply mul_le_mul_of_nonneg_left _ hG00
          have h5 : 0 ≤ (5 * p.gammaStar ^ 3 - 4) * p.N ^ (-(4 * p.β)) :=
            mul_nonneg (by linarith only [hγ3]) hN4'
          have h6 : 4 * p.N ^ (4 * p.β - 1) ≤ 5 * p.gammaStar ^ 3 * p.N ^ (-(4 * p.β)) := by
            linarith
          have h7 := mul_le_mul_of_nonneg_left h6 (by linarith only [hPC1] : 0 ≤ p.gammaStar + K.CX)
          calc 4 * (p.gammaStar + K.CX) * p.N ^ (4 * p.β - 1) =
                (p.gammaStar + K.CX) * (4 * p.N ^ (4 * p.β - 1)) := by ring
            _ ≤ _ := h7
      _ = _ := by ring
  set Tc : ℝ := B.nu κ p.N * GT * 2 ^ Mβ *
    (2 * (Cr * Real.log p.N ^ Cr) * p.N ^ (-(2 * p.β)) +
      C1 * (p.gammaStar + K.CX) ^ e1 * (Cu * Real.log p.N ^ Cu) * (p.N ^ (-p.β) *
        (4 * (p.gammaStar + K.CX) * p.N ^ (4 * p.β - 1)))) with hTc
  have hTc0 : 0 ≤ Tc := by
    rw [hTc]
    have := Real.rpow_nonneg hlog0 Cr; have := Real.rpow_nonneg hlog0 Cu
    have := Real.rpow_nonneg hNpos.le (-(2 * p.β)); have := Real.rpow_nonneg hNpos.le (-p.β)
    have := Real.rpow_nonneg hNpos.le (4 * p.β - 1)
    have : 0 ≤ p.gammaStar + K.CX := by linarith only [hPC1]
    positivity
  have hcorr_term : ∀ j ∈ Finset.range (p.M - 1), ∀ lq ∈ sj (j + 1),
      ‖fderiv ℝ (PK (j + 1) lq) 0‖ ≤ Tc := by
    intro j hj lq hlq
    have hj2 : j + 2 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    have hpos : 1 ≤ j + 2 := by omega
    obtain ⟨-, hLb, -, -, -, hz0, -⟩ := piece_bands_ring Pr p R Nprev (j + 2) hpos
    have hl : lq.1 ≤ 2 ^ Mβ := by
      have h1 : lq.1 < (piece Pr p R Nprev (j + 1 + 1)).om.L + 1 := by
        have := (Finset.mem_product.1 (by simpa only [hsj] using hlq)).1
        exact Finset.mem_range.1 this
      have h2 : (piece Pr p R Nprev (j + 2)).om.L ≤ 2 ^ Mβ :=
        hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h3 : j + 1 + 1 = j + 2 := by omega
      rw [h3] at h1
      omega
    rcases Nat.eq_zero_or_pos lq.1 with hl0 | hlpos
    · have hzero : fderiv ℝ (PK (j + 1) lq) 0 = 0 := by
        simp only [hPK]
        have hge : (piece Pr p R Nprev (j + 1 + 1)).om.g lq.1 lq.2 t = fun _ ↦ 0 := by cas
        rw [hge, layer_node_census_s_cyl_3_xL5_packet_zero,
            layer_node_census_s_cyl_3_xL5_KN_zero hK]
        exact fderiv_const_apply _
      rw [hzero, norm_zero]; exact hTc0
    · have hE := henv p hpβ hNenv R K Nprev hH hA t ht (j + 2) hpos hj2 lq.1 hlpos lq.2
      have hb := hsite xc hxc (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hph p.N hN1
          lq.1 hlpos _ _ _ hE
        1 (by norm_num) (Analysis.slotPhase lq.2)
      have hPKeq : PK (j + 1) lq =
          KN Kop xc (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2)
          ((piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 t)) := by rfl
      rw [hPKeq]
      set gj : R2 → ℝ := (piece Pr p R Nprev (j + 2)).om.g lq.1 lq.2 t with hgj
      have hg0 := hnode p hpβ hNnode R K Nprev hH hA t ht (j + 2) (by omega) hj2 lq.1 lq.2 0
      rw [← hGT, ← hgj] at hg0
      have hl' : (lq.1 : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast hl
      have hshear :
          ‖gj 0 • (Real.cos (Analysis.slotPhase lq.2) •
            Layer.shearCLM (p.N • Layer.gradV (R.X t) 0))‖ ≤
          B.nu κ p.N * GT * 2 ^ Mβ * (2 * (Cr * Real.log p.N ^ Cr) * p.N ^ (-(2 * p.β))) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hcos : |Real.cos (Analysis.slotPhase lq.2)| ≤ 1 := Real.abs_cos_le_one _
        have hsh := ivsh_s_lit3_5_aux_shear_norm (p.N • Layer.gradV (R.X t) 0)
        have hCL0 : 0 ≤ Cr * Real.log p.N ^ Cr := mul_nonneg hCr0 (Real.rpow_nonneg hlog0 _)
        have hN2 : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
        calc |gj 0| * (|Real.cos (Analysis.slotPhase lq.2)| *
            ‖Layer.shearCLM (p.N • Layer.gradV (R.X t) 0)‖)
            ≤ (B.nu κ p.N * lq.1 * (Cr * Real.log p.N ^ Cr * GT * p.N ^ (-(2 * p.β)))) * (1 * 2) :=
              mul_le_mul hg0 (mul_le_mul hcos hsh (norm_nonneg _) zero_le_one) (by positivity)
                (by positivity)
          _ ≤ (B.nu κ p.N * 2 ^ Mβ * (Cr * Real.log p.N ^ Cr * GT * p.N ^ (-(2 * p.β)))) *
              (1 * 2) := by
              apply mul_le_mul_of_nonneg_right _ (by norm_num)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl' hnu)
                (mul_nonneg (mul_nonneg hCL0 hGT0) hN2)
          _ = _ := by ring
      have hes0 : 0 ≤ envScale p R (j + 2) t := by
        unfold envScale; rw [← hGT]; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
      have hes : envScale p R (j + 2) t ≤ GT * p.N ^ (-p.β) := by
        unfold envScale; rw [← hGT]
        refine mul_le_mul_of_nonneg_left ?_ hGT0
        refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
        have hj1 : (1 : ℝ) ≤ (((j + 2 : ℕ) : ℝ) - 1) := by
          push_cast; linarith only [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
        nlinarith only [hj1, p.β_pos]
      have hCL0 : 0 ≤ Cu * Real.log p.N ^ Cu := mul_nonneg hCu0 (Real.rpow_nonneg hlog0 _)
      have hG0le : B.nu κ p.N * lq.1 * (Cu * Real.log p.N ^ Cu * envScale p R (j + 2) t) ≤
          B.nu κ p.N * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * (GT * p.N ^ (-p.β))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hl' hnu) (mul_le_mul_of_nonneg_left hes hCL0)
          (mul_nonneg hCL0 hes0) (mul_nonneg hnu (by positivity))
      have hCP0 : 0 ≤ C1 * (p.gammaStar + K.CX) ^ e1 :=
        mul_nonneg hC10 (pow_nonneg (by linarith only [hPC1]) _)
      have hbr := hBr lq.1 hlpos
      have hbr0 : 0 ≤ (p.N ^ (2 * p.β) + hessSize (R.X t) + g.r₀⁻¹) / (p.N * lq.1) +
          (2 * p.N * lq.1) * (p.N ^ (2 * p.β) / (p.N * lq.1)) ^ (1 + 1) := by
        have hQ0 : 0 ≤ hessSize (R.X t) := by unfold hessSize; positivity
        have := g.r₀_pos
        positivity
      have hrem : C1 * (p.gammaStar + K.CX) ^ e1 *
          (B.nu κ p.N * lq.1 * (Cu * Real.log p.N ^ Cu * envScale p R (j + 2) t)) *
          ((p.N ^ (2 * p.β) + hessSize (R.X t) + g.r₀⁻¹) / (p.N * lq.1) +
            (2 * p.N * lq.1) * (p.N ^ (2 * p.β) / (p.N * lq.1)) ^ (1 + 1)) ≤
          B.nu κ p.N * GT * 2 ^ Mβ * (C1 * (p.gammaStar + K.CX) ^ e1 * (Cu * Real.log p.N ^ Cu) *
            (p.N ^ (-p.β) *
            (4 * (p.gammaStar + K.CX) * p.N ^ (4 * p.β - 1)))) := by
        calc _ ≤ C1 * (p.gammaStar + K.CX) ^ e1 *
              (B.nu κ p.N * 2 ^ Mβ * (Cu * Real.log p.N ^ Cu * (GT * p.N ^ (-p.β)))) *
              (4 * (p.gammaStar + K.CX) * p.N ^ (4 * p.β - 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hG0le hCP0) hbr hbr0
                (mul_nonneg hCP0 (mul_nonneg (mul_nonneg hnu (by positivity))
                  (mul_nonneg hCL0 (mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)))))
          _ = _ := by ring
      calc ‖fderiv ℝ (KN Kop xc (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2) gj)) 0‖
          ≤ ‖fderiv ℝ (KN Kop xc (Layer.packet p.N lq.1 (R.X t) (Analysis.slotPhase lq.2) gj)) 0 -
              gj 0 • (Real.cos (Analysis.slotPhase lq.2) •
                Layer.shearCLM (p.N • Layer.gradV (R.X t) 0))‖ +
            ‖gj 0 • (Real.cos (Analysis.slotPhase lq.2) •
              Layer.shearCLM (p.N • Layer.gradV (R.X t) 0))‖ :=
            ivsh_s_lit3_5_aux_norm_le _ _
        _ ≤ _ := add_le_add hb hshear
        _ ≤ _ := add_le_add hrem le_rfl
        _ = Tc := by rw [hTc]; ring
  have hcorrS : ‖∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj (j + 1), fderiv ℝ (PK (j + 1) lq) 0‖ ≤
      Kβ / 2 * Tc := by
    refine (norm_sum_le _ _).trans ?_
    have hper : ∀ j ∈ Finset.range (p.M - 1),
        ‖∑ lq ∈ sj (j + 1), fderiv ℝ (PK (j + 1) lq) 0‖ ≤ ((2 : ℝ) ^ Mβ + 1) * 2 * Tc := by
      intro j hj
      have hj2 : j + 2 ≤ p.M := by have := Finset.mem_range.1 hj; omega
      refine (norm_sum_le _ _).trans ?_
      have hcard : ((sj (j + 1)).card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
        obtain ⟨-, hLb, -⟩ := piece_bands_ring Pr p R Nprev (j + 2) (by omega)
        simp only [hsj]
        rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin,
          show j + 1 + 1 = j + 2 by omega]
        have : (piece Pr p R Nprev (j + 2)).om.L + 1 ≤ 2 ^ Mβ + 1 := by
          have := hLb.trans (Nat.pow_le_pow_right (by norm_num) (by omega : j + 2 ≤ Mβ)); omega
        exact_mod_cast Nat.mul_le_mul_right 2 this
      calc ∑ lq ∈ sj (j + 1), ‖fderiv ℝ (PK (j + 1) lq) 0‖ ≤ ∑ _ ∈ sj (j + 1), Tc :=
            Finset.sum_le_sum (hcorr_term j hj)
        _ = (sj (j + 1)).card * Tc := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ Mβ + 1) * 2 * Tc := mul_le_mul_of_nonneg_right hcard hTc0
    have hcount : ((Finset.range (p.M - 1)).card : ℝ) ≤ Mβ + 1 := by
      rw [Finset.card_range]
      have : p.M - 1 ≤ Mβ + 1 := by omega
      exact_mod_cast this
    calc ∑ j ∈ Finset.range (p.M - 1), ‖∑ lq ∈ sj (j + 1), fderiv ℝ (PK (j + 1) lq) 0‖
        ≤ ∑ j ∈ Finset.range (p.M - 1), ((2 : ℝ) ^ Mβ + 1) * 2 * Tc := Finset.sum_le_sum hper
      _ = (Finset.range (p.M - 1)).card * (((2 : ℝ) ^ Mβ + 1) * 2 * Tc) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 * Tc) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg (by positivity) hTc0)
      _ = Kβ / 2 * Tc := by rw [hKβ]; ring
  have hcχ : ‖corrCoeffN Pr p R Nprev t • fderiv ℝ (KN Kop xc χ₀) 0‖ ≤
      B.nu κ p.N * GT * p.N ^ (-((2 : ℕ) : ℝ)) * Cχ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hc := (hcorr p hpβ hNcorr R K Nprev hH hA t ht).1
    rw [← hGT] at hc
    exact mul_le_mul hc (hCχ xc hxc 0 (by rw [norm_zero]; linarith [g.R₀_pos])) (norm_nonneg _)
        (mul_nonneg hX0 (Real.rpow_nonneg hNpos.le _))
  have hrange : Finset.range p.M = Finset.range (p.M - 1 + 1) := by rw [Nat.sub_add_cancel hM1]
  have hnegS : (-R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t) • Layer.shearCLM (R.xi p.N t) =
      -(R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t)) := by
    ext v i; simp
  have hsplit : fderiv ℝ (vLayer Kop Pr p R Nprev χ₀ t) 0 +
      R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • Layer.shearCLM (R.xi p.N t)
      = (fderiv ℝ (KN Kop xc (Layer.packet p.N 1 (R.X t) 0 g10)) 0 -
        g10 0 • Layer.shearCLM (R.xi p.N t))
        + ∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj (j + 1), fderiv ℝ (PK (j + 1) lq) 0
        + corrCoeffN Pr p R Nprev t • fderiv ℝ (KN Kop xc χ₀) 0 := by
    rw [hderiv, hrange, Finset.sum_range_succ', hsum0, hg10_0, hnegS]
    abel
  rw [hsplit]
  refine le_trans norm_add₃_le ?_
  have hTcle : Tc ≤ 3 * Cc * (p.gammaStar + K.CX) ^ (e1 + 1) *
      (B.nu κ p.N * GT * 2 ^ Mβ * (Cw * Real.log p.N ^ Cw * p.N ^ (-(2 * p.β)))) := by
    rw [hTc]
    have hlgCr : Real.log p.N ^ Cr ≤ Real.log p.N ^ Cw :=
      Real.rpow_le_rpow_of_exponent_le hlog (by rw [hCw]; linarith only [hCu0])
    have hlgCu : Real.log p.N ^ Cu ≤ Real.log p.N ^ Cw :=
      Real.rpow_le_rpow_of_exponent_le hlog (by rw [hCw]; linarith only [hCr0])
    have hPC1' : 1 ≤ (p.gammaStar + K.CX) ^ (e1 + 1) := one_le_pow₀ hPC1
    have hlgw0 : 0 ≤ Real.log p.N ^ Cw := Real.rpow_nonneg hlog0 _
    have hN2 : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
    have hX20 : 0 ≤ B.nu κ p.N * GT * 2 ^ Mβ := by positivity
    have hA : 2 * (Cr * Real.log p.N ^ Cr) * p.N ^ (-(2 * p.β)) ≤
        2 * Cr * (p.gammaStar + K.CX) ^ (e1 + 1) * (Real.log p.N ^ Cw * p.N ^ (-(2 * p.β))) := by
      have h1 : Cr * Real.log p.N ^ Cr ≤ Cr * Real.log p.N ^ Cw :=
        mul_le_mul_of_nonneg_left hlgCr hCr0
      have h2 : Cr * Real.log p.N ^ Cw ≤
          Cr * (p.gammaStar + K.CX) ^ (e1 + 1) * Real.log p.N ^ Cw := by
        have := mul_le_mul_of_nonneg_left hPC1' (mul_nonneg hCr0 hlgw0)
        calc Cr * Real.log p.N ^ Cw = Cr * Real.log p.N ^ Cw * 1 := (mul_one _).symm
          _ ≤ Cr * Real.log p.N ^ Cw * (p.gammaStar + K.CX) ^ (e1 + 1) := this
          _ = _ := by ring
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hN2
      calc 2 * (Cr * Real.log p.N ^ Cr) * p.N ^ (-(2 * p.β)) =
            2 * ((Cr * Real.log p.N ^ Cr) * p.N ^ (-(2 * p.β))) := by ring
        _ ≤ 2 * (Cr * (p.gammaStar + K.CX) ^ (e1 + 1) * Real.log p.N ^ Cw * p.N ^ (-(2 * p.β))) :=
            mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = _ := by ring
    have hB : C1 * (p.gammaStar + K.CX) ^ e1 * (Cu * Real.log p.N ^ Cu) * (p.N ^ (-p.β) *
        (4 * (p.gammaStar + K.CX) * p.N ^ (4 * p.β - 1))) ≤
        4 * C1 * Cu * (p.gammaStar + K.CX) ^ (e1 + 1) *
          (Real.log p.N ^ Cw * p.N ^ (-(2 * p.β))) := by
      have hid : C1 * (p.gammaStar + K.CX) ^ e1 * (Cu * Real.log p.N ^ Cu) * (p.N ^ (-p.β) *
          (4 * (p.gammaStar + K.CX) * p.N ^ (4 * p.β - 1))) =
          4 * C1 * Cu * (p.gammaStar + K.CX) ^ (e1 + 1) *
            (Real.log p.N ^ Cu * (p.N ^ (-p.β) * p.N ^ (4 * p.β - 1))) := by
        ring
      rw [hid]
      have h0 : 0 ≤ 4 * C1 * Cu * (p.gammaStar + K.CX) ^ (e1 + 1) := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul hlgCu h3b (by positivity) hlgw0) h0
    have hsum : 2 * Cr * (p.gammaStar + K.CX) ^ (e1 + 1) +
        4 * C1 * Cu * (p.gammaStar + K.CX) ^ (e1 + 1) ≤
        3 * Cc * (p.gammaStar + K.CX) ^ (e1 + 1) * Cw := by
      rw [hCc, hCw]
      have h0 : 0 ≤ (p.gammaStar + K.CX) ^ (e1 + 1) := by positivity
      have a1 := mul_nonneg h0 hCr0
      have a2 := mul_nonneg h0 hCu0
      have a3 := mul_nonneg (mul_nonneg h0 hC10) hCu0
      have a4 := mul_nonneg (mul_nonneg h0 hC10) hCr0
      have a5 := mul_nonneg h0 hC10
      have hid : 3 * (1 + 2 * C1) * (p.gammaStar + K.CX) ^ (e1 + 1) * (Cr + Cu + 1) -
          (2 * Cr * (p.gammaStar + K.CX) ^ (e1 + 1) +
            4 * C1 * Cu * (p.gammaStar + K.CX) ^ (e1 + 1)) =
          (p.gammaStar + K.CX) ^ (e1 + 1) * Cr + 3 * ((p.gammaStar + K.CX) ^ (e1 + 1) * Cu) +
            3 * (p.gammaStar + K.CX) ^ (e1 + 1) + 6 * ((p.gammaStar + K.CX) ^ (e1 + 1) * C1 * Cr) +
            2 * ((p.gammaStar + K.CX) ^ (e1 + 1) * C1 * Cu) +
              6 * ((p.gammaStar + K.CX) ^ (e1 + 1) * C1) := by ring
      linarith only [hid, h0, a1, a2, a3, a4, a5]
    calc B.nu κ p.N * GT * 2 ^ Mβ * (2 * (Cr * Real.log p.N ^ Cr) * p.N ^ (-(2 * p.β)) +
          C1 * (p.gammaStar + K.CX) ^ e1 * (Cu * Real.log p.N ^ Cu) * (p.N ^ (-p.β) *
            (4 * (p.gammaStar + K.CX) * p.N ^ (4 * p.β - 1))))
        ≤ B.nu κ p.N * GT * 2 ^ Mβ *
          ((2 * Cr * (p.gammaStar + K.CX) ^ (e1 + 1) +
            4 * C1 * Cu * (p.gammaStar + K.CX) ^ (e1 + 1)) *
            (Real.log p.N ^ Cw * p.N ^ (-(2 * p.β)))) := by
          apply mul_le_mul_of_nonneg_left _ hX20
          calc _ ≤ _ := add_le_add hA hB
            _ = _ := by ring
      _ ≤ B.nu κ p.N * GT * 2 ^ Mβ * ((3 * Cc * (p.gammaStar + K.CX) ^ (e1 + 1) * Cw) *
            (Real.log p.N ^ Cw * p.N ^ (-(2 * p.β)))) := by
          apply mul_le_mul_of_nonneg_left _ hX20
          exact mul_le_mul_of_nonneg_right hsum (mul_nonneg hlgw0 hN2)
      _ = _ := by ring
  set PC : ℝ := p.gammaStar + K.CX with hPCd
  have hPCge1 : 1 ≤ PC := hPC1
  have hPC0 : 0 ≤ PC := by linarith only [hPC1]
  have hlgw0 : 0 ≤ Real.log p.N ^ Cw := Real.rpow_nonneg hlog0 _
  have hlgw1 : 1 ≤ Real.log p.N ^ Cw := Real.one_le_rpow hlog hCw0
  have hlgCu : Real.log p.N ^ Cu ≤ Real.log p.N ^ Cw :=
    Real.rpow_le_rpow_of_exponent_le hlog (by rw [hCw]; linarith only [hCr0])
  have hN2 : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hN42 : p.N ^ (-(4 * p.β)) ≤ p.N ^ (-(2 * p.β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_pos])
  have hN22 : p.N ^ (-((2 : ℕ) : ℝ)) ≤ p.N ^ (-(2 * p.β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith only [p.β_le])
  have hPCe0 : 0 ≤ PC ^ (e1 + 4) := pow_nonneg hPC0 _
  set Y : ℝ := PC ^ (e1 + 4) * Real.log p.N ^ Cw * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)) with hY
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hγ3le : p.gammaStar ^ 3 ≤ PC ^ 3 := by
    rw [hPCd]; exact pow_le_pow_left₀ (by linarith only [hγ1]) (by linarith only [hCX0]) 3
  have hM' : C1 * PC ^ (e1 + 1) * (B.nu κ p.N * GT * (Cu * Real.log p.N ^ Cu)) *
      (5 * p.gammaStar ^ 3 * p.N ^ (-(4 * p.β))) ≤ (5 * C1 * Cu) * Y := by
    rw [hY]
    have h1 : PC ^ (e1 + 1) * p.gammaStar ^ 3 ≤ PC ^ (e1 + 4) := by
      calc PC ^ (e1 + 1) * p.gammaStar ^ 3 ≤ PC ^ (e1 + 1) * PC ^ 3 :=
            mul_le_mul_of_nonneg_left hγ3le (pow_nonneg hPC0 _)
        _ = PC ^ (e1 + 4) := by rw [← pow_add]
    have h2 : Real.log p.N ^ Cu * p.N ^ (-(4 * p.β)) ≤ Real.log p.N ^ Cw * p.N ^ (-(2 * p.β)) :=
      mul_le_mul hlgCu hN42 (Real.rpow_nonneg hNpos.le _) hlgw0
    have h3 :=
      mul_le_mul h1 h2 (mul_nonneg (Real.rpow_nonneg hlog0 _) (Real.rpow_nonneg hNpos.le _)) hPCe0
    have h4 :=
      mul_le_mul_of_nonneg_left h3
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hC10) hCu0) hX0)
    calc C1 * PC ^ (e1 + 1) * (B.nu κ p.N * GT * (Cu * Real.log p.N ^ Cu)) * (5 * p.gammaStar ^
        3 * p.N ^ (-(4 * p.β)))
        = 5 * C1 * Cu * (B.nu κ p.N * GT) *
          ((PC ^ (e1 + 1) * p.gammaStar ^ 3) * (Real.log p.N ^ Cu * p.N ^ (-(4 * p.β)))) := by ring
      _ ≤ 5 * C1 * Cu * (B.nu κ p.N * GT) *
          (PC ^ (e1 + 4) * (Real.log p.N ^ Cw * p.N ^ (-(2 * p.β)))) := h4
      _ = _ := by ring
  have hC' : Kβ / 2 * Tc ≤ (Kβ / 2 * (3 * Cc) * 2 ^ Mβ * Cw) * Y := by
    refine (mul_le_mul_of_nonneg_left hTcle (by positivity)).trans ?_
    rw [hY]
    have h1 : PC ^ (e1 + 1) ≤ PC ^ (e1 + 4) := pow_le_pow_right₀ hPCge1 (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (mul_nonneg hlgw0 (mul_nonneg hX0 (by positivity : (0 : ℝ) ≤ 2 ^ Mβ))) hN2)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ Kβ / 2 * (3 * Cc) * Cw)
    calc Kβ / 2 * (3 * Cc * PC ^ (e1 + 1) *
        (B.nu κ p.N * GT * 2 ^ Mβ * (Cw * Real.log p.N ^ Cw * p.N ^ (-(2 * p.β)))))
        = Kβ / 2 * (3 * Cc) * Cw *
          (PC ^ (e1 + 1) * (Real.log p.N ^ Cw *
            (B.nu κ p.N * GT * 2 ^ Mβ) * p.N ^ (-(2 * p.β)))) := by
          ring
      _ ≤ Kβ / 2 * (3 * Cc) * Cw *
          (PC ^ (e1 + 4) * (Real.log p.N ^ Cw *
            (B.nu κ p.N * GT * 2 ^ Mβ) * p.N ^ (-(2 * p.β)))) := h3
      _ = _ := by ring
  have hχ' : B.nu κ p.N * GT * p.N ^ (-((2 : ℕ) : ℝ)) * Cχ ≤ Cχ * Y := by
    rw [hY]
    have h1 : p.N ^ (-((2 : ℕ) : ℝ)) ≤ PC ^ (e1 + 4) * Real.log p.N ^ Cw * p.N ^ (-(2 * p.β)) := by
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hPCge1 : 1 ≤ PC ^ (e1 + 4)) hlgw1
      calc p.N ^ (-((2 : ℕ) : ℝ)) ≤ p.N ^ (-(2 * p.β)) := hN22
        _ = 1 * p.N ^ (-(2 * p.β)) := (one_mul _).symm
        _ ≤ (PC ^ (e1 + 4) * Real.log p.N ^ Cw) * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right this hN2
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hX0 hCχ0)
    calc B.nu κ p.N * GT * p.N ^ (-((2 : ℕ) : ℝ)) * Cχ =
          (B.nu κ p.N * GT * Cχ) * p.N ^ (-((2 : ℕ) : ℝ)) := by ring
      _ ≤ (B.nu κ p.N * GT * Cχ) * (PC ^ (e1 + 4) * Real.log p.N ^ Cw * p.N ^ (-(2 * p.β))) := h2
      _ = _ := by ring
  have hfinal := add_le_add (add_le_add (hmain'.trans hM') (hcorrS.trans hC')) (hcχ.trans hχ')
  refine hfinal.trans ?_
  have hsum : (5 * C1 * Cu) * Y + (Kβ / 2 * (3 * Cc) * 2 ^ Mβ * Cw) * Y + Cχ * Y ≤ Ca * Y := by
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hY0
  refine hsum.trans ?_
  rw [hY]
  have hlgCa : Real.log p.N ^ Cw ≤ Real.log p.N ^ Ca :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlgCa hPCe0) (mul_nonneg hX0 hN2)) hCa0
  calc Ca * (PC ^ (e1 + 4) * Real.log p.N ^ Cw * (B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)))
      = Ca * (PC ^ (e1 + 4) * Real.log p.N ^ Cw * ((B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)))) := by
        ring
    _ ≤ Ca * (PC ^ (e1 + 4) * Real.log p.N ^ Ca * ((B.nu κ p.N * GT) * p.N ^ (-(2 * p.β)))) := h1
    _ = _ := by ring

/-- The bump velocity is bounded on the disc of radius `R₀ / 2`, uniformly over admissible nodes. -/
theorem layer_node_census_s_cyl_3_xP5_corr_d (g : RingGeom) {K : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ xc : R2, g.NodeOK xc → ∀ d : R2, ‖d‖ ≤ g.R₀ / 2 → ‖KN K xc χ₀ d‖ ≤ Cχ := by
  obtain ⟨C, hC⟩ := hK.sup_le g.R₀ (by linarith [g.R₀_le, g.r₀_pos])
  have hcont : Continuous χ₀ := hχ.smooth.continuous
  have hcs : HasCompactSupport χ₀ :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport χ₀)
      (hχ.supp.trans Metric.ball_subset_closedBall)
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨max (C * M) 0, le_max_right _ _, fun xc hxc d hd ↦ ?_⟩
  obtain ⟨hs1, hs2, -⟩ := admSrc_comp_sub_node g xc hxc hχ.smooth
    (hχ.supp.trans Metric.ball_subset_closedBall)
  have hsupp : tsupport (fun y ↦ χ₀ (y - xc)) ⊆ Metric.closedBall (0 : R2) g.R₀ := by
    intro y hy
    have hcomp : (fun y ↦ χ₀ (y - xc)) = χ₀ ∘ Homeomorph.subRight xc := by funext z; simp
    have hts : tsupport (fun y ↦ χ₀ (y - xc)) = Homeomorph.subRight xc ⁻¹' tsupport χ₀ := by
      rw [hcomp, tsupport, tsupport, Function.support_comp_eq_preimage, Homeomorph.preimage_closure]
    rw [hts] at hy
    have h1 : y - xc ∈ Metric.closedBall (0 : R2) (g.R₀ / 2) :=
      (hχ.supp.trans Metric.ball_subset_closedBall) (by simpa using hy)
    have h2 : ‖y - xc‖ ≤ g.R₀ / 2 := by simpa using h1
    have h3 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have h4 : ‖y‖ ≤ ‖y - xc‖ + ‖xc‖ := by
      have := norm_add_le (y - xc) xc; rwa [sub_add_cancel] at this
    simpa using (by linarith : ‖y‖ ≤ g.R₀)
  have hIS : IsSmoothSupportedIn (Metric.closedBall (0 : R2) g.R₀) (fun y ↦ χ₀ (y - xc)) :=
    ⟨hs1, hs2, hsupp⟩
  have hx1 : |(xc + d) 1| ≤ ‖xc + d‖ := by
    have := PiLp.norm_apply_le (xc + d) 1; simpa using this
  have hmem : xc + d ∈ Ring3D.halfPlane g.r₀ := by
    change -g.r₀ < (xc + d) 1
    have h3 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have h5 : ‖xc + d‖ ≤ ‖xc‖ + ‖d‖ := norm_add_le _ _
    have := g.R₀_le; have := g.r₀_pos; have := (abs_le.mp hx1).1
    linarith
  have h := hC _ hIS M (fun y ↦ (Real.norm_eq_abs _).symm.le.trans (hM (y - xc))) (xc + d) hmem
  unfold KN
  exact h.trans (le_max_left _ _)

/-- The first iterated derivative has the same variation as the derivative. -/
private theorem layer_node_census_s_cyl_3_aux_iter1 (f : R2 → ℝ) (y : R2) :
    ‖iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 f 0‖ = ‖fderiv ℝ f y - fderiv ℝ f 0‖ := by
  have h : iteratedFDeriv ℝ 1 f y - iteratedFDeriv ℝ 1 f 0 =
      (continuousMultilinearCurryFin1 ℝ R2 ℝ).symm (fderiv ℝ f y - fderiv ℝ f 0) := by
    ext m
    simp [iteratedFDeriv_one_apply]
  rw [h, LinearIsometryEquiv.norm_map]

/-- First-order Taylor bound: if the derivative of `f` moves by at most `L |y|` on the ball of
radius `d`, then `|f δ - f 0 - Df(0) δ| ≤ L d |δ|`. -/
private theorem layer_node_census_s_cyl_3_aux_taylor2 (f : R2 → ℝ) {d L : ℝ}
    (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hdiff : ∀ y : R2, ‖y‖ ≤ d → DifferentiableAt ℝ f y)
    (hlip : ∀ y : R2, ‖y‖ ≤ d → ‖fderiv ℝ f y - fderiv ℝ f 0‖ ≤ L * ‖y‖) :
    ∀ δ : R2, ‖δ‖ ≤ d → |f δ - f 0 - fderiv ℝ f 0 δ| ≤ L * d * ‖δ‖ := by
  intro δ hδ
  set g : R2 → ℝ := fun x ↦ f x - fderiv ℝ f 0 x with hg
  have hconv : Convex ℝ (Metric.closedBall (0 : R2) d) := convex_closedBall 0 d
  have hmem : ∀ y : R2, y ∈ Metric.closedBall (0 : R2) d ↔ ‖y‖ ≤ d := fun y ↦ by norm_num
  have hderiv : ∀ y ∈ Metric.closedBall (0 : R2) d,
      HasFDerivWithinAt g (fderiv ℝ f y - fderiv ℝ f 0) (Metric.closedBall (0 : R2) d) y := by
    intro y hy
    have h1 := (hdiff y ((hmem y).1 hy)).hasFDerivAt
    have h2 := (fderiv ℝ f 0).hasFDerivAt (x := y)
    exact (h1.sub h2).hasFDerivWithinAt
  have hbound : ∀ y ∈ Metric.closedBall (0 : R2) d, ‖fderiv ℝ f y - fderiv ℝ f 0‖ ≤ L * d := by
    intro y hy
    have hy' := (hmem y).1 hy
    exact (hlip y hy').trans (mul_le_mul_of_nonneg_left hy' hL)
  have h := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
    ((hmem 0).2 (by simp [hd])) ((hmem δ).2 hδ)
  simp only [hg, map_zero, sub_zero] at h
  rw [Real.norm_eq_abs] at h
  calc |f δ - f 0 - fderiv ℝ f 0 δ| = |f δ - (fderiv ℝ f 0) δ - f 0| := by ring_nf
    _ ≤ L * d * ‖δ‖ := h

/-- First-order Taylor bound for a component of the packet velocity at offsets `|δ| ≤ d`, from the
displaced site jets. -/
theorem layer_node_census_s_cyl_3_aux_packet_taylor {rg : RingGeom}
    {Kop : (R2 → ℝ) → R2 → R2} {xc : R2}
    {X : R2 → ℝ} {N : ℝ} {l : ℕ} {ϑ : ℝ} {g : R2 → ℝ} {lam B Bθ εK d : ℝ} {nω nv : ℕ}
    (hJ : DisplacedSiteJets rg Kop xc X N l ϑ g lam B Bθ εK d nω nv) (hnv : 2 ≤ nv) (hd : 0 ≤ d)
    (hB : 0 ≤ B) (hNl : 0 ≤ N * l) (hε : 0 ≤ εK) (i : Fin 2)
    (hdiff : ∀ y : R2, ‖y‖ ≤ d →
      DifferentiableAt ℝ (fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x i) y) :
    ∀ δ : R2, ‖δ‖ ≤ d →
      |KN Kop xc (Layer.packet N l X ϑ g) δ i - KN Kop xc (Layer.packet N l X ϑ g) 0 i
          - fderiv ℝ (fun x ↦ KN Kop xc (Layer.packet N l X ϑ g) x i) 0 δ| ≤
        B * ((N * l) + (2 * N * l) ^ 2 * εK) * d * ‖δ‖ := by
  have hL : 0 ≤ B * ((N * l) + (2 * N * l) ^ 2 * εK) := by positivity
  refine layer_node_census_s_cyl_3_aux_taylor2 (fun x ↦
      KN Kop xc (Layer.packet N l X ϑ g) x i) hd hL hdiff ?_
  intro y hy
  rw [← layer_node_census_s_cyl_3_aux_iter1]
  have h := hJ.vel_disp y hy 1 (by omega) i
  simpa using h

/-- `‖Df(x)‖ ≤ |∂_0 f(x)| + |∂_1 f(x)|`. -/
private theorem layer_node_census_s_cyl_3_xL5_grad_le (f : R2 → ℝ) (x : R2) :
    ‖fderiv ℝ f x‖ ≤ |pd 0 f x| + |pd 1 f x| :=
  (fderiv ℝ f x).norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)

/-- The gradient at the node of the vorticity envelopes of pieces `2 ≤ j ≤ M` is at most
`ν l Cr (log N) ^ Cr growth θ_seed`. -/
theorem layer_node_census_s_cyl_3_xL5_r470grad (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr Cr : ℝ, 0 ≤ Cr ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ j, 2 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2),
        ‖fderiv ℝ ((piece Pr p R Nprev j).om.g l q t) 0‖ ≤
          B.nu κ p.N * l * (Cr * Real.log p.N ^ Cr * (R.growth t * p.thetaSeed)) := by
  obtain ⟨Nr, Cr, hCr0, h⟩ := pieceOm_cnorm_le_ring g Pr β Cg hCg 1 le_rfl
  refine ⟨Nr, 2 * Cr, by positivity, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht j hj hjM l q
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hH.gauge.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
    mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hE := h p hpβ hpN R K Nprev hH hA t ht j hj hjM l q
  have hlam1 : Layer.lamPow p 1 * p.N ^ (-(2 * p.β)) = 1 := by
    unfold Layer.lamPow; rw [← Real.rpow_add hNpos]; simp
  rw [mul_assoc (Cr * Real.log p.N ^ Cr * (R.growth t * p.thetaSeed)), hlam1, mul_one] at hE
  have hnn : 0 ≤ B.nu κ p.N * l * (Cr * Real.log p.N ^ Cr * (R.growth t * p.thetaSeed)) :=
    mul_nonneg (mul_nonneg hnu hl0) (mul_nonneg (mul_nonneg hCr0 (Real.rpow_nonneg hlog0 _)) hGT0)
  have hpd : ∀ k : Fin 2, |pd k ((piece Pr p R Nprev j).om.g l q t) 0| ≤
      B.nu κ p.N * l * (Cr * Real.log p.N ^ Cr * (R.growth t * p.thetaSeed)) := by
    intro k
    have := Analysis.abs_iterPartial_le_of_cnorm_le hnn hE [k] (by simp) 0
    exact this
  calc ‖fderiv ℝ ((piece Pr p R Nprev j).om.g l q t) 0‖
      ≤ |pd 0 ((piece Pr p R Nprev j).om.g l q t) 0| +
        |pd 1 ((piece Pr p R Nprev j).om.g l q t) 0| :=
        layer_node_census_s_cyl_3_xL5_grad_le _ _
    _ ≤ _ := add_le_add (hpd 0) (hpd 1)
    _ = B.nu κ p.N * l * ((2 * Cr) * Real.log p.N ^ Cr * (R.growth t * p.thetaSeed)) := by ring
    _ ≤ B.nu κ p.N * l * ((2 * Cr) * Real.log p.N ^ (2 * Cr) * (R.growth t * p.thetaSeed)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hnu hl0)
        apply mul_le_mul_of_nonneg_right _ hGT0
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog (by linarith))
            (by positivity)

/-- The vorticity envelopes of pieces `2 ≤ j ≤ M` at the node are at most
`ν l Cn (log N) ^ Cn growth θ_seed N ^ (-1 + β)`. -/
theorem layer_node_census_s_cyl_3_xL5_nodecol (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr Cn : ℝ, 0 ≤ Cn ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ j, 2 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2),
        |(piece Pr p R Nprev j).om.g l q t 0| ≤
          B.nu κ p.N * l * (Cn * Real.log p.N ^ Cn *
            (R.growth t * p.thetaSeed) * p.N ^ (-1 + p.β)) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  obtain ⟨Nn, hn⟩ := node_column_ring_s_asm_5_aux_main g Pr β Cg
  choose C hC using hn
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Cn : ℝ := ∑ j ∈ Finset.range (Mβ + 1), (if h : 2 ≤ j then max (C j h) 0 else 0) with hCn
  have hterm0 : ∀ j, 0 ≤ (if h : 2 ≤ j then max (C j h) 0 else 0) := fun j ↦ by grind
  have hCn0 : 0 ≤ Cn := Finset.sum_nonneg fun j _ ↦ hterm0 j
  have hCj : ∀ j (h : 2 ≤ j), j ∈ Finset.range (Mβ + 1) → max (C j h) 0 ≤ Cn := by
    intro j h hj
    have h2 := Finset.single_le_sum (f := fun j' ↦ (if h : 2 ≤ j' then max (C j' h) 0 else 0))
      (fun j' _ ↦ hterm0 j') hj
    simp only [h, ↓reduceDIte] at h2
    exact h2
  clear_value Cn
  refine ⟨Nn, Cn, hCn0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA t ht j hj hjM l q
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
    mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hE := (hC j hj p hpβ hpN R K Nprev hH hA (by omega) t ht l q).2
  have hes1 : envScale p R 1 t = R.growth t * p.thetaSeed := by unfold envScale; simp
  rw [hes1] at hE
  have hmem : j ∈ Finset.range (Mβ + 1) := Finset.mem_range.2 (by omega)
  have hkey : C j hj * Real.log p.N ^ C j hj ≤ Cn * Real.log p.N ^ Cn :=
    BoussinesqBlowup.mul_rpow_le_mul_rpow_of_le (hCj j hj hmem) hlog
  refine hE.trans ?_
  have hN1 : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
  exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkey hGT0) hN1)
    (mul_nonneg hnu hl0)

/-- Triangle inequality for the pairing with a finite sum. -/
theorem layer_node_census_s_cyl_3_xL5_inner_sum {ι : Type*} (s : Finset ι) (η : R2) (u : ι → R2) :
    |inner ℝ η (∑ i ∈ s, u i)| ≤ ∑ i ∈ s, |inner ℝ η (u i)| := by
  rw [inner_sum]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Pairing with a vector of norm at most 1 is at most the norm. -/
theorem layer_node_census_s_cyl_3_xL5_inner_le {η : R2} (hη : ‖η‖ ≤ 1)
    (w : R2) : |inner ℝ η w| ≤ ‖w‖ := by
  calc |inner ℝ η w| ≤ ‖η‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hη (norm_nonneg _)
    _ = ‖w‖ := one_mul _

/-- Exponent comparisons for `N ≥ 1` and `0 < β ≤ 1/80` used in the node census. -/
private theorem layer_node_census_s_cyl_3_xL5_expo {N β : ℝ} (hN : 1 ≤ N) (hβ0 : 0 < β)
    (hβ : β ≤ 1 / 80) :
    N ^ (-3 + 4 * β) ≤ N ^ (-2 : ℝ) ∧ N ^ (8 * β - 3) ≤ N ^ (2 * β - 1) ∧ N ^ (8 * β - 1) ≤ N ∧
    N ^ (-1 + β) * N ^ (-2 : ℝ) ≤ N ^ (-2 : ℝ) ∧ N ^ (4 * β - 3) ≤ N ^ (-2 : ℝ) ∧
    N ^ (8 * β - 3) ≤ N ^ (-2 : ℝ) ∧
    1 ≤ N ^ (2 * β) := by
  have hN0 : 0 < N := by linarith
  refine ⟨Real.rpow_le_rpow_of_exponent_le hN (by linarith),
      Real.rpow_le_rpow_of_exponent_le hN (by linarith), ?_,
    ?_, Real.rpow_le_rpow_of_exponent_le hN (by linarith),
      Real.rpow_le_rpow_of_exponent_le hN (by linarith),
    Real.one_le_rpow hN (by linarith)⟩
  · conv_rhs => rw [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  · rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- The velocity tail with `K = 3` is between 0 and `2 G⁴ N ^ (8β - 3)`. -/
theorem layer_node_census_s_cyl_3_xL5_epsK {N β G : ℝ} {l : ℕ} (hN : 1 ≤ N)
    (hG : 1 ≤ G) (hl : 1 ≤ l) :
    0 ≤ (2 * N * l) * ((N ^ (2 * β) * G) / (N * l)) ^ (3 + 1) ∧
    (2 * N * l) * ((N ^ (2 * β) * G) / (N * l)) ^ (3 + 1) ≤ 2 * G ^ 4 * N ^ (8 * β - 3) := by
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  refine ⟨by positivity, ?_⟩
  have hid : (2 * N * l) * ((N ^ (2 * β) * G) / (N * l)) ^ (3 + 1) =
      2 * (N ^ (2 * β) * G) ^ 4 / (N * l) ^ 3 := by
    grind
  rw [hid]
  have h4 : (N ^ (2 * β)) ^ (4 : ℕ) = N ^ (8 * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
  have ha4 : (N ^ (2 * β) * G) ^ 4 = N ^ (8 * β) * G ^ 4 := by rw [mul_pow, h4]
  have hden : N ^ 3 ≤ (N * l) ^ 3 := by
    rw [mul_pow]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1)
  have hN3 : (0 : ℝ) < N ^ 3 := by positivity
  calc 2 * (N ^ (2 * β) * G) ^ 4 / (N * l) ^ 3 ≤ 2 * (N ^ (2 * β) * G) ^ 4 / N ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) hN3 hden
    _ = 2 * G ^ 4 * (N ^ (8 * β) * (N ^ 3)⁻¹) := by rw [ha4]; ring
    _ = 2 * G ^ 4 * N ^ (8 * β - 3) := by
        have hp : N ^ (8 * β - 3) = N ^ (8 * β) / N ^ (3 : ℕ) := by cas
        rw [hp, div_eq_mul_inv]

/-- Arithmetic of the displaced velocity bound, ending in `26 Bm PC G⁴ lmax² Lr² N ^ (-2)`. -/
theorem layer_node_census_s_cyl_3_xL5_disp_arith
    {N β G PC Lr Bv Bm lmax ρ ρ' hess r0i ar : ℝ} {l : ℕ}
    (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (hG : 1 ≤ G) (hPC : 1 ≤ PC) (hLr : 1 ≤ Lr)
    (hBv0 : 0 ≤ Bv) (hBv : Bv ≤ Bm) (hl : 1 ≤ l) (hlmax : (l : ℝ) ≤ lmax)
    (hρ'0 : 0 ≤ ρ') (hρ' : ρ' ≤ ρ) (har2 : 2 * ar + 3 ≤ 0) (hρ : ρ ≤ Lr * N ^ ar)
    (hhess0 : 0 ≤ hess) (hhess : hess ≤ 4 * PC) (hr0 : 0 ≤ r0i) (hr : r0i ≤ G) :
    Bv * ((N ^ (2 * β) * G + hess + r0i) / (N * l) +
      (2 * N * l) * ((N ^ (2 * β) * G) / (N * l)) ^ (3 + 1)) * ρ' +
      2 *
        (Bv * ((N * l) + (2 * N * l) ^ 2 *
          ((2 * N * l) * ((N ^ (2 * β) * G) / (N * l)) ^ (3 + 1))) * ρ * ρ')
    ≤ 26 * Bm * PC * G ^ 4 * lmax ^ 2 * Lr ^ 2 * N ^ (-2 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlmax1 : 1 ≤ lmax := hl1.trans hlmax
  have hNl : 0 < N * l := by positivity
  obtain ⟨_, e83, e81, -, -, -, e2b⟩ := layer_node_census_s_cyl_3_xL5_expo hN hβ0 hβ
  obtain ⟨hε0, hε⟩ := layer_node_census_s_cyl_3_xL5_epsK (β := β) hN hG hl
  set εK := (2 * N * l) * ((N ^ (2 * β) * G) / (N * l)) ^ (3 + 1) with hεK
  have hG4 : 1 ≤ G ^ 4 := one_le_pow₀ hG
  have hG4' : G ≤ G ^ 4 := by
    calc G = G ^ 1 := (pow_one G).symm
      _ ≤ G ^ 4 := pow_le_pow_right₀ hG (by norm_num)
  have hnum : N ^ (2 * β) * G + hess + r0i ≤ 6 * PC * G * N ^ (2 * β) := by
    have h1 : hess ≤ 4 * PC * G * N ^ (2 * β) := by
      calc hess ≤ 4 * PC := hhess
        _ = 4 * PC * 1 * 1 := by ring
        _ ≤ 4 * PC * G * N ^ (2 * β) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hG (by positivity)) e2b zero_le_one (by positivity)
    have h2 : r0i ≤ PC * G * N ^ (2 * β) := by
      calc r0i ≤ G := hr
        _ = 1 * G * 1 := by ring
        _ ≤ PC * G * N ^ (2 * β) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hPC (by positivity)) e2b zero_le_one
              (by positivity)
    have h3 : N ^ (2 * β) * G ≤ PC * G * N ^ (2 * β) := by
      calc N ^ (2 * β) * G = 1 * G * N ^ (2 * β) := by ring
        _ ≤ PC * G * N ^ (2 * β) := by gcongr
    linarith
  have hfrac : (N ^ (2 * β) * G + hess + r0i) / (N * l) ≤ 6 * PC * G * (N ^ (2 * β) / N) := by
    rw [div_le_iff₀ hNl]
    calc N ^ (2 * β) * G + hess + r0i ≤ 6 * PC * G * N ^ (2 * β) := hnum
      _ = 6 * PC * G * (N ^ (2 * β) / N) * (N * 1) := by field_simp
      _ ≤ 6 * PC * G * (N ^ (2 * β) / N) * (N * l) := by gcongr
  have hq : N ^ (2 * β) / N = N ^ (2 * β - 1) := by cas
  rw [hq] at hfrac
  have hρ0 : 0 ≤ ρ := hρ'0.trans hρ'
  have hρ'b : ρ' ≤ Lr * N ^ ar := hρ'.trans hρ
  have hA1 : (N ^ (2 * β) * G + hess + r0i) / (N * l) + εK ≤ 8 * PC * G ^ 4 * N ^ (2 * β - 1) := by
    have h1 : 6 * PC * G * N ^ (2 * β - 1) ≤ 6 * PC * G ^ 4 * N ^ (2 * β - 1) := by gcongr
    have h2 : εK ≤ 2 * PC * G ^ 4 * N ^ (2 * β - 1) := by
      calc εK ≤ 2 * G ^ 4 * N ^ (8 * β - 3) := hε
        _ ≤ 2 * G ^ 4 * N ^ (2 * β - 1) := by gcongr
        _ = 2 * 1 * G ^ 4 * N ^ (2 * β - 1) := by ring
        _ ≤ 2 * PC * G ^ 4 * N ^ (2 * β - 1) := by gcongr
    linarith
  have hT1 : Bv * ((N ^ (2 * β) * G + hess + r0i) / (N * l) + εK) * ρ' ≤
      8 * Bm * PC * G ^ 4 * Lr * (N ^ (2 * β - 1) * N ^ ar) := by
    have h0 : 0 ≤ (N ^ (2 * β) * G + hess + r0i) / (N * l) + εK := by positivity
    calc Bv * ((N ^ (2 * β) * G + hess + r0i) / (N * l) + εK) * ρ'
        ≤ Bm * (8 * PC * G ^ 4 * N ^ (2 * β - 1)) * (Lr * N ^ ar) :=
          mul_le_mul (mul_le_mul hBv hA1 h0 (hBv0.trans hBv)) hρ'b hρ'0 (by
            have := hBv0.trans hBv; positivity)
      _ = _ := by ring
  have hexp1 : N ^ (2 * β - 1) * N ^ ar ≤ N ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hA2 : (N * l) + (2 * N * l) ^ 2 * εK ≤ 9 * G ^ 4 * lmax * N := by
    have h1 : (N * (l : ℝ)) ≤ G ^ 4 * lmax * N := by
      calc N * (l : ℝ) ≤ N * lmax := by gcongr
        _ = 1 * lmax * N := by ring
        _ ≤ G ^ 4 * lmax * N := by gcongr
    have h2 : (2 * N * l) ^ 2 * εK ≤ 8 * G ^ 4 * lmax * N := by
      have hid : (2 * N * l) * ((N ^ (2 * β) * G) / (N * l)) ^ (3 + 1) =
          2 * (N ^ (2 * β) * G) ^ 4 / (N * l) ^ 3 := by
        grind
      have h4 : (N ^ (2 * β)) ^ (4 : ℕ) = N ^ (8 * β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
      have hstep : (2 * N * l) ^ 2 * εK = 8 * (N ^ (8 * β) * G ^ 4) / (N * l) := by grind
      rw [hstep, div_le_iff₀ hNl]
      have h81 : N ^ (8 * β) ≤ N * N := by
        calc N ^ (8 * β) ≤ N ^ (8 * β - 1) * N := by
              rw [show N ^ (8 * β - 1) * N =
                  N ^ (8 * β - 1) * N ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hN0]
              ring_nf; exact le_rfl
          _ ≤ N * N := by gcongr
      calc 8 * (N ^ (8 * β) * G ^ 4) ≤ 8 * ((N * N) * G ^ 4) := by gcongr
        _ = 8 * G ^ 4 * 1 * N * (N * 1) := by ring
        _ ≤ 8 * G ^ 4 * lmax * N * (N * l) := by gcongr
    linarith
  have hT2 : 2 * (Bv * ((N * l) + (2 * N * l) ^ 2 * εK) * ρ * ρ') ≤
      18 * Bm * G ^ 4 * lmax * Lr ^ 2 * (N * (N ^ ar * N ^ ar)) := by
    have h0 : 0 ≤ (N * l) + (2 * N * l) ^ 2 * εK := by positivity
    have h1 : Bv * ((N * l) + (2 * N * l) ^ 2 * εK) ≤ Bm * (9 * G ^ 4 * lmax * N) :=
      mul_le_mul hBv hA2 h0 (hBv0.trans hBv)
    have h2 : ρ * ρ' ≤ (Lr * N ^ ar) * (Lr * N ^ ar) := mul_le_mul hρ hρ'b hρ'0 (by positivity)
    have h3 := mul_le_mul h1 h2 (mul_nonneg hρ0 hρ'0) (by have := hBv0.trans hBv; positivity)
    calc 2 * (Bv * ((N * l) + (2 * N * l) ^ 2 * εK) * ρ * ρ') =
          2 * ((Bv * ((N * l) + (2 * N * l) ^ 2 * εK)) * (ρ * ρ')) := by ring
      _ ≤ 2 * ((Bm * (9 * G ^ 4 * lmax * N)) * ((Lr * N ^ ar) * (Lr * N ^ ar))) := by gcongr
      _ = _ := by ring
  have hexp2 : N * (N ^ ar * N ^ ar) ≤ N ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hN0, show N * N ^ (ar + ar) = N ^ (1 : ℝ) * N ^ (ar + ar) by
      rw [Real.rpow_one], ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hBm0 : 0 ≤ Bm := hBv0.trans hBv
  have f1 : 8 * Bm * PC * G ^ 4 * Lr * (N ^ (2 * β - 1) * N ^ ar) ≤
      8 * Bm * PC * G ^ 4 * Lr * N ^ (-2 : ℝ) :=
    mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have f2 : 18 * Bm * G ^ 4 * lmax * Lr ^ 2 * (N * (N ^ ar * N ^ ar)) ≤
      18 * Bm * G ^ 4 * lmax * Lr ^ 2 * N ^ (-2 : ℝ) :=
    mul_le_mul_of_nonneg_left hexp2 (by positivity)
  have g1 : 8 * Bm * PC * G ^ 4 * Lr * N ^ (-2 : ℝ) ≤ 8 * Bm * PC * G ^ 4 * lmax ^ 2 * Lr ^ 2 *
      N ^ (-2 : ℝ) := by
    have a1 : Lr ≤ lmax ^ 2 * Lr ^ 2 := by
      calc Lr = 1 * (Lr * 1) := by ring
        _ ≤ lmax ^ 2 * (Lr * Lr) := by gcongr; exact one_le_pow₀ hlmax1
        _ = lmax ^ 2 * Lr ^ 2 := by ring
    calc 8 * Bm * PC * G ^ 4 * Lr * N ^ (-2 : ℝ) =
          (8 * Bm * PC * G ^ 4 * N ^ (-2 : ℝ)) * Lr := by ring
      _ ≤ (8 * Bm * PC * G ^ 4 * N ^ (-2 : ℝ)) * (lmax ^ 2 * Lr ^ 2) := by gcongr
      _ = _ := by ring
  have g2 : 18 * Bm * G ^ 4 * lmax * Lr ^ 2 * N ^ (-2 : ℝ) ≤
      18 * Bm * PC * G ^ 4 * lmax ^ 2 * Lr ^ 2 * N ^ (-2 : ℝ) := by
    have a1 : lmax ≤ PC * lmax ^ 2 := by
      calc lmax = 1 * (lmax * 1) := by ring
        _ ≤ PC * (lmax * lmax) := by gcongr
        _ = PC * lmax ^ 2 := by ring
    calc 18 * Bm * G ^ 4 * lmax * Lr ^ 2 * N ^ (-2 : ℝ) =
          (18 * Bm * G ^ 4 * Lr ^ 2 * N ^ (-2 : ℝ)) * lmax := by ring
      _ ≤ (18 * Bm * G ^ 4 * Lr ^ 2 * N ^ (-2 : ℝ)) * (PC * lmax ^ 2) := by gcongr
      _ = _ := by ring
  linarith [hT1, hT2, f1, f2, g1, g2]

/-- Arithmetic of the node velocity bound, ending in `(A1 + 6 A2 + 8 A3 lmax) PC G⁴ X N ^ (-2)`. -/
theorem layer_node_census_s_cyl_3_xL5_v0_arith
    {N β G PC X lmax A1 A2 A3 gradb g0 G0 hess r0i : ℝ} {l : ℕ}
    (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (hG : 1 ≤ G) (hPC : 1 ≤ PC) (hX : 0 ≤ X)
    (hl : 1 ≤ l) (hlmax : (l : ℝ) ≤ lmax) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3)
    (hgrad : gradb ≤ X * l * A1) (hg0 : g0 ≤ X * l * A2 * N ^ (-1 + β))
    (hG0 : G0 ≤ X * l * A3)
    (hhess0 : 0 ≤ hess) (hhess : hess ≤ 4 * PC) (hr0 : 0 ≤ r0i) (hr : r0i ≤ G) :
    (gradb + g0 * (hess + r0i + 1)) / (N * l) ^ 2 +
        G0 * ((N ^ (2 * β) * G) / (N * l)) * ((N ^ (2 * β) * G + hess + r0i) / (N * l) ^ 2) +
        G0 * ((2 * N * l) * ((N ^ (2 * β) * G) / (N * l)) ^ (3 + 1))
      ≤ (A1 + 6 * A2 + 8 * A3 * lmax) * PC * G ^ 4 * (X * N ^ (-2 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlmax1 : 1 ≤ lmax := hl1.trans hlmax
  have hNl : 0 < N * l := by positivity
  obtain ⟨_, _, _, e1b, e43, e83', e2b⟩ := layer_node_census_s_cyl_3_xL5_expo hN hβ0 hβ
  obtain ⟨hε0, hε⟩ := layer_node_census_s_cyl_3_xL5_epsK (β := β) hN hG hl
  set εK := (2 * N * l) * ((N ^ (2 * β) * G) / (N * l)) ^ (3 + 1)
  have hG4 : 1 ≤ G ^ 4 := one_le_pow₀ hG
  have hG24 : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ hG (by norm_num)
  have hG14 : G ≤ G ^ 4 := by calc G = G ^ 1 := (pow_one G).symm
    _ ≤ G ^ 4 := pow_le_pow_right₀ hG (by norm_num)
  have hN2eq : N ^ (-2 : ℝ) = 1 / N ^ 2 := by norm_num
  have hinvsq : 1 / (N * l) ^ 2 ≤ N ^ (-2 : ℝ) / l := by
    have hl2 : 1 / (l : ℝ) ^ 2 ≤ 1 / l :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    calc 1 / (N * l) ^ 2 = (1 / N ^ 2) * (1 / (l : ℝ) ^ 2) := by rw [mul_pow]; field_simp
      _ ≤ (1 / N ^ 2) * (1 / l) := by gcongr
      _ = N ^ (-2 : ℝ) / l := by rw [hN2eq]; ring
  have t1 : gradb / (N * l) ^ 2 ≤ A1 * (X * N ^ (-2 : ℝ)) := by
    calc gradb / (N * l) ^ 2 = gradb * (1 / (N * l) ^ 2) := by ring
      _ ≤ (X * l * A1) * (N ^ (-2 : ℝ) / l) :=
        mul_le_mul hgrad hinvsq (by positivity) (by positivity)
      _ = A1 * (X * N ^ (-2 : ℝ)) := by field_simp
  have hco : hess + r0i + 1 ≤ 6 * PC * G := by nlinarith
  have t2 : g0 * (hess + r0i + 1) / (N * l) ^ 2 ≤ 6 * A2 * PC * G * (X * N ^ (-2 : ℝ)) := by
    have h1 : g0 * (hess + r0i + 1) ≤ (X * l * A2 * N ^ (-1 + β)) * (6 * PC * G) :=
      mul_le_mul hg0 hco (by positivity) (by positivity)
    calc g0 * (hess + r0i + 1) / (N * l) ^ 2 = g0 * (hess + r0i + 1) * (1 / (N * l) ^ 2) := by ring
      _ ≤ (X * l * A2 * N ^ (-1 + β)) * (6 * PC * G) * (N ^ (-2 : ℝ) / l) :=
        mul_le_mul h1 hinvsq (by positivity) (by positivity)
      _ = 6 * A2 * PC * G * X * (N ^ (-1 + β) * N ^ (-2 : ℝ)) * ((l : ℝ) / l) := by ring
      _ ≤ 6 * A2 * PC * G * X * N ^ (-2 : ℝ) * 1 := by
          apply mul_le_mul _ (le_of_eq (div_self (by positivity))) (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left e1b (by positivity)
      _ = _ := by ring
  have hq : (N ^ (2 * β) * G) / (N * l) ≤ G * N ^ (2 * β - 1) := by
    rw [div_le_iff₀ hNl]
    have : N ^ (2 * β) = N ^ (2 * β - 1) * N := by
      rw [show N ^ (2 * β - 1) * N =
          N ^ (2 * β - 1) * N ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hN0]; ring_nf
    rw [this]
    calc N ^ (2 * β - 1) * N * G = G * N ^ (2 * β - 1) * (N * 1) := by ring
      _ ≤ G * N ^ (2 * β - 1) * (N * l) := by gcongr
  have hnum : N ^ (2 * β) * G + hess + r0i ≤ 6 * PC * G * N ^ (2 * β) := by
    have h1 : hess ≤ 4 * PC * G * N ^ (2 * β) := by
      calc hess ≤ 4 * PC := hhess
        _ = 4 * PC * 1 * 1 := by ring
        _ ≤ 4 * PC * G * N ^ (2 * β) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hG (by positivity)) e2b zero_le_one (by positivity)
    have h2 : r0i ≤ PC * G * N ^ (2 * β) := by
      calc r0i ≤ G := hr
        _ = 1 * G * 1 := by ring
        _ ≤ PC * G * N ^ (2 * β) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hPC (by positivity)) e2b zero_le_one
              (by positivity)
    have h3 : N ^ (2 * β) * G ≤ PC * G * N ^ (2 * β) := by
      calc N ^ (2 * β) * G = 1 * G * N ^ (2 * β) := by ring
        _ ≤ PC * G * N ^ (2 * β) := by gcongr
    linarith
  have hfr2 : (N ^ (2 * β) * G + hess + r0i) / (N * l) ^ 2 ≤
      6 * PC * G * N ^ (2 * β) * N ^ (-2 : ℝ) := by
    calc (N ^ (2 * β) * G + hess + r0i) / (N * l) ^ 2 =
          (N ^ (2 * β) * G + hess + r0i) * (1 / (N * l) ^ 2) := by ring
      _ ≤ (6 * PC * G * N ^ (2 * β)) * (N ^ (-2 : ℝ) / l) :=
        mul_le_mul hnum hinvsq (by positivity) (by positivity)
      _ ≤ (6 * PC * G * N ^ (2 * β)) * (N ^ (-2 : ℝ) / 1) := by gcongr
      _ = _ := by ring
  have t3 : G0 * ((N ^ (2 * β) * G) / (N * l)) * ((N ^ (2 * β) * G + hess + r0i) / (N * l) ^ 2) ≤
      6 * A3 * PC * G ^ 2 * lmax * (X * N ^ (-2 : ℝ)) := by
    have h1 := mul_le_mul (mul_le_mul hG0 hq (by positivity) (by positivity)) hfr2 (by positivity)
        (by positivity)
    refine h1.trans ?_
    have hexp : N ^ (2 * β - 1) * (N ^ (2 * β) * N ^ (-2 : ℝ)) ≤ N ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      have : 2 * β - 1 + (2 * β + -2) = 4 * β - 3 := by ring
      rw [this]; exact e43
    calc X * l * A3 * (G * N ^ (2 * β - 1)) * (6 * PC * G * N ^ (2 * β) * N ^ (-2 : ℝ))
        = 6 * A3 * PC * G ^ 2 * l * X * (N ^ (2 * β - 1) * (N ^ (2 * β) * N ^ (-2 : ℝ))) := by ring
      _ ≤ 6 * A3 * PC * G ^ 2 * lmax * X * N ^ (-2 : ℝ) := by gcongr
      _ = _ := by ring
  have t4 : G0 * εK ≤ 2 * A3 * G ^ 4 * lmax * (X * N ^ (-2 : ℝ)) := by
    have h1 := mul_le_mul hG0 hε hε0 (by positivity)
    refine h1.trans ?_
    calc X * l * A3 * (2 * G ^ 4 * N ^ (8 * β - 3)) =
          2 * A3 * G ^ 4 * l * X * N ^ (8 * β - 3) := by ring
      _ ≤ 2 * A3 * G ^ 4 * lmax * X * N ^ (-2 : ℝ) := by gcongr
      _ = _ := by ring
  have hXN : 0 ≤ X * N ^ (-2 : ℝ) := by positivity
  have c1 : A1 * (X * N ^ (-2 : ℝ)) ≤ A1 * PC * G ^ 4 * (X * N ^ (-2 : ℝ)) := by
    have : A1 ≤ A1 * PC * G ^ 4 := by
      calc A1 = A1 * 1 * 1 := by ring
        _ ≤ A1 * PC * G ^ 4 := by gcongr
    exact mul_le_mul_of_nonneg_right this hXN
  have c2 : 6 * A2 * PC * G * (X * N ^ (-2 : ℝ)) ≤
      6 * A2 * PC * G ^ 4 * (X * N ^ (-2 : ℝ)) := by gcongr
  have c3 : 6 * A3 * PC * G ^ 2 * lmax * (X * N ^ (-2 : ℝ)) ≤
      6 * A3 * lmax * PC * G ^ 4 * (X * N ^ (-2 : ℝ)) := by
    calc 6 * A3 * PC * G ^ 2 * lmax * (X * N ^ (-2 : ℝ)) =
          6 * A3 * lmax * PC * G ^ 2 * (X * N ^ (-2 : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have c4 : 2 * A3 * G ^ 4 * lmax * (X * N ^ (-2 : ℝ)) ≤
      2 * A3 * lmax * PC * G ^ 4 * (X * N ^ (-2 : ℝ)) := by
    calc 2 * A3 * G ^ 4 * lmax * (X * N ^ (-2 : ℝ)) =
          2 * A3 * lmax * 1 * G ^ 4 * (X * N ^ (-2 : ℝ)) := by ring
      _ ≤ 2 * A3 * lmax * PC * G ^ 4 * (X * N ^ (-2 : ℝ)) := by gcongr
  have hsplit : (gradb + g0 * (hess + r0i + 1)) / (N * l) ^ 2 = gradb / (N * l) ^ 2 +
      g0 * (hess + r0i + 1) / (N * l) ^ 2 := by
    ring
  rw [hsplit]
  have hR : (A1 + 6 * A2 + 8 * A3 * lmax) * PC * G ^ 4 * (X * N ^ (-2 : ℝ)) =
      A1 * PC * G ^ 4 * (X * N ^ (-2 : ℝ)) + 6 * A2 * PC * G ^ 4 * (X * N ^ (-2 : ℝ)) +
        6 * A3 * lmax * PC * G ^ 4 * (X * N ^ (-2 : ℝ)) + 2 * A3 * lmax * PC * G ^ 4 *
          (X * N ^ (-2 : ℝ)) := by ring
  linarith only [t1, t2, t3, t4, c1, c2, c3, c4, hR]

end EulerBlowup.Ring.Layer
