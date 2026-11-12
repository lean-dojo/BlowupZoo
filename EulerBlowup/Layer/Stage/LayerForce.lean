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
import BoussinesqBlowup.Layer.Strain
import EulerBlowup.Layer.Recipe.QuadPres
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.Layer.Stage.Residual
import CAS.CEGA
import BoussinesqBlowup.Layer.Stage.StageProposition.Force

/-!
# Proposition 4.9 (ii): the layer force is small

The layer forces `FlayerGam` and `FlayerOm` are small in the norm of the layer during the whole
stage (`cnorm_layer_force_le_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The velocity law of a finite sum of admissible sources is the sum of the velocities, and the sum
is admissible. -/
private theorem prop49_ii_ring_s_pot_7_aux_Ksum {r₀ : ℝ} {K : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts r₀ K)
    (n : ℕ) (f : ℕ → R2 → ℝ) (hf : ∀ i < n, Ring3D.AdmSrc r₀ (f i)) :
    K (fun y ↦ ∑ i ∈ Finset.range n, f i y) = (fun x ↦ ∑ i ∈ Finset.range n, K (f i) x) ∧
      Ring3D.AdmSrc r₀ (fun y ↦ ∑ i ∈ Finset.range n, f i y) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine ⟨?_, admSrc_zero r₀⟩
    have h := hK.linear 0 0 0 0 (admSrc_zero r₀)
        (admSrc_zero r₀)
    simp only [smul_zero, add_zero] at h
    funext x
    change K 0 x = 0
    have := congrFun h x
    simpa using this
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
    have hfn := hf n (Nat.lt_succ_self n)
    have hlin := hK.linear (f n) (fun y ↦ ∑ i ∈ Finset.range n, f i y) 1 1 hfn ih2
    have hadm := admSrc_smul_add_smul hfn ih2 1 1
    simp only [one_smul] at hlin hadm
    have hfun : (fun y ↦ ∑ i ∈ Finset.range (n + 1), f i y) = f n + fun y ↦
        ∑ i ∈ Finset.range n, f i y := by
      funext y; simp [Finset.sum_range_succ, add_comm]
    rw [hfun]
    refine ⟨?_, hadm⟩
    rw [hlin, ih1]
    funext x
    simp [Finset.sum_range_succ, add_comm]

/-- For an admissible node and `ρ + R₀ / 2 < r₀`, the half-plane `r > 0` of offsets is open and
contains the closed ball of radius `ρ`. -/
private theorem prop49_ii_ring_s_pot_7_aux_half (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc) (ρ : ℝ)
    (hρ : ρ + g.R₀ / 2 < g.r₀) :
    IsOpen (halfPlaneN g xc) ∧ Metric.closedBall (0 : R2) ρ ⊆ halfPlaneN g xc ∧
      ∀ x ∈ Metric.closedBall (0 : R2) ρ, -g.r₀ < (xc + x) 1 := by
  have hopen : IsOpen (halfPlaneN g xc) := by
    have hc : Continuous fun x : R2 ↦ g.radN xc x := by
      unfold RingGeom.radN RingGeom.rad Ring3D.rr
      fun_prop
    exact isOpen_lt continuous_const hc
  have key : ∀ x ∈ Metric.closedBall (0 : R2) ρ, -g.r₀ < (xc + x) 1 := by
    intro x hx
    have h1 : ‖x‖ ≤ ρ := by simpa using hx
    have h2 : ‖xc‖ ≤ g.R₀ / 2 := hxc
    have h3 : |(xc + x) 1| ≤ ‖xc + x‖ := by
      have := PiLp.norm_apply_le (xc + x) 1; simpa using this
    have h4 : ‖xc + x‖ ≤ ‖xc‖ + ‖x‖ := norm_add_le _ _
    have := (abs_le.mp h3).1
    linarith
  refine ⟨hopen, fun x hx ↦ ?_, key⟩
  change 0 < g.radN xc x
  unfold RingGeom.radN RingGeom.rad Ring3D.rr
  linarith [key x hx]

/-- A smooth function supported in the closed ball of radius `ρ` with `ρ + R₀ / 2 < r₀`, translated
to an admissible node, is admissible. -/
private theorem prop49_ii_ring_s_pot_7_aux_shift (g : RingGeom) (xc : R2)
    (hxc : g.NodeOK xc) {f : R2 → ℝ}
    (hf : ContDiff ℝ ∞ f) {ρ : ℝ} (hρ : ρ + g.R₀ / 2 < g.r₀)
    (hft : tsupport f ⊆ Metric.closedBall (0 : R2) ρ) :
    Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - xc)) := by
  have hcomp : (fun y ↦ f (y - xc)) = f ∘ Homeomorph.subRight xc := by rfl
  have hfc : HasCompactSupport f :=
    (isCompact_closedBall (0 : R2) ρ).of_isClosed_subset (isClosed_tsupport f) hft
  have hts : tsupport (fun y ↦ f (y - xc)) = Homeomorph.subRight xc ⁻¹' tsupport f := by
    rw [hcomp, tsupport, tsupport, Function.support_comp_eq_preimage, Homeomorph.preimage_closure]
  refine ⟨hf.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
  · rw [hcomp]; exact hfc.comp_homeomorph _
  · intro y hy
    rw [hts] at hy
    have h1 : y - xc ∈ Metric.closedBall (0 : R2) ρ := hft (by simpa using hy)
    have := (prop49_ii_ring_s_pot_7_aux_half g xc hxc ρ hρ).2.2 (y - xc) h1
    change -g.r₀ < y 1
    simpa using this

/-- The recentred velocity law of an admissible source is smooth on the half-plane `r > 0`. -/
private theorem prop49_ii_ring_s_pot_0_aux_Ksmooth (g : RingGeom) {K : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ K) (xc : R2) {f : R2 → ℝ}
    (hf : Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - xc)))
    (i : Fin 2) : ContDiffOn ℝ ∞ (fun x ↦ KN K xc f x i) (halfPlaneN g xc) := by
  have hs := hK.smooth _ hf
  have hmaps : Set.MapsTo (fun x : R2 ↦ xc + x) (halfPlaneN g xc) (Ring3D.halfPlane g.r₀) := by
    intro x hx
    change -g.r₀ < (xc + x) 1
    have : 0 < g.radN xc x := hx
    unfold RingGeom.radN RingGeom.rad Ring3D.rr at this
    linarith
  have hc : ContDiffOn ℝ ∞ (fun x : R2 ↦ K (fun y ↦ f (y - xc)) (xc + x)) (halfPlaneN g xc) :=
    hs.comp (contDiff_const.add contDiff_id).contDiffOn hmaps
  unfold KN
  exact ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hc)

/-- Triangle inequality for the `C^n` norm on an open set. -/
private theorem prop49_ii_ring_s_pot_7_aux_cnadd {S : Set R2} (hS : IsOpen S) {n : ℕ} {f h : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) (hh : ContDiffOn ℝ ∞ h S) :
    Analysis.cnormOn S n (fun x ↦ f x + h x) ≤ Analysis.cnormOn S n f + Analysis.cnormOn S n h := by
  rcases eq_or_ne (Analysis.cnormOn S n f) ⊤ with hft | hft
  · rw [hft, top_add]; exact le_top
  rcases eq_or_ne (Analysis.cnormOn S n h) ⊤ with hht | hht
  · rw [hht, add_top]; exact le_top
  have e1 : Analysis.cnormOn S n f = ENNReal.ofReal (Analysis.cnormOn S n f).toReal :=
    (ENNReal.ofReal_toReal hft).symm
  have e2 : Analysis.cnormOn S n h = ENNReal.ofReal (Analysis.cnormOn S n h).toReal :=
    (ENNReal.ofReal_toReal hht).symm
  have := BoussinesqBlowup.Evolution.cnormOn_add_le hS hf hh ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg e1.le e2.le
  rw [e1, e2, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact this

/-- Triangle inequality for the `C^n` norm of a finite sum on an open set. -/
private theorem prop49_ii_ring_s_pot_7_aux_cnsum {S : Set R2} (hS : IsOpen S) (n : ℕ)
    (F : ℕ → R2 → ℝ) :
    ∀ m : ℕ, (∀ i < m, ContDiffOn ℝ ∞ (F i) S) →
      Analysis.cnormOn S n (fun x ↦ ∑ i ∈ Finset.range m, F i x) ≤ ∑ i ∈ Finset.range m,
        Analysis.cnormOn S n (F i)
  | 0, _ => by
      simp only [Finset.range_zero, Finset.sum_empty, nonpos_iff_eq_zero]
      exact le_antisymm ((Analysis.cnormOn_mono_set (Set.subset_univ S) n _).trans
        (by rw [Analysis.cnormOn_univ, Analysis.cnorm_zero])) bot_le
  | m + 1, hF => by
      simp only [Finset.sum_range_succ]
      have hSm : ContDiffOn ℝ ∞ (fun x ↦ ∑ i ∈ Finset.range m, F i x) S :=
        ContDiffOn.sum fun i hi ↦ hF i (by simp only [Finset.mem_range] at hi; omega)
      exact (prop49_ii_ring_s_pot_7_aux_cnadd hS hSm (hF m (by omega))).trans
        (add_le_add (prop49_ii_ring_s_pot_7_aux_cnsum hS n F m fun i hi ↦ hF i (by omega)) le_rfl)

/-- Triangle inequality for the vector `C^m` norm of a finite sum on an open set. -/
private theorem prop49_ii_ring_s_pot_7_aux_vsum {S : Set R2} (hS : IsOpen S) (m : ℕ)
    (V : ℕ → R2 → R2) (n : ℕ)
    (hV : ∀ i < n, ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ V i x k) S) :
    cnormVOn S m (fun x ↦ ∑ i ∈ Finset.range n, V i x) ≤ ∑ i ∈ Finset.range n,
      cnormVOn S m (V i) := by
  have hk : ∀ k : Fin 2, (fun x ↦ (∑ i ∈ Finset.range n, V i x) k) = fun x ↦
      ∑ i ∈ Finset.range n, V i x k := by
    norm_num
  unfold cnormVOn
  rw [hk 0, hk 1]
  refine max_le ?_ ?_
  · exact (prop49_ii_ring_s_pot_7_aux_cnsum hS m (fun i x ↦ V i x 0) n (fun i hi ↦ hV i hi 0)).trans
      (Finset.sum_le_sum fun i _ ↦ le_max_left _ _)
  · exact (prop49_ii_ring_s_pot_7_aux_cnsum hS m (fun i x ↦ V i x 1) n (fun i hi ↦ hV i hi 1)).trans
      (Finset.sum_le_sum fun i _ ↦ le_max_right _ _)

/-- For `N ≥ 4` and `N ≥ (M + 2)⁴`, `(M + 1) N ^ (-1/2) + 2 N⁻¹ ≤ 3 N ^ (-1/4)`. -/
private theorem prop49_ii_ring_s_pot_7_aux_num {N : ℝ} {M : ℕ} (hN4 : 4 ≤ N)
    (hNM : ((M : ℝ) + 2) ^ 4 ≤ N) :
    ((M : ℝ) + 1) * N ^ (-(1 / 2 : ℝ)) + N ^ (-(1 : ℝ)) + N ^ (-(1 : ℝ)) ≤
      3 * N ^ (-(1 / 4 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have h2 : 2 * N ^ (-(1 : ℝ)) ≤ N ^ (-(1 / 2 : ℝ)) := Layer.two_mul_rpow_neg_one_le hN4
  set a : ℝ := N ^ (1 / 4 : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hN0 _
  have ha4 : a ^ 4 = N := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have haM : (M : ℝ) + 2 ≤ a := by
    have : ((M : ℝ) + 2) ^ 4 ≤ a ^ 4 := by rw [ha4]; exact hNM
    exact le_of_pow_le_pow_left₀ (by norm_num) ha0.le this
  have hq : N ^ (-(1 / 4 : ℝ)) = a⁻¹ := by rw [ha, Real.rpow_neg hN0.le]
  have hh : N ^ (-(1 / 2 : ℝ)) = a⁻¹ * a⁻¹ := by
    rw [← hq, ← Real.rpow_add hN0]; norm_num
  have hinv0 : 0 < a⁻¹ := inv_pos.mpr ha0
  calc ((M : ℝ) + 1) * N ^ (-(1 / 2 : ℝ)) + N ^ (-(1 : ℝ)) + N ^ (-(1 : ℝ))
      ≤ ((M : ℝ) + 2) * N ^ (-(1 / 2 : ℝ)) := by linarith
    _ = (((M : ℝ) + 2) * a⁻¹) * a⁻¹ := by rw [hh]; ring
    _ ≤ 3 * a⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ hinv0.le
        rw [mul_inv_le_iff₀ ha0]
        linarith
    _ = 3 * N ^ (-(1 / 4 : ℝ)) := by rw [hq]

/-- The explicit packet velocity vanishes off any closed set off which the envelope vanishes. -/
theorem vK_ring_eq_zero_off {S : Set R2} (hS : IsClosed S) {G : R2 → ℝ}
    (hG : ∀ x ∉ S, G x = 0)
    (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ) (ϑ : ℝ) (KK : ℕ) :
      ∀ x ∉ S, vKRing rg xc N φl ϑ G KK x = 0 := by
  have hψ : ∀ x ∉ S, PsiK_ring rg xc N φl ϑ G KK x = 0 := fun x hx ↦ by
    unfold PsiK_ring; rw [ARing_eq_zero_off hS hG rg xc N φl KK x hx]; simp
  intro x hx
  have hD := Layer.fderiv_eq_zero_of_eq_zero_off hS hψ x hx
  unfold vKRing perpGrad pd
  rw [hD]
  simp

/-- The model velocity field vanishes off any closed set off which the presentation vanishes. -/
private theorem prop49_ii_ring_s_asm_4_aux_vMfun_zero {S : Set R2} (hS : IsClosed S)
    (R : NodeRecipeKin κ M B) (N : ℝ)
    {P : Analysis.Pres} {t : ℝ} (h : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ S, P.g l sl t x = 0) :
    ∀ x ∉ S, Def46r.vMfun B R N P t x = 0 := by
  intro x hx
  unfold Def46r.vMfun
  exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦
    vK_ring_eq_zero_off hS (h l q) g (B.xc t) N _ _ M x hx

/-- The model velocity presentation vanishes off such a set. -/
private theorem prop49_ii_ring_s_asm_4_aux_vMpres_zero {S : Set R2} (hS : IsClosed S) (xc : ℝ → R2)
    (X : ℝ → R2 → ℝ)
    (N : ℝ) {P : Analysis.Pres} {t : ℝ}
    (h : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ S, P.g l sl t x = 0) (m : Fin 2) :
    ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ S, (vMpres g xc M X N P m).g l sl t x = 0 := by
  intro l sl x hx
  obtain ⟨hs0, hc0⟩ := vS_vC_ring_eq_zero_off hS (h l 0) g (xc t) N l (X t) M x hx
  obtain ⟨hs1, hc1⟩ := vS_vC_ring_eq_zero_off hS (h l 1) g (xc t) N l (X t) M x hx
  change (∑ q : Fin 2, Layer.requad q ((vSRing g (xc t) N l (X t) (P.g l q t) M x) m)
      ((vCRing g (xc t) N l (X t) (P.g l q t) M x) m) sl) = 0
  rw [Fin.sum_univ_two, hs0, hc0, hs1, hc1]
  fin_cases sl <;> simp [Layer.requad]

/-- The realized swirl vanishes off any set off which the swirl envelopes vanish. -/
private theorem prop49_ii_ring_s_asm_4_aux_realTh_zero {S : Set R2} (X : ℝ → R2 → ℝ) (N : ℝ)
    {P : Layer.Pres2} {t : ℝ}
    (h : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ S, P.th.g l sl t x = 0) :
    ∀ x ∉ S, Layer.Pres2.realTh X N P t x = 0 := by
  intro x hx
  unfold Layer.Pres2.realTh
  exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by rw [h l q x hx, zero_mul]

/-- A partial derivative of a function vanishing off a closed set vanishes off it. -/
theorem pd_eq_zero_off {S : Set R2} (hS : IsClosed S) {f : R2 → ℝ}
    (hf : ∀ x ∉ S, f x = 0)
    (i : Fin 2) : ∀ x ∉ S, pd i f x = 0 := by
  intro x hx
  unfold pd
  rw [Layer.fderiv_eq_zero_of_eq_zero_off hS hf x hx]
  simp

/-- The insertion force vanishes off any set containing the seed support. -/
private theorem prop49_ii_ring_s_asm_4_aux_ins_zero (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ M B)
    (Nprev : ℝ) {S : Set R2} {t : ℝ} (hS : seedSupp Pr p R t ⊆ S) :
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ S, (insertionForce Pr p R Nprev).th.g l sl t x = 0) ∧
    (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ S, (insertionForce Pr p R Nprev).om.g l sl t x = 0) := by
  have hf0 : ∀ x ∉ S, Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (f := fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) fun h ↦ hx (hS h)
  constructor
  · intro l sl x hx
    simp [insertionForce, Layer.Pres2.smulTime, Analysis.Pres.smulFun, solOp, solOpPair,
        BoussinesqBlowup.Layer.seedMode,
      Analysis.Pres.coef, Analysis.Pres.zero, hf0 x hx]
  · intro l sl x hx
    simp [insertionForce, Layer.Pres2.smulTime, Analysis.Pres.smulFun, solOp, solOpPair,
        BoussinesqBlowup.Layer.seedMode,
      Analysis.Pres.coef, Analysis.Pres.zero, hf0 x hx]

/-- The realized force of piece `j` vanishes off any set containing the seed support. -/
private theorem prop49_ii_ring_s_asm_4_aux_Ft_zero (Pr : Layer.Profiles) (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    {S : Set R2} {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) (hseed : seedSupp Pr p R t ⊆ S)
    (j : ℕ) (hj : 1 ≤ j) :
    (∀ x ∉ S, Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t x = 0) ∧
    (∀ x ∉ S, Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t x = 0) := by
  obtain ⟨hsp, -⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hFt : (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ S, (Ftilde Pr p R Nprev j).th.g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ S, (Ftilde Pr p R Nprev j).om.g l sl t x = 0) := by
    constructor
    · intro l sl x hx
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hseed ((hsp j hj l sl).2.2.1 h))
    · intro l sl x hx
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hseed ((hsp j hj l sl).2.2.2 h))
  exact ⟨prop49_ii_ring_s_asm_4_aux_realTh_zero R.X p.N hFt.1,
      Layer.realOm_eq_zero_off R.X p.N hFt.2⟩

/-- The good forces of every piece vanish off a closed set containing the seed support and the
supports of the background swirl and vorticity. -/
private theorem prop49_ii_ring_s_asm_4_aux_Fgood_zero (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    {S : Set R2} (hS : IsClosed S) {t : ℝ} (ht : t ∈ Icc B.tIn B.τ) (hseed : seedSupp Pr p R t ⊆ S)
    (hTh : ∀ x ∉ S, B.Th t x = 0) (hOm : ∀ x ∉ S, B.Om t x = 0) (j : ℕ) :
    (∀ x ∉ S, FgoodG Kop Pr p R Nprev j t x = 0) ∧
    (∀ x ∉ S, FgoodO Kop Pr p R Nprev j t x = 0) := by
  obtain ⟨hsp, -⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0
    obtain ⟨h1, h2⟩ := prop49_ii_ring_s_asm_4_aux_ins_zero Pr p R Nprev (t := t) hseed
    constructor
    · intro x hx
      simp only [FgoodG, ite_true]
      exact prop49_ii_ring_s_asm_4_aux_realTh_zero R.X p.N h1 x hx
    · intro x hx
      simp only [FgoodO, ite_true]
      exact Layer.realOm_eq_zero_off R.X p.N h2 x hx
  have hvan : ∀ i, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ S,
      ((pieceFam Pr p R Nprev j i).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ S, ((pieceFam Pr p R Nprev j i).om).g l sl t x = 0) := by
    intro i
    rcases le_or_gt i j with hij | hij
    · rw [(pjw_s_pot_6_auxdStable Pr p R Nprev j i).1 hij]
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · subst hi0
        have hz : piece Pr p R Nprev 0 = Layer.Pres2.zero := by simp [piece, pieceFam]
        rw [hz]
        exact ⟨Layer.pres_zero_eq_zero_off t S, Layer.pres_zero_eq_zero_off t S⟩
      · constructor
        · intro l sl x hx
          exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hseed ((hsp i hipos l sl).1 h))
        · intro l sl x hx
          exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hseed ((hsp i hipos l sl).2.1 h))
    · rw [(pjw_s_pot_6_auxdStable Pr p R Nprev j i).2 hij]
      exact ⟨Layer.pres_zero_eq_zero_off t S, Layer.pres_zero_eq_zero_off t S⟩
  set Z : ℕ → Layer.Pres2 := pieceFam Pr p R Nprev j
  have hsumTo : ∀ n, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ S, ((sumTo Z n).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ S, ((sumTo Z n).om).g l sl t x = 0) := fun n ↦
    Layer.pres2_sum_eq_zero_off (fun i ↦ hvan (i + 1)) n
  have hThZ : ∀ x ∉ S, Layer.Pres2.realTh R.X p.N (Z j) t x = 0 :=
    prop49_ii_ring_s_asm_4_aux_realTh_zero R.X p.N (hvan j).1
  have hOmZ : ∀ x ∉ S, Layer.Pres2.realOm R.X p.N (Z j) t x = 0 :=
    Layer.realOm_eq_zero_off R.X p.N (hvan j).2
  have hThS : ∀ n, ∀ x ∉ S, Layer.Pres2.realTh R.X p.N (sumTo Z n) t x = 0 := fun n ↦
    prop49_ii_ring_s_asm_4_aux_realTh_zero R.X p.N (hsumTo n).1
  have hOmS : ∀ n, ∀ x ∉ S, Layer.Pres2.realOm R.X p.N (sumTo Z n) t x = 0 := fun n ↦
    Layer.realOm_eq_zero_off R.X p.N (hsumTo n).2
  have hvMfZ : ∀ x ∉ S, Def46r.vMf B R p.N (Z j) t x = 0 := fun x hx ↦ by
    unfold Def46r.vMf; exact prop49_ii_ring_s_asm_4_aux_vMfun_zero hS R p.N (hvan j).2 x hx
  have hGquad : ∀ x ∉ S, Def46r.FgG_quad B R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgG_quad Analysis.Pres.P0 Def46r.quadG
    exact Layer.pres_add_eq_zero_off
      (Layer.pres_dot_eq_zero_off fun m ↦
        prop49_ii_ring_s_asm_4_aux_vMpres_zero hS B.xc R.X p.N (hvan j).2 m)
      (Layer.pres_dot_eq_zero_off fun m ↦
        prop49_ii_ring_s_asm_4_aux_vMpres_zero hS B.xc R.X p.N (hsumTo (j - 1)).2 m) 0 1 x hx
  have hGself : ∀ x ∉ S, Def46r.FgG_leakSelf B Kop R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgG_leakSelf
    exact Layer.advect_eq_zero_of_eq_zero_off hS (hThS j) _ x hx
  have hGolder : ∀ x ∉ S, Def46r.FgG_leakOlder B Kop R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgG_leakOlder
    exact Layer.advect_eq_zero_of_eq_zero_off hS hThZ _ x hx
  have hGbrace : ∀ x ∉ S, Def46r.FgG_brace B Kop R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgG_brace
    rw [Layer.advect_eq_zero_of_eq_zero_off hS hTh _ x hx,
        Layer.advect_eq_zero_of_vel_eq_zero hvMfZ _ x hx, sub_zero]
  have hGtrans : ∀ x ∉ S, Def46r.FgG_transport B R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgG_transport
    exact Layer.advect_eq_zero_of_eq_zero_off hS hThZ _ x hx
  have hGRX : ∀ x ∉ S, Def46r.FgG_RX B R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgG_RX
    exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by grind
  have hOquad : ∀ x ∉ S, Def46r.FgO_quad B R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgO_quad Analysis.Pres.P0 Def46r.quadO Def46r.stretchQuadO
    rw [Layer.pres_add_eq_zero_off
      (Layer.pres_dot_eq_zero_off fun m ↦
        prop49_ii_ring_s_asm_4_aux_vMpres_zero hS B.xc R.X p.N (hvan j).2 m)
      (Layer.pres_dot_eq_zero_off fun m ↦
        prop49_ii_ring_s_asm_4_aux_vMpres_zero hS B.xc R.X p.N (hsumTo (j - 1)).2 m) 0 1 x hx,
      Layer.pres_smulFun_eq_zero_off _ (Layer.pres_add_eq_zero_off
        (Layer.pres_mul_eq_zero_off
          (prop49_ii_ring_s_asm_4_aux_vMpres_zero hS B.xc R.X p.N (hvan j).2 1))
        (Layer.pres_mul_eq_zero_off
          (prop49_ii_ring_s_asm_4_aux_vMpres_zero hS B.xc R.X p.N (hsumTo (j - 1)).2 1))) 0 1 x hx,
            add_zero]
  have hObil : ∀ x ∉ S, Def46r.FgO_bilinearZero B R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgO_bilinearZero Analysis.Pres.P0
    exact Layer.pres_smulFun_eq_zero_off _
      (Layer.presGrad_eq_zero_off hS (Layer.pres_mul_eq_zero_off (hvan j).1) 0) 0 1 x hx
  have hOself : ∀ x ∉ S, Def46r.FgO_leakSelf B Kop R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgO_leakSelf
    rw [Layer.advect_eq_zero_of_eq_zero_off hS (hOmS j) _ x hx, hOmS j x hx]; simp
  have hOolder : ∀ x ∉ S, Def46r.FgO_leakOlder B Kop R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgO_leakOlder
    rw [Layer.advect_eq_zero_of_eq_zero_off hS hOmZ _ x hx, hOmZ x hx]; simp
  have hObrace : ∀ x ∉ S, Def46r.FgO_brace B Kop R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgO_brace
    rw [Layer.advect_eq_zero_of_eq_zero_off hS hOm _ x hx, hOm x hx,
        Layer.advect_eq_zero_of_vel_eq_zero hvMfZ _ x hx,
      hvMfZ x hx]
    simp
  have hOtrans : ∀ x ∉ S, Def46r.FgO_transport B R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgO_transport
    rw [Layer.advect_eq_zero_of_eq_zero_off hS hOmZ _ x hx, hOmZ x hx]; simp
  have hOtorque : ∀ x ∉ S, Def46r.FgO_torqueRem B R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgO_torqueRem
    have h3 : ∀ y ∉ S, Layer.Pres2.realTh R.X p.N (Z j) t y *
        (Layer.Pres2.realTh R.X p.N (sumTo Z (j - 1)) t y +
          Layer.Pres2.realTh R.X p.N (sumTo Z j) t y)
        = 0 := fun y hy ↦ by rw [hThZ y hy, zero_mul]
    rw [pd_eq_zero_off hS hThZ 0 x hx, hThZ x hx,
      pd_eq_zero_off hS h3 0 x hx]
    simp
  have hOstretch : ∀ x ∉ S, Def46r.FgO_stretchRem B R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgO_stretchRem
    rw [hOmS j x hx, hOmZ x hx]; simp
  have hORX : ∀ x ∉ S, Def46r.FgO_RX B R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46r.FgO_RX
    rw [neg_eq_zero]
    exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by grind
  have hj0 : j ≠ 0 := by omega
  constructor
  · intro x hx
    simp only [FgoodG, ite_eq_right hj0]
    change Def46r.FgG B Kop R p.N Z j t x = 0
    unfold Def46r.FgG
    rw [hGquad x hx, hGself x hx, hGolder x hx, hGbrace x hx, hGtrans x hx, hGRX x hx]
    simp
  · intro x hx
    simp only [FgoodO, ite_eq_right hj0]
    change Def46r.FgO B Kop R p.N Z j t x = 0
    unfold Def46r.FgO
    rw [hOquad x hx, hObil x hx, hOself x hx, hOolder x hx, hObrace x hx,
        hOtrans x hx, hOtorque x hx,
      hOstretch x hx, hORX x hx]
    simp

/-- The realized swirl and vorticity of a presentation with smooth compactly supported envelopes are
smooth and compactly supported. -/
private theorem prop49_ii_ring_s_asm_4_aux_real_smooth (R : NodeRecipeKin κ M B) (N : ℝ)
    (P : Layer.Pres2) (t : ℝ)
    (hg : ∀ (l : ℕ) (q : Fin 2), (ContDiff ℝ ∞ (P.th.g l q t) ∧ HasCompactSupport (P.th.g l q t)) ∧
      (ContDiff ℝ ∞ (P.om.g l q t) ∧ HasCompactSupport (P.om.g l q t))) :
    (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X N P t) ∧
      HasCompactSupport (Layer.Pres2.realTh R.X N P t)) ∧
    (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X N P t) ∧
      HasCompactSupport (Layer.Pres2.realOm R.X N P t)) := by
  classical
  have hXs : ContDiff ℝ ∞ (R.X t) := src_rows_smooth_ring_aux_X R t
  have hph : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (fun x ↦ Layer.Pres2.phase R.X N l q t x) :=
    fun l q ↦ by
    unfold Layer.Pres2.phase; exact (contDiff_const.mul hXs).add contDiff_const
  constructor
  · have hfun : Layer.Pres2.realTh R.X N P t = fun x ↦
        ∑ lq ∈ Finset.range (P.th.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
        P.th.g lq.1 lq.2 t x * Real.sin (Layer.Pres2.phase R.X N lq.1 lq.2 t x) := by
      funext x; unfold Layer.Pres2.realTh; rw [Finset.sum_product]
    rw [hfun]
    exact Layer.corrector_residual_small_sumreg_aux _ _ fun lq _ ↦
      ⟨(hg lq.1 lq.2).1.1.mul (Real.contDiff_sin.comp (hph lq.1 lq.2)),
        (hg lq.1 lq.2).1.2.mul_right⟩
  · have hfun : Layer.Pres2.realOm R.X N P t = fun x ↦
        ∑ lq ∈ Finset.range (P.om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
        P.om.g lq.1 lq.2 t x * Real.cos (Layer.Pres2.phase R.X N lq.1 lq.2 t x) := by
      funext x; unfold Layer.Pres2.realOm; rw [Finset.sum_product]
    rw [hfun]
    exact Layer.corrector_residual_small_sumreg_aux _ _ fun lq _ ↦
      ⟨(hg lq.1 lq.2).2.1.mul (Real.contDiff_cos.comp (hph lq.1 lq.2)),
        (hg lq.1 lq.2).2.2.mul_right⟩

/-- A function smooth on an open set `U` and vanishing off a closed `S ⊆ U` is smooth with support
in `S`. -/
private theorem prop49_ii_ring_s_asm_4_aux_global {f : R2 → ℝ} {U S : Set R2} (hU : IsOpen U)
    (hS : IsClosed S)
    (hSU : S ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (hz : ∀ x ∉ S, f x = 0) : ContDiff ℝ ∞ f ∧
    tsupport f ⊆ S := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x ↦ ?_,
    closure_minimal (fun x hx ↦ by_contra fun h ↦ (Function.mem_support.mp hx) (hz x h)) hS⟩
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have hxS : x ∉ S := fun h ↦ hx (hSU h)
    have hev : f =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (hS.isOpen_compl.mem_nhds hxS) fun y hy ↦ hz y hy
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- For an admissible node the half-plane `r > 0` of offsets is open and contains the disc of radius
`2 R₀`. -/
private theorem prop49_ii_ring_s_asm_4_aux_halfPlane (rg : RingGeom) (xc : R2)
    (hxc : rg.NodeOK xc) :
    IsOpen (halfPlaneN rg xc) ∧ Metric.closedBall (0 : R2) (2 * rg.R₀) ⊆ halfPlaneN rg xc := by
  have hcont : Continuous fun x : R2 ↦ rg.radN xc x := by
    unfold RingGeom.radN RingGeom.rad Ring3D.rr; fun_prop
  refine ⟨isOpen_lt continuous_const hcont, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  change 0 < rg.radN xc x
  unfold RingGeom.radN RingGeom.rad Ring3D.rr
  have h1 : |xc 1| ≤ ‖xc‖ := abs_apply_le_norm xc 1
  have h2 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
  have h3 := rg.R₀_le
  have h4 := rg.r₀_pos
  have h5 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
  rw [PiLp.add_apply]
  have := abs_le.1 h1
  have := abs_le.1 h2
  linarith

/-- The good forces of the pieces and the force left by the last piece are smooth and supported in
the disc of radius `2 R₀`. -/
private theorem prop49_ii_ring_s_asm_4_aux_forced (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K →
      ∀ t ∈ Icc B.tIn B.τ,
        (∀ j ≤ p.M,
          (ContDiff ℝ ∞ (FgoodG Kop Pr p R Nprev j t) ∧
            tsupport (FgoodG Kop Pr p R Nprev j t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
          (ContDiff ℝ ∞ (FgoodO Kop Pr p R Nprev j t) ∧
            tsupport (FgoodO Kop Pr p R Nprev j t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) ∧
          tsupport (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t) ∧
          tsupport (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) := by
  refine ⟨0, fun p hpβ _ κ B R K Nprev hH hGl t ht ↦ ?_⟩
  have hKc : IsClosed (Metric.closedBall (0 : R2) (2 * g.R₀)) := Metric.isClosed_closedBall
  obtain ⟨_, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hℓ : p.gammaStar * p.ell ≤ 2 * g.R₀ := by
    have h1 := (hH.phase t ht).ℓ'_le
    have h2 : ell0Ring g p.gammaStar K.CX ≤ g.R₀ / 2 := by
      unfold ell0Ring; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith [g.R₀_pos]
  have hseed : seedSupp Pr p R t ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) :=
    hball.trans (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hℓ))
  have hThK : ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), B.Th t x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hGl.thSupp t ht h)
  have hOmK : ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), B.Om t x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦
      hx (Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos]) (hGl.omSupp t ht h))
  obtain ⟨hopen, hsub⟩ := prop49_ii_ring_s_asm_4_aux_halfPlane g (B.xc t) (hH.wf.node_ok t ht)
  have hJ := fg_s_pot_2_aux_main Pr β Cg p hpβ R K Nprev Kop hK hH
  have hM1 : 1 ≤ p.M := by
    change 1 ≤ Nat.ceil (1 / p.β ^ 2)
    have := p.β_pos
    exact Nat.one_le_ceil_iff.2 (by positivity)
  refine ⟨fun j _ ↦ ?_, ?_, ?_⟩
  · obtain ⟨hzG, hzO⟩ := prop49_ii_ring_s_asm_4_aux_Fgood_zero Kop Pr p R K Nprev Cg hH hKc ht
        hseed hThK hOmK j
    have hmaps : halfPlaneN g (B.xc t) ⊆ (fun x : R2 ↦ (t, x)) ⁻¹'
        {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := fun x hx ↦ ⟨ht, hx⟩
    have hsG' := (hJ j).1.comp (contDiff_prodMk_right t).contDiffOn hmaps
    have hsO' := (hJ j).2.comp (contDiff_prodMk_right t).contDiffOn hmaps
    have hsG : ContDiffOn ℝ ∞ (FgoodG Kop Pr p R Nprev j t) (halfPlaneN g (B.xc t)) :=
      hsG'.congr fun x _ ↦ rfl
    have hsO : ContDiffOn ℝ ∞ (FgoodO Kop Pr p R Nprev j t) (halfPlaneN g (B.xc t)) :=
      hsO'.congr fun x _ ↦ rfl
    exact ⟨prop49_ii_ring_s_asm_4_aux_global hopen hKc hsub hsG hzG,
      prop49_ii_ring_s_asm_4_aux_global hopen hKc hsub hsO hzO⟩
  · obtain ⟨hzT, -⟩ := prop49_ii_ring_s_asm_4_aux_Ft_zero Pr p R K Nprev Cg hH ht hseed p.M hM1
    have hsm := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH p.M hM1 t ht
    obtain ⟨⟨hc, -⟩, -⟩ := prop49_ii_ring_s_asm_4_aux_real_smooth R p.N (Ftilde Pr p R Nprev p.M) t
      (fun l q ↦ ⟨(hsm l q).2.2.1, (hsm l q).2.2.2⟩)
    exact ⟨hc, closure_minimal (fun x hx ↦ by_contra fun h ↦
        (Function.mem_support.mp hx) (hzT x h)) hKc⟩
  · obtain ⟨-, hzO⟩ := prop49_ii_ring_s_asm_4_aux_Ft_zero Pr p R K Nprev Cg hH ht hseed p.M hM1
    have hsm := piece_smooth_ring Pr β Cg p hpβ R K Nprev hH p.M hM1 t ht
    obtain ⟨-, hc, -⟩ := prop49_ii_ring_s_asm_4_aux_real_smooth R p.N (Ftilde Pr p R Nprev p.M) t
      (fun l q ↦ ⟨(hsm l q).2.2.1, (hsm l q).2.2.2⟩)
    exact ⟨hc, closure_minimal (fun x hx ↦ by_contra fun h ↦
        (Function.mem_support.mp hx) (hzO x h)) hKc⟩

/-- Partial derivatives of a smooth function are smooth and vanish off any set containing its
support. -/
private theorem prop49_ii_ring_s_pot_0_aux_pd {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (pd i f) ∧ ∀ {K : Set R2}, tsupport f ⊆ K → ∀ x ∉ K, pd i f x = 0 := by
  refine ⟨(contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const, fun hK x hx ↦ ?_⟩
  exact image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hK (tsupport_fderiv_apply_subset ℝ (e i) h'))

/-- For an admissible node the half-plane `r > 0` of offsets is open, contains the disc of radius
`2 R₀`, and `r` is smooth and nonzero on it. -/
theorem isOpen_halfPlaneN_radN_ne_zero (g : RingGeom) (xc : R2) (hxc : g.NodeOK xc) :
    IsOpen (halfPlaneN g xc) ∧ Metric.closedBall (0 : R2) (2 * g.R₀) ⊆ halfPlaneN g xc ∧
      ContDiff ℝ ∞ (fun x ↦ g.radN xc x) ∧ ∀ x ∈ halfPlaneN g xc, g.radN xc x ≠ 0 := by
  have hc : ContDiff ℝ ∞ (fun x : R2 ↦ g.radN xc x) := by
    unfold RingGeom.radN RingGeom.rad Ring3D.rr
    fun_prop
  have hopen : IsOpen (halfPlaneN g xc) := isOpen_lt continuous_const hc.continuous
  refine ⟨hopen, fun x hx ↦ ?_, hc, fun x hx ↦ ne_of_gt hx⟩
  have h1 : ‖x‖ ≤ 2 * g.R₀ := by simpa using hx
  have h2 : ‖xc‖ ≤ g.R₀ / 2 := hxc
  have h3 : |(xc + x) 1| ≤ ‖xc + x‖ := by
    have := PiLp.norm_apply_le (xc + x) 1; simpa using this
  have h4 : ‖xc + x‖ ≤ ‖xc‖ + ‖x‖ := norm_add_le _ _
  have := (abs_le.mp h3).1
  change 0 < g.radN xc x
  unfold RingGeom.radN RingGeom.rad Ring3D.rr
  linarith [g.R₀_le, g.R₀_pos, g.r₀_pos]

/-- A well-formed background with swirl and vorticity supported in the disc of radius `2 R₀` has
smooth time slices, the velocity on the half-plane `r > 0`. -/
private theorem prop49_ii_ring_s_pot_0_aux_bg {g : RingGeom} (B : NodeBackground g)
    (hB : B.WellFormed) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) (hThs : tsupport (B.Th t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀))
    (hOms : tsupport (B.Om t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) :
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ B.U t y i) (halfPlaneN g (B.xc t))) ∧
    ContDiff ℝ ∞ (B.Th t) ∧
      ContDiff ℝ ∞ (B.Om t) := by
  obtain ⟨hSopen, hdisc, -, -⟩ := isOpen_halfPlaneN_radN_ne_zero g (B.xc t) (hB.node_ok t ht)
  have hUt : ContDiffOn ℝ ∞ (B.U t) (halfPlaneN g (B.xc t)) := by
    exact hB.smoothU.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨ht, hy⟩)
  have hTht : ContDiffOn ℝ ∞ (B.Th t) (halfPlaneN g (B.xc t)) := by
    exact hB.smoothTh.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨ht, hy⟩)
  have hOmeq : ∀ x ∈ halfPlaneN g (B.xc t), B.Om t x = curl2 (B.U t) x := by
    exact fun x hx ↦ hB.Om_eq t ht x hx
  have hUi : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ B.U t y i) (halfPlaneN g (B.xc t)) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hUt
  have hpd : ∀ (j i : Fin 2), ContDiffOn ℝ ∞ (pd j (fun y ↦ B.U t y i)) (halfPlaneN g (B.xc t)) :=
    fun j i ↦
    ((contDiffOn_infty_iff_fderiv_of_isOpen hSopen).mp (hUi i)).2.clm_apply contDiffOn_const
  have hcurl : ContDiffOn ℝ ∞ (curl2 (B.U t)) (halfPlaneN g (B.xc t)) := (hpd 0 1).sub (hpd 1 0)
  have hOmOn : ContDiffOn ℝ ∞ (B.Om t) (halfPlaneN g (B.xc t)) := hcurl.congr fun x hx ↦ hOmeq x hx
  exact ⟨hUi, contDiff_of_contDiffOn_tsupport_ring hSopen hTht (hThs.trans hdisc),
    contDiff_of_contDiffOn_tsupport_ring hSopen hOmOn (hOms.trans hdisc)⟩

/-- The realized swirl and vorticity of each piece are smooth and vanish outside the closed ball of
radius `γ* ℓ ≤ R₀ / 2`. -/
private theorem prop49_ii_ring_s_pot_0_aux_piece (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ∧
      ∀ y ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t y = 0) ∧
    (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
      ∀ y ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t y = 0) ∧
    p.gammaStar * p.ell ≤ g.R₀ / 2 := by
  have hph := hH.phase t ht
  have hXs : ContDiff ℝ ∞ (R.X t) := contDiff_of_phaseHypRing _ _ _ _ _ hph.hx
  have hℓ : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    hph.ℓ'_le.trans (by unfold ell0Ring; exact (min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hsup, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hcos : ∀ (l : ℕ) (q : Fin 2),
      ContDiff ℝ ∞ (fun y ↦ Real.cos (Layer.Pres2.phase R.X p.N l q t y)) ∧
      ContDiff ℝ ∞ (fun y ↦ Real.sin (Layer.Pres2.phase R.X p.N l q t y)) := by
    intro l q
    unfold Layer.Pres2.phase
    exact ⟨Real.contDiff_cos.comp ((contDiff_const.mul hXs).add contDiff_const),
      Real.contDiff_sin.comp ((contDiff_const.mul hXs).add contDiff_const)⟩
  have henv : ∀ (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((piece Pr p R Nprev j).th.g l q t) ∧
        ∀ y, y ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) →
        (piece Pr p R Nprev j).th.g l q t y = 0) ∧
      (ContDiff ℝ ∞ ((piece Pr p R Nprev j).om.g l q t) ∧
        ∀ y, y ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) →
        (piece Pr p R Nprev j).om.g l q t y = 0) := by
    intro l q
    obtain ⟨⟨hs1, -⟩, ⟨hs2, -⟩, -, -⟩ :=
      piece_smooth_ring Pr p.β Cg p rfl R K Nprev hH j hj t ht l q
    refine ⟨⟨hs1, fun y hy ↦ image_eq_zero_of_notMem_tsupport fun hh ↦ hy ?_⟩,
      ⟨hs2, fun y hy ↦ image_eq_zero_of_notMem_tsupport fun hh ↦ hy ?_⟩⟩
    · exact Metric.ball_subset_closedBall (hseed ((hsup j hj l q).1 hh))
    · exact Metric.ball_subset_closedBall (hseed ((hsup j hj l q).2.1 hh))
  refine ⟨⟨?_, fun y hy ↦ ?_⟩, ⟨?_, fun y hy ↦ ?_⟩, hℓ⟩
  · unfold Layer.Pres2.realTh
    exact ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ (henv l q).1.1.mul (hcos l q).2
  · unfold Layer.Pres2.realTh
    exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [(henv l q).1.2 y hy, zero_mul]
  · unfold Layer.Pres2.realOm
    exact ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ (henv l q).2.1.mul (hcos l q).1
  · unfold Layer.Pres2.realOm
    exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      rw [(henv l q).2.2 y hy, zero_mul]

/-- The layer swirl and the vorticity of the pieces are smooth and vanish outside the closed disc of
radius `R₀ / 2`. -/
theorem layer_contDiff_eq_zero_off (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    (ContDiff ℝ ∞ (gamLayer Pr p R Nprev t) ∧
      ∀ y ∉ Metric.closedBall (0 : R2) (g.R₀ / 2), gamLayer Pr p R Nprev t y = 0) ∧
    (ContDiff ℝ ∞ (omegaPiecesR Pr p R Nprev t) ∧
      ∀ y ∉ Metric.closedBall (0 : R2) (g.R₀ / 2), omegaPiecesR Pr p R Nprev t y = 0) := by
  have hP := fun j ↦ prop49_ii_ring_s_pot_0_aux_piece g Pr p R K Nprev Cg hH (j + 1)
      (Nat.succ_pos j) t ht
  have hsub : ∀ y, y ∉ Metric.closedBall (0 : R2) (g.R₀ / 2) →
      y ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) :=
    fun y hy h ↦ hy (Metric.closedBall_subset_closedBall (hP 0).2.2 h)
  have e1 : gamLayer Pr p R Nprev t = fun y ↦ ∑ j ∈ Finset.range p.M,
      Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t y := by rfl
  have e2 : omegaPiecesR Pr p R Nprev t = fun y ↦ ∑ j ∈ Finset.range p.M,
      Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t y := by rfl
  rw [e1, e2]
  refine ⟨⟨ContDiff.sum fun j _ ↦ (hP j).1.1, fun y hy ↦ Finset.sum_eq_zero fun j _ ↦
      (hP j).1.2 y (hsub y hy)⟩,
    ⟨ContDiff.sum fun j _ ↦ (hP j).2.1.1, fun y hy ↦ Finset.sum_eq_zero fun j _ ↦
      (hP j).2.1.2 y (hsub y hy)⟩⟩

/-- The translated corrector bump and the translated layer vorticity are admissible sources. -/
private theorem prop49_ii_ring_s_pot_0_aux_adm (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const)
    (Nprev Cg : ℝ) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) (hH : RecipeHyp p R K Nprev Cg) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    Ring3D.AdmSrc g.r₀ (fun y ↦ χ₀ (y - B.xc t)) ∧
    Ring3D.AdmSrc g.r₀ (fun y ↦ omegaLayerR Pr p R Nprev χ₀ t (y - B.xc t)) := by
  have hxc := hH.wf.node_ok t ht
  have hχadm : Ring3D.AdmSrc g.r₀ (fun y ↦ χ₀ (y - B.xc t)) :=
    admSrc_comp_sub_node g (B.xc t) hxc hχ.smooth
      (hχ.supp.trans Metric.ball_subset_closedBall)
  obtain ⟨-, ⟨hΩs, hΩz⟩⟩ := layer_contDiff_eq_zero_off g Pr p R K Nprev Cg hH t ht
  have hΩadm : Ring3D.AdmSrc g.r₀ (fun y ↦ omegaPiecesR Pr p R Nprev t (y - B.xc t)) :=
    admSrc_comp_sub_node g (B.xc t) hxc hΩs
      (Layer.tsupport_subset_of_eq_zero_off Metric.isClosed_closedBall hΩz)
  refine ⟨hχadm, ?_⟩
  have h := admSrc_smul_add_smul hΩadm hχadm 1 (corrCoeffN Pr p R Nprev t)
  have hfun : (fun y ↦ omegaLayerR Pr p R Nprev χ₀ t (y - B.xc t)) =
      (1 : ℝ) • (fun y ↦ omegaPiecesR Pr p R Nprev t (y - B.xc t)) +
        corrCoeffN Pr p R Nprev t • (fun y ↦ χ₀ (y - B.xc t)) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    unfold omegaLayerR omegaCorrected corrCoeffN
    rfl
  rw [hfun]; exact h

/-- The corrector residuals are smooth and supported in the disc of radius `2 R₀`. -/
private theorem prop49_ii_ring_s_pot_0_aux_corrRes (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        (ContDiff ℝ ∞ (corrResGam Kop Pr p R Nprev χ₀ t) ∧
          tsupport (corrResGam Kop Pr p R Nprev χ₀ t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (corrResOm Kop Pr p R Nprev χ₀ t) ∧
          tsupport (corrResOm Kop Pr p R Nprev χ₀ t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) := by
  refine ⟨0, ?_⟩
  intro p _ _ κ B R K Nprev hH hGl _ t ht
  have hxc := hH.wf.node_ok t ht
  obtain ⟨hSopen, hdisc, hrad, hradne⟩ := isOpen_halfPlaneN_radN_ne_zero g (B.xc t) hxc
  obtain ⟨hUi, hTh, hOm⟩ :=
    prop49_ii_ring_s_pot_0_aux_bg B hH.wf t ht (hGl.thSupp t ht) (hGl.omSupp t ht)
  obtain ⟨⟨hΓs, hΓz⟩, ⟨hΩs, hΩz⟩⟩ := layer_contDiff_eq_zero_off g Pr p R K Nprev Cg hH t ht
  obtain ⟨hχadm, hωadm⟩ := prop49_ii_ring_s_pot_0_aux_adm g Pr p R K Nprev Cg χ₀ hχ hH t ht
  have hR0 := g.R₀_pos
  have hsub1 : Metric.closedBall (0 : R2) (g.R₀ / 2) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hχzts : tsupport χ₀ ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) :=
    hχ.supp.trans (Metric.ball_subset_closedBall.trans hsub1)
  have hχz : ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), χ₀ x = 0 :=
    FgParts_reg_ring_aux_zero_of_tsub hχzts
  have hThz : ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), B.Th t x = 0 :=
    FgParts_reg_ring_aux_zero_of_tsub (hGl.thSupp t ht)
  have hOmz : ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), B.Om t x = 0 :=
    FgParts_reg_ring_aux_zero_of_tsub (hGl.omSupp t ht)
  have hΓz' : ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), gamLayer Pr p R Nprev t x = 0 :=
    fun x hx ↦ hΓz x fun h ↦ hx (hsub1 h)
  have hΩz' : ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), omegaPiecesR Pr p R Nprev t x = 0 :=
    fun x hx ↦ hΩz x fun h ↦ hx (hsub1 h)
  have hcV : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ corrVelR Kop B χ₀ t x i)
      (halfPlaneN g (B.xc t)) := fun i ↦ by
    unfold corrVelR velFormRing; exact prop49_ii_ring_s_pot_0_aux_Ksmooth g hK (B.xc t) hχadm i
  have hvL : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ vLayer Kop Pr p R Nprev χ₀ t x i)
      (halfPlaneN g (B.xc t)) :=
    fun i ↦ by
      unfold vLayer velFormRing; exact prop49_ii_ring_s_pot_0_aux_Ksmooth g hK (B.xc t) hωadm i
  have hUV : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ (B.U t x + vLayer Kop Pr p R Nprev χ₀ t x) i)
      (halfPlaneN g (B.xc t)) := fun i ↦ by
    simp only [PiLp.add_apply]; exact (hUi i).add (hvL i)
  have glue : ∀ {F : R2 → ℝ}, ContDiffOn ℝ ∞ F (halfPlaneN g (B.xc t)) →
      (∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), F x = 0) →
      ContDiff ℝ ∞ F ∧ tsupport F ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) := by
    intro F hF hz
    have hts := Layer.tsupport_subset_of_eq_zero_off Metric.isClosed_closedBall hz
    exact ⟨contDiff_of_contDiffOn_tsupport_ring hSopen hF (hts.trans hdisc), hts⟩
  refine ⟨?_, ?_⟩
  · have hf : ContDiff ℝ ∞ (fun y ↦ B.Th t y + gamLayer Pr p R Nprev t y) := hTh.add hΓs
    have hfts : tsupport (fun y ↦ B.Th t y + gamLayer Pr p R Nprev t y) ⊆
        Metric.closedBall (0 : R2) (2 * g.R₀) :=
      Layer.tsupport_subset_of_eq_zero_off Metric.isClosed_closedBall fun x hx ↦ by
        simp only [hThz x hx, hΓz' x hx, add_zero]
    have hpd := fun i ↦ prop49_ii_ring_s_pot_0_aux_pd hf i
    refine glue ?_ ?_
    · unfold corrResGam advect
      exact contDiffOn_const.mul
          (((hcV 0).mul (hpd 0).1.contDiffOn).add ((hcV 1).mul (hpd 1).1.contDiffOn))
    · intro x hx
      unfold corrResGam advect
      rw [(hpd 0).2 hfts x hx, (hpd 1).2 hfts x hx]
      ring
  · have hcχ : ContDiff ℝ ∞ (fun y ↦
        corrCoeffN Pr p R Nprev t * χ₀ y) := contDiff_const.mul hχ.smooth
    have hcχts : tsupport (fun y ↦ corrCoeffN Pr p R Nprev t * χ₀ y) ⊆
        Metric.closedBall (0 : R2) (2 * g.R₀) :=
      tsupport_mul_subset_right.trans hχzts
    have hpdχ := fun i ↦ prop49_ii_ring_s_pot_0_aux_pd hcχ i
    have hf2 : ContDiff ℝ ∞ (fun y ↦ B.Om t y + omegaPiecesR Pr p R Nprev t y) := hOm.add hΩs
    have hf2ts : tsupport (fun y ↦ B.Om t y + omegaPiecesR Pr p R Nprev t y) ⊆
        Metric.closedBall (0 : R2) (2 * g.R₀) :=
      Layer.tsupport_subset_of_eq_zero_off Metric.isClosed_closedBall fun x hx ↦ by
        simp only [hOmz x hx, hΩz' x hx, add_zero]
    have hpd2 := fun i ↦ prop49_ii_ring_s_pot_0_aux_pd hf2 i
    have hstr : ContDiffOn ℝ ∞ (fun x ↦
        stretchFrame g B (fun y ↦ B.U t y + vLayer Kop Pr p R Nprev χ₀ t y) t x)
        (halfPlaneN g (B.xc t)) := by
      unfold stretchFrame
      exact ((hUV 1).add contDiffOn_const).div hrad.contDiffOn hradne
    have hq : ContDiffOn ℝ ∞ (fun x ↦ (corrVelR Kop B χ₀ t x) 1 / g.radN (B.xc t) x)
        (halfPlaneN g (B.xc t)) :=
      (hcV 1).div hrad.contDiffOn hradne
    refine glue ?_ ?_
    · unfold corrResOm advect
      refine ContDiffOn.sub (ContDiffOn.sub (ContDiffOn.add (ContDiffOn.add ?_ ?_) ?_) ?_) ?_
      · exact contDiffOn_const.mul hχ.smooth.contDiffOn
      · exact ((hUV 0).mul (hpdχ 0).1.contDiffOn).add ((hUV 1).mul (hpdχ 1).1.contDiffOn)
      · exact contDiffOn_const.mul
            (((hcV 0).mul (hpd2 0).1.contDiffOn).add ((hcV 1).mul (hpd2 1).1.contDiffOn))
      · exact hstr.mul hcχ.contDiffOn
      · exact (contDiffOn_const.mul hq).mul hf2.contDiffOn
    · intro x hx
      unfold corrResOm advect
      rw [(hpdχ 0).2 hcχts x hx, (hpdχ 1).2 hcχts x hx, (hpd2 0).2 hf2ts x hx,
          (hpd2 1).2 hf2ts x hx, hχz x hx,
        hOmz x hx, hΩz' x hx]
      ring

/-- The good forces, the last-piece force and the corrector residuals are all smooth and supported
in the disc of radius `2 R₀`. -/
private theorem prop49_ii_ring_s_pot_7_aux_forcedStub (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        (∀ j ≤ p.M,
          (ContDiff ℝ ∞ (FgoodG Kop Pr p R Nprev j t) ∧
            tsupport (FgoodG Kop Pr p R Nprev j t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
          (ContDiff ℝ ∞ (FgoodO Kop Pr p R Nprev j t) ∧
            tsupport (FgoodO Kop Pr p R Nprev j t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) ∧
          tsupport (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t) ∧
          tsupport (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t) ⊆
            Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (corrResGam Kop Pr p R Nprev χ₀ t) ∧
          tsupport (corrResGam Kop Pr p R Nprev χ₀ t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) ∧
        (ContDiff ℝ ∞ (corrResOm Kop Pr p R Nprev χ₀ t) ∧
          tsupport (corrResOm Kop Pr p R Nprev χ₀ t) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀)) := by
  obtain ⟨N1, h1⟩ := prop49_ii_ring_s_asm_4_aux_forced g Kop hK Pr β Cg
  obtain ⟨N2, h2⟩ := prop49_ii_ring_s_pot_0_aux_corrRes g Kop hK Pr β Cg χ₀ hχ
  refine ⟨max N1 N2, fun p hpβ hpN κ B R K Nprev hH hGl hA t ht ↦ ?_⟩
  obtain ⟨hN1, hN2⟩ := max_le_iff.mp hpN
  obtain ⟨ha, hb, hc⟩ := h1 p hpβ hN1 R K Nprev hH hGl t ht
  obtain ⟨hd, he⟩ := h2 p hpβ hN2 R K Nprev hH hGl hA t ht
  exact ⟨ha, hb, hc, hd, he⟩

/-- Proposition 4.9 (ii) on the ring: past a threshold in `N`, the swirl layer force has `C^{m0}`
norm plus velocity-form norm of the vorticity layer force at most `3 N ^ (-1/4)` at every time of
the stage. -/
theorem cnorm_layer_force_le_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (FlayerGam Kop Pr p R Nprev χ₀ t) +
            velCnormRing g (B.xc t) p.m0
              (velFormRing Kop (B.xc t) (FlayerOm Kop Pr p R Nprev χ₀ t)) ≤
          ENNReal.ofReal (3 * p.N ^ (-(1 / 4 : ℝ))) := by
  classical
  obtain ⟨N48, h48⟩ := cnorm_good_forces_le_ring g Kop hK Pr β Cg hCg
  obtain ⟨Ncr, hcr⟩ := corrector_residual_small_N g Kop hK Pr β Cg hCg 1 χ₀ hχ
  obtain ⟨Nf, hf⟩ := prop49_ii_ring_s_pot_7_aux_forcedStub g Kop hK Pr β Cg χ₀ hχ
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  refine ⟨max (max (max N48 Ncr) Nf) (max 4 (((Mβ : ℝ) + 2) ^ 4)), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hGl hA hburn hNσ t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hN48, hNcr⟩, hNf⟩, hN4, hNM⟩ := hpN
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hpβ]
  have hNpos : 0 < p.N := p.N_pos
  obtain ⟨hpass, htilde⟩ := h48 p hpβ hN48 R K Nprev hH hGl hA hburn hNσ t ht
  have hcorr := hcr p hpβ hNcr R K Nprev hH hGl hA t ht
  obtain ⟨hFg, hFtG, hFtO, hCG, hCO⟩ := hf p hpβ hNf R K Nprev hH hGl hA t ht
  have hxc : g.NodeOK (B.xc t) := hH.wf.node_ok t ht
  have hρ : 2 * g.R₀ + g.R₀ / 2 < g.r₀ := by linarith [g.R₀_le, g.R₀_pos, g.r₀_pos]
  obtain ⟨hSopen, -, -⟩ := prop49_ii_ring_s_pot_7_aux_half g (B.xc t) hxc (2 * g.R₀) hρ
  set H : ℕ → R2 → ℝ := fun i ↦ if i < p.M + 1 then FgoodG Kop Pr p R Nprev i t
    else if i = p.M + 1 then Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t
    else corrResGam Kop Pr p R Nprev χ₀ t with hHdef
  set L : ℕ → R2 → ℝ := fun i ↦ if i < p.M + 1 then FgoodO Kop Pr p R Nprev i t
    else if i = p.M + 1 then Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t
    else corrResOm Kop Pr p R Nprev χ₀ t with hLdef
  have hHi : ∀ i < p.M + 1, H i = FgoodG Kop Pr p R Nprev i t := fun i hi ↦ by
    simp only [hHdef, ite_eq_left hi]
  have hLi : ∀ i < p.M + 1, L i = FgoodO Kop Pr p R Nprev i t := fun i hi ↦ by
    simp only [hLdef, ite_eq_left hi]
  have hH1 : H (p.M + 1) = Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t := by
    simp only [hHdef, lt_irrefl, ite_false, ite_true]
  have hL1 : L (p.M + 1) = Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t := by
    simp only [hLdef, lt_irrefl, ite_false, ite_true]
  have hH2 : H (p.M + 1 + 1) = corrResGam Kop Pr p R Nprev χ₀ t := by cas
  have hL2 : L (p.M + 1 + 1) = corrResOm Kop Pr p R Nprev χ₀ t := by
    simp only [hLdef]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hHreg : ∀ i < p.M + 3, ContDiff ℝ ∞ (H i) ∧
      tsupport (H i) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) := by
    intro i hi
    rcases Nat.lt_or_ge i (p.M + 1) with h | h
    · rw [hHi i h]; exact (hFg i (by omega)).1
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← h', hH1]; exact hFtG
      · have : i = p.M + 1 + 1 := by omega
        rw [this, hH2]; exact hCG
  have hLreg : ∀ i < p.M + 3, ContDiff ℝ ∞ (L i) ∧
      tsupport (L i) ⊆ Metric.closedBall (0 : R2) (2 * g.R₀) := by
    intro i hi
    rcases Nat.lt_or_ge i (p.M + 1) with h | h
    · rw [hLi i h]; exact (hFg i (by omega)).2
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← h', hL1]; exact hFtO
      · have : i = p.M + 1 + 1 := by omega
        rw [this, hL2]; exact hCO
  have hLadm : ∀ i < p.M + 3, Ring3D.AdmSrc g.r₀ (fun y ↦ L i (y - B.xc t)) := fun i hi ↦
    prop49_ii_ring_s_pot_7_aux_shift g (B.xc t) hxc (hLreg i hi).1 hρ (hLreg i hi).2
  have hGfun : FlayerGam Kop Pr p R Nprev χ₀ t = fun x ↦ ∑ i ∈ Finset.range (p.M + 3), H i x := by
    funext x
    symm
    rw [show p.M + 3 = p.M + 1 + 1 + 1 from rfl,
        Finset.sum_range_succ (fun i ↦ H i x) (p.M + 1 + 1),
      Finset.sum_range_succ (fun i ↦ H i x) (p.M + 1), hH1, hH2,
      Finset.sum_congr rfl fun i hi ↦ (congrFun (hHi i (Finset.mem_range.1 hi)) x)]
    rfl
  have hOfun : FlayerOm Kop Pr p R Nprev χ₀ t = fun x ↦ ∑ i ∈ Finset.range (p.M + 3), L i x := by
    funext x
    symm
    rw [show p.M + 3 = p.M + 1 + 1 + 1 from rfl,
        Finset.sum_range_succ (fun i ↦ L i x) (p.M + 1 + 1),
      Finset.sum_range_succ (fun i ↦ L i x) (p.M + 1), hL1, hL2,
      Finset.sum_congr rfl fun i hi ↦ (congrFun (hLi i (Finset.mem_range.1 hi)) x)]
    rfl
  set V : ℕ → R2 → R2 := fun i ↦ KN Kop (B.xc t) (L i) with hVdef
  have hKsum : velFormRing Kop (B.xc t) (FlayerOm Kop Pr p R Nprev χ₀ t) =
      fun x ↦ ∑ i ∈ Finset.range (p.M + 3), V i x := by
    obtain ⟨hs, -⟩ := prop49_ii_ring_s_pot_7_aux_Ksum hK (p.M + 3)
        (fun i y ↦ L i (y - B.xc t)) hLadm
    funext x
    unfold velFormRing KN
    rw [hOfun]
    have := congrFun hs (B.xc t + x)
    simpa [hVdef, KN] using this
  have hVreg : ∀ i < p.M + 3, ∀ k : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦ V i x k) (halfPlaneN g (B.xc t)) :=
    fun i hi k ↦ prop49_ii_ring_s_pot_0_aux_Ksmooth g hK (B.xc t) (hLadm i hi) k
  have h1 : Analysis.cnorm p.m0 (FlayerGam Kop Pr p R Nprev χ₀ t) ≤ ∑ i ∈ Finset.range (p.M + 3),
      Analysis.cnorm p.m0 (H i) := by
    rw [hGfun]
    exact Analysis.cnorm_finset_sum_le p.m0 H (p.M + 3) fun i hi ↦
        (hHreg i hi).1.of_le (by exact_mod_cast le_top)
  have h2 : velCnormRing g (B.xc t) p.m0
      (velFormRing Kop (B.xc t) (FlayerOm Kop Pr p R Nprev χ₀ t)) ≤
      ∑ i ∈ Finset.range (p.M + 3), velCnormRing g (B.xc t) p.m0 (V i) := by
    rw [hKsum]
    unfold velCnormRing
    exact prop49_ii_ring_s_pot_7_aux_vsum hSopen p.m0 V (p.M + 3) hVreg
  have hb0 : 0 ≤ p.N ^ (-(1 : ℝ)) := Real.rpow_nonneg hNpos.le _
  have ha0 : 0 ≤ p.N ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hpair : ∑ i ∈ Finset.range (p.M + 3),
      (Analysis.cnorm p.m0 (H i) + velCnormRing g (B.xc t) p.m0 (V i)) ≤
      ∑ _ ∈ Finset.range (p.M + 1), ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(1 : ℝ))) + ENNReal.ofReal (p.N ^ (-(1 : ℝ))) := by
    rw [show p.M + 3 = p.M + 1 + 1 + 1 from rfl,
      Finset.sum_range_succ (fun i ↦
        Analysis.cnorm p.m0 (H i) + velCnormRing g (B.xc t) p.m0 (V i)) (p.M + 1 + 1),
      Finset.sum_range_succ (fun i ↦
        Analysis.cnorm p.m0 (H i) + velCnormRing g (B.xc t) p.m0 (V i)) (p.M + 1)]
    refine add_le_add (add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) ?_) ?_
    · have hi' := Finset.mem_range.1 hi
      simp only [hVdef]
      rw [hHi i hi', hLi i hi']
      exact hpass i (by omega)
    · simp only [hVdef]; rw [hH1, hL1]; exact htilde
    · simp only [hVdef]; rw [hH2, hL2]
      have e : ((1 : ℕ) : ℝ) = (1 : ℝ) := Nat.cast_one
      rw [e] at hcorr
      exact hcorr
  have hreal : ∑ _ ∈ Finset.range (p.M + 1), ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(1 : ℝ))) + ENNReal.ofReal (p.N ^ (-(1 : ℝ)))
      = ENNReal.ofReal (((p.M : ℝ) + 1) * p.N ^ (-(1 / 2 : ℝ)) +
        p.N ^ (-(1 : ℝ)) + p.N ^ (-(1 : ℝ))) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_add (by positivity) hb0,
      ENNReal.ofReal_add (by positivity) hb0, ENNReal.ofReal_mul (by positivity)]
    norm_cast
  have hnum : ((p.M : ℝ) + 1) * p.N ^ (-(1 / 2 : ℝ)) + p.N ^ (-(1 : ℝ)) + p.N ^ (-(1 : ℝ)) ≤
      3 * p.N ^ (-(1 / 4 : ℝ)) := by
    have hNM' : ((p.M : ℝ) + 2) ^ 4 ≤ p.N := by rw [hM]; exact hNM
    exact prop49_ii_ring_s_pot_7_aux_num hN4 hNM'
  calc Analysis.cnorm p.m0 (FlayerGam Kop Pr p R Nprev χ₀ t) +
        velCnormRing g (B.xc t) p.m0 (velFormRing Kop (B.xc t) (FlayerOm Kop Pr p R Nprev χ₀ t))
      ≤ ∑ i ∈ Finset.range (p.M + 3), Analysis.cnorm p.m0 (H i) +
          ∑ i ∈ Finset.range (p.M + 3), velCnormRing g (B.xc t) p.m0 (V i) := add_le_add h1 h2
    _ = ∑ i ∈ Finset.range (p.M + 3),
        (Analysis.cnorm p.m0 (H i) + velCnormRing g (B.xc t) p.m0 (V i)) := by
        rw [← Finset.sum_add_distrib]
    _ ≤ _ := hpair
    _ = _ := hreal
    _ ≤ ENNReal.ofReal (3 * p.N ^ (-(1 / 4 : ℝ))) := ENNReal.ofReal_le_ofReal hnum

/-- The shear map along `ξ` is `⟨ξ̂, ·⟩ ξ̂^⊥` with `ξ̂ = ξ / |ξ|`. -/
theorem shearCLM_eq_smulRight_ring (ξ : R2) :
    Layer.shearCLM ξ = ContinuousLinearMap.smulRight (innerSL ℝ ((1 / ‖ξ‖) • ξ))
      (Layer.perp ((1 / ‖ξ‖) • ξ)) := by
  ext δ i
  have h1 : (innerSL ℝ ((1 / ‖ξ‖) • ξ)) δ = (1 / ‖ξ‖) * inner ℝ ξ δ := by norm_num
  have h2 : (innerSL ℝ ξ) δ = inner ℝ ξ δ := by simp
  simp only [Layer.shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, h1, h2,
    Tower.frame2D_facts_aux_perp_smul, smul_smul, PiLp.smul_apply, smul_eq_mul]
  ring

end EulerBlowup.Ring.Layer
