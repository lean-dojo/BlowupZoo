/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Original.Layer.Stage.LayerSizes
import CAS.CEGA
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# The corrector residual and the force of the layer

The residual of the zero mean correction is small (`corrector_residual_small`), from `C^m` bounds
for advection and for the Biot–Savart velocity of a compactly supported vorticity. With the good
forces of the pieces this bounds the whole force of the layer, Proposition 4.9(ii)
(`cnorm_layer_force_le`). It also sets the scaled size `gammaHat` of the wave vector at the landing
time and the calculus of the gradient at the site (`siteGrad_finset_sum`, `norm_siteGrad_le`), with
the gradient `-Θ ξ` of the main piece (`siteGrad_main_piece`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The scaled size `ψ₀ |ξ(T)|/N` of the layer's wave vector at the landing time `T`. -/
@[expose]
def gammaHat (p : LayerParams) (R : RecipeKin κ M B) (T : ℝ) : ℝ := p.psi0 * ‖R.xi p.N T‖ / p.N

/-- `‖a f‖_(C^m) ≤ |a| cn m f` when the `C^m` norm of `f` is finite. -/
theorem corrector_residual_small_cmul_aux {m : ℕ} {f : R2 → ℝ}
    (hf : Analysis.cnorm m f ≠ ⊤) (a : ℝ) :
    Analysis.cnorm m (fun x ↦ a * f x) ≤ ENNReal.ofReal (|a| * Analysis.cn m f) := by
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.iterPartial_const_mul]
  change |a * iteratedPartialDeriv w f x| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Analysis.abs_iterPartial_le_cn hf w hw x) (abs_nonneg _)

/-- A partial derivative costs one order: `‖∂ᵢF‖_(C^m) ≤ cn (m + 1) F`, with finite norm. -/
theorem corrector_residual_small_pd_aux {m : ℕ} {F : R2 → ℝ}
    (hF : Analysis.cnorm (m + 1) F ≠ ⊤) (i : Fin 2) :
    Analysis.cnorm m (pd i F) ≤ ENNReal.ofReal (Analysis.cn (m + 1) F) ∧
    Analysis.cnorm m (pd i F) ≠ ⊤ ∧
    Analysis.cn m (pd i F) ≤ Analysis.cn (m + 1) F := by
  have hpd : pd i F = iteratedPartialDeriv [i] F := rfl
  have h1 : Analysis.cnorm m (pd i F) ≤ ENNReal.ofReal (Analysis.cn (m + 1) F) := by
    refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
    rw [hpd, ← Analysis.iterPartial_append]
    exact Analysis.abs_iterPartial_le_cn hF (w ++ [i]) (by simp; omega) x
  have h2 : Analysis.cnorm m (pd i F) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  exact ⟨h1, h2, (Analysis.cnorm_le_ofReal_iff h2 (Analysis.cn_nonneg _ _)).1 h1⟩

/-- Each component of the Biot–Savart velocity of a smooth `ζ` supported in the ball of radius `ρ`
has `C^m` norm at most `2ρ cn m ζ`. -/
theorem corrector_residual_small_bs_aux {ρ : ℝ} (hρ : 0 < ρ) {ζ : R2 → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hsupp : tsupport ζ ⊆ Metric.ball (0 : R2) ρ) (m : ℕ) (i : Fin 2) :
    Analysis.cnorm m (fun x ↦ biotSavart ζ x i) ≤ ENNReal.ofReal (2 * ρ * Analysis.cn m ζ) ∧
    Analysis.cnorm m (fun x ↦ biotSavart ζ x i) ≠ ⊤ ∧
    Analysis.cn m (fun x ↦ biotSavart ζ x i) ≤ 2 * ρ * Analysis.cn m ζ := by
  have hP := Lit.potential_theory_R2
  have hc : HasCompactSupport ζ := IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ρ)
    (isClosed_tsupport ζ) (hsupp.trans Metric.ball_subset_closedBall)
  have htop : Analysis.cnorm m ζ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hζ.of_le (by exact_mod_cast le_top)) hc).ne
  have hbd : ∀ w : List (Fin 2), w.length ≤ m → ∀ y, |iteratedPartialDeriv w ζ y| ≤
      Analysis.cn m ζ :=
    fun w hw y ↦ Analysis.abs_iterPartial_le_cn htop w hw y
  have h1 : Analysis.cnorm m (fun x ↦ biotSavart ζ x i) ≤
      ENNReal.ofReal (2 * ρ * Analysis.cn m ζ) := by
    refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
    have hζs : ContDiff ℝ ∞ (iteratedPartialDeriv w ζ) := contDiff_top_iteratedPartialDeriv hζ w
    have hζsupp : tsupport (iteratedPartialDeriv w ζ) ⊆ Metric.ball (0 : R2) ρ :=
      (tsupport_iteratedPartialDeriv_subset w _).trans hsupp
    have hsup := biotSavart_sup hP ρ hρ (iteratedPartialDeriv w ζ) hζs hζsupp _ (hbd w hw) x
    rw [biotSavart_iterPartial_comm hP ζ hζ hc w i]
    have hci : |biotSavart (iteratedPartialDeriv w ζ) x i| ≤
        ‖biotSavart (iteratedPartialDeriv w ζ) x‖ := by
      have := PiLp.norm_apply_le (biotSavart (iteratedPartialDeriv w ζ) x) i
      rwa [Real.norm_eq_abs] at this
    exact hci.trans hsup
  have h2 : Analysis.cnorm m (fun x ↦ biotSavart ζ x i) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have h0 : 0 ≤ 2 * ρ * Analysis.cn m ζ := by have := Analysis.cn_nonneg m ζ; positivity
  exact ⟨h1, h2, (Analysis.cnorm_le_ofReal_iff h2 h0).1 h1⟩

/-- `C^m` bound for an advection: `cn m (u · ∇F) ≤ 2 · 2 ^ m bu cn (m + 1) F` when each component of
`u` has `cn m ≤ bu`. -/
theorem corrector_residual_small_advect_aux {m : ℕ} {u : R2 → R2} {F : R2 → ℝ} {bu : ℝ}
    (hu : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ u x i) ∧ Analysis.cnorm m (fun x ↦ u x i) ≠ ⊤ ∧
      Analysis.cn m (fun x ↦ u x i) ≤ bu)
    (hF : ContDiff ℝ ∞ F) (hFt : Analysis.cnorm (m + 1) F ≠ ⊤) :
    Analysis.cnorm m (advect u F) ≠ ⊤ ∧ Analysis.cn m (advect u F) ≤
      2 * (2 ^ m * bu * Analysis.cn (m + 1) F) := by
  have hpdF : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i F) := fun i ↦ contDiff_top_partialDeriv (i := i) hF
  have hterm : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ u x i * pd i F x) ≠ ⊤ ∧
      Analysis.cn m (fun x ↦ u x i * pd i F x) ≤ 2 ^ m * bu * Analysis.cn (m + 1) F := by
    intro i
    obtain ⟨hus, hut, hub⟩ := hu i
    obtain ⟨-, hpt, hpb⟩ := corrector_residual_small_pd_aux hFt i
    have hum : ContDiff ℝ m (fun x ↦ u x i) := hus.of_le (by exact_mod_cast le_top)
    have hpm : ContDiff ℝ m (pd i F) := (hpdF i).of_le (by exact_mod_cast le_top)
    have hfin : Analysis.cnorm m (fun x ↦ u x i * pd i F x) ≠ ⊤ := by
      have h := Analysis.cnorm_mul_le hum hpm
      refine ne_top_of_le_ne_top ?_ h
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hut) hpt
    refine ⟨hfin, (Analysis.cn_mul_le hum hpm hut hpt).trans ?_⟩
    have h0 : 0 ≤ Analysis.cn m (pd i F) := Analysis.cn_nonneg _ _
    have hbu0 : 0 ≤ bu := (Analysis.cn_nonneg _ _).trans hub
    calc 2 ^ m * Analysis.cn m (fun x ↦ u x i) * Analysis.cn m (pd i F) ≤
          2 ^ m * bu * Analysis.cn (m + 1) F :=
          mul_le_mul (mul_le_mul_of_nonneg_left hub (by positivity)) hpb h0 (by positivity)
      _ = _ := rfl
  have hfun : advect u F = fun x ↦ u x 0 * pd 0 F x + u x 1 * pd 1 F x := by funext x; rfl
  rw [hfun]
  have hc0 : ContDiff ℝ m (fun x ↦ u x 0 * pd 0 F x) :=
    ((hu 0).1.mul (hpdF 0)).of_le (by exact_mod_cast le_top)
  have hc1 : ContDiff ℝ m (fun x ↦ u x 1 * pd 1 F x) :=
    ((hu 1).1.mul (hpdF 1)).of_le (by exact_mod_cast le_top)
  constructor
  · have h := Analysis.cnorm_finset_sum_le m (fun k ↦
        if k = 0 then fun x ↦ u x 0 * pd 0 F x else fun x ↦ u x 1 * pd 1 F x) 2
      (by intro k _; by_cases h0 : k = 0 <;> simp [h0, hc0, hc1])
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    simp only [show (1 : ℕ) = 0 ↔ False from by decide, ite_true, ite_false] at h
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(hterm 0).1, (hterm 1).1⟩) h
  · calc Analysis.cn m (fun x ↦ u x 0 * pd 0 F x + u x 1 * pd 1 F x)
        ≤ Analysis.cn m (fun x ↦ u x 0 * pd 0 F x) + Analysis.cn m (fun x ↦ u x 1 * pd 1 F x) :=
          Analysis.cn_add_le hc0 hc1 (hterm 0).1 (hterm 1).1
      _ ≤ 2 ^ m * bu * Analysis.cn (m + 1) F + 2 ^ m * bu * Analysis.cn (m + 1) F :=
        add_le_add (hterm 0).2 (hterm 1).2
      _ = 2 * (2 ^ m * bu * Analysis.cn (m + 1) F) := by ring

/-- A finite sum of smooth compactly supported functions is smooth and compactly supported. -/
theorem corrector_residual_small_sumreg_aux {ι : Type*} (s : Finset ι) (F : ι → R2 → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i) ∧ HasCompactSupport (F i)) :
    ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ s, F i x) ∧ HasCompactSupport (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨contDiff_const, HasCompactSupport.zero⟩
  | insert a s ha ih =>
    obtain ⟨hc, hs⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfa := hF a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨hfa.1.add hc, hfa.2.add hs⟩

/-- A presentation with smooth compactly supported temperature coefficients has smooth compactly
supported realised temperature. -/
theorem corrector_residual_small_realTh_aux {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (N : ℝ)
    (P : Pres2) (t : ℝ) (hg : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.th.g l q t) ∧
      HasCompactSupport (P.th.g l q t)) :
    ContDiff ℝ ∞ (Pres2.realTh R.X N P t) ∧ HasCompactSupport (Pres2.realTh R.X N P t) := by
  have hXs : ContDiff ℝ ∞ (R.X t) := uLayer_decay_X_aux R t
  have hfun : Pres2.realTh R.X N P t = fun x ↦
      ∑ lq ∈ Finset.range (P.th.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
      P.th.g lq.1 lq.2 t x * Real.sin (Pres2.phase R.X N lq.1 lq.2 t x) := by
    funext x; unfold Pres2.realTh; rw [Finset.sum_product]
  rw [hfun]
  refine corrector_residual_small_sumreg_aux _ _ fun lq _ ↦
      ⟨(hg lq.1 lq.2).1.mul ?_, (hg lq.1 lq.2).2.mul_right⟩
  unfold Pres2.phase
  exact Real.contDiff_sin.comp ((contDiff_const.mul hXs).add contDiff_const)

/-- The velocity, temperature and vorticity of a well formed background are smooth at each time of
the stage. -/
private theorem corrector_residual_small_bg_aux (B : Background) (hB : B.WellFormed) :
    ∀ t ∈ Icc B.tIn B.τ,
    ContDiff ℝ ∞ (B.U t) ∧ ContDiff ℝ ∞ (B.Th t) ∧ ContDiff ℝ ∞ (B.Om t) := by
  intro t ht
  have hUt : ContDiff ℝ ∞ (B.U t) :=
    hB.smoothU.comp_contDiff (contDiff_prodMk_right t) (fun y ↦ Set.mk_mem_prod ht (mem_univ y))
  have hTht : ContDiff ℝ ∞ (B.Th t) :=
    hB.smoothTh.comp_contDiff (contDiff_prodMk_right t) (fun y ↦ Set.mk_mem_prod ht (mem_univ y))
  have hUi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y ↦ B.U t y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hUt
  have hpd : ∀ (j i : Fin 2), ContDiff ℝ ∞ (pd j (fun y ↦ B.U t y i)) := fun j i ↦
    contDiff_top_partialDeriv (i := j) (hUi i)
  have hcurl : ContDiff ℝ ∞ (curl2 (B.U t)) := (hpd 0 1).sub (hpd 1 0)
  have heq : B.Om t = curl2 (B.U t) := funext (hB.Om_eq t ht)
  exact ⟨hUt, hTht, heq ▸ hcurl⟩

/-- A presentation with smooth compactly supported vorticity coefficients has smooth compactly
supported realised vorticity. -/
private theorem corrector_residual_small_realOm_aux {κ : ℝ} {M : ℕ} {B : Background}
    (R : RecipeKin κ M B) (N : ℝ)
    (P : Pres2) (t : ℝ) (hg : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.om.g l q t) ∧
      HasCompactSupport (P.om.g l q t)) :
    ContDiff ℝ ∞ (Pres2.realOm R.X N P t) ∧ HasCompactSupport (Pres2.realOm R.X N P t) := by
  have hXs : ContDiff ℝ ∞ (R.X t) := uLayer_decay_X_aux R t
  have hfun : Pres2.realOm R.X N P t = fun x ↦
      ∑ lq ∈ Finset.range (P.om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
      P.om.g lq.1 lq.2 t x * Real.cos (Pres2.phase R.X N lq.1 lq.2 t x) := by
    funext x; unfold Pres2.realOm; rw [Finset.sum_product]
  rw [hfun]
  refine corrector_residual_small_sumreg_aux _ _ fun lq _ ↦
      ⟨(hg lq.1 lq.2).1.mul ?_, (hg lq.1 lq.2).2.mul_right⟩
  unfold Pres2.phase
  exact Real.contDiff_cos.comp ((contDiff_const.mul hXs).add contDiff_const)

/-- A bound `cnorm k g ≤ r` gives a finite norm with `cn k g ≤ max r 0`. -/
theorem corrector_residual_small_cnmax_aux {k : ℕ} {g : R2 → ℝ} {r : ℝ}
    (h : Analysis.cnorm k g ≤ ENNReal.ofReal r) :
    Analysis.cnorm k g ≠ ⊤ ∧ Analysis.cn k g ≤ max r 0 :=
  ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h, cn_le_max_of_cnorm_le h⟩

/-- The support of `u · ∇f` lies in the support of `f`. -/
theorem corrector_residual_small_tsadv_aux (u : R2 → R2) (f : R2 → ℝ) : tsupport (advect u f) ⊆
    tsupport f := by
  refine closure_minimal (fun x hx ↦ by_contra fun h' ↦ (Function.mem_support.mp hx) ?_)
      (isClosed_tsupport f)
  have hev : f =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem ((isClosed_tsupport f).isOpen_compl.mem_nhds h')
      fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  unfold advect pd
  rw [hev.fderiv_eq]
  simp

/-- Product of bounds of the form `U ^ i N ^ j`. -/
theorem corrector_residual_small_Umul_aux {U N a b : ℝ} {i j k l : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ≤ U ^ i * N ^ j) (h2 : b ≤ U ^ k * N ^ l) : a * b ≤ U ^ (i + k) * N ^ (j + l) := by
  have hU : 0 ≤ U ^ i * N ^ j := ha.trans h1
  calc a * b ≤ (U ^ i * N ^ j) * (U ^ k * N ^ l) := mul_le_mul h1 h2 hb hU
    _ = U ^ (i + k) * N ^ (j + l) := by rw [pow_add, pow_add]; ring

/-- Bounds of the form `U ^ i N ^ j` are monotone in the exponents when `U, N ≥ 1`. -/
theorem corrector_residual_small_Umono_aux {U N a : ℝ} {i j k l : ℕ} (hU : 1 ≤ U) (hN : 1 ≤ N)
    (hik : i ≤ k) (hjl : j ≤ l) (h : a ≤ U ^ i * N ^ j) : a ≤ U ^ k * N ^ l :=
  h.trans (mul_le_mul (pow_le_pow_right₀ hU hik) (pow_le_pow_right₀ hN hjl) (by positivity)
    (by positivity))

/-- Two bounds `U ^ i N ^ j` add up to at most `U ^ (i + 1) N ^ j` when `U ≥ 2`. -/
theorem corrector_residual_small_Uadd_aux {U N a b : ℝ} {i j : ℕ} (hU : 2 ≤ U) (hN : 1 ≤ N)
    (h1 : a ≤ U ^ i * N ^ j) (h2 : b ≤ U ^ i * N ^ j) : a + b ≤ U ^ (i + 1) * N ^ j := by
  have h0 : 0 ≤ U ^ i * N ^ j := by positivity
  calc a + b ≤ 2 * (U ^ i * N ^ j) := by linarith
    _ ≤ U * (U ^ i * N ^ j) := mul_le_mul_of_nonneg_right hU h0
    _ = U ^ (i + 1) * N ^ j := by rw [pow_succ]; ring

/-- The residual of the zero mean correction is small. Above a threshold, for any `Kexp`, the
residual `corrResTh`, `corrResOm` that the correction `c(t) χ_c` of the vorticity leaves is at most
`N ^ (-Kexp)` in `C^m₀` plus velocity norm. The correction coefficient is tiny because the pieces
have almost zero mean. -/
theorem corrector_residual_small (Pr : Profiles) (β Cg : ℝ) (Kexp : ℕ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (corrResTh Pr p R Nprev t) +
          velCnorm p.m0 (biotSavart (corrResOm Pr p R Nprev t)) ≤
          ENNReal.ofReal (p.N ^ (-(Kexp : ℝ))) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  by_cases hPT : PotentialTheoryR2
  swap
  · exact ⟨0, fun p _ _ κ B R K Nprev _ _ _ _ hP ↦ absurd hP hPT⟩
  set m : ℕ := Nat.floor (1 / (8 * β)) - 10 with hmdef
  set K' : ℕ := Kexp + m + 8 with hK'
  obtain ⟨Nc, hc⟩ := corrector_small Pr β Cg K'
  obtain ⟨Nθ, hθ⟩ := cnorm_thetaLayer_le Pr β Cg
  obtain ⟨Cθ, hCθ⟩ := hθ (m + 1)
  obtain ⟨Nω, hω⟩ := cnorm_omegaLayer_le Pr β Cg
  obtain ⟨Cω0, hCω0⟩ := hω m
  obtain ⟨Cω1, hCω1⟩ := hω (m + 1)
  obtain ⟨Ns, hs⟩ := uLayer_decay_smooth_aux Pr β Cg
  obtain ⟨N0, h0⟩ := piece_smooth Pr β Cg
  obtain ⟨ρχ, hρχ0, hρχ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ tsupport Pr.χc ⊆ Metric.ball (0 : R2) ρ := by
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : R2)).1 Pr.hχc.compact.isBounded
    exact ⟨max r 1, by positivity, hr.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  set cχ0 : ℝ := Analysis.cn m Pr.χc with hcχ0
  set cχ1 : ℝ := Analysis.cn (m + 1) Pr.χc with hcχ1
  have hcχ00 : 0 ≤ cχ0 := Analysis.cn_nonneg _ _
  have hcχ10 : 0 ≤ cχ1 := Analysis.cn_nonneg _ _
  set Λ0 : ℝ := 2 ^ (m + 1) + ρχ + cχ0 + cχ1 + |Cθ| + |Cω0| + |Cω1| + 8 with hΛ0
  set emax : ℝ := |Cg| * (m + 2) + |Cθ| + |Cω0| + |Cω1| + 1 with hemax
  have hΛ2 : 2 ≤ Λ0 := by
    have : (0 : ℝ) ≤ 2 ^ (m + 1) := by positivity
    linarith [abs_nonneg Cθ, abs_nonneg Cω0, abs_nonneg Cω1]
  have hemax0 : 0 ≤ emax := by positivity
  obtain ⟨NA, hNA⟩ := polylog_absorb (Λ0 ^ 19) (19 * emax) 5 (by norm_num)
  clear_value cχ0 cχ1 Λ0 emax
  refine ⟨max (max (max Nc Nθ) (max Nω Ns)) (max (max N0 NA) 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hGl hA hP t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hNc, hNθ⟩, hNω, hNs⟩, ⟨hN0, hNA'⟩, -⟩ := hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hm : p.m0 = m := by rw [hmdef, LayerParams.m0, hpβ]
  have hwf := hH.wf
  set U : ℝ := Λ0 * Real.log p.N ^ emax with hU
  have hLe1 : 1 ≤ Real.log p.N ^ emax := Real.one_le_rpow hlog hemax0
  have hU2 : 2 ≤ U := by rw [hU]; nlinarith only [hΛ2, hLe1]
  have hU1 : 1 ≤ U := by linarith only [hU2]
  have hU0 : 0 ≤ U := by linarith only [hU2]
  have hΛU : Λ0 ≤ U := by rw [hU]; nlinarith only [hΛ2, hLe1]
  have hLpow : ∀ a : ℝ, |a| ≤ emax → Real.log p.N ^ a ≤ Real.log p.N ^ emax := fun a ha ↦
    Real.rpow_le_rpow_of_exponent_le hlog ((le_abs_self a).trans ha)
  have hLU : ∀ a : ℝ, |a| ≤ emax → Real.log p.N ^ a ≤ U := fun a ha ↦ by
    rw [hU]; exact (hLpow a ha).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hlog0 _) (by linarith only [hΛ2]))
  clear_value U
  have hUp : ∀ k : ℕ, 0 ≤ U ^ k := fun k ↦ pow_nonneg hU0 k
  have hNp : ∀ k : ℕ, 0 ≤ p.N ^ k := fun k ↦ pow_nonneg hNpos.le k
  have hUN : ∀ j k : ℕ, 0 ≤ U ^ j * p.N ^ k := fun j k ↦ mul_nonneg (hUp j) (hNp k)
  have hP0 : 0 ≤ K.P := by linarith only [K.P_one]
  have hgauge1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hgaugeL : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hP1 : 1 ≤ K.P := K.P_one
  have hPL : K.P ≤ Real.log p.N ^ |Cg| := hG.P.trans hgaugeL
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have hγL : p.gammaStar ≤ Real.log p.N ^ |Cg| := hG.gammaStar.trans hgaugeL
  have habsCg : |(|Cg|)| ≤ emax := by
    rw [abs_abs, hemax]
    have h1 : |Cg| ≤ |Cg| * (m + 2) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    linarith only [h1, abs_nonneg Cθ, abs_nonneg Cω0, abs_nonneg Cω1]
  have hLCgU : Real.log p.N ^ |Cg| ≤ U := hLU _ habsCg
  have hPU : K.P ≤ U := hPL.trans hLCgU
  have hPpow : ∀ n : ℕ, n ≤ m + 2 → K.P ^ n ≤ U := by
    intro n hn
    have h1 : K.P ^ n ≤ (Real.log p.N ^ |Cg|) ^ n := pow_le_pow_left₀ (by linarith only [hP1]) hPL n
    have h2 : (Real.log p.N ^ |Cg|) ^ n = Real.log p.N ^ ((n : ℝ) * |Cg|) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; ring_nf
    rw [h2] at h1
    refine h1.trans (hLU _ ?_)
    rw [abs_of_nonneg (by positivity), hemax]
    have : (n : ℝ) * |Cg| ≤ |Cg| * (m + 2) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (abs_nonneg _)
    linarith only [this, abs_nonneg Cθ, abs_nonneg Cω0, abs_nonneg Cω1]
  have h2m1 : (0 : ℝ) ≤ 2 ^ (m + 1) := by positivity
  have h2m0 : (0 : ℝ) ≤ 2 ^ m := by positivity
  have habs3 : 0 ≤ |Cθ| + |Cω0| + |Cω1| := by positivity
  have hρχΛ : ρχ ≤ Λ0 := by rw [hΛ0]; linarith only [h2m1, habs3, hcχ00, hcχ10]
  have hcχ0Λ : cχ0 ≤ Λ0 := by rw [hΛ0]; linarith only [h2m1, habs3, hρχ0, hcχ10]
  have hcχ1Λ : cχ1 ≤ Λ0 := by rw [hΛ0]; linarith only [h2m1, habs3, hρχ0, hcχ00]
  have h2mΛ : (2 : ℝ) ^ m ≤ Λ0 := by
    rw [hΛ0, pow_succ]; linarith only [h2m0, habs3, hρχ0, hcχ00, hcχ10]
  have hρχU : ρχ ≤ U := hρχΛ.trans hΛU
  have hcχ0U : cχ0 ≤ U := hcχ0Λ.trans hΛU
  have hcχ1U : cχ1 ≤ U := hcχ1Λ.trans hΛU
  have h2mU : (2 : ℝ) ^ m ≤ U := h2mΛ.trans hΛU
  have hCLU : ∀ C : ℝ, |C| ≤ |Cθ| + |Cω0| + |Cω1| → max (C * Real.log p.N ^ C) 0 ≤ U * U := by
    intro C hC
    refine max_le ?_ (by positivity)
    have hCe : |C| ≤ emax := by
      rw [hemax]; have : (0 : ℝ) ≤ |Cg| * (m + 2) := by positivity
      linarith only [hC, this]
    have hCΛ : |C| ≤ Λ0 := by rw [hΛ0]; linarith only [hC, h2m1, hρχ0, hcχ00, hcχ10]
    have hCU : |C| ≤ U := hCΛ.trans hΛU
    calc C * Real.log p.N ^ C ≤ |C| * Real.log p.N ^ C := mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg hlog0 _)
      _ ≤ U * U := mul_le_mul hCU (hLU C hCe) (Real.rpow_nonneg hlog0 _) hU0
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  obtain ⟨hk0, hkle, -⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  have hνU : B.nu κ p.N ≤ U * p.N := by
    unfold Background.nu
    have h1 : Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) :=
      Real.sqrt_le_sqrt ((div_le_self hk0.le hA1).trans hkle)
    have h2 : Real.sqrt (p.gauge Cg) ≤ p.gauge Cg :=
      calc Real.sqrt (p.gauge Cg) ≤
            Real.sqrt (p.gauge Cg ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hgauge1])
        _ = p.gauge Cg := Real.sqrt_sq (by linarith only [hgauge1])
    calc p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * U :=
          mul_le_mul_of_nonneg_left ((h1.trans h2).trans (hgaugeL.trans hLCgU)) hNpos.le
      _ = U * p.N := mul_comm _ _
  have hθp1 : p.thetaPark ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [p.β_le])
  have hθp0 : 0 ≤ p.thetaPark := Real.rpow_nonneg hNpos.le _
  set GT : ℝ := R.growth t * p.thetaSeed with hGT
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  have hGT2 : GT ≤ 2 := by have := (hA t ht).2; rw [← hGT] at this; linarith only [this, hθp1]
  have hνGT : B.nu κ p.N * GT ≤ U ^ 2 * p.N ^ 1 := by
    calc B.nu κ p.N * GT ≤ (U * p.N) * 2 := mul_le_mul hνU hGT2 hGT0 (mul_nonneg hU0 hNpos.le)
      _ ≤ (U * p.N) * U := mul_le_mul_of_nonneg_left hU2 (mul_nonneg hU0 hNpos.le)
      _ = U ^ 2 * p.N ^ 1 := by ring
  obtain ⟨hcc, hcc'⟩ := hc p hpβ hNc R K Nprev hG hH hA t ht
  rw [← hGT] at hcc hcc'
  set c : ℝ := corrCoeff Pr p R Nprev t with hcdef
  set c' : ℝ := derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) t with hc'def
  have hNK' : p.N ^ (-(K' : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by simp)
  have hNK'0 : 0 ≤ p.N ^ (-(K' : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hcU : |c| ≤ U ^ 2 * p.N ^ 1 :=
    hcc.trans ((mul_le_of_le_one_right (mul_nonneg hnu hGT0) hNK').trans hνGT)
  clear_value GT
  have hsm := h0 p hpβ hN0 R K Nprev hG hH
  obtain ⟨hΩs, hωs, hzero⟩ := hs p hpβ hNs R K Nprev hG hH t ht
  obtain ⟨hUs, hThs, hOms⟩ := corrector_residual_small_bg_aux B hwf t ht
  have hpieces : ∀ j, 1 ≤ j →
      (ContDiff ℝ ∞ (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ∧
        HasCompactSupport (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t)) ∧
      (ContDiff ℝ ∞ (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
        HasCompactSupport (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t)) := fun j hj ↦
    ⟨corrector_residual_small_realTh_aux R p.N _ t fun l q ↦ (hsm j hj t ht l q).1,
     corrector_residual_small_realOm_aux R p.N _ t fun l q ↦ (hsm j hj t ht l q).2.1⟩
  have hθL : ContDiff ℝ ∞ (thetaLayer Pr p R Nprev t) ∧
      HasCompactSupport (thetaLayer Pr p R Nprev t) := by
    have hfun : thetaLayer Pr p R Nprev t = fun y ↦ ∑ j ∈ Finset.range p.M,
        Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t y := by
      funext y
      unfold thetaLayer
      rw [Finset.sum_range_succ']
      have hz : Pres2.realTh R.X p.N (piece Pr p R Nprev 0) t y = 0 := by
        simp [piece, pieceFam, Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
      rw [hz, add_zero]
    rw [hfun]
    exact corrector_residual_small_sumreg_aux _ _ fun j _ ↦ (hpieces (j + 1) (Nat.succ_pos j)).1
  have hΩc : HasCompactSupport (omegaPieces Pr p R Nprev t) := by
    have hfun : omegaPieces Pr p R Nprev t = fun y ↦ ∑ j ∈ Finset.range p.M,
        Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t y := by
      funext y
      unfold omegaPieces
      rw [Finset.sum_range_succ']
      have hz : Pres2.realOm R.X p.N (piece Pr p R Nprev 0) t y = 0 := by
        simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
      rw [hz, add_zero]
    rw [hfun]
    exact (corrector_residual_small_sumreg_aux _ _ fun j _ ↦ (hpieces (j + 1) (Nat.succ_pos j)).2).2
  have hωc : HasCompactSupport (omegaLayer Pr p R Nprev t) := by
    change HasCompactSupport (fun y ↦
        omegaPieces Pr p R Nprev t y + corrCoeff Pr p R Nprev t * Pr.χc y)
    exact hΩc.add Pr.hχc.compact.mul_left
  have hThc : HasCompactSupport (B.Th t) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) K.P) (isClosed_tsupport _)
      (hGl.thSupp t ht)
  have hOmc : HasCompactSupport (B.Om t) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) K.P) (isClosed_tsupport _)
      (hGl.omSupp t ht)
  have hcV : ContDiff ℝ ∞ (corrVel Pr) := biotSavart_contDiff hP _ Pr.hχc.smooth Pr.hχc.compact
  have huL : ContDiff ℝ ∞ (uLayer Pr p R Nprev t) := biotSavart_contDiff hP _ hωs hωc
  set ρL : ℝ := max (p.gammaStar * p.ell) ρχ + 1 with hρL
  have hρL0 : 0 < ρL := by positivity
  have hωLsupp : tsupport (omegaLayer Pr p R Nprev t) ⊆ Metric.ball (0 : R2) ρL := by
    refine (closure_minimal (fun x hx ↦ by_contra fun h' ↦
        (Function.mem_support.mp hx) (hzero x ?_))
      Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (lt_add_one _))
    intro hmem
    apply h'
    rcases hmem with h1 | h1
    · exact Metric.closedBall_subset_closedBall (le_max_left _ _) h1
    · exact Metric.closedBall_subset_closedBall (le_max_right _ _)
          (Metric.ball_subset_closedBall (hρχ h1))
  have hell1 : p.ell ≤ 1 := by
    unfold LayerParams.ell
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith only [p.β_pos])
  have hγℓU : p.gammaStar * p.ell ≤ U :=
    (mul_le_of_le_one_right (by linarith only [hγ1]) hell1).trans (hγL.trans hLCgU)
  have hρLU : ρL ≤ U ^ 2 * p.N ^ 0 := by
    rw [pow_zero, mul_one, hρL]
    have : max (p.gammaStar * p.ell) ρχ ≤ U := max_le hγℓU hρχU
    nlinarith only [this, hU2]
  set ρG : ℝ := max ρχ (max K.P (p.gammaStar * p.ell)) + 1 with hρG
  have hρG0 : 0 < ρG := by positivity
  have hρGU : ρG ≤ U ^ 2 * p.N ^ 0 := by
    rw [pow_zero, mul_one, hρG]
    have : max ρχ (max K.P (p.gammaStar * p.ell)) ≤ U := max_le hρχU (max_le hPU hγℓU)
    nlinarith only [this, hU2]
  have hmaxmul : ∀ C s Nk : ℝ, 0 ≤ s → 0 ≤ Nk → |C| ≤ |Cθ| + |Cω0| + |Cω1| →
      max (C * Real.log p.N ^ C * s * Nk) 0 ≤ U * U * s * Nk := by
    intro C s Nk hs hNk hC
    have h1 := hCLU C hC
    refine max_le ?_ (mul_nonneg (mul_nonneg (mul_nonneg hU0 hU0) hs) hNk)
    have : C * Real.log p.N ^ C ≤ U * U := (le_max_left _ _).trans h1
    calc C * Real.log p.N ^ C * s * Nk = (C * Real.log p.N ^ C) * (s * Nk) := by ring
      _ ≤ (U * U) * (s * Nk) := mul_le_mul_of_nonneg_right this (mul_nonneg hs hNk)
      _ = U * U * s * Nk := by ring
  have hNnat : ∀ k : ℕ, p.N ^ ((k : ℕ) : ℝ) = p.N ^ k := fun k ↦ Real.rpow_natCast _ _
  have hcVi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ corrVel Pr x i) ∧
      Analysis.cnorm m (fun x ↦ corrVel Pr x i) ≠ ⊤ ∧
      Analysis.cn m (fun x ↦ corrVel Pr x i) ≤ U ^ 3 * p.N ^ 0 := by
    intro i
    obtain ⟨-, hfin, hb⟩ := corrector_residual_small_bs_aux hρχ0 Pr.hχc.smooth hρχ m i
    refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hcV, hfin, hb.trans ?_⟩
    rw [← hcχ0, pow_zero, mul_one]
    calc 2 * ρχ * cχ0 ≤ U * U * U := mul_le_mul (mul_le_mul hU2 hρχU hρχ0.le hU0) hcχ0U hcχ00
          (by positivity)
      _ = U ^ 3 := by ring
  set F : R2 → ℝ := fun y ↦ B.Th t y + thetaLayer Pr p R Nprev t y
  have hFs : ContDiff ℝ ∞ F := hThs.add hθL.1
  have hFc : HasCompactSupport F := hThc.add hθL.2
  have hFfin : Analysis.cnorm (m + 1) F ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hFs.of_le (by exact_mod_cast le_top)) hFc).ne
  have hmle : m + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hm]; omega
  have hmle' : m ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hm]; omega
  obtain ⟨hThfin, hThb⟩ := corrector_residual_small_cnmax_aux (hGl.thGlobal t ht (m + 1) hmle)
  obtain ⟨hθfin, hθb⟩ := corrector_residual_small_cnmax_aux (hCθ p hpβ hNθ R K Nprev hG hH hA t ht)
  have hFb : Analysis.cn (m + 1) F ≤ U ^ 3 * p.N ^ (m + 1) := by
    have h1 := Analysis.cn_add_le (hThs.of_le (by exact_mod_cast le_top))
        (hθL.1.of_le (by exact_mod_cast le_top)) hThfin hθfin
    have hA' : Analysis.cn (m + 1) (B.Th t) ≤ U ^ 2 * p.N ^ (m + 1) := by
      refine hThb.trans ?_
      rw [max_eq_left (pow_nonneg hP0 _)]
      refine (hPpow (m + 1 + 1) (by omega)).trans ?_
      calc U = U ^ 1 * p.N ^ 0 := by ring
        _ ≤ U ^ 2 * p.N ^ (m + 1) := mul_le_mul (pow_le_pow_right₀ hU1 (by norm_num))
            (pow_le_pow_right₀ hN1 (by omega)) (hNp 0) (hUp 2)
    have hB' : Analysis.cn (m + 1) (thetaLayer Pr p R Nprev t) ≤ U ^ 2 * p.N ^ (m + 1) := by
      refine hθb.trans ((hmaxmul Cθ p.thetaPark _ hθp0 (Real.rpow_nonneg hNpos.le _)
          (by linarith only [abs_nonneg Cω0, abs_nonneg Cω1])).trans ?_)
      rw [hNnat]
      calc U * U * p.thetaPark * p.N ^ (m + 1) ≤ U * U * 1 * p.N ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθp1 (mul_nonneg hU0 hU0)) (hNp _)
        _ = U ^ 2 * p.N ^ (m + 1) := by ring
    exact h1.trans (corrector_residual_small_Uadd_aux hU2 hN1 hA' hB')
  obtain ⟨hAfin, hAb⟩ := corrector_residual_small_advect_aux (m := m)
      (u := corrVel Pr) hcVi hFs hFfin
  have hAb' : Analysis.cn m (advect (corrVel Pr) F) ≤ U ^ 8 * p.N ^ (m + 1) := by
    refine hAb.trans ?_
    have h1 : 2 ^ m * (U ^ 3 * p.N ^ 0) ≤ U ^ 4 * p.N ^ 0 := by
      calc 2 ^ m * (U ^ 3 * p.N ^ 0) ≤
            U * (U ^ 3 * p.N ^ 0) := mul_le_mul_of_nonneg_right h2mU (hUN 3 0)
        _ = U ^ 4 * p.N ^ 0 := by ring
    have h2 := corrector_residual_small_Umul_aux (mul_nonneg h2m0 (hUN 3 0))
        (Analysis.cn_nonneg _ _) h1 hFb
    have h2' : 2 ^ m * (U ^ 3 * p.N ^ 0) * Analysis.cn (m + 1) F ≤ U ^ 7 * p.N ^ (m + 1) := by
      simpa using h2
    calc 2 * (2 ^ m * (U ^ 3 * p.N ^ 0) * Analysis.cn (m + 1) F) ≤ U * (U ^ 7 * p.N ^ (m + 1)) :=
          mul_le_mul hU2 h2' (mul_nonneg (mul_nonneg h2m0 (hUN 3 0)) (Analysis.cn_nonneg _ _)) hU0
      _ = U ^ 8 * p.N ^ (m + 1) := by ring
  have hθres : Analysis.cnorm p.m0 (corrResTh Pr p R Nprev t) ≤
      ENNReal.ofReal (|c| * (U ^ 8 * p.N ^ (m + 1))) := by
    rw [hm]
    refine (corrector_residual_small_cmul_aux hAfin c).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left hAb' (abs_nonneg _)
  obtain ⟨_, hωb0⟩ := corrector_residual_small_cnmax_aux (hCω0 p hpβ hNω R K Nprev hG hH hA t ht)
  obtain ⟨hωfin1, hωb1⟩ :=
    corrector_residual_small_cnmax_aux (hCω1 p hpβ hNω R K Nprev hG hH hA t ht)
  rw [mul_assoc (Cω0 * Real.log p.N ^ Cω0) (B.nu κ p.N) p.thetaPark] at hωb0
  rw [mul_assoc (Cω1 * Real.log p.N ^ Cω1) (B.nu κ p.N) p.thetaPark] at hωb1
  have hωL0 : Analysis.cn m (omegaLayer Pr p R Nprev t) ≤ U ^ 3 * p.N ^ (m + 1) := by
    refine hωb0.trans ((hmaxmul Cω0 (B.nu κ p.N * p.thetaPark) _ (mul_nonneg hnu hθp0)
        (Real.rpow_nonneg hNpos.le _)
      (by linarith only [abs_nonneg Cθ, abs_nonneg Cω1])).trans ?_)
    rw [hNnat]
    calc U * U * (B.nu κ p.N * p.thetaPark) * p.N ^ m ≤ U * U * (U * p.N * 1) * p.N ^ m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hνU hθp1 hθp0 (mul_nonneg hU0 hNpos.le)) (mul_nonneg hU0 hU0)) (hNp _)
      _ = U ^ 3 * p.N ^ (m + 1) := by ring
  have hωL1 : Analysis.cn (m + 1) (omegaLayer Pr p R Nprev t) ≤ U ^ 3 * p.N ^ (m + 2) := by
    refine hωb1.trans ((hmaxmul Cω1 (B.nu κ p.N * p.thetaPark) _ (mul_nonneg hnu hθp0)
        (Real.rpow_nonneg hNpos.le _)
      (by linarith only [abs_nonneg Cθ, abs_nonneg Cω0])).trans ?_)
    rw [hNnat]
    calc U * U * (B.nu κ p.N * p.thetaPark) * p.N ^ (m + 1) ≤
          U * U * (U * p.N * 1) * p.N ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hνU hθp1 hθp0 (mul_nonneg hU0 hNpos.le)) (mul_nonneg hU0 hU0)) (hNp _)
      _ = U ^ 3 * p.N ^ (m + 2) := by ring
  set W : R2 → R2 := fun y ↦ B.U t y + uLayer Pr p R Nprev t y with hWdef
  have hWs : ContDiff ℝ ∞ W := hUs.add huL
  have hWi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ W x i) ∧ Analysis.cnorm m (fun x ↦ W x i) ≠ ⊤ ∧
      Analysis.cn m (fun x ↦ W x i) ≤ U ^ 7 * p.N ^ (m + 1) := by
    intro i
    obtain ⟨hUfin, hUb⟩ := corrector_residual_small_cnmax_aux (hGl.uGlobal t ht i m hmle')
    obtain ⟨-, huLfin, huLb⟩ := corrector_residual_small_bs_aux hρL0 hωs hωLsupp m i
    have hUis : ContDiff ℝ ∞ (fun x ↦ B.U t x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hUs
    have huLs : ContDiff ℝ ∞ (fun x ↦ uLayer Pr p R Nprev t x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp huL
    have hfun : (fun x ↦ W x i) = fun x ↦ B.U t x i + uLayer Pr p R Nprev t x i := by rfl
    rw [hfun]
    have hA' : Analysis.cn m (fun x ↦ B.U t x i) ≤ U ^ 6 * p.N ^ (m + 1) := by
      refine hUb.trans ?_
      rw [max_eq_left (pow_nonneg hP0 _)]
      refine (hPpow (m + 1) (by omega)).trans ?_
      calc U = U ^ 1 * p.N ^ 0 := by ring
        _ ≤ U ^ 6 * p.N ^ (m + 1) := mul_le_mul (pow_le_pow_right₀ hU1 (by norm_num))
            (pow_le_pow_right₀ hN1 (by omega)) (hNp 0) (hUp 6)
    have hB' : Analysis.cn m (fun x ↦ uLayer Pr p R Nprev t x i) ≤ U ^ 6 * p.N ^ (m + 1) := by
      refine huLb.trans ?_
      have h1 : 2 * ρL ≤ U ^ 3 * p.N ^ 0 := by
        calc 2 * ρL ≤ U * (U ^ 2 * p.N ^ 0) := mul_le_mul hU2 hρLU (by linarith only [hρL0]) hU0
          _ = U ^ 3 * p.N ^ 0 := by ring
      have := corrector_residual_small_Umul_aux (by linarith only [hρL0])
          (Analysis.cn_nonneg _ _) h1 hωL0
      simpa using this
    have hUim : ContDiff ℝ m (fun x ↦ B.U t x i) := hUis.of_le (by exact_mod_cast le_top)
    have huLm : ContDiff ℝ m (fun x ↦ uLayer Pr p R Nprev t x i) :=
      huLs.of_le (by exact_mod_cast le_top)
    have hsum := Analysis.cn_add_le hUim huLm hUfin huLfin
    refine ⟨hUis.add huLs, ?_, hsum.trans (corrector_residual_small_Uadd_aux hU2 hN1 hA' hB')⟩
    have h := Analysis.cnorm_finset_sum_le m (fun k ↦
        if k = 0 then fun x ↦ B.U t x i else fun x ↦ uLayer Pr p R Nprev t x i) 2
      (by intro k _; by_cases h0 : k = 0 <;> simp [h0, hUim, huLm])
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    simp only [show (1 : ℕ) = 0 ↔ False from by decide, ite_true, ite_false] at h
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hUfin, huLfin⟩) h
  have hχfin : Analysis.cnorm (m + 1) Pr.χc ≠ ⊤ :=
    (Analysis.cnorm_lt_top (Pr.hχc.smooth.of_le (by exact_mod_cast le_top)) Pr.hχc.compact).ne
  obtain ⟨hG1fin, hG1b⟩ := corrector_residual_small_advect_aux (m := m)
      (u := W) hWi Pr.hχc.smooth hχfin
  have hG1b' : Analysis.cn m (advect W Pr.χc) ≤ U ^ 10 * p.N ^ (m + 1) := by
    refine hG1b.trans ?_
    rw [← hcχ1]
    calc 2 * (2 ^ m * (U ^ 7 * p.N ^ (m + 1)) * cχ1) ≤ U * (U * (U ^ 7 * p.N ^ (m + 1)) * U) := by
          refine mul_le_mul hU2 (mul_le_mul
              (mul_le_mul_of_nonneg_right h2mU (hUN 7 (m + 1))) hcχ1U hcχ10
            (mul_nonneg hU0 (hUN 7 (m + 1)))) (mul_nonneg
              (mul_nonneg h2m0 (hUN 7 (m + 1))) hcχ10) hU0
      _ = U ^ 10 * p.N ^ (m + 1) := by ring
  set OP : R2 → ℝ := fun y ↦ B.Om t y + omegaPieces Pr p R Nprev t y with hOPdef
  have hOPs : ContDiff ℝ ∞ OP := hOms.add hΩs
  have hOPc : HasCompactSupport OP := hOmc.add hΩc
  have hOPfin : Analysis.cnorm (m + 1) OP ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hOPs.of_le (by exact_mod_cast le_top)) hOPc).ne
  obtain ⟨hOmfin, hOmb⟩ := corrector_residual_small_cnmax_aux (hGl.omGlobal t ht (m + 1) hmle)
  have hΩpfun : omegaPieces Pr p R Nprev t = fun y ↦
      omegaLayer Pr p R Nprev t y + (-c) * Pr.χc y := by
    funext y; simp only [omegaLayer, hcdef]; ring
  have hΩfin : Analysis.cnorm (m + 1) (omegaPieces Pr p R Nprev t) ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hΩs.of_le (by exact_mod_cast le_top)) hΩc).ne
  have hΩb : Analysis.cn (m + 1) (omegaPieces Pr p R Nprev t) ≤ U ^ 4 * p.N ^ (m + 2) := by
    rw [hΩpfun]
    have hcχfin : Analysis.cnorm (m + 1) (fun y ↦ (-c) * Pr.χc y) ≠ ⊤ := by
      have := corrector_residual_small_cmul_aux hχfin (-c)
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
    have h1 := Analysis.cn_add_le (hωs.of_le (by exact_mod_cast le_top))
      ((contDiff_const.mul Pr.hχc.smooth).of_le (by exact_mod_cast le_top)) hωfin1 hcχfin
    have h2 : Analysis.cn (m + 1) (fun y ↦ (-c) * Pr.χc y) ≤ U ^ 3 * p.N ^ (m + 2) := by
      rw [Analysis.cn_smul, abs_neg, ← hcχ1]
      have h3 : cχ1 ≤ U ^ 1 * p.N ^ 0 := by simpa using hcχ1U
      have := corrector_residual_small_Umul_aux (abs_nonneg _) hcχ10 hcU h3
      exact corrector_residual_small_Umono_aux hU1 hN1 (by norm_num) (by omega) this
    have h3 : Analysis.cn (m + 1) (omegaLayer Pr p R Nprev t) ≤ U ^ 3 * p.N ^ (m + 2) := hωL1
    exact h1.trans (corrector_residual_small_Uadd_aux hU2 hN1 h3 h2)
  have hOPb : Analysis.cn (m + 1) OP ≤ U ^ 5 * p.N ^ (m + 2) := by
    have h1 := Analysis.cn_add_le (hOms.of_le (by exact_mod_cast le_top))
        (hΩs.of_le (by exact_mod_cast le_top)) hOmfin hΩfin
    have hA' : Analysis.cn (m + 1) (B.Om t) ≤ U ^ 4 * p.N ^ (m + 2) := by
      refine hOmb.trans ?_
      rw [max_eq_left (pow_nonneg hP0 _)]
      refine (hPpow (m + 1 + 1) (by omega)).trans ?_
      calc U = U ^ 1 * p.N ^ 0 := by ring
        _ ≤ U ^ 4 * p.N ^ (m + 2) := mul_le_mul (pow_le_pow_right₀ hU1 (by norm_num))
            (pow_le_pow_right₀ hN1 (by omega)) (hNp 0) (hUp 4)
    exact h1.trans (corrector_residual_small_Uadd_aux hU2 hN1 hA' hΩb)
  obtain ⟨hG2fin, hG2b⟩ := corrector_residual_small_advect_aux (m := m)
      (u := corrVel Pr) hcVi hOPs hOPfin
  have hG2b' : Analysis.cn m (advect (corrVel Pr) OP) ≤ U ^ 10 * p.N ^ (m + 2) := by
    refine hG2b.trans ?_
    have h1 : 2 ^ m * (U ^ 3 * p.N ^ 0) ≤ U ^ 4 * p.N ^ 0 := by
      calc 2 ^ m * (U ^ 3 * p.N ^ 0) ≤
            U * (U ^ 3 * p.N ^ 0) := mul_le_mul_of_nonneg_right h2mU (hUN 3 0)
        _ = U ^ 4 * p.N ^ 0 := by ring
    have h2 := corrector_residual_small_Umul_aux (mul_nonneg h2m0 (hUN 3 0))
        (Analysis.cn_nonneg _ _) h1 hOPb
    have h2' : 2 ^ m * (U ^ 3 * p.N ^ 0) * Analysis.cn (m + 1) OP ≤ U ^ 9 * p.N ^ (m + 2) := by
      simpa using h2
    calc 2 * (2 ^ m * (U ^ 3 * p.N ^ 0) * Analysis.cn (m + 1) OP) ≤ U * (U ^ 9 * p.N ^ (m + 2)) :=
          mul_le_mul hU2 h2' (mul_nonneg (mul_nonneg h2m0 (hUN 3 0)) (Analysis.cn_nonneg _ _)) hU0
      _ = U ^ 10 * p.N ^ (m + 2) := by ring
  set G : R2 → ℝ := fun x ↦ advect W Pr.χc x + advect (corrVel Pr) OP x with hGdef
  obtain ⟨hG1s, hG1c⟩ := contDiff_advect hWs Pr.hχc.smooth
  obtain ⟨hG2s, hG2c⟩ := contDiff_advect hcV hOPs
  have hGs : ContDiff ℝ ∞ G := hG1s.add hG2s
  have hGc : HasCompactSupport G := (hG1c Pr.hχc.compact).add (hG2c hOPc)
  have hGb : Analysis.cn m G ≤ U ^ 11 * p.N ^ (m + 2) := by
    have h1 := Analysis.cn_add_le (hG1s.of_le (by exact_mod_cast le_top))
        (hG2s.of_le (by exact_mod_cast le_top)) hG1fin hG2fin
    have hA' : Analysis.cn m (advect W Pr.χc) ≤ U ^ 10 * p.N ^ (m + 2) :=
      corrector_residual_small_Umono_aux hU1 hN1 le_rfl (by omega) hG1b'
    exact h1.trans (corrector_residual_small_Uadd_aux hU2 hN1 hA' hG2b')
  set Kc : Set R2 := Metric.closedBall (0 : R2) (max ρχ (max K.P (p.gammaStar * p.ell)))
  have hKcl : IsClosed Kc := Metric.isClosed_closedBall
  have hχK : tsupport Pr.χc ⊆ Kc := hρχ.trans (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  have hOPK : ∀ x ∉ Kc, OP x = 0 := by
    intro x hx
    have hOm : B.Om t x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx
      (Metric.closedBall_subset_closedBall
        ((le_max_left _ _).trans (le_max_right _ _)) (hGl.omSupp t ht h))
    have hωL : omegaLayer Pr p R Nprev t x = 0 := hzero x fun h ↦ hx (by
      rcases h with h | h
      · exact Metric.closedBall_subset_closedBall ((le_max_right _ _).trans (le_max_right _ _)) h
      · exact hχK h)
    have hχ : Pr.χc x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχK h)
    simp only [hOPdef, hOm, zero_add]
    rw [hΩpfun]
    simp only [hωL, hχ, mul_zero, add_zero]
  have hOPts : tsupport OP ⊆ Kc :=
    closure_minimal (fun x hx ↦ by_contra fun h' ↦ (Function.mem_support.mp hx) (hOPK x h')) hKcl
  have hGK : ∀ x ∉ Kc, G x = 0 := by
    intro x hx
    have h1 : advect W Pr.χc x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hx (hχK (corrector_residual_small_tsadv_aux _ _ h))
    have h2 : advect (corrVel Pr) OP x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hx (hOPts (corrector_residual_small_tsadv_aux _ _ h))
    simp only [hGdef, h1, h2, add_zero]
  have hGsupp : tsupport G ⊆ Metric.ball (0 : R2) ρG :=
    (closure_minimal (fun x hx ↦ by_contra fun h' ↦
      (Function.mem_support.mp hx) (hGK x h')) hKcl).trans
      (by rw [hρG]; exact Metric.closedBall_subset_ball (lt_add_one _))
  have hVi : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ biotSavart G x i) ≠ ⊤ ∧
      Analysis.cn m (fun x ↦ biotSavart G x i) ≤ U ^ 14 * p.N ^ (m + 2) := by
    intro i
    obtain ⟨-, hfin, hb⟩ := corrector_residual_small_bs_aux hρG0 hGs hGsupp m i
    refine ⟨hfin, hb.trans ?_⟩
    have h1 : 2 * ρG ≤ U ^ 3 * p.N ^ 0 := by
      calc 2 * ρG ≤ U * (U ^ 2 * p.N ^ 0) := mul_le_mul hU2 hρGU (by linarith only [hρG0]) hU0
        _ = U ^ 3 * p.N ^ 0 := by ring
    have := corrector_residual_small_Umul_aux (by linarith only [hρG0])
        (Analysis.cn_nonneg _ _) h1 hGb
    simpa using this
  have hVs : ContDiff ℝ ∞ (biotSavart G) := biotSavart_contDiff hP _ hGs hGc
  have hχd : Differentiable ℝ Pr.χc := Pr.hχc.smooth.differentiable (by simp)
  have hident : corrResOm Pr p R Nprev t = fun x ↦ c' * Pr.χc x + c * G x := by
    funext x
    have hadv : advect W (fun y ↦ c * Pr.χc y) x = c * advect W Pr.χc x := by
      unfold advect pd
      rw [fderiv_const_mul (hχd x) c]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [corrResOm, hGdef, ← hcdef, ← hc'def, ← hWdef, ← hOPdef]
    rw [hadv]
    ring
  have hvel : biotSavart (corrResOm Pr p R Nprev t) = fun x ↦
      c' • corrVel Pr x + c • biotSavart G x := by
    rw [hident, biotSavart_add _ _ (contDiff_const.mul Pr.hχc.smooth)
        Pr.hχc.compact.mul_left
      (contDiff_const.mul hGs) hGc.mul_left, biotSavart_const_mul Pr.hχc.smooth Pr.hχc.compact,
      biotSavart_const_mul hGs hGc]
    rfl
  have hsmulV : ∀ (a b : ℝ) (Wv : R2 → R2), (∀ i : Fin 2, Analysis.cnorm m (fun x ↦ Wv x i) ≠ ⊤ ∧
      Analysis.cn m (fun x ↦ Wv x i) ≤ b) →
      0 ≤ b → velCnorm m (fun x ↦ a • Wv x) ≤ ENNReal.ofReal (|a| * (2 * b)) := by
    intro a b Wv hWv hb
    unfold velCnorm
    have hfun : ∀ i : Fin 2, (fun x ↦ (a • Wv x) i) = fun x ↦ a * Wv x i := fun i ↦ by rfl
    rw [hfun 0, hfun 1]
    have h0 := (corrector_residual_small_cmul_aux (hWv 0).1 a).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hWv 0).2 (abs_nonneg a)))
    have h1 := (corrector_residual_small_cmul_aux (hWv 1).1 a).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hWv 1).2 (abs_nonneg a)))
    refine (add_le_add h0 h1).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg a) hb) (mul_nonneg (abs_nonneg a) hb)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hωres : velCnorm p.m0 (biotSavart (corrResOm Pr p R Nprev t)) ≤
      ENNReal.ofReal (|c'| * (2 * (U ^ 3 * p.N ^ 0))) +
        ENNReal.ofReal (|c| * (2 * (U ^ 14 * p.N ^ (m + 2)))) := by
    rw [hm, hvel]
    have hsplit := velCnorm_add_le m (fun x ↦ c' • corrVel Pr x)
        (fun x ↦ c • biotSavart G x)
      (hcV.const_smul c') (hVs.const_smul c)
    refine hsplit.trans (add_le_add ?_ ?_)
    · exact hsmulV c' _ (corrVel Pr) (fun i ↦ ⟨(hcVi i).2.1, (hcVi i).2.2⟩) (hUN 3 0)
    · exact hsmulV c _ (biotSavart G) hVi (hUN 14 (m + 2))
  have hU19 : U ^ 19 ≤ p.N ^ 5 := by
    have h := hNA p.N hNA'
    have h1 : U ^ 19 = Λ0 ^ 19 * Real.log p.N ^ (19 * emax) := by
      rw [hU, mul_pow, ← Real.rpow_natCast (Real.log p.N ^ emax), ← Real.rpow_mul hlog0];
          push_cast; ring_nf
    rw [h1]
    have h2 : p.N ^ (5 : ℝ) = p.N ^ 5 := by exact_mod_cast Real.rpow_natCast p.N 5
    rw [← h2]; exact h
  have hU18 : U ^ 18 ≤ p.N ^ 5 := (pow_le_pow_right₀ hU1 (by norm_num)).trans hU19
  have hS : |c| * (U ^ 8 * p.N ^ (m + 1)) +
      (|c'| * (2 * (U ^ 3 * p.N ^ 0)) + |c| * (2 * (U ^ 14 * p.N ^ (m + 2))))
      ≤ p.N ^ (-(Kexp : ℝ)) := by
    have hcb : |c| ≤ U ^ 2 * p.N ^ 1 * p.N ^ (-(K' : ℝ)) :=
      hcc.trans (mul_le_mul_of_nonneg_right hνGT hNK'0)
    have hc'b : |c'| ≤ U ^ 2 * p.N ^ 1 * p.N ^ (-(K' : ℝ)) :=
      hcc'.trans (mul_le_mul_of_nonneg_right hνGT hNK'0)
    have hin : U ^ 8 * p.N ^ (m + 1) + (2 * (U ^ 3 * p.N ^ 0) + 2 * (U ^ 14 * p.N ^ (m + 2))) ≤
        U ^ 16 * p.N ^ (m + 2) := by
      have a1 : U ^ 8 * p.N ^ (m + 1) ≤ U ^ 14 * p.N ^ (m + 2) :=
        corrector_residual_small_Umono_aux hU1 hN1 (by norm_num) (by omega) le_rfl
      have a2 : 2 * (U ^ 3 * p.N ^ 0) ≤ U ^ 14 * p.N ^ (m + 2) := by
        have : 2 * (U ^ 3 * p.N ^ 0) ≤ U ^ 4 * p.N ^ 0 := by
          calc 2 * (U ^ 3 * p.N ^ 0) ≤
                U * (U ^ 3 * p.N ^ 0) := mul_le_mul_of_nonneg_right hU2 (hUN 3 0)
            _ = U ^ 4 * p.N ^ 0 := by ring
        exact corrector_residual_small_Umono_aux hU1 hN1 (by norm_num) (by omega) this
      have a3 : 2 * (U ^ 14 * p.N ^ (m + 2)) ≤ U ^ 15 * p.N ^ (m + 2) := by
        calc 2 * (U ^ 14 * p.N ^ (m + 2)) ≤
              U * (U ^ 14 * p.N ^ (m + 2)) := mul_le_mul_of_nonneg_right hU2 (hUN 14 (m + 2))
          _ = U ^ 15 * p.N ^ (m + 2) := by ring
      have a12 := corrector_residual_small_Uadd_aux hU2 hN1 a1 a2
      have a12' : U ^ 8 * p.N ^ (m + 1) + 2 * (U ^ 3 * p.N ^ 0) ≤ U ^ 15 * p.N ^ (m + 2) := a12
      have a4 := corrector_residual_small_Uadd_aux hU2 hN1 a12' a3
      have a4' : U ^ 8 * p.N ^ (m + 1) + 2 * (U ^ 3 * p.N ^ 0) + 2 * (U ^ 14 * p.N ^ (m + 2)) ≤
          U ^ 16 * p.N ^ (m + 2) := a4
      linarith only [a4']
    have hexp : U ^ 2 * p.N ^ 1 * p.N ^ (-(K' : ℝ)) * (U ^ 16 * p.N ^ (m + 2)) ≤
        p.N ^ (-(Kexp : ℝ)) := by
      have e1 : U ^ 2 * p.N ^ 1 * p.N ^ (-(K' : ℝ)) * (U ^ 16 * p.N ^ (m + 2)) =
          U ^ 18 * (p.N ^ (m + 3) * p.N ^ (-(K' : ℝ))) := by ring
      have e2 : p.N ^ 5 * (p.N ^ (m + 3) * p.N ^ (-(K' : ℝ))) = p.N ^ (-(Kexp : ℝ)) := by
        rw [← mul_assoc, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_add hNpos]
        congr 1
        rw [hK']; push_cast; ring
      rw [e1, ← e2]
      exact mul_le_mul_of_nonneg_right hU18 (mul_nonneg (hNp (m + 3)) hNK'0)
    calc |c| * (U ^ 8 * p.N ^ (m + 1)) + (|c'| * (2 * (U ^ 3 * p.N ^ 0)) +
        |c| * (2 * (U ^ 14 * p.N ^ (m + 2))))
        ≤ (U ^ 2 * p.N ^ 1 * p.N ^ (-(K' : ℝ))) * (U ^ 8 * p.N ^ (m + 1)) +
          ((U ^ 2 * p.N ^ 1 * p.N ^ (-(K' : ℝ))) * (2 * (U ^ 3 * p.N ^ 0)) +
            (U ^ 2 * p.N ^ 1 * p.N ^ (-(K' : ℝ))) * (2 * (U ^ 14 * p.N ^ (m + 2)))) :=
          add_le_add (mul_le_mul_of_nonneg_right hcb (hUN 8 (m + 1)))
            (add_le_add (mul_le_mul_of_nonneg_right hc'b (mul_nonneg zero_le_two (hUN 3 0)))
              (mul_le_mul_of_nonneg_right hcb (mul_nonneg zero_le_two (hUN 14 (m + 2)))))
      _ = (U ^ 2 * p.N ^ 1 * p.N ^ (-(K' : ℝ))) *
          (U ^ 8 * p.N ^ (m + 1) + (2 * (U ^ 3 * p.N ^ 0) + 2 * (U ^ 14 * p.N ^ (m + 2)))) := by
            ring
      _ ≤ (U ^ 2 * p.N ^ 1 * p.N ^ (-(K' : ℝ))) * (U ^ 16 * p.N ^ (m + 2)) :=
          mul_le_mul_of_nonneg_left hin (mul_nonneg (hUN 2 1) hNK'0)
      _ ≤ p.N ^ (-(Kexp : ℝ)) := hexp
  calc Analysis.cnorm p.m0 (corrResTh Pr p R Nprev t) +
        velCnorm p.m0 (biotSavart (corrResOm Pr p R Nprev t))
      ≤ ENNReal.ofReal (|c| * (U ^ 8 * p.N ^ (m + 1))) +
        (ENNReal.ofReal (|c'| * (2 * (U ^ 3 * p.N ^ 0))) +
          ENNReal.ofReal (|c| * (2 * (U ^ 14 * p.N ^ (m + 2))))) :=
        add_le_add hθres hωres
    _ = ENNReal.ofReal (|c| * (U ^ 8 * p.N ^ (m + 1)) +
        (|c'| * (2 * (U ^ 3 * p.N ^ 0)) + |c| * (2 * (U ^ 14 * p.N ^ (m + 2))))) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (hUN 3 0)))
          (mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (hUN 14 (m + 2)))),
          ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (hUN 8 (m + 1)))
          (add_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (hUN 3 0)))
            (mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (hUN 14 (m + 2)))))]
    _ ≤ ENNReal.ofReal (p.N ^ (-(Kexp : ℝ))) := ENNReal.ofReal_le_ofReal hS

/-- `2 N ^ (-1) ≤ N ^ (-1/2)` for `N ≥ 4`. -/
theorem two_mul_rpow_neg_one_le {N : ℝ} (hN : 4 ≤ N) : 2 * N ^ (-(1 : ℝ)) ≤ N ^ (-(1 / 2 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hhalf : N ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hN0.le, ← Real.sqrt_eq_rpow, one_div]
    refine inv_anti₀ (by norm_num) ?_
    rw [show (2 : ℝ) = Real.sqrt
        4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hN
  have hsplit : N ^ (-(1 : ℝ)) = N ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hN0]; norm_num
  rw [hsplit]
  have h0 : 0 ≤ N ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hN0.le _
  nlinarith only [hhalf, h0]

/-- The forcing norm of `M + 1` pieces bounded by `X` plus two corrections bounded by `X / 2` is at
most `(M + 2) * X`. -/
theorem time_rates_force_aux_assemble (m M : ℕ) (X : ℝ) (hX : 0 ≤ X)
    (F G : ℕ → R2 → ℝ) (Ft Gt Cθ Cω : R2 → ℝ)
    (hF : ∀ j < M + 1, ContDiff ℝ ∞ (F j)) (hG : ∀ j < M + 1, ContDiff ℝ ∞ (G j) ∧
      HasCompactSupport (G j))
    (hFt : ContDiff ℝ ∞ Ft) (hGt : ContDiff ℝ ∞ Gt ∧ HasCompactSupport Gt)
    (hCθ : ContDiff ℝ ∞ Cθ) (hCω : ContDiff ℝ ∞ Cω ∧ HasCompactSupport Cω)
    (hb : ∀ j < M + 1, Analysis.cnorm m (F j) + velCnorm m (biotSavart (G j)) ≤ ENNReal.ofReal X)
    (hbt : Analysis.cnorm m Ft + velCnorm m (biotSavart Gt) ≤ ENNReal.ofReal (X / 2))
    (hbc : Analysis.cnorm m Cθ + velCnorm m (biotSavart Cω) ≤ ENNReal.ofReal (X / 2)) :
    Analysis.cnorm m (fun x ↦ (∑ j ∈ Finset.range (M + 1), F j x + Ft x) + Cθ x) +
      velCnorm m (biotSavart (fun x ↦ (∑ j ∈ Finset.range (M + 1), G j x + Gt x) + Cω x)) ≤
      ENNReal.ofReal (((M : ℝ) + 2) * X) := by
  have hP := Lit.potential_theory_R2
  set H : ℕ → R2 → ℝ := fun i ↦ if i < M + 1 then F i else if i = M + 1 then Ft else Cθ with hHdef
  set L : ℕ → R2 → ℝ := fun i ↦ if i < M + 1 then G i else if i = M + 1 then Gt else Cω with hLdef
  have hHi : ∀ i < M + 1, H i = F i := fun i hi ↦ by simp only [hHdef, ite_eq_left hi]
  have hLi : ∀ i < M + 1, L i = G i := fun i hi ↦ by simp only [hLdef, ite_eq_left hi]
  have hH1 : H (M + 1) = Ft := by simp only [hHdef, lt_irrefl, ite_false, ite_true]
  have hL1 : L (M + 1) = Gt := by simp only [hLdef, lt_irrefl, ite_false, ite_true]
  have hH2 : H (M + 1 + 1) = Cθ := by grind
  have hL2 : L (M + 1 + 1) = Cω := by grind
  have hθfun : (fun x ↦ (∑ j ∈ Finset.range (M + 1), F j x + Ft x) + Cθ x) =
      fun x ↦ ∑ i ∈ Finset.range (M + 3), H i x := by
    funext x
    symm
    rw [show M + 3 = M + 1 + 1 + 1 from rfl, Finset.sum_range_succ (fun i ↦ H i x) (M + 1 + 1),
      Finset.sum_range_succ (fun i ↦ H i x) (M + 1), hH1, hH2,
      Finset.sum_congr rfl fun i hi ↦ (congrFun (hHi i (Finset.mem_range.1 hi)) x)]
  have hωfun : (fun x ↦ (∑ j ∈ Finset.range (M + 1), G j x + Gt x) + Cω x) =
      fun x ↦ ∑ i ∈ Finset.range (M + 3), L i x := by
    funext x
    symm
    rw [show M + 3 = M + 1 + 1 + 1 from rfl, Finset.sum_range_succ (fun i ↦ L i x) (M + 1 + 1),
      Finset.sum_range_succ (fun i ↦ L i x) (M + 1), hL1, hL2,
      Finset.sum_congr rfl fun i hi ↦ (congrFun (hLi i (Finset.mem_range.1 hi)) x)]
  have hHs : ∀ i < M + 3, ContDiff ℝ m (H i) := by
    intro i hi
    rcases Nat.lt_or_ge i (M + 1) with h | h
    · rw [hHi i h]; exact (hF i h).of_le (by exact_mod_cast le_top)
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← h', hH1]; exact hFt.of_le (by exact_mod_cast le_top)
      · have : i = M + 1 + 1 := by omega
        rw [this, hH2]; exact hCθ.of_le (by exact_mod_cast le_top)
  have hLs : ∀ i < M + 3, ContDiff ℝ ∞ (L i) ∧ HasCompactSupport (L i) := by grind
  rw [hθfun, hωfun]
  obtain ⟨-, hbsum⟩ := biotSavart_sum_range L (M + 3) hLs
  rw [hbsum]
  have hV : ∀ i < M + 3, ContDiff ℝ ∞ (biotSavart (L i)) := fun i hi ↦
    biotSavart_contDiff hP _ (hLs i hi).1 (hLs i hi).2
  have h1 := Analysis.cnorm_finset_sum_le m H (M + 3) hHs
  have h2 := velCnorm_sum_range_le m (fun i ↦ biotSavart (L i)) (M + 3) hV
  have hsum : ∑ i ∈ Finset.range (M + 3), (Analysis.cnorm m (H i) + velCnorm m (biotSavart (L i))) ≤
      ∑ _ ∈ Finset.range (M + 1), ENNReal.ofReal X +
        ENNReal.ofReal (X / 2) + ENNReal.ofReal (X / 2) := by
    rw [show M + 3 = M + 1 + 1 + 1 from rfl,
      Finset.sum_range_succ (fun i ↦
        Analysis.cnorm m (H i) + velCnorm m (biotSavart (L i))) (M + 1 + 1),
      Finset.sum_range_succ (fun i ↦
        Analysis.cnorm m (H i) + velCnorm m (biotSavart (L i))) (M + 1),
      hH1, hH2, hL1, hL2]
    refine add_le_add (add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) hbt) hbc
    have hi' := Finset.mem_range.1 hi
    rw [hHi i hi', hLi i hi']
    exact hb i hi'
  have hb0 : 0 ≤ X / 2 := by positivity
  have hreal : ∑ _ ∈ Finset.range (M + 1), ENNReal.ofReal X + ENNReal.ofReal (X / 2) +
      ENNReal.ofReal (X / 2)
      = ENNReal.ofReal (((M : ℝ) + 1) * X + X / 2 + X / 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_add (by positivity) hb0,
      ENNReal.ofReal_add (by positivity) hb0, ENNReal.ofReal_mul (by positivity)]
    norm_cast
  calc Analysis.cnorm m (fun x ↦ ∑ i ∈ Finset.range (M + 3), H i x) +
        velCnorm m (fun x ↦ ∑ i ∈ Finset.range (M + 3), biotSavart (L i) x)
      ≤ ∑ i ∈ Finset.range (M + 3), Analysis.cnorm m (H i) +
          ∑ i ∈ Finset.range (M + 3), velCnorm m (biotSavart (L i)) := add_le_add h1 h2
    _ = ∑ i ∈ Finset.range (M + 3), (Analysis.cnorm m (H i) + velCnorm m (biotSavart (L i))) := by
        rw [← Finset.sum_add_distrib]
    _ ≤ _ := hsum
    _ = _ := hreal
    _ = ENNReal.ofReal (((M : ℝ) + 2) * X) := by congr 1; ring

/-- Assembly of the force bound: if the `M + 1` good forces are each at most `N ^ (-1/2)`, the last
error and the corrector residual at most `N ^ (-1)`, in `C^m` plus velocity norm, then the whole
force is at most `(M + 2) N ^ (-1/2)`. -/
private theorem cnorm_force_le_of_parts (m M : ℕ) (N : ℝ) (hN : 4 ≤ N)
    (F G : ℕ → R2 → ℝ) (Ft Gt Cθ Cω : R2 → ℝ)
    (hF : ∀ j < M + 1, ContDiff ℝ ∞ (F j)) (hG : ∀ j < M + 1, ContDiff ℝ ∞ (G j) ∧
      HasCompactSupport (G j))
    (hFt : ContDiff ℝ ∞ Ft) (hGt : ContDiff ℝ ∞ Gt ∧ HasCompactSupport Gt)
    (hCθ : ContDiff ℝ ∞ Cθ) (hCω : ContDiff ℝ ∞ Cω ∧ HasCompactSupport Cω)
    (hb : ∀ j < M + 1, Analysis.cnorm m (F j) + velCnorm m (biotSavart (G j)) ≤
      ENNReal.ofReal (N ^ (-(1 / 2 : ℝ))))
    (hbt : Analysis.cnorm m Ft + velCnorm m (biotSavart Gt) ≤ ENNReal.ofReal (N ^ (-(1 : ℝ))))
    (hbc : Analysis.cnorm m Cθ + velCnorm m (biotSavart Cω) ≤ ENNReal.ofReal (N ^ (-(1 : ℝ)))) :
    Analysis.cnorm m (fun x ↦ (∑ j ∈ Finset.range (M + 1), F j x + Ft x) + Cθ x) +
      velCnorm m (biotSavart (fun x ↦ (∑ j ∈ Finset.range (M + 1), G j x + Gt x) + Cω x)) ≤
      ENNReal.ofReal (((M : ℝ) + 2) * N ^ (-(1 / 2 : ℝ))) := by
  have hN0 : 0 < N := by linarith
  have hle : ENNReal.ofReal (N ^ (-(1 : ℝ))) ≤ ENNReal.ofReal (N ^ (-(1 / 2 : ℝ)) / 2) :=
    ENNReal.ofReal_le_ofReal (by linarith only [two_mul_rpow_neg_one_le hN])
  exact time_rates_force_aux_assemble m M _ (Real.rpow_nonneg hN0.le _) F G Ft Gt Cθ Cω hF hG
      hFt hGt hCθ hCω
    hb (hbt.trans hle) (hbc.trans hle)

/-- A presentation with smooth compactly supported coefficients has smooth compactly supported
realised temperature and vorticity. -/
private theorem realTh_realOm_smooth_of_pres {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (N : ℝ) (P : Pres2) (t : ℝ)
    (hg : ∀ (l : ℕ) (q : Fin 2), (ContDiff ℝ ∞ (P.th.g l q t) ∧ HasCompactSupport (P.th.g l q t)) ∧
      (ContDiff ℝ ∞ (P.om.g l q t) ∧ HasCompactSupport (P.om.g l q t))) :
    (ContDiff ℝ ∞ (Pres2.realTh R.X N P t) ∧ HasCompactSupport (Pres2.realTh R.X N P t)) ∧
    (ContDiff ℝ ∞ (Pres2.realOm R.X N P t) ∧ HasCompactSupport (Pres2.realOm R.X N P t)) := by
  classical
  have hXs : ContDiff ℝ ∞ (R.X t) := uLayer_decay_X_aux R t
  have hph : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (fun x ↦ Pres2.phase R.X N l q t x) := fun l q ↦ by
    unfold Pres2.phase; exact (contDiff_const.mul hXs).add contDiff_const
  have hsum : ∀ (F : ℕ × Fin 2 → R2 → ℝ) (s : Finset (ℕ × Fin 2)),
      (∀ lq ∈ s, ContDiff ℝ ∞ (F lq) ∧ HasCompactSupport (F lq)) →
      ContDiff ℝ ∞ (fun x ↦ ∑ lq ∈ s, F lq x) ∧ HasCompactSupport (fun x ↦ ∑ lq ∈ s, F lq x) := by
    intro F s hF
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact ⟨contDiff_const, HasCompactSupport.zero⟩
    | insert a s ha ih =>
      obtain ⟨hc, hs⟩ := ih fun lq hlq ↦ hF lq (Finset.mem_insert_of_mem hlq)
      have hfa := hF a (Finset.mem_insert_self a s)
      simp only [Finset.sum_insert ha]
      exact ⟨hfa.1.add hc, hfa.2.add hs⟩
  constructor
  · have hfun : Pres2.realTh R.X N P t = fun x ↦
        ∑ lq ∈ Finset.range (P.th.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
        P.th.g lq.1 lq.2 t x * Real.sin (Pres2.phase R.X N lq.1 lq.2 t x) := by
      funext x; unfold Pres2.realTh; rw [Finset.sum_product]
    rw [hfun]
    exact hsum _ _ fun lq _ ↦
        ⟨(hg lq.1 lq.2).1.1.mul (Real.contDiff_sin.comp (hph lq.1 lq.2)),
          (hg lq.1 lq.2).1.2.mul_right⟩
  · have hfun : Pres2.realOm R.X N P t = fun x ↦
        ∑ lq ∈ Finset.range (P.om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
        P.om.g lq.1 lq.2 t x * Real.cos (Pres2.phase R.X N lq.1 lq.2 t x) := by
      funext x; unfold Pres2.realOm; rw [Finset.sum_product]
    rw [hfun]
    exact hsum _ _ fun lq _ ↦
        ⟨(hg lq.1 lq.2).2.1.mul (Real.contDiff_cos.comp (hph lq.1 lq.2)),
          (hg lq.1 lq.2).2.2.mul_right⟩

/-- `u · ∇f` vanishes off a closed set off which `f` vanishes. -/
theorem advect_eq_zero_of_eq_zero_off {K : Set R2} (hK : IsClosed K) {f : R2 → ℝ}
    (hf : ∀ x ∉ K, f x = 0)
    (u : R2 → R2) : ∀ x ∉ K, advect u f x = 0 := by
  intro x hx
  unfold advect pd
  rw [fderiv_eq_zero_of_eq_zero_off hK hf x hx]
  simp

/-- The realised vorticity vanishes off a set off which every vorticity coefficient vanishes. -/
theorem realOm_eq_zero_off {K : Set R2} (X : ℝ → R2 → ℝ) (N : ℝ) {P : Pres2} {t : ℝ}
    (h : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, P.om.g l sl t x = 0) :
    ∀ x ∉ K, Pres2.realOm X N P t x = 0 := by
  intro x hx
  unfold Pres2.realOm
  exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by rw [h l q x hx, zero_mul]

/-- Each good vorticity forcing piece vanishes outside the closed ball of radius
`max (p.gammaStar * p.ell) K.P`. -/
theorem time_rates_force_aux_FgoodOmZero (Pr : Profiles) (p : LayerParams) {κ : ℝ} {B : Background}
    (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ) (hH : S4Hyp R p K) (hGl : S4GlobalHyp B p K)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (j : ℕ) (hj : 1 ≤ j) :
    ∀ x ∉ Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P),
      FgoodOm Pr p R Nprev j t x = 0 := by
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
  set Rb : ℝ := max (p.gammaStar * p.ell) K.P
  set Kc : Set R2 := Metric.closedBall (0 : R2) Rb
  have hKc : IsClosed Kc := Metric.isClosed_closedBall
  have hseed : seedSupp Pr p R t ⊆ Kc :=
    hball.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  have hOmK : ∀ x ∉ Kc, B.Om t x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦
      hx (Metric.closedBall_subset_closedBall (le_max_right _ _) (hGl.omSupp t ht h))
  have hvan : ∀ i, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc,
      ((pieceFam Pr p R Nprev j i).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc, ((pieceFam Pr p R Nprev j i).om).g l sl t x = 0) := by
    intro i
    rcases le_or_gt i j with hij | hij
    · rw [(pieceFam_stable Pr p R Nprev j i).1 hij]
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · subst hi0
        have hz : piece Pr p R Nprev 0 = Pres2.zero := by simp [piece, pieceFam]
        rw [hz]
        exact ⟨pres_zero_eq_zero_off t Kc, pres_zero_eq_zero_off t Kc⟩
      · constructor
        · intro l sl x hx
          exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hseed ((hsp i hipos l sl).1 h))
        · intro l sl x hx
          exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hseed ((hsp i hipos l sl).2.1 h))
    · rw [(pieceFam_stable Pr p R Nprev j i).2 hij]
      exact ⟨pres_zero_eq_zero_off t Kc, pres_zero_eq_zero_off t Kc⟩
  set Z : ℕ → Pres2 := pieceFam Pr p R Nprev j
  have hsumTo : ∀ n, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc, ((Def46.sumTo Z n).th).g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc, ((Def46.sumTo Z n).om).g l sl t x = 0) := fun n ↦
    pres2_sum_eq_zero_off (fun i ↦ hvan (i + 1)) n
  have hquad : ∀ x ∉ Kc, Def46.FgOm_quad R p.N Z j t x = 0 := by
    intro x hx
    unfold Def46.FgOm_quad Analysis.Pres.P0 Def46.quadOm
    exact pres_add_eq_zero_off
      (pres_dot_eq_zero_off fun m ↦ uMpres_eq_zero_off hKc p.M (hvan j).2 m)
      (pres_dot_eq_zero_off fun m ↦ uMpres_eq_zero_off hKc p.M (hsumTo (j - 1)).2 m) 0 1 x hx
  have hself : ∀ x ∉ Kc, Def46.FgOm_leakSelf R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46.FgOm_leakSelf
    exact advect_eq_zero_of_eq_zero_off hKc (realOm_eq_zero_off R.X p.N (hsumTo j).2) _ x hx
  have holder : ∀ x ∉ Kc, Def46.FgOm_leakOlder R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46.FgOm_leakOlder
    exact advect_eq_zero_of_eq_zero_off hKc (realOm_eq_zero_off R.X p.N (hvan j).2) _ x hx
  have hbrace : ∀ x ∉ Kc, Def46.FgOm_brace R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46.FgOm_brace
    rw [advect_eq_zero_of_eq_zero_off hKc hOmK _ x hx]
    have hu : ∀ y ∉ Kc, Def46.uMf R p.N (Z j) t y = 0 := fun y hy ↦ by
      unfold Def46.uMf; exact uMfun_eq_zero_off hKc p.M R.X p.N (hvan j).2 y hy
    rw [advect_eq_zero_of_vel_eq_zero hu _ x hx]
    simp
  have htrans : ∀ x ∉ Kc, Def46.FgOm_transport R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46.FgOm_transport
    exact advect_eq_zero_of_eq_zero_off hKc (realOm_eq_zero_off R.X p.N (hvan j).2) _ x hx
  have hRX : ∀ x ∉ Kc, Def46.FgOm_RX R p.N Z j t x = 0 := fun x hx ↦ by
    unfold Def46.FgOm_RX
    rw [neg_eq_zero]
    exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by grind
  have hF : ∀ x ∉ Kc, FgoodOm Pr p R Nprev j t x = 0 := by
    intro x hx
    have hj0 : j ≠ 0 := by omega
    simp only [FgoodOm, ite_eq_right hj0]
    change Def46.FgOm R p.N Z j t x = 0
    unfold Def46.FgOm
    rw [hquad x hx, hself x hx, holder x hx, hbrace x hx, htrans x hx, hRX x hx]
    simp
  exact hF

/-- Above a threshold, the good vorticity force of every piece `1 ≤ j ≤ M` has compact support. -/
private theorem exists_hasCompactSupport_FgoodOm (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → PotentialTheoryR2 →
      ∀ t ∈ Icc B.tIn B.τ, ∀ j, 1 ≤ j → j ≤ p.M → HasCompactSupport (FgoodOm Pr p R Nprev j t) := by
  refine ⟨0, fun p _ _ κ B R K Nprev _ hH hGl _ t ht j hj _ ↦ ?_⟩
  exact IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by_contra fun h ↦ (Function.mem_support.mp hx)
      (time_rates_force_aux_FgoodOmZero Pr p R K Nprev hH hGl t ht j hj x h))
        Metric.isClosed_closedBall)

/-- Above a threshold, the corrector residuals are smooth with the vorticity residual compactly
supported, and the realised temperature and vorticity of the last error `Ftilde M` are smooth and
compactly supported. -/
private theorem exists_corrector_residual_smooth (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → PotentialTheoryR2 →
      ∀ t ∈ Icc B.tIn B.τ,
        ContDiff ℝ ∞ (corrResTh Pr p R Nprev t) ∧ ContDiff ℝ ∞ (corrResOm Pr p R Nprev t) ∧
        HasCompactSupport (corrResOm Pr p R Nprev t) ∧
        (ContDiff ℝ ∞ (Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) ∧
          HasCompactSupport (Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t)) ∧
        (ContDiff ℝ ∞ (Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t) ∧
          HasCompactSupport (Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t)) := by
  classical
  obtain ⟨N0, h0⟩ := piece_smooth Pr β Cg
  obtain ⟨Ns, hs⟩ := uLayer_decay_smooth_aux Pr β Cg
  refine ⟨max N0 Ns, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hGl hP t ht
  have hN0 : N0 ≤ p.N := (le_max_left _ _).trans hpN
  have hNs : Ns ≤ p.N := (le_max_right _ _).trans hpN
  have hwf := hH.wf
  have hsm := h0 p hpβ hN0 R K Nprev hG hH
  obtain ⟨hΩs, hωs, _⟩ := hs p hpβ hNs R K Nprev hG hH t ht
  obtain ⟨hU, hTh, hOm⟩ := corrector_residual_small_bg_aux B hwf t ht
  have hM1 : 1 ≤ p.M := by
    unfold LayerParams.M; exact Nat.one_le_ceil_iff.2 (by have := p.β_pos; positivity)
  have hreal : ∀ j, 1 ≤ j →
      ((ContDiff ℝ ∞ (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ∧
        HasCompactSupport (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t)) ∧
      (ContDiff ℝ ∞ (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
        HasCompactSupport (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t))) ∧
      ((ContDiff ℝ ∞ (Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t) ∧
        HasCompactSupport (Pres2.realTh R.X p.N (Ftilde Pr p R Nprev j) t)) ∧
      (ContDiff ℝ ∞ (Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t) ∧
        HasCompactSupport (Pres2.realOm R.X p.N (Ftilde Pr p R Nprev j) t))) := by
    intro j hj
    exact ⟨realTh_realOm_smooth_of_pres R p.N _ t fun l q ↦
        ⟨(hsm j hj t ht l q).1, (hsm j hj t ht l q).2.1⟩,
      realTh_realOm_smooth_of_pres R p.N _ t fun l q ↦
        ⟨(hsm j hj t ht l q).2.2.1, (hsm j hj t ht l q).2.2.2⟩⟩
  have hθL : ContDiff ℝ ∞ (thetaLayer Pr p R Nprev t) ∧
      HasCompactSupport (thetaLayer Pr p R Nprev t) := by
    have hfun : thetaLayer Pr p R Nprev t = fun y ↦ ∑ j ∈ Finset.range p.M,
        Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) t y := by
      funext y
      unfold thetaLayer
      rw [Finset.sum_range_succ']
      have hz : Pres2.realTh R.X p.N (piece Pr p R Nprev 0) t y = 0 := by
        simp [piece, pieceFam, Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
      rw [hz, add_zero]
    rw [hfun]
    exact corrector_residual_small_sumreg_aux _ _ fun j _ ↦ (hreal (j + 1) (Nat.succ_pos j)).1.1
  have hOmc : HasCompactSupport (B.Om t) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) K.P) (isClosed_tsupport _)
      (hGl.omSupp t ht)
  have hΩc : HasCompactSupport (omegaPieces Pr p R Nprev t) := by
    have hfun : omegaPieces Pr p R Nprev t = fun y ↦ ∑ j ∈ Finset.range p.M,
        Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) t y := by
      funext y
      unfold omegaPieces
      rw [Finset.sum_range_succ']
      have hz : Pres2.realOm R.X p.N (piece Pr p R Nprev 0) t y = 0 := by
        simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
      rw [hz, add_zero]
    rw [hfun]
    exact (corrector_residual_small_sumreg_aux _ _ fun j _ ↦ (hreal (j + 1) (Nat.succ_pos j)).1.2).2
  have hωc : HasCompactSupport (omegaLayer Pr p R Nprev t) := by
    change HasCompactSupport (fun y ↦
        omegaPieces Pr p R Nprev t y + corrCoeff Pr p R Nprev t * Pr.χc y)
    exact hΩc.add Pr.hχc.compact.mul_left
  have huL : ContDiff ℝ ∞ (uLayer Pr p R Nprev t) := biotSavart_contDiff hP _ hωs hωc
  have hcV : ContDiff ℝ ∞ (corrVel Pr) := biotSavart_contDiff hP _ Pr.hχc.smooth Pr.hχc.compact
  have hTL : ContDiff ℝ ∞ (fun y ↦ B.Th t y + thetaLayer Pr p R Nprev t y) := hTh.add hθL.1
  have hOL : ContDiff ℝ ∞ (fun y ↦ B.Om t y + omegaPieces Pr p R Nprev t y) := hOm.add hΩs
  have hOLc : HasCompactSupport (fun y ↦ B.Om t y + omegaPieces Pr p R Nprev t y) := hOmc.add hΩc
  have hUL : ContDiff ℝ ∞ (fun y ↦ B.U t y + uLayer Pr p R Nprev t y) := hU.add huL
  have hcχ : ContDiff ℝ ∞ (fun y ↦ corrCoeff Pr p R Nprev t * Pr.χc y) :=
    contDiff_const.mul Pr.hχc.smooth
  have hcχc : HasCompactSupport (fun y ↦ corrCoeff Pr p R Nprev t * Pr.χc y) :=
    Pr.hχc.compact.mul_left
  obtain ⟨hA1, -⟩ := contDiff_advect hcV hTL
  obtain ⟨hA2, hA2c⟩ := contDiff_advect hUL hcχ
  obtain ⟨hA3, hA3c⟩ := contDiff_advect hcV hOL
  refine ⟨?_, ?_, ?_, (hreal p.M hM1).2.1, (hreal p.M hM1).2.2⟩
  · change ContDiff ℝ ∞ (fun x ↦ corrCoeff Pr p R Nprev t *
      advect (corrVel Pr) (fun y ↦ B.Th t y + thetaLayer Pr p R Nprev t y) x)
    exact contDiff_const.mul hA1
  · change ContDiff ℝ ∞ (fun x ↦ derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) t * Pr.χc x +
      advect (fun y ↦ B.U t y + uLayer Pr p R Nprev t y) (fun y ↦
        corrCoeff Pr p R Nprev t * Pr.χc y) x +
      corrCoeff Pr p R Nprev t * advect (corrVel Pr) (fun y ↦
        B.Om t y + omegaPieces Pr p R Nprev t y) x)
    exact ((contDiff_const.mul Pr.hχc.smooth).add hA2).add (contDiff_const.mul hA3)
  · change HasCompactSupport (fun x ↦
        derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) t * Pr.χc x +
      advect (fun y ↦ B.U t y + uLayer Pr p R Nprev t y) (fun y ↦
        corrCoeff Pr p R Nprev t * Pr.χc y) x +
      corrCoeff Pr p R Nprev t * advect (corrVel Pr) (fun y ↦
        B.Om t y + omegaPieces Pr p R Nprev t y) x)
    exact (Pr.hχc.compact.mul_left.add (hA2c hcχc)).add (hA3c hOLc).mul_left

/-- Proposition 4.9(ii), the force of a layer. Above a threshold, under the gauge, stage, global and
amplitude hypotheses, potential theory and the burn-in conditions, the whole force `FlayerTh`,
`FlayerOm` of the layer is at most `(M + 2) N ^ (-1/2)` in `C^m₀` plus velocity norm at every time
of the stage. -/
theorem cnorm_layer_force_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (FlayerTh Pr p R Nprev t) +
          velCnorm p.m0 (biotSavart (FlayerOm Pr p R Nprev t)) ≤
          ENNReal.ofReal (((p.M : ℝ) + 2) * p.N ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨N48, h48⟩ := cnorm_good_forces_le Pr β Cg
  obtain ⟨NF, hFj⟩ := Fgood_jointSmooth Pr β Cg
  obtain ⟨Ncr, hcr⟩ := exists_corrector_residual_smooth Pr β Cg
  obtain ⟨Nc, hc⟩ := corrector_residual_small Pr β Cg 1
  obtain ⟨NG, hGs⟩ := exists_hasCompactSupport_FgoodOm Pr β Cg
  refine ⟨max (max (max N48 NF) (max Ncr Nc)) (max NG 4), ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hGl hA hP hramp3 hburn t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hN48, hNF⟩, hNcr, hNc⟩, hNG, hN4⟩ := hpN
  have hslice : ∀ j, ContDiff ℝ ∞ (FgoodTh Pr p R Nprev j t) ∧
      ContDiff ℝ ∞ (FgoodOm Pr p R Nprev j t) := by
    intro j
    obtain ⟨h1, h2⟩ := hFj p hpβ hNF R K Nprev hG hH hP j
    have h1' := h1.comp_contDiff (contDiff_prodMk_right t) (fun y ↦ Set.mk_mem_prod ht (mem_univ y))
    have h2' := h2.comp_contDiff (contDiff_prodMk_right t) (fun y ↦ Set.mk_mem_prod ht (mem_univ y))
    simp only [Function.comp_def] at h1' h2'
    exact ⟨h1', h2'⟩
  have hsupp0 : HasCompactSupport (FgoodOm Pr p R Nprev 0 t) := by
    have hfun : FgoodOm Pr p R Nprev 0 t =
        Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t := by
      funext x; simp [FgoodOm]
    rw [hfun, (insertionForce_real Pr p R Nprev t).2]
    obtain ⟨cθ, cω, -, -, -, -, hgc, -⟩ :=
      insertionForce_coef_bounds Pr Cg p R K Nprev hG hH hramp3 t ht 0
    exact hgc.mul_right
  have hsupp : ∀ j < p.M + 1, HasCompactSupport (FgoodOm Pr p R Nprev j t) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]; exact hsupp0
    · exact hGs p hpβ hNG R K Nprev hG hH hGl hP t ht j hpos (by omega)
  obtain ⟨hCθ, hCω, hCωc, hFt, hGt⟩ := hcr p hpβ hNcr R K Nprev hG hH hGl hP t ht
  obtain ⟨hb, hbt⟩ := h48 p hpβ hN48 R K Nprev hG hH hGl hA hP hramp3 hburn t ht
  have hbc := hc p hpβ hNc R K Nprev hG hH hGl hA hP t ht
  simp only [Nat.cast_one] at hbc
  exact cnorm_force_le_of_parts p.m0 p.M p.N hN4 (fun j ↦ FgoodTh Pr p R Nprev j t)
    (fun j ↦ FgoodOm Pr p R Nprev j t) _ _ _ _ (fun j _ ↦ (hslice j).1)
    (fun j hj ↦ ⟨(hslice j).2, hsupp j hj⟩) hFt.1 hGt hCθ ⟨hCω, hCωc⟩
    (fun j hj ↦ hb j (by omega)) hbt hbc

/-- The gradient at the origin is additive on functions differentiable at the origin. -/
theorem siteGrad_add {f g : R2 → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) :
    siteGrad (fun y ↦ f y + g y) = siteGrad f + siteGrad g := by
  simp only [siteGrad, pd]
  rw [show (fun y ↦ f y + g y) = f + g from rfl, fderiv_add hf hg]
  simp only [add_apply, add_smul]
  abel

/-- A finite sum of differentiable functions is differentiable and its gradient at the origin is the
sum of the gradients. -/
theorem siteGrad_finset_sum {ι : Type*} (s : Finset ι) (F : ι → R2 → ℝ)
    (hF : ∀ i ∈ s, Differentiable ℝ (F i)) :
    Differentiable ℝ (fun y ↦ ∑ i ∈ s, F i y) ∧
      siteGrad (fun y ↦ ∑ i ∈ s, F i y) = ∑ i ∈ s, siteGrad (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨differentiable_const _, by simp [siteGrad, pd]⟩
  | insert a s ha ih =>
    obtain ⟨hd, hs⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfa := hF a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    refine ⟨hfa.add hd, ?_⟩
    rw [siteGrad_add (hfa 0) (hd 0), hs]

/-- `|∇f(0)| ≤ |∂₀f(0)| + |∂₁f(0)|`. -/
theorem norm_siteGrad_le (f : R2 → ℝ) : ‖siteGrad f‖ ≤ |pd 0 f 0| + |pd 1 f 0| := by
  unfold siteGrad
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h0 : ‖(e 0 : R2)‖ = 1 := by simp [e]
  have h1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
  rw [h0, h1, mul_one, mul_one]

/-- For an odd phase, the partial derivative at the origin of `g sin (phase)` is
`∂ᵢg(0) sin (slot phase) + g(0) cos (slot phase) N l ξᵢ`. -/
theorem pd_mul_sin_phase_zero {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (N : ℝ)
    (t : ℝ) (hodd : ∀ x, R.X t (-x) = -R.X t x) (l : ℕ) (q : Fin 2) {g : R2 → ℝ}
    (hg : DifferentiableAt ℝ g 0) (i : Fin 2) :
    pd i (fun y ↦ g y * Real.sin (Pres2.phase R.X N l q t y)) 0 =
      pd i g 0 * Real.sin (Analysis.slotPhase q) +
        g 0 * (Real.cos (Analysis.slotPhase q) * (N * l * R.xiN t i)) := by
  have hX0 : R.X t 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linarith
  have hXd : DifferentiableAt ℝ (R.X t) 0 := (uLayer_decay_X_aux R t).differentiable (by simp) 0
  have hxi : fderiv ℝ (R.X t) 0 (e i) = R.xiN t i := by
    have h := fderiv_poly_eval_zero_e (R.Xt t)
    fin_cases i
    · exact h.1
    · exact h.2
  have hph : HasFDerivAt (fun y ↦ Real.sin (Pres2.phase R.X N l q t y))
      (Real.cos (Pres2.phase R.X N l q t 0) • ((N * l) • fderiv ℝ (R.X t) 0)) 0 :=
    ((hXd.hasFDerivAt.const_mul (N * l)).add_const (Analysis.slotPhase q)).sin
  have hprod := hg.hasFDerivAt.fun_mul hph
  unfold pd
  rw [hprod.fderiv]
  simp only [Pres2.phase, hX0, mul_zero, zero_add, add_apply,
    smul_apply, smul_eq_mul, hxi]
  ring

/-- The main piece has gradient `-Θ ξ` at the origin, with `Θ = w θ_seed growth` its temperature
amplitude and `ξ` its wave vector. -/
theorem siteGrad_main_piece (Pr : Profiles) (p : LayerParams) {κ : ℝ} {B : Background}
    (R : RecipeKin κ p.M B) (Nprev t : ℝ) (hodd : ∀ x, R.X t (-x) = -R.X t x) :
    Differentiable ℝ (Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t) ∧
    siteGrad (Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t) =
      -(R.Theta (ramp Pr B Nprev) p.thetaSeed t) • R.xi p.N t := by
  have hL : (piece Pr p R Nprev 1).th.L = 1 := by rfl
  set g : R2 → ℝ := fun y ↦
    -(ramp Pr B Nprev t * (p.thetaSeed *
      Pr.f (p.ell⁻¹ • R.backLabel t B.tIn y) * R.growth t)) with hgdef
  have hg10 : (piece Pr p R Nprev 1).th.g 1 0 t = g :=
    funext fun y ↦ (mainPiece_coef Pr p R Nprev t y).1
  have hgz : ∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) →
      (piece Pr p R Nprev 1).th.g l q t = fun _ ↦ 0 :=
    fun l q h ↦ funext fun y ↦ ((mainPiece_coef Pr p R Nprev t y).2.2 l q h).1
  have hreal : Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t =
      fun y ↦ g y * Real.sin (Pres2.phase R.X p.N 1 0 t y) := by
    funext y
    unfold Pres2.realTh
    rw [hL]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two, zero_add]
    rw [hgz 0 0 (by decide), hgz 0 1 (by decide), hgz 1 1 (by decide), hg10]
    simp
  have hf : Differentiable ℝ Pr.f := Pr.hf.smooth.smooth.differentiable (by simp)
  have hlin : Differentiable ℝ (fun y : R2 ↦ p.ell⁻¹ • R.backLabel t B.tIn y) := fun y ↦
    ((R.Phi B.tIn t).hasFDerivAt.const_smul p.ell⁻¹).differentiableAt
  have hgd : Differentiable ℝ g :=
    ((((hf.comp hlin).const_mul p.thetaSeed).mul_const (R.growth t)).const_mul
      (ramp Pr B Nprev t)).neg
  have hg0 : g 0 = -(ramp Pr B Nprev t * p.thetaSeed * R.growth t) := by
    have h0 : R.backLabel t B.tIn 0 = 0 := map_zero _
    simp only [hgdef, h0, smul_zero, Pr.hf.eq_one 0 (by simp)]
    ring
  have hXd : Differentiable ℝ (R.X t) := (uLayer_decay_X_aux R t).differentiable (by simp)
  have hsd : Differentiable ℝ (fun y ↦ Real.sin (Pres2.phase R.X p.N 1 0 t y)) := by
    unfold Pres2.phase
    exact (((hXd.const_mul _).add_const _)).sin
  refine ⟨by rw [hreal]; exact hgd.mul hsd, ?_⟩
  rw [hreal]
  have hpd : ∀ i : Fin 2, pd i (fun y ↦ g y * Real.sin (Pres2.phase R.X p.N 1 0 t y)) 0 =
      g 0 * (p.N * R.xiN t i) := by
    intro i
    rw [pd_mul_sin_phase_zero R p.N t hodd 1 0 (hgd 0) i]
    simp [Analysis.slotPhase]
  unfold siteGrad
  rw [hpd 0, hpd 1, hg0]
  ext j
  fin_cases j <;> simp [RecipeKin.Theta, RecipeKin.xi, e]

/-- For a smooth compactly supported `g`, `|g(0)| ≤ cn 0 g` and `|∂ᵢg(0)| ≤ cn 1 g`. -/
theorem abs_le_cn_zero_one {g : R2 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (i : Fin 2) :
    |g 0| ≤ Analysis.cn 0 g ∧ |pd i g 0| ≤ Analysis.cn 1 g := by
  have h0 : Analysis.cnorm 0 g ≠ ⊤ := (Analysis.cnorm_lt_top (hg.of_le (by simp)) hc).ne
  have h1 : Analysis.cnorm 1 g ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hg.of_le (by exact_mod_cast le_top)) hc).ne
  constructor
  · exact Analysis.abs_iterPartial_le_cn h0 [] (by simp) 0
  · exact Analysis.abs_iterPartial_le_cn h1 [i] (by simp) 0

end Layer
end BoussinesqBlowup
