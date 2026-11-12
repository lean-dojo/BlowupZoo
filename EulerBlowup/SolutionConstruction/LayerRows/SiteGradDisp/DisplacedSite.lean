/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.MixedBounds
import EulerBlowup.Layer.TimeRates.CoMovingBall
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.ShearDecomp

import EulerBlowup.SolutionConstruction.LayerRows.FanRows
public import EulerBlowup.SolutionConstruction.LayerRows.SiteGradTaylor
import CAS.CEGA
public import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows

/-!
# Time rates of the site gradient displacement

Beyond a threshold, the swirl gradient of the layer `gamLayer` at the displaced site plus
`Theta ξ`, and the cross strain, have time rows with a node term of size
`N^(-13β/8) ν growth θ_seed` and a displacement term of size `δ N^(1+9β/8) ν θ_park`
(`time_rates_site_grad_disp_ring`, threshold `NthrDispRing`). The proof splits the displaced
gradient into the site gradient plus the displacement difference
(`time_rates_site_grad_disp_ring_s_pot_12_aux_Gdecomp`) and bounds the node part through node time
rows of the partials of the layer swirl
(`time_rates_site_grad_disp_ring_s_pot_12_aux_gamLayerNodeRows`). The last lemmas begin the fan
bridge bounds: the junk ratios are bounded, the envelope factor and the base slow rate are at least
1, and the frequencies are monotone.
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
open PDE

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- Crude `C^k` rows of the partials of the layer swirl `gamLayer`. -/
private theorem time_rates_site_grad_disp_ring_s_pot_12_aux_crudeB (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∃ Cb : ℕ → ℝ, (∀ n, 0 ≤ Cb n) ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K j L → Nprev ≤ L →
      Layer.EnvSmooth (Icc B.tIn B.τ) (Layer.gamLayer Pr p R Nprev) ∧
      ∀ (e : Fin 2) (a' b' : ℝ), B.tIn ≤ a' → a' < b' → b' ≤ B.τ →
        Layer.EnvSmooth (Icc a' b') (fun s x ↦ ∂[e] (Layer.gamLayer Pr p R Nprev s) x) ∧
        ∀ j' ≤ j + 1, ∀ (k : ℕ), ∀ t ∈ Icc a' b', ∀ (S : Set R2),
          Analysis.cnormOn S k (fun x ↦
            iteratedDerivWithin j' (fun s ↦ ∂[e] (Layer.gamLayer Pr p R Nprev s) x) (Icc a' b') t) ≤
            ENNReal.ofReal (Cb (j' + (k + 1)) * Real.log p.N ^ Cb (j' + (k + 1)) * L ^
              j' * p.thetaPark *
              p.N ^ ((j' + (k + 1) : ℕ) : ℝ)) := by
  obtain ⟨N₁, hJS⟩ := Layer.layer_jointSmooth_ring g Kop hK Pr β Cg χ₀ hχ
  obtain ⟨N₂, Cf, hCf0, hF⟩ := Layer.time_rates_fields_ring g Pr β Cg hCg χ₀ hχ
  refine ⟨max N₁ N₂, Cf, hCf0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j L hBg hNL
  have hN1 : N₁ ≤ p.N := (le_max_left _ _).trans hpN
  have hN2 : N₂ ≤ p.N := (le_max_right _ _).trans hpN
  have hΓ : Layer.EnvSmooth (Icc B.tIn B.τ) (Layer.gamLayer Pr p R Nprev) :=
    (hJS p hpβ hN1 R K Nprev hH hA).1
  refine ⟨hΓ, ?_⟩
  intro e a' b' ha' hab hb'
  have hsub : Icc a' b' ⊆ Icc B.tIn B.τ := Icc_subset_Icc ha' hb'
  have hera : B.tIn < B.τ := lt_of_le_of_lt ha' (lt_of_lt_of_le hab hb')
  have hpdE : Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ ∂[e] (Layer.gamLayer Pr p R Nprev s) x) :=
    (BoussinesqBlowup.Kit.iterPartial_slice_contDiffOn
      (Layer.gamLayer Pr p R Nprev) B.tIn B.τ hΓ [e]).1
  have hpdJ : Layer.EnvSmooth (Icc a' b') (fun s x ↦ ∂[e] (Layer.gamLayer Pr p R Nprev s) x) :=
    hpdE.mono (Set.prod_mono hsub le_rfl)
  refine ⟨hpdJ, ?_⟩
  intro j' hj' k t ht S
  have htE : t ∈ Icc B.tIn B.τ := hsub ht
  have hslab : ∀ (f : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc B.tIn B.τ) f → ∀ x : R2,
      iteratedDerivWithin j' (fun s ↦ f s x) (Icc a' b') t =
        iteratedDerivWithin j' (fun s ↦ f s x) (Icc B.tIn B.τ) t := by
    intro f hf x
    have hsl := Layer.timeRows_mul_fun_aux_tslice hera f hf x
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hera)
        (hsl.of_le (by exact_mod_cast le_top)) ht]
  have hcomm : ∀ x : R2, iteratedDerivWithin j' (fun s ↦ ∂[e] (Layer.gamLayer Pr p R Nprev s) x)
      (Icc B.tIn B.τ) t =
      ∂[e] (fun y ↦ iteratedDerivWithin j' (fun s ↦
        Layer.gamLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t) x :=
    fun x ↦ BoussinesqBlowup.Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm B.tIn B.τ hera
      (fun z : ℝ × R2 ↦ Layer.gamLayer Pr p R Nprev z.1 z.2) hΓ e j' t htE x
  have hfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        ∂[e] (Layer.gamLayer Pr p R Nprev s) x) (Icc a' b') t) =
      ∂[e] (fun y ↦ iteratedDerivWithin j' (fun s ↦
        Layer.gamLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t) := by
    cas
  rw [hfun]
  set G : R2 → ℝ := fun y ↦
      iteratedDerivWithin j' (fun s ↦ Layer.gamLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t
  have hGs : ContDiff ℝ ∞ G := Layer.timeRows_mul_fun_aux_xsmooth hera _ hΓ j' t htE
  have hrow := (hF p hpβ hN2 R K Nprev hH hA j L hBg hNL j' hj' (k + 1) t htE).1
  set bC : ℝ := Cf (j' + (k + 1)) * Real.log p.N ^ Cf (j' + (k + 1)) * L ^ j' * p.thetaPark * p.N ^
      ((j' + (k + 1) : ℕ) : ℝ)
  have hmax : ENNReal.ofReal (max bC 0) = ENNReal.ofReal bC := by norm_num
  have hrow' : Analysis.cnormOn univ (k + 1) G ≤ ENNReal.ofReal (max bC 0) := by
    rw [Analysis.cnormOn_univ]; exact hrow.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hpt := Layer.timeRows_smulFun_aux_closure (S := (univ : Set R2)) hGs (le_max_right _ _) hrow'
  rw [← hmax]
  refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x _ ↦ ?_
  have h :=
    hpt (w ++ [e]) (by simp only [List.length_append, List.length_singleton]; omega) x (by simp)
  rwa [Analysis.iterPartial_append] at h

/-- Node time rows of a partial of a sum of packets. -/
private theorem time_rates_site_grad_disp_ring_s_pot_12_aux_sumPacketsPd {a b : ℝ}
    (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) {jm mt : ℕ}
    (M : ℕ) (Lb : ℕ → ℕ) (G : ℕ → ℕ → Fin 2 → ℝ → R2 → ℝ) (T : ℕ → Fin 2 → ℝ → R2 → ℝ)
    (ag : ℕ → ℝ → ℝ) (hag : ∀ n t, 0 ≤ ag n t) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    (hG : ∀ n ∈ Finset.range M, ∀ l ∈ Finset.range (Lb n + 1), ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) (G n l q) jm (mt + 1) (fun j m t ↦
        ag n t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hT : ∀ n ∈ Finset.range M, ∀ l ∈ Finset.range (Lb n + 1), ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) (T l q) jm (mt + 1) (fun j m _ ↦
        1 * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (F : ℝ → R2 → ℝ)
    (hF : ∀ s ∈ Icc a b, ∀ x : R2, F s x = ∑ n ∈ Finset.range M, ∑ l ∈ Finset.range (Lb n + 1),
      ∑ q : Fin 2, G n l q s x * T l q s x)
    (e : Fin 2) :
    Layer.NodeTimeRows (Icc a b) (fun s x ↦ pd e (F s) x) jm mt
      (fun j m t ↦ (∑ n ∈ Finset.range M, ((Lb n : ℝ) + 1) * (2 * (3 * c ^ 6 * ag n t))) *
        (2 * Λ) ^ (m + 1) *
        (Layer.rowG c j * R ^ j)) := by
  have hP : ∀ n ∈ Finset.range M, ∀ l ∈ Finset.range (Lb n + 1), ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ G n l q s x * T l q s x) jm (mt + 1)
        (fun j m t ↦ (3 * c ^ 6 * (ag n t * 1)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) :=
    fun n hn l hl q ↦ Layer.nodeRows_shp_mul hab hc (hag n) (fun _ ↦ zero_le_one) hΛ
      le_rfl hΛ le_rfl
      hR le_rfl hR le_rfl
      (hG n hn l hl q) (hT n hn l hl q)
  have hQ : ∀ n ∈ Finset.range M, ∀ l ∈ Finset.range (Lb n + 1),
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ ∑ q : Fin 2, G n l q s x * T l q s x) jm (mt + 1)
        (fun j m t ↦ ∑ q : Fin 2, (3 * c ^ 6 * (ag n t * 1)) * (2 * Λ) ^ m *
          (Layer.rowG c j * R ^ j)) :=
    fun n hn l hl ↦ Layer.nodeRows_sum hab (Finset.univ : Finset (Fin 2)) (fun q _ ↦ hP n hn l hl q)
  have hL : ∀ n ∈ Finset.range M,
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ ∑ l ∈ Finset.range (Lb n + 1), ∑ q : Fin 2,
        G n l q s x * T l q s x) jm (mt + 1)
        (fun j m t ↦ ∑ l ∈ Finset.range (Lb n + 1), ∑ q : Fin 2,
          (3 * c ^ 6 * (ag n t * 1)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) :=
    fun n hn ↦ Layer.nodeRows_sum hab (Finset.range (Lb n + 1)) (fun l hl ↦ hQ n hn l hl)
  have hS : Layer.NodeTimeRows (Icc a b)
      (fun s x ↦ ∑ n ∈ Finset.range M, ∑ l ∈ Finset.range (Lb n + 1), ∑ q : Fin 2,
        G n l q s x * T l q s x) jm (mt + 1)
      (fun j m t ↦ ∑ n ∈ Finset.range M, ∑ l ∈ Finset.range (Lb n + 1), ∑ q : Fin 2,
        (3 * c ^ 6 * (ag n t * 1)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) :=
    Layer.nodeRows_sum hab (Finset.range M) (fun n hn ↦ hL n hn)
  have hF' : Layer.NodeTimeRows (Icc a b) F jm (mt + 1)
      (fun j m t ↦ ∑ n ∈ Finset.range M, ∑ l ∈ Finset.range (Lb n + 1), ∑ q : Fin 2,
        (3 * c ^ 6 * (ag n t * 1)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) :=
    Layer.nodeRows_congr hS zero_lt_one (fun t ht x _ ↦ (hF t ht x).symm)
  have hpd := Layer.nodeRows_pd hab hF' e
  refine Layer.nodeRows_mono hpd le_rfl le_rfl (fun j _ m _ t _ ↦ le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
      nsmul_eq_mul, mul_one]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast
  ring

/-- Node time rows give weighted bounds on the mixed partials at 0. -/
private theorem time_rates_site_grad_disp_ring_s_pot_12_aux_toBddA {a b : ℝ} {c : ℝ} (hc : 1 ≤ c)
    {F : ℝ → R2 → ℝ} {jm mt : ℕ}
    {A : ℝ → ℝ} {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    (hF : Layer.NodeTimeRows (Icc a b) F jm mt (fun j m t ↦ A t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (Abar : ℝ) (hA0 : ∀ t ∈ Icc a b, 0 ≤ A t) (hA : ∀ t ∈ Icc a b, A t ≤ Abar)
    (W : ℕ → ℝ) (Cθ : ℝ) (hRW : ∀ j ≤ jm, R ^ j ≤ Cθ * W j) :
    ∀ p q : ℕ, p + q ≤ mt →
      Kit.Weight.Bdd (Abar * Layer.rowG c jm * Cθ * Λ ^ (p + q)) W jm (fun s ↦
        Analysis.mixedPartial p q (F s) 0) (Icc a b) := by
  intro p q hpq m hm x hx
  have hw : (List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2)).length ≤ mt := by
    simpa using hpq
  have h := hF.2 (List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2)) hw m hm x hx
  have hlen : (List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2)).length =
      p + q := by simp
  have hmp : (fun s ↦ Analysis.mixedPartial p q (F s) 0) =
      fun s ↦ iteratedPartialDeriv (List.replicate p (0 : Fin 2) ++
        List.replicate q (1 : Fin 2)) (F s) 0 := rfl
  rw [hmp]
  refine h.trans ?_
  rw [hlen]
  have hAx := hA0 x hx
  have hrowG : Layer.rowG c m ≤ Layer.rowG c jm := by
    unfold Layer.rowG; exact pow_le_pow_right₀ hc (Nat.pow_le_pow_left (by omega) 2)
  have hrow0 : 0 ≤ Layer.rowG c m := by unfold Layer.rowG; positivity
  have hAbar : 0 ≤ Abar := hAx.trans (hA x hx)
  have h1 : A x * Λ ^ (p + q) ≤ Abar * Λ ^ (p + q) :=
    mul_le_mul_of_nonneg_right (hA x hx) (pow_nonneg hΛ _)
  have h2 : Layer.rowG c m * R ^ m ≤ Layer.rowG c jm * (Cθ * W m) :=
    mul_le_mul hrowG (hRW m hm) (pow_nonneg hR _) (hrow0.trans hrowG)
  calc A x * Λ ^ (p + q) * (Layer.rowG c m * R ^ m) ≤
        (Abar * Λ ^ (p + q)) * (Layer.rowG c jm * (Cθ * W m)) :=
        mul_le_mul h1 h2 (mul_nonneg hrow0 (pow_nonneg hR _)) (mul_nonneg hAbar (pow_nonneg hΛ _))
    _ = Abar * Layer.rowG c jm * Cθ * Λ ^ (p + q) * W m := by ring

/-- Node time rows of the partials of the layer swirl. -/
private theorem time_rates_site_grad_disp_ring_s_pot_12_aux_gamLayerNodeRows {a b : ℝ}
    (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) {jm mt : ℕ}
    (p : Layer.LayerParams) {κ : ℝ} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (Nprev : ℝ)
    (ag : ℕ → ℝ → ℝ) (hag : ∀ n t, 0 ≤ ag n t) {Λ Rr : ℝ} (hΛ : 0 ≤ Λ) (hRr : 0 ≤ Rr)
    (hG : ∀ n ∈ Finset.range p.M, ∀ l ∈ Finset.range ((Layer.piece Pr p R Nprev (n + 1)).th.L + 1),
      ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) ((Layer.piece Pr p R Nprev (n + 1)).th.g l q) jm (mt + 1)
        (fun j m t ↦ ag n t * Λ ^ m * (Layer.rowG c j * Rr ^ j)))
    (hT : ∀ n ∈ Finset.range p.M, ∀ l ∈ Finset.range ((Layer.piece Pr p R Nprev (n + 1)).th.L + 1),
      ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) (fun s x ↦
        Real.sin (Layer.Pres2.phase R.X p.N l q s x)) jm (mt + 1)
        (fun j m _ ↦ 1 * Λ ^ m * (Layer.rowG c j * Rr ^ j)))
    (e : Fin 2) :
    Layer.NodeTimeRows (Icc a b) (fun s x ↦ pd e (Layer.gamLayer Pr p R Nprev s) x) jm mt
      (fun j m t ↦ (∑ n ∈ Finset.range p.M, (((Layer.piece Pr p R Nprev (n + 1)).th.L : ℝ) + 1) *
        (2 * (3 * c ^ 6 * ag n t))) *
        (2 * Λ) ^ (m + 1) * (Layer.rowG c j * Rr ^ j)) :=
  time_rates_site_grad_disp_ring_s_pot_12_aux_sumPacketsPd hab hc p.M (fun n ↦
    (Layer.piece Pr p R Nprev (n + 1)).th.L)
    (fun n l q ↦ (Layer.piece Pr p R Nprev (n + 1)).th.g l q) (fun l q s x ↦
      Real.sin (Layer.Pres2.phase R.X p.N l q s x))
    ag hag hΛ hRr hG hT (Layer.gamLayer Pr p R Nprev)
    (fun s _ x ↦ by simp only [Layer.gamLayer, Layer.gamUpTo, Layer.Pres2.realTh]) e

/-- The norm of an iterated derivative of a planar path is at most the sum of its coordinates, and
each coordinate is at most the norm. -/
theorem time_rates_site_grad_disp_ring_s_pot_12_aux_coord_norm {a b : ℝ} (hab : a < b) {y : ℝ → R2}
    (hy : ContDiffOn ℝ ∞ y (Icc a b))
    (l : ℕ) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖iteratedDerivWithin l y (Icc a b) x‖ ≤
        |iteratedDerivWithin l (fun s ↦ y s 0) (Icc a b) x| +
            |iteratedDerivWithin l (fun s ↦ y s 1) (Icc a b) x| ∧
      ∀ c : Fin 2, |iteratedDerivWithin l (fun s ↦ y s c) (Icc a b) x| ≤
            ‖iteratedDerivWithin l y (Icc a b) x‖ := by
  set v := iteratedDerivWithin l y (Icc a b) x
  have hc : ∀ c : Fin 2, iteratedDerivWithin l (fun s ↦ y s c) (Icc a b) x = v c := fun c ↦
    (Layer.timeRows_quad_pres_aux_proj hab _ hy l _ hx c).symm
  constructor
  · rw [hc 0, hc 1]
    have hv' : v = (v 0) • (e 0 : R2) + (v 1) • (e 1 : R2) := by ext i; fin_cases i <;> simp [e]
    rw [hv']
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h0 : ‖(e 0 : R2)‖ = 1 := by simp [e]
    have h1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
    rw [h0, h1, mul_one, mul_one]
    simp [e]
  · intro c
    rw [hc c]
    have := PiLp.norm_apply_le v c
    rwa [Real.norm_eq_abs] at this

/-- The swirl gradient at the displaced site, plus `V`, is the site gradient plus `V` plus the
displacement difference. -/
private theorem time_rates_site_grad_disp_ring_s_pot_12_aux_Gdecomp (Γ : R2 → ℝ) (y V : R2) :
    (pd 0 Γ y) • (e 0 : R2) + (pd 1 Γ y) • (e 1 : R2) + V =
      (Layer.siteGrad Γ + V) + ((pd 0 Γ y - pd 0 Γ 0) • (e 0 : R2) +
        (pd 1 Γ y - pd 1 Γ 0) • (e 1 : R2)) := by
  unfold Layer.siteGrad
  simp only [sub_smul]
  abel

/-- The norm of the iterated derivative of that sum splits into its three parts. -/
private theorem time_rates_site_grad_disp_ring_s_pot_12_aux_Gsplit {a b : ℝ}
    (hab : a < b) (Nd : ℝ → R2)
    (D₀ D₁ : ℝ → ℝ)
    (hN : ContDiffOn ℝ ∞ Nd (Icc a b)) (hD₀ : ContDiffOn ℝ ∞ D₀ (Icc a b))
    (hD₁ : ContDiffOn ℝ ∞ D₁ (Icc a b))
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖iteratedDerivWithin j (fun s ↦
      Nd s + ((D₀ s) • (e 0 : R2) + (D₁ s) • (e 1 : R2))) (Icc a b) t‖ ≤
      ‖iteratedDerivWithin j Nd (Icc a b) t‖ + |iteratedDerivWithin j D₀ (Icc a b) t| +
        |iteratedDerivWithin j D₁ (Icc a b) t| := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hle : ((j : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  set Y : ℝ → R2 := fun s ↦ (D₀ s) • (e 0 : R2) + (D₁ s) • (e 1 : R2) with hY
  have hYs : ContDiffOn ℝ ∞ Y (Icc a b) :=
    (hD₀.smul contDiffOn_const).add (hD₁.smul contDiffOn_const)
  have hadd : iteratedDerivWithin j (fun s ↦ Nd s + Y s) (Icc a b) t =
      iteratedDerivWithin j Nd (Icc a b) t + iteratedDerivWithin j Y (Icc a b) t :=
    iteratedDerivWithin_fun_add ht hU ((hN t ht).of_le hle) ((hYs t ht).of_le hle)
  have hY0 : (fun s ↦ Y s 0) = D₀ := by funext s; simp [hY, e]
  have hY1 : (fun s ↦ Y s 1) = D₁ := by funext s; simp [hY, e]
  obtain ⟨hnorm, -⟩ := time_rates_site_grad_disp_ring_s_pot_12_aux_coord_norm hab hYs j ht
  rw [hY0, hY1] at hnorm
  calc ‖iteratedDerivWithin j (fun s ↦ Nd s + Y s) (Icc a b) t‖
      = ‖iteratedDerivWithin j Nd (Icc a b) t + iteratedDerivWithin j Y (Icc a b) t‖ := by rw [hadd]
    _ ≤ ‖iteratedDerivWithin j Nd (Icc a b) t‖ + ‖iteratedDerivWithin j Y (Icc a b) t‖ :=
      norm_add_le _ _
    _ ≤ _ := by linarith

/-- Rows of `F(s, d(s)) - F(s, 0)` for a small displacement. -/
private theorem time_rates_site_grad_disp_ring_s_pot_12_aux_GdispRows (K j' : ℕ) (hKj : j' ≤ K) :
    ∃ Ceng : ℝ, 0 ≤ Ceng ∧
    ∀ {a b : ℝ}, a < b → ∀ (F : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) F →
    ∀ {c : ℝ}, 1 ≤ c → ∀ {jm : ℕ}, j' ≤ jm → ∀ {A : ℝ → ℝ} {Λ Rr : ℝ}, 0 ≤ Λ → 0 ≤ Rr →
    Layer.NodeTimeRows (Icc a b) F jm K (fun j m t ↦ A t * Λ ^ m * (Layer.rowG c j * Rr ^ j)) →
    ∀ (Abar : ℝ), (∀ t ∈ Icc a b, 0 ≤ A t) → (∀ t ∈ Icc a b, A t ≤ Abar) →
    ∀ {Kw : ℝ} {W : ℕ → ℝ}, Kit.Weight.SubMult Kw W → 1 ≤ Kw → 1 ≤ W 0 →
    ∀ (Cθ : ℝ), 0 ≤ Cθ → (∀ j ≤ jm, Rr ^ j ≤ Cθ * W j) →
    ∀ (Bcr : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ Bcr p k) →
    (∀ p ≤ j', ∀ k ≤ K + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) 1) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤ ENNReal.ofReal (Bcr p k)) →
    ∀ (d : ℝ → R2) (δ : ℝ), ContDiffOn ℝ ∞ d (Icc a b) → 0 < δ → δ ≤ 1 / 8 →
    (∀ s ∈ Icc a b, ‖d s‖ ≤ δ) → ∀ (δ₁ : ℝ), δ ≤ δ₁ →
    (∀ l ≤ j', ∀ s ∈ Icc a b, ‖iteratedDerivWithin l d (Icc a b) s‖ ≤ δ₁ * W l) →
    ∀ (M : ℝ), 1 ≤ M → (∀ l ≤ j', δ₁ * W l ≤ M) →
    ∀ i' ≤ j', ∀ t ∈ Icc a b,
      |iteratedDerivWithin i' (fun s ↦ F s (d s) - F s 0) (Icc a b) t| ≤
        ((K + 1) * ∑ m ∈ Finset.Icc 1 K,
          (2 ^ j' * Kw) ^ (m + 2) * (Abar * Layer.rowG c jm * Cθ * Λ ^ m) * δ₁ ^ m) * W i' +
        Ceng * (1 + M) ^ j' * (∑ p ∈ Finset.range (j' + 1), ∑ k ∈ Finset.range (K + 2), Bcr p k) *
          ((1 / 8 : ℝ)⁻¹) ^ (K + 1) * δ₁ ^ (K + 1 - j') := by
  obtain ⟨C, hC0, hSR⟩ := time_rates_site_grad_disp_ring_s_asm_2_aux_siteRead K j' hKj
  refine ⟨C, hC0, ?_⟩
  intro a b hab F hF c hc jm hjm A Λ Rr hΛ hRr hNTR Abar hA0 hA Kw W hW hKw hW0 Cθ hCθ hRW Bcr hBcr0
      hBcr d δ hd hδ hδ8
    hdsup δ₁ hδδ₁ hdrow M hM hδW i' hi' t ht
  have hAj : ∀ p q : ℕ, 1 ≤ p + q → p + q ≤ K →
      Kit.Weight.Bdd (Abar * Layer.rowG c jm * Cθ * Λ ^ (p + q)) W j' (fun s ↦
        Analysis.mixedPartial p q (F s) 0) (Icc a b) := by
    intro p q _ hpq m hm x hx
    exact time_rates_site_grad_disp_ring_s_pot_12_aux_toBddA hc hΛ hRr hNTR Abar hA0 hA W Cθ hRW p q
        hpq m (hm.trans hjm) x hx
  have hB : ∀ p ≤ j', ∀ k ≤ K + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * (1 / 8))) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (∑ k' ∈ Finset.range (K + 2), Bcr p k') := by
    intro p hp k hk t ht
    rw [show (8 : ℝ) * (1 / 8) = 1 by norm_num]
    refine (hBcr p hp k hk t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    exact Finset.single_le_sum (f := fun k' ↦ Bcr p k') (fun k' _ ↦ hBcr0 p k')
        (Finset.mem_range.2 (by omega))
  have hdl : ∀ l, 1 ≤ l → l ≤ j' → ∀ s ∈ Icc a b, ‖iteratedDerivWithin l d (Icc a b) s‖ ≤ M :=
    fun l _ hl s hs ↦ (hdrow l hl s hs).trans (hδW l hl)
  have hdc : ∀ cc : Fin 2, Kit.Weight.Bdd δ₁ W j' (fun s ↦ d s cc) (Icc a b) := by
    intro cc m hm x hx
    have h := (time_rates_site_grad_disp_ring_s_pot_12_aux_coord_norm hab hd m hx).2 cc
    exact h.trans (hdrow m hm x hx)
  exact hSR hab F hF hW hKw hW0 (1 / 8) (by norm_num) (by norm_num) d hd δ hδ hδ8 hdsup M hM
      hdl δ₁ hδδ₁ hdc
    (fun m ↦ Abar * Layer.rowG c jm * Cθ * Λ ^ m) (fun m ↦ by
      have hAb : 0 ≤ Abar := (hA0 a (left_mem_Icc.2 hab.le)).trans (hA a (left_mem_Icc.2 hab.le))
      have : 0 ≤ Layer.rowG c jm := by unfold Layer.rowG; positivity
      positivity) hAj
    (fun p ↦ ∑ k' ∈ Finset.range (K + 2), Bcr p k') (fun p ↦
          Finset.sum_nonneg fun k' _ ↦ hBcr0 p k') hB i' hi' t ht

/-- `siteGrad gamLayer + Theta ξ` is smooth in time. -/
private theorem time_rates_site_grad_disp_ring_s_unq_2_aux_nodeFunSmooth {g : RingGeom}
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B) (Nprev t₁ : ℝ)
    (hgrad : ∀ e : Fin 2, Layer.EnvSmooth (Icc t₁ B.τ) (fun s x ↦
      ∂[e] (Layer.gamLayer Pr p R Nprev s) x))
    (hxi : ContDiffOn ℝ ∞ (fun s ↦ R.xi p.N s) (Icc t₁ B.τ))
    (hR : ContDiffOn ℝ ∞ (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ)) :
    ContDiffOn ℝ ∞ (fun s ↦ Layer.siteGrad (Layer.gamLayer Pr p R Nprev s) +
      R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) (Icc t₁ B.τ) := by
  have hpd : ∀ e' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ ∂[e'] (Layer.gamLayer Pr p R Nprev s) 0)
      (Icc t₁ B.τ) := by
    intro e'
    have hg : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc t₁ B.τ) :=
      contDiffOn_id.prodMk contDiffOn_const
    have hm : MapsTo (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc t₁ B.τ)
        (Icc t₁ B.τ ×ˢ (univ : Set R2)) :=
      fun s hs ↦ ⟨hs, mem_univ _⟩
    have h := (hgrad e').comp hg hm
    refine h.congr (fun s _ ↦ ?_)
    simp only [Function.comp_apply]
  have hsite : ContDiffOn ℝ ∞ (fun s ↦ Layer.siteGrad (Layer.gamLayer Pr p R Nprev s))
      (Icc t₁ B.τ) := by
    unfold Layer.siteGrad
    exact ((hpd 0).smul contDiffOn_const).add ((hpd 1).smul contDiffOn_const)
  have hgrowth : ContDiffOn ℝ ∞ (fun s ↦ R.growth s) (Icc t₁ B.τ) := by
    unfold Layer.NodeRecipeKin.growth
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp_contDiffOn hR
  have hw : ContDiff ℝ ∞ (Layer.ramp Pr B Nprev) :=
    (Layer.ramp_hasDerivAt Pr B.toBackground Nprev 0).1
  have hTheta : ContDiffOn ℝ ∞ (fun s ↦ R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed s)
      (Icc t₁ B.τ) := by
    unfold Layer.NodeRecipeKin.Theta
    exact (hw.contDiffOn.mul contDiffOn_const).mul hgrowth
  exact hsite.add (hTheta.smul hxi)

/-- Core bound: the displaced swirl gradient plus `V` is at most the node bound plus twice the
displacement bound. -/
private theorem time_rates_site_grad_disp_ring_s_pot_12_aux_Gcore {a b : ℝ} (hab : a < b)
    (Γ : ℝ → R2 → ℝ)
    (d : ℝ → R2) (V : ℝ → R2)
    (hN : ContDiffOn ℝ ∞ (fun s ↦ Layer.siteGrad (Γ s) + V s) (Icc a b))
    (hD : ∀ ee : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ pd ee (Γ s) (d s) - pd ee (Γ s) 0) (Icc a b))
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc a b) {NODE DISP : ℝ}
    (hnode : ‖iteratedDerivWithin j (fun s ↦ Layer.siteGrad (Γ s) + V s) (Icc a b) t‖ ≤ NODE)
    (hdisp : ∀ ee : Fin 2, |iteratedDerivWithin j (fun s ↦
      pd ee (Γ s) (d s) - pd ee (Γ s) 0) (Icc a b) t| ≤ DISP) :
    ‖iteratedDerivWithin j (fun s ↦
      (pd 0 (Γ s) (d s)) • (e 0 : R2) + (pd 1 (Γ s) (d s)) • (e 1 : R2) + V s) (Icc a b) t‖ ≤
      NODE + 2 * DISP := by
  have hfun : (fun s ↦ (pd 0 (Γ s) (d s)) • (e 0 : R2) + (pd 1 (Γ s) (d s)) • (e 1 : R2) + V s) =
      fun s ↦ (Layer.siteGrad (Γ s) + V s) +
        ((pd 0 (Γ s) (d s) - pd 0 (Γ s) 0) • (e 0 : R2) +
          (pd 1 (Γ s) (d s) - pd 1 (Γ s) 0) • (e 1 : R2)) := by
    funext s; exact time_rates_site_grad_disp_ring_s_pot_12_aux_Gdecomp (Γ s) (d s) (V s)
  rw [hfun]
  have h := time_rates_site_grad_disp_ring_s_pot_12_aux_Gsplit hab (fun s ↦
      Layer.siteGrad (Γ s) + V s)
    (fun s ↦ pd 0 (Γ s) (d s) - pd 0 (Γ s) 0) (fun s ↦ pd 1 (Γ s) (d s) - pd 1 (Γ s) 0) hN
      (hD 0) (hD 1) j ht
  have h0 := hdisp 0
  have h1 := hdisp 1
  linarith

/-- The displacement rows at one order. -/
private theorem time_rates_site_grad_disp_ring_s_pot_12_aux_GdispAt (i j' : ℕ) (hj' : j' ≤ i + 1) :
    ∃ Ce : ℝ, 0 ≤ Ce ∧
    ∀ {a b : ℝ}, a < b → ∀ (F : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) F →
    ∀ (N θp Lr : ℝ), 1 ≤ N → 1 ≤ Real.log N → 0 ≤ θp → 1 ≤ Lr →
    ∀ {c : ℝ}, 1 ≤ c → ∀ {A : ℝ → ℝ} {Λ Rr : ℝ}, 0 ≤ Λ → 0 ≤ Rr →
    Layer.NodeTimeRows (Icc a b) F (i + 1) (4 * i + 16) (fun j m t ↦
      A t * Λ ^ m * (Layer.rowG c j * Rr ^ j)) →
    ∀ (Ab0 qa CΛ qΛ : ℝ), 0 ≤ Ab0 → 0 ≤ qa → 0 ≤ CΛ → 0 ≤ qΛ →
    (∀ t ∈ Icc a b, 0 ≤ A t) → (∀ t ∈ Icc a b, A t ≤ Ab0 * Real.log N ^ qa * (θp * N)) →
    Λ ≤ CΛ * Real.log N ^ qΛ * N →
    ∀ {Kw : ℝ} {W : ℕ → ℝ}, Kit.Weight.SubMult Kw W → 1 ≤ Kw → 1 ≤ W 0 → (∀ j, 0 ≤ W j) →
    ∀ (Cθ : ℝ), 1 ≤ Cθ → (∀ j ≤ i + 1, Rr ^ j ≤ Cθ * W j) →
    ∀ (Cb : ℕ → ℝ), (∀ n, 0 ≤ Cb n) →
    (∀ p' ≤ j', ∀ k ≤ 4 * i + 16 + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) 1) k (fun x ↦
        iteratedDerivWithin p' (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (Cb (p' + (k + 1)) * Real.log N ^ Cb (p' + (k + 1)) * Lr ^ p' * θp * N ^
          ((p' + (k + 1) : ℕ) : ℝ))) →
    ∀ (d : ℝ → R2) (δ : ℝ), ContDiffOn ℝ ∞ d (Icc a b) → 0 < δ → δ ≤ 1 / 8 →
    (∀ s ∈ Icc a b, ‖d s‖ ≤ δ) → ∀ (δ₁ : ℝ), δ ≤ δ₁ →
    (∀ l ≤ j', ∀ s ∈ Icc a b, ‖iteratedDerivWithin l d (Icc a b) s‖ ≤ δ₁ * W l) →
    ∀ (M : ℝ), 1 ≤ M → (∀ l ≤ j', δ₁ * W l ≤ M) →
    ∀ t ∈ Icc a b,
      |iteratedDerivWithin j' (fun s ↦ F s (d s) - F s 0) (Icc a b) t| ≤
        (1 + M) ^ (i + 1) * (((((4 * i + 16 : ℕ) : ℝ) + 1) * ∑ m ∈ Finset.Icc 1 (4 * i + 16),
          (2 ^ j' * Kw) ^ (m + 2) *
            ((max (Ab0 * Layer.rowG c (i + 1)) (qa + qΛ * (4 * i + 16))) *
              Real.log N ^ (max (Ab0 * Layer.rowG c (i + 1)) (qa + qΛ * (4 * i + 16))) * Cθ *
                (θp * N) * ((max CΛ 1) * N) ^ m) *
            δ₁ ^ m) * W j' +
        Ce * ((∑ n ∈ Finset.range (5 * i + 20), Cb n) * Real.log N ^
          (∑ n ∈ Finset.range (5 * i + 20), Cb n) * Lr ^ j' *
            (θp * N) * N ^ (((j' + (4 * i + 16) + 2 : ℕ)) : ℝ)) * (1 / 8 :
              ℝ)⁻¹ ^ (4 * i + 16 + 1) * δ₁ ^ (4 * i + 16 + 1 - j')) := by
  obtain ⟨Ceng, hCeng0, hG⟩ :=
    time_rates_site_grad_disp_ring_s_pot_12_aux_GdispRows (4 * i + 16) j' (by omega)
  refine ⟨Ceng * ((j' : ℝ) + 1) * ((4 * i + 16 : ℕ) + 2), by positivity, ?_⟩
  intro a b hab F hF N θp Lr hN hlog hθp hLr c hc A Λ Rr hΛ hRr hNTR Ab0 qa CΛ qΛ hAb0 hqa hCΛ
      hqΛ hA0 hA hΛle
    Kw W hW hKw hW0 hWnn Cθ hCθ hRW Cb hCb0 hB d δ hd hδ hδ8 hdsup δ₁ hδδ₁ hdrow M hM hδW t ht
  set K : ℕ := 4 * i + 16 with hKdef
  set Abar : ℝ := Ab0 * Real.log N ^ qa * (θp * N) with hAbar
  set Bcr : ℕ → ℕ → ℝ := fun p' k ↦ Cb (p' + (k + 1)) * Real.log N ^ Cb (p' + (k + 1)) * Lr ^ p' *
      θp * N ^ ((p' + (k + 1) : ℕ) : ℝ)
    with hBcr
  have hlog0 : 0 ≤ Real.log N := zero_le_one.trans hlog
  have hBcr0 : ∀ p' k, 0 ≤ Bcr p' k := fun p' k ↦ by
    simp only [hBcr]; have := hCb0 (p' + (k + 1)); positivity
  have hCθ0 : 0 ≤ Cθ := zero_le_one.trans hCθ
  have h := hG hab F hF hc hj' hΛ hRr hNTR Abar hA0 (fun t ht ↦ hA t ht) hW hKw hW0 Cθ
      hCθ0 hRW Bcr hBcr0
    (fun p' hp' k hk t ht ↦ hB p' hp' k hk t ht) d δ hd hδ hδ8 hdsup δ₁ hδδ₁ hdrow M hM
      hδW j' le_rfl t ht
  have hδ₁0 : 0 ≤ δ₁ := hδ.le.trans hδδ₁
  have h1M : (1 : ℝ) ≤ (1 + M) ^ j' := one_le_pow₀ (by linarith)
  have hMM : (1 + M) ^ j' ≤ (1 + M) ^ (i + 1) := pow_le_pow_right₀ (by linarith) hj'
  set Ca : ℝ := max (Ab0 * Layer.rowG c (i + 1)) (qa + qΛ * (4 * i + 16))
  set Cc : ℝ := max CΛ 1
  set CbS : ℝ := ∑ n ∈ Finset.range (5 * i + 20), Cb n
  obtain ⟨T1, hT1def⟩ : ∃ T1 : ℝ, T1 =
      ((((4 * i + 16 : ℕ) : ℝ) + 1) * ∑ m ∈ Finset.Icc 1 (4 * i + 16), (2 ^ j' * Kw) ^ (m + 2) *
      (Ca * Real.log N ^ Ca * Cθ * (θp * N) * (Cc * N) ^ m) * δ₁ ^ m) * W j' := ⟨_, rfl⟩
  obtain ⟨T2, hT2def⟩ : ∃ T2 : ℝ, T2 = Ceng * ((j' : ℝ) + 1) * ((4 * i + 16 : ℕ) + 2) *
      (CbS * Real.log N ^ CbS * Lr ^ j' * (θp * N) * N ^ (((j' + (4 * i + 16) + 2 : ℕ)) : ℝ)) *
      (1 / 8 : ℝ)⁻¹ ^ (4 * i + 16 + 1) * δ₁ ^ (4 * i + 16 + 1 - j') := ⟨_, rfl⟩
  have hA : (((K : ℕ) : ℝ) + 1) * (∑ m ∈ Finset.Icc 1 K,
      (2 ^ j' * Kw) ^ (m + 2) * (Abar * Layer.rowG c (i + 1) * Cθ * Λ ^ m) * δ₁ ^ m) *
        W j' ≤ T1 := by
    have hrowG0 : 0 ≤ Layer.rowG c (i + 1) := by unfold Layer.rowG; positivity
    have hterm : ∀ m ∈ Finset.Icc 1 K, Abar * Layer.rowG c (i + 1) * Cθ * Λ ^ m ≤
        Ca * Real.log N ^ Ca * Cθ * (θp * N) * (Cc * N) ^ m := by
      intro m hm
      have hmK : m ≤ K := (Finset.mem_Icc.1 hm).2
      have hΛm : Λ ^ m ≤ (CΛ * Real.log N ^ qΛ * N) ^ m := pow_le_pow_left₀ hΛ hΛle m
      have hsplit : (CΛ * Real.log N ^ qΛ * N) ^ m = CΛ ^ m * Real.log N ^ (qΛ * m) * N ^ m := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (Real.log N ^ qΛ) m, ← Real.rpow_mul hlog0]
      have hCΛm : CΛ ^ m ≤ Cc ^ m := pow_le_pow_left₀ hCΛ (le_max_left _ _) m
      have hexp : Real.log N ^ qa * Real.log N ^ (qΛ * m) ≤ Real.log N ^ Ca := by
        rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hlog)]
        apply Real.rpow_le_rpow_of_exponent_le hlog
        have hmr : (m : ℝ) ≤ (4 * i + 16 : ℕ) := by exact_mod_cast hmK
        calc qa + qΛ * m ≤ qa + qΛ * ((4 * i + 16 : ℕ) : ℝ) := by nlinarith
          _ = qa + qΛ * (4 * i + 16) := by push_cast; ring
          _ ≤ Ca := le_max_right _ _
      have hcoef : Ab0 * Layer.rowG c (i + 1) ≤ Ca := le_max_left _ _
      calc Abar * Layer.rowG c (i + 1) * Cθ * Λ ^ m
          ≤ Abar * Layer.rowG c (i + 1) * Cθ * (CΛ ^ m * Real.log N ^ (qΛ * m) * N ^ m) := by
            rw [← hsplit]; exact mul_le_mul_of_nonneg_left hΛm (by simp only [hAbar]; positivity)
        _ = (Ab0 * Layer.rowG c (i + 1)) * (Real.log N ^ qa * Real.log N ^ (qΛ * m)) *
            Cθ * (θp * N) *
            (CΛ ^ m * N ^ m) := by
            linarith
        _ ≤ Ca * Real.log N ^ Ca * Cθ * (θp * N) * (Cc ^ m * N ^ m) := by
            gcongr
        _ = Ca * Real.log N ^ Ca * Cθ * (θp * N) * (Cc * N) ^ m := by rw [mul_pow]
    have hsum : ∑ m ∈ Finset.Icc 1 K,
        (2 ^ j' * Kw) ^ (m + 2) * (Abar * Layer.rowG c (i + 1) * Cθ * Λ ^ m) * δ₁ ^ m ≤
        ∑ m ∈ Finset.Icc 1 K, (2 ^ j' * Kw) ^ (m + 2) *
          (Ca * Real.log N ^ Ca * Cθ * (θp * N) * (Cc * N) ^ m) * δ₁ ^ m := by
      apply Finset.sum_le_sum
      intro m hm
      have hKw0 : 0 ≤ (2 ^ j' * Kw) ^ (m + 2) := by have := zero_le_one.trans hKw; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hterm m hm) hKw0)
          (pow_nonneg (hδ.le.trans hδδ₁) _)
    have hK1 : (0 : ℝ) ≤ ((K : ℕ) : ℝ) + 1 := by positivity
    rw [hT1def]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hK1) (hWnn _)
  have hB : Ceng * (1 + M) ^ j' * (∑ p' ∈ Finset.range (j' + 1),
      ∑ k ∈ Finset.range (K + 2), Bcr p' k) * (1 / 8 : ℝ)⁻¹ ^ (K + 1) * δ₁ ^ (K + 1 - j') ≤
      (1 + M) ^ j' * T2 := by
    have hCbS0 : 0 ≤ CbS := Finset.sum_nonneg fun n _ ↦ hCb0 n
    have hone : ∀ p' ∈ Finset.range (j' + 1), ∀ k ∈ Finset.range (K + 2),
        Bcr p' k ≤ CbS * Real.log N ^ CbS * Lr ^ j' * (θp * N) * N ^
          (((j' + (4 * i + 16) + 2 : ℕ)) : ℝ) := by
      intro p' hp' k hk
      have hp'' : p' ≤ j' := by have := Finset.mem_range.1 hp'; omega
      have hk' : k ≤ K + 1 := by have := Finset.mem_range.1 hk; omega
      have hidx : p' + (k + 1) < 5 * i + 20 := by omega
      have hCb1 : Cb (p' + (k + 1)) ≤ CbS :=
        Finset.single_le_sum (f := Cb) (fun n _ ↦ hCb0 n) (Finset.mem_range.2 hidx)
      have hlg : Real.log N ^ Cb (p' + (k + 1)) ≤ Real.log N ^ CbS :=
        Real.rpow_le_rpow_of_exponent_le hlog hCb1
      have hL : Lr ^ p' ≤ Lr ^ j' := pow_le_pow_right₀ hLr hp''
      have hNp : N ^ ((p' + (k + 1) : ℕ) : ℝ) ≤ N ^ (((j' + (4 * i + 16) + 2 : ℕ)) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN
          (by exact_mod_cast (by omega : p' + (k + 1) ≤ j' + (4 * i + 16) + 2))
      have hθ : θp ≤ θp * N := le_mul_of_one_le_right hθp hN
      simp only [hBcr]
      gcongr
    have hle1 : ∑ p' ∈ Finset.range (j' + 1), ∑ k ∈ Finset.range (K + 2), Bcr p' k ≤
        ∑ _ ∈ Finset.range (j' + 1), ∑ _ ∈ Finset.range (K + 2),
          CbS * Real.log N ^ CbS * Lr ^ j' * (θp * N) * N ^ (((j' + (4 * i + 16) + 2 : ℕ)) : ℝ) :=
      Finset.sum_le_sum (fun p' hp' ↦ Finset.sum_le_sum (fun k hk ↦ hone p' hp' k hk))
    have heq1 : ∑ _ ∈ Finset.range (j' + 1), ∑ _ ∈ Finset.range (K + 2),
          CbS * Real.log N ^ CbS * Lr ^ j' * (θp * N) * N ^ (((j' + (4 * i + 16) + 2 : ℕ)) : ℝ) =
        ((j' : ℝ) + 1) * (((K : ℕ) : ℝ) + 2) *
          (CbS * Real.log N ^ CbS * Lr ^ j' * (θp * N) * N ^
            (((j' + (4 * i + 16) + 2 : ℕ)) : ℝ)) := by
      cas
    have hsum2 := hle1.trans heq1.le
    have h8 : (0 : ℝ) ≤ (1 / 8 : ℝ)⁻¹ ^ (K + 1) := by positivity
    have hδp : (0 : ℝ) ≤ δ₁ ^ (K + 1 - j') := pow_nonneg (hδ.le.trans hδδ₁) (K + 1 - j')
    have h1M0 : (0 : ℝ) ≤ (1 + M) ^ j' := by positivity
    have hstep : Ceng * (1 + M) ^ j' * (∑ p' ∈ Finset.range (j' + 1),
        ∑ k ∈ Finset.range (K + 2), Bcr p' k) *
          (1 / 8 : ℝ)⁻¹ ^ (K + 1) * δ₁ ^ (K + 1 - j') ≤
        Ceng * (1 + M) ^ j' * (((j' : ℝ) + 1) * (((K : ℕ) : ℝ) + 2) *
            (CbS * Real.log N ^ CbS * Lr ^ j' * (θp * N) * N ^
              (((j' + (4 * i + 16) + 2 : ℕ)) : ℝ))) *
            (1 / 8 : ℝ)⁻¹ ^ (K + 1) * δ₁ ^ (K + 1 - j') :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hCeng0 h1M0)) h8) hδp
    refine hstep.trans (le_of_eq ?_)
    rw [hT2def]
    simp only [hKdef]
    push_cast
    ring
  have hT1 : 0 ≤ T1 := by
    rw [hT1def]
    apply mul_nonneg _ (hWnn _)
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun m _ ↦ by positivity
  have hT2 : 0 ≤ T2 := by
    have hCbS0 : 0 ≤ CbS := Finset.sum_nonneg fun n _ ↦ hCb0 n
    rw [hT2def]
    positivity
  have key : T1 + (1 + M) ^ j' * T2 ≤ (1 + M) ^ (i + 1) * (T1 + T2) := by nlinarith
  have hfin := (h.trans (add_le_add hA hB)).trans key
  rw [hT1def, hT2def] at hfin
  exact hfin

/-- Main bound of the displaced site gradient rows of the layer swirl. -/
private theorem time_rates_site_grad_disp_ring_s_pot_12_aux_Gmain (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (β Cg Cg' : ℝ) (hCg : 0 ≤ Cg) (hCg' : 0 ≤ Cg') :
    ∃ Nthr : ℝ,
      ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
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
      Kit.Weight.SubMult Kw W → 1 ≤ Kw → (∀ a, 0 ≤ W a) → 1 ≤ W 0 →
      ∀ (Cδ : ℝ), 0 ≤ Cδ → δ₁ ≤ Cδ * p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge Cg' →
      ∀ (M : ℝ), 1 ≤ M → (∀ a ≤ i + 1, δ₁ * W a ≤ M) →
      ∀ (Cθ : ℝ), 1 ≤ Cθ → (∀ a ≤ i + 1, (L + bbar * B.sigma κ) ^ a ≤ Cθ * W a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦
            (pd 0 (Layer.gamLayer Pr p R Nprev s) (d s)) • e 0 +
              (pd 1 (Layer.gamLayer Pr p R Nprev s) (d s)) • e 1 +
            R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(13 / 8 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) +
          (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
            (δ₁ * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) *
            (p.thetaPark * p.N) * W j' := by
  classical
  obtain ⟨Cs, hCs0, NthrS, hS⟩ := Layer.time_rates_site_grad_ring g Pr β Cg hCg
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨NthrS, fun p hpβ _ ↦ ?_⟩
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨m0β, hm0β⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨cP, hcP2, NthrP, hPF⟩ :=
    Layer.coMovingBallRows_ring_s_asm_5_aux_packetFactors g Pr β Cg hCg
  obtain ⟨cX, hcX2, NthrX, hXR⟩ := Layer.nodeRows_dX_recipe_split_ring g β Cg
  obtain ⟨cφ, _, Nthrφ, hφ⟩ := Layer.timeRows_phaseFactors_ring g β Cg
  obtain ⟨cA, _, NthrA, hSA⟩ := Layer.nodeRows_piece_ring_s_pot_0_aux_siteAmps g Pr β Cg
  obtain ⟨NthrB, Cb, hCb0, hCB⟩ :=
    time_rates_site_grad_disp_ring_s_pot_12_aux_crudeB (Pr := Pr) Kop hK β Cg hCg χ₀ hχ
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = max cP cX := ⟨_, rfl⟩
  have hc2 : 2 ≤ c := by rw [hc]; exact hcP2.trans (le_max_left _ _)
  have hc1 : 1 ≤ c := by linarith
  have hcP0 : 0 ≤ cP := by linarith
  obtain ⟨CΛ, hCΛ⟩ : ∃ f : ℕ → ℝ, f = fun i ↦ 2 * (cP + 24 * cX ^ 6 * 2 ^ (4 * i + 17 + Mβ)) :=
    ⟨_, rfl⟩
  obtain ⟨qΛ, hqΛ⟩ : ∃ x : ℝ, x = max cP (4 * Cg) := ⟨_, rfl⟩
  obtain ⟨Ab0, hAb0⟩ : ∃ f : ℕ → ℝ, f = fun i ↦
      768 * Mβ * (2 ^ Mβ + 1) * c ^ 6 * cP * (cP + 24 * cX ^ 6 * 2 ^ (4 * i + 17 + Mβ)) := ⟨_, rfl⟩
  obtain ⟨qa, hqa⟩ : ∃ x : ℝ, x = cP + qΛ := ⟨_, rfl⟩
  have hCΛ0 : ∀ i, 0 ≤ CΛ i := fun i ↦ by rw [hCΛ]; positivity
  have hqΛ0 : 0 ≤ qΛ := by rw [hqΛ]; exact hcP0.trans (le_max_left _ _)
  have hAb00 : ∀ i, 0 ≤ Ab0 i := fun i ↦ by rw [hAb0]; positivity
  have hqa0 : 0 ≤ qa := by rw [hqa]; positivity
  choose Ce hCe0 hGd using fun ij : ℕ × ℕ ↦
    time_rates_site_grad_disp_ring_s_pot_12_aux_GdispAt ij.1 (min ij.2 (ij.1 + 1))
      (min_le_right _ _)
  obtain ⟨CeM, hCeM⟩ : ∃ f : ℕ → ℝ, f = fun i ↦ ∑ j ∈ Finset.range (i + 2), Ce (i, j) := ⟨_, rfl⟩
  obtain ⟨CbS, hCbS⟩ : ∃ f : ℕ → ℝ, f = fun i ↦ ∑ n ∈ Finset.range (5 * i + 20), Cb n := ⟨_, rfl⟩
  have hCeM0 : ∀ i, 0 ≤ CeM i := fun i ↦ by rw [hCeM]; exact Finset.sum_nonneg fun j _ ↦ hCe0 _
  have hCbS0 : ∀ i, 0 ≤ CbS i := fun i ↦ by rw [hCbS]; exact Finset.sum_nonneg fun n _ ↦ hCb0 n
  have hCa0 : ∀ i, 0 ≤ max (Ab0 i * Layer.rowG c (i + 1)) (qa + qΛ * (4 * i + 16)) := fun i ↦
    le_trans (mul_nonneg (hAb00 i) (by unfold Layer.rowG; positivity)) (le_max_left _ _)
  choose Nd Cd0 hCd0 hDA using fun i : ℕ ↦
    time_rates_site_grad_disp_ring_s_asm_4_aux_dispArith β hβ0 hβ1 β hβ0 i
      (max (Ab0 i * Layer.rowG c (i + 1)) (qa + qΛ * (4 * i + 16))) (CbS i) (max (CΛ i) 1)
        (CeM i) Cg' (1 / 8)
      (hCa0 i) (hCbS0 i) (le_max_right _ _) (hCeM0 i) hCg' (by norm_num)
  obtain ⟨CdS, hCdS⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (m0β + 1), Cd0 i := ⟨_, rfl⟩
  obtain ⟨NdS, hNdS⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (m0β + 1), |Nd i| := ⟨_, rfl⟩
  have hCdS0 : 0 ≤ CdS := by rw [hCdS]; exact Finset.sum_nonneg fun i _ ↦ hCd0 i
  obtain ⟨Cd, hCd⟩ : ∃ x : ℝ, x = 2 * (cP + 2) ^ (m0β + 1) * CdS := ⟨_, rfl⟩
  obtain ⟨CsS, hCsS⟩ : ∃ x : ℝ, x = ∑ j ∈ Finset.range (m0β + 2), Cs j := ⟨_, rfl⟩
  have hCsS0 : 0 ≤ CsS := by rw [hCsS]; exact Finset.sum_nonneg fun j _ ↦ hCs0 j
  obtain ⟨Nab, hNab⟩ := Layer.polylog_absorb CsS CsS (β / 8) (by positivity)
  obtain ⟨Ncd, hNcd⟩ := Layer.polylog_absorb Cd 0 (β / 8) (by positivity)
  refine ⟨max (max (max (max (max NthrS NthrP) (max NthrX Nthrφ)) (max (max NthrB NthrA) NdS))
      (Real.exp 1)) (max Nab Ncd), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ hamp d δ Kw W hd hδ0 _ hδeng
      hdsup δ₁ hδ₁0 hδδ₁ hdrow
    hW hKw hW0 hW01 Cδ hCδ hδN Mw hMw hδW Cθ hCθ hdom j' hj' t ht
  have hNS : NthrS ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or]) hpN
  have hNP : NthrP ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNX : NthrX ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNφ : Nthrφ ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNB : NthrB ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNA : NthrA ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNNd : NdS ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNab' : Nab ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNcd' : Ncd ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, or_true]) hpN
  have hG := hH.gauge
  have hwf := hH.wf
  have hab : t₁ < B.τ := ht₁τ
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N :=
    le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := le_trans zero_le_one hlog1
  have hm0 : p.m0 = m0β := by simp [Layer.LayerParams.m0, hm0β, hpβ]
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
  have him : i ≤ m0β := hm0 ▸ hi
  have hP1 : 1 ≤ K.P := K.P_one
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hP2L : K.P ^ 2 ≤ L := hBT.planar.P2_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hbbar : 0 ≤ bbar := by
    have h1 := hamp 0 (Nat.zero_le _) t ht
    rw [pow_zero, mul_one] at h1
    exact (norm_nonneg _).trans h1
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hNprev0 : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_pos.2 hNprev0).le) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hθp0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hgauge' : p.gauge Cg' = Real.log p.N ^ Cg' := rfl
  have hgauge1 : 1 ≤ p.gauge Cg := Real.one_le_rpow hlog1 hCg
  have hnode := hS p hpβ hNS R K Nprev hH hA i L hBT hi t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  obtain ⟨-, hCB'⟩ := hCB p hpβ hNB R K Nprev hH hA i L hBT hNL
  have hFe : ∀ ee : Fin 2, Layer.EnvSmooth (Icc t₁ B.τ) (fun s x ↦
      pd ee (Layer.gamLayer Pr p R Nprev s) x) ∧
      ∀ j'' ≤ i + 1, ∀ (k : ℕ), ∀ t ∈ Icc t₁ B.τ, ∀ (S : Set R2),
        Analysis.cnormOn S k (fun x ↦
          iteratedDerivWithin j'' (fun s ↦ pd ee (Layer.gamLayer Pr p R Nprev s) x)
            (Icc t₁ B.τ) t) ≤
          ENNReal.ofReal (Cb (j'' + (k + 1)) * Real.log p.N ^ Cb (j'' + (k + 1)) * L ^
            j'' * p.thetaPark *
            p.N ^ ((j'' + (k + 1) : ℕ) : ℝ)) := fun ee ↦ hCB' ee t₁ B.τ ht₁' ht₁τ le_rfl
  obtain ⟨hxiS, hRhS⟩ := (hSA p hpβ hNA R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp).1
  have hNsm : ContDiffOn ℝ ∞ (fun s ↦ Layer.siteGrad (Layer.gamLayer Pr p R Nprev s) +
      R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) (Icc t₁ B.τ) :=
    time_rates_site_grad_disp_ring_s_unq_2_aux_nodeFunSmooth Pr p R Nprev t₁
      (fun ee ↦ (hFe ee).1) hxiS hRhS
  have hD : ∀ ee : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ pd ee (Layer.gamLayer Pr p R Nprev s) (d s) -
      pd ee (Layer.gamLayer Pr p R Nprev s) 0) (Icc t₁ B.τ) := fun ee ↦
    time_rates_site_grad_disp_ring_s_asm_5_aux_Fd_smooth _ (hFe ee).1 d hd
  have hKw0 : 0 ≤ Kw := le_trans zero_le_one hKw
  have hCθ0 : 0 ≤ Cθ := le_trans zero_le_one hCθ
  have hCδ1' : 0 ≤ 1 + Cδ := add_nonneg zero_le_one hCδ
  have hM0 : 0 ≤ 1 + Mw := add_nonneg zero_le_one (le_trans zero_le_one hMw)
  have hcP20 : 0 ≤ cP + 2 := add_nonneg hcP0 (by norm_num)
  have hcP21 : 1 ≤ cP + 2 := le_add_of_nonneg_of_le hcP0 (by norm_num)
  have hθpN0 : 0 ≤ p.thetaPark * p.N := mul_nonneg hθp0 hNpos.le
  have hδ8 : δ ≤ 1 / 8 := hδeng.trans (min_le_left _ _)
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 :=
    Layer.Xt_le_gauge_ring g Cg p R K Nprev hH
  have hMX1 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hgauge1
  obtain ⟨-, -, -, -, hXrows⟩ :=
    hXR p hpβ hNX R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp (p.gauge Cg ^ 2) hMX hMX1
  have hXs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ R.X z.1 z.2) (Icc t₁ B.τ ×ˢ univ) :=
    ((hφ p hpβ hNφ R K Nprev hH hA i L hBT _ hMX hL1).1).mono (prod_mono hera le_rfl)
  have hX0 : ∀ s ∈ Icc t₁ B.τ, R.X s 0 = 0 := fun s hs ↦ Layer.X_apply_zero R hwf s (hera hs)
  have hψpos : 0 < p.psi0 := hG.psi0_pos
  obtain ⟨Mξ, hMξ⟩ : ∃ x : ℝ, x = 6.5 / p.psi0 := ⟨_, rfl⟩
  have hMξ0 : 0 ≤ Mξ := by rw [hMξ]; positivity
  have hMξG : Mξ ≤ p.gauge Cg := by
    have h1 : Mξ ≤ p.gammaStar := by
      rw [hMξ]; unfold Layer.LayerParams.gammaStar; exact div_le_div_of_nonneg_right
          (by norm_num) hψpos.le
    exact h1.trans hG.gammaStar
  have hξ : ∀ t ∈ Icc t₁ B.τ, ‖R.xiN t‖ ≤ Mξ := fun t ht ↦ by
    rw [hMξ]; exact (hH.stretch t (hera ht)).2
  have hmt : 4 * i + 16 + 1 ≤ 2 * p.M + 3 := by
    rw [hM]
    have hi' : (i : ℝ) ≤ 1 / (8 * β) := by
      have h1 : (m0β : ℝ) ≤ Nat.floor (1 / (8 * β)) := by rw [hm0β]; exact_mod_cast Nat.sub_le _ _
      have h2 : ((Nat.floor (1 / (8 * β)) : ℕ) : ℝ) ≤ 1 / (8 * β) := Nat.floor_le (by positivity)
      exact (show (i : ℝ) ≤ m0β by exact_mod_cast him).trans (h1.trans h2)
    have hMβ' : 1 / β ^ 2 ≤ (Mβ : ℝ) := by rw [hMβ]; exact Nat.le_ceil _
    have hβinv : 80 ≤ 1 / β := by rw [le_div_iff₀ hβ0]; linarith
    have h3 : 1 / (8 * β) = (1 / β) / 8 := by field_simp
    have h4 : 1 / β ^ 2 = (1 / β) * (1 / β) := by field_simp
    have h5 : 80 * (1 / β) ≤ (1 / β) * (1 / β) := mul_le_mul_of_nonneg_right hβinv (by linarith)
    rw [h3] at hi'
    rw [h4] at hMβ'
    have key : (4 * i + 16 + 1 : ℝ) ≤ 2 * Mβ + 3 := by linarith
    exact_mod_cast key
  have hPFp := hPF p hpβ hNP R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbbar hamp (4 * i + 16)
      hmt cX (p.gauge Cg ^ 2) Mξ
    hcX2 hMX1 hMξ0 hXs hX0 hξ hXrows
  obtain ⟨Λp, hΛp⟩ : ∃ x : ℝ, x = max (cP * Real.log p.N ^ cP * Layer.lamPow p 1)
      (3 * cX ^ 6 * 2 ^ (4 * i + 16 + 1) * (3 + p.N * 2 ^ p.M * Mξ) *
        max (max (2 * (p.gauge Cg ^ 2) * K.P) 1) 1) := ⟨_, rfl⟩
  obtain ⟨Rr, hRr⟩ : ∃ x : ℝ, x = max (cP * (L + bbar * B.sigma κ)) (L + K.P ^ 2) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have hlamN : Layer.lamPow p 1 ≤ p.N := by
    unfold Layer.lamPow
    calc p.N ^ (2 * p.β * (1 : ℕ)) ≤ p.N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith [p.β_le])
      _ = p.N := Real.rpow_one _
  have hΛp0 : 0 ≤ Λp := by rw [hΛp]; exact le_trans (by positivity) (le_max_left _ _)
  have hRr0 : 0 ≤ Rr := by rw [hRr]; exact le_trans (by positivity) (le_max_left _ _)
  obtain ⟨ag, hag⟩ : ∃ f : ℕ → ℝ → ℝ, f = fun n t ↦
      cP * Real.log p.N ^ cP * max (Layer.envScale p R (n + 1) t) 0 := ⟨_, rfl⟩
  have hag0 : ∀ n t, 0 ≤ ag n t := fun n t ↦ by rw [hag]; positivity
  have hagE : ∀ n, ∀ t ∈ Icc t₁ B.τ,
      cP * Real.log p.N ^ cP * Layer.envScale p R (n + 1) t = ag n t ∧
      ag n t ≤ cP * Real.log p.N ^ cP * (64 * p.thetaPark) := by
    intro n t ht
    obtain ⟨h0, h1⟩ := Layer.coMovingBallRows_ring_s_asm_5_aux_ag_le p R hA hN1 cP hcP0 (n + 1)
        (by omega) t (hera ht)
    have he0 : 0 ≤ Layer.envScale p R (n + 1) t := by
      rcases (mul_nonneg_iff_of_pos_left (show 0 < cP * Real.log p.N ^ cP by positivity)).1
          h0 with h
      exact h
    have hmax : max (Layer.envScale p R (n + 1) t) 0 = Layer.envScale p R (n + 1) t :=
      max_eq_left he0
    refine ⟨by rw [hag]; simp only [hmax], by rw [hag]; simp only [hmax]; exact h1⟩
  have hGn : ∀ n ∈ Finset.range p.M,
      ∀ l ∈ Finset.range ((Layer.piece Pr p R Nprev (n + 1)).th.L + 1),
      ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc t₁ B.τ) ((Layer.piece Pr p R Nprev (n + 1)).th.g l q) (i + 1)
        (4 * i + 16 + 1)
        (fun j m t ↦ ag n t * Λp ^ m * (Layer.rowG c j * Rr ^ j)) := by
    intro n hn l hl q
    have h := (hPFp n hn l hl q).1
    rw [← hΛp, ← hRr, ← hc] at h
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    rw [(hagE n t ht).1]
  have hTn : ∀ n ∈ Finset.range p.M,
      ∀ l ∈ Finset.range ((Layer.piece Pr p R Nprev (n + 1)).th.L + 1),
      ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun s x ↦
        Real.sin (Layer.Pres2.phase R.X p.N l q s x)) (i + 1)
        (4 * i + 16 + 1)
        (fun j m t ↦ 1 * Λp ^ m * (Layer.rowG c j * Rr ^ j)) := by
    intro n hn l hl q
    have h := (hPFp n hn l hl q).2
    rw [← hΛp, ← hRr, ← hc] at h
    exact h
  have hΓrows : ∀ ee : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ) (fun s x ↦
      pd ee (Layer.gamLayer Pr p R Nprev s) x) (i + 1) (4 * i + 16)
      (fun j m t ↦
        ((∑ n ∈ Finset.range p.M, ((((Layer.piece Pr p R Nprev (n + 1)).th.L : ℕ) : ℝ) + 1) *
          (2 * (3 * c ^ 6 * ag n t))) * (2 * Λp)) * (2 * Λp) ^ m * (Layer.rowG c j * Rr ^ j)) := by
    intro ee
    have h := time_rates_site_grad_disp_ring_s_pot_12_aux_gamLayerNodeRows (Pr := Pr) hab
        hc2 (jm := i + 1)
      (mt := 4 * i + 16) p R Nprev ag hag0 hΛp0 hRr0 hGn hTn ee
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
    rw [pow_succ]; ring
  have hΛle : 2 * Λp ≤ CΛ i * Real.log p.N ^ qΛ * p.N := by
    have h := Layer.coMovingBallRows_ring_s_asm_5_aux_Lam_le (k := 4 * i + 16 + 1)
        (Mβ := Mβ) hcP2 hcX2 hlog1 hgauge hN1 hlam0 hlamN hP1 hG.P hMξG
    rw [hΛp, hCΛ, hqΛ, hM]
    have e1 : 4 * i + 16 + 1 + Mβ = 4 * i + 17 + Mβ := by ring
    rw [e1] at h
    linarith
  have hAle : ∀ t ∈ Icc t₁ B.τ,
      (∑ n ∈ Finset.range p.M, ((((Layer.piece Pr p R Nprev (n + 1)).th.L : ℕ) : ℝ) + 1) *
      (2 * (3 * c ^ 6 * ag n t))) * (2 * Λp) ≤ Ab0 i * Real.log p.N ^ qa * (p.thetaPark * p.N) := by
    intro t ht
    have hΛ' : Λp ≤ (cP + 24 * cX ^ 6 * 2 ^ (4 * i + 17 + Mβ)) * Real.log p.N ^ qΛ * p.N := by
      have : CΛ i = 2 * (cP + 24 * cX ^ 6 * 2 ^ (4 * i + 17 + Mβ)) := by rw [hCΛ]
      rw [this] at hΛle; linarith
    have h := Layer.coMovingBallRows_ring_s_asm_5_aux_A_le (M := p.M)
        (Mβ := Mβ) (le_of_eq hM) (fun n ↦ (Layer.piece Pr p R Nprev (n + 1)).th.L)
      (fun n hn ↦ ((Layer.piece_bands_ring Pr p R Nprev (n + 1) (by omega)).1.trans
        (Nat.pow_le_pow_right (by norm_num) (by rw [← hM]; omega)))) ag (c := c) hcP0
          hlog1 hθp0 hNpos.le
      (by positivity) t (fun n ↦ hag0 n t) (fun n _ ↦ (hagE n t ht).2) hΛp0 hΛ'
    rw [hAb0, hqa]
    exact h
  have hA0 : ∀ t ∈ Icc t₁ B.τ, 0 ≤
      (∑ n ∈ Finset.range p.M, ((((Layer.piece Pr p R Nprev (n + 1)).th.L : ℕ) : ℝ) + 1) *
      (2 * (3 * c ^ 6 * ag n t))) * (2 * Λp) := fun t _ ↦
    mul_nonneg (Finset.sum_nonneg fun n _ ↦ by have := hag0 n t; positivity) (by positivity)
  obtain ⟨Cθ', hCθ'⟩ : ∃ x : ℝ, x = (cP + 2) ^ (i + 1) * Cθ := ⟨_, rfl⟩
  have hRrle : Rr ≤ (cP + 2) * (L + bbar * B.sigma κ) := by
    rw [hRr]
    refine max_le ?_ ?_
    · exact mul_le_mul_of_nonneg_right (by linarith only [hcP0]) hΘ0
    · have hL0 : 0 ≤ L := le_trans zero_le_one hL1
      calc L + K.P ^ 2 ≤ L + L := add_le_add le_rfl hP2L
        _ = 2 * L := by ring
        _ ≤ (cP + 2) * L := mul_le_mul_of_nonneg_right (by linarith only [hcP0]) hL0
        _ ≤ (cP + 2) * (L + bbar * B.sigma κ) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hbbar hσ0)) hcP20
  have hCθ'1 : 1 ≤ Cθ' := by
    rw [hCθ']; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hcP21) hCθ
  have hRrW : ∀ j ≤ i + 1, Rr ^ j ≤ Cθ' * W j := by
    intro j hj
    have h1 : Rr ^ j ≤ (cP + 2) ^ j * (L + bbar * B.sigma κ) ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hRr0 hRrle j
    have h2 : (cP + 2) ^ j ≤ (cP + 2) ^ (i + 1) := pow_le_pow_right₀ hcP21 hj
    calc Rr ^ j ≤ (cP + 2) ^ j * (L + bbar * B.sigma κ) ^ j := h1
      _ ≤ (cP + 2) ^ (i + 1) * (Cθ * W j) :=
        mul_le_mul h2 (hdom j hj) (pow_nonneg hΘ0 _) (by positivity)
      _ = Cθ' * W j := by rw [hCθ']; ring
  have hLW : L ^ j' ≤ Cθ' * W j' := by
    have h1 : L ^ j' ≤ (L + bbar * B.sigma κ) ^ j' :=
      pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_right (mul_nonneg hbbar hσ0)) j'
    have h2 : Cθ * W j' ≤ Cθ' * W j' := by
      rw [hCθ']
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hCθ0 (one_le_pow₀ hcP21)) (hW0 j')
    exact h1.trans ((hdom j' hj').trans h2)
  have hmin : min j' (i + 1) = j' := min_eq_left hj'
  have hDterm0 : 0 ≤ (1 + Cδ) ^ (4 * i + 17) * (1 + Mw) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
      (δ₁ * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) *
      (p.thetaPark * p.N) * W j' := by
    exact mul_nonneg (mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hCδ1' _) (pow_nonneg hM0 _)) hCθ0)
      (pow_nonneg hKw0 _)) (mul_nonneg hδ₁0 (Real.rpow_nonneg hNpos.le _))) hθpN0) (hW0 j')
  have hΘj0 : 0 ≤ (L + bbar * B.sigma κ) ^ j' := pow_nonneg hΘ0 _
  have hE0 : 0 ≤ R.growth t * p.thetaSeed * ‖R.xi p.N t‖ := by
    have hg := (hA t (hera ht)).1
    have hs : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    positivity
  have hnodeAbs : Cs j' * Real.log p.N ^ Cs j' * (L + bbar * B.sigma κ) ^ j' * p.N ^
      (-(7 / 4 * p.β)) *
        (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) ≤
      (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(13 / 8 * p.β)) *
        (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
    have h1 : Cs j' ≤ CsS := by
      rw [hCsS]; exact Finset.single_le_sum (f := Cs) (fun j _ ↦ hCs0 j)
          (Finset.mem_range.2 (by omega))
    have h4 : p.N ^ (β / 8) * p.N ^ (-(7 / 4 * p.β)) = p.N ^ (-(13 / 8 * p.β)) := by
      rw [← Real.rpow_add hNpos, hpβ]; ring_nf
    exact time_rates_site_grad_disp_ring_s_asm_5_aux_nodeAbs h1 hCsS0 hlog1
        (hNab p.N hNab') h4 hΘj0 hE0
      (Real.rpow_nonneg hNpos.le _)
  have hCdAbs : Cd * p.N ^ ((1 : ℝ) + p.β) ≤ p.N ^ ((1 : ℝ) + 9 / 8 * p.β) := by
    have h1 : Cd ≤ p.N ^ (β / 8) := by
      have := hNcd p.N hNcd'; rwa [Real.rpow_zero, mul_one] at this
    have h2 : p.N ^ (β / 8) * p.N ^ ((1 : ℝ) + p.β) = p.N ^ ((1 : ℝ) + 9 / 8 * p.β) := by
      rw [← Real.rpow_add hNpos, hpβ]; ring_nf
    rw [← h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
  rcases hδ0.eq_or_lt with hδz | hδpos
  · have hd0 : ∀ s ∈ Icc t₁ B.τ, d s = 0 := fun s hs ↦ by
      have := hdsup s hs; rw [← hδz] at this; exact norm_le_zero_iff.1 this
    have hdisp0 : ∀ ee : Fin 2,
        |iteratedDerivWithin j' (fun s ↦ pd ee (Layer.gamLayer Pr p R Nprev s) (d s) -
        pd ee (Layer.gamLayer Pr p R Nprev s) 0) (Icc t₁ B.τ) t| ≤ 0 := by
      intro ee
      have hEq : EqOn (fun s ↦ pd ee (Layer.gamLayer Pr p R Nprev s) (d s) -
          pd ee (Layer.gamLayer Pr p R Nprev s) 0)
          (fun _ ↦ (0 : ℝ)) (Icc t₁ B.τ) := fun s hs ↦ by simp only [hd0 s hs, sub_self]
      rw [iteratedDerivWithin_congr hEq ht, iteratedDerivWithin_fun_const_zero, abs_zero]
    have := time_rates_site_grad_disp_ring_s_pot_12_aux_Gcore hab (Layer.gamLayer Pr p R Nprev) d
      (fun s ↦ R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) hNsm hD j'
        ht hnode hdisp0
    refine this.trans (add_le_add hnodeAbs ?_)
    rw [mul_zero]
    exact hDterm0
  have hDISP : ∀ ee : Fin 2,
      |iteratedDerivWithin j' (fun s ↦ pd ee (Layer.gamLayer Pr p R Nprev s) (d s) -
      pd ee (Layer.gamLayer Pr p R Nprev s) 0) (Icc t₁ B.τ) t| ≤
      (1 + Mw) ^ (i + 1) * ((cP + 2) ^ (m0β + 1) * CdS * (1 + Cδ) ^ (4 * i + 17) * Cθ * Kw ^
        (4 * i + 18) * (δ₁ * p.N ^ ((1 : ℝ) + p.β)) *
        (p.thetaPark * p.N) * W j') := by
    intro ee
    have hG1 := hGd (i, j') hab (fun s x ↦ pd ee (Layer.gamLayer Pr p R Nprev s) x) (hFe ee).1 p.N
        p.thetaPark L hN1 hlog1
      hθp0 hL1 hc1 (A := fun t ↦
        (∑ n ∈ Finset.range p.M, ((((Layer.piece Pr p R Nprev (n + 1)).th.L : ℕ) : ℝ) + 1) *
        (2 * (3 * c ^ 6 * ag n t))) * (2 * Λp)) (Λ := 2 * Λp)
        (Rr := Rr) (by positivity) hRr0 (hΓrows ee)
      (Ab0 i) qa (CΛ i) qΛ (hAb00 i) hqa0 (hCΛ0 i) hqΛ0 hA0 hAle hΛle hW hKw hW01 hW0 Cθ'
        hCθ'1 hRrW Cb hCb0
      (fun p' hp' k _ t ht ↦ (hFe ee).2 p' (by rw [hmin] at hp'; exact hp'.trans hj') k t ht _)
      d δ hd hδpos hδ8 hdsup δ₁ hδδ₁ (fun l hl s hs ↦
        hdrow l (by rw [hmin] at hl; exact hl.trans hj') s hs)
      Mw hMw (fun l hl ↦ hδW l (by rw [hmin] at hl; exact hl.trans hj')) t ht
    simp only [hmin] at hG1
    have hCeLe : Ce (i, j') ≤ CeM i := by
      rw [hCeM]
      exact Finset.single_le_sum (f := fun j ↦ Ce (i, j)) (fun j _ ↦ hCe0 _)
          (Finset.mem_range.2 (by omega))
    have hrem0 : 0 ≤ CbS i * Real.log p.N ^ CbS i * L ^ j' * (p.thetaPark * p.N) * p.N ^
        (((j' + (4 * i + 16) + 2 : ℕ)) : ℝ) *
        (1 / 8 : ℝ)⁻¹ ^ (4 * i + 16 + 1) * δ₁ ^ (4 * i + 16 + 1 - j') := by
      have := hCbS0 i; positivity
    have hG2 := hDA i p.N (le_trans (le_trans (le_abs_self _) (by
        rw [hNdS]; exact Finset.single_le_sum (f := fun k ↦ |Nd k|) (fun k _ ↦ abs_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le him)))) hNNd)
      j' hj' δ₁ Cδ Kw Cθ' L (p.thetaPark * p.N) (W j') hδ₁0 hCδ
            (by rw [← hgauge', ← hpβ]; exact hδN) hKw hCθ'1 hL1 (by positivity)
      (hW0 j') hLW
    have hCbS' : (∑ n ∈ Finset.range (5 * i + 20), Cb n) = CbS i := by rw [hCbS]
    rw [hCbS'] at hG1
    rw [← hpβ] at hG2
    have hCd0le : Cd0 i ≤ CdS := by
      rw [hCdS]; exact Finset.single_le_sum (f := Cd0) (fun k _ ↦ hCd0 k)
          (Finset.mem_range.2 (Nat.lt_succ_of_le him))
    have hpowle : (cP + 2) ^ (i + 1) ≤ (cP + 2) ^ (m0β + 1) := pow_le_pow_right₀ hcP21 (by omega)
    have hU0 : 0 ≤ CbS i * Real.log p.N ^ CbS i * L ^ j' * (p.thetaPark * p.N) * p.N ^
        (((j' + (4 * i + 16) + 2 : ℕ)) : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCbS0 i) (Real.rpow_nonneg hlog0 _))
        (pow_nonneg (le_trans zero_le_one hL1) _)) hθpN0) (Real.rpow_nonneg hNpos.le _)
    have h3 := time_rates_site_grad_disp_ring_s_asm_5_aux_dispScale (A := (1 + Cδ) ^ (4 * i + 17))
        (K := Kw ^ (4 * i + 18))
      (D := δ₁ * p.N ^ ((1 : ℝ) + p.β)) (P := p.thetaPark * p.N)
        (W := W j') hCd0le hpowle (pow_nonneg hcP20 _) hCdS0
      (pow_nonneg hCδ1' _) hCθ0 (pow_nonneg hKw0 _)
        (mul_nonneg hδ₁0 (Real.rpow_nonneg hNpos.le _)) hθpN0 (hW0 j')
    have h3' : Cd0 i * (1 + Cδ) ^ (4 * i + 17) * Cθ' * Kw ^ (4 * i + 18) *
        (δ₁ * p.N ^ ((1 : ℝ) + p.β)) *
        (p.thetaPark * p.N) * W j' ≤
        (cP + 2) ^ (m0β + 1) * CdS * (1 + Cδ) ^ (4 * i + 17) * Cθ * Kw ^ (4 * i + 18) *
          (δ₁ * p.N ^ ((1 : ℝ) + p.β)) *
          (p.thetaPark * p.N) * W j' := by
      rw [hCθ']; exact h3
    exact time_rates_site_grad_disp_ring_s_asm_5_aux_dispTail (pow_nonneg hM0 _) hG1 hCeLe hU0
        (pow_nonneg (by norm_num) _)
      (pow_nonneg hδ₁0 _) hG2 h3'
  have hfin := time_rates_site_grad_disp_ring_s_pot_12_aux_Gcore hab (Layer.gamLayer Pr p R Nprev) d
    (fun s ↦ R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) hNsm hD j' ht hnode hDISP
  refine hfin.trans ?_
  have hB :
      2 * ((1 + Mw) ^ (i + 1) * ((cP + 2) ^ (m0β + 1) * CdS * (1 + Cδ) ^ (4 * i + 17) * Cθ *
        Kw ^ (4 * i + 18) *
      (δ₁ * p.N ^ ((1 : ℝ) + p.β)) * (p.thetaPark * p.N) * W j')) ≤
      (1 + Cδ) ^ (4 * i + 17) * (1 + Mw) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
        (δ₁ * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) *
        (p.thetaPark * p.N) * W j' := by
    have hCd' : 2 * (cP + 2) ^ (m0β + 1) * CdS = Cd := by rw [hCd]
    exact time_rates_site_grad_disp_ring_s_asm_5_aux_dispAbs hCd' hCdAbs (pow_nonneg hCδ1' _)
        (pow_nonneg hM0 _)
      hCθ0 (pow_nonneg hKw0 _) hδ₁0 hθpN0 (hW0 j')
  exact add_le_add hnodeAbs hB

/-- Time rates of the site gradient displacement: beyond a threshold, the swirl gradient of the
layer at the displaced site plus `Theta ξ`, and the cross strain, have time rows with a node term of
size `N^(-13β/8) ν growth θ_seed` and a displacement term of size `δ N^(1+9β/8) ν θ_park`. -/
theorem time_rates_site_grad_disp_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (h : Layer.StructuredShearTimeRowsRing g Kop Pr χ₀) (β Cg Cg' : ℝ) (hCg : 0 ≤ Cg)
    (hCg' : 0 ≤ Cg') :
    ∃ Nthr : ℝ,
      ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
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
      Kit.Weight.SubMult Kw W → 1 ≤ Kw → (∀ a, 0 ≤ W a) → 1 ≤ W 0 →
      ∀ (Cδ : ℝ), 0 ≤ Cδ → δ₁ ≤ Cδ * p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge Cg' →
      ∀ (M : ℝ), 1 ≤ M → (∀ a ≤ i + 1, δ₁ * W a ≤ M) →
      ∀ (Cθ : ℝ), 1 ≤ Cθ → (∀ a ≤ i + 1, (L + bbar * B.sigma κ) ^ a ≤ Cθ * W a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) (d s) +
            R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi p.N s))
              (Icc t₁ B.τ) t‖ ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(13 / 8 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) +
          (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
            (δ₁ * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) * (B.nu κ p.N * p.thetaPark) * W j' ∧
        |iteratedDerivWithin j' (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
            ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) (d s))
              (Layer.perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s)))) (Icc t₁ B.τ) t| ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(29 / 8 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) +
          (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ ^ 2 * Kw ^ (4 * i + 19) *
            (δ₁ * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) * (B.nu κ p.N * p.thetaPark) * W j' ∧
        ‖iteratedDerivWithin j' (fun s ↦
            (pd 0 (Layer.gamLayer Pr p R Nprev s) (d s)) • e 0 +
              (pd 1 (Layer.gamLayer Pr p R Nprev s) (d s)) • e 1 +
            R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(13 / 8 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) +
          (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
            (δ₁ * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) * (p.thetaPark * p.N) * W j' := by
  obtain ⟨N1, hV⟩ := time_rates_site_grad_disp_ring_s_asm_4_aux_main g Kop hK Pr χ₀ hχ h β
      Cg Cg' hCg hCg'
  obtain ⟨N2, hG⟩ := time_rates_site_grad_disp_ring_s_pot_12_aux_Gmain g Kop hK Pr χ₀ hχ β
      Cg Cg' hCg hCg'
  refine ⟨max N1 N2, ?_⟩
  intro p hβ hN κ B R K Nprev hS hA i L hbg hi hNL t₁ bbar ht₁ ht₁τ hamp d δ Kw W hd hδ0 hδR hδeng
      hdsup δ₁ hδ₁0 hδδ₁ hdrow hW hKw hW0 hW01 Cδ hCδ hδN M hM hδW Cθ hCθ hdom j' hj' t ht
  have h1 := hV p hβ ((le_max_left _ _).trans hN) R K Nprev hS hA i L hbg hi hNL t₁ bbar ht₁ ht₁τ
      hamp d δ Kw W hd hδ0 hδR hδeng hdsup δ₁ hδ₁0 hδδ₁ hdrow hW hKw hW0 hW01 Cδ hCδ hδN M hM hδW Cθ
      hCθ hdom j' hj' t ht
  have h2 := hG p hβ ((le_max_right _ _).trans hN) R K Nprev hS hA i L hbg hi hNL t₁ bbar ht₁ ht₁τ
      hamp d δ Kw W hd hδ0 hδR hδeng hdsup δ₁ hδ₁0 hδδ₁ hdrow hW hKw hW0 hW01 Cδ hCδ hδN M hM hδW Cθ
      hCθ hdom j' hj' t ht
  exact ⟨h1.1, h1.2, h2⟩

/-- The frequency threshold of `time_rates_site_grad_disp_ring`. -/
def NthrDispRing (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles)
    (Cr Cg : ℝ → ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ) : ℝ :=
  Classical.choose (time_rates_site_grad_disp_ring g Kop hK Pr χ₀ hχ
    (Layer.structuredShearTimeRows_ring g Kop hK Pr χ₀ hχ) β (max (Cr β) 0) (max (Cg β) 0)
      (le_max_right _ _) (le_max_right _ _))

/-- The site gradient displacement rates beyond `NthrDispRing`. -/
theorem nthrDispRing_spec (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (Cr Cg : ℝ → ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ)
    (hCr : 0 ≤ Cr β) (hCg : 0 ≤ Cg β) :
    ∀ (p : Layer.LayerParams), p.β = β → NthrDispRing g Kop hK Pr Cr Cg χ₀ hχ β ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev (Cr β) → Layer.AmpBound p R →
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
      Kit.Weight.SubMult Kw W → 1 ≤ Kw → (∀ a, 0 ≤ W a) → 1 ≤ W 0 →
      ∀ (Cδ : ℝ), 0 ≤ Cδ → δ₁ ≤ Cδ * p.N ^ (-(2 : ℝ) + 4 * p.β) * p.gauge (Cg β) →
      ∀ (M : ℝ), 1 ≤ M → (∀ a ≤ i + 1, δ₁ * W a ≤ M) →
      ∀ (Cθ : ℝ), 1 ≤ Cθ → (∀ a ≤ i + 1, (L + bbar * B.sigma κ) ^ a ≤ Cθ * W a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) (d s) +
            R.Omega p.N (Layer.ramp Pr B Nprev) p.thetaSeed s • Layer.shearCLM (R.xi p.N s))
              (Icc t₁ B.τ) t‖ ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(13 / 8 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) +
          (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
            (δ₁ * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) * (B.nu κ p.N * p.thetaPark) * W j' ∧
        |iteratedDerivWithin j' (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
            ((fderiv ℝ (Layer.vLayer Kop Pr p R Nprev χ₀ s) (d s))
              (Layer.perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s)))) (Icc t₁ B.τ) t| ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(29 / 8 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) +
          (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ ^ 2 * Kw ^ (4 * i + 19) *
            (δ₁ * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) * (B.nu κ p.N * p.thetaPark) * W j' ∧
        ‖iteratedDerivWithin j' (fun s ↦
            (pd 0 (Layer.gamLayer Pr p R Nprev s) (d s)) • e 0 +
              (pd 1 (Layer.gamLayer Pr p R Nprev s) (d s)) • e 1 +
            R.Theta (Layer.ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(13 / 8 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) +
          (1 + Cδ) ^ (4 * i + 17) * (1 + M) ^ (i + 1) * Cθ * Kw ^ (4 * i + 18) *
            (δ₁ * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) * (p.thetaPark * p.N) * W j' := by
  have h0 := time_rates_site_grad_disp_ring g Kop hK Pr χ₀ hχ
      (Layer.structuredShearTimeRows_ring g Kop hK Pr χ₀ hχ) β
    (max (Cr β) 0) (max (Cg β) 0) (le_max_right _ _) (le_max_right _ _)
  have key := Classical.choose_spec h0
  intro p hβ hN κ B R K Nprev hS hA i L hbg hi hNL t₁ bbar ht₁ ht₁τ hamp d δ Kw W hd hδ0 hδR hδeng
      hdsup δ₁ hδ₁0 hδδ₁ hdrow hW hKw hW0 hW01 Cδ hCδ hδN M hM hδW Cθ hCθ hdom j' hj' t ht
  have hmr : max (Cr β) 0 = Cr β := max_eq_left hCr
  have hmg : max (Cg β) 0 = Cg β := max_eq_left hCg
  exact key p hβ hN R K Nprev (by rw [hmr]; exact hS) hA i L hbg hi hNL t₁ bbar ht₁ ht₁τ hamp d δ Kw
      W hd hδ0 hδR hδeng hdsup
    δ₁ hδ₁0 hδδ₁ hdrow hW hKw hW0 hW01 Cδ hCδ (by rw [hmg]; exact hδN) M hM hδW Cθ hCθ
      hdom j' hj' t ht

/-- The ball of radius `2 * R₀` about the origin lies in `halfPlane (3 * r₀ / 4)`. -/
theorem ball_two_mul_R₀_subset_halfPlane : Metric.ball (0 : R2) (2 * g.R₀) ⊆
    Ring3D.halfPlane (3 * g.r₀ / 4) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
  have h3 := g.R₀_le; have h4 := g.r₀_pos
  change -(3 * g.r₀ / 4) < x 1
  have := neg_abs_le (x 1); linarith

/-- The junk ratios are bounded by one constant `J ≥ 1`. -/
theorem fanBridge_E_rows_s_unq_4_aux_junkBound (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n : ℕ) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ m, 0 ≤ JunkRatioR Cr K hK χ₀ hχ T n m ∧
    JunkRatioR Cr K hK χ₀ hχ T n m ≤ J := by
  obtain ⟨m₂, hm₂⟩ := junkRatio_eventually_ring NStar Cr Cg K hK χ₀ hχ η hNregR T hT n
  have h0 := junkRatio_nonneg_ring NStar Cr Cg K hK χ₀ hχ η T hT n
  refine ⟨max 1 (∑ m ∈ Finset.range m₂, JunkRatioR Cr K hK χ₀ hχ T n m),
      le_max_left _ _, fun m ↦ ⟨h0 m, ?_⟩⟩
  rcases lt_or_ge m m₂ with hm | hm
  · exact (Finset.single_le_sum (fun m' _ ↦ h0 m') (Finset.mem_range.2 hm)).trans (le_max_right _ _)
  · exact (hm₂ m hm).trans (le_max_left _ _)

/-- The envelope factor is at least 1. -/
theorem fanBridge_E_rows_s_unq_4_aux_envU_one (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (n m : ℕ)
    (hNe : Real.exp 1 ≤ T.pl.N m) (hN1 : 1 ≤ T.pl.N (m - 1))
    (hE : 0 ≤ SolutionConstruction.EregS7 Pr Cg n (T.pl.P m).β) :
    1 ≤ envU Cg T n m := by
  unfold envU
  have hKreg1 : 1 ≤ Layer.Kreg n (T.pl.P m).β := by
    unfold Layer.Kreg
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (Layer.kmaxβ (T.pl.P m).β : ℝ) := Nat.cast_nonneg _
    exact one_le_pow₀ (by linarith)
  have hNpos : 0 < T.pl.N m := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hlog : 1 ≤ Real.log (T.pl.N m) := by rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  have h2 : 1 ≤ Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg n (T.pl.P m).β :=
    Real.one_le_rpow hlog hE
  have h3 : (1 : ℝ) ≤ T.pl.N (m - 1) ^ 3 := one_le_pow₀ hN1
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hKreg1 h2) h3

/-- The base slow rate is at least 1. -/
theorem fanBridge_E_rows_s_unq_4_aux_varpi0 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    1 ≤ T.pl.varpiS 0 :=
  siteRows_of_nodeRows_ring_s_cyl_1_aux_varpi0 T hT.base

/-- The frequencies are monotone. -/
theorem fanBridge_E_rows_s_unq_4_aux_Nmono (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) :
    ∀ i l, i ≤ l → T.pl.N i ≤ T.pl.N l := by
  have hstep : ∀ m, T.pl.N m ≤ T.pl.N (m + 1) := by
    intro m
    obtain ⟨hNe, -, -, -, hprev, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hprev
    have hN1 : 1 ≤ T.pl.N (m + 1) := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    refine hprev.trans ?_
    calc T.pl.N (m + 1) ^ ((T.pl.P (m + 1)).β / 4) ≤ T.pl.N (m + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T.pl.P (m + 1)).β_le])
      _ = T.pl.N (m + 1) := Real.rpow_one _
  intro i l hil
  exact (monotone_nat_of_le_succ hstep) hil

end SolutionConstruction
end Ring
end EulerBlowup
