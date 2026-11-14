/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.LayerSup
import BoussinesqBlowup.Layer.Propagator
import BoussinesqBlowup.Layer.Stage.StageProposition.Force

public import BoussinesqBlowup.Layer.TimeRates.Pieces.Fields
import BoussinesqBlowup.Layer.TimeRates.NodesB.PieceRows
import CAS.CEGA

/-!
# Time rows of the nonlocal shear and of the site gradient

Holds the steps of the bound on the time derivatives of the nonlocal part of the shear decomposition
(the lemmas `shearDecomp_nonlocal_rows_aux_*`) and proves the crude and the sharp time rates of the
site gradient (`time_rates_site_crude`, `time_rates_site_grad`) with their thresholds `NthrCrude`
and `NthrRates`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- A power of a logarithm is beaten by every power of `N`: for `δ > 0` there is `C ≥ 1` with
`(log N) ^ e ≤ C N ^ δ` for all `N ≥ e`. -/
theorem shearDecomp_nonlocal_rows_aux_logpow (e δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℝ, Real.exp 1 ≤ N → Real.log N ^ e ≤ C * N ^ δ := by
  set E : ℕ := ⌈max e 0⌉₊
  have hE0 : (0 : ℝ) ≤ (E : ℝ) / δ := by positivity
  refine ⟨((E : ℝ) / δ + 1) ^ E, one_le_pow₀ (by linarith), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN
  have hN0 : 0 < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by rw [Real.le_log_iff_exp_le hN0]; exact hN
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hNδ : 1 ≤ N ^ δ := Real.one_le_rpow hN1 hδ.le
  have h1 : Real.log N ^ e ≤ Real.log N ^ (E : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hlog1 ?_
    exact (le_max_left e 0).trans (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h1
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos E with hE0 | hEpos
  · rw [hE0, pow_zero, pow_zero, one_mul]; exact hNδ
  · have hEr : (0 : ℝ) < E := by exact_mod_cast hEpos
    have hε : 0 < δ / E := div_pos hδ hEr
    have hlog := Real.log_le_rpow_div hN0.le hε
    have h2 : Real.log N ≤ ((E : ℝ) / δ + 1) * N ^ (δ / E) := by
      have heq : N ^ (δ / ↑E) / (δ / ↑E) = (E / δ) * N ^ (δ / E) := by field_simp
      have hle : (E : ℝ) / δ * N ^ (δ / E) ≤ ((E : ℝ) / δ + 1) * N ^ (δ / E) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN0.le _)
      calc Real.log N ≤ N ^ (δ / ↑E) / (δ / ↑E) := hlog
        _ = (E / δ) * N ^ (δ / E) := heq
        _ ≤ _ := hle
    calc Real.log N ^ E ≤ (((E : ℝ) / δ + 1) * N ^ (δ / E)) ^ E := pow_le_pow_left₀ hlog0 h2 E
      _ = ((E : ℝ) / δ + 1) ^ E * (N ^ (δ / E)) ^ E := mul_pow _ _ _
      _ = ((E : ℝ) / δ + 1) ^ E * N ^ δ := by
          rw [← Real.rpow_natCast (N ^ (δ / E)) E, ← Real.rpow_mul hN0.le]
          congr 2; field_simp

/-- Phase time rows of order `jm` with rate `Θ` give phase time rows of every lower order with every
larger rate. -/
theorem shearDecomp_nonlocal_rows_aux_ptrmono {J : Set ℝ} {X : ℝ → R2 → ℝ}
    {r Ξ₀ μ Θ Θ' : ℝ} {jm jm' : ℕ}
    (h : PhaseTimeRows J X r jm Ξ₀ μ Θ) (hj : jm' ≤ jm) (hΘ : Θ ≤ Θ') :
      PhaseTimeRows J X r jm' Ξ₀ μ Θ' := by
  obtain ⟨hs, hΞ, hμ, hΘ1, hrows⟩ := h
  refine ⟨hs, hΞ, hμ, hΘ1.trans hΘ, fun n hn1 hn t ht w y hy ↦
      (hrows n hn1 (hn.trans hj) t ht w y hy).trans ?_⟩
  have h0 : 0 ≤ Ξ₀ * μ ^ (w.length - 1) := by positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hΘ n) h0

/-- Envelope time rows of order `jm` with sizes `G` give envelope time rows of every lower order
with larger sizes `G'`. -/
theorem shearDecomp_nonlocal_rows_aux_etrmono {J : Set ℝ} {g : ℝ → R2 → ℝ} {ℓ' lam Nl : ℝ}
    {G G' : ℕ → ℝ → ℝ} {jm jm' imax : ℕ}
    (h : EnvTimeRows J g ℓ' G lam Nl jm imax) (hj : jm' ≤ jm)
    (hG : ∀ n ≤ jm', ∀ t ∈ J, G n t ≤ G' n t) :
    EnvTimeRows J g ℓ' G' lam Nl jm' imax := by
  obtain ⟨hs, hE⟩ := h
  refine ⟨hs, fun n hn t ht ↦ ?_⟩
  have hh := hE n (hn.trans hj) t ht
  have hlam : 0 ≤ lam := zero_le_one.trans hh.one_le_lam
  exact { smooth := hh.smooth, supp := hh.supp, G0_nonneg := hh.G0_nonneg.trans (hG n hn t ht),
           one_le_lam := hh.one_le_lam,
          lam_le := hh.lam_le, lam_ell := hh.lam_ell,
          bound := fun i hi ↦ (hh.bound i hi).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (hG n hn t ht) (pow_nonneg hlam _))) }

/-- If `G k s ≤ Gc ρ ^ k` for `k ≤ m`, then `phaseConv G R m s ≤ Gc (m + 1) (ρ + R) ^ m`. -/
theorem shearDecomp_nonlocal_rows_aux_convle (G : ℕ → ℝ → ℝ) (Gc ρ R : ℝ) (m : ℕ) (s : ℝ)
    (hGc : 0 ≤ Gc) (hρ : 0 ≤ ρ)
    (hR : 0 ≤ R) (h : ∀ k ≤ m, G k s ≤ Gc * ρ ^ k) : phaseConv G R m s ≤
      Gc * ((m : ℝ) + 1) * (ρ + R) ^ m := by
  unfold phaseConv
  have hterm : ∀ k ∈ Finset.range (m + 1), G k s * R ^ (m - k) ≤ Gc * (ρ + R) ^ m := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc G k s * R ^ (m - k) ≤ Gc * ρ ^ k * R ^ (m - k) := mul_le_mul_of_nonneg_right (h k hkm)
          (pow_nonneg hR _)
      _ ≤ Gc * (ρ + R) ^ k * (ρ + R) ^ (m - k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ (by linarith) k) hGc)
            (pow_le_pow_left₀ hR (by linarith) _) (pow_nonneg hR _) (by positivity)
      _ = Gc * (ρ + R) ^ m := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkm]
  calc ∑ k ∈ Finset.range (m + 1), G k s * R ^ (m - k) ≤ ∑ _ ∈ Finset.range (m + 1),
        Gc * (ρ + R) ^ m :=
        Finset.sum_le_sum hterm
    _ = Gc * ((m : ℝ) + 1) * (ρ + R) ^ m := by rw [Finset.sum_const, Finset.card_range]; simp; ring

/-- If `a ≤ C (b + ε)` for every `ε > 0` and `C ≥ 0`, then `a ≤ C b`. -/
theorem shearDecomp_nonlocal_rows_aux_eps (a b C : ℝ) (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ C * (b + ε)) : a ≤ C * b := by
  by_contra hlt
  push Not at hlt
  rcases hC.eq_or_lt with hC0 | hCpos
  · have := h 1 one_pos; rw [← hC0] at this hlt; simp at this hlt; linarith
  · have hε : 0 < (a - C * b) / (2 * C) := div_pos (by linarith) (by linarith)
    have := h _ hε
    have heq : C * (b + (a - C * b) / (2 * C)) = C * b + (a - C * b) / 2 := by field_simp
    rw [heq] at this
    linarith

/-- A phase family vanishing at the origin at all times has small time derivatives near it: if the
gradient of its `n`-th time derivative is at most `Kb` on the ball of radius `r`, the `n`-th time
derivative itself is at most `2 Kb r` there. -/
theorem shearDecomp_nonlocal_rows_aux_node {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (hXs : EnvSmooth (Icc a b) X)
    (hX0 : ∀ s ∈ Icc a b, X s 0 = 0) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (r Kb : ℝ)
    (hr : 0 < r) (hKb : 0 ≤ Kb)
    (hrow : ∀ i : Fin 2, ∀ y ∈ Metric.ball (0 : R2) r,
      |iteratedPartialDeriv [i] (fun x ↦
          iteratedDerivWithin n (fun s ↦ X s x) (Icc a b) t) y| ≤ Kb) :
    ∀ y ∈ Metric.ball (0 : R2) r, |iteratedDerivWithin n (fun s ↦ X s y) (Icc a b) t| ≤
          2 * Kb * r := by
  intro y hy
  set h : R2 → ℝ := fun x ↦ iteratedDerivWithin n (fun s ↦ X s x) (Icc a b) t
  have hhs : ContDiff ℝ ∞ h :=
    timeRows_recip_aux_slice hab _ (phaseLeibniz_rows_aux_dtn hab n X hXs) t ht
  have hhd : ∀ x ∈ Metric.ball (0 : R2) r, DifferentiableAt ℝ h x :=
    fun x _ ↦ (hhs.differentiable (by simp)) x
  have h0 : h 0 = 0 := by
    change iteratedDerivWithin n (fun s ↦ X s 0) (Icc a b) t = 0
    rw [iteratedDerivWithin_congr (f := fun s ↦ X s 0)
        (g := fun _ ↦ (0 : ℝ)) (fun s hs ↦ hX0 s hs) ht]
    simp
  have hbd : ∀ x ∈ Metric.ball (0 : R2) r, ‖fderiv ℝ h x‖ ≤ 2 * Kb := by
    intro x hx
    rw [fderiv_eq_innerSL_gradV, innerSL_apply_norm]
    unfold gradV
    have h0' : |pd 0 h x| ≤ Kb := hrow 0 x hx
    have h1' : |pd 1 h x| ≤ Kb := hrow 1 x hx
    calc ‖pd 0 h x • (e 0 : R2) + pd 1 h x • e 1‖ ≤ ‖pd 0 h x • (e 0 : R2)‖ +
          ‖pd 1 h x • (e 1 : R2)‖ := norm_add_le _ _
      _ = |pd 0 h x| + |pd 1 h x| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; simp [e]
      _ ≤ 2 * Kb := by linarith
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := h) hhd hbd (convex_ball (0 : R2) r)
    (Metric.mem_ball_self hr) hy
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
  have hyr : ‖y‖ ≤ r := (mem_ball_zero_iff.mp hy).le
  calc |h y| ≤ 2 * Kb * ‖y‖ := hmv
    _ ≤ 2 * Kb * r := mul_le_mul_of_nonneg_left hyr (by positivity)

/-- The sharp time rate of the site gradient. Above a threshold, with `PotentialTheoryR2`,
background time data of order `i ≤ m0` with rate `L`, a time `t₁ ≥ tIn + 1/Nprev` after the ramp and
time rows `bbar L ^ a` of the amplitude generator on `[t₁, τ]`, the `j'`-th time derivative of
`siteGrad θ_layer + Θ ξ` on `[t₁, τ]` is at most
`Cs j' (log N) ^ Cs j' (L + bbar σ) ^ j' N ^ (-(7/4) β) growth(t) θ_seed |ξ|` for `j' ≤ i + 1`. It
is `timeRows_siteGrad_corr` with the constant in the form `Cs (log N) ^ Cs`. -/
theorem time_rates_site_grad (Pr : Profiles) :
    ∀ (β Cg : ℝ), ∃ Cs : ℕ → ℝ, (∀ n, 0 ≤ Cs n) ∧ ∃ Nthr : ℝ,
      ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L → i ≤ p.m0 →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ siteGrad (thetaLayer Pr p R Nprev s) +
            R.Theta (ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
          Cs j' * Real.log p.N ^ Cs j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
  intro β Cg
  obtain ⟨c, hc1, Nthr, -, hrow⟩ := timeRows_siteGrad_corr Pr β Cg
  refine ⟨fun n ↦ rowG c n, fun n ↦ by unfold rowG; positivity, Nthr, ?_⟩
  intro p hβ hN κ B R K Nprev hG hS hA _ i L hbg _ t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  beta_reduce
  have h := hrow p hβ hN R K Nprev hG hS hA i L hbg t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  refine h.trans ?_
  obtain ⟨_, hlog, -, -⟩ := gauge_basic_bounds p hG
  have hG1 : 1 ≤ Real.log p.N ^ rowG c j' := Real.one_le_rpow hlog (by unfold rowG; positivity)
  have hP : 0 ≤ rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
      (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := (norm_nonneg _).trans h
  calc rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) * (R.growth t *
      p.thetaSeed * ‖R.xi p.N t‖)
      ≤ rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
        (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) *
          Real.log p.N ^ rowG c j' := le_mul_of_one_le_right hP hG1
    _ = rowG c j' * Real.log p.N ^ rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^
        (-(7 / 4 * p.β)) *
          (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by ring

/-- `a (C lg ^ C x) ≤ C' lg ^ C' x` when `0 ≤ C ≤ C'`, `a C ≤ C'`, `lg ≥ 1` and `x ≥ 0`. It absorbs
a numerical factor into a constant of the form `C (log N) ^ C`. -/
theorem time_rates_site_crude_aux_mono {a C C' lg x : ℝ} (hC : 0 ≤ C) (hCC' : C ≤ C')
    (haC : a * C ≤ C') (hlg : 1 ≤ lg) (hx : 0 ≤ x) : a * (C * lg ^ C * x) ≤ C' * lg ^ C' * x := by
  have hlg0 : 0 ≤ lg := zero_le_one.trans hlg
  have h1 : lg ^ C ≤ lg ^ C' := Real.rpow_le_rpow_of_exponent_le hlg hCC'
  calc a * (C * lg ^ C * x) = (a * C) * lg ^ C * x := by ring
    _ ≤ C' * lg ^ C' * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul haC h1 (Real.rpow_nonneg hlg0 _) (hC.trans hCC')) hx

/-- Time derivatives commute with the site gradient: for a jointly smooth family, the `n`-th time
derivative of `siteGrad (θ s)` is the site gradient of the `n`-th time derivative of `θ`. -/
theorem time_rates_site_crude_aux_siteGrad {a b : ℝ} (hab : a < b) (θ : ℝ → R2 → ℝ)
    (hθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θ z.1 z.2) (Icc a b ×ˢ univ)) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    iteratedDerivWithin n (fun s ↦ siteGrad (θ s)) (Icc a b) t =
      siteGrad (fun y ↦ iteratedDerivWithin n (fun s ↦ θ s y) (Icc a b) t) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hsl : ∀ i : Fin 2, ContDiffWithinAt ℝ n (fun s ↦ pd i (θ s) 0) (Icc a b) t := fun i ↦
    ((timeRows_mul_fun_aux_tslice hab (fun s y ↦ iteratedPartialDeriv [i] (θ s) y)
      (Kit.iterPartial_slice_contDiffOn θ a b hθ [i]).1 0) t ht).of_le (by exact_mod_cast le_top)
  have hc : ∀ i : Fin 2, iteratedDerivWithin n (fun s ↦ pd i (θ s) 0) (Icc a b) t =
      pd i (fun y ↦ iteratedDerivWithin n (fun s ↦ θ s y) (Icc a b) t) 0 := fun i ↦
    timeRows_Xt_aux_comm hab [i] θ hθ n t ht 0
  have hs0 : ContDiffWithinAt ℝ n (fun s ↦ pd 0 (θ s) 0 • (e 0 : R2)) (Icc a b) t :=
    (hsl 0).smul contDiffWithinAt_const
  have hs1 : ContDiffWithinAt ℝ n (fun s ↦ pd 1 (θ s) 0 • (e 1 : R2)) (Icc a b) t :=
    (hsl 1).smul contDiffWithinAt_const
  unfold siteGrad
  rw [iteratedDerivWithin_fun_add ht hU hs0 hs1,
    iteratedDerivWithin_smul_const ht hU (hsl 0),
      iteratedDerivWithin_smul_const ht hU (hsl 1), hc 0, hc 1]

/-- The entries of the derivative of a vector field at the origin are partial derivatives of its
components: `∂_c v_m (0) = (Dv(0) e_c)_m`. -/
theorem time_rates_site_crude_aux_entry {v : R2 → R2} (hv : DifferentiableAt ℝ v 0) (c m : Fin 2) :
    ∂[c] (fun y ↦ v y m) 0 = (fderiv ℝ v 0 (e c)) m :=
  (partialDeriv_apply c m hv).symm

/-- Two linear maps of the plane with the same entries `(S e_c)_m = (T e_c)_m` are equal. -/
private theorem time_rates_site_crude_aux_clmext {S T : R2 →L[ℝ] R2}
    (h : ∀ c m : Fin 2, (S (e c)) m = (T (e c)) m) :
    S = T := by
  have hc : ∀ c : Fin 2, S (e c) = T (e c) := fun c ↦ PiLp.ext fun m ↦ h c m
  apply ContinuousLinearMap.ext
  intro w
  rw [eq_smul_e_add_smul_e w, map_add, map_smul, map_smul, map_add, map_smul,
      map_smul, hc 0, hc 1]

/-- The crude time rates at the site. Above a threshold, with `PotentialTheoryR2` and background
time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j + 1` and every time of the stage, the
`j'`-th time derivative of the site gradient of `θ_layer` is at most
`Ccr j' (log N) ^ Ccr j' L ^ j' θ_park N ^ (j' + 1)`, and that of the velocity gradient
`∇u_layer(0)` obeys the same bound times `ν`. These come from the field bounds of
`time_rates_fields` with one space derivative. -/
theorem time_rates_site_crude (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∃ Ccr : ℕ → ℝ, (∀ n, 0 ≤ Ccr n) ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ siteGrad (thetaLayer Pr p R Nprev s)) (Icc B.tIn B.τ) t‖ ≤
          Ccr j' * Real.log p.N ^ Ccr j' * L ^ j' * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ) ∧
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0) (Icc B.tIn B.τ) t‖ ≤
          Ccr j' * Real.log p.N ^ Ccr j' * L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^
            ((j' + 1 : ℕ) : ℝ) := by
  obtain ⟨N1, Cf, hCf, hF⟩ := time_rates_fields Pr β Cg
  obtain ⟨N2, hcut⟩ := layer_cut_smooth Pr β Cg
  obtain ⟨N3, hdec⟩ := uLayer_decay_smooth_aux Pr β Cg
  obtain ⟨N4, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : R2)).1 Pr.hχc.compact.isCompact.isBounded
  have hρ2 : 0 < |r| + 2 := by positivity
  refine ⟨max (max N1 N2) (max (max N3 N4) (Real.exp 1)), fun n ↦ 16 * (|r| + 3) * Cf (n + 1),
    fun n ↦ by have := hCf (n + 1); positivity, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA hP j L hBg hNL j' hj' t ht
  dsimp only
  have hN1 : N1 ≤ p.N := (le_max_left N1 N2).trans ((le_max_left _ _).trans hpN)
  have hN2 : N2 ≤ p.N := (le_max_right N1 N2).trans ((le_max_left _ _).trans hpN)
  have hN34 : max N3 N4 ≤ p.N := (le_max_left _ (Real.exp 1)).trans ((le_max_right _ _).trans hpN)
  have hN3 : N3 ≤ p.N := (le_max_left N3 N4).trans hN34
  have hN4 : N4 ≤ p.N := (le_max_right N3 N4).trans hN34
  have he : Real.exp 1 ≤ p.N := (le_max_right (max N3 N4) _).trans ((le_max_right _ _).trans hpN)
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := by
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hL1 : 1 ≤ L := K.P_one.trans hBg.P_le
  have hν : 0 ≤ B.nu κ p.N := (piece_size_om_aux_nu p B K Nprev Cg hG).1
  have hΘp : 0 ≤ p.thetaPark := by unfold LayerParams.thetaPark; exact Real.rpow_nonneg hNpos.le _
  have hCf1 := hCf (j' + 1)
  have hr3 : (1 : ℝ) ≤ 16 * (|r| + 3) := by linarith [abs_nonneg r]
  have hCC' : Cf (j' + 1) ≤ 16 * (|r| + 3) * Cf (j' + 1) := le_mul_of_one_le_left hCf1 hr3
  obtain ⟨hθ1, hω1⟩ := hF p hpβ hN1 R K Nprev hG hH hA j L hBg hNL j' hj' 1 t ht
  obtain ⟨hθcut, hωcut, -⟩ := hcut p hpβ hN2 R K Nprev hG hH
  have hsub : Icc B.tIn B.τ ×ˢ (univ : Set R2) ⊆ Iic B.τ ×ˢ univ :=
    Set.prod_mono Icc_subset_Iic_self subset_rfl
  have hθs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ thetaLayer Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) :=
    (hθcut.mono hsub).congr fun z hz ↦ (ite_eq_left hz.1.1).symm
  have hωs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaLayer Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) :=
    (hωcut.mono hsub).congr fun z hz ↦ (ite_eq_left hz.1.1).symm
  constructor
  · have hA0 : 0 ≤ Cf (j' + 1) * Real.log p.N ^ Cf (j' + 1) * L ^ j' * p.thetaPark * p.N ^
        ((j' + 1 : ℕ) : ℝ) := by
      positivity
    rw [time_rates_site_crude_aux_siteGrad hab _ hθs j' ht]
    refine (norm_siteGrad_le _).trans ?_
    have hi : ∀ i : Fin 2,
        |pd i (fun y ↦ iteratedDerivWithin j' (fun s ↦
            thetaLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t) 0| ≤
          Cf (j' + 1) * Real.log p.N ^ Cf (j' + 1) * L ^ j' * p.thetaPark * p.N ^
            ((j' + 1 : ℕ) : ℝ) :=
      fun i ↦ Analysis.abs_iterPartial_le_of_cnorm_le hA0 hθ1 [i] (by simp) 0
    refine (add_le_add (hi 0) (hi 1)).trans ?_
    have hx : 0 ≤ L ^ j' * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ) := by positivity
    have h := time_rates_site_crude_aux_mono (a := 2) hCf1 hCC'
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg r]) hCf1) hlog1 hx
    calc _ = 2 * (Cf (j' + 1) * Real.log p.N ^ Cf (j' + 1) *
          (L ^ j' * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ))) := by
          linarith
      _ ≤ 16 * (|r| + 3) * Cf (j' + 1) * Real.log p.N ^ (16 * (|r| + 3) * Cf (j' + 1)) *
            (L ^ j' * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ)) := h
      _ = _ := by ring
  · have hA0 : 0 ≤ Cf (j' + 1) * Real.log p.N ^ Cf (j' + 1) * L ^ j' * B.nu κ p.N * p.thetaPark *
        p.N ^ ((j' + 1 : ℕ) : ℝ) := by positivity
    have hωsupp : ∀ s ∈ Icc B.tIn B.τ, tsupport (omegaLayer Pr p R Nprev s) ⊆
        Metric.ball (0 : R2) (|r| + 2) := by
      intro s hs
      obtain ⟨-, -, hzero⟩ := hdec p hpβ hN3 R K Nprev hG hH s hs
      have hℓ1 : p.gammaStar * p.ell ≤ 1 :=
        (hph p hpβ hN4 R K Nprev hG hH s hs).ℓ'_le.trans (min_le_left _ _)
      refine (tsupport_subset_of_eq_zero_off
          (Metric.isClosed_closedBall.union (isClosed_tsupport _)) hzero).trans ?_
      exact Set.union_subset (Metric.closedBall_subset_ball (by linarith [abs_nonneg r]))
        (hr.trans (Metric.ball_subset_ball (by linarith [le_abs_self r])))
    have hωsupp' : ∀ s ∈ Icc B.tIn B.τ, tsupport (omegaLayer Pr p R Nprev s) ⊆
        Metric.closedBall (0 : R2) (|r| + 2) :=
      fun s hs ↦ (hωsupp s hs).trans Metric.ball_subset_closedBall
    obtain ⟨hKs, hKcomm⟩ :=
      biotSavart_iteratedDerivWithin_comm hab (omegaLayer Pr p R Nprev) hωs (|r| + 2) hωsupp' j'
    have hΩs : ContDiff ℝ ∞ (fun y ↦
        iteratedDerivWithin j' (fun s ↦ omegaLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t) :=
      timeRows_mul_fun_aux_xsmooth hab _ hωs j' t ht
    have hΩsupp : tsupport (fun y ↦
        iteratedDerivWithin j' (fun s ↦ omegaLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t) ⊆
        Metric.ball (0 : R2) (|r| + 3) :=
      (timeRows_structure_aux_tsupp _ hωsupp j' ht).trans
        (Metric.closedBall_subset_ball (by linarith))
    have hΩc : HasCompactSupport
        (fun y ↦ iteratedDerivWithin j' (fun s ↦ omegaLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t) :=
      (isCompact_closedBall (0 : R2) (|r| + 3)).of_isClosed_subset (isClosed_tsupport _)
        (hΩsupp.trans Metric.ball_subset_closedBall)
    have hnode := biotSavart_fderiv_node_le _ hΩs (|r| + 3) (by positivity) hΩsupp _ hA0 hω1 0
    have hUv : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ uLayer Pr p R Nprev z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) :=
      contDiffOn_euclidean.2 fun i ↦ hKs i
    have hsl := Kit.fderiv_slice_contDiffOn (fun s y ↦ uLayer Pr p R Nprev s y) B.tIn B.τ hUv
    have hDt : ContDiffWithinAt ℝ j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0)
        (Icc B.tIn B.τ) t :=
      ((hsl.2.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun s hs ↦ ⟨hs, mem_univ _⟩)) t ht).of_le
        (by exact_mod_cast le_top)
    have hΛ : ∀ c m : Fin 2,
        (iteratedDerivWithin j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0)
          (Icc B.tIn B.τ) t (e c)) m =
        (fderiv ℝ (biotSavart
          (fun y ↦ iteratedDerivWithin j' (fun s ↦ omegaLayer Pr p R Nprev s y) (Icc B.tIn B.τ) t))
            0 (e c)) m := by
      intro c m
      have h1 : iteratedDerivWithin j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 (e c))
          (Icc B.tIn B.τ) t =
          iteratedDerivWithin j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0)
            (Icc B.tIn B.τ) t (e c) := by
        have h := timeRows_Xt_aux_clm (ContinuousLinearMap.apply ℝ R2 (e c)) hDt hU ht
        simpa only [ContinuousLinearMap.apply_apply] using h
      have hDc : ContDiffWithinAt ℝ j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 (e c))
          (Icc B.tIn B.τ) t :=
        hDt.clm_apply contDiffWithinAt_const
      have h2 : iteratedDerivWithin j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 (e c) m)
          (Icc B.tIn B.τ) t =
          iteratedDerivWithin j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 (e c))
            (Icc B.tIn B.τ) t m :=
        timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m) hDc hU ht
      rw [← h1, ← h2]
      have h3 : EqOn (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 (e c) m)
          (fun s ↦ iteratedPartialDeriv [c] (fun y ↦ biotSavart (omegaLayer Pr p R Nprev s) y m) 0)
            (Icc B.tIn B.τ) :=
        fun s hs ↦ (time_rates_site_crude_aux_entry ((hsl.1 s hs 0).differentiableAt) c m).symm
      rw [iteratedDerivWithin_congr h3 ht,
        timeRows_Xt_aux_comm hab [c] (fun s y ↦ biotSavart (omegaLayer Pr p R Nprev s) y m)
          (hKs m) j' t ht 0]
      have h4 :
          (fun y ↦ iteratedDerivWithin j' (fun s ↦
            biotSavart (omegaLayer Pr p R Nprev s) y m) (Icc B.tIn B.τ) t) =
          fun y ↦ biotSavart
            (fun y' ↦ iteratedDerivWithin j' (fun s ↦
              omegaLayer Pr p R Nprev s y') (Icc B.tIn B.τ) t) y m :=
        funext fun y ↦ hKcomm t ht y m
      rw [h4]
      exact time_rates_site_crude_aux_entry
        (((biotSavart_contDiff hP _ hΩs hΩc).differentiable (by simp)).differentiableAt) c m
    rw [time_rates_site_crude_aux_clmext hΛ]
    refine hnode.trans ?_
    have hx : 0 ≤ L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ) := by positivity
    have h := time_rates_site_crude_aux_mono (a := 16 * (|r| + 3)) hCf1 hCC' le_rfl hlog1 hx
    calc _ = 16 * (|r| + 3) * (Cf (j' + 1) * Real.log p.N ^ Cf (j' + 1) *
            (L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ))) := by ring
      _ ≤ 16 * (|r| + 3) * Cf (j' + 1) * Real.log p.N ^ (16 * (|r| + 3) * Cf (j' + 1)) *
            (L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ)) := h
      _ = _ := by ring

/-- The frequency threshold of `time_rates_site_crude`. -/
def NthrCrude (Pr : Profiles) (β Cg : ℝ) : ℝ := Classical.choose (time_rates_site_crude Pr β Cg)

/-- The frequency threshold above which the time rows of the wave vector (`timeRows_xi`) and of the
amplitude generator (`timeRows_ampGen`) hold. -/
def NthrKin (β Cg : ℝ) : ℝ :=
  max (Classical.choose (Classical.choose_spec (timeRows_xi β Cg)).2)
    (Classical.choose (Classical.choose_spec (timeRows_ampGen β Cg)).2.2)

/-- The frequency threshold of the time rates of a layer: the maximum of the thresholds of
`time_rates_fields`, `time_rates_site_grad`, `NthrCrude` and `NthrKin`, of `e`, and of the
thresholds above which `N ^ (β/8)` absorbs the polylogarithmic constants of `time_rates_site_grad`
for the orders up to `m0 + 1`. -/
@[expose] def NthrRates (Pr : Profiles) (β Cg : ℝ) : ℝ :=
  max (max (max (max (Classical.choose (time_rates_fields Pr β Cg))
      (Classical.choose (Classical.choose_spec (time_rates_site_grad Pr β Cg)).2))
      (max (NthrCrude Pr β Cg) (Real.exp 1)))
      (∑ n ∈ Finset.range (Nat.floor (1 / (8 * β)) - 10 + 2),
        |if hβ : 0 < β then Classical.choose (polylog_absorb
            (Classical.choose (time_rates_site_grad Pr β Cg) n)
          (Classical.choose (time_rates_site_grad Pr β Cg) n) (β / 8) (div_pos hβ (by norm_num)))
          else 0|))
    (NthrKin β Cg)

/-- The time rates of a layer above `NthrRates`. With background time data of order `j` with rate
`L ≥ Nprev`, the `C^k` norm of the `j'`-th time derivative of `θ_layer` is at most
`Cf (j' + k) (log N) ^ Cf (j' + k) L ^ j' θ_park N ^ (j' + k)` for `j' ≤ j`, and that of `ω_layer`
carries an extra factor `ν`.

With `PotentialTheoryR2` and `j ≤ m0`, after the ramp and with time rows `bbar L ^ a` of the
amplitude generator, the `j'`-th time derivative of `siteGrad θ_layer + Θ ξ` is at most
`(L + bbar σ) ^ j' N ^ (-(13/8) β) growth(t) θ_seed |ξ|` for `j' ≤ j + 1`, with no constant left. -/
theorem nthrRates_spec (Pr : Profiles) (β Cg : ℝ) :
    ∃ Cf : ℕ → ℝ, (∀ n, 0 ≤ Cf n) ∧ ∀ (p : LayerParams), p.β = β → NthrRates Pr β Cg ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L →
        (∀ j' ≤ j, ∀ k : ℕ, ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
            thetaLayer Pr p R Nprev s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (Cf (j' + k) * Real.log p.N ^ Cf (j' + k) * L ^ j' * p.thetaPark *
              p.N ^ ((j' + k : ℕ) : ℝ)) ∧
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
            omegaLayer Pr p R Nprev s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (Cf (j' + k) * Real.log p.N ^ Cf (j' + k) * L ^ j' *
              B.nu κ p.N * p.thetaPark *
              p.N ^ ((j' + k : ℕ) : ℝ))) ∧
        (PotentialTheoryR2 → j ≤ p.m0 → ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
          (∀ a ≤ j, ∀ s ∈ Icc t₁ B.τ,
            ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ)
              s‖ ≤ bbar * L ^ a) →
          ∀ j' ≤ j + 1, ∀ t ∈ Icc t₁ B.τ,
            ‖iteratedDerivWithin j' (fun s ↦ siteGrad (thetaLayer Pr p R Nprev s) +
                R.Theta (ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
              (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(13 / 8 * p.β)) *
                (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)) := by
  obtain ⟨Cf, hCf, hF⟩ := Classical.choose_spec (time_rates_fields Pr β Cg)
  have hG := Classical.choose_spec (time_rates_site_grad Pr β Cg)
  have hG2 := Classical.choose_spec hG.2
  refine ⟨Cf, hCf, ?_⟩
  intro p hpβ hpN κ B R K Nprev hGa hH hA j L hBg hNL
  have hR1 : Classical.choose (time_rates_fields Pr β Cg) ≤ p.N := by
    refine le_trans ?_ hpN
    unfold NthrRates
    exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans
        (le_max_left _ _)
  have hR2 : Classical.choose hG.2 ≤ p.N := by
    refine le_trans ?_ hpN
    unfold NthrRates
    exact ((le_max_right (Classical.choose (time_rates_fields Pr β Cg)) _).trans
      ((le_max_left _ _).trans (le_max_left _ _))).trans (le_max_left _ _)
  refine ⟨fun j' hj' k t ht ↦ hF p hpβ hR1 R K Nprev hGa hH hA j L hBg hNL j' (by omega) k t ht, ?_⟩
  intro hP hjm t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  have h := hG2 p hpβ hR2 R K Nprev hGa hH hA hP j L hBg hjm t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  refine h.trans ?_
  have hβ : 0 < β := hpβ ▸ p.β_pos
  have hNpos : 0 < p.N := p.N_pos
  have hm0 : p.m0 = Nat.floor (1 / (8 * β)) - 10 := by unfold LayerParams.m0; rw [hpβ]
  have hmem : j' ∈ Finset.range (Nat.floor (1 / (8 * β)) - 10 + 2) := Finset.mem_range.2 (by omega)
  have hPA := polylog_absorb (Classical.choose (time_rates_site_grad Pr β Cg) j')
    (Classical.choose (time_rates_site_grad Pr β Cg) j') (β / 8) (div_pos hβ (by norm_num))
  have hN0 : Classical.choose hPA ≤ p.N := by
    refine le_trans ?_ hpN
    unfold NthrRates
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
    refine le_trans ?_ (Finset.single_le_sum (fun n _ ↦ abs_nonneg _) hmem)
    rw [dite_eq_left hβ]
    exact le_abs_self _
  have habs : Classical.choose (time_rates_site_grad Pr β Cg) j' *
      Real.log p.N ^ Classical.choose (time_rates_site_grad Pr β Cg) j' ≤ p.N ^ (β / 8) :=
    Classical.choose_spec hPA p.N hN0
  have hexp7 : p.N ^ (β / 8) * p.N ^ (-(7 / 4 * p.β)) = p.N ^ (-(13 / 8 * p.β)) := by
    rw [← Real.rpow_add hNpos, hpβ]; ring_nf
  have hL1 : 1 ≤ L := K.P_one.trans hBg.P_le
  have hNinv : 0 ≤ Nprev⁻¹ := inv_nonneg.2 (zero_le_one.trans hGa.Nprev.1)
  have htIn : B.tIn ≤ t := by linarith [ht.1]
  have hgr : 0 ≤ R.growth t := (hA t ⟨htIn, ht.2⟩).1
  have hbbar : 0 ≤ bbar := by
    have h' := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h'
    exact (norm_nonneg _).trans h'
  have hσ : 0 ≤ B.sigma κ := by unfold Background.sigma; exact Real.sqrt_nonneg _
  have hΘ : 0 ≤ p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_nonneg hNpos.le _
  have hX : 0 ≤ (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
      (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
    positivity
  calc _ = (Classical.choose (time_rates_site_grad Pr β Cg) j' *
        Real.log p.N ^ Classical.choose (time_rates_site_grad Pr β Cg) j') *
        ((L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
          (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)) := by ring
    _ ≤ p.N ^ (β / 8) *
        ((L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
          (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)) :=
        mul_le_mul_of_nonneg_right habs hX
    _ = (L + bbar * B.sigma κ) ^ j' * (p.N ^ (β / 8) * p.N ^ (-(7 / 4 * p.β))) *
        (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by ring
    _ = _ := by rw [hexp7]

/-- Time rows of the kinematics above `NthrKin`. With background time data of order `j` with rate
`L`, the unit-frequency wave vector `ξ_N` has `FunTimeRows` of order `j + 1` with rows
`Cx j' (log N) ^ Cx j' L ^ j'`, and the amplitude generator is smooth on the stage with `a`-th time
derivative at most `Cb a (log N) ^ Cb a L ^ (a + 1)` for `a ≤ j`. The constants are at least one and
`Cb` is increasing. -/
theorem nthrRates_kin (β Cg : ℝ) :
    ∃ Cx Cb : ℕ → ℝ, (∀ n, 1 ≤ Cx n ∧ 1 ≤ Cb n) ∧ (∀ n n', n ≤ n' → Cb n ≤ Cb n') ∧
      ∀ (p : LayerParams), p.β = β → NthrKin β Cg ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L →
        FunTimeRows (Icc B.tIn B.τ) (fun s ↦ xiN R.Xt s) (j + 1) (fun j' ↦
          Cx j' * Real.log p.N ^ Cx j' * L ^ j') ∧
        ContDiffOn ℝ ∞ (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) ∧
        (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
          ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s))
            (Icc B.tIn B.τ) s‖ ≤
            Cb a * Real.log p.N ^ Cb a * L ^ (a + 1)) := by
  classical
  have hxs := Classical.choose_spec (timeRows_xi β Cg)
  set c : ℝ := Classical.choose (timeRows_xi β Cg)
  obtain ⟨hc1, hNx⟩ := hxs
  have hxi := Classical.choose_spec hNx
  set Nx : ℝ := Classical.choose hNx
  have hbs := Classical.choose_spec (timeRows_ampGen β Cg)
  set Cb : ℕ → ℝ := Classical.choose (timeRows_ampGen β Cg)
  obtain ⟨hCb1, hCbm, hNb⟩ := hbs
  have hb := Classical.choose_spec hNb
  set Nb : ℝ := Classical.choose hNb
  refine ⟨fun n ↦ rowG c n + 2 * |Cg|, Cb, fun n ↦ ⟨?_, hCb1 n⟩, hCbm, ?_⟩
  · have : 1 ≤ rowG c n := by unfold rowG; exact one_le_pow₀ hc1
    have := abs_nonneg Cg; linarith
  intro p hpβ hpN κ B R K Nprev hG hS hA j L hBT
  have hNx' : Nx ≤ p.N := (le_max_left _ _).trans hpN
  have hNb' : Nb ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hlog : 1 ≤ Real.log p.N := by
    have := Real.log_le_log (Real.exp_pos 1) hG.N_ge
    rwa [Real.log_exp] at this
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  refine ⟨?_, (hb p hpβ hNb' R K Nprev hG hS hA j L hBT).1,
      (hb p hpβ hNb' R K Nprev hG hS hA j L hBT).2⟩
  have hMX := Xt_le_gauge p R K hS hG
  obtain ⟨hξs, hξb⟩ := hxi p hpβ hNx' R K Nprev hG hS hA j L hBT (p.gauge Cg ^ 2) hMX
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hS.wf.tIn_lt
  have hfun : (fun s ↦ xiN R.Xt s) = fun s ↦ p.N⁻¹ • R.xi p.N s := by
    funext s
    change xiN R.Xt s = p.N⁻¹ • (p.N • xiN R.Xt s)
    rw [smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
  refine ⟨by rw [hfun]; exact hξs.const_smul (p.N⁻¹), fun j' hj' t ht ↦ ?_⟩
  rw [hfun, iteratedDerivWithin_fun_const_smul ht hU (p.N⁻¹)
      ((hξs t ht).of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
  refine (mul_le_mul_of_nonneg_left (hξb j' hj' t ht) (inv_pos.2 hNpos).le).trans ?_
  have hgauge : p.gauge Cg ^ 2 ≤ Real.log p.N ^ (2 * |Cg|) := by
    unfold LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    refine Real.rpow_le_rpow_of_exponent_le hlog ?_
    push_cast; nlinarith [le_abs_self Cg]
  have hrow0 : 0 ≤ rowG c j' := by unfold rowG; positivity
  have hrow1 : 1 ≤ rowG c j' := by unfold rowG; exact one_le_pow₀ hc1
  have hpow : Real.log p.N ^ (2 * |Cg|) ≤ Real.log p.N ^ (rowG c j' + 2 * |Cg|) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  calc p.N⁻¹ * (rowG c j' * L ^ j' * (p.N * p.gauge Cg ^ 2))
      = rowG c j' * p.gauge Cg ^ 2 * L ^ j' * (p.N⁻¹ * p.N) := by ring
    _ = rowG c j' * p.gauge Cg ^ 2 * L ^ j' := by rw [inv_mul_cancel₀ hNpos.ne', mul_one]
    _ ≤ rowG c j' * Real.log p.N ^ (rowG c j' + 2 * |Cg|) * L ^ j' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgauge.trans hpow) hrow0)
          (pow_nonneg hL0 _)
    _ ≤ (rowG c j' + 2 * |Cg|) * Real.log p.N ^ (rowG c j' + 2 * |Cg|) * L ^ j' :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Cg]) (Real.rpow_nonneg hlog0 _))
          (pow_nonneg hL0 _)

end Layer
end BoussinesqBlowup
