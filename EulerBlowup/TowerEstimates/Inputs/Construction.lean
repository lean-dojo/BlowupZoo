/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.NextStage.LeverBudget
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import EulerBlowup.TowerData.ReducedLayer
import CAS.CEGA
public import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates

/-!
# The inputs of Theorem R along a run

We build the inputs `RInputsRing` of the ring Theorem R from the stage records
(`rInputsRing_of_run`), with the rate bounds for `log Θ_m` and `log A_grad` from the cross terms
and the site errors (`K11_logTheta_rate_bound_ring`, `KC10_logAgrad_rate_bounds_hat`). The ring
inputs give the shared core `RInputsCore` on the planar towers (`RInputsRing.toCore`). Under the
inputs the stage times increase strictly, the finished layers keep their carried bounds, and the
wave vectors and amplitudes do not vanish (`RInputsRing.prelim`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

section KLayer
variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}

/-- Bound on the logarithmic rate of `Θ_m` from the cross term: `|Ω_m ⟪ξ^⊥, G_lt⟫/(|ξ|² Θ_m)|` is at
most `|Ω_m|/A_grad` times `∑_{i<m} A_grad,i |det(ξ̂_m, ξ̂_i)| + 1.84 epsUpTo Λ`. -/
theorem K11_logTheta_rate_bound_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ) (eps : ℕ → ℝ) (u Λ : ℝ)
    (hΘ0 : T.pl.Theta m u ≠ 0) (hxi : T.pl.xi m u ≠ 0)
    (hjets : ∀ i < m, SiteJetBoundsRing T eps i u) (heps : ∀ i < m, 0 ≤ eps i)
    (hA : ∀ i < m, T.pl.Agrad i u ≤ Λ) :
    |(-(inner ℝ (Layer.perp (T.pl.xi m u)) (T.pl.Glt m u)) / ‖T.pl.xi m u‖ ^ 2 * T.pl.Omega m u) /
        T.pl.Theta m u| ≤
      |T.pl.Omega m u| / T.pl.Agrad m u *
        ((∑ i ∈ Finset.range m, T.pl.Agrad i u * |Tower.det2 (Tower.unitVec (T.pl.xi m u))
          (Tower.unitVec (T.pl.xi i u))|) +
          1.84 * TowerEstimates.epsUpTo eps m * Λ) := by
  have h1 := TowerEstimates.feed_rate_pointwise (T.pl.xi m u) (T.pl.Glt m u) hxi
      (fun i ↦ T.pl.Theta i u)
      (fun i ↦ T.pl.xi i u) m
    (T.pl.Omega m u)
  have hGM : (T.pl.Glt m u - ∑ i ∈ Finset.range m, T.pl.Theta i u • T.pl.xi i u) =
      T.pl.Glt m u - TowerEstimates.TowerData.GM T.pl m u := rfl
  have h2 : ‖T.pl.Glt m u - TowerEstimates.TowerData.GM T.pl m u‖ ≤
      1.84 * TowerEstimates.epsUpTo eps m * Λ :=
    ((K13b_site_coefficients_perturbed_ring T eps m u hjets).2).trans
      (BoussinesqBlowup.TowerEstimates.TowerData.logAgrad_rate_bounds_aux_sum eps _ m Λ heps hA)
  have hΘpos : 0 < |T.pl.Theta m u| := abs_pos.2 hΘ0
  have hξpos : 0 < ‖T.pl.xi m u‖ := norm_pos_iff.2 hxi
  have hApos : 0 < T.pl.Agrad m u := mul_pos hΘpos hξpos
  have hAeq : T.pl.Agrad m u = |T.pl.Theta m u| * ‖T.pl.xi m u‖ := rfl
  have hsum : (∑ i ∈ Finset.range m, |T.pl.Theta i u| * ‖T.pl.xi i u‖ *
      |Tower.det2 (Tower.unitVec (T.pl.xi m u)) (Tower.unitVec (T.pl.xi i u))|) =
      ∑ i ∈ Finset.range m, T.pl.Agrad i u * |Tower.det2 (Tower.unitVec (T.pl.xi m u))
          (Tower.unitVec (T.pl.xi i u))| := rfl
  rw [hGM, hsum] at h1
  set B := ∑ i ∈ Finset.range m,
      T.pl.Agrad i u * |Tower.det2 (Tower.unitVec (T.pl.xi m u)) (Tower.unitVec (T.pl.xi i u))|
  have hΩ0 : 0 ≤ |T.pl.Omega m u| / ‖T.pl.xi m u‖ := div_nonneg (abs_nonneg _) hξpos.le
  have h3 : |-(inner ℝ (Layer.perp (T.pl.xi m u)) (T.pl.Glt m u)) / ‖T.pl.xi m u‖ ^ 2 *
      T.pl.Omega m u| ≤
      |T.pl.Omega m u| / ‖T.pl.xi m u‖ * (B + 1.84 * TowerEstimates.epsUpTo eps m * Λ) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hΩ0)
  rw [abs_div, div_le_iff₀ hΘpos, hAeq]
  calc |-(inner ℝ (Layer.perp (T.pl.xi m u)) (T.pl.Glt m u)) / ‖T.pl.xi m u‖ ^ 2 * T.pl.Omega m u|
      ≤ |T.pl.Omega m u| / ‖T.pl.xi m u‖ * (B + 1.84 * TowerEstimates.epsUpTo eps m * Λ) := h3
    _ = |T.pl.Omega m u| / (|T.pl.Theta m u| * ‖T.pl.xi m u‖) *
        (B + 1.84 * TowerEstimates.epsUpTo eps m * Λ) *
        |T.pl.Theta m u| := by
      grind

/-- With layer velocity gradients equal to the scaled shears up to `eps_i σ_i`, the planar `Dlt` is
the class-M gradient up to `∑ eps_i σ_i` and `Glt` is the model `GM` up to `∑ eps_i A_grad,i`. -/
theorem K12_delta_rate_bounds_ring_s_asm_6_aux_sitecoefc {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (eps : ℕ → ℝ) (c : ℕ → ℝ) (i : ℕ) (t' : ℝ)
    (h : ∀ i' < i, SiteJetBoundsRing T eps i' t')
    (hvelc : ∀ i' < i, ‖fderiv ℝ (T.pl.uL i' t') 0 -
      (c i' * T.pl.Omega i' t') • ContinuousLinearMap.smulRight
        (innerSL ℝ (‖T.pl.xi i' t'‖⁻¹ • T.pl.xi i' t'))
        (Layer.perp (‖T.pl.xi i' t'‖⁻¹ • T.pl.xi i' t'))‖ ≤ eps i' * T.pl.sigmaFlat i') :
    ‖T.pl.Dlt i t' - Tower.classMGradient (deriv T.pl.ψ t') (fun i' ↦ c i' * T.pl.Omega i' t')
        (fun i' ↦ Tower.unitVec (T.pl.xi i' t')) i‖ ≤ ∑ i' ∈ Finset.range i,
          eps i' * T.pl.sigmaFlat i' ∧
      ‖T.pl.Glt i t' - TowerEstimates.TowerData.GM T.pl i t'‖ ≤ ∑ i' ∈ Finset.range i,
        eps i' * T.pl.Agrad i' t' := by
  refine ⟨?_, (K13b_site_coefficients_perturbed_ring T eps i t' h).2⟩
  have hmem : ∀ i' ∈ Finset.range i, i' < i := fun i' hi' ↦ Finset.mem_range.mp hi'
  have hev : T.pl.uSt t' =ᶠ[nhds 0] ⇑((deriv T.pl.ψ t') • Tower.Jop) := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
    rw [smul_apply, Tower.TowerData.uSt,
      TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
  have hdSt : DifferentiableAt ℝ (T.pl.uSt t') 0 :=
    ((deriv T.pl.ψ t') • Tower.Jop).differentiableAt.congr_of_eventuallyEq hev
  have hfSt : fderiv ℝ (T.pl.uSt t') 0 = (deriv T.pl.ψ t') • Tower.Jop :=
    TowerEstimates.TowerData.steering_site_gradient T.pl t'
  have hdu : ∀ i' ∈ Finset.range i, DifferentiableAt ℝ (T.pl.uL i' t') 0 :=
    fun i' hi' ↦ (h i' (hmem i' hi')).diffu
  have hU : (T.pl.bg i t').U t' = fun x ↦ T.pl.uSt t' x + ∑ i' ∈ Finset.range i,
      T.pl.uL i' t' x := by
    funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
  have hD : T.pl.Dlt i t' = fderiv ℝ (T.pl.uSt t') 0 + ∑ i' ∈ Finset.range i,
      fderiv ℝ (T.pl.uL i' t') 0 := by
    rw [Tower.TowerData.Dlt, Layer.Background.D, hU,
        fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu),
      fderiv_fun_sum hdu]
  rw [hD, hfSt, Tower.classMGradient]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' hi' ↦ ?_)
  have := hvelc i' (hmem i' hi')
  simpa [Tower.unitVec, one_div] using this

/-- Two-sided rate of `log A_grad` of layer `m`: between `θ'/Θ` minus the site errors and `θ'/Θ`
plus `∑_i c_i Ω_i sin(φ_i - φ_m)` plus the site errors. -/
theorem KC10_logAgrad_rate_bounds_hat {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ) (eps : ℕ → ℝ) (c : ℕ → ℝ) {S : Set ℝ} {u θ' δ : ℝ}
    (B : R2 →L[ℝ] R2)
    (hξ : HasDerivWithinAt (T.pl.xiN m) (-(ContinuousLinearMap.adjoint B (T.pl.xiN m u))) S u)
    (hB : ‖B - T.pl.Dlt m u‖ ≤ δ)
    (hΘ : HasDerivWithinAt (T.pl.Theta m) θ' S u) (hΘ0 : T.pl.Theta m u ≠ 0) (hN : 0 < T.pl.N m)
    (h0 : T.pl.xiN m u ≠ 0)
    (hjets : ∀ i < m, SiteJetBoundsRing T eps i u) (heps : ∀ i < m, 0 ≤ eps i)
    (hc : ∀ i < m, 0 < c i)
    (hvelc : ∀ i < m, ‖fderiv ℝ (T.pl.uL i u) 0 -
      (c i * T.pl.Omega i u) • ContinuousLinearMap.smulRight
        (innerSL ℝ (‖T.pl.xi i u‖⁻¹ • T.pl.xi i u))
        (Layer.perp (‖T.pl.xi i u‖⁻¹ • T.pl.xi i u))‖ ≤ eps i * T.pl.sigmaFlat i)
    (hσ : ∀ i < m, T.pl.sigmaFlat i ≤ T.pl.sigmaFlat (m - 1))
    (hφm : T.pl.phiAng m u ∈ Ioo 0 Real.pi)
    (hang : ∀ i < m, T.pl.xiN i u ≠ 0 ∧ T.pl.phiAng i u ∈ Ioo 0 Real.pi ∧
      T.pl.phiAng m u ≤ T.pl.phiAng i u ∧ T.pl.phiAng i u - T.pl.phiAng m u ≤ Real.pi / 2)
    (hΩ : ∀ i < m, 0 ≤ T.pl.Omega i u) :
    ∃ r, HasDerivWithinAt (fun s ↦ Real.log (T.pl.Agrad m s)) r S u ∧
      θ' / T.pl.Theta m u - (1.84 * TowerEstimates.epsUpTo eps m * T.pl.sigmaFlat (m - 1) + δ) ≤ r ∧
      r ≤ θ' / T.pl.Theta m u +
        (∑ i ∈ Finset.range m, c i * T.pl.Omega i u *
          Real.sin (T.pl.phiAng i u - T.pl.phiAng m u)) +
        (1.84 * TowerEstimates.epsUpTo eps m * T.pl.sigmaFlat (m - 1) + δ) := by
  have hder := TowerEstimates.TowerData.logAgrad_hasDeriv T.pl m hξ hΘ h0 hΘ0 hN
  refine ⟨_, hder, ?_⟩
  set w := Tower.unitVec (T.pl.xi m u)
  have hxi : T.pl.xi m u ≠ 0 := smul_ne_zero hN.ne' h0
  have hw1 : ‖w‖ = 1 := Tower.frame2D_facts_aux_unit_norm _ hxi
  set DMc := Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦ c i * T.pl.Omega i u)
    (fun i ↦ Tower.unitVec (T.pl.xi i u)) m with hDMc
  set E := B - DMc with hE
  have hE1 : ‖E‖ ≤ 1.84 * TowerEstimates.epsUpTo eps m * T.pl.sigmaFlat (m - 1) + δ := by
    have h1 := ((K12_delta_rate_bounds_ring_s_asm_6_aux_sitecoefc T eps c m u hjets hvelc).1).trans
      (TowerEstimates.TowerData.logAgrad_rate_bounds_aux_sum eps _ m _ heps hσ)
    have : E = (B - T.pl.Dlt m u) + (T.pl.Dlt m u - DMc) := by rw [hE]; abel
    rw [this]
    exact (norm_add_le _ _).trans (by linarith)
  have hsplit : Tower.classMGradient (deriv T.pl.ψ u) (fun i ↦ c i * T.pl.Omega i u)
      (fun i ↦ Tower.unitVec (T.pl.xi i u)) m + E = B := by cas
  have hframe : ∀ i < m, Tower.det2 w (Tower.unitVec (T.pl.xi i u)) =
      Real.sin (T.pl.phiAng i u - T.pl.phiAng m u) ∧
      inner ℝ (Tower.unitVec (T.pl.xi i u)) w = Real.cos (T.pl.phiAng i u - T.pl.phiAng m u) ∧
      ‖Tower.unitVec (T.pl.xi i u)‖ = 1 :=
    fun i hi ↦ TowerEstimates.TowerData.logAgrad_rate_bounds_aux_frame T.pl i m u (hang i hi).1 h0
      (hang i hi).2.1 hφm
  have hv : ∀ i < m, ‖Tower.unitVec (T.pl.xi i u)‖ = 1 := fun i hi ↦ (hframe i hi).2.2
  have hord : ∀ i < m, 0 ≤ inner ℝ (Tower.unitVec (T.pl.xi i u)) w ∧
      0 ≤ Tower.det2 w (Tower.unitVec (T.pl.xi i u)) := by
    intro i hi
    obtain ⟨hd, hin, -⟩ := hframe i hi
    obtain ⟨-, -, h1, h2⟩ := hang i hi
    rw [hd, hin]
    exact ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h2,
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])⟩
  have hΩ' : ∀ i < m, 0 ≤ (fun i ↦ c i * T.pl.Omega i u) i :=
    fun i hi ↦ mul_nonneg (hc i hi).le (hΩ i hi)
  obtain ⟨hlo, hhi⟩ := TowerEstimates.orr_rate_pointwise (deriv T.pl.ψ u) (fun i ↦
      c i * T.pl.Omega i u)
    (fun i ↦ Tower.unitVec (T.pl.xi i u)) m hv w hw1 E hΩ' hord
  rw [hsplit] at hlo hhi
  have hsum : (∑ i ∈ Finset.range m,
      (fun i ↦ c i * T.pl.Omega i u) i * Tower.det2 w (Tower.unitVec (T.pl.xi i u))) =
      ∑ i ∈ Finset.range m, c i * T.pl.Omega i u * Real.sin (T.pl.phiAng i u - T.pl.phiAng m u) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(hframe i (Finset.mem_range.1 hi)).1]
  rw [hsum] at hhi
  constructor <;> linarith

end KLayer

/-- Ring site jet bounds of layer `i ≤ k` at `s ≤ t_k` pass to a tower with the same node `i` and
the same tolerance. -/
private theorem rInputsRing_of_run_aux_jets {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T T' : Tower.TowerData g κc Pr) (k : ℕ)
    (hA : T.pl.AgreesUpTo T'.pl k) (hmono : StrictMonoOn T.pl.t {i | i ≤ k})
    (eps eps' : ℕ → ℝ) (i : ℕ) (hi : i ≤ k) (hnode : ∀ t' ≤ T.pl.t k, T'.node i t' = T.node i t')
    (htin : T.pl.tIn i ≤ T.pl.t k)
    (heps : eps' i = eps i) (s : ℝ) (hs0 : 0 ≤ s) (hsk : s ≤ T.pl.t k)
    (h : SiteJetBoundsRing T eps i s) : SiteJetBoundsRing T' eps' i s := by
  obtain ⟨hθ, hu, -, hΘ, hxi, hA', hΩ, hσ⟩ :=
    Tower.rinputs_of_records_aux_agree T.pl T'.pl k hA hmono i hi s hs0 hsk
  have htIn : T'.pl.tIn i = T.pl.tIn i := by
    unfold Tower.TowerData.tIn; exact (hA.times (i - 1) (by omega)).1
  have hcj : T'.conjFactor i s = T.conjFactor i s := by
    unfold Tower.TowerData.conjFactor; rw [htIn, hnode s hsk, hnode _ htin]
  obtain ⟨d1, d2, th, cj, v⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hθ]; exact d1
  · rw [hu]; exact d2
  · rw [hθ, hΘ, hxi, hA', heps]; exact th
  · rw [hcj]; exact cj
  · rw [hu, hcj, hΩ, hxi, hσ, heps]; exact v

/-- Node bounds on `[a, b']` restrict to `[a', b']` for `a ≤ a'`. -/
private theorem rInputsRing_of_run_aux_Lnode {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ)
    (m : ℕ) (a a' b' : ℝ) (haa : a ≤ a') (h : T'.Lnode Cg m a b') : T'.Lnode Cg m a' b' :=
  ⟨fun ht u hu ↦ h.vel ht u ⟨haa.trans hu.1, hu.2⟩, fun ht u hu ↦
    h.vel_normal ht u ⟨haa.trans hu.1, hu.2⟩,
    fun ht u hu ↦ h.vel_normal_fine ht u ⟨haa.trans hu.1, hu.2⟩, fun u hu ↦
      h.sep_normal u ⟨haa.trans hu.1, hu.2⟩,
    fun u hu ↦ h.sep u ⟨haa.trans hu.1, hu.2⟩, fun u hu ↦ h.dist u ⟨haa.trans hu.1, hu.2⟩⟩

/-- Jet bounds on `[a, b']` restrict to `[a', b']` for `a ≤ a'`. -/
private theorem rInputsRing_of_run_aux_Ljets {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T' : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ)
    (m : ℕ) (a a' b' : ℝ) (haa : a ≤ a') (h : T'.Ljets Cg m a b') : T'.Ljets Cg m a' b' :=
  ⟨fun u hu ↦ h.vort u ⟨haa.trans hu.1, hu.2⟩, fun u hu ↦ h.swirl u ⟨haa.trans hu.1, hu.2⟩,
    fun u hu ↦ h.vel u ⟨haa.trans hu.1, hu.2⟩, fun u hu ↦ h.curv u ⟨haa.trans hu.1, hu.2⟩⟩

/-- In a reduced ring state `∑_{n ≤ i < k} σ_i⁻¹ ≤ σ_n⁻¹ / (1 - 10⁻⁵)`. -/
private theorem rInputsRing_of_run_aux_recip {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ)
    (k : ℕ) (hSR : T.StateRed Cg k) (n : ℕ) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ico n k, (T.pl.sigmaFlat i)⁻¹ ≤ (T.pl.sigmaFlat n)⁻¹ / (1 - 1e-5) :=
  Tower.sum_inv_sigmaFlat_le T.pl k hSR.toStateCore n hnk

/-- The explicit ring conditions force `N ≥ e` and `log N ≥ 6400`. -/
theorem rInputsRing_of_run_aux_Nge {β C N : ℝ} {Kc : ThrConsts} (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 80) (hN : 0 < N)
    (h : AbsExplicitRing β C N Kc) : Real.exp 1 ≤ N ∧ 6400 ≤ Real.log N := by
  have h14 := h.abs14
  have hlog0 : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have hL : 6400 ≤ Real.log N := by nlinarith
  refine ⟨?_, hL⟩
  rw [← Real.le_log_iff_exp_le hN]; linarith

set_option maxHeartbeats 800000 in
-- 295517 heartbeats: 6 `nlinarith`, 13 `omega`, 7 `positivity`; 138-line proof, 12-line statement
/-- The linear `H2` budget of the landed layers `m ≥ 2`:
`eps_{m-1} σ_{m-1} (e^(0.0022) ∑ ς_j)(2 + 3 e^(0.0022) ∑ ς_j (1 + 6.7 σ_{m-1})) ≤ 2·10⁻³`. -/
private theorem rInputsRing_of_run_aux_linH2 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (pde : PDEIface g κc Pr) (K : (R2 → ℝ) → R2 → R2)
    (NStar Cr Cd Cg Cε En Nrow thr4 : ℝ → ℝ) (Kc : ThrConsts) (b : RingBaseParams g)
    (T T' : Tower.TowerData g κc Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps pde K NStar Cr Cd Cg Cε En Nrow thr4 Kc b T k βnext)
    (hA : T.pl.AgreesUpTo T'.pl k)
    (hgauge : ∀ n, 1 ≤ n → n ≤ k → 10 / T.pl.psi0 n ≤ Real.log (T.pl.N n) ^ Cg (T.pl.P n).β) :
    ∀ m, 2 ≤ m → m ≤ k →
      T'.pl.epsJ Cε (m - 1) * T'.pl.sigmaFlat (m - 1) *
          (Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T'.pl.varsigma j) *
        (2 + 3 * (Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T'.pl.varsigma j) *
          (1 + 6.7 * T'.pl.sigmaFlat (m - 1))) ≤ 2e-3 := by
  intro m hm hmk
  have hSt := hD.state
  have hSR := hSt.1
  have hκ := hD.kpos
  set n := m - 1
  have hn1 : 1 ≤ n := by omega
  have hnk : n ≤ k := by omega
  obtain ⟨hsc, -, hvs, _⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA hSR.t_mono
  have hP : T'.pl.P n = T.pl.P n := (hsc n hnk).2.2.1
  have hN : T'.pl.N n = T.pl.N n := (hsc n hnk).2.2.2.1
  have hσ' : T'.pl.sigmaFlat n = T.pl.sigmaFlat n := (hsc n hnk).2.2.2.2.2.2.2.1
  have heps : T'.pl.epsJ Cε n = T.pl.epsJ Cε n := by
    unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ; rw [hN, hP]
  have hsum : ∑ j ∈ Finset.Ico n (k + 1), T'.pl.varsigma j = ∑ j ∈ Finset.Ico n (k + 1),
      T.pl.varsigma j :=
    Finset.sum_congr rfl fun j hj ↦ hvs j (by have := Finset.mem_Ico.1 hj; omega)
  rw [heps, hσ', hsum]
  set p := T.pl.P n
  have hNeq : T.pl.N n = p.N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hβpos := p.β_pos
  have hβle := p.β_le
  have hNpos : 0 < p.N := by unfold Layer.LayerParams.N; positivity
  obtain ⟨hNe, -⟩ := rInputsRing_of_run_aux_Nge hβpos hβle hNpos (hNeq ▸ (hD.absRing n hn1 hnk).1)
  obtain ⟨-, -, -, -, -, -, -, hwin⟩ := hSt.2.birth n hn1 hnk
  have hNp : 0 < (T.pl.P n).N := by unfold Layer.LayerParams.N; positivity
  have hpk : 0 ≤ (T.pl.P n).thetaPark := by
    unfold Layer.LayerParams.thetaPark; exact Real.rpow_nonneg hNp.le _
  have hg0 : 0 ≤ T.pl.growth n (T.pl.t n) := by
    exact (Real.exp_pos _).le.trans hwin.1
  have hhi' : T.pl.growth n (T.pl.t n) * (T.pl.P n).thetaSeed ≤ 64 * (T.pl.P n).thetaPark := by
    linarith
  obtain ⟨hρle, hψpos⟩ := rInputsRing_of_run_aux_rho pde T Cg k hSt n hn1 hnk
      (hNeq ▸ hNe) hg0 hhi'
  have hγ := hgauge n hn1 hnk
  obtain ⟨-, -, -, -, -, -, -, -, -, hρ23, hlast⟩ := schedule_sizes_ring pde T Cg k hSt
  set σ := T.pl.sigmaFlat n with hσdef
  have hσpos : 0 < σ := Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos n hnk))
  have hσ316 : 316 ≤ σ := hSR.sigmaFlat_ge_316 n hnk
  set S := ∑ j ∈ Finset.Ico n (k + 1), T.pl.varsigma j with hSdef
  have hς0 : ∀ j, n ≤ j → j ≤ k → 0 ≤ T.pl.varsigma j :=
    fun j hj hjk ↦ (hlast j (by omega) hjk).1.le
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j hj ↦
      hς0 j (Finset.mem_Ico.1 hj).1 (by have := Finset.mem_Ico.1 hj; omega)
  set r := T.pl.rho n ^ (1 / 2 : ℝ) with hrdef
  have hρpos : 0 < T.pl.rho n := by linarith [hρ23 n hn1 hnk]
  have hr : 5.29e11 ≤ r := by
    have h1 : (2.8e23 : ℝ) ^ (1 / 2 : ℝ) ≤ r :=
      Real.rpow_le_rpow (by norm_num) (hρ23 n hn1 hnk) (by norm_num)
    have h2 : (5.29e11 : ℝ) ≤ (2.8e23 : ℝ) ^ (1 / 2 : ℝ) := by cega
    linarith
  have hr2 : r ^ 2 = T.pl.rho n := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul hρpos.le]; norm_num
  have hσS : σ * S ≤ 1.2 * r + 1.20002 := by
    have hsplit : S = T.pl.varsigma n + ∑ j ∈ Finset.Ico (n + 1) (k + 1), T.pl.varsigma j := by
      rw [hSdef, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h1 : σ * T.pl.varsigma n ≤ 1.2 * r := (hlast n hn1 hnk).2.2
    have h2 : ∀ j ∈ Finset.Ico (n + 1) (k + 1), T.pl.varsigma j ≤
        1.2 * (T.pl.sigmaFlat (j - 1))⁻¹ := by
      intro j hj
      have hj' := Finset.mem_Ico.1 hj
      have h := (hlast j (by omega) (by omega)).2.1
      have hp' : 0 < T.pl.sigmaFlat (j - 1) :=
        Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos (j - 1) (by omega)))
      rw [← div_eq_mul_inv, le_div_iff₀ hp']; linarith
    have h3 : ∑ j ∈ Finset.Ico (n + 1) (k + 1), T.pl.varsigma j ≤ 1.2 * ∑ i ∈ Finset.Ico n k,
        (T.pl.sigmaFlat i)⁻¹ := by
      rw [Finset.mul_sum]
      have : Finset.Ico (n + 1) (k + 1) = (Finset.Ico n k).image (· + 1) := by norm_num
      rw [this, Finset.sum_image (fun x _ y _ h ↦ by simpa using h)]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have := h2 (i + 1) (by have := Finset.mem_Ico.1 hi; simp only [Finset.mem_Ico]; omega)
      simpa using this
    have h4 := rInputsRing_of_run_aux_recip T Cg k hSR n hnk
    have h5 : σ * ∑ i ∈ Finset.Ico n k, (T.pl.sigmaFlat i)⁻¹ ≤ 1 / (1 - 1e-5) := by
      have := mul_le_mul_of_nonneg_left h4 hσpos.le
      rw [hσdef, mul_div_assoc', mul_inv_cancel₀ hσpos.ne'] at this
      exact this
    rw [hsplit, mul_add]
    nlinarith [h3, h5, Finset.sum_nonneg (fun i (hi : i ∈ Finset.Ico n k) ↦
      inv_nonneg.2 (Real.sqrt_nonneg (κc * T.pl.Aflat i)))]
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  set P := Real.log p.N ^ Cε p.β with hPdef
  have hCg : 0 ≤ Cg p.β := by
    have h1 := hD.cg p.β hβpos hβle
    have h2 := hD.cn p.β
    have h8 : (0 : ℝ) ≤ 8 / p.β := by positivity
    linarith
  have hCε : Cg p.β ≤ Cε p.β := hD.ceps p.β
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 (hCg.trans hCε)
  have hγP : 10 / T.pl.psi0 n ≤ P := by
    rw [hNeq] at hγ
    exact hγ.trans (Real.rpow_le_rpow_of_exponent_le hlog1 hCε)
  have hthr : NStar p.β ≤ p.N := by rw [← hNeq]; exact hD.thr n hn1 hnk
  obtain ⟨-, hsmall, -⟩ :=
    Tower.nthrAbs_spec p.β (Cε p.β) p.N ((hD.nabs p.β hβpos).trans hthr) hβpos hβle
  have hgaugeP : Tower.gaugeP (Cε p.β) p.N = P := rfl
  rw [hgaugeP] at hsmall
  have hq : 64 * (p.N ^ (-(p.β / 2)) * P ^ 2) ≤ 1e-6 := by
    have hl : 64 ≤ (Real.log p.N / p.β) ^ 2 := by
      have : 80 ≤ Real.log p.N / p.β := by
        rw [le_div_iff₀ hβpos]; nlinarith
      nlinarith
    have h0 : 0 ≤ p.N ^ (-(p.β / 2)) * P ^ 2 := by positivity
    calc 64 * (p.N ^ (-(p.β / 2)) * P ^ 2) ≤
          (p.N ^ (-(p.β / 2)) * P ^ 2) * (P * (Real.log p.N / p.β) ^ 2) := by
          have : 64 ≤ P * (Real.log p.N / p.β) ^ 2 := by nlinarith
          nlinarith
      _ = p.N ^ (-(p.β / 2)) * P ^ 3 * (Real.log p.N / p.β) ^ 2 := by ring
      _ ≤ 1e-6 := hsmall
  have hεdef : T.pl.epsJ Cε n = p.N ^ (-(3 * p.β / 2)) * P := by
    unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ; rw [ite_eq_right (by omega), hNeq]
  have hε0 : 0 ≤ T.pl.epsJ Cε n := by rw [hεdef]; positivity
  have hερ : T.pl.epsJ Cε n * r ^ 2 ≤ 0.57e-6 := by
    rw [hr2, hεdef]
    have h1 : p.N ^ (-(3 * p.β / 2)) * P * T.pl.rho n ≤
        p.N ^ (-(3 * p.β / 2)) * P * (364.8 * p.N ^ p.β / T.pl.psi0 n) := by
      rw [hNeq] at hρle; exact mul_le_mul_of_nonneg_left hρle (by positivity)
    have h2 : p.N ^ (-(3 * p.β / 2)) * P * (364.8 * p.N ^ p.β / T.pl.psi0 n) =
        36.48 * (p.N ^ (-(3 * p.β / 2)) * p.N ^ p.β) * P * (10 / T.pl.psi0 n) := by ring
    have h3 : p.N ^ (-(3 * p.β / 2)) * p.N ^ p.β = p.N ^ (-(p.β / 2)) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    rw [h2, h3] at h1
    have h4 : 36.48 * p.N ^ (-(p.β / 2)) * P * (10 / T.pl.psi0 n) ≤
        36.48 * p.N ^ (-(p.β / 2)) * P * P :=
      mul_le_mul_of_nonneg_left hγP (by positivity)
    have h5 : 36.48 * p.N ^ (-(p.β / 2)) * P * P = 36.48 * (p.N ^ (-(p.β / 2)) * P ^ 2) := by ring
    linarith only [h1, h4, hq, h5]
  exact Tower.rinputs_linH2_aux_arith (T.pl.epsJ Cε n) σ S r (Real.exp 0.0022) hε0 hσ316 hS0 hσS hr
    (Real.one_le_exp (by norm_num)) (by cega) hερ

/-- Under the stage hypotheses the base jet tolerance is in `[0, 10⁻¹⁰]` and at most
`2.7·10⁻⁴ (e^(-0.05) ψ₀Sched 1)²`. -/
private theorem rInputsRing_of_run_aux_eps0 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (pde : PDEIface g κc Pr) (K : (R2 → ℝ) → R2 → R2)
    (NStar Cr Cd Cg Cε En Nrow thr4 : ℝ → ℝ) (Kc : ThrConsts) (b : RingBaseParams g)
    (T T' : Tower.TowerData g κc Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps pde K NStar Cr Cd Cg Cε En Nrow thr4 Kc b T k βnext)
    (hA : T.pl.AgreesUpTo T'.pl k) :
    0 ≤ T'.epsJRing Cε 0 ∧ T'.epsJRing Cε 0 ≤ 1e-10 ∧
      T'.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched 1) ^ 2 := by
  have hk := hD.hk
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA hD.state.1.t_mono
  have heq : T'.epsJRing Cε 0 = T.epsJRing Cε 0 := by
    unfold Tower.TowerData.epsJRing Tower.TowerData.betaL Tower.TowerData.gaugeL
    rw [ite_eq_left rfl, ite_eq_left rfl, (hsc 1 hk).2.2.1, (hsc 1 hk).2.2.2.1]
  rw [heq]; exact hD.eps0

/-- The inputs of the ring Theorem R along a run: under the stage hypotheses, a run `T'` from `T`
with its records and offset budgets at time `s` satisfies `RInputsRing` with constants `C m` in
`(0, P_m/2]`. -/
theorem rInputsRing_of_run {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (pde : PDEIface g κc Pr)
    (hloc : pde.IsLocal)
    (K : (R2 → ℝ) → R2 → R2) (NStar Cr Cd Cg Cε En Nrow thr4 : ℝ → ℝ) (Kc : ThrConsts)
    (b : RingBaseParams g)
    (T T' : Tower.TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (s : ℝ)
    (hD : HStageHyps pde K NStar Cr Cd Cg Cε En Nrow thr4 Kc b T k βnext)
    (hrun : T.IsPartialRun pde K T' k c βnext Λnext aPrevNext s)
    (hB : T'.BaseOKRing Cg b) (haman : T'.pl.manStart (k + 1) ≤ s → aPrevNext = T'.pl.frakAman k)
    (hrec : ∀ s' ∈ Icc (T.pl.t k) s, StageRecords pde Cr Cε En T T' k s' ∧
      StageCarried Cg T T' k s')
    (hcls : TowerEstimates.TowerData.ClassFacts T'.pl k s)
    (hmonoPDE : ∀ m u, pde.stagePDE T' Cr m u → pde.stagePDE T' Cg m u)
    (εring : ℝ) (hε : 0 ≤ εring ∧ εring ≤ 1e-5)
    (hkin : ∀ u ∈ Icc (T.pl.t k) s, ∀ m, 1 ≤ m → m ≤ k →
      ∃ R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m u), T'.IsKinOnRing m u R ∧
      Layer.DressHyp R εring ∧
        ContinuousOn R.ad (Icc (T'.pl.tIn m) u) ∧ ContinuousOn R.bd (Icc (T'.pl.tIn m) u))
    (hwf : ∀ m, 1 ≤ m → m ≤ k → (T'.nbg m s).WellFormed ∧ 1 ≤ (T'.nbg m s).Aflat)
    (hmu : ∀ u ∈ Icc (T.pl.t k) s, T'.muBar u ≤ 7e-9)
    (hgauge : ∀ n, 1 ≤ n → n ≤ k → 10 / T.pl.psi0 n ≤ Real.log (T.pl.N n) ^ Cg (T.pl.P n).β)
    (hcore : ∀ u ∈ Icc 0 s, HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc u) ∧
      ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ u → HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.node m u))
    (hnodeOff : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) s,
    ‖T'.nodeRel m u‖ ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cg m)
    (hhess : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) s,
      ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
    (DifferentiableAt ℝ (T'.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x‖ ≤ T'.gaugeL Cg m) ∧
    (DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤ T'.gaugeL Cg m))
    (hsteer : ∀ u ∈ Icc 0 s, HasFDerivAt (T'.vStS u) ((deriv T'.pl.ψ u) • Tower.Jop) 0)
    (hnodeC1 : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ s → ContDiffOn ℝ 1 (T'.node m) (Icc (T'.pl.tIn m) s))
    (hstretch : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) (T'.pl.t k),
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N m ≤ ‖T'.pl.xi m u‖ ∧
      ‖T'.pl.xi m u‖ ≤ 6.5 * T'.pl.N m / T'.pl.psi0 m)
    (hhessPar : ∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) s,
      (∀ x ∈ segment ℝ (T'.nodeRel (m - 1) u) (T'.nodeRel m u),
        DifferentiableAt ℝ (T'.Vlt (m - 1) u) x ∧
        DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x‖ ≤ T'.gaugeL Cg (m - 1)) ∧
      (∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
        DifferentiableAt ℝ (T'.pl.uL (m - 1) u) x ∧
        DifferentiableAt ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x‖ ≤ T'.gaugeL Cg m))
    (hsepOff : ∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) s,
      ‖T'.sepVec (m - 1) u‖ ≤ T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * T'.gaugeL Cg (m - 1))
    (hlinH2R :
      (1 ≤ k →
        ((s - T'.pl.tIn 1) * (T'.epsJRing Cε 0 * T'.pl.sigmaFlat 0 +
            T'.gaugeL Cg 1 * (T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL Cg 1)) +
              DmuR Cg T' 1 s) *
          (2 + 3 * ((s - T'.pl.tIn 1) *
            (1 + 6.7 * T'.pl.sigmaFlat 0 + T'.gaugeL Cg 1 ^ 2 * T'.pl.N 1 ^
              (-2 + 2 * (T'.pl.P 1).β)) + 1e-7)) ≤ 2e-3) ∧
      ∀ m, 2 ≤ m → m ≤ k →
      ((s - T'.pl.tIn m) * (T'.epsJRing Cε (m - 1) * T'.pl.sigmaFlat (m - 1) +
          (max (T'.gaugeL Cg (m - 1)) 0 *
            (T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * max (T'.gaugeL Cg (m - 1)) 0) +
            T'.gaugeL Cg m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cg m))) +
              DmuR Cg T' m s) *
        (2 + 3 * ((s - T'.pl.tIn m) *
          (1 + 6.7 * T'.pl.sigmaFlat (m - 1) + T'.gaugeL Cg m ^ 2 * T'.pl.N m ^
            (-2 + 2 * (T'.pl.P m).β)) + 1e-7)) ≤ 2e-3)
    (hmuDiffR : (1 ≤ k → (∫ u in T'.pl.tIn 1..s, |(T'.nbg 1 s).mu u|) ≤ 2 * DmuR Cg T' 1 s) ∧
      ∀ m, 2 ≤ m → m ≤ k → (∫ u in T'.pl.tIn m..s, |(T'.nbg m s).mu u - (T'.nbg (m - 1) s).mu u|) ≤
        2 * DmuR Cg T' m s)
    (hoffH2 : ∀ m, 1 ≤ m → m ≤ k → T'.gaugeL Cg m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) *
      (s - T'.pl.tIn m) ≤ 1e-5)
    (hoffAng :
      (1 ≤ k → T'.gaugeL Cg 1 ^ 2 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) *
        (s - T'.pl.t 1) ≤ 5e-8 * T'.pl.psi0 1) ∧
      ∀ m, 1 ≤ m → m + 1 ≤ k →
      (T'.gaugeL Cg m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) +
        T'.gaugeL Cg (m + 1) ^ 2 * T'.pl.N (m + 1) ^ (-2 + 2 * (T'.pl.P (m + 1)).β)) * (s -
          T'.pl.t (m + 1)) ≤ 5e-8 * T'.pl.psi0 (m + 1))
    (hoffSmall : ∀ m, 1 ≤ m → m ≤ k →
      T'.gaugeL Cg m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cg m) *
        (s - T'.pl.t m) ≤ 5e-8 ∧
      T'.gaugeL Cg m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cg m) *
          (3.3 * T'.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat m)) *
            (s - T'.pl.t m) ≤ 1e-9 ∧
      T'.gaugeL Cg m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cg m) ≤ 1e-8) :
    ∃ C : ℕ → ℝ, RInputsRing pde K T T' b Kc k c βnext Λnext aPrevNext s Cg Cε C εring ∧
      (∀ m, 1 ≤ m → m ≤ k → 0 < C m ∧ 2 * C m ≤ (T'.pl.P m).gauge (Cg (T'.pl.P m).β)) := by
  have hA := hrun.1
  have hApl : T.pl.AgreesUpTo T'.pl k := hA.pl
  have hSR := hD.state.1
  have hmonoS := hSR.t_mono
  have ht0 : T.pl.t 0 = 0 := hSR.t_zero
  have hS' : T'.State pde Cg k := stateR_transport pde hloc Cg T T' k hA hD.state
  have hsc := (TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hApl hmonoS).1
  have htk : T'.pl.t k = T.pl.t k := (hApl.times k le_rfl).1
  have htks : T.pl.t k ≤ s := hrun.2.2.2.1
  have htle : ∀ j, j ≤ k → T.pl.t j ≤ T.pl.t k :=
    fun j hj ↦ hmonoS.monotoneOn (by simpa using hj) (by simp) hj
  have hmono' := hS'.1.t_mono
  have hH1 : ∀ m, ∃ Cm : ℝ, (1 ≤ m → m ≤ k → T'.pl.H1m m Cm (T'.pl.t m) ∧
      (0 < Cm ∧ 2 * Cm ≤ (T'.pl.P m).gauge (Cg (T'.pl.P m).β))) := by
    intro m
    by_cases hm : 1 ≤ m ∧ m ≤ k
    · obtain ⟨Cm, h0, h2, hH, -⟩ := hS'.2.H1own m hm.1 hm.2
      exact ⟨Cm, fun _ _ ↦ ⟨hH, h0, h2⟩⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hm⟩
  choose C hC using hH1
  refine ⟨C, ⟨hD.hk, hrun, haman, hB, hS', fun m hm hmk ↦ (hC m hm hmk).1, ?_, hwf, ?_, hε, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rInputsRing_of_run_aux_eps0 pde K NStar Cr Cd Cg Cε En Nrow thr4 Kc b T T' k βnext hD hApl,
      hnodeOff, hhess, hstretch,
    hhessPar, hsepOff, hlinH2R, hmuDiffR, hoffH2, hoffAng, hnodeC1, hsteer, hoffSmall, hcore,
      rInputsRing_of_run_aux_linH2 pde K NStar Cr Cd Cg Cε En Nrow thr4 Kc b T T' k βnext hD hApl
      hgauge, hcls, ?_, ?_⟩,
    fun m hm hmk ↦ (hC m hm hmk).2⟩
  · intro s' hs' m hm hmk
    obtain ⟨h1, h2⟩ := (hrec s' ⟨by rw [← htk]; exact hs'.1, hs'.2.le⟩).1.2.2.1 m hm hmk
    exact ⟨hmonoPDE m s' h1, h2⟩
  · intro u hu m hm hmk
    exact hkin u ⟨by rw [← htk]; exact hu.1, hu.2⟩ m hm hmk
  · intro i hi s' hs'
    rcases le_or_gt s' (T.pl.t k) with h1 | h1
    · have hti : T'.pl.t i = T.pl.t i := (hApl.times i hi).1
      have hs0 : 0 ≤ s' := by
        have h2 : T.pl.t 0 ≤ T.pl.t i := hmonoS.monotoneOn (by simp) (by simpa using hi) (by omega)
        rw [ht0] at h2; linarith [hs'.1, hti]
      have hk1 := hD.hk
      have heps : T'.epsJRing Cε i = T.epsJRing Cε i := by
        unfold Tower.TowerData.epsJRing Tower.TowerData.gaugeL Tower.TowerData.betaL
        rw [(hsc 1 hk1).2.2.1, (hsc 1 hk1).2.2.2.1, (hsc i hi).2.2.1, (hsc i hi).2.2.2.1]
      have htin : T.pl.tIn i ≤ T.pl.t k := by
        unfold Tower.TowerData.tIn; exact htle (i - 1) (by omega)
      exact rInputsRing_of_run_aux_jets T T' k hApl hmonoS _ _ i hi (hA.nodes i hi)
          htin heps s' hs0 h1
        (hD.jetsPrefix i hi s' ⟨by rw [← hti]; exact hs'.1, h1⟩)
    · exact (hrec s' ⟨h1.le, hs'.2⟩).1.2.2.2.2.1 i hi
  · intro i hi hik
    have hti : T'.pl.tIn i ≤ T'.pl.t i := by
      unfold Tower.TowerData.tIn
      exact hmono'.monotoneOn (by simp only [Set.mem_ofPred_eq]; omega)
          (by simpa using hik) (by omega)
    have h := (hrec s ⟨htks, le_rfl⟩).2.2.1 i hi hik
    exact rInputsRing_of_run_aux_Lnode T' Cg i _ _ _ hti h
  · rw [hB.t_zero]; exact (hrec s ⟨htks, le_rfl⟩).2.2.2.2.2.1
  · intro i hi hik
    have hti : T'.pl.tIn i ≤ T'.pl.t i := by
      unfold Tower.TowerData.tIn
      exact hmono'.monotoneOn (by simp only [Set.mem_ofPred_eq]; omega)
          (by simpa using hik) (by omega)
    have h := (hrec s ⟨htks, le_rfl⟩).2.2.2.2.1 i hi (by omega) (by exact Or.inl hik)
    exact rInputsRing_of_run_aux_Ljets T' Cg i _ _ _ hti h
  · exact (hrec s ⟨htks, le_rfl⟩).2.2.2.2.2.2.1
  · have h := Tower.abs10UpTo_of_sched T.pl Cε (k + 1) hD.abs10
    have heps : ∀ j, j ≤ k → T'.pl.epsJ Cε j = T.pl.epsJ Cε j := fun j hj ↦ by
      unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ Tower.TowerData.N; rw [hApl.base,
          (hApl.params j hj).1]
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨by rw [heps 0 (by omega)]; exact h0, fun j hj ↦ by
      rw [heps j (by omega)]; exact h1 j hj, ?_⟩
    rw [Finset.sum_congr rfl (fun j hj ↦ heps j (by have := Finset.mem_range.1 hj; omega))]
    exact h2
  · intro m hm hmk
    rw [(hsc m hmk).2.2.1, (hsc m hmk).2.2.2.1]
    exact (hD.absRing m hm hmk).2.1
  · obtain ⟨-, -, -, hG, hr1, hr2⟩ := hD.basesmall
    rw [(hsc 1 hD.hk).2.2.2.1]
    exact ⟨hr1, hr2, hG⟩
  · intro u hu
    exact hmu u ⟨by rw [← htk]; exact hu.1, hu.2⟩
  · intro s' hs'
    exact (hrec s' ⟨by rw [← htk]; exact hs'.1, hs'.2.le⟩).1.1
  · rw [htk]
    exact (hrec (T.pl.t k) ⟨le_rfl, htks⟩).1.1

/-- The Theorem R inputs force `κ_c > 0`. -/
theorem RInputsRing.prelim_aux_kpos {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) : 0 < κc :=
  H.state.1.toStateCore.kappa_pos

/-- The ring inputs of Theorem R give the shared core `RInputsCore` on the planar towers. -/
theorem RInputsRing.toCore {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    TowerEstimates.TowerData.RInputsCore T₀.pl T.pl k t := by
  obtain ⟨hψ, -, hrat, -, -, -, -, -, -, hρ, hς⟩ :=
    schedule_sizes_ring pde T Cg k H.state
  exact ⟨H.hk, H.state.1.toStateCore, fun i hi ↦ (H.run.1.pl.times i hi).1,
    fun m hm t' ht' ↦ (H.state.1.S4_grad m hm t' ht').1, hψ, hrat, hρ, hς, H.cls, H.weak⟩

/-- Under the Theorem R inputs the stage times agree with `T₀`, increase strictly, and `t_k ≤ t`. -/
theorem RInputsRing.prelim_aux_times {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    (∀ i, i ≤ k → T.pl.t i = T₀.pl.t i) ∧
    (∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j) ∧ T.pl.t k ≤ t ∧
      (∀ i j, i < j → j ≤ k → T.pl.t i < T.pl.t j) :=
  (RInputsRing.toCore H).prelim_aux_times

/-- Carried bounds of the finished layers during the stage: gradient ratio within
`[e^(-10⁻⁶), e^(0.123)]`, tilt at most `0.312 ψ₀`, clock in `[2.12, 2.467]` and gap in
`[0.1538 ψ₀, 0.312 ψ₀]`. -/
theorem RInputsRing.prelim_aux_carried {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ s ∈ Ico (T.pl.t k) t, ∀ m, m + 1 ≤ k →
      (Real.exp (-(1e-6 : ℝ)) ≤ T.pl.Agrad m s / T.pl.Aflat m ∧
        T.pl.Agrad m s / T.pl.Aflat m ≤ Real.exp 0.123) ∧
      T.pl.tauTilt m s ≤ 0.312 * T.pl.psi0 (m + 1) ∧ (1 ≤ m → 0 ≤ T.pl.tauTilt m s) ∧
      (2.12 ≤ T.pl.clock m s ∧ T.pl.clock m s ≤ 2.467) ∧
      (0.1538 * T.pl.psi0 (m + 1) ≤ T.pl.delta m s ∧ T.pl.delta m s ≤ 0.312 * T.pl.psi0 (m + 1)) :=
  (RInputsRing.toCore H).prelim_aux_carried

/-- After landing, the amplitude and wave vector of layer `m` do not vanish up to any time of the
stage. -/
theorem RInputsRing.prelim_aux_theta_ne {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : m + 1 ≤ k)
    (s : ℝ) (hs : s ∈ Ico (T.pl.t k) t) : ∀ u ∈ Icc (T.pl.t m) s, T.pl.Theta m u ≠ 0 ∧
    T.pl.xi m u ≠ 0 :=
  (RInputsRing.toCore H).prelim_aux_theta_ne m hm s hs

/-- Preliminary bounds of Theorem R during the stage: wave vectors and amplitudes do not vanish, the
tilt of layer `k` is 0 before the manoeuvre, and once it is at most `7·10⁻⁴ ψ₀` the angles lie in
`(0, π)` and the older tilts lie in `[0.153 ψ₀(k), 0.314 ψ₀(m + 1)]`. -/
theorem RInputsRing.prelim {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    (∀ m, 1 ≤ m → m ≤ k → 0 < T.pl.psi0 m ∧ T.pl.psi0 m ≤ 0.0069) ∧
    (∀ m, 1 ≤ m → m + 1 ≤ k → T.pl.psi0 (m + 1) ≤ 4.9e-4 * T.pl.psi0 m) ∧
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ k → T.pl.psi0 j ≤ T.pl.psi0 i) ∧
    (∀ m, m + 1 ≤ k → ∑ j ∈ Finset.Ico m k, T.pl.psi0 (j + 1) ≤ 1.001 * T.pl.psi0 (m + 1)) ∧
    ∀ s ∈ Ico (T.pl.t k) t,
      (∀ i, i ≤ k → T.pl.xiN i s ≠ 0 ∧ T.pl.xi i s ≠ 0 ∧ T.pl.Theta i s ≠ 0) ∧
      (s ≤ T.pl.manStart (k + 1) → T.pl.tauTilt k s = 0) ∧
      (|T.pl.tauTilt k s| ≤ 7e-4 * T.pl.psi0 k →
        (∀ m, m ≤ k → T.pl.phiAng m s ∈ Ioo 0 Real.pi ∧
          T.pl.phiAng m s = T.pl.tauTilt m s + Real.pi / 2 ∧
          T.pl.tauTilt m s = T.pl.tauTilt k s + ∑ j ∈ Finset.Ico m k, T.pl.delta j s) ∧
        (∀ m, m + 1 ≤ k → 0.153 * T.pl.psi0 k ≤ T.pl.tauTilt m s ∧
          T.pl.tauTilt m s ≤ 0.314 * T.pl.psi0 (m + 1))) :=
  (RInputsRing.toCore H).prelim

/-- Chain facts in a reduced state: older flat amplitudes sum to at most
`(1 + 2·10⁻⁵) A_flat(k - 1)`, `σ_{k-2} ≤ 10⁻⁵ σ_{k-1}`, `σ_{k-1}² = κ_c A_flat(k - 1)` and
`σ_{k-1} ≥ 316`. -/
theorem RInputsRing.leverWindow_aux_chain {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (Cg : ℝ → ℝ) (k : ℕ) (hk : 1 ≤ k) (hS : T.StateRed Cg k) :
    (∑ i ∈ Finset.range k, T.pl.Aflat i ≤ (1 + 2e-5) * T.pl.Aflat (k - 1)) ∧
    (∀ i, i + 1 ≤ k → T.pl.Aflat i ≤ T.pl.Aflat (k - 1)) ∧
    (2 ≤ k → T.pl.sigmaFlat (k - 2) ≤ 1e-5 * T.pl.sigmaFlat (k - 1)) ∧ 0 < T.pl.sigmaFlat (k - 1) ∧
    T.pl.sigmaFlat (k - 1) ^ 2 = κc * T.pl.Aflat (k - 1) ∧ 316 ≤ T.pl.sigmaFlat (k - 1) :=
  TowerEstimates.TowerData.aflat_chain_last T.pl k hk hS.toStateCore

end Tower
end EulerBlowup.Ring
