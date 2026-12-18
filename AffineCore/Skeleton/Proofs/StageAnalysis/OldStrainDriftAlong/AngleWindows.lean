/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets
import AffineCore.Skeleton.Framework.PlantFacts
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.HoldMassLetters
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.RecoverG
import AffineCore.Skeleton.Framework.StageAux.WedgePlanting
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainDriftAlong.AngleWindows.Drifts

/-!
# The angle windows along the stages

We prove the window of the angle `κ` and the parent's amplitude bound, and the cap on the summed
tilts. The linear drift of a gradient amplitude along the stage field (`e_aamp_drift_linear_mixed`,
`eA_parent_A_drift`) and the wedge identity for `κ` (`c3k_kappa_wedge`, `c3k_window_of_wedge`) give
the window `(1 - kKappa εs) sin s_{n+1} ≤ κ ≤ sin s_{n+1}` (`c3k_kappa_of`) and keep the gradient
ratio of the layer below within `kEpsA εs` of `1` (`c3k_parent_epsA`). Every landed layer has tilt
at most `3 Cϑ εs` (`c3t_tilt_cap`). The drifts of `Ω` and `ρ` and the window of `ϑ` are in
`AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainDriftAlong.AngleWindows.Drifts`.
-/

public section

noncomputable section
open Set

namespace AffineCore.StageAnalysis
namespace OldStrainDriftAlongStatement
open Skeleton.StageAux Protocol
open AffineCore.Protocol AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.CarriedDrift
open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGrowth AffineCore.Skeleton.StageAux.OldStrainState
  AffineCore.Skeleton.StageAux.CarriedDrift

/-- Linear drift of a gradient amplitude along a solution of the stage field. If on the interval the
vorticities of the layers `k ≤ i` are at most `B_k`, their gradients at most `Acap_k`, their angles
to layer `i` at most `Θ_k`, the ramps lie in `[0, 1]` and the covectors point upward, then
`|A_i(t) - A_i(a)|` is at most `(Acap_i Σ B_k Θ_k + (|A₀| + Σ Acap_k Θ_k) B_i) (t - a)`. The first
term bounds the strain on `|ζ_i|`, the second the change of `Θ_i` through
`e_mul_abs_acoef_le_mixed`. -/
private theorem e_aamp_drift_linear_mixed {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a c : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x) (i : Fin m)
    {B Acap Θ : Fin m → ℝ}
    (hB : ∀ t ∈ Ioo a c, ∀ k : Fin m, k ≤ i → |(x t).Omega k| ≤ B k)
    (hAcap : ∀ t ∈ Ioo a c, ∀ k : Fin m, k ≤ i → |Readings.Aamp P (x t) k| ≤ Acap k)
    (hθ : ∀ t ∈ Ioo a c, ∀ k : Fin m, k < i → |OldStrainState.thetaIdx P (x t) k i| ≤ Θ k)
    (hramp : ∀ y, 0 ≤ eta y ∧ eta y ≤ 1) (hN : 0 < P.Nlay i)
    (hζ : ∀ t ∈ Icc a c, Readings.zeta P (x t) i ≠ 0)
    (hchart : ∀ t ∈ Ioo a c, ∀ k : Fin m, k ≤ i → 0 < Readings.zeta P (x t) k 1) :
    ∀ t ∈ Icc a c, |Readings.Aamp P (x t) i - Readings.Aamp P (x a) i| ≤
      (Acap i * (∑ k : Fin m, if k < i then B k * Θ k else 0) +
        (|P.A0| + ∑ k : Fin m, if k < i then Acap k * Θ k else 0) * B i) * (t - a) := by
  have hdet : ∀ s ∈ Icc a c, Mat2.det ((x s).M i) ≠ 0 := fun s hs ↦
    Readings.det_ne_zero_of_zeta_ne_zero P (x s) i (hζ s hs)
  have hcont : ContinuousOn (fun s ↦ Readings.Aamp P (x s) i) (Icc a c) := by
    unfold Readings.Aamp
    exact ((Along.continuousOn_norm_zeta hx i hdet).const_smul (P.Nlay i)).mul
        (Along.continuousOn_Pamp hx i)
      |>.congr (fun s _ ↦ by simp [smul_eq_mul])
  have hder : ∀ t ∈ Ioo a c, HasDerivAt (fun s ↦ Readings.Aamp P (x s) i)
      (P.Nlay i * (‖Readings.zeta P (x t) i‖ *
        -(∑ k : Fin m, if k < i then
            Readings.ramp eta P t k * (x t).Omega k *
              (inner ℝ (Readings.ehat P (x t) k) (Readings.ehat P (x t) i) *
                inner ℝ (Mat2.perp (Readings.ehat P (x t) k)) (Readings.ehat P (x t) i))
          else 0)) * Readings.Pamp (x t) i +
        P.Nlay i * ‖Readings.zeta P (x t) i‖ *
                -(Readings.acoef eta P t (x t) i * (x t).Omega i)) t := by
    intro t ht
    have htI : t ∈ Icc a c := ⟨ht.1.le, ht.2.le⟩
    have hρ := Along.hasDerivAt_rho_ehat hx ht i (hζ t htI)
    have hn : HasDerivAt (fun s ↦ ‖Readings.zeta P (x s) i‖)
        (‖Readings.zeta P (x t) i‖ *
          -(∑ k : Fin m, if k < i then
              Readings.ramp eta P t k * (x t).Omega k *
                (inner ℝ (Readings.ehat P (x t) k) (Readings.ehat P (x t) i) *
                  inner ℝ (Mat2.perp (Readings.ehat P (x t) k)) (Readings.ehat P (x t) i))
            else 0)) t := by
      have h := hρ.exp
      rw [← RecoverG.Readings.norm_zeta_eq_exp_rho P (x t) i (hζ t htI)] at h
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact RecoverG.Readings.norm_zeta_eq_exp_rho P (x s) i (hζ s ⟨hs.1.le, hs.2.le⟩)
    exact (hn.const_mul (P.Nlay i)).mul (Along.hasDerivAt_Pamp hx ht i)
  have hrate : ∀ t ∈ Ioo a c,
      |P.Nlay i * (‖Readings.zeta P (x t) i‖ *
        -(∑ k : Fin m, if k < i then
            Readings.ramp eta P t k * (x t).Omega k *
              (inner ℝ (Readings.ehat P (x t) k) (Readings.ehat P (x t) i) *
                inner ℝ (Mat2.perp (Readings.ehat P (x t) k)) (Readings.ehat P (x t) i))
          else 0)) * Readings.Pamp (x t) i +
        P.Nlay i * ‖Readings.zeta P (x t) i‖ * -(Readings.acoef eta P t (x t) i * (x t).Omega i)| ≤
      Acap i * (∑ k : Fin m, if k < i then B k * Θ k else 0) +
        (|P.A0| + ∑ k : Fin m, if k < i then Acap k * Θ k else 0) * B i := by
    intro t ht
    have htI : t ∈ Icc a c := ⟨ht.1.le, ht.2.le⟩
    have hζt := hζ t htI
    have hz : 0 < ‖Readings.zeta P (x t) i‖ := norm_pos_iff.2 hζt
    have hS := OldStrainState.abs_rhoSum_le eta P t (x t) i (Wb := fun _ ↦ 1) (B := B) (Θ := Θ)
      (hchart t ht i le_rfl) (fun k hk ↦ hchart t ht k hk.le)
      (fun k _ ↦ CarriedDrift.c3_abs_ramp_le_one hramp P t k) (fun k hk ↦ hB t ht k hk.le)
        (fun k hk ↦ hθ t ht k hk)
    have hS' : (∑ k : Fin m, if k < i then (1 : ℝ) * B k * Θ k else 0) =
        ∑ k : Fin m, if k < i then B k * Θ k else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [hS'] at hS
    have hpart1 : |P.Nlay i * (‖Readings.zeta P (x t) i‖ *
        -(∑ k : Fin m, if k < i then
            Readings.ramp eta P t k * (x t).Omega k *
              (inner ℝ (Readings.ehat P (x t) k) (Readings.ehat P (x t) i) *
                inner ℝ (Mat2.perp (Readings.ehat P (x t) k)) (Readings.ehat P (x t) i))
          else 0)) * Readings.Pamp (x t) i| ≤ Acap i * ∑ k : Fin m, if k <
                i then B k * Θ k else 0 := by
      have hre : P.Nlay i * (‖Readings.zeta P (x t) i‖ *
          -(∑ k : Fin m, if k < i then
              Readings.ramp eta P t k * (x t).Omega k *
                (inner ℝ (Readings.ehat P (x t) k) (Readings.ehat P (x t) i) *
                  inner ℝ (Mat2.perp (Readings.ehat P (x t) k)) (Readings.ehat P (x t) i))
            else 0)) * Readings.Pamp (x t) i =
          Readings.Aamp P (x t) i *
            -(∑ k : Fin m, if k < i then
                Readings.ramp eta P t k * (x t).Omega k *
                  (inner ℝ (Readings.ehat P (x t) k) (Readings.ehat P (x t) i) *
                    inner ℝ (Mat2.perp (Readings.ehat P (x t) k)) (Readings.ehat P (x t) i))
              else 0) := by
        unfold Readings.Aamp
        ring
      rw [hre, abs_mul, abs_neg]
      exact mul_le_mul (hAcap t ht i le_rfl) hS (abs_nonneg _)
          ((abs_nonneg _).trans (hAcap t ht i le_rfl))
    have hpart2 : |P.Nlay i * ‖Readings.zeta P (x t) i‖ *
        -(Readings.acoef eta P t (x t) i * (x t).Omega i)| ≤
        (|P.A0| + ∑ k : Fin m, if k < i then Acap k * Θ k else 0) * B i := by
      rw [abs_mul, abs_neg, abs_of_pos (mul_pos hN hz), abs_mul, ← mul_assoc]
      have ha := e_mul_abs_acoef_le_mixed eta P t (x t) i hN (fun k hk ↦ hchart t ht k hk)
      have hcap : |P.A0| + ∑ k : Fin m, (if k < i then
          |Readings.ramp eta P t k| * |Readings.Aamp P (x t) k| * |OldStrainState.thetaIdx P
              (x t) k i| else 0) ≤
          |P.A0| + ∑ k : Fin m, if k < i then Acap k * Θ k else 0 := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
        by_cases hk : k < i
        · rw [ite_eq_left hk, ite_eq_left hk]
          calc |Readings.ramp eta P t k| * |Readings.Aamp P (x t) k| *
                |OldStrainState.thetaIdx P (x t) k i|
              ≤ 1 * Acap k * Θ k :=
                mul_le_mul (mul_le_mul (CarriedDrift.c3_abs_ramp_le_one hramp P t k)
                  (hAcap t ht k hk.le) (abs_nonneg _) zero_le_one) (hθ t ht k hk) (abs_nonneg _)
                  (by rw [one_mul]; exact (abs_nonneg _).trans (hAcap t ht k hk.le))
            _ = Acap k * Θ k := by ring
        · rw [ite_eq_right hk, ite_eq_right hk]
      have hcap0 : 0 ≤ |P.A0| + ∑ k : Fin m, if k < i then Acap k * Θ k else 0 :=
        le_trans (mul_nonneg (mul_nonneg hN.le (norm_nonneg _)) (abs_nonneg _)) (ha.trans hcap)
      exact mul_le_mul (ha.trans hcap) (hB t ht i le_rfl) (abs_nonneg _) hcap0
    exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
  exact RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hcont hder hrate

namespace FullCtx

/-- `1 ≤ CWall`, from the smallness condition on the window of all vorticities. -/
theorem eA_one_le_CWall (Q : FullCtx) : 1 ≤ Q.W.CWall := by
  have h := Q.hsmall.omegaAll_window
  have := Q.hP.cLam_pos
  have := Q.hL.kOmegaPrev_pos
  have := Q.hεs
  nlinarith

/-- The angle cap of a full context, the sum of `2 Cϑ s_{l+1}` over `k < l ≤ i`. -/
def eAThetaCap (Q : FullCtx) (k i : Fin (Q.n + 1)) : ℝ :=
  ∑ l : Fin (Q.n + 1), if k < l ∧
    l ≤ i then 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0

/-- The angle cap of the recovery context is `eAThetaCap`, by definition. -/
private theorem eA_thetaCap_eq (Q : FullCtx) (k i : Fin (Q.n + 1)) : Q.toRec.eThetaCap k i =
    Q.eAThetaCap k i := rfl

/-- Linear drift of the gradient of the layer below, layer `n - 1` of the curve. On
`[t_in(n + 1), c]` it moves from its planting value by at most `(1 + 2ε) σ_n²` times the strain cap
of the older layers plus `(|A₀| + Σ (1 + 2ε) σ_{k+1}² cap_k)` times its vorticity cap
`2 (CWall + ε) σ_n`, per unit time. The caps come from `BootBB1` for the layer below and from
`BootBB2` for the older layers, and `e_aamp_drift_linear_mixed` does the integration. -/
private theorem eA_parent_A_drift (Q : FullCtx) :
    ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c,
      |Readings.Aamp Q.Sn.P (Q.x t) ⟨Q.n - 1, by have := Q.one_le; omega⟩ -
          Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) ⟨Q.n - 1, by have := Q.one_le; omega⟩| ≤
        ((1 + 2 * Q.eps) * Q.c3S.sigma Q.n ^ 2 *
            (∑ k : Fin (Q.n + 1), if k < ⟨Q.n - 1, by have := Q.one_le; omega⟩ then
              2 * Q.W.CW * Q.c3S.sigma (k.val + 1) * Q.eAThetaCap k ⟨Q.n - 1,
                  by have := Q.one_le; omega⟩ else 0) +
          (|Q.Sn.P.A0| + ∑ k : Fin (Q.n + 1), if k < ⟨Q.n - 1, by have := Q.one_le; omega⟩ then
              (1 + 2 * Q.eps) * Q.c3S.sigma (k.val + 1) ^ 2 * Q.eAThetaCap k ⟨Q.n - 1,
                  by have := Q.one_le; omega⟩ else 0) *
            (2 * (Q.W.CWall + Q.eps) * Q.c3S.sigma Q.n)) *
        (t - Q.c3S.tIn (Q.n + 1)) := by
  intro t ht
  have hn := Q.one_le
  have hpn : Q.n - 1 < Q.n + 1 := by omega
  set p : Fin (Q.n + 1) := ⟨Q.n - 1, hpn⟩ with hp
  have hpv : p.val + 1 = Q.n := by simp [hp]; omega
  have hσn : 0 < Q.c3S.sigma Q.n := by have := Q.toRec.e_sigma_pos Q.n le_rfl; exact this
  have hσn2 : 0 < Q.c3S.sigma Q.n ^ 2 := pow_pos hσn 2
  have hε : Q.eps ≤ 1 / 4 := Q.toRec.e_eps_le
  have hε0 := Q.hε
  have hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.toRec.n →
      0 < Q.toRec.c3S.sTilt Q.toRec.P Q.toRec.N1 Q.toRec.k q :=
    fun q h2 hq ↦ (c3s_sTilt Q.hH Q.hsched q h2 (by rw [toRec_n] at hq; omega)).1
  have hB1 : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c,
      |(Q.x s).Omega p| ≤ 2 * (Q.W.CWall + Q.eps) * Q.c3S.sigma Q.n ∧
      |Readings.Aamp Q.Sn.P (Q.x s) p| ≤ (1 + 2 * Q.eps) * Q.c3S.sigma Q.n ^ 2 := by
    intro s hs
    have h1 := Q.bootB1_at hs
    have h2 := Q.bootB2_at hs
    obtain ⟨-, -, -, -, hΩlo, hΩhi, -, -, -⟩ := h1
    have hA := h2.2.2
    rw [show Q.n + 1 - 1 = p.val + 1 by omega] at hΩlo hΩhi hA
    have eΩ : Q.c3R.Omega (p.val + 1) s = (Q.x s).Omega p := Q.toRec.R_Omega p s
    have eσ : Q.c3R.sigma (p.val + 1) = Q.c3S.sigma Q.n := by rw [Q.R_sigma, hpv]
    have eA : Q.c3R.Aamp Q.P Q.N1 (p.val + 1) s = Readings.Aamp Q.Sn.P (Q.x s) p :=
      Q.toRec.R_Aamp p s
    rw [eΩ, eσ] at hΩlo hΩhi
    rw [eA, eσ] at hA
    obtain ⟨hAlo, hAhi⟩ := hA
    change 1 - 2 * Q.eps ≤ Readings.Aamp Q.Sn.P (Q.x s) p / Q.c3S.sigma Q.n ^ 2 at hAlo
    change Readings.Aamp Q.Sn.P (Q.x s) p / Q.c3S.sigma Q.n ^ 2 ≤ 1 + 2 * Q.eps at hAhi
    have hApos : 0 < Readings.Aamp Q.Sn.P (Q.x s) p :=
      lt_of_lt_of_le (mul_pos (by linarith) hσn2) ((le_div_iff₀ hσn2).1 hAlo)
    have hCWall := Q.eA_one_le_CWall
    have hAhi' := (div_le_iff₀ hσn2).1 hAhi
    exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by linarith, hAhi'⟩⟩
  have hOld : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ k : Fin (Q.n + 1), k < p →
      |(Q.x s).Omega k| ≤ 2 * Q.W.CW * Q.c3S.sigma (k.val + 1) ∧
      |Readings.Aamp Q.Sn.P (Q.x s) k| ≤ (1 + 2 * Q.eps) * Q.c3S.sigma (k.val + 1) ^ 2 := by
    intro s hs k hk
    have hkn : k.val + 2 ≤ Q.n := by have := Fin.lt_def.1 hk; simp [hp] at this; omega
    have hb := Q.toRec.box_old hs k hkn
    simp only [toRec_W, toRec_S, toRec_x, toRec_Sn, toRec_eps] at hb
    have hσ : 0 < Q.c3S.sigma (k.val + 1) :=
      Q.toRec.e_sigma_pos (k.val + 1) (by change k.val + 1 ≤ Q.n; omega)
    have hσ2 : 0 < Q.c3S.sigma (k.val + 1) ^ 2 := pow_pos hσ 2
    have hlo : 0 ≤ 1 / 2 * Q.W.cW * Q.c3S.sigma (k.val + 1) := by have := Q.hW.cW_pos; positivity
    have hApos : 0 < Readings.Aamp Q.Sn.P (Q.x s) k :=
      lt_of_lt_of_le (mul_pos (by linarith) hσ2) ((le_div_iff₀ hσ2).1 hb.2.2.1)
    have hCW0 : 0 ≤ 2 * Q.W.CW * Q.c3S.sigma (k.val + 1) := by linarith
    have hAc0 : 0 ≤ (1 + 2 * Q.eps) * Q.c3S.sigma (k.val + 1) ^ 2 := by positivity
    refine ⟨abs_le.2 ⟨le_trans (neg_nonpos.2 hCW0) (hlo.trans hb.1), hb.2.1⟩,
      abs_le.2 ⟨le_trans (neg_nonpos.2 hAc0) hApos.le, (div_le_iff₀ hσ2).1 hb.2.2.2⟩⟩
  have hchart : ∀ s ∈ Ioo (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ k : Fin (Q.n + 1), k ≤ p →
      0 < Readings.zeta Q.Sn.P (Q.x s) k 1 := fun s hs k hk ↦
    Q.c3_charts s (Ioo_subset_Icc_self hs) k (by have := Fin.le_def.1 hk; simp [hp] at this; omega)
  have hθ : ∀ s ∈ Ioo (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ k : Fin (Q.n + 1), k < p →
      |OldStrainState.thetaIdx Q.Sn.P (Q.x s) k p| ≤ Q.eAThetaCap k p := by
    intro s hs k hk
    have h := (Q.toRec.e_thetaIdx_window hsq (Ioo_subset_Icc_self hs) k p hk.le
      (by change p.val + 1 ≤ Q.n; omega)).2
    rw [eA_thetaCap_eq] at h
    exact h
  have hN : 0 < Q.Sn.P.Nlay p := by
    have h := Q.toRec.Sn_Nlay p
    rw [toRec_Sn, toRec_P, toRec_N1] at h
    rw [h]
    exact lt_trans one_pos (c3s_one_lt_N Q.hH Q.hsched (p.val + 1) (by omega) (by omega))
  have hζ : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, Readings.zeta Q.Sn.P (Q.x s) p ≠ 0 :=
    fun s hs ↦ Q.toRec.c3_zeta_ne_zero hs p
  have heta : ∀ y, 0 ≤ Q.c3pd.pr.eta y ∧ Q.c3pd.pr.eta y ≤ 1 := Q.toRec.e_eta_mem
  have hdrift := e_aamp_drift_linear_mixed Q.toRec.hx' p
    (B := fun k ↦
      if k <
      p then 2 * Q.W.CW * Q.c3S.sigma (k.val + 1) else 2 * (Q.W.CWall + Q.eps) * Q.c3S.sigma Q.n)
    (Acap := fun k ↦ (1 + 2 * Q.eps) * Q.c3S.sigma (k.val + 1) ^ 2)
    (Θ := fun k ↦ Q.eAThetaCap k p)
    (fun s hs k hk ↦ by
      rcases lt_or_eq_of_le hk with hlt | heq
      · simp only [ite_eq_left hlt]; exact (hOld s (Ioo_subset_Icc_self hs) k hlt).1
      · rw [ite_eq_right (not_lt.2 heq.ge), heq]; exact (hB1 s (Ioo_subset_Icc_self hs)).1)
    (fun s hs k hk ↦ by
      rcases lt_or_eq_of_le hk with hlt | heq
      · exact (hOld s (Ioo_subset_Icc_self hs) k hlt).2
      · rw [heq]
        have h := (hB1 s (Ioo_subset_Icc_self hs)).2
        have e : Q.c3S.sigma (p.val + 1) = Q.c3S.sigma Q.n := by rw [hpv]
        change |Readings.Aamp Q.Sn.P (Q.x s) p| ≤ (1 + 2 * Q.eps) * Q.c3S.sigma (p.val + 1) ^ 2
        rw [e]
        exact h)
    hθ heta hN hζ hchart t ht
  refine hdrift.trans (le_of_eq ?_)
  have hsum1 : (∑ k : Fin (Q.n + 1), if k < p then
      (if k <
          p then
          2 * Q.W.CW * Q.c3S.sigma (k.val + 1) else 2 * (Q.W.CWall + Q.eps) * Q.c3S.sigma Q.n) *
        Q.eAThetaCap k p else 0) =
      ∑ k : Fin (Q.n + 1), if k <
          p then 2 * Q.W.CW * Q.c3S.sigma (k.val + 1) * Q.eAThetaCap k p else 0 := by
    grind
  have e : Q.c3S.sigma (p.val + 1) = Q.c3S.sigma Q.n := by rw [hpv]
  change ((1 + 2 * Q.eps) * Q.c3S.sigma (p.val + 1) ^ 2 * (∑ k : Fin (Q.n + 1), if k < p then
      (if k <
          p then
          2 * Q.W.CW * Q.c3S.sigma (k.val + 1) else 2 * (Q.W.CWall + Q.eps) * Q.c3S.sigma Q.n) *
        Q.eAThetaCap k p else 0) +
      (|Q.Sn.P.A0| + ∑ k : Fin (Q.n + 1), if k <
          p then (1 + 2 * Q.eps) * Q.c3S.sigma (k.val + 1) ^ 2 * Q.eAThetaCap k p else 0) *
        (if p <
          p then
          2 * Q.W.CW * Q.c3S.sigma (p.val + 1) else 2 * (Q.W.CWall + Q.eps) * Q.c3S.sigma Q.n)) *
      (t - Q.c3S.tIn (Q.n + 1)) = _
  rw [hsum1, e, ite_eq_right (lt_irrefl p)]

end FullCtx

section Kappa

open Skeleton Skeleton.StageAux.BoxesGeneric

/-- The newest layer of stage `j ≥ 1` is planted with covector the unit vector at the tilt angle of
the stage inputs. It is the starting value of the wedge identity in `c3k_kappa_of`. -/
private theorem c3k_top_zeta (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j) :
    Readings.zeta (Readout.stageSetup pd j).P (Readout.stageSetup pd j).x0 (Fin.last j) =
      Mat2.unitAt (Readout.stageSetup pd j).inp.sAngle := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Protocol.stageSetup_succ]
  exact (Protocol.setupFrom_x0_top pd.pr pd.schedule _).2.2.1

/-- In the readout of a curve, `κ` of the newest layer is `|ζ_top|` times the sine of the angle
between the tilts of the newest layer and of the layer below, when `ζ_top ≠ 0`. It rewrites `κ` in
`c3k_kappa_wedge`. -/
theorem c3k_kappa_eq (fr : CurveFrame) {n : ℕ} (Pl : Planting (n + 1)) (X : ℝ → StageState (n + 1))
    (hn : 1 ≤ n) (t : ℝ) (hz : Readings.zeta Pl (X t) (Fin.last n) ≠ 0) :
    kappa (readoutOfCurve fr Pl X) (n + 1) t =
      ‖Readings.zeta Pl (X t) (Fin.last n)‖ *
        Real.sin (Real.arcsin (Readings.ehat Pl (X t) (Fin.last n) 0) -
          Real.arcsin (Readings.ehat Pl (X t) ⟨n - 1, by omega⟩ 0)) := by
  unfold kappa SkeletonReadout.rho SkeletonReadout.vartheta SkeletonReadout.tilt
  have ez : (readoutOfCurve fr Pl X).zeta (n + 1) t = Readings.zeta Pl (X t) (Fin.last n) := by
    have h := readoutOfCurve_zeta fr Pl X (fun _ ↦ 0) (Fin.last n) t
    simp only [Fin.val_last] at h; exact h
  have eT : (readoutOfCurve fr Pl X).phi (n + 1) t =
      Real.arcsin (Readings.ehat Pl (X t) (Fin.last n) 0) := by
    have h := readoutOfCurve_phi fr Pl X (fun _ ↦ 0) (Fin.last n) t
    simp only [Fin.val_last] at h; exact h
  have eP : (readoutOfCurve fr Pl X).phi (n + 1 - 1) t =
      Real.arcsin (Readings.ehat Pl (X t) ⟨n - 1, by omega⟩ 0) := by
    have h := readoutOfCurve_phi fr Pl X (fun _ ↦ 0) ⟨n - 1, by omega⟩ t
    rw [show n + 1 - 1 = n - 1 + 1 from by omega]; exact h
  rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega), ez, eT, eP,
      Real.exp_log (norm_pos_iff.2 hz)]

/-- The wedge identity for `κ`. Along a solution on which the two newest flow maps stay invertible
and both covectors point upward, if the layer below starts flat, `ζ(0) = 0`, and the newest covector
starts as the unit vector at angle `s`, then `κ(t) |ζ_{n-1}(t)| = sin s |ζ_{n-1}(a)|` at every
time. -/
private theorem c3k_kappa_wedge {n : ℕ} (hn : 1 ≤ n) {eta : ℝ → ℝ} {Pl : Planting (n + 1)}
    {u : ℝ → StageState (n + 1) → ℝ} {U : Set (StageState (n + 1))} {a b s : ℝ}
    {X : ℝ → StageState (n + 1)}
    (fr : CurveFrame) (hX : ODE.SolvesOn (StageField.fieldWith eta Pl u) U a b X)
    (hdetP : ∀ t ∈ Icc a b, Mat2.det ((X t).M ⟨n - 1, by omega⟩) ≠ 0)
    (hdetT : ∀ t ∈ Icc a b, Mat2.det ((X t).M (Fin.last n)) ≠ 0)
    (hP2 : ∀ t ∈ Icc a b, 0 < Readings.zeta Pl (X t) ⟨n - 1, by omega⟩ 1)
    (hT2 : ∀ t ∈ Icc a b, 0 < Readings.zeta Pl (X t) (Fin.last n) 1)
    (hz1 : Readings.zeta Pl (X a) ⟨n - 1, by omega⟩ 0 = 0)
    (hζT : Readings.zeta Pl (X a) (Fin.last n) = Mat2.unitAt s) :
    ∀ t ∈ Icc a b,
      kappa (readoutOfCurve fr Pl X) (n + 1) t * ‖Readings.zeta Pl (X t) ⟨n - 1, by omega⟩‖ =
        Real.sin s * ‖Readings.zeta Pl (X a) ⟨n - 1, by omega⟩‖ := by
  intro t ht
  have hzT : Readings.zeta Pl (X t) (Fin.last n) ≠ 0 := fun h ↦ by
    have := hT2 t ht; rw [h] at this; simp at this
  rw [c3k_kappa_eq fr Pl X hn t hzT]
  exact WedgePlanting.wedge_eq_planting_of_solvesOn hX ⟨n - 1, by omega⟩ (Fin.last n)
      (by simp; omega)
    hdetP hdetT hP2 hT2 hz1 hζT t ht

/-- Scalar step of the `κ` window: if `κ e^ρ = κ₀ e^{ρ₀}`, `κ₀ ≥ 0` and `ρ₀ ≤ ρ ≤ ρ₀ + K`, then
`(1 - K) κ₀ ≤ κ ≤ κ₀`. It turns the wedge identity into the `κ` window in `c3k_kappa_of`. -/
private theorem c3k_window_of_wedge {κ κ0 ρ ρ0 K : ℝ} (hw : κ * Real.exp ρ = κ0 * Real.exp ρ0)
    (hκ0 : 0 ≤ κ0) (hlo : ρ0 ≤ ρ) (hhi : ρ - ρ0 ≤ K) : (1 - K) * κ0 ≤ κ ∧ κ ≤ κ0 := by
  have hexp : κ = κ0 * Real.exp (-(ρ - ρ0)) := by
    field_simp
    rw [Real.exp_neg, Real.exp_sub]
    field_simp
    linarith [hw]
  rw [hexp]
  constructor
  · have h2 : 1 - (ρ - ρ0) ≤ Real.exp (-(ρ - ρ0)) := by
      have := Real.add_one_le_exp (-(ρ - ρ0)); linarith
    nlinarith
  · have h3 : Real.exp (-(ρ - ρ0)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith

namespace RecCtx

/-- `log |ζ|` of the layer below moves from its planting value by at most its rate cap `dRhoRate`
per unit time along the curve. It bounds the growth of `|ζ|` in `c3k_kappa_of`. -/
private theorem c3k_rho_drift_parent (Q : RecCtx)
    (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (hchart : ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ k : Fin (Q.n + 1), k.val + 1 ≤ Q.n →
      0 < Readings.zeta Q.Sn.P (Q.x t) k 1)
    {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    |Readings.rho Q.Sn.P (Q.x t) ⟨Q.n - 1, by omega⟩ -
        Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) ⟨Q.n - 1, by omega⟩| ≤
      Q.dRhoRate ⟨Q.n - 1, by omega⟩ * (t - Q.c3S.tIn (Q.n + 1)) := by
  have h1 := Q.one_le
  have hΩ : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ k : Fin (Q.n + 1), k <
      (⟨Q.n - 1, by omega⟩ : Fin (Q.n + 1)) →
      |(Q.x s).Omega k| ≤ 2 * Q.W.CW * Q.c3S.sigma (k.val + 1) := by
    intro s hs k hk
    have hk2 : k.val + 2 ≤ Q.n := by have := Fin.lt_def.1 hk; simp at this; omega
    obtain ⟨hlo, hhi, -, -⟩ := Q.box_old hs k hk2
    have hσ := (Q.e_sigma_pos (k.val + 1) (by omega)).le
    have hcW := Q.hW.cW_pos
    rw [abs_le]; exact ⟨by nlinarith, hhi⟩
  exact RecoverGParentCore.rho_drift_abs_le_along Q.hx' ⟨Q.n - 1, by omega⟩ (fun s hs ↦
      Q.c3_zeta_ne_zero hs _)
    (fun s hs ↦ Q.chart_top_two (Ioo_subset_Icc_self hs) _ (by simp; omega))
    (fun s hs k hk ↦ hchart s (Ioo_subset_Icc_self hs) k
      (by have := Fin.lt_def.1 hk; simp at this; omega))
    (Wb := fun _ ↦ (1 : ℝ)) (B := fun k ↦ 2 * Q.W.CW * Q.c3S.sigma (k.val + 1))
    (Θ := fun k ↦ Q.eThetaCap k ⟨Q.n - 1, by omega⟩)
    (fun s _ k _ ↦ CarriedDrift.c3_abs_ramp_le_one Q.e_eta_mem Q.Sn.P s k)
    (fun s hs k hk ↦ hΩ s (Ioo_subset_Icc_self hs) k hk)
    (fun s hs k hk ↦
      (Q.e_thetaIdx_window hsq (Ioo_subset_Icc_self hs) k ⟨Q.n - 1, by omega⟩
        hk.le (by simp; omega)).2) ht

end RecCtx

/-- The rate cap `dRhoRate i` of a landed layer is at most `5 CW Cϑ σ_i s_{i+1}`. -/
private theorem RecCtx.c3k_rho_dom_explicit (Q : RecCtx) (i : Fin (Q.n + 1))
    (hi : i.val + 1 ≤ Q.n) :
    Q.dRhoRate i ≤ 5 * (Q.W.CW * Q.W.Cvth) *
      (Q.c3S.sigma i.val * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1)) :=
  c3k_rho_dom5 Q.hH Q.hsched Q.hW Q.hDom Q.hP Q.hεs Q.hsmall i hi

namespace RecCtx

/-- The `κ` clause of part (d): along the curve, `(1 - kKappa εs) sin s_{n+1} ≤ κ ≤ sin s_{n+1}`.
The wedge identity `c3k_kappa_wedge` ties `κ` to `|ζ|` of the layer below, which does not decrease
(`e_rho_family`) and grows in `log` by at most `kKappa εs` over a stage of length `2 CS / σ_{n-1}`,
by `c3k_rho_dom_explicit` and the dominations of `kE23` and `kKappa`. -/
theorem c3k_kappa_of (Q : RecCtx) (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (hchart : ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ k : Fin (Q.n + 1), k.val + 1 ≤ Q.n →
      0 < Readings.zeta Q.Sn.P (Q.x t) k 1)
    (hang : ∀ k i : Fin (Q.n + 1), k < i → i.val + 1 ≤ Q.n → Q.eThetaCap k i ≤ Real.pi / 2)
    (hdom : ∀ i : Fin (Q.n + 1), i.val + 1 ≤ Q.n →
      (∑ k : Fin (Q.n + 1), if k < i then
          (1 : ℝ) * (2 * Q.W.CW * Q.c3S.sigma (k.val + 1)) * Q.eThetaCap k i else 0) ≤
        Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) * Q.c3S.sigma i.val)
    {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    (1 - Q.L.kKappa * Q.epsS) * sinTilt Q.P Q.N1 Q.k Q.c3S (Q.n + 1) ≤ kappa Q.c3R (Q.n + 1) t ∧
      kappa Q.c3R (Q.n + 1) t ≤ sinTilt Q.P Q.N1 Q.k Q.c3S (Q.n + 1) := by
  have h1 := Q.one_le
  have hH := Q.hH
  have hsched := Q.hsched
  have hW := Q.hW
  have hdet : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ i : Fin (Q.n + 1),
      Mat2.det ((Q.x s).M i) ≠ 0 :=
    fun s hs i ↦ (Q.c3_thNonneg.det.trans_lt (Q.hx.mem s hs i).1).ne'
  have hz1 : Readings.zeta Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) ⟨Q.n - 1, by omega⟩ 0 = 0 := by
    rw [Q.zeta_tIn]
    have h := Q.hHyp.land_zeta1
    rw [show (⟨Q.n - 1, by omega⟩ : Fin (Q.n + 1)).val + 1 = Q.n + 1 - 1 from by simp; omega]
    exact h
  have hζT : Readings.zeta Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) (Fin.last Q.n) =
      Mat2.unitAt Q.Sn.inp.sAngle := by
    have e : Q.x (Q.c3S.tIn (Q.n + 1)) = Q.Sn.x0 := Q.hx0
    rw [e]; exact c3k_top_zeta Q.c3pd Q.n h1
  have hw := c3k_kappa_wedge h1 (Protocol.frameOf Q.P Q.c3pd) Q.hx'
    (fun s hs ↦ hdet s hs _) (fun s hs ↦ hdet s hs _)
    (fun s hs ↦ Q.chart_top_two hs _ (by simp; omega)) (fun s hs ↦ Q.chart_top_two hs _ (by simp))
    hz1 hζT t ht
  have hzP : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c,
      Readings.zeta Q.Sn.P (Q.x s) ⟨Q.n - 1, by omega⟩ ≠ 0 :=
    fun s hs ↦ Q.c3_zeta_ne_zero hs _
  have htin : Q.c3S.tIn (Q.n + 1) ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c := ⟨le_rfl, Q.htinc⟩
  have erho : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c,
      ‖Readings.zeta Q.Sn.P (Q.x s) ⟨Q.n - 1, by omega⟩‖ =
      Real.exp (Readings.rho Q.Sn.P (Q.x s) ⟨Q.n - 1, by omega⟩) := by
    intro s hs; unfold Readings.rho; rw [Real.exp_log (norm_pos_iff.2 (hzP s hs))]
  rw [erho t ht, erho _ htin] at hw
  have hs_eq : Q.Sn.inp.sAngle = Q.c3S.sTilt Q.P Q.N1 Q.k (Q.n + 1) := by
    unfold c3S Sn c3pd; rw [c3v_S_sTilt_succ]; rfl
  rw [hs_eq] at hw
  change kappa Q.c3R (Q.n + 1) t * _ = sinTilt Q.P Q.N1 Q.k Q.c3S (Q.n + 1) * _ at hw
  have hκ0 : 0 ≤ sinTilt Q.P Q.N1 Q.k Q.c3S (Q.n + 1) := by
    unfold sinTilt
    obtain ⟨hs0, hs1⟩ := c3s_sTilt hH hsched (Q.n + 1) (by omega) le_rfl
    have hs0' : 0 < Q.c3S.sTilt Q.P Q.N1 Q.k (Q.n + 1) := hs0
    have hs1' : Q.c3S.sTilt Q.P Q.N1 Q.k (Q.n + 1) ≤ Q.epsS := hs1
    have hε := StageAnalysis.OldStrainDriftStatement.c3s_epss_le Q.hsmall Q.hεle
    exact Real.sin_nonneg_of_nonneg_of_le_pi hs0'.le (by linarith [Real.pi_gt_three])
  have hρ := Q.e_rho_family hsq (fun s hs k hk ↦ hchart s (Ioo_subset_Icc_self hs) k hk) hang hdom
  have hdrift := Q.c3k_rho_drift_parent hsq hchart ht
  have hrate := Q.c3k_rho_dom_explicit ⟨Q.n - 1, by omega⟩ (by simp; omega)
  have hp : (⟨Q.n - 1, by omega⟩ : Fin (Q.n + 1)).val = Q.n - 1 := rfl
  rw [hp, show Q.n - 1 + 1 = Q.n from by omega] at hrate
  have hval : (⟨Q.n - 1, by omega⟩ : Fin (Q.n + 1)).val + 1 = Q.n := by simp; omega
  have hρ0 : Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) ⟨Q.n - 1, by omega⟩ ≤
      Readings.rho Q.Sn.P (Q.x t) ⟨Q.n - 1, by omega⟩ := by
    have h := (hρ t ht Q.n h1 le_rfl).1
    have e1 : Q.c3R.rho Q.n t = Readings.rho Q.Sn.P (Q.x t) ⟨Q.n - 1, by omega⟩ := by
      have := Q.R_rho ⟨Q.n - 1, by omega⟩ t; rwa [hval] at this
    have e2 : Q.c3S.rho Q.n (Q.c3S.tIn (Q.n + 1)) =
        Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) ⟨Q.n - 1, by omega⟩ := by
      have := Q.x_tIn_rho ⟨Q.n - 1, by omega⟩; rw [hval] at this; exact this.symm
    rw [e1, e2] at h; linarith
  have hK : Readings.rho Q.Sn.P (Q.x t) ⟨Q.n - 1, by omega⟩ -
      Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) ⟨Q.n - 1, by omega⟩ ≤
        Q.L.kKappa * Q.epsS := by
    have hel : t - Q.c3S.tIn (Q.n + 1) ≤ 2 * (Q.W.CS / Q.c3S.sigma (Q.n - 1)) := by
      have h : Q.c - Q.c3S.tIn (Q.n + 1) ≤ 2 * (Q.W.CS / Q.c3S.sigma (Q.n + 1 - 2)) := Q.hlen
      rw [show Q.n + 1 - 2 = Q.n - 1 from by omega] at h; linarith [ht.2]
    have hσ : 0 < Q.c3S.sigma (Q.n - 1) :=
      StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos hH _ (by omega)
    have hCS : 0 ≤ Q.W.CS := by linarith [hW.CS_gt]
    have hCW : 0 ≤ Q.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
    have hCv : 0 ≤ Q.W.Cvth := by linarith [hW.Cvth_gt]
    have hkE := Q.hDom.kE23_dom
    have hkK := Q.hDom.kKappa_dom
    have hεs := Q.hεs.le
    rcases Nat.lt_or_ge Q.n 2 with hn1 | hn2
    · have hz : Q.dRhoRate ⟨Q.n - 1, by omega⟩ = 0 := by
        have : (⟨Q.n - 1, by omega⟩ : Fin (Q.n + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
        rw [this]; exact Q.d_rhoRate_zero
      rw [hz, zero_mul] at hdrift
      have := Q.hL.kKappa_pos
      have := (abs_le.1 hdrift).2
      nlinarith
    · obtain ⟨hs0r, hsεr⟩ := c3s_sTilt hH hsched Q.n hn2 (by omega)
      have hs0 : 0 < Q.c3S.sTilt Q.P Q.N1 Q.k Q.n := hs0r
      have hsε : Q.c3S.sTilt Q.P Q.N1 Q.k Q.n ≤ Q.epsS := hsεr
      have hd := (abs_le.1 hdrift).2
      have hprod : Q.dRhoRate ⟨Q.n - 1, by omega⟩ * (t - Q.c3S.tIn (Q.n + 1)) ≤
          (5 * (Q.W.CW * Q.W.Cvth) * (Q.c3S.sigma (Q.n - 1) * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n)) *
            (2 * (Q.W.CS / Q.c3S.sigma (Q.n - 1))) :=
        mul_le_mul hrate hel (by linarith [ht.1]) (by positivity)
      have hsimp :
          (5 * (Q.W.CW * Q.W.Cvth) * (Q.c3S.sigma (Q.n - 1) * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n)) *
            (2 * (Q.W.CS / Q.c3S.sigma (Q.n - 1))) =
          (10 * Q.W.CW * Q.W.Cvth) * Q.W.CS * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n := by grind
      rw [hsimp] at hprod
      have h4 : (10 * Q.W.CW * Q.W.Cvth) * Q.W.CS * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n ≤
          Q.L.kE23 * Q.W.CS * Q.epsS := by
        have h6 : (10 * Q.W.CW * Q.W.Cvth) * Q.W.CS ≤ Q.L.kE23 * Q.W.CS :=
          mul_le_mul_of_nonneg_right hkE hCS
        have h7 : 0 ≤ Q.L.kE23 * Q.W.CS := le_trans (by positivity) h6
        exact mul_le_mul h6 hsε hs0.le h7
      have h5 : Q.L.kE23 * Q.W.CS * Q.epsS ≤ Q.L.kKappa * Q.epsS :=
        mul_le_mul_of_nonneg_right hkK hεs
      linarith
  have hwin := c3k_window_of_wedge hw hκ0 hρ0 hK
  exact hwin

end RecCtx
end Kappa

section ParentAClosing

/-- The earlier gradient rates sum to about the last one:
`(1 - εs) Σ_{1 ≤ m ≤ q-1} s_{m+1} σ_m² ≤ s_q σ_{q-1}²` for `2 ≤ q ≤ n + 1`. It supplies the schedule
sum of `c3k_sum_sigma_sq_cap`. -/
private theorem c3k_sum_s_sigma_sq {W : StageWindows} {L : StageLetters} {P : DesignParams}
    {ε εs N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (q : ℕ) (h2 : 2 ≤ q) (hq : q ≤ n + 1) :
    (1 - εs) * (∑ m ∈ Finset.Icc 1 (q - 1), S.sTilt P N1 k (m + 1) * S.sigma m ^ 2) ≤
      S.sTilt P N1 k q * S.sigma (q - 1) ^ 2 := by
  have h :=
    sched_S14.sum_s_sigma_sq (StageAnalysis.OldStrainDriftStatement.c3s_facts hH hsched).2.2.2
      (j := q - 1) (by omega) (by omega)
  rwa [show q - 1 + 1 = q by omega] at h

namespace FullCtx

/-- For `n ≥ 2`, the older gradients weighted by their angle caps to the layer below sum to at most
`5 Cϑ s_n σ_{n-1}²`, by `c3s_thetaCap_le` and `c3k_sum_s_sigma_sq`. -/
private theorem c3k_sum_sigma_sq_cap (Q : FullCtx) (hn : 2 ≤ Q.n) :
    (∑ k : Fin (Q.n + 1), if k < (⟨Q.n - 1, by have := Q.one_le; omega⟩ : Fin (Q.n + 1)) then
        Q.c3S.sigma (k.val + 1) ^ 2 * Q.eAThetaCap k ⟨Q.n - 1,
            by have := Q.one_le; omega⟩ else 0) ≤
      5 * Q.W.Cvth * (Q.c3S.sTilt Q.P Q.N1 Q.k Q.n * Q.c3S.sigma (Q.n - 1) ^ 2) := by
  have hH := Q.hH
  have hsched := Q.hsched
  have hW := Q.hW
  have hε0 : 0 ≤ Q.epsS := Q.hεs.le
  have hε200 : 200 * Q.epsS ≤ 1 := c3k_epss_small Q.hW Q.hDom Q.hsmall hε0
  have hCv : 1 < Q.W.Cvth := hW.Cvth_gt
  set p : Fin (Q.n + 1) := ⟨Q.n - 1, by omega⟩ with hp
  have hterm : ∀ kk : Fin (Q.n + 1), kk < p →
      Q.c3S.sigma (kk.val + 1) ^ 2 * Q.eAThetaCap kk p ≤
        (2 * Q.W.Cvth * (1 + Q.epsS)) *
          (Q.c3S.sTilt Q.P Q.N1 Q.k (kk.val + 1 + 1) * Q.c3S.sigma (kk.val + 1) ^ 2) := by
    intro kk hk
    have ht : Q.eAThetaCap kk p ≤
        2 * Q.W.Cvth * ((1 + Q.epsS) * Q.c3S.sTilt Q.P Q.N1 Q.k (kk.val + 2)) := by
      rw [← Q.eA_thetaCap_eq]
      exact c3s_thetaCap_le hH hsched hW kk p hk (by show p.val + 1 ≤ Q.n; simp [hp]; omega)
    have hσ2 : 0 ≤ Q.c3S.sigma (kk.val + 1) ^ 2 := sq_nonneg _
    calc _ ≤ Q.c3S.sigma (kk.val + 1) ^ 2 *
          (2 * Q.W.Cvth * ((1 + Q.epsS) * Q.c3S.sTilt Q.P Q.N1 Q.k (kk.val + 2))) :=
          mul_le_mul_of_nonneg_left ht hσ2
      _ = (2 * Q.W.Cvth * (1 + Q.epsS)) *
          (Q.c3S.sTilt Q.P Q.N1 Q.k (kk.val + 1 + 1) * Q.c3S.sigma (kk.val + 1) ^ 2) := by ring
  have hsum : (∑ kk : Fin (Q.n + 1), if kk <
      p then Q.c3S.sigma (kk.val + 1) ^ 2 * Q.eAThetaCap kk p else 0) ≤
      (2 * Q.W.Cvth * (1 + Q.epsS)) *
        ∑ kk : Fin (Q.n + 1), (if kk.val <
          p.val then
          Q.c3S.sTilt Q.P Q.N1 Q.k (kk.val + 1 + 1) * Q.c3S.sigma (kk.val + 1) ^ 2 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun kk _ ↦ ?_
    by_cases hk : kk < p
    · rw [ite_eq_left hk, ite_eq_left (Fin.lt_def.1 hk)]; exact hterm kk hk
    · rw [ite_eq_right hk, ite_eq_right (fun h ↦ hk (Fin.lt_def.2 h))]; simp
  rw [c3s_sum_guard_lt p.val (by simp [hp]; omega) (fun q ↦
      Q.c3S.sTilt Q.P Q.N1 Q.k (q + 1 + 1) * Q.c3S.sigma (q + 1) ^ 2)] at hsum
  have hshift : ∑ q ∈ Finset.range p.val,
      Q.c3S.sTilt Q.P Q.N1 Q.k (q + 1 + 1) * Q.c3S.sigma (q + 1) ^ 2 =
      ∑ m ∈ Finset.Icc 1 (Q.n - 1), Q.c3S.sTilt Q.P Q.N1 Q.k (m + 1) * Q.c3S.sigma m ^ 2 := by
    have h' := Finset.sum_Ico_add' (fun m ↦
        Q.c3S.sTilt Q.P Q.N1 Q.k (m + 1) * Q.c3S.sigma m ^ 2) 0 p.val 1
    simp only [zero_add] at h'
    rw [Finset.range_eq_Ico, h', show p.val + 1 = Q.n from by simp [hp]; omega]
    rfl
  rw [hshift] at hsum
  have hS := c3k_sum_s_sigma_sq hH hsched Q.n hn (by omega)
  set T := ∑ m ∈ Finset.Icc 1 (Q.n - 1), Q.c3S.sTilt Q.P Q.N1 Q.k (m + 1) * Q.c3S.sigma m ^ 2
  have hT0 : 0 ≤ T := by
    refine Finset.sum_nonneg fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    obtain ⟨hs', -⟩ := c3s_sTilt hH hsched (m + 1) (by omega) (by omega)
    exact mul_nonneg hs'.le (sq_nonneg _)
  have hM0 : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k Q.n * Q.c3S.sigma (Q.n - 1) ^ 2 := by
    obtain ⟨hs', -⟩ := c3s_sTilt hH hsched Q.n hn (by omega)
    exact mul_nonneg hs'.le (sq_nonneg _)
  change (1 - Q.epsS) * T ≤ Q.c3S.sTilt Q.P Q.N1 Q.k Q.n * Q.c3S.sigma (Q.n - 1) ^ 2 at hS
  have hcore : (2 * Q.W.Cvth * (1 + Q.epsS)) * T ≤
      5 * Q.W.Cvth * (Q.c3S.sTilt Q.P Q.N1 Q.k Q.n * Q.c3S.sigma (Q.n - 1) ^ 2) := by
    have ha : 0 ≤ T * (3 - 7 * Q.epsS) := mul_nonneg hT0 (by linarith)
    nlinarith [hS, ha, mul_nonneg (by linarith : (0 : ℝ) ≤ Q.W.Cvth) hT0,
        mul_nonneg (by linarith : (0 : ℝ) ≤ Q.W.Cvth) hM0]
  exact hsum.trans hcore

/-- The first part of the `epsA` drift budget: with `D ≤ 5 CW Cϑ X s`, `X τ ≤ CS`, `s ≤ εs` and
`10 CW Cϑ ≤ kE23`, the term `(1 + 2ε) Y² D τ` is at most `kE23 CS εs Y²`. -/
private theorem epsA_budget_D {Y X τ s D ε εs CW Cv CS kE : ℝ} (hY : 0 < Y) (hτ0 : 0 ≤ τ)
    (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hs0 : 0 < s) (hsε : s ≤ εs) (hCW : 1 < CW) (hCv : 1 < Cv)
    (hCS : 1 < CS) (hkE : 10 * CW * Cv ≤ kE) (hDb : D ≤ 5 * (CW * Cv) * (X * s))
    (hXτ : X * τ ≤ CS) :
    (1 + 2 * ε) * Y ^ 2 * D * τ ≤ kE * CS * εs * Y ^ 2 := by
  have hεs0 : 0 ≤ εs := hs0.le.trans hsε
  have h1' : (1 + 2 * ε) * Y ^ 2 * D * τ ≤
      (1 + 2 * ε) * Y ^ 2 * (5 * (CW * Cv) * (X * s)) * τ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDb (by positivity)) hτ0
  have h2' : (1 + 2 * ε) * Y ^ 2 * (5 * (CW * Cv) * (X * s)) * τ =
      (1 + 2 * ε) * 5 * (CW * Cv) * Y ^ 2 * s * (X * τ) := by ring
  rw [h2'] at h1'
  have h3' : (1 + 2 * ε) * 5 * (CW * Cv) * Y ^ 2 * s * (X * τ) ≤
      (1 + 2 * ε) * 5 * (CW * Cv) * Y ^ 2 * s * CS :=
    mul_le_mul_of_nonneg_left hXτ (by positivity)
  have hes : (1 + 2 * ε) * s ≤ (3 / 2) * εs := by nlinarith only [hε0, hε4, hs0, hsε]
  have h4' : (1 + 2 * ε) * 5 * (CW * Cv) * Y ^ 2 * s * CS ≤
      (3 / 2) * εs * (5 * (CW * Cv) * Y ^ 2 * CS) := by
    have := mul_le_mul_of_nonneg_right hes (by positivity : (0 : ℝ) ≤ 5 * (CW * Cv) * Y ^ 2 * CS)
    linarith only [this, show (1 + 2 * ε) * 5 * (CW * Cv) * Y ^ 2 * s * CS =
      (1 + 2 * ε) * s * (5 * (CW * Cv) * Y ^ 2 * CS) from by ring]
  have h5' : (3 / 2) * 5 * (CW * Cv) ≤ kE := by nlinarith only [hkE, hCW, hCv]
  have h6' := mul_le_mul_of_nonneg_right h5' (by positivity : (0 : ℝ) ≤ Y ^ 2 * εs * CS)
  linarith only [h1', h3', h4', h6',
    show (3 / 2) * εs * (5 * (CW * Cv) * Y ^ 2 * CS) =
      (3 / 2) * 5 * (CW * Cv) * (Y ^ 2 * εs * CS) from by ring,
    show kE * CS * εs * Y ^ 2 = kE * (Y ^ 2 * εs * CS) from by ring]

/-- The second part of the `epsA` drift budget: with `A0 ≤ εs X² s`, `E ≤ (1 + 2ε) 5 Cϑ s X²`,
`X ≤ εs Y`, `X τ ≤ CS`, `s ≤ εs` and `1/2 + 15/2 Cϑ ≤ kCalG`, the term
`(A0 + E) 2 (CWall + ε) Y τ` is at most `8 kCalG CWall CS εs Y²`. -/
private theorem epsA_budget_E {Y X τ s E A0 ε εs Cv CWall CS kG : ℝ} (hY : 0 < Y) (hXp : 0 < X)
    (hτ0 : 0 ≤ τ) (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hεs0 : 0 ≤ εs) (hε200 : 200 * εs ≤ 1)
    (hs0 : 0 < s) (hsε : s ≤ εs) (hsep : X ≤ εs * Y) (hCv : 1 < Cv) (hCWall : 1 ≤ CWall)
    (hCS : 1 < CS) (hkG : 1 / 2 + 15 / 2 * Cv ≤ kG) (hA0 : A0 ≤ εs * (X ^ 2 * s))
    (hEb : E ≤ (1 + 2 * ε) * (5 * Cv * (s * X ^ 2))) (hXτ : X * τ ≤ CS) :
    (A0 + E) * (2 * (CWall + ε) * Y) * τ ≤ 8 * kG * CWall * CS * εs * Y ^ 2 := by
  have hAE : A0 + E ≤ 8 * Cv * (s * X ^ 2) := by
    have hsx : 0 ≤ s * X ^ 2 := mul_nonneg hs0.le (sq_nonneg X)
    have hE' : (1 + 2 * ε) * (5 * Cv * (s * X ^ 2)) ≤ (15 / 2) * Cv * (s * X ^ 2) := by
      have : 0 ≤ Cv * (s * X ^ 2) := mul_nonneg (by linarith) hsx
      nlinarith only [hε4, this]
    have hA' : εs * (X ^ 2 * s) ≤ (1 / 2) * Cv * (s * X ^ 2) := by
      have e : X ^ 2 * s = s * X ^ 2 := by ring
      rw [e]; nlinarith only [hε200, hεs0, hsx, hCv]
    linarith only [hA0, hEb, hE', hA']
  have h1' : (A0 + E) * (2 * (CWall + ε) * Y) * τ ≤
      (8 * Cv * (s * X ^ 2)) * (2 * (CWall + ε) * Y) * τ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAE (by positivity)) hτ0
  have h2' : (8 * Cv * (s * X ^ 2)) * (2 * (CWall + ε) * Y) * τ =
      16 * Cv * (CWall + ε) * Y * s * X * (X * τ) := by ring
  rw [h2'] at h1'
  have h3' : 16 * Cv * (CWall + ε) * Y * s * X * (X * τ) ≤
      16 * Cv * (CWall + ε) * Y * s * X * CS :=
    mul_le_mul_of_nonneg_left hXτ (by positivity)
  have hsX : s * X ≤ εs * (εs * Y) := mul_le_mul hsε hsep hXp.le hεs0
  have h4' : 16 * Cv * (CWall + ε) * Y * s * X * CS ≤
      16 * Cv * (CWall + ε) * Y * CS * (εs * (εs * Y)) := by
    have := mul_le_mul_of_nonneg_left hsX
      (by positivity : (0 : ℝ) ≤ 16 * Cv * (CWall + ε) * Y * CS)
    linarith only [this, show 16 * Cv * (CWall + ε) * Y * s * X * CS =
      16 * Cv * (CWall + ε) * Y * CS * (s * X) from by ring]
  have h5' : 16 * Cv * (CWall + ε) * εs ≤ 8 * kG * CWall := by
    have ha : 0 ≤ Cv * (CWall - 1) := mul_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ Cv * CWall * εs := by positivity
    have hc : 0 ≤ Cv * εs := by positivity
    nlinarith only [hε200, hε4, hε0, hkG, hCWall, hCv, ha, hb, hc, hεs0]
  have h6' := mul_le_mul_of_nonneg_right h5' (by positivity : (0 : ℝ) ≤ Y * Y * CS)
  linarith only [h1', h3', h4', h6', show 16 * Cv * (CWall + ε) * Y * CS * (εs * (εs * Y)) =
      16 * Cv * (CWall + ε) * εs * (Y * Y * CS) * εs from by ring,
    show 8 * kG * CWall * CS * εs * Y ^ 2 = 8 * kG * CWall * (Y * Y * CS) * εs from by ring,
    mul_le_mul_of_nonneg_right h6' hεs0]

/-- The `epsA` clause of part (d): along the curve the gradient ratio of the layer below stays
within `kEpsA εs` of `1`. At planting it lies in `[1 - kClock εs, 1]` by (H). Over a stage of length
`CS / σ_{n-1}` it drifts relative to `σ_n²` by a multiple of `εs` made of `kE23`, `kCalG`, `CWall`
and `CS`, by `eA_parent_A_drift` with the sums cut by `c3k_rho_dom5` and `c3k_sum_sigma_sq_cap`, and
the domination of `kEpsA` absorbs both parts. -/
theorem c3k_parent_epsA (Q : FullCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    |Q.c3R.Aamp Q.P Q.N1 Q.n t / Q.c3S.sigma Q.n ^ 2 - 1| ≤ Q.L.kEpsA * Q.epsS := by
  have h1 := Q.one_le
  have hH := Q.hH
  have hsched := Q.hsched
  have hW := Q.hW
  have hε0 : 0 ≤ Q.eps := Q.hε.le
  have hε4 : Q.eps ≤ 1 / 4 := Q.toRec.e_eps_le
  have hεs0 : 0 ≤ Q.epsS := Q.hεs.le
  have hε200 : 200 * Q.epsS ≤ 1 := c3k_epss_small Q.hW Q.hDom Q.hsmall hεs0
  have hCv : 1 < Q.W.Cvth := hW.Cvth_gt
  have hCW : 1 < Q.W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hCWall : 1 ≤ Q.W.CWall := Q.eA_one_le_CWall
  have hCS : 1 < Q.W.CS := hW.CS_gt
  have hkE := Q.hDom.kE23_dom
  have hkG := Q.hDom.kCalG_dom
  have hkA := Q.hDom.kEpsA_dom
  set p : Fin (Q.n + 1) := ⟨Q.n - 1, by omega⟩ with hp
  have hpv : p.val + 1 = Q.n := by simp [hp]; omega
  have eR : Q.c3R.Aamp Q.P Q.N1 Q.n t = Readings.Aamp Q.Sn.P (Q.x t) p := by
    have := Q.toRec.R_Aamp p t; rwa [hpv] at this
  set Y := Q.c3S.sigma Q.n
  set X := Q.c3S.sigma (Q.n - 1) with hX
  have hY : 0 < Y := Q.toRec.e_sigma_pos Q.n le_rfl
  have hXp : 0 < X := Q.toRec.e_sigma_pos (Q.n - 1) (by change Q.n - 1 ≤ Q.n; omega)
  have hY2 : 0 < Y ^ 2 := pow_pos hY 2
  have hanch : 1 - Q.L.kClock * Q.epsS ≤
      Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p / Y ^ 2 ∧
      Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p / Y ^ 2 ≤ 1 := by
    have h := Q.toRec.hHyp.land_Aratio
    have hx : Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p =
        Q.c3S.Aamp Q.P Q.N1 (p.val + 1) (Q.c3S.tIn (Q.n + 1)) :=
      Q.toRec.x_tIn_Aamp p
    rw [hx, hpv]
    change 1 - Q.L.kClock * Q.epsS ≤ Q.c3S.Aamp Q.P Q.N1 (Q.n + 1 - 1) (Q.c3S.tIn (Q.n + 1)) /
        Q.c3S.sigma (Q.n + 1 - 1) ^ 2 ∧
      Q.c3S.Aamp Q.P Q.N1 (Q.n + 1 - 1) (Q.c3S.tIn (Q.n + 1)) /
        Q.c3S.sigma (Q.n + 1 - 1) ^ 2 ≤ 1 at h
    rwa [Nat.add_sub_cancel] at h
  have hdrift := Q.eA_parent_A_drift t ht
  set D := ∑ kk : Fin (Q.n + 1), if kk <
      p then 2 * Q.W.CW * Q.c3S.sigma (kk.val + 1) * Q.eAThetaCap kk p else 0 with hD
  set E := ∑ kk : Fin (Q.n + 1), if kk <
      p then (1 + 2 * Q.eps) * Q.c3S.sigma (kk.val + 1) ^ 2 * Q.eAThetaCap kk p else 0 with hE
  have hA0e : Q.Sn.P.A0 = Q.P.A0 := by
    unfold FullCtx.Sn FullCtx.c3pd
    rw [← InitGeneric.stageOut_P_eq, Skeleton.ReadoutDict.stageOut_P_A0_eq]
  have hA0pos : 0 ≤ Q.P.A0 := by linarith [Q.hP.one_le_A0]
  rw [hA0e, abs_of_nonneg hA0pos] at hdrift
  change |Readings.Aamp Q.Sn.P (Q.x t) p - Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p| ≤
    ((1 + 2 * Q.eps) * Y ^ 2 * D + (Q.P.A0 + E) * (2 * (Q.W.CWall + Q.eps) * Y)) *
      (t - Q.c3S.tIn (Q.n + 1)) at hdrift
  set τ := t - Q.c3S.tIn (Q.n + 1)
  have hτ0 : 0 ≤ τ := by linarith [ht.1]
  have hXτ : X * τ ≤ Q.W.CS := by
    have hJ := Q.hJ'.2.2
    rw [show Q.n + 1 - 2 = Q.n - 1 from by omega] at hJ
    have : τ ≤ Q.W.CS / X := by linarith [ht.2]
    calc X * τ ≤ X * (Q.W.CS / X) := mul_le_mul_of_nonneg_left this hXp.le
      _ = Q.W.CS := by field_simp
  have hmain : ((1 + 2 * Q.eps) * Y ^ 2 * D + (Q.P.A0 + E) * (2 * (Q.W.CWall + Q.eps) * Y)) * τ ≤
      (Q.L.kE23 * Q.W.CS + 8 * Q.L.kCalG * Q.W.CWall * Q.W.CS) * Q.epsS * Y ^ 2 := by
    rcases Nat.lt_or_ge Q.n 2 with hn1 | hn2
    · have hn : Q.n = 1 := by omega
      have hDz : D = 0 := by
        rw [hD]; refine Finset.sum_eq_zero fun kk _ ↦ ?_
        rw [ite_eq_right (fun hk ↦ absurd (Fin.lt_def.1 hk) (by simp [hp]; omega))]
      have hEz : E = 0 := by grind
      have hA0X : Q.P.A0 = X ^ 2 := by
        rw [hX, hn, show (1 : ℕ) - 1 = 0 from rfl]
        have h0 : Q.c3S.sigma 0 = Q.P.sigma0 := Q.toRec.hHyp.sigma_zero
        rw [h0]; unfold DesignParams.sigma0; rw [Real.sq_sqrt hA0pos]
      have hsep : X ≤ Q.epsS * Y :=
        StageAnalysis.OldStrainDriftStatement.c3s_sigma_sep hH hsched Q.n h1 le_rfl
      rw [hDz, hEz, hA0X]
      have h2 : (X ^ 2 + 0) * (2 * (Q.W.CWall + Q.eps) * Y) * τ =
          2 * (Q.W.CWall + Q.eps) * Y * X * (X * τ) := by ring
      have h3 : (1 + 2 * Q.eps) * Y ^ 2 * 0 + (X ^ 2 + 0) * (2 * (Q.W.CWall + Q.eps) * Y) =
          (X ^ 2 + 0) * (2 * (Q.W.CWall + Q.eps) * Y) := by ring
      rw [h3, h2]
      have h4 : 2 * (Q.W.CWall + Q.eps) * Y * X * (X * τ) ≤
          2 * (Q.W.CWall + Q.eps) * Y * X * Q.W.CS :=
        mul_le_mul_of_nonneg_left hXτ (by positivity)
      have h5 : 2 * (Q.W.CWall + Q.eps) * Y * X * Q.W.CS ≤
          2 * (Q.W.CWall + Q.eps) * Y * (Q.epsS * Y) * Q.W.CS :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsep (by positivity)) (by linarith)
      have h6 : 2 * (Q.W.CWall + Q.eps) ≤ 8 * Q.L.kCalG * Q.W.CWall := by
        nlinarith only [hCWall, hε0, hε4, hkG, hCv]
      have h7 : 0 ≤ Q.L.kE23 * Q.W.CS * Q.epsS * Y ^ 2 := by
        have : 0 ≤ Q.L.kE23 := le_trans (by positivity) hkE
        positivity
      have h8 : 2 * (Q.W.CWall + Q.eps) * Y * (Q.epsS * Y) * Q.W.CS =
          2 * (Q.W.CWall + Q.eps) * (Y * (Q.epsS * Y) * Q.W.CS) := by ring
      have h9 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ Y * (Q.epsS * Y) * Q.W.CS)
      have h10 : 8 * Q.L.kCalG * Q.W.CWall * (Y * (Q.epsS * Y) * Q.W.CS) =
          8 * Q.L.kCalG * Q.W.CWall * Q.W.CS * Q.epsS * Y ^ 2 := by ring
      have h11 : (Q.L.kE23 * Q.W.CS + 8 * Q.L.kCalG * Q.W.CWall * Q.W.CS) * Q.epsS * Y ^ 2 =
          Q.L.kE23 * Q.W.CS * Q.epsS * Y ^ 2 + 8 * Q.L.kCalG * Q.W.CWall * Q.W.CS * Q.epsS *
            Y ^ 2 := by ring
      linarith only [h4, h5, h7, h8, h9, h10, h11]
    · set s := Q.c3S.sTilt Q.P Q.N1 Q.k Q.n
      obtain ⟨hs0r, hsεr⟩ := c3s_sTilt hH hsched Q.n hn2 (by omega)
      have hs0 : 0 < s := hs0r
      have hsε : s ≤ Q.epsS := hsεr
      have hsep : X ≤ Q.epsS * Y :=
        StageAnalysis.OldStrainDriftStatement.c3s_sigma_sep hH hsched Q.n h1 le_rfl
      have hA0 : Q.P.A0 ≤ Q.epsS * (X ^ 2 * s) := c3s_A0_le hH hsched Q.n hn2 (by omega)
      have hDb : D ≤ 5 * (Q.W.CW * Q.W.Cvth) * (X * s) := by
        have h := c3k_rho_dom5 hH hsched hW Q.hDom Q.hP Q.hεs Q.hsmall p (by simp [hp]; omega)
        rw [hpv] at h
        have hpv' : p.val = Q.n - 1 := rfl
        rw [hpv'] at h
        have hDeq : D = ∑ kk : Fin (Q.n + 1), if kk < p then
            (1 : ℝ) * (2 * Q.W.CW * Q.c3S.sigma (kk.val + 1)) *
              (∑ l : Fin (Q.n + 1), if kk < l ∧
                l ≤ p then 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0)
            else 0 := by
          rw [hD]; refine Finset.sum_congr rfl fun kk _ ↦ ?_
          by_cases hk : kk < p
          · rw [ite_eq_left hk, ite_eq_left hk, one_mul]; rfl
          · rw [ite_eq_right hk, ite_eq_right hk]
        rw [hDeq]; exact h
      have hEb : E ≤ (1 + 2 * Q.eps) * (5 * Q.W.Cvth * (s * X ^ 2)) := by
        have h : (∑ kk : Fin (Q.n + 1), if kk <
            p then Q.c3S.sigma (kk.val + 1) ^ 2 * Q.eAThetaCap kk p else 0) ≤
            5 * Q.W.Cvth * (s * X ^ 2) := Q.c3k_sum_sigma_sq_cap hn2
        have hEeq : E = (1 + 2 * Q.eps) *
            ∑ kk : Fin (Q.n + 1), (if kk <
              p then Q.c3S.sigma (kk.val + 1) ^ 2 * Q.eAThetaCap kk p else 0) := by
          rw [hE, Finset.mul_sum]
          refine Finset.sum_congr rfl fun kk _ ↦ ?_
          split_ifs
          · ring
          · simp
        rw [hEeq]
        exact mul_le_mul_of_nonneg_left h (by linarith)
      have hT1 : (1 + 2 * Q.eps) * Y ^ 2 * D * τ ≤ Q.L.kE23 * Q.W.CS * Q.epsS * Y ^ 2 :=
        epsA_budget_D hY hτ0 hε0 hε4 hs0 hsε hCW hCv hCS hkE hDb hXτ
      have hT2 : (Q.P.A0 + E) * (2 * (Q.W.CWall + Q.eps) * Y) * τ ≤
          8 * Q.L.kCalG * Q.W.CWall * Q.W.CS * Q.epsS * Y ^ 2 :=
        epsA_budget_E hY hXp hτ0 hε0 hε4 hεs0 hε200 hs0 hsε hsep hCv hCWall hCS hkG hA0 hEb hXτ
      have hsplit :
          ((1 + 2 * Q.eps) * Y ^ 2 * D + (Q.P.A0 + E) * (2 * (Q.W.CWall + Q.eps) * Y)) * τ =
          (1 + 2 * Q.eps) * Y ^ 2 * D * τ +
            (Q.P.A0 + E) * (2 * (Q.W.CWall + Q.eps) * Y) * τ := by ring
      rw [hsplit]
      linarith only [hT1, hT2, show (Q.L.kE23 * Q.W.CS + 8 * Q.L.kCalG * Q.W.CWall * Q.W.CS) *
          Q.epsS * Y ^ 2 =
        Q.L.kE23 * Q.W.CS * Q.epsS * Y ^ 2 + 8 * Q.L.kCalG * Q.W.CWall * Q.W.CS * Q.epsS * Y ^
          2 from by ring]
  rw [eR]
  have hdev : |Readings.Aamp Q.Sn.P (Q.x t) p -
      Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p| ≤
      (Q.L.kE23 * Q.W.CS + 8 * Q.L.kCalG * Q.W.CWall * Q.W.CS) * Q.epsS * Y ^ 2 :=
        hdrift.trans hmain
  have hsplit2 : Readings.Aamp Q.Sn.P (Q.x t) p / Y ^ 2 - 1 =
      (Readings.Aamp Q.Sn.P (Q.x t) p -
        Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p) / Y ^ 2 +
        (Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p / Y ^ 2 - 1) := by ring
  rw [hsplit2]
  have hq : |(Readings.Aamp Q.Sn.P (Q.x t) p - Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p) /
      Y ^ 2| ≤
      (Q.L.kE23 * Q.W.CS + 8 * Q.L.kCalG * Q.W.CWall * Q.W.CS) * Q.epsS := by
    rw [abs_div, abs_of_pos hY2, div_le_iff₀ hY2]
    exact hdev
  have hanch' : |Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p / Y ^ 2 - 1| ≤
      Q.L.kClock * Q.epsS := by
    grind
  have hkE0 : 0 ≤ Q.L.kE23 * Q.W.CS * Q.epsS := by
    have : 0 ≤ Q.L.kE23 := le_trans (by positivity) hkE
    positivity
  calc _ ≤ |(Readings.Aamp Q.Sn.P (Q.x t) p - Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p) /
        Y ^ 2| +
        |Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) p / Y ^ 2 - 1| := abs_add_le _ _
    _ ≤ (Q.L.kE23 * Q.W.CS + 8 * Q.L.kCalG * Q.W.CWall * Q.W.CS) * Q.epsS + Q.L.kClock * Q.epsS :=
      add_le_add hq hanch'
    _ ≤ Q.L.kEpsA * Q.epsS := by
        have h := mul_le_mul_of_nonneg_right hkA hεs0
        linarith only [h, hkE0, show (Q.L.kClock + 2 * Q.L.kE23 * Q.W.CS +
            8 * Q.L.kCalG * Q.W.CWall * Q.W.CS) * Q.epsS =
          (Q.L.kE23 * Q.W.CS + 8 * Q.L.kCalG * Q.W.CWall * Q.W.CS) * Q.epsS + Q.L.kClock * Q.epsS +
            Q.L.kE23 * Q.W.CS * Q.epsS from by ring]

end FullCtx
end ParentAClosing

namespace FullCtx

/-- For an older layer `i + 2 ≤ n`, the tilt caps of the landed layers above it sum to at most
`2 Cϑ (1 + εs) s_{i+2}`. -/
private theorem c3t_capSum_le (Q : FullCtx) (i : Fin (Q.n + 1)) (hi : i.val + 2 ≤ Q.n) :
    (∑ l : Fin (Q.n + 1), if i < l ∧ l.val + 1 ≤ Q.n then
        2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0) ≤
      2 * Q.W.Cvth * ((1 + Q.epsS) * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 2)) := by
  have h1 := Q.one_le
  set p : Fin (Q.n + 1) := ⟨Q.n - 1, by omega⟩ with hp
  have heq : (∑ l : Fin (Q.n + 1), if i < l ∧ l.val + 1 ≤ Q.n then
        2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0) =
      ∑ l : Fin (Q.n + 1), if i < l ∧
            l ≤ p then 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0 := by
    grind
  rw [heq]
  exact c3s_thetaCap_le Q.hH Q.hsched Q.hW i p (Fin.lt_def.2 (by simp only [hp]; omega))
    (by show p.val + 1 ≤ Q.n; simp only [hp]; omega)

/-- Along the curve every landed layer `i + 1 ≤ n` has tilt at most `3 Cϑ εs` in size. For the older
layers this is `e_abs_tilt_le` with `c3t_capSum_le`, and for the layer below it is the bound
`2 (Cφ + Cϑ) ϖ_{n+1}` of `BootBB1` with the cone bound on `ϖ`. -/
theorem c3t_tilt_cap (Q : FullCtx) :
    ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ i : Fin (Q.n + 1), i.val + 1 ≤ Q.n →
      |BoxesGrowth.tiltChart Q.Sn.P (Q.x t) i| ≤ 3 * Q.W.Cvth * Q.epsS := by
  intro t ht i hi
  have h1 := Q.one_le
  have hW := Q.hW
  have hCv : 1 < Q.W.Cvth := hW.Cvth_gt
  have hcv0 : 0 < Q.W.cvth := hW.cvth_pos
  have hcv : Q.W.cvth < 2 / 3 := hW.cvth_lt
  have hε0 : 0 ≤ Q.epsS := Q.hεs.le
  have hε4 : Q.epsS ≤ 1 / 4 := StageAnalysis.OldStrainDriftStatement.c3s_epss_le Q.hsmall Q.hεle
  have hS3 := (StageAnalysis.OldStrainDriftStatement.c3s_facts Q.hH Q.hsched).2.1
  rcases Nat.lt_or_ge (i.val + 1) Q.n with hOld | hpar
  · have hi2 : i.val + 2 ≤ Q.n := by omega
    have hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q :=
      fun q hq hqn ↦ (c3s_sTilt Q.hH Q.hsched q hq (by omega)).1
    have h := Q.toRec.e_abs_tilt_le hsq ht i hi2
    have hsum := Q.c3t_capSum_le i hi2
    have hsn := (c3s_sTilt Q.hH Q.hsched Q.n (by omega) (by omega)).2
    have hsi := (c3s_sTilt Q.hH Q.hsched (i.val + 2) (by omega) (by omega)).2
    have hcap : Q.toRec.eTiltCap i ≤ Q.W.cvth / 4 * Q.epsS +
        2 * Q.W.Cvth * ((1 + Q.epsS) * Q.epsS) := by
      change Q.W.cvth / 4 * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n +
          (∑ l : Fin (Q.n + 1), if i < l ∧ l.val + 1 ≤ Q.n then
            2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0) ≤ _
      have hA : Q.W.cvth / 4 * Q.c3S.sTilt Q.P Q.N1 Q.k Q.n ≤ Q.W.cvth / 4 * Q.epsS :=
        mul_le_mul_of_nonneg_left hsn (by linarith)
      have hB : 2 * Q.W.Cvth * ((1 + Q.epsS) * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 2)) ≤
          2 * Q.W.Cvth * ((1 + Q.epsS) * Q.epsS) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsi (by linarith)) (by linarith)
      linarith
    have hu : 0 ≤ Q.W.Cvth * Q.epsS := mul_nonneg (by linarith) hε0
    have hA' : Q.W.cvth / 4 * Q.epsS ≤ 1 / 2 * (Q.W.Cvth * Q.epsS) := by nlinarith
    have hB' : 2 * Q.W.Cvth * ((1 + Q.epsS) * Q.epsS) ≤ 5 / 2 * (Q.W.Cvth * Q.epsS) := by nlinarith
    have hfin : Q.W.cvth / 4 * Q.epsS + 2 * Q.W.Cvth * ((1 + Q.epsS) * Q.epsS) ≤
        3 * Q.W.Cvth * Q.epsS := by
      linarith
    exact h.trans (hcap.trans hfin)
  · have hb := (Q.bootB1_at ht).1
    have ei : Q.n + 1 - 1 = i.val + 1 := by omega
    have e1 : Q.c3R.phi (i.val + 1) t = BoxesGrowth.tiltChart Q.Sn.P (Q.x t) i := Q.toRec.R_phi i t
    rw [ei, e1, Q.R_varpi] at hb
    have hcone : (Q.W.Cphi + 2 * Q.W.Cvth) * Q.c3S.varpi Q.P Q.N1 Q.k (Q.n + 1) ≤
        Q.epsS * Q.P.sStar := by
      have := SchedS3.cone_varpi hS3 (j := Q.n + 1) (by omega) le_rfl; exact this
    have hvp : 0 ≤ Q.c3S.varpi Q.P Q.N1 Q.k (Q.n + 1) := by
      have e := SchedS3.varpi_eq hS3 (j := Q.n + 1) (by omega) le_rfl
      have hs := (c3s_sTilt Q.hH Q.hsched (Q.n + 1) (by omega) le_rfl).1
      have hL :=
        ((Q.hsched (Q.n + 1) (HoldMassLetters.clockLaw_of_hypH Q.hH)).2.2.2.2.1.1
            (Q.n + 1) (by omega) le_rfl).1
      have e' : Q.c3S.varpi Q.P Q.N1 Q.k (Q.n + 1) =
          logGain Q.P Q.N1 Q.k (Q.n + 1) * Q.c3S.sTilt Q.P Q.N1 Q.k (Q.n + 1) := e
      rw [e']; exact mul_nonneg hL.le hs.le
    have hs1 : Q.P.sStar ≤ 1 := by have := Q.hP.sStar_lt_one; linarith
    calc |BoxesGrowth.tiltChart Q.Sn.P (Q.x t) i|
        ≤ 2 * (Q.W.Cphi + Q.W.Cvth) * Q.c3S.varpi Q.P Q.N1 Q.k (Q.n + 1) := hb
      _ ≤ 2 * ((Q.W.Cphi + 2 * Q.W.Cvth) * Q.c3S.varpi Q.P Q.N1 Q.k (Q.n + 1)) := by nlinarith
      _ ≤ 2 * (Q.epsS * Q.P.sStar) := by linarith
      _ ≤ 3 * Q.W.Cvth * Q.epsS := by nlinarith

end FullCtx
end OldStrainDriftAlongStatement
end AffineCore.StageAnalysis
end
