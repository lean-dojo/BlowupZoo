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
import EulerBlowup.Layer.Force.Quadratic.Bilinear
import EulerBlowup.Layer.Force.Targets
import EulerBlowup.Layer.Recipe.Tables.SourceBound

public import EulerBlowup.Layer.Force.Remainders.Advection

/-!
# Lemma 4.8 (e): the remainders of the polynomial models

Lemma 4.8 (e): the torque and stretching remainders `FgO_torqueRem` and `FgO_stretchRem`, which
measure the polynomial models of the buoyancy and the stretching against the exact fields, are at
most `N ^ (-2)` (`cnorm_torque_stretch_remainders_le_ring`). Each remainder of piece `j` is smooth,
supported in the ball of radius `γ* ℓ` and bounded in `C^{m0}`
(`lemma48_e_ring_s_pot_10_aux_coreT`, `lemma48_e_ring_s_pot_10_aux_coreS`), and the model velocity
bounds pass from each piece to the sums of earlier pieces (`lemma48_e_ring_s_cyl_8_aux_hV`). The
advection of the Taylor remainders by the model velocity of a piece is in
`EulerBlowup.Layer.Force.Remainders.Advection`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE
variable {g : RingGeom}

/-- The Taylor remainder of degree `Mβ` of a product `c W` of smooth factors has derivatives on the
ball of radius `2 ℓ'` at most `CT 2 ^ (Mβ + 1) Ac AW (2 ℓ') ^ (Mβ + 1) (2 ℓ')^-|v|`. -/
private theorem lemma48_e_ring_s_pot_10_aux_coefRem (Mβ m : ℕ) (hm : m ≤ Mβ + 1) (CT : ℝ)
    (hCT0 : 0 ≤ CT)
    (hCT : ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ f →
      (∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k f ≤ ENNReal.ofReal A) →
      ∀ w : List (Fin 2), w.length ≤ Mβ + 1 → ∀ y : R2, ‖y‖ ≤ 1 →
        |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc Mβ f x) y| ≤
            CT * A * ‖y‖ ^ (Mβ + 1 - w.length))
    (c W : R2 → ℝ) (Ac AW ℓ' : ℝ) (hc : ContDiff ℝ ∞ c) (hW : ContDiff ℝ ∞ W)
            (hAc : 0 ≤ Ac) (hAW : 0 ≤ AW)
    (hcb : ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k c ≤ ENNReal.ofReal Ac)
    (hWb : ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k W ≤ ENNReal.ofReal AW)
    (hℓ0 : 0 < ℓ') (hℓ : 2 * ℓ' ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ c x * W x - Analysis.taylorTrunc Mβ (fun y ↦ c y * W y) x) ∧
      ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v (fun x ↦
            c x * W x - Analysis.taylorTrunc Mβ (fun y ↦ c y * W y) x) y| ≤
          (CT * (2 ^ (Mβ + 1) * Ac * AW) * (2 * ℓ') ^ (Mβ + 1)) * ((2 * ℓ')⁻¹) ^ v.length := by
  have hcW : ContDiff ℝ ∞ (fun x ↦ c x * W x) := hc.mul hW
  have hptc : ∀ v : List (Fin 2), v.length ≤ Mβ + 1 → ∀ y ∈ Metric.ball (0 : R2) 2,
      |iteratedPartialDeriv v c y| ≤ Ac * (1 : ℝ) ^ v.length := by
    intro v hv y hy; rw [one_pow, mul_one]; exact Evolution.abs_iterPartial_le_of_cnormOn hAc
        (hcb _ hv) v le_rfl y hy
  have hptW : ∀ v : List (Fin 2), v.length ≤ Mβ + 1 → ∀ y ∈ Metric.ball (0 : R2) 2,
      |iteratedPartialDeriv v W y| ≤ AW * (1 : ℝ) ^ v.length := by
    intro v hv y hy; rw [one_pow, mul_one]; exact Evolution.abs_iterPartial_le_of_cnormOn hAW
        (hWb _ hv) v le_rfl y hy
  have hprod := Layer.abs_iteratedPartialDeriv_mul_le_pow_pow (Metric.ball (0 : R2) 2) (Mβ + 1) c W
      Ac AW 1 hc hW hAc hAW
      le_rfl hptc hptW
  have hcn : ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦ c x * W x)
      ≤ ENNReal.ofReal (2 ^ (Mβ + 1) * Ac * AW) := fun k hk ↦
    BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw y hy ↦ by
      have h := hprod w (hw.trans hk) y hy; rw [one_pow, mul_one] at h; exact h
  have hrem := hCT _ _ (by positivity) hcW hcn
  refine ⟨hcW.sub (Layer.brace_split_aux_taylor Mβ _), fun v hv y hy ↦ ?_⟩
  have hy2 : ‖y‖ < 2 * ℓ' := by simpa using hy
  have hy1 : ‖y‖ ≤ 1 := by linarith
  have hvM : v.length ≤ Mβ + 1 := hv.trans hm
  have h1 := hrem v hvM y hy1
  have hpow : ‖y‖ ^ (Mβ + 1 - v.length) ≤ (2 * ℓ') ^ (Mβ + 1) * ((2 * ℓ')⁻¹) ^ v.length := by
    calc ‖y‖ ^ (Mβ + 1 - v.length) ≤ (2 * ℓ') ^ (Mβ + 1 - v.length) :=
          pow_le_pow_left₀ (norm_nonneg _) hy2.le _
      _ = (2 * ℓ') ^ (Mβ + 1) * ((2 * ℓ')⁻¹) ^ v.length := by
          rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add,
              Nat.sub_add_cancel hvM]
  calc _ ≤ CT * (2 ^ (Mβ + 1) * Ac * AW) * ‖y‖ ^ (Mβ + 1 - v.length) := h1
    _ ≤ CT * (2 ^ (Mβ + 1) * Ac * AW) * ((2 * ℓ') ^ (Mβ + 1) * ((2 * ℓ')⁻¹) ^ v.length) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- The product `Fθ (FS1 + FS2)` of three envelopes supported in the ball of radius `ℓ'` with `C^n`
norms at most `Gz N ^ n` is supported there with `C^n` norm at most
`2 ^ (k + 1) 2 Gz (k + 2) Gz N ^ n`. -/
private theorem lemma48_e_ring_s_pot_10_aux_quadQ (k : ℕ) (Fθ FS1 FS2 : R2 → ℝ)
    (ℓ' Gz N : ℝ) (hN1 : 1 ≤ N)
    (hGz0 : 0 ≤ Gz) (hFθs : ContDiff ℝ ∞ Fθ) (hFθsupp : tsupport Fθ ⊆ Metric.ball (0 : R2) ℓ')
    (hFS1s : ContDiff ℝ ∞ FS1) (hFS1supp : tsupport FS1 ⊆ Metric.ball (0 : R2) ℓ')
    (hFS2s : ContDiff ℝ ∞ FS2) (hFS2supp : tsupport FS2 ⊆ Metric.ball (0 : R2) ℓ')
    (hFbθ : ∀ n ≤ k + 1, Analysis.cn n Fθ ≤ Gz * N ^ n)
    (hFbS1 : ∀ n ≤ k + 1, Analysis.cn n FS1 ≤ Gz * N ^ n)
    (hFbS2 : ∀ n ≤ k + 1, Analysis.cn n FS2 ≤ Gz * N ^ n) :
    ContDiff ℝ ∞ (fun x ↦ Fθ x * (FS1 x + FS2 x)) ∧ tsupport (fun x ↦ Fθ x * (FS1 x + FS2 x)) ⊆
      Metric.ball (0 : R2) ℓ' ∧
      ∀ n ≤ k + 1, Analysis.cn n (fun x ↦ Fθ x * (FS1 x + FS2 x)) ≤
        (2 ^ (k + 1) * (Gz + Gz) * (((k : ℝ) + 2) * Gz)) * N ^ n := by
  have hcS : ∀ F : R2 → ℝ, ContDiff ℝ ∞ F → tsupport F ⊆ Metric.ball (0 : R2) ℓ' →
      (∀ n ≤ k + 1, Analysis.cn n F ≤ Gz * N ^ n) →
      ∀ v : List (Fin 2), v.length ≤ k + 1 → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv v F y| ≤ Gz * N ^ v.length := by
    intro F hF hFs hFb v hv y _
    have hFc : HasCompactSupport F :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport _)
        (hFs.trans Metric.ball_subset_closedBall)
    have htop : Analysis.cnorm v.length F ≠ ⊤ :=
      (Analysis.cnorm_lt_top (hF.of_le (by exact_mod_cast le_top)) hFc).ne
    exact (Analysis.abs_iterPartial_le_cn htop v le_rfl y).trans (hFb _ hv)
  obtain ⟨hFSs, hFSb⟩ := abs_iteratedPartialDeriv_add_le_pow (Metric.ball (0 : R2) (2 * ℓ')) (k + 1)
      FS1 FS2 Gz Gz N
    hFS1s hFS2s (hcS FS1 hFS1s hFS1supp hFbS1) (hcS FS2 hFS2s hFS2supp hFbS2)
  refine ⟨hFθs.mul hFSs, (tsupport_mul_subset_left (f := Fθ)
      (g := fun x ↦ FS1 x + FS2 x)).trans hFθsupp, ?_⟩
  intro n hn
  have h1 := Layer.cnorm_mul_le_of_deriv_bound n Fθ (fun x ↦ FS1 x + FS2 x) ℓ' (Gz + Gz) N
      hFθs hFθsupp hFSs
      (by positivity) hN1
    (fun v hv y hy ↦ hFSb v (hv.trans hn) y hy)
  have hsum : ∑ i ∈ Finset.range (n + 1), Analysis.cn i Fθ * N ^ (n - i) ≤
      ((n : ℝ) + 1) * (Gz * N ^ n) := by
    have heach : ∀ i ∈ Finset.range (n + 1), Analysis.cn i Fθ * N ^ (n - i) ≤ Gz * N ^ n := by
      intro i hi
      have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
      calc Analysis.cn i Fθ * N ^ (n - i) ≤ (Gz * N ^ i) * N ^ (n - i) :=
            mul_le_mul_of_nonneg_right (hFbθ i (by omega)) (by positivity)
        _ = Gz * N ^ n := by rw [mul_assoc, ← pow_add]; congr 2; omega
    refine (Finset.sum_le_sum heach).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h0 : 0 ≤ 2 ^ n * (Gz + Gz) * ∑ i ∈ Finset.range (n + 1), Analysis.cn i Fθ * N ^ (n - i) := by
    have : ∀ i ∈ Finset.range (n + 1), 0 ≤ Analysis.cn i Fθ * N ^ (n - i) := fun i _ ↦ by
      have := Analysis.cn_nonneg i Fθ; positivity
    have := Finset.sum_nonneg this; positivity
  refine (Layer.cn_le_of_cnorm_le h0 h1).trans ?_
  have h2n : (2 : ℝ) ^ n ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hn
  have hn1 : (n : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hn
  have hn2 : (n : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
  calc 2 ^ n * (Gz + Gz) * ∑ i ∈ Finset.range (n + 1), Analysis.cn i Fθ * N ^ (n - i)
      ≤ 2 ^ n * (Gz + Gz) * (((n : ℝ) + 1) * (Gz * N ^ n)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 2 ^ (k + 1) * (Gz + Gz) * (((k : ℝ) + 2) * (Gz * N ^ n)) := by gcongr
    _ = _ := by ring

/-- Arithmetic absorbing the constants of `lemma48_e_ring_s_pot_10_aux_quadQ` into one power of
`log N` times `N ^ (2β)`. -/
private theorem lemma48_e_ring_s_pot_10_aux_GzQ (k : ℕ) (Ts lg N β : ℝ) (hTs : 0 ≤ Ts)
    (hlg : 1 ≤ lg) (hN : 0 < N) :
    2 ^ (k + 1) * (Ts * lg ^ Ts * N ^ β + Ts * lg ^ Ts * N ^ β) *
      (((k : ℝ) + 2) * (Ts * lg ^ Ts * N ^ β))
      ≤ (2 ^ (k + 2) * ((k : ℝ) + 2) * Ts ^ 2 + 2 * Ts) * lg ^
        (2 ^ (k + 2) * ((k : ℝ) + 2) * Ts ^ 2 + 2 * Ts) * N ^ (2 * β) := by
  have hlgpos : 0 < lg := by linarith
  have hl1 : lg ^ Ts * lg ^ Ts = lg ^ (2 * Ts) := by rw [← Real.rpow_add hlgpos]; ring_nf
  have hsq : 0 ≤ 2 ^ (k + 2) * ((k : ℝ) + 2) * Ts ^ 2 := by positivity
  have hl2 : lg ^ (2 * Ts) ≤ lg ^ (2 ^ (k + 2) * ((k : ℝ) + 2) * Ts ^ 2 + 2 * Ts) :=
    Real.rpow_le_rpow_of_exponent_le hlg (by linarith)
  have hN2 : N ^ β * N ^ β = N ^ (2 * β) := by rw [← Real.rpow_add hN]; ring_nf
  calc 2 ^ (k + 1) * (Ts * lg ^ Ts * N ^ β + Ts * lg ^ Ts * N ^ β) * (((k : ℝ) + 2) *
      (Ts * lg ^ Ts * N ^ β))
      = (2 ^ (k + 2) * ((k : ℝ) + 2) * Ts ^ 2) * (lg ^ Ts * lg ^ Ts) * (N ^ β * N ^ β) := by ring
    _ ≤ (2 ^ (k + 2) * ((k : ℝ) + 2) * Ts ^ 2 + 2 * Ts) * lg ^
        (2 ^ (k + 2) * ((k : ℝ) + 2) * Ts ^ 2 + 2 * Ts) * N ^ (2 * β) := by
        rw [hl1, hN2]
        have : 0 ≤ 2 ^ (k + 2) * ((k : ℝ) + 2) * Ts ^ 2 := by positivity
        gcongr; linarith

set_option maxHeartbeats 400000 in
-- 228062 heartbeats: 30 `positivity`, 15 `linarith`, 14 `omega`; 394-line proof, 35-line statement
/-- The torque remainder of piece `j` is a smooth function supported in the ball of radius `γ* ℓ`
with `C^{m0}` norm at most `A (log N) ^ e N ^ (-2 - 4β)`. -/
private theorem lemma48_e_ring_s_pot_10_aux_coreT (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hgeo : Metric.closedBall (0 : R2) 2 ⊆ Ring3D.halfPlane (3 * g.r₀ / 4))
    (htar : (∃ Nthr : ℝ, ∀ k : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ∧
          tsupport (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
          tsupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ∧
          tsupport (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realTh R.X p.N
            (sumTo (pieceFam Pr p R Nprev j) j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ∧
          tsupport (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realOm R.X p.N
            (sumTo (pieceFam Pr p R Nprev j) j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k))))) :
    ∃ Nthr A e : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ∃ G : R2 → ℝ, ContDiff ℝ ∞ G ∧ tsupport G ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm p.m0 G ≤ ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-2 - 4 * p.β)) ∧
          Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev j) j t = G := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  have hR := g.R₀_pos
  obtain ⟨CT, hCT0, hCT⟩ := Layer.taylor_rem_ball Mβ
  have hexpo := Layer.m0_add_one_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
  have hexpo3 := lemma48_e_ring_s_pot_10_aux_expo3 β hβ0 hβ80 k Mβ hkdef hMβ
  have hkM : k ≤ Mβ + 1 := by
    have : (k : ℝ) ≤ (Mβ : ℝ) + 1 := by nlinarith
    exact_mod_cast this
  obtain ⟨Cw, hCw0, hCw⟩ :=
    exists_smooth_radial_weight g Mβ k hkM (-3) (Or.inr (Or.inr rfl))
  obtain ⟨N₁, htar'⟩ := htar
  choose T hT1 hT using htar'
  obtain ⟨Ts, hTsdef⟩ : ∃ r : ℝ, r = ∑ n ∈ Finset.range (k + 2), T n := ⟨_, rfl⟩
  have hTn : ∀ n ≤ k + 1, T n ≤ Ts := fun n hn ↦ by
    rw [hTsdef]
    exact Finset.single_le_sum (f := T) (fun i _ ↦ zero_le_one.trans (hT1 i))
      (Finset.mem_range.mpr (by omega))
  have hTs1 : 1 ≤ Ts := (hT1 0).trans (hTn 0 (by omega))
  have hTs0 : 0 ≤ Ts := by linarith
  obtain ⟨N₃, hN₃⟩ := Layer.polylog_absorb 2 Cg (2 * β) (by linarith)
  obtain ⟨N₄, hN₄⟩ := Layer.polylog_absorb (4 / g.R₀) Cg (2 * β) (by linarith)
  obtain ⟨C0, hC0⟩ : ∃ r : ℝ, r = CT * 2 ^ (Mβ + 2) * Cw := ⟨_, rfl⟩
  have hC00 : 0 ≤ C0 := by rw [hC0]; positivity
  obtain ⟨Cz3, hCz3⟩ : ∃ r : ℝ, r = 2 ^ (k + 2) * ((k : ℝ) + 2) * Ts ^ 2 + 2 * Ts := ⟨_, rfl⟩
  have hCz30 : 0 ≤ Cz3 := by rw [hCz3]; positivity
  obtain ⟨A1, hA1⟩ : ∃ r : ℝ, r = 2 * 2 ^ k * C0 * (((k : ℝ) + 1) * Ts) * 2 ^ (Mβ + 1) := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ r : ℝ, r = 2 * 2 ^ k * Cw * (((k : ℝ) + 1) * Cz3) * 2 ^ (Mβ + 1) := ⟨_, rfl⟩
  have hA10 : 0 ≤ A1 := by rw [hA1]; positivity
  have hA30 : 0 ≤ A3 := by rw [hA3]; positivity
  obtain ⟨e2, he2⟩ : ∃ r : ℝ, r = Cg * (2 * Mβ + 3) + Ts + Cg * (1 : ℕ) := ⟨_, rfl⟩
  obtain ⟨e3, he3⟩ : ∃ r : ℝ, r = Cg * (Mβ + 1) + Cz3 := ⟨_, rfl⟩
  obtain ⟨emax, hemax⟩ : ∃ r : ℝ, r = max e2 e3 := ⟨_, rfl⟩
  refine ⟨max (max N₁ N₃) N₄, A1 + A1 + A3, emax, by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hS hA j hj hjM t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₃' : N₃ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₄' : N₄ ≤ p.N := le_trans (le_max_right _ _) hN
  have hG := hS.gauge
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hPH := hS.phase t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hP1 := K.P_one
  have hPG : K.P ≤ p.gauge Cg := hG.P
  have hG1 : 1 ≤ p.gauge Cg := le_trans hP1 hPG
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
  set ℓ' : ℝ := p.gammaStar * p.ell with hℓ'def
  have hℓpos : 0 < ℓ' := hPH.ℓ'_pos
  have hell : p.ell = p.N ^ (-(2 * β)) := by unfold Layer.LayerParams.ell; rw [hp]
  have h2ℓ : 2 * ℓ' ≤ 1 := by
    have h1 := hN₃ p.N hN₃'
    have e1' : 2 * ℓ' = (2 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ'def, hell]; ring
    rw [e1', Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
    calc 2 * p.gammaStar ≤ 2 * Real.log p.N ^ Cg := by rw [← hGdef]; linarith
      _ ≤ _ := h1
  have h4ℓ : 4 * ℓ' ≤ g.R₀ := by
    have h1 := hN₄ p.N hN₄'
    rw [← hGdef] at h1
    have hNb : 0 < p.N ^ (2 * β) := Real.rpow_pos_of_pos hNpos _
    have e1' : 4 * ℓ' = (4 * p.gammaStar) * (p.N ^ (2 * β))⁻¹ := by
      rw [hℓ'def, hell, Real.rpow_neg hNpos.le]; ring
    rw [e1', ← div_eq_mul_inv, div_le_iff₀ hNb]
    have h3 : 4 / g.R₀ * p.gauge Cg * g.R₀ = 4 * p.gauge Cg := by field_simp
    calc 4 * p.gammaStar ≤ 4 * p.gauge Cg := by linarith
      _ = 4 / g.R₀ * p.gauge Cg * g.R₀ := h3.symm
      _ ≤ p.N ^ (2 * β) * g.R₀ := mul_le_mul_of_nonneg_right h1 hR.le
      _ = g.R₀ * p.N ^ (2 * β) := mul_comm _ _
  obtain ⟨L, hLdef⟩ : ∃ r : ℝ, r = (2 * ℓ')⁻¹ := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hLdef]; exact (one_le_inv₀ (by positivity)).mpr h2ℓ
  have hLN : L ≤ p.N := by
    rw [hLdef, inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * β)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : p.N ^ (-(2 * β)) ≤ ℓ' := by
      rw [hℓ'def, hell]; exact le_mul_of_one_le_left (by positivity) hγs
    linarith
  have hxc : g.NodeOK (B.xc t) := hS.wf.node_ok t ht
  obtain ⟨W3, hW3s, hW3eq, hW3tay, hW3cn, hW3rem⟩ := hCw (B.xc t) hxc ℓ' hℓpos h2ℓ h4ℓ
  obtain ⟨Tht, Omt, Ut, hThts, _, _, _, hThteq, _, _⟩ :=
    lemma48_e_ring_s_cyl_4_aux_wf_tilde hS.wf hgeo t ht
  have hb2 : Metric.ball (0 : R2) 2 ⊆ Metric.closedBall (0 : R2) 2 := Metric.ball_subset_closedBall
  have hball2ℓ : Metric.ball (0 : R2) (2 * ℓ') ⊆ Metric.closedBall (0 : R2) 2 := fun y hy ↦ by
    rw [Metric.mem_ball] at hy; rw [Metric.mem_closedBall]; linarith
  have hThs : ContDiff ℝ ∞ Tht := hThts
  have hkmax : Mβ + 2 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by rw [hM]; nlinarith
  have hThb : ∀ k' ≤ Mβ + 2, ∀ v : List (Fin 2), v.length ≤ k' → ∀ y ∈ Metric.ball (0 : R2) 2,
      |iteratedPartialDeriv v Tht y| ≤ K.P ^ (Mβ + 3) := by
    intro k' hk' v hv y hy
    have h0 := hS.taylorTh t ht k' (hk'.trans hkmax)
    rw [(Filter.EventuallyEq.iteratedPartialDeriv (hThteq y (hb2 hy)) v).eq_of_nhds]
    refine (BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
        (by positivity) h0 v hv y hy).trans ?_
    exact pow_le_pow_right₀ hP1 (by omega)
  obtain ⟨c1, hc1⟩ : ∃ f : R2 → ℝ, f = fun x ↦ 2 * Tht x := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ f : R2 → ℝ, f = fun x ↦ 2 * pd 0 Tht x := ⟨_, rfl⟩
  have hc1s : ContDiff ℝ ∞ c1 := by rw [hc1]; exact contDiff_const.mul hThs
  have hpds : ContDiff ℝ ∞ (pd 0 Tht) := contDiff_top_iteratedPartialDeriv hThs [0]
  have hc2s : ContDiff ℝ ∞ c2 := by rw [hc2]; exact contDiff_const.mul hpds
  have hc1b : ∀ k' ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k' c1 ≤
      ENNReal.ofReal (2 * K.P ^ (Mβ + 3)) := by
    intro k' hk'
    refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw y hy ↦ ?_
    rw [hc1, Analysis.iterPartial_const_mul, abs_mul]
    exact mul_le_mul (le_of_eq (by norm_num)) (hThb k' (by omega) w hw y hy)
        (abs_nonneg _) (by norm_num)
  have hc2b : ∀ k' ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k' c2 ≤
      ENNReal.ofReal (2 * K.P ^ (Mβ + 3)) := by
    intro k' hk'
    refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw y hy ↦ ?_
    rw [hc2, Analysis.iterPartial_const_mul, abs_mul]
    have h1 : iteratedPartialDeriv w (pd 0 Tht) y = iteratedPartialDeriv (w ++ [0]) Tht y := by
      rw [Analysis.iterPartial_append]; rfl
    rw [h1]
    exact mul_le_mul (le_of_eq (by norm_num)) (hThb (k' + 1) (by omega) _ (by simp; omega) y hy)
        (abs_nonneg _) (by norm_num)
  obtain ⟨hR1s, hR1b⟩ := lemma48_e_ring_s_pot_10_aux_coefRem Mβ k hkM CT hCT0 hCT c1 W3
      (2 * K.P ^ (Mβ + 3)) Cw ℓ'
    hc1s hW3s (by positivity) hCw0 hc1b hW3cn hℓpos h2ℓ
  obtain ⟨hR2s, hR2b⟩ := lemma48_e_ring_s_pot_10_aux_coefRem Mβ k hkM CT hCT0 hCT c2 W3
      (2 * K.P ^ (Mβ + 3)) Cw ℓ'
    hc2s hW3s (by positivity) hCw0 hc2b hW3cn hℓpos h2ℓ
  obtain ⟨R1, hR1⟩ : ∃ f : R2 → ℝ, f = fun x ↦
      c1 x * W3 x - Analysis.taylorTrunc Mβ (fun y ↦ c1 y * W3 y) x := ⟨_, rfl⟩
  obtain ⟨R2', hR2⟩ : ∃ f : R2 → ℝ, f = fun x ↦
      c2 x * W3 x - Analysis.taylorTrunc Mβ (fun y ↦ c2 y * W3 y) x := ⟨_, rfl⟩
  obtain ⟨R3, hR3⟩ : ∃ f : R2 → ℝ, f = fun x ↦ W3 x - Analysis.taylorTrunc Mβ W3 x := ⟨_, rfl⟩
  rw [← hR1] at hR1s hR1b
  rw [← hR2] at hR2s hR2b
  have hR3s : ContDiff ℝ ∞ R3 := by rw [hR3]; exact hW3s.sub (Layer.brace_split_aux_taylor Mβ W3)
  obtain ⟨K1, hK1⟩ : ∃ r : ℝ, r = CT * (2 ^ (Mβ + 1) * (2 * K.P ^ (Mβ + 3)) * Cw) * (2 * ℓ') ^
      (Mβ + 1) := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ r : ℝ, r = Cw * (2 * ℓ') ^ (Mβ + 1) := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have hK30 : 0 ≤ K3 := by rw [hK3]; positivity
  have hR1b' : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v R1 y| ≤ K1 * L ^ v.length := by
    intro v hv y hy; rw [hK1, hLdef]; exact hR1b v hv y hy
  have hR2b' : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v R2' y| ≤ K1 * L ^ v.length := by
    intro v hv y hy; rw [hK1, hLdef]; exact hR2b v hv y hy
  have hR3b' : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v R3 y| ≤ K3 * L ^ v.length := by
    intro v hv y hy; rw [hR3, hK3, hLdef]; exact hW3rem v hv y hy
  obtain ⟨hnR1s, hnR1b⟩ := abs_iteratedPartialDeriv_const_mul_le_pow
      (Metric.ball (0 : R2) (2 * ℓ')) k R1
      (-1) K1 L hR1s hR1b'
  obtain ⟨hnR2s, hnR2b⟩ := abs_iteratedPartialDeriv_const_mul_le_pow
      (Metric.ball (0 : R2) (2 * ℓ')) k R2'
      (-1) K1 L hR2s hR2b'
  obtain ⟨hnR3s, hnR3b⟩ := abs_iteratedPartialDeriv_const_mul_le_pow
      (Metric.ball (0 : R2) (2 * ℓ')) k R3
      (-1) K3 L hR3s hR3b'
  obtain ⟨Fθ, hFθ⟩ : ∃ f : R2 → ℝ, f = Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t :=
    ⟨_, rfl⟩
  obtain ⟨FS1, hFS1⟩ : ∃ f : R2 → ℝ, f =
      Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t := ⟨_, rfl⟩
  obtain ⟨FS2, hFS2⟩ : ∃ f : R2 → ℝ, f =
      Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t := ⟨_, rfl⟩
  obtain ⟨Gz, hGz⟩ : ∃ r : ℝ, r = Ts * Real.log p.N ^ Ts * p.N ^ β := ⟨_, rfl⟩
  have hGz0 : 0 ≤ Gz := by rw [hGz]; positivity
  have hbnd : ∀ (n : ℕ), n ≤ k + 1 → ∀ {F : R2 → ℝ}, Analysis.cnorm n F ≤
      ENNReal.ofReal (T n * Real.log p.N ^ T n * (p.N ^ (-1 + p.β) * p.N ^ (n : ℝ))) →
      Analysis.cn n F ≤ Gz * p.N ^ n := by
    intro n hn F hb
    have hT0 : 0 ≤ T n := zero_le_one.trans (hT1 n)
    have h0 : 0 ≤ T n * Real.log p.N ^ T n * (p.N ^ (-1 + p.β) * p.N ^ (n : ℝ)) := by positivity
    refine (Layer.cn_le_of_cnorm_le h0 hb).trans ?_
    rw [hp, Real.rpow_natCast, hGz]
    have h1 : T n ≤ Ts := hTn n hn
    have h2 : Real.log p.N ^ T n ≤ Real.log p.N ^ Ts := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    have h3 : p.N ^ (-1 + β) ≤ p.N ^ β := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc T n * Real.log p.N ^ T n * (p.N ^ (-1 + β) * p.N ^ n)
        ≤ Ts * Real.log p.N ^ Ts * (p.N ^ β * p.N ^ n) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) hTs0)
            (mul_le_mul_of_nonneg_right h3 (by positivity))
            (by positivity) (by positivity)
      _ = Ts * Real.log p.N ^ Ts * p.N ^ β * p.N ^ n := by ring
  obtain ⟨⟨hFθs, hFθsupp, -⟩, -, ⟨hFS2s, hFS2supp, -⟩, -⟩ :=
    hT 0 p hp hN₁ R K Nprev hS hA j hj hjM t ht
  rw [← hFθ] at hFθs hFθsupp
  rw [← hFS2] at hFS2s hFS2supp
  have hFbθ : ∀ n ≤ k + 1, Analysis.cn n Fθ ≤ Gz * p.N ^ n := by
    intro n hn
    obtain ⟨⟨-, -, hb⟩, -, -, -⟩ := hT n p hp hN₁ R K Nprev hS hA j hj hjM t ht
    rw [← hFθ] at hb
    exact hbnd n hn hb
  have hFbS2 : ∀ n ≤ k + 1, Analysis.cn n FS2 ≤ Gz * p.N ^ n := by
    intro n hn
    obtain ⟨-, -, ⟨-, -, hb⟩, -⟩ := hT n p hp hN₁ R K Nprev hS hA j hj hjM t ht
    rw [← hFS2] at hb
    exact hbnd n hn hb
  have hFS1facts : ContDiff ℝ ∞ FS1 ∧ tsupport FS1 ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ n ≤ k + 1, Analysis.cn n FS1 ≤ Gz * p.N ^ n := by
    rcases Nat.lt_or_ge j 2 with hj1 | hj2
    · have hj0 : j - 1 = 0 := by omega
      have hz : FS1 = fun _ ↦ 0 := by
        rw [hFS1, hj0]; exact (targets_ring_s_cyl_8_aux_sumTo_zero Pr p R Nprev j t).1
      rw [hz]
      refine ⟨contDiff_const, by simp, fun n _ ↦ ?_⟩
      have : Analysis.cn n (fun _ : R2 ↦ (0 : ℝ)) ≤ 0 :=
        Analysis.cn_le_of_forall_le le_rfl fun w _ x ↦ by rw [Analysis.iterPartial_zero]; simp
      exact this.trans (by positivity)
    · have hjm : 1 ≤ j - 1 := by omega
      have hjm' : j - 1 ≤ p.M := by omega
      have hre : FS1 = Layer.Pres2.realTh R.X p.N
          (sumTo (pieceFam Pr p R Nprev (j - 1)) (j - 1)) t := by
        rw [hFS1, targets_ring_s_cyl_8_aux_sumTo_restrict Pr p R Nprev j (j - 1) (by omega)]
      obtain ⟨-, -, ⟨h1, h2, -⟩, -⟩ := hT 0 p hp hN₁ R K Nprev hS hA (j - 1) hjm hjm' t ht
      rw [← hre] at h1 h2
      refine ⟨h1, h2, fun n hn ↦ ?_⟩
      obtain ⟨-, -, ⟨-, -, hb⟩, -⟩ := hT n p hp hN₁ R K Nprev hS hA (j - 1) hjm hjm' t ht
      rw [← hre] at hb
      exact hbnd n hn hb
  obtain ⟨hFS1s, hFS1supp, hFbS1⟩ := hFS1facts
  obtain ⟨hQs, hQsupp, hQb⟩ :=
    lemma48_e_ring_s_pot_10_aux_quadQ k Fθ FS1 FS2 ℓ' Gz p.N hN1 hGz0 hFθs hFθsupp
    hFS1s hFS1supp hFS2s hFS2supp hFbθ hFbS1 hFbS2
  obtain ⟨Q, hQ⟩ : ∃ f : R2 → ℝ, f = fun x ↦ Fθ x * (FS1 x + FS2 x) := ⟨_, rfl⟩
  rw [← hQ] at hQs hQsupp hQb
  obtain ⟨GzQ, hGzQ⟩ : ∃ r : ℝ, r = 2 ^ (k + 1) * (Gz + Gz) * (((k : ℝ) + 2) * Gz) := ⟨_, rfl⟩
  have hGzQ0 : 0 ≤ GzQ := by rw [hGzQ]; positivity
  rw [← hGzQ] at hQb
  have hP1' := Layer.cnorm_mul_pd_envelope_le k Fθ (fun y ↦ (-1) * R1 y) ℓ'
      (|(-1 : ℝ)| * K1) L Gz p.N
      hFθs hFθsupp hnR1s
    (mul_nonneg (abs_nonneg _) hK10) hL1 hLN hGz0 hnR1b hFbθ 0
  obtain ⟨hG1s, hG1supp, hG1n⟩ := hP1'
  have hG2n := Layer.cnorm_mul_le_of_deriv_bound k Fθ (fun y ↦ (-1) * R2' y) ℓ' (|(-1 : ℝ)| * K1) L
      hFθs hFθsupp hnR2s
    (mul_nonneg (abs_nonneg _) hK10) hL1 hnR2b
  have hP3' := Layer.cnorm_mul_pd_envelope_le k Q (fun y ↦ (-1) * R3 y) ℓ'
      (|(-1 : ℝ)| * K3) L GzQ p.N
      hQs hQsupp hnR3s
    (mul_nonneg (abs_nonneg _) hK30) hL1 hLN hGzQ0 hnR3b hQb 0
  obtain ⟨hG3s, hG3supp, hG3n⟩ := hP3'
  have hsum2 : ∑ i ∈ Finset.range (k + 1), Analysis.cn i Fθ * L ^ (k - i) ≤
      ((k : ℝ) + 1) * (Gz * p.N ^ (k + 1)) := by
    have heach : ∀ i ∈ Finset.range (k + 1), Analysis.cn i Fθ * L ^ (k - i) ≤
        Gz * p.N ^ (k + 1) := by
      intro i hi
      have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
      calc Analysis.cn i Fθ * L ^ (k - i) ≤ (Gz * p.N ^ i) * p.N ^ (k - i) :=
            mul_le_mul (hFbθ i (by omega)) (pow_le_pow_left₀ (by linarith) hLN _) (by positivity)
              (by positivity)
        _ = Gz * p.N ^ k := by rw [mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ Gz * p.N ^ (k + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by omega)) hGz0
    refine (Finset.sum_le_sum heach).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have habs1 : |(-1 : ℝ)| = 1 := by norm_num
  have hGzle : Gz ≤ Ts * Real.log p.N ^ Ts * p.N ^ β := le_of_eq hGz
  have hK1le : |(-1 : ℝ)| * K1 ≤ (C0 * p.gauge Cg ^ (1 : ℕ)) * K.P ^ (Mβ + 2) *
      (2 * ℓ') ^ (Mβ + 1) := by
    rw [habs1, one_mul, hK1, hC0, pow_one]
    have : CT * (2 ^ (Mβ + 1) * (2 * K.P ^ (Mβ + 3)) * Cw) * (2 * ℓ') ^ (Mβ + 1)
        = (CT * 2 ^ (Mβ + 2) * Cw * K.P) * K.P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1) := by ring
    rw [this]; gcongr
  have hterm12 : 2 ^ k * (|(-1 : ℝ)| * K1) * (((k : ℝ) + 1) * (Gz * p.N ^ (k + 1))) ≤
      A1 * Real.log p.N ^ e2 * p.N ^ (-2 - 4 * β) := by
    have h := lemma48_e_ring_s_pot_10_aux_arithG k Mβ 1 p.N (p.gauge Cg) β Cg C0 K.P p.gammaStar Ts
        Gz (Real.log p.N)
      hN1 hGdef hlog1 hC00 hP1 hPG hγs hγG hTs0 hGz0 hGzle hβ0 hexpo
    have hrest0 : 0 ≤ ((k : ℝ) + 1) * (Gz * p.N ^ (k + 1)) := by positivity
    calc _ ≤ 2 ^ k * ((C0 * p.gauge Cg ^ (1 : ℕ)) * K.P ^ (Mβ + 2) * (2 * ℓ') ^ (Mβ + 1)) *
          (((k : ℝ) + 1) * (Gz * p.N ^ (k + 1))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hK1le (pow_nonneg zero_le_two _)) hrest0
      _ ≤ 2 *
          (2 ^ k * ((C0 * p.gauge Cg ^ (1 : ℕ)) * K.P ^ (Mβ + 2) *
            (2 * (p.gammaStar * p.N ^ (-(2 * β)))) ^ (Mβ + 1)) *
            (((k : ℝ) + 1) * (Gz * p.N ^ (k + 1)))) := by
          rw [hℓ'def, hell]
          have : 0 ≤ 2 ^ k * ((C0 * p.gauge Cg ^ (1 : ℕ)) * K.P ^ (Mβ + 2) *
              (2 * (p.gammaStar * p.N ^ (-(2 * β)))) ^ (Mβ + 1)) *
            (((k : ℝ) + 1) * (Gz * p.N ^ (k + 1))) := by positivity
          linarith
      _ ≤ _ := by rw [hA1, he2]; exact h
  have hterm3 : 2 ^ k * (|(-1 : ℝ)| * K3) * (((k : ℝ) + 1) * (GzQ * p.N ^ (k + 1))) ≤
      A3 * Real.log p.N ^ e3 * p.N ^ (-2 - 4 * β) := by
    have hGzQle : GzQ ≤ Cz3 * Real.log p.N ^ Cz3 * p.N ^ (2 * β) := by
      rw [hGzQ, hGz, hCz3]; exact lemma48_e_ring_s_pot_10_aux_GzQ k Ts (Real.log p.N) p.N β
          hTs0 hlog1 hNpos
    have h := lemma48_e_ring_s_pot_10_aux_arith3 k Mβ p.N (p.gauge Cg) β Cg Cw p.gammaStar Cz3
        GzQ (Real.log p.N)
      hN1 hGdef hlog1 hCw0 hγs hγG hCz30 hGzQ0 hGzQle hexpo3
    rw [habs1, one_mul, hK3, hℓ'def, hell, hA3, he3]
    have h0 : 0 ≤ 2 ^ k * (Cw * (2 * (p.gammaStar * p.N ^ (-(2 * β)))) ^ (Mβ + 1)) *
        (((k : ℝ) + 1) * (GzQ * p.N ^ (k + 1))) := by
      have := pow_nonneg hNpos.le (k + 1); positivity
    linarith
  have hle1 : Real.log p.N ^ e2 ≤ Real.log p.N ^ emax :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hemax]; exact le_max_left _ _)
  have hle3 : Real.log p.N ^ e3 ≤ Real.log p.N ^ emax :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hemax]; exact le_max_right _ _)
  have hrad : ∀ x, B.rad t x = g.radN (B.xc t) x := fun x ↦ rfl
  have hcube : (fun y ↦ (B.rad t y ^ 3)⁻¹) = fun y ↦ g.radN (B.xc t) y ^ (-3 : ℤ) := by rfl
  have hW3inv : ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'), W3 x = (B.rad t x ^ 3)⁻¹ := by
    intro x hx; rw [hW3eq x hx, hrad, zpow_neg, zpow_ofNat]
  have hball0 : Metric.ball (0 : R2) (2 * ℓ') ∈ 𝓝 (0 : R2) := Metric.ball_mem_nhds 0 (by positivity)
  have hκeq : ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'), B.kappaEffN t x = c1 x * W3 x := by
    intro x hx; rw [hc1, hW3inv x hx]; dsimp only
    rw [(hThteq x (hball2ℓ hx)).eq_of_nhds]
    change 2 * B.Th t x / B.rad t x ^ 3 = _; rw [div_eq_mul_inv]
  have hgzeq : ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'), B.gzField t x = c2 x * W3 x := by
    intro x hx
    have hpd : pd 0 Tht x = pd 0 (B.Th t) x := by unfold pd; rw [(hThteq x (hball2ℓ hx)).fderiv_eq]
    rw [hc2, hW3inv x hx]; dsimp only
    rw [hpd]
    change 2 * pd 0 (B.Th t) x / B.rad t x ^ 3 = _; rw [div_eq_mul_inv]
  have hPMκ : B.PMkappa p.M t = Analysis.taylorTrunc Mβ (fun y ↦ c1 y * W3 y) := by
    change Analysis.taylorTrunc p.M (B.kappaEffN t) = _
    rw [hM]; exact taylorTrunc_congr_of_eventuallyEq Mβ (Filter.eventually_of_mem hball0 hκeq)
  have hPMgz : B.PMgz p.M t = Analysis.taylorTrunc Mβ (fun y ↦ c2 y * W3 y) := by
    change Analysis.taylorTrunc p.M (B.gzField t) = _
    rw [hM]; exact taylorTrunc_congr_of_eventuallyEq Mβ (Filter.eventually_of_mem hball0 hgzeq)
  have hPM3 : B.PMinvR3 p.M t = Analysis.taylorTrunc Mβ W3 := by
    change Analysis.taylorTrunc p.M (fun y ↦ (B.rad t y ^ 3)⁻¹) = _
    rw [hM, hcube, ← hW3tay]
  have hQeq : (fun y ↦ Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t y *
      (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y +
        Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t y)) = Q := by
    rw [hQ, hFθ, hFS1, hFS2]; rfl
  have hFθ' : Layer.Pres2.realTh R.X p.N ((pieceFam Pr p R Nprev j) j) t = Fθ := by rw [hFθ]; rfl
  have hoff : ∀ {F : R2 → ℝ}, tsupport F ⊆ Metric.ball (0 : R2) ℓ' →
      ∀ x, x ∉ Metric.ball (0 : R2) (2 * ℓ') →
      F x = 0 ∧ pd 0 F x = 0 := by
    intro F hF x hx
    have hx' : x ∉ tsupport F :=
      fun h ↦ hx (by have := hF h; rw [mem_ball_zero_iff] at this ⊢; linarith)
    refine ⟨image_eq_zero_of_notMem_tsupport hx', ?_⟩
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hx' (tsupport_fderiv_apply_subset ℝ (e 0) h)
  have hid : Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev j) j t =
      fun x ↦ ((-1) * R1 x) * pd 0 Fθ x + Fθ x * ((-1) * R2' x) + ((-1) * R3 x) * pd 0 Q x := by
    funext x
    unfold Def46r.FgO_torqueRem
    rw [hQeq, hFθ', hPMκ, hPMgz, hPM3]
    by_cases hx : x ∈ Metric.ball (0 : R2) (2 * ℓ')
    · rw [hκeq x hx, hgzeq x hx, ← hW3inv x hx, hR1, hR2, hR3]; ring
    · obtain ⟨h1, h2⟩ := hoff hFθsupp x hx
      obtain ⟨-, h4⟩ := hoff hQsupp x hx
      rw [h1, h2, h4]; ring
  have hcast : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ (k : ℕ∞) f :=
    fun hf ↦ hf.of_le (by exact_mod_cast le_top)
  have hG2s : ContDiff ℝ ∞ (fun x ↦ Fθ x * ((-1) * R2' x)) := hFθs.mul hnR2s
  refine ⟨_, (hG1s.add hG2s).add hG3s, ?_, ?_, hid⟩
  · refine (tsupport_add _ _).trans
        (Set.union_subset ((tsupport_add _ _).trans (Set.union_subset hG1supp ?_)) hG3supp)
    exact (tsupport_mul_subset_left (f := Fθ) (g := fun x ↦ (-1) * R2' x)).trans hFθsupp
  · rw [hm0, hp]
    refine (Analysis.cnorm_add_le (hcast (hG1s.add hG2s)) (hcast hG3s)).trans ?_
    refine (add_le_add (Analysis.cnorm_add_le (hcast hG1s) (hcast hG2s)) le_rfl).trans ?_
    refine (add_le_add (add_le_add hG1n hG2n) hG3n).trans ?_
    have hb2 : 2 ^ k * (|(-1 : ℝ)| * K1) * ∑ i ∈ Finset.range (k + 1),
        Analysis.cn i Fθ * L ^ (k - i)
        ≤ 2 ^ k * (|(-1 : ℝ)| * K1) * (((k : ℝ) + 1) * (Gz * p.N ^ (k + 1))) :=
      mul_le_mul_of_nonneg_left hsum2
        (mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg (abs_nonneg _) hK10))
    have hq1 : 0 ≤ 2 ^ k * (|(-1 : ℝ)| * K1) * (((k : ℝ) + 1) * (Gz * p.N ^ (k + 1))) := by
      have := pow_nonneg hNpos.le (k + 1)
      exact mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg (abs_nonneg _) hK10))
          (by positivity)
    have hq2 : 0 ≤ 2 ^ k * (|(-1 : ℝ)| * K1) * ∑ i ∈ Finset.range (k + 1),
        Analysis.cn i Fθ * L ^ (k - i) := by
      have : ∀ i ∈ Finset.range (k + 1), 0 ≤ Analysis.cn i Fθ * L ^ (k - i) := fun i _ ↦ by
        have := Analysis.cn_nonneg i Fθ; have : (0 : ℝ) ≤ L := by linarith
        positivity
      exact mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg (abs_nonneg _) hK10))
          (Finset.sum_nonneg this)
    have hq3 : 0 ≤ 2 ^ k * (|(-1 : ℝ)| * K3) * (((k : ℝ) + 1) * (GzQ * p.N ^ (k + 1))) := by
      have := pow_nonneg hNpos.le (k + 1)
      exact mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (mul_nonneg (abs_nonneg _) hK30))
          (by positivity)
    rw [← ENNReal.ofReal_add hq1 hq2, ← ENNReal.ofReal_add (add_nonneg hq1 hq2) hq3]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 2 ^ k * (|(-1 : ℝ)| * K1) * (((k : ℝ) + 1) * (Gz * p.N ^ (k + 1)))
          + 2 ^ k * (|(-1 : ℝ)| * K1) * ∑ i ∈ Finset.range (k + 1), Analysis.cn i Fθ * L ^ (k - i)
          + 2 ^ k * (|(-1 : ℝ)| * K3) * (((k : ℝ) + 1) * (GzQ * p.N ^ (k + 1)))
        ≤ A1 * Real.log p.N ^ e2 * p.N ^ (-2 - 4 * β) + A1 * Real.log p.N ^ e2 * p.N ^ (-2 - 4 * β)
          + A3 * Real.log p.N ^ e3 * p.N ^ (-2 - 4 * β) :=
            add_le_add (add_le_add hterm12 (hb2.trans hterm12)) hterm3
      _ ≤ A1 * Real.log p.N ^ emax * p.N ^ (-2 - 4 * β) + A1 * Real.log p.N ^ emax *
          p.N ^ (-2 - 4 * β)
          + A3 * Real.log p.N ^ emax * p.N ^ (-2 - 4 * β) := by gcongr
      _ = (A1 + A1 + A3) * Real.log p.N ^ emax * p.N ^ (-2 - 4 * β) := by ring

/-- Product of two envelopes supported in the ball of radius `ℓ'` with `C^n` norms at most
`GV N ^ n` and `Gz N ^ n`: supported there with `C^n` norm at most `2 ^ k GV (k + 1) Gz N ^ n`. -/
private theorem lemma48_e_ring_s_pot_10_aux_prodVF (k : ℕ) (V F : R2 → ℝ)
    (ℓ' GV Gz N : ℝ) (hN1 : 1 ≤ N)
    (hGV : 0 ≤ GV) (hGz0 : 0 ≤ Gz) (hVs : ContDiff ℝ ∞ V)
    (hVsupp : tsupport V ⊆ Metric.ball (0 : R2) ℓ')
    (hFs : ContDiff ℝ ∞ F) (hFsupp : tsupport F ⊆ Metric.ball (0 : R2) ℓ')
    (hVb : ∀ n ≤ k, Analysis.cn n V ≤ GV * N ^ n) (hFb : ∀ n ≤ k, Analysis.cn n F ≤ Gz * N ^ n) :
    ContDiff ℝ ∞ (fun x ↦ F x * V x) ∧ tsupport (fun x ↦ F x * V x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ n ≤ k, Analysis.cn n (fun x ↦ F x * V x) ≤ (2 ^ k * GV * (((k : ℝ) + 1) * Gz)) * N ^ n := by
  have hVc : HasCompactSupport V :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport _)
      (hVsupp.trans Metric.ball_subset_closedBall)
  have hVpt : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v V y| ≤ GV * N ^ v.length := by
    intro v hv y _
    have htop : Analysis.cnorm v.length V ≠ ⊤ :=
      (Analysis.cnorm_lt_top (hVs.of_le (by exact_mod_cast le_top)) hVc).ne
    exact (Analysis.abs_iterPartial_le_cn htop v le_rfl y).trans (hVb _ hv)
  refine ⟨hFs.mul hVs, (tsupport_mul_subset_left (f := F) (g := V)).trans hFsupp, fun n hn ↦ ?_⟩
  have h1 := Layer.cnorm_mul_le_of_deriv_bound n F V ℓ' GV N hFs hFsupp hVs hGV hN1 (fun v hv y hy ↦
      hVpt v (hv.trans hn) y hy)
  have hsum : ∑ i ∈ Finset.range (n + 1), Analysis.cn i F * N ^ (n - i) ≤
      ((n : ℝ) + 1) * (Gz * N ^ n) := by
    have heach : ∀ i ∈ Finset.range (n + 1), Analysis.cn i F * N ^ (n - i) ≤ Gz * N ^ n := by
      intro i hi
      have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
      calc Analysis.cn i F * N ^ (n - i) ≤
            (Gz * N ^ i) * N ^ (n - i) := mul_le_mul_of_nonneg_right (hFb i (by omega))
            (by positivity)
        _ = Gz * N ^ n := by rw [mul_assoc, ← pow_add]; congr 2; omega
    refine (Finset.sum_le_sum heach).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h0 : 0 ≤ 2 ^ n * GV * ∑ i ∈ Finset.range (n + 1), Analysis.cn i F * N ^ (n - i) := by
    have : ∀ i ∈ Finset.range (n + 1), 0 ≤ Analysis.cn i F * N ^ (n - i) := fun i _ ↦ by
      have := Analysis.cn_nonneg i F; positivity
    have := Finset.sum_nonneg this; positivity
  refine (Layer.cn_le_of_cnorm_le h0 h1).trans ?_
  have h2n : (2 : ℝ) ^ n ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hn
  have hn1 : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn
  have hn2 : (n : ℝ) + 1 ≤ (k : ℝ) + 1 := by linarith
  calc 2 ^ n * GV * ∑ i ∈ Finset.range (n + 1), Analysis.cn i F * N ^ (n - i)
      ≤ 2 ^ n * GV * (((n : ℝ) + 1) * (Gz * N ^ n)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 2 ^ k * GV * (((k : ℝ) + 1) * (Gz * N ^ n)) := by gcongr
    _ = _ := by ring

/-- Arithmetic absorbing the constants of `lemma48_e_ring_s_pot_10_aux_prodVF` into one power of
`log N` times `N ^ (2β)`. -/
private theorem lemma48_e_ring_s_pot_10_aux_GzH (k : ℕ) (Cu Ts lg N β : ℝ)
    (hCu : 0 ≤ Cu) (hTs : 0 ≤ Ts)
    (hlg : 1 ≤ lg) (hN : 0 < N) :
    2 * (2 ^ k * (Cu * lg ^ Cu * N ^ β) * (((k : ℝ) + 1) * (Ts * lg ^ Ts * N ^ β)))
      ≤ (2 ^ (k + 1) * ((k : ℝ) + 1) * Cu * Ts + Cu + Ts) * lg ^
        (2 ^ (k + 1) * ((k : ℝ) + 1) * Cu * Ts + Cu + Ts) * N ^ (2 * β) := by
  have hlgpos : 0 < lg := by linarith
  have hl1 : lg ^ Cu * lg ^ Ts = lg ^ (Cu + Ts) := by rw [← Real.rpow_add hlgpos]
  have hsq : 0 ≤ 2 ^ (k + 1) * ((k : ℝ) + 1) * Cu * Ts := by positivity
  have hl2 : lg ^ (Cu + Ts) ≤ lg ^ (2 ^ (k + 1) * ((k : ℝ) + 1) * Cu * Ts + Cu + Ts) :=
    Real.rpow_le_rpow_of_exponent_le hlg (by linarith)
  have hN2 : N ^ β * N ^ β = N ^ (2 * β) := by rw [← Real.rpow_add hN]; ring_nf
  calc 2 * (2 ^ k * (Cu * lg ^ Cu * N ^ β) * (((k : ℝ) + 1) * (Ts * lg ^ Ts * N ^ β)))
      = (2 ^ (k + 1) * ((k : ℝ) + 1) * Cu * Ts) * (lg ^ Cu * lg ^ Ts) * (N ^ β * N ^ β) := by ring
    _ ≤ (2 ^ (k + 1) * ((k : ℝ) + 1) * Cu * Ts + Cu + Ts) * lg ^
        (2 ^ (k + 1) * ((k : ℝ) + 1) * Cu * Ts + Cu + Ts) * N ^ (2 * β) := by
        rw [hl1, hN2]; gcongr; linarith

/-- The stretching remainder of piece `j` is a smooth function supported in the ball of radius
`γ* ℓ` with `C^{m0}` norm at most `A (log N) ^ e N ^ (-2 - 4β)`. -/
private theorem lemma48_e_ring_s_pot_10_aux_coreS (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (htar : (∃ Nthr : ℝ, ∀ k : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ∧
          tsupport (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
          tsupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ∧
          tsupport (Layer.Pres2.realTh R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realTh R.X p.N
            (sumTo (pieceFam Pr p R Nprev j) j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)))) ∧
        (ContDiff ℝ ∞ (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ∧
          tsupport (Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Layer.Pres2.realOm R.X p.N
            (sumTo (pieceFam Pr p R Nprev j) j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k)))))
    (hV : (∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ (P : Layer.Pres2),
        (P = (pieceFam Pr p R Nprev j) j ∨ P = sumTo (pieceFam Pr p R Nprev j) j ∨
          P = sumTo (pieceFam Pr p R Nprev j) (j - 1)) →
        ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N P t x i) ∧
          tsupport (fun x ↦ Def46r.vMf B R p.N P t x i) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          ∀ n ≤ p.m0 + 1, Analysis.cnorm n (fun x ↦ Def46r.vMf B R p.N P t x i) ≤
            ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n)))) :
    ∃ Nthr A e : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ∃ G : R2 → ℝ, ContDiff ℝ ∞ G ∧ tsupport G ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm p.m0 G ≤ ENNReal.ofReal (A * Real.log p.N ^ e * p.N ^ (-2 - 4 * p.β)) ∧
          Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev j) j t = G := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  have hR := g.R₀_pos
  have hexpo3 := lemma48_e_ring_s_pot_10_aux_expo3 β hβ0 hβ80 k Mβ hkdef hMβ
  have hkM : k ≤ Mβ + 1 := by
    have : (k : ℝ) ≤ (Mβ : ℝ) + 1 := by nlinarith
    exact_mod_cast this
  obtain ⟨Cw, hCw0, hCw⟩ :=
    exists_smooth_radial_weight g Mβ k hkM (-1) (Or.inr (Or.inl rfl))
  obtain ⟨N₁, htar'⟩ := htar
  choose T hT1 hT using htar'
  obtain ⟨Ts, hTsdef⟩ : ∃ r : ℝ, r = ∑ n ∈ Finset.range (k + 2), T n := ⟨_, rfl⟩
  have hTn : ∀ n ≤ k + 1, T n ≤ Ts := fun n hn ↦ by
    rw [hTsdef]
    exact Finset.single_le_sum (f := T) (fun i _ ↦ zero_le_one.trans (hT1 i))
      (Finset.mem_range.mpr (by omega))
  have hTs1 : 1 ≤ Ts := (hT1 0).trans (hTn 0 (by omega))
  have hTs0 : 0 ≤ Ts := by linarith
  obtain ⟨N₂, Cu, hCu1, hVall⟩ := hV
  have hCu0 : 0 ≤ Cu := by linarith
  obtain ⟨N₃, hN₃⟩ := Layer.polylog_absorb 2 Cg (2 * β) (by linarith)
  obtain ⟨N₄, hN₄⟩ := Layer.polylog_absorb (4 / g.R₀) Cg (2 * β) (by linarith)
  obtain ⟨CzH, hCzH⟩ : ∃ r : ℝ, r = 2 ^ (k + 1) * ((k : ℝ) + 1) * Cu * Ts + Cu + Ts := ⟨_, rfl⟩
  have hCzH0 : 0 ≤ CzH := by rw [hCzH]; positivity
  obtain ⟨A, hAdef⟩ : ∃ r : ℝ, r = 2 * 2 ^ k * Cw * (((k : ℝ) + 1) * (CzH + CzH)) * 2 ^ (Mβ + 1) :=
    ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  refine ⟨max (max (max N₁ N₂) N₃) N₄, A, Cg * (Mβ + 1) + (CzH + CzH), hA0, ?_⟩
  intro p hp hN κ B R K Nprev hS hA j hj hjM t ht
  have hN₁ : N₁ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN₃' : N₃ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₄' : N₄ ≤ p.N := le_trans (le_max_right _ _) hN
  have hG := hS.gauge
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hPH := hS.phase t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hP1 := K.P_one
  have hPG : K.P ≤ p.gauge Cg := hG.P
  have hG1 : 1 ≤ p.gauge Cg := le_trans hP1 hPG
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hGdef : p.gauge Cg = Real.log p.N ^ Cg := rfl
  set ℓ' : ℝ := p.gammaStar * p.ell with hℓ'def
  have hℓpos : 0 < ℓ' := hPH.ℓ'_pos
  have hell : p.ell = p.N ^ (-(2 * β)) := by unfold Layer.LayerParams.ell; rw [hp]
  have h2ℓ : 2 * ℓ' ≤ 1 := by
    have h1 := hN₃ p.N hN₃'
    have e1' : 2 * ℓ' = (2 * p.gammaStar) * p.N ^ (-(2 * β)) := by rw [hℓ'def, hell]; ring
    rw [e1', Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
    calc 2 * p.gammaStar ≤ 2 * Real.log p.N ^ Cg := by rw [← hGdef]; linarith
      _ ≤ _ := h1
  have h4ℓ : 4 * ℓ' ≤ g.R₀ := by
    have h1 := hN₄ p.N hN₄'
    rw [← hGdef] at h1
    have hNb : 0 < p.N ^ (2 * β) := Real.rpow_pos_of_pos hNpos _
    have e1' : 4 * ℓ' = (4 * p.gammaStar) * (p.N ^ (2 * β))⁻¹ := by
      rw [hℓ'def, hell, Real.rpow_neg hNpos.le]; ring
    rw [e1', ← div_eq_mul_inv, div_le_iff₀ hNb]
    have h3 : 4 / g.R₀ * p.gauge Cg * g.R₀ = 4 * p.gauge Cg := by field_simp
    calc 4 * p.gammaStar ≤ 4 * p.gauge Cg := by linarith
      _ = 4 / g.R₀ * p.gauge Cg * g.R₀ := h3.symm
      _ ≤ p.N ^ (2 * β) * g.R₀ := mul_le_mul_of_nonneg_right h1 hR.le
      _ = g.R₀ * p.N ^ (2 * β) := mul_comm _ _
  obtain ⟨L, hLdef⟩ : ∃ r : ℝ, r = (2 * ℓ')⁻¹ := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hLdef]; exact (one_le_inv₀ (by positivity)).mpr h2ℓ
  have hLN : L ≤ p.N := by
    rw [hLdef, inv_le_comm₀ (by positivity) hNpos]
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * β)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h2 : p.N ^ (-(2 * β)) ≤ ℓ' := by
      rw [hℓ'def, hell]; exact le_mul_of_one_le_left (by positivity) hγs
    linarith
  have hxc : g.NodeOK (B.xc t) := hS.wf.node_ok t ht
  obtain ⟨W, hWs, hWeq, hWtay, -, hWrem⟩ := hCw (B.xc t) hxc ℓ' hℓpos h2ℓ h4ℓ
  obtain ⟨Rw, hRw⟩ : ∃ f : R2 → ℝ, f = fun x ↦ W x - Analysis.taylorTrunc Mβ W x := ⟨_, rfl⟩
  have hRws : ContDiff ℝ ∞ Rw := by rw [hRw]; exact hWs.sub (Layer.brace_split_aux_taylor Mβ W)
  obtain ⟨KR, hKR⟩ : ∃ r : ℝ, r = Cw * (2 * ℓ') ^ (Mβ + 1) := ⟨_, rfl⟩
  have hKR0 : 0 ≤ KR := by rw [hKR]; positivity
  have hRwb : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v Rw y| ≤ KR * L ^ v.length := by
    intro v hv y hy; rw [hRw, hKR, hLdef]; exact hWrem v hv y hy
  obtain ⟨hnRs, hnRb⟩ := abs_iteratedPartialDeriv_const_mul_le_pow
      (Metric.ball (0 : R2) (2 * ℓ')) k Rw
      (-1) KR L hRws hRwb
  obtain ⟨Fω, hFω⟩ : ∃ f : R2 → ℝ, f = Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev j) t :=
    ⟨_, rfl⟩
  obtain ⟨FS, hFS⟩ : ∃ f : R2 → ℝ, f =
      Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t := ⟨_, rfl⟩
  obtain ⟨V1, hV1⟩ : ∃ f : R2 → ℝ, f = fun x ↦
      Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1 := ⟨_, rfl⟩
  obtain ⟨V2, hV2⟩ : ∃ f : R2 → ℝ, f = fun x ↦
      Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t x 1 := ⟨_, rfl⟩
  obtain ⟨Gz, hGz⟩ : ∃ r : ℝ, r = Ts * Real.log p.N ^ Ts * p.N ^ β := ⟨_, rfl⟩
  have hGz0 : 0 ≤ Gz := by rw [hGz]; positivity
  obtain ⟨GV, hGV⟩ : ∃ r : ℝ, r = Cu * Real.log p.N ^ Cu * p.N ^ β := ⟨_, rfl⟩
  have hGV0 : 0 ≤ GV := by rw [hGV]; positivity
  have hbnd : ∀ (n : ℕ), n ≤ k + 1 → ∀ {F : R2 → ℝ}, Analysis.cnorm n F ≤
      ENNReal.ofReal (T n * Real.log p.N ^ T n * p.N ^ (p.β + n)) →
      Analysis.cn n F ≤ Gz * p.N ^ n := by
    intro n hn F hb
    have hT0 : 0 ≤ T n := zero_le_one.trans (hT1 n)
    have h0 : 0 ≤ T n * Real.log p.N ^ T n * p.N ^ (p.β + (n : ℝ)) := by positivity
    refine (Layer.cn_le_of_cnorm_le h0 hb).trans ?_
    rw [hp, Real.rpow_add hNpos, Real.rpow_natCast, hGz]
    have h1 : T n ≤ Ts := hTn n hn
    have h2 : Real.log p.N ^ T n ≤ Real.log p.N ^ Ts := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    calc T n * Real.log p.N ^ T n * (p.N ^ β * p.N ^ n)
        ≤ Ts * Real.log p.N ^ Ts * (p.N ^ β * p.N ^ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) hTs0) (by positivity)
      _ = Ts * Real.log p.N ^ Ts * p.N ^ β * p.N ^ n := by ring
  have hbndV : ∀ (n : ℕ), ∀ {F : R2 → ℝ}, Analysis.cnorm n F ≤
      ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n)) →
      Analysis.cn n F ≤ GV * p.N ^ n := by
    intro n F hb
    have h0 : 0 ≤ Cu * Real.log p.N ^ Cu * p.N ^ (p.β + (n : ℝ)) := by positivity
    refine (Layer.cn_le_of_cnorm_le h0 hb).trans (le_of_eq ?_)
    rw [hp, Real.rpow_add hNpos, Real.rpow_natCast, hGV]; ring
  obtain ⟨-, ⟨hFωs, hFωsupp, -⟩, -, ⟨hFSs, hFSsupp, -⟩⟩ :=
    hT 0 p hp hN₁ R K Nprev hS hA j hj hjM t ht
  rw [← hFω] at hFωs hFωsupp
  rw [← hFS] at hFSs hFSsupp
  have hFbω : ∀ n ≤ k, Analysis.cn n Fω ≤ Gz * p.N ^ n := by
    intro n hn
    obtain ⟨-, ⟨-, -, hb⟩, -, -⟩ := hT n p hp hN₁ R K Nprev hS hA j hj hjM t ht
    rw [← hFω] at hb
    exact hbnd n (by omega) hb
  have hFbS : ∀ n ≤ k, Analysis.cn n FS ≤ Gz * p.N ^ n := by
    intro n hn
    obtain ⟨-, -, -, ⟨-, -, hb⟩⟩ := hT n p hp hN₁ R K Nprev hS hA j hj hjM t ht
    rw [← hFS] at hb
    exact hbnd n (by omega) hb
  obtain ⟨hV1s, hV1supp, hV1n⟩ := hVall p hp hN₂ R K Nprev hS hA j hj hjM t ht _ (Or.inl rfl) 1
  obtain ⟨hV2s, hV2supp, hV2n⟩ :=
    hVall p hp hN₂ R K Nprev hS hA j hj hjM t ht _ (Or.inr (Or.inr rfl)) 1
  rw [← hV1] at hV1s hV1supp hV1n
  rw [← hV2] at hV2s hV2supp hV2n
  have hV1b : ∀ n ≤ k, Analysis.cn n V1 ≤ GV * p.N ^ n :=
    fun n hn ↦ hbndV n (hV1n n (by rw [hm0]; omega))
  have hV2b : ∀ n ≤ k, Analysis.cn n V2 ≤ GV * p.N ^ n :=
    fun n hn ↦ hbndV n (hV2n n (by rw [hm0]; omega))
  obtain ⟨hH1s, hH1supp, hH1b⟩ :=
    lemma48_e_ring_s_pot_10_aux_prodVF k V1 FS ℓ' GV Gz p.N hN1 hGV0 hGz0 hV1s hV1supp
    hFSs hFSsupp hV1b hFbS
  obtain ⟨hH2s, hH2supp, hH2b⟩ :=
    lemma48_e_ring_s_pot_10_aux_prodVF k V2 Fω ℓ' GV Gz p.N hN1 hGV0 hGz0 hV2s hV2supp
    hFωs hFωsupp hV2b hFbω
  obtain ⟨GzP, hGzP⟩ : ∃ r : ℝ, r = 2 ^ k * GV * (((k : ℝ) + 1) * Gz) := ⟨_, rfl⟩
  have hGzP0 : 0 ≤ GzP := by rw [hGzP]; positivity
  rw [← hGzP] at hH1b hH2b
  obtain ⟨H, hH⟩ : ∃ f : R2 → ℝ, f = fun x ↦ FS x * V1 x + Fω x * V2 x := ⟨_, rfl⟩
  have hHs : ContDiff ℝ ∞ H := by rw [hH]; exact hH1s.add hH2s
  have hHsupp : tsupport H ⊆ Metric.ball (0 : R2) ℓ' := by
    rw [hH]; exact (tsupport_add _ _).trans (Set.union_subset hH1supp hH2supp)
  have hcast : ∀ {f : R2 → ℝ} (n : ℕ), ContDiff ℝ ∞ f → ContDiff ℝ (n : ℕ∞) f :=
    fun n hf ↦ hf.of_le (by exact_mod_cast le_top)
  have hcpt : ∀ {F : R2 → ℝ}, tsupport F ⊆ Metric.ball (0 : R2) ℓ' → HasCompactSupport F := fun hF ↦
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport _)
      (hF.trans Metric.ball_subset_closedBall)
  have hHb : ∀ n ≤ k, Analysis.cn n H ≤ (GzP + GzP) * p.N ^ n := by
    intro n hn
    have ht1 : Analysis.cnorm n (fun x ↦ FS x * V1 x) ≠ ⊤ :=
      (Analysis.cnorm_lt_top (hcast n hH1s) (hcpt hH1supp)).ne
    have ht2 : Analysis.cnorm n (fun x ↦ Fω x * V2 x) ≠ ⊤ :=
      (Analysis.cnorm_lt_top (hcast n hH2s) (hcpt hH2supp)).ne
    refine Analysis.cn_le_of_forall_le (by positivity) fun w hw x ↦ ?_
    rw [hH, Analysis.iterPartial_add (hcast n hH1s) (hcast n hH2s) w hw]
    calc |iteratedPartialDeriv w (fun x ↦ FS x * V1 x) x +
          iteratedPartialDeriv w (fun x ↦ Fω x * V2 x) x|
        ≤ |iteratedPartialDeriv w (fun x ↦ FS x * V1 x) x| +
          |iteratedPartialDeriv w (fun x ↦ Fω x * V2 x) x| := abs_add_le _ _
      _ ≤ Analysis.cn n (fun x ↦ FS x * V1 x) + Analysis.cn n (fun x ↦ Fω x * V2 x) :=
          add_le_add (Analysis.abs_iterPartial_le_cn ht1 w hw x)
            (Analysis.abs_iterPartial_le_cn ht2 w hw x)
      _ ≤ GzP * p.N ^ n + GzP * p.N ^ n := add_le_add (hH1b n hn) (hH2b n hn)
      _ = (GzP + GzP) * p.N ^ n := by ring
  have hprod := Layer.cnorm_mul_le_of_deriv_bound k H (fun y ↦ (-1) * Rw y) ℓ' (|(-1 : ℝ)| * KR) L
      hHs hHsupp hnRs
    (mul_nonneg (abs_nonneg _) hKR0) hL1 hnRb
  have hsum : ∑ i ∈ Finset.range (k + 1), Analysis.cn i H * L ^ (k - i) ≤
      ((k : ℝ) + 1) * ((GzP + GzP) * p.N ^ (k + 1)) := by
    have heach : ∀ i ∈ Finset.range (k + 1), Analysis.cn i H * L ^ (k - i) ≤
        (GzP + GzP) * p.N ^ (k + 1) := by
      intro i hi
      have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
      calc Analysis.cn i H * L ^ (k - i) ≤ ((GzP + GzP) * p.N ^ i) * p.N ^ (k - i) :=
            mul_le_mul (hHb i hi') (pow_le_pow_left₀ (by linarith) hLN _) (by positivity)
              (by positivity)
        _ = (GzP + GzP) * p.N ^ k := by rw [mul_assoc, ← pow_add]; congr 2; omega
        _ ≤ (GzP + GzP) * p.N ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by omega)) (by positivity)
    refine (Finset.sum_le_sum heach).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have habs1 : |(-1 : ℝ)| = 1 := by norm_num
  have hGzPle : GzP + GzP ≤ (CzH + CzH) * Real.log p.N ^ (CzH + CzH) * p.N ^ (2 * β) := by
    have h1 : 2 * GzP ≤ CzH * Real.log p.N ^ CzH * p.N ^ (2 * β) := by
      rw [hGzP, hGV, hGz, hCzH]; exact lemma48_e_ring_s_pot_10_aux_GzH k Cu Ts (Real.log p.N) p.N β
          hCu0 hTs0 hlog1 hNpos
    have h2 : Real.log p.N ^ CzH ≤ Real.log p.N ^ (CzH + CzH) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    calc GzP + GzP = 2 * GzP := by ring
      _ ≤ CzH * Real.log p.N ^ CzH * p.N ^ (2 * β) := h1
      _ ≤ (CzH + CzH) * Real.log p.N ^ (CzH + CzH) * p.N ^ (2 * β) := by gcongr; linarith
  have harith := lemma48_e_ring_s_pot_10_aux_arith3 k Mβ p.N (p.gauge Cg) β Cg Cw p.gammaStar
      (CzH + CzH) (GzP + GzP)
    (Real.log p.N) hN1 hGdef hlog1 hCw0 hγs hγG (by positivity) (by positivity) hGzPle hexpo3
  have hfin : 2 ^ k * (|(-1 : ℝ)| * KR) * ∑ i ∈ Finset.range (k + 1), Analysis.cn i H * L ^ (k - i)
      ≤ A * Real.log p.N ^ (Cg * (Mβ + 1) + (CzH + CzH)) * p.N ^ (-2 - 4 * β) := by
    have hq : 0 ≤ 2 ^ k * (Cw * (2 * (p.gammaStar * p.N ^ (-(2 * β)))) ^ (Mβ + 1)) *
        (((k : ℝ) + 1) * ((GzP + GzP) * p.N ^ (k + 1))) := by
      have := pow_nonneg hNpos.le (k + 1); positivity
    rw [habs1, one_mul]
    calc 2 ^ k * KR * ∑ i ∈ Finset.range (k + 1), Analysis.cn i H * L ^ (k - i)
        ≤ 2 ^ k * KR * (((k : ℝ) + 1) * ((GzP + GzP) * p.N ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (pow_nonneg zero_le_two _) hKR0)
      _ = 2 ^ k * (Cw * (2 * (p.gammaStar * p.N ^ (-(2 * β)))) ^ (Mβ + 1)) *
          (((k : ℝ) + 1) * ((GzP + GzP) * p.N ^ (k + 1))) := by
          cas
      _ ≤ _ := by rw [hAdef]; linarith
  have hrad : ∀ x, B.rad t x = g.radN (B.xc t) x := fun x ↦ rfl
  have hWinv : ∀ x ∈ Metric.ball (0 : R2) (2 * ℓ'), W x = (B.rad t x)⁻¹ := by
    intro x hx; rw [hWeq x hx, hrad, zpow_neg, zpow_one]
  have hPMinv : B.PMinvR p.M t = Analysis.taylorTrunc Mβ W := by
    have h1 : (fun y ↦ (B.rad t y)⁻¹) = fun y ↦ g.radN (B.xc t) y ^ (-1 : ℤ) := by cas
    change Analysis.taylorTrunc p.M (fun y ↦ (B.rad t y)⁻¹) = _
    rw [hM, h1, ← hWtay]
  have hoff : ∀ {F : R2 → ℝ}, tsupport F ⊆ Metric.ball (0 : R2) ℓ' →
      ∀ x, x ∉ Metric.ball (0 : R2) (2 * ℓ') → F x = 0 := by
    intro F hF x hx
    exact image_eq_zero_of_notMem_tsupport fun h ↦
        hx (by have := hF h; rw [mem_ball_zero_iff] at this ⊢; linarith)
  have hid : Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev j) j t = fun x ↦
      H x * ((-1) * Rw x) := by
    funext x
    unfold Def46r.FgO_stretchRem
    have e1 : Layer.Pres2.realOm R.X p.N ((pieceFam Pr p R Nprev j) j) t x =
        Fω x := by rw [hFω]; rfl
    have e2 : Layer.Pres2.realOm R.X p.N (sumTo (pieceFam Pr p R Nprev j) j) t x =
        FS x := by rw [hFS]
    have e3 : Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x 1 = V1 x := by rw [hV1]
    have e4 : Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) (j - 1)) t x 1 =
        V2 x := by rw [hV2]
    rw [e1, e2, e3, e4, hPMinv, hH]
    by_cases hx : x ∈ Metric.ball (0 : R2) (2 * ℓ')
    · rw [← hWinv x hx, hRw]; ring
    · have ha := hoff hFωsupp x hx
      have hb := hoff hFSsupp x hx
      beta_reduce
      rw [ha, hb]; ring
  refine ⟨fun x ↦ H x * ((-1) * Rw x), hHs.mul hnRs,
      (tsupport_mul_subset_left (f := H) (g := fun x ↦ (-1) * Rw x)).trans hHsupp,
    ?_, hid⟩
  rw [hm0, hp]
  exact hprod.trans (ENNReal.ofReal_le_ofReal hfin)

/-- `TLop` is additive on smooth amplitudes, as an equality of functions. -/
private theorem lemma48_e_ring_s_cyl_8_aux_TLop_add (rg : RingGeom) (xc : R2) (N : ℝ)
    (φl : R2 → ℝ) {a b : R2 → ℂ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    TLop rg xc N φl (fun x ↦ a x + b x) = fun x ↦ TLop rg xc N φl a x + TLop rg xc N φl b x := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have had : Differentiable ℝ a := ha.differentiable hinf
  have hbd : Differentiable ℝ b := hb.differentiable hinf
  have hpa : ∀ i, ContDiff ℝ ∞ (Layer.pdC i a) := fun i ↦ Layer.contDiff_pdC ha i
  have hpb : ∀ i, ContDiff ℝ ∞ (Layer.pdC i b) := fun i ↦ Layer.contDiff_pdC hb i
  have h1 : ∀ i, Layer.pdC i (fun x ↦ a x + b x) = fun x ↦ Layer.pdC i a x + Layer.pdC i b x :=
    fun i ↦ Layer.pdC_add had hbd i
  have h2 : ∀ i j, Layer.pdC i (fun x ↦ Layer.pdC j a x + Layer.pdC j b x) = fun x ↦
      Layer.pdC i (Layer.pdC j a) x + Layer.pdC i (Layer.pdC j b) x :=
    fun i j ↦ Layer.pdC_add ((hpa j).differentiable hinf)
      ((hpb j).differentiable hinf) i
  funext x
  simp only [TLop, Layer.parT, Layer.lapC, h1, h2]
  ring

/-- The amplitude terms are additive in the envelope. -/
private theorem lemma48_e_ring_s_cyl_8_aux_aRing_add (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g₁ g₂ : R2 → ℝ) (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (hs₁ : tsupport g₁ ⊆ Metric.ball (0 : R2) ℓ') (hs₂ : tsupport g₂ ⊆ Metric.ball (0 : R2) ℓ') :
    ∀ k : ℕ, aRing rg xc N (Layer.phiL l X) (fun x ↦ g₁ x + g₂ x) k =
      fun x ↦ aRing rg xc N (Layer.phiL l X) g₁ k x + aRing rg xc N (Layer.phiL l X) g₂ k x := by
  have hA₁ := contDiff_aRing_tsupport_subset rg xc hxc X M γ CX ℓ' h N hN l hl g₁ hg₁ hs₁
  have hA₂ := contDiff_aRing_tsupport_subset rg xc hxc X M γ CX ℓ' h N hN l hl g₂ hg₂ hs₂
  intro k
  induction k with
  | zero =>
      funext x
      simp only [aRing]
      push_cast
      ring
  | succ k ih =>
      funext x
      simp only [aRing]
      rw [ih, lemma48_e_ring_s_cyl_8_aux_TLop_add rg xc N _ (hA₁ k).1 (hA₂ k).1]
      ring

/-- The explicit packet velocity is additive in the envelope. -/
private theorem lemma48_e_ring_s_cyl_8_aux_vK_add (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (g₁ g₂ : R2 → ℝ) (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (hs₁ : tsupport g₁ ⊆ Metric.ball (0 : R2) ℓ') (hs₂ : tsupport g₂ ⊆ Metric.ball (0 : R2) ℓ')
    (ϑ : ℝ) (K : ℕ) :
    vKRing rg xc N (Layer.phiL l X) ϑ (fun x ↦ g₁ x + g₂ x) K =
      fun x ↦ vKRing rg xc N (Layer.phiL l X) ϑ g₁ K x +
        vKRing rg xc N (Layer.phiL l X) ϑ g₂ K x := by
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hA₁ := contDiff_aRing_tsupport_subset rg xc hxc X M γ CX ℓ' h N hN l hl g₁ hg₁ hs₁
  have hA₂ := contDiff_aRing_tsupport_subset rg xc hxc X M γ CX ℓ' h N hN l hl g₂ hg₂ hs₂
  have hadd := lemma48_e_ring_s_cyl_8_aux_aRing_add rg xc hxc X M γ CX ℓ' h N hN l hl g₁ g₂
      hg₁ hg₂ hs₁ hs₂
  obtain ⟨G, hG⟩ := h.hx.poly
  have hX : ContDiff ℝ ∞ X := by
    have : X = Analysis.Poly.eval G := funext hG
    rw [this]; exact (Layer.poly_eval_high_deriv_eq_zero G).1
  have hφ : ContDiff ℝ ∞ (Layer.phiL l X) := by unfold Layer.phiL; exact contDiff_const.mul hX
  have hE : ContDiff ℝ ∞ (fun x ↦
      Complex.exp (Complex.I * ((N * Layer.phiL l X x + ϑ : ℝ) : ℂ))) := by
    refine Complex.contDiff_exp.comp (contDiff_const.mul ?_)
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hφ).add contDiff_const)
  have hAR : ∀ g : R2 → ℝ, (∀ k, ContDiff ℝ ∞ (aRing rg xc N (Layer.phiL l X) g k)) →
      ContDiff ℝ ∞ (ARing rg xc N (Layer.phiL l X) g K) := by
    intro g hg
    unfold ARing
    exact ContDiff.sum fun k _ ↦ hg k
  have hPsi : ∀ g : R2 → ℝ, (∀ k, ContDiff ℝ ∞ (aRing rg xc N (Layer.phiL l X) g k)) →
      Differentiable ℝ (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K) := by
    intro g hg
    have : PsiK_ring rg xc N (Layer.phiL l X) ϑ g K =
        fun x ↦
          Complex.reCLM ((ARing rg xc N (Layer.phiL l X) g K x) *
            Complex.exp (Complex.I * ((N * Layer.phiL l X x + ϑ : ℝ) : ℂ))) := by
      rfl
    rw [this]
    exact (Complex.reCLM.differentiable.comp (((hAR g hg).mul hE).differentiable hinf))
  have hΨadd : PsiK_ring rg xc N (Layer.phiL l X) ϑ (fun x ↦ g₁ x + g₂ x) K =
      fun x ↦ PsiK_ring rg xc N (Layer.phiL l X) ϑ g₁ K x +
        PsiK_ring rg xc N (Layer.phiL l X) ϑ g₂ K x := by
    funext x
    simp only [PsiK_ring, ARing, hadd, Finset.sum_add_distrib, add_mul, Complex.add_re]
  have hd₁ := hPsi g₁ (fun k ↦ (hA₁ k).1)
  have hd₂ := hPsi g₂ (fun k ↦ (hA₂ k).1)
  have hpd : ∀ i x, pd i (PsiK_ring rg xc N (Layer.phiL l X) ϑ (fun x ↦ g₁ x + g₂ x) K) x =
      pd i (PsiK_ring rg xc N (Layer.phiL l X) ϑ g₁ K) x +
        pd i (PsiK_ring rg xc N (Layer.phiL l X) ϑ g₂ K) x := by
    intro i x
    unfold pd
    rw [hΨadd]
    change fderiv ℝ (PsiK_ring rg xc N (Layer.phiL l X) ϑ g₁ K +
        PsiK_ring rg xc N (Layer.phiL l X) ϑ g₂ K)
        x (e i) = _
    rw [fderiv_add (hd₁ x) (hd₂ x)]
    rfl
  funext x
  simp only [vKRing, perpGrad, hpd]
  rw [← neg_add, ← smul_add]
  congr 1
  simp only [neg_add, add_smul, neg_smul]
  abel_nf

/-- The explicit packet velocity of the zeroth harmonic vanishes. -/
private theorem lemma48_e_ring_s_cyl_8_aux_vK_band0 (rg : RingGeom) (xc : R2) (N : ℝ)
    (X : R2 → ℝ) (ϑ : ℝ)
    (g : R2 → ℝ) (K : ℕ) : vKRing rg xc N (Layer.phiL 0 X) ϑ g K = fun _ ↦ 0 := by
  have hφ : Layer.phiL 0 X = fun _ ↦ (0 : ℝ) := by funext y; simp [Layer.phiL]
  have hgs : ∀ y : R2, Layer.gradSq (fun _ : R2 ↦ (0 : ℝ)) y = 0 := fun y ↦ by
    simp [Layer.gradSq, pd]
  have hA : ∀ k, aRing rg xc N (fun _ : R2 ↦ (0 : ℝ)) g k = fun _ ↦ 0 := by
    intro k
    induction k with
    | zero => funext y; simp [aRing, hgs y]
    | succ k _ => funext y; simp [aRing, hgs y]
  have hAK : ARing rg xc N (fun _ : R2 ↦ (0 : ℝ)) g K = fun _ ↦ 0 := by
    funext x; simp [ARing, hA]
  have hψ : PsiK_ring rg xc N (fun _ : R2 ↦ (0 : ℝ)) ϑ g K = fun _ ↦ 0 := by
    funext x; simp [PsiK_ring, hAK]
  rw [hφ]
  funext x
  have hpd : ∀ i : Fin 2, pd i (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by intro i; simp [pd]
  simp [vKRing, hψ, perpGrad, hpd]

/-- The explicit packet velocity of a finite sum of envelopes is the sum of their velocities. -/
private theorem lemma48_e_ring_s_cyl_8_aux_vK_sum (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    (l : ℕ) (hl : 1 ≤ l) (ϑ : ℝ) (K : ℕ) (G : ℕ → R2 → ℝ)
    (hG : ∀ i, ContDiff ℝ ∞ (G i) ∧ tsupport (G i) ⊆ Metric.ball (0 : R2) ℓ') :
    ∀ n : ℕ, vKRing rg xc N (Layer.phiL l X) ϑ (fun x ↦ ∑ i ∈ Finset.range n, G i x) K =
      fun x ↦ ∑ i ∈ Finset.range n, vKRing rg xc N (Layer.phiL l X) ϑ (G i) K x
  | 0 => by
      simp only [Finset.range_zero, Finset.sum_empty]
      exact vDiff_ring_s_cyl_4_aux_vK_zero rg xc N _ ϑ K
  | n + 1 => by
      have ih := lemma48_e_ring_s_cyl_8_aux_vK_sum rg xc hxc X M γ CX ℓ' h N hN l hl ϑ K G hG n
      have hSs : ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ Finset.range n, G i x) :=
        ContDiff.sum fun i _ ↦ (hG i).1
      have hSp : tsupport (fun x ↦ ∑ i ∈ Finset.range n, G i x) ⊆ Metric.ball (0 : R2) ℓ' :=
        Layer.tsupport_finset_sum_subset _ _ _ fun i _ ↦ (hG i).2
      have e : (fun x ↦ ∑ i ∈ Finset.range (n + 1), G i x) =
          fun x ↦ (fun x ↦ ∑ i ∈ Finset.range n, G i x) x + G n x := by
        funext x; rw [Finset.sum_range_succ]
      rw [e, lemma48_e_ring_s_cyl_8_aux_vK_add rg xc hxc X M γ CX ℓ' h N hN l hl _ _ hSs (hG n).1
          hSp (hG n).2 ϑ K, ih]
      funext x; rw [Finset.sum_range_succ]

/-- The vorticity envelopes of a sum of presentations are the sums of the envelopes. -/
private theorem lemma48_e_ring_s_cyl_8_aux_coef_sum (F : ℕ → Layer.Pres2) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    ∀ n, (Layer.Pres2.sum F n).om.coef l s t x = ∑ i ∈ Finset.range n, (F i).om.coef l s t x
  | 0 => by simp [Layer.Pres2.sum, Layer.Pres2.zero, Analysis.Pres.coef, Analysis.Pres.zero]
  | n + 1 => by
      rw [Finset.sum_range_succ, ← lemma48_e_ring_s_cyl_8_aux_coef_sum F l s t x n]
      exact srcBound_of_rows_ring_s_unq_1_aux_coefAdd _ _ l s t x

/-- The number of modes of each summand is at most that of the sum of presentations. -/
private theorem lemma48_e_ring_s_cyl_8_aux_L_le_sum (F : ℕ → Layer.Pres2) :
    ∀ n, ∀ i < n, (F i).om.L ≤
    (Layer.Pres2.sum F n).om.L
  | 0 => fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  | n + 1 => by
      intro i hi
      change (F i).om.L ≤ max (Layer.Pres2.sum F n).om.L (F n).om.L
      rcases Nat.lt_or_ge i n with h | h
      · exact (lemma48_e_ring_s_cyl_8_aux_L_le_sum F n i h).trans (le_max_left _ _)
      · have : i = n := by omega
        subst this; exact le_max_right _ _

/-- The model velocity of a presentation as a sum over modes up to any bound `Lb ≥ P.L` of explicit
packet velocities. -/
private theorem lemma48_e_ring_s_cyl_8_aux_vMfun_ext {κ : ℝ} {M : ℕ} {rg : RingGeom}
    {B : NodeBackground rg}
    (R : NodeRecipeKin κ M B) (N : ℝ) (P : Analysis.Pres) (t : ℝ) (x : R2) (Lb : ℕ)
    (hL : P.L ≤ Lb) :
    Def46r.vMfun B R N P t x = ∑ l ∈ Finset.range (Lb + 1), ∑ q : Fin 2,
      vKRing rg (B.xc t) N (fun y ↦ l * R.X t y) (Analysis.slotPhase q) (P.coef l q t) M x := by
  unfold Def46r.vMfun
  have hsplit := Finset.sum_range_add_sum_Ico (fun l ↦ ∑ q : Fin 2,
      vKRing rg (B.xc t) N (fun y ↦ l * R.X t y) (Analysis.slotPhase q) (P.coef l q t) M x)
        (Nat.add_le_add_right hL 1)
  rw [← hsplit]
  have hzero : ∑ l ∈ Finset.Ico (P.L + 1) (Lb + 1), ∑ q : Fin 2,
      vKRing rg (B.xc t) N (fun y ↦ l * R.X t y) (Analysis.slotPhase q)
        (P.coef l q t) M x = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have hl' : ¬ l ≤ P.L := by have := (Finset.mem_Ico.mp hl).1; omega
    have : P.coef l q t = fun _ ↦ 0 := by funext y; simp [Analysis.Pres.coef, hl']
    rw [this, vDiff_ring_s_cyl_4_aux_vK_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hl' : l ≤ P.L := by have := Finset.mem_range.mp hl; omega
  have : P.coef l q t = P.g l q t := by funext y; simp [Analysis.Pres.coef, hl']
  rw [this]

/-- The model velocity of the sum of the first `n` pieces is the sum of their model velocities. -/
private theorem lemma48_e_ring_s_cyl_8_aux_vMf_sumTo (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hS : RecipeHyp p R K Nprev Cg)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (j n : ℕ) (hn : n ≤ j) :
    Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) n) t =
      fun x ↦ ∑ i ∈ Finset.range n, Def46r.vMf B R p.N (piece Pr p R Nprev (i + 1)) t x := by
  have hG := hS.gauge
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hPH := hS.phase t ht
  have hxc := hS.wf.node_ok t ht
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS t ht
  have hstab := row_O14_aux_fam Pr p R Nprev j
  set Z := pieceFam Pr p R Nprev j
  set F : ℕ → Layer.Pres2 := fun i ↦ Z (i + 1)
  set Ls := (Layer.Pres2.sum F n).om.L
  have hgood : ∀ i < n, ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2, ContDiff ℝ ∞ ((F i).om.coef l q t) ∧
      tsupport ((F i).om.coef l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro i hi l _ q
    have hFi : F i = piece Pr p R Nprev (i + 1) := hstab (i + 1) (by omega)
    by_cases hlL : l ≤ (F i).om.L
    · have : (F i).om.coef l q t = (piece Pr p R Nprev (i + 1)).om.g l q t := by
        funext y; unfold Analysis.Pres.coef; rw [ite_eq_left hlL, hFi]
      rw [this]
      exact ⟨(piece_smooth_ring Pr p.β Cg p rfl R K Nprev hS (i + 1)
          (Nat.le_add_left 1 i) t ht l q).2.1.1,
        ((hsuppAll (i + 1) (Nat.le_add_left 1 i) l q).2.1).trans hseed⟩
    · have : (F i).om.coef l q t = fun _ ↦
          0 := by funext y; unfold Analysis.Pres.coef; rw [ite_eq_right hlL]
      rw [this]
      exact ⟨contDiff_const, by intro y hy; exact absurd hy (by simp [tsupport])⟩
  funext x
  have hRHS : ∑ i ∈ Finset.range n, Def46r.vMf B R p.N (piece Pr p R Nprev (i + 1)) t x =
      ∑ i ∈ Finset.range n, Def46r.vMfun B R p.N (F i).om t x :=
    Finset.sum_congr rfl fun i hi ↦ by
      have : piece Pr p R Nprev (i + 1) = F i :=
        (hstab (i + 1) (by have := Finset.mem_range.mp hi; omega)).symm
      rw [this]; rfl
  rw [hRHS]
  change Def46r.vMfun B R p.N (Layer.Pres2.sum F n).om t x = ∑ i ∈ Finset.range n,
      Def46r.vMfun B R p.N (F i).om t x
  have hR : ∀ i ∈ Finset.range n, Def46r.vMfun B R p.N (F i).om t x =
      ∑ l ∈ Finset.range (Ls + 1), ∑ q : Fin 2,
      vKRing rg (B.xc t) p.N (fun y ↦ l * R.X t y) (Analysis.slotPhase q)
        ((F i).om.coef l q t) p.M x :=
    fun i hi ↦ lemma48_e_ring_s_cyl_8_aux_vMfun_ext R p.N (F i).om t x Ls
      (lemma48_e_ring_s_cyl_8_aux_L_le_sum F n i (Finset.mem_range.mp hi))
  rw [Finset.sum_congr rfl hR, Finset.sum_comm]
  rw [lemma48_e_ring_s_cyl_8_aux_vMfun_ext R p.N (Layer.Pres2.sum F n).om t x Ls le_rfl]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hcoef : (Layer.Pres2.sum F n).om.coef l q t = fun y ↦ ∑ i ∈ Finset.range n,
      (F i).om.coef l q t y :=
    funext fun y ↦ lemma48_e_ring_s_cyl_8_aux_coef_sum F l q t y n
  rw [hcoef]
  rw [show (fun y ↦ (l : ℝ) * R.X t y) = Layer.phiL l (R.X t) from rfl]
  rcases Nat.eq_zero_or_pos l with h0 | hlpos
  · subst h0
    have hz : ∀ g' : R2 → ℝ, vKRing rg (B.xc t) p.N (Layer.phiL 0 (R.X t)) (Analysis.slotPhase q)
        g' p.M x = 0 :=
      fun g' ↦ by rw [lemma48_e_ring_s_cyl_8_aux_vK_band0]
    rw [hz]
    symm
    exact Finset.sum_eq_zero fun i _ ↦ hz _
  · set G : ℕ → R2 → ℝ := fun i ↦ if i < n then (F i).om.coef l q t else fun _ ↦ 0 with hGdef
    have hGgood : ∀ i, ContDiff ℝ ∞ (G i) ∧
        tsupport (G i) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
      intro i
      by_cases hi : i < n
      · simp only [hGdef, hi, ite_true]; exact hgood i hi l hlpos q
      · simp only [hGdef, hi, ite_false]
        exact ⟨contDiff_const, by intro y hy; exact absurd hy (by simp [tsupport])⟩
    have hGF : ∀ i ∈ Finset.range n, G i = (F i).om.coef l q t := fun i hi ↦ by grind
    have e1 : (fun y ↦ ∑ i ∈ Finset.range n, (F i).om.coef l q t y) = fun y ↦
        ∑ i ∈ Finset.range n, G i y := by
      funext y; exact Finset.sum_congr rfl fun i hi ↦ by rw [hGF i hi]
    rw [e1, lemma48_e_ring_s_cyl_8_aux_vK_sum rg (B.xc t) hxc (R.X t) p.M p.gammaStar K.CX _ hPH
        p.N hN1 l hlpos
      (Analysis.slotPhase q) p.M G hGgood n]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hGF i hi]

/-- A component of a finite sum of vector fields is the sum of the components. -/
private theorem lemma48_e_ring_s_cyl_8_aux_comp_sum (V : ℕ → R2 → R2) (c : Fin 2) :
    ∀ n, (fun x ↦ (∑ i ∈ Finset.range n, V i x) c) = fun x ↦ ∑ i ∈ Finset.range n, V i x c
  | 0 => by funext _; simp
  | n + 1 => by norm_num

/-- The model-velocity bound of each piece passes to the sums of earlier pieces: each component is
smooth, supported in the ball of radius `γ* ℓ`, with `C^n` norm at most
`Cu (log N) ^ Cu N ^ (β + n)`. -/
private theorem lemma48_e_ring_s_cyl_8_aux_hV (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hVg : ∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ, ∀ n ≤ p.m0 + 1, ∀ i : Fin 2,
        ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ∧
        tsupport (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm n (fun x ↦ Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x i) ≤
          ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n))) :
    ∃ Nthr Cu : ℝ, 1 ≤ Cu ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ∀ (P : Layer.Pres2),
        (P = (pieceFam Pr p R Nprev j) j ∨ P = sumTo (pieceFam Pr p R Nprev j) j ∨
          P = sumTo (pieceFam Pr p R Nprev j) (j - 1)) →
        ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N P t x i) ∧
          tsupport (fun x ↦ Def46r.vMf B R p.N P t x i) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          ∀ n ≤ p.m0 + 1, Analysis.cnorm n (fun x ↦ Def46r.vMf B R p.N P t x i) ≤
            ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n)) := by
  obtain ⟨N₁, Cu, hCu1, hV⟩ := hVg
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 1, le_rfl, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Cu' : ℝ := ((Mβ : ℝ) + 1) * Cu with hCu'
  have hCuCu' : Cu ≤ Cu' := by rw [hCu']; nlinarith
  have hCu'1 : 1 ≤ Cu' := hCu1.trans hCuCu'
  refine ⟨N₁, Cu', hCu'1, ?_⟩
  intro p hp hpN κ B R K Nprev hS hA j hj hjM t ht P hP c
  have hG := hS.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hpc : ∀ i < j, ∀ n ≤ p.m0 + 1,
      ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N (piece Pr p R Nprev (i + 1)) t x c) ∧
      tsupport (fun x ↦ Def46r.vMf B R p.N (piece Pr p R Nprev (i + 1)) t x c) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
      Analysis.cnorm n (fun x ↦ Def46r.vMf B R p.N (piece Pr p R Nprev (i + 1)) t x c) ≤
        ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n)) :=
    fun i hi n hn ↦ hV p hp hpN R K Nprev hS hA (i + 1) (Nat.le_add_left 1 i) (by omega) t ht n hn c
  have hs0 : ∀ n : ℕ, 0 ≤ p.N ^ (p.β + n) := fun n ↦ Real.rpow_nonneg hNpos.le _
  have hmono1 : ∀ n : ℕ, Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n) ≤
      Cu' * Real.log p.N ^ Cu' * p.N ^ (p.β + n) :=
    fun n ↦ Layer.mul_rpow_mul_mono_of_one_le Cu Cu' _ _ hCu1 hCuCu' hlog1 (hs0 n)
  have hpartial : ∀ m ≤ j,
      ContDiff ℝ ∞ (fun x ↦ Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) m) t x c) ∧
      tsupport (fun x ↦ Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) m) t x c) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
      ∀ n ≤ p.m0 + 1, Analysis.cnorm n (fun x ↦
        Def46r.vMf B R p.N (sumTo (pieceFam Pr p R Nprev j) m) t x c) ≤
        ENNReal.ofReal (Cu' * Real.log p.N ^ Cu' * p.N ^ (p.β + n)) := by
    intro m hm
    rw [lemma48_e_ring_s_cyl_8_aux_vMf_sumTo Pr p R K Nprev Cg hS t ht j m hm,
      lemma48_e_ring_s_cyl_8_aux_comp_sum (fun i x ↦
        Def46r.vMf B R p.N (piece Pr p R Nprev (i + 1)) t x) c m]
    refine ⟨ContDiff.sum fun i hi ↦
        (hpc i (by have := Finset.mem_range.mp hi; omega) 0 (Nat.zero_le _)).1,
      Layer.tsupport_finset_sum_subset _ _ _ fun i hi ↦
        (hpc i (by have := Finset.mem_range.mp hi; omega) 0 (Nat.zero_le _)).2.1, fun n hn ↦ ?_⟩
    have hmR : (m : ℝ) ≤ (Mβ : ℝ) + 1 := by
      have : (m : ℝ) ≤ Mβ := by exact_mod_cast hm.trans (hM ▸ hjM)
      linarith
    calc Analysis.cnorm n (fun x ↦ ∑ i ∈ Finset.range m,
        Def46r.vMf B R p.N (piece Pr p R Nprev (i + 1)) t x c)
        ≤ ∑ i ∈ Finset.range m, Analysis.cnorm n (fun x ↦
          Def46r.vMf B R p.N (piece Pr p R Nprev (i + 1)) t x c) :=
          Analysis.cnorm_finset_sum_le n (fun i x ↦
            Def46r.vMf B R p.N (piece Pr p R Nprev (i + 1)) t x c) m
            (fun i hi ↦ ((hpc i (by omega) n hn).1).of_le (by exact_mod_cast le_top))
      _ ≤ ∑ _ ∈ Finset.range m, ENNReal.ofReal (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n)) :=
          Finset.sum_le_sum fun i hi ↦ (hpc i (by have := Finset.mem_range.mp hi; omega) n hn).2.2
      _ = ENNReal.ofReal ((m : ℝ) * (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n))) := by norm_num
      _ ≤ ENNReal.ofReal (Cu' * Real.log p.N ^ Cu' * p.N ^ (p.β + n)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h0 : 0 ≤ Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n) :=
            mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) (hs0 n)
          have h1 : Real.log p.N ^ Cu ≤ Real.log p.N ^ Cu' :=
            Real.rpow_le_rpow_of_exponent_le hlog1 hCuCu'
          calc (m : ℝ) * (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n))
              ≤ ((Mβ : ℝ) + 1) * (Cu * Real.log p.N ^ Cu * p.N ^ (p.β + n)) :=
                mul_le_mul_of_nonneg_right hmR h0
            _ = Cu' * Real.log p.N ^ Cu * p.N ^ (p.β + n) := by rw [hCu']; ring
            _ ≤ Cu' * Real.log p.N ^ Cu' * p.N ^ (p.β + n) := by gcongr
  rcases hP with rfl | rfl | rfl
  · refine ⟨(hpc (j - 1) (by omega) 0 (Nat.zero_le _)).1 |> fun h ↦ ?_, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hj] at h; exact h
    · have h := (hpc (j - 1) (by omega) 0 (Nat.zero_le _)).2.1
      rw [Nat.sub_add_cancel hj] at h; exact h
    · intro n hn
      have h := (hpc (j - 1) (by omega) n hn).2.2
      rw [Nat.sub_add_cancel hj] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (hmono1 n))
  · exact hpartial j le_rfl
  · exact hpartial (j - 1) (Nat.sub_le j 1)

/-- Lemma 4.8 (e) on the ring: past a threshold in `N`, the torque and stretching remainders of the
force of piece `j` have velocity-form norms at most `N ^ (-2)` at every time of the stage. -/
theorem cnorm_torque_stretch_remainders_le_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hgeo : Metric.closedBall (0 : R2) 2 ⊆ Ring3D.halfPlane (3 * g.r₀ / 4)) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
          B.Th t y - B.PMTh p.M t y)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnormRing g (B.xc t) p.m0 (velFormRing Kop (B.xc t) (fun x ↦
            advect (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
              B.Om t y - B.PMOm p.M t y) x -
              (Def46r.vMf B R p.N ((pieceFam Pr p R Nprev j) j) t x) 1 *
                (B.Om t x / B.rad t x - B.PMOmOverR p.M t x))) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnormRing g (B.xc t) p.m0
          (velFormRing Kop (B.xc t) (Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnormRing g (B.xc t) p.m0
          (velFormRing Kop (B.xc t) (Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by
  have hV := lemma48_e_ring_s_cyl_8_aux_hV g Pr β Cg
      (lemma48_e_ring_s_cyl_4_aux_vMgR g Kop hK Pr β Cg)
  obtain ⟨CW, hCW0, hWc⟩ :=
    exists_smooth_radial_weight g (Nat.ceil (1 / β ^ 2)) 0 (Nat.zero_le _) (-1)
    (Or.inr (Or.inl rfl))
  exact lemma48_e_ring_s_cyl_4_aux_main g Kop hK Pr β Cg hgeo (vM_ring g Kop hK Pr β Cg) CW hCW0
    (fun xc hxc ℓ' h1 h2 h3 ↦ by grind)
    (lemma48_e_ring_s_pot_10_aux_coreT g Pr β Cg hgeo (targets_ring g Pr β Cg))
    (lemma48_e_ring_s_pot_10_aux_coreS g Pr β Cg (targets_ring g Pr β Cg) hV)

end EulerBlowup.Ring.Layer
