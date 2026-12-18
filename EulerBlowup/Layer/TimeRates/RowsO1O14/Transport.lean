/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.SmoothODE
import EulerBlowup.Layer.Recipe.RowsG1G4.TransportTaylorFrozen
import PDE.FDeriv.PartialDeriv.Support.Iterated
import PDE.FDeriv.PartialDeriv.WithinExtension

public import EulerBlowup.Layer.TimeRates.Weights
import CAS.CEGA
import BoussinesqBlowup.Layer.TimeRates.Shear.StructuredShear.CorrectorRows

/-!
# Time row O1 and pointwise time rows

The time version of row O1 of the source table, the vorticity transport source (`trow_O1`): given
time-dependent envelope bounds on the pieces up to `j`, its time derivatives are bounded through
the Taylor part of the background velocity between degrees 1 and `M`. We also set up pointwise
time rows of fields vanishing outside a closed ball, closed under sums, constant multiples,
products and partial derivatives (`trow_O14_s_cyl_1_aux_T_prod`, `trow_O14_s_cyl_1_aux_T_pd`), and
the pointwise time rows of the envelopes of a product of presentations
(`trow_O14_s_cyl_1_aux_T_mul`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- Derivatives on the ball of radius `2 ℓ'` of the Taylor part between degrees 1 and `M`, when `g`
has `C^k` norms at most `Pb ^ (k + 1) E` on a larger ball. -/
private theorem trow_O1_aux_taylorE (M : ℕ) (hM : 1 ≤ M) (g : R2 → ℝ) (Pb E : ℝ)
    (hP1 : 1 ≤ Pb) (hE : 0 ≤ E)
    {r : ℝ} (hr : 0 < r)
    (hb : ∀ k ≤ M, Analysis.cnormOn (Metric.ball (0 : R2) r) k g ≤
      ENNReal.ofReal (Pb ^ (k + 1) * E))
    (ℓ' : ℝ) (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) ∧
    ∀ (w : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 * ℓ' →
      |iteratedPartialDeriv w (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) x| ≤
        ((M : ℝ) + 1) ^ 2 * (Pb ^ (M + 1) * E * ((M : ℝ) + 1) ^ (M + 2) *
          ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) *
          ℓ' ^ (max (2 - w.length) 0) := by
  set G := Analysis.jet M g with hGdef
  have hfun : (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) =
      fun x ↦ Analysis.Poly.eval G x - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) x := by
    funext x
    rw [hGdef, Analysis.D3_1_eval_jet, Layer.taylorTrunc_one_taylorTrunc M hM g]
  rw [hfun]
  obtain ⟨hs, hvan⟩ := Layer.poly_sub_linear_high_deriv_eq_zero G
  refine ⟨hs, fun w x hx ↦ ?_⟩
  have hA0 : 0 ≤ Pb ^ (M + 1) * E := by positivity
  have hK0 : 0 ≤ ((M : ℝ) + 1) ^ 2 * (Pb ^ (M + 1) * E * ((M : ℝ) + 1) ^ (M + 2) *
      ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) * ℓ' ^ (max (2 - w.length) 0) := by positivity
  rcases Nat.lt_or_ge (M + 2) w.length with hbig | hsmall
  · rw [hvan w (by omega) x, abs_zero]; exact hK0
  have hGb : ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |G ij| ≤ Pb ^ (M + 1) * E := by
    intro ij _
    have hk : (ij.val.1 : ℕ) + ij.val.2 ≤ M := ij.property
    have h1 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) (hb _ hk)
      (List.replicate ij.val.1 0 ++ List.replicate ij.val.2 1) (by simp) 0
      (Metric.mem_ball_self hr)
    refine le_trans (le_of_eq rfl)
        (h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega)) hE))
  rw [Analysis.iterPartial_eq_mixedPartial (hs.of_le (by exact_mod_cast le_top)) w le_rfl]
  have hcnt := PDE.count_zero_add_count_one w
  have := abs_mixedPartial_beyond_linear_le G (Pb ^ (M + 1) * E) ℓ' hA0 hℓ hℓ1 hGb (w.count 0)
      (w.count 1) x hx
  simpa only [Layer.poly_eval_sub_taylorTrunc_one, hcnt] using this

/-- A bump equal to 1 on the ball of radius `ρ` that makes a field jointly smooth on the window
times `V ⊇ B(0, 3 ρ)` jointly smooth on the plane. -/
private theorem trow_O1_aux_bump {a b : ℝ} {V : Set R2} (f : ℝ → R2 → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V)) {ρ : ℝ} (hρ : 0 < ρ)
    (hρV : Metric.ball (0 : R2) (3 * ρ) ⊆ V) :
    ∃ χ : R2 → ℝ, (∀ y ∈ Metric.ball (0 : R2) ρ, χ y = 1) ∧
    Layer.EnvSmooth (Icc a b) (fun t y ↦ χ y * f t y) := by
  let χ : ContDiffBump (0 : R2) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  refine ⟨χ, fun y hy ↦ χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), ?_⟩
  intro z hz
  by_cases hin : z.2 ∈ Metric.ball (0 : R2) (3 * ρ)
  · have hsub : Icc a b ×ˢ Metric.ball (0 : R2) (3 * ρ) ⊆ Icc a b ×ˢ V := prod_mono le_rfl hρV
    have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2 * f z.1 z.2)
        (Icc a b ×ˢ Metric.ball (0 : R2) (3 * ρ)) :=
      ((χ.contDiff.comp contDiff_snd).contDiffOn).mul (hf.mono hsub)
    have hnhds : Icc a b ×ˢ Metric.ball (0 : R2) (3 * ρ) ∈ 𝓝[Icc a b ×ˢ univ] z := by
      have h1 : (univ : Set ℝ) ×ˢ Metric.ball (0 : R2) (3 * ρ) ∈ 𝓝 z :=
        (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨mem_univ _, hin⟩
      have h2 : Icc a b ×ˢ (univ : Set R2) ∈ 𝓝[Icc a b ×ˢ univ] z := self_mem_nhdsWithin
      filter_upwards [nhdsWithin_le_nhds h1, h2] with w hw1 hw2
      exact ⟨hw2.1, hw1.2⟩
    exact (hsm z ⟨hz.1, hin⟩).mono_of_mem_nhdsWithin hnhds
  · have hfar : 2 * ρ < ‖z.2‖ := by
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hin; linarith
    have hopen : IsOpen {p : ℝ × R2 | 2 * ρ < ‖p.2‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
    have hev : (fun z : ℝ × R2 ↦ χ z.2 * f z.1 z.2) =ᶠ[𝓝[Icc a b ×ˢ univ] z] fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hfar)] with p hp
      have hχ : χ p.2 = 0 := by
        have : p.2 ∉ Function.support χ := by
          rw [χ.support_eq, Metric.mem_ball, dist_zero_right, not_lt]
          exact le_of_lt hp
        simpa [Function.mem_support] using this
      simp [hχ]
    have hz0 : χ z.2 * f z.1 z.2 = 0 := by
      have : z.2 ∉ Function.support χ := by
        rw [χ.support_eq, Metric.mem_ball, dist_zero_right, not_lt]; exact le_of_lt hfar
      have hχ : χ z.2 = 0 := by simpa [Function.mem_support] using this
      simp [hχ]
    exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev hz0

/-- Functions equal on a ball around 0 have the same Taylor truncation. -/
private theorem trow_O1_aux_taylorCongr {f g : R2 → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : EqOn f g (Metric.ball (0 : R2) ρ)) (k : ℕ)
    (x : R2) : Analysis.taylorTrunc k f x = Analysis.taylorTrunc k g x := by
  unfold Analysis.taylorTrunc
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have := BoussinesqBlowup.Evolution.iterPartial_congr Metric.isOpen_ball h (List.replicate j 0 ++
      List.replicate (i - j) 1)
    (Metric.mem_ball_self hρ)
  unfold Analysis.mixedPartial
  rw [this]

set_option maxHeartbeats 800000 in
-- 258576 heartbeats: 20 `positivity`, 17 `linarith`, 14 `simp`; 412-line proof, 14-line statement
/-- Time row O1: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the vorticity transport source of piece `j` satisfies
the vorticity time row with exponent `-2β`. -/
theorem trow_O1 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .O1 (-(2 * p.β)) := by
  by_cases hβ0 : 0 < β
  swap
  · refine ⟨0, fun k n i hi C₀ ↦ ⟨0, fun p hβ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨N₂, hN₂⟩ := Layer.exists_log_rpow_le_rpow Cg (by positivity : 0 < 2 * β)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨KM, hKM⟩ : ∃ KM : ℝ, KM = ((M₀ : ℝ) + 1) ^ 2 *
      (((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) := ⟨_, rfl⟩
  have hKM0 : 0 ≤ KM := by rw [hKM]; positivity
  refine ⟨N₂, fun k n i hi C₀ ↦
    ⟨2 ^ (n + k + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1 + |Cg|, ?_⟩⟩
  intro p hβ hN κ B R K Nprev hS hA j L hBT hNL hnj bbar hbbar hamp hiM hE l s
  have hG := hS.gauge
  have hN2' : N₂ ≤ p.N := hN
  obtain ⟨hNpos, hlog, hgpos, hg1⟩ := Layer.gauge_basic_bounds p hG
  set C : ℝ := 2 ^ (n + k + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1 with hCdef
  have hC1 : 2 ^ (n + k + 1) * |C₀| * KM ≤ C := by
    have : 0 ≤ 2 ^ (n + k + 1) * KM := by positivity
    have := abs_nonneg C₀; have := abs_nonneg Cg
    nlinarith
  have hC2 : C₀ + Cg * ((M₀ : ℝ) + 3) ≤ C := by
    have := le_abs_self C₀; have := le_abs_self Cg
    have : Cg * ((M₀ : ℝ) + 3) ≤ ((M₀ : ℝ) + 4) * |Cg| := by
      nlinarith [abs_nonneg Cg, le_abs_self Cg, neg_abs_le Cg]
    have : 0 ≤ 2 ^ (n + k + 1) * (|C₀| + 1) * KM := by positivity
    linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  set Lg := Real.log p.N with hLgdef
  have hLgpos : 0 < Lg := by linarith
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
  have hM1 : 1 ≤ p.M := by linarith
  have hZ : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i := rfl
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t := fun t ht ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := Layer.lamPow_pos p
  have hν0 : 0 ≤ B.nu κ p.N := by
    have hk0 := hG.kappa.1
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  obtain ⟨hσB0, hσ1⟩ := row_G1_aux_sigma p hG hlog
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  set L' := L + bbar * B.sigma κ with hL'def
  have hLL' : L ≤ L' := by rw [hL'def]; linarith [mul_nonneg hbbar hσB0]
  have hL'1 : 1 ≤ L' := hL1.trans hLL'
  have hL'0 : 0 < L' := by linarith
  have hL0 : 0 < L := by linarith
  have hNq0 : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlam_mono : ∀ a b : ℕ, a ≤ b → Layer.lamPow p a ≤ Layer.lamPow p b := fun a b hab' ↦ by
    unfold Layer.lamPow
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have : (a : ℝ) ≤ b := by exact_mod_cast hab'
    exact mul_le_mul_of_nonneg_left this (by linarith [p.β_pos])
  have hrhs0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ B.nu κ p.N * l *
      ((C + |Cg|) * Lg ^ (C + |Cg|) * B.sigma κ * L' ^ n * envScale p R i t *
        Layer.lamPow p (k + n) *
        p.N ^ (-(2 * p.β))) := by
    intro t ht
    have := hlam (k + n); have : 0 < Lg ^ (C + |Cg|) := Real.rpow_pos_of_pos hLgpos _
    have := henv t ht; have := abs_nonneg Cg
    positivity
  change Layer.EnvSmooth (Icc B.tIn B.τ)
      ((Def46r.FtO_transport B R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
    ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
        (fun s' ↦ (Def46r.FtO_transport B R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
          (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (B.nu κ p.N * l *
        ((C + |Cg|) * Real.log p.N ^ (C + |Cg|) * B.sigma κ * L' ^ n *
        envScale p R i t * Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))))
  rw [← hLgdef]
  by_cases hl : l ≤ (piece Pr p R Nprev i).om.L
  swap
  · have hz : (Def46r.FtO_transport B R p.N (pieceFam Pr p R Nprev i) i).g l s =
        fun _ _ ↦ (0 : ℝ) := by
      funext t x
      simp [Def46r.FtO_transport, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
          Layer.presGradCoeff,
        Layer.omToTrig, hZ, hl]
    rw [hz]
    refine ⟨contDiffOn_const, fun t ht ↦ ?_⟩
    have : (fun x : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t) =
        fun _ ↦ 0 := by
      norm_num
    rw [this]
    exact Analysis.cnorm_zero_le k _ (hrhs0 t ht)
  obtain ⟨σ, s', hgt, hσ⟩ : ∃ (σ : ℝ) (s' : Fin 2),
      (∀ t, (Layer.omToTrig (piece Pr p R Nprev i).om).g l s t =
        (fun x ↦ σ * (piece Pr p R Nprev i).om.g l s' t x)) ∧
      |σ| = 1 := by
    have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hs01 with rfl | rfl
    · exact ⟨-1, 1, fun t ↦ by funext x; simp [Layer.omToTrig], by norm_num⟩
    · exact ⟨1, 0, fun t ↦ by funext x; simp [Layer.omToTrig], by norm_num⟩
  set gω : ℝ → R2 → ℝ := (piece Pr p R Nprev i).om.g l s' with hgωdef
  set gt : ℝ → R2 → ℝ := fun t x ↦ σ * gω t x with hgtdef
  set ρ₀ : ℝ := min (g.r₀ / 8) (1 / 2) with hρ₀
  have hr₀ := g.r₀_pos
  have hρ₀pos : 0 < ρ₀ := by rw [hρ₀]; exact lt_min (by positivity) (by norm_num)
  have hρ₀2 : Metric.ball (0 : R2) ρ₀ ⊆ Metric.ball (0 : R2) 2 :=
    Metric.ball_subset_ball (by rw [hρ₀]; linarith [min_le_right (g.r₀ / 8) (1 / 2)])
  have hVopen : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hρV : Metric.ball (0 : R2) (3 * ρ₀) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h1 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at this
    have h3 : 3 * ρ₀ ≤ 3 * (g.r₀ / 8) := by rw [hρ₀]; linarith [min_le_left (g.r₀ / 8) (1 / 2)]
    change -(3 * g.r₀ / 4) < y 1
    linarith [neg_abs_le (y 1)]
  have hsub : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hx : -(3 * g.r₀ / 4) < z.2 1 := hz.2
    have hok := hwf.node_ok z.1 hz.1
    unfold RingGeom.NodeOK at hok
    have h1 : |B.xc z.1 1| ≤ ‖B.xc z.1‖ := by
      have := PiLp.norm_apply_le (B.xc z.1) 1; rwa [Real.norm_eq_abs] at this
    have hR := g.R₀_le
    change 0 < g.radN (B.xc z.1) z.2
    have e : g.radN (B.xc z.1) z.2 = g.r₀ + B.xc z.1 1 + z.2 1 := by cas
    rw [e]
    linarith [neg_abs_le (B.xc z.1 1)]
  have hUslab : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hwf.smoothU.mono hsub
  have hUV : ∀ d : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 d)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    fun d ↦ (EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.comp_contDiffOn hUslab
  have hbump := fun d : Fin 2 ↦ trow_O1_aux_bump (fun t y ↦ B.U t y d) (hUV d) hρ₀pos hρV
  choose χ hχ1 hUt using hbump
  set Ut : Fin 2 → ℝ → R2 → ℝ := fun d t y ↦ χ d y * B.U t y d with hUtdef
  have hUtU : ∀ (d : Fin 2) (t : ℝ),
      EqOn (Ut d t) (fun y ↦ B.U t y d) (Metric.ball (0 : R2) ρ₀) := by
    intro d t y hy; change χ d y * B.U t y d = B.U t y d; rw [hχ1 d y hy, one_mul]
  set a : Fin 2 → ℝ → R2 → ℝ := fun d t x ↦
      Analysis.taylorTrunc p.M (Ut d t) x - Analysis.taylorTrunc 1 (Ut d t) x with hadef
  have hPMU : ∀ (k : ℕ) (t : ℝ) (d : Fin 2) (x : R2), B.PMU k t x d =
      Analysis.taylorTrunc k (Ut d t) x := by
    intro k t d x
    rw [trow_O1_aux_taylorCongr hρ₀pos (hUtU d t) k x]
    fin_cases d <;> simp [Layer.Background.PMU, Analysis.taylorTruncVec]
  have hcoef : (Def46r.FtO_transport B R p.N (pieceFam Pr p R Nprev i) i).g l s =
      fun t x ↦ iteratedPartialDeriv [0] (gt t) x * a 0 t x +
        iteratedPartialDeriv [1] (gt t) x * a 1 t x := by
    funext t x
    simp only [Def46r.FtO_transport, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
        Layer.presGradCoeff,
      hZ, hPMU]
    rw [ite_eq_left (show l ≤ (Layer.omToTrig (piece Pr p R Nprev i).om).L from hl),
      ite_eq_left (show l ≤ (Layer.omToTrig (piece Pr p R Nprev i).om).L from hl),
        hgt t, hadef, hgtdef]
    simp only [iteratedPartialDeriv_word, pd, PDE.partialDeriv, e]
    ring
  rw [hcoef]
  have hgω : Layer.EnvSmooth (Icc B.tIn B.τ) gω :=
    (piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hS i hi l s').2.1
  have hgts : Layer.EnvSmooth (Icc B.tIn B.τ) gt := contDiffOn_const.mul hgω
  have hGd : ∀ d : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦
      iteratedPartialDeriv [d] (gt t) x) := fun d ↦
    (Kit.iterPartial_slice_contDiffOn gt _ _ hgts [d]).1
  have hUd : ∀ d : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (Ut d) := fun d ↦ hUt d
  have haM : ∀ d : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦
      Analysis.taylorTrunc p.M (Ut d t) x) ∧
      ∀ (n' : ℕ), ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        iteratedDerivWithin n' (fun s ↦ Analysis.taylorTrunc p.M (Ut d s) x) (Icc B.tIn B.τ) t =
          Analysis.taylorTrunc p.M (fun y ↦
            iteratedDerivWithin n' (fun s ↦ Ut d s y) (Icc B.tIn B.τ) t) x :=
    fun d ↦ Layer.timeRows_rowTh_taylor_aux_tayComm hab _ (hUd d) p.M
  have ha1 : ∀ d : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦
      Analysis.taylorTrunc 1 (Ut d t) x) ∧
      ∀ (n' : ℕ), ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        iteratedDerivWithin n' (fun s ↦ Analysis.taylorTrunc 1 (Ut d s) x) (Icc B.tIn B.τ) t =
          Analysis.taylorTrunc 1 (fun y ↦
            iteratedDerivWithin n' (fun s ↦ Ut d s y) (Icc B.tIn B.τ) t) x :=
    fun d ↦ Layer.timeRows_rowTh_taylor_aux_tayComm hab _ (hUd d) 1
  have has : ∀ d : Fin 2, Layer.EnvSmooth (Icc B.tIn B.τ) (a d) := fun d ↦ (haM d).1.sub (ha1 d).1
  refine ⟨((hGd 0).mul (has 0)).add ((hGd 1).mul (has 1)), fun t ht ↦ ?_⟩
  set A0 : ℝ := |C₀| * Lg ^ C₀ * envScale p R i t with hA0
  have henvt := henv t ht
  have hA00 : 0 ≤ A0 := by have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _; positivity
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    have h1 := hG.psi0_pos; have h2 := hG.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hγpos : 0 < p.gammaStar := by linarith
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ'pos : 0 < ℓ' := by positivity
  have hℓ'1 : ℓ' ≤ 1 := by
    rw [hℓ']
    have hγg : p.gammaStar ≤ Lg ^ Cg := hG.gammaStar
    have h2 := hN₂ p.N hN2'
    rw [← hLgdef] at h2
    unfold Layer.LayerParams.ell
    rw [hβ]
    calc p.gammaStar * p.N ^ (-(2 * β)) ≤ Lg ^ Cg * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right hγg (Real.rpow_nonneg hNpos.le _)
      _ ≤ p.N ^ (2 * β) * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
      _ = 1 := by rw [← Real.rpow_add hNpos]; simp
  set KM' : ℝ := KM * K.P ^ (M₀ + 1) with hKM'
  have hKM'0 : 0 ≤ KM' := by have := K.P_one; positivity
  have hGω_supp : ∀ n1 : ℕ,
      tsupport (fun y ↦ iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t) ⊆
      Metric.closedBall (0 : R2) (2 * ℓ') := by
    intro n1
    have hsub : Function.support (fun y ↦
        iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t) ⊆
        Metric.ball (0 : R2) ℓ' := by
      intro y hy
      by_contra hyb
      apply hy
      have h0 : ∀ s'' ∈ Icc B.tIn B.τ, gt s'' y = 0 := by
        intro s'' hs''
        obtain ⟨hsp1, hsp2⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS s'' hs''
        have hty : y ∉ tsupport (gω s'') := fun h ↦ hyb ((hsp1 i hi l s').2.1.trans hsp2 h)
        change σ * gω s'' y = 0
        rw [image_eq_zero_of_notMem_tsupport hty, mul_zero]
      change iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t = 0
      rw [iteratedDerivWithin_congr (f := fun s' ↦ gt s' y) (g := fun _ ↦ (0 : ℝ)) h0 ht,
          iteratedDerivWithin_const]
      split_ifs <;> rfl
    calc tsupport (fun y ↦ iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t)
        ⊆ closure (Metric.ball (0 : R2) ℓ') := closure_mono hsub
      _ ⊆ Metric.closedBall (0 : R2) ℓ' := Metric.closure_ball_subset_closedBall
      _ ⊆ Metric.closedBall (0 : R2) (2 * ℓ') := Metric.closedBall_subset_closedBall (by linarith)
  have hAg : ∀ (n1 : ℕ), n1 ≤ n → ∀ (d : Fin 2) (u : List (Fin 2)), u.length ≤ k → ∀ y,
      |iteratedPartialDeriv u (iteratedPartialDeriv [d]
        (fun y ↦ iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t)) y| ≤
        B.nu κ p.N * l * A0 * L' ^ n1 * Layer.lamPow p (u.length + 1 + n1) := by
    intro n1 hn1 d u hu y
    have hgn : (fun y ↦ iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t) =
        fun y ↦ σ * iteratedDerivWithin n1 (fun s' ↦ gω s' y) (Icc B.tIn B.τ) t := by cas
    rw [← Analysis.iterPartial_append, hgn, Analysis.iterPartial_const_mul, abs_mul, hσ, one_mul]
    have h1 := (hE i hi le_rfl n1 hn1 (u.length + 1) (by omega) t ht l s').2
    simp only [pieces] at h1
    have h2 : Analysis.cnorm (u.length + 1) (fun y ↦
        iteratedDerivWithin n1 (fun s' ↦ gω s' y) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (B.nu κ p.N * l * A0 * L' ^ n1 * Layer.lamPow p (u.length + 1 + n1)) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA0]
      have h0 : 0 ≤ Lg ^ C₀ * L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + 1 + n1) := by
        have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _
        have := hlam (u.length + 1 + n1); positivity
      have : C₀ * Real.log p.N ^ C₀ * L' ^ n1 * envScale p R i t *
          Layer.lamPow p (u.length + 1 + n1) ≤
          |C₀| * Lg ^ C₀ * L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + 1 + n1) := by
        calc C₀ * Real.log p.N ^ C₀ * L' ^ n1 * envScale p R i t *
              Layer.lamPow p (u.length + 1 + n1)
            = C₀ * (Lg ^ C₀ * L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + 1 + n1)) := by
              rw [hLgdef]; ring
          _ ≤ |C₀| * (Lg ^ C₀ * L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + 1 + n1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h0
          _ = _ := by ring
      calc B.nu κ p.N * l *
            ((fun _ : ℕ ↦ C₀) (n1 + (u.length + 1)) * Real.log p.N ^
              (fun _ : ℕ ↦ C₀) (n1 + (u.length + 1)) *
              L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + 1 + n1))
          = B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * L' ^ n1 * envScale p R i t *
            Layer.lamPow p (u.length + 1 + n1)) := by
            rfl
        _ ≤ B.nu κ p.N * l * (|C₀| * Lg ^ C₀ * L' ^ n1 * envScale p R i t *
            Layer.lamPow p (u.length + 1 + n1)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le
        (by have := hlam (u.length + 1 + n1); positivity) h2
      (u ++ [d]) (by simp) y
  have hUs : ∀ (d : Fin 2) (n2 : ℕ), ContDiff ℝ (⊤ : ℕ∞)
      (fun y ↦ iteratedDerivWithin n2 (fun s' ↦ Ut d s' y) (Icc B.tIn B.τ) t) := fun d n2 ↦
    Layer.timeRows_mul_fun_aux_xsmooth hab _ (hUd d) n2 t ht
  have hUb : ∀ (d : Fin 2), ∀ n2 ≤ n, ∀ k' ≤ p.M, Analysis.cnormOn (Metric.ball (0 : R2) ρ₀) k'
      (fun y ↦ iteratedDerivWithin n2 (fun s' ↦ Ut d s' y) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k' + 1) * L ^ n2) := by
    intro d n2 hn2 k' hk'
    have hdt := hBT.planar.dtU' n2 (hn2.trans hnj) t ht d k'
        (by nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M])
    have heq : EqOn (fun y ↦ iteratedDerivWithin n2 (fun s' ↦ Ut d s' y) (Icc B.tIn B.τ) t)
        (fun y ↦ iteratedDerivWithin n2 (fun s' ↦ B.U s' y d) (Icc B.tIn B.τ) t)
          (Metric.ball (0 : R2) ρ₀) := by
      intro y hy
      change iteratedDerivWithin n2 (fun s' ↦ χ d y * B.U s' y d) (Icc B.tIn B.τ) t = _
      rw [hχ1 d y hy]; simp only [one_mul]
    rw [BoussinesqBlowup.Evolution.cnormOn_congr Metric.isOpen_ball heq k']
    have hb0 : 0 ≤ K.P ^ (k' + 1) * L ^ n2 := by have := K.P_one; positivity
    exact BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw y hy ↦
      BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hb0 hdt w hw y (hρ₀2 hy)
  have hTay : ∀ (d : Fin 2), ∀ n2 ≤ n,
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ iteratedDerivWithin n2 (fun s' ↦ a d s' x) (Icc B.tIn B.τ) t) ∧
      ∀ (w : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 * ℓ' →
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n2 (fun s' ↦ a d s' x) (Icc B.tIn B.τ) t) x| ≤
          KM' * L ^ n2 * ℓ' ^ (max (2 - w.length) 0) := by
    intro d n2 hn2
    have hfun : (fun x ↦ iteratedDerivWithin n2 (fun s' ↦ a d s' x) (Icc B.tIn B.τ) t) = fun x ↦
        Analysis.taylorTrunc p.M (fun y ↦
          iteratedDerivWithin n2 (fun s' ↦ Ut d s' y) (Icc B.tIn B.τ) t) x -
          Analysis.taylorTrunc 1 (fun y ↦
            iteratedDerivWithin n2 (fun s' ↦ Ut d s' y) (Icc B.tIn B.τ) t) x := by
      funext x
      have h1 : ContDiffWithinAt ℝ n2 (fun s'' ↦ Analysis.taylorTrunc p.M (Ut d s'') x)
          (Icc B.tIn B.τ) t :=
        ((Layer.timeRows_mul_fun_aux_tslice hab _ (haM d).1 x) t ht).of_le
          (by exact_mod_cast le_top)
      have h2 : ContDiffWithinAt ℝ n2 (fun s'' ↦ Analysis.taylorTrunc 1 (Ut d s'') x)
          (Icc B.tIn B.τ) t :=
        ((Layer.timeRows_mul_fun_aux_tslice hab _ (ha1 d).1 x) t ht).of_le
          (by exact_mod_cast le_top)
      change iteratedDerivWithin n2 ((fun s'' ↦ Analysis.taylorTrunc p.M (Ut d s'') x) -
          fun s'' ↦ Analysis.taylorTrunc 1 (Ut d s'') x) (Icc B.tIn B.τ) t = _
      rw [iteratedDerivWithin_sub ht hU h1 h2, (haM d).2 n2 t ht x, (ha1 d).2 n2 t ht x]
    rw [hfun]
    have hL0 : 0 ≤ L ^ n2 := by positivity
    have := trow_O1_aux_taylorE p.M hM1 _ K.P (L ^ n2) K.P_one hL0 hρ₀pos
        (hUb d n2 hn2) ℓ' hℓ'pos hℓ'1
    refine ⟨this.1, fun w x hx ↦ (this.2 w x hx).trans (le_of_eq ?_)⟩
    rw [hKM', hKM, hMeq]; ring
  set Mb : ℕ → ℝ := fun n1 ↦ B.nu κ p.N * l * A0 * L' ^ n1 * (KM' * L ^ (n - n1)) *
      (p.gammaStar ^ 2 * (Layer.lamPow p (k + n1) * p.N ^ (-(2 * p.β)))) with hMb
  have hMb0 : ∀ n1, 0 ≤ Mb n1 := fun n1 ↦ by
    have := hlam (k + n1); positivity
  have hprod : ∀ (d : Fin 2), ∀ n1 ≤ n, Analysis.cnorm k (fun x ↦
      iteratedDerivWithin n1 (fun s'' ↦ iteratedPartialDeriv [d] (gt s'') x) (Icc B.tIn B.τ) t *
        iteratedDerivWithin (n - n1) (fun s'' ↦ a d s'' x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (2 ^ k * Mb n1) := by
    intro d n1 hn1
    have hcomm :
        (fun x ↦ iteratedDerivWithin n1 (fun s'' ↦
          iteratedPartialDeriv [d] (gt s'') x) (Icc B.tIn B.τ) t) =
        iteratedPartialDeriv [d] (fun y ↦
          iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t) :=
      funext fun x ↦ Layer.timeRows_Xt_aux_comm hab [d] gt hgts n1 t ht x
    have hfg : (fun x ↦ iteratedDerivWithin n1 (fun s'' ↦ iteratedPartialDeriv [d] (gt s'') x)
        (Icc B.tIn B.τ) t *
        iteratedDerivWithin (n - n1) (fun s'' ↦ a d s'' x) (Icc B.tIn B.τ) t) = fun x ↦
        iteratedPartialDeriv [d] (fun y ↦
          iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t) x *
          (fun x ↦ iteratedDerivWithin (n - n1) (fun s' ↦ a d s' x) (Icc B.tIn B.τ) t) x := by
      funext x; rw [← hcomm]
    rw [hfg]
    have hgsm : ContDiff ℝ ∞ (fun y ↦
        iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t) :=
      Layer.timeRows_mul_fun_aux_xsmooth hab _ hgts n1 t ht
    obtain ⟨hTs, hTb⟩ := hTay d (n - n1) (by omega)
    refine Layer.cnorm_mul_le_of_tsupport_subset (Metric.closedBall (0 : R2) (2 * ℓ')) k _ _
      (fun b ↦ B.nu κ p.N * l * A0 * L' ^ n1 * Layer.lamPow p (b + 1 + n1))
      (fun b ↦ KM' * L ^ (n - n1) * ℓ' ^ (max (2 - b) 0))
      ((contDiff_top_iteratedPartialDeriv hgsm [d]).of_le (by exact_mod_cast le_top))
      (hTs.of_le (by exact_mod_cast le_top))
      ((tsupport_iteratedPartialDeriv_subset [d] _).trans (hGω_supp n1))
      (hAg n1 hn1 d)
      (fun v _ y hy ↦ hTb v y (by simpa using hy))
      (fun b ↦ by have := hlam (b + 1 + n1); positivity) (Mb n1) (hMb0 n1) ?_
    intro a' b hab'
    have hsc := row_G1_aux_scale p.N p.β p.gammaStar hN1 p.β_pos hγ1 (k + n1) (a' + n1) b (by omega)
    have hlamdef : ∀ m : ℕ, Layer.lamPow p m = p.N ^ (2 * p.β * (m : ℝ)) := fun m ↦ rfl
    rw [hlamdef]
    have hcast : ((a' + 1 + n1 : ℕ) : ℝ) = ((a' + n1 + 1 : ℕ) : ℝ) := by push_cast; ring
    calc B.nu κ p.N * l * A0 * L' ^ n1 * p.N ^ (2 * p.β * ((a' + 1 + n1 : ℕ) : ℝ)) *
          (KM' * L ^ (n - n1) * ℓ' ^ (max (2 - b) 0))
        = (B.nu κ p.N * l * A0 * L' ^ n1 * (KM' * L ^ (n - n1))) *
            (p.N ^ (2 * p.β * ((a' + n1 + 1 : ℕ) : ℝ)) *
              (p.gammaStar * p.N ^ (-(2 * p.β))) ^ (max (2 - b) 0)) := by
          cas
      _ ≤ (B.nu κ p.N * l * A0 * L' ^ n1 * (KM' * L ^ (n - n1))) *
            (p.gammaStar ^ 2 * (p.N ^ (2 * p.β * ((k + n1 : ℕ) : ℝ)) * p.N ^ (-(2 * p.β)))) :=
          mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = Mb n1 := by simp only [hMb, hlamdef]
  have hleib := Layer.timeRows_rowOm_transport_aux_leib hab (fun d t x ↦
      iteratedPartialDeriv [d] (gt t) x) a hGd has n k ht
    (fun n1 ↦ 2 ^ k * Mb n1) (fun n1 ↦ mul_nonneg (pow_nonneg zero_le_two k) (hMb0 n1)) hprod
  refine hleib.trans (ENNReal.ofReal_le_ofReal ?_)
  have hbook := Layer.timeRows_rowOm_transport_aux_book n k M₀ (B.nu κ p.N) l
      (envScale p R i t) KM K.P
      (p.gammaStar ^ 2) L L'
    Lg C₀ C (p.N ^ (-(2 * p.β))) (Layer.lamPow p) hν0 hl0 henvt hKM0 K.P_one
      (pow_nonneg hγpos.le 2) hlog
    (row_G1_aux_gauge Lg C₀ Cg KM K.P p.gammaStar C (n + k) M₀ hlog hKM0 K.P_one hG.P hγpos.le
      hG.gammaStar hC1 hC2)
    hL1 hLL' (fun a ↦ (hlam a).le) hlam_mono hNq0.le
  simp only [hMb, hA0, hKM'] at hbook ⊢
  refine hbook.trans ?_
  have hrest : 0 ≤ L' ^ n * envScale p R i t * Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)) := by
    have := hlam (k + n); positivity
  have hσins : C * Lg ^ C ≤ (C + |Cg|) * Lg ^ (C + |Cg|) * B.sigma κ := by
    have h1 : Lg ^ C * Lg ^ (Cg / 2) ≤ Lg ^ (C + |Cg|) := by
      rw [← Real.rpow_add hLgpos]
      exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith [le_abs_self Cg, abs_nonneg Cg])
    have h2 : C ≤ C + |Cg| := le_add_of_nonneg_right (abs_nonneg _)
    calc C * Lg ^ C = C * Lg ^ C * 1 := (mul_one _).symm
      _ ≤ C * Lg ^ C * (B.sigma κ * Lg ^ (Cg / 2)) :=
          mul_le_mul_of_nonneg_left hσ1 (mul_nonneg hC0 (Real.rpow_nonneg hLgpos.le _))
      _ = C * (Lg ^ C * Lg ^ (Cg / 2)) * B.sigma κ := by ring
      _ ≤ (C + |Cg|) * Lg ^ (C + |Cg|) * B.sigma κ := by
          have : 0 ≤ Lg ^ (C + |Cg|) := Real.rpow_nonneg hLgpos.le _
          gcongr
  calc B.nu κ p.N * l * (C * Lg ^ C * L' ^ n * envScale p R i t *
      Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)))
      = B.nu κ p.N * l * ((C * Lg ^ C) *
        (L' ^ n * envScale p R i t * Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)))) := by
        linarith
    _ ≤ B.nu κ p.N * l * (((C + |Cg|) * Lg ^ (C + |Cg|) * B.sigma κ) *
          (L' ^ n * envScale p R i t * Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσins hrest) (mul_nonneg hν0 hl0)
    _ = B.nu κ p.N * l * ((C + |Cg|) * Lg ^ (C + |Cg|) * B.sigma κ * L' ^ n * envScale p R i t *
          Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))) := by ring

/-- Envelope hypotheses bound every derivative of order at most `imax` pointwise by `G0 λ ^ |u|`. -/
private theorem trow_O14_s_cyl_1_aux_ETR_pt {g : R2 → ℝ} {ℓ' G0 lam Nl : ℝ} {imax : ℕ}
    (h : Layer.EnvHyp g ℓ' G0 lam Nl imax)
    (u : List (Fin 2)) (hu : u.length ≤ imax) (y : R2) : |iteratedPartialDeriv u g y| ≤
      G0 * lam ^ u.length :=
  Analysis.abs_iterPartial_le_of_cnorm_le
    (mul_nonneg h.G0_nonneg (pow_nonneg (by linarith [h.one_le_lam]) _))
    (h.bound u.length hu) u le_rfl y

/-- Time derivatives of such a field are supported in the closed ball. -/
theorem trow_O14_s_cyl_1_aux_T_tsupp {a b : ℝ} {f : ℝ → R2 → ℝ} {ρ : ℝ}
    (hz : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → f s x = 0) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) ⊆
      Metric.closedBall (0 : R2) ρ :=
  closure_minimal (fun x hx ↦ by
    by_contra h
    exact hx (BoussinesqBlowup.Layer.corrCoeff_timeRows_aux_zero _ _ hz n _ ht x h))
    Metric.isClosed_closedBall

/-- Envelope time rows unpacked: joint smoothness, nonnegative rows and pointwise bounds
`G n λ ^ |u|`. -/
theorem trow_O14_s_cyl_1_aux_T_ofETR {a b : ℝ} {f : ℝ → R2 → ℝ} {ℓ' lam Nl : ℝ}
    {G : ℕ → ℝ → ℝ} {jm imax : ℕ}
    (h : Layer.EnvTimeRows (Icc a b) f ℓ' G lam Nl jm imax) :
    Layer.EnvSmooth (Icc a b) f ∧ (∀ n ≤ jm, ∀ t ∈ Icc a b, 0 ≤ G n t) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) y| ≤
          G n t * lam ^ u.length :=
  ⟨h.1, fun n hn t ht ↦ (h.2 n hn t ht).G0_nonneg, fun n hn t ht u hu y ↦
          trow_O14_s_cyl_1_aux_ETR_pt (h.2 n hn t ht) u hu y⟩

/-- A sum `f + g` has pointwise time rows `G + G'`. -/
theorem trow_O14_s_cyl_1_aux_T_add {a b : ℝ} (hab : a < b) {f g : ℝ → R2 → ℝ} {lam : ℝ}
    {G G' : ℕ → ℝ → ℝ} {jm imax : ℕ}
    (hfs : Layer.EnvSmooth (Icc a b) f) (hgs : Layer.EnvSmooth (Icc a b) g)
    (hf : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) y| ≤
          G n t * lam ^ u.length)
    (hg : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ g s x) (Icc a b) t) y| ≤
          G' n t * lam ^ u.length) :
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin n (fun s ↦ f s x + g s x) (Icc a b) t) y| ≤
        (G n t + G' n t) * lam ^ u.length := by
  intro n hn t ht u hu y
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have e : (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x + g s x) (Icc a b) t) = fun x ↦
      iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t +
        iteratedDerivWithin n (fun s ↦ g s x) (Icc a b) t := by
    funext x
    exact iteratedDerivWithin_add ht hU
      (((Layer.timeRows_mul_fun_aux_tslice hab f hfs x) t ht).of_le (by exact_mod_cast le_top))
      (((Layer.timeRows_mul_fun_aux_tslice hab g hgs x) t ht).of_le (by exact_mod_cast le_top))
  rw [e, Analysis.iterPartial_add
      ((Layer.timeRows_mul_fun_aux_xsmooth hab f hfs n t ht).of_le (by exact_mod_cast le_top))
    ((Layer.timeRows_mul_fun_aux_xsmooth hab g hgs n t ht).of_le (by exact_mod_cast le_top))
      u le_rfl,
      add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf n hn t ht u hu y) (hg n hn t ht u hu y))

/-- A constant multiple `c f` has pointwise time rows `|c| G`. -/
theorem trow_O14_s_cyl_1_aux_T_cmul {a b : ℝ} {f : ℝ → R2 → ℝ} {lam : ℝ} {G : ℕ → ℝ → ℝ}
    {jm imax : ℕ} (c : ℝ)
    (hf : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) y| ≤
          G n t * lam ^ u.length) :
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ c * f s x) (Icc a b) t) y| ≤
        (|c| * G n t) * lam ^ u.length := by
  intro n hn t ht u hu y
  have e : (fun x ↦ iteratedDerivWithin n (fun s ↦ c * f s x) (Icc a b) t) = fun x ↦
      c * iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t := by norm_num
  rw [e, Analysis.iterPartial_const_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf n hn t ht u hu y) (abs_nonneg c)

/-- Pointwise time rows of a product of fields vanishing outside a closed ball:
`2 ^ imax 2 ^ n ∑ Gf i Gg (n - i) λ ^ |u|`. -/
theorem trow_O14_s_cyl_1_aux_T_prod {a b : ℝ} (hab : a < b) {f g : ℝ → R2 → ℝ} {ρ lam : ℝ}
    {Gf Gg : ℕ → ℝ → ℝ}
    {jm imax : ℕ} (hfs : Layer.EnvSmooth (Icc a b) f) (hgs : Layer.EnvSmooth (Icc a b) g)
    (hz : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → f s x = 0) (hlam : 1 ≤ lam)
    (hGf : ∀ n ≤ jm, ∀ t ∈ Icc a b, 0 ≤ Gf n t) (hGg : ∀ n ≤ jm, ∀ t ∈ Icc a b, 0 ≤ Gg n t)
    (hf : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) y| ≤
          Gf n t * lam ^ u.length)
    (hg : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ v : List (Fin 2), v.length ≤ imax →
          ∀ y ∈ Metric.ball (0 : R2) (2 * ρ),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n (fun s ↦ g s x) (Icc a b) t) y| ≤
          Gg n t * lam ^ v.length)
    (hρ : 0 < ρ) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ f s x * g s x) ∧
    (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → f s x * g s x = 0) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin n (fun s ↦ f s x * g s x) (Icc a b) t) y| ≤
        (2 ^ imax * 2 ^ n * ∑ i ∈ Finset.range (n + 1), Gf i t * Gg (n - i) t) *
          lam ^ u.length := by
  refine ⟨hfs.mul hgs, fun s hs x hx ↦ by rw [hz s hs x hx, zero_mul], fun n hn t ht u hu y ↦ ?_⟩
  have hlam0 : 0 ≤ lam := by linarith
  set Mb0 : ℝ := ∑ i ∈ Finset.range (n + 1), Gf i t * Gg (n - i) t with hMb0
  have hterm0 : ∀ i ∈ Finset.range (n + 1), 0 ≤ Gf i t * Gg (n - i) t := fun i hi ↦ by
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_nonneg (hGf i (hi'.trans hn) t ht) (hGg (n - i) ((Nat.sub_le n i).trans hn) t ht)
  have hMb00 : 0 ≤ Mb0 := Finset.sum_nonneg hterm0
  by_cases hy : y ∈ Metric.ball (0 : R2) (2 * ρ)
  · have hleib := Layer.timeRows_rowTh_transport_aux_leib3 hab f g hfs hgs n t ht y
      (fun n' a' ↦ Gf n' t * lam ^ a') (fun n' b' ↦ Gg n' t * lam ^ b') (Mb0 * lam ^ u.length) u
      (fun n' hn' u' hu' ↦ hf n' (hn'.trans hn) t ht u' (hu'.trans hu) y)
      (fun n' hn' v' hv' ↦ hg n' (hn'.trans hn) t ht v' (hv'.trans hu) y hy)
      (fun n' hn' a' b' hab' ↦ by
        have hsingle : Gf n' t * Gg (n - n') t ≤ Mb0 := by
          rw [hMb0]
          exact Finset.single_le_sum (f := fun i ↦ Gf i t * Gg (n - i) t) hterm0
              (Finset.mem_range.mpr (by omega))
        calc Gf n' t * lam ^ a' * (Gg (n - n') t * lam ^ b') =
              (Gf n' t * Gg (n - n') t) * lam ^ (a' + b') := by
              ring
          _ ≤ Mb0 * lam ^ u.length :=
              mul_le_mul hsingle (pow_le_pow_right₀ hlam hab') (pow_nonneg hlam0 _) hMb00)
    refine hleib.trans ?_
    have h2 : (2 : ℝ) ^ u.length ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hu
    calc 2 ^ u.length * 2 ^ n * (Mb0 * lam ^ u.length) ≤
          2 ^ imax * 2 ^ n * (Mb0 * lam ^ u.length) := by gcongr
      _ = (2 ^ imax * 2 ^ n * Mb0) * lam ^ u.length := by ring
  · have hyρ : y ∉ Metric.closedBall (0 : R2) ρ := fun h ↦ hy (by
      rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp h; linarith)
    have hz' : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → f s x * g s x = 0 :=
      fun s hs x hx ↦ by
      grind
    have hts := trow_O14_s_cyl_1_aux_T_tsupp hz' n ht
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦
        hyρ (hts ((tsupport_iteratedPartialDeriv_subset u _) h))), abs_zero]
    positivity

/-- Pointwise time rows of a partial derivative, at the cost of a factor `λ`. -/
theorem trow_O14_s_cyl_1_aux_T_pd {a b : ℝ} (hab : a < b) {f : ℝ → R2 → ℝ} {lam : ℝ}
    {G : ℕ → ℝ → ℝ} {jm imax : ℕ}
    (hfs : Layer.EnvSmooth (Icc a b) f) (i : Fin 2)
    (hf : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax + 1 → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t) y| ≤
          G n t * lam ^ u.length) :
    Layer.EnvSmooth (Icc a b) (fun s x ↦ pd i (f s) x) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin n (fun s ↦ pd i (f s) x) (Icc a b) t) y| ≤
        (G n t * lam) * lam ^ u.length := by
  have hpdw := Layer.timeRows_parA_aux_pdw f hfs [i]
  refine ⟨hpdw, fun n hn t ht u hu y ↦ ?_⟩
  have e : (fun x ↦ iteratedDerivWithin n (fun s ↦ pd i (f s) x) (Icc a b) t) =
      fun x ↦ iteratedPartialDeriv [i] (fun y ↦
        iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t) x := by
    have := Layer.timeRows_parA_aux_commw hab n t ht [i] f hfs
    exact this
  rw [e, ← Analysis.iterPartial_append]
  have h := hf n hn t ht (u ++ [i]) (by simp; omega) y
  calc _ ≤ G n t * lam ^ (u ++ [i]).length := h
    _ = (G n t * lam) * lam ^ u.length := by
      rw [List.length_append, List.length_singleton, pow_succ]; ring

/-- Partial derivatives of a field vanishing outside a closed ball vanish there. -/
theorem trow_O14_s_cyl_1_aux_T_pd_zero {a b : ℝ} {f : ℝ → R2 → ℝ} {ρ : ℝ} (i : Fin 2)
    (hz : ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → f s x = 0) :
    ∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → pd i (f s) x = 0 := by
  intro s hs x hx
  have hts : tsupport (f s) ⊆ Metric.closedBall (0 : R2) ρ :=
    closure_minimal (fun y hy ↦ by by_contra h; exact hy (hz s hs y h)) Metric.isClosed_closedBall
  have : x ∉ tsupport (pd i (f s)) :=
    fun h ↦ hx (hts ((tsupport_iteratedPartialDeriv_subset [i] _) h))
  exact image_eq_zero_of_notMem_tsupport this

/-- Pointwise time rows of a finite sum: `N G`. -/
private theorem trow_O14_s_cyl_1_aux_T_sum {a b : ℝ} (hab : a < b) {lam : ℝ} {G : ℕ → ℝ → ℝ}
    {jm imax : ℕ} {ρ : ℝ}
    (F : ℕ → ℝ → R2 → ℝ) : ∀ N : ℕ,
    (∀ i < N, Layer.EnvSmooth (Icc a b) (F i) ∧
      (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → F i s x = 0) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
        |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ F i s x) (Icc a b) t) y| ≤
            G n t * lam ^ u.length) →
    Layer.EnvSmooth (Icc a b) (fun s x ↦ ∑ i ∈ Finset.range N, F i s x) ∧
    (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → (∑ i ∈ Finset.range N, F i s x) = 0) ∧
    ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦
          iteratedDerivWithin n (fun s ↦ ∑ i ∈ Finset.range N, F i s x) (Icc a b) t) y| ≤
        ((N : ℝ) * G n t) * lam ^ u.length := by
  intro N
  induction N with
  | zero =>
      intro _
      refine ⟨?_, fun s _ x _ ↦ by simp, fun n _ t _ u _ y ↦ ?_⟩
      · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ i ∈ Finset.range 0, F i z.1 z.2) (Icc a b ×ˢ univ)
        simp only [Finset.range_zero, Finset.sum_empty]; exact contDiffOn_const
      · have hz0 :
            (fun x ↦ iteratedDerivWithin n (fun s ↦ ∑ i ∈ Finset.range 0, F i s x) (Icc a b) t) =
            fun _ ↦ (0 : ℝ) := by norm_num
        rw [hz0, Analysis.iterPartial_zero u]; simp
  | succ N ih =>
      intro hF
      obtain ⟨hs, hz, hb⟩ := ih fun i hi ↦ hF i (Nat.lt_succ_of_lt hi)
      obtain ⟨hs', hz', hb'⟩ := hF N (Nat.lt_succ_self N)
      refine ⟨?_, fun s hss x hx ↦ by
        rw [Finset.sum_range_succ, hz s hss x hx, hz' s hss x hx, add_zero],
        fun n hn t ht u hu y ↦ ?_⟩
      · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ i ∈ Finset.range (N + 1), F i z.1 z.2)
            (Icc a b ×ˢ univ)
        simp only [Finset.sum_range_succ]; exact hs.add hs'
      · have e :
            (fun x ↦ iteratedDerivWithin n (fun s ↦
              ∑ i ∈ Finset.range (N + 1), F i s x) (Icc a b) t) =
            fun x ↦ iteratedDerivWithin n (fun s ↦ (∑ i ∈ Finset.range N, F i s x) + F N s x)
              (Icc a b) t := by
          funext x; simp only [Finset.sum_range_succ]
        rw [e]
        have h := trow_O14_s_cyl_1_aux_T_add hab hs hs' hb hb' n hn t ht u hu y
        refine h.trans (le_of_eq ?_)
        push_cast; ring

/-- Pointwise time rows of the envelopes of a product of presentations. -/
theorem trow_O14_s_cyl_1_aux_T_mul {a b : ℝ} (hab : a < b) (P Q : Analysis.Pres) {ρ lam : ℝ}
    {GP GQ : ℕ → ℝ → ℝ}
    {jm imax : ℕ} (hρ : 0 < ρ) (hlam : 1 ≤ lam)
    (hGP : ∀ n ≤ jm, ∀ t ∈ Icc a b, 0 ≤ GP n t) (hGQ : ∀ n ≤ jm, ∀ t ∈ Icc a b, 0 ≤ GQ n t)
    (hPs : ∀ (l : ℕ) (c : Fin 2), Layer.EnvSmooth (Icc a b) (P.g l c))
    (hQs : ∀ (l : ℕ) (c : Fin 2), Layer.EnvSmooth (Icc a b) (Q.g l c))
    (hPz : ∀ (l : ℕ) (c : Fin 2), ∀ s ∈ Icc a b, ∀ x, x ∉
      Metric.closedBall (0 : R2) ρ → P.g l c s x = 0)
    (hP : ∀ (l : ℕ) (c : Fin 2), ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ P.g l c s x) (Icc a b) t) y| ≤
          GP n t * lam ^ u.length)
    (hQ : ∀ (l : ℕ) (c : Fin 2), ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
      |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n (fun s ↦ Q.g l c s x) (Icc a b) t) y| ≤
          GQ n t * lam ^ u.length) :
    ∀ (l : ℕ) (s : Fin 2),
      Layer.EnvSmooth (Icc a b) ((Analysis.Pres.mul P Q).g l s) ∧
      (∀ s' ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
          (Analysis.Pres.mul P Q).g l s s' x = 0) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n (fun s' ↦ (Analysis.Pres.mul P Q).g l s s' x) (Icc a b) t) y| ≤
          (((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) *
            (2 * (2 ^ imax * 2 ^ n * ∑ i ∈ Finset.range (n + 1), GP i t * GQ (n - i) t))) *
              lam ^ u.length := by
  intro l s
  set Pr2 : ℕ → ℝ → ℝ := fun n t ↦ 2 ^ imax * 2 ^ n * ∑ i ∈ Finset.range (n + 1),
      GP i t * GQ (n - i) t with hPr2
  have hPr2nn : ∀ n ≤ jm, ∀ t ∈ Icc a b, 0 ≤ Pr2 n t := fun n hn t ht ↦ by
    rw [hPr2]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦ ?_)
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_nonneg (hGP i (hi'.trans hn) t ht) (hGQ (n - i) ((Nat.sub_le n i).trans hn) t ht)
  have hprod : ∀ (l₁ l₂ : ℕ) (c d : Fin 2),
      Layer.EnvSmooth (Icc a b) (fun s x ↦ P.g l₁ c s x * Q.g l₂ d s x) ∧
      (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → P.g l₁ c s x * Q.g l₂ d s x = 0) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
        |iteratedPartialDeriv u (fun x ↦
            iteratedDerivWithin n (fun s ↦ P.g l₁ c s x * Q.g l₂ d s x) (Icc a b) t) y| ≤
          Pr2 n t * lam ^ u.length :=
    fun l₁ l₂ c d ↦ trow_O14_s_cyl_1_aux_T_prod hab (hPs l₁ c) (hQs l₂ d) (hPz l₁ c) hlam
            hGP hGQ (hP l₁ c)
      (fun n hn t ht v hv y _ ↦ hQ l₂ d n hn t ht v hv y) hρ
  have hpair : ∀ (l₁ l₂ : ℕ) (c d c' d' : Fin 2) (α β : ℝ), |α| ≤ 1 → |β| ≤ 1 →
      Layer.EnvSmooth (Icc a b) (fun s x ↦
        α * (P.g l₁ c s x * Q.g l₂ d s x) + β * (P.g l₁ c' s x * Q.g l₂ d' s x)) ∧
      (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
        α * (P.g l₁ c s x * Q.g l₂ d s x) + β * (P.g l₁ c' s x * Q.g l₂ d' s x) = 0) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
        |iteratedPartialDeriv u (fun x ↦ iteratedDerivWithin n
          (fun s ↦ α * (P.g l₁ c s x * Q.g l₂ d s x) + β * (P.g l₁ c' s x * Q.g l₂ d' s x))
            (Icc a b) t) y| ≤
          (2 * Pr2 n t) * lam ^ u.length := by
    intro l₁ l₂ c d c' d' α β hα hβ
    obtain ⟨s1, z1, b1⟩ := hprod l₁ l₂ c d
    obtain ⟨s2, z2, b2⟩ := hprod l₁ l₂ c' d'
    have s1' : Layer.EnvSmooth (Icc a b) (fun s x ↦ α * (P.g l₁ c s x * Q.g l₂ d s x)) := by
      change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ α * (P.g l₁ c z.1 z.2 * Q.g l₂ d z.1 z.2))
          (Icc a b ×ˢ univ)
      exact contDiffOn_const.mul s1
    have s2' : Layer.EnvSmooth (Icc a b) (fun s x ↦ β * (P.g l₁ c' s x * Q.g l₂ d' s x)) := by
      change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ β * (P.g l₁ c' z.1 z.2 * Q.g l₂ d' z.1 z.2))
          (Icc a b ×ˢ univ)
      exact contDiffOn_const.mul s2
    have b1' := trow_O14_s_cyl_1_aux_T_cmul α b1
    have b2' := trow_O14_s_cyl_1_aux_T_cmul β b2
    refine ⟨s1'.add s2', fun s hs x hx ↦ by
      rw [z1 s hs x hx, z2 s hs x hx]; ring, fun n hn t ht u hu y ↦ ?_⟩
    have h := trow_O14_s_cyl_1_aux_T_add hab s1' s2' b1' b2' n hn t ht u hu y
    refine h.trans ?_
    have hlam0 : 0 ≤ lam := by linarith
    have hP0 := hPr2nn n hn t ht
    have : |α| * Pr2 n t + |β| * Pr2 n t ≤ 2 * Pr2 n t := by nlinarith [abs_nonneg α, abs_nonneg β]
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hlam0 _)
  obtain ⟨α, hαd⟩ : ∃ α : ℕ → ℕ → ℝ, α = fun l₁ l₂ ↦
      (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) +
        (if ((l₁ : ℤ) - l₂).natAbs = l then ((((l₁ : ℤ) - l₂).sign : ℤ) : ℝ) / 2 else 0) := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β : ℕ → ℕ → ℝ, β = fun l₁ l₂ ↦
      (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) -
        (if ((l₁ : ℤ) - l₂).natAbs = l then ((((l₁ : ℤ) - l₂).sign : ℤ) : ℝ) / 2 else 0) := ⟨_, rfl⟩
  obtain ⟨α', hα'd⟩ : ∃ α' : ℕ → ℕ → ℝ, α' = fun l₁ l₂ ↦
      (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) +
        (if ((l₁ : ℤ) - l₂).natAbs = l then (1 : ℝ) / 2 else 0) := ⟨_, rfl⟩
  obtain ⟨β', hβ'd⟩ : ∃ β' : ℕ → ℕ → ℝ, β' = fun l₁ l₂ ↦
      -((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) -
        (if ((l₁ : ℤ) - l₂).natAbs = l then (1 : ℝ) / 2 else 0)) := ⟨_, rfl⟩
  have hwα : ∀ l₁ l₂, |α l₁ l₂| ≤ 1 ∧ |β l₁ l₂| ≤ 1 := by
    intro l₁ l₂
    have h := Layer.abs_product_to_sum_weights_le (l₁ + l₂ = l) (((l₁ : ℤ) - l₂).natAbs = l) _
      (Layer.abs_int_sign_le_one ((l₁ : ℤ) - l₂))
    rw [hαd, hβd]; exact h
  have hwα' : ∀ l₁ l₂, |α' l₁ l₂| ≤ 1 ∧ |β' l₁ l₂| ≤ 1 := by
    intro l₁ l₂
    have h := Layer.abs_product_to_sum_weights_le (l₁ + l₂ = l)
        (((l₁ : ℤ) - l₂).natAbs = l) (1 : ℝ)
      (by norm_num)
    rw [hα'd, hβ'd]
    refine ⟨by simpa using h.1, ?_⟩
    rw [abs_neg]; simpa using h.2
  have hfin : ∀ n t, (((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 * Pr2 n t)) =
      ((P.L + 1 : ℕ) : ℝ) * ((((Q.L + 1 : ℕ) : ℝ)) * (2 * Pr2 n t)) := by intro n t; push_cast; ring
  obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  · have hfun : (Analysis.Pres.mul P Q).g l 0 = fun t x ↦ ∑ l₁ ∈ Finset.range (P.L + 1),
        ∑ l₂ ∈ Finset.range (Q.L + 1),
        (α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) + β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x)) := by
      funext t x
      simp only [Analysis.Pres.mul, Fin.isValue, ↓reduceIte]
      refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
      rw [hαd, hβd]
      beta_reduce
      split_ifs <;> ring
    rw [hfun]
    have hinner : ∀ l₁ < P.L + 1,
        Layer.EnvSmooth (Icc a b) (fun t x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
        (α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) + β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x))) ∧
        (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → (∑ l₂ ∈ Finset.range (Q.L + 1),
          (α l₁ l₂ * (P.g l₁ 0 s x * Q.g l₂ 1 s x) +
            β l₁ l₂ * (P.g l₁ 1 s x * Q.g l₂ 0 s x))) = 0) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
          |iteratedPartialDeriv u (fun x ↦
              iteratedDerivWithin n (fun s ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
            (α l₁ l₂ * (P.g l₁ 0 s x * Q.g l₂ 1 s x) + β l₁ l₂ * (P.g l₁ 1 s x * Q.g l₂ 0 s x)))
              (Icc a b) t) y| ≤
            (((Q.L + 1 : ℕ) : ℝ) * (2 * Pr2 n t)) * lam ^ u.length :=
      fun l₁ _ ↦ trow_O14_s_cyl_1_aux_T_sum hab (fun l₂ t x ↦
        α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) + β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x)) (Q.L + 1)
        (fun l₂ _ ↦ hpair l₁ l₂ 0 1 1 0 (α l₁ l₂) (β l₁ l₂) (hwα l₁ l₂).1 (hwα l₁ l₂).2)
    have houter := trow_O14_s_cyl_1_aux_T_sum hab (G := fun n t ↦
        ((Q.L + 1 : ℕ) : ℝ) * (2 * Pr2 n t))
      (fun l₁ t x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
        (α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) + β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x)))
          (P.L + 1) hinner
    refine ⟨houter.1, houter.2.1, fun n hn t ht u hu y ↦
        (houter.2.2 n hn t ht u hu y).trans (le_of_eq ?_)⟩
    rw [hfin]
  · have hfun : (Analysis.Pres.mul P Q).g l 1 = fun t x ↦ ∑ l₁ ∈ Finset.range (P.L + 1),
        ∑ l₂ ∈ Finset.range (Q.L + 1),
        (α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) + β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x)) := by
      funext t x
      simp only [Analysis.Pres.mul, Fin.isValue, show ((1 : Fin 2) = 0) ↔
          False by decide, ↓reduceIte]
      refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
      rw [hα'd, hβ'd]
      beta_reduce
      split_ifs <;> ring
    rw [hfun]
    have hinner : ∀ l₁ < P.L + 1,
        Layer.EnvSmooth (Icc a b) (fun t x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
        (α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) + β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x))) ∧
        (∀ s ∈ Icc a b, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → (∑ l₂ ∈ Finset.range (Q.L + 1),
          (α' l₁ l₂ * (P.g l₁ 1 s x * Q.g l₂ 1 s x) +
            β' l₁ l₂ * (P.g l₁ 0 s x * Q.g l₂ 0 s x))) = 0) ∧
        ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ u : List (Fin 2), u.length ≤ imax → ∀ y,
          |iteratedPartialDeriv u (fun x ↦
              iteratedDerivWithin n (fun s ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
            (α' l₁ l₂ * (P.g l₁ 1 s x * Q.g l₂ 1 s x) + β' l₁ l₂ * (P.g l₁ 0 s x * Q.g l₂ 0 s x)))
              (Icc a b) t) y| ≤
            (((Q.L + 1 : ℕ) : ℝ) * (2 * Pr2 n t)) * lam ^ u.length :=
      fun l₁ _ ↦ trow_O14_s_cyl_1_aux_T_sum hab (fun l₂ t x ↦
        α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) +
              β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x)) (Q.L + 1)
        (fun l₂ _ ↦ hpair l₁ l₂ 1 1 0 0 (α' l₁ l₂) (β' l₁ l₂) (hwα' l₁ l₂).1 (hwα' l₁ l₂).2)
    have houter := trow_O14_s_cyl_1_aux_T_sum hab (G := fun n t ↦
        ((Q.L + 1 : ℕ) : ℝ) * (2 * Pr2 n t))
      (fun l₁ t x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
        (α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) + β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x)))
          (P.L + 1) hinner
    refine ⟨houter.1, houter.2.1, fun n hn t ht u hu y ↦
        (houter.2.2 n hn t ht u hu y).trans (le_of_eq ?_)⟩
    rw [hfin]

end Layer
end Ring
end EulerBlowup
