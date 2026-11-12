/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Kit.MixedBounds
import Mathlib.Analysis.Complex.ExponentialBounds

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.BackgroundRows.Decomposition

/-!
# The background time data of the layers

Proves that the background of every layer has the time data `Layer.BgTimeData` at every order,
with a rate bounded by the structured gauge (`timeReg_bgTimeData`): the sum of the terms of the
older layers is bounded by the junk ratio times the structured rate
(`timeReg_bgTimeData_aux_A2iii_sum`). The designed temperature, vorticity and velocity and their
residuals `fTheta`, `fOmega` are jointly smooth before `Tstar` (`contDiffOn_designed_fields`,
`contDiffOn_designed_residuals`). The threshold `NthrReg` and the junk ratio are in
`BoussinesqBlowup.SolutionConstruction.TimeRegularity.BackgroundRows.Thresholds`, its decay and
the split of the background in
`BoussinesqBlowup.SolutionConstruction.TimeRegularity.BackgroundRows.Decomposition`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg PDE

/-- The background gradients at the origin are at most `4` times the `C^1` norms on the disc. -/
private theorem timeReg_bgTimeData_aux_A2ii_site0 (T : TowerData κ Pr) (m : ℕ) (t' t : ℝ) (B B' : ℝ)
    (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hU : ∀ c : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) 1 (fun x ↦ (T.bg m t').U t x c) ≤
      ENNReal.ofReal B)
    (hTh : Analysis.cnormOn (Metric.ball (0 : R2) 2) 1 ((T.bg m t').Th t) ≤ ENNReal.ofReal B') :
    ‖(T.bg m t').D t‖ ≤ 4 * B ∧ ‖(T.bg m t').G t‖ ≤ 4 * B' := by
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) 2 := Metric.mem_ball_self (by norm_num)
  refine ⟨?_, ?_⟩
  · change ‖fderiv ℝ ((T.bg m t').U t) 0‖ ≤ 4 * B
    by_cases hd : DifferentiableAt ℝ ((T.bg m t').U t) 0
    · have h2 : ‖fderiv ℝ ((T.bg m t').U t) 0‖ ≤ 2 * B := by
        refine timeReg_bgTimeData_aux_A2ii_opnorm _ _ hB (fun j c ↦ ?_)
        have h1 : fderiv ℝ (fun y ↦ (T.bg m t').U t y c) 0 =
            (EuclideanSpace.proj c).comp (fderiv ℝ ((T.bg m t').U t) 0) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp (0 : R2) hd.hasFDerivAt).fderiv
        have he : fderiv ℝ ((T.bg m t').U t) 0 (e j) c =
            iteratedPartialDeriv [j] (fun y ↦ (T.bg m t').U t y c) 0 := by
          change _ = fderiv ℝ (fun y ↦ (T.bg m t').U t y c) 0 (EuclideanSpace.single j (1 : ℝ))
          rw [h1]; rfl
        rw [he]
        exact Evolution.abs_iterPartial_le_of_cnormOn hB (hU c) [j] (by simp) 0 h0
      linarith
    · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]; positivity
  · change ‖(pd 0 ((T.bg m t').Th t) 0) • e 0 + (pd 1 ((T.bg m t').Th t) 0) • e 1‖ ≤ 4 * B'
    refine (norm_smul_e_add_smul_e_le _ _).trans ?_
    have hj : ∀ j : Fin 2, |pd j ((T.bg m t').Th t) 0| ≤ B' := fun j ↦
      Evolution.abs_iterPartial_le_of_cnormOn hB' hTh [j] (by simp) 0 h0
    linarith [hj 0, hj 1]

/-- `RchiAt ≥ 1` contains the support of the correction bump. -/
private theorem timeReg_bgTimeData_aux_rchi (Pr : Profiles) :
    1 ≤ RchiAt Pr ∧ tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) (RchiAt Pr) := by
  refine ⟨le_max_left _ _, fun x hx ↦ ?_⟩
  have hK : IsCompact (tsupport Pr.χc) := Pr.hχc.compact
  have hbdd : BddAbove ((fun x : R2 ↦ ‖x‖) '' tsupport Pr.χc) :=
    (hK.image continuous_norm).bddAbove
  have h1 : ‖x‖ ≤ sSup ((fun x : R2 ↦ ‖x‖) '' tsupport Pr.χc) := le_csSup hbdd ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have : sSup ((fun x : R2 ↦ ‖x‖) '' tsupport Pr.χc) + 1 ≤ RchiAt Pr := le_max_right _ _
  linarith

/-- The gauge facts of a built layer used in the background time data. -/
theorem timeReg_bgTimeData_aux_A2iii_gauge (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (l : ℕ) (hl : 1 ≤ l) :
    Real.exp 1 ≤ T.N l ∧ κ ≤ Real.log (T.N l) ^ Cg (T.P l).β ∧
    1 ≤ T.Aflat4 l ∧ T.Aflat4 l ≤ Real.log (T.N l) ^ Cg (T.P l).β ∧
    1 ≤ T.N (l - 1) ∧ T.N (l - 1) ≤ Real.log (T.N l) ^ Cg (T.P l).β ∧
    1 ≤ Real.log (T.N l) ^ Cg (T.P l).β ∧ 0 ≤ Cg (T.P l).β := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have hI : T.t l ∈ T.I l := ⟨le_rfl, hmono (Nat.le_succ _)⟩
  obtain ⟨-, -, ⟨R, -, -, K, -, hG, -⟩, -⟩ := hT.older l hl (T.t l) hI l hl le_rfl
  have hN : (T.P l).N = T.N l := by unfold TowerData.N; rw [ite_eq_right (by omega)]
  have hAf : (T.bg l (T.t l)).Aflat = T.Aflat4 l := by
    have htIn : T.tIn l ≤ T.t l := hmono (Nat.sub_le l 1)
    simp only [TowerData.Aflat4, TowerData.Glt, Background.Aflat, Background.G,
        TowerData.bg, min_self,
      min_eq_left htIn]
  have hg : (T.P l).gauge (Cg (T.P l).β) = Real.log (T.N l) ^ Cg (T.P l).β := by
    unfold LayerParams.gauge; rw [hN]
  have h1 := hG.N_ge
  have h2 := hG.kappa.2.1
  have h3 := hG.Aflat
  have h4 := hG.Nprev
  rw [hN] at h1
  rw [hg] at h2 h3 h4
  rw [hAf] at h3
  have hκ := hG.kappa
  rw [hg] at hκ
  obtain ⟨h100, -, -, hlmono, -, -⟩ := junkRatio_eventually_aux_ladder NStar Cg T hT
  have hlog1 : 1 < Real.log (T.N l) := by have := hlmono 1 l le_rfl hl; linarith
  have hG1 : 1 ≤ Real.log (T.N l) ^ Cg (T.P l).β := by linarith
  have hCg : 0 ≤ Cg (T.P l).β := by
    by_contra hneg
    push Not at hneg
    have := Real.rpow_lt_one_of_one_lt_of_neg hlog1 hneg
    linarith
  exact ⟨h1, h2, h3.1, h3.2, h4.1, h4.2, hG1, hCg⟩

/-- `x ≤ 2^x` and `x ≤ Λ^x` for `Λ ≥ 100`. -/
theorem timeReg_bgTimeData_aux_A2iii_selfpow (x : ℝ) (hx : 0 ≤ x) :
    x ≤ (2 : ℝ) ^ x ∧ ∀ Λ : ℝ, 100 ≤ Λ → x ≤ Λ ^ x := by
  have hlog2 := Real.log_two_gt_d9
  have h2 : x ≤ (2 : ℝ) ^ x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Real.log 2 * x by positivity)
    nlinarith [sq_nonneg x]
  refine ⟨h2, fun Λ hΛ ↦ h2.trans ?_⟩
  exact Real.rpow_le_rpow (by norm_num) (by linarith) hx

/-- The arithmetic bound for one older layer's term in the background time data. -/
private theorem timeReg_bgTimeData_aux_A2iii_term
    (Λ lam Nl Np NM P g cg β Elp X Rχ Cf Kl Km K Lf Mν Cbs Jl : ℝ) (i q : ℕ)
    (hΛ : 100 ≤ Λ) (hlam1 : 1 ≤ lam) (hlam : 2 * lam ≤ Λ) (hNl : Nl = Real.exp lam)
    (hNp0 : 0 ≤ Np) (hNp : Np ^ 2 ≤ Nl) (hNM : Nl ≤ NM) (hP : NM ≤ P)
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (hcg : 0 ≤ cg) (hg : g = lam ^ cg) (hgN : g ≤ Nl ^ (β / 4))
    (hElp : Rχ + 13 ≤ Elp) (hX : Elp ≤ X) (hR1 : 1 ≤ Rχ)
    (hCf0 : 0 ≤ Cf) (hJl : 0 ≤ Jl) (hCfN : Cf * lam ^ Cf ≤ Jl * NM ^ (1 / 5 : ℝ))
    (hKl0 : 0 ≤ Kl) (hKlm : Kl ≤ Km) (hK : 1 ≤ K)
    (hLf0 : 0 ≤ Lf) (hLf : Lf ≤ K * (Kl * lam ^ (4 * cg + Elp) * Np ^ 3))
    (hMν0 : 0 ≤ Mν) (hMν : Mν ≤ Nl * Real.sqrt g) (hCbs : Cbs ≤ 100) (hi : 1 ≤ i) :
    Cbs * (g + Rχ) * (Cf * lam ^ Cf * Lf ^ i * Mν * Nl ^ (-1 + β) * Nl ^ ((i + q : ℕ) : ℝ)) ≤
      Jl * (Nl ^ (-(1 / 5 : ℝ)) / 12 * (P ^ q * (1 / 2 * K * (Km * Λ ^ X * NM ^ 3)) ^ i)) := by
  have hlam0 : 0 < lam := by linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have hNlpos : 0 < Nl := by rw [hNl]; exact Real.exp_pos _
  have hNl1 : 1 ≤ Nl := by rw [hNl]; exact Real.one_le_exp (by linarith)
  have hNM0 : 0 ≤ NM := hNlpos.le.trans hNM
  have hP0 : 0 ≤ P := hNM0.trans hP
  have hKm0 : 0 ≤ Km := hKl0.trans hKlm
  have hg1 : 1 ≤ g := by rw [hg]; exact Real.one_le_rpow hlam1 hcg
  have hg0 : 0 ≤ g := by linarith
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hNr : ∀ r : ℝ, Nl ^ r = Real.exp (lam * r) := fun r ↦ by rw [hNl, Real.exp_mul]
  have hNp' : Np ≤ Real.exp (lam / 2) := by
    have h2 : Real.exp lam = Real.exp (lam / 2) ^ 2 := by cas
    rw [hNl, h2] at hNp
    exact (pow_le_pow_iff_left₀ hNp0 (Real.exp_pos _).le (by norm_num)).1 hNp
  have hNp3 : Np ^ 3 ≤ Real.exp (lam * (3 / 2)) := by
    calc Np ^ 3 ≤ Real.exp (lam / 2) ^ 3 := pow_le_pow_left₀ hNp0 hNp' 3
      _ = Real.exp (lam * (3 / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hD : 0 < (2 : ℝ) ^ Elp := Real.rpow_pos_of_pos (by norm_num) _
  have hsplit : lam ^ (4 * cg + Elp) = g ^ 4 * lam ^ Elp := by
    rw [Real.rpow_add hlam0, hg, ← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]; ring_nf
  have hlamE : lam ^ Elp ≤ Λ ^ X / (2 : ℝ) ^ Elp := by
    have h1 : lam ^ Elp ≤ (Λ / 2) ^ Elp := Real.rpow_le_rpow hlam0.le (by linarith) (by linarith)
    rw [Real.div_rpow (by linarith) (by norm_num)] at h1
    exact h1.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΛ1 hX) hD.le)
  set B : ℝ := K * Km * g ^ 4 * (Λ ^ X / (2 : ℝ) ^ Elp) * Real.exp (lam * (3 / 2)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hLfB : Lf ≤ B := by
    calc Lf ≤ K * (Kl * lam ^ (4 * cg + Elp) * Np ^ 3) := hLf
      _ = K * Kl * (g ^ 4 * lam ^ Elp) * Np ^ 3 := by rw [hsplit]; ring
      _ ≤ K * Km * (g ^ 4 * (Λ ^ X / (2 : ℝ) ^ Elp)) * Real.exp (lam * (3 / 2)) := by
          gcongr
      _ = B := by rw [hB]; ring
  have hLfi : Lf ^ i ≤ B ^ i := pow_le_pow_left₀ hLf0 hLfB i
  have hsqrt : Real.sqrt g ≤ g := by
    calc Real.sqrt g ≤ Real.sqrt (g ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = g := Real.sqrt_sq hg0
  have hgR : g + Rχ ≤ 2 * Rχ * g := by nlinarith
  have hgpow : g ^ (4 * i + 2) ≤ Real.exp (lam * (β / 4 * ((4 * i + 2 : ℕ) : ℝ))) := by
    calc g ^ (4 * i + 2) ≤ (Nl ^ (β / 4)) ^ (4 * i + 2) := pow_le_pow_left₀ hg0 hgN _
      _ = Nl ^ (β / 4 * ((4 * i + 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNlpos.le]
      _ = Real.exp (lam * (β / 4 * ((4 * i + 2 : ℕ) : ℝ))) := hNr _
  have hNi : Nl ^ ((i + q : ℕ) : ℝ) = Real.exp (lam * i) * Nl ^ q := by
    rw [Real.rpow_natCast, pow_add, ← Real.rpow_natCast Nl i, hNr]
  have hNq : Nl ^ q ≤ P ^ q := pow_le_pow_left₀ hNlpos.le (hNM.trans hP) q
  have hR2 : Rχ ≤ (2 : ℝ) ^ Rχ := (timeReg_bgTimeData_aux_A2iii_selfpow Rχ (by linarith)).1
  have hDbig : 4800 * Rχ ≤ (2 : ℝ) ^ Elp := by
    have h13 : (2 : ℝ) ^ (Rχ + 13) ≤ (2 : ℝ) ^ Elp :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hElp
    have h13' : (2 : ℝ) ^ (Rχ + 13) = (2 : ℝ) ^ Rχ * 8192 := by
      rw [Real.rpow_add (by norm_num), show (13 : ℝ) =
          ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have h3 : 4800 * Rχ ≤ (2 : ℝ) ^ Rχ * 8192 := by linarith
    linarith
  have hDi : 2400 * Rχ * (2 : ℝ) ^ i ≤ ((2 : ℝ) ^ Elp) ^ i := by
    have hD2 : (2 : ℝ) * (2400 * Rχ) ≤ (2 : ℝ) ^ Elp := by linarith
    have h1 : (1 : ℝ) ≤ 2400 * Rχ := by linarith
    calc 2400 * Rχ * (2 : ℝ) ^ i ≤ (2400 * Rχ) ^ i * (2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ h1 (by omega)) (by positivity)
      _ = ((2 : ℝ) * (2400 * Rχ)) ^ i := by rw [← mul_pow]; congr 1; ring
      _ ≤ ((2 : ℝ) ^ Elp) ^ i := pow_le_pow_left₀ (by positivity) hD2 i
  have hexp : ↑i * (lam * (3 / 2)) + lam + lam * (-1 + β) + lam * i +
      lam * (β / 4 * ((4 * i + 2 : ℕ) : ℝ)) ≤
      lam * ((3 * i : ℕ) - 1 / 5 : ℝ) + lam * (-(1 / 5)) := by
    have h1 : β * (i : ℝ) ≤ (i : ℝ) / 80 := by
      have := mul_le_mul_of_nonneg_right hβ (show (0 : ℝ) ≤ i by positivity); linarith
    have hs : (3 / 2 : ℝ) * i + 1 + (-1 + β) + i + β / 4 * ((4 * i + 2 : ℕ) : ℝ) ≤
        ((3 * i : ℕ) - 1 / 5 : ℝ) + -(1 / 5) := by
      grind
    have e1 : ↑i * (lam * (3 / 2)) + lam + lam * (-1 + β) + lam * i +
        lam * (β / 4 * ((4 * i + 2 : ℕ) : ℝ)) =
        lam * ((3 / 2 : ℝ) * i + 1 + (-1 + β) + i + β / 4 * ((4 * i + 2 : ℕ) : ℝ)) := by ring
    have e2 : lam * ((3 * i : ℕ) - 1 / 5 : ℝ) + lam * (-(1 / 5)) =
        lam * (((3 * i : ℕ) - 1 / 5 : ℝ) + -(1 / 5)) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left hs hlam0.le
  have hNl' : Nl = Real.exp lam := hNl
  have hθ : Nl ^ (-1 + β) = Real.exp (lam * (-1 + β)) := hNr _
  have h15 : Nl ^ (-(1 / 5 : ℝ)) = Real.exp (lam * (-(1 / 5))) := hNr _
  have hDi0 : 0 < ((2 : ℝ) ^ Elp) ^ i := pow_pos hD i
  have hΘ0 : 0 ≤ Nl ^ (-1 + β) := Real.rpow_nonneg hNlpos.le _
  have hCfT0 : 0 ≤ Cf * lam ^ Cf := mul_nonneg hCf0 (Real.rpow_nonneg hlam0.le _)
  have hMν' : Mν ≤ Nl * g := hMν.trans (mul_le_mul_of_nonneg_left hsqrt hNlpos.le)
  have h1 : Cbs * (g + Rχ) ≤ 100 * (2 * Rχ * g) := mul_le_mul hCbs hgR (by linarith) (by norm_num)
  have h2 : Lf ^ i * Mν ≤ B ^ i * (Nl * g) := mul_le_mul hLfi hMν' hMν0 (pow_nonneg hB0 _)
  have h3 : Nl ^ ((i + q : ℕ) : ℝ) ≤ Real.exp (lam * i) * P ^ q := by
    rw [hNi]; exact mul_le_mul_of_nonneg_left hNq (Real.exp_pos _).le
  have h4 : Cf * lam ^ Cf * Lf ^ i * Mν * Nl ^ (-1 + β) * Nl ^ ((i + q : ℕ) : ℝ) ≤
      Cf * lam ^ Cf * (B ^ i * (Nl * g)) * Nl ^ (-1 + β) * (Real.exp (lam * i) * P ^ q) := by
    have h23 := mul_le_mul (mul_le_mul_of_nonneg_left h2 hCfT0) h3 (Real.rpow_nonneg hNlpos.le _)
      (mul_nonneg hCfT0 (mul_nonneg (pow_nonneg hB0 _) (mul_nonneg hNlpos.le hg0)))
    calc Cf * lam ^ Cf * Lf ^ i * Mν * Nl ^ (-1 + β) * Nl ^ ((i + q : ℕ) : ℝ)
        = Nl ^ (-1 + β) * (Cf * lam ^ Cf * (Lf ^ i * Mν) * Nl ^ ((i + q : ℕ) : ℝ)) := by ring
      _ ≤ Nl ^ (-1 + β) * (Cf * lam ^ Cf * (B ^ i * (Nl * g)) * (Real.exp (lam * i) * P ^ q)) :=
          mul_le_mul_of_nonneg_left h23 hΘ0
      _ = Cf * lam ^ Cf * (B ^ i * (Nl * g)) * Nl ^ (-1 + β) *
          (Real.exp (lam * i) * P ^ q) := by ring
  have h5 := mul_le_mul h1 h4 (by positivity) (by positivity)
  refine h5.trans ?_
  have hreg : 100 * (2 * Rχ * g) *
      (Cf * lam ^ Cf * (B ^ i * (Nl * g)) * Nl ^ (-1 + β) * (Real.exp (lam * i) * P ^ q)) =
      (200 * Rχ / ((2 : ℝ) ^ Elp) ^ i) *
        (Cf * lam ^ Cf * (Real.exp (lam * (3 / 2)) ^ i * Nl * Nl ^ (-1 + β) *
          Real.exp (lam * i) * g ^ (4 * i + 2))) *
        (K ^ i * Km ^ i * (Λ ^ X) ^ i * P ^ q) := by ring
  rw [hreg]
  have hPi : Real.exp (lam * (3 / 2)) ^ i * Nl * Nl ^ (-1 + β) * Real.exp (lam * i) *
      g ^ (4 * i + 2) ≤
      Real.exp (lam * ((3 * i : ℕ) - 1 / 5 : ℝ)) * Real.exp (lam * (-(1 / 5))) := by
    rw [← Real.exp_nat_mul, hθ, hNl', ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
    calc Real.exp (↑i * (lam * (3 / 2)) + lam + lam * (-1 + β) + lam * ↑i) * g ^ (4 * i + 2)
        ≤ Real.exp (↑i * (lam * (3 / 2)) + lam + lam * (-1 + β) + lam * ↑i) *
            Real.exp (lam * (β / 4 * ((4 * i + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hgpow (Real.exp_pos _).le
      _ ≤ Real.exp (lam * ((3 * i : ℕ) - 1 / 5 : ℝ) + lam * (-(1 / 5))) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 hexp
  have hNMpos : 0 < NM := hNlpos.trans_le hNM
  have hCfPi : Cf * lam ^ Cf * Real.exp (lam * ((3 * i : ℕ) - 1 / 5 : ℝ)) ≤ Jl * (NM ^ 3) ^ i := by
    have h31 : (0 : ℝ) ≤ ((3 * i : ℕ) - 1 / 5 : ℝ) := by grind
    have hN' : Real.exp (lam * ((3 * i : ℕ) - 1 / 5 : ℝ)) ≤ NM ^ (((3 * i : ℕ) - 1 / 5 : ℝ)) := by
      rw [← hNr]; exact Real.rpow_le_rpow hNlpos.le hNM h31
    calc Cf * lam ^ Cf * Real.exp (lam * ((3 * i : ℕ) - 1 / 5 : ℝ))
        ≤ Jl * NM ^ (1 / 5 : ℝ) * NM ^ (((3 * i : ℕ) - 1 / 5 : ℝ)) :=
          mul_le_mul hCfN hN' (Real.exp_pos _).le (mul_nonneg hJl (Real.rpow_nonneg hNMpos.le _))
      _ = Jl * (NM ^ 3) ^ i := by
          have he : (1 / 5 : ℝ) + ((3 * i : ℕ) - 1 / 5 : ℝ) = ((3 * i : ℕ) : ℝ) := by ring
          rw [mul_assoc, ← Real.rpow_add hNMpos, he, Real.rpow_natCast, pow_mul]
  have hconst : 200 * Rχ / ((2 : ℝ) ^ Elp) ^ i ≤ 1 / 12 * (1 / 2) ^ i := by
    rw [div_le_iff₀ hDi0]
    have h12 : (1 / 2 : ℝ) ^ i * (2 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
    have e : 1 / 12 * (1 / 2 : ℝ) ^ i * (2400 * Rχ * (2 : ℝ) ^ i) =
        200 * Rχ * ((1 / 2 : ℝ) ^ i * (2 : ℝ) ^ i) := by
      ring
    rw [h12, mul_one] at e
    calc 200 * Rχ = 1 / 12 * (1 / 2 : ℝ) ^ i * (2400 * Rχ * (2 : ℝ) ^ i) := e.symm
      _ ≤ 1 / 12 * (1 / 2 : ℝ) ^ i * ((2 : ℝ) ^ Elp) ^ i :=
        mul_le_mul_of_nonneg_left hDi (by positivity)
  have hY0 : 0 ≤ K ^ i * Km ^ i * (Λ ^ X) ^ i * P ^ q := by positivity
  calc (200 * Rχ / ((2 : ℝ) ^ Elp) ^ i) *
        (Cf * lam ^ Cf * (Real.exp (lam * (3 / 2)) ^ i * Nl * Nl ^ (-1 + β) *
          Real.exp (lam * i) * g ^ (4 * i + 2))) *
        (K ^ i * Km ^ i * (Λ ^ X) ^ i * P ^ q)
      ≤ (1 / 12 * (1 / 2) ^ i) * (Jl * (NM ^ 3) ^ i * Real.exp (lam * (-(1 / 5)))) *
        (K ^ i * Km ^ i * (Λ ^ X) ^ i * P ^ q) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hconst ?_ (by positivity) (by positivity)) hY0
        calc Cf * lam ^ Cf * (Real.exp (lam * (3 / 2)) ^ i * Nl * Nl ^ (-1 + β) *
            Real.exp (lam * i) * g ^ (4 * i + 2))
            ≤ Cf * lam ^ Cf * (Real.exp (lam * ((3 * i : ℕ) - 1 / 5 : ℝ)) *
              Real.exp (lam * (-(1 / 5)))) :=
              mul_le_mul_of_nonneg_left hPi hCfT0
          _ = Cf * lam ^ Cf * Real.exp (lam * ((3 * i : ℕ) - 1 / 5 : ℝ)) *
              Real.exp (lam * (-(1 / 5))) := by ring
          _ ≤ Jl * (NM ^ 3) ^ i * Real.exp (lam * (-(1 / 5))) :=
            mul_le_mul_of_nonneg_right hCfPi (Real.exp_pos _).le
    _ = Jl * (Nl ^ (-(1 / 5 : ℝ)) / 12 * (P ^ q * (1 / 2 * K * (Km * Λ ^ X * NM ^ 3)) ^ i)) := by
        rw [h15, mul_pow, mul_pow, mul_pow, mul_pow]; ring

/-- The exponent `EregS7` dominates the constants that enter the background time data. -/
theorem timeReg_bgTimeData_aux_A2iii_E (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (n l m : ℕ)
    (hl : 1 ≤ l) (hlm : l ≤ m) :
    1 ≤ RchiAt Pr ∧
    RchiAt Pr + 13 ≤ EregS7 Pr Cg n (T.P l).β - 4 * Cg (T.P l).β ∧
    EregS7 Pr Cg n (T.P l).β - 4 * Cg (T.P l).β ≤ EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β ∧
    (∀ j, j < n + Layer.kmaxβ (T.P m).β + 2 →
      2 * CBAt Pr j ≤ EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β) ∧
    (∑ k ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 3), CHAt Pr k) ≤ EregS7 Pr Cg n (T.P m).β -
      4 * Cg (T.P m).β ∧
    (∀ j, j < n + 3 → 2 * (CxAt Cg (T.P m).β j + CbKinAt Cg (T.P m).β j) ≤
      EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β) := by
  obtain ⟨hβm0, hml, hβl1, -, hsub, hk, -, -⟩ :=
    junkRatio_eventually_aux_beta NStar Cg T hT l m hl hlm
  exact eregS7_layer_bounds Cg n hβm0 hml hβl1 hsub hk
    (junkRatio_eventually_aux_beta NStar Cg T hT m m (hl.trans hlm) le_rfl).2.2.2.1

/-- The sum of the older layers' terms is bounded by the junk ratio times the structured rate. -/
private theorem timeReg_bgTimeData_aux_A2iii_sum (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (n : ℕ)
    (Cbs Rχ X : ℝ) (hCbs : Cbs ≤ 100) (hR1 : 1 ≤ Rχ)
    (hNg : ∀ l, 1 ≤ l → Real.log (T.N l) ^ Cg (T.P l).β ≤ T.N l ^ ((T.P l).β / 4))
    (m : ℕ) (hm : 1 ≤ m)
    (hE : ∀ l, 1 ≤ l → l < m → Rχ + 13 ≤ EregS7 Pr Cg n (T.P l).β - 4 * Cg (T.P l).β ∧
      EregS7 Pr Cg n (T.P l).β - 4 * Cg (T.P l).β ≤ X)
    (K : ℝ) (hK : 1 ≤ K) (Lf : ℕ → ℝ)
    (hLf : ∀ l, 1 ≤ l → l < m → 0 ≤ Lf l ∧
      Lf l ≤ K * (Layer.Kreg n (T.P l).β * Real.log (T.N l) ^
        EregS7 Pr Cg n (T.P l).β * T.N (l - 1) ^ 3))
    (P : ℝ) (hP : T.N (m - 1) ≤ P) (i q : ℕ) (hi : 1 ≤ i)
    (hiq : i + q < n + Layer.kmaxβ (T.P m).β + 2) :
    ∑ l ∈ Finset.Ico 1 m, Cbs * (Real.log (T.N l) ^ Cg (T.P l).β + Rχ) *
        (Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) * Lf l ^ i * max (T.nu l) 1 *
          (T.P l).thetaPark * T.N l ^ ((i + q : ℕ) : ℝ)) ≤
      (∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 2),
          Cf T Cg l j * Real.log (T.N l) ^ Cf T Cg l j) / T.N (m - 1) ^ (1 / 5 : ℝ) *
      (1 / 12 *
        (P ^ q *
          (1 / 2 * K * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ X * T.N (m - 1) ^ 3)) ^
            i)) := by
  obtain ⟨h100, hdbl, hone, hlmono, hsq, hNmono⟩ := junkRatio_eventually_aux_ladder NStar Cg T hT
  have hCfnn : ∀ l j, 0 ≤ Cf T Cg l j := fun l j ↦ by
    unfold Cf; exact (Classical.choose_spec (Layer.nthrRates_spec Pr (T.P l).β (Cg (T.P l).β))).1 j
  have hNMpos : 0 < T.N (m - 1) := by linarith [hone (m - 1)]
  have hNM5 : 0 < T.N (m - 1) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hNMpos _
  have hP0 : 0 ≤ P := hNMpos.le.trans hP
  have hKm0 : 0 ≤ Layer.Kreg n (T.P m).β := by unfold Layer.Kreg; positivity
  have hΛ : 100 ≤ Real.log (T.N m) := by have := hlmono 1 m le_rfl hm; linarith
  set C : ℝ :=
    1 / 12 *
        (P ^ q *
          (1 / 2 * K * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ X * T.N (m - 1) ^ 3)) ^
            i) with hC
  have hC0 : 0 ≤ C := by positivity
  have hterm : ∀ l ∈ Finset.Ico 1 m, Cbs * (Real.log (T.N l) ^ Cg (T.P l).β + Rχ) *
        (Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) * Lf l ^ i * max (T.nu l) 1 *
          (T.P l).thetaPark * T.N l ^ ((i + q : ℕ) : ℝ)) ≤
      (Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) / T.N (m - 1) ^ (1 / 5 : ℝ)) *
        (T.N l ^ (-(1 / 5 : ℝ)) / 12 *
          (P ^ q *
            (1 / 2 * K * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ X * T.N (m - 1) ^ 3)) ^
              i)) := by
    intro l hlI
    obtain ⟨hl, hlm⟩ := Finset.mem_Ico.1 hlI
    obtain ⟨-, hκg, hA1, -, hNp1, -, hg1, hcg⟩ :=
      timeReg_bgTimeData_aux_A2iii_gauge NStar Cg T hT l hl
    obtain ⟨hβm0, hml, hβl1, -, -, -, hKreg, -⟩ :=
      junkRatio_eventually_aux_beta NStar Cg T hT l m hl hlm.le
    obtain ⟨hE1, hE2⟩ := hE l hl hlm
    obtain ⟨hLf0, hLf1⟩ := hLf l hl hlm
    have hNl_eq : (T.P l).N = T.N l := by unfold TowerData.N; rw [ite_eq_right (by omega)]
    have hNlpos : 0 < T.N l := by linarith [hone l]
    have hθ : (T.P l).thetaPark = T.N l ^ (-1 + (T.P l).β) := by
      unfold LayerParams.thetaPark; rw [hNl_eq]
    rw [hθ]
    have hκ0 : 0 < κ := hT.klog.1
    have hlam1 : 1 ≤ Real.log (T.N l) := by have := hlmono 1 l le_rfl hl; linarith
    have hlam : 2 * Real.log (T.N l) ≤ Real.log (T.N m) := by grind
    have hNp : T.N (l - 1) ^ 2 ≤ T.N l := by
      have := hsq (l - 1); rwa [Nat.sub_add_cancel hl] at this
    have hsqg : 1 ≤ Real.sqrt (Real.log (T.N l) ^ Cg (T.P l).β) := by cas
    have hMν : max (T.nu l) 1 ≤ T.N l * Real.sqrt (Real.log (T.N l) ^ Cg (T.P l).β) := by
      refine max_le ?_ ?_
      · unfold TowerData.nu
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hNlpos.le
        calc κ / T.Aflat4 l ≤ κ := div_le_self hκ0.le hA1
          _ ≤ _ := hκg
      · nlinarith [hone l]
    have hKl0 : 0 ≤ Layer.Kreg n (T.P l).β := by unfold Layer.Kreg; positivity
    have hLf1' : Lf l ≤ K * (Layer.Kreg n (T.P l).β *
        Real.log (T.N l) ^ (4 * Cg (T.P l).β + (EregS7 Pr Cg n (T.P l).β - 4 * Cg (T.P l).β)) *
          T.N (l - 1) ^ 3) := by
      grind
    have hJl0 : 0 ≤ Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) /
        T.N (m - 1) ^ (1 / 5 : ℝ) :=
      div_nonneg (mul_nonneg (hCfnn l _) (Real.rpow_nonneg (by linarith) _)) hNM5.le
    have hCfN : Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) ≤
        Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) / T.N (m - 1) ^ (1 / 5 : ℝ) *
          T.N (m - 1) ^ (1 / 5 : ℝ) :=
      le_of_eq (div_mul_cancel₀ _ hNM5.ne').symm
    exact timeReg_bgTimeData_aux_A2iii_term (Real.log (T.N m)) (Real.log (T.N l)) (T.N l)
        (T.N (l - 1)) (T.N (m - 1)) P
      (Real.log (T.N l) ^ Cg (T.P l).β) (Cg (T.P l).β) (T.P l).β
        (EregS7 Pr Cg n (T.P l).β - 4 * Cg (T.P l).β) X Rχ
      (Cf T Cg l (i + q)) (Layer.Kreg n (T.P l).β) (Layer.Kreg n (T.P m).β) K (Lf l)
        (max (T.nu l) 1) Cbs
      (Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) / T.N (m - 1) ^ (1 / 5 : ℝ)) i q
      hΛ hlam1 hlam (Real.exp_log hNlpos).symm (by linarith [hone (l - 1)]) hNp
        (hNmono l (m - 1) (by omega)) hP
      (hβm0.trans_le hml) hβl1 hcg rfl (hNg l hl) hE1 hE2 hR1 (hCfnn l _) hJl0 hCfN hKl0
        (hKreg n) hK hLf0 hLf1'
      (le_trans zero_le_one (le_max_right _ _)) hMν hCbs hi
  refine (Finset.sum_le_sum hterm).trans ?_
  have hstep : ∀ l ∈ Finset.Ico 1 m,
      (Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) / T.N (m - 1) ^ (1 / 5 : ℝ)) *
        (T.N l ^ (-(1 / 5 : ℝ)) / 12 *
          (P ^ q *
            (1 / 2 * K * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ X * T.N (m - 1) ^ 3)) ^ i)) ≤
      ((∑ j ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 2),
        Cf T Cg l j * Real.log (T.N l) ^ Cf T Cg l j) /
        T.N (m - 1) ^ (1 / 5 : ℝ)) * C := by
    intro l hlI
    obtain ⟨hl, _⟩ := Finset.mem_Ico.1 hlI
    have hlog0 : 0 ≤ Real.log (T.N l) := by have := hlmono 1 l le_rfl hl; linarith
    have hN5 : T.N l ^ (-(1 / 5 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hone l) (by norm_num)
    have h1 : T.N l ^ (-(1 / 5 : ℝ)) / 12 *
        (P ^ q *
          (1 / 2 * K * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ X * T.N (m - 1) ^ 3)) ^ i) ≤
          C := by
      nlinarith
    have h2 : Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) ≤
        ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 2),
          Cf T Cg l j * Real.log (T.N l) ^ Cf T Cg l j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hCfnn l j) (Real.rpow_nonneg hlog0 _))
        (Finset.mem_range.2 hiq)
    have hNl0 : 0 < T.N l := by linarith [hone l]
    exact mul_le_mul (div_le_div_of_nonneg_right h2 hNM5.le) h1 (by positivity)
        (div_nonneg (le_trans
      (mul_nonneg (hCfnn l _) (Real.rpow_nonneg hlog0 _)) h2) hNM5.le)
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_div]

/-- The background time bounds in the form `P^q ((1/2) K (1 + JunkRatio) rate)^i`. -/
private theorem timeReg_bgTimeData_aux_A2iii (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (n : ℕ)
    (Ψ Cbs : ℝ) (hΨ : 1 ≤ Ψ) (hCbs100 : Cbs ≤ 100)
    (hNg : ∀ l, 1 ≤ l → Real.log (T.N l) ^ Cg (T.P l).β ≤ T.N l ^ ((T.P l).β / 4)) :
    ∃ K' : ℝ, 1 ≤ K' ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (K : ℝ), 1 ≤ K → ∀ (Lf : ℕ → ℝ),
      (∀ l, 1 ≤ l → l < m → 0 ≤ Lf l ∧
        Lf l ≤ K * (Layer.Kreg n (T.P l).β * Real.log (T.N l) ^
          EregS7 Pr Cg n (T.P l).β * T.N (l - 1) ^ 3)) →
      rate T Cg m ≤ (1 / 2) * max K K' *
          ((1 + JunkRatio Cg T n m) *
            (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
              EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) ∧
      4 * (Real.log (T.N m) ^ Cg (T.P m).β + (Real.log (T.N m) ^ Cg (T.P m).β) ^ 2 +
          Ψ * (1 + ∑ k ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 3), CHAt Pr k)) ≤
        (1 / 2) * max K K' * ((1 + JunkRatio Cg T n m) *
          (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
            EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) ∧
      ∀ (P : ℝ), 1 ≤ P → T.N (m - 1) ≤ P → ∀ i, 1 ≤ i → i ≤ n →
        ∀ q ≤ (T.P m).m0 + 2 + ((T.P m).M + 1) * (2 * (T.P m).M + 2) + 1,
        ∀ r ≤ (T.P m).m0 + 2 + ((T.P m).M + 1) * (2 * (T.P m).M + 2) + 1,
        4 * (Ψ + CBAt Pr (i + r) * Ψ ^ i * Real.log (T.N 1) ^ CBAt Pr (i + r) +
          ∑ l ∈ Finset.Ico 1 m, Cbs * (Real.log (T.N l) ^ Cg (T.P l).β + RchiAt Pr) *
            (Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) * Lf l ^ i * max (T.nu l) 1 *
              (T.P l).thetaPark * T.N l ^ ((i + q : ℕ) : ℝ)))
          ≤ P ^ q * ((1 / 2) * max K K' * ((1 + JunkRatio Cg T n m) *
            (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
              EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3))) ^ i := by
  obtain ⟨h100, _, hone, hlmono, _, _⟩ := junkRatio_eventually_aux_ladder NStar Cg T hT
  have hCfnn : ∀ l j, 0 ≤ Cf T Cg l j := fun l j ↦ by
    unfold Cf; exact (Classical.choose_spec (Layer.nthrRates_spec Pr (T.P l).β (Cg (T.P l).β))).1 j
  have hCB1 : ∀ j, 1 ≤ CBAt Pr j := fun j ↦ by
    unfold CBAt; exact (Classical.choose_spec (base_time_rows Pr)).1 j
  refine ⟨32 * Ψ, by linarith, fun m hm K hK Lf hLf ↦ ?_⟩
  obtain ⟨-, hκg, hA1, hAg, hNp1, -, _, hcg⟩ :=
    timeReg_bgTimeData_aux_A2iii_gauge NStar Cg T hT m hm
  obtain ⟨hR1, -, -, hCB, hCH, -⟩ := timeReg_bgTimeData_aux_A2iii_E NStar Cg T hT n m m hm le_rfl
  obtain ⟨hβm0, -, hβm1, -, -, -, -, hkm⟩ :=
    junkRatio_eventually_aux_beta NStar Cg T hT m m hm le_rfl
  have hΛ100 : 100 ≤ Real.log (T.N m) := by have := hlmono 1 m le_rfl hm; linarith
  have hΛ1 : 1 ≤ Real.log (T.N m) := by linarith
  have hNM1 : 1 ≤ T.N (m - 1) := hone _
  have hCH0 : 0 ≤ ∑ k ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 3), CHAt Pr k :=
    Finset.sum_nonneg fun k _ ↦ by
      unfold CHAt; exact Finset.sum_nonneg fun c _ ↦ ENNReal.toReal_nonneg
  have hE' : 0 ≤ EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β := hCH0.trans hCH
  have hE0 : 0 ≤ EregS7 Pr Cg n (T.P m).β := by linarith
  have hKreg1 : 1 ≤ Layer.Kreg n (T.P m).β := by
    unfold Layer.Kreg
    have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (Layer.kmaxβ (T.P m).β : ℝ) := Nat.cast_nonneg _
    exact one_le_pow₀ (by linarith)
  have hΛE1 : 1 ≤ Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β := Real.one_le_rpow hΛ1 hE0
  have hU1 :
      1 ≤ (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
        EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) := by
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
          EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) :=
        mul_le_mul (mul_le_mul hKreg1 hΛE1 (by norm_num) (by linarith))
            (one_le_pow₀ hNM1) (by norm_num)
          (mul_nonneg (by linarith) (by linarith))
  have hU0 :
      0 ≤ (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
        EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) := by linarith
  have hΨU :
      (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) ≤
      Ψ * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
        EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) := by
    have := mul_le_mul_of_nonneg_right hΨ hU0; linarith only [this]
  have hJ0 : 0 ≤ JunkRatio Cg T n m := by
    unfold JunkRatio
    refine div_nonneg (Finset.sum_nonneg fun l hl ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hCfnn l j) (Real.rpow_nonneg ?_ _)) (Real.rpow_nonneg (by linarith) _)
    have := hlmono 1 l le_rfl (Finset.mem_Ico.1 hl).1; linarith
  have hg0 : 0 ≤ Real.log (T.N m) ^ Cg (T.P m).β := by linarith
  have hgg : Real.log (T.N m) ^ Cg (T.P m).β ≤ (Real.log (T.N m) ^ Cg (T.P m).β) ^ 2 := by nlinarith
  have hg2 : (Real.log (T.N m) ^ Cg (T.P m).β) ^ 2 ≤
      Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hΛ1 (by push_cast; linarith)
  have hΛEU : Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β ≤
      (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) := by
    calc Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β =
          1 * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β * 1 := by ring
      _ ≤ (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
          EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hKreg1 (by linarith))
            (one_le_pow₀ hNM1) (by norm_num)
          (mul_nonneg (by linarith) (by linarith))
  set L : ℝ := 1 / 2 * max K (32 * Ψ) *
      ((1 + JunkRatio Cg T n m) *
        (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
          EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) with hL
  have hmaxK : K ≤ max K (32 * Ψ) := le_max_left _ _
  have hmaxK' : 32 * Ψ ≤ max K (32 * Ψ) := le_max_right _ _
  have hmax0 : 0 ≤ max K (32 * Ψ) := by linarith
  have hJU :
      (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) ≤
      (1 + JunkRatio Cg T n m) *
      (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + JunkRatio Cg T n m by linarith) hU0;
        linarith only [this]
  have hJU0 : 0 ≤ (1 + JunkRatio Cg T n m) *
      (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) := by
    positivity
  have hL1 :
      16 * Ψ * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
        EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) ≤ L := by
    rw [hL]; have := mul_le_mul hmaxK' hJU hU0 hmax0; linarith only [this]
  have hL2 : 16 * Ψ ≤ L := by
    have := mul_le_mul_of_nonneg_left hU1 (show (0 : ℝ) ≤ 16 * Ψ by linarith);
        linarith only [this, hL1]
  have hL3 : 1 ≤ L := by linarith
  have hLK :
      1 / 2 * K * ((1 + JunkRatio Cg T n m) *
        (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) ≤
      L := by
    rw [hL]; exact mul_le_mul_of_nonneg_right (by linarith) hJU0
  refine ⟨?_, ?_, ?_⟩
  · have hsq' : Real.sqrt (κ * T.Aflat4 m) ≤ Real.log (T.N m) ^ Cg (T.P m).β := by
      rw [show Real.log (T.N m) ^ Cg (T.P m).β =
          Real.sqrt ((Real.log (T.N m) ^ Cg (T.P m).β) ^ 2) from (Real.sqrt_sq hg0).symm]
      refine Real.sqrt_le_sqrt ?_
      rw [sq]
      exact mul_le_mul hκg hAg (by linarith) hg0
    unfold rate TowerData.gaugeJ
    linarith only [hsq', hgg, hg2, hΛEU, hΨU, hL1, hU1]
  · obtain ⟨-, hself⟩ := timeReg_bgTimeData_aux_A2iii_selfpow
        (EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β) hE'
    have h1 : ∑ k ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 3), CHAt Pr k ≤
        Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β := by
      refine hCH.trans ((hself (Real.log (T.N m)) hΛ100).trans ?_)
      exact Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith)
    have h2 : Ψ * (1 + ∑ k ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 3), CHAt Pr k) ≤
        Ψ * (2 * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, hΛE1]) (by linarith only [hΨ])
    have h3 : Ψ * (2 * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β) ≤
        2 *
        (Ψ * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
          EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) := by
      have := mul_le_mul_of_nonneg_left hΛEU (show (0 : ℝ) ≤ Ψ by linarith); linarith only [this]
    linarith only [hgg, hg2, hΛEU, h2, h3, hL1, hΨU, hU1, hg0]
  · intro P hP1 hPN i hi hin q hq r hr
    rw [hkm] at hq hr
    have hiq : i + q < n + Layer.kmaxβ (T.P m).β + 2 := by omega
    have hir : i + r < n + Layer.kmaxβ (T.P m).β + 2 := by omega
    have hPq : 1 ≤ P ^ q := one_le_pow₀ hP1
    obtain ⟨i₀, rfl⟩ : ∃ i₀, i = i₀ + 1 := ⟨i - 1, by omega⟩
    have hLi : (16 * Ψ) ^ i₀ * L ≤ L ^ (i₀ + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by linarith) hL2 _) (by linarith)
    have hΨi : 12 * Ψ ^ (i₀ + 1) *
        (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) ≤
        L ^ (i₀ + 1) := by
      refine le_trans ?_ hLi
      have h16 : Ψ ^ i₀ ≤ (16 * Ψ) ^ i₀ := pow_le_pow_left₀ (by linarith) (by linarith) _
      have hΨ0 : 0 ≤ Ψ ^ i₀ := by positivity
      calc 12 * Ψ ^ (i₀ + 1) * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
            EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) =
            (3 / 4) * Ψ ^ i₀ * (16 * Ψ *
              (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
                EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) := by rw [pow_succ]; ring
        _ ≤ 1 * (16 * Ψ) ^ i₀ * L := mul_le_mul (mul_le_mul (by norm_num) h16 hΨ0 (by norm_num)) hL1
            (by positivity) (by positivity)
        _ = (16 * Ψ) ^ i₀ * L := by ring
    have hT1 : 4 * Ψ ≤ 1 / 3 * (P ^ q * L ^ (i₀ + 1)) := by
      have h1 : L ≤ L ^ (i₀ + 1) := le_self_pow₀ hL3 (by omega)
      have h2 := mul_le_mul hPq h1 (by linarith) (by linarith)
      linarith only [h2, hL2, hΨ]
    have hT2 : 4 * (CBAt Pr (i₀ + 1 + r) * Ψ ^ (i₀ + 1) * Real.log (T.N 1) ^ CBAt Pr (i₀ + 1 + r)) ≤
        1 / 3 * (P ^ q * L ^ (i₀ + 1)) := by
      have hc1 : 1 ≤ CBAt Pr (i₀ + 1 + r) := hCB1 _
      have hc0 : 0 ≤ CBAt Pr (i₀ + 1 + r) := by linarith
      have hln1 : Real.log (T.N 1) ≤ Real.log (T.N m) := hlmono 1 m le_rfl hm
      have h2c : 2 * CBAt Pr (i₀ + 1 + r) ≤ EregS7 Pr Cg n (T.P m).β - 4 * Cg (T.P m).β := hCB _ hir
      obtain ⟨-, hselfc⟩ := timeReg_bgTimeData_aux_A2iii_selfpow (CBAt Pr (i₀ + 1 + r)) hc0
      have hcc : CBAt Pr (i₀ + 1 + r) * Real.log (T.N 1) ^ CBAt Pr (i₀ + 1 + r) ≤
          Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β := by
        calc CBAt Pr (i₀ + 1 + r) * Real.log (T.N 1) ^ CBAt Pr (i₀ + 1 + r)
            ≤ Real.log (T.N m) ^ CBAt Pr (i₀ + 1 + r) * Real.log (T.N m) ^ CBAt Pr (i₀ + 1 + r) :=
              mul_le_mul (hselfc (Real.log (T.N m)) hΛ100)
                (Real.rpow_le_rpow (by linarith) hln1 hc0) (Real.rpow_nonneg (by linarith) _)
                (Real.rpow_nonneg (by linarith) _)
          _ = Real.log (T.N m) ^ (2 * CBAt Pr (i₀ + 1 + r)) := by
            rw [← Real.rpow_add (by linarith)]; ring_nf
          _ ≤ Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β :=
            Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith)
      have hΨ0 : 0 ≤ Ψ ^ (i₀ + 1) := by positivity
      have h4 : 4 * (CBAt Pr (i₀ + 1 + r) * Ψ ^ (i₀ + 1) * Real.log (T.N 1) ^
          CBAt Pr (i₀ + 1 + r)) ≤ 4 * Ψ ^ (i₀ + 1) *
          (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
            EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) := by
        have := mul_le_mul_of_nonneg_left (hcc.trans hΛEU) hΨ0
        linarith only [this]
      have h5 : 4 * Ψ ^ (i₀ + 1) *
          (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) ≤
          1 / 3 * (1 * L ^ (i₀ + 1)) := by linarith only [hΨi]
      have h6 : 1 * L ^ (i₀ + 1) ≤ P ^ q * L ^ (i₀ + 1) :=
        mul_le_mul_of_nonneg_right hPq (by positivity)
      linarith only [h4, h5, h6]
    have hE : ∀ l, 1 ≤ l → l < m → RchiAt Pr + 13 ≤ EregS7 Pr Cg n (T.P l).β - 4 * Cg (T.P l).β ∧
        EregS7 Pr Cg n (T.P l).β - 4 * Cg (T.P l).β ≤ EregS7 Pr Cg n (T.P m).β := by
      intro l hl hlm
      obtain ⟨-, h13, hmono', -, -, -⟩ :=
        timeReg_bgTimeData_aux_A2iii_E NStar Cg T hT n l m hl hlm.le
      exact ⟨h13, by linarith⟩
    have hsum := timeReg_bgTimeData_aux_A2iii_sum NStar Cg T hT n Cbs (RchiAt Pr)
        (EregS7 Pr Cg n (T.P m).β) hCbs100 hR1 hNg m hm hE
      K hK Lf hLf P hPN (i₀ + 1) q hi hiq
    have hJeq : (∑ l ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 2),
        Cf T Cg l j * Real.log (T.N l) ^ Cf T Cg l j) / T.N (m - 1) ^ (1 / 5 :
          ℝ) = JunkRatio Cg T n m := rfl
    rw [hJeq] at hsum
    have hKU0 : 0 ≤ 1 / 2 * K *
        (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
          EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3) := by
      positivity
    have hLi2 :
        (1 / 2 * K * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
          EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) ^ (i₀ + 1) * (1 + JunkRatio Cg T n m) ≤
        L ^ (i₀ + 1) := by
      have h1J : 1 ≤ 1 + JunkRatio Cg T n m := by linarith
      calc (1 / 2 * K * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
            EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) ^ (i₀ + 1) * (1 + JunkRatio Cg T n m) ≤
            (1 / 2 * K * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
              EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) ^ (i₀ + 1) *
            (1 + JunkRatio Cg T n m) ^ (i₀ + 1) :=
            mul_le_mul_of_nonneg_left (le_self_pow₀ h1J (by omega)) (pow_nonneg hKU0 _)
        _ = (1 / 2 * K * ((1 + JunkRatio Cg T n m) *
            (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
              EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3))) ^ (i₀ + 1) := by rw [← mul_pow]; ring
        _ ≤ L ^ (i₀ + 1) := pow_le_pow_left₀ (by positivity) hLK _
    have hT3 : 4 * ∑ l ∈ Finset.Ico 1 m, Cbs * (Real.log (T.N l) ^ Cg (T.P l).β + RchiAt Pr) *
          (Cf T Cg l (i₀ + 1 + q) * Real.log (T.N l) ^ Cf T Cg l (i₀ + 1 + q) * Lf l ^ (i₀ + 1) *
            max (T.nu l) 1 *
            (T.P l).thetaPark * T.N l ^ ((i₀ + 1 + q : ℕ) : ℝ)) ≤
              1 / 3 * (P ^ q * L ^ (i₀ + 1)) := by
      refine (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans ?_
      have hPq0 : 0 ≤ P ^ q := by positivity
      have hA :
          (1 / 2 * K * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
            EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) ^ (i₀ + 1) * JunkRatio Cg T n m ≤
          (1 / 2 * K * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
            EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) ^ (i₀ + 1) * (1 + JunkRatio Cg T n m) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hKU0 _)
      have hB := mul_le_mul_of_nonneg_left (hA.trans hLi2) hPq0
      calc 4 * (JunkRatio Cg T n m *
          (1 / 12 *
            (P ^ q *
              (1 / 2 * K * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
                EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) ^ (i₀ + 1))))
          = 1 / 3 *
            (P ^ q *
              ((1 / 2 * K * (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
                EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) ^ (i₀ + 1) * JunkRatio Cg T n m)) := by
            ring
        _ ≤ 1 / 3 * (P ^ q * L ^ (i₀ + 1)) := by linarith only [hB]
    linarith only [hT1, hT2, hT3]

/-- The background of every layer has the time data `Layer.BgTimeData` of chapter 07 at order `n`,
with a rate bounded by the structured gauge. -/
theorem timeReg_bgTimeData (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n : ℕ) (Ψ : ℝ) (hΨ1 : 1 ≤ Ψ)
    (hctrl : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.Tstar, |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ Ψ) :
    ∃ K' : ℝ, ∀ (m : ℕ), 1 ≤ m → ∀ (K : ℝ), 1 ≤ K →
      (∀ l, 1 ≤ l → l < m → ∃ L Ls : ℝ, rate T Cg l ≤ L ∧
        L ≤ K * (Layer.Kreg n (T.P l).β * Real.log (T.N l) ^
          EregS7 Pr Cg n (T.P l).β * T.N (l - 1) ^ 3) ∧ LayerTimeRows Cg T n l L Ls) →
      ∃ L : ℝ, rate T Cg m ≤ L ∧
        L ≤ (1 / 2) * max K K' * ((1 + JunkRatio Cg T n m) *
          (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^
            EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)) ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.I k₁,
          ∀ (R : RecipeKin κ (T.P m).M (T.bg m t')) (K₄ : S4Const), T.IsKinOn m t' R →
          S4Hyp R (T.P m) K₄ →
            GaugeHyp κ (T.P m) (T.bg m t') K₄ (T.N (m - 1)) (Cg (T.P m).β) →
            Layer.S4GlobalHyp (T.bg m t') (T.P m) K₄ →
            T.N (m - 1) ≤ K₄.P → Layer.BgTimeData κ (T.P m) (T.bg m t') K₄ n L := by
  classical
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have htlt := bg_coeff_smooth_aux_tlt NStar Cg T hT
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  have ht00 : T.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have hN1 : ∀ l, 1 ≤ l → 1 ≤ T.N l ∧ Real.log (T.N l) ^ Cg (T.P l).β ≤
      T.N l ^ ((T.P l).β / 4) := by
    intro l hl
    have hI : T.t l ∈ T.I l := ⟨le_rfl, hmono (Nat.le_succ _)⟩
    obtain ⟨-, -, ⟨R, -, -, K, -, hG, -⟩, -⟩ := hT.older l hl (T.t l) hI l hl le_rfl
    have he : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have hNeq : T.N l = (T.P l).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
    have hNl : 1 ≤ T.N l := by rw [hNeq]; exact he.trans hG.N_ge
    exact ⟨hNl, (nthrReg_spec Pr Cg (T.P l).β (T.N l) (T.P l).β_pos
      ((hNreg _ (T.P l).β_pos).trans (hT.thresholds l hl))).2⟩
  obtain ⟨Cbs, _, hCbs100, hBS⟩ := timeReg_bgTimeData_aux_A2i
  obtain ⟨hRχ1, hχ⟩ := timeReg_bgTimeData_aux_rchi Pr
  have hCbs1 : 1 ≤ max Cbs 1 := le_max_right _ _
  obtain ⟨K', _, hA3⟩ := timeReg_bgTimeData_aux_A2iii NStar Cg T hT n Ψ (max Cbs 1) hΨ1
    (max_le hCbs100 (by norm_num)) (fun l hl ↦ (hN1 l hl).2)
  obtain ⟨hCB1, hCBrows⟩ := Classical.choose_spec (base_time_rows Pr)
  have hbaseX := hCBrows NStar Cg T hT n Ψ hΨ1 (fun j' hj' t ht ↦ hctrl j' (by omega) t ht)
  refine ⟨K', fun m hm K hK holder ↦ ?_⟩
  have hch : ∀ l, ∃ L : ℝ, (1 ≤ l → l < m → rate T Cg l ≤ L ∧
      L ≤ K * (Layer.Kreg n (T.P l).β * Real.log (T.N l) ^
        EregS7 Pr Cg n (T.P l).β * T.N (l - 1) ^ 3) ∧
      ∃ Ls, LayerTimeRows Cg T n l L Ls) := by
    intro l
    by_cases h : 1 ≤ l ∧ l < m
    · obtain ⟨L, Ls, h1, h2, h3⟩ := holder l h.1 h.2
      exact ⟨L, fun _ _ ↦ ⟨h1, h2, Ls, h3⟩⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose Lf hLf using hch
  have hrate0 : ∀ l, 1 ≤ l → 0 ≤ rate T Cg l := fun l hl ↦ by
    unfold rate TowerData.gaugeJ
    exact add_nonneg (Real.rpow_nonneg (Real.log_nonneg (hN1 l hl).1) _) (Real.sqrt_nonneg _)
  have hLf0 : ∀ l, 1 ≤ l → l < m → 0 ≤ Lf l := fun l hl hlm ↦ (hrate0 l hl).trans (hLf l hl hlm).1
  obtain ⟨hrate, hgauge, hsum⟩ :=
    hA3 m hm K hK Lf (fun l hl hlm ↦ ⟨hLf0 l hl hlm, (hLf l hl hlm).2.1⟩)
  set U := (1 + JunkRatio Cg T n m) *
      (Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β * T.N (m - 1) ^ 3)
  refine ⟨(1 / 2) * max K K' * U, hrate, le_rfl, fun k₁ hk₁ t' ht' R K₄ _ hS4 hG hGl hKP ↦ ?_⟩
  set L := (1 / 2) * max K K' * U
  set g := Real.log (T.N m) ^ Cg (T.P m).β with hg
  have hg0 : 0 ≤ g := Real.rpow_nonneg (Real.log_nonneg (hN1 m hm).1) _
  have hCH0 : ∀ k, 0 ≤ CHAt Pr k := fun k ↦ Finset.sum_nonneg fun c _ ↦ ENNReal.toReal_nonneg
  have hCHs0 : 0 ≤ ∑ k ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 3), CHAt Pr k :=
    Finset.sum_nonneg fun k _ ↦ hCH0 k
  have hΨ0 : 0 ≤ Ψ := zero_le_one.trans hΨ1
  have hΨS0 : 0 ≤ Ψ * (1 + ∑ k ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 3), CHAt Pr k) :=
    mul_nonneg hΨ0 (by linarith)
  have hgsq : 0 ≤ g ^ 2 := sq_nonneg g
  have hgL : g ≤ L := by linarith
  have hΨ1S : Ψ ≤ Ψ * (1 + ∑ k ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 3), CHAt Pr k) :=
    le_mul_of_one_le_right hΨ0 (by linarith)
  have hΨCH : ∀ k, k < n + Layer.kmaxβ (T.P m).β + 3 → 4 * (Ψ * CHAt Pr k) ≤ L := by
    intro k hk
    have h1 : CHAt Pr k ≤ ∑ k ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 3), CHAt Pr k :=
      Finset.single_le_sum (fun k _ ↦ hCH0 k) (Finset.mem_range.2 hk)
    have h2 : Ψ * CHAt Pr k ≤
        Ψ * (1 + ∑ k ∈ Finset.range (n + Layer.kmaxβ (T.P m).β + 3), CHAt Pr k) :=
      mul_le_mul_of_nonneg_left (by linarith) hΨ0
    linarith
  have hgdef : (T.P m).gauge (Cg (T.P m).β) = g := by
    have hNm : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
    simp only [hg, LayerParams.gauge, hNm]
  have hPg : K₄.P ≤ g := hG.P.trans hgdef.le
  have hPL : K₄.P ≤ L := hPg.trans hgL
  have hP1 : 1 ≤ K₄.P := K₄.P_one
  have hP0 : 0 ≤ K₄.P := zero_le_one.trans hP1
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hsm := bg_coeff_smooth NStar Cg hNuni T hT m k₁ hk₁ t' ht'
  have hT2 : t' < T.t (k₁ + 2) := lt_of_le_of_lt ht'.2 (htlt (k₁ + 1))
  have hsub : Icc (T.tIn m) t' ⊆ Ico 0 T.Tstar := fun s hs ↦
    ⟨le_trans
      (by rw [show T.tIn m = T.t (m - 1) from rfl, ← ht00]; exact hmono (Nat.zero_le _)) hs.1,
      lt_of_le_of_lt (hs.2.trans ht'.2)
        (lt_of_lt_of_le (htlt (k₁ + 1)) (le_ciSup (f := T.t) hbdd (k₁ + 2)))⟩
  have hsub2 : ∀ s ∈ Icc (T.tIn m) t', s ∈ Ico 0 (T.t (k₁ + 2)) :=
    fun s hs ↦ ⟨(hsub hs).1, lt_of_le_of_lt hs.2 hT2⟩
  have htIn : ∀ l, 1 ≤ l → l < m → ∀ t ∈ Icc (T.tIn m) t', T.tIn l < t := by
    intro l hl hlm t ht
    have h1 : T.t (l - 1) < T.t (m - 1) := by
      have := htlt (l - 1)
      have h2 : T.t (l - 1 + 1) ≤ T.t (m - 1) := hmono (by omega)
      linarith
    exact lt_of_lt_of_le h1 ht.1
  have hkmax : (T.P m).m0 + 2 + ((T.P m).M + 1) * (2 * (T.P m).M + 2) = Layer.kmaxβ (T.P m).β := rfl
  have hCf0 : ∀ l j, 0 ≤ Cf T Cg l j := fun l j ↦
    (Classical.choose_spec (Layer.nthrRates_spec Pr (T.P l).β (Cg (T.P l).β))).1 j
  have hCB0 : ∀ q, 0 ≤ CBAt Pr q := fun q ↦ zero_le_one.trans (hCB1 q)
  set ρ : ℕ → ℝ := fun l ↦ Real.log (T.N l) ^ Cg (T.P l).β + RchiAt Pr with hρ
  have hρ1 : ∀ l, 1 ≤ l → 1 ≤ ρ l := fun l hl ↦ by
    have := Real.rpow_nonneg (Real.log_nonneg (hN1 l hl).1) (Cg (T.P l).β); simp only [hρ]; linarith
  have hνΘ0 : ∀ l, 1 ≤ l → 0 ≤ T.nu l ∧ 0 ≤ (T.P l).thetaPark ∧ ∀ e : ℝ, 0 ≤ T.N l ^ e := fun l hl ↦
    ⟨by unfold TowerData.nu; exact mul_nonneg (zero_le_one.trans (hN1 l hl).1) (Real.sqrt_nonneg _),
     by
      have hNeq : T.N l = (T.P l).N := by unfold TowerData.N; rw [ite_eq_right (by omega)]
      unfold LayerParams.thetaPark; exact Real.rpow_nonneg
          (by rw [← hNeq]; exact zero_le_one.trans (hN1 l hl).1) _,
     fun e ↦ Real.rpow_nonneg (zero_le_one.trans (hN1 l hl).1) _⟩
  set BΩ : ℕ → ℕ → ℕ → ℝ :=
    fun l i q ↦ Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) * Lf l ^ i *
    T.nu l * (T.P l).thetaPark * T.N l ^ ((i + q : ℕ) : ℝ) with hBΩ
  set BΘ : ℕ → ℕ → ℕ → ℝ :=
    fun l i q ↦ Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) * Lf l ^ i *
    (T.P l).thetaPark * T.N l ^ ((i + q : ℕ) : ℝ) with hBΘ
  set BA : ℕ → ℕ → ℕ → ℝ :=
    fun l i q ↦ max Cbs 1 * ρ l * (Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) *
    Lf l ^ i * max (T.nu l) 1 * (T.P l).thetaPark * T.N l ^ ((i + q : ℕ) : ℝ)) with hBA
  set BB : ℕ → ℕ → ℝ := fun i q ↦
      CBAt Pr (i + q) * Ψ ^ i * Real.log (T.N 1) ^ CBAt Pr (i + q) with hBB
  have hBΩ0 : ∀ l i q, 1 ≤ l → l < m → 0 ≤ BΩ l i q := fun l i q hl hlm ↦ by
    obtain ⟨hν, hΘ, hNe⟩ := hνΘ0 l hl
    simp only [hBΩ]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCf0 l _)
      (Real.rpow_nonneg (Real.log_nonneg (hN1 l hl).1) _)) (pow_nonneg (hLf0 l hl hlm) _))
        hν) hΘ) (hNe _)
  have hBΘ0 : ∀ l i q, 1 ≤ l → l < m → 0 ≤ BΘ l i q := fun l i q hl hlm ↦ by
    obtain ⟨_, hΘ, hNe⟩ := hνΘ0 l hl
    simp only [hBΘ]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCf0 l _)
      (Real.rpow_nonneg (Real.log_nonneg (hN1 l hl).1) _)) (pow_nonneg (hLf0 l hl hlm)
        _)) hΘ) (hNe _)
  have hBB0 : ∀ i q, 0 ≤ BB i q := fun i q ↦ by
    simp only [hBB]
    exact mul_nonneg (mul_nonneg (hCB0 _) (pow_nonneg hΨ0 _))
      (Real.rpow_nonneg (Real.log_nonneg (hN1 1 le_rfl).1) _)
  have hΩA : ∀ l i q, 1 ≤ l → l < m → max Cbs 1 * ρ l * BΩ l i q ≤ BA l i q := fun l i q hl hlm ↦ by
    obtain ⟨_, hΘ, hNe⟩ := hνΘ0 l hl
    simp only [hBΩ, hBA]
    have hc : 0 ≤ max Cbs 1 * ρ l :=
      mul_nonneg (zero_le_one.trans hCbs1) (zero_le_one.trans (hρ1 l hl))
    have h1 : T.nu l ≤ max (T.nu l) 1 := le_max_left _ _
    have h2 : 0 ≤ Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) * Lf l ^ i :=
      mul_nonneg (mul_nonneg (hCf0 l _) (Real.rpow_nonneg (Real.log_nonneg (hN1 l hl).1) _))
        (pow_nonneg (hLf0 l hl hlm) _)
    calc max Cbs 1 * ρ l * (Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) *
        Lf l ^ i * T.nu l *
          (T.P l).thetaPark * T.N l ^ ((i + q : ℕ) : ℝ))
        = max Cbs 1 * ρ l * ((Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) * Lf l ^ i) *
          T.nu l *
          ((T.P l).thetaPark * T.N l ^ ((i + q : ℕ) : ℝ))) := by ring
      _ ≤ max Cbs 1 * ρ l * ((Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) * Lf l ^ i) *
          max (T.nu l) 1 *
          ((T.P l).thetaPark * T.N l ^ ((i + q : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) (mul_nonneg hΘ (hNe _))
      _ = _ := by ring
  have hΘA : ∀ l i q, 1 ≤ l → l < m → BΘ l i q ≤ BA l i q := fun l i q hl hlm ↦ by
    simp only [hBΘ, hBA]
    have hc : 1 ≤ max Cbs 1 * ρ l * max (T.nu l) 1 := by
      have := mul_le_mul hCbs1 (hρ1 l hl) zero_le_one (zero_le_one.trans hCbs1)
      have h2 : 1 ≤ max (T.nu l) 1 := le_max_right _ _
      nlinarith
    have h2 : 0 ≤ Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) * Lf l ^ i *
        (T.P l).thetaPark * T.N l ^ ((i + q : ℕ) : ℝ) := hBΘ0 l i q hl hlm
    calc Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) * Lf l ^ i * (T.P l).thetaPark *
          T.N l ^ ((i + q : ℕ) : ℝ)
        = 1 * (Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) * Lf l ^ i *
          (T.P l).thetaPark *
            T.N l ^ ((i + q : ℕ) : ℝ)) := by ring
      _ ≤ (max Cbs 1 * ρ l * max (T.nu l) 1) *
          (Cf T Cg l (i + q) * Real.log (T.N l) ^ Cf T Cg l (i + q) * Lf l ^ i *
            (T.P l).thetaPark * T.N l ^ ((i + q : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hc h2
      _ = _ := by ring
  have hrowΩ : ∀ l, 1 ≤ l → l < m → ∀ i ≤ n, ∀ q, ∀ t ∈ Icc (T.tIn m) t',
      Analysis.cnorm q (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.omL l τ y else 0) t) ≤
        ENNReal.ofReal (BΩ l i q) := by
    intro l hl hlm i hi q t ht
    obtain ⟨Ls, hrows⟩ := (hLf l hl hlm).2.2
    have h := hrows.fieldOm i hi q t (hsub ht) (htIn l hl hlm t ht)
    simp only [hBΩ]; exact h
  have hrowΘ : ∀ l, 1 ≤ l → l < m → ∀ i ≤ n, ∀ q, ∀ t ∈ Icc (T.tIn m) t',
      Analysis.cnorm q (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) t) ≤
        ENNReal.ofReal (BΘ l i q) := by
    intro l hl hlm i hi q t ht
    obtain ⟨Ls, hrows⟩ := (hLf l hl hlm).2.2
    have h := hrows.fieldTh i hi q t (hsub ht) (htIn l hl hlm t ht)
    simp only [hBΘ]; exact h
  have hrowU : ∀ l, 1 ≤ l → l < m → ∀ i ≤ n, ∀ k, ∀ t ∈ Icc (T.tIn m) t', ∀ c : Fin 2,
      Analysis.cnorm k (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) t) ≤
        ENNReal.ofReal (BA l i (k + 1)) := by
    intro l hl hlm i hi k t ht c
    obtain ⟨hsmω, hsuppω, hdtj⟩ :=
      timeReg_bgTimeData_aux_A2ii_supp (RchiAt Pr) (zero_le_one.trans hRχ1) hχ NStar Cg
      hNuni T hT m k₁ hk₁ l hl hlm
    rw [hdtj i t (hsub2 t ht) c]
    have h := hBS _ (T.t (k₁ + 2)) (ρ l) (hρ1 l hl) hsmω hsuppω i k t (hsub2 t ht) (BΩ l i (k + 1))
      (hBΩ0 l i (k + 1) hl hlm) (hrowΩ l hl hlm i hi (k + 1) t ht) c
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have : Cbs * ρ l * BΩ l i (k + 1) ≤ max Cbs 1 * ρ l * BΩ l i (k + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (hρ1 l hl)))
        (hBΩ0 l i (k + 1) hl hlm)
    exact this.trans (hΩA l i (k + 1) hl hlm)
  set SU : ℕ → ℕ → ℝ := fun i q ↦ BB i (q - 1) + ∑ l ∈ Finset.Ico 1 m, BA l i q
  set STh : ℕ → ℕ → ℝ := fun i q ↦ BB i q + ∑ l ∈ Finset.Ico 1 m, BA l i q
  have hsumA : ∀ i, 1 ≤ i → i ≤ n → ∀ q ≤ Layer.kmaxβ (T.P m).β + 1,
      ∀ r ≤ Layer.kmaxβ (T.P m).β + 1,
      4 * (Ψ + BB i r + ∑ l ∈ Finset.Ico 1 m, BA l i q) ≤ K₄.P ^ q * L ^ i := by
    intro i hi1 hin q hq r hr
    have h := hsum K₄.P hP1 hKP i hi1 hin q (by rw [hkmax]; exact hq) r (by rw [hkmax]; exact hr)
    simp only [hBB, hBA, hρ] at h ⊢
    exact h
  have hbaseU : ∀ i ≤ n, ∀ k, ∀ t ∈ Icc (T.tIn m) t', ∀ c : Fin 2,
      Analysis.cnorm k (Designed.dtj i (fun τ y ↦ if T.tIn 0 ≤ τ then T.uL 0 τ y c else 0) t) ≤
        ENNReal.ofReal (BB i k) :=
    fun i hi k t ht c ↦ by simp only [hBB]; exact (hbaseX i hi k t (hsub ht)).2.2 c
  have hbaseT : ∀ i ≤ n, ∀ k, ∀ t ∈ Icc (T.tIn m) t',
      Analysis.cnorm k (Designed.dtj i (fun τ y ↦ if T.tIn 0 ≤ τ then T.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (BB i k) :=
    fun i hi k t ht ↦ by simp only [hBB]; exact (hbaseX i hi k t (hsub ht)).1
  have hsplitSum : ∀ (F : ℕ → ℝ), ∑ l ∈ Finset.range m, F l = F 0 + ∑ l ∈ Finset.Ico 1 m,
      F l := fun F ↦ by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  have hPpow : ∀ q : ℕ, 1 ≤ K₄.P ^ q := fun q ↦ one_le_pow₀ hP1
  have hLpow : ∀ i : ℕ, 1 ≤ i → L ≤ L ^ i := fun i hi ↦ by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ i := pow_le_pow_right₀ hL1 hi
  have hψt : ∀ i ≤ n, ∀ t ∈ Icc (T.tIn m) t', |iteratedDerivWithin (i + 1) T.ψ (Ici 0) t| ≤ Ψ :=
    fun i hi t ht ↦ hctrl (i + 1) (by omega) t (hsub ht)
  have hkmax2 : 1 ≤ Layer.kmaxβ (T.P m).β := by unfold Layer.kmaxβ; omega
  have hUG : ∀ i ≤ n, 1 ≤ i → ∀ t ∈ Icc (T.tIn m) t', ∀ (c : Fin 2), ∀ k ≤ Layer.kmaxβ (T.P m).β,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.bg m t').U s x c)
        (Icc (T.tIn m) t') t) ≤
        ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ i) ∧
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.bg m t').Th s x)
        (Icc (T.tIn m) t') t) ≤
        ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ i) := by
    intro i hi hi1 t ht c k hk
    set BU : ℕ → ℝ := fun l ↦ if l = 0 then BB i k else BA l i (k + 1) with hBU
    set BT : ℕ → ℝ := fun l ↦ if l = 0 then BB i k else BA l i k with hBT
    have hBA0 : ∀ l q, 1 ≤ l → l < m → 0 ≤ BA l i q :=
      fun l q hl hlm ↦ (hBΘ0 l i q hl hlm).trans (hΘA l i q hl hlm)
    have hB : ∀ l, l < m → 0 ≤ BU l ∧ 0 ≤ BT l := by
      intro l hlm
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp only [hBU, hBT, ite_eq_left rfl]; exact ⟨hBB0 i k, hBB0 i k⟩
      · simp only [hBU, hBT, ite_eq_right (by omega : l ≠ 0)];
            exact ⟨hBA0 l _ hl hlm, hBA0 l _ hl hlm⟩
    have hU : ∀ l, l < m → ∀ c : Fin 2,
        Analysis.cnorm k (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) t) ≤
          ENNReal.ofReal (BU l) := by
      intro l hlm c
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp only [hBU, ite_eq_left rfl]; exact hbaseU i hi k t ht c
      · simp only [hBU, ite_eq_right (by omega : l ≠ 0)]; exact hrowU l hl hlm i hi k t ht c
    have hTh : ∀ l, l < m →
        Analysis.cnorm k (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) t) ≤
          ENNReal.ofReal (BT l) := by
      intro l hlm
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp only [hBT, ite_eq_left rfl]; exact hbaseT i hi k t ht
      · simp only [hBT, ite_eq_right (by omega : l ≠ 0)]
        exact (hrowΘ l hl hlm i hi k t ht).trans (ENNReal.ofReal_le_ofReal (hΘA l i k hl hlm))
    obtain ⟨hsU, hsT⟩ := timeReg_bgTimeData_aux_A2ii_split NStar Cg hNuni T hT m k₁ hm hk₁ t' ht' i
        k t ht BU BT hB hU hTh
    have hsumU : ∑ l ∈ Finset.range m, BU l = BB i k + ∑ l ∈ Finset.Ico 1 m, BA l i (k + 1) := by
      rw [hsplitSum]; simp only [hBU, ite_eq_left rfl]
      congr 1; exact Finset.sum_congr rfl fun l hl ↦ by
        rw [ite_eq_right (by have := (Finset.mem_Ico.1 hl).1; omega)]
    have hsumT : ∑ l ∈ Finset.range m, BT l = BB i k + ∑ l ∈ Finset.Ico 1 m, BA l i k := by
      rw [hsplitSum]; simp only [hBT, ite_eq_left rfl]
      congr 1; exact Finset.sum_congr rfl fun l hl ↦ by
        rw [ite_eq_right (by have := (Finset.mem_Ico.1 hl).1; omega)]
    have hAU := hsumA i hi1 hi (k + 1) (by omega) k (by omega)
    have hAT := hsumA i hi1 hi k (by omega) k (by omega)
    have hψ := hψt i hi t ht
    have hCHk := hΨCH k (by omega)
    have hLi := hLpow i hi1
    have hPk : 1 ≤ K₄.P ^ (k + 1) := hPpow _
    have hPk' : K₄.P ^ k ≤ K₄.P ^ (k + 1) := pow_le_pow_right₀ hP1 (Nat.le_succ k)
    have hLi0 : 0 ≤ L ^ i := pow_nonneg hL0 i
    have hX0 : 0 ≤ BB i k + ∑ l ∈ Finset.Ico 1 m, BA l i (k + 1) :=
      add_nonneg (hBB0 i k) (Finset.sum_nonneg fun l hl ↦
        hBA0 l _ (Finset.mem_Ico.1 hl).1 (Finset.mem_Ico.1 hl).2)
    refine ⟨(hsU c).trans (ENNReal.ofReal_le_ofReal ?_), hsT.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · rw [hsumU]
      have h1 : |iteratedDerivWithin (i + 1) T.ψ (Ici 0) t| * CHAt Pr k ≤ Ψ * CHAt Pr k :=
        mul_le_mul_of_nonneg_right hψ (hCH0 k)
      have h2 : L ≤ K₄.P ^ (k + 1) * L ^ i :=
        hLi.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPk hLi0)
      linarith
    · rw [hsumT]
      have h2 : K₄.P ^ k * L ^ i ≤ K₄.P ^ (k + 1) * L ^ i := mul_le_mul_of_nonneg_right hPk' hLi0
      linarith
  have hkmaxeq : (T.P m).m0 + 2 + ((T.P m).M + 1) * (2 * (T.P m).M + 2) =
      Layer.kmaxβ (T.P m).β := rfl
  have hUball : ∀ i ≤ n, ∀ t ∈ Icc (T.tIn m) t', ∀ (c : Fin 2),
      ∀ k ≤ (T.P m).m0 + 2 + ((T.P m).M + 1) * (2 * (T.P m).M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k
        (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.bg m t').U s x c) (Icc (T.tIn m) t') t) ≤
          ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ i) := by
    intro i hi t ht c k hk
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have e : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ (T.bg m t').U s x c) (Icc (T.tIn m) t') t) =
          fun x ↦ (T.bg m t').U t x c := by funext x; rw [iteratedDerivWithin_zero]
      rw [e, pow_zero, mul_one]; exact hS4.taylorU t ht c k hk
    · exact (Analysis.cnormOn_le_cnorm _ _ _).trans
          (hUG i hi hipos t ht c k (by rw [← hkmaxeq]; exact hk)).1
  have hTball : ∀ i ≤ n, ∀ t ∈ Icc (T.tIn m) t',
      ∀ k ≤ (T.P m).m0 + 2 + ((T.P m).M + 1) * (2 * (T.P m).M + 2),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k
        (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.bg m t').Th s x) (Icc (T.tIn m) t') t) ≤
          ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ i) := by
    intro i hi t ht k hk
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have e : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ (T.bg m t').Th s x) (Icc (T.tIn m) t') t) =
          (T.bg m t').Th t := by funext x; rw [iteratedDerivWithin_zero]
      rw [e, pow_zero, mul_one]; exact hS4.taylorTh t ht k hk
    · exact (Analysis.cnormOn_le_cnorm _ _ _).trans
          (hUG i hi hipos t ht 0 k (by rw [← hkmaxeq]; exact hk)).2
  have hUglob : ∀ i ≤ n, ∀ t ∈ Icc (T.tIn m) t', ∀ (c : Fin 2),
      ∀ k ≤ (T.P m).m0 + 2 + ((T.P m).M + 1) * (2 * (T.P m).M + 2),
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.bg m t').U s x c)
        (Icc (T.tIn m) t') t) ≤
        ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ i) := by
    intro i hi t ht c k hk
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have e : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ (T.bg m t').U s x c) (Icc (T.tIn m) t') t) =
          fun x ↦ (T.bg m t').U t x c := by funext x; rw [iteratedDerivWithin_zero]
      rw [e, pow_zero, mul_one]; exact hGl.uGlobal t ht c k hk
    · exact (hUG i hi hipos t ht c k (by rw [← hkmaxeq]; exact hk)).1
  have hTglob : ∀ i ≤ n, ∀ t ∈ Icc (T.tIn m) t',
      ∀ k ≤ (T.P m).m0 + 2 + ((T.P m).M + 1) * (2 * (T.P m).M + 2),
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.bg m t').Th s x)
        (Icc (T.tIn m) t') t) ≤
        ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ i) := by
    intro i hi t ht k hk
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have e : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ (T.bg m t').Th s x) (Icc (T.tIn m) t') t) =
          (T.bg m t').Th t := by funext x; rw [iteratedDerivWithin_zero]
      rw [e, pow_zero, mul_one]; exact hGl.thGlobal t ht k hk
    · exact (hUG i hi hipos t ht 0 k (by rw [← hkmaxeq]; exact hk)).2
  have hDG : ∀ i ≤ n, ∀ t ∈ Icc (T.tIn m) t',
      ‖iteratedDerivWithin i (fun s ↦ (T.bg m t').D s) (Icc (T.tIn m) t') t‖ ≤
        4 * K₄.P ^ 2 * L ^ i ∧
      ‖iteratedDerivWithin i (fun s ↦ (T.bg m t').G s) (Icc (T.tIn m) t') t‖ ≤
        4 * K₄.P ^ 2 * L ^ i := by
    intro i hi t ht
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · have h0 := timeReg_bgTimeData_aux_A2ii_site0 T m t' t (K₄.P ^ 2) (K₄.P ^ 2) (by positivity)
          (by positivity)
        (fun c ↦ by have := hS4.taylorU t ht c 1 (by omega); simpa using this)
        (by have := hS4.taylorTh t ht 1 (by omega); simpa using this)
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      exact h0
    · set BU : ℕ → ℝ := fun l ↦ if l = 0 then BB i 1 else BA l i 2 with hBU
      set BT : ℕ → ℝ := fun l ↦ if l = 0 then BB i 1 else BA l i 1 with hBT
      have hBA0 : ∀ l q, 1 ≤ l → l < m → 0 ≤ BA l i q :=
        fun l q hl hlm ↦ (hBΘ0 l i q hl hlm).trans (hΘA l i q hl hlm)
      have hB : ∀ l, l < m → 0 ≤ BU l ∧ 0 ≤ BT l := by
        intro l hlm
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · simp only [hBU, hBT, ite_eq_left rfl]; exact ⟨hBB0 i 1, hBB0 i 1⟩
        · simp only [hBU, hBT, ite_eq_right (by omega : l ≠ 0)];
              exact ⟨hBA0 l _ hl hlm, hBA0 l _ hl hlm⟩
      have hU : ∀ l, l < m → ∀ c : Fin 2,
          Analysis.cnorm 1 (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.uL l τ y c else 0) t) ≤
            ENNReal.ofReal (BU l) := by
        intro l hlm c
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · simp only [hBU, ite_eq_left rfl]; exact hbaseU i hi 1 t ht c
        · simp only [hBU, ite_eq_right (by omega : l ≠ 0)]; exact hrowU l hl hlm i hi 1 t ht c
      have hTh : ∀ l, l < m →
          Analysis.cnorm 1 (Designed.dtj i (fun τ y ↦ if T.tIn l ≤ τ then T.θL l τ y else 0) t) ≤
            ENNReal.ofReal (BT l) := by
        intro l hlm
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · simp only [hBT, ite_eq_left rfl]; exact hbaseT i hi 1 t ht
        · simp only [hBT, ite_eq_right (by omega : l ≠ 0)]
          exact (hrowΘ l hl hlm i hi 1 t ht).trans (ENNReal.ofReal_le_ofReal (hΘA l i 1 hl hlm))
      obtain ⟨hsD, hsG⟩ := timeReg_bgTimeData_aux_A2ii_site NStar Cg hNuni T hT m k₁ hm hk₁ t' ht' i
          t ht BU BT hB hU hTh
      have hsumU : ∑ l ∈ Finset.range m, BU l = BB i 1 + ∑ l ∈ Finset.Ico 1 m, BA l i 2 := by
        rw [hsplitSum]; simp only [hBU, ite_eq_left rfl]
        congr 1; exact Finset.sum_congr rfl fun l hl ↦ by
          rw [ite_eq_right (by have := (Finset.mem_Ico.1 hl).1; omega)]
      have hsumT : ∑ l ∈ Finset.range m, BT l = BB i 1 + ∑ l ∈ Finset.Ico 1 m, BA l i 1 := by
        rw [hsplitSum]; simp only [hBT, ite_eq_left rfl]
        congr 1; exact Finset.sum_congr rfl fun l hl ↦ by
          rw [ite_eq_right (by have := (Finset.mem_Ico.1 hl).1; omega)]
      have hAU := hsumA i hi1 hi 2 (by omega) 1 (by omega)
      have hAT := hsumA i hi1 hi 1 (by omega) 1 (by omega)
      have hψ := hψt i hi t ht
      have hLi0 : 0 ≤ L ^ i := pow_nonneg hL0 i
      have hP2 : K₄.P ^ 1 ≤ K₄.P ^ 2 := pow_le_pow_right₀ hP1 (by norm_num)
      have hR0 : 0 ≤ K₄.P ^ 2 * L ^ i := by positivity
      refine ⟨hsD.trans ?_, hsG.trans ?_⟩
      · rw [hsumU]; linarith
      · rw [hsumT]
        have : K₄.P ^ 1 * L ^ i ≤ K₄.P ^ 2 * L ^ i := mul_le_mul_of_nonneg_right hP2 hLi0
        linarith
  have hup : ∀ (k i : ℕ), K₄.P ^ (k + 1) * L ^ i ≤ L ^ (k + 1 + i) := fun k i ↦
    calc K₄.P ^ (k + 1) * L ^ i ≤ L ^ (k + 1) * L ^ i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 hPL _) (pow_nonneg hL0 _)
      _ = L ^ (k + 1 + i) := (pow_add L (k + 1) i).symm
  have hPsq : K₄.P ^ 2 ≤ g ^ 2 := by rw [pow_two, pow_two]; exact mul_le_mul hPg hPg hP0 hg0
  have hP2L : 4 * K₄.P ^ 2 ≤ L := by linarith
  have hup2 : ∀ i : ℕ, 4 * K₄.P ^ 2 * L ^ i ≤ L ^ (i + 1) := fun i ↦
    calc 4 * K₄.P ^ 2 * L ^ i ≤ L * L ^ i := mul_le_mul_of_nonneg_right hP2L (pow_nonneg hL0 _)
      _ = L ^ (i + 1) := by ring
  exact
    { P_le := hPL
      P2_le := by linarith
      dtU := fun i hi t ht c k hk ↦
          (hUball i hi t ht c k hk).trans (ENNReal.ofReal_le_ofReal (hup k i))
      dtTh := fun i hi t ht k hk ↦
          (hTball i hi t ht k hk).trans (ENNReal.ofReal_le_ofReal (hup k i))
      dtU' := hUball
      dtTh' := hTball
      dtUG := hUglob
      dtThG := hTglob
      smoothD := hsm.1
      dtD := fun i hi t ht ↦ (hDG i hi t ht).1.trans (hup2 i)
      smoothG := hsm.2
      dtG := fun i hi t ht ↦ (hDG i hi t ht).2.trans (hup2 i)
      dtD' := fun i hi t ht ↦ (hDG i hi t ht).1
      dtG' := fun i hi t ht ↦ (hDG i hi t ht).2 }

/-- Before `t k₂` the infinite sum over switched layers is a finite sum. -/
theorem tsum_switched_eq_sum_range {F' : Type*} [AddCommMonoid F'] [TopologicalSpace F']
    (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k₂ : ℕ) (s : ℝ)
    (hs : s < T.t k₂)
    (f : ℕ → F') :
    (∑' m, if T.tIn m ≤ s then f m else 0) = ∑ m ∈ Finset.range (k₂ + 1), if T.tIn m ≤
      s then f m else 0 := by
  apply tsum_eq_sum
  intro m hm
  have hm' : k₂ + 1 ≤ m := by simpa [Finset.mem_range, not_lt] using hm
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have hlt : s < T.tIn m := lt_of_lt_of_le hs (show T.t k₂ ≤ T.t (m - 1) from hmono (by omega))
  rw [ite_eq_right (not_le.mpr hlt)]

/-- The stirrer velocity and vorticity are jointly smooth before `Tstar`. -/
private theorem lemma751_fields_aux_steer (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (τ : ℝ) (hτ0 : 0 < τ) (hτ : τ < T.Tstar) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.uSt z.1 z.2) (Icc 0 τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 z.2) (Icc 0 τ ×ˢ univ) := by
  have hτT₂ : τ < (τ + T.Tstar) / 2 := by linarith
  have hT₂ : (τ + T.Tstar) / 2 < T.Tstar := by linarith
  obtain ⟨hdψ, hdeq⟩ := bg_coeff_smooth_aux_steer NStar Cg T hT ((τ + T.Tstar) / 2)
      (by linarith) hT₂
  have hd : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ deriv T.ψ z.1) (Icc 0 τ ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin T.ψ (Icc 0 ((τ + T.Tstar) / 2)) z.1)
        (Icc 0 τ ×ˢ univ) :=
      hdψ.comp contDiffOn_fst (fun z hz ↦ ⟨hz.1.1, hz.1.2.trans hτT₂.le⟩)
    exact h1.congr (fun z hz ↦ hdeq z.1 ⟨hz.1.1, lt_of_le_of_lt hz.1.2 hτT₂⟩)
  have hpds : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i Pr.H) :=
    fun i ↦ contDiff_top_partialDeriv (i := i) Pr.hH.smooth
  have hpg : ContDiff ℝ ∞ (perpGrad Pr.H) := by
    unfold perpGrad
    exact ((hpds 1).neg.smul contDiff_const).add ((hpds 0).smul contDiff_const)
  have hlap : ContDiff ℝ ∞ (lap Pr.H) := by
    unfold lap
    exact (contDiff_top_partialDeriv (i := 0) (hpds 0)).add
        (contDiff_top_partialDeriv (i := 1) (hpds 1))
  refine ⟨?_, ?_⟩
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ deriv T.ψ z.1 • perpGrad Pr.H z.2) (Icc 0 τ ×ˢ univ)
    exact hd.smul (hpg.comp_contDiffOn contDiffOn_snd)
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ deriv T.ψ z.1 * lap Pr.H z.2) (Icc 0 τ ×ˢ univ)
    exact hd.mul (hlap.comp_contDiffOn contDiffOn_snd)

/-- The designed temperature, vorticity and velocity are jointly smooth before `Tstar`. -/
theorem contDiffOn_designed_fields (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (τ : ℝ) (hτ0 : 0 < τ) (hτ : τ < T.Tstar) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.theta T z.1 z.2) (Icc 0 τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.omega T z.1 z.2) (Icc 0 τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.vel T z.1 z.2) (Icc 0 τ ×ˢ univ) := by
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, τ < T.t k₀ := by
    unfold TowerData.Tstar at hτ; exact (lt_ciSup_iff hbdd).1 hτ
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have hk₂ : τ < T.t (k₀ + 2) := lt_of_lt_of_le hk₀ (hmono (by omega))
  have ht0 : T.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have hsub : Icc 0 τ ×ˢ (univ : Set R2) ⊆ Iic (T.t (k₀ + 2)) ×ˢ univ :=
    prod_mono (fun s hs ↦ le_trans hs.2 hk₂.le) subset_rfl
  obtain ⟨hbθ, hbω, hbu⟩ := bg_coeff_smooth_aux_base_jointSmooth NStar Cg T hT τ hτ0 hτ
  obtain ⟨hsu, hsω⟩ := lemma751_fields_aux_steer NStar Cg T hT τ hτ0 hτ
  have hin0 : ∀ z ∈ Icc 0 τ ×ˢ (univ : Set R2), T.tIn 0 ≤ z.1 := fun z hz ↦ by
    change T.t (0 - 1) ≤ z.1
    rw [Nat.zero_sub, ht0]; exact hz.1.1
  have hcutθ : ∀ m ∈ Finset.range (k₀ + 2 + 1),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn m ≤ z.1 then T.θL m z.1 z.2 else 0)
        (Icc 0 τ ×ˢ univ) := by
    intro m hm
    have hmk : m ≤ k₀ + 2 := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      exact hbθ.congr (fun z hz ↦ by rw [ite_eq_left (hin0 z hz)])
    · exact (bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT m hpos
          (k₀ + 2) (by omega) hmk).1.mono hsub
  have hcutω : ∀ m ∈ Finset.range (k₀ + 2 + 1),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn m ≤ z.1 then T.omL m z.1 z.2 else 0)
        (Icc 0 τ ×ˢ univ) := by
    intro m hm
    have hmk : m ≤ k₀ + 2 := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      exact hbω.congr (fun z hz ↦ by rw [ite_eq_left (hin0 z hz)])
    · exact (bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT m hpos
          (k₀ + 2) (by omega) hmk).2.1.mono hsub
  have hcutu : ∀ m ∈ Finset.range (k₀ + 2 + 1),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn m ≤ z.1 then T.uL m z.1 z.2 else 0)
        (Icc 0 τ ×ˢ univ) := by
    intro m hm
    have hmk : m ≤ k₀ + 2 := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm
    rw [contDiffOn_euclidean]
    intro c
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      exact (hbu c).congr (fun z hz ↦ by simp only [ite_eq_left (hin0 z hz)])
    · refine (((bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT m hpos
          (k₀ + 2) (by omega) hmk).2.2 c).mono
        hsub).congr (fun z _ ↦ ?_)
      show (if T.tIn m ≤ z.1 then T.uL m z.1 z.2 else 0) c = if T.tIn m ≤
          z.1 then T.uL m z.1 z.2 c else 0
      split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · refine (ContDiffOn.sum hcutθ).congr (fun z hz ↦ ?_)
    exact tsum_switched_eq_sum_range NStar Cg T hT (k₀ + 2) z.1 (lt_of_le_of_lt hz.1.2 hk₂)
        (fun m ↦ T.θL m z.1 z.2)
  · refine (hsω.add (ContDiffOn.sum hcutω)).congr (fun z hz ↦ ?_)
    change T.omSt z.1 z.2 + _ = _
    rw [tsum_switched_eq_sum_range NStar Cg T hT (k₀ + 2) z.1 (lt_of_le_of_lt hz.1.2 hk₂)
        (fun m ↦ T.omL m z.1 z.2)]
  · refine (hsu.add (ContDiffOn.sum hcutu)).congr (fun z hz ↦ ?_)
    change T.uSt z.1 z.2 + _ = _
    rw [tsum_switched_eq_sum_range NStar Cg T hT (k₀ + 2) z.1 (lt_of_le_of_lt hz.1.2 hk₂)
        (fun m ↦ T.uL m z.1 z.2)]

/-- The time derivative of a jointly smooth field is jointly smooth. -/
theorem contDiffOn_pdt (F : ℝ → R2 → ℝ) (T₂ τ : ℝ) (hτ : τ < T₂)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 T₂ ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt F z.1 z.2) (Icc 0 τ ×ˢ univ) := by
  obtain hT₂ | hT₂ := le_or_gt T₂ 0
  · rw [Icc_eq_empty_of_lt (hτ.trans_le hT₂), empty_prod]
    exact contDiffOn_empty
  have h1 := Kit.contDiffOn_iteratedDerivWithin_slice_fst 0 T₂ hT₂ (fun z ↦ F z.1 z.2) hF 1
  have hsub : Icc 0 τ ×ˢ (univ : Set R2) ⊆ Icc 0 T₂ ×ˢ univ :=
    prod_mono (Icc_subset_Icc le_rfl hτ.le) subset_rfl
  refine (h1.mono hsub).congr (fun z hz ↦ ?_)
  change derivWithin (fun s ↦ F s z.2) (Ici 0) z.1 =
      iteratedDerivWithin 1 (fun s ↦ F s z.2) (Icc 0 T₂) z.1
  rw [iteratedDerivWithin_one]
  apply derivWithin_congr_set
  filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hz.1.2 hτ)] with s hs
  apply propext
  show s ∈ Ici 0 ↔ s ∈ Icc 0 T₂
  exact ⟨fun h ↦ ⟨h, le_of_lt hs⟩, fun h ↦ h.1⟩

/-- A spatial partial of a jointly smooth field is jointly smooth. -/
theorem contDiffOn_pd (F : ℝ → R2 → ℝ) (T₂ : ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 T₂ ×ˢ univ)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd i (F z.1) z.2) (Icc 0 T₂ ×ˢ univ) :=
  (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp_contDiffOn
    (Kit.fderiv_slice_contDiffOn F 0 T₂ hF).2

/-- Transport of a jointly smooth field by a jointly smooth velocity is jointly smooth. -/
theorem contDiffOn_advect (F : ℝ → R2 → ℝ) (V : ℝ → R2 → R2) (T₂ : ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 T₂ ×ˢ univ))
    (hV : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ V z.1 z.2) (Icc 0 T₂ ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ advect (V z.1) (F z.1) z.2) (Icc 0 T₂ ×ˢ univ) := by
  have hVc : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ V z.1 z.2 c) (Icc 0 T₂ ×ˢ univ) :=
    fun c ↦ contDiffOn_euclidean.1 hV c
  unfold advect
  exact ((hVc 0).mul (contDiffOn_pd F T₂ hF 0)).add
      ((hVc 1).mul (contDiffOn_pd F T₂ hF 1))

/-- The residuals `fTheta` and `fOmega` of the designed fields are jointly smooth before `Tstar`. -/
theorem contDiffOn_designed_residuals (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (τ : ℝ) (hτ0 : 0 < τ) (hτ : τ < T.Tstar) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.fTheta T z.1 z.2) (Icc 0 τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.fOmega T z.1 z.2) (Icc 0 τ ×ˢ univ) := by
  have hτT₂ : τ < (τ + T.Tstar) / 2 := by linarith
  have hT₂ : (τ + T.Tstar) / 2 < T.Tstar := by linarith
  obtain ⟨hθ, hω, hu⟩ := contDiffOn_designed_fields NStar Cg hNuni T hT ((τ + T.Tstar) / 2)
      (by linarith) hT₂
  have hsub : Icc 0 τ ×ˢ (univ : Set R2) ⊆ Icc 0 ((τ + T.Tstar) / 2) ×ˢ univ :=
    prod_mono (Icc_subset_Icc le_rfl hτT₂.le) subset_rfl
  have hpθ := contDiffOn_pdt (Designed.theta T) _ τ hτT₂ hθ
  have hpω := contDiffOn_pdt (Designed.omega T) _ τ hτT₂ hω
  have haθ := (contDiffOn_advect (Designed.theta T) (Designed.vel T) _ hθ hu).mono hsub
  have haω := (contDiffOn_advect (Designed.omega T) (Designed.vel T) _ hω hu).mono hsub
  have hdθ := (contDiffOn_pd (Designed.theta T) _ hθ 0).mono hsub
  refine ⟨?_, ?_⟩
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt (Designed.theta T) z.1 z.2 +
      advect (Designed.vel T z.1) (Designed.theta T z.1) z.2) (Icc 0 τ ×ˢ univ)
    exact hpθ.add haθ
  change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt (Designed.omega T) z.1 z.2 +
    advect (Designed.vel T z.1) (Designed.omega T z.1) z.2 -
      κ * pd 0 (Designed.theta T z.1) z.2) (Icc 0 τ ×ˢ univ)
  exact (hpω.add haω).sub (contDiffOn_const.mul hdθ)

end SolutionConstruction
end BoussinesqBlowup
