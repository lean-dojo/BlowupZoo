/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation
import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Original.Layer.Force.Total.CurlInverse
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# The whole layer force

Proves part (g) of Lemma 4.8, the bound on the phase remainder forces for the temperature and the
vorticity (`cnorm_phase_remainder_forces_le`). With parts (e) and (g), the bounds on the remaining
terms of the good force, it proves Lemma 4.8, the bound on the whole force of the layer
(`cnorm_good_forces_le`): above a threshold the good temperature force of each piece is at most
`N ^ (-1) + 6 N ^ (-2)` in `C^m₀` and the good vorticity force has velocity norm at most
`N ^ (-1/2)/10 + 6 N ^ (-2)`. Hölder interpolation, the curl inverse and part (e) are in
`BoussinesqBlowup.Layer.Force.Total.CurlInverse`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The truncation remainder `R.RX t` has derivatives at most `C gauge ^ e ρ ^ (M + 1 - |v|)` on
each ball of radius `2ρ`, `ρ ≤ 1`, with `C`, `e` depending only on `M` and `Cg`. -/
private theorem exists_abs_iteratedPartialDeriv_RX_le (Mβ : ℕ) (Cg : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (p : LayerParams), p.M = Mβ →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ t ∈ Icc B.tIn B.τ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        ∀ (v : List (Fin 2)) (y : R2), y ∈ Metric.ball (0 : R2) (2 * ρ) →
          |iteratedPartialDeriv v (R.RX t) y| ≤
              C * p.gauge Cg ^ e * ρ ^ ((Mβ : ℤ) + 1 - v.length) := by
  obtain ⟨C43, hC43, e43, h43⟩ := exists_cnormOn_RX_le Mβ
  refine ⟨C43 * (2 * ((Mβ : ℝ) + 1)) ^ e43, by positivity, (Mβ + 3) * e43, ?_⟩
  intro p hM κ B R K Nprev hG hS t ht ρ hρ hρ1 v y hy
  subst hM
  have hL := hS.kinBoundsHyp
  have h := h43 κ B R _ _ _ hL t ht ρ hρ hρ1 v.length
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hγ0 : 0 ≤ p.gammaStar := by linarith [hL.one_le_γ]
  have hT0 : 0 ≤ K.Tera := K.Tera_pos.le
  have hP0 : 0 ≤ K.P := by linarith [K.P_one]
  set Q : ℝ := p.gammaStar * (1 + K.Tera) * (((p.M : ℝ) + 1) * K.P ^ (p.M + 1))
  have hQ0 : 0 ≤ Q := by positivity
  have hrhs0 : 0 ≤ C43 * Q ^ e43 * ρ ^ ((p.M : ℤ) + 1 - v.length) := by positivity
  have hpt := Evolution.abs_iterPartial_le_of_cnormOn hrhs0 h v le_rfl y hy
  refine hpt.trans ?_
  have hQle : Q ≤ (2 * ((p.M : ℝ) + 1)) * p.gauge Cg ^ (p.M + 3) := by
    have hγ : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
    have hT : 1 + K.Tera ≤ 2 * p.gauge Cg := by linarith [hG.Tera]
    have hP : K.P ^ (p.M + 1) ≤ p.gauge Cg ^ (p.M + 1) := pow_le_pow_left₀ hP0 hG.P _
    calc Q = p.gammaStar * (1 + K.Tera) * (((p.M : ℝ) + 1) * K.P ^ (p.M + 1)) := rfl
      _ ≤ p.gauge Cg * (2 * p.gauge Cg) * (((p.M : ℝ) + 1) * p.gauge Cg ^ (p.M + 1)) := by gcongr
      _ = (2 * ((p.M : ℝ) + 1)) * p.gauge Cg ^ (p.M + 3) := by ring
  have hQe : Q ^ e43 ≤ (2 * ((p.M : ℝ) + 1)) ^ e43 * p.gauge Cg ^ ((p.M + 3) * e43) := by
    calc Q ^ e43 ≤ ((2 * ((p.M : ℝ) + 1)) * p.gauge Cg ^ (p.M + 3)) ^
          e43 := pow_le_pow_left₀ hQ0 hQle _
      _ = _ := by rw [mul_pow, ← pow_mul]
  calc C43 * Q ^ e43 * ρ ^ ((p.M : ℤ) + 1 - v.length)
      ≤ C43 * ((2 * ((p.M : ℝ) + 1)) ^ e43 * p.gauge Cg ^ ((p.M + 3) * e43)) *
          ρ ^ ((p.M : ℤ) + 1 - v.length) := by gcongr
    _ = _ := by ring

/-- For `0 < β ≤ 1/80` and the orders of the layer, `1 + β + m₀ - 2β(M + 1) ≤ -3`. -/
theorem one_add_beta_add_m0_sub_le (β : ℝ) (hβ0 : 0 < β) (hβ80 : β ≤ 1 / 80) (m0 M : ℕ)
    (hm0 : m0 = Nat.floor (1 / (8 * β)) - 10) (hM : M = Nat.ceil (1 / β ^ 2)) :
    1 + β + m0 - 2 * β * ((M : ℝ) + 1) ≤ -3 := by
  have h1 : (m0 : ℝ) ≤ 1 / (8 * β) := by
    have : (m0 : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by rw [hm0]; exact_mod_cast Nat.sub_le _ _
    exact this.trans (Nat.floor_le (by positivity))
  have h2 : 1 / β ^ 2 ≤ (M : ℝ) := by rw [hM]; exact Nat.le_ceil _
  have h3 : 2 / β ≤ 2 * β * ((M : ℝ) + 1) := by
    have : 2 * β * (1 / β ^ 2) = 2 / β := by field_simp
    nlinarith
  have h4 : 1 / (8 * β) - 2 / β = -(15 / (8 * β)) := by field_simp; ring
  have h5 : (150 : ℝ) ≤ 15 / (8 * β) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- Arithmetic for `cnorm_phase_remainder_temperature_le`: the bound of the remainder term on
harmonic `l` is at most a gauge power times `N ^ (-3)`. -/
private theorem phase_remainder_temperature_arith (N L Cg β γs γ CX E C₀ CR C45 S : ℝ)
    (k Mβ l eR e45 : ℕ) (hN1 : 1 ≤ N) (hL1 : 1 ≤ L) (hγs0 : 0 ≤ γs) (hγs : γs ≤ L ^ Cg)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ L ^ Cg) (hCX0 : 0 ≤ CX) (hCX : CX ≤ L ^ Cg) (hE : E ≤ 2 * N ^ (-1 + β))
    (hC₀ : 1 ≤ C₀) (hCR : 0 ≤ CR) (hC45 : 0 ≤ C45) (hl1 : (1 : ℝ) ≤ l) (hl : (l : ℝ) ≤ 2 ^ Mβ)
    (hexp : 1 + β + k - 2 * β * ((Mβ : ℝ) + 1) ≤ -3) (hS0 : 0 ≤ S)
    (hS : S ≤ ((k : ℝ) + 1) * (2 ^ k * max 0 (C₀ * L ^ C₀ * E) *
      (N * l * (CR * (L ^ Cg) ^ eR * (γs * N ^ (-(2 * β))) ^ (Mβ + 1))) * (N * l) ^ k)) :
    C45 * (γ + CX) ^ e45 * S ≤
      (C45 * 2 ^ e45 * (((k : ℝ) + 1) * 2 ^ k * (2 * C₀) * (2 ^ Mβ * CR) * 2 ^ (Mβ * k))) *
        L ^ (Cg * e45 + (C₀ + Cg * (eR + Mβ + 1))) * N ^ (-3 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hLpos : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLpos.le
  have hgauge := piece_size_th_aux_gauge L Cg γ CX e45 hL0 hγ0 hCX0 hγ hCX
  have hG0le : max 0 (C₀ * L ^ C₀ * E) ≤ C₀ * L ^ C₀ * (2 * N ^ (-1 + β)) :=
    max_le (by positivity) (mul_le_mul_of_nonneg_left hE (by positivity))
  have hρ : (γs * N ^ (-(2 * β))) ^ (Mβ + 1) ≤
      (L ^ Cg) ^ (Mβ + 1) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) := by
    rw [mul_pow]
    have : (N ^ (-(2 * β))) ^ (Mβ + 1) = N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγs0 hγs _) (by positivity)
  have hNlk : (N * l) ^ k ≤ 2 ^ (Mβ * k) * N ^ (k : ℝ) := by
    calc (N * l) ^ k ≤ (N * 2 ^ Mβ) ^ k :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hl hN0.le) k
      _ = 2 ^ (Mβ * k) * N ^ (k : ℝ) := by rw [mul_pow, ← pow_mul, Real.rpow_natCast]; ring
  have hNpow : N ^ (-1 + β) * N * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) * N ^ (k : ℝ) ≤ N ^ (-3 : ℝ) := by
    have e : N ^ (-1 + β) * N * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) * N ^ (k : ℝ) =
        N ^ (-1 + β) * N ^ (1 : ℝ) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) * N ^ (k : ℝ) := by norm_num
    rw [e, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hLpow : L ^ (Cg * e45) * (L ^ C₀ * ((L ^ Cg) ^ eR * (L ^ Cg) ^ (Mβ + 1))) =
      L ^ (Cg * e45 + (C₀ + Cg * (eR + Mβ + 1))) := by
    rw [← Real.rpow_natCast (L ^ Cg) eR, ← Real.rpow_natCast (L ^ Cg) (Mβ + 1),
      ← Real.rpow_mul hL0, ← Real.rpow_mul hL0, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos,
      ← Real.rpow_add hLpos]
    congr 1; push_cast; ring
  calc C45 * (γ + CX) ^ e45 * S
      ≤ C45 * (2 ^ e45 * L ^ (Cg * e45)) *
        (((k : ℝ) + 1) * (2 ^ k * (C₀ * L ^ C₀ * (2 * N ^ (-1 + β))) *
          (N * l * (CR * (L ^ Cg) ^ eR * ((L ^ Cg) ^ (Mβ + 1) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1))))) *
          (2 ^ (Mβ * k) * N ^ (k : ℝ)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hgauge hC45) (hS.trans ?_) hS0 (by positivity)
        gcongr
    _ = (C45 * 2 ^ e45 * (((k : ℝ) + 1) * 2 ^ k * (2 * C₀) * (l * CR) * 2 ^ (Mβ * k))) *
          (L ^ (Cg * e45) * (L ^ C₀ * ((L ^ Cg) ^ eR * (L ^ Cg) ^ (Mβ + 1)))) *
          (N ^ (-1 + β) * N * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) * N ^ (k : ℝ)) := by ring
    _ ≤ (C45 * 2 ^ e45 * (((k : ℝ) + 1) * 2 ^ k * (2 * C₀) * (2 ^ Mβ * CR) * 2 ^ (Mβ * k))) *
          L ^ (Cg * e45 + (C₀ + Cg * (eR + Mβ + 1))) * N ^ (-3 : ℝ) := by
        rw [hLpow]
        gcongr

/-- Core of Lemma 4.8(g) for the temperature. Above a threshold, the force `FgTh_RX` that the
truncation remainder of the phase leaves in piece `j` is at most `A (log N) ^ a N ^ (-3)` in
`C^m₀`. -/
private theorem cnorm_phase_remainder_temperature_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr A a : ℝ, 0 ≤ A ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (A * Real.log p.N ^ a * p.N ^ (-3 : ℝ)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨N₁, hup⟩ := exists_envBoundUpTo_uniform Pr β Cg
  obtain ⟨C₀, hC₀1, hC₀⟩ := hup Mβ k
  obtain ⟨N₂, henvH⟩ := envHyp_of_envBoundUpTo Pr β Cg
  obtain ⟨N₃, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N₄, hsm⟩ := piece_smooth Pr β Cg
  obtain ⟨C45, hC45, e45, h45⟩ := cnorm_trig_modeSum_le k
  obtain ⟨CR, hCR0, eR, hRX⟩ := exists_abs_iteratedPartialDeriv_RX_le Mβ Cg
  set Ac : ℝ := C45 * 2 ^ e45 * (((k : ℝ) + 1) * 2 ^ k * (2 * C₀) * (2 ^ Mβ * CR) * 2 ^ (Mβ * k))
    with hAc
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ((2 : ℝ) ^ Mβ + 1) * 2 * Ac,
    Cg * e45 + (C₀ + Cg * (eR + Mβ + 1)), by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA j hj1 hjM t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₄ : N₄ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hjMβ : j ≤ Mβ := hM ▸ hjM
  have hPH := hph p hp hN₃ R K Nprev hG hS t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hell : 0 < p.ell := p.ell_pos
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγ0 : 0 ≤ p.gammaStar := by linarith
  have hCX0 := K.CX_pos
  have hρpos : 0 < p.gammaStar * p.ell := hPH.ℓ'_pos
  have hρ1 : p.gammaStar * p.ell ≤ 1 := le_trans hPH.ℓ'_le (min_le_left _ _)
  have hZ : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  obtain ⟨hLth, -, -, -, hz, -, -, -⟩ := piece_bands Pr p R Nprev j hj1
  have hUp : EnvBoundUpTo Pr p R Nprev C₀ j k := hC₀ p hp hN₁ R K Nprev hG hS hA j hj1 hjMβ
  have hEnv : ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
      EnvHyp ((piece Pr p R Nprev j).th.g l q t) (p.gammaStar * p.ell)
        (max 0 (C₀ * Real.log p.N ^ C₀ * envScale p R j t)) (p.N ^ (2 * p.β)) (p.N * l) k :=
    fun l hl q ↦ (henvH p hp hN₂ R K Nprev hG hS C₀ j k hUp j hj1 le_rfl t ht l hl q).1
  have hgs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((piece Pr p R Nprev j).th.g l q t) := fun l q ↦
    (hsm p hp hN₄ R K Nprev hG hS j hj1 t ht l q).1.1
  have hlamell : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := (hEnv 1 le_rfl 0).lam_ell
  have hXs : ContDiff ℝ ∞ (R.X t) := contDiff_of_phaseHyp _ _ _ _ _ hPH
  have hPMU : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ B.PMU p.M t x i) := by
    intro i
    have : (fun x ↦ B.PMU p.M t x i) = Analysis.taylorTrunc p.M (fun y ↦ B.U t y i) := by
      funext x; fin_cases i <;> simp [Background.PMU, Analysis.taylorTruncVec]
    rw [this]; exact brace_split_aux_taylor _ _
  have hadv : ContDiff ℝ ∞ (advect (B.PMU p.M t) (R.X t)) := by
    change ContDiff ℝ ∞ (fun x ↦
        (B.PMU p.M t x) 0 * pd 0 (R.X t) x + (B.PMU p.M t x) 1 * pd 1 (R.X t) x)
    exact ((hPMU 0).mul (contDiff_top_partialDeriv (i := 0) hXs)).add
        ((hPMU 1).mul (contDiff_top_partialDeriv (i := 1) hXs))
  have hRXs : ContDiff ℝ ∞ (R.RX t) := by
    change ContDiff ℝ ∞ (fun x ↦ advect (B.PMU p.M t) (R.X t) x -
      Analysis.taylorTrunc p.M (advect (B.PMU p.M t) (R.X t)) x)
    exact hadv.sub (brace_split_aux_taylor _ _)
  set r : ℕ → R2 → ℝ := fun l x ↦ p.N * l * R.RX t x
  have hrs : ∀ l, ContDiff ℝ ∞ (r l) := fun l ↦ contDiff_const.mul hRXs
  set Brc : ℝ := CR * p.gauge Cg ^ eR * (p.gammaStar * p.ell) ^ (Mβ + 1) with hBrc
  have hrb : ∀ (l : ℕ) (v : List (Fin 2)) (y : R2), y ∈
      Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) →
      |iteratedPartialDeriv v (r l) y| ≤ p.N * l * Brc * (p.N ^ (2 * p.β)) ^ v.length := by
    intro l v y hy
    have e1 : iteratedPartialDeriv v (r l) = fun x ↦ p.N * l * iteratedPartialDeriv v (R.RX t) x :=
      Analysis.iterPartial_const_mul _ _ _
    rw [e1]
    dsimp only
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p.N * (l : ℝ))]
    have h1 := hRX p hM R K Nprev hG hS t ht _ hρpos hρ1 v y hy
    have h2 := zpow_le_pow_mul_pow _ (p.N ^ (2 * p.β)) hρpos hlamell Mβ v.length
    calc p.N * l * |iteratedPartialDeriv v (R.RX t) y|
        ≤ p.N * l * (CR * p.gauge Cg ^ eR * (p.gammaStar * p.ell) ^ ((Mβ : ℤ) + 1 - v.length)) := by
          gcongr
      _ ≤ p.N * l * (CR * p.gauge Cg ^ eR * ((p.gammaStar * p.ell) ^ (Mβ + 1) *
          (p.N ^ (2 * p.β)) ^ v.length)) := by gcongr
      _ = _ := by rw [hBrc]; ring
  set G0 : ℝ := max 0 (C₀ * Real.log p.N ^ C₀ * envScale p R j t) with hG0def
  set Gf : ℕ → Fin 2 → R2 → ℝ := fun l q x ↦ (piece Pr p R Nprev j).th.g l q t x * r l x with hGf
  have hEnvG : ∀ l, 1 ≤ l →
      ∀ q, EnvHyp (Gf l q) (p.gammaStar * p.ell) (2 ^ k * G0 * (p.N * l * Brc))
      (p.N ^ (2 * p.β)) (p.N * l) k := by
    intro l hl q
    exact envHyp_mul (hEnv l hl q) (hrs l) (by positivity) (fun v _ y hy ↦ hrb l v y hy)
  have hGfs : ∀ l q, ContDiff ℝ ∞ (Gf l q) := fun l q ↦ (hgs l q).mul (hrs l)
  set T : ℝ := Ac * Real.log p.N ^ (Cg * e45 + (C₀ + Cg * (eR + Mβ + 1))) * p.N ^ (-3 : ℝ) with hT
  have hT0 : 0 ≤ T := by positivity
  obtain ⟨hEs0, hEs1, -, -, hEs2⟩ := envScale_bounds p R hA t ht j hj1 hN1
  have hreal : Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev j) j t =
      fun x ↦ ∑ l ∈ Finset.range ((piece Pr p R Nprev j).th.L + 1),
        ∑ q : Fin 2, Gf l q x * Real.cos (Pres2.phase R.X p.N l q t x) := by rfl
  have hstep3 : Analysis.cnorm k (Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev j) j t) ≤
      ENNReal.ofReal ((((piece Pr p R Nprev j).th.L : ℝ) + 1) * (2 * T)) := by
    rw [hreal]
    refine (h45 R.X p.M p.gammaStar K.CX _ t hPH p.N hN1 (piece Pr p R Nprev j).th.L Gf T hT0 hGfs
      (fun l hl1 q ↦ (hEnvG l hl1 q).supp) (fun q ↦ ?_) fun l hl1 hlP q ↦ ?_).2
    · funext x; simp only [hGf]; rw [hz q t]; simp
    have hlL : l ≤ 2 ^ Mβ := hlP.trans (hLth.trans (Nat.pow_le_pow_right (by norm_num) hjMβ))
    have hlR : (l : ℝ) ≤ (2 : ℝ) ^ Mβ := by exact_mod_cast hlL
    have hl1R : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hE := hEnvG l hl1 q
    have hcn : ∀ i ∈ Finset.range (k + 1), Analysis.cn i (Gf l q) * (p.N * l) ^ (k - i) ≤
        2 ^ k * G0 * (p.N * l * Brc) * (p.N * l) ^ k := by
      intro i hi
      have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
      have hb := hE.bound i hik
      have hrhs0 : 0 ≤ 2 ^ k * G0 * (p.N * l * Brc) * (p.N ^ (2 * p.β)) ^ i := by positivity
      have hcn' : Analysis.cn i (Gf l q) ≤
          2 ^ k * G0 * (p.N * l * Brc) * (p.N ^ (2 * p.β)) ^ i := by
        unfold Analysis.cn; exact ENNReal.toReal_le_of_le_ofReal hrhs0 hb
      have hpow : (p.N ^ (2 * p.β)) ^ i * (p.N * l) ^ (k - i) ≤ (p.N * l) ^ k := by
        calc (p.N ^ (2 * p.β)) ^ i * (p.N * l) ^ (k - i) ≤ (p.N * l) ^ i * (p.N * l) ^ (k - i) := by
              gcongr; exact hE.lam_le
          _ = (p.N * l) ^ k := by rw [← pow_add, Nat.add_sub_cancel' hik]
      calc Analysis.cn i (Gf l q) * (p.N * l) ^ (k - i)
          ≤ (2 ^ k * G0 * (p.N * l * Brc) * (p.N ^ (2 * p.β)) ^ i) * (p.N * l) ^ (k - i) :=
            mul_le_mul_of_nonneg_right hcn' (by positivity)
        _ = 2 ^ k * G0 * (p.N * l * Brc) * ((p.N ^ (2 * p.β)) ^ i * (p.N * l) ^ (k - i)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hsum : ∑ i ∈ Finset.range (k + 1), Analysis.cn i (Gf l q) * (p.N * l) ^ (k - i) ≤
        ((k : ℝ) + 1) * (2 ^ k * G0 * (p.N * l * Brc) * (p.N * l) ^ k) := by
      calc _ ≤ ∑ i ∈ Finset.range (k + 1), 2 ^ k * G0 * (p.N * l * Brc) * (p.N * l) ^ k :=
            Finset.sum_le_sum hcn
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), Analysis.cn i (Gf l q) * (p.N * l) ^ (k - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Analysis.cn_nonneg _ _) (by positivity)
    have hsum' : ∑ i ∈ Finset.range (k + 1), Analysis.cn i (Gf l q) * (p.N * l) ^ (k - i) ≤
        ((k : ℝ) + 1) * (2 ^ k * max 0 (C₀ * Real.log p.N ^ C₀ * envScale p R j t) *
          (p.N * l * (CR * (Real.log p.N ^ Cg) ^ eR *
            (p.gammaStar * p.N ^ (-(2 * p.β))) ^ (Mβ + 1))) *
          (p.N * l) ^ k) := by
      have e : Brc = CR * (Real.log p.N ^ Cg) ^ eR *
          (p.gammaStar * p.N ^ (-(2 * p.β))) ^ (Mβ + 1) := by
        rfl
      rw [← e, ← hG0def]; exact hsum
    have hexpo := one_add_beta_add_m0_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
    have := phase_remainder_temperature_arith p.N (Real.log p.N) Cg p.β p.gammaStar p.gammaStar K.CX
      (envScale p R j t) C₀ CR C45 _ k Mβ l eR e45 hN1 hlog1 hγ0 hG.gammaStar hγ0 hG.gammaStar
      hCX0.le hG.CX (hEs1.trans hEs2) hC₀1 hCR0 hC45 hl1R hlR (by rw [hp]; exact hexpo) hs0 hsum'
    rw [hT, hAc]
    exact this
  rw [hm0]
  refine hstep3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hL : (((piece Pr p R Nprev j).th.L : ℝ) + 1) ≤ (2 : ℝ) ^ Mβ + 1 := by
    have : ((piece Pr p R Nprev j).th.L : ℝ) ≤ (2 : ℝ) ^ Mβ := by
      exact_mod_cast hLth.trans (Nat.pow_le_pow_right (by norm_num) hjMβ)
    linarith
  calc (((piece Pr p R Nprev j).th.L : ℝ) + 1) * (2 * T) ≤ ((2 : ℝ) ^ Mβ + 1) * (2 * T) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = ((2 : ℝ) ^ Mβ + 1) * 2 * Ac * Real.log p.N ^ (Cg * ↑e45 + (C₀ + Cg * (↑eR + ↑Mβ + 1))) *
          p.N ^ (-3 : ℝ) := by rw [hT]; ring

/-- Arithmetic for `velCnorm_phase_remainder_vorticity_le`, with the extra factor `ν` and the
Biot–Savart remainder of Lemma 4.2. -/
private theorem phase_remainder_vorticity_arith (N L Cg β γs γ CX E C₀ CR Cv ν lam : ℝ)
    (k Mβ l eR ev imax : ℕ)
    (hN1 : 1 ≤ N) (hL1 : 1 ≤ L)
    (hγs0 : 0 ≤ γs) (hγs : γs ≤ L ^ Cg) (hγ0 : 0 ≤ γ) (hγ : γ ≤ L ^ Cg) (hCX0 : 0 ≤ CX)
    (hCX : CX ≤ L ^ Cg) (hE0 : 0 ≤ E) (hE : E ≤ 2 * N ^ (-1 + β)) (hC₀ : 1 ≤ C₀) (hCR : 0 ≤ CR)
    (hCv : 0 ≤ Cv) (hν : ν ≤ N * L ^ Cg) (hl1 : (1 : ℝ) ≤ l) (hl : (l : ℝ) ≤ 2 ^ Mβ)
    (hlam0 : 0 ≤ lam) (hlamle : lam ≤ N * l)
    (hexp : 1 + β + k - 2 * β * ((Mβ : ℝ) + 1) ≤ -3) :
    Cv * (γ + CX) ^ ev * (2 ^ imax * max 0 (ν * l * (C₀ * L ^ C₀ * E)) *
        (N * l * (CR * (L ^ Cg) ^ eR * (γs * N ^ (-(2 * β))) ^ (Mβ + 1)))) *
        ((N * l) ^ k / (N * l) + (2 * N * l) ^ k * (lam / (N * l)) ^ (Mβ + 1)) ≤
      (Cv * 2 ^ ev * (2 ^ imax * (2 ^ Mβ * (2 * C₀)) * (2 ^ Mβ * CR) *
        ((1 + 2 ^ k) * 2 ^ (Mβ * k)))) *
        L ^ (Cg * ev + (Cg + C₀ + Cg * (eR + Mβ + 1))) * N ^ (-3 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hLpos : 0 < L := by linarith
  have hL0 : 0 ≤ L := hLpos.le
  have hl0 : (0 : ℝ) < l := by linarith
  have hNl0 : 0 < N * l := by positivity
  have hNl1 : 1 ≤ N * l := one_le_mul_of_one_le_of_one_le hN1 hl1
  have hgauge := piece_size_th_aux_gauge L Cg γ CX ev hL0 hγ0 hCX0 hγ hCX
  have hG0le : max 0 (ν * l * (C₀ * L ^ C₀ * E)) ≤
      (N * L ^ Cg) * 2 ^ Mβ * (C₀ * L ^ C₀ * (2 * N ^ (-1 + β))) :=
    max_le (by positivity) (mul_le_mul (mul_le_mul hν hl hl0.le (by positivity))
      (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity) (by positivity))
  have hρ : (γs * N ^ (-(2 * β))) ^ (Mβ + 1) ≤
      (L ^ Cg) ^ (Mβ + 1) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) := by
    rw [mul_pow]
    have : (N ^ (-(2 * β))) ^ (Mβ + 1) = N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγs0 hγs _) (by positivity)
  have hbr : (N * l) ^ k / (N * l) + (2 * N * l) ^ k * (lam / (N * l)) ^ (Mβ + 1) ≤
      (1 + 2 ^ k) * 2 ^ (Mβ * k) * N ^ (k : ℝ) := by
    have hr1 : lam / (N * l) ≤ 1 := (div_le_one hNl0).mpr hlamle
    have hr0 : 0 ≤ lam / (N * l) := by positivity
    have hpowr : (lam / (N * l)) ^ (Mβ + 1) ≤ 1 := pow_le_one₀ hr0 hr1
    have hNlk : (N * l) ^ k ≤ 2 ^ (Mβ * k) * N ^ (k : ℝ) := by
      calc (N * l) ^ k ≤ (N * 2 ^ Mβ) ^ k :=
            pow_le_pow_left₀ hNl0.le (mul_le_mul_of_nonneg_left hl hN0.le) k
        _ = 2 ^ (Mβ * k) * N ^ (k : ℝ) := by rw [mul_pow, ← pow_mul, Real.rpow_natCast]; ring
    have t1 : (N * l) ^ k / (N * l) ≤ (N * l) ^ k := div_le_self (by positivity) hNl1
    have t2 : (2 * N * l) ^ k * (lam / (N * l)) ^ (Mβ + 1) ≤ 2 ^ k * (N * l) ^ k := by
      calc (2 * N * l) ^ k * (lam / (N * l)) ^ (Mβ + 1)
          ≤ (2 * N * l) ^ k * 1 := by gcongr
        _ = 2 ^ k * (N * l) ^ k := by rw [mul_one, show 2 * N * l = 2 * (N * l) by ring, mul_pow]
    calc (N * l) ^ k / (N * l) + (2 * N * l) ^ k * (lam / (N * l)) ^ (Mβ + 1)
        ≤ (N * l) ^ k + 2 ^ k * (N * l) ^ k := add_le_add t1 t2
      _ = (1 + 2 ^ k) * (N * l) ^ k := by ring
      _ ≤ (1 + 2 ^ k) * (2 ^ (Mβ * k) * N ^ (k : ℝ)) := by gcongr
      _ = _ := by ring
  have hNpow : N * N ^ (-1 + β) * N * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) * N ^ (k : ℝ) ≤
      N ^ (-3 : ℝ) := by
    have e : N * N ^ (-1 + β) * N * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) * N ^ (k : ℝ) =
        N ^ (1 : ℝ) * N ^ (-1 + β) * N ^ (1 : ℝ) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) *
          N ^ (k : ℝ) := by
      norm_num
    rw [e, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hLpow : L ^ (Cg * ev) * (L ^ Cg * L ^ C₀ * ((L ^ Cg) ^ eR * (L ^ Cg) ^ (Mβ + 1))) =
      L ^ (Cg * ev + (Cg + C₀ + Cg * (eR + Mβ + 1))) := by
    rw [← Real.rpow_natCast (L ^ Cg) eR, ← Real.rpow_natCast (L ^ Cg) (Mβ + 1),
      ← Real.rpow_mul hL0, ← Real.rpow_mul hL0, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos,
      ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    congr 1; push_cast; ring
  calc Cv * (γ + CX) ^ ev * (2 ^ imax * max 0 (ν * l * (C₀ * L ^ C₀ * E)) *
        (N * l * (CR * (L ^ Cg) ^ eR * (γs * N ^ (-(2 * β))) ^ (Mβ + 1)))) *
        ((N * l) ^ k / (N * l) + (2 * N * l) ^ k * (lam / (N * l)) ^ (Mβ + 1))
      ≤ Cv * (2 ^ ev * L ^ (Cg * ev)) *
        (2 ^ imax * ((N * L ^ Cg) * 2 ^ Mβ * (C₀ * L ^ C₀ * (2 * N ^ (-1 + β)))) *
        (N * l * (CR * (L ^ Cg) ^ eR * ((L ^ Cg) ^ (Mβ + 1) * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)))))) *
        ((1 + 2 ^ k) * 2 ^ (Mβ * k) * N ^ (k : ℝ)) := by
        gcongr
    _ = (Cv * 2 ^ ev * (2 ^ imax * (2 ^ Mβ * (2 * C₀)) * (l * CR) * ((1 + 2 ^ k) * 2 ^ (Mβ * k)))) *
          (L ^ (Cg * ev) * (L ^ Cg * L ^ C₀ * ((L ^ Cg) ^ eR * (L ^ Cg) ^ (Mβ + 1)))) *
          (N * N ^ (-1 + β) * N * N ^ (-(2 * β) * ((Mβ : ℝ) + 1)) * N ^ (k : ℝ)) := by ring
    _ ≤ (Cv * 2 ^ ev * (2 ^ imax * (2 ^ Mβ * (2 * C₀)) * (2 ^ Mβ * CR) *
        ((1 + 2 ^ k) * 2 ^ (Mβ * k)))) *
          L ^ (Cg * ev + (Cg + C₀ + Cg * (eR + Mβ + 1))) * N ^ (-3 : ℝ) := by
        rw [hLpow]
        gcongr

/-- Core of Lemma 4.8(g) for the vorticity. Above a threshold, the velocity norm of the vorticity
force `FgOm_RX` of the truncation remainder in piece `j` is at most `A (log N) ^ a N ^ (-3)`. -/
private theorem velCnorm_phase_remainder_vorticity_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr A a : ℝ, 0 ≤ A ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        velCnorm p.m0 (biotSavart (Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (A * Real.log p.N ^ a * p.N ^ (-3 : ℝ)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  by_cases hPT : PotentialTheoryR2
  swap
  · exact ⟨0, 0, 0, le_rfl, fun p _ _ κ B R K Nprev _ _ _ hP ↦ absurd hP hPT⟩
  set imax : ℕ := k + 2 * Mβ + 2
  obtain ⟨N₁, hup⟩ := exists_envBoundUpTo_uniform Pr β Cg
  obtain ⟨C₀, hC₀1, hC₀⟩ := hup Mβ imax
  obtain ⟨N₂, henvH⟩ := envHyp_of_envBoundUpTo Pr β Cg
  obtain ⟨N₃, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N₄, hsm⟩ := piece_smooth Pr β Cg
  obtain ⟨Cv, hCv, ev, hvel⟩ := exists_velCnorm_biotSavart_packet_le k Mβ
  obtain ⟨CR, hCR0, eR, hRX⟩ := exists_abs_iteratedPartialDeriv_RX_le Mβ Cg
  set Ac : ℝ :=
    Cv * 2 ^ ev * (2 ^ imax * (2 ^ Mβ * (2 * C₀)) * (2 ^ Mβ * CR) * ((1 + 2 ^ k) * 2 ^ (Mβ * k)))
    with hAc
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ((2 : ℝ) ^ Mβ + 1) * 2 * Ac,
    Cg * ev + (Cg + C₀ + Cg * (eR + Mβ + 1)), by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA hP j hj1 hjM t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₄ : N₄ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hjMβ : j ≤ Mβ := hM ▸ hjM
  have hPH := hph p hp hN₃ R K Nprev hG hS t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hell : 0 < p.ell := p.ell_pos
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγ0 : 0 ≤ p.gammaStar := by linarith
  have hCX0 := K.CX_pos
  have hρpos : 0 < p.gammaStar * p.ell := hPH.ℓ'_pos
  have hρ1 : p.gammaStar * p.ell ≤ 1 := le_trans hPH.ℓ'_le (min_le_left _ _)
  obtain ⟨hnu0, hnuG⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  have hZ : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  obtain ⟨-, hLom, -, -, -, hz, -, -⟩ := piece_bands Pr p R Nprev j hj1
  have hUp : EnvBoundUpTo Pr p R Nprev C₀ j imax := hC₀ p hp hN₁ R K Nprev hG hS hA j hj1 hjMβ
  have hEnv : ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
      EnvHyp ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell)
        (max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t))) (p.N ^ (2 * p.β))
        (p.N * l) imax :=
    fun l hl q ↦ (henvH p hp hN₂ R K Nprev hG hS C₀ j imax hUp j hj1 le_rfl t ht l hl q).2
  have hgs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ ((piece Pr p R Nprev j).om.g l q t) := fun l q ↦
    (hsm p hp hN₄ R K Nprev hG hS j hj1 t ht l q).2.1.1
  have hgc : ∀ (l : ℕ) (q : Fin 2), HasCompactSupport ((piece Pr p R Nprev j).om.g l q t) :=
    fun l q ↦
    (hsm p hp hN₄ R K Nprev hG hS j hj1 t ht l q).2.1.2
  have hlamell : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := (hEnv 1 le_rfl 0).lam_ell
  have hXs : ContDiff ℝ ∞ (R.X t) := contDiff_of_phaseHyp _ _ _ _ _ hPH
  have hPMU : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ B.PMU p.M t x i) := by
    intro i
    have : (fun x ↦ B.PMU p.M t x i) = Analysis.taylorTrunc p.M (fun y ↦ B.U t y i) := by
      funext x; fin_cases i <;> simp [Background.PMU, Analysis.taylorTruncVec]
    rw [this]; exact brace_split_aux_taylor _ _
  have hadv : ContDiff ℝ ∞ (advect (B.PMU p.M t) (R.X t)) := by
    change ContDiff ℝ ∞ (fun x ↦
        (B.PMU p.M t x) 0 * pd 0 (R.X t) x + (B.PMU p.M t x) 1 * pd 1 (R.X t) x)
    exact ((hPMU 0).mul (contDiff_top_partialDeriv (i := 0) hXs)).add
        ((hPMU 1).mul (contDiff_top_partialDeriv (i := 1) hXs))
  have hRXs : ContDiff ℝ ∞ (R.RX t) := by
    change ContDiff ℝ ∞ (fun x ↦ advect (B.PMU p.M t) (R.X t) x -
      Analysis.taylorTrunc p.M (advect (B.PMU p.M t) (R.X t)) x)
    exact hadv.sub (brace_split_aux_taylor _ _)
  set r : ℕ → R2 → ℝ := fun l x ↦ -(p.N * l) * R.RX t x with hrdef
  have hrs : ∀ l, ContDiff ℝ ∞ (r l) := fun l ↦ contDiff_const.mul hRXs
  set Brc : ℝ := CR * p.gauge Cg ^ eR * (p.gammaStar * p.ell) ^ (Mβ + 1) with hBrc
  have hrb : ∀ (l : ℕ) (v : List (Fin 2)) (y : R2), y ∈
      Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) →
      |iteratedPartialDeriv v (r l) y| ≤ p.N * l * Brc * (p.N ^ (2 * p.β)) ^ v.length := by
    intro l v y hy
    have e1 : iteratedPartialDeriv v (r l) = fun x ↦
        -(p.N * l) * iteratedPartialDeriv v (R.RX t) x :=
      Analysis.iterPartial_const_mul _ _ _
    rw [e1]
    dsimp only
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ p.N * (l : ℝ))]
    have h1 := hRX p hM R K Nprev hG hS t ht _ hρpos hρ1 v y hy
    have h2 := zpow_le_pow_mul_pow _ (p.N ^ (2 * p.β)) hρpos hlamell Mβ v.length
    calc p.N * l * |iteratedPartialDeriv v (R.RX t) y|
        ≤ p.N * l * (CR * p.gauge Cg ^ eR * (p.gammaStar * p.ell) ^ ((Mβ : ℤ) + 1 - v.length)) := by
          gcongr
      _ ≤ p.N * l * (CR * p.gauge Cg ^ eR * ((p.gammaStar * p.ell) ^ (Mβ + 1) *
          (p.N ^ (2 * p.β)) ^ v.length)) := by gcongr
      _ = _ := by rw [hBrc]; ring
  have hphase : ∀ (l : ℕ) (q : Fin 2) (x : R2),
      Real.cos (phaseΦ p.N l (R.X t) (Analysis.slotPhase q - π / 2) x) =
        Real.sin (Pres2.phase R.X p.N l q t x) := by
    intro l q x
    rw [← Real.cos_sub_pi_div_two]
    congr 1
    simp only [Pres2.phase, phaseΦ, phiL]; ring
  set Gf : ℕ → Fin 2 → R2 → ℝ := fun l q x ↦ (piece Pr p R Nprev j).om.g l q t x * r l x with hGf
  have hGfs : ∀ l q, ContDiff ℝ ∞ (Gf l q) := fun l q ↦ (hgs l q).mul (hrs l)
  have hGfc : ∀ l q, HasCompactSupport (Gf l q) := fun l q ↦ (hgc l q).mul_right
  set pk : ℕ → Fin 2 → R2 → ℝ := fun l q ↦
    packet p.N l (R.X t) (Analysis.slotPhase q - π / 2) (Gf l q) with hpkdef
  have hpk_s : ∀ l q, ContDiff ℝ ∞ (pk l q) := fun l q ↦ by
    rw [hpkdef]; exact (hGfs l q).mul
        (contDiff_sin_cos_phase (R.X t) p.M p.gammaStar K.CX _ hPH p.N l _).2
  have hpk_c : ∀ l q, HasCompactSupport (pk l q) := fun l q ↦ by
    rw [hpkdef]; exact (hGfc l q).mul_right
  set G0 : ℕ → ℝ := fun l ↦
      max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t)) with hG0def
  have hEnvG : ∀ l, 1 ≤ l →
      ∀ q, EnvHyp (Gf l q) (p.gammaStar * p.ell) (2 ^ imax * G0 l * (p.N * l * Brc))
      (p.N ^ (2 * p.β)) (p.N * l) imax := by
    intro l hl q
    have := envHyp_mul (hEnv l hl q) (hrs l) (by positivity : 0 ≤ p.N * l * Brc)
      (fun v _ y hy ↦ hrb l v y hy)
    exact this
  obtain ⟨hEs0, hEs1, -, -, hEs2⟩ := envScale_bounds p R hA t ht j hj1 hN1
  set T : ℝ := Ac * Real.log p.N ^ (Cg * ev + (Cg + C₀ + Cg * (eR + Mβ + 1))) * p.N ^
      (-3 : ℝ) with hT
  have hT0 : 0 ≤ T := by positivity
  have hterm : ∀ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∀ q : Fin 2,
      velCnorm k (biotSavart (pk l q)) ≤ ENNReal.ofReal T := by
    intro l hl q
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · subst hl0
      have h0 : pk 0 q = fun _ ↦ (0 : ℝ) := by
        funext x; rw [hpkdef]; change Gf 0 q x * _ = 0; simp only [hGf]; rw [hz q t]; simp
      rw [h0, biotSavart_zero]
      unfold velCnorm
      simp only [show (fun x : R2 ↦ ((fun _ : R2 ↦ (0 : R2)) x) 0) = fun _ ↦ (0 : ℝ) from rfl,
        show (fun x : R2 ↦ ((fun _ : R2 ↦ (0 : R2)) x) 1) = fun _ ↦ (0 : ℝ) from rfl,
        Analysis.cnorm_zero, add_zero]
      exact bot_le
    · have hl1 : 1 ≤ l := hlpos
      have hlL : l ≤ 2 ^ Mβ := by
        have h1 : l ≤ (piece Pr p R Nprev j).om.L := by have := Finset.mem_range.mp hl; omega
        exact h1.trans (hLom.trans (Nat.pow_le_pow_right (by norm_num) hjMβ))
      have hlR : (l : ℝ) ≤ (2 : ℝ) ^ Mβ := by exact_mod_cast hlL
      have hl1R : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      have hE := hEnvG l hl1 q
      have h1 := hvel (R.X t) p.M p.gammaStar K.CX _ hPH p.N hN1 l hl1 _ _ _ hE
          (Analysis.slotPhase q - π / 2)
      rw [hpkdef]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hexpo := one_add_beta_add_m0_sub_le β hβ0 hβ80 k Mβ hkdef hMβ
      have e : Brc = CR * (Real.log p.N ^ Cg) ^ eR *
          (p.gammaStar * p.N ^ (-(2 * p.β))) ^ (Mβ + 1) := by
        rfl
      have := phase_remainder_vorticity_arith p.N (Real.log p.N) Cg p.β p.gammaStar p.gammaStar K.CX
        (envScale p R j t) C₀ CR Cv (B.nu κ p.N) (p.N ^ (2 * p.β)) k Mβ l eR ev imax hN1 hlog1 hγ0
        hG.gammaStar hγ0 hG.gammaStar hCX0.le hG.CX hEs0 (hEs1.trans hEs2) hC₀1 hCR0
          hCv hnuG hl1R hlR
        (by positivity) hE.lam_le (by rw [hp]; exact hexpo)
      rw [hT, hAc]
      rw [hG0def, e]
      exact this
  set F : ℕ → R2 → ℝ := fun l x ↦ pk l 0 x + pk l 1 x with hFdef
  have hF_s : ∀ l, ContDiff ℝ ∞ (F l) := fun l ↦ (hpk_s l 0).add (hpk_s l 1)
  have hF_c : ∀ l, HasCompactSupport (F l) := fun l ↦ (hpk_c l 0).add (hpk_c l 1)
  have hreal : Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev j) j t =
      fun x ↦ ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), F l x := by
    funext x
    unfold Def46.FgOm_RX
    rw [hZ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Fin.sum_univ_two, hFdef, hpkdef]
    simp only [packet, hphase, hGf, hrdef]
    ring
  obtain ⟨-, hbs_sum⟩ := biotSavart_sum_range F ((piece Pr p R Nprev j).om.L + 1)
    fun l _ ↦ ⟨hF_s l, hF_c l⟩
  have hbsF : ∀ l, biotSavart (F l) = fun x ↦
      biotSavart (pk l 0) x + biotSavart (pk l 1) x := fun l ↦
    biotSavart_add _ _ (hpk_s l 0) (hpk_c l 0) (hpk_s l 1) (hpk_c l 1)
  have hbspk_s : ∀ l q, ContDiff ℝ ∞ (biotSavart (pk l q)) := fun l q ↦
    biotSavart_contDiff hP _ (hpk_s l q) (hpk_c l q)
  have hbsF_s : ∀ l, ContDiff ℝ ∞ (biotSavart (F l)) := fun l ↦
    biotSavart_contDiff hP _ (hF_s l) (hF_c l)
  have hstep : velCnorm k (biotSavart (Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev j) j t)) ≤
      ENNReal.ofReal ((((piece Pr p R Nprev j).om.L : ℝ) + 1) * (2 * T)) := by
    rw [hreal, hbs_sum]
    refine (velCnorm_sum_range_le k _ ((piece Pr p R Nprev j).om.L + 1)
        (fun l _ ↦ hbsF_s l)).trans ?_
    have heach : ∀ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1),
        velCnorm k (biotSavart (F l)) ≤ ENNReal.ofReal (2 * T) := by
      intro l hl
      rw [hbsF l]
      calc velCnorm k (fun x ↦ biotSavart (pk l 0) x + biotSavart (pk l 1) x)
          ≤ velCnorm k (biotSavart (pk l 0)) + velCnorm k (biotSavart (pk l 1)) :=
            velCnorm_add_le k _ _ (hbspk_s l 0) (hbspk_s l 1)
        _ ≤ ENNReal.ofReal T + ENNReal.ofReal T := add_le_add (hterm l hl 0) (hterm l hl 1)
        _ = ENNReal.ofReal (2 * T) := by rw [← ENNReal.ofReal_add hT0 hT0, two_mul]
    refine (Finset.sum_le_sum heach).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast; ring_nf
  rw [hm0]
  refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
  have hL : (((piece Pr p R Nprev j).om.L : ℝ) + 1) ≤ (2 : ℝ) ^ Mβ + 1 := by
    have : ((piece Pr p R Nprev j).om.L : ℝ) ≤ (2 : ℝ) ^ Mβ := by
      exact_mod_cast hLom.trans (Nat.pow_le_pow_right (by norm_num) hjMβ)
    linarith
  calc (((piece Pr p R Nprev j).om.L : ℝ) + 1) * (2 * T) ≤ ((2 : ℝ) ^ Mβ + 1) * (2 * T) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = ((2 : ℝ) ^ Mβ + 1) * 2 * Ac * Real.log p.N ^ (Cg * ↑ev + (Cg + C₀ + Cg * (↑eR + ↑Mβ + 1))) *
          p.N ^ (-3 : ℝ) := by rw [hT]; ring

/-- Lemma 4.8(g). Above a threshold, the forces that the truncation remainder of the phase leaves in
each piece `1 ≤ j ≤ M` are at most `N ^ (-2)`, in `C^m₀` for the temperature and in the velocity
norm for the vorticity. -/
theorem cnorm_phase_remainder_forces_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnorm p.m0 (biotSavart (Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by
  obtain ⟨N₁, A₁, a₁, -, hθ⟩ := cnorm_phase_remainder_temperature_le Pr β Cg
  obtain ⟨N₂, A₂, a₂, -, hω⟩ := velCnorm_phase_remainder_vorticity_le Pr β Cg
  obtain ⟨N₃, habs₁⟩ := exists_log_rpow_mul_le A₁ a₁
  obtain ⟨N₄, habs₂⟩ := exists_log_rpow_mul_le A₂ a₂
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA hP j hj1 hjM t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₄ : N₄ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  exact ⟨(hθ p hp hN₁ R K Nprev hG hS hA j hj1 hjM t ht).trans
      (ENNReal.ofReal_le_ofReal (habs₁ p.N hN₃ hN1)),
    (hω p hp hN₂ R K Nprev hG hS hA hP j hj1 hjM t ht).trans
      (ENNReal.ofReal_le_ofReal (habs₂ p.N hN₄ hN1))⟩

/-- Advection of a smooth function by a smooth field is smooth, and compactly supported when the
function is. -/
theorem contDiff_advect {u : R2 → R2} {f : R2 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (advect u f) ∧ (HasCompactSupport f → HasCompactSupport (advect u f)) := by
  have hpd : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i f) := fun i ↦ contDiff_top_partialDeriv (i := i) hf
  have hui : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ u x i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have hfun : advect u f = fun x ↦ u x 0 * pd 0 f x + u x 1 * pd 1 f x := by rfl
  rw [hfun]
  refine ⟨((hui 0).mul (hpd 0)).add ((hui 1).mul (hpd 1)), fun hc ↦ ?_⟩
  exact ((HasCompactSupport.partialDeriv hc 0).mul_left).add
      ((HasCompactSupport.partialDeriv hc 1).mul_left)

/-- Advection vanishes where the advecting field vanishes. -/
theorem advect_eq_zero_of_vel_eq_zero {K : Set R2} {u : R2 → R2}
    (hu : ∀ x ∉ K, u x = 0) (f : R2 → ℝ) :
    ∀ x ∉ K, advect u f x = 0 := by
  intro x hx
  unfold advect
  rw [hu x hx]
  simp

/-- A function vanishing off a compact closed set has compact support. -/
theorem hasCompactSupport_of_eq_zero_off {K : Set R2} (hK : IsCompact K)
    (hKc : IsClosed K) {f : R2 → ℝ}
    (h : ∀ x ∉ K, f x = 0) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset hK (isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ by_contra fun h' ↦ (Function.mem_support.mp hx) (h x h')) hKc)

/-- `EnvHyp` at order `imax` implies it at any lower order. -/
private theorem envHyp_mono_order {g : R2 → ℝ} {ℓ' G0 lam Nl : ℝ} {imax imax' : ℕ}
    (hle : imax' ≤ imax)
    (h : EnvHyp g ℓ' G0 lam Nl imax) : EnvHyp g ℓ' G0 lam Nl imax' :=
  ⟨h.smooth, h.supp, h.G0_nonneg, h.one_le_lam, h.lam_le, h.lam_ell, fun i hi ↦
    h.bound i (hi.trans hle)⟩

/-- Above a threshold, the terms into which the good force of piece `j`, `1 ≤ j ≤ M`, splits
(the quadratic mean, the two leaks, the advection terms, the transport and the phase remainder)
are smooth and compactly supported. This lets the velocity norm split over the sum. -/
private theorem contDiff_good_force_terms (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ContDiff ℝ ∞ (Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev j) j t) ∧
        ContDiff ℝ ∞ (Def46.FgTh_leakSelf R p.N (pieceFam Pr p R Nprev j) j t) ∧
        ContDiff ℝ ∞ (Def46.FgTh_leakOlder R p.N (pieceFam Pr p R Nprev j) j t) ∧
        ContDiff ℝ ∞ (advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev j) j) t y -
            Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Th t)) ∧
        ContDiff ℝ ∞ (advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t)
            (fun y ↦ B.Th t y - B.PMTh p.M t y)) ∧
        ContDiff ℝ ∞ (Def46.FgTh_transport R p.N (pieceFam Pr p R Nprev j) j t) ∧
        ContDiff ℝ ∞ (Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev j) j t) ∧
        (ContDiff ℝ ∞ (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev j) j t)) ∧
        (ContDiff ℝ ∞ (Def46.FgOm_leakSelf R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46.FgOm_leakSelf R p.N (pieceFam Pr p R Nprev j) j t)) ∧
        (ContDiff ℝ ∞ (Def46.FgOm_leakOlder R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46.FgOm_leakOlder R p.N (pieceFam Pr p R Nprev j) j t)) ∧
        (ContDiff ℝ ∞ (advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev j) j) t y -
            Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Om t)) ∧
          HasCompactSupport (advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev j) j) t y -
            Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Om t))) ∧
        (ContDiff ℝ ∞ (advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t)
            (fun y ↦ B.Om t y - B.PMOm p.M t y)) ∧
          HasCompactSupport (advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t)
            (fun y ↦ B.Om t y - B.PMOm p.M t y))) ∧
        (ContDiff ℝ ∞ (Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev j) j t)) ∧
        (ContDiff ℝ ∞ (Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev j) j t) ∧
          HasCompactSupport (Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev j) j t)) := by
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨N₁, hup⟩ := exists_envBoundUpTo_uniform Pr β Cg
  obtain ⟨C₀, hC₀1, hC₀⟩ := hup Mβ (2 * Mβ + 2)
  obtain ⟨N₂, henvs⟩ := piece_vorticity_envHyp Pr β Cg
  obtain ⟨N₃, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N₄, hsm⟩ := piece_smooth Pr β Cg
  obtain ⟨N₅, hsumTo⟩ := sumTo_envHyp Pr β Cg
  obtain ⟨N₆, hquad⟩ := contDiff_quad_terms Pr β Cg
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆), ?_⟩
  intro p hp hN κ B R K Nprev hG hS hGl hA hP j hj1 hjM t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩, hN₅, hN₆⟩ := hN
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hjMβ : j ≤ Mβ := hM ▸ hjM
  have hwf := hS.wf
  have hPH := hph p hp hN₃ R K Nprev hG hS t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog0 : 0 ≤ Real.log p.N := Real.log_nonneg hN1
  obtain ⟨hnu0, -⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  have hTh : ContDiff ℝ ∞ (B.Th t) := brace_split_aux_Th B hwf t ht
  have hU : ContDiff ℝ ∞ (B.U t) := contDiff_U B hwf t ht
  have hOm : ContDiff ℝ ∞ (B.Om t) := brace_split_aux_Om B hwf t ht
  have hOmc : HasCompactSupport (B.Om t) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) K.P) (isClosed_tsupport _)
      (hGl.omSupp t ht)
  have hThd : ContDiff ℝ ∞ (fun y ↦ B.Th t y - B.PMTh p.M t y) :=
    hTh.sub (brace_split_aux_taylor _ _)
  have hOmd : ContDiff ℝ ∞ (fun y ↦ B.Om t y - B.PMOm p.M t y) :=
    hOm.sub (brace_split_aux_taylor _ _)
  have hPMUi : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ B.PMU p.M t x i) := by
    intro i
    have : (fun x ↦ B.PMU p.M t x i) = Analysis.taylorTrunc p.M (fun y ↦ B.U t y i) := by
      funext x; fin_cases i <;> simp [Background.PMU, Analysis.taylorTruncVec]
    rw [this]; exact brace_split_aux_taylor _ _
  have hPMU : ContDiff ℝ ∞ (B.PMU p.M t) := contDiff_euclidean.2 hPMUi
  have hUd : ContDiff ℝ ∞ (fun y ↦ B.U t y - B.PMU p.M t y) := hU.sub hPMU
  have hXs : ContDiff ℝ ∞ (R.X t) := contDiff_of_phaseHyp _ _ _ _ _ hPH
  have hphs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (fun x ↦ Pres2.phase R.X p.N l q t x) :=
    fun l q ↦ by
    unfold Pres2.phase; exact (contDiff_const.mul hXs).add contDiff_const
  have hadv : ContDiff ℝ ∞ (advect (B.PMU p.M t) (R.X t)) := (contDiff_advect hPMU hXs).1
  have hRXs : ContDiff ℝ ∞ (R.RX t) := by
    change ContDiff ℝ ∞ (fun x ↦ advect (B.PMU p.M t) (R.X t) x -
      Analysis.taylorTrunc p.M (advect (B.PMU p.M t) (R.X t)) x)
    exact hadv.sub (brace_split_aux_taylor _ _)
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  set Kc : Set R2 := Metric.closedBall (0 : R2) (max (p.gammaStar * p.ell) K.P)
  have hKc : IsClosed Kc := Metric.isClosed_closedBall
  have hKcpt : IsCompact Kc := isCompact_closedBall _ _
  have hballK : Metric.ball (0 : R2) (p.gammaStar * p.ell) ⊆ Kc :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hgj : ∀ (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((pieceFam Pr p R Nprev j j).th.g l q t) ∧
        tsupport ((pieceFam Pr p R Nprev j j).th.g l q t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
      (ContDiff ℝ ∞ ((pieceFam Pr p R Nprev j j).om.g l q t) ∧
        tsupport ((pieceFam Pr p R Nprev j j).om.g l q t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell)) := by
    intro l q
    rw [hZj]
    have h1 := hsm p hp hN₄ R K Nprev hG hS j hj1 t ht l q
    have h2 := hsp j hj1 l q
    exact ⟨⟨h1.1.1, h2.1.trans hball⟩, ⟨h1.2.1.1, h2.2.1.trans hball⟩⟩
  have hvanj : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ Kc, (pieceFam Pr p R Nprev j j).om.g l sl t x = 0 :=
    fun l sl x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hballK ((hgj l sl).2.2 h))
  have hRj := contDiff_realTh_realOm R.X t hXs p.N (pieceFam Pr p R Nprev j j) (p.gammaStar * p.ell)
    (fun l _ q ↦ (hgj l q).1) (fun l _ q ↦ (hgj l q).2)
  have hUp : EnvBoundUpTo Pr p R Nprev C₀ j (2 * Mβ + 2) :=
    hC₀ p hp hN₁ R K Nprev hG hS hA j hj1 hjMβ
  have hgsum : ∀ n ≤ j, ∀ (l : ℕ) (q : Fin 2),
      (ContDiff ℝ ∞ ((Def46.sumTo (pieceFam Pr p R Nprev j) n).th.g l q t) ∧
        tsupport ((Def46.sumTo (pieceFam Pr p R Nprev j) n).th.g l q t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
      (ContDiff ℝ ∞ ((Def46.sumTo (pieceFam Pr p R Nprev j) n).om.g l q t) ∧
        tsupport ((Def46.sumTo (pieceFam Pr p R Nprev j) n).om.g l q t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell)) := by
    intro n hn l q
    obtain ⟨hz0, -, hE⟩ := hsumTo p hp hN₅ R K Nprev hG hS hA C₀ j (2 * Mβ + 2) hUp n hn t ht
    rcases Nat.eq_zero_or_pos l with hl0 | hl
    · subst hl0
      rw [(hz0 q).1, (hz0 q).2]
      exact ⟨⟨contDiff_const, by simp⟩, ⟨contDiff_const, by simp⟩⟩
    · exact ⟨⟨(hE l hl q).1.smooth, (hE l hl q).1.supp⟩, ⟨(hE l hl q).2.smooth, (hE l hl q).2.supp⟩⟩
  have hRs :
      ∀ n ≤ j, (ContDiff ℝ ∞ (Pres2.realTh R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) n) t) ∧
        tsupport (Pres2.realTh R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) n) t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        HasCompactSupport (Pres2.realTh R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) n) t)) ∧
      (ContDiff ℝ ∞ (Pres2.realOm R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) n) t) ∧
        tsupport (Pres2.realOm R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) n) t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        HasCompactSupport (Pres2.realOm R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) n) t)) :=
    fun n hn ↦ contDiff_realTh_realOm R.X t hXs p.N _ (p.gammaStar * p.ell)
      (fun l _ q ↦ (hgsum n hn l q).1) (fun l _ q ↦ (hgsum n hn l q).2)
  obtain ⟨Cu, _, eu, hud⟩ := exists_velCnorm_biotSavart_realOm_sub_uMfun_le 0 p.M
  obtain ⟨⟨hzj, -, hEj⟩, ⟨hzs, -, hEs⟩⟩ :=
    henvs p hp hN₂ R K Nprev hG hS hA C₀ hC₀1 j (2 * Mβ + 2) hj1 hjM hUp t ht
  obtain ⟨_, -, -, hgr0, -⟩ := envScale_bounds p R hA t ht j hj1 hN1
  have hG0c : 0 ≤ B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
      (R.growth t * p.thetaSeed) := by positivity
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := by positivity
  have himax : 0 + 2 * p.M + 2 ≤ 2 * Mβ + 2 := by rw [hM]; omega
  have hUDj := hud R.X t p.gammaStar K.CX _ hPH p.N hN1 (pieceFam Pr p R Nprev j j) _
      _ hG0c hlam0 hzj
    (fun l hl hlL q ↦ envHyp_mono_order himax (hEj l hl hlL q))
  have hUDs := hud R.X t p.gammaStar K.CX _ hPH p.N hN1
      (Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1))
    _ _ hG0c hlam0 hzs (fun l hl hlL q ↦ envHyp_mono_order himax (hEs l hl hlL q))
  have huExj : ContDiff ℝ ∞ (Def46.uEx R p.N (pieceFam Pr p R Nprev j j) t) :=
    biotSavart_contDiff hP _ hUDj.1 hUDj.2.1
  have hdiffj : ContDiff ℝ ∞ (fun y ↦ Def46.uEx R p.N (pieceFam Pr p R Nprev j j) t y -
      Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t y) := hUDj.2.2.2.1
  have hdiffs : ContDiff ℝ ∞ (fun y ↦
      Def46.uEx R p.N (Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y -
      Def46.uMf R p.N (Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y) := hUDs.2.2.2.1
  have huMfj : ContDiff ℝ ∞ (Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t) := by
    have e : Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t = fun y ↦
        Def46.uEx R p.N (pieceFam Pr p R Nprev j j) t y -
          (Def46.uEx R p.N (pieceFam Pr p R Nprev j j) t y -
            Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t y) := by
      norm_num
    rw [e]; exact huExj.sub hdiffj
  have huMfz : ∀ x ∉ Kc, Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t x = 0 := fun x hx ↦ by
    unfold Def46.uMf; exact uMfun_eq_zero_off hKc p.M R.X p.N hvanj x hx
  refine ⟨(hquad p hp hN₆ R K Nprev hG hS hA j hj1 hjM t ht).1.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_advect hdiffj (hRs j le_rfl).1.1).1
  · exact (contDiff_advect hdiffs hRj.1.1).1
  · exact (contDiff_advect hdiffj hTh).1
  · exact (contDiff_advect huMfj hThd).1
  · exact (contDiff_advect hUd hRj.1.1).1
  · unfold Def46.FgTh_RX
    exact ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦
      (((hgj l q).1.1.mul (contDiff_const.mul hRXs)).mul (Real.contDiff_cos.comp (hphs l q)))
  · obtain ⟨h1, h2⟩ := (hquad p hp hN₆ R K Nprev hG hS hA j hj1 hjM t ht).2
    exact ⟨h1, IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (p.gammaStar * p.ell))
      (isClosed_tsupport _) (h2.trans Metric.ball_subset_closedBall)⟩
  · have h := contDiff_advect hdiffj (hRs j le_rfl).2.1
    exact ⟨h.1, h.2 (hRs j le_rfl).2.2.2⟩
  · have h := contDiff_advect hdiffs hRj.2.1
    exact ⟨h.1, h.2 hRj.2.2.2⟩
  · have h := contDiff_advect hdiffj hOm
    exact ⟨h.1, h.2 hOmc⟩
  · have h := contDiff_advect huMfj hOmd
    exact ⟨h.1, hasCompactSupport_of_eq_zero_off hKcpt hKc (advect_eq_zero_of_vel_eq_zero huMfz _)⟩
  · have h := contDiff_advect hUd hRj.2.1
    exact ⟨h.1, h.2 hRj.2.2.2⟩
  · constructor
    · unfold Def46.FgOm_RX
      exact (ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦
        (((hgj l q).2.1.mul (contDiff_const.mul hRXs)).mul (Real.contDiff_sin.comp (hphs l q)))).neg
    · refine hasCompactSupport_of_eq_zero_off hKcpt hKc fun x hx ↦ ?_
      unfold Def46.FgOm_RX
      rw [neg_eq_zero]
      exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        rw [hvanj l q x hx]; simp

/-- For `N ≥ 16`, `N ^ (-1/2)/10 + N ^ (-1) + 12 N ^ (-2) ≤ N ^ (-1/2)`. -/
private theorem good_forces_arith {N : ℝ} (hN : 16 ≤ N) :
    N ^ (-(1 / 2 : ℝ)) / 10 + N ^ (-(1 : ℝ)) + 12 * N ^ (-(2 : ℝ)) ≤ N ^ (-(1 / 2 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  set s := N ^ (-(1 / 2 : ℝ)) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hN0.le _
  have hs4 : s ≤ 1 / 4 := by
    rw [hs, Real.rpow_neg hN0.le, ← Real.sqrt_eq_rpow, one_div]
    refine inv_anti₀ (by norm_num) ?_
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hN
  have h1 : N ^ (-(1 : ℝ)) = s * s := by rw [hs, ← Real.rpow_add hN0]; norm_num
  have h2 : N ^ (-(2 : ℝ)) = (s * s) * (s * s) := by
    rw [← h1, ← Real.rpow_add hN0]; norm_num
  rw [h1, h2]
  have ha : s * s ≤ s * (1 / 4) := mul_le_mul_of_nonneg_left hs4 hs0
  have hb : (s * s) * (s * s) ≤ (s * (1 / 4)) * ((1 / 4) * (1 / 4)) :=
    mul_le_mul ha (mul_le_mul hs4 hs4 hs0 (by norm_num)) (mul_nonneg hs0 hs0) (by positivity)
  nlinarith

/-- `ofReal a` plus six copies of `ofReal b` is `ofReal (a + 6b)` for nonnegative `a`, `b`. -/
private theorem ofReal_add_six_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal b + ENNReal.ofReal b + ENNReal.ofReal b +
      ENNReal.ofReal b + ENNReal.ofReal b = ENNReal.ofReal (a + 6 * b) := by
  have e : a + 6 * b = ((((((a + b) + b) + b) + b) + b) + b) := by ring
  rw [e, ENNReal.ofReal_add (by positivity) hb, ENNReal.ofReal_add (by positivity) hb,
    ENNReal.ofReal_add (by positivity) hb, ENNReal.ofReal_add (by positivity) hb,
    ENNReal.ofReal_add (by positivity) hb, ENNReal.ofReal_add ha hb]

/-- The `C^m` norm of a sum of seven smooth functions is at most the sum of their norms. -/
theorem cnorm_add_seven_le {m : ℕ} {f1 f2 f3 f4 f5 f6 f7 : R2 → ℝ}
    (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2) (h3 : ContDiff ℝ ∞ f3) (h4 : ContDiff ℝ ∞ f4)
    (h5 : ContDiff ℝ ∞ f5) (h6 : ContDiff ℝ ∞ f6) (h7 : ContDiff ℝ ∞ f7) :
    Analysis.cnorm m (fun x ↦ ((((f1 x + f2 x) + f3 x) + (f4 x + f5 x)) + f6 x) + f7 x) ≤
      Analysis.cnorm m f1 + Analysis.cnorm m f2 + Analysis.cnorm m f3 + Analysis.cnorm m f4 +
        Analysis.cnorm m f5 +
        Analysis.cnorm m f6 + Analysis.cnorm m f7 := by
  have hk : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ m f :=
    fun h ↦ h.of_le (by exact_mod_cast le_top)
  have s12 : ContDiff ℝ ∞ (fun x ↦ f1 x + f2 x) := h1.add h2
  have s123 : ContDiff ℝ ∞ (fun x ↦ (f1 x + f2 x) + f3 x) := s12.add h3
  have s45 : ContDiff ℝ ∞ (fun x ↦ f4 x + f5 x) := h4.add h5
  have s5' : ContDiff ℝ ∞ (fun x ↦ ((f1 x + f2 x) + f3 x) + (f4 x + f5 x)) := s123.add s45
  have s6' : ContDiff ℝ ∞ (fun x ↦ (((f1 x + f2 x) + f3 x) + (f4 x + f5 x)) + f6 x) := s5'.add h6
  have t7 := Analysis.cnorm_add_le (hk s6') (hk h7)
  have t6 := Analysis.cnorm_add_le (hk s5') (hk h6)
  have t5 := Analysis.cnorm_add_le (hk s123) (hk s45)
  have t3 := Analysis.cnorm_add_le (hk s12) (hk h3)
  have t45 := Analysis.cnorm_add_le (hk h4) (hk h5)
  have t2 := Analysis.cnorm_add_le (hk h1) (hk h2)
  have r := t7.trans ((add_le_add t6 le_rfl).trans ((add_le_add (add_le_add t5 le_rfl) le_rfl).trans
    ((add_le_add (add_le_add (add_le_add t3 t45) le_rfl) le_rfl).trans
      (add_le_add (add_le_add (add_le_add (add_le_add t2 le_rfl) le_rfl) le_rfl) le_rfl))))
  simpa only [add_assoc] using r

/-- The velocity norm of the Biot–Savart velocity of a sum of seven smooth compactly supported
functions is at most the sum of the seven velocity norms. -/
theorem velCnorm_biotSavart_add_seven_le {m : ℕ}
    {f1 f2 f3 f4 f5 f6 f7 : R2 → ℝ}
    (h1 : ContDiff ℝ ∞ f1 ∧ HasCompactSupport f1) (h2 : ContDiff ℝ ∞ f2 ∧ HasCompactSupport f2)
    (h3 : ContDiff ℝ ∞ f3 ∧ HasCompactSupport f3) (h4 : ContDiff ℝ ∞ f4 ∧ HasCompactSupport f4)
    (h5 : ContDiff ℝ ∞ f5 ∧ HasCompactSupport f5) (h6 : ContDiff ℝ ∞ f6 ∧ HasCompactSupport f6)
    (h7 : ContDiff ℝ ∞ f7 ∧ HasCompactSupport f7) :
    velCnorm m (biotSavart (fun x ↦ ((((f1 x + f2 x) + f3 x) + (f4 x + f5 x)) + f6 x) + f7 x)) ≤
      velCnorm m (biotSavart f1) + velCnorm m (biotSavart f2) + velCnorm m (biotSavart f3) +
        velCnorm m (biotSavart f4) + velCnorm m (biotSavart f5) + velCnorm m (biotSavart f6) +
        velCnorm m (biotSavart f7) := by
  have hP := Lit.potential_theory_R2
  have s12 : ContDiff ℝ ∞ (fun x ↦ f1 x + f2 x) ∧ HasCompactSupport (fun x ↦ f1 x + f2 x) :=
    ⟨h1.1.add h2.1, h1.2.add h2.2⟩
  have s123 : ContDiff ℝ ∞ (fun x ↦ (f1 x + f2 x) + f3 x) ∧
      HasCompactSupport (fun x ↦ (f1 x + f2 x) + f3 x) :=
    ⟨s12.1.add h3.1, s12.2.add h3.2⟩
  have s45 : ContDiff ℝ ∞ (fun x ↦ f4 x + f5 x) ∧ HasCompactSupport (fun x ↦ f4 x + f5 x) :=
    ⟨h4.1.add h5.1, h4.2.add h5.2⟩
  have s5' : ContDiff ℝ ∞ (fun x ↦ ((f1 x + f2 x) + f3 x) + (f4 x + f5 x)) ∧
      HasCompactSupport (fun x ↦ ((f1 x + f2 x) + f3 x) + (f4 x + f5 x)) :=
    ⟨s123.1.add s45.1, s123.2.add s45.2⟩
  have s6' : ContDiff ℝ ∞ (fun x ↦ (((f1 x + f2 x) + f3 x) + (f4 x + f5 x)) + f6 x) ∧
      HasCompactSupport (fun x ↦ (((f1 x + f2 x) + f3 x) + (f4 x + f5 x)) + f6 x) :=
    ⟨s5'.1.add h6.1, s5'.2.add h6.2⟩
  have hb : ∀ {f : R2 → ℝ}, ContDiff ℝ ∞ f ∧ HasCompactSupport f → ContDiff ℝ ∞ (biotSavart f) :=
    fun h ↦ biotSavart_contDiff hP _ h.1 h.2
  have t7 :
      velCnorm m (biotSavart (fun x ↦ ((((f1 x + f2 x) + f3 x) + (f4 x + f5 x)) + f6 x) + f7 x)) ≤
      velCnorm m (biotSavart (fun x ↦ (((f1 x + f2 x) + f3 x) + (f4 x + f5 x)) + f6 x)) +
        velCnorm m (biotSavart f7) := by
    rw [biotSavart_add _ _ s6'.1 s6'.2 h7.1 h7.2]
    exact velCnorm_add_le m _ _ (hb s6') (hb h7)
  have t6 : velCnorm m (biotSavart (fun x ↦ (((f1 x + f2 x) + f3 x) + (f4 x + f5 x)) + f6 x)) ≤
      velCnorm m (biotSavart (fun x ↦ ((f1 x + f2 x) + f3 x) + (f4 x + f5 x))) +
        velCnorm m (biotSavart f6) := by
    rw [biotSavart_add _ _ s5'.1 s5'.2 h6.1 h6.2]
    exact velCnorm_add_le m _ _ (hb s5') (hb h6)
  have t5 : velCnorm m (biotSavart (fun x ↦ ((f1 x + f2 x) + f3 x) + (f4 x + f5 x))) ≤
      velCnorm m (biotSavart (fun x ↦ (f1 x + f2 x) + f3 x)) +
        velCnorm m (biotSavart (fun x ↦ f4 x + f5 x)) := by
    rw [biotSavart_add _ _ s123.1 s123.2 s45.1 s45.2]
    exact velCnorm_add_le m _ _ (hb s123) (hb s45)
  have t3 : velCnorm m (biotSavart (fun x ↦ (f1 x + f2 x) + f3 x)) ≤
      velCnorm m (biotSavart (fun x ↦ f1 x + f2 x)) + velCnorm m (biotSavart f3) := by
    rw [biotSavart_add _ _ s12.1 s12.2 h3.1 h3.2]
    exact velCnorm_add_le m _ _ (hb s12) (hb h3)
  have t45 : velCnorm m (biotSavart (fun x ↦ f4 x + f5 x)) ≤
      velCnorm m (biotSavart f4) + velCnorm m (biotSavart f5) := by
    rw [biotSavart_add _ _ h4.1 h4.2 h5.1 h5.2]
    exact velCnorm_add_le m _ _ (hb h4) (hb h5)
  have t2 : velCnorm m (biotSavart (fun x ↦ f1 x + f2 x)) ≤
      velCnorm m (biotSavart f1) + velCnorm m (biotSavart f2) := by
    rw [biotSavart_add _ _ h1.1 h1.2 h2.1 h2.2]
    exact velCnorm_add_le m _ _ (hb h1) (hb h2)
  have r := t7.trans ((add_le_add t6 le_rfl).trans ((add_le_add (add_le_add t5 le_rfl) le_rfl).trans
    ((add_le_add (add_le_add (add_le_add t3 t45) le_rfl) le_rfl).trans
      (add_le_add (add_le_add (add_le_add (add_le_add t2 le_rfl) le_rfl) le_rfl) le_rfl))))
  simpa only [add_assoc] using r

/-- Above a threshold, the good temperature force `FgTh` of each piece `1 ≤ j ≤ M` is at most
`N ^ (-1) + 6 N ^ (-2)` in `C^m₀`. -/
private theorem cnorm_good_temperature_force_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46.FgTh R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(1 : ℝ)) + 6 * p.N ^ (-(2 : ℝ))) := by
  obtain ⟨N₀, hreg⟩ := contDiff_good_force_terms Pr β Cg
  obtain ⟨Nb, Cb, hb⟩ := cnorm_quad_temperature_le Pr β Cg
  obtain ⟨Nd, hd⟩ := cnorm_leak_brace_le Pr β Cg
  obtain ⟨Ne, he⟩ := cnorm_advect_taylor_remainder_le Pr β Cg
  obtain ⟨Nf, hf⟩ := cnorm_transport_term_le Pr β Cg
  obtain ⟨Ng, hg⟩ := cnorm_phase_remainder_forces_le Pr β Cg
  refine ⟨max (max (max N₀ Nb) (max Nd Ne)) (max Nf Ng), ?_⟩
  intro p hp hN κ B R K Nprev hG hS hGl hA hP j hj1 hjM t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN₀, hNb⟩, hNd, hNe⟩, hNf, hNg⟩ := hN
  have hwf := hS.wf
  have hNpos : 0 < p.N := p.N_pos
  obtain ⟨r1, r2, r3, r4a, r4b, r5, r6, -⟩ := hreg p hp hN₀ R K Nprev hG hS hGl hA hP j hj1 hjM t ht
  have b1 := (hb p hp hNb R K Nprev hG hS hA hP j hj1 hjM t ht).2
  obtain ⟨b2, b3, b4a, -⟩ := hd p hp hNd R K Nprev hG hS hGl hA hP j hj1 hjM t ht
  have b4b := (he p hp hNe R K Nprev hG hS hA hP j hj1 hjM t ht).1
  have b5 := (hf p hp hNf R K Nprev hG hS hA hP j hj1 hjM t ht).1
  have b6 := (hg p hp hNg R K Nprev hG hS hA hP j hj1 hjM t ht).1
  have eθ : Def46.FgTh R p.N (pieceFam Pr p R Nprev j) j t = fun x ↦
      ((((Def46.FgTh_quad R p.N (pieceFam Pr p R Nprev j) j t x +
          Def46.FgTh_leakSelf R p.N (pieceFam Pr p R Nprev j) j t x) +
        Def46.FgTh_leakOlder R p.N (pieceFam Pr p R Nprev j) j t x) +
        (advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev j) j) t y -
            Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Th t) x +
          advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
            B.Th t y - B.PMTh p.M t y) x)) +
        Def46.FgTh_transport R p.N (pieceFam Pr p R Nprev j) j t x) +
        Def46.FgTh_RX R p.N (pieceFam Pr p R Nprev j) j t x := by
    funext x
    rw [← (brace_split p R (pieceFam Pr p R Nprev j) j hwf t ht x).1]
    rfl
  rw [eθ]
  refine (cnorm_add_seven_le r1 r2 r3 r4a r4b r5 r6).trans ?_
  calc _ ≤ ENNReal.ofReal (p.N ^ (-(1 : ℝ))) + ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(2 : ℝ))) + ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(2 : ℝ))) + ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by gcongr
    _ = ENNReal.ofReal (p.N ^ (-(1 : ℝ)) + 6 * p.N ^ (-(2 : ℝ))) :=
        ofReal_add_six_mul _ _ (by positivity) (by positivity)

/-- Above a threshold, the good vorticity force `FgOm` of each piece `1 ≤ j ≤ M` has velocity norm
at most `N ^ (-1/2)/10 + 6 N ^ (-2)`. -/
private theorem velCnorm_good_vorticity_force_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        velCnorm p.m0 (biotSavart (Def46.FgOm R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)) / 10 + 6 * p.N ^ (-(2 : ℝ))) := by
  obtain ⟨N₀, hreg⟩ := contDiff_good_force_terms Pr β Cg
  obtain ⟨Nc, Cc, hc⟩ := cnorm_quad_vorticity_le Pr β Cg
  obtain ⟨Nd, hd⟩ := cnorm_leak_brace_le Pr β Cg
  obtain ⟨Ne, he⟩ := cnorm_advect_taylor_remainder_le Pr β Cg
  obtain ⟨Nf, hf⟩ := cnorm_transport_term_le Pr β Cg
  obtain ⟨Ng, hg⟩ := cnorm_phase_remainder_forces_le Pr β Cg
  refine ⟨max (max (max N₀ Nc) (max Nd Ne)) (max Nf Ng), ?_⟩
  intro p hp hN κ B R K Nprev hG hS hGl hA hP j hj1 hjM t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN₀, hNc⟩, hNd, hNe⟩, hNf, hNg⟩ := hN
  have hwf := hS.wf
  have hNpos : 0 < p.N := p.N_pos
  obtain ⟨-, -, -, -, -, -, -, o1, o2, o3, o4a, o4b, o5, o6⟩ :=
    hreg p hp hN₀ R K Nprev hG hS hGl hA hP j hj1 hjM t ht
  have b1 := (hc p hp hNc R K Nprev hG hS hA hP j hj1 hjM t ht).2
  obtain ⟨-, -, -, b2, b3, b4a⟩ := hd p hp hNd R K Nprev hG hS hGl hA hP j hj1 hjM t ht
  have b4b := (he p hp hNe R K Nprev hG hS hA hP j hj1 hjM t ht).2
  have b5 := (hf p hp hNf R K Nprev hG hS hA hP j hj1 hjM t ht).2
  have b6 := (hg p hp hNg R K Nprev hG hS hA hP j hj1 hjM t ht).2
  have eω : Def46.FgOm R p.N (pieceFam Pr p R Nprev j) j t = fun x ↦
      ((((Def46.FgOm_quad R p.N (pieceFam Pr p R Nprev j) j t x +
          Def46.FgOm_leakSelf R p.N (pieceFam Pr p R Nprev j) j t x) +
        Def46.FgOm_leakOlder R p.N (pieceFam Pr p R Nprev j) j t x) +
        (advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev j) j) t y -
            Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Om t) x +
          advect (Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t) (fun y ↦
            B.Om t y - B.PMOm p.M t y) x)) +
        Def46.FgOm_transport R p.N (pieceFam Pr p R Nprev j) j t x) +
        Def46.FgOm_RX R p.N (pieceFam Pr p R Nprev j) j t x := by
    funext x
    rw [← (brace_split p R (pieceFam Pr p R Nprev j) j hwf t ht x).2]
    rfl
  rw [eω]
  refine (velCnorm_biotSavart_add_seven_le o1 o2 o3 o4a o4b o5 o6).trans ?_
  calc _ ≤ ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)) / 10) + ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(2 : ℝ))) + ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(2 : ℝ))) + ENNReal.ofReal (p.N ^ (-(2 : ℝ))) +
        ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by gcongr
    _ = ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)) / 10 + 6 * p.N ^ (-(2 : ℝ))) :=
        ofReal_add_six_mul _ _ (by positivity) (by positivity)

/-- Lemma 4.8, the force of a layer. Above a threshold depending on the profiles, `β` and `Cg`,
under the gauge, stage, global and amplitude hypotheses, potential theory, and the burn-in
conditions `‖R̂(t, t_in)‖ ≤ e³` for `t ≤ t_in + 1/N_prev` and `1/N_prev ≤ 2/σ`: at every time of the
stage the good force of each piece `j ≤ M` is at most `N ^ (-1/2)` in `C^m₀` plus velocity norm, and
the error passed on by the last piece is at most `N ^ (-1)`. -/
theorem cnorm_good_forces_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ t ∈ Icc B.tIn B.τ,
        (∀ j ≤ p.M,
          Analysis.cnorm p.m0 (FgoodTh Pr p R Nprev j t) +
              velCnorm p.m0 (biotSavart (FgoodOm Pr p R Nprev j t)) ≤
            ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)))) ∧
        Analysis.cnorm p.m0 (Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) t) +
            velCnorm p.m0 (biotSavart (Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) t)) ≤
          ENNReal.ofReal (p.N ^ (-(1 : ℝ))) := by
  obtain ⟨Na, ha⟩ := cnorm_insertion_force_le Pr β Cg
  obtain ⟨Nh, hh⟩ := cnorm_last_error_le Pr β Cg
  obtain ⟨Nθ, hθ⟩ := cnorm_good_temperature_force_le Pr β Cg
  obtain ⟨Nω, hω⟩ := velCnorm_good_vorticity_force_le Pr β Cg
  refine ⟨max (max (max Na Nh) (max Nθ Nω)) 16, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hGl hA hP hramp3 hburn t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNa, hNh⟩, hNθ, hNω⟩, hN16⟩ := hN
  refine ⟨fun j hj ↦ ?_, hh p hp hNh R K Nprev hG hS hA hP t ht⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0; exact ha p hp hNa R K Nprev hG hS hA hP hramp3 hburn t ht
  · have eT : FgoodTh Pr p R Nprev j t = Def46.FgTh R p.N (pieceFam Pr p R Nprev j) j t := by
      funext x; simp only [FgoodTh, hjpos.ne', ite_false]
    have eO : FgoodOm Pr p R Nprev j t = Def46.FgOm R p.N (pieceFam Pr p R Nprev j) j t := by
      funext x; simp only [FgoodOm, hjpos.ne', ite_false]
    rw [eT, eO]
    have h1 := hθ p hp hNθ R K Nprev hG hS hGl hA hP j hjpos hj t ht
    have h2 := hω p hp hNω R K Nprev hG hS hGl hA hP j hjpos hj t ht
    calc _ ≤ ENNReal.ofReal (p.N ^ (-(1 : ℝ)) + 6 * p.N ^ (-(2 : ℝ))) +
          ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)) / 10 + 6 * p.N ^ (-(2 : ℝ))) := add_le_add h1 h2
      _ = ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)) / 10 + p.N ^ (-(1 : ℝ)) +
          12 * p.N ^ (-(2 : ℝ))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ))) := ENNReal.ofReal_le_ofReal (good_forces_arith hN16)

end Layer
end BoussinesqBlowup
