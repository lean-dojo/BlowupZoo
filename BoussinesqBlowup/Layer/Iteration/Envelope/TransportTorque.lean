/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.PresentationCalculus
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Layer.Iteration.ErrorRows

/-!
# The transport and torque rows of the error

Defines the source bound `SrcBoundAt` for the error `Ftilde i` passed on by the first `i` pieces:
each coefficient is at most `C (log N) ^ C envScale_i(t) N ^ (2βm)` in `C^m` with the extra factor
`N ^ (-3β)`. Under envelope bounds of the first `j` pieces, the transport rows
`exists_cnorm_ftTh_transport_le` and `exists_cnorm_ftOm_transport_le` gain `N ^ (-4β)` from the
Taylor gap of the background velocity (`cnorm_transport_coef_le`), and so do the torque rows
`exists_cnorm_ftOm_torqueCurv_le` and `exists_cnorm_ftOm_torqueEnv_le`. The envelope hypothesis
`EnvHyp` is monotone and closed under negation and sums (`envHyp_mono`, `envHyp_neg`, `envHyp_add`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The source bound of Lemma 4.7 for the error `Ftilde i` passed on by the first `i` pieces at time
`t`: each coefficient is at most `C (log N) ^ C envScale_i(t) N ^ (2βm) N ^ (-3β)` in `C^m`, with an
extra factor `ν l` for the vorticity of harmonic `l`. -/
@[expose] def SrcBoundAt (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B) (Nprev : ℝ) (C : ℝ)
    (i m : ℕ) (t : ℝ) : Prop :=
  ∀ (l : ℕ) (q : Fin 2),
    Analysis.cnorm m ((Ftilde Pr p R Nprev i).th.g l q t) ≤
      ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R i t * lamPow p m * p.N ^ (-(3 * p.β))) ∧
    Analysis.cnorm m ((Ftilde Pr p R Nprev i).om.g l q t) ≤
      ENNReal.ofReal (B.nu κ p.N * l *
        (C * Real.log p.N ^ C * envScale p R i t * lamPow p m * p.N ^ (-(3 * p.β))))

/-- `C^m` bound for a product `g h` with `g` supported in `S`: if the derivatives of order `a` of
`g` are at most `Ag a`, those of order `b` of `h` on `S` at most `Bh b`, and `Ag a Bh b ≤ Mb` for
`a + b ≤ m`, the norm is at most `2 ^ m Mb`. -/
theorem cnorm_mul_le_of_tsupport_subset (S : Set R2) (m : ℕ) (g h : R2 → ℝ) (Ag Bh : ℕ → ℝ)
    (hg : ContDiff ℝ m g) (hh : ContDiff ℝ m h) (hsupp : tsupport g ⊆ S)
    (hA : ∀ u : List (Fin 2), u.length ≤ m → ∀ y, |iteratedPartialDeriv u g y| ≤ Ag u.length)
    (hB : ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ S, |iteratedPartialDeriv v h y| ≤ Bh v.length)
    (hA0 : ∀ a, 0 ≤ Ag a) (Mb : ℝ) (hM0 : 0 ≤ Mb) (hM : ∀ a b : ℕ, a + b ≤ m → Ag a * Bh b ≤ Mb) :
    Analysis.cnorm m (fun x ↦ g x * h x) ≤ ENNReal.ofReal (2 ^ m * Mb) := by
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  have hL := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod univ w g h Mb
      (hg.of_le (by exact_mod_cast hw))
    (hh.of_le (by exact_mod_cast hw)) ?_ x (mem_univ x)
  · exact hL.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) hM0)
  intro u v huv y _
  by_cases hy : y ∈ S
  · exact (mul_le_mul (hA u (by omega) y) (hB v (by omega) y hy) (abs_nonneg _) (hA0 _)).trans
      (hM u.length v.length (by omega))
  · rw [iteratedPartialDeriv_eq_zero_of_notMem hsupp u (y := y) hy, abs_zero, zero_mul]; exact hM0

/-- Under the gauge hypothesis, `N > 0`, `log N ≥ 1` and the gauge is at least 1. -/
theorem gauge_basic_bounds (p : LayerParams) {Cg : ℝ} {κ : ℝ}
    {B : Background} {K : S4Const}
    {Nprev : ℝ} (hG : GaugeHyp κ p B K Nprev Cg) :
    0 < p.N ∧ 1 ≤ Real.log p.N ∧ 0 < p.gauge Cg ∧ 1 ≤ p.gauge Cg := by
  have hN : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hN
  have hlog : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN
  have hg : 1 ≤ p.gauge Cg := by
    unfold LayerParams.gauge
    rcases le_or_gt 0 Cg with hc | _
    · exact Real.one_le_rpow hlog hc
    · have := hG.kappa
      have h1 : 0 < Real.log p.N := by linarith
      have : Real.log p.N ^ Cg ≥ 0 := Real.rpow_nonneg h1.le _
      obtain ⟨_, hk1, hk2⟩ := hG.kappa
      have hgpos : 0 < Real.log p.N ^ Cg := Real.rpow_pos_of_pos h1 _
      have h3 : (Real.log p.N ^ Cg)⁻¹ ≤ Real.log p.N ^ Cg := hk2.trans hk1
      by_contra hlt
      push Not at hlt
      have : 1 < (Real.log p.N ^ Cg)⁻¹ := one_lt_inv_iff₀.mpr ⟨hgpos, hlt⟩
      linarith
  exact ⟨hNpos, hlog, by linarith, hg⟩

/-- Any power of `log N` is eventually below any positive power of `N`. -/
theorem exists_log_rpow_le_rpow (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → Real.log N ^ a ≤ N ^ b := by
  obtain ⟨N₀, h⟩ := polylog_absorb 1 a b hb
  exact ⟨N₀, fun N hN ↦ (one_mul _).symm.le.trans (h N hN)⟩

/-- Scale bookkeeping for the transport row:
`N ^ (2β(a + 1)) (γ N ^ (-2β)) ^ max (3 - b) 0 ≤ γ³ N ^ (2βm) N ^ (-4β)` for `a + b ≤ m`. -/
theorem transport_row_scale_le (N β γ : ℝ) (hN : 1 ≤ N) (hβ : 0 < β) (hγ : 1 ≤ γ)
    (m a b : ℕ) (hab : a + b ≤ m) :
    N ^ (2 * β * ((a + 1 : ℕ) : ℝ)) * (γ * N ^ (-(2 * β))) ^ (max (3 - b) 0) ≤
      γ ^ 3 * (N ^ (2 * β * (m : ℝ)) * N ^ (-(4 * β))) := by
  have hNpos : 0 < N := by linarith
  set k : ℕ := max (3 - b) 0
  have hk3 : k ≤ 3 := by omega
  have hkab : ((a + 1 : ℕ) : ℝ) + 2 ≤ m + k := by
    have : a + 1 + 2 ≤ m + k := by omega
    exact_mod_cast this
  rw [mul_pow, ← Real.rpow_natCast (N ^ (-(2 * β))) k, ← Real.rpow_mul hNpos.le]
  calc N ^ (2 * β * ((a + 1 : ℕ) : ℝ)) * (γ ^ k * N ^ (-(2 * β) * k))
      = γ ^ k * N ^ (2 * β * ((a + 1 : ℕ) : ℝ) + -(2 * β) * k) := by rw [Real.rpow_add hNpos]; ring
    _ ≤ γ ^ 3 * N ^ (2 * β * m + -(4 * β)) := by
        apply mul_le_mul (pow_le_pow_right₀ hγ hk3) _ (Real.rpow_nonneg hNpos.le _) (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hN
        nlinarith
    _ = γ ^ 3 * (N ^ (2 * β * (m : ℝ)) * N ^ (-(4 * β))) := by rw [Real.rpow_add hNpos]

/-- Gauge bookkeeping for the transport row: the constants collect into `C L ^ C` for `C` large. -/
theorem transport_row_gauge_le (L C₀ Cg KM Pb γ C : ℝ) (m M : ℕ)
    (hL : 1 ≤ L) (hKM : 0 ≤ KM)
    (hPb1 : 1 ≤ Pb) (hPb : Pb ≤ L ^ Cg) (hγ0 : 0 ≤ γ) (hγ : γ ≤ L ^ Cg)
    (hC1 : 2 ^ (m + 1) * |C₀| * KM ≤ C) (hC2 : C₀ + Cg * ((M : ℝ) + 4) ≤ C) :
    2 ^ (m + 1) * (|C₀| * L ^ C₀) * (KM * Pb ^ (M + 1)) * γ ^ 3 ≤ C * L ^ C := by
  have hLpos : 0 < L := by linarith
  have h1 : Pb ^ (M + 1) ≤ L ^ (Cg * ((M : ℝ) + 1)) := by
    calc Pb ^ (M + 1) ≤ (L ^ Cg) ^ (M + 1) := pow_le_pow_left₀ (by linarith) hPb _
      _ = L ^ (Cg * ((M : ℝ) + 1)) := by cas
  have h2 : γ ^ 3 ≤ L ^ (Cg * 3) := by
    calc γ ^ 3 ≤ (L ^ Cg) ^ 3 := pow_le_pow_left₀ hγ0 hγ 3
      _ = L ^ (Cg * 3) := by cas
  have h3 : L ^ C₀ * L ^ (Cg * ((M : ℝ) + 1)) * L ^ (Cg * 3) ≤ L ^ C := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  calc 2 ^ (m + 1) * (|C₀| * L ^ C₀) * (KM * Pb ^ (M + 1)) * γ ^ 3
      = (2 ^ (m + 1) * |C₀| * KM) * (L ^ C₀ * Pb ^ (M + 1) * γ ^ 3) := by ring
    _ ≤ C * (L ^ C₀ * L ^ (Cg * ((M : ℝ) + 1)) * L ^ (Cg * 3)) := by
        apply mul_le_mul hC1 _ (by positivity) hC0
        have : 0 ≤ L ^ C₀ := Real.rpow_nonneg hLpos.le _
        gcongr
    _ ≤ C * L ^ C := mul_le_mul_of_nonneg_left h3 hC0

/-- The gradient of a supported amplitude times the Taylor gap of the background velocity
loses a factor `N ^ (-4β)` against the amplitude envelope. -/
theorem cnorm_transport_coef_le (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m : ℕ) (C₀ : ℝ), ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ (j : ℕ), ∀ t ∈ Icc B.tIn B.τ, ∀ (w σ : ℝ) (g : R2 → ℝ), 0 ≤ w → |σ| = 1 → ContDiff ℝ ∞ g →
      tsupport g ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      (∀ n ≤ m + 1, Analysis.cnorm n g ≤
        ENNReal.ofReal (w * (C₀ * Real.log p.N ^ C₀ * envScale p R j t * lamPow p n))) →
      Analysis.cnorm m (fun x ↦
        iteratedPartialDeriv [0] (fun y ↦ σ * g y) x *
          (Analysis.taylorTrunc p.M (fun y ↦ B.U t y 0) x -
          Analysis.taylorTrunc 1 (fun y ↦ B.U t y 0) x) +
        iteratedPartialDeriv [1] (fun y ↦ σ * g y) x *
          (Analysis.taylorTrunc p.M (fun y ↦ B.U t y 1) x -
          Analysis.taylorTrunc 1 (fun y ↦ B.U t y 1) x)) ≤
        ENNReal.ofReal (w * (C * Real.log p.N ^ C * envScale p R j t *
          lamPow p m * p.N ^ (-(4 * p.β)))) := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun m C₀ ↦ ⟨0, fun p hβ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦
      absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨N₂, hN₂⟩ := exists_log_rpow_le_rpow Cg (by positivity : 0 < 2 * β)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨KM, hKM⟩ : ∃ KM : ℝ, KM = ((M₀ : ℝ) + 1) ^ 2 *
      (((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) := ⟨_, rfl⟩
  have hKM0 : 0 ≤ KM := by rw [hKM]; positivity
  refine ⟨N₂, fun m C₀ ↦ ⟨2 ^ (m + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1, ?_⟩⟩
  intro p hβ hN2' κ B R K Nprev hG hS j t ht w σ g hw0 hσ hgs hgsupp hgE
  obtain ⟨a, hadef⟩ : ∃ a : Fin 2 → R2 → ℝ, a = fun i x ↦
      Analysis.taylorTrunc p.M (fun y ↦ B.U t y i) x -
        Analysis.taylorTrunc 1 (fun y ↦ B.U t y i) x :=
        ⟨_, rfl⟩
  obtain ⟨gt, hgtdef'⟩ : ∃ gt : R2 → ℝ, gt = fun x ↦ σ * g x := ⟨_, rfl⟩
  set C : ℝ := 2 ^ (m + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1 with hCdef
  suffices h : Analysis.cnorm m (fun x ↦ iteratedPartialDeriv [0] gt x * a 0 x +
      iteratedPartialDeriv [1] gt x * a 1 x) ≤
      ENNReal.ofReal (w * (C * Real.log p.N ^ C * envScale p R j t *
        lamPow p m * p.N ^ (-(4 * p.β)))) by
    grind
  obtain ⟨hNpos, hlog, hgpos, hg1⟩ := gauge_basic_bounds p hG
  have hC1 : 2 ^ (m + 1) * |C₀| * KM ≤ C := by
    have : 0 ≤ 2 ^ (m + 1) * KM := by positivity
    have := abs_nonneg C₀; have := abs_nonneg Cg
    nlinarith
  have hC2 : C₀ + Cg * ((M₀ : ℝ) + 4) ≤ C := by
    have := le_abs_self C₀; have := le_abs_self Cg
    have : Cg * ((M₀ : ℝ) + 4) ≤ ((M₀ : ℝ) + 4) * |Cg| := by nlinarith [abs_nonneg Cg]
    have : 0 ≤ 2 ^ (m + 1) * (|C₀| + 1) * KM := by positivity
    linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  set L := Real.log p.N with hLdef
  have hLpos : 0 < L := by linarith
  have hwf := hS.wf
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold LayerParams.M; rw [hβ]
  have hM1 : 1 ≤ p.M := by
    rw [hMeq, hM₀]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R j t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hS.growth_nonneg ht) hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < lamPow p a := fun a ↦ by
    unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have hγpos : 0 < p.gammaStar := by linarith
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ'pos : 0 < ℓ' := by positivity
  have hℓ'1 : ℓ' ≤ 1 := by
    rw [hℓ']
    have hγg : p.gammaStar ≤ L ^ Cg := hG.gammaStar
    have h2 := hN₂ p.N hN2'
    rw [← hLdef] at h2
    unfold LayerParams.ell
    rw [hβ]
    calc p.gammaStar * p.N ^ (-(2 * β)) ≤ L ^ Cg * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right hγg (Real.rpow_nonneg hNpos.le _)
      _ ≤ p.N ^ (2 * β) * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
      _ = 1 := by rw [← Real.rpow_add hNpos]; simp
  have hgts : ContDiff ℝ (⊤ : ℕ∞) gt := by rw [hgtdef']; exact contDiff_const.mul hgs
  have hGs : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (iteratedPartialDeriv [i] gt) := fun i ↦
    contDiff_top_iteratedPartialDeriv hgts [i]
  have hGsupp : ∀ i : Fin 2, tsupport (iteratedPartialDeriv [i] gt) ⊆
      Metric.closedBall (0 : R2) (2 * ℓ') := by
    intro i
    refine (tsupport_iteratedPartialDeriv_subset [i] _).trans ?_
    have h1 : tsupport gt ⊆ tsupport g := by
      rw [hgtdef', show (fun x ↦ σ * g x) = (fun _ ↦ σ) * g from rfl]
      exact tsupport_mul_subset_right
    refine h1.trans (hgsupp.trans ?_)
    intro x hx
    rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hx; linarith
  set A0 : ℝ := |C₀| * L ^ C₀ * envScale p R j t with hA0
  have hA00 : 0 ≤ A0 := by have : 0 < L ^ C₀ := Real.rpow_pos_of_pos hLpos _; positivity
  have hAg : ∀ (i : Fin 2) (u : List (Fin 2)), u.length ≤ m → ∀ y,
      |iteratedPartialDeriv u (iteratedPartialDeriv [i] gt) y| ≤
          w * A0 * lamPow p (u.length + 1) := by
    intro i u hu y
    rw [← Analysis.iterPartial_append, hgtdef', Analysis.iterPartial_const_mul,
        abs_mul, hσ, one_mul]
    have h1 := hgE (u.length + 1) (by omega)
    have h2 : Analysis.cnorm (u.length + 1) g ≤
        ENNReal.ofReal (w * A0 * lamPow p (u.length + 1)) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA0]
      have h0 : 0 ≤ L ^ C₀ * envScale p R j t * lamPow p (u.length + 1) := by cas
      have : C₀ * Real.log p.N ^ C₀ * envScale p R j t * lamPow p (u.length + 1) ≤
          |C₀| * L ^ C₀ * envScale p R j t * lamPow p (u.length + 1) := by
        calc C₀ * Real.log p.N ^ C₀ * envScale p R j t * lamPow p (u.length + 1)
            = C₀ * (L ^ C₀ * envScale p R j t * lamPow p (u.length + 1)) := by rw [hLdef]; ring
          _ ≤ |C₀| * (L ^ C₀ * envScale p R j t * lamPow p (u.length + 1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h0
          _ = _ := by ring
      calc w * (C₀ * Real.log p.N ^ C₀ * envScale p R j t * lamPow p (u.length + 1))
          ≤ w * (|C₀| * L ^ C₀ * envScale p R j t * lamPow p (u.length + 1)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le (by have := hlam (u.length + 1); positivity) h2
      (u ++ [i]) (by simp) y
  have hUs : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ B.U t y i) := fun i ↦
    contDiff_infty.mpr fun n ↦ contDiff_U_component B hwf t ht i n
  have hUodd : ∀ i : Fin 2, Analysis.IsOdd (fun y ↦ B.U t y i) := by
    intro i x; change B.U t (-x) i = -(B.U t x i); rw [hwf.oddU t ht x, PiLp.neg_apply]
  have hUb : ∀ (i : Fin 2), ∀ k ≤ p.M,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun y ↦ B.U t y i) ≤
      ENNReal.ofReal (K.P ^ (k + 1)) := by
    intro i k hk
    exact hS.taylorU t ht i k (by nlinarith [Nat.zero_le (p.m0), Nat.zero_le p.M])
  have hTay : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (a i) ∧ ∀ (u : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 * ℓ' →
      |iteratedPartialDeriv u (a i) x| ≤
          ((p.M : ℝ) + 1) ^ 2 * (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) *
        ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) * ℓ' ^ (max (3 - u.length) 0) := by
    intro i
    have := abs_deriv_taylorTrunc_sub_one_le p.M hM1 (fun y ↦ B.U t y i) K.P K.P_one
        (hUs i) (hUodd i)
      (hUb i) ℓ' hℓ'pos hℓ'1
    rw [hadef]
    exact this
  set KM' : ℝ := KM * K.P ^ (M₀ + 1) with hKM'
  have hKM'0 : 0 ≤ KM' := by have := K.P_one; positivity
  have hBh : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ m →
      ∀ y ∈ Metric.closedBall (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (a i) y| ≤ KM' * ℓ' ^ (max (3 - v.length) 0) := by
    intro i v _ y hy
    have hy' : ‖y‖ ≤ 2 * ℓ' := by simpa using hy
    have := (hTay i).2 v y hy'
    rw [hMeq] at this
    calc _ ≤ _ := this
      _ = KM' * ℓ' ^ (max (3 - v.length) 0) := by rw [hKM', hKM]; ring
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  set Mb : ℝ := w * A0 * KM' * (p.gammaStar ^ 3 * (lamPow p m * p.N ^ (-(4 * p.β))))
    with hMb
  have hMb0 : 0 ≤ Mb := by
    have := hlam m; have : 0 < p.N ^ (-(4 * p.β)) := Real.rpow_pos_of_pos hNpos _; positivity
  have hprod : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ iteratedPartialDeriv [i] gt x * a i x) ≤
      ENNReal.ofReal (2 ^ m * Mb) := by
    intro i
    refine cnorm_mul_le_of_tsupport_subset (Metric.closedBall (0 : R2) (2 * ℓ')) m
      (iteratedPartialDeriv [i] gt) (a i) (fun b ↦ w * A0 * lamPow p (b + 1))
      (fun b ↦ KM' * ℓ' ^ (max (3 - b) 0)) ((hGs i).of_le (by exact_mod_cast le_top))
      ((hTay i).1.of_le (by exact_mod_cast le_top)) (hGsupp i) (hAg i) (hBh i)
      (fun b ↦ by have := hlam (b + 1); positivity) Mb hMb0 ?_
    intro a' b hab
    have hsc := transport_row_scale_le p.N p.β p.gammaStar hN1 p.β_pos hγ1 m a' b hab
    have hlamdef : ∀ n : ℕ, lamPow p n = p.N ^ (2 * p.β * (n : ℝ)) := fun n ↦ rfl
    rw [hlamdef]
    calc w * A0 * p.N ^ (2 * p.β * ((a' + 1 : ℕ) : ℝ)) * (KM' * ℓ' ^ (max (3 - b) 0))
        = (w * A0 * KM') *
            (p.N ^ (2 * p.β * ((a' + 1 : ℕ) : ℝ)) *
              (p.gammaStar * p.N ^ (-(2 * p.β))) ^ (max (3 - b) 0)) := by
          cas
      _ ≤ (w * A0 * KM') * (p.gammaStar ^ 3 * (p.N ^ (2 * p.β * (m : ℝ)) * p.N ^ (-(4 * p.β)))) :=
          mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = Mb := by rw [hMb, hlamdef]
  have hsm : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ iteratedPartialDeriv [i] gt x * a i x) :=
    fun i ↦ (hGs i).mul (hTay i).1
  have h2M0 : 0 ≤ 2 ^ m * Mb := by positivity
  refine (Analysis.cnorm_add_le_ofReal (hsm 0) (hsm 1) h2M0 h2M0 (hprod 0) (hprod 1)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hgauge : p.gauge Cg = L ^ Cg := rfl
  have hPg : K.P ≤ L ^ Cg := hgauge ▸ hG.P
  have hγg : p.gammaStar ≤ L ^ Cg := hgauge ▸ hG.gammaStar
  have hkey := transport_row_gauge_le L C₀ Cg KM K.P p.gammaStar C m M₀ hlog
      hKM0 K.P_one hPg
    hγpos.le hγg hC1 hC2
  have hrest : 0 ≤ w * (envScale p R j t * (lamPow p m * p.N ^ (-(4 * p.β)))) := by
    have := hlam m; have : 0 < p.N ^ (-(4 * p.β)) := Real.rpow_pos_of_pos hNpos _; positivity
  clear_value Mb KM' A0 L C ℓ'
  calc 2 ^ m * Mb + 2 ^ m * Mb
      = (2 ^ (m + 1) * (|C₀| * L ^ C₀) * (KM * K.P ^ (M₀ + 1)) * p.gammaStar ^ 3) *
          (w * (envScale p R j t * (lamPow p m * p.N ^ (-(4 * p.β))))) := by
        simp only [hMb, hKM', hA0]; ring
    _ ≤ (C * L ^ C) * (w * (envScale p R j t * (lamPow p m * p.N ^ (-(4 * p.β))))) :=
        mul_le_mul_of_nonneg_right hkey hrest
    _ = w * (C * L ^ C * envScale p R j t * lamPow p m * p.N ^ (-(4 * p.β))) := by ring

/-- Transport row of the temperature error. Above a threshold, if the first `j` pieces satisfy
envelope bounds with constant `C₀`, the coefficients of `FtTh_transport` passed on by piece `j` are
at most `C (log N) ^ C envScale_j N ^ (2βm) N ^ (-4β)` in `C^m`. -/
theorem exists_cnorm_ftTh_transport_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      EnvBoundUpTo Pr p R Nprev C₀ j (m + 2 * p.M + 3) →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (s : Fin 2),
        Analysis.cnorm m ((Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * envScale p R j t *
            lamPow p m * p.N ^ (-(4 * p.β))) := by
  obtain ⟨N₁, hN₁⟩ := piece_smooth Pr β Cg
  obtain ⟨N₂, hN₂⟩ := cnorm_transport_coef_le β Cg
  refine ⟨max N₁ N₂, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hN₂ m C₀
  refine ⟨C, fun p hβ hN κ B R K Nprev hG hS hE t ht l s ↦ ?_⟩
  have hZ : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  by_cases hl : l ≤ (piece Pr p R Nprev j).th.L
  swap
  · have hz : (Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev j) j).g l s t =
        fun _ ↦ (0 : ℝ) := by
      funext x
      simp [Def46.FtTh_transport, Analysis.Pres.add, Analysis.Pres.coef,
          Analysis.Pres.smulFun, presGradCoeff,
        hZ, hl]
    rw [hz, Analysis.cnorm_zero]
    exact zero_le
  have hPMU : ∀ (k : ℕ) (i : Fin 2) (x : R2), B.PMU k t x i =
      Analysis.taylorTrunc k (fun y ↦ B.U t y i) x := by
    intro k i x; fin_cases i <;> simp [Background.PMU, Analysis.taylorTruncVec]
  have hcoef : (Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev j) j).g l s t =
      fun x ↦ iteratedPartialDeriv [0] (fun y ↦ 1 * (piece Pr p R Nprev j).th.g l s t y) x *
          (Analysis.taylorTrunc p.M (fun y ↦ B.U t y 0) x -
            Analysis.taylorTrunc 1 (fun y ↦ B.U t y 0) x) +
        iteratedPartialDeriv [1] (fun y ↦ 1 * (piece Pr p R Nprev j).th.g l s t y) x *
          (Analysis.taylorTrunc p.M (fun y ↦ B.U t y 1) x -
            Analysis.taylorTrunc 1 (fun y ↦ B.U t y 1) x) := by
    funext x
    simp only [Def46.FtTh_transport, Analysis.Pres.add, Analysis.Pres.coef,
        Analysis.Pres.smulFun, presGradCoeff,
      hZ, hPMU]
    rw [ite_eq_left (show l ≤ ((piece Pr p R Nprev j).th).L from hl),
      ite_eq_left (show l ≤ ((piece Pr p R Nprev j).th).L from hl)]
    simp only [iteratedPartialDeriv_word, pd, PDE.partialDeriv, e, one_mul]
    ring
  obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  have h := hC p hβ ((le_max_right _ _).trans hN) R K Nprev hG hS j t ht 1 1 _
      zero_le_one (by norm_num)
    (hN₁ p hβ ((le_max_left _ _).trans hN) R K Nprev hG hS j hj t ht l s).1.1
    ((hsupp1 j hj l s).1.trans hsupp2)
    (fun n hn ↦ by rw [one_mul]; exact (hE j hj le_rfl n (by omega) t ht l s).1)
  rw [hcoef]
  rw [one_mul] at h
  exact h

/-- Transport row of the vorticity error. Under the envelope bounds of the first `j` pieces, the
coefficients of `FtOm_transport` are at most `ν l C (log N) ^ C envScale_j N ^ (2βm) N ^ (-4β)` in
`C^m`. -/
theorem exists_cnorm_ftOm_transport_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      EnvBoundUpTo Pr p R Nprev C₀ j (m + 2 * p.M + 3) →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (s : Fin 2),
        Analysis.cnorm m ((Def46.FtOm_transport R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
          ENNReal.ofReal (B.nu κ p.N * l *
            (C * Real.log p.N ^ C * envScale p R j t * lamPow p m * p.N ^ (-(4 * p.β)))) := by
  obtain ⟨N₁, hN₁⟩ := piece_smooth Pr β Cg
  obtain ⟨N₂, hN₂⟩ := cnorm_transport_coef_le β Cg
  refine ⟨max N₁ N₂, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hN₂ m C₀
  refine ⟨C, fun p hβ hN κ B R K Nprev hG hS hE t ht l s ↦ ?_⟩
  have hZ : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  by_cases hl : l ≤ (piece Pr p R Nprev j).om.L
  swap
  · have hz : (Def46.FtOm_transport R p.N (pieceFam Pr p R Nprev j) j).g l s t =
        fun _ ↦ (0 : ℝ) := by
      funext x
      simp [Def46.FtOm_transport, Analysis.Pres.add, Analysis.Pres.coef,
          Analysis.Pres.smulFun, presGradCoeff,
        omToTrig, hZ, hl]
    rw [hz, Analysis.cnorm_zero]
    exact zero_le
  obtain ⟨σ, s', hgt, hσ⟩ : ∃ (σ : ℝ) (s' : Fin 2),
      (omToTrig (piece Pr p R Nprev j).om).g l s t =
        (fun x ↦ σ * (piece Pr p R Nprev j).om.g l s' t x) ∧
      |σ| = 1 := by
    have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hs01 with rfl | rfl
    · exact ⟨-1, 1, by funext x; simp [omToTrig], by norm_num⟩
    · exact ⟨1, 0, by funext x; simp [omToTrig], by norm_num⟩
  have hPMU : ∀ (k : ℕ) (i : Fin 2) (x : R2), B.PMU k t x i =
      Analysis.taylorTrunc k (fun y ↦ B.U t y i) x := by
    intro k i x; fin_cases i <;> simp [Background.PMU, Analysis.taylorTruncVec]
  have hcoef : (Def46.FtOm_transport R p.N (pieceFam Pr p R Nprev j) j).g l s t =
      fun x ↦ iteratedPartialDeriv [0] (fun y ↦ σ * (piece Pr p R Nprev j).om.g l s' t y) x *
          (Analysis.taylorTrunc p.M (fun y ↦ B.U t y 0) x -
            Analysis.taylorTrunc 1 (fun y ↦ B.U t y 0) x) +
        iteratedPartialDeriv [1] (fun y ↦ σ * (piece Pr p R Nprev j).om.g l s' t y) x *
          (Analysis.taylorTrunc p.M (fun y ↦ B.U t y 1) x -
            Analysis.taylorTrunc 1 (fun y ↦ B.U t y 1) x) := by
    funext x
    simp only [Def46.FtOm_transport, Analysis.Pres.add, Analysis.Pres.coef,
        Analysis.Pres.smulFun, presGradCoeff,
      hZ, hPMU]
    rw [ite_eq_left (show l ≤ (omToTrig (piece Pr p R Nprev j).om).L from hl),
      ite_eq_left (show l ≤ (omToTrig (piece Pr p R Nprev j).om).L from hl), hgt]
    simp only [iteratedPartialDeriv_word, pd, PDE.partialDeriv, e]
    ring
  have hw : 0 ≤ B.nu κ p.N * l :=
    mul_nonneg (mul_nonneg (gauge_basic_bounds p hG).1.le (Real.sqrt_nonneg _))
      (Nat.cast_nonneg l)
  obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  rw [hcoef]
  exact hC p hβ ((le_max_right _ _).trans hN) R K Nprev hG hS j t ht _ σ _ hw hσ
    (hN₁ p hβ ((le_max_left _ _).trans hN) R K Nprev hG hS j hj t ht l s').2.1.1
    ((hsupp1 j hj l s').2.1.trans hsupp2) (fun n hn ↦ (hE j hj le_rfl n (by omega) t ht l s').2)

/-- The arithmetic step of `exists_cnorm_ftOm_torqueCurv_le`: the constant `κ (N l)` times the
product bound `2 ^ m Mb` is at most `ν l C (log N) ^ C e N ^ (2βm) N ^ (-4β)`. -/
private theorem torqueCurv_coef_arith_le {p : LayerParams} {K : S4Const} {Nprev Cg C₀ C e : ℝ}
    {m l : ℕ} (hG : GaugeHyp κ p B K Nprev Cg)
    (hCdef : C = 2 ^ m * (|C₀| + 1) + |C₀| + 4 * |Cg| + 1) (henv : 0 ≤ e) :
    κ * (p.N * l) * (2 ^ m * (|C₀| * Real.log p.N ^ C₀ * e * K.CX *
        (p.gammaStar ^ 2 * (lamPow p m * p.N ^ (-(4 * p.β)))))) ≤
      B.nu κ p.N * l * (C * Real.log p.N ^ C * e * lamPow p m * p.N ^ (-(4 * p.β))) := by
  obtain ⟨hNpos, hlog, hgpos, _⟩ := gauge_basic_bounds p hG
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hC1 : 1 ≤ C := by
    have := abs_nonneg C₀; have := abs_nonneg Cg
    have : 0 ≤ 2 ^ m * (|C₀| + 1) := by positivity
    linarith
  set L := Real.log p.N with hLdef
  have hLpos : 0 < L := by linarith
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have hγpos : 0 < p.gammaStar := by linarith
  have hlam : ∀ a : ℕ, 0 < lamPow p a := fun a ↦ by
    unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
  have hCX := K.CX_pos
  set A0 : ℝ := |C₀| * L ^ C₀ * e with hA0
  set Mb : ℝ := A0 * K.CX * (p.gammaStar ^ 2 * (lamPow p m * p.N ^ (-(4 * p.β)))) with hMb
  obtain ⟨hk0, hk1, hk2⟩ := hG.kappa
  obtain ⟨hA1, hA2⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hgauge : p.gauge Cg = L ^ Cg := rfl
  have hApos : 0 < B.Aflat := by linarith
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hk0
  have hsA : 0 < Real.sqrt B.Aflat := Real.sqrt_pos.mpr hApos
  have hsqrt : Real.sqrt κ * Real.sqrt B.Aflat ≤ L ^ Cg := by
    rw [← hgauge, ← Real.sqrt_mul hk0.le]
    calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
          Real.sqrt_le_sqrt (mul_le_mul hk1 hA2 (by linarith) hgpos.le)
      _ = p.gauge Cg := Real.sqrt_mul_self hgpos.le
  have hCXg : K.CX ≤ L ^ Cg := hgauge ▸ hG.CX
  have hγg : p.gammaStar ≤ L ^ Cg := hgauge ▸ hG.gammaStar
  have hLC₀ : 0 < L ^ C₀ := Real.rpow_pos_of_pos hLpos _
  have hLCg : 0 < L ^ Cg := Real.rpow_pos_of_pos hLpos _
  set Q : ℝ := 2 ^ m * |C₀| * L ^ C₀ * K.CX * p.gammaStar ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hpow : L ^ C₀ * (L ^ Cg * (L ^ Cg * L ^ Cg * L ^ Cg)) ≤ L ^ C := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hlog (by
      have := le_abs_self C₀; have := le_abs_self Cg
      have : 0 ≤ 2 ^ m * (|C₀| + 1) := by positivity
      linarith)
  have hkeyQ : Real.sqrt κ * Real.sqrt B.Aflat * Q ≤ C * L ^ C := by
    calc Real.sqrt κ * Real.sqrt B.Aflat * Q
        ≤ L ^ Cg * (2 ^ m * |C₀| * L ^ C₀ * L ^ Cg * (L ^ Cg) ^ 2) := by
          rw [hQ]
          apply mul_le_mul hsqrt _ hQ0 hLCg.le
          have : K.CX * p.gammaStar ^ 2 ≤ L ^ Cg * (L ^ Cg) ^ 2 :=
            mul_le_mul hCXg (pow_le_pow_left₀ hγpos.le hγg 2) (by positivity) hLCg.le
          calc 2 ^ m * |C₀| * L ^ C₀ * K.CX * p.gammaStar ^ 2
              = (2 ^ m * |C₀| * L ^ C₀) * (K.CX * p.gammaStar ^ 2) := by ring
            _ ≤ (2 ^ m * |C₀| * L ^ C₀) * (L ^ Cg * (L ^ Cg) ^ 2) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
      _ = (2 ^ m * |C₀|) * (L ^ C₀ * (L ^ Cg * (L ^ Cg * L ^ Cg * L ^ Cg))) := by ring
      _ ≤ C * L ^ C := by
          apply mul_le_mul _ hpow (by positivity) (by linarith)
          have := abs_nonneg Cg; have := abs_nonneg C₀
          nlinarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hk0.le
  have hfin : κ * Q ≤ Real.sqrt (κ / B.Aflat) * (C * L ^ C) := by
    rw [Real.sqrt_div hk0.le]
    have e1 : κ * Q = (Real.sqrt κ * Real.sqrt B.Aflat * Q) *
        (Real.sqrt κ / Real.sqrt B.Aflat) := by
      rw [show (Real.sqrt κ * Real.sqrt B.Aflat * Q) * (Real.sqrt κ / Real.sqrt B.Aflat)
          = (Real.sqrt κ * Real.sqrt κ) * (Real.sqrt B.Aflat / Real.sqrt B.Aflat) * Q by ring,
        hsq, div_self hsA.ne', mul_one]
    rw [e1, show Real.sqrt κ / Real.sqrt B.Aflat * (C * L ^ C) =
      (C * L ^ C) * (Real.sqrt κ / Real.sqrt B.Aflat) by ring]
    exact mul_le_mul_of_nonneg_right hkeyQ (by positivity)
  have hrest : 0 ≤ e * (lamPow p m * p.N ^ (-(4 * p.β))) := by
    have := hlam m; have : 0 < p.N ^ (-(4 * p.β)) := Real.rpow_pos_of_pos hNpos _; positivity
  clear_value Q Mb A0 L
  calc κ * (p.N * l) * (2 ^ m * Mb)
      = (p.N * l) * ((κ * Q) * (e * (lamPow p m * p.N ^ (-(4 * p.β))))) := by
        simp only [hMb, hQ, hA0]; ring
    _ ≤ (p.N * l) * ((Real.sqrt (κ / B.Aflat) * (C * L ^ C)) *
        (e * (lamPow p m * p.N ^ (-(4 * p.β))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hfin hrest
    _ = B.nu κ p.N * l * (C * L ^ C * e * lamPow p m * p.N ^ (-(4 * p.β))) := by
        rw [hν]; ring

/-- Curvature torque row. Under the envelope bounds of the first `j` pieces, the coefficients of the
torque `FtOm_torqueCurv` from the curvature of the phase are at most
`ν l C (log N) ^ C envScale_j N ^ (2βm) N ^ (-4β)` in `C^m`. -/
theorem exists_cnorm_ftOm_torqueCurv_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      EnvBoundUpTo Pr p R Nprev C₀ j (m + 2 * p.M + 3) →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (s : Fin 2),
        Analysis.cnorm m ((Def46.FtOm_torqueCurv R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
          ENNReal.ofReal (B.nu κ p.N * l *
            (C * Real.log p.N ^ C * envScale p R j t * lamPow p m * p.N ^ (-(4 * p.β)))) := by
  obtain ⟨N₁, hN₁⟩ := piece_smooth Pr β Cg
  refine ⟨N₁, fun m j hj C₀ ↦ ⟨2 ^ m * (|C₀| + 1) + |C₀| + 4 * |Cg| + 1, ?_⟩⟩
  intro p hβ hN κ B R K Nprev hG hS hE t ht l s
  obtain ⟨hNpos, hlog, -, -⟩ := gauge_basic_bounds p hG
  set C : ℝ := 2 ^ m * (|C₀| + 1) + |C₀| + 4 * |Cg| + 1 with hCdef
  set L := Real.log p.N with hLdef
  have hLpos : 0 < L := by linarith
  have hZ : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  obtain ⟨hfun, hhfun⟩ : ∃ hfun : R2 → ℝ, hfun = fun x ↦ pd 0 (R.X t) x - pd 0 (R.X t) 0 := ⟨_, rfl⟩
  have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  obtain ⟨s', c, hcoef, hcabs⟩ : ∃ (s' : Fin 2) (c : ℝ),
      ((Def46.FtOm_torqueCurv R p.N (pieceFam Pr p R Nprev j) j).g l s t =
        fun x ↦ c * ((piece Pr p R Nprev j).th.g l s' t x * hfun x)) ∧ |c| = κ * (p.N * l) := by
    obtain ⟨hk0, -, -⟩ := hG.kappa
    rcases hs01 with rfl | rfl
    · refine ⟨1, κ * (p.N * l), ?_, by rw [abs_of_nonneg (by positivity)]⟩
      funext x
      rw [hhfun]
      simp [Def46.FtOm_torqueCurv, hZ, requad, Fin.sum_univ_two]
      ring
    · refine ⟨0, -(κ * (p.N * l)), ?_, by rw [abs_neg, abs_of_nonneg (by positivity)]⟩
      funext x
      rw [hhfun]
      simp [Def46.FtOm_torqueCurv, hZ, requad, Fin.sum_univ_two]
      ring
  rw [hcoef]
  obtain ⟨g, hgdef⟩ : ∃ g : R2 → ℝ, g = (piece Pr p R Nprev j).th.g l s' t := ⟨_, rfl⟩
  rw [← hgdef]
  have hgs : ContDiff ℝ ∞ g := hgdef ▸ (hN₁ p hβ hN R K Nprev hG hS j hj t ht l s').1.1
  obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  have hgsupp : tsupport g ⊆ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) :=
    (hgdef ▸ ((hsupp1 j hj l s').1.trans hsupp2)).trans (Metric.ball_subset_ball (by
      have : 0 ≤ p.gammaStar * p.ell := by
        have hγ : 0 < p.gammaStar := by
          unfold LayerParams.gammaStar; have := hG.psi0_pos; positivity
        have hl : 0 < p.ell := p.ell_pos
        positivity
      linarith))
  have hXG : R.X t = Analysis.Poly.eval (R.Xt t) := rfl
  obtain ⟨hRs, hRvan⟩ := poly_sub_linear_high_deriv_eq_zero (R.Xt t)
  have hDX : Differentiable ℝ (R.X t) := by rw [hXG]; exact Analysis.R10_propagator_aux1 _
  have hDT : Differentiable ℝ (Analysis.taylorTrunc 1 (R.X t)) := by
    rw [Analysis.taylorTrunc_eq_sum_monom]
    exact Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
      (Analysis.monom_differentiable _ _).const_mul _
  have hheq : hfun = iteratedPartialDeriv [0]
      (fun x ↦ Analysis.Poly.eval (R.Xt t) x -
        Analysis.taylorTrunc 1 (Analysis.Poly.eval (R.Xt t)) x) := by
    funext x
    rw [hhfun, ← hXG]
    change pd 0 (R.X t) x - pd 0 (R.X t) 0 =
      ∂[0] (fun x ↦ R.X t x - Analysis.taylorTrunc 1 (R.X t) x) x
    have : (fun x ↦ R.X t x - Analysis.taylorTrunc 1 (R.X t) x) =
        fun x ↦ R.X t x + (-1) * Analysis.taylorTrunc 1 (R.X t) x := by
      funext y; ring
    rw [this, Analysis.partialDeriv_add hDX (hDT.const_mul _), Analysis.partialDeriv_const_mul]
    beta_reduce
    rw [Analysis.partialDeriv_taylorTrunc_one]
    simp [pd, PDE.partialDeriv, e]
    ring
  have hhs : ContDiff ℝ (⊤ : ℕ∞) hfun := by
    rw [hheq]; exact contDiff_top_iteratedPartialDeriv hRs [0]
  have hHX := hS.phaseHX t ht
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have hγpos : 0 < p.gammaStar := by linarith
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ'pos : 0 < ℓ' := by positivity
  have hCX := K.CX_pos
  have hB : ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v hfun y| ≤ K.CX * ℓ' ^ (max (2 - v.length) 0) := by
    intro v _ y hy
    rw [hheq, ← Analysis.iterPartial_append]
    rcases Nat.lt_or_ge (p.M + 2) (v.length + 1) with hbig | hsmall
    · rw [hRvan (v ++ [0]) (by simp; omega) y, abs_zero]; positivity
    · have hnl := hHX.nonlin (v.length + 1) hsmall
      have := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) hnl
          (v ++ [0]) (by simp) y hy
      rw [show max (3 - (v.length + 1)) 0 = max (2 - v.length) 0 by omega] at this
      exact this
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R j t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hS.growth_nonneg ht) hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < lamPow p a := fun a ↦ by
    unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
  set A0 : ℝ := |C₀| * L ^ C₀ * envScale p R j t with hA0
  have hA00 : 0 ≤ A0 := by have : 0 < L ^ C₀ := Real.rpow_pos_of_pos hLpos _; positivity
  have hAg : ∀ u : List (Fin 2), u.length ≤ m → ∀ y, |iteratedPartialDeriv u g y| ≤
      A0 * lamPow p u.length := by
    intro u hu y
    have h1 := (hE j hj le_rfl u.length (by omega) t ht l s').1
    rw [← hgdef] at h1
    have h2 : Analysis.cnorm u.length g ≤ ENNReal.ofReal (A0 * lamPow p u.length) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA0]
      have : 0 ≤ L ^ C₀ * envScale p R j t * lamPow p u.length := by cas
      calc C₀ * Real.log p.N ^ C₀ * envScale p R j t * lamPow p u.length
          = C₀ * (L ^ C₀ * envScale p R j t * lamPow p u.length) := by rw [hLdef]; ring
        _ ≤ |C₀| * (L ^ C₀ * envScale p R j t * lamPow p u.length) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) this
        _ = _ := by ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le
        (by have := hlam u.length; positivity) h2 u le_rfl y
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hscale : ∀ a b : ℕ, a + b ≤ m →
      lamPow p a * ℓ' ^ (max (2 - b) 0) ≤ p.gammaStar ^ 2 * (lamPow p m * p.N ^ (-(4 * p.β))) := by
    intro a b hab
    set k : ℕ := max (2 - b) 0
    have hk2 : k ≤ 2 := by omega
    have hkab : (a : ℝ) + 2 ≤ m + k := by
      have : a + 2 ≤ m + k := by omega
      exact_mod_cast this
    have hℓk : ℓ' ^ k = p.gammaStar ^ k * p.N ^ (-(2 * p.β) * k) := by
      rw [hℓ', mul_pow]; unfold LayerParams.ell
      rw [← Real.rpow_natCast (p.N ^ (-(2 * p.β))) k, ← Real.rpow_mul hNpos.le]
    rw [hℓk]
    unfold lamPow
    have hβ0 : 0 < p.β := p.β_pos
    calc p.N ^ (2 * p.β * a) * (p.gammaStar ^ k * p.N ^ (-(2 * p.β) * k))
        = p.gammaStar ^ k * p.N ^ (2 * p.β * a + -(2 * p.β) * k) := by
          rw [Real.rpow_add hNpos]; ring
      _ ≤ p.gammaStar ^ 2 * p.N ^ (2 * p.β * m + -(4 * p.β)) := by
          apply mul_le_mul (pow_le_pow_right₀ hγ1 hk2) _ (Real.rpow_nonneg hNpos.le _)
              (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hN1
          nlinarith
      _ = p.gammaStar ^ 2 * (p.N ^ (2 * p.β * m) * p.N ^ (-(4 * p.β))) := by
        rw [Real.rpow_add hNpos]
  set Mb : ℝ := A0 * K.CX * (p.gammaStar ^ 2 * (lamPow p m * p.N ^ (-(4 * p.β)))) with hMb
  have hMb0 : 0 ≤ Mb := by
    have := hlam m; have : 0 < p.N ^ (-(4 * p.β)) := Real.rpow_pos_of_pos hNpos _; positivity
  have hprod : Analysis.cnorm m (fun x ↦ g x * hfun x) ≤ ENNReal.ofReal (2 ^ m * Mb) := by
    refine cnorm_mul_le_of_tsupport_subset (Metric.ball (0 : R2) (2 * ℓ')) m g hfun
      (fun a ↦ A0 * lamPow p a) (fun b ↦ K.CX * ℓ' ^ (max (2 - b) 0))
      (hgs.of_le (by exact_mod_cast le_top)) (hhs.of_le (by exact_mod_cast le_top)) hgsupp hAg hB
      (fun a ↦ by have := hlam a; positivity) Mb hMb0 ?_
    intro a b hab
    calc A0 * lamPow p a * (K.CX * ℓ' ^ (max (2 - b) 0))
        = A0 * K.CX * (lamPow p a * ℓ' ^ (max (2 - b) 0)) := by ring
      _ ≤ A0 * K.CX * (p.gammaStar ^ 2 * (lamPow p m * p.N ^ (-(4 * p.β)))) :=
          mul_le_mul_of_nonneg_left (hscale a b hab) (by positivity)
  refine (cnorm_const_mul_le_of_le (by positivity) hprod c).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hcabs]
  exact torqueCurv_coef_arith_le hG hCdef henv

/-- `‖c ∂ᵢg‖_(C^m) ≤ |c| r` when `‖g‖_(C^(m+1)) ≤ r`. -/
theorem cnorm_const_mul_partial_le {m : ℕ} {g : R2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : Analysis.cnorm (m + 1) g ≤ ENNReal.ofReal r) (c : ℝ) (i : Fin 2) :
    Analysis.cnorm m (fun x ↦ c * ∂[i] g x) ≤ ENNReal.ofReal (|c| * r) := by
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.iterPartial_const_mul]
  have happ : iteratedPartialDeriv w (∂[i] g) = iteratedPartialDeriv (w ++ [i]) g := by
    rw [Analysis.iterPartial_append]; rfl
  rw [happ, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (Analysis.abs_iterPartial_le_of_cnorm_le hr h _ (by simp; omega) x) (abs_nonneg _)

/-- Envelope torque row. Under the envelope bounds of the first `j` pieces, the coefficients of the
torque `FtOm_torqueEnv` from the derivative of the envelope are at most
`ν l C (log N) ^ C envScale_j N ^ (2βm) N ^ (-1 + 2β)` in `C^m`. -/
theorem exists_cnorm_ftOm_torqueEnv_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      EnvBoundUpTo Pr p R Nprev C₀ j (m + 2 * p.M + 3) →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (s : Fin 2),
        Analysis.cnorm m ((Def46.FtOm_torqueEnv R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
          ENNReal.ofReal (B.nu κ p.N * l *
            (C * Real.log p.N ^ C * envScale p R j t * lamPow p m * p.N ^ (-1 + 2 * p.β))) := by
  refine ⟨0, fun m j hj C₀ ↦ ⟨|C₀| + |Cg| + 1, ?_⟩⟩
  intro p _ _ κ B R K Nprev hG hS hE t ht l s
  obtain ⟨hNpos, hlog, hgpos, _⟩ := gauge_basic_bounds p hG
  set C : ℝ := |C₀| + |Cg| + 1
  have hC1 : 1 ≤ C := by have := abs_nonneg C₀; have := abs_nonneg Cg; linarith
  have hZ : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  set g := (piece Pr p R Nprev j).th.g l s t with hgdef
  have hcoef : (Def46.FtOm_torqueEnv R p.N (pieceFam Pr p R Nprev j) j).g l s t =
      fun x ↦ (-κ) * ∂[0] g x := by
    funext x
    simp only [Def46.FtOm_torqueEnv, hZ, Fin.sum_univ_two, requad, Fin.isValue, ite_true,
      show ((1 : Fin 2) = 0) = False by decide, ite_false, hgdef]
    fin_cases s <;> simp [pd, PDE.partialDeriv, e]
  rw [hcoef]
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R j t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hS.growth_nonneg ht) hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : 0 < lamPow p m := by unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
  have hlam1 : lamPow p (m + 1) = lamPow p m * p.N ^ (2 * p.β) := by
    unfold lamPow
    rw [← Real.rpow_add hNpos]; congr 1; push_cast; ring
  obtain ⟨hk0, hk1, _⟩ := hG.kappa
  obtain ⟨hA1, hA2⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hg0 : g = fun _ ↦ 0 := (piece_bands Pr p R Nprev j hj).2.2.2.2.1 s t
    have hz : (fun x ↦ (-κ) * ∂[0] g x) = fun _ ↦ (0 : ℝ) := by
      funext x; rw [hg0]; simp [PDE.partialDeriv]
    rw [hz]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    exact Analysis.cnorm_zero_le m _ le_rfl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  set X : ℝ := Real.log p.N ^ C₀ * envScale p R j t * lamPow p (m + 1) with hX
  have hX0 : 0 ≤ X := by
    have : 0 < Real.log p.N ^ C₀ := Real.rpow_pos_of_pos (by linarith) _
    have : 0 < lamPow p (m + 1) := by unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
    positivity
  have hEnv := (hE j hj le_rfl (m + 1) (by omega) t ht l s).1
  have hEnv' : Analysis.cnorm (m + 1) g ≤ ENNReal.ofReal (max (C₀ * X) 0) := by
    refine hEnv.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hX]; refine le_trans (le_of_eq ?_) (le_max_left _ _); ring
  refine (cnorm_const_mul_partial_le (le_max_right _ _) hEnv' (-κ) 0).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_neg, abs_of_pos hk0]
  have hmax : max (C₀ * X) 0 ≤ |C₀| * X := by
    refine max_le ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hX0
  have hL := hlog
  set L := Real.log p.N
  have hLpos : 0 < L := by linarith
  have hpow1 : L ^ C₀ * L ^ Cg ≤ L ^ C := by
    rw [← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL (by grind)
  have hgauge : p.gauge Cg = L ^ Cg := rfl
  have hsqrt : Real.sqrt κ * Real.sqrt B.Aflat ≤ p.gauge Cg := by
    rw [← Real.sqrt_mul hk0.le]
    calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
          Real.sqrt_le_sqrt (mul_le_mul hk1 hA2 (by linarith) hgpos.le)
      _ = p.gauge Cg := Real.sqrt_mul_self hgpos.le
  have hApos : 0 < B.Aflat := by linarith
  have hsA : 0 < Real.sqrt B.Aflat := Real.sqrt_pos.mpr hApos
  have hNrw : p.N * p.N ^ (-1 + 2 * p.β) = p.N ^ (2 * p.β) := by
    rw [show (-1 + 2 * p.β) = (2 * p.β) + (-1 : ℝ) by ring, Real.rpow_add hNpos, Real.rpow_neg_one]
    field_simp
  have hkey : κ * (|C₀| * (L ^ C₀)) ≤ Real.sqrt (κ / B.Aflat) * l * (C * L ^ C) := by
    rw [Real.sqrt_div hk0.le]
    have h1 : Real.sqrt κ * Real.sqrt B.Aflat * (|C₀| * L ^ C₀) ≤ 1 * (C * L ^ C) := by
      calc Real.sqrt κ * Real.sqrt B.Aflat * (|C₀| * L ^ C₀)
          ≤ L ^ Cg * (C * L ^ C₀) := by
            apply mul_le_mul (hgauge ▸ hsqrt) ?_ (by positivity) (Real.rpow_nonneg hLpos.le _)
            exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Cg])
                (Real.rpow_nonneg hLpos.le _)
        _ = C * (L ^ C₀ * L ^ Cg) := by ring
        _ ≤ C * L ^ C := mul_le_mul_of_nonneg_left hpow1 (by linarith)
        _ = 1 * (C * L ^ C) := by ring
    have h2 : 1 * (C * L ^ C) ≤ l * (C * L ^ C) := by
      apply mul_le_mul_of_nonneg_right hl1
      exact mul_nonneg (by linarith) (Real.rpow_nonneg hLpos.le _)
    have h3 := h1.trans h2
    have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hk0.le
    have eq1 : κ * (|C₀| * L ^ C₀) =
        (Real.sqrt κ * Real.sqrt B.Aflat * (|C₀| * L ^ C₀)) *
          (Real.sqrt κ / Real.sqrt B.Aflat) := by
      grind
    have eq2 : Real.sqrt κ / Real.sqrt B.Aflat * l * (C * L ^ C) =
        (l * (C * L ^ C)) * (Real.sqrt κ / Real.sqrt B.Aflat) := by ring
    rw [eq1, eq2]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  calc κ * max (C₀ * X) 0 ≤ κ * (|C₀| * X) := mul_le_mul_of_nonneg_left hmax hk0.le
    _ = κ * (|C₀| * L ^ C₀) * (envScale p R j t * lamPow p m * p.N ^ (2 * p.β)) := by grind
    _ ≤ (Real.sqrt (κ / B.Aflat) * l * (C * L ^ C)) *
        (envScale p R j t * lamPow p m * p.N ^ (2 * p.β)) :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = B.nu κ p.N * l * (C * L ^ C * envScale p R j t * lamPow p m * p.N ^ (-1 + 2 * p.β)) := by
        grind

/-- `EnvHyp` is monotone: a larger size and a lower order keep it. -/
theorem envHyp_mono {g : R2 → ℝ} {ℓ' G G' lam Nl : ℝ} {imax imax' : ℕ}
    (h : EnvHyp g ℓ' G lam Nl imax) (hG : G ≤ G') (hi : imax' ≤ imax) :
      EnvHyp g ℓ' G' lam Nl imax' := by
  refine ⟨h.smooth, h.supp, h.G0_nonneg.trans hG, h.one_le_lam, h.lam_le, h.lam_ell, fun i hi' ↦ ?_⟩
  refine (h.bound i (hi'.trans hi)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right hG (pow_nonneg (by linarith [h.one_le_lam]) _)

/-- The zero function satisfies `EnvHyp` with size 0 whenever some function satisfies it. -/
theorem envHyp_zero {g : R2 → ℝ} {ℓ' G lam Nl : ℝ} {imax : ℕ}
    (h : EnvHyp g ℓ' G lam Nl imax) :
    EnvHyp (fun _ : R2 ↦ (0 : ℝ)) ℓ' 0 lam Nl imax := by
  refine ⟨contDiff_const, ?_, le_rfl, h.one_le_lam, h.lam_le, h.lam_ell, fun i _ ↦ ?_⟩
  · intro x hx; exfalso; simp [tsupport] at hx
  · rw [Analysis.cnorm_zero]; exact zero_le

/-- `EnvHyp` is preserved by negation. -/
theorem envHyp_neg {g : R2 → ℝ} {ℓ' G lam Nl : ℝ} {imax : ℕ}
    (h : EnvHyp g ℓ' G lam Nl imax) :
    EnvHyp (fun x ↦ -g x) ℓ' G lam Nl imax := by
  refine ⟨h.smooth.neg, ?_, h.G0_nonneg, h.one_le_lam, h.lam_le, h.lam_ell, fun i hi ↦ ?_⟩
  · rw [show (fun x ↦ -g x) = -g from rfl, tsupport_neg]; exact h.supp
  · have e : (fun x ↦ -g x) = fun x ↦ (-1) * g x := by funext x; ring
    rw [e]
    exact (cnorm_const_mul_le_of_abs_le_one g (by norm_num)).trans (h.bound i hi)

/-- `EnvHyp` is additive: the sum of two envelopes is an envelope with the sum of the sizes. -/
theorem envHyp_add {f g : R2 → ℝ} {ℓ' Gf Gg lam Nl : ℝ} {imax : ℕ}
    (hf : EnvHyp f ℓ' Gf lam Nl imax) (hg : EnvHyp g ℓ' Gg lam Nl imax) :
    EnvHyp (fun x ↦ f x + g x) ℓ' (Gf + Gg) lam Nl imax := by
  refine ⟨hf.smooth.add hg.smooth, ?_, add_nonneg hf.G0_nonneg hg.G0_nonneg,
      hf.one_le_lam, hf.lam_le,
    hf.lam_ell, fun i hi ↦ ?_⟩
  · rw [show (fun x ↦ f x + g x) = f + g from rfl]
    exact (tsupport_add f g).trans (union_subset hf.supp hg.supp)
  · have hl0 : 0 ≤ lam ^ i := pow_nonneg (by linarith [hf.one_le_lam]) _
    calc Analysis.cnorm i (fun x ↦ f x + g x)
        ≤ Analysis.cnorm i f + Analysis.cnorm i g :=
          Analysis.cnorm_add_le (hf.smooth.of_le (by exact_mod_cast le_top))
            (hg.smooth.of_le (by exact_mod_cast le_top))
      _ ≤ ENNReal.ofReal (Gf * lam ^ i) + ENNReal.ofReal (Gg * lam ^ i) :=
        add_le_add (hf.bound i hi) (hg.bound i hi)
      _ = ENNReal.ofReal ((Gf + Gg) * lam ^ i) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hf.G0_nonneg hl0)
              (mul_nonneg hg.G0_nonneg hl0)]; ring_nf

end Layer
end BoussinesqBlowup
