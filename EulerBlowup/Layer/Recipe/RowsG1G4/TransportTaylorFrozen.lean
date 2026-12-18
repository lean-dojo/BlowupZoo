/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PresentationCalculus
import EulerBlowup.Layer.NodeJets
import PDE.FDeriv.PartialDeriv.Support.Iterated
import PDE.FDeriv.PartialDeriv.WithinExtension

public import EulerBlowup.Layer.Recipe.QuadPres
public import EulerBlowup.Layer.Velocity.Bounds

/-!
# Rows G1, G3, G4 and O1 of the source table

Past a threshold in `N`, if the pieces up to `j` satisfy envelope bounds, the transport source of
the swirl is smooth and bounded by its envelope (`row_G1`), through the transport bound
`row_transport_cnorm_le` that rows G1 and O1 share. The Taylor and frozen sources of piece `j`
satisfy rows G3 and G4 with exponent `-2β` (`row_G3`, `row_G4`), and the transport source of the
vorticity satisfies row O1 (`row_O1`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- Derivatives on the ball of radius `2 ℓ'` of the part of a Taylor polynomial between degrees 1
and `M` are at most an explicit constant in `M` times `Pb ^ (M + 1) ℓ' ^ max (2 - |w|) 0`, when `g`
has `C^k` norms at most `Pb ^ (k + 1)` on a larger ball. -/
theorem trow_G3_s_cyl_1_aux_taylor (M : ℕ) (hM : 1 ≤ M) (g : R2 → ℝ) (Pb : ℝ) (hP1 : 1 ≤ Pb)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hb : ∀ k ≤ M, Analysis.cnormOn (Metric.ball (0 : R2) ρ) k g ≤ ENNReal.ofReal (Pb ^ (k + 1)))
    (ℓ' : ℝ) (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) ∧
    ∀ (w : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 * ℓ' →
      |iteratedPartialDeriv w (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) x| ≤
        ((M : ℝ) + 1) ^ 2 * (Pb ^ (M + 1) * ((M : ℝ) + 1) ^ (M + 2) *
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
  have hA0 : 0 ≤ Pb ^ (M + 1) := by positivity
  have hK0 : 0 ≤ ((M : ℝ) + 1) ^ 2 * (Pb ^ (M + 1) * ((M : ℝ) + 1) ^ (M + 2) *
      ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) * ℓ' ^ (max (2 - w.length) 0) := by positivity
  rcases Nat.lt_or_ge (M + 2) w.length with hbig | hsmall
  · rw [hvan w (by omega) x, abs_zero]; exact hK0
  have hG : ∀ ij : Analysis.Idx M, 1 ≤ (ij.val.1 : ℕ) + ij.val.2 → |G ij| ≤ Pb ^ (M + 1) := by
    intro ij _
    have hk : (ij.val.1 : ℕ) + ij.val.2 ≤ M := ij.property
    have h1 := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) (hb _ hk)
      (List.replicate ij.val.1 0 ++ List.replicate ij.val.2 1) (by simp) 0
      (Metric.mem_ball_self hρ)
    refine le_trans ?_ (h1.trans (pow_le_pow_right₀ hP1 (by omega)))
    rfl
  rw [Analysis.iterPartial_eq_mixedPartial (hs.of_le (by exact_mod_cast le_top)) w le_rfl]
  have hcnt := PDE.count_zero_add_count_one w
  have := abs_mixedPartial_beyond_linear_le G (Pb ^ (M + 1)) ℓ' hA0 hℓ hℓ1 hG (w.count 0)
      (w.count 1) x hx
  simpa only [Layer.poly_eval_sub_taylorTrunc_one, hcnt] using this

/-- Exponent arithmetic of row G1:
`N ^ (2β(a + 1)) (γ N ^ (-2β)) ^ max (2 - b) 0 ≤ γ² N ^ (2βm) N ^ (-2β)` for `a + b ≤ m`. -/
theorem row_G1_aux_scale (N β γ : ℝ) (hN : 1 ≤ N) (hβ : 0 < β) (hγ : 1 ≤ γ)
    (m a b : ℕ) (hab : a + b ≤ m) :
    N ^ (2 * β * ((a + 1 : ℕ) : ℝ)) * (γ * N ^ (-(2 * β))) ^ (max (2 - b) 0) ≤
      γ ^ 2 * (N ^ (2 * β * (m : ℝ)) * N ^ (-(2 * β))) := by
  have hNpos : 0 < N := by linarith
  set k : ℕ := max (2 - b) 0
  have hk2 : k ≤ 2 := by omega
  have hkab : ((a + 1 : ℕ) : ℝ) + 1 ≤ m + k := by
    have : a + 1 + 1 ≤ m + k := by omega
    exact_mod_cast this
  rw [mul_pow, ← Real.rpow_natCast (N ^ (-(2 * β))) k, ← Real.rpow_mul hNpos.le]
  calc N ^ (2 * β * ((a + 1 : ℕ) : ℝ)) * (γ ^ k * N ^ (-(2 * β) * k))
      = γ ^ k * N ^ (2 * β * ((a + 1 : ℕ) : ℝ) + -(2 * β) * k) := by rw [Real.rpow_add hNpos]; ring
    _ ≤ γ ^ 2 * N ^ (2 * β * m + -(2 * β)) := by
        apply mul_le_mul (pow_le_pow_right₀ hγ hk2) _ (Real.rpow_nonneg hNpos.le _) (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hN
        nlinarith
    _ = γ ^ 2 * (N ^ (2 * β * (m : ℝ)) * N ^ (-(2 * β))) := by rw [Real.rpow_add hNpos]

/-- Absorbing the constants of row G1 into one `C (log N) ^ C`. -/
theorem row_G1_aux_gauge (L C₀ Cg KM Pb γ C : ℝ) (m M : ℕ) (hL : 1 ≤ L) (hKM : 0 ≤ KM)
    (hPb1 : 1 ≤ Pb) (hPb : Pb ≤ L ^ Cg) (hγ0 : 0 ≤ γ) (hγ : γ ≤ L ^ Cg)
    (hC1 : 2 ^ (m + 1) * |C₀| * KM ≤ C) (hC2 : C₀ + Cg * ((M : ℝ) + 3) ≤ C) :
    2 ^ (m + 1) * (|C₀| * L ^ C₀) * (KM * Pb ^ (M + 1)) * γ ^ 2 ≤ C * L ^ C := by
  have hLpos : 0 < L := by linarith
  have h1 : Pb ^ (M + 1) ≤ L ^ (Cg * ((M : ℝ) + 1)) := by
    calc Pb ^ (M + 1) ≤ (L ^ Cg) ^ (M + 1) := pow_le_pow_left₀ (by linarith) hPb _
      _ = L ^ (Cg * ((M : ℝ) + 1)) := by
          rw [← Real.rpow_natCast (L ^ Cg) (M + 1), ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
  have h2 : γ ^ 2 ≤ L ^ (Cg * 2) := by
    calc γ ^ 2 ≤ (L ^ Cg) ^ 2 := pow_le_pow_left₀ hγ0 hγ 2
      _ = L ^ (Cg * 2) := by
          rw [← Real.rpow_natCast (L ^ Cg) 2, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
  have h3 : L ^ C₀ * L ^ (Cg * ((M : ℝ) + 1)) * L ^ (Cg * 2) ≤ L ^ C := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  calc 2 ^ (m + 1) * (|C₀| * L ^ C₀) * (KM * Pb ^ (M + 1)) * γ ^ 2
      = (2 ^ (m + 1) * |C₀| * KM) * (L ^ C₀ * Pb ^ (M + 1) * γ ^ 2) := by ring
    _ ≤ C * (L ^ C₀ * L ^ (Cg * ((M : ℝ) + 1)) * L ^ (Cg * 2)) := by
        apply mul_le_mul hC1 _ (by positivity) hC0
        have : 0 ≤ L ^ C₀ := Real.rpow_nonneg hLpos.le _
        gcongr
    _ ≤ C * L ^ C := mul_le_mul_of_nonneg_left h3 hC0

/-- Under the gauge hypotheses `σ ≥ 0` and `σ (log N) ^ (Cg / 2) ≥ 1`. -/
theorem row_G1_aux_sigma (p : Layer.LayerParams) {Cg κ : ℝ} {B : NodeBackground g}
    {K : Layer.S4Const}
    {Nprev : ℝ} (hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg) (hL : 1 ≤ Real.log p.N) :
    0 ≤ B.sigma κ ∧ 1 ≤ B.sigma κ * Real.log p.N ^ (Cg / 2) := by
  have hLpos : 0 < Real.log p.N := by linarith
  obtain ⟨hk0, _, hk2⟩ := hG.kappa
  obtain ⟨hA1, _⟩ := hG.Aflat
  have hP : 0 < p.gauge Cg := by unfold Layer.LayerParams.gauge; exact Real.rpow_pos_of_pos hLpos _
  have hσ : B.sigma κ = Real.sqrt (κ * B.Aflat) := rfl
  have hσ0 : 0 ≤ B.sigma κ := by rw [hσ]; exact Real.sqrt_nonneg _
  refine ⟨hσ0, ?_⟩
  have hx0 : 0 ≤ B.sigma κ * Real.log p.N ^ (Cg / 2) := mul_nonneg hσ0 (Real.rpow_nonneg hLpos.le _)
  have hsq : 1 ≤ (B.sigma κ * Real.log p.N ^ (Cg / 2)) ^ 2 := by
    rw [mul_pow, hσ, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (Real.log p.N ^ (Cg / 2)) 2,
      ← Real.rpow_mul hLpos.le]
    have e : Cg / 2 * ((2 : ℕ) : ℝ) = Cg := by push_cast; ring
    rw [e]
    have h1 : (p.gauge Cg)⁻¹ * p.gauge Cg = 1 := inv_mul_cancel₀ hP.ne'
    have h2 : (p.gauge Cg)⁻¹ * p.gauge Cg ≤ κ * B.Aflat * Real.log p.N ^ Cg := by
      unfold Layer.LayerParams.gauge at hk2 hP ⊢
      calc (Real.log p.N ^ Cg)⁻¹ * Real.log p.N ^ Cg ≤ κ * Real.log p.N ^ Cg :=
            mul_le_mul_of_nonneg_right hk2 hP.le
        _ = κ * 1 * Real.log p.N ^ Cg := by ring
        _ ≤ κ * B.Aflat * Real.log p.N ^ Cg := by gcongr
    linarith
  nlinarith [hsq, hx0]

/-- The transport bound shared by rows G1 and O1. If `gt` is smooth, supported in the ball of radius
`γ* ℓ`, and its `C^k` norms are at most `c` times the envelope, then `∇gt · (T_M U - T_1 U)` obeys
the row bound times `c`. -/
private theorem row_transport_cnorm_le (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
    {K : Layer.S4Const} {Nprev Cg : ℝ} (hS : RecipeHyp p R K Nprev Cg) {t : ℝ}
    (ht : t ∈ Icc B.tIn B.τ)
    (hN₂ : Real.log p.N ^ Cg ≤ p.N ^ (2 * p.β)) {j : ℕ} (henv : 0 ≤ envScale p R j t) (m M₀ : ℕ)
    (hMeq : p.M = M₀) {C₀ KM C₁ c : ℝ}
    (hKM : KM = ((M₀ : ℝ) + 1) ^ 2 *
      (((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀))
    (hC₁ : C₁ = 2 ^ (m + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1) (hc : 0 ≤ c)
    {gt : R2 → ℝ} (hgts : ContDiff ℝ ∞ gt)
    (hgsupp : tsupport gt ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell))
    (hgt : ∀ k ≤ m + 1, Analysis.cnorm k gt ≤
      ENNReal.ofReal (c * (C₀ * Real.log p.N ^ C₀ * envScale p R j t * Layer.lamPow p k)))
    (a : Fin 2 → R2 → ℝ) (hadef : a = fun i x ↦
      Analysis.taylorTrunc p.M (fun y ↦ B.U t y i) x -
        Analysis.taylorTrunc 1 (fun y ↦ B.U t y i) x) :
    Analysis.cnorm m (fun x ↦ iteratedPartialDeriv [0] gt x * a 0 x +
      iteratedPartialDeriv [1] gt x * a 1 x) ≤
      ENNReal.ofReal (c * ((C₁ + |Cg|) * Real.log p.N ^ (C₁ + |Cg|) * B.sigma κ * envScale p R j t *
        Layer.lamPow p m * p.N ^ (-(2 * p.β)))) := by
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hS.gauge
  obtain ⟨hNpos, hlog, _, _⟩ := Layer.gauge_basic_bounds p hG
  have hKM0 : 0 ≤ KM := by rw [hKM]; positivity
  have hC1 : 2 ^ (m + 1) * |C₀| * KM ≤ C₁ := by
    rw [hC₁]
    have : 0 ≤ 2 ^ (m + 1) * KM := by positivity
    have := abs_nonneg C₀; have := abs_nonneg Cg
    nlinarith
  have hC2 : C₀ + Cg * ((M₀ : ℝ) + 3) ≤ C₁ := by
    rw [hC₁]
    have := le_abs_self C₀; have := le_abs_self Cg
    have : Cg * ((M₀ : ℝ) + 3) ≤ ((M₀ : ℝ) + 4) * |Cg| := by
      nlinarith [abs_nonneg Cg, le_abs_self Cg, neg_abs_le Cg]
    have : 0 ≤ 2 ^ (m + 1) * (|C₀| + 1) * KM := by positivity
    linarith
  have hC10 : 0 ≤ C₁ := le_trans (by positivity) hC1
  set L := Real.log p.N with hLdef
  have hLpos : 0 < L := by linarith
  have hM1 : 1 ≤ p.M := by
    unfold Layer.LayerParams.M
    exact Nat.lt_ceil.mpr (by have := p.β_pos; push_cast; positivity)
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := Layer.lamPow_pos p
  obtain ⟨hσ0, hσ1⟩ := row_G1_aux_sigma p hG hlog
  have hγg : p.gammaStar ≤ L ^ Cg := hG.gammaStar
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have hγpos : 0 < p.gammaStar := by linarith
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ'pos : 0 < ℓ' := by positivity
  have hℓ'1 : ℓ' ≤ 1 := by
    rw [hℓ']
    unfold Layer.LayerParams.ell
    calc p.gammaStar * p.N ^ (-(2 * p.β)) ≤ L ^ Cg * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right hγg (Real.rpow_nonneg hNpos.le _)
      _ ≤ p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right hN₂ (Real.rpow_nonneg hNpos.le _)
      _ = 1 := by rw [← Real.rpow_add hNpos]; simp
  have hGs : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (iteratedPartialDeriv [i] gt) := fun i ↦
    contDiff_top_iteratedPartialDeriv hgts [i]
  have hGsupp : ∀ i : Fin 2, tsupport (iteratedPartialDeriv [i] gt) ⊆
      Metric.closedBall (0 : R2) (2 * ℓ') := by
    intro i
    refine (tsupport_iteratedPartialDeriv_subset [i] _).trans (hgsupp.trans ?_)
    intro x hx
    rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hx; linarith
  set A0 : ℝ := |C₀| * L ^ C₀ * envScale p R j t with hA0
  have hA00 : 0 ≤ A0 := by have : 0 < L ^ C₀ := Real.rpow_pos_of_pos hLpos _; positivity
  have hAg : ∀ (i : Fin 2) (u : List (Fin 2)), u.length ≤ m → ∀ y,
      |iteratedPartialDeriv u (iteratedPartialDeriv [i] gt) y| ≤
          c * A0 * Layer.lamPow p (u.length + 1) := by
    intro i u hu y
    rw [← Analysis.iterPartial_append]
    have h2 : Analysis.cnorm (u.length + 1) gt ≤
        ENNReal.ofReal (c * A0 * Layer.lamPow p (u.length + 1)) := by
      refine (hgt _ (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h0 : 0 ≤ L ^ C₀ * envScale p R j t * Layer.lamPow p (u.length + 1) := by
        have : 0 < L ^ C₀ := Real.rpow_pos_of_pos hLpos _
        have := hlam (u.length + 1); positivity
      calc c * (C₀ * L ^ C₀ * envScale p R j t * Layer.lamPow p (u.length + 1))
          = c * (C₀ * (L ^ C₀ * envScale p R j t * Layer.lamPow p (u.length + 1))) := by ring
        _ ≤ c * (|C₀| * (L ^ C₀ * envScale p R j t * Layer.lamPow p (u.length + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) h0) hc
        _ = _ := by rw [hA0]; ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le (by have := hlam (u.length + 1); positivity) h2
      (u ++ [i]) (by simp) y
  have hUb : ∀ (i : Fin 2), ∀ k ≤ p.M,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun y ↦ B.U t y i) ≤
      ENNReal.ofReal (K.P ^ (k + 1)) := by
    intro i k hk
    exact hS.taylorU t ht i k (by nlinarith [Nat.zero_le (p.m0), Nat.zero_le p.M])
  have hTay : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (a i) ∧ ∀ (w : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 * ℓ' →
      |iteratedPartialDeriv w (a i) x| ≤
          ((p.M : ℝ) + 1) ^ 2 * (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) *
        ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) * ℓ' ^ (max (2 - w.length) 0) := by
    intro i
    rw [hadef]
    exact trow_G3_s_cyl_1_aux_taylor p.M hM1 (fun y ↦ B.U t y i) K.P K.P_one 2 two_pos
        (hUb i) ℓ' hℓ'pos hℓ'1
  set KM' : ℝ := KM * K.P ^ (M₀ + 1) with hKM'
  have hKM'0 : 0 ≤ KM' := by have := K.P_one; positivity
  have hBh : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ m →
      ∀ y ∈ Metric.closedBall (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (a i) y| ≤ KM' * ℓ' ^ (max (2 - v.length) 0) := by
    intro i v _ y hy
    have hy' : ‖y‖ ≤ 2 * ℓ' := by simpa using hy
    have := (hTay i).2 v y hy'
    rw [hMeq] at this
    calc _ ≤ _ := this
      _ = KM' * ℓ' ^ (max (2 - v.length) 0) := by rw [hKM', hKM]; ring
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  set Mb : ℝ := c * A0 * KM' * (p.gammaStar ^ 2 * (Layer.lamPow p m * p.N ^ (-(2 * p.β)))) with hMb
  have hMb0 : 0 ≤ Mb := by
    have := hlam m; have : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _; positivity
  have hprod : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ iteratedPartialDeriv [i] gt x * a i x) ≤
      ENNReal.ofReal (2 ^ m * Mb) := by
    intro i
    refine Layer.cnorm_mul_le_of_tsupport_subset (Metric.closedBall (0 : R2) (2 * ℓ')) m
      (iteratedPartialDeriv [i] gt) (a i) (fun b ↦ c * A0 * Layer.lamPow p (b + 1))
      (fun b ↦ KM' * ℓ' ^ (max (2 - b) 0)) ((hGs i).of_le (by exact_mod_cast le_top))
      ((hTay i).1.of_le (by exact_mod_cast le_top)) (hGsupp i) (hAg i) (hBh i)
      (fun b ↦ by have := hlam (b + 1); positivity) Mb hMb0 ?_
    intro a' b hab
    have hsc := row_G1_aux_scale p.N p.β p.gammaStar hN1 p.β_pos hγ1 m a' b hab
    have hlamdef : ∀ n : ℕ, Layer.lamPow p n = p.N ^ (2 * p.β * (n : ℝ)) := fun n ↦ rfl
    rw [hlamdef]
    calc c * A0 * p.N ^ (2 * p.β * ((a' + 1 : ℕ) : ℝ)) * (KM' * ℓ' ^ (max (2 - b) 0))
        = (c * A0 * KM') *
            (p.N ^ (2 * p.β * ((a' + 1 : ℕ) : ℝ)) *
              (p.gammaStar * p.N ^ (-(2 * p.β))) ^ (max (2 - b) 0)) := by
          rw [hℓ']; unfold Layer.LayerParams.ell; ring
      _ ≤ (c * A0 * KM') * (p.gammaStar ^ 2 * (p.N ^ (2 * p.β * (m : ℝ)) * p.N ^ (-(2 * p.β)))) :=
          mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = Mb := by rw [hMb, hlamdef]
  have hsm : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ iteratedPartialDeriv [i] gt x * a i x) :=
    fun i ↦ (hGs i).mul (hTay i).1
  have h2M0 : 0 ≤ 2 ^ m * Mb := by positivity
  refine (Analysis.cnorm_add_le_ofReal (hsm 0) (hsm 1) h2M0 h2M0 (hprod 0) (hprod 1)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hPg : K.P ≤ L ^ Cg := hG.P
  have hkey := row_G1_aux_gauge L C₀ Cg KM K.P p.gammaStar C₁ m M₀ hlog hKM0 K.P_one hPg
    hγpos.le hγg hC1 hC2
  have hrest : 0 ≤ envScale p R j t * (Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
    have := hlam m; have : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _; positivity
  have hrest' : 0 ≤ c * (envScale p R j t * (Layer.lamPow p m * p.N ^ (-(2 * p.β)))) :=
    mul_nonneg hc hrest
  have hLC : C₁ * L ^ C₁ * (B.sigma κ * L ^ (Cg / 2)) ≤
      (C₁ + |Cg|) * L ^ (C₁ + |Cg|) * B.sigma κ := by
    have h1 : L ^ C₁ * L ^ (Cg / 2) = L ^ (C₁ + Cg / 2) := by rw [← Real.rpow_add hLpos]
    have h2 : L ^ (C₁ + Cg / 2) ≤ L ^ (C₁ + |Cg|) :=
      Real.rpow_le_rpow_of_exponent_le hlog (by linarith [le_abs_self Cg, abs_nonneg Cg])
    have h3 : C₁ ≤ C₁ + |Cg| := by linarith [abs_nonneg Cg]
    calc C₁ * L ^ C₁ * (B.sigma κ * L ^ (Cg / 2)) =
          C₁ * (L ^ C₁ * L ^ (Cg / 2)) * B.sigma κ := by ring
      _ = C₁ * L ^ (C₁ + Cg / 2) * B.sigma κ := by rw [h1]
      _ ≤ (C₁ + |Cg|) * L ^ (C₁ + |Cg|) * B.sigma κ := by
          apply mul_le_mul_of_nonneg_right _ hσ0
          exact mul_le_mul h3 h2 (Real.rpow_nonneg hLpos.le _) (by linarith)
  clear_value Mb KM' A0 ℓ'
  calc 2 ^ m * Mb + 2 ^ m * Mb
      = (2 ^ (m + 1) * (|C₀| * L ^ C₀) * (KM * K.P ^ (M₀ + 1)) * p.gammaStar ^ 2) *
          (c * (envScale p R j t * (Layer.lamPow p m * p.N ^ (-(2 * p.β))))) := by
        simp only [hMb, hKM', hA0]; ring
    _ ≤ (C₁ * L ^ C₁) * (c * (envScale p R j t * (Layer.lamPow p m * p.N ^ (-(2 * p.β))))) :=
        mul_le_mul_of_nonneg_right hkey hrest'
    _ ≤ (C₁ * L ^ C₁) * (B.sigma κ * L ^ (Cg / 2)) *
          (c * (envScale p R j t * (Layer.lamPow p m * p.N ^ (-(2 * p.β))))) := by
        have h0 : 0 ≤ C₁ * L ^ C₁ := mul_nonneg hC10 (Real.rpow_nonneg hLpos.le _)
        have := mul_le_mul_of_nonneg_left hσ1 (mul_nonneg h0 hrest')
        calc (C₁ * L ^ C₁) * (c * (envScale p R j t * (Layer.lamPow p m * p.N ^ (-(2 * p.β)))))
            = (C₁ * L ^ C₁) * (c * (envScale p R j t * (Layer.lamPow p m * p.N ^ (-(2 * p.β))))) *
              1 := by ring
          _ ≤ (C₁ * L ^ C₁) * (c * (envScale p R j t * (Layer.lamPow p m * p.N ^ (-(2 * p.β))))) *
              (B.sigma κ * L ^ (Cg / 2)) := this
          _ = _ := by ring
    _ ≤ ((C₁ + |Cg|) * L ^ (C₁ + |Cg|) * B.sigma κ) *
          (c * (envScale p R j t * (Layer.lamPow p m * p.N ^ (-(2 * p.β))))) :=
        mul_le_mul_of_nonneg_right hLC hrest'
    _ = c * ((C₁ + |Cg|) * L ^ (C₁ + |Cg|) * B.sigma κ * envScale p R j t * Layer.lamPow p m *
          p.N ^ (-(2 * p.β))) := by ring

/-- Row G1 of the swirl table: past a threshold in `N`, if the pieces up to `j` satisfy envelope
bounds at order `m + 2 M + 3`, then at every time the transport source of piece `j` is smooth and
row G1 holds with exponent `-2β`. -/
theorem row_G1 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G1).g l q s)) ∧
        RowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .G1
          (-(2 * p.β)) := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hβ _ _ _ _ _ _ _ _ _ _ ↦
      absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨N₂, hN₂⟩ := Layer.exists_log_rpow_le_rpow Cg (by positivity : 0 < 2 * β)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨KM, hKM⟩ : ∃ KM : ℝ, KM = ((M₀ : ℝ) + 1) ^ 2 *
      (((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) := ⟨_, rfl⟩
  have hKM0 : 0 ≤ KM := by rw [hKM]; positivity
  refine ⟨N₂, fun m j hj C₀ ↦
    ⟨2 ^ (m + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1 + |Cg|, ?_⟩⟩
  intro p hβ hN κ B R K Nprev hS hA hjM hE t ht
  refine ⟨(src_rows_smooth_ring Pr β Cg p hβ R K Nprev hS j hj t ht).1 RowGamma.G1, ?_⟩
  intro l s
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hS.gauge
  obtain ⟨hNpos, hlog, _, _⟩ := Layer.gauge_basic_bounds p hG
  set C₁ : ℝ := 2 ^ (m + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1 with hC₁def
  have hC10 : 0 ≤ C₁ := by rw [hC₁def]; positivity
  set L := Real.log p.N with hLdef
  have hLpos : 0 < L := by linarith
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
  have hZ : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j := rfl
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R j t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := Layer.lamPow_pos p
  have hσ0 : 0 ≤ B.sigma κ := (row_G1_aux_sigma p hG hlog).1
  have hrhs0 : 0 ≤ (C₁ + |Cg|) * L ^ (C₁ + |Cg|) * B.sigma κ * envScale p R j t * Layer.lamPow p m *
      p.N ^ (-(2 * p.β)) := by
    have := hlam m; have : 0 < L ^ (C₁ + |Cg|) := Real.rpow_pos_of_pos hLpos _
    have : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _
    have := abs_nonneg Cg
    positivity
  change Analysis.cnorm m ((Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
    ENNReal.ofReal ((C₁ + |Cg|) * Real.log p.N ^ (C₁ + |Cg|) * B.sigma κ * envScale p R j t *
      Layer.lamPow p m *
      p.N ^ (-(2 * p.β)))
  rw [← hLdef]
  by_cases hl : l ≤ (piece Pr p R Nprev j).th.L
  swap
  · have hz : (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s t =
        fun _ ↦ (0 : ℝ) := by
      funext x
      simp [Def46r.FtG_transport, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
          Layer.presGradCoeff,
        hZ, hl]
    rw [hz]
    exact Analysis.cnorm_zero_le m _ hrhs0
  obtain ⟨gt, hgtdef⟩ : ∃ gt : R2 → ℝ, gt = (piece Pr p R Nprev j).th.g l s t := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : Fin 2 → R2 → ℝ, a = fun i x ↦
      Analysis.taylorTrunc p.M (fun y ↦ B.U t y i) x -
        Analysis.taylorTrunc 1 (fun y ↦ B.U t y i) x :=
        ⟨_, rfl⟩
  have hPMU : ∀ (k : ℕ) (i : Fin 2) (x : R2), B.PMU k t x i =
      Analysis.taylorTrunc k (fun y ↦ B.U t y i) x := by
    intro k i x; fin_cases i <;> simp [Layer.Background.PMU, Analysis.taylorTruncVec]
  have hcoef : (Def46r.FtG_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s t =
      fun x ↦ iteratedPartialDeriv [0] gt x * a 0 x + iteratedPartialDeriv [1] gt x * a 1 x := by
    funext x
    simp only [Def46r.FtG_transport, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
        Layer.presGradCoeff,
      hZ, hPMU]
    rw [ite_eq_left (show l ≤ ((piece Pr p R Nprev j).th).L from hl),
      ite_eq_left (show l ≤ ((piece Pr p R Nprev j).th).L from hl), hadef, hgtdef]
    simp only [iteratedPartialDeriv_word, pd, PDE.partialDeriv, e]
    ring
  rw [hcoef]
  obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS t ht
  simpa only [one_mul] using row_transport_cnorm_le p R hS ht
      (by rw [hβ]; exact hN₂ p.N hN) henv m M₀ hMeq
    hKM hC₁def zero_le_one (gt := gt)
      (hgtdef ▸ (piece_smooth_ring Pr β Cg p hβ R K Nprev hS j hj t ht l s).1.1)
    (hgtdef ▸ ((hsupp1 j hj l s).1.trans hsupp2))
    (fun k hk ↦ by
      rw [one_mul, hgtdef]; simpa only [pieces] using (hE j hj le_rfl
          k (by omega) t ht l s).1) a hadef

/-- A function smooth on an open set times a smooth function supported in it is smooth with support
in the support of the second. -/
theorem row_G3_aux_mulU {U : Set R2} (hU : IsOpen U) {f h : R2 → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hh : ContDiff ℝ ∞ h) (hsupp : tsupport h ⊆ U) :
    ContDiff ℝ ∞ (fun x ↦ f x * h x) ∧ tsupport (fun x ↦ f x * h x) ⊆ tsupport h := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x ↦ ?_, tsupport_mul_subset_right⟩
  by_cases hx : x ∈ U
  · exact (hf.contDiffAt (hU.mem_nhds hx)).mul hh.contDiffAt
  · have hx' : x ∉ tsupport h := fun h' ↦ hx (hsupp h')
    have hev : (fun y ↦ f y * h y) =ᶠ[nhds x] fun _ ↦ 0 := by
      have hopen : IsOpen (tsupport h)ᶜ := (isClosed_tsupport h).isOpen_compl
      filter_upwards [hopen.mem_nhds hx'] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

/-- Derivatives on the ball of radius `2 ℓ'` of a partial derivative of the Taylor part between
degrees 1 and `M` are at most the explicit constant times `ℓ' ℓ'^-|v|`. -/
theorem trow_G3_s_cyl_1_aux_gradTaylor (M : ℕ) (hM : 1 ≤ M) (g : R2 → ℝ) (Pb : ℝ) (hP1 : 1 ≤ Pb)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hb : ∀ k ≤ M, Analysis.cnormOn (Metric.ball (0 : R2) ρ) k g ≤ ENNReal.ofReal (Pb ^ (k + 1)))
    (ℓ' : ℝ) (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
      pd i (Analysis.taylorTrunc M g) x - pd i (Analysis.taylorTrunc 1 g) x) ∧
    ∀ (v : List (Fin 2)) (x : R2), x ∈ Metric.ball (0 : R2) (2 * ℓ') →
      |iteratedPartialDeriv v (fun x ↦
          pd i (Analysis.taylorTrunc M g) x - pd i (Analysis.taylorTrunc 1 g) x) x| ≤
        (((M : ℝ) + 1) ^ 2 * (Pb ^ (M + 1) * ((M : ℝ) + 1) ^ (M + 2) *
          ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) * ℓ') *
          (ℓ'⁻¹) ^ v.length := by
  obtain ⟨hs, hbound⟩ := trow_G3_s_cyl_1_aux_taylor M hM g Pb hP1 ρ hρ hb ℓ' hℓ hℓ1
  have hdM : Differentiable ℝ (Analysis.taylorTrunc M g) := by
    rw [← Analysis.D3_1_eval_jet]; exact Analysis.R10_propagator_aux1 _
  have hd1 : Differentiable ℝ (Analysis.taylorTrunc 1 g) := by
    rw [← Analysis.D3_1_eval_jet]; exact Analysis.R10_propagator_aux1 _
  have hT : (fun x ↦ pd i (Analysis.taylorTrunc M g) x - pd i (Analysis.taylorTrunc 1 g) x) =
      pd i (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) := by
    funext x
    change fderiv ℝ (Analysis.taylorTrunc M g) x (e i) -
        fderiv ℝ (Analysis.taylorTrunc 1 g) x (e i) =
      fderiv ℝ (fun x ↦ Analysis.taylorTrunc M g x - Analysis.taylorTrunc 1 g x) x (e i)
    rw [fderiv_fun_sub (hdM x) (hd1 x)]
    rfl
  rw [hT]
  refine ⟨contDiff_top_iteratedPartialDeriv hs [i], fun v x hx ↦ ?_⟩
  rw [Layer.iteratedPartialDeriv_pd i _ v]
  have hx' : ‖x‖ ≤ 2 * ℓ' := by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
  refine (hbound (v ++ [i]) x hx').trans ?_
  set KK : ℝ := ((M : ℝ) + 1) ^ 2 *
      (Pb ^ (M + 1) * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M)
  have hKK : 0 ≤ KK := by positivity
  have hlen : (v ++ [i]).length = v.length + 1 := by simp
  rw [hlen]
  have hpow : ℓ' ^ (max (2 - (v.length + 1)) 0) ≤ ℓ' * (ℓ'⁻¹) ^ v.length := by
    have hinv : 1 ≤ ℓ'⁻¹ := (one_le_inv₀ hℓ).mpr hℓ1
    rcases Nat.eq_zero_or_pos v.length with hv | hv
    · rw [hv]; simp
    · have : max (2 - (v.length + 1)) 0 = 0 := by omega
      rw [this, pow_zero]
      obtain ⟨k, hk⟩ : ∃ k, v.length = 1 + k := ⟨v.length - 1, by omega⟩
      rw [hk, pow_add, pow_one, ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul]
      exact one_le_pow₀ hinv
  calc KK * ℓ' ^ (max (2 - (v.length + 1)) 0) ≤ KK * (ℓ' * (ℓ'⁻¹) ^ v.length) :=
        mul_le_mul_of_nonneg_left hpow hKK
    _ = KK * ℓ' * (ℓ'⁻¹) ^ v.length := by ring

/-- The bound of row G3: the Taylor source of piece `j` satisfies the row bound with exponent `-2β`.
-/
private theorem row_G3_auxG3 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        RowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .G3
          (-(2 * p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N2, hN2⟩ := row_G3_aux_envHyp g Pr β Cg
  refine ⟨N2, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C4, hC4, e4, h4⟩ := row_G3_aux_vMpres g (m + 2 * Mβ + 3)
  set KT : ℝ := ((Mβ : ℝ) + 1) ^ 2 *
      (((Mβ : ℝ) + 1) ^ (Mβ + 2) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ) with hKT
  set A₀ : ℝ := 2 ^ (m + 1) * ((m : ℝ) + 1) * KT * C4 * 2 ^ e4 * |C₀| with hA₀
  set a₀ : ℝ := |C₀| + |Cg| * ((Mβ : ℝ) + e4 + 2) with ha₀
  clear_value KT A₀ a₀
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  refine ⟨max A₀ a₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA hjM hE t ht l s
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hwf := hH.wf
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hgpow : ∀ k : ℕ, p.gauge Cg ^ k ≤ Real.log p.N ^ (|Cg| * k) := p.gauge_pow_le hlog1
  have hP : PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hH.phase t ht
  have hxc : g.NodeOK (B.xc t) := hwf.node_ok t ht
  have hγ1 := hP.one_le_γ
  have hCX0 := hP.CX_pos
  have hr : 0 < p.gammaStar * p.ell := hP.ℓ'_pos
  have hℓ1 : p.gammaStar * p.ell ≤ 1 := hP.ℓ'_le.trans (min_le_left _ _)
  have hU0 : ∀ (i : Fin 2), (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g 0 s t =
      fun _ ↦ 0 :=
    fun i ↦ piece_bands_ring_s_cyl_8_aux_vM0 g B.xc p.M R.X p.N _ i s t
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have e : (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G3).g 0 s t = fun _ ↦ 0 := by
      funext x
      change (if 0 ≤ (pieceFam Pr p R Nprev j j).om.L then
          (pd 0 (B.PMTh p.M t) x - pd 0 (B.PMTh 1 t) x) *
            (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g 0 s t x else 0) +
        (if 0 ≤ (pieceFam Pr p R Nprev j j).om.L then
          (pd 1 (B.PMTh p.M t) x - pd 1 (B.PMTh 1 t) x) *
            (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g 0 s t x else 0) = 0
      rw [hU0 0, hU0 1]; simp
    change Analysis.cnorm m _ ≤ _
    rw [e]; exact Layer.cnorm_zero_fun_le m _
  by_cases hlL : l ≤ (pieceFam Pr p R Nprev j j).om.L
  swap
  · have e : (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G3).g l s t = fun _ ↦ 0 := by
      funext x
      change (if l ≤ (pieceFam Pr p R Nprev j j).om.L then
          (pd 0 (B.PMTh p.M t) x - pd 0 (B.PMTh 1 t) x) *
            (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g l s t x else 0) +
        (if l ≤ (pieceFam Pr p R Nprev j j).om.L then
          (pd 1 (B.PMTh p.M t) x - pd 1 (B.PMTh 1 t) x) *
            (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g l s t x else 0) = 0
      rw [ite_eq_right hlL, ite_eq_right hlL, add_zero]
    change Analysis.cnorm m _ ≤ _
    rw [e]; exact Layer.cnorm_zero_fun_le m _
  set U : Fin 2 → R2 → ℝ :=
    fun i ↦ (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g l s t with hU
  set T : Fin 2 → R2 → ℝ := fun i x ↦ pd i (B.PMTh p.M t) x - pd i (B.PMTh 1 t) x with hT
  have e : (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G3).g l s t = fun x ↦
      U 0 x * T 0 x + U 1 x * T 1 x := by
    funext x
    change (if l ≤ (pieceFam Pr p R Nprev j j).om.L then
        (pd 0 (B.PMTh p.M t) x - pd 0 (B.PMTh 1 t) x) *
          (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g l s t x else 0) +
      (if l ≤ (pieceFam Pr p R Nprev j j).om.L then
        (pd 1 (B.PMTh p.M t) x - pd 1 (B.PMTh 1 t) x) *
          (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g l s t x else 0) = _
    rw [ite_eq_left hlL, ite_eq_left hlL]
    simp only [hU, hT]
    ring
  set G0 : ℝ := max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t)) with hG0
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  clear_value G0 lam
  have hEnv : ∀ q : Fin 2, EnvHypRing g ((pieceFam Pr p R Nprev j j).om.g l q t)
      (p.gammaStar * p.ell) G0 lam (p.N * l)
      (m + 2 * Mβ + 3) := by
    intro q
    rw [← hpM, hG0, hlam]
    exact (hN2 p hpβ hpN R K Nprev hH C₀ j (m + 2 * p.M + 3) hj t ht
      (fun m' hm' ↦ hE j hj le_rfl m' hm' t ht) l hl1 q).2
  have hG00 : 0 ≤ G0 := by rw [hG0]; exact le_max_left _ _
  have hlam1 : 1 ≤ lam := by rw [hlam]; exact Real.one_le_rpow hN1' (by linarith [p.β_pos])
  have hUb : ∀ (i : Fin 2) (k : ℕ), k ≤ m →
      ContDiff ℝ ∞ (U i) ∧
      Analysis.cnorm k (U i) ≤ ENNReal.ofReal
        (C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ k)) :=
    fun i k hk ↦ h4 B.xc t hxc R.X p.M p.gammaStar K.CX (p.gammaStar * p.ell) hP p.N hN1' _ l
      hl1 G0 lam hEnv k
      (by rw [hpM]; omega) i s
  have hUs : ∀ i, ContDiff ℝ ∞ (U i) := fun i ↦ (hUb i 0 (Nat.zero_le _)).1
  have hKc : IsClosed (seedSupp Pr p R t) :=
    (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hVan : ∀ (l' : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (pieceFam Pr p R Nprev j j).om.g l' sl t x = 0 := by
    intro l' sl x hx
    exact image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (((layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht).1 j hj l' sl).2.1 hm)
  have hUsupp : ∀ i, tsupport (U i) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro i
    have hv := vMpres_eq_zero_off g B.xc (X := R.X) (N := p.N) hKc p.M hVan i l s
    exact (closure_minimal (fun x hx ↦ by_contra fun hx' ↦
        (Function.mem_support.mp hx) (hv x hx')) hKc).trans
      (layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht).2
  have hThb : ∀ k ≤ p.M, Analysis.cnormOn (Metric.ball (0 : R2) 2) k (B.Th t) ≤
      ENNReal.ofReal (K.P ^ (k + 1)) :=
    fun k hk ↦ hH.taylorTh t ht k (by nlinarith)
  have hM1 : 1 ≤ p.M := by
    unfold Layer.LayerParams.M
    exact Nat.lt_ceil.mpr (by have := p.β_pos; push_cast; positivity)
  have hTT := fun i : Fin 2 ↦
      trow_G3_s_cyl_1_aux_gradTaylor p.M hM1 (B.Th t) K.P K.P_one 2 two_pos hThb
    (p.gammaStar * p.ell) hr hℓ1 i
  set Kc : ℝ := ((p.M : ℝ) + 1) ^ 2 *
      (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) * ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) *
    (p.gammaStar * p.ell) with hKc'
  clear_value Kc
  have hKc0 : 0 ≤ Kc := by rw [hKc']; have := K.P_one; positivity
  have hLc1 : 1 ≤ (p.gammaStar * p.ell)⁻¹ := (one_le_inv₀ hr).mpr hℓ1
  have hLclam : (p.gammaStar * p.ell)⁻¹ ≤ lam := by
    rw [mul_inv, hlam]
    have h1 : p.ell⁻¹ = p.N ^ (2 * p.β) := by
      unfold Layer.LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
    rw [h1]
    have h2 : p.gammaStar⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hγ1
    calc p.gammaStar⁻¹ * p.N ^ (2 * p.β) ≤ 1 * p.N ^ (2 * p.β) := by gcongr
      _ = _ := one_mul _
  set Bsum : ℝ := C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ m) with hBsum
  clear_value Bsum
  have hBsum0 : 0 ≤ Bsum := by rw [hBsum]; positivity
  have hprod : ∀ i, Analysis.cnorm m (fun x ↦ U i x * T i x) ≤
      ENNReal.ofReal (2 ^ m * Kc * (((m : ℝ) + 1) * Bsum)) := by
    intro i
    have h := Layer.cnorm_mul_le_of_deriv_bound m (U i) (T i) (p.gammaStar * p.ell) Kc
        (p.gammaStar * p.ell)⁻¹
        (hUs i) (hUsupp i)
      (hTT i).1 hKc0 hLc1 (fun v _ y hy ↦ (hTT i).2 v y hy)
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have hterm : ∀ k ∈ Finset.range (m + 1), Analysis.cn k (U i) * (p.gammaStar * p.ell)⁻¹ ^
        (m - k) ≤ Bsum := by
      intro k hk
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : Analysis.cn k (U i) ≤ C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ k) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hUb i k hk').2
      have h2 : (p.gammaStar * p.ell)⁻¹ ^ (m - k) ≤ lam ^ (m - k) :=
        pow_le_pow_left₀ (by positivity) hLclam _
      calc Analysis.cn k (U i) * (p.gammaStar * p.ell)⁻¹ ^ (m - k)
          ≤ (C4 * (p.gammaStar + K.CX) ^ e4 * (G0 / (p.N * l) * lam ^ k)) * lam ^ (m - k) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = Bsum := by
            rw [hBsum]
            have : lam ^ k * lam ^ (m - k) = lam ^ m := by rw [← pow_add, Nat.add_sub_cancel' hk']
            rw [← this]; ring
    calc ∑ k ∈ Finset.range (m + 1), Analysis.cn k (U i) * (p.gammaStar * p.ell)⁻¹ ^ (m - k)
        ≤ ∑ _ ∈ Finset.range (m + 1), Bsum := Finset.sum_le_sum hterm
      _ = ((m : ℝ) + 1) * Bsum := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  change Analysis.cnorm m _ ≤ _
  rw [e]
  have hTs : ∀ i, ContDiff ℝ ∞ (T i) := fun i ↦ (hTT i).1
  refine (Layer.cnorm_add_le_ofReal ((hUs 0).mul (hTs 0)) ((hUs 1).mul (hTs 1))
      (by positivity) (by positivity)
    (hprod 0) (hprod 1)).trans (ENNReal.ofReal_le_ofReal ?_)
  have henv0 : 0 ≤ envScale p R j t := by
    unfold envScale
    have := (hA t ht).1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hσ0 : 0 ≤ B.sigma κ := by unfold Layer.Background.sigma; positivity
  have hνσ : B.nu κ p.N / p.N ≤ B.sigma κ := by
    have eν : B.nu κ p.N / p.N = Real.sqrt (κ / B.Aflat) := by
      unfold Layer.Background.nu; field_simp
    rw [eν]
    unfold Layer.Background.sigma
    obtain ⟨hk0, -, -⟩ := hG.kappa
    have hA1 := hG.Aflat.1
    apply Real.sqrt_le_sqrt
    have hA0 : 0 < B.Aflat := by linarith
    rw [div_le_iff₀ hA0, mul_assoc]
    exact le_mul_of_one_le_right hk0.le (one_le_mul_of_one_le_of_one_le hA1 hA1)
  have hG0le : G0 / (p.N * l) ≤ B.sigma κ * |C₀| * Real.log p.N ^ |C₀| * envScale p R j t := by
    have hC : C₀ * Real.log p.N ^ C₀ ≤ |C₀| * Real.log p.N ^ |C₀| := by
      rcases le_or_gt 0 C₀ with hc | hc
      · rw [abs_of_nonneg hc]
      · have h1 : C₀ * Real.log p.N ^ C₀ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hlog0 _)
        have h2 : 0 ≤ |C₀| * Real.log p.N ^ |C₀| := by positivity
        linarith
    have h1 : G0 ≤ B.nu κ p.N * l * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) := by
      rw [hG0]
      refine max_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC henv0) (by positivity)
    calc G0 / (p.N * l) ≤ B.nu κ p.N * l *
          (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) / (p.N * l) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = (B.nu κ p.N / p.N) * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) := by
          field_simp
      _ ≤ B.sigma κ * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) :=
          mul_le_mul_of_nonneg_right hνσ (by positivity)
      _ = _ := by ring
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXg : K.CX ≤ p.gauge Cg := hG.CX
  have hPg : K.P ≤ p.gauge Cg := hG.P
  have hP0 : 0 ≤ K.P := le_trans zero_le_one K.P_one
  have hF2 : (p.gammaStar + K.CX) ^ e4 ≤ 2 ^ e4 * p.gauge Cg ^ e4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hell1 : p.ell = p.N ^ (-(2 * p.β)) := rfl
  have hF1 : Kc ≤ KT * p.gauge Cg ^ (Mβ + 1) * (p.gauge Cg * p.N ^ (-(2 * p.β))) := by
    rw [hKc', hpM, hell1]
    have h1 : K.P ^ (Mβ + 1) ≤ p.gauge Cg ^ (Mβ + 1) := pow_le_pow_left₀ hP0 hPg _
    have hN4 : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
    calc ((Mβ : ℝ) + 1) ^ 2 *
          (K.P ^ (Mβ + 1) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ) *
          (p.gammaStar * p.N ^ (-(2 * p.β)))
        = KT * K.P ^ (Mβ + 1) * (p.gammaStar * p.N ^ (-(2 * p.β))) := by rw [hKT]; ring
      _ ≤ KT * p.gauge Cg ^ (Mβ + 1) * (p.gauge Cg * p.N ^ (-(2 * p.β))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul_of_nonneg_right hγg hN4)
            (by positivity) (by positivity)
  have hlamPow : lam ^ m = Layer.lamPow p m := by
    rw [hlam, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hX0 : 0 ≤ B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β)) := by
    have : 0 ≤ Layer.lamPow p m := Real.rpow_nonneg hNpos.le _
    have : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
    positivity
  have step1 : 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) + 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) ≤
      A₀ * p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| *
        (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
    have eq : 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) + 2 ^ m * Kc * (((m : ℝ) + 1) * Bsum) =
        (2 ^ (m + 1) * ((m : ℝ) + 1) * C4) * Kc * (p.gammaStar + K.CX) ^ e4 *
          (G0 / (p.N * l)) * lam ^ m := by
      rw [hBsum]
      generalize (p.gammaStar + K.CX) ^ e4 = ge
      generalize G0 / (p.N * l) = gl
      ring
    rw [eq, hlamPow]
    have ha0 : 0 ≤ 2 ^ (m + 1) * ((m : ℝ) + 1) * C4 := by positivity
    have hlp : 0 ≤ Layer.lamPow p m := Real.rpow_nonneg hNpos.le _
    calc (2 ^ (m + 1) * ((m : ℝ) + 1) * C4) * Kc * (p.gammaStar + K.CX) ^ e4 *
          (G0 / (p.N * l)) * Layer.lamPow p m
        ≤ (2 ^ (m + 1) * ((m : ℝ) + 1) * C4) *
          (KT * p.gauge Cg ^ (Mβ + 1) * (p.gauge Cg * p.N ^ (-(2 * p.β)))) *
            (2 ^ e4 * p.gauge Cg ^ e4) *
              (B.sigma κ * |C₀| * Real.log p.N ^ |C₀| * envScale p R j t) *
              Layer.lamPow p m := by
          apply mul_le_mul_of_nonneg_right _ hlp
          apply mul_le_mul _ hG0le (by positivity) (by positivity)
          apply mul_le_mul _ hF2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hF1 ha0
      _ = A₀ * p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by grind
  refine step1.trans ?_
  have hgp := hgpow (Mβ + e4 + 2)
  have hLa : p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| ≤ Real.log p.N ^ a₀ := by
    calc p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀|
        ≤ Real.log p.N ^ (|Cg| * ((Mβ + e4 + 2 : ℕ) : ℝ)) * Real.log p.N ^ |C₀| :=
          mul_le_mul_of_nonneg_right hgp (Real.rpow_nonneg hlog0 _)
      _ = Real.log p.N ^ a₀ := by
          rw [← Real.rpow_add (by linarith), ha₀]; congr 1; push_cast; ring
  have hA0C : A₀ ≤ max A₀ a₀ := le_max_left _ _
  have haC : Real.log p.N ^ a₀ ≤ Real.log p.N ^ (max A₀ a₀) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  calc A₀ * p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀| *
        (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β)))
      = A₀ * (p.gauge Cg ^ (Mβ + e4 + 2) * Real.log p.N ^ |C₀|) *
          (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
        rw [mul_assoc A₀]
    _ ≤ (max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) *
          (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        exact mul_le_mul hA0C (hLa.trans haC) (by positivity) (le_trans hA00 hA0C)
    _ = _ := by ring

/-- Row G3 of the swirl table: under the same hypotheses the Taylor source of piece `j` is smooth
and row G3 holds with exponent `-2β`. -/
theorem row_G3 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G3).g l q s)) ∧
        RowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .G3
          (-(2 * p.β)) := by
  obtain ⟨Nthr, h⟩ := row_G3_auxG3 g Pr β Cg
  refine ⟨Nthr, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C, hC⟩ := h m j hj C₀
  refine ⟨C, fun p hp hN κ B R K Nprev hH hA hjM hE s hs ↦
      ⟨fun l q ↦ ?_, hC p hp hN R K Nprev hH hA hjM hE s hs⟩⟩
  exact (src_rows_smooth_ring Pr β Cg p hp R K Nprev hH j hj s hs).1 .G3 l q

/-- The wave vector of the recipe is `N ∇X(0)`. -/
theorem row_G4_aux_xi {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (hM : 1 ≤ M)
    (N : ℝ) (t : ℝ) : R.xi N t = N • Layer.gradV (R.X t) 0 := by
  have hc : ∀ a b : ℕ, a + b ≤ M → (R.Xt t).coeff a b = Analysis.mixedPartial a b (R.X t) 0 := by
    intro a b hab
    have h := Analysis.D3_1_jet_eval M (R.Xt t)
    conv_lhs => rw [← h]
    simp [Analysis.Poly.coeff, Analysis.jet, hab]
    rfl
  have h10 : (R.Xt t).coeff 1 0 = pd 0 (R.X t) 0 := hc 1 0 (by omega)
  have h01 : (R.Xt t).coeff 0 1 = pd 1 (R.X t) 0 := hc 0 1 (by omega)
  unfold NodeRecipeKin.xi
  congr 1
  ext i
  fin_cases i <;> simp [NodeRecipeKin.xiN, Layer.xiN, Analysis.Poly.linVec,
      Layer.gradV, e, h10, h01]

/-- The beyond-frozen `sin` coefficient in components: `vS` minus
`f perp(l N ∇X(0)) / |l N ∇X(0)|²`. -/
theorem row_G4_aux_WS (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ) (X f : R2 → ℝ) (K : ℕ)
    (x : R2) (k : Fin 2) :
    wSRing rg xc N l X f K x k = vSRing rg xc N l X f K x k -
      f x * (Layer.perp ((l : ℝ) • (N • Layer.gradV X 0)) k / ‖(l : ℝ) •
        (N • Layer.gradV X 0)‖ ^ 2) := by
  simp only [wSRing, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The bound of row G4: the frozen source of piece `j` satisfies the row bound with exponent `-2β`.
-/
private theorem row_G4_auxG4 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        RowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .G4
          (-(2 * p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N2, hN2⟩ := row_G3_aux_envHyp g Pr β Cg
  refine ⟨N2, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨Cf, hCf, ef, hfz⟩ := exists_cnormV_wS_wC_ring_le g (m + 2 * Mβ + 3)
  set A₀ : ℝ := 8 * Cf * 2 ^ ef * |C₀| with hA₀
  set a₀ : ℝ := |C₀| + |Cg| * ((ef : ℝ) + 3) with ha₀
  clear_value A₀ a₀
  refine ⟨max A₀ a₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA hjM hE t ht l s
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hwf := hH.wf
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hgpow : ∀ k : ℕ, p.gauge Cg ^ k ≤ Real.log p.N ^ (|Cg| * k) := p.gauge_pow_le hlog1
  have hP : PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hH.phase t ht
  have hxc : g.NodeOK (B.xc t) := hwf.node_ok t ht
  have hγ1 := hP.one_le_γ
  have hCX0 := hP.CX_pos
  have hr : 0 < p.gammaStar * p.ell := hP.ℓ'_pos
  have hN2g : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hM1 : 1 ≤ p.M := by
    unfold Layer.LayerParams.M
    exact Nat.lt_ceil.mpr (by have := p.β_pos; push_cast; positivity)
  have hGi : ∀ i : Fin 2, B.G t i = pd i (B.Th t) 0 := fun i ↦ by
    fin_cases i <;> simp [Layer.Background.G, e]
  have hGb : ∀ i : Fin 2, |B.G t i| ≤ K.P ^ 2 := by
    intro i
    rw [hGi i]
    exact Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by have := K.P_one; positivity)
        (hH.taylorTh t ht 1 (by nlinarith)) [i]
      (by simp) 0 (Metric.mem_ball_self (by norm_num))
  set cc : Fin 2 → ℝ := fun i ↦
      Layer.perp ((l : ℝ) • R.xi p.N t) i / ‖(l : ℝ) • R.xi p.N t‖ ^ 2 with hcc
  have hF : ∀ (i : Fin 2) (x : R2),
      (Layer.uFrPres (R.xi p.N) (pieceFam Pr p R Nprev j j).om i).g l s t x =
      (pieceFam Pr p R Nprev j j).om.g l s t x * cc i := by
    intro i x
    change (∑ q : Fin 2, Layer.requad q ((pieceFam Pr p R Nprev j j).om.g l q t x *
        Layer.perp ((l : ℝ) • R.xi p.N t) i /
      ‖(l : ℝ) • R.xi p.N t‖ ^ 2) 0 s) = _
    rw [Fin.sum_univ_two, hcc]
    obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
    · simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  have hU0 : ∀ (i : Fin 2), (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g 0 s t =
      fun _ ↦ 0 :=
    fun i ↦ piece_bands_ring_s_cyl_8_aux_vM0 g B.xc p.M R.X p.N _ i s t
  have hcc0 : l = 0 → ∀ i, cc i = 0 := fun hl i ↦ by rw [hcc]; simp [hl, Layer.perp]
  have hshape : ∀ (ll : ℕ) (x : R2),
      (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G4).g ll s t x =
      (if ll ≤ max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L then
        B.G t 0 * ((if ll ≤ (pieceFam Pr p R Nprev j j).om.L then
            (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g ll s t x else 0) +
          (if ll ≤ (pieceFam Pr p R Nprev j j).om.L then
            -((Layer.uFrPres (R.xi p.N) (pieceFam Pr p R Nprev j j).om 0).g ll s t x) else
                0)) else 0) +
      (if ll ≤ max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L then
        B.G t 1 * ((if ll ≤ (pieceFam Pr p R Nprev j j).om.L then
            (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g ll s t x else 0) +
          (if ll ≤ (pieceFam Pr p R Nprev j j).om.L then
            -((Layer.uFrPres (R.xi p.N) (pieceFam Pr p R Nprev j j).om 1).g ll s t x) else
                0)) else 0) :=
    fun ll x ↦ rfl
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have e : (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G4).g 0 s t = fun _ ↦ 0 := by
      funext x
      rw [hshape 0 x, hF 0 x, hF 1 x, hU0 0, hU0 1, hcc0 rfl 0, hcc0 rfl 1]; simp
    change Analysis.cnorm m _ ≤ _
    rw [e]; exact Layer.cnorm_zero_fun_le m _
  by_cases hlL : l ≤ (pieceFam Pr p R Nprev j j).om.L
  swap
  · have e : (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G4).g l s t = fun _ ↦ 0 := by
      funext x
      rw [hshape l x, max_self]
      simp only [ite_eq_right hlL, add_zero]
    change Analysis.cnorm m _ ≤ _
    rw [e]; exact Layer.cnorm_zero_fun_le m _
  set U : Fin 2 → R2 → ℝ :=
    fun i ↦ (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g l s t with hU
  set W : Fin 2 → R2 → ℝ :=
    fun i x ↦ U i x - (pieceFam Pr p R Nprev j j).om.g l s t x * cc i with hW
  have e : (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G4).g l s t = fun x ↦
      B.G t 0 * W 0 x + B.G t 1 * W 1 x := by
    funext x
    rw [hshape l x, max_self]
    simp only [ite_eq_left hlL]
    rw [hF 0 x, hF 1 x]
    simp only [hW, hU]
    ring
  set G0 : ℝ := max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t)) with hG0
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  clear_value G0 lam
  have hEnv : ∀ q : Fin 2, EnvHypRing g ((pieceFam Pr p R Nprev j j).om.g l q t)
      (p.gammaStar * p.ell) G0 lam (p.N * l)
      (m + 2 * Mβ + 3) := by
    intro q
    rw [← hpM, hG0, hlam]
    exact (hN2 p hpβ hpN R K Nprev hH C₀ j (m + 2 * p.M + 3) hj t ht
      (fun m' hm' ↦ hE j hj le_rfl m' hm' t ht) l hl1 q).2
  have hG00 : 0 ≤ G0 := by rw [hG0]; exact le_max_left _ _
  have hlam1 : 1 ≤ lam := by rw [hlam]; exact Real.one_le_rpow hN1' (by linarith [p.β_pos])
  have hlam0 : 0 < lam := by linarith
  set Bw : ℝ := Cf * (p.gammaStar + K.CX) ^ ef *
    (G0 / (p.N * l) * ((p.gammaStar * p.ell) + lam / (p.N * l)) * lam ^ m) with hBw
  clear_value Bw
  have hBw0 : 0 ≤ Bw := by rw [hBw]; positivity
  have hwb : ∀ q : Fin 2,
      Layer.cnormV m (wSRing g (B.xc t) p.N l (R.X t)
        ((pieceFam Pr p R Nprev j j).om.g l q t) p.M) ≤
        ENNReal.ofReal Bw ∧
      Layer.cnormV m (wCRing g (B.xc t) p.N l (R.X t)
        ((pieceFam Pr p R Nprev j j).om.g l q t) p.M) ≤
        ENNReal.ofReal Bw := by
    intro q
    have h := hfz (B.xc t) hxc (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hP p.N hN1' l hl1
        _ G0 lam (hEnv q) m p.M
      (by rw [hpM]; omega)
    rw [hBw]; exact h
  have hVel := fun q : Fin 2 ↦
      displacedSiteJets_ring_pieces_aux g (B.xc t) hxc (R.X t) p.M p.gammaStar K.CX
      (p.gammaStar * p.ell) hP
    p.N hN1' l hl1 ((pieceFam Pr p R Nprev j j).om.g l q t) (hEnv q).smooth (hEnv q).supp p.M
  have hgs : ∀ q : Fin 2, ContDiff ℝ ∞ ((pieceFam Pr p R Nprev j j).om.g l q t) :=
    fun q ↦ (hEnv q).smooth
  have hXi : (l : ℝ) • R.xi p.N t = (l : ℝ) • (p.N • Layer.gradV (R.X t) 0) := by
    rw [row_G4_aux_xi R hM1]
  have pick : ∀ (v : R2 → R2) (k : Fin 2) {b : ℝ≥0∞}, Layer.cnormV m v ≤ b →
      Analysis.cnorm m (fun x ↦ v x k) ≤ b := by
    intro v k b hv
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · exact (le_max_left _ _).trans hv
    · exact (le_max_right _ _).trans hv
  have hwSs : ∀ (q k : Fin 2),
      ContDiff ℝ ∞ (fun x ↦ wSRing g (B.xc t) p.N l (R.X t)
        ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k) := by
    intro q k
    have e1 :
        (fun x ↦ wSRing g (B.xc t) p.N l (R.X t)
          ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k) = fun x ↦
        (vParSRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k +
          vPerpSRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k) -
        (pieceFam Pr p R Nprev j j).om.g l q t x *
          (Layer.perp ((l : ℝ) • (p.N • Layer.gradV (R.X t) 0)) k / ‖(l : ℝ) •
            (p.N • Layer.gradV (R.X t) 0)‖ ^ 2) := by
      funext x; rw [row_G4_aux_WS]; simp only [vSRing, PiLp.add_apply]
    rw [e1]
    exact (((hVel q k).1).add (hVel q k).2.2.1).sub ((hgs q).mul contDiff_const)
  have hwCs : ∀ (q k : Fin 2),
      ContDiff ℝ ∞ (fun x ↦ wCRing g (B.xc t) p.N l (R.X t)
        ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k) := by
    intro q k
    have e1 :
        (fun x ↦ wCRing g (B.xc t) p.N l (R.X t)
          ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k) = fun x ↦
        vParCRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k +
          vPerpCRing g (B.xc t) p.N l (R.X t)
            ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x k := by
      funext x; simp only [wCRing, vCRing, PiLp.add_apply]
    rw [e1]
    exact (hVel q k).2.1.add (hVel q k).2.2.2
  have hWeq : ∀ i : Fin 2, (s = 0 → W i = fun x ↦
        wSRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l 0 t) p.M x i +
          -(wCRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l 1 t) p.M x i)) ∧
      (s = 1 → W i = fun x ↦
        wCRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l 0 t) p.M x i +
          wSRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l 1 t) p.M x i) := by
    intro i
    constructor
    · rintro rfl
      funext x
      rw [row_G4_aux_WS, hW, hU, hcc, hXi]
      simp only [wCRing]
      change (∑ q : Fin 2, Layer.requad q
          ((vSRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x) i)
        ((vCRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x) i)
          0) - _ = _
      rw [Fin.sum_univ_two]
      simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
    · rintro rfl
      funext x
      rw [row_G4_aux_WS, hW, hU, hcc, hXi]
      simp only [wCRing]
      change (∑ q : Fin 2, Layer.requad q
          ((vSRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x) i)
        ((vCRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x) i)
          1) - _ = _
      rw [Fin.sum_univ_two]
      simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]
      ring
  have hWb : ∀ i : Fin 2, ContDiff ℝ ∞ (W i) ∧ Analysis.cnorm m (W i) ≤
      ENNReal.ofReal (Bw + Bw) := by
    intro i
    obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · rw [(hWeq i).1 rfl]
      exact ⟨(hwSs 0 i).add (hwCs 1 i).neg,
          Layer.cnorm_add_le_ofReal (hwSs 0 i) (hwCs 1 i).neg hBw0 hBw0
        (pick _ i (hwb 0).1) (Layer.cnorm_neg_le hBw0 (pick _ i (hwb 1).2))⟩
    · rw [(hWeq i).2 rfl]
      exact ⟨(hwCs 0 i).add (hwSs 1 i),
          Layer.cnorm_add_le_ofReal (hwCs 0 i) (hwSs 1 i) hBw0 hBw0
        (pick _ i (hwb 0).2) (pick _ i (hwb 1).1)⟩
  change Analysis.cnorm m _ ≤ _
  rw [e]
  have hterm : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ B.G t i * W i x) ≤
      ENNReal.ofReal (K.P ^ 2 * (Bw + Bw)) := fun i ↦
    (Layer.cnorm_const_mul_le_of_le (by positivity) (hWb i).2 (B.G t i)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hGb i) (by positivity)))
  have hP0 : 0 ≤ K.P := le_trans zero_le_one K.P_one
  refine (Layer.cnorm_add_le_ofReal (contDiff_const.mul (hWb 0).1)
      (contDiff_const.mul (hWb 1).1)
    (by positivity) (by positivity) (hterm 0) (hterm 1)).trans (ENNReal.ofReal_le_ofReal ?_)
  have henv0 : 0 ≤ envScale p R j t := by
    unfold envScale
    have := (hA t ht).1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hσ0 : 0 ≤ B.sigma κ := by unfold Layer.Background.sigma; positivity
  have hνσ : B.nu κ p.N / p.N ≤ B.sigma κ := by
    have eν : B.nu κ p.N / p.N = Real.sqrt (κ / B.Aflat) := by
      unfold Layer.Background.nu; field_simp
    rw [eν]
    unfold Layer.Background.sigma
    obtain ⟨hk0, -, -⟩ := hG.kappa
    have hA1 := hG.Aflat.1
    apply Real.sqrt_le_sqrt
    have hA0 : 0 < B.Aflat := by linarith
    rw [div_le_iff₀ hA0, mul_assoc]
    exact le_mul_of_one_le_right hk0.le (one_le_mul_of_one_le_of_one_le hA1 hA1)
  have hG0le : G0 / (p.N * l) ≤ B.sigma κ * |C₀| * Real.log p.N ^ |C₀| * envScale p R j t := by
    have hC : C₀ * Real.log p.N ^ C₀ ≤ |C₀| * Real.log p.N ^ |C₀| := by
      rcases le_or_gt 0 C₀ with hc | hc
      · rw [abs_of_nonneg hc]
      · have h1 : C₀ * Real.log p.N ^ C₀ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hlog0 _)
        have h2 : 0 ≤ |C₀| * Real.log p.N ^ |C₀| := by positivity
        linarith
    have h1 : G0 ≤ B.nu κ p.N * l * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) := by
      rw [hG0]
      refine max_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC henv0) (by positivity)
    calc G0 / (p.N * l) ≤ B.nu κ p.N * l *
          (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) / (p.N * l) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = (B.nu κ p.N / p.N) * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) := by
          field_simp
      _ ≤ B.sigma κ * (|C₀| * Real.log p.N ^ |C₀| * envScale p R j t) :=
          mul_le_mul_of_nonneg_right hνσ (by positivity)
      _ = _ := by ring
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXg : K.CX ≤ p.gauge Cg := hG.CX
  have hPg : K.P ≤ p.gauge Cg := hG.P
  have hF2 : (p.gammaStar + K.CX) ^ ef ≤ 2 ^ ef * p.gauge Cg ^ ef := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hP2 : K.P ^ 2 ≤ p.gauge Cg ^ 2 := pow_le_pow_left₀ hP0 hPg _
  have hell1 : p.ell = p.N ^ (-(2 * p.β)) := rfl
  have hmix : (p.gammaStar * p.ell) + lam / (p.N * l) ≤ 2 * p.gauge Cg * p.N ^ (-(2 * p.β)) := by
    have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have h1 : lam / (p.N * l) ≤ lam / p.N := by
      apply div_le_div_of_nonneg_left hlam0.le hNpos; nlinarith
    have h2 : lam / p.N = p.N ^ (2 * p.β - 1) := by
      rw [hlam, Real.rpow_sub hNpos, Real.rpow_one]
    have h3 : p.N ^ (2 * p.β - 1) ≤ p.N ^ (-(2 * p.β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1' (by linarith [p.β_le])
    have h4 : p.gammaStar * p.ell ≤ p.gauge Cg * p.N ^ (-(2 * p.β)) := by
      rw [hell1]
      exact mul_le_mul_of_nonneg_right hγg hN2g
    have h5 : p.N ^ (-(2 * p.β)) ≤ p.gauge Cg * p.N ^ (-(2 * p.β)) := le_mul_of_one_le_left hN2g hg1
    linarith
  have hlamPow : lam ^ m = Layer.lamPow p m := by
    rw [hlam, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hX0 : 0 ≤ B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β)) := by
    have : 0 ≤ Layer.lamPow p m := Real.rpow_nonneg hNpos.le _
    positivity
  have hlp : 0 ≤ Layer.lamPow p m := Real.rpow_nonneg hNpos.le _
  have step1 : K.P ^ 2 * (Bw + Bw) + K.P ^ 2 * (Bw + Bw) ≤
      A₀ * p.gauge Cg ^ (ef + 3) * Real.log p.N ^ |C₀| *
        (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
    have eq : K.P ^ 2 * (Bw + Bw) + K.P ^ 2 * (Bw + Bw) =
        (4 * Cf) * K.P ^ 2 * (p.gammaStar + K.CX) ^ ef * (G0 / (p.N * l)) *
          ((p.gammaStar * p.ell) + lam / (p.N * l)) * lam ^ m := by
      rw [hBw]
      generalize (p.gammaStar + K.CX) ^ ef = ge
      generalize G0 / (p.N * l) = gl
      generalize (p.gammaStar * p.ell) + lam / (p.N * l) = mx
      ring
    rw [eq, hlamPow]
    calc (4 * Cf) * K.P ^ 2 * (p.gammaStar + K.CX) ^ ef * (G0 / (p.N * l)) *
          ((p.gammaStar * p.ell) + lam / (p.N * l)) * Layer.lamPow p m
        ≤ (4 * Cf) * p.gauge Cg ^ 2 * (2 ^ ef * p.gauge Cg ^ ef) *
            (B.sigma κ * |C₀| * Real.log p.N ^ |C₀| * envScale p R j t) *
            (2 * p.gauge Cg * p.N ^ (-(2 * p.β))) * Layer.lamPow p m := by
          apply mul_le_mul_of_nonneg_right _ hlp
          apply mul_le_mul _ hmix (by positivity) (by positivity)
          apply mul_le_mul _ hG0le (by positivity) (by positivity)
          apply mul_le_mul _ hF2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hP2 (by positivity)
      _ = A₀ * p.gauge Cg ^ (ef + 3) * Real.log p.N ^ |C₀| *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by grind
  refine step1.trans ?_
  have hgp := hgpow (ef + 3)
  have hLa : p.gauge Cg ^ (ef + 3) * Real.log p.N ^ |C₀| ≤ Real.log p.N ^ a₀ := by
    calc p.gauge Cg ^ (ef + 3) * Real.log p.N ^ |C₀|
        ≤ Real.log p.N ^ (|Cg| * ((ef + 3 : ℕ) : ℝ)) * Real.log p.N ^ |C₀| :=
          mul_le_mul_of_nonneg_right hgp (Real.rpow_nonneg hlog0 _)
      _ = Real.log p.N ^ a₀ := by
          rw [← Real.rpow_add (by linarith), ha₀]; congr 1; push_cast; ring
  have hA0C : A₀ ≤ max A₀ a₀ := le_max_left _ _
  have haC : Real.log p.N ^ a₀ ≤ Real.log p.N ^ (max A₀ a₀) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  calc A₀ * p.gauge Cg ^ (ef + 3) * Real.log p.N ^ |C₀| *
        (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β)))
      = A₀ * (p.gauge Cg ^ (ef + 3) * Real.log p.N ^ |C₀|) *
          (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
        rw [mul_assoc A₀]
    _ ≤ (max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) *
          (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        exact mul_le_mul hA0C (hLa.trans haC) (by positivity) (le_trans hA00 hA0C)
    _ = _ := by ring

/-- Row G4 of the swirl table: under the same hypotheses the frozen source of piece `j` is smooth
and row G4 holds with exponent `-2β`. -/
theorem row_G4 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G4).g l q s)) ∧
        RowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .G4
          (-(2 * p.β)) := by
  obtain ⟨Nthr, h⟩ := row_G4_auxG4 g Pr β Cg
  refine ⟨Nthr, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C, hC⟩ := h m j hj C₀
  refine ⟨C, fun p hp hN κ B R K Nprev hH hA hjM hE s hs ↦
      ⟨fun l q ↦ ?_, hC p hp hN R K Nprev hH hA hjM hE s hs⟩⟩
  exact (src_rows_smooth_ring Pr β Cg p hp R K Nprev hH j hj s hs).1 .G4 l q

/-- Row O1 of the vorticity table: under the same hypotheses the transport source of piece `j` is
smooth and row O1 holds with exponent `-2β`. -/
theorem row_O1 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O1).g l q s)) ∧
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .O1
          (-(2 * p.β)) := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hβ _ _ _ _ _ _ _ _ _ _ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨N₂, hN₂⟩ := Layer.exists_log_rpow_le_rpow Cg (by positivity : 0 < 2 * β)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨KM, hKM⟩ : ∃ KM : ℝ, KM = ((M₀ : ℝ) + 1) ^ 2 *
      (((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) := ⟨_, rfl⟩
  have hKM0 : 0 ≤ KM := by rw [hKM]; positivity
  refine ⟨N₂, fun m j hj C₀ ↦
    ⟨2 ^ (m + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1 + |Cg|, ?_⟩⟩
  intro p hβ hN κ B R K Nprev hS hA hjM hE t ht
  refine ⟨(src_rows_smooth_ring Pr β Cg p hβ R K Nprev hS j hj t ht).2 RowOmega.O1, ?_⟩
  intro l s
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hS.gauge
  obtain ⟨hNpos, hlog, _, _⟩ := Layer.gauge_basic_bounds p hG
  set C₁ : ℝ := 2 ^ (m + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1 with hC₁def
  have hC10 : 0 ≤ C₁ := by rw [hC₁def]; positivity
  set L := Real.log p.N with hLdef
  have hLpos : 0 < L := by linarith
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
  have hZ : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j := rfl
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R j t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := Layer.lamPow_pos p
  have hσ0 : 0 ≤ B.sigma κ := (row_G1_aux_sigma p hG hlog).1
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hν0 : 0 ≤ B.nu κ p.N := by rw [hν]; positivity
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hrhs0 : 0 ≤ B.nu κ p.N * l *
      ((C₁ + |Cg|) * L ^ (C₁ + |Cg|) * B.sigma κ * envScale p R j t *
        Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by
    have := hlam m; have : 0 < L ^ (C₁ + |Cg|) := Real.rpow_pos_of_pos hLpos _
    have : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _
    have := abs_nonneg Cg
    positivity
  change Analysis.cnorm m ((Def46r.FtO_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s t) ≤
    ENNReal.ofReal (B.nu κ p.N * l *
      ((C₁ + |Cg|) * Real.log p.N ^ (C₁ + |Cg|) * B.sigma κ * envScale p R j t *
      Layer.lamPow p m * p.N ^ (-(2 * p.β))))
  rw [← hLdef]
  by_cases hl : l ≤ (piece Pr p R Nprev j).om.L
  swap
  · have hz : (Def46r.FtO_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s t =
        fun _ ↦ (0 : ℝ) := by
      funext x
      simp [Def46r.FtO_transport, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
          Layer.presGradCoeff,
        Layer.omToTrig, hZ, hl]
    rw [hz]
    exact Analysis.cnorm_zero_le m _ hrhs0
  obtain ⟨σ, s', hgt, hσ⟩ : ∃ (σ : ℝ) (s' : Fin 2),
      (Layer.omToTrig (piece Pr p R Nprev j).om).g l s t =
        (fun x ↦ σ * (piece Pr p R Nprev j).om.g l s' t x) ∧
      |σ| = 1 := by
    have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hs01 with rfl | rfl
    · exact ⟨-1, 1, by funext x; simp [Layer.omToTrig], by norm_num⟩
    · exact ⟨1, 0, by funext x; simp [Layer.omToTrig], by norm_num⟩
  obtain ⟨gt, hgtdef⟩ : ∃ gt : R2 → ℝ, gt = fun x ↦ σ * (piece Pr p R Nprev j).om.g l s' t x :=
    ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : Fin 2 → R2 → ℝ, a = fun i x ↦
      Analysis.taylorTrunc p.M (fun y ↦ B.U t y i) x -
        Analysis.taylorTrunc 1 (fun y ↦ B.U t y i) x :=
        ⟨_, rfl⟩
  have hPMU : ∀ (k : ℕ) (i : Fin 2) (x : R2), B.PMU k t x i =
      Analysis.taylorTrunc k (fun y ↦ B.U t y i) x := by
    intro k i x; fin_cases i <;> simp [Layer.Background.PMU, Analysis.taylorTruncVec]
  have hcoef : (Def46r.FtO_transport B R p.N (pieceFam Pr p R Nprev j) j).g l s t =
      fun x ↦ iteratedPartialDeriv [0] gt x * a 0 x + iteratedPartialDeriv [1] gt x * a 1 x := by
    funext x
    simp only [Def46r.FtO_transport, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
        Layer.presGradCoeff,
      hZ, hPMU]
    rw [ite_eq_left (show l ≤ (Layer.omToTrig (piece Pr p R Nprev j).om).L from hl),
      ite_eq_left (show l ≤ (Layer.omToTrig (piece Pr p R Nprev j).om).L from hl),
        hgt, hadef, hgtdef]
    simp only [iteratedPartialDeriv_word, pd, PDE.partialDeriv, e]
    ring
  rw [hcoef]
  obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS t ht
  refine row_transport_cnorm_le p R hS ht (by rw [hβ]; exact hN₂ p.N hN) henv m M₀ hMeq hKM hC₁def
    (mul_nonneg hν0 hl0) (gt := gt)
    (by rw [hgtdef]; exact contDiff_const.mul
         (piece_smooth_ring Pr β Cg p hβ R K Nprev hS j hj t ht l s').2.1.1)
    ?_ (fun k hk ↦ ?_) a hadef
  · rw [hgtdef]
    exact (tsupport_mul_subset_right (f := fun _ ↦ σ)).trans ((hsupp1 j hj l s').2.1.trans hsupp2)
  · have h1 := (hE j hj le_rfl k (by omega) t ht l s').2
    simp only [pieces] at h1
    rw [hgtdef]
    exact (Layer.cnorm_const_mul_le_of_abs_le_one _ hσ.le).trans h1

end Layer
end Ring
end EulerBlowup
