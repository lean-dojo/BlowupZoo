/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.Propagator
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import PDE.FDeriv.PartialDeriv.WithinExtension

public import BoussinesqBlowup.Layer.TimeRates.Core.RecipeRows.Basic

/-!
# Time rows of the recipe

Bounds the time derivatives of the phase `Xt`, the wave vector `xi` and the amplitude generator of
the recipe (`timeRows_Xt`, `timeRows_xi`, `timeRows_ampGen`), and of the phase near the node
(`timeRows_X_node`). The flow and amplitude propagators of a layer get their rows in both time
arguments from `timeRows_props_aux_main`. The time rows `FunTimeRows` and `CoefTimeRows`, the
background data `BgTimeData` and the rows of linear equations `ode_timeRows` are in
`BoussinesqBlowup.Layer.TimeRates.Core.RecipeRows.Basic`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time rows of the phase. Above a threshold, under the stage hypotheses and time data `BgTimeData`
of order `j` with rate `L`, and `‖R.Xt‖ ≤ MX`, the phase polynomials are smooth in time and the
`j'`-th time derivative of the coefficient of degree `n` is at most
`rowG c j' L ^ j' L ^ (2(n - 1)) MX` for `j' ≤ j + 1`. -/
theorem timeRows_Xt (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) →
      ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) ∧
      ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
        (∀ ij : Analysis.Idx p.M, |iteratedDerivWithin j' R.Xt (Icc B.tIn B.τ) t ij| ≤
            rowG c j' * L ^ j' * L ^ (2 * ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1)) * MX) ∧
        ‖iteratedDerivWithin j' R.Xt (Icc B.tIn B.τ) t‖ ≤
          rowG c j' * L ^ ((p.M + 1) * j') * MX := by
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  have hα₀0 : (0 : ℝ) ≤ 2 ^ (M₀ + 1) * ((M₀ : ℝ) + 1) ^ 4 := by positivity
  refine ⟨3 * (2 ^ (M₀ + 1) * ((M₀ : ℝ) + 1) ^ 4 + 1), by linarith, 0, ?_⟩
  intro p hpβ _ κ B R K Nprev _ hS _ j L hBT MX hMX
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hMk : p.M ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by
    nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M]
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hUm : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 m)
      (Icc B.tIn B.τ ×ˢ univ) := fun m ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).contDiff.comp_contDiffOn hS.wf.smoothU).congr
      (fun z _ ↦ rfl)
  exact timeRows_Xt_of_jets hS.wf.tIn_lt B.U R.Xt R.phase.solves
      (Nat.ceil_pos.mpr (by have := p.β_pos; positivity)) (by rw [hMp])
    (fun m a b ↦ (Kit.truncJet_contDiffOn B.U B.tIn B.τ hS.wf.smoothU p.M m a b).2)
    (fun s hs m ↦ by
      have h := congrArg (fun v : R2 ↦ v m) (hS.wf.oddU s hs 0)
      simp only [neg_zero, PiLp.neg_apply] at h
      linarith)
    B.D (fun s hs m c ↦ timeRows_Xt_aux_D B hS.wf s hs m c) hBT.smoothD j hL1 hBT.dtD
    (fun m a b hr n hn t ht ↦
          timeRows_Xt_aux_jet hS.wf.tIn_lt (fun s x ↦ B.U s x m) (hUm m) n a b (a + b) le_rfl
      ht (by positivity) (hBT.dtU n hn t ht m (a + b) (hr.trans hMk))) MX hMX

/-- The time rows of the phase coefficients in split form, with the spatial weight `K.P` of the
background separated from the time rate `L`. -/
theorem timeRows_Xt_split (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) →
      ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ, ∀ ij : Analysis.Idx p.M,
        |iteratedDerivWithin j' R.Xt (Icc B.tIn B.τ) t ij| ≤
          rowG c j' * (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX := by
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  have hα₀0 : (0 : ℝ) ≤ 2 ^ (M₀ + 1) * ((M₀ : ℝ) + 1) ^ 4 := by positivity
  refine ⟨3 * (2 ^ (M₀ + 1) * ((M₀ : ℝ) + 1) ^ 4 + 1), by linarith, 0, ?_⟩
  intro p hpβ _ κ B R K Nprev hG hS hA j L hBT MX hMX
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hMk : p.M ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by
    nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M]
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hUm : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 m)
      (Icc B.tIn B.τ ×ˢ univ) := fun m ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).contDiff.comp_contDiffOn hS.wf.smoothU).congr
      (fun z _ ↦ rfl)
  exact timeRows_Xt_split_of_jets hS.wf.tIn_lt B.U R.Xt R.phase.solves
      (Nat.ceil_pos.mpr (by have := p.β_pos; positivity)) (by rw [hMp])
    (fun m a b ↦ (Kit.truncJet_contDiffOn B.U B.tIn B.τ hS.wf.smoothU p.M m a b).2)
    (fun s hs m ↦ by
      have h := congrArg (fun v : R2 ↦ v m) (hS.wf.oddU s hs 0)
      simp only [neg_zero, PiLp.neg_apply] at h
      linarith)
    B.D (fun s hs m c ↦ timeRows_Xt_aux_D B hS.wf s hs m c) hBT.smoothD j K.P_one hL1 hBT.dtD
    (fun m a b hr n hn t ht ↦
          timeRows_Xt_aux_jet hS.wf.tIn_lt (fun s x ↦ B.U s x m) (hUm m) n a b (a + b) le_rfl
      ht (by positivity) (hBT.dtU' n hn t ht m (a + b) (hr.trans hMk))) MX hMX

/-- A polynomial evaluated at the origin is its constant coefficient. -/
theorem timeRows_X_node_aux_eval0 {M : ℕ} (G : Analysis.Poly M) (ij : Analysis.Idx M)
    (hij : (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 0) :
    Analysis.Poly.eval G 0 = G ij := by
  unfold Analysis.Poly.eval
  rw [Finset.sum_eq_single ij]
  · have hi : (ij.val.1 : ℕ) = 0 := by omega
    have hj : (ij.val.2 : ℕ) = 0 := by omega
    simp [hi, hj]
  · intro ij' _ hne
    have h : (ij'.val.1 : ℕ) ≠ 0 ∨ (ij'.val.2 : ℕ) ≠ 0 := by grind
    rcases h with h | h <;> simp [h]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Evaluation of a polynomial at a point is a continuous linear map on `Analysis.Poly M`. -/
private theorem timeRows_X_node_aux_evalCLM {M : ℕ} (y : R2) :
    ∃ ev : Analysis.Poly M →L[ℝ] ℝ, ∀ G, ev G = Analysis.Poly.eval G y := by
  have hlin : IsLinearMap ℝ (fun G : Analysis.Poly M ↦ Analysis.Poly.eval G y) :=
    ⟨fun G G' ↦ by
      unfold Analysis.Poly.eval
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ij _ ↦ by simp only [Pi.add_apply]; ring,
     fun c G ↦ by
      unfold Analysis.Poly.eval
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ij _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
  exact ⟨LinearMap.toContinuousLinearMap (hlin.mk' _), fun G ↦ by simp⟩

/-- Derivative bounds on a ball of radius `ρ ≤ L⁻²` for a polynomial with no constant term whose
coefficient of degree `n` is at most `A L ^ (2(n - 1))`. -/
private theorem timeRows_X_node_aux_poly {M : ℕ} (G : Analysis.Poly M) {A L ρ : ℝ}
    (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hρ : L ^ 2 * ρ ≤ 1)
    (hG : ∀ ij : Analysis.Idx M, |G ij| ≤ A * L ^ (2 * ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1)))
    (h00 : ∀ ij : Analysis.Idx M, (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 0 → G ij = 0)
    (w : List (Fin 2)) (x : R2) (hx : ‖x‖ ≤ ρ) :
    |iteratedPartialDeriv w (Analysis.Poly.eval G) x| ≤
      ((M : ℝ) + 1) ^ (2 * M + 6) * A *
        (if w.length = 0 then ‖x‖ else L ^ (2 * (w.length - 1))) := by
  obtain ⟨hs, hvan⟩ := poly_eval_high_deriv_eq_zero G
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hLx : L ^ 2 * ‖x‖ ≤ 1 := (mul_le_mul_of_nonneg_left hx (by positivity)).trans hρ
  have hLx0 : 0 ≤ L ^ 2 * ‖x‖ := by positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (if w.length = 0 then ‖x‖ else L ^ (2 * (w.length - 1))) := ⟨_, rfl⟩
  rw [← hB]
  have hB0 : 0 ≤ B := by rw [hB]; split_ifs <;> positivity
  rcases Nat.lt_or_ge M w.length with hbig | hsmall
  · rw [hvan w hbig]; simp only [abs_zero]; positivity
  have hrepr : Analysis.Poly.eval G = fun y ↦ ∑ ij : Analysis.Idx M,
      (G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) *
        Analysis.monom ij.val.1 ij.val.2 y := by
    funext y; unfold Analysis.Poly.eval Analysis.monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Analysis.iterPartial_eq_mixedPartial (hs.of_le (by exact_mod_cast le_top)) w le_rfl,
      hrepr, mixedPartial_sum_monom_idx]
  have hcnt := PDE.count_zero_add_count_one w
  set p := w.count 0
  set q := w.count 1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A * (((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2)) * B :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hterm : ∀ ij : Analysis.Idx M,
      |G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ)) *
      (((ij.val.1 : ℕ).descFactorial p : ℝ) * ((ij.val.2 : ℕ).descFactorial q : ℝ)) *
      Analysis.monom (ij.val.1 - p) (ij.val.2 - q) x| ≤ K := by
    intro ij
    have hiM : (ij.val.1 : ℕ) ≤ M := by have := ij.property; omega
    have hjM : (ij.val.2 : ℕ) ≤ M := by have := ij.property; omega
    by_cases hip : (ij.val.1 : ℕ) < p
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 hip]; simp only [Nat.cast_zero,
          zero_mul, mul_zero, abs_zero]; exact hK0
    by_cases hjq : (ij.val.2 : ℕ) < q
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 hjq]; simp only [Nat.cast_zero,
          zero_mul, mul_zero, abs_zero]; exact hK0
    rw [not_lt] at hip hjq
    by_cases hd0 : (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 0
    · rw [h00 ij hd0]; simp only [zero_div, zero_mul, abs_zero]; exact hK0
    have hfac : (1 : ℝ) ≤ (Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ Nat.factorial ij.val.1 := by exact_mod_cast Nat.factorial_pos _
      have h2 : (1 : ℝ) ≤ Nat.factorial ij.val.2 := by exact_mod_cast Nat.factorial_pos _
      nlinarith
    have hc : |G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))| ≤
        A * L ^ (2 * ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1)) := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hfac)]
      exact (div_le_self (abs_nonneg _) hfac).trans (hG ij)
    have hd1 := descFactorial_le_succ_pow M ij.val.1 p hiM (by omega)
    have hd2 := descFactorial_le_succ_pow M ij.val.2 q hjM (by omega)
    have hmon : |Analysis.monom (ij.val.1 - p) (ij.val.2 - q) x| ≤
        ‖x‖ ^ ((ij.val.1 : ℕ) + ij.val.2 - (p + q)) := by
      refine (abs_monom_le_norm_pow _ _ x).trans (le_of_eq ?_)
      congr 1; omega
    have hkey : L ^ (2 * ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1)) * ‖x‖ ^
        ((ij.val.1 : ℕ) + ij.val.2 - (p + q)) ≤ B := by
      rw [hB]
      split_ifs with hk
      · have hd : (ij.val.1 : ℕ) + (ij.val.2 : ℕ) - (p + q) =
            ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) + 1 := by omega
        rw [hd, pow_succ, pow_mul, ← mul_assoc, ← mul_pow]
        exact mul_le_of_le_one_left hx0 (pow_le_one₀ hLx0 hLx)
      · have hd : 2 * ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) = 2 * (w.length - 1) +
            2 * ((ij.val.1 : ℕ) + ij.val.2 - (p + q)) := by
          grind
        rw [hd, pow_add, mul_assoc, pow_mul, pow_mul, ← mul_pow]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hLx0 hLx)
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    calc |G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))| *
          ((((ij.val.1 : ℕ).descFactorial p : ℕ) : ℝ)
            * (((ij.val.2 : ℕ).descFactorial q : ℕ) : ℝ)) *
          |Analysis.monom (ij.val.1 - p) (ij.val.2 - q) x|
        ≤ (A * L ^ (2 * ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1))) *
              (((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2)) *
          ‖x‖ ^ ((ij.val.1 : ℕ) + ij.val.2 - (p + q)) := by gcongr
      _ = A * (((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2)) *
          (L ^ (2 * ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1)) * ‖x‖ ^
            ((ij.val.1 : ℕ) + ij.val.2 - (p + q))) := by ring
      _ ≤ K := by rw [hK]; exact mul_le_mul_of_nonneg_left hkey (by positivity)
  have hcard : (Fintype.card (Analysis.Idx M) : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
    have h1 : Fintype.card (Analysis.Idx M) ≤ (M + 1) ^ 2 := by
      calc Fintype.card (Analysis.Idx M) ≤ Fintype.card (Fin (M + 1) × Fin (M + 1)) :=
            Fintype.card_subtype_le _
        _ = (M + 1) ^ 2 := by simp [pow_two]
    exact_mod_cast h1
  calc ∑ ij : Analysis.Idx M, |G ij / ((Nat.factorial ij.val.1 : ℝ)
    * (Nat.factorial ij.val.2 : ℝ)) *
      (((ij.val.1 : ℕ).descFactorial p : ℝ) * ((ij.val.2 : ℕ).descFactorial q : ℝ)) *
      Analysis.monom (ij.val.1 - p) (ij.val.2 - q) x|
      ≤ ∑ _ : Analysis.Idx M, K := Finset.sum_le_sum fun ij _ ↦ hterm ij
    _ = Fintype.card (Analysis.Idx M) * K := by simp
    _ ≤ ((M : ℝ) + 1) ^ 2 * K := by gcongr
    _ = ((M : ℝ) + 1) ^ (2 * M + 6) * A * B := by rw [hK]; ring

/-- Time rows of a transported phase near the node, from the split row bounds on its coefficients.
-/
theorem timeRows_X_node_of_rows {M M₀ : ℕ} (hMM : M = M₀) {tIn τ : ℝ} (hab : tIn < τ)
    (Xt : ℝ → Analysis.Poly M)
    (hXC : ContDiffOn ℝ ∞ Xt (Icc tIn τ)) (hX0 : ∀ s ∈ Icc tIn τ, Analysis.Poly.eval (Xt s) 0 = 0)
    (p : LayerParams) {κ : ℝ} {B : Background} {K : S4Const} {Nprev Cg : ℝ}
    (hG : GaugeHyp κ p B K Nprev Cg)
    (habs : 2 * Real.log p.N ^ (2 * Cg) ≤ p.N ^ (2 * p.β)) {c : ℝ} (hc1 : 1 ≤ c) (j : ℕ) {L MX : ℝ}
    (hL1 : 1 ≤ L) (hMX : ∀ s ∈ Icc tIn τ, ‖Xt s‖ ≤ MX)
    (hrows : ∀ j' ≤ j + 1, ∀ t ∈ Icc tIn τ, ∀ ij : Analysis.Idx M,
      |iteratedDerivWithin j' Xt (Icc tIn τ) t ij| ≤
        rowG c j' * (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX) :
    CoefTimeRows (Icc tIn τ) (Metric.ball (0 : R2) (2 * p.gammaStar * p.ell))
        (fun t x ↦ Analysis.Poly.eval (Xt t) x) (j + 1)
        (fun a k _ ↦ rowG (c * ((M₀ : ℝ) + 1) ^ (2 * M₀ + 6)) a * (L + K.P ^ 2) ^
          a * K.P ^ (k - 1) * MX) ∧
      ∀ a ≤ j + 1, ∀ s ∈ Icc tIn τ,
        (∀ y : R2, iteratedDerivWithin a (fun s' ↦ Analysis.Poly.eval (Xt s') y) (Icc tIn τ) s =
            Analysis.Poly.eval (iteratedDerivWithin a Xt (Icc tIn τ) s) y) ∧
        iteratedDerivWithin a (fun s' ↦ Analysis.Poly.eval (Xt s') 0) (Icc tIn τ) s = 0 ∧
        ∀ y ∈ Metric.ball (0 : R2) (2 * p.gammaStar * p.ell),
          |iteratedDerivWithin a (fun s' ↦ Analysis.Poly.eval (Xt s') y) (Icc tIn τ) s| ≤
            rowG (c * ((M₀ : ℝ) + 1) ^ (2 * M₀ + 6)) a * (L + K.P ^ 2) ^ a * MX * ‖y‖ := by
  have hC1 : (1 : ℝ) ≤ ((M₀ : ℝ) + 1) ^ (2 * M₀ + 6) :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M₀])
  have hU := uniqueDiffOn_Icc hab
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 < K.P := lt_of_lt_of_le one_pos hP1
  have hΛ0 : 0 ≤ L + K.P ^ 2 := by positivity
  have hPℓ : K.P * (2 * p.gammaStar * p.ell) ≤ 1 := by
    have hNe : Real.exp 1 ≤ p.N := hG.N_ge
    have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
    have hN1 : 1 < p.N :=
      lt_of_lt_of_le (by have := Real.add_one_lt_exp (one_ne_zero); linarith) hNe
    have hlog : 0 < Real.log p.N := Real.log_pos hN1
    have hg0 : 0 ≤ p.gauge Cg := Real.rpow_nonneg hlog.le _
    have hγ0 : 0 ≤ p.gammaStar := by
      unfold LayerParams.gammaStar; exact (div_pos (by norm_num) hG.psi0_pos).le
    have hell0 : 0 ≤ p.ell := by unfold LayerParams.ell; exact (Real.rpow_pos_of_pos hNpos _).le
    have h1 : K.P * (2 * p.gammaStar * p.ell) ≤ 2 * (p.gauge Cg * p.gauge Cg) * p.ell := by
      have := mul_le_mul hG.P hG.gammaStar hγ0 hg0
      nlinarith
    have h2 : p.gauge Cg * p.gauge Cg = Real.log p.N ^ (2 * Cg) := by
      unfold LayerParams.gauge; rw [← Real.rpow_add hlog]; congr 1; ring
    have h3 : p.ell = (p.N ^ (2 * p.β))⁻¹ := by
      unfold LayerParams.ell; rw [Real.rpow_neg hNpos.le]
    calc K.P * (2 * p.gammaStar * p.ell) ≤ 2 * (p.gauge Cg * p.gauge Cg) * p.ell := h1
      _ = 2 * Real.log p.N ^ (2 * Cg) / p.N ^ (2 * p.β) := by rw [h2, h3, div_eq_mul_inv]
      _ ≤ 1 := by rw [div_le_one (Real.rpow_pos_of_pos hNpos _)]; exact habs
  have hsP1 : 1 ≤ Real.sqrt K.P := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hP1
  have hsP2 : ∀ n : ℕ, Real.sqrt K.P ^ (2 * n) = K.P ^ n := fun n ↦ by
    rw [pow_mul, Real.sq_sqrt hP0.le]
  have hLℓ : Real.sqrt K.P ^ 2 * (2 * p.gammaStar * p.ell) ≤ 1 := by
    rw [Real.sq_sqrt hP0.le]; exact hPℓ
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hMX0 : 0 ≤ MX := (norm_nonneg _).trans (hMX tIn ⟨le_rfl, hab.le⟩)
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hrg0 : ∀ a, 0 ≤ rowG c a := fun a ↦ by unfold rowG; positivity
  have hrg0' : ∀ a, 0 ≤ rowG (c * ((M₀ : ℝ) + 1) ^ (2 * M₀ + 6)) a := fun a ↦ by
    unfold rowG; positivity
  have hA0 : ∀ a, 0 ≤ rowG c a * (L + K.P ^ 2) ^ a * MX :=
    fun a ↦ mul_nonneg (mul_nonneg (hrg0 a) (by positivity)) hMX0
  have hA0' : ∀ a, 0 ≤ rowG (c * ((M₀ : ℝ) + 1) ^ (2 * M₀ + 6)) a * (L + K.P ^ 2) ^
      a * MX := fun a ↦
    mul_nonneg (mul_nonneg (hrg0' a) (by positivity)) hMX0
  have hγ : 0 < p.gammaStar := by
    unfold LayerParams.gammaStar; exact div_pos (by norm_num) hG.psi0_pos
  have hℓ : 0 < p.ell := by
    unfold LayerParams.ell; exact Real.rpow_pos_of_pos (lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge) _
  have hρ1 : 2 * p.gammaStar * p.ell ≤ 1 := by nlinarith [mul_pos hγ hℓ]
  have hid : ∀ (a : ℕ) (y : R2), ∀ s ∈ Icc tIn τ,
      iteratedDerivWithin a (fun s' ↦ Analysis.Poly.eval (Xt s') y) (Icc tIn τ) s =
      Analysis.Poly.eval (iteratedDerivWithin a Xt (Icc tIn τ) s) y := by
    intro a y s hs
    obtain ⟨ev, hev⟩ := timeRows_X_node_aux_evalCLM (M := M) y
    have h := timeRows_Xt_aux_clm ev ((hXC s hs).of_le (hle a)) hU hs
    rw [hev] at h
    rw [← h]
    congr 1
    funext s'
    exact (hev (Xt s')).symm
  have h00 : ∀ (a : ℕ), ∀ s ∈ Icc tIn τ,
      ∀ ij : Analysis.Idx M, (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 0 →
      iteratedDerivWithin a Xt (Icc tIn τ) s ij = 0 := by
    intro a s hs ij hij
    have h1 : iteratedDerivWithin a Xt (Icc tIn τ) s ij =
        iteratedDerivWithin a (fun s' ↦ Xt s' ij) (Icc tIn τ) s :=
      (timeRows_Xt_aux_clm (ContinuousLinearMap.proj ij) ((hXC s hs).of_le (hle a)) hU hs).symm
    have h2 : Set.EqOn (fun s' ↦ Xt s' ij) (fun _ ↦ (0 : ℝ)) (Icc tIn τ) := by
      intro s' hs'
      change Xt s' ij = 0
      rw [← timeRows_X_node_aux_eval0 (Xt s') ij hij]
      exact hX0 s' hs'
    rw [h1, iteratedDerivWithin_congr h2 hs, iteratedDerivWithin_const]; simp
  have hjets : ∀ a ≤ j + 1, ∀ s ∈ Icc tIn τ, ∀ ij : Analysis.Idx M,
      |iteratedDerivWithin a Xt (Icc tIn τ) s ij| ≤
        (rowG c a * (L + K.P ^ 2) ^ a * MX) * Real.sqrt K.P ^
          (2 * ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1)) :=
    fun a ha s hs ij ↦ (hrows a ha s hs ij).trans (le_of_eq (by rw [hsP2]; ring))
  have hrowG : ∀ a, ((M : ℝ) + 1) ^ (2 * M + 6) * (rowG c a * (L + K.P ^ 2) ^ a * MX) ≤
      rowG (c * ((M₀ : ℝ) + 1) ^ (2 * M₀ + 6)) a * (L + K.P ^ 2) ^ a * MX := by
    intro a
    rw [← hMM] at hC1 ⊢
    have h1 : ((M : ℝ) + 1) ^ (2 * M + 6) * rowG c a ≤
        rowG (c * ((M : ℝ) + 1) ^ (2 * M + 6)) a := by
      unfold rowG
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hC1 (by positivity)) (by positivity)
    calc ((M : ℝ) + 1) ^ (2 * M + 6) * (rowG c a * (L + K.P ^ 2) ^ a * MX)
        = (((M : ℝ) + 1) ^ (2 * M + 6) * rowG c a) * (L + K.P ^ 2) ^ a * MX := by ring
      _ ≤ rowG (c * ((M : ℝ) + 1) ^ (2 * M + 6)) a * (L + K.P ^ 2) ^ a * MX := by gcongr
  refine ⟨⟨contDiffOn_uncurry_poly_eval hXC, fun a ha k s hs ↦ ?_⟩, fun a ha s hs ↦
      ⟨fun y ↦ hid a y s hs, ?_, fun y hy ↦ ?_⟩⟩
  · refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw y hy ↦ ?_
    have hfun :
        (fun y ↦ iteratedDerivWithin a (fun s' ↦ Analysis.Poly.eval (Xt s') y) (Icc tIn τ) s) =
        Analysis.Poly.eval (iteratedDerivWithin a Xt (Icc tIn τ) s) := funext fun y ↦ hid a y s hs
    rw [hfun]
    have hy' : ‖y‖ ≤ 2 * p.gammaStar * p.ell := (mem_ball_zero_iff.1 hy).le
    have hpoly := timeRows_X_node_aux_poly (iteratedDerivWithin a Xt (Icc tIn τ) s) (hA0 a) hsP1 hLℓ
      (hjets a ha s hs) (h00 a s hs) w y hy'
    refine hpoly.trans ?_
    have hB : (if w.length = 0 then ‖y‖ else Real.sqrt K.P ^ (2 * (w.length - 1))) ≤
        K.P ^ (k - 1) := by
      split_ifs with h
      · exact (hy'.trans hρ1).trans (one_le_pow₀ hP1)
      · rw [hsP2]; exact pow_le_pow_right₀ hP1 (by omega)
    calc ((M : ℝ) + 1) ^ (2 * M + 6) * (rowG c a * (L + K.P ^ 2) ^ a * MX) *
          (if w.length = 0 then ‖y‖ else Real.sqrt K.P ^ (2 * (w.length - 1)))
        ≤ (rowG (c * ((M₀ : ℝ) + 1) ^ (2 * M₀ + 6)) a * (L + K.P ^ 2) ^ a * MX) * K.P ^ (k - 1) :=
          mul_le_mul (hrowG a) hB (by split_ifs <;> positivity) (hA0' a)
      _ = rowG (c * ((M₀ : ℝ) + 1) ^ (2 * M₀ + 6)) a * (L + K.P ^ 2) ^ a * K.P ^
          (k - 1) * MX := by ring
  · rw [hid a 0 s hs]
    obtain ⟨ij0, hij0⟩ : ∃ ij : Analysis.Idx M, (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 0 :=
      ⟨⟨((0 : Fin (M + 1)), (0 : Fin (M + 1))), by simp⟩, by rfl⟩
    rw [timeRows_X_node_aux_eval0 _ ij0 hij0]
    exact h00 a s hs ij0 hij0
  · rw [hid a y s hs]
    have hy' : ‖y‖ ≤ 2 * p.gammaStar * p.ell := (mem_ball_zero_iff.1 hy).le
    have hpoly := timeRows_X_node_aux_poly (iteratedDerivWithin a Xt (Icc tIn τ) s) (hA0 a) hsP1 hLℓ
      (hjets a ha s hs) (h00 a s hs) [] y hy'
    simp only [iteratedPartialDeriv_word, List.length_nil, ite_true] at hpoly
    refine hpoly.trans ?_
    exact mul_le_mul_of_nonneg_right (hrowG a) (norm_nonneg _)

/-- Time rows of the phase near the node. Above a threshold, the phase `R.X` has `CoefTimeRows` of
order `j + 1` on the ball of radius `2γ* ℓ` with rows `rowG c a (L + K.P²) ^ a K.P ^ (k - 1) MX`,
its time derivatives are the polynomials of the time derivatives of `R.Xt`, and they vanish at the
origin. -/
theorem timeRows_X_node (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) →
      CoefTimeRows (Icc B.tIn B.τ) (Metric.ball (0 : R2) (2 * p.gammaStar * p.ell)) R.X (j + 1)
        (fun a k _ ↦ rowG c a * (L + K.P ^ 2) ^ a * K.P ^ (k - 1) * MX) ∧
      ∀ a ≤ j + 1, ∀ s ∈ Icc B.tIn B.τ,
        (∀ y : R2, iteratedDerivWithin a (fun s' ↦ R.X s' y) (Icc B.tIn B.τ) s =
            Analysis.Poly.eval (iteratedDerivWithin a R.Xt (Icc B.tIn B.τ) s) y) ∧
        iteratedDerivWithin a (fun s' ↦ R.X s' 0) (Icc B.tIn B.τ) s = 0 ∧
        ∀ y ∈ Metric.ball (0 : R2) (2 * p.gammaStar * p.ell),
          |iteratedDerivWithin a (fun s' ↦ R.X s' y) (Icc B.tIn B.τ) s| ≤
              rowG c a * (L + K.P ^ 2) ^ a * MX * ‖y‖ := by
  obtain ⟨c, hc1, Nthr, hT⟩ := timeRows_Xt_split β Cg
  obtain ⟨c', _, Nthr', hT'⟩ := timeRows_Xt β Cg
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  have hC1 : (1 : ℝ) ≤ ((M₀ : ℝ) + 1) ^ (2 * M₀ + 6) :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M₀])
  obtain ⟨Nabs, hNabs⟩ : ∃ Nabs : ℝ, ∀ N : ℝ, Nabs ≤ N → 0 < β → 2 * Real.log N ^ (2 * Cg) ≤
      N ^ (2 * β) := by
    by_cases hβ : 0 < β
    · obtain ⟨N₀, hN₀⟩ := polylog_absorb 2 (2 * Cg) (2 * β) (by linarith)
      exact ⟨N₀, fun N hN _ ↦ hN₀ N hN⟩
    · exact ⟨0, fun N _ h ↦ absurd h hβ⟩
  refine ⟨c * ((M₀ : ℝ) + 1) ^ (2 * M₀ + 6), one_le_mul_of_one_le_of_one_le hc1 hC1,
      max (max Nthr Nthr') Nabs, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA j L hBT MX hMX
  have hpN1 : Nthr ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hpN2 : Nthr' ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hpN3 : Nabs ≤ p.N := (le_max_right _ _).trans hpN
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hrows := hT p hpβ hpN1 R K Nprev hG hS hA j L hBT MX hMX
  have hXC : ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) :=
    (hT' p hpβ hpN2 R K Nprev hG hS hA j L hBT MX hMX).1
  have habs : 2 * Real.log p.N ^ (2 * Cg) ≤ p.N ^ (2 * p.β) := by
    rw [hpβ]; exact hNabs p.N hpN3 (hpβ ▸ p.β_pos)
  have hX0 : ∀ s ∈ Icc B.tIn B.τ, R.X s 0 = 0 := fun s hs ↦ by
    have h := (hS.phaseHX s hs).odd 0
    rw [neg_zero] at h
    linarith
  exact timeRows_X_node_of_rows hMp hS.wf.tIn_lt R.Xt hXC hX0 p hG habs hc1 j
      (K.P_one.trans hBT.P_le) hMX hrows

/-- The adjoint is a continuous linear map on `R2 →L[ℝ] R2`. -/
private theorem timeRows_props_aux_adj :
    ∃ 𝓛 : (R2 →L[ℝ] R2) →L[ℝ] (R2 →L[ℝ] R2), ∀ D : R2 →L[ℝ] R2, 𝓛 D =
      ContinuousLinearMap.adjoint D := by
  let Li : Fin 2 → ((R2 →L[ℝ] R2) →L[ℝ] (R2 →L[ℝ] R2)) := fun i ↦
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ R2 R2).flip (e i)).comp
      ((innerSL ℝ (E := R2)).comp (ContinuousLinearMap.apply ℝ R2 (e i)))
  have hLi : ∀ i (D : R2 →L[ℝ] R2), Li i D = (innerSL ℝ (D (e i))).smulRight (e i) := fun i D ↦ rfl
  refine ⟨∑ i, Li i, fun D ↦ ?_⟩
  rw [sum_apply]
  apply ContinuousLinearMap.ext; intro ξ
  rw [sum_apply]
  simp only [hLi, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hc : ∀ i : Fin 2, (ContinuousLinearMap.adjoint D ξ) i = inner ℝ (D (e i)) ξ := by
    intro i
    have h1 := EuclideanSpace.inner_single_left (𝕜 := ℝ) i (1 : ℝ) (ContinuousLinearMap.adjoint D ξ)
    simp only [map_one, one_mul] at h1
    rw [← h1, ContinuousLinearMap.adjoint_inner_right]
    rfl
  ext j
  fin_cases j <;> simp [Fin.sum_univ_two, hc, e]

/-- `n! 9 ^ n ≤ rowG 9 n`. -/
theorem timeRows_props_aux_fact (n : ℕ) : (n.factorial : ℝ) * 9 ^ n ≤ rowG 9 n := by
  unfold rowG
  have h : ∀ n : ℕ, n.factorial * 9 ^ n ≤ 9 ^ ((n + 2) ^ 2) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : (n + 1) * 9 ≤ 9 ^ (2 * n + 5) := by
        calc (n + 1) * 9 ≤ 9 ^ (n + 1) * 9 := by
              gcongr
              calc n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right
                  (by norm_num) (by omega))
                _ ≤ 9 ^ (n + 1) := Nat.pow_le_pow_left (by norm_num) _
          _ = 9 ^ (n + 2) := by ring
          _ ≤ 9 ^ (2 * n + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (n + 1).factorial * 9 ^ (n + 1) = ((n + 1) * 9) * (n.factorial * 9 ^ n) := by
            rw [Nat.factorial_succ]; ring
        _ ≤ 9 ^ (2 * n + 5) * 9 ^ ((n + 2) ^ 2) := Nat.mul_le_mul h1 ih
        _ = 9 ^ ((n + 1 + 2) ^ 2) := by rw [← pow_add]; congr 1; ring
  exact_mod_cast h n

/-- The quarter turn `perp` is a continuous linear map. -/
theorem timeRows_props_aux_perpL : ∃ P : R2 →L[ℝ] R2, ∀ v : R2, P v = perp v := by
  refine ⟨(innerSL ℝ (e 0 : R2)).smulRight (e 1) -
      (innerSL ℝ (e 1 : R2)).smulRight (e 0), fun v ↦ ?_⟩
  ext i
  fin_cases i <;> simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, perp, e,
      EuclideanSpace.inner_single_left]

/-- Time rows of a propagator in its first argument: `t ↦ Φ(t, s)` is smooth with
`‖∂ₜ^i Φ(t, s)‖ ≤ odeBound α ‖Φ(t, s)‖ i`. -/
theorem timeRows_props_aux_col {a b : ℝ} (hab : a < b) (G : ℝ → R2 →L[ℝ] R2)
    (hG : ContDiffOn ℝ ∞ G (Icc a b))
    (Φ : ℝ → ℝ → R2 →L[ℝ] R2) (hΦ : IsLinPropagator G (Icc a b) Φ) (m : ℕ) (α : ℕ → ℝ)
    (hα0 : ∀ i, 0 ≤ α i)
    (hα : ∀ i ≤ m, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i G (Icc a b) t‖ ≤ α i) (s : ℝ)
    (hs : s ∈ Icc a b) :
    ContDiffOn ℝ ∞ (fun t ↦ Φ t s) (Icc a b) ∧
      ∀ i ≤ m + 1, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i (fun t ↦ Φ t s) (Icc a b) t‖ ≤
        odeBound α ‖Φ t s‖ i := by
  have hU := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  set A : ℝ → (R2 →L[ℝ] R2) →L[ℝ] (R2 →L[ℝ] R2) :=
    fun t ↦ ContinuousLinearMap.compL ℝ R2 R2 R2 (G t)
  have hAY : ∀ t (Y : R2 →L[ℝ] R2), A t Y = (G t).comp Y := fun t Y ↦ rfl
  have hAYfun : ∀ Y : R2 →L[ℝ] R2, (fun t ↦ A t Y) = fun t ↦ (G t).comp Y :=
    fun Y ↦ funext fun t ↦ hAY t Y
  have hA : ContDiffOn ℝ ∞ A (Icc a b) := by fun_prop
  have hy : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t ↦ Φ t s) (A t (Φ t s)) (Icc a b) t := by
    intro t ht
    rw [hAY]
    exact hΦ.eqn s hs t ht
  have hαA : ∀ i ≤ m, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i A (Icc a b) t‖ ≤ α i := by
    intro i hi t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (hα0 i) fun Y ↦ ?_
    have h1 : iteratedDerivWithin i A (Icc a b) t Y =
        iteratedDerivWithin i (fun t ↦ A t Y) (Icc a b) t := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
      exact (iteratedFDerivWithin_clm_apply_const_apply hU (hA.of_le (hle i)) le_rfl ht).symm
    have h2 : iteratedDerivWithin i (fun t ↦ A t Y) (Icc a b) t =
        (iteratedDerivWithin i G (Icc a b) t).comp Y := by
      rw [hAYfun, iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedDerivWithin_eq_iteratedFDerivWithin,
        show (fun t ↦ (G t).comp Y) = (ContinuousLinearMap.precomp R2 Y) ∘ G from rfl,
        ContinuousLinearMap.iteratedFDerivWithin_comp_left _ ((hG t ht).of_le (hle i)) hU ht le_rfl]
      rfl
    rw [h1, h2]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hα i hi t ht) (norm_nonneg _))
  exact ode_timeRows hab (fun t ↦ Φ t s) A hA hy m α hα0 hαA

/-- Time rows of a propagator in its second argument: `t ↦ Φ(s, t)` is smooth with
`‖∂ₜ^i Φ(s, t)‖ ≤ odeBound α ‖Φ(s, t)‖ i`. -/
theorem timeRows_props_aux_row {a b : ℝ} (hab : a < b) (G : ℝ → R2 →L[ℝ] R2)
    (hG : ContDiffOn ℝ ∞ G (Icc a b))
    (Φ : ℝ → ℝ → R2 →L[ℝ] R2) (hΦ : IsLinPropagator G (Icc a b) Φ) (m : ℕ) (α : ℕ → ℝ)
    (hα0 : ∀ i, 0 ≤ α i)
    (hα : ∀ i ≤ m, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i G (Icc a b) t‖ ≤ α i) (s : ℝ)
    (hs : s ∈ Icc a b) :
    ContDiffOn ℝ ∞ (fun t ↦ Φ s t) (Icc a b) ∧
      ∀ i ≤ m + 1, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i (fun t ↦ Φ s t) (Icc a b) t‖ ≤
        odeBound α ‖Φ s t‖ i := by
  have hU := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  set A : ℝ → (R2 →L[ℝ] R2) →L[ℝ] (R2 →L[ℝ] R2) := fun t ↦ -(ContinuousLinearMap.precomp R2 (G t))
  have hAY : ∀ t (Y : R2 →L[ℝ] R2), A t Y = -(Y.comp (G t)) := fun t Y ↦ rfl
  have hAYfun : ∀ Y : R2 →L[ℝ] R2, (fun t ↦ A t Y) = fun t ↦ -(Y.comp (G t)) :=
    fun Y ↦ funext fun t ↦ hAY t Y
  have hA : ContDiffOn ℝ ∞ A (Icc a b) := by
    refine contDiffOn_clm_apply.2 fun Y ↦ ?_
    rw [hAYfun]
    exact (contDiffOn_const.clm_comp hG).neg
  have hy : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t ↦ Φ s t) (A t (Φ s t)) (Icc a b) t := by
    intro t ht
    rw [hAY]
    exact linPropagator_deriv_snd G a b hG.continuousOn Φ hΦ s hs t ht
  have hαA : ∀ i ≤ m, ∀ t ∈ Icc a b, ‖iteratedDerivWithin i A (Icc a b) t‖ ≤ α i := by
    intro i hi t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (hα0 i) fun Y ↦ ?_
    have h1 : iteratedDerivWithin i A (Icc a b) t Y =
        iteratedDerivWithin i (fun t ↦ A t Y) (Icc a b) t := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
      exact (iteratedFDerivWithin_clm_apply_const_apply hU (hA.of_le (hle i)) le_rfl ht).symm
    have h2 : iteratedDerivWithin i (fun t ↦ A t Y) (Icc a b) t =
        -(Y.comp (iteratedDerivWithin i G (Icc a b) t)) := by
      rw [hAYfun, iteratedDerivWithin_fun_neg, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedDerivWithin_eq_iteratedFDerivWithin,
        show (fun t ↦ Y.comp (G t)) = (ContinuousLinearMap.compL ℝ R2 R2 R2 Y) ∘ G from rfl,
        ContinuousLinearMap.iteratedFDerivWithin_comp_left _ ((hG t ht).of_le (hle i)) hU ht le_rfl]
      rfl
    rw [h1, h2, norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (hα i hi t ht) (norm_nonneg _)))
  exact ode_timeRows hab (fun t ↦ Φ s t) A hA hy m α hα0 hαA

/-- Time rows of the flow and amplitude propagators of a layer: under the time data of the
background and rate bounds `bbar L ^ a` on the amplitude generator, `Φ(t, s)`, `Φ(s, t)` and
`R̂(t, s)` are smooth in `t` with `‖∂ₜ^j' Φ‖ ≤ rowG 9 j' L ^ j' ‖Φ‖` and a similar bound for
`R̂`. -/
theorem timeRows_props_aux_main (p : LayerParams) {κ : ℝ} {B : Background}
    (R : RecipeKin κ p.M B) (K : S4Const)
    (Nprev Cg : ℝ) (hG : GaugeHyp κ p B K Nprev Cg) (hS : S4Hyp R p K) (j : ℕ) (L : ℝ)
    (hBT : BgTimeData κ p B K j L)
    (bbar : ℝ) (hB : ∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a) :
    ∀ s ∈ Icc B.tIn B.τ,
      (ContDiffOn ℝ ∞ (fun t ↦ R.Phi t s) (Icc B.tIn B.τ) ∧ ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin j' (fun t ↦ R.Phi t s) (Icc B.tIn B.τ) t‖ ≤
          rowG 9 j' * L ^ j' * ‖R.Phi t s‖) ∧
      (ContDiffOn ℝ ∞ (fun t ↦ R.Phi s t) (Icc B.tIn B.τ) ∧ ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin j' (fun t ↦ R.Phi s t) (Icc B.tIn B.τ) t‖ ≤
          rowG 9 j' * L ^ j' * ‖R.Phi s t‖) ∧
      (ContDiffOn ℝ ∞ (fun t ↦ R.Rhat t s) (Icc B.tIn B.τ) ∧ ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin j' (fun t ↦ R.Rhat t s) (Icc B.tIn B.τ) t‖ ≤
          rowG 9 j' * (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t s‖) := by
  obtain ⟨𝓛, h𝓛⟩ := timeRows_props_aux_adj
  obtain ⟨Pp, hPp⟩ := timeRows_props_aux_perpL
  intro s hs
  have hτ := hS.wf.tIn_lt
  have hU := uniqueDiffOn_Icc hτ
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hL0 : 0 < L := by linarith
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hτ.le⟩
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) B.tIn htIn
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hM : 1 ≤ p.M := by
    change 1 ≤ Nat.ceil (1 / p.β ^ 2)
    exact Nat.one_le_iff_ne_zero.2
        (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by have := p.β_pos; positivity)))
  have hshape : ∀ (j' : ℕ) (X ρ : ℝ), 0 ≤ X → 0 ≤ ρ →
      X * (j'.factorial : ℝ) * (3 * (1 + 1) * ρ) ^ j' ≤ rowG 9 j' * ρ ^ j' * X := by
    intro j' X ρ hX hρ
    have hf : (j'.factorial : ℝ) * 6 ^ j' ≤ rowG 9 j' :=
      le_trans (by gcongr; norm_num) (timeRows_props_aux_fact j')
    calc X * (j'.factorial : ℝ) * (3 * (1 + 1) * ρ) ^ j' =
          ((j'.factorial : ℝ) * 6 ^ j') * ρ ^ j' * X := by
          ring
      _ ≤ rowG 9 j' * ρ ^ j' * X := by gcongr
  have hαD : ∀ a ≤ j, ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ B.D s) (Icc B.tIn B.τ) t‖ ≤ L ^ (a + 1) :=
    fun a ha t ht ↦ hBT.dtD a ha t ht
  have hcol := timeRows_props_aux_col hτ (fun s ↦ B.D s) hBT.smoothD R.Phi R.flow j
      (fun a ↦ L ^ (a + 1))
    (fun a ↦ by positivity) hαD s hs
  have hrow := timeRows_props_aux_row hτ (fun s ↦ B.D s) hBT.smoothD R.Phi R.flow j
      (fun a ↦ L ^ (a + 1))
    (fun a ↦ by positivity) hαD s hs
  have hgeoΦ : ∀ (X : ℝ), 0 ≤ X → ∀ i, odeBound (fun a ↦ L ^ (a + 1)) X i ≤
      X * (i.factorial : ℝ) * (3 * (1 + 1) * L) ^ i :=
    fun X hX ↦ odeBound_geometric (fun a ↦ L ^ (a + 1)) X 1 L hX zero_le_one hL1
      (fun a ↦ ⟨by positivity, le_of_eq (one_mul _).symm⟩)
  have hξode : ∀ t ∈ Icc B.tIn B.τ, HasDerivWithinAt (fun t ↦ R.xiN t) ((-(𝓛 (B.D t))) (R.xiN t))
      (Icc B.tIn B.τ) t := by
    intro t ht
    have h := hasDerivWithinAt_xiN B hS.wf p.M hM R.Xt R.phase t ht
    have hval : -(ContinuousLinearMap.adjoint (B.D t) (xiN R.Xt t)) = (-(𝓛 (B.D t))) (R.xiN t) := by
      simp only [neg_apply, h𝓛]; rfl
    rw [← hval]; exact h
  have hξC : ContDiffOn ℝ ∞ (fun t ↦ R.xiN t) (Icc B.tIn B.τ) :=
    ode_timeRows_aux_contDiffOn hτ (fun t ↦ R.xiN t) (fun t ↦ -(𝓛 (B.D t)))
      (𝓛.contDiff.comp_contDiffOn hBT.smoothD).neg hξode
  have hξne : ∀ t ∈ Icc B.tIn B.τ, R.xiN t ≠ 0 := fun t ht ↦
    norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hS.stretch t ht).1)
  have haC : ContDiffOn ℝ ∞ (fun t ↦ aCoef B R.Xt t) (Icc B.tIn B.τ) := by
    have hp : ContDiffOn ℝ ∞ (fun t ↦ perp (xiN R.Xt t)) (Icc B.tIn B.τ) := by
      have : (fun t ↦ perp (xiN R.Xt t)) = fun t ↦ Pp (xiN R.Xt t) := funext fun t ↦ (hPp _).symm
      rw [this]; exact Pp.contDiff.comp_contDiffOn hξC
    have h1 : ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (perp (xiN R.Xt t)) (B.G t)) (Icc B.tIn B.τ) :=
      hp.inner ℝ hBT.smoothG
    have h2 : ContDiffOn ℝ ∞ (fun t ↦ ‖xiN R.Xt t‖ ^ 2 * B.Aflat) (Icc B.tIn B.τ) :=
      (hξC.norm_sq ℝ).mul contDiffOn_const
    unfold aCoef
    exact h1.neg.div h2 fun t ht ↦
        mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 (hξne t ht))) (by linarith [hG.Aflat.1])
  have hbC : ContDiffOn ℝ ∞ (fun t ↦ bCoef R.Xt t) (Icc B.tIn B.τ) := by
    unfold bCoef
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp_contDiffOn hξC
  set gen : ℝ → (R2 →L[ℝ] R2) := fun t ↦ ampGen (aCoef B R.Xt t) (bCoef R.Xt t) with hgen
  have hgenC : ContDiffOn ℝ ∞ gen (Icc B.tIn B.τ) := by
    rw [hgen]; unfold ampGen
    exact (contDiffOn_const.smulRight (haC.smul contDiffOn_const)).add
      (contDiffOn_const.smulRight (hbC.smul contDiffOn_const))
  have hAgC : ContDiffOn ℝ ∞ (fun t ↦ B.sigma κ • gen t) (Icc B.tIn B.τ) :=
    hgenC.const_smul (B.sigma κ)
  have hαAg : ∀ a ≤ j, ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun t ↦ B.sigma κ • gen t) (Icc B.tIn B.τ) t‖ ≤
        B.sigma κ * bbar * L ^ a := by
    intro a ha t ht
    rw [iteratedDerivWithin_fun_const_smul ht hU (B.sigma κ) ((hgenC t ht).of_le (hle a)),
        norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB a ha t ht) hσ
  have hR := timeRows_props_aux_col hτ (fun t ↦ B.sigma κ • gen t) hAgC R.Rhat R.prop j
    (fun a ↦ B.sigma κ * bbar * L ^ a) (fun a ↦ by positivity) hαAg s hs
  have hgeoR : ∀ (X : ℝ), 0 ≤ X → ∀ i, odeBound (fun a ↦ B.sigma κ * bbar * L ^ a) X i ≤
      X * (i.factorial : ℝ) * (3 * (B.sigma κ * bbar / L + 1) * L) ^ i :=
    fun X hX ↦ odeBound_geometric (fun a ↦ B.sigma κ * bbar * L ^ a) X (B.sigma κ * bbar / L) L hX
      (by positivity) hL1
      (fun a ↦ ⟨by positivity, le_of_eq (by rw [pow_succ]; field_simp)⟩)
  refine ⟨⟨hcol.1, fun j' hj' t ht ↦ ?_⟩, ⟨hrow.1, fun j' hj' t ht ↦ ?_⟩,
      ⟨hR.1, fun j' hj' t ht ↦ ?_⟩⟩
  · exact ((hcol.2 j' hj' t ht).trans (hgeoΦ _ (norm_nonneg _) j')).trans
        (hshape j' _ L (norm_nonneg _) hL0.le)
  · exact ((hrow.2 j' hj' t ht).trans (hgeoΦ _ (norm_nonneg _) j')).trans
        (hshape j' _ L (norm_nonneg _) hL0.le)
  · refine ((hR.2 j' hj' t ht).trans (hgeoR _ (norm_nonneg _) j')).trans ?_
    have hrate : 3 * (B.sigma κ * bbar / L + 1) * L = 3 * (L + bbar * B.sigma κ) := by
      field_simp; ring
    rw [hrate, mul_pow]
    have hf : (j'.factorial : ℝ) * 3 ^ j' ≤ rowG 9 j' :=
      le_trans (by gcongr; norm_num) (timeRows_props_aux_fact j')
    calc ‖R.Rhat t s‖ * (j'.factorial : ℝ) * (3 ^ j' * (L + bbar * B.sigma κ) ^ j')
        = ((j'.factorial : ℝ) * 3 ^ j') * (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t s‖ := by ring
      _ ≤ rowG 9 j' * (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t s‖ := by gcongr

/-- The adjoint on `R2 →L[ℝ] R2` as a continuous linear map of norm at most 2. -/
theorem timeRows_xi_aux_adj :
    ∃ 𝓛 : (R2 →L[ℝ] R2) →L[ℝ] (R2 →L[ℝ] R2),
      (∀ D : R2 →L[ℝ] R2, 𝓛 D = ContinuousLinearMap.adjoint D) ∧ ‖𝓛‖ ≤ 2 := by
  let Li : Fin 2 → ((R2 →L[ℝ] R2) →L[ℝ] (R2 →L[ℝ] R2)) := fun i ↦
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ R2 R2).flip (e i)).comp
      ((innerSL ℝ (E := R2)).comp (ContinuousLinearMap.apply ℝ R2 (e i)))
  have hLi : ∀ i (D : R2 →L[ℝ] R2), Li i D = (innerSL ℝ (D (e i))).smulRight (e i) := fun i D ↦ rfl
  refine ⟨∑ i, Li i, fun D ↦ ?_, ?_⟩
  · rw [sum_apply]
    apply ContinuousLinearMap.ext; intro ξ
    rw [sum_apply]
    simp only [hLi, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    have hc : ∀ i : Fin 2, (ContinuousLinearMap.adjoint D ξ) i = inner ℝ (D (e i)) ξ := by
      intro i
      have h1 := EuclideanSpace.inner_single_left (𝕜 := ℝ) i (1 : ℝ)
          (ContinuousLinearMap.adjoint D ξ)
      simp only [map_one, one_mul] at h1
      rw [← h1, ContinuousLinearMap.adjoint_inner_right]
      rfl
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two, hc, e]
  · refine le_trans (norm_sum_le Finset.univ Li) ?_
    have h1 : ∀ i, ‖Li i‖ ≤ 1 := by
      intro i
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun D ↦ ?_
      rw [hLi, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, one_mul]
      have he : ‖(e i : R2)‖ = 1 := by simp [e]
      calc ‖D (e i)‖ * ‖(e i : R2)‖ ≤
            ‖D‖ * ‖(e i : R2)‖ * ‖(e i : R2)‖ := by gcongr; exact D.le_opNorm _
        _ = ‖D‖ := by rw [he]; ring
    calc ∑ i : Fin 2, ‖Li i‖ ≤ ∑ _i : Fin 2, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ h1 i
      _ = 2 := by simp

/-- `n! 9 ^ n 2 ≤ rowG 18 n`. -/
theorem timeRows_xi_aux_fact (n : ℕ) : (n.factorial : ℝ) * 9 ^ n * 2 ≤ rowG 18 n := by
  unfold rowG
  have h : ∀ n : ℕ, n.factorial * 9 ^ n * 2 ≤ 18 ^ ((n + 2) ^ 2) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : (n + 1) * 9 ≤ 18 ^ (2 * n + 5) := by
        calc (n + 1) * 9 ≤ 18 ^ (n + 1) * 18 := by
              gcongr
              · calc n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right
                    (by norm_num) (by omega))
                  _ ≤ 18 ^ (n + 1) := Nat.pow_le_pow_left (by norm_num) _
              · norm_num
          _ = 18 ^ (n + 2) := by ring
          _ ≤ 18 ^ (2 * n + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (n + 1).factorial * 9 ^ (n + 1) * 2 = ((n + 1) * 9) * (n.factorial * 9 ^ n * 2) := by
            rw [Nat.factorial_succ]; ring
        _ ≤ 18 ^ (2 * n + 5) * 18 ^ ((n + 2) ^ 2) := Nat.mul_le_mul h1 ih
        _ = 18 ^ ((n + 1 + 2) ^ 2) := by rw [← pow_add]; congr 1; ring
  exact_mod_cast h n

/-- The linear coefficient vector of a polynomial has norm at most twice that of the polynomial. -/
theorem timeRows_xi_aux_linVec {M : ℕ} (G : Analysis.Poly M) :
    ‖Analysis.Poly.linVec G‖ ≤ 2 * ‖G‖ := by
  have hc : ∀ i j : ℕ, |G.coeff i j| ≤ ‖G‖ := by
    intro i j
    unfold Analysis.Poly.coeff
    split_ifs with h
    · exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm G _)
    · simp
  have h0 : |Analysis.Poly.linVec G 0| ≤ ‖G‖ := by simpa [Analysis.Poly.linVec] using hc 1 0
  have h1 : |Analysis.Poly.linVec G 1| ≤ ‖G‖ := by simpa [Analysis.Poly.linVec] using hc 0 1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  calc Real.sqrt (|Analysis.Poly.linVec G 0| ^ 2 + |Analysis.Poly.linVec G 1| ^ 2)
      ≤ Real.sqrt ((|Analysis.Poly.linVec G 0| + |Analysis.Poly.linVec G 1|) ^ 2) :=
        Real.sqrt_le_sqrt
          (by nlinarith [abs_nonneg (Analysis.Poly.linVec G 0),
               abs_nonneg (Analysis.Poly.linVec G 1)])
    _ = |Analysis.Poly.linVec G 0| + |Analysis.Poly.linVec G 1| := Real.sqrt_sq (by positivity)
    _ ≤ 2 * ‖G‖ := by linarith

/-- Time rows of the wave vector. Above a threshold, `t ↦ N ξ_N(t)` has `FunTimeRows` of order
`j + 1` with rows `rowG c j' L ^ j' N MX`. -/
theorem timeRows_xi (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) →
      FunTimeRows (Icc B.tIn B.τ) (fun t ↦ R.xi p.N t) (j + 1) (fun j' ↦
        rowG c j' * L ^ j' * (p.N * MX)) := by
  obtain ⟨𝓛, h𝓛, h𝓛n⟩ := timeRows_xi_aux_adj
  refine ⟨18, by norm_num, 0, ?_⟩
  intro p _ _ κ B R K Nprev _ hS _ j L hBT MX hMX
  have hU := uniqueDiffOn_Icc hS.wf.tIn_lt
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hM : 1 ≤ p.M := by
    change 1 ≤ Nat.ceil (1 / p.β ^ 2)
    exact Nat.one_le_iff_ne_zero.2
        (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by have := p.β_pos; positivity)))
  set A : ℝ → (R2 →L[ℝ] R2) := fun s ↦ -(𝓛 (B.D s)) with hAdef
  have hξode : ∀ s ∈ Icc B.tIn B.τ,
      HasDerivWithinAt (fun s ↦ R.xiN s) (A s (R.xiN s)) (Icc B.tIn B.τ) s := by
    intro s hs
    have h := hasDerivWithinAt_xiN B hS.wf p.M hM R.Xt R.phase s hs
    have hval : -(ContinuousLinearMap.adjoint (B.D s) (xiN R.Xt s)) = A s (R.xiN s) := by
      rw [hAdef]; simp only [neg_apply, h𝓛]; rfl
    rw [← hval]; exact h
  have hAC : ContDiffOn ℝ ∞ A (Icc B.tIn B.τ) := (𝓛.contDiff.comp_contDiffOn hBT.smoothD).neg
  have hαA : ∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ, ‖iteratedDerivWithin a A (Icc B.tIn B.τ) s‖ ≤
      2 * L ^ (a + 1) := by
    intro a ha s hs
    have h1 : iteratedDerivWithin a A (Icc B.tIn B.τ) s =
        -(𝓛 (iteratedDerivWithin a (fun s ↦ B.D s) (Icc B.tIn B.τ) s)) := by
      rw [hAdef, show (fun s ↦ -(𝓛 (B.D s))) = -(fun s ↦ 𝓛 (B.D s)) from rfl,
          iteratedDerivWithin_neg]
      congr 1
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
        show (fun s ↦ 𝓛 (B.D s)) = 𝓛 ∘ (fun s ↦ B.D s) from rfl,
        ContinuousLinearMap.iteratedFDerivWithin_comp_left 𝓛
          ((hBT.smoothD s hs).of_le (hle a)) hU hs le_rfl]
      rfl
    rw [h1, norm_neg]
    refine (𝓛.le_opNorm _).trans ?_
    exact mul_le_mul h𝓛n (hBT.dtD a ha s hs) (norm_nonneg _) (by norm_num)
  obtain ⟨hξC, hξrows⟩ := ode_timeRows hS.wf.tIn_lt (fun s ↦ R.xiN s) A hAC hξode j
      (fun a ↦ 2 * L ^ (a + 1))
    (fun a ↦ by positivity) hαA
  have hNpos : 0 < p.N := Real.exp_pos _
  have hxi_fun : (fun s ↦ R.xi p.N s) = fun s ↦ p.N • R.xiN s := rfl
  refine ⟨?_, ?_⟩
  · rw [hxi_fun]; exact hξC.const_smul p.N
  intro j' hj' t ht
  have hξgeo := odeBound_geometric (fun a ↦ 2 * L ^ (a + 1)) ‖R.xiN t‖ 2 L (norm_nonneg _)
      (by norm_num) hL1
    (fun a ↦ ⟨by positivity, le_of_eq rfl⟩) j'
  have hξ1 : ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc B.tIn B.τ) t‖ ≤
      ‖R.xiN t‖ * (j'.factorial : ℝ) * (9 * L) ^ j' := by
    refine ((hξrows j' hj' t ht).trans hξgeo).trans (le_of_eq ?_)
    norm_num
  have hξX : ‖R.xiN t‖ ≤ 2 * MX := (timeRows_xi_aux_linVec (R.Xt t)).trans (by linarith [hMX t ht])
  have hfact := timeRows_xi_aux_fact j'
  rw [hxi_fun, iteratedDerivWithin_fun_const_smul ht hU p.N ((hξC t ht).of_le (hle j')), norm_smul,
    Real.norm_eq_abs, abs_of_pos hNpos]
  have hMX0 : 0 ≤ MX := (norm_nonneg _).trans (hMX t ht)
  calc p.N * ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc B.tIn B.τ) t‖
      ≤ p.N * ((2 * MX) * (j'.factorial : ℝ) * (9 * L) ^ j') := by
        refine mul_le_mul_of_nonneg_left (hξ1.trans ?_) hNpos.le
        gcongr
    _ = ((j'.factorial : ℝ) * 9 ^ j' * 2) * L ^ j' * (p.N * MX) := by rw [mul_pow]; ring
    _ ≤ rowG 18 j' * L ^ j' * (p.N * MX) := by gcongr

/-- `FunTimeRows` is monotone in the order and in the rows. -/
theorem timeRows_ampGen_aux_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {f : ℝ → E}
    {jm jm' : ℕ} {c c' : ℕ → ℝ} (hf : FunTimeRows J f jm c) (hj : jm' ≤ jm)
    (h : ∀ n ≤ jm', c n ≤ c' n) :
    FunTimeRows J f jm' c' := by
  exact ⟨hf.1, fun n hn t ht ↦ (hf.2 n (hn.trans hj) t ht).trans (h n hn)⟩

/-- `FunTimeRows` with geometric rows `K Λ ^ i` through a continuous linear map of norm at most
`ν`. -/
theorem timeRows_ampGen_aux_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ} (hab : a < b) (Lm : E →L[ℝ] F) (f : ℝ → E) (jm : ℕ)
    (K Λ ν : ℝ) (hK : 0 ≤ K)
    (hΛ : 0 ≤ Λ) (hν : ‖Lm‖ ≤ ν) (hf : FunTimeRows (Icc a b) f jm (fun i ↦ K * Λ ^ i)) :
    FunTimeRows (Icc a b) (fun t ↦ Lm (f t)) jm (fun n ↦ ν * K * Λ ^ n) := by
  have h := funTimeRows_clm hab Lm f jm _ hf
  refine timeRows_ampGen_aux_mono h le_rfl fun n _ ↦ ?_
  show ‖Lm‖ * (K * Λ ^ n) ≤ ν * K * Λ ^ n
  have : ‖Lm‖ * (K * Λ ^ n) ≤ ν * (K * Λ ^ n) := mul_le_mul_of_nonneg_right hν (by positivity)
  linarith [mul_assoc ν K (Λ ^ n)]

/-- `FunTimeRows` with geometric rows through a continuous bilinear map of norm at most `ν`: rows
`ν 2 ^ jm K K' Λ ^ n`. -/
theorem timeRows_ampGen_aux_bil {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {a b : ℝ} (hab : a < b)
    (B : E →L[ℝ] F →L[ℝ] G)
    (f : ℝ → E) (g : ℝ → F) (jm : ℕ) (K K' Λ ν : ℝ) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (hΛ : 0 ≤ Λ) (hν : ‖B‖ ≤ ν)
    (hf : FunTimeRows (Icc a b) f jm (fun i ↦ K * Λ ^ i))
    (hg : FunTimeRows (Icc a b) g jm (fun i ↦ K' * Λ ^ i)) :
    FunTimeRows (Icc a b) (fun t ↦ B (f t) (g t)) jm (fun n ↦ ν * 2 ^ jm * K * K' * Λ ^ n) := by
  have h := funTimeRows_bilinear hab B f g jm _ _ (fun n ↦ by positivity) hf hg
  refine timeRows_ampGen_aux_mono h le_rfl fun n hn ↦ ?_
  show ‖B‖ * (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K * Λ ^ i) * (K' * Λ ^ (n - i))) ≤
    ν * 2 ^ jm * K * K' * Λ ^ n
  have hs : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K * Λ ^ i) * (K' * Λ ^ (n - i)) =
      2 ^ n * (K * K' * Λ ^ n) := by
    have he : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (K * Λ ^ i) * (K' * Λ ^ (n - i)) =
        (n.choose i : ℝ) * (K * K' * Λ ^ n) := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have : Λ ^ n = Λ ^ i * Λ ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      rw [this]; ring
    rw [Finset.sum_congr rfl he, ← Finset.sum_mul]
    have h2 : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [h2]
  rw [hs]
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn
  have hν0 : 0 ≤ ν := le_trans (norm_nonneg B) hν
  calc ‖B‖ * (2 ^ n * (K * K' * Λ ^ n)) ≤ ν * (2 ^ jm * (K * K' * Λ ^ n)) := by gcongr
    _ = ν * 2 ^ jm * K * K' * Λ ^ n := by ring

/-- `rowG c` is monotone in `n` for `c ≥ 1`. -/
theorem timeRows_ampGen_aux_rowG_le {c : ℝ} (hc : 1 ≤ c) {i n : ℕ} (h : i ≤ n) :
    rowG c i ≤ rowG c n := by
  unfold rowG
  exact pow_le_pow_right₀ hc (Nat.pow_le_pow_left (by omega) 2)

/-- `2 ^ (m + 1) rowG 2 m ≤ rowG 2 (m + 1)`. -/
private theorem timeRows_ampGen_aux_rowG_step (m : ℕ) : (2 : ℝ) ^ (m + 1) * rowG 2 m ≤
    rowG 2 (m + 1) := by
  unfold rowG
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

/-- `FunTimeRows` of a reciprocal: if `f ≥ δ > 0` has rows `F Λ ^ i`, then `1/f` has rows
`δ⁻¹ (F/δ) ^ jm rowG 2 jm Λ ^ n`. -/
theorem timeRows_ampGen_aux_inv {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (jm : ℕ) (F Λ δ : ℝ)
    (hδ : 0 < δ) (hΛ : 0 ≤ Λ)
    (hfδ : ∀ t ∈ Icc a b, δ ≤ f t) (hf : FunTimeRows (Icc a b) f jm (fun i ↦ F * Λ ^ i)) :
    FunTimeRows (Icc a b) (fun t ↦ (f t)⁻¹) jm (fun n ↦
      δ⁻¹ * (F / δ) ^ jm * rowG 2 jm * Λ ^ n) := by
  have hU := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hfpos : ∀ t ∈ Icc a b, 0 < f t := fun t ht ↦ hδ.trans_le (hfδ t ht)
  have hF : δ ≤ F := by
    have h0 := hf.2 0 (Nat.zero_le _) a ha
    simp only [iteratedDerivWithin_zero, pow_zero, mul_one, Real.norm_eq_abs] at h0
    exact (hfδ a ha).trans ((le_abs_self _).trans h0)
  have hr1 : 1 ≤ F / δ := by rw [le_div_iff₀ hδ, one_mul]; exact hF
  have hq : ContDiffOn ℝ ∞ (fun t ↦ (f t)⁻¹) (Icc a b) := hf.1.inv fun t ht ↦ (hfpos t ht).ne'
  refine ⟨hq, ?_⟩
  have key : ∀ n, n ≤ jm → ∀ t ∈ Icc a b,
      ‖iteratedDerivWithin n (fun t ↦ (f t)⁻¹) (Icc a b) t‖ ≤
        δ⁻¹ * (F / δ) ^ n * rowG 2 n * Λ ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn t ht
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [iteratedDerivWithin_zero, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hfpos t ht)),
            pow_zero, pow_zero,
          mul_one, mul_one]
        have h1 : (f t)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (hfδ t ht)
        have h2 : (1 : ℝ) ≤ rowG 2 0 := by unfold rowG; norm_num
        have h3 : 0 ≤ δ⁻¹ := inv_nonneg.2 hδ.le
        nlinarith
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        set q : ℝ → ℝ := fun t ↦ (f t)⁻¹
        have hprod : iteratedDerivWithin (m + 1) (q * f) (Icc a b) t = 0 := by
          have heq : Set.EqOn (q * f) (fun _ ↦ (1 : ℝ)) (Icc a b) := fun s hs ↦ by
            change (f s)⁻¹ * f s = 1
            exact inv_mul_cancel₀ (hfpos s hs).ne'
          rw [iteratedDerivWithin_congr heq ht, iteratedDerivWithin_const]
          simp
        have hL := iteratedDerivWithin_mul ht hU ((hq t ht).of_le (hle (m + 1)))
            ((hf.1 t ht).of_le (hle (m + 1)))
        rw [hprod, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
            iteratedDerivWithin_zero, Nat.cast_one,
          one_mul] at hL
        have htop : iteratedDerivWithin (m + 1) q (Icc a b) t * f t =
            -∑ i ∈ Finset.range (m + 1),
              ((m + 1).choose i : ℝ) * iteratedDerivWithin i q (Icc a b) t *
              iteratedDerivWithin (m + 1 - i) f (Icc a b) t := by linarith
        have hnorm : ‖iteratedDerivWithin (m + 1) q (Icc a b) t‖ * f t ≤
            ∑ i ∈ Finset.range (m + 1),
              ((m + 1).choose i : ℝ) * ‖iteratedDerivWithin i q (Icc a b) t‖ *
              ‖iteratedDerivWithin (m + 1 - i) f (Icc a b) t‖ := by
          have h1 : ‖iteratedDerivWithin (m + 1) q (Icc a b) t‖ * f t =
              ‖iteratedDerivWithin (m + 1) q (Icc a b) t * f t‖ := by
            rw [norm_mul, Real.norm_eq_abs (f t), abs_of_pos (hfpos t ht)]
          rw [h1, htop, norm_neg]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_mul, norm_mul, Real.norm_eq_abs ((((m + 1).choose i : ℕ) : ℝ)), Nat.abs_cast]
        have hterm : ∀ i ∈ Finset.range (m + 1),
            ((m + 1).choose i : ℝ) * ‖iteratedDerivWithin i q (Icc a b) t‖ *
            ‖iteratedDerivWithin (m + 1 - i) f (Icc a b) t‖ ≤
            ((m + 1).choose i : ℝ) * ((F / δ) ^ (m + 1) * rowG 2 m * Λ ^ (m + 1)) := by
          intro i hi
          have him : i < m + 1 := Finset.mem_range.1 hi
          have hqi := ih i him (by omega) t ht
          have hfi := hf.2 (m + 1 - i) (by omega) t ht
          have h0f : 0 ≤ ‖iteratedDerivWithin (m + 1 - i) f (Icc a b) t‖ := norm_nonneg _
          have hc0 : 0 ≤ ((m + 1).choose i : ℝ) := Nat.cast_nonneg _
          have hprod' : ‖iteratedDerivWithin i q (Icc a b) t‖ * ‖iteratedDerivWithin (m + 1 - i)
              f (Icc a b) t‖ ≤
              (δ⁻¹ * (F / δ) ^ i * rowG 2 i * Λ ^ i) * (F * Λ ^ (m + 1 - i)) :=
            mul_le_mul hqi hfi h0f (by unfold rowG; positivity)
          have hre : (δ⁻¹ * (F / δ) ^ i * rowG 2 i * Λ ^ i) * (F * Λ ^ (m + 1 - i)) =
              (F / δ) ^ (i + 1) * rowG 2 i * Λ ^ (m + 1) := by
            have : Λ ^ (m + 1) = Λ ^ i * Λ ^ (m + 1 - i) := by rw [← pow_add]; congr 1; omega
            rw [this, pow_succ, div_eq_mul_inv F δ]; ring
          have hmono : (F / δ) ^ (i + 1) * rowG 2 i * Λ ^ (m + 1) ≤
              (F / δ) ^ (m + 1) * rowG 2 m * Λ ^ (m + 1) := by
            have h1 : (F / δ) ^ (i + 1) ≤ (F / δ) ^ (m + 1) := pow_le_pow_right₀ hr1 (by omega)
            have h2 : rowG 2 i ≤ rowG 2 m := timeRows_ampGen_aux_rowG_le (by norm_num) (by omega)
            have h3 : 0 ≤ rowG 2 i := by unfold rowG; positivity
            gcongr
          calc ((m + 1).choose i : ℝ) * ‖iteratedDerivWithin i q (Icc a b) t‖ * ‖iteratedDerivWithin
                (m + 1 - i) f (Icc a b) t‖
              = ((m + 1).choose i : ℝ) * (‖iteratedDerivWithin i q (Icc a b) t‖ *
                  ‖iteratedDerivWithin (m + 1 - i) f (Icc a b) t‖) := by ring
            _ ≤ ((m + 1).choose i : ℝ) * ((F / δ) ^ (m + 1) * rowG 2 m * Λ ^ (m + 1)) :=
                mul_le_mul_of_nonneg_left (hprod'.trans (hre.le.trans hmono)) hc0
        have hsumC : (∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℝ)) ≤ 2 ^ (m + 1) := by
          have h1 : (∑ i ∈ Finset.range (m + 1), ((m + 1).choose i : ℝ)) ≤
              ∑ i ∈ Finset.range (m + 1 + 1), ((m + 1).choose i : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ ↦
              Nat.cast_nonneg _
          have h2 : (∑ i ∈ Finset.range (m + 1 + 1), ((m + 1).choose i : ℝ)) = 2 ^ (m + 1) := by
            exact_mod_cast Nat.sum_range_choose (m + 1)
          linarith
        have hX0 : 0 ≤ (F / δ) ^ (m + 1) * rowG 2 m * Λ ^ (m + 1) := by unfold rowG; positivity
        have hS : ‖iteratedDerivWithin (m + 1) q (Icc a b) t‖ * f t ≤
            2 ^ (m + 1) * ((F / δ) ^ (m + 1) * rowG 2 m * Λ ^ (m + 1)) := by
          refine hnorm.trans ((Finset.sum_le_sum hterm).trans ?_)
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hsumC hX0
        have hS' : ‖iteratedDerivWithin (m + 1) q (Icc a b) t‖ * f t ≤
            (F / δ) ^ (m + 1) * rowG 2 (m + 1) * Λ ^ (m + 1) := by
          refine hS.trans ?_
          have := timeRows_ampGen_aux_rowG_step m
          have h0 : 0 ≤ (F / δ) ^ (m + 1) * Λ ^ (m + 1) := by positivity
          nlinarith
        rw [show δ⁻¹ * (F / δ) ^ (m + 1) * rowG 2 (m + 1) * Λ ^ (m + 1) =
          ((F / δ) ^ (m + 1) * rowG 2 (m + 1) * Λ ^ (m + 1)) / δ by rw [div_eq_inv_mul]; ring]
        rw [le_div_iff₀ hδ]
        have hY0 : 0 ≤ ‖iteratedDerivWithin (m + 1) q (Icc a b) t‖ := norm_nonneg _
        calc ‖iteratedDerivWithin (m + 1) q (Icc a b) t‖ * δ ≤
              ‖iteratedDerivWithin (m + 1) q (Icc a b) t‖ * f t :=
              mul_le_mul_of_nonneg_left (hfδ t ht) hY0
          _ ≤ _ := hS'
  intro n hn t ht
  refine (key n hn t ht).trans ?_
  change δ⁻¹ * (F / δ) ^ n * rowG 2 n * Λ ^ n ≤ δ⁻¹ * (F / δ) ^ jm * rowG 2 jm * Λ ^ n
  have h1 : (F / δ) ^ n ≤ (F / δ) ^ jm := pow_le_pow_right₀ hr1 hn
  have h2 : rowG 2 n ≤ rowG 2 jm := timeRows_ampGen_aux_rowG_le (by norm_num) hn
  have h4 : 0 ≤ rowG 2 n := by unfold rowG; positivity
  gcongr

/-- Time rows of the amplitude generator built from those of the wave vector and the background
gradient, through the continuous linear and bilinear maps that define `aCoef` and `bCoef`. -/
theorem timeRows_ampGen_aux_build {M : ℕ} (Bg : Background) (Xt : ℝ → Analysis.Poly M) {lo hi : ℝ}
    (hlh : lo < hi)
    (Pp : R2 →L[ℝ] R2) (hPp : ∀ v : R2, Pp v = perp v) (ν : ℝ)
    (hνi : ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ ≤ ν) (hνm : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ ν)
    (hνp : ‖(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : R2 →L[ℝ] ℝ)‖ ≤ ν) (hνP : ‖Pp‖ ≤ ν)
    (hν1 : ‖ContinuousLinearMap.toSpanSingleton ℝ (ampGen 1 0)‖ ≤ ν)
    (hν2 : ‖ContinuousLinearMap.toSpanSingleton ℝ (ampGen 0 1)‖ ≤ ν) (hν : 1 ≤ ν)
    (jm : ℕ) (Fξ L : ℝ) (hF : 1 ≤ Fξ) (hL : 1 ≤ L) (hA : 1 ≤ Bg.Aflat)
    (hXi : FunTimeRows (Icc lo hi) (fun t ↦ xiN Xt t) jm (fun i ↦ Fξ * L ^ i))
    (hG : FunTimeRows (Icc lo hi) (fun t ↦ Bg.G t) jm (fun i ↦ L * L ^ i))
    (hfloor : ∀ t ∈ Icc lo hi, (1 / 2 : ℝ) ≤ ‖xiN Xt t‖ ^ 2) :
    FunTimeRows (Icc lo hi) (fun s ↦ ampGen (aCoef Bg Xt s) (bCoef Xt s)) jm
      (fun n ↦ 4 * ν ^ 4 * 4 ^ jm * Fξ * rowG 2 jm *
        (2 ^ (jm + 1) * Bg.Aflat * ν * Fξ ^ 2) ^ jm * L * L ^ n) := by
  have hF0 : 0 ≤ Fξ := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hν0 : 0 ≤ ν := by linarith
  have hA0 : 0 ≤ Bg.Aflat := by linarith
  have hP := timeRows_ampGen_aux_clm hlh Pp (fun t ↦ xiN Xt t) jm Fξ L ν hF0 hL0 hνP hXi
  have hnum := timeRows_ampGen_aux_bil hlh (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (fun t ↦ Pp (xiN Xt t))
    (fun t ↦ Bg.G t) jm (ν * Fξ) L L ν (by positivity) hL0 hL0 hνi hP hG
  have hip := timeRows_ampGen_aux_bil hlh (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (fun t ↦ xiN Xt t)
      (fun t ↦ xiN Xt t)
    jm Fξ Fξ L ν hF0 hF0 hL0 hνi hXi hXi
  have hden0 := (funTimeRows_add_smul hlh _ _ jm _ _ hip hip Bg.Aflat).2
  have hden : FunTimeRows (Icc lo hi) (fun t ↦
      Bg.Aflat • ((innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (xiN Xt t)) (xiN Xt t)) jm
      (fun i ↦ Bg.Aflat * ν * 2 ^ jm * Fξ ^ 2 * L ^ i) := by
    refine timeRows_ampGen_aux_mono hden0 le_rfl fun n _ ↦ le_of_eq ?_
    show |Bg.Aflat| * (ν * 2 ^ jm * Fξ * Fξ * L ^ n) = Bg.Aflat * ν * 2 ^ jm * Fξ ^ 2 * L ^ n
    rw [abs_of_nonneg hA0]; ring
  have hdenδ : ∀ t ∈ Icc lo hi, (1 / 2 : ℝ) ≤
      Bg.Aflat • ((innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (xiN Xt t)) (xiN Xt t) := by
    intro t ht
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
    have h := hfloor t ht
    nlinarith [sq_nonneg ‖xiN Xt t‖]
  have hq := timeRows_ampGen_aux_inv hlh _ jm (Bg.Aflat * ν * 2 ^ jm * Fξ ^ 2) L (1 / 2)
      (by norm_num) hL0 hdenδ hden
  have hFq0 : 0 ≤ (1 / 2 : ℝ)⁻¹ * (Bg.Aflat * ν * 2 ^ jm * Fξ ^ 2 / (1 / 2)) ^ jm * rowG 2 jm := by
    unfold rowG; positivity
  have hnq := timeRows_ampGen_aux_bil hlh (ContinuousLinearMap.mul ℝ ℝ) _ _ jm
      (ν * 2 ^ jm * (ν * Fξ) * L)
    ((1 / 2 : ℝ)⁻¹ * (Bg.Aflat * ν * 2 ^ jm * Fξ ^ 2 / (1 / 2)) ^ jm * rowG 2 jm) L ν
    (by positivity) hFq0 hL0 hνm hnum hq
  have ha0 := (funTimeRows_add_smul hlh _ _ jm _ _ hnq hnq (-1 : ℝ)).2
  have ha : FunTimeRows (Icc lo hi) (fun t ↦ (-1 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ
      ((innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (Pp (xiN Xt t)) (Bg.G t))
      ((Bg.Aflat • ((innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (xiN Xt t)) (xiN Xt t))⁻¹))) jm
      (fun i ↦ ν * 2 ^ jm * (ν * 2 ^ jm * (ν * Fξ) * L) *
        ((1 / 2 : ℝ)⁻¹ * (Bg.Aflat * ν * 2 ^ jm * Fξ ^ 2 / (1 / 2)) ^ jm * rowG 2 jm) * L ^ i) := by
    refine timeRows_ampGen_aux_mono ha0 le_rfl fun n _ ↦ le_of_eq ?_
    show |(-1 : ℝ)| * _ = _
    rw [abs_neg, abs_one, one_mul]
  have hLa :=
    timeRows_ampGen_aux_clm hlh (ContinuousLinearMap.toSpanSingleton ℝ (ampGen 1 0)) _ jm _ L ν
    (by positivity) hL0 hν1 ha
  have hb := timeRows_ampGen_aux_clm hlh (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : R2 →L[ℝ] ℝ)
    (fun t ↦ xiN Xt t) jm Fξ L ν hF0 hL0 hνp hXi
  have hLb :=
    timeRows_ampGen_aux_clm hlh (ContinuousLinearMap.toSpanSingleton ℝ (ampGen 0 1)) _ jm _ L ν
    (by positivity) hL0 hν2 hb
  have hsum := (funTimeRows_add_smul hlh _ _ jm _ _ hLa hLb 0).1
  have heq : (fun s ↦ ampGen (aCoef Bg Xt s) (bCoef Xt s)) = fun t ↦
      ContinuousLinearMap.toSpanSingleton ℝ (ampGen 1 0) ((-1 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ
        ((innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (Pp (xiN Xt t)) (Bg.G t))
        ((Bg.Aflat • ((innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (xiN Xt t)) (xiN Xt t))⁻¹))) +
      ContinuousLinearMap.toSpanSingleton ℝ (ampGen 0 1)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : R2 →L[ℝ] ℝ) (xiN Xt t)) := by
    funext s
    rw [ampGen_eq_smul_add_smul, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    congr 1
    congr 1
    simp only [aCoef, ContinuousLinearMap.mul_apply', innerSL_apply_apply, hPp,
        real_inner_self_eq_norm_sq, smul_eq_mul]
    rw [div_eq_mul_inv]; ring
  rw [heq]
  refine timeRows_ampGen_aux_mono hsum le_rfl fun n _ ↦ ?_
  show ν * (ν * 2 ^ jm * (ν * 2 ^ jm * (ν * Fξ) * L) *
      ((1 / 2 : ℝ)⁻¹ * (Bg.Aflat * ν * 2 ^ jm * Fξ ^ 2 / (1 / 2)) ^ jm * rowG 2 jm)) * L ^ n +
        ν * (ν * Fξ) * L ^ n ≤
    4 * ν ^ 4 * 4 ^ jm * Fξ * rowG 2 jm * (2 ^ (jm + 1) * Bg.Aflat * ν * Fξ ^ 2) ^ jm * L * L ^ n
  have hP1 : 1 ≤ (2 ^ (jm + 1) * Bg.Aflat * ν * Fξ ^ 2) ^ jm := by
    refine one_le_pow₀ ?_
    have h2 : (1 : ℝ) ≤ 2 ^ (jm + 1) := one_le_pow₀ (by norm_num)
    nlinarith [one_le_pow₀ (n := 2) hF, mul_le_mul h2 hA zero_le_one (by positivity),
      mul_le_mul (mul_le_mul h2 hA zero_le_one (by positivity)) hν zero_le_one (by positivity)]
  have hR1 : (1 : ℝ) ≤ rowG 2 jm := one_le_pow₀ (by norm_num)
  have h41 : (1 : ℝ) ≤ 4 ^ jm := one_le_pow₀ (by norm_num)
  have hid : ν * (ν * 2 ^ jm * (ν * 2 ^ jm * (ν * Fξ) * L) *
      ((1 / 2 : ℝ)⁻¹ * (Bg.Aflat * ν * 2 ^ jm * Fξ ^ 2 / (1 / 2)) ^ jm * rowG 2 jm)) * L ^ n =
      2 * ν ^ 4 * 4 ^ jm * Fξ * rowG 2 jm * (2 ^ (jm + 1) * Bg.Aflat * ν * Fξ ^ 2) ^ jm *
        L * L ^ n := by
    have e1 : (Bg.Aflat * ν * 2 ^ jm * Fξ ^ 2 / (1 / 2)) =
        2 ^ (jm + 1) * Bg.Aflat * ν * Fξ ^ 2 := by
      ring
    have e2 : (4 : ℝ) ^ jm = 2 ^ jm * 2 ^ jm := by rw [← mul_pow]; norm_num
    rw [e1, e2]; ring
  rw [hid]
  have hbZ : ν * (ν * Fξ) * L ^ n ≤
      ν ^ 4 * 4 ^ jm * Fξ * rowG 2 jm * (2 ^ (jm + 1) * Bg.Aflat * ν * Fξ ^ 2) ^ jm *
        L * L ^ n := by
    have hν2 : ν * ν ≤ ν ^ 4 := by nlinarith [mul_le_mul hν hν zero_le_one hν0]
    calc ν * (ν * Fξ) * L ^ n = (ν * ν) * 1 * Fξ * 1 * 1 * 1 * L ^ n := by ring
      _ ≤ ν ^ 4 * 4 ^ jm * Fξ * rowG 2 jm * (2 ^ (jm + 1) * Bg.Aflat * ν * Fξ ^ 2) ^ jm *
          L * L ^ n := by
          gcongr
  have hM0 : 0 ≤ ν ^ 4 * 4 ^ jm * Fξ * rowG 2 jm * (2 ^ (jm + 1) * Bg.Aflat * ν * Fξ ^ 2) ^
      jm * L * L ^ n :=
    le_trans (by positivity) hbZ
  have e4 : 4 * ν ^ 4 * 4 ^ jm * Fξ * rowG 2 jm * (2 ^ (jm + 1) * Bg.Aflat * ν * Fξ ^ 2) ^
      jm * L * L ^ n =
      (2 * ν ^ 4 * 4 ^ jm * Fξ * rowG 2 jm * (2 ^ (jm + 1) * Bg.Aflat * ν * Fξ ^ 2) ^
        jm * L * L ^ n +
        ν ^ 4 * 4 ^ jm * Fξ * rowG 2 jm * (2 ^ (jm + 1) * Bg.Aflat * ν * Fξ ^ 2) ^ jm * L * L ^ n) +
      ν ^ 4 * 4 ^ jm * Fξ * rowG 2 jm * (2 ^ (jm + 1) * Bg.Aflat * ν * Fξ ^ 2) ^ jm * L *
        L ^ n := by ring
  rw [e4]
  exact le_add_of_le_of_nonneg (add_le_add le_rfl hbZ) hM0

/-- Time rows of the amplitude generator. Above a threshold, under the stage hypotheses and the
time data of the background of order `j` with rate `L`, the generator `ampGen (aCoef) (bCoef)` is
smooth on the stage and its `a`-th time derivative is at most `Cb a (log N) ^ (Cb a) L ^ (a + 1)`
for `a ≤ j`, with `Cb ≥ 1` increasing. -/
theorem timeRows_ampGen (β Cg : ℝ) :
    ∃ Cb : ℕ → ℝ, (∀ n, 1 ≤ Cb n) ∧ (∀ n n', n ≤ n' → Cb n ≤ Cb n') ∧
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L →
      ContDiffOn ℝ ∞ (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) ∧
      ∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          Cb a * Real.log p.N ^ Cb a * L ^ (a + 1) := by
  obtain ⟨cξ, hcξ1, Nξ, hξ⟩ := timeRows_xi β Cg
  obtain ⟨Pp, hPp⟩ := timeRows_props_aux_perpL
  obtain ⟨ν, hν1, hνi, hνm, hνp, hνP, hνa, hνb⟩ : ∃ ν : ℝ, 1 ≤ ν ∧
      ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ ≤ ν ∧
      ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ ν ∧
      ‖(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : R2 →L[ℝ] ℝ)‖ ≤ ν ∧ ‖Pp‖ ≤ ν ∧
      ‖ContinuousLinearMap.toSpanSingleton ℝ (ampGen 1 0)‖ ≤ ν ∧
      ‖ContinuousLinearMap.toSpanSingleton ℝ (ampGen 0 1)‖ ≤ ν := by
    refine ⟨1 + ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ + ‖ContinuousLinearMap.mul ℝ ℝ‖ +
      ‖(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : R2 →L[ℝ] ℝ)‖ + ‖Pp‖ +
      ‖ContinuousLinearMap.toSpanSingleton ℝ (ampGen 1 0)‖ +
        ‖ContinuousLinearMap.toSpanSingleton ℝ (ampGen 0 1)‖,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [norm_nonneg (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ),
        norm_nonneg (ContinuousLinearMap.mul ℝ ℝ),
      norm_nonneg (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : R2 →L[ℝ] ℝ), norm_nonneg Pp,
      norm_nonneg (ContinuousLinearMap.toSpanSingleton ℝ (ampGen 1 0)),
      norm_nonneg (ContinuousLinearMap.toSpanSingleton ℝ (ampGen 0 1))]
  have hrg : ∀ (c : ℝ) (i : ℕ), 1 ≤ c → 0 ≤ rowG c i := fun c i hc ↦ by unfold rowG; positivity
  have hKn0 : ∀ a : ℕ, 0 ≤ 4 * ν ^ 4 * 4 ^ a * rowG cξ a * rowG 2 a *
      (2 ^ (a + 1) * ν * rowG cξ a ^ 2) ^ a :=
    fun a ↦ by have := hrg cξ a hcξ1; have := hrg 2 a (by norm_num); positivity
  have hsum0 : ∀ a : ℕ, ∀ i ∈ Finset.range (a + 1),
      0 ≤ 4 * ν ^ 4 * 4 ^ i * rowG cξ i * rowG 2 i * (2 ^ (i + 1) * ν * rowG cξ i ^ 2) ^ i +
        |Cg| * (5 * i + 2) :=
    fun a i _ ↦ add_nonneg (hKn0 i) (by positivity)
  refine ⟨fun a ↦ 1 + ∑ i ∈ Finset.range (a + 1),
      (4 * ν ^ 4 * 4 ^ i * rowG cξ i * rowG 2 i * (2 ^ (i + 1) * ν * rowG cξ i ^ 2) ^
        i + |Cg| * (5 * i + 2)),
    fun n ↦ ?_, fun n n' hnn' ↦ ?_, Nξ, ?_⟩
  · have := Finset.sum_nonneg (hsum0 n); linarith
  · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : n + 1 ≤ n' + 1))
      (fun i hi _ ↦ hsum0 n' i hi)
    linarith
  intro p hpβ hpN κ B R K Nprev hG hS hA j L hBT
  have hτ := hS.wf.tIn_lt
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hg1 : 1 ≤ p.gauge Cg := hG.Aflat.1.trans hG.Aflat.2
  have hlog : 1 ≤ Real.log p.N := by
    have h := Real.log_le_log (Real.exp_pos 1) hG.N_ge
    rwa [Real.log_exp] at h
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hMX := Xt_le_gauge p R K hS hG
  have hξrows := hξ p hpβ hpN R K Nprev hG hS hA j L hBT (p.gauge Cg ^ 2) hMX
  have hξN := (funTimeRows_add_smul hτ _ _ (j + 1) _ _ hξrows hξrows p.N⁻¹).2
  have heqξ : (fun t ↦ p.N⁻¹ • R.xi p.N t) = fun t ↦ xiN R.Xt t := by
    funext t
    change p.N⁻¹ • (p.N • R.xiN t) = xiN R.Xt t
    rw [smul_smul, inv_mul_cancel₀ hN0, one_smul]; rfl
  rw [heqξ] at hξN
  have hXi : ∀ a ≤ j + 1, FunTimeRows (Icc B.tIn B.τ) (fun t ↦ xiN R.Xt t) a
      (fun i ↦ rowG cξ a * p.gauge Cg ^ 2 * L ^ i) := by
    intro a ha
    refine timeRows_ampGen_aux_mono hξN ha fun n hn ↦ ?_
    show |p.N⁻¹| * (rowG cξ n * L ^ n * (p.N * p.gauge Cg ^ 2)) ≤ rowG cξ a * p.gauge Cg ^ 2 * L ^ n
    rw [abs_of_pos (inv_pos.2 hNpos)]
    have h1 := timeRows_ampGen_aux_rowG_le hcξ1 hn
    have h2 : 0 ≤ rowG cξ n := hrg cξ n hcξ1
    calc p.N⁻¹ * (rowG cξ n * L ^ n * (p.N * p.gauge Cg ^ 2)) =
          (p.N⁻¹ * p.N) * (rowG cξ n * p.gauge Cg ^ 2 * L ^ n) := by
          linarith
      _ = rowG cξ n * p.gauge Cg ^ 2 * L ^ n := by rw [inv_mul_cancel₀ hN0, one_mul]
      _ ≤ rowG cξ a * p.gauge Cg ^ 2 * L ^ n := by gcongr
  have hGr : ∀ a ≤ j, FunTimeRows (Icc B.tIn B.τ) (fun t ↦ B.G t) a (fun i ↦ L * L ^ i) :=
    fun a ha ↦
    ⟨hBT.smoothG, fun i hi t ht ↦ (hBT.dtG i (hi.trans ha) t ht).trans (le_of_eq (pow_succ' L i))⟩
  have hhalf : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hfloor : ∀ t ∈ Icc B.tIn B.τ, (1 / 2 : ℝ) ≤ ‖xiN R.Xt t‖ ^ 2 := by
    intro t ht
    have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖xiN R.Xt t‖ := (hS.stretch t ht).1
    rw [← hhalf]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) h1 2
  have hF1 : ∀ a : ℕ, 1 ≤ rowG cξ a * p.gauge Cg ^ 2 := fun a ↦
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hcξ1) (one_le_pow₀ hg1)
  refine ⟨(timeRows_ampGen_aux_build B R.Xt hτ Pp hPp ν hνi hνm hνp hνP hνa hνb hν1 0 _ L
      (hF1 0) hL1 hG.Aflat.1
    (hXi 0 (Nat.zero_le _)) (hGr 0 (Nat.zero_le _)) hfloor).1, fun a ha s hs ↦ ?_⟩
  have hb :=
    (timeRows_ampGen_aux_build B R.Xt hτ Pp hPp ν hνi hνm hνp hνP hνa hνb hν1 a _ L
        (hF1 a) hL1 hG.Aflat.1
    (hXi a (by omega)) (hGr a ha) hfloor).2 a le_rfl s hs
  refine hb.trans ?_
  change 4 * ν ^ 4 * 4 ^ a * (rowG cξ a * p.gauge Cg ^ 2) * rowG 2 a *
      (2 ^ (a + 1) * B.Aflat * ν * (rowG cξ a * p.gauge Cg ^ 2) ^ 2) ^ a * L * L ^ a ≤
    (1 + ∑ i ∈ Finset.range (a + 1),
      (4 * ν ^ 4 * 4 ^ i * rowG cξ i * rowG 2 i * (2 ^ (i + 1) * ν * rowG cξ i ^ 2) ^
        i + |Cg| * (5 * i + 2))) *
      Real.log p.N ^ (1 + ∑ i ∈ Finset.range (a + 1),
        (4 * ν ^ 4 * 4 ^ i * rowG cξ i * rowG 2 i * (2 ^ (i + 1) * ν * rowG cξ i ^ 2) ^
          i + |Cg| * (5 * i + 2))) *
      L ^ (a + 1)
  set Cb : ℝ := 1 + ∑ i ∈ Finset.range (a + 1),
      (4 * ν ^ 4 * 4 ^ i * rowG cξ i * rowG 2 i * (2 ^ (i + 1) * ν * rowG cξ i ^ 2) ^
        i + |Cg| * (5 * i + 2)) with hCb
  set Kn : ℝ := 4 * ν ^ 4 * 4 ^ a * rowG cξ a * rowG 2 a *
      (2 ^ (a + 1) * ν * rowG cξ a ^ 2) ^ a with hKn
  have hKnCb : Kn + |Cg| * (5 * a + 2) ≤ Cb := by
    have h := Finset.single_le_sum (f := fun i ↦ 4 * ν ^ 4 * 4 ^ i * rowG cξ i * rowG 2 i *
        (2 ^ (i + 1) * ν * rowG cξ i ^ 2) ^ i + |Cg| * (5 * i + 2)) (fun i hi ↦ hsum0 a i hi)
      (Finset.mem_range.2 (Nat.lt_succ_self a))
    rw [hCb, hKn]; linarith
  have hKn0' : 0 ≤ Kn := hKn0 a
  have hCg0 : 0 ≤ |Cg| * (5 * (a : ℝ) + 2) := by positivity
  have hr2 : 0 ≤ rowG 2 a := hrg 2 a (by norm_num)
  have hrc : 0 ≤ rowG cξ a := hrg cξ a hcξ1
  have h1 : 4 * ν ^ 4 * 4 ^ a * (rowG cξ a * p.gauge Cg ^ 2) * rowG 2 a *
      (2 ^ (a + 1) * B.Aflat * ν * (rowG cξ a * p.gauge Cg ^ 2) ^ 2) ^ a * L * L ^ a ≤
      Kn * p.gauge Cg ^ (5 * a + 2) * L ^ (a + 1) := by
    have hAg := hG.Aflat.2
    have hA0 : 0 ≤ B.Aflat := zero_le_one.trans hG.Aflat.1
    calc 4 * ν ^ 4 * 4 ^ a * (rowG cξ a * p.gauge Cg ^ 2) * rowG 2 a *
          (2 ^ (a + 1) * B.Aflat * ν * (rowG cξ a * p.gauge Cg ^ 2) ^ 2) ^ a * L * L ^ a
        ≤ 4 * ν ^ 4 * 4 ^ a * (rowG cξ a * p.gauge Cg ^ 2) * rowG 2 a *
          (2 ^ (a + 1) * p.gauge Cg * ν * (rowG cξ a * p.gauge Cg ^ 2) ^ 2) ^ a * L *
            L ^ a := by gcongr
      _ = Kn * p.gauge Cg ^ (5 * a + 2) * L ^ (a + 1) := by rw [hKn]; ring
  have h2 : p.gauge Cg ^ (5 * a + 2) ≤ Real.log p.N ^ Cb := by
    unfold LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    refine Real.rpow_le_rpow_of_exponent_le hlog ?_
    have h3 : Cg * ((5 * a + 2 : ℕ) : ℝ) ≤ |Cg| * (5 * a + 2) := by
      push_cast; exact mul_le_mul_of_nonneg_right (le_abs_self Cg) (by positivity)
    linarith
  have h3 : Kn ≤ Cb := by linarith
  have hCb0 : 0 ≤ Cb := by linarith
  calc _ ≤ Kn * p.gauge Cg ^ (5 * a + 2) * L ^ (a + 1) := h1
    _ ≤ Cb * Real.log p.N ^ Cb * L ^ (a + 1) := by
        have : 0 ≤ Real.log p.N ^ Cb := Real.rpow_nonneg hlog0 _
        gcongr

end Layer
end BoussinesqBlowup
