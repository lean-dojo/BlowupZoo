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
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Original.Layer.LayerSup
import BoussinesqBlowup.Original.Layer.Propagator
import BoussinesqBlowup.Original.Layer.Stage.StageProposition.Force

public import BoussinesqBlowup.Original.Layer.TimeRates.Pieces.Fields
import BoussinesqBlowup.Original.Layer.TimeRates.NodesB.PieceRows
import CAS.CEGA

/-!
# Time rows of the nonlocal shear and of the site gradient

Bounds the time derivatives of the nonlocal part of the shear decomposition
(`shearDecomp_nonlocal_rows`) and proves the crude and the sharp time rates of the site gradient
(`time_rates_site_crude`, `time_rates_site_grad`) with their thresholds `NthrCrude` and `NthrRates`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time rows of the remainder amplitude `N² |∇(l X)|² parA (K + 1)` of the expansion, which `rK`
puts in front of the oscillating factors. Its real and imaginary parts are jointly smooth, vanish
outside the ball of radius `ℓ'`, and have time rows
`C (γ + CX + Ξ₀) ^ e phaseConv G (μ Θ) n t (λ / (N l)) ^ (K + 1) λ ^ |w|` on the ball of radius
`2ℓ'` for `|w| + 2(K + 1) ≤ imax`. -/
private theorem shearDecomp_nonlocal_rows_aux_T (jm imax K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam →
      EnvSmooth (Icc a b) (fun s x ↦
        N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (K + 1) x).re) ∧
      EnvSmooth (Icc a b) (fun s x ↦
        N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (K + 1) x).im) ∧
      (∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
        N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (K + 1) x).re = 0 ∧
        N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (K + 1) x).im = 0) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length + 2 * (K + 1) ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (K + 1) x).re)
              (Icc a b) t) y| ≤
          C * (γ + CX + Ξ₀) ^ e * (phaseConv G (μ * Θ) n t * (lam / (N * l)) ^ (K + 1)) *
            lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (K + 1) x).im)
              (Icc a b) t) y| ≤
          C * (γ + CX + Ξ₀) ^ e * (phaseConv G (μ * Θ) n t * (lam / (N * l)) ^ (K + 1)) *
            lam ^ w.length := by
  obtain ⟨CC, hCC0, EE, hC⟩ := timeRows_parA_aux_ind jm imax (K + 1)
  set Cf : ℝ := 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * CC * (2 ^ (imax + 1) * 2 ^ jm * 4)
  refine ⟨Cf, by positivity, EE + 2, ?_⟩
  intro a b hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam
  have hX0 := PhaseRows0.of_phaseHyp hab.le hX
  have hgs := (timeRows_parA_aux_grows hab hg).1
  obtain ⟨huks, hvks, hsuppk⟩ := timeRows_parA_smooth hab X M γ CX ℓ' hX hXr.1 N hN l hl g hgs
    (fun s hs ↦ (timeRows_parA_aux_gslice hg s hs).2) (K + 1)
  have hγ := hX0.one_le_γ
  have hCX := hX0.CX_pos
  have hΞ := hXr.2.1
  exact PhaseRows0.gradSq_mul_kernel_rows hab X hX0 hXr hN hl hg hμlam _ huks hvks hsuppk hCC0
      (by linarith) (by nlinarith)
    (hC hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam)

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

set_option maxHeartbeats 400000 in
-- 221560 heartbeats: 17 `linarith`, 10 `positivity`; 156-line proof, 14-line statement
/-- The arithmetic of `shearDecomp_nonlocal_rows`. For `0 < β ≤ 1/80`, `2j' + 3 ≤ K`, `N ≥ e` and
the constants `γ`, `CX`, `P` at most the gauge `(log N) ^ Cg` (and `MX` at most its square), the
bound of `shearDecomp_nonlocal_rows_aux_BS` for a piece, with `ℓ' = γ N ^ (-2β)`, `λ = N ^ (2β)` and
the time rows of the phase and of the pieces, is at most `A (L + bs) ^ j' N ^ (-(4β + β/2))`. The
gain `(N ^ (2β) / (N l)) ^ (K + 1)` absorbs the other powers of `N` and the polylogarithmic
constants. -/
private theorem shearDecomp_nonlocal_rows_aux_arith (β Cg c : ℝ) (hc : 1 ≤ c) (K j' eB : ℕ)
    (CB CΩ : ℝ) (hCB : 0 ≤ CB) (hCΩ : 0 ≤ CΩ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N γ CX MX P L bs : ℝ) (l : ℕ), 0 < β → β ≤ 1 / 80 → 2 * j' + 3 ≤ K →
    Real.exp 1 ≤ N →
      1 ≤ γ → γ ≤ Real.log N ^ Cg → 0 < CX → CX ≤ Real.log N ^ Cg → 0 ≤ MX →
      MX ≤ (Real.log N ^ Cg) ^ 2 →
      1 ≤ P → P ≤ Real.log N ^ Cg → P ^ 2 ≤ L → 0 ≤ bs → 1 ≤ l →
      CB * (γ + CX + c * (1 + |MX|)) ^ eB *
        ((N * l * (γ * N ^ (-(2 * β)))) *
          (1 + N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) ^ j' *
          (((j' : ℝ) + 1) * l * CΩ * Real.log N ^ CΩ) *
          ((L + bs) * N ^ (2 * β) + P * (rowG c (j' - 1 + 1) * (L + P ^ 2))) ^ j' *
          (N ^ (2 * β) / (N * l)) ^ (K + 1)) ≤
      A * (L + bs) ^ j' * N ^ (-(4 * β + β / 2)) := by
  obtain ⟨C₁, hC₁1, hC₁⟩ :=
    shearDecomp_nonlocal_rows_aux_logpow (Cg * ((2 * eB + 1 + 4 * j' : ℕ) : ℝ)) 1 one_pos
  obtain ⟨C₂, hC₂1, hC₂⟩ := shearDecomp_nonlocal_rows_aux_logpow CΩ 1 one_pos
  set r : ℝ := rowG c (j' - 1 + 1) with hr
  have hr1 : 1 ≤ r := by rw [hr]; unfold rowG; exact one_le_pow₀ hc
  set A : ℝ := CB * (2 + 2 * c) ^ eB * (1 + 2 * c) ^ j' * (((j' : ℝ) + 1) * CΩ) * (3 * r) ^ j' *
      C₁ * C₂ with hA
  refine ⟨A, by positivity, ?_⟩
  intro N γ CX MX P L bs l hβ hβ' hK hN hγ1 hγg hCX0 hCXg hMX0 hMXg hP1 hPg hPL hbs hl
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  set g : ℝ := Real.log N ^ Cg with hg
  have hg1 : 1 ≤ g := hP1.trans hPg
  have hlog1 : 1 ≤ Real.log N := by rw [Real.le_log_iff_exp_le hN0]; exact hN
  have hlog0 : 0 ≤ Real.log N := by linarith
  set n2 : ℝ := N ^ (2 * β) with hn2
  set m : ℝ := N ^ (1 - 2 * β) with hm
  have hn2_1 : 1 ≤ n2 := Real.one_le_rpow hN1 (by linarith)
  have hm_1 : 1 ≤ m := Real.one_le_rpow hN1 (by linarith)
  have hL1 : 1 ≤ L := le_trans (by nlinarith) hPL
  have hNℓ : N * (γ * N ^ (-(2 * β))) = γ * m := by
    rw [hm, Real.rpow_sub hN0, Real.rpow_one, Real.rpow_neg hN0.le]; ring
  have hgg : g ≤ g ^ 2 := by nlinarith
  have hΞ : c * (1 + |MX|) ≤ 2 * c * g ^ 2 := by
    rw [abs_of_nonneg hMX0]
    have h1 : 1 + MX ≤ 2 * g ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ c)
    linarith
  have hG1 : γ + CX + c * (1 + |MX|) ≤ (2 + 2 * c) * g ^ 2 := by linarith
  have hG1e : (γ + CX + c * (1 + |MX|)) ^ eB ≤ (2 + 2 * c) ^ eB * (g ^ 2) ^ eB := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hG1 eB
  have h2 : N * l * (γ * N ^ (-(2 * β))) = l * (γ * m) := by grind
  have h2' : N * l * (γ * N ^ (-(2 * β))) ≤ l * (g * m) := by rw [h2]; gcongr
  have h3 : 1 + N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β))) ≤
      l * ((1 + 2 * c) * g ^ 3) * m := by
    have heq : N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β))) =
        l * (c * (1 + |MX|)) * (γ * m) := by
      grind
    rw [heq]
    have ha : l * (c * (1 + |MX|)) * (γ * m) ≤ l * (2 * c * g ^ 2) * (g * m) := by gcongr
    have hb : (1 : ℝ) ≤ l * g ^ 3 * m := by
      have : (1 : ℝ) ≤ g ^ 3 := one_le_pow₀ hg1
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ l * g ^ 3 * m := mul_le_mul (mul_le_mul hl1 this zero_le_one (by linarith)) hm_1
            zero_le_one (by positivity)
    have hsplit : (l : ℝ) * ((1 + 2 * c) * g ^ 3) * m =
        l * g ^ 3 * m + 2 * c * (l * g ^ 3 * m) := by ring
    rw [hsplit]; linarith
  have h3e : (1 + N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) ^ j' ≤
      (l : ℝ) ^ j' * ((1 + 2 * c) * g ^ 3) ^ j' * m ^ j' := by
    rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h3 j'
  have h5 : (L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2)) ≤ (L + bs) * ((3 * r) * g * n2) := by
    have hPL2 : P * (r * (L + P ^ 2)) ≤ g * (r * (2 * (L + bs))) := by
      have : L + P ^ 2 ≤ 2 * (L + bs) := by linarith
      gcongr
    have hn : (L + bs) * n2 ≤ (L + bs) * (r * g * n2) := by
      have : n2 ≤ r * g * n2 := by
        have := one_le_mul_of_one_le_of_one_le hr1 hg1; nlinarith
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have hn' : g * (r * (2 * (L + bs))) ≤ (L + bs) * (2 * r * g * n2) := by
      have : g * (r * (2 * (L + bs))) = (L + bs) * (2 * r * g) * 1 := by ring
      rw [this]
      have : (L + bs) * (2 * r * g * n2) = (L + bs) * (2 * r * g) * n2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hn2_1 (by positivity)
    calc (L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2)) =
          (L + bs) * n2 + P * (r * (L + P ^ 2)) := by rw [hn2]
      _ ≤ (L + bs) * (r * g * n2) + (L + bs) * (2 * r * g * n2) := add_le_add hn (hPL2.trans hn')
      _ = (L + bs) * ((3 * r) * g * n2) := by ring
  have h5e : ((L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2))) ^ j' ≤
      (L + bs) ^ j' * ((3 * r) ^ j' * g ^ j' * n2 ^ j') := by
    have h0 : 0 ≤ (L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2)) := by positivity
    calc _ ≤ ((L + bs) * ((3 * r) * g * n2)) ^ j' := pow_le_pow_left₀ h0 h5 j'
      _ = _ := by rw [mul_pow, mul_pow, mul_pow]
  set q : ℝ := N ^ (2 * β - 1) with hq
  have hlinv1 : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1
  have hlinv0 : 0 ≤ (l : ℝ)⁻¹ := by positivity
  have hlne : (l : ℝ) ≠ 0 := hl0.ne'
  have hratio : N ^ (2 * β) / (N * l) = q * (l : ℝ)⁻¹ := by
    rw [hq, Real.rpow_sub hN0, Real.rpow_one]; field_simp
  have hratio1 : N ^ (2 * β) / (N * l) ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc N ^ (2 * β) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N * 1 := by rw [Real.rpow_one, mul_one]
      _ ≤ N * l := mul_le_mul_of_nonneg_left hl1 hN0.le
  have hratio0 : 0 ≤ N ^ (2 * β) / (N * l) := by positivity
  have h6 : (N ^ (2 * β) / (N * l)) ^ (K + 1) ≤ q ^ (2 * j' + 4) * ((l : ℝ)⁻¹) ^ (j' + 2) := by
    calc (N ^ (2 * β) / (N * l)) ^ (K + 1) ≤ (N ^ (2 * β) / (N * l)) ^ (2 * j' + 4) :=
          pow_le_pow_of_le_one hratio0 hratio1 (by omega)
      _ = q ^ (2 * j' + 4) * ((l : ℝ)⁻¹) ^ (2 * j' + 4) := by rw [hratio, mul_pow]
      _ ≤ q ^ (2 * j' + 4) * ((l : ℝ)⁻¹) ^ (j' + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hlinv0 hlinv1 (by omega)) (by positivity)
  have hlcancel : (l : ℝ) ^ (j' + 2) * ((l : ℝ)⁻¹) ^ (j' + 2) = 1 := by cas
  have hNpow : m ^ (j' + 1) * n2 ^ j' * q ^ (2 * j' + 4) * N ^ (1 : ℝ) =
      N ^ ((1 - 2 * β) * ((j' : ℕ) + 1 : ℕ) + 2 * β * (j' : ℕ) +
        (2 * β - 1) * ((2 * j' + 4 : ℕ) : ℕ) + 1) := by
    rw [hm, hn2, hq, ← Real.rpow_natCast (N ^ (1 - 2 * β)), ← Real.rpow_mul hN0.le,
      ← Real.rpow_natCast (N ^ (2 * β)) j', ← Real.rpow_mul hN0.le,
      ← Real.rpow_natCast (N ^ (2 * β - 1)) (2 * j' + 4), ← Real.rpow_mul hN0.le,
      ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
  have hgE : (g ^ 2) ^ eB * g * (g ^ 3) ^ j' * g ^ j' ≤ C₁ * N ^ (1 : ℝ) := by
    have heq : (g ^ 2) ^ eB * g * (g ^ 3) ^ j' * g ^ j' = g ^ (2 * eB + 1 + 4 * j') := by ring
    rw [heq, hg, ← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    exact hC₁ N hN
  have hΩ : Real.log N ^ CΩ ≤ C₂ * N ^ (1 : ℝ) := hC₂ N hN
  have hexp : N ^ ((1 - 2 * β) * ((j' : ℕ) + 1 : ℕ) + 2 * β * (j' : ℕ) +
      (2 * β - 1) * ((2 * j' + 4 : ℕ) : ℕ) + 1) * N ^ (1 : ℝ) ≤
      N ^ (-(4 * β + β / 2)) := by
    rw [← Real.rpow_add hN0]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have hj0 : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
    have hjb : 0 ≤ (j' : ℝ) * (1 - 4 * β) := mul_nonneg hj0 (by linarith)
    push_cast
    linarith
  have step1 : CB * (γ + CX + c * (1 + |MX|)) ^ eB *
        ((N * l * (γ * N ^ (-(2 * β)))) *
          (1 + N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) ^ j' *
          (((j' : ℝ) + 1) * l * CΩ * Real.log N ^ CΩ) *
          ((L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2))) ^ j' *
            (N ^ (2 * β) / (N * l)) ^ (K + 1)) ≤
      CB * ((2 + 2 * c) ^ eB * (g ^ 2) ^ eB) *
        ((l * (g * m)) * ((l : ℝ) ^ j' * ((1 + 2 * c) * g ^ 3) ^ j' * m ^ j') *
          (((j' : ℝ) + 1) * l * CΩ * (C₂ * N ^ (1 : ℝ))) *
          ((L + bs) ^ j' * ((3 * r) ^ j' * g ^ j' * n2 ^ j')) *
            (q ^ (2 * j' + 4) * ((l : ℝ)⁻¹) ^ (j' + 2))) := by
    gcongr
  refine step1.trans ?_
  have hfinal :
      CB * ((2 + 2 * c) ^ eB * (g ^ 2) ^ eB) *
        ((l * (g * m)) * ((l : ℝ) ^ j' * ((1 + 2 * c) * g ^ 3) ^ j' * m ^ j') *
          (((j' : ℝ) + 1) * l * CΩ * (C₂ * N ^ (1 : ℝ))) *
          ((L + bs) ^ j' * ((3 * r) ^ j' * g ^ j' * n2 ^ j')) *
            (q ^ (2 * j' + 4) * ((l : ℝ)⁻¹) ^ (j' + 2))) =
      (CB * (2 + 2 * c) ^ eB * (1 + 2 * c) ^ j' * (((j' : ℝ) + 1) * CΩ) * (3 * r) ^ j' * C₂) *
        ((g ^ 2) ^ eB * g * (g ^ 3) ^ j' * g ^ j') *
        ((l : ℝ) ^ (j' + 2) * ((l : ℝ)⁻¹) ^ (j' + 2)) *
        (m ^ (j' + 1) * n2 ^ j' * q ^ (2 * j' + 4) * N ^ (1 : ℝ)) * (L + bs) ^ j' := by
    rw [mul_pow (1 + 2 * c) (g ^ 3) j']
    ring
  rw [hfinal, hlcancel, hNpow, mul_one]
  calc (CB * (2 + 2 * c) ^ eB * (1 + 2 * c) ^ j' * (((j' : ℝ) + 1) * CΩ) * (3 * r) ^ j' * C₂) *
        ((g ^ 2) ^ eB * g * (g ^ 3) ^ j' * g ^ j') *
        N ^ ((1 - 2 * β) * ((j' : ℕ) + 1 : ℕ) + 2 * β * (j' : ℕ) +
          (2 * β - 1) * ((2 * j' + 4 : ℕ) : ℕ) + 1) * (L + bs) ^ j'
      ≤ (CB * (2 + 2 * c) ^ eB * (1 + 2 * c) ^ j' * (((j' : ℝ) + 1) * CΩ) * (3 * r) ^ j' * C₂) *
        (C₁ * N ^ (1 : ℝ)) *
        N ^ ((1 - 2 * β) * ((j' : ℕ) + 1 : ℕ) + 2 * β * (j' : ℕ) +
          (2 * β - 1) * ((2 * j' + 4 : ℕ) : ℕ) + 1) * (L + bs) ^ j' := by
        gcongr
    _ = A * (N ^ ((1 - 2 * β) * ((j' : ℕ) + 1 : ℕ) + 2 * β * (j' : ℕ) +
        (2 * β - 1) * ((2 * j' + 4 : ℕ) : ℕ) + 1) * N ^ (1 : ℝ)) *
        (L + bs) ^ j' := by rw [hA]; ring
    _ ≤ A * N ^ (-(4 * β + β / 2)) * (L + bs) ^ j' := by gcongr
    _ = A * (L + bs) ^ j' * N ^ (-(4 * β + β / 2)) := by ring

/-- The remainder `rK` of the expansion written with real amplitudes:
`cos(Nφ + ϑ) N² |∇φ|² Re a_(K+1) - sin(Nφ + ϑ) N² |∇φ|² Im a_(K+1)`. -/
theorem shearDecomp_nonlocal_rows_aux_rK_re (N : ℝ) (φl : R2 → ℝ) (ϑ : ℝ) (g : R2 → ℝ)
    (K : ℕ) (x : R2) :
    rK N φl ϑ g K x = Real.cos (N * φl x + ϑ) * (N ^ 2 * gradSq φl x * (parA N φl g (K + 1) x).re) -
      Real.sin (N * φl x + ϑ) * (N ^ 2 * gradSq φl x * (parA N φl g (K + 1) x).im) := by
  unfold rK
  rw [mul_assoc, Complex.mul_re, Complex.exp_re, Complex.exp_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, zero_add, add_zero, Real.exp_zero, one_mul]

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

/-- The velocity gradient at the origin of an oscillating packet. For a phase with `PhaseHyp`,
`Λ ≥ N l`, and smooth `P`, `Q` vanishing outside the ball of radius `ℓ'` whose `C^0` and `C^1` norms
on the ball of radius `2ℓ'` are at most `B` and `B Λ`, the Biot–Savart velocity of
`cos(N l X + ϑ) P - sin(N l X + ϑ) Q` has gradient at the origin at most `C (γ + CX) ^ e ℓ' B Λ`. -/
private theorem shearDecomp_nonlocal_rows_aux_C1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' → ∀ (N : ℝ), 1 ≤ N →
    ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ)
      (P Q : R2 → ℝ), ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q → ∀ (B Λ : ℝ), 0 ≤ B → N * l ≤ Λ →
      (∀ i ≤ 1, Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i P ≤ ENNReal.ofReal (B * Λ ^ i) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i Q ≤ ENNReal.ofReal (B * Λ ^ i)) →
      (∀ y : R2, y ∉ Metric.ball (0 : R2) ℓ' → P y = 0 ∧ Q y = 0) →
      ‖fderiv ℝ (biotSavart (fun y ↦
        Real.cos (phaseΦ N l X ϑ y) * P y - Real.sin (phaseΦ N l X ϑ y) * Q y)) 0‖ ≤
        C * (γ + CX) ^ e * (ℓ' * B * Λ) := by
  obtain ⟨A0, hA00, f0, hA0⟩ := exists_cnormOn_sin_cos_phase_le 0
  obtain ⟨A1, hA10, f1, hA1⟩ := exists_cnormOn_sin_cos_phase_le 1
  refine ⟨128 * (A0 + A1), by positivity, f0 + f1, ?_⟩
  intro X M γ CX ℓ' hX N hN l hl ϑ P Q hPs hQs B Λ hB0 hΛ hPQ hvan
  have hℓ : 0 < ℓ' := hX.ℓ'_pos
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le X M γ CX ℓ' hX
  have hγCX : 1 ≤ γ + CX := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hNl1 : 1 ≤ N * l := one_le_mul_of_one_le_of_one_le hN hl1
  have hΛ1 : 1 ≤ Λ := hNl1.trans hΛ
  set V : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  have hVo : IsOpen V := Metric.isOpen_ball
  obtain ⟨hsinS, hcosS⟩ := contDiff_sin_cos_phase X M γ CX ℓ' hX N l ϑ
  set Ac : ℝ := (A0 + A1) * (γ + CX) ^ (f0 + f1) with hAc
  have hAc0 : 0 ≤ Ac := by positivity
  have htrig : ∀ i ≤ 1, Analysis.cnormOn V i (fun x ↦ Real.cos (phaseΦ N l X ϑ x)) ≤
      ENNReal.ofReal (Ac * Λ ^ i) ∧
      Analysis.cnormOn V i (fun x ↦ Real.sin (phaseΦ N l X ϑ x)) ≤ ENNReal.ofReal (Ac * Λ ^ i) := by
    intro i hi
    have hpow : ∀ f : ℕ, (1 : ℝ) ≤ (γ + CX) ^ f := fun f ↦ one_le_pow₀ hγCX
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with h0 | h1
    · subst h0
      obtain ⟨hs, hc⟩ := hA0 X γ CX ℓ' hγ hCX hXs hXb N hN l hl ϑ
      have hle : A0 * (γ + CX) ^ f0 * (N * l) ^ 0 ≤ Ac * Λ ^ 0 := by
        rw [pow_zero, pow_zero, mul_one, mul_one, hAc, pow_add]
        have h2 : A0 * (γ + CX) ^ f0 ≤ A0 * (γ + CX) ^ f0 * (γ + CX) ^ f1 :=
          le_mul_of_one_le_right (by positivity) (hpow f1)
        have h3 : 0 ≤ A1 * ((γ + CX) ^ f0 * (γ + CX) ^ f1) := by positivity
        linarith
      exact ⟨hc.trans (ENNReal.ofReal_le_ofReal hle), hs.trans (ENNReal.ofReal_le_ofReal hle)⟩
    · subst h1
      obtain ⟨hs, hc⟩ := hA1 X γ CX ℓ' hγ hCX hXs hXb N hN l hl ϑ
      have hle : A1 * (γ + CX) ^ f1 * (N * l) ^ 1 ≤ Ac * Λ ^ 1 := by
        rw [pow_one, pow_one, hAc, pow_add]
        have h2 : A1 * (γ + CX) ^ f1 ≤ (γ + CX) ^ f0 * (A1 * (γ + CX) ^ f1) :=
          le_mul_of_one_le_left (by positivity) (hpow f0)
        have h3 : 0 ≤ A0 * ((γ + CX) ^ f0 * (γ + CX) ^ f1) := by positivity
        have h4 : A1 * (γ + CX) ^ f1 * (N * l) ≤ A1 * (γ + CX) ^ f1 * Λ :=
          mul_le_mul_of_nonneg_left hΛ (by positivity)
        nlinarith
      exact ⟨hc.trans (ENNReal.ofReal_le_ofReal hle), hs.trans (ENNReal.ofReal_le_ofReal hle)⟩
  have hcosP : Analysis.cnormOn V 1 (fun x ↦ Real.cos (phaseΦ N l X ϑ x) * P x) ≤
      ENNReal.ofReal (2 ^ 1 * Ac * B * Λ ^ 1) :=
    cnormOn_mul_le_graded hVo hcosS.contDiffOn hPs.contDiffOn hAc0 hB0 hΛ1
      (fun i hi ↦ (htrig i hi).1) (fun i hi ↦ (hPQ i hi).1)
  have hsinQ : Analysis.cnormOn V 1 (fun x ↦ Real.sin (phaseΦ N l X ϑ x) * Q x) ≤
      ENNReal.ofReal (2 ^ 1 * Ac * B * Λ ^ 1) :=
    cnormOn_mul_le_graded hVo hsinS.contDiffOn hQs.contDiffOn hAc0 hB0 hΛ1
      (fun i hi ↦ (htrig i hi).2) (fun i hi ↦ (hPQ i hi).2)
  set F : R2 → ℝ := fun y ↦ Real.cos (phaseΦ N l X ϑ y) * P y - Real.sin (phaseΦ N l X ϑ y) * Q y
  have hFs : ContDiff ℝ ∞ F := (hcosS.mul hPs).sub (hsinS.mul hQs)
  have hF0 : ∀ y : R2, y ∉ Metric.ball (0 : R2) ℓ' → F y = 0 := by grind
  have hFsupp : tsupport F ⊆ Metric.ball (0 : R2) (2 * ℓ') := by
    refine (closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith : ℓ' < 2 * ℓ'))
    by_contra hyc
    exact hy (hF0 y (fun h ↦ hyc (Metric.ball_subset_closedBall h)))
  have hFvan : ∀ x : R2, ℓ' < ‖x‖ → F x = 0 :=
    fun x hx ↦ hF0 x (by rw [mem_ball_zero_iff]; linarith)
  have hFcn : Analysis.cnorm 1 F ≤
      ENNReal.ofReal (2 ^ 1 * Ac * B * Λ ^ 1 + 2 ^ 1 * Ac * B * Λ ^ 1) := by
    rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish (by linarith : ℓ' < 2 * ℓ') hFvan 1]
    exact Evolution.cnormOn_sub_le hVo (hcosS.mul hPs).contDiffOn (hsinS.mul hQs).contDiffOn
        (by positivity)
        (by positivity)
      hcosP hsinQ
  have hnode := biotSavart_fderiv_node_le F hFs (2 * ℓ') (by linarith) hFsupp _
      (by positivity) hFcn 0
  refine hnode.trans (le_of_eq ?_)
  rw [hAc, pow_one]; ring

/-- Time rows of the nonlocal shear of one packet, the velocity gradient at the origin of the
Biot–Savart velocity of the remainder `rK`. For a phase family vanishing at the origin with
`PhaseHyp` and phase time rows, an envelope family with time rows and `2K + 3 ≤ imax`, this gradient
is smooth in time. If moreover `phaseConv G (μ Θ) n t ≤ Gc Θ₂ ^ n` with `μ Θ ≤ Θ₂`, its `n`-th time
derivative is at most
`C (γ + CX + Ξ₀) ^ e (N l ℓ') (1 + N l Ξ₀ ℓ') ^ n Gc Θ₂ ^ n (λ / (N l)) ^ (K + 1)`. -/
private theorem shearDecomp_nonlocal_rows_aux_BS (jm imax K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      (∀ t ∈ Icc a b, X t 0 = 0) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → 2 * K + 3 ≤ imax →
    ∀ (ϑ : ℝ),
      ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (biotSavart (rK N (phiL l (X s)) ϑ (g s) K)) 0) (Icc a b) ∧
      ∀ (Gc Θ₂ : ℝ), 0 ≤ Gc → μ * Θ ≤ Θ₂ →
      (∀ n ≤ jm, ∀ t ∈ Icc a b, phaseConv G (μ * Θ) n t ≤ Gc * Θ₂ ^ n) →
      ∀ n ≤ jm, ∀ t ∈ Icc a b,
        ‖iteratedDerivWithin n (fun s ↦
          fderiv ℝ (biotSavart (rK N (phiL l (X s)) ϑ (g s) K)) 0) (Icc a b) t‖ ≤
          C * (γ + CX + Ξ₀) ^ e * ((N * l * ℓ') * (1 + N * l * Ξ₀ * ℓ') ^ n * Gc * Θ₂ ^ n *
            (lam / (N * l)) ^ (K + 1)) := by
  obtain ⟨CT, hCT0, eT, hT⟩ := shearDecomp_nonlocal_rows_aux_T jm imax K
  obtain ⟨Cpl, hCpl0, hPL⟩ := phaseLeibniz_rows jm 1
  obtain ⟨C1, hC10, e1, hC1⟩ := shearDecomp_nonlocal_rows_aux_C1
  refine ⟨2 * 6 ^ jm * C1 * Cpl * CT, by positivity, e1 + eT, ?_⟩
  intro a b hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr hX0 N hN l hl g G lam hg hμlam hKi ϑ
  obtain ⟨_, hlam1, hlamN, hlamℓ, _, -, -⟩ := timeRows_parA_aux_grows hab hg
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hℓ : 0 < ℓ' := (hX a ha).ℓ'_pos
  have hγ := (hX a ha).one_le_γ
  have hCX := (hX a ha).CX_pos
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hlam0 : 0 ≤ lam := by linarith
  have hΘ0 : 0 ≤ Θ := by linarith
  obtain ⟨hTrs, hTis, hT0, hTrows⟩ := hT hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam
  set Tr : ℝ → R2 → ℝ := fun s x ↦
      N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (K + 1) x).re
  set Ti : ℝ → R2 → ℝ := fun s x ↦
      N ^ 2 * gradSq (phiL l (X s)) x * (parA N (phiL l (X s)) (g s) (K + 1) x).im
  set φ : ℝ → R2 → ℝ := fun s y ↦ (l : ℝ) * X s y
  have hφs : EnvSmooth (Icc a b) φ := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (l : ℝ) * X z.1 z.2) (Icc a b ×ˢ univ)
    exact contDiffOn_const.mul hXs
  set om : ℝ → R2 → ℝ := fun s y ↦ rK N (phiL l (X s)) ϑ (g s) K y
  have homeq : ∀ s y, om s y = Real.cos (N * φ s y + ϑ) * Tr s y -
      Real.sin (N * φ s y + ϑ) * Ti s y :=
    fun s y ↦ shearDecomp_nonlocal_rows_aux_rK_re N (phiL l (X s)) ϑ (g s) K y
  have homfun : om = fun s y ↦
      Real.cos (N * φ s y + ϑ) * Tr s y - Real.sin (N * φ s y + ϑ) * Ti s y := by
    funext s y; exact homeq s y
  have hphase : EnvSmooth (Icc a b) (fun s y ↦ N * φ s y + ϑ) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ N * φ z.1 z.2 + ϑ) (Icc a b ×ˢ univ)
    exact (contDiffOn_const.mul hφs).add contDiffOn_const
  have homs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ om z.1 z.2) (Icc a b ×ˢ univ) := by
    rw [homfun]
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Real.cos (N * φ z.1 z.2 + ϑ) * Tr z.1 z.2 -
      Real.sin (N * φ z.1 z.2 + ϑ) * Ti z.1 z.2) (Icc a b ×ˢ univ)
    exact (hphase.cos.mul hTrs).sub (hphase.sin.mul hTis)
  have hsupp : ∀ s ∈ Icc a b, tsupport (om s) ⊆ Metric.closedBall (0 : R2) ℓ' := by
    intro s hs
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    by_contra hyc
    have hyb : y ∉ Metric.ball (0 : R2) ℓ' := fun h ↦ hyc (Metric.ball_subset_closedBall h)
    obtain ⟨h1, h2⟩ := hT0 s hs y hyb
    apply hy
    show om s y = 0
    rw [homeq s y, show Tr s y = 0 from h1, show Ti s y = 0 from h2]; ring
  have hBS := fun n ↦ biotSavart_fderiv_param hab om homs ℓ' hsupp n
  refine ⟨(hBS 0).1, fun Gc Θ₂ hGc0 hΘ₂ hGgeo n hn t ht ↦ ?_⟩
  have hΘΘ : Θ ≤ Θ₂ := le_trans (by nlinarith) hΘ₂
  have hΘ1 : 1 ≤ Θ₂ := hΘ.trans hΘΘ
  rw [(hBS n).2 t ht]
  obtain ⟨hPs, hQs, hexp, hvan, hrowsPQ⟩ := hPL hab φ Tr Ti N hφs hTrs hTis hN0.le n hn
  have hFeq : (fun y ↦ iteratedDerivWithin n (fun s' ↦ om s' y) (Icc a b) t) =
      fun y ↦ Real.cos (phaseΦ N l (X t) ϑ y) * twistRe (Icc a b) N φ Tr Ti n t y -
        Real.sin (phaseΦ N l (X t) ϑ y) * twistIm (Icc a b) N φ Tr Ti n t y := by
    funext y
    rw [homfun]
    exact hexp ϑ t ht y
  rw [hFeq]
  have hPsm : ContDiff ℝ ∞ (twistRe (Icc a b) N φ Tr Ti n t) :=
    timeRows_recip_aux_slice hab _ hPs t ht
  have hQsm : ContDiff ℝ ∞ (twistIm (Icc a b) N φ Tr Ti n t) :=
    timeRows_recip_aux_slice hab _ hQs t ht
  have hvan' : ∀ y : R2, y ∉ Metric.ball (0 : R2) ℓ' →
      twistRe (Icc a b) N φ Tr Ti n t y = 0 ∧ twistIm (Icc a b) N φ Tr Ti n t y = 0 :=
    fun y hy ↦ hvan t ht y (fun s hs ↦ hT0 s hs y hy)
  have hVo : IsOpen (Metric.ball (0 : R2) (2 * ℓ')) := Metric.isOpen_ball
  have hΦ₁0 : 0 ≤ 6 * (l : ℝ) * Ξ₀ * ℓ' := by positivity
  have hi0 : 0 ≤ (2 * ℓ')⁻¹ := by positivity
  have hν1 : 1 ≤ lam + (2 * ℓ')⁻¹ := by linarith
  have hlamν : lam ≤ lam + (2 * ℓ')⁻¹ := by linarith
  have hU0 : 0 ≤ CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1) := by positivity
  have hphaseRows : ∀ n', 1 ≤ n' → n' ≤ jm → ∀ s ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ 1 →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s' ↦ φ s' x) (Icc a b) s) y| ≤
        (6 * l * Ξ₀ * ℓ') * (lam + (2 * ℓ')⁻¹) ^ w.length * Θ₂ ^ n' := by
    intro n' hn1 hn' s hs w hw y hy
    have hΘn : Θ ^ n' ≤ Θ₂ ^ n' := pow_le_pow_left₀ hΘ0 hΘΘ n'
    have hΘn0 : 0 ≤ Θ ^ n' := pow_nonneg hΘ0 n'
    have hrowX : ∀ (i : Fin 2), ∀ z ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv [i] (fun x ↦ iteratedDerivWithin n' (fun s' ↦ X s' x) (Icc a b) s)
            z| ≤ Ξ₀ * Θ ^ n' := by
      intro i z hz
      have h := hXr.2.2.2.2 n' hn1 hn' s hs [i] z hz
      simpa using h
    have hlΞ : 0 ≤ (l : ℝ) * Ξ₀ := by positivity
    rcases w with _ | ⟨i, w'⟩
    · have hnode := shearDecomp_nonlocal_rows_aux_node hab X hXs hX0 n' s hs (2 * ℓ')
          (Ξ₀ * Θ ^ n') (by linarith)
        (by positivity) hrowX y hy
      rw [timeRows_parA_aux_cmul]
      rw [abs_mul, abs_of_nonneg hl0.le, List.length_nil, pow_zero, mul_one]
      calc (l : ℝ) * |iteratedDerivWithin n' (fun s' ↦ X s' y) (Icc a b) s| ≤
            l * (2 * (Ξ₀ * Θ ^ n') * (2 * ℓ')) :=
            mul_le_mul_of_nonneg_left hnode hl0.le
        _ = 4 * (l * Ξ₀) * ℓ' * Θ ^ n' := by ring
        _ ≤ 6 * (l * Ξ₀) * ℓ' * Θ₂ ^ n' := by
            have h46 : 4 * ((l : ℝ) * Ξ₀) * ℓ' ≤ 6 * (l * Ξ₀) * ℓ' := by nlinarith
            exact mul_le_mul h46 hΘn hΘn0 (by positivity)
        _ = 6 * l * Ξ₀ * ℓ' * Θ₂ ^ n' := by ring
    · have hw' : w' = [] := by
        have : w'.length = 0 := by simp only [List.length_cons] at hw; omega
        exact List.eq_nil_of_length_eq_zero this
      subst hw'
      rw [timeRows_parA_aux_cmul, abs_mul, abs_of_nonneg hl0.le, List.length_singleton, pow_one]
      have h := hrowX i y hy
      have hinv : 6 * (l : ℝ) * Ξ₀ * ℓ' * (2 * ℓ')⁻¹ = 3 * (l * Ξ₀) := by field_simp; ring
      calc (l : ℝ) * |iteratedPartialDeriv [i] (fun x ↦
            iteratedDerivWithin n' (fun s' ↦ X s' x) (Icc a b) s) y|
          ≤ l * (Ξ₀ * Θ ^ n') := mul_le_mul_of_nonneg_left h hl0.le
        _ = (l * Ξ₀) * Θ ^ n' := by ring
        _ ≤ 3 * (l * Ξ₀) * Θ₂ ^ n' := by
            have h13 : (l : ℝ) * Ξ₀ ≤ 3 * (l * Ξ₀) := by linarith
            exact mul_le_mul h13 hΘn hΘn0 (by positivity)
        _ = 6 * l * Ξ₀ * ℓ' * (2 * ℓ')⁻¹ * Θ₂ ^ n' := by rw [hinv]
        _ ≤ 6 * l * Ξ₀ * ℓ' * (lam + (2 * ℓ')⁻¹) * Θ₂ ^ n' := by
            have h1 : 6 * (l : ℝ) * Ξ₀ * ℓ' * (2 * ℓ')⁻¹ ≤ 6 * l * Ξ₀ * ℓ' * (lam + (2 * ℓ')⁻¹) :=
              mul_le_mul_of_nonneg_left (by linarith) hΦ₁0
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hTrowsU : ∀ n' ≤ jm, ∀ s ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ 1 →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s' ↦ Tr s' x) (Icc a b) s) y| ≤
        (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) * (lam + (2 * ℓ')⁻¹) ^
          w.length * Θ₂ ^ n' ∧
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s' ↦ Ti s' x) (Icc a b) s) y| ≤
        (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) * (lam + (2 * ℓ')⁻¹) ^
          w.length * Θ₂ ^ n' := by
    intro n' hn' s hs w hw y hy
    obtain ⟨h1, h2⟩ := hTrows n' hn' s hs w (by omega) y hy
    have hpc := hGgeo n' hn' s hs
    have hbound : CT * (γ + CX + Ξ₀) ^ eT * (phaseConv G (μ * Θ) n' s * (lam / (N * l)) ^ (K + 1)) *
        lam ^ w.length ≤
        (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) * (lam + (2 * ℓ')⁻¹) ^
          w.length * Θ₂ ^ n' := by
      have hlw : lam ^ w.length ≤ (lam + (2 * ℓ')⁻¹) ^ w.length := pow_le_pow_left₀ hlam0 hlamν _
      have hc0 : 0 ≤ CT * (γ + CX + Ξ₀) ^ eT := by positivity
      have hr0 : 0 ≤ (lam / (N * l)) ^ (K + 1) := by positivity
      calc CT * (γ + CX + Ξ₀) ^ eT * (phaseConv G (μ * Θ) n' s * (lam / (N * l)) ^ (K + 1)) * lam ^
            w.length
          ≤ CT * (γ + CX + Ξ₀) ^ eT * ((Gc * Θ₂ ^ n') * (lam / (N * l)) ^ (K + 1)) *
            (lam + (2 * ℓ')⁻¹) ^ w.length :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpc hr0) hc0) hlw
              (pow_nonneg hlam0 _) (by positivity)
        _ = (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) * (lam + (2 * ℓ')⁻¹) ^
            w.length * Θ₂ ^ n' := by
            linarith
    exact ⟨h1.trans hbound, h2.trans hbound⟩
  have hPQ := hrowsPQ (Metric.ball (0 : R2) (2 * ℓ')) (6 * l * Ξ₀ * ℓ') (lam + (2 * ℓ')⁻¹) Θ₂
    (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) hVo hΦ₁0 hν1 hΘ1 hU0
      hphaseRows hTrowsU t ht
  have hB₀0 : 0 ≤ Cpl * (1 + N * (6 * l * Ξ₀ * ℓ')) ^ n *
      (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) * Θ₂ ^ n := by
    positivity
  have hΛ1 : 1 ≤ 2 * (N * l) := by linarith
  have hνΛ : lam + (2 * ℓ')⁻¹ ≤ 2 * (N * l) := by
    have : (2 * ℓ')⁻¹ ≤ lam := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    linarith
  have hPcn : ∀ i ≤ 1,
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i (twistRe (Icc a b) N φ Tr Ti n t) ≤
        ENNReal.ofReal ((Cpl * (1 + N * (6 * l * Ξ₀ * ℓ')) ^ n *
          (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) * Θ₂ ^ n) *
          (2 * (N * l)) ^ i) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i (twistIm (Icc a b) N φ Tr Ti n t) ≤
        ENNReal.ofReal ((Cpl * (1 + N * (6 * l * Ξ₀ * ℓ')) ^ n *
          (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) * Θ₂ ^ n) *
          (2 * (N * l)) ^ i) := by
    intro i hi
    have hk : ∀ (w : List (Fin 2)), w.length ≤ i →
        Cpl * (1 + N * (6 * l * Ξ₀ * ℓ')) ^ n *
          (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) *
            (lam + (2 * ℓ')⁻¹) ^ w.length * Θ₂ ^ n ≤
          (Cpl * (1 + N * (6 * l * Ξ₀ * ℓ')) ^ n *
            (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) * Θ₂ ^ n) *
            (2 * (N * l)) ^ i := by
      intro w hw
      have h1 : (lam + (2 * ℓ')⁻¹) ^ w.length ≤ (2 * (N * l)) ^ w.length :=
        pow_le_pow_left₀ (by linarith) hνΛ _
      have h2 : (2 * (N * l)) ^ w.length ≤ (2 * (N * l)) ^ i := pow_le_pow_right₀ hΛ1 hw
      have h12 := h1.trans h2
      have hc0 : 0 ≤ Cpl * (1 + N * (6 * l * Ξ₀ * ℓ')) ^ n *
          (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) := by
        positivity
      calc Cpl * (1 + N * (6 * l * Ξ₀ * ℓ')) ^ n *
            (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) *
            (lam + (2 * ℓ')⁻¹) ^ w.length * Θ₂ ^ n
          ≤ Cpl * (1 + N * (6 * l * Ξ₀ * ℓ')) ^ n *
            (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) *
            (2 * (N * l)) ^ i * Θ₂ ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hc0) (by positivity)
        _ = _ := by ring
    exact ⟨Analysis.cnormOn_le_of_forall fun w hw y hy ↦
        ((hPQ w (hw.trans hi) y hy).1).trans (hk w hw),
      Analysis.cnormOn_le_of_forall fun w hw y hy ↦ ((hPQ w (hw.trans hi) y hy).2).trans (hk w hw)⟩
  have hnode := hC1 (X t) M γ CX ℓ' (hX t ht) N hN l hl ϑ _ _ hPsm hQsm _ (2 * (N * l)) hB₀0
      (by linarith) hPcn hvan'
  refine hnode.trans ?_
  have hΦ₁' : (1 + N * (6 * l * Ξ₀ * ℓ')) ^ n ≤ 6 ^ jm * (1 + N * l * Ξ₀ * ℓ') ^ n := by
    have h1 : 1 + N * (6 * l * Ξ₀ * ℓ') ≤ 6 * (1 + N * l * Ξ₀ * ℓ') := by nlinarith
    calc (1 + N * (6 * l * Ξ₀ * ℓ')) ^ n ≤
          (6 * (1 + N * l * Ξ₀ * ℓ')) ^ n := pow_le_pow_left₀ (by positivity) h1 n
      _ = 6 ^ n * (1 + N * l * Ξ₀ * ℓ') ^ n := mul_pow _ _ _
      _ ≤ 6 ^ jm * (1 + N * l * Ξ₀ * ℓ') ^ n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
  have hγe : (γ + CX) ^ e1 ≤ (γ + CX + Ξ₀) ^ e1 := pow_le_pow_left₀ (by linarith) (by linarith) e1
  calc C1 * (γ + CX) ^ e1 * (ℓ' * (Cpl * (1 + N * (6 * l * Ξ₀ * ℓ')) ^ n *
        (CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) * Θ₂ ^ n) * (2 * (N * l)))
      = C1 * (γ + CX) ^ e1 * (1 + N * (6 * l * Ξ₀ * ℓ')) ^ n *
          (2 * Cpl * ℓ' * (N * l) *
            ((CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) * Θ₂ ^ n)) := by ring
    _ ≤ C1 * (γ + CX + Ξ₀) ^ e1 * (6 ^ jm * (1 + N * l * Ξ₀ * ℓ') ^ n) *
          (2 * Cpl * ℓ' * (N * l) *
            ((CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) * Θ₂ ^ n)) := by
        have hA : C1 * (γ + CX) ^ e1 ≤ C1 * (γ + CX + Ξ₀) ^ e1 := mul_le_mul_of_nonneg_left hγe hC10
        have hB : 0 ≤ 2 * Cpl * ℓ' * (N * l) *
            ((CT * (γ + CX + Ξ₀) ^ eT * Gc * (lam / (N * l)) ^ (K + 1)) * Θ₂ ^ n) := by
          positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul hA hΦ₁' (by positivity) (by positivity)) hB
    _ = 2 * 6 ^ jm * C1 * Cpl * CT * (γ + CX + Ξ₀) ^ (e1 + eT) *
          ((N * l * ℓ') * (1 + N * l * Ξ₀ * ℓ') ^ n * Gc * Θ₂ ^ n * (lam / (N * l)) ^ (K + 1)) := by
            rw [pow_add]; ring

/-- Time rows of the nonlocal part of the shear of the layer. Above a threshold, for piece `n` with
`1 ≤ n ≤ M`, harmonic `l ≥ 1` and slot `q`, the velocity gradient at the origin of the Biot–Savart
velocity of the remainder `rK` of its vorticity packet is smooth on `[t₁, τ]`, where
`t₁ ≥ tIn + 1/Nprev` is after the ramp.

Given background time data of order `i` with rate `L ≥ Nprev` and time rows `bbar L ^ a` of the
amplitude generator, its `j'`-th time derivative for `j' ≤ i + 1` and `2j' + 3 ≤ K` is at most
`Cnl j' (L + bbar σ) ^ j' N ^ (-(4β + β/2)) ν envScale n t`. -/
theorem shearDecomp_nonlocal_rows (Pr : Profiles) (β Cg : ℝ) (K : ℕ) :
    ∃ Cnl : ℕ → ℝ, (∀ n, 0 ≤ Cnl n) ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K' : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K' Nprev Cg → S4Hyp R p K' → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K' i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      Nprev ≤ L → 0 ≤ bbar → (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (biotSavart
            (rK p.N (phiL l (R.X s)) (Analysis.slotPhase q) ((piece Pr p R Nprev n).om.g l q s) K))
              0) (Icc t₁ B.τ) ∧
        ∀ (j' : ℕ), j' ≤ i + 1 → 2 * j' + 3 ≤ K → ∀ t ∈ Icc t₁ B.τ,
          ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (biotSavart
              (rK p.N (phiL l (R.X s)) (Analysis.slotPhase q)
                ((piece Pr p R Nprev n).om.g l q s) K)) 0)
                (Icc t₁ B.τ) t‖ ≤
            Cnl j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) *
              (B.nu κ p.N * envScale p R n t) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨c, hc1, Nα, hα⟩ := timeRows_phaseFactors β Cg
  obtain ⟨Cω, hCω0, Nω, hω⟩ := envTimeRows_pieces Pr β Cg (2 * K + 3)
  obtain ⟨N₃, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨Nμ, hNμ⟩ := polylog_absorb 1 Cg (2 * β) (by linarith)
  choose CB hCB0 eB hBS using fun jm ↦ shearDecomp_nonlocal_rows_aux_BS jm (2 * K + 3) K
  have hCΩ0 : ∀ j' : ℕ, 0 ≤ ∑ k ∈ Finset.range (j' + 1), Cω k :=
    fun j' ↦ Finset.sum_nonneg fun k _ ↦ hCω0 k
  choose A hA0 hA using fun j' : ℕ ↦
    shearDecomp_nonlocal_rows_aux_arith β Cg c hc1 K j' (eB j') (CB j')
      (∑ k ∈ Finset.range (j' + 1), Cω k) (hCB0 j') (hCΩ0 j')
  refine ⟨A, hA0, max (max Nα Nω) (max N₃ Nμ), ?_⟩
  intro p hp hN κ B R K' Nprev hG hS4 hAmp i L hBg t₁ bbar ht₁ ht₁τ hNL hb0 hrows n hn1 hnM l hl q
  have hNα' : Nα ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hN
  have hNω' : Nω ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hN
  have hN₃' : N₃ ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hN
  have hNμ' : Nμ ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hN
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hPg : K'.P ≤ p.gauge Cg := hG.P
  have hg1 : 1 ≤ p.gauge Cg := hP1.trans hPg
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar; rw [le_div_iff₀ hG.psi0_pos]; linarith [hG.psi0_le]
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCX0 : 0 < K'.CX := K'.CX_pos
  have hCXg : K'.CX ≤ p.gauge Cg := hG.CX
  have hL1 : 1 ≤ L := hP1.trans hBg.P_le
  have hPL : K'.P ^ 2 ≤ L := hBg.P2_le
  have hβ80 : β ≤ 1 / 80 := hp ▸ p.β_le
  have hMX := Xt_le_gauge p R K' hS4 hG
  have hMX0 : 0 ≤ p.gauge Cg ^ 2 := by positivity
  obtain ⟨hν0, -⟩ := piece_size_om_aux_nu p B K' Nprev Cg hG
  have hσ0 : 0 ≤ bbar * B.sigma κ := mul_nonneg hb0 (Real.sqrt_nonneg _)
  have hPH : ∀ s ∈ Icc B.tIn B.τ, PhaseHyp (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell) :=
    hph p hp hN₃' R K' Nprev hG hS4
  have hX0 : ∀ s ∈ Icc B.tIn B.τ, R.X s 0 = 0 := by
    intro s hs
    have h := (nodeFacts_X p R K' hS4 s hs).2.2.2 0
    rw [neg_zero] at h; linarith
  have hμlam : K'.P ≤ p.N ^ (2 * p.β) := by
    refine hPg.trans ?_
    have := hNμ p.N hNμ'; rw [one_mul] at this; rw [hp]; exact this
  have htIn : B.tIn ≤ t₁ := by
    have : 0 < Nprev⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos hG.Nprev.1); linarith
  have hlampow : ∀ k : ℕ, lamPow p k = (p.N ^ (2 * p.β)) ^ k := by
    intro k; unfold lamPow; exact Real.rpow_mul_natCast hNpos.le _ _
  have hinputs : ∀ j' ≤ i + 1, ∀ a' b', a' < b' → t₁ ≤ a' → b' ≤ B.τ →
      (∀ s ∈ Icc a' b', PhaseHyp (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell)) ∧
      PhaseTimeRows (Icc a' b') R.X (2 * (p.gammaStar * p.ell)) j' (c * (1 + |p.gauge Cg ^ 2|)) K'.P
        (rowG c (j' - 1 + 1) * (L + K'.P ^ 2)) ∧
      (∀ s ∈ Icc a' b', R.X s 0 = 0) ∧
      EnvTimeRows (Icc a' b') ((piece Pr p R Nprev n).om.g l q) (p.gammaStar * p.ell)
        (fun k s ↦ B.nu κ p.N * l * (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
            envScale p R n s * lamPow p k)) (p.N ^ (2 * p.β)) (p.N * l) j' (2 * K + 3) := by
    intro j' hj' a' b' hab' ha' hb'
    have hsub : Icc a' b' ⊆ Icc B.tIn B.τ := Icc_subset_Icc (htIn.trans ha') hb'
    have hBg' : BgTimeData κ p B K' (j' - 1) L := bgTimeData_mono hBg (by omega)
    have hXr := hα p hp hNα' R K' Nprev hG hS4 hAmp (j' - 1) L hBg' (p.gauge Cg ^ 2) hMX hL1
    have hEnv := (hω p hp hNω' R K' Nprev hG hS4 hAmp (j' - 1) L hBg' hNL bbar hb0
      (fun a ha s hs ↦ hrows a (by omega) s hs) n hn1 hnM l hl q).2
    obtain ⟨hrP, hrE⟩ := phaseTimeRows_restrict hab' (htIn.trans ha') hb'
    refine ⟨fun s hs ↦ hPH s (hsub hs), ?_, fun s hs ↦ hX0 s (hsub hs), ?_⟩
    · exact shearDecomp_nonlocal_rows_aux_ptrmono (hrP _ _ _ _ _ _ hXr) (by omega) le_rfl
    · exact shearDecomp_nonlocal_rows_aux_etrmono (hrE _ _ _ _ _ _ _ hEnv) (by omega)
          (fun _ _ _ _ ↦ le_rfl)
  obtain ⟨hPH0, hXr0, hX00, hEnv0⟩ := hinputs 0 (Nat.zero_le _) t₁ B.τ ht₁τ le_rfl le_rfl
  have hsmooth :=
    (hBS 0 ht₁τ R.X p.M p.gammaStar K'.CX (p.gammaStar * p.ell) _ _ _ hPH0 hXr0 hX00
        p.N hN1 l hl _ _ _
    hEnv0 hμlam le_rfl (Analysis.slotPhase q)).1
  refine ⟨hsmooth, fun j' hj' hKj t ht ↦ ?_⟩
  have hE0 : 0 ≤ envScale p R n t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hAmp t ⟨htIn.trans ht.1, ht.2⟩).1
      (by unfold LayerParams.thetaSeed; exact Real.rpow_nonneg hNpos.le _))
        (Real.rpow_nonneg hNpos.le _)
  set E₀ : ℝ := envScale p R n t with hE₀
  suffices hε : ∀ ε : ℝ, 0 < ε →
      ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (biotSavart
          (rK p.N (phiL l (R.X s)) (Analysis.slotPhase q) ((piece Pr p R Nprev n).om.g l q s) K)) 0)
            (Icc t₁ B.τ) t‖ ≤
        (A j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) * B.nu κ p.N) *
          (E₀ + ε) by
    have hc0 : 0 ≤ A j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) *
        B.nu κ p.N := by
      have := hA0 j'; positivity
    have h := shearDecomp_nonlocal_rows_aux_eps _ _ _ hc0 hε
    calc _ ≤ (A j' * (L + bbar * B.sigma κ) ^ j' * p.N ^
          (-(4 * p.β + p.β / 2)) * B.nu κ p.N) * E₀ := h
      _ = A j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) *
          (B.nu κ p.N * envScale p R n t) := by
          linarith
  intro ε hε
  have hcont : ContinuousWithinAt (envScale p R n) (Icc B.tIn B.τ) t := by
    have hg := (continuousOn_growth_whatD R).1 t ⟨htIn.trans ht.1, ht.2⟩
    change ContinuousWithinAt (fun s ↦
        R.growth s * p.thetaSeed * p.N ^ (-(2 * p.β * ((n : ℝ) - 1))))
        (Icc B.tIn B.τ) t
    exact (hg.mul continuousWithinAt_const).mul continuousWithinAt_const
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
  set a' : ℝ := max t₁ (t - δ / 2) with ha'
  set b' : ℝ := min B.τ (t + δ / 2) with hb'
  have hab' : a' < b' := by
    rw [ha', hb']
    exact max_lt (lt_min ht₁τ (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
  have hta' : a' ≤ t := max_le ht.1 (by linarith)
  have htb' : t ≤ b' := le_min ht.2 (by linarith)
  have hat₁ : t₁ ≤ a' := le_max_left _ _
  have hbτ : b' ≤ B.τ := min_le_left _ _
  have htJ : t ∈ Icc a' b' := ⟨hta', htb'⟩
  have hEloc : ∀ s ∈ Icc a' b', envScale p R n s ≤ E₀ + ε := by
    intro s hs
    have hsera : s ∈ Icc B.tIn B.τ := ⟨htIn.trans (hat₁.trans hs.1), hs.2.trans hbτ⟩
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have : t - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
        linarith
      · have : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
        linarith
    have h := hδε hsera hdist
    rw [Real.dist_eq] at h
    have := (abs_lt.mp h).2
    rw [hE₀]; linarith
  obtain ⟨hPHJ, hXrJ, hX0J, hEnvJ⟩ := hinputs j' hj' a' b' hab' hat₁ hbτ
  set CΩ : ℝ := ∑ k ∈ Finset.range (j' + 1), Cω k
  have hCωle : ∀ k ≤ j', Cω k ≤ CΩ := fun k hk ↦
    Finset.single_le_sum (fun k _ ↦ hCω0 k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  set Gc : ℝ := B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε)) * ((j' : ℝ) + 1) with hGcdef
  have hCΩ0' : 0 ≤ CΩ := hCΩ0 j'
  have hGc0 : 0 ≤ Gc := by rw [hGcdef]; positivity
  set Θ₂ : ℝ := (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) +
      K'.P * (rowG c (j' - 1 + 1) * (L + K'.P ^ 2)) with hΘ₂def
  have hμΘ0 : 0 ≤ K'.P * (rowG c (j' - 1 + 1) * (L + K'.P ^ 2)) := by cas
  have hρ0 : 0 ≤ (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) := by positivity
  have hGgeo : ∀ m ≤ j', ∀ s ∈ Icc a' b',
      phaseConv (fun k s ↦ B.nu κ p.N * l *
        (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
          envScale p R n s * lamPow p k)) (K'.P * (rowG c (j' - 1 + 1) * (L + K'.P ^ 2))) m s ≤
            Gc * Θ₂ ^ m := by
    intro m hm s hs
    have hk : ∀ k ≤ m, B.nu κ p.N * l * (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
        envScale p R n s * lamPow p k) ≤
        (B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε))) *
          ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) ^ k := by
      intro k hk
      have hkj : k ≤ j' := hk.trans hm
      have h1 : Cω k ≤ CΩ := hCωle k hkj
      have h2 : Real.log p.N ^ Cω k ≤ Real.log p.N ^ CΩ := Real.rpow_le_rpow_of_exponent_le hlog1 h1
      have h3 : envScale p R n s ≤ E₀ + ε := hEloc s hs
      have hEs0 : 0 ≤ envScale p R n s := by
        have hsera : s ∈ Icc B.tIn B.τ := ⟨htIn.trans (hat₁.trans hs.1), hs.2.trans hbτ⟩
        unfold envScale
        exact mul_nonneg (mul_nonneg (hAmp s hsera).1
          (by unfold LayerParams.thetaSeed; exact Real.rpow_nonneg hNpos.le _))
            (Real.rpow_nonneg hNpos.le _)
      rw [hlampow k]
      have hq : 0 ≤ ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) ^ k := by positivity
      have hc0 : 0 ≤ Cω k := hCω0 k
      have hlk0 : 0 ≤ Real.log p.N ^ Cω k := Real.rpow_nonneg hlog0 _
      calc B.nu κ p.N * l * (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k *
          envScale p R n s *
            (p.N ^ (2 * p.β)) ^ k)
          = B.nu κ p.N * l * (Cω k * Real.log p.N ^ Cω k * envScale p R n s) *
            ((L + bbar * B.sigma κ) ^ k * (p.N ^ (2 * p.β)) ^ k) := by ring
        _ ≤ B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε)) *
            ((L + bbar * B.sigma κ) ^ k * (p.N ^ (2 * p.β)) ^ k) := by
            have : Cω k * Real.log p.N ^ Cω k * envScale p R n s ≤
                CΩ * Real.log p.N ^ CΩ * (E₀ + ε) :=
              mul_le_mul (mul_le_mul h1 h2 hlk0 ((hCω0 k).trans h1)) h3 hEs0 (by positivity)
            have h0 : 0 ≤ B.nu κ p.N * l := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0)
                (by rw [mul_pow] at hq; exact hq)
        _ = _ := by rw [mul_pow]
    have hconv := shearDecomp_nonlocal_rows_aux_convle
      (fun k s ↦ B.nu κ p.N * l *
        (Cω k * Real.log p.N ^ Cω k * (L + bbar * B.sigma κ) ^ k * envScale p R n s * lamPow p k))
      (B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε)))
      ((L + bbar * B.sigma κ) * p.N ^ (2 * p.β)) (K'.P * (rowG c (j' - 1 + 1) * (L + K'.P ^ 2))) m s
      (by positivity) hρ0 hμΘ0 hk
    refine hconv.trans ?_
    rw [hGcdef, hΘ₂def]
    have hm1 : (m : ℝ) + 1 ≤ (j' : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
    have hΘ1 : 1 ≤ (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) +
        K'.P * (rowG c (j' - 1 + 1) * (L + K'.P ^ 2)) := by
      have h1 : 1 ≤ (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) :=
        one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hN1 (by rw [hp]; linarith))
      linarith
    have h0 : 0 ≤ B.nu κ p.N * l * (CΩ * Real.log p.N ^ CΩ * (E₀ + ε)) := by positivity
    have hΘ0' : 0 ≤ (L + bbar * B.sigma κ) * p.N ^ (2 * p.β) +
        K'.P * (rowG c (j' - 1 + 1) * (L + K'.P ^ 2)) := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 h0) (pow_nonneg hΘ0' m)
  have hμΘ : K'.P * (rowG c (j' - 1 + 1) * (L + K'.P ^ 2)) ≤ Θ₂ := by linarith
  have hBSJ := hBS j' hab' R.X p.M p.gammaStar K'.CX (p.gammaStar * p.ell) _ _ _ hPHJ hXrJ
      hX0J p.N hN1 l hl
    _ _ _ hEnvJ hμlam le_rfl (Analysis.slotPhase q)
  have hb := hBSJ.2 Gc Θ₂ hGc0 hμΘ hGgeo j' le_rfl t htJ
  have hrestr := (funTimeRows_restrict hab' hat₁ hbτ _ hsmooth).2.1 j' t htJ
  rw [← hrestr]
  refine hb.trans ?_
  have harith := hA j' p.N p.gammaStar K'.CX (p.gauge Cg ^ 2) K'.P L (bbar * B.sigma κ) l
      hβ hβ80 hKj hNe
    hγ1 hγg hCX0 hCXg hMX0 (by unfold LayerParams.gauge; exact le_rfl) hP1 hPg hPL hσ0 hl
  have hE1 : 0 ≤ E₀ + ε := by linarith
  have hνE : 0 ≤ B.nu κ p.N * (E₀ + ε) := mul_nonneg hν0 hE1
  have hell : p.gammaStar * p.ell = p.gammaStar * p.N ^ (-(2 * β)) := by
    unfold LayerParams.ell; rw [hp]
  have heq : CB j' * (p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|)) ^ eB j' *
      ((p.N * l * (p.gammaStar * p.ell)) *
        (1 + p.N * l * (c * (1 + |p.gauge Cg ^ 2|)) * (p.gammaStar * p.ell)) ^ j' *
        Gc * Θ₂ ^ j' * (p.N ^ (2 * p.β) / (p.N * l)) ^ (K + 1)) =
      (CB j' * (p.gammaStar + K'.CX + c * (1 + |p.gauge Cg ^ 2|)) ^ eB j' *
        ((p.N * l * (p.gammaStar * p.N ^ (-(2 * β)))) *
          (1 + p.N * l * (c * (1 + |p.gauge Cg ^ 2|)) * (p.gammaStar * p.N ^ (-(2 * β)))) ^ j' *
          (((j' : ℝ) + 1) * l * CΩ * Real.log p.N ^ CΩ) *
          ((L + bbar * B.sigma κ) * p.N ^ (2 * β) +
            K'.P * (rowG c (j' - 1 + 1) * (L + K'.P ^ 2))) ^ j' *
          (p.N ^ (2 * β) / (p.N * l)) ^ (K + 1))) * (B.nu κ p.N * (E₀ + ε)) := by
    rw [hell, hGcdef, hΘ₂def, hp]; ring
  rw [heq]
  calc _ ≤ (A j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * β + β / 2))) *
        (B.nu κ p.N * (E₀ + ε)) :=
        mul_le_mul_of_nonneg_right harith hνE
    _ = (A j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(4 * p.β + p.β / 2)) * B.nu κ p.N) *
        (E₀ + ε) := by rw [hp]; ring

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

/-- The bounds of `time_rates_site_crude` hold above the threshold `NthrCrude`. -/
private theorem nthrCrude_spec (Pr : Profiles) (β Cg : ℝ) :
    ∃ Ccr : ℕ → ℝ, (∀ n, 0 ≤ Ccr n) ∧ ∀ (p : LayerParams), p.β = β → NthrCrude Pr β Cg ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ siteGrad (thetaLayer Pr p R Nprev s)) (Icc B.tIn B.τ) t‖ ≤
          Ccr j' * Real.log p.N ^ Ccr j' * L ^ j' * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ) ∧
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0) (Icc B.tIn B.τ) t‖ ≤
          Ccr j' * Real.log p.N ^ Ccr j' * L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^
            ((j' + 1 : ℕ) : ℝ) := by
  exact Classical.choose_spec (time_rates_site_crude Pr β Cg)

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

/-- The crude site bounds of `time_rates_site_crude` hold above `NthrRates`, which is at least
`NthrCrude`. -/
theorem nthrCrude_of_rates (Pr : Profiles) (β Cg : ℝ) :
    ∃ Ccr : ℕ → ℝ, (∀ n, 0 ≤ Ccr n) ∧ ∀ (p : LayerParams), p.β = β → NthrRates Pr β Cg ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ siteGrad (thetaLayer Pr p R Nprev s)) (Icc B.tIn B.τ) t‖ ≤
          Ccr j' * Real.log p.N ^ Ccr j' * L ^ j' * p.thetaPark * p.N ^ ((j' + 1 : ℕ) : ℝ) ∧
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0) (Icc B.tIn B.τ) t‖ ≤
          Ccr j' * Real.log p.N ^ Ccr j' * L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^
            ((j' + 1 : ℕ) : ℝ) := by
  obtain ⟨Ccr, hC, h⟩ := nthrCrude_spec Pr β Cg
  refine ⟨Ccr, hC, fun p hpβ hpN ↦ h p hpβ (le_trans ?_ hpN)⟩
  unfold NthrRates
  exact ((le_max_left _ (Real.exp 1)).trans ((le_max_right _ _).trans (le_max_left _ _))).trans
      (le_max_left _ _)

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
