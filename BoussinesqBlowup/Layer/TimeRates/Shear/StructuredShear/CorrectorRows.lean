/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit

public import BoussinesqBlowup.Layer.TimeRates.Shear.NodeShear
import CAS.CEGA
import BoussinesqBlowup.Layer.TimeRates.Pieces.PieceRows.Coefficients

/-!
# Time rows of the corrector coefficient

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `corrCoeff_timeRows_aux_zero`: If a family vanishes outside the closed ball of radius `ρ` at all
  times, so do all its time derivatives.
* `corrCoeff_timeRows_aux_int`: For a jointly smooth family vanishing outside a fixed closed ball,
  `τ ↦ ∫ H(τ, x) dx` is smooth on `[a, b]` and its `n`-th derivative is `∫ ∂ₜ^n H(t, x) dx`.
* `corrCoeff_timeRows_aux_constRows`: A constant `c` with `|c| ≤ 1` has the mixed time and space
  rows `μ ^ |w| Θ ^ n` for `μ, Θ ≥ 1`.
* `corrCoeff_timeRows_aux_arith`: The arithmetic of the time rows of the corrector coefficient.
* `timeRows_shearDecomp_aux_cap`: For `j' ≤ i + 1` and `i ≤ m0(β)`, the expansion order
  `K = 2j' + 3` satisfies `2K + 2 ≤ 2M + 3`, the condition of the node rows of the shear
  decomposition.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- If a family vanishes outside the closed ball of radius `ρ` at all times, so do all its time
derivatives. -/
theorem corrCoeff_timeRows_aux_zero {a b : ℝ} (H : ℝ → R2 → ℝ) (ρ : ℝ)
    (hz : ∀ t ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) ρ, H t x = 0) (n : ℕ) :
    ∀ t ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) ρ,
      iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t = 0 := by
  intro t ht x hx
  have h0 : EqOn (fun s ↦ H s x) (fun _ ↦ (0 : ℝ)) (Icc a b) := fun s hs ↦ hz s hs x hx
  rw [iteratedDerivWithin_congr h0 ht, iteratedDerivWithin_const]
  simp

/-- Differentiation under the integral sign: for a jointly smooth family vanishing outside a fixed
closed ball, `τ ↦ ∫ ∂ₜ^n H(τ, x) dx` has derivative `∫ ∂ₜ^(n+1) H(t, x) dx` within `[a, b]`. -/
private theorem corrCoeff_timeRows_aux_step {a b : ℝ} (hab : a < b) (H : ℝ → R2 → ℝ)
    (hH : EnvSmooth (Icc a b) H) (ρ : ℝ)
    (hz : ∀ t ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) ρ, H t x = 0) (n : ℕ) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ ∫ x, iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) τ)
      (∫ x, iteratedDerivWithin (n + 1) (fun s ↦ H s x) (Icc a b) t) (Icc a b) t := by
  have hU := uniqueDiffOn_Icc hab
  have hn := phaseLeibniz_rows_aux_dtn hab n H hH
  have hn1 := phaseLeibniz_rows_aux_dtn hab (n + 1) H hH
  have hKc : IsCompact (Metric.closedBall (0 : R2) ρ) := isCompact_closedBall _ _
  refine corrector_small_aux_paramInt (fun τ x ↦ iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) τ)
    (fun τ x ↦ iteratedDerivWithin (n + 1) (fun s ↦ H s x) (Icc a b) τ) _ hKc
    (hn1.continuousOn.mono (prod_mono le_rfl (subset_univ _))) ?_
    (corrCoeff_timeRows_aux_zero H ρ hz n) (corrCoeff_timeRows_aux_zero H ρ hz (n + 1)) ?_ ?_
  · intro x τ hτ
    have hsl : ContDiffOn ℝ ∞ (fun s ↦ H s x) (Icc a b) :=
      hH.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hd : DifferentiableWithinAt ℝ
        (iteratedDerivWithin n (fun s ↦ H s x) (Icc a b)) (Icc a b) τ :=
      hsl.differentiableOn_iteratedDerivWithin
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top n)) hU τ hτ
    have := hd.hasDerivWithinAt
    rwa [← iteratedDerivWithin_succ] at this
  · intro τ hτ
    exact ((timeRows_recip_aux_slice hab _ hn τ hτ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦ by
        by_contra h; exact hx (corrCoeff_timeRows_aux_zero H ρ hz n τ hτ x h)))
  · intro τ hτ
    exact ((timeRows_recip_aux_slice hab _ hn1 τ hτ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦ by
        by_contra h; exact hx (corrCoeff_timeRows_aux_zero H ρ hz (n + 1) τ hτ x h)))

/-- For a jointly smooth family vanishing outside a fixed closed ball, `τ ↦ ∫ H(τ, x) dx` is smooth
on `[a, b]` and its `n`-th derivative is `∫ ∂ₜ^n H(t, x) dx`. -/
theorem corrCoeff_timeRows_aux_int {a b : ℝ} (H : ℝ → R2 → ℝ)
    (hH : EnvSmooth (Icc a b) H) (ρ : ℝ)
    (hz : ∀ t ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) ρ, H t x = 0) :
    ContDiffOn ℝ ∞ (fun τ ↦ ∫ x, H τ x) (Icc a b) ∧
    ∀ n : ℕ, ∀ t ∈ Icc a b,
      iteratedDerivWithin n (fun τ ↦ ∫ x, H τ x) (Icc a b) t = ∫ x,
        iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t := by
  rcases le_or_gt b a with hba | hab
  · -- `[a, b]` is empty or the point `{a}`, where every derivative within vanishes.
    rcases hba.lt_or_eq with hba | rfl
    · rw [Icc_eq_empty (not_le.2 hba)]
      exact ⟨contDiffOn_empty, fun n t ht ↦ by simp at ht⟩
    rw [Icc_self]
    have hna : ¬AccPt b (𝓟 {b}) := by
      rw [accPt_principal_iff_nhdsWithin, Set.sdiff_self, nhdsWithin_empty]
      exact fun h ↦ h.ne rfl
    refine ⟨fun t ht ↦ ?_, fun n t ht ↦ ?_⟩
    · rw [mem_singleton_iff.1 ht]; exact contDiffWithinAt_singleton
    · rw [mem_singleton_iff.1 ht]
      cases n with
      | zero => simp
      | succ n => simp only [iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt hna,
          integral_zero]
  have hU := uniqueDiffOn_Icc hab
  have hstep := corrCoeff_timeRows_aux_step hab H hH ρ hz
  have hid : ∀ n : ℕ, EqOn (iteratedDerivWithin n (fun τ ↦ ∫ x, H τ x) (Icc a b))
      (fun t ↦ ∫ x, iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t) (Icc a b) := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih ht)]
      exact (hstep n t ht).derivWithin (hU t ht)
  refine ⟨?_, fun n t ht ↦ hid n ht⟩
  have hdiff : ∀ n : ℕ, DifferentiableOn ℝ (fun t ↦
      ∫ x, iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t) (Icc a b) :=
    fun n t ht ↦ (hstep n t ht).differentiableWithinAt
  have hder :
      ∀ n : ℕ,
      EqOn (derivWithin (fun t ↦ ∫ x, iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t) (Icc a b))
      (fun t ↦ ∫ x, iteratedDerivWithin (n + 1) (fun s ↦ H s x) (Icc a b) t) (Icc a b) :=
    fun n t ht ↦ (hstep n t ht).derivWithin (hU t ht)
  have hall : ∀ m : ℕ, ∀ n : ℕ,
      ContDiffOn ℝ m (fun t ↦ ∫ x, iteratedDerivWithin n (fun s ↦ H s x) (Icc a b) t)
      (Icc a b) := by
    intro m
    induction m with
    | zero => intro n; exact contDiffOn_zero.2 (hdiff n).continuousOn
    | succ m ih =>
      intro n
      rw [Nat.cast_succ]
      refine (contDiffOn_succ_iff_derivWithin hU).2 ⟨hdiff n, fun h ↦
          absurd h (WithTop.natCast_ne_top m), ?_⟩
      exact (ih (n + 1)).congr (hder n)
  have h0 : ContDiffOn ℝ ∞ (fun t ↦
      ∫ x, iteratedDerivWithin 0 (fun s ↦ H s x) (Icc a b) t) (Icc a b) :=
    contDiffOn_infty.2 fun m ↦ hall m 0
  simpa using h0

/-- The iterated partial derivatives of a constant function are the constant for the empty word and
zero otherwise. -/
private theorem corrCoeff_timeRows_aux_iconst (c : ℝ) (y : R2) : ∀ w : List (Fin 2),
    iteratedPartialDeriv w (fun _ : R2 ↦ c) y = if w = [] then c else 0
  | [] => by simp [iteratedPartialDeriv_word]
  | i :: w => by rw [Evolution.cnormOn_const_le_aux c i w]; simp

/-- A constant `c` with `|c| ≤ 1` has the mixed time and space rows `μ ^ |w| Θ ^ n` for
`μ, Θ ≥ 1`. -/
theorem corrCoeff_timeRows_aux_constRows {a b : ℝ} (c μ Θ : ℝ) (hc : |c| ≤ 1)
    (hμ : 1 ≤ μ) (hΘ : 1 ≤ Θ)
    (n' : ℕ) (t : ℝ) (w : List (Fin 2)) (y : R2) :
    |iteratedPartialDeriv w (fun _ ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ c) (Icc a b) t) y| ≤
        1 * μ ^ w.length * Θ ^ n' := by
  have h1 : (1 : ℝ) ≤ 1 * μ ^ w.length * Θ ^ n' := by
    rw [one_mul]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hμ) (one_le_pow₀ hΘ)
  have hfun : (fun _ : R2 ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ c) (Icc a b) t) =
      fun _ ↦ if n' = 0 then c else 0 := by
    funext x; rw [iteratedDerivWithin_const]
  rw [hfun, corrCoeff_timeRows_aux_iconst]
  split_ifs <;> first | exact hc.trans h1 | (rw [abs_zero]; exact zero_le_one.trans h1)

/-- The arithmetic of the time rows of the corrector coefficient. For orders `j' ≤ jmax` and `N`
above a threshold, the oscillatory integral bound for `j'` time derivatives of the integral of one
piece packet, which gains `|N l|⁻¹` to the power `2j' + 2 Kexp + 4`, is at most
`Lb ^ j' N ^ (-Kexp) ν GT / T₀` when the constants are at most the gauge `(log N) ^ Cg`. -/
theorem corrCoeff_timeRows_aux_arith (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 80)
    (Kexp jmax : ℕ) (Cg : ℝ)
    (Qt : ℕ → ℝ) (et : ℕ → ℕ) (hQt : ∀ k, 0 ≤ Qt k) (Cω : ℕ → ℝ) (hCω : ∀ n, 0 ≤ Cω n)
    (CPL : ℕ → ℕ → ℝ) (hCPL : ∀ a b, 0 ≤ CPL a b) (cX : ℝ) (hcX : 1 ≤ cX) (T₀ V₁ : ℝ) (hT₀ : 0 < T₀)
    (hV₁ : 0 ≤ V₁) :
    ∃ N₀ : ℝ, ∀ j' ≤ jmax, ∀ (N γ CX P L Lb Ξ₀ MX ν GT ES l : ℝ),
      N₀ ≤ N → Real.exp 1 ≤ N → γ ≤ Real.log N ^ Cg → CX ≤ Real.log N ^ Cg → 0 ≤ γ → 0 ≤ CX →
      1 ≤ P → P ≤ Real.log N ^ Cg → P ^ 2 ≤ L → 1 ≤ L → L ≤ Lb →
      Ξ₀ = cX * (1 + |MX|) → |MX| ≤ (Real.log N ^ Cg) ^ 2 →
      0 ≤ ν → 0 ≤ GT → 0 ≤ ES → ES ≤ GT → 1 ≤ l →
      2 * (|N * l|⁻¹ ^ (2 * j' + 2 * Kexp + 4) *
        (V₁ * ((2 ^ (2 * j' + 2 * Kexp + 4 + 2) * (2 ^ (2 * j' + 2 * Kexp + 4 + 1) * (2 * γ + CX) *
          (Qt (2 * j' + 2 * Kexp + 4 + 1) * (γ + CX) ^ et (2 * j' + 2 * Kexp + 4 + 1)))) ^ (2 * j' +
            2 * Kexp + 4) *
        ∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) * (2 ^ (2 * j' + 2 * Kexp + 4) *
          (ν * l * (Cω a * Real.log N ^ Cω a * Lb ^ a * ES * N ^ (2 * β * a)) * (N ^ (2 * β)) ^
            (2 * j' + 2 * Kexp + 4)) *
          (CPL j' (2 * j' + 2 * Kexp + 4) * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^
            (2 * j' + 2 * Kexp + 4) *
            (rowG cX (j' - 1 + 1) * (L + P ^ 2)) ^ (j' - a)))))) ≤
        Lb ^ j' * N ^ (-(Kexp : ℝ)) * (ν * GT) / T₀ := by
  set a₀ : ℝ := |Cg|
  set Cm : ℝ := 1 + ∑ a ∈ Finset.range (jmax + 1), Cω a with hCm
  have hCm1 : 1 ≤ Cm := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hCω a)
  have hCm0 : 0 ≤ Cm := zero_le_one.trans hCm1
  have hCωle : ∀ a ≤ jmax, Cω a ≤ Cm := fun a ha ↦ by
    have h := Finset.single_le_sum (f := Cω) (fun b _ ↦ hCω b)
        (Finset.mem_range.2 (Nat.lt_succ_of_le ha))
    rw [hCm]; linarith
  set Q₁ : ℕ → ℝ := fun j ↦
      2 ^ (2 * j + 2 * Kexp + 4 + 2) *
      (2 ^ (2 * j + 2 * Kexp + 4 + 1) * 3 *
        (Qt (2 * j + 2 * Kexp + 4 + 1) * 2 ^ et (2 * j + 2 * Kexp + 4 + 1)))
    with hQ₁
  set ρ : ℕ → ℝ := fun j ↦ rowG cX (j - 1 + 1) with hρ
  set W : ℕ → ℝ := fun j ↦ 2 * V₁ * Q₁ j ^ (2 * j + 2 * Kexp + 4) * 2 ^ j *
      (2 ^ (2 * j + 2 * Kexp + 4) * Cm * CPL j (2 * j + 2 * Kexp + 4)
    * (4 * cX) ^ j * (2 * ρ j) ^ j) with hW
  set E : ℕ → ℝ := fun j ↦ a₀ * (1 + (et (2 * j + 2 * Kexp + 4 + 1) : ℝ)) *
      ((2 * j + 2 * Kexp + 4 : ℕ) : ℝ) + Cm + a₀ * 2 * j +
    a₀ * ((2 * j + 2 * Kexp + 4 : ℕ) : ℝ)
  choose N₀f hN₀f using fun j ↦ polylog_absorb (T₀ * W j) (E j) 1 one_pos
  obtain ⟨N₀, hN₀⟩ := corrector_small_aux_unifN N₀f jmax
  refine ⟨N₀, ?_⟩
  intro j' hj' N γ CX P L Lb Ξ₀ MX ν GT ES l hN hNe hγ hCX hγ0 hCX0 hP1 hP hP2 hL1 hLb hΞ₀ hMX hν
      hGT hES0 hES hl
  set Kt : ℕ := 2 * j' + 2 * Kexp + 4 with hKt
  have habs : T₀ * W j' * Real.log N ^ E j' ≤ N ^ (1 : ℝ) := hN₀f j' N ((hN₀ j' hj').trans hN)
  have hNpos : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1 : 1 ≤ N := le_trans (Real.one_le_exp zero_le_one) hNe
  set Lg := Real.log N with hLg
  have hLg1 : 1 ≤ Lg := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hLg0 : 0 ≤ Lg := zero_le_one.trans hLg1
  set Λ : ℝ := Lg ^ a₀ with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow hLg1 (abs_nonneg _)
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hCgΛ : Lg ^ Cg ≤ Λ := Real.rpow_le_rpow_of_exponent_le hLg1 (le_abs_self _)
  have hγ' : γ ≤ Λ := hγ.trans hCgΛ
  have hCX' : CX ≤ Λ := hCX.trans hCgΛ
  have hP' : P ≤ Λ := hP.trans hCgΛ
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have hl0 : 0 < l := lt_of_lt_of_le one_pos hl
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hLb1 : 1 ≤ Lb := hL1.trans hLb
  have hLb0 : 0 ≤ Lb := zero_le_one.trans hLb1
  have hcX0 : 0 ≤ cX := zero_le_one.trans hcX
  have hρ1 : 1 ≤ ρ j' := by simp only [hρ, rowG]; exact one_le_pow₀ hcX
  have hρ0 : 0 ≤ ρ j' := zero_le_one.trans hρ1
  have hCPL0 := hCPL j' Kt
  have hQt0 := hQt (Kt + 1)
  have hMX' : |MX| ≤ Λ ^ 2 := hMX.trans (pow_le_pow_left₀ (Real.rpow_nonneg hLg0 _) hCgΛ 2)
  have hΞ₀le : Ξ₀ ≤ 2 * cX * Λ ^ 2 := by
    rw [hΞ₀]
    have hΛ2 : (1 : ℝ) ≤ Λ ^ 2 := one_le_pow₀ hΛ1
    have h1 : 1 + |MX| ≤ 2 * Λ ^ 2 := by linarith only [hMX', hΛ2]
    calc cX * (1 + |MX|) ≤ cX * (2 * Λ ^ 2) := mul_le_mul_of_nonneg_left h1 hcX0
      _ = 2 * cX * Λ ^ 2 := by ring
  have hΞ₀1 : 1 ≤ Ξ₀ := by
    rw [hΞ₀]; exact one_le_mul_of_one_le_of_one_le hcX (by linarith only [abs_nonneg MX])
  have hNl1 : 1 ≤ N * l * Ξ₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hl) hΞ₀1
  have hphase : ∀ k ≤ j', (1 + N * l * Ξ₀) ^ (j' - k) ≤ (2 * (N * l) * Ξ₀) ^ j' := fun k _ ↦ by
    have h2 : 1 + N * l * Ξ₀ ≤ 2 * (N * l) * Ξ₀ := by linarith only [hNl1]
    exact (pow_le_pow_left₀ (by positivity) h2 _).trans
        (pow_le_pow_right₀ (by linarith only [hNl1]) (Nat.sub_le _ _))
  have hQq : 2 ^ (Kt + 1) * (2 * γ + CX) * (Qt (Kt + 1) * (γ + CX) ^ et (Kt + 1)) ≤
      2 ^ (Kt + 1) * 3 * (Qt (Kt + 1) * 2 ^ et (Kt + 1)) * Λ ^ (1 + (et (Kt + 1) : ℝ)) := by
    have h1 : 2 * γ + CX ≤ 3 * Λ := by linarith only [hγ', hCX']
    have h2 : γ + CX ≤ 2 * Λ := by linarith only [hγ', hCX']
    have h3 : (γ + CX) ^ et (Kt + 1) ≤ (2 * Λ) ^ et (Kt + 1) :=
      pow_le_pow_left₀ (by linarith only [hγ0, hCX0]) h2 _
    have h4 : Λ ^ (1 + (et (Kt + 1) : ℝ)) = Λ * Λ ^ et (Kt + 1) := by
      rw [Real.rpow_add (lt_of_lt_of_le one_pos hΛ1), Real.rpow_one, Real.rpow_natCast]
    calc 2 ^ (Kt + 1) * (2 * γ + CX) * (Qt (Kt + 1) * (γ + CX) ^ et (Kt + 1))
        ≤ 2 ^ (Kt + 1) * (3 * Λ) * (Qt (Kt + 1) * (2 * Λ) ^ et (Kt + 1)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul_of_nonneg_left h3 hQt0)
            (by positivity) (by positivity)
      _ = 2 ^ (Kt + 1) * 3 * (Qt (Kt + 1) * 2 ^ et (Kt + 1)) * Λ ^ (1 + (et (Kt + 1) : ℝ)) := by
        rw [h4, mul_pow]; ring
  have hGeom :
      (2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt (Kt + 1) * (γ + CX) ^ et (Kt + 1)))) ^ Kt ≤
      Q₁ j' ^ Kt * (Λ ^ (1 + (et (Kt + 1) : ℝ))) ^ Kt := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc 2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt (Kt + 1) * (γ + CX) ^ et (Kt + 1)))
        ≤ 2 ^ (Kt + 2) * (2 ^ (Kt + 1) * 3 * (Qt (Kt + 1) * 2 ^ et (Kt + 1)) * Λ ^
          (1 + (et (Kt + 1) : ℝ))) :=
          mul_le_mul_of_nonneg_left hQq (by positivity)
      _ = Q₁ j' * Λ ^ (1 + (et (Kt + 1) : ℝ)) := by simp only [hQ₁, hKt]; ring
  set S : ℝ := 2 ^ Kt * (ν * l) * (Cm * Lg ^ Cm) * GT * N ^ (2 * β * j') * (N ^ (2 * β)) ^
      Kt * CPL j' Kt *
    (2 * (N * l) * Ξ₀) ^ j' * P ^ Kt * ((2 * ρ j') ^ j' * Lb ^ j') with hS
  have hS0 : 0 ≤ S := by positivity
  have hterm : ∀ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) * (2 ^ Kt *
      (ν * l * (Cω a * Lg ^ Cω a * Lb ^ a * ES * N ^ (2 * β * a)) * (N ^ (2 * β)) ^ Kt) *
      (CPL j' Kt * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^ Kt * (ρ j' * (L + P ^ 2)) ^ (j' - a))) ≤
      (j'.choose a : ℝ) * S := by
    intro a ha
    have haj : a ≤ j' := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : Cω a * Lg ^ Cω a ≤ Cm * Lg ^ Cm :=
      mul_le_mul (hCωle a (haj.trans hj'))
        (Real.rpow_le_rpow_of_exponent_le hLg1 (hCωle a (haj.trans hj')))
        (Real.rpow_nonneg hLg0 _) hCm0
    have h2 : N ^ (2 * β * (a : ℝ)) ≤ N ^ (2 * β * (j' : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1
        (mul_le_mul_of_nonneg_left (by exact_mod_cast haj) (by linarith only [hβ0]))
    have h3 := hphase a haj
    have h4 : Lb ^ a * (ρ j' * (L + P ^ 2)) ^ (j' - a) ≤ (2 * ρ j') ^ j' * Lb ^ j' := by
      have h5' : L + P ^ 2 ≤ 2 * Lb := by linarith only [hP2, hLb]
      have h5 : ρ j' * (L + P ^ 2) ≤ 2 * ρ j' * Lb :=
        (mul_le_mul_of_nonneg_left h5' hρ0).trans_eq (by ring)
      have h6 : (ρ j' * (L + P ^ 2)) ^ (j' - a) ≤ (2 * ρ j') ^ (j' - a) * Lb ^ (j' - a) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h5 _
      have h7 : (2 * ρ j') ^ (j' - a) ≤ (2 * ρ j') ^ j' :=
        pow_le_pow_right₀ (by linarith only [hρ1]) (Nat.sub_le _ _)
      calc Lb ^ a * (ρ j' * (L + P ^ 2)) ^ (j' - a) ≤
            Lb ^ a * ((2 * ρ j') ^ (j' - a) * Lb ^ (j' - a)) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = (2 * ρ j') ^ (j' - a) * Lb ^ j' := by
            rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le haj]
        _ ≤ (2 * ρ j') ^ j' * Lb ^ j' := mul_le_mul_of_nonneg_right h7 (by positivity)
    calc 2 ^ Kt *
          (ν * l * (Cω a * Lg ^ Cω a * Lb ^ a * ES * N ^ (2 * β * a)) * (N ^ (2 * β)) ^ Kt) *
          (CPL j' Kt * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^ Kt * (ρ j' * (L + P ^ 2)) ^ (j' - a))
        = 2 ^ Kt * (ν * l) * (Cω a * Lg ^ Cω a) * ES * N ^ (2 * β * a) * (N ^ (2 * β)) ^
          Kt * CPL j' Kt *
          (1 + N * l * Ξ₀) ^ (j' - a) * P ^ Kt *
            (Lb ^ a * (ρ j' * (L + P ^ 2)) ^ (j' - a)) := by ring
      _ ≤ 2 ^ Kt * (ν * l) * (Cm * Lg ^ Cm) * GT * N ^ (2 * β * j') * (N ^ (2 * β)) ^
          Kt * CPL j' Kt *
          (2 * (N * l) * Ξ₀) ^ j' * P ^ Kt * ((2 * ρ j') ^ j' * Lb ^ j') := by gcongr
      _ = S := rfl
  have hSum : (∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) * (2 ^ Kt *
      (ν * l * (Cω a * Lg ^ Cω a * Lb ^ a * ES * N ^ (2 * β * a)) * (N ^ (2 * β)) ^ Kt) *
      (CPL j' Kt * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^ Kt * (ρ j' * (L + P ^ 2)) ^ (j' - a)))) ≤
        2 ^ j' * S := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have : (∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ)) = 2 ^ j' := by
      exact_mod_cast Nat.sum_range_choose j'
    rw [this]
  have hSum0 : 0 ≤ ∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) * (2 ^ Kt *
      (ν * l * (Cω a * Lg ^ Cω a * Lb ^ a * ES * N ^ (2 * β * a)) * (N ^ (2 * β)) ^ Kt) *
      (CPL j' Kt * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^ Kt * (ρ j' * (L + P ^ 2)) ^ (j' - a))) :=
    Finset.sum_nonneg fun a _ ↦ by have := hCω a; positivity
  set S' : ℝ := 2 ^ Kt * (ν * l) * (Cm * Lg ^ Cm) * GT * N ^ (2 * β * j') * (N ^ (2 * β)) ^
      Kt * CPL j' Kt *
    (2 * (N * l) * (2 * cX * Λ ^ 2)) ^ j' * Λ ^ Kt * ((2 * ρ j') ^ j' * Lb ^ j') with hS'
  have hSS' : S ≤ S' := by
    have h1 : (2 * (N * l) * Ξ₀) ^ j' ≤ (2 * (N * l) * (2 * cX * Λ ^ 2)) ^ j' :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hΞ₀le (by positivity)) _
    have h2 : P ^ Kt ≤ Λ ^ Kt := pow_le_pow_left₀ hP0 hP' _
    simp only [hS, hS']
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
        (by positivity)
      (by positivity)) (by positivity)
  have hPL : (Λ ^ (1 + (et (Kt + 1) : ℝ))) ^ Kt * Lg ^ Cm * (Λ ^ 2) ^ j' * Λ ^ Kt = Lg ^ E j' := by
    have hLgpos : 0 < Lg := lt_of_lt_of_le one_pos hLg1
    simp only [hΛ, ← Real.rpow_natCast, ← Real.rpow_mul hLg0, ← Real.rpow_add hLgpos]
    congr 1
  have hNP : N ^ (2 * β * (j' : ℝ)) * (N ^ (2 * β)) ^ Kt * N ^ j' * (N ^ Kt)⁻¹ ≤
      N ^ (-((Kexp : ℝ) + 1)) := by
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_neg hNpos.le,
        ← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hK : ((Kt : ℕ) : ℝ) = 2 * j' + 2 * Kexp + 4 := by rw [hKt]; push_cast; ring
    have hj0 : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ Kexp := Nat.cast_nonneg _
    have hbj : β * (j' : ℝ) ≤ 1 / 80 * j' := mul_le_mul_of_nonneg_right hβ1 hj0
    have hbK : β * (Kexp : ℝ) ≤ 1 / 80 * Kexp := mul_le_mul_of_nonneg_right hβ1 hK0
    rw [hK]; linarith only [hbj, hbK, hβ1, hβ0, hj0, hK0]
  have hLP : l * l ^ j' * (l ^ Kt)⁻¹ ≤ 1 := by
    rw [← pow_succ', ← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ hl (by omega)
  have hQ₁0 : 0 ≤ Q₁ j' := by have := hQt (2 * j' + 2 * Kexp + 4 + 1); simp only [hQ₁]; positivity
  have hCPL0' : 0 ≤ CPL j' (2 * j' + 2 * Kexp + 4) := hCPL j' _
  have hW0 : 0 ≤ W j' := by simp only [hW]; positivity
  have h0a : 0 ≤ W j' * Lg ^ E j' * (ν * GT * Lb ^ j') :=
    mul_nonneg (mul_nonneg hW0 (Real.rpow_nonneg hLg0 _)) (by positivity)
  have hTWL : W j' * Lg ^ E j' * N ^ (-((Kexp : ℝ) + 1)) ≤ N ^ (-(Kexp : ℝ)) / T₀ := by
    rw [le_div_iff₀ hT₀, Real.rpow_one] at *
    have : W j' * Lg ^ E j' * N ^ (-((Kexp : ℝ) + 1)) * T₀ =
        (T₀ * W j' * Lg ^ E j') * N ^ (-((Kexp : ℝ) + 1)) := by ring
    rw [this]
    calc T₀ * W j' * Lg ^ E j' * N ^ (-((Kexp : ℝ) + 1)) ≤ N ^ (1 : ℝ) * N ^ (-((Kexp : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by rw [Real.rpow_one]; exact habs)
            (Real.rpow_nonneg hNpos.le _)
      _ = N ^ (-(Kexp : ℝ)) := by rw [← Real.rpow_add hNpos]; congr 1; ring
  have hNlinv : |N * l|⁻¹ ^ Kt = (N ^ Kt)⁻¹ * (l ^ Kt)⁻¹ := by
    rw [abs_of_pos (mul_pos hNpos hl0), mul_inv, mul_pow, inv_pow, inv_pow]
  calc 2 * (|N * l|⁻¹ ^ Kt * (V₁ * ((2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) *
          (Qt (Kt + 1) * (γ + CX) ^ et (Kt + 1)))) ^ Kt * ∑ a ∈ Finset.range (j' + 1),
            (j'.choose a : ℝ) * (2 ^ Kt *
          (ν * l * (Cω a * Lg ^ Cω a * Lb ^ a * ES * N ^ (2 * β * a)) * (N ^ (2 * β)) ^ Kt) *
          (CPL j' Kt * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^ Kt *
            (ρ j' * (L + P ^ 2)) ^ (j' - a))))))
      ≤ 2 * (((N ^ Kt)⁻¹ * (l ^ Kt)⁻¹) *
        (V₁ * ((Q₁ j' ^ Kt * (Λ ^ (1 + (et (Kt + 1) : ℝ))) ^ Kt) * (2 ^ j' * S)))) := by
        rw [hNlinv]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul hGeom hSum hSum0 (by positivity)) hV₁) (by positivity)) zero_le_two
    _ ≤ 2 * (((N ^ Kt)⁻¹ * (l ^ Kt)⁻¹) *
        (V₁ * ((Q₁ j' ^ Kt * (Λ ^ (1 + (et (Kt + 1) : ℝ))) ^ Kt) * (2 ^ j' * S')))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSS' (by positivity)) (by positivity)) hV₁)
          (by positivity)) zero_le_two
    _ = (W j' * ((Λ ^ (1 + (et (Kt + 1) : ℝ))) ^ Kt * Lg ^ Cm * (Λ ^ 2) ^ j' * Λ ^ Kt)) *
        (ν * GT * Lb ^ j') *
          (N ^ (2 * β * (j' : ℝ)) * (N ^ (2 * β)) ^ Kt * N ^ j' * (N ^ Kt)⁻¹) *
            (l * l ^ j' * (l ^ Kt)⁻¹) := by
        ring
    _ ≤ (W j' * Lg ^ E j') * (ν * GT * Lb ^ j') * N ^ (-((Kexp : ℝ) + 1)) * 1 := by
        rw [hPL]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hNP h0a) hLP (by positivity)
            (mul_nonneg h0a (Real.rpow_nonneg hNpos.le _))
    _ = (W j' * Lg ^ E j' * N ^ (-((Kexp : ℝ) + 1))) * (ν * GT * Lb ^ j') := by ring
    _ ≤ (N ^ (-(Kexp : ℝ)) / T₀) * (ν * GT * Lb ^ j') :=
      mul_le_mul_of_nonneg_right hTWL (by positivity)
    _ = Lb ^ j' * N ^ (-(Kexp : ℝ)) * (ν * GT) / T₀ := by ring

/-- For `j' ≤ i + 1` and `i ≤ m0(β)`, the expansion order `K = 2j' + 3` satisfies `2K + 2 ≤ 2M + 3`,
the condition of the node rows of the shear decomposition. -/
theorem timeRows_shearDecomp_aux_cap {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 80) {j' i : ℕ}
    (hj' : j' ≤ i + 1)
    (hi : i ≤ Nat.floor (1 / (8 * β)) - 10) : 2 * (2 * j' + 3) + 2 ≤
      2 * Nat.ceil (1 / β ^ 2) + 3 := by
  have hiR : (i : ℝ) ≤ 1 / (8 * β) := by
    have h1 : (i : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by exact_mod_cast hi.trans (Nat.sub_le _ _)
    exact h1.trans (Nat.floor_le (by positivity))
  have hjR : (j' : ℝ) ≤ 1 / (8 * β) + 1 := by
    have : (j' : ℝ) ≤ i + 1 := by exact_mod_cast hj'
    linarith
  have hβinv : (80 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ0]; nlinarith
  have hkey : (2 * (2 * j' + 3) + 2 : ℝ) ≤ 2 * (Nat.ceil (1 / β ^ 2) : ℝ) + 3 := by
    have hsq : 1 / β ^ 2 = (1 / β) * (1 / β) := by rw [sq]; field_simp
    have hM : (1 / β) * (1 / β) ≤ (Nat.ceil (1 / β ^ 2) : ℝ) :=
      le_of_eq_of_le hsq.symm (Nat.le_ceil _)
    have hu2 : 80 * (1 / β) ≤ (1 / β) * (1 / β) := by nlinarith [hβinv]
    have h8 : 1 / (8 * β) = (1 / β) / 8 := by field_simp
    rw [h8] at hjR
    linarith [hjR, hM, hu2, hβinv]
  exact_mod_cast hkey

end Layer
end BoussinesqBlowup
