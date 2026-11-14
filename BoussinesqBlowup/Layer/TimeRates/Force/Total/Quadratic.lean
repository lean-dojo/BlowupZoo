/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Kit.ParamLinearOp
import BoussinesqBlowup.Layer.TimeRates.Force.Corrector.RealPacket

public import BoussinesqBlowup.Layer.TimeRates.Force.Leak
import CAS.CEGA

/-!
# Time rates of the quadratic term of the good force

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `time_rates_force_good_quad_aux_pc`: The double phase convolution `phaseConv2 G1 G2 Θ n t` is at
  most `(n + 1)^2 g1 g2 W^n` when `0 ≤ Θ ≤ W`, `1 ≤ W`, `0 ≤ G1 i t ≤ g1 W^i` and `0 ≤ G2 i t ≤ g2
  W^i`.
* `time_rates_force_good_quad_aux_T`: Arithmetic for the quadratic term: the bound on one product of
  two packets of amplitude `E1 ≤ 2 N^(-1+β)`, with `λ = N^(2β)` and `j' ≤ k`, is rewritten as a
  constant times `4 N^(2(-1+β)) N^(2β(2k+1)) L^j'`.
* `time_rates_force_good_quad_aux_fin`: Final arithmetic for the quadratic term.
* `time_rates_force_good_transport_aux_remE`: Derivative bounds for the Taylor remainder `g - jet_Mβ
  g` of a smooth `g` whose `C^k` norms on the ball of radius 2 are at most `Pb^(k+1) E` for `k ≤ Mβ
  + 1`, given the Taylor bound with constant `CT`: the remainder is smooth, and on the ball of
  radius `2ℓ'` its derivatives of order `|v| ≤ m` are at most `CT Pb^(Mβ+2) E (2ℓ')^(Mβ+1)
  (2ℓ')^(-|v|)`.
* `time_rates_force_good_transport_aux_suppT`: Every time derivative of a family whose slices are
  supported in the ball of radius `r` on `[a, b]` is supported in the closed ball of radius `r`.
* `time_rates_force_good_transport_aux_cnmaj`: Monotonicity of the transport bound: `Cn Lr (N Lr (MX
  + 1))^n Σ_a Φr^a A(i2 - a)` grows when `Cn`, `Lr`, `Φr` and the sequence `A` are replaced by
  larger nonnegative values.
* `time_rates_force_good_transport_aux_realSupp`: If all temperature and vorticity coefficients of a
  presentation are supported in the ball of radius `r` on `[a, b]`, so are its realized temperature
  and vorticity.
* `time_rates_force_good_transport_aux_nu`: The vorticity scale of a piece is at least one: `1 ≤ N
  √(κ/A) 2^jp` when `1 ≤ A ≤ G ≤ N` and `κ ≥ 1/G`.
* `time_rates_force_good_transport_aux_gz`: A convolution bound: if `0 ≤ Φ ≤ X` and `0 ≤ A i ≤ W
  Y^i` for `i ≤ i2`, then `Σ_a Φ^a A(i2 - a) ≤ (i2 + 1) W (X + Y)^i2`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The double phase convolution `phaseConv2 G1 G2 Θ n t` is at most `(n + 1)^2 g1 g2 W^n` when
`0 ≤ Θ ≤ W`, `1 ≤ W`, `0 ≤ G1 i t ≤ g1 W^i` and `0 ≤ G2 i t ≤ g2 W^i`. -/
theorem time_rates_force_good_quad_aux_pc (G1 G2 : ℕ → ℝ → ℝ) (Θ g1 g2 W : ℝ) (n : ℕ) (t : ℝ)
    (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hW : 1 ≤ W) (hΘ0 : 0 ≤ Θ) (hΘ : Θ ≤ W)
    (h1 : ∀ i ≤ n, 0 ≤ G1 i t ∧ G1 i t ≤ g1 * W ^ i)
    (h2 : ∀ i ≤ n, 0 ≤ G2 i t ∧ G2 i t ≤ g2 * W ^ i) :
    phaseConv2 G1 G2 Θ n t ≤ ((n : ℝ) + 1) ^ 2 * g1 * g2 * W ^ n := by
  unfold phaseConv2
  have hterm : ∀ i ∈ Finset.range (n + 1), ∀ i' ∈ Finset.range (n + 1 - i),
      G1 i t * G2 i' t * Θ ^ (n - i - i') ≤ g1 * g2 * W ^ n := by
    intro i hi i' hi'
    have hi1 : i ≤ n := by have := Finset.mem_range.mp hi; omega
    have hi2 : i' ≤ n - i := by have := Finset.mem_range.mp hi'; omega
    obtain ⟨_, h11⟩ := h1 i hi1
    obtain ⟨h20, h21⟩ := h2 i' (by omega)
    calc G1 i t * G2 i' t * Θ ^ (n - i - i') ≤ (g1 * W ^ i) * (g2 * W ^ i') * W ^ (n - i - i') := by
          gcongr
      _ = g1 * g2 * W ^ (i + i' + (n - i - i')) := by ring
      _ = g1 * g2 * W ^ n := by rw [show i + i' + (n - i - i') = n by omega]
  calc ∑ i ∈ Finset.range (n + 1), ∑ i' ∈ Finset.range (n + 1 - i),
        G1 i t * G2 i' t * Θ ^ (n - i - i')
      ≤ ∑ i ∈ Finset.range (n + 1), ∑ _ ∈ Finset.range (n + 1 - i), g1 * g2 * W ^ n :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun i' hi' ↦ hterm i hi i' hi'
    _ ≤ ∑ _ ∈ Finset.range (n + 1), ∑ _ ∈ Finset.range (n + 1), g1 * g2 * W ^ n := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.sub_le _ _))) fun _ _ _ ↦ by positivity
    _ = ((n : ℝ) + 1) ^ 2 * g1 * g2 * W ^ n := by cas

/-- Exponent arithmetic for the quadratic term: `k ≤ 1/(8β) - 10` gives `4βk ≤ 1/2 - 40β`. -/
private theorem time_rates_force_good_quad_aux_exp {β : ℝ} {k : ℕ} (hβ : 0 < β)
    (hk : (k : ℝ) ≤ 1 / (8 * β) - 10) :
    4 * β * k ≤ 1 / 2 - 40 * β := by
  have h := mul_le_mul_of_nonneg_left hk hβ.le
  have h8 : β * (1 / (8 * β) - 10) = 1 / 8 - 10 * β := by field_simp
  rw [h8] at h
  linarith

/-- Arithmetic for the quadratic term: the bound on one product of two packets of amplitude
`E1 ≤ 2 N^(-1+β)`, with `λ = N^(2β)` and `j' ≤ k`, is rewritten as a constant times
`4 N^(2(-1+β)) N^(2β(2k+1)) L^j'`. -/
theorem time_rates_force_good_quad_aux_T (N β sq E1 lam L r₁ r₂ Ah bXe Cq PC c₁ c₂ c₃ : ℝ)
    (j' k Lb : ℕ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hj : j' ≤ k) (hsq0 : 0 ≤ sq) (hE0 : 0 ≤ E1)
    (hE : E1 ≤ 2 * N ^ (-1 + β))
    (hlam : lam = N ^ (2 * β)) (hL : 1 ≤ L) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hbXe : 0 ≤ bXe) (hCq : 0 ≤ Cq)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : c₁ * c₂ ≤ c₃)
    (hPC : PC ≤ ((j' : ℝ) + 1) ^ 2 * (N * sq * (c₁ * (Ah * E1))) * (c₂ * (Ah * E1)) *
      (L * r₁ * lam * r₂) ^ j') :
    Cq * bXe * (PC * ((Lb : ℝ) + 1) ^ 3 / N * lam ^ (k + 1)) ≤
      (Cq * bXe * (((k : ℝ) + 1) ^ 2 * Ah ^ 2 * ((Lb : ℝ) + 1) ^ 3) * (r₁ * r₂) ^ k) * (sq * c₃) *
        (4 * (N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1)))) * L ^ j' := by
  have hN0 : 0 < N := by linarith
  have hlam1 : 1 ≤ lam := by rw [hlam]; exact Real.one_le_rpow hN (by positivity)
  have hr1 : 1 ≤ r₁ * r₂ := one_le_mul_of_one_le_of_one_le hr₁ hr₂
  have hc₃ : 0 ≤ c₃ := le_trans (mul_nonneg hc₁ hc₂) hc
  have hE2 : E1 ^ 2 ≤ 4 * N ^ (2 * (-1 + β)) := by
    have h := pow_le_pow_left₀ hE0 hE 2
    have h2 : (2 * N ^ (-1 + β)) ^ 2 = 4 * N ^ (2 * (-1 + β)) := by
      rw [mul_pow, ← Real.rpow_natCast (N ^ (-1 + β)) 2, ← Real.rpow_mul hN0.le]; norm_num; ring_nf
    linarith [h2 ▸ h]
  have hlamk : lam ^ (k + 1) * lam ^ j' ≤ N ^ (2 * β * (2 * k + 1)) := by
    rw [← pow_add]
    calc lam ^ (k + 1 + j') ≤ lam ^ (2 * k + 1) := pow_le_pow_right₀ hlam1 (by omega)
      _ = N ^ (2 * β * (2 * k + 1)) := by
          rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
  have hW : (L * r₁ * lam * r₂) ^ j' = L ^ j' * ((r₁ * r₂) ^ j' * lam ^ j') := by
    rw [mul_pow, mul_pow, mul_pow]; ring
  have hrr : (r₁ * r₂) ^ j' ≤ (r₁ * r₂) ^ k := pow_le_pow_right₀ hr1 hj
  have hjk : ((j' : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
    have : (j' : ℝ) ≤ k := by exact_mod_cast hj
    gcongr
  calc Cq * bXe * (PC * ((Lb : ℝ) + 1) ^ 3 / N * lam ^ (k + 1))
      ≤ Cq * bXe * ((((j' : ℝ) + 1) ^ 2 * (N * sq * (c₁ * (Ah * E1))) * (c₂ * (Ah * E1)) *
          (L * r₁ * lam * r₂) ^ j') * ((Lb : ℝ) + 1) ^ 3 / N * lam ^ (k + 1)) := by
        gcongr
    _ = (Cq * bXe * (((j' : ℝ) + 1) ^ 2 * Ah ^ 2 * ((Lb : ℝ) + 1) ^ 3) * (r₁ * r₂) ^ j') *
        (sq * (c₁ * c₂)) *
          (E1 ^ 2 * (lam ^ (k + 1) * lam ^ j')) * L ^ j' := by grind
    _ ≤ (Cq * bXe * (((k : ℝ) + 1) ^ 2 * Ah ^ 2 * ((Lb : ℝ) + 1) ^ 3) * (r₁ * r₂) ^ k) * (sq * c₃) *
          (4 * N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1))) * L ^ j' := by
        gcongr
    _ = _ := by ring

/-- Final arithmetic for the quadratic term. When `k ≤ 1/(8β) - 10` and the constants satisfy
`1024 Core ≤ N^(1/4)`, the two temperature contributions `T1 + T2` and `4ρ` times the two vorticity
contributions `T3 + T4`, where `ρ ≤ 2G N^(-2β)` is the radius of their support, are each at most
`L^j' N^(-1/4) / 16`. -/
theorem time_rates_force_good_quad_aux_fin (N β sq G Core ρ B₀ X L M : ℝ) (j' k Lb : ℕ)
    (T1 T2 T3 T4 : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β) (hk : (k : ℝ) ≤ 1 / (8 * β) - 10) (hsq0 : 0 ≤ sq)
    (hsqG : sq ≤ G) (hG1 : 1 ≤ G)
    (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M) (hCore : B₀ * (M * (((Lb : ℝ) + 1) * G ^ 3)) ≤ Core)
    (hΨ : 1024 * Core ≤ N ^ (1 / 4 : ℝ))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 2 * G * N ^ (-(2 * β))) (hL : 0 ≤ L)
    (hX : X = 4 * (N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1))))
    (h1 : T1 ≤ B₀ * (sq * M) * X * L ^ j') (h2 : T2 ≤ B₀ * (sq * M) * X * L ^ j')
    (h3 : T3 ≤ B₀ * (sq * (M * (N * sq * Lb))) * X * L ^ j')
    (h4 : T4 ≤ B₀ * (sq * (M * (N * sq * Lb))) * X * L ^ j') :
    T1 + T2 ≤ L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 ∧ 4 * ρ * (T3 + T4) ≤
      L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by
  have hN0 : 0 < N := by linarith
  have hexp := time_rates_force_good_quad_aux_exp hβ hk
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hLb1 : (1 : ℝ) ≤ (Lb : ℝ) + 1 := by linarith
  have hXθ : X ≤ 4 * N ^ (-(3 / 2 : ℝ)) := by
    rw [hX, ← Real.rpow_add hN0]
    exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)) (by norm_num)
  have hsq1 : sq * M ≤ M * (((Lb : ℝ) + 1) * G ^ 3) := by
    have h : sq ≤ ((Lb : ℝ) + 1) * G ^ 3 :=
      calc sq ≤ G := hsqG
        _ = 1 * G ^ 1 := by ring
        _ ≤ ((Lb : ℝ) + 1) * G ^ 3 :=
          mul_le_mul hLb1 (pow_le_pow_right₀ hG1 (by norm_num)) (by positivity) (by positivity)
    calc sq * M = M * sq := by ring
      _ ≤ M * (((Lb : ℝ) + 1) * G ^ 3) := mul_le_mul_of_nonneg_left h hM
  have hθ1 : ∀ {T : ℝ}, T ≤ B₀ * (sq * M) * X * L ^ j' →
      T ≤ Core * (4 * N ^ (-(3 / 2 : ℝ))) * L ^ j' := by
    intro T hT
    refine hT.trans ?_
    calc B₀ * (sq * M) * X * L ^ j' ≤
          B₀ * (M * (((Lb : ℝ) + 1) * G ^ 3)) * (4 * N ^ (-(3 / 2 : ℝ))) * L ^ j' := by
          gcongr
      _ ≤ Core * (4 * N ^ (-(3 / 2 : ℝ))) * L ^ j' := by gcongr
  have h54 : N ^ (1 / 4 : ℝ) * N ^ (-(3 / 2 : ℝ)) ≤ N ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hXω : N ^ (-(2 * β)) * (N * X) ≤ 4 * N ^ (-(1 / 2 : ℝ)) := by
    rw [hX]
    have h : N ^ (-(2 * β)) * (N * (4 * (N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1))))) =
        4 * (N ^ (-(2 * β)) * N ^ (1 : ℝ) * N ^ (2 * (-1 + β)) * N ^ (2 * β * (2 * k + 1))) := by
      cas
    rw [h, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)) (by norm_num)
  have hsq2 : G * (sq * (M * (sq * Lb))) ≤ M * (((Lb : ℝ) + 1) * G ^ 3) := by
    have hLb : (Lb : ℝ) ≤ (Lb : ℝ) + 1 := by linarith
    calc G * (sq * (M * (sq * Lb))) = M * ((sq * sq) * Lb * G) := by ring
      _ ≤ M * ((G * G) * ((Lb : ℝ) + 1) * G) := by gcongr
      _ = M * (((Lb : ℝ) + 1) * G ^ 3) := by ring
  have hω1 : ∀ {T : ℝ}, T ≤ B₀ * (sq * (M * (N * sq * Lb))) * X * L ^ j' →
      ρ * T ≤ Core * (8 * N ^ (-(1 / 2 : ℝ))) * L ^ j' := by
    intro T hT
    calc ρ * T ≤
          ρ * (B₀ * (sq * (M * (N * sq * Lb))) * X * L ^ j') := mul_le_mul_of_nonneg_left hT hρ0
      _ ≤ (2 * G * N ^ (-(2 * β))) * (B₀ * (sq * (M * (N * sq * Lb))) * X * L ^ j') :=
          mul_le_mul_of_nonneg_right hρ (by positivity)
      _ = 2 * (B₀ * (G * (sq * (M * (sq * Lb))))) * (N ^ (-(2 * β)) * (N * X)) * L ^ j' := by ring
      _ ≤ 2 * (B₀ * (M * (((Lb : ℝ) + 1) * G ^ 3))) * (4 * N ^ (-(1 / 2 : ℝ))) * L ^ j' := by gcongr
      _ ≤ 2 * Core * (4 * N ^ (-(1 / 2 : ℝ))) * L ^ j' := by gcongr
      _ = Core * (8 * N ^ (-(1 / 2 : ℝ))) * L ^ j' := by ring
  have h14 : N ^ (1 / 4 : ℝ) * N ^ (-(1 / 2 : ℝ)) = N ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hN0]; norm_num
  constructor
  · calc T1 + T2 ≤ Core * (4 * N ^ (-(3 / 2 : ℝ))) * L ^ j' +
          Core * (4 * N ^ (-(3 / 2 : ℝ))) * L ^ j' :=
          add_le_add (hθ1 h1) (hθ1 h2)
      _ = (1024 * Core) * N ^ (-(3 / 2 : ℝ)) * L ^ j' / 128 := by ring
      _ ≤ N ^ (1 / 4 : ℝ) * N ^ (-(3 / 2 : ℝ)) * L ^ j' / 128 := by gcongr
      _ ≤ N ^ (-(1 / 4 : ℝ)) * L ^ j' / 128 := by gcongr
      _ ≤ L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by
          rw [mul_comm]
          have : 0 ≤ L ^ j' * N ^ (-(1 / 4 : ℝ)) := by positivity
          linarith
  · calc 4 * ρ * (T3 + T4) = 4 * (ρ * T3 + ρ * T4) := by ring
      _ ≤ 4 * (Core * (8 * N ^ (-(1 / 2 : ℝ))) * L ^ j' +
          Core * (8 * N ^ (-(1 / 2 : ℝ))) * L ^ j') := by
          grind
      _ = (1024 * Core) * N ^ (-(1 / 2 : ℝ)) * L ^ j' / 16 := by ring
      _ ≤ N ^ (1 / 4 : ℝ) * N ^ (-(1 / 2 : ℝ)) * L ^ j' / 16 := by gcongr
      _ = L ^ j' * N ^ (-(1 / 4 : ℝ)) / 16 := by rw [h14]; ring

/-- Derivative bounds for the Taylor remainder `g - jet_Mβ g` of a smooth `g` whose `C^k` norms on
the ball of radius 2 are at most `Pb^(k+1) E` for `k ≤ Mβ + 1`, given the Taylor bound with constant
`CT`: the remainder is smooth, and on the ball of radius `2ℓ'` its derivatives of order `|v| ≤ m`
are at most `CT Pb^(Mβ+2) E (2ℓ')^(Mβ+1) (2ℓ')^(-|v|)`. -/
theorem time_rates_force_good_transport_aux_remE (Mβ : ℕ) (CT : ℝ) (hCT0 : 0 ≤ CT)
    (hCT : ∀ (f : R2 → ℝ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ f →
      (∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k f ≤ ENNReal.ofReal A) →
      ∀ w : List (Fin 2), w.length ≤ Mβ + 1 → ∀ y : R2, ‖y‖ ≤ 1 →
        |iteratedPartialDeriv w (fun x ↦ f x - Analysis.taylorTrunc Mβ f x) y| ≤
            CT * A * ‖y‖ ^ (Mβ + 1 - w.length))
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (Pb E : ℝ) (hP1 : 1 ≤ Pb) (hE : 0 ≤ E)
    (hb : ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k g ≤
            ENNReal.ofReal (Pb ^ (k + 1) * E))
    (ℓ' : ℝ) (hℓ0 : 0 < ℓ') (hℓ : 2 * ℓ' ≤ 1) (m : ℕ) (hm : m ≤ Mβ + 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ g x - Analysis.taylorTrunc Mβ g x) ∧
    ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ g x - Analysis.taylorTrunc Mβ g x) y| ≤
        (CT * (Pb ^ (Mβ + 2) * E) * (2 * ℓ') ^ (Mβ + 1)) * ((2 * ℓ')⁻¹) ^ v.length := by
  have hTs : ContDiff ℝ ∞ (Analysis.taylorTrunc Mβ g) := brace_split_aux_taylor Mβ _
  set A : ℝ := Pb ^ (Mβ + 2) * E with hA
  have hA0 : 0 ≤ A := by positivity
  have hbd : ∀ k ≤ Mβ + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k g ≤ ENNReal.ofReal A := by
    intro k hk
    refine (hb k hk).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by omega)) hE
  have hrem := hCT _ A hA0 hg hbd
  refine ⟨hg.sub hTs, fun v hv y hy ↦ ?_⟩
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
  calc |iteratedPartialDeriv v (fun x ↦ g x - Analysis.taylorTrunc Mβ g x) y|
      ≤ CT * A * ‖y‖ ^ (Mβ + 1 - v.length) := h1
    _ ≤ CT * A * ((2 * ℓ') ^ (Mβ + 1) * ((2 * ℓ')⁻¹) ^ v.length) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [hA]; ring

/-- Every time derivative of a family whose slices are supported in the ball of radius `r` on
`[a, b]` is supported in the closed ball of radius `r`. -/
theorem time_rates_force_good_transport_aux_suppT {a b : ℝ} (F : ℝ → R2 → ℝ) (r : ℝ)
    (hF : ∀ s ∈ Icc a b, Function.support (F s) ⊆ Metric.ball (0 : R2) r) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    tsupport (fun y ↦ iteratedDerivWithin n (fun s ↦ F s y) (Icc a b) t) ⊆
      Metric.closedBall (0 : R2) r :=
  time_rates_force_corr_aux_dsupp Metric.isClosed_closedBall (fun s hs _ hx ↦
    Function.notMem_support.mp
    fun h ↦ hx (Metric.ball_subset_closedBall (hF s hs h))) n ht

/-- Monotonicity of the transport bound: `Cn Lr (N Lr (MX + 1))^n Σ_a Φr^a A(i2 - a)` grows when
`Cn`, `Lr`, `Φr` and the sequence `A` are replaced by larger nonnegative values. -/
theorem time_rates_force_good_transport_aux_cnmaj (i2 n : ℕ)
    (Cn C0 Lr Lb N MX Φr Φ : ℝ) (A A' : ℕ → ℝ)
    (hCn0 : 0 ≤ Cn) (hCn : Cn ≤ C0) (hLr0 : 0 ≤ Lr) (hLr : Lr ≤ Lb) (hN : 0 ≤ N) (hMX : 0 ≤ MX)
    (hΦr0 : 0 ≤ Φr)
    (hΦ : Φr ≤ Φ) (hA0 : ∀ i, 0 ≤ A i) (hA : ∀ i, A i ≤ A' i) :
    Cn * Lr * (N * Lr * (MX + 1)) ^ n * ∑ a ∈ Finset.range (i2 + 1), Φr ^ a * A (i2 - a) ≤
      (C0 * Lb * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * A' (i2 - a)) * (N * Lb * (MX + 1)) ^ n := by
  have hC00 : 0 ≤ C0 := hCn0.trans hCn
  have hLb0 : 0 ≤ Lb := hLr0.trans hLr
  have hΦ0 : 0 ≤ Φ := hΦr0.trans hΦ
  have hS0 : 0 ≤ ∑ a ∈ Finset.range (i2 + 1), Φr ^ a * A (i2 - a) :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg hΦr0 a) (hA0 _)
  have hS : ∑ a ∈ Finset.range (i2 + 1), Φr ^ a * A (i2 - a) ≤ ∑ a ∈ Finset.range (i2 + 1),
      Φ ^ a * A' (i2 - a) :=
    Finset.sum_le_sum fun a _ ↦
      mul_le_mul (pow_le_pow_left₀ hΦr0 hΦ a) (hA _) (hA0 _) (pow_nonneg hΦ0 a)
  have hpow : (N * Lr * (MX + 1)) ^ n ≤ (N * Lb * (MX + 1)) ^ n :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg hN hLr0) (by linarith))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLr hN) (by linarith)) n
  have hpow0 : 0 ≤ (N * Lr * (MX + 1)) ^ n :=
    pow_nonneg (mul_nonneg (mul_nonneg hN hLr0) (by linarith)) n
  calc Cn * Lr * (N * Lr * (MX + 1)) ^ n * ∑ a ∈ Finset.range (i2 + 1), Φr ^ a * A (i2 - a)
      ≤ C0 * Lb * (N * Lb * (MX + 1)) ^ n * ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * A' (i2 - a) :=
        mul_le_mul (mul_le_mul (mul_le_mul hCn hLr hLr0 hC00) hpow hpow0
          (mul_nonneg hC00 hLb0)) hS hS0
          (mul_nonneg (mul_nonneg hC00 hLb0) (hpow0.trans hpow))
    _ = _ := by ring

/-- If all temperature and vorticity coefficients of a presentation are supported in the ball of
radius `r` on `[a, b]`, so are its realized temperature and vorticity. -/
theorem time_rates_force_good_transport_aux_realSupp {a b : ℝ} (X : ℝ → R2 → ℝ) (N : ℝ)
    (P : Pres2) (r : ℝ)
    (hsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc a b,
      tsupport (P.th.g l q t) ⊆ Metric.ball (0 : R2) r ∧ tsupport (P.om.g l q t) ⊆
        Metric.ball (0 : R2) r) :
    ∀ s ∈ Icc a b, tsupport (Pres2.realTh X N P s) ⊆ Metric.ball (0 : R2) r ∧
      tsupport (Pres2.realOm X N P s) ⊆ Metric.ball (0 : R2) r := by
  intro s hs
  constructor
  · set S : Set R2 := ⋃ l ∈ Finset.range (P.th.L + 1), ⋃ q : Fin 2, tsupport (P.th.g l q s)
    have hSc : IsClosed S := isClosed_biUnion_finset fun l _ ↦ isClosed_iUnion_of_finite fun q ↦
        isClosed_tsupport _
    have hSb : S ⊆ Metric.ball 0 r := Set.iUnion₂_subset fun l _ ↦ Set.iUnion_subset fun q ↦
        (hsupp l q s hs).1
    refine (closure_minimal ?_ hSc).trans hSb
    intro x hx
    by_contra hxS
    apply hx
    unfold Pres2.realTh
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have hxl : x ∉ tsupport (P.th.g l q s) :=
      fun h ↦ hxS (Set.mem_iUnion₂.2 ⟨l, hl, Set.mem_iUnion.2 ⟨q, h⟩⟩)
    rw [image_eq_zero_of_notMem_tsupport hxl, zero_mul]
  · set S : Set R2 := ⋃ l ∈ Finset.range (P.om.L + 1), ⋃ q : Fin 2, tsupport (P.om.g l q s)
    have hSc : IsClosed S := isClosed_biUnion_finset fun l _ ↦ isClosed_iUnion_of_finite fun q ↦
        isClosed_tsupport _
    have hSb : S ⊆ Metric.ball 0 r := Set.iUnion₂_subset fun l _ ↦ Set.iUnion_subset fun q ↦
        (hsupp l q s hs).2
    refine (closure_minimal ?_ hSc).trans hSb
    intro x hx
    by_contra hxS
    apply hx
    unfold Pres2.realOm
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have hxl : x ∉ tsupport (P.om.g l q s) :=
      fun h ↦ hxS (Set.mem_iUnion₂.2 ⟨l, hl, Set.mem_iUnion.2 ⟨q, h⟩⟩)
    rw [image_eq_zero_of_notMem_tsupport hxl, zero_mul]

/-- The vorticity scale of a piece is at least one: `1 ≤ N √(κ/A) 2^jp` when `1 ≤ A ≤ G ≤ N` and
`κ ≥ 1/G`. -/
theorem time_rates_force_good_transport_aux_nu (N G κ A : ℝ) (jp : ℕ) (hN : 0 < N)
    (hG : 1 ≤ G) (hGN : G ≤ N)
    (hk0 : 0 < κ) (hGk : G⁻¹ ≤ κ) (hA1 : 1 ≤ A) (hAG : A ≤ G) :
    1 ≤ N * Real.sqrt (κ / A) * 2 ^ jp := by
  have hgpos : 0 < G := by linarith
  have h1 : G⁻¹ * G⁻¹ ≤ κ / A := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hGk ((inv_le_inv₀ hgpos (by linarith)).2 hAG) (by positivity) hk0.le
  have h2 : G⁻¹ ≤ Real.sqrt (κ / A) := by
    rw [show G⁻¹ = Real.sqrt (G⁻¹ * G⁻¹) by rw [Real.sqrt_mul_self (by positivity)]]
    exact Real.sqrt_le_sqrt h1
  have h4 : 1 ≤ N * Real.sqrt (κ / A) := by
    calc (1 : ℝ) = G * G⁻¹ := by field_simp
      _ ≤ N * Real.sqrt (κ / A) := mul_le_mul hGN h2 (by positivity) hN.le
  exact one_le_mul_of_one_le_of_one_le h4 (one_le_pow₀ (by norm_num))

/-- A convolution bound: if `0 ≤ Φ ≤ X` and `0 ≤ A i ≤ W Y^i` for `i ≤ i2`, then
`Σ_a Φ^a A(i2 - a) ≤ (i2 + 1) W (X + Y)^i2`. -/
theorem time_rates_force_good_transport_aux_gz (i2 : ℕ) (Φ W X Y : ℝ) (A : ℕ → ℝ)
    (hΦ0 : 0 ≤ Φ) (hΦ : Φ ≤ X)
    (hY0 : 0 ≤ Y) (hW0 : 0 ≤ W) (hA0 : ∀ i, 0 ≤ A i) (hA : ∀ i ≤ i2, A i ≤ W * Y ^ i) :
    ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * A (i2 - a) ≤ ((i2 : ℝ) + 1) * W * (X + Y) ^ i2 := by
  have hX0 : 0 ≤ X := hΦ0.trans hΦ
  have heach : ∀ a ∈ Finset.range (i2 + 1), Φ ^ a * A (i2 - a) ≤ W * (X + Y) ^ i2 := by
    intro a ha
    have ha' : a ≤ i2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    calc Φ ^ a * A (i2 - a) ≤ X ^ a * (W * Y ^ (i2 - a)) :=
          mul_le_mul (pow_le_pow_left₀ hΦ0 hΦ a) (hA _ (Nat.sub_le _ _)) (hA0 _) (pow_nonneg hX0 a)
      _ = W * (X ^ a * Y ^ (i2 - a)) := by ring
      _ ≤ W * ((X + Y) ^ a * (X + Y) ^ (i2 - a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hX0 (by linarith) a)
            (pow_le_pow_left₀ hY0 (by linarith) _) (pow_nonneg hY0 _)
              (pow_nonneg (by linarith) a)) hW0
      _ = W * (X + Y) ^ i2 := by rw [← pow_add]; congr 2; omega
  calc ∑ a ∈ Finset.range (i2 + 1), Φ ^ a * A (i2 - a) ≤ ∑ _ ∈ Finset.range (i2 + 1),
        W * (X + Y) ^ i2 :=
        Finset.sum_le_sum heach
    _ = ((i2 : ℝ) + 1) * W * (X + Y) ^ i2 := by cas

end Layer
end BoussinesqBlowup
