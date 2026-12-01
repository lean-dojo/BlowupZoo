/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.TwoScale
import AffineCore.Skeleton.Proofs.TwoScale.NestingTubeBall
import AffineCore.Skeleton.Construction.OrderChoice

/-!
# Lemma 2.5 (c): later cores fit inside the flat core and cell of earlier layers

Part (c) of the nesting lemma. Under `NestingData`, for `1 ≤ j < m` and `t ∈ I m`, the closed ball
of radius `K_m ℓ_m` lies in the flat core of layer `j` and in its cell `|N_j ⟪ζ_j, x⟫| < s₀`
(`NestingCoreStatement.proof`). So on the core of layer `m` every older layer is exactly linear. The
helpers compare `K_m ℓ_m` of order `N_{m-1}^(-47/16)` with `ℓ_j / 2` and with `s₀ / (N_j |ζ_j|)`,
using the growth `N_{k+2} ≥ N_{k+1}^(Q_2)` of the schedule.
-/

public section

namespace AffineCore.TwoScale

namespace NestingCoreStatement

open BoussinesqBlowup

/-- From `NestingData`, the time windows are nested: `t ∈ I m` gives `t ∈ I j` for `1 ≤ j ≤ m`. -/
private theorem nest_of_data {W : StageWindows} {P : DesignParams} {N1 : ℝ} {I : ℕ → Set ℝ}
    {M Minv : ℕ → ℝ → Mat2} {ζ : ℕ → ℝ → R2} {K σ : ℕ → ℝ}
    (hD : NestingData W P N1 I M Minv ζ K σ) {j m : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) {t : ℝ}
    (ht : t ∈ I m) : t ∈ I j := by
  obtain ⟨-, hnest, -, -, -, -, -⟩ := hD
  exact hnest j m hj hjm ht

/-- The numerical content of `NestingData` in one package: constants `c = √C_Σ ≥ 0` and `z` with
`1 ≤ N1`, the three largeness inequalities, `|ζ_j| ≤ z` on the windows and
`K_{k+2} ≤ c N_{k+1}^(1/16)`. -/
private theorem reals_of_data {W : StageWindows} {P : DesignParams} {N1 : ℝ} {I : ℕ → Set ℝ}
    {M Minv : ℕ → ℝ → Mat2} {ζ : ℕ → ℝ → R2} {K σ : ℕ → ℝ}
    (hD : NestingData W P N1 I M Minv ζ K σ) :
    ∃ c z : ℝ, 0 ≤ c ∧ 1 ≤ N1 ∧
      c * N1 ^ (-(47 : ℝ) / 16) < ell P N1 1 / 2 ∧
      z * c * N1 ^ (-(31 : ℝ) / 16) < P.s0 ∧
      2 * c ^ 2 * N1 ^ ((49 : ℝ) / 16) < N1 ^ ((47 : ℝ) / 16 * (Q P 2 : ℝ)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ t ∈ I j, ‖ζ j t‖ ≤ z) ∧
      (∀ k : ℕ, K (k + 2) ≤ c * N P N1 (k + 1) ^ ((1 : ℝ) / 16)) := by
  obtain ⟨⟨hN1, hlarge1, hlarge2, hlarge3⟩, -, -, hzeta, -, -, hsigma⟩ := hD
  refine ⟨Real.sqrt W.CSig, W.zetaHi, Real.sqrt_nonneg _, hN1, hlarge1, hlarge2, ?_, hzeta, ?_⟩
  · rcases le_or_gt 0 W.CSig with hpos | hneg
    · rwa [Real.sq_sqrt hpos]
    · rw [Real.sqrt_eq_zero'.mpr hneg.le]
      have hN1' : 0 < N1 := lt_of_lt_of_le one_pos hN1
      simpa using Real.rpow_pos_of_pos hN1' _
  · intro k
    have h := hsigma (k + 2) (by omega)
    exact h.1.trans h.2

/-- Every frequency `N_{k+1}` of the schedule is at least `1` when `N1 ≥ 1`. -/
private theorem one_le_N (P : DesignParams) (N1 : ℝ) (h1 : 1 ≤ N1) : ∀ k : ℕ, 1 ≤ N P N1 (k + 1) :=
  fun k ↦ Construction.Cascade.OrderChoice.one_le_N P h1 (k + 1) (by omega)

/-- The schedule is monotone from index one: `N_{j+1} ≤ N_{k+1}` for `j ≤ k`. -/
private theorem N_mono (P : DesignParams) (N1 : ℝ) (h1 : 1 ≤ N1) {j k : ℕ} (hjk : j ≤ k) :
    N P N1 (j + 1) ≤ N P N1 (k + 1) :=
  Construction.Cascade.OrderChoice.N_mono P h1 (by omega) (by omega)

/-- The tower step `N_{k+1}^(Q_2) ≤ N_{k+2}`, from `Q_{k+2} ≥ Q_2`. -/
private theorem N_pow_le (P : DesignParams) (N1 : ℝ) (h1 : 1 ≤ N1) (k : ℕ) :
    N P N1 (k + 1) ^ Q P 2 ≤ N P N1 (k + 2) := by
  change N P N1 (k + 1) ^ Q P 2 ≤ N P N1 (k + 1) ^ Q P (k + 2)
  exact pow_le_pow_right₀ (one_le_N P N1 h1 k) (show P.q0 + 2 ≤ P.q0 + (k + 2) by omega)

/-- The exponent `Q_2 = q₀ + 2` is at least `2`. -/
private theorem two_le_Q_two (P : DesignParams) : (2 : ℝ) ≤ (Q P 2 : ℝ) := by
  have h : 2 ≤ Q P 2 := by change 2 ≤ P.q0 + 2; omega
  exact_mod_cast h

/-- From `K_{k+2} ≤ c N_{k+1}^(1/16)`, the core radius bound `K_{k+2} ℓ_{k+2} ≤ c N_{k+1}^(-47/16)`.
-/
private theorem KL_le (P : DesignParams) (N1 c : ℝ) (K : ℕ → ℝ) (k : ℕ) (hN : 0 < N P N1 (k + 1))
    (hK : K (k + 2) ≤ c * N P N1 (k + 1) ^ ((1 : ℝ) / 16)) :
    K (k + 2) * ell P N1 (k + 2) ≤ c * N P N1 (k + 1) ^ (-(47 : ℝ) / 16) := by
  change K (k + 2) * N P N1 (k + 1) ^ (-(3 : ℝ)) ≤ c * N P N1 (k + 1) ^ (-(47 : ℝ) / 16)
  have hl : 0 ≤ N P N1 (k + 1) ^ (-(3 : ℝ)) := (Real.rpow_pos_of_pos hN _).le
  calc K (k + 2) * N P N1 (k + 1) ^ (-(3 : ℝ))
      ≤ (c * N P N1 (k + 1) ^ ((1 : ℝ) / 16)) * N P N1 (k + 1) ^ (-(3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hK hl
    _ = c * N P N1 (k + 1) ^ (-(47 : ℝ) / 16) := by
        rw [mul_assoc, ← Real.rpow_add hN]
        norm_num

/-- The core radius `K_{k+2} ℓ_{k+2}` is nonnegative when `K_{k+2} ≥ 0`. -/
private theorem KL_nonneg (P : DesignParams) (N1 : ℝ) (K : ℕ → ℝ) (k : ℕ) (hN : 0 < N P N1 (k + 1))
    (hK0 : 0 ≤ K (k + 2)) : 0 ≤ K (k + 2) * ell P N1 (k + 2) := by
  change 0 ≤ K (k + 2) * N P N1 (k + 1) ^ (-(3 : ℝ))
  exact mul_nonneg hK0 (Real.rpow_pos_of_pos hN _).le

/-- The case `j = 1`: the image of a later core under the first frame, of radius
`K_1 K_{k+2} ℓ_{k+2}`, stays below `ℓ_1 / 2`. -/
private theorem core_one (P : DesignParams) (N1 c : ℝ) (K : ℕ → ℝ) (k : ℕ) (hc : 0 ≤ c)
    (h1 : 1 ≤ N1) (hN1 : N1 ≤ N P N1 (k + 1)) (hK1 : K 1 = 1)
    (hKL : K (k + 2) * ell P N1 (k + 2) ≤ c * N P N1 (k + 1) ^ (-(47 : ℝ) / 16))
    (hflat : c * N1 ^ (-(47 : ℝ) / 16) < ell P N1 1 / 2) :
    K 1 * (K (k + 2) * ell P N1 (k + 2)) < ell P N1 1 / 2 := by
  rw [hK1, one_mul]
  have hN1pos : 0 < N1 := lt_of_lt_of_le one_pos h1
  calc K (k + 2) * ell P N1 (k + 2) ≤ c * N P N1 (k + 1) ^ (-(47 : ℝ) / 16) := hKL
    _ ≤ c * N1 ^ (-(47 : ℝ) / 16) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hN1pos hN1 (by norm_num)) hc
    _ < ell P N1 1 / 2 := hflat

/-- The case `j = i + 2 ≥ 2`: `K_{i+2} K_{k+2} ℓ_{k+2} < ℓ_{i+2} / 2`, because
`N_{i+2} ≥ N_{i+1}^(Q_2)` beats the polynomial loss `2 c² N_{i+1}^(49/16)` by the largeness clause.
-/
private theorem core_two (P : DesignParams) (N1 c : ℝ) (K : ℕ → ℝ) (i k : ℕ) (hc : 0 ≤ c)
    (h1 : 1 ≤ N1) (hN1 : N1 ≤ N P N1 (i + 1)) (hpow : N P N1 (i + 1) ^ Q P 2 ≤ N P N1 (i + 2))
    (hmono : N P N1 (i + 2) ≤ N P N1 (k + 1)) (hQ : (2 : ℝ) ≤ (Q P 2 : ℝ))
    (hKi : K (i + 2) ≤ c * N P N1 (i + 1) ^ ((1 : ℝ) / 16))
    (hKL : K (k + 2) * ell P N1 (k + 2) ≤ c * N P N1 (k + 1) ^ (-(47 : ℝ) / 16))
    (hKL0 : 0 ≤ K (k + 2) * ell P N1 (k + 2))
    (hbig : 2 * c ^ 2 * N1 ^ ((49 : ℝ) / 16) < N1 ^ ((47 : ℝ) / 16 * (Q P 2 : ℝ))) :
    K (i + 2) * (K (k + 2) * ell P N1 (k + 2)) < ell P N1 (i + 2) / 2 := by
  set a := N P N1 (i + 1) with ha_def
  set b := N P N1 (k + 1) with hb_def
  have hN1pos : 0 < N1 := lt_of_lt_of_le one_pos h1
  have ha1 : 1 ≤ a := h1.trans hN1
  have ha : 0 < a := lt_of_lt_of_le one_pos ha1
  have haQ : 0 ≤ a ^ Q P 2 := pow_nonneg ha.le _
  have hb : 0 < b :=
    lt_of_lt_of_le (lt_of_lt_of_le ha (le_self_pow₀ ha1 (show P.q0 + 2 ≠ 0 by omega)))
    (hpow.trans hmono)
  change K (i + 2) * (K (k + 2) * ell P N1 (k + 2)) < a ^ (-(3 : ℝ)) / 2
  have step : K (i + 2) * (K (k + 2) * ell P N1 (k + 2))
      ≤ (c * a ^ ((1 : ℝ) / 16)) * (c * b ^ (-(47 : ℝ) / 16)) :=
    mul_le_mul hKi hKL hKL0 (mul_nonneg hc (Real.rpow_nonneg ha.le _))
  refine step.trans_lt ?_
  have hexp : 0 ≤ (47 : ℝ) / 16 * (Q P 2 : ℝ) - (49 : ℝ) / 16 := by nlinarith
  have key1 : 2 * c ^ 2 < N1 ^ ((47 : ℝ) / 16 * (Q P 2 : ℝ) - (49 : ℝ) / 16) := by
    have e : N1 ^ ((47 : ℝ) / 16 * (Q P 2 : ℝ))
        = N1 ^ ((47 : ℝ) / 16 * (Q P 2 : ℝ) - (49 : ℝ) / 16) * N1 ^ ((49 : ℝ) / 16) := by
      rw [← Real.rpow_add hN1pos]
      ring_nf
    rw [e] at hbig
    exact lt_of_mul_lt_mul_right hbig (Real.rpow_pos_of_pos hN1pos _).le
  have key2 : 2 * c ^ 2 < a ^ ((47 : ℝ) / 16 * (Q P 2 : ℝ) - (49 : ℝ) / 16) :=
    key1.trans_le (Real.rpow_le_rpow hN1pos.le hN1 hexp)
  have key3 : 2 * c ^ 2 * a ^ ((49 : ℝ) / 16) < b ^ ((47 : ℝ) / 16) := by
    calc 2 * c ^ 2 * a ^ ((49 : ℝ) / 16)
        < a ^ ((47 : ℝ) / 16 * (Q P 2 : ℝ) - (49 : ℝ) / 16) * a ^ ((49 : ℝ) / 16) :=
          mul_lt_mul_of_pos_right key2 (Real.rpow_pos_of_pos ha _)
      _ = (a ^ Q P 2) ^ ((47 : ℝ) / 16) := by
          rw [← Real.rpow_add ha, sub_add_cancel, mul_comm, Real.rpow_mul ha.le, Real.rpow_natCast]
      _ ≤ (N P N1 (i + 2)) ^ ((47 : ℝ) / 16) := Real.rpow_le_rpow haQ hpow (by norm_num)
      _ ≤ b ^ ((47 : ℝ) / 16) := Real.rpow_le_rpow (haQ.trans hpow) hmono (by norm_num)
  have e1 : a ^ ((1 : ℝ) / 16) = a ^ ((49 : ℝ) / 16) * a ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_add ha]
    norm_num
  have e2 : b ^ (-(47 : ℝ) / 16) = (b ^ ((47 : ℝ) / 16))⁻¹ := by
    rw [← Real.rpow_neg hb.le]
    norm_num
  have hu : 0 < a ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos ha _
  have hv : 0 < b ^ ((47 : ℝ) / 16) := Real.rpow_pos_of_pos hb _
  rw [e1, e2, lt_div_iff₀ two_pos]
  calc c * (a ^ ((49 : ℝ) / 16) * a ^ (-(3 : ℝ))) * (c * (b ^ ((47 : ℝ) / 16))⁻¹) * 2
      = (2 * c ^ 2 * a ^ ((49 : ℝ) / 16)) * (a ^ (-(3 : ℝ)) * (b ^ ((47 : ℝ) / 16))⁻¹) := by ring
    _ < b ^ ((47 : ℝ) / 16) * (a ^ (-(3 : ℝ)) * (b ^ ((47 : ℝ) / 16))⁻¹) :=
        mul_lt_mul_of_pos_right key3 (mul_pos hu (inv_pos.mpr hv))
    _ = a ^ (-(3 : ℝ)) := by grind

/-- The cell inclusion at one stage: from the core radius bound
`K_{k+2} ℓ_{k+2} ≤ c N_{k+1}^(-47/16)`, `N_{j'+1} ≤ N_{k+1}` and `z c N1^(-31/16) < s`, the product
`N_{j'+1} z K_{k+2} ℓ_{k+2}` is below `s`. -/
private theorem cell_bound (P : DesignParams) (N1 c z s : ℝ) (K : ℕ → ℝ) (j' k : ℕ) (hc : 0 ≤ c)
    (hz : 0 ≤ z) (h1 : 1 ≤ N1) (hN1 : N1 ≤ N P N1 (k + 1))
    (hNj : N P N1 (j' + 1) ≤ N P N1 (k + 1))
    (hKL : K (k + 2) * ell P N1 (k + 2) ≤ c * N P N1 (k + 1) ^ (-(47 : ℝ) / 16))
    (hKL0 : 0 ≤ K (k + 2) * ell P N1 (k + 2))
    (hcell : z * c * N1 ^ (-(31 : ℝ) / 16) < s) :
    N P N1 (j' + 1) * (z * (K (k + 2) * ell P N1 (k + 2))) < s := by
  set b := N P N1 (k + 1)
  have hN1pos : 0 < N1 := lt_of_lt_of_le one_pos h1
  have hb : 0 < b := lt_of_lt_of_le hN1pos hN1
  have e : b ^ (-(31 : ℝ) / 16) = b * b ^ (-(47 : ℝ) / 16) := by
    rw [show (-(31 : ℝ) / 16) = 1 + (-(47 : ℝ) / 16) by norm_num, Real.rpow_add hb, Real.rpow_one]
  calc N P N1 (j' + 1) * (z * (K (k + 2) * ell P N1 (k + 2)))
      ≤ b * (z * (c * b ^ (-(47 : ℝ) / 16))) :=
        mul_le_mul hNj (mul_le_mul_of_nonneg_left hKL hz) (mul_nonneg hz hKL0) hb.le
    _ = z * c * b ^ (-(31 : ℝ) / 16) := by rw [e]; ring
    _ ≤ z * c * N1 ^ (-(31 : ℝ) / 16) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hN1pos hN1 (by norm_num))
          (mul_nonneg hz hc)
    _ < s := hcell

end NestingCoreStatement

open BoussinesqBlowup in
/-- Lemma 2.5 (c). Under valid windows, an admissible design and `NestingData`, for `2 ≤ m`,
`1 ≤ j < m` and `t ∈ I m`, the closed ball of radius `K_m ℓ_m` lies in
`flatCore (Minv j t) ℓ_j ∩ cell N_j (ζ j t) s₀`. -/
theorem NestingCoreStatement.proof : NestingCoreStatement := by
  intro W _ P _ N1 I M Minv ζ K σ hD m j hm hj hjm t ht
  obtain ⟨c, z, hc, h1, hflat, hcell, hbig, hzeta, hKσ⟩ :=
    TwoScale.NestingCoreStatement.reals_of_data hD
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have htj : t ∈ I j := TwoScale.NestingCoreStatement.nest_of_data hD hj hjm.le ht
  have hfr := TwoScale.NestingTubeBallStatement.frame_of_data hD (show 1 ≤ k + 2 by omega) ht
  have hfrj := TwoScale.NestingTubeBallStatement.frame_of_data hD hj htj
  have hK1 := TwoScale.NestingTubeBallStatement.K_one_of_data hD
  have hN : ∀ i : ℕ, 1 ≤ N P N1 (i + 1) := TwoScale.NestingCoreStatement.one_le_N P N1 h1
  have hNpos : 0 < N P N1 (k + 1) := lt_of_lt_of_le one_pos (hN k)
  have hN1k : N1 ≤ N P N1 (k + 1) := TwoScale.NestingCoreStatement.N_mono P N1 h1 (Nat.zero_le k)
  have hKL := TwoScale.NestingCoreStatement.KL_le P N1 c K k hNpos (hKσ k)
  have hKL0 := TwoScale.NestingCoreStatement.KL_nonneg P N1 K k hNpos ((norm_nonneg _).trans hfr.1)
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  refine ⟨?_, ?_⟩
  · change ‖Minv j t x‖ < ell P N1 j / 2
    have step : ‖Minv j t x‖ ≤ K j * (K (k + 2) * ell P N1 (k + 2)) :=
      ((Minv j t).le_opNorm x).trans
        (mul_le_mul hfrj.2 hx (norm_nonneg _) ((norm_nonneg _).trans hfrj.2))
    refine step.trans_lt ?_
    rcases Nat.eq_or_lt_of_le hj with hj1 | hj2
    · subst hj1
      exact TwoScale.NestingCoreStatement.core_one P N1 c K k hc h1 hN1k hK1 hKL hflat
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      exact TwoScale.NestingCoreStatement.core_two P N1 c K i k hc h1
        (TwoScale.NestingCoreStatement.N_mono P N1 h1 (Nat.zero_le i))
          (TwoScale.NestingCoreStatement.N_pow_le P N1 h1 i)
        (TwoScale.NestingCoreStatement.N_mono P N1 h1 (show i + 1 ≤ k by omega))
        (TwoScale.NestingCoreStatement.two_le_Q_two P) (hKσ i) hKL hKL0 hbig
  · change |N P N1 j * inner ℝ (ζ j t) x| < P.s0
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hζ := hzeta (j' + 1) hj t htj
    have hz : 0 ≤ z := (norm_nonneg _).trans hζ
    have hNj0 : 0 ≤ N P N1 (j' + 1) := zero_le_one.trans (hN j')
    calc |N P N1 (j' + 1) * inner ℝ (ζ (j' + 1) t) x|
        = N P N1 (j' + 1) * |inner ℝ (ζ (j' + 1) t) x| := by rw [abs_mul, abs_of_nonneg hNj0]
      _ ≤ N P N1 (j' + 1) * (‖ζ (j' + 1) t‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hNj0
      _ ≤ N P N1 (j' + 1) * (z * (K (k + 2) * ell P N1 (k + 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hζ hx (norm_nonneg _) hz) hNj0
      _ < P.s0 :=
          TwoScale.NestingCoreStatement.cell_bound P N1 c z P.s0 K j' k hc hz h1 hN1k
            (TwoScale.NestingCoreStatement.N_mono P N1 h1 (show j' ≤ k by omega)) hKL hKL0 hcell

end AffineCore.TwoScale
