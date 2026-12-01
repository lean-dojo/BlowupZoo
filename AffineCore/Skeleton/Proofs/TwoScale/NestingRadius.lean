/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.TwoScale
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Proofs.TwoScale.NestingTubeBall

/-!
# Lemma 2.5 (b): every core is small and lies in the base strip

Part (b) of the nesting lemma. Under `NestingData`, for `m ≥ 2` the core radius satisfies
`K_m ℓ_m ≤ √C_Σ N_{m-1}^(-47/16) ≤ ℓ_1 / 2`, and for every `m ≥ 1` it satisfies `K_m ℓ_m ≤ 1/4` and
`N_0 K_m ℓ_m < s₀`, which puts every core inside the base strip (`NestingRadiusStatement.proof`).
The bound comes from `K_m ≤ √C_Σ N_{m-1}^(1/16)` and `ℓ_m = N_{m-1}^(-3)`.
-/

public section

namespace AffineCore.TwoScale

namespace NestingRadiusStatement

open BoussinesqBlowup

/-- From `NestingData`, the first frequency satisfies `1 ≤ N1`. -/
private theorem N1_of_data {W : StageWindows} {P : DesignParams} {N1 : ℝ} {I : ℕ → Set ℝ}
    {M Minv : ℕ → ℝ → Mat2} {ζ : ℕ → ℝ → R2} {K σ : ℕ → ℝ}
    (hD : NestingData W P N1 I M Minv ζ K σ) : 1 ≤ N1 := hD.1.1

/-- From `NestingData`, the largeness clause `√C_Σ N1^(-47/16) < ℓ_1 / 2`. -/
private theorem large_of_data {W : StageWindows} {P : DesignParams} {N1 : ℝ} {I : ℕ → Set ℝ}
    {M Minv : ℕ → ℝ → Mat2} {ζ : ℕ → ℝ → R2} {K σ : ℕ → ℝ}
    (hD : NestingData W P N1 I M Minv ζ K σ) :
    Real.sqrt W.CSig * N1 ^ (-(47 : ℝ) / 16) < ell P N1 1 / 2 := by
  obtain ⟨⟨-, h, -, -⟩, -, -, -, -, -, -⟩ := hD
  exact h

/-- From `NestingData`, the frame bound `K_m ≤ √C_Σ N_{m-1}^(1/16)` for `m ≥ 2`. -/
private theorem K_le_of_data {W : StageWindows} {P : DesignParams} {N1 : ℝ} {I : ℕ → Set ℝ}
    {M Minv : ℕ → ℝ → Mat2} {ζ : ℕ → ℝ → R2} {K σ : ℕ → ℝ}
    (hD : NestingData W P N1 I M Minv ζ K σ) {m : ℕ} (hm : 2 ≤ m) :
    K m ≤ Real.sqrt W.CSig * N P N1 (m - 1) ^ ((1 : ℝ) / 16) := by
  obtain ⟨-, -, -, -, -, -, hσ⟩ := hD
  exact (hσ m hm).1.trans (hσ m hm).2

/-- An admissible design has `0 < s₀ < 1`, `4 ≤ C_cell` and `1 ≤ N_0`. -/
private theorem design_of_adm {P : DesignParams} (hP : P.Admissible) :
    0 < P.s0 ∧ P.s0 < 1 ∧ 4 ≤ P.Cell ∧ 1 ≤ P.N0 := by
  refine ⟨hP.s0_pos, hP.s0_lt_one, hP.four_le_Cell, ?_⟩
  have hA : 0 < Real.sqrt P.A0 / 2 :=
    div_pos (Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hP.one_le_A0)) two_pos
  have h : 1 ≤ datumN0 P.A0 := Nat.one_le_ceil_iff.2 hA
  change (1 : ℝ) ≤ (datumN0 P.A0 : ℝ)
  exact_mod_cast h

/-- The first tube radius is `ℓ_1 = s₀ / (C_cell N_0)`. -/
private theorem ell_one (P : DesignParams) (N1 : ℝ) : ell P N1 1 = P.s0 / (P.Cell * P.N0) := rfl

/-- Later tube radii are `ℓ_{k+2} = N_{k+1}^(-3)`. -/
private theorem ell_succ_succ (P : DesignParams) (N1 : ℝ) (k : ℕ) :
    ell P N1 (k + 2) = N P N1 (k + 1) ^ (-(3 : ℝ)) := rfl

/-- The exponent identity `x^(1/16) x^(-3) = x^(-47/16)` for `x > 0`. -/
private theorem rpow_combine {x : ℝ} (hx : 0 < x) :
    x ^ ((1 : ℝ) / 16) * x ^ (-(3 : ℝ)) = x ^ (-(47 : ℝ) / 16) := by
  rw [← Real.rpow_add hx]
  norm_num

/-- If `K ≤ c x^(1/16)` then `K x^(-3) ≤ c x^(-47/16)`, the core radius bound at one stage. -/
private theorem K_mul_ell_le {K c x : ℝ} (hx : 0 < x) (hK : K ≤ c * x ^ ((1 : ℝ) / 16)) :
    K * x ^ (-(3 : ℝ)) ≤ c * x ^ (-(47 : ℝ) / 16) := by
  have hpos : 0 ≤ x ^ (-(3 : ℝ)) := Real.rpow_nonneg hx.le _
  calc K * x ^ (-(3 : ℝ)) ≤ c * x ^ ((1 : ℝ) / 16) * x ^ (-(3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hK hpos
    _ = c * x ^ (-(47 : ℝ) / 16) := by rw [mul_assoc, rpow_combine hx]

/-- The bound `c x^(-47/16)` decreases in `x ≥ 1`, so it is largest at `x = N1`. -/
private theorem bound_antitone {c x y : ℝ} (hc : 0 ≤ c) (hy : 1 ≤ y) (hyx : y ≤ x) :
    c * x ^ (-(47 : ℝ) / 16) ≤ c * y ^ (-(47 : ℝ) / 16) := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos hy) hyx (by norm_num)

/-- The first core: with `0 < s < 1`, `4 ≤ C` and `n ≥ 1`, the radius `s / (C n)` is at most `1/4`
and `n` times it is below `s`. -/
private theorem stage_one_cell {s Cl n : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hCl : 4 ≤ Cl) (hn : 1 ≤ n) :
    s / (Cl * n) ≤ 1 / 4 ∧ n * (s / (Cl * n)) < s := by
  have hCl0 : 0 < Cl := lt_of_lt_of_le (by norm_num) hCl
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have hden : 0 < Cl * n := mul_pos hCl0 hn0
  constructor
  · rw [div_le_iff₀ hden]
    nlinarith
  · have h : n * (s / (Cl * n)) = s / Cl := by grind
    rw [h]
    exact div_lt_self hs (lt_of_lt_of_le (by norm_num) hCl)

end NestingRadiusStatement

open BoussinesqBlowup in
/-- Lemma 2.5 (b). Under valid windows, an admissible design and `NestingData`, each core radius
`K_m ℓ_m` with `m ≥ 2` is at most `√C_Σ N_{m-1}^(-47/16)`, which is at most `ℓ_1 / 2`, and every
core radius with `m ≥ 1` is at most `1/4` with `N_0 K_m ℓ_m < s₀`. -/
theorem NestingRadiusStatement.proof : NestingRadiusStatement := by
  intro W _hW P hP N1 I M Minv ζ K σ hD
  have hN1 := TwoScale.NestingRadiusStatement.N1_of_data hD
  obtain ⟨hs0, hs1, hCl, hN0⟩ := TwoScale.NestingRadiusStatement.design_of_adm hP
  have hc : 0 ≤ Real.sqrt W.CSig := Real.sqrt_nonneg _
  have hfirst : ∀ m : ℕ, 2 ≤ m →
      K m * ell P N1 m ≤ Real.sqrt W.CSig * N P N1 (m - 1) ^ (-(47 : ℝ) / 16) ∧
      Real.sqrt W.CSig * N P N1 (m - 1) ^ (-(47 : ℝ) / 16) ≤ ell P N1 1 / 2 := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have hsub : k + 2 - 1 = k + 1 := by omega
    have hK := TwoScale.NestingRadiusStatement.K_le_of_data hD hm
    rw [hsub] at hK ⊢
    have hpos : 0 < N P N1 (k + 1) :=
      lt_of_lt_of_le one_pos (Construction.Cascade.OrderChoice.one_le_N P hN1 (k + 1) (by omega))
    refine ⟨?_, ?_⟩
    · rw [TwoScale.NestingRadiusStatement.ell_succ_succ]
      exact TwoScale.NestingRadiusStatement.K_mul_ell_le hpos hK
    · exact ((TwoScale.NestingRadiusStatement.bound_antitone hc hN1
        (Construction.Cascade.OrderChoice.N1_le_N P hN1 (Nat.le_add_left 1 k))).trans
        (TwoScale.NestingRadiusStatement.large_of_data hD).le)
  have hone := TwoScale.NestingRadiusStatement.stage_one_cell hs0 hs1 hCl hN0
  rw [← TwoScale.NestingRadiusStatement.ell_one P N1] at hone
  refine ⟨hfirst, ?_⟩
  intro m hm
  rcases Nat.lt_or_ge m 2 with hlt | hge
  · obtain rfl : m = 1 := by omega
    rw [TwoScale.NestingTubeBallStatement.K_one_of_data hD, one_mul]
    exact hone
  · have hle : K m * ell P N1 m ≤ ell P N1 1 / 2 := (hfirst m hge).1.trans (hfirst m hge).2
    have hN0' : 0 ≤ P.N0 := le_trans zero_le_one hN0
    refine ⟨by linarith [hone.1], ?_⟩
    calc P.N0 * (K m * ell P N1 m) ≤ P.N0 * (ell P N1 1 / 2) := mul_le_mul_of_nonneg_left hle hN0'
      _ = P.N0 * ell P N1 1 / 2 := by ring
      _ < P.s0 := by linarith [hone.2]

end AffineCore.TwoScale
