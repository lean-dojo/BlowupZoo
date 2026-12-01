/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Proofs.AmplitudeLowStage

/-!
# Proposition 4.11, row E1: the integrated weights off the diagonal

For `q < j ≤ l`, the weight `ampV l q j` of the integrated gap equation divided by the clock rate
`X_j` is at most `ρ` times the E1 weight `ampE1 q j` (`AngleGapHighStageStatement.proof`). The
weight is written out in the abstract form `V1_7_aV`, each piece is a multiple of a clock quotient,
and the ratio comes out as `ε` times a constant `V1_7_Mcoef` built from the window letters, which is
below `ρ = G^8`.
-/

public section

noncomputable section

namespace AffineCore

open TimeRegularity

namespace AngleGapHighStageStatement

/-- The E1 weight `s_q σ_{q-1} / σ_{j-1}` for `j ≥ q`, zero before. -/
def V1_7_aE1 (s sig : ℕ → ℝ) (q j : ℕ) : ℝ :=
  if q ≤ j then s q * TimeRegularity.clockQuot sig (q - 1) j else 0
/-- The E4 weight `σ_p σ_p / σ_{j-1}` for `j ≥ p + 1`, zero before. -/
def V1_7_aE4 (sig : ℕ → ℝ) (p j : ℕ) : ℝ :=
  if p + 1 ≤ j then sig p * TimeRegularity.clockQuot sig p j else 0
/-- The E7 weight `c_T sHat` for `j ≥ max(p + 1, 2)`. -/
def V1_7_aE7 (cT : ℝ) (s sig : ℕ → ℝ) (p k j : ℕ) : ℝ :=
  if max (p + 1) 2 ≤ j then cT * sHat s sig k j else 0
/-- The sum of the E7 weights of the angles to layers `q` and `q - 1`. -/
private def V1_7_aF3 (cT : ℝ) (s sig : ℕ → ℝ) (p q j : ℕ) : ℝ :=
  V1_7_aE7 cT s sig p q j + V1_7_aE7 cT s sig p (q - 1) j

/-- The weight of the top term of the gap equation, a sum of three products of sizes and weights. -/
def V1_7_aTop (s sig : ℕ → ℝ) (T1 TOm0 : ℝ) (q j : ℕ) : ℝ :=
  ∑ i : Fin 3, (∏ i' ∈ Finset.univ.erase i, ![TOm0, T1, T1] i') * ![V1_7_aE4 sig (q - 1),
    V1_7_aE1 s sig q, V1_7_aE1 s sig q] i j

/-- The weight of the term of an older layer `p` in the gap equation. -/
private def V1_7_aOld (cT : ℝ) (s sig : ℕ → ℝ) (T1 : ℝ) (TOm T3 : ℕ → ℝ) (p q j : ℕ) : ℝ :=
  ∑ i : Fin 3, (∏ i' ∈ Finset.univ.erase i, ![TOm p, T1, T3 p] i') *
    ![V1_7_aE4 sig p, V1_7_aE1 s sig q, V1_7_aF3 cT s sig p q] i j

/-- The total weight: the top term plus the older layers `1 ≤ p ≤ q - 2`. -/
def V1_7_aV (cT : ℝ) (s sig : ℕ → ℝ) (T1 TOm0 : ℝ) (TOm T3 : ℕ → ℝ) (q j : ℕ) : ℝ :=
  V1_7_aTop s sig T1 TOm0 q j + ∑ p ∈ Finset.Icc 1 (q - 2), V1_7_aOld cT s sig T1 TOm T3 p q j

/-- Expansion of the three-term sum of products `∑_i (∏_{i' ≠ i} a_{i'}) x_i`. -/
theorem V1_7_sum3_erase (a b c : ℝ) (x y z : ℕ → ℝ) (j : ℕ) :
    ∑ i : Fin 3, (∏ i' ∈ Finset.univ.erase i, ![a, b, c] i') * ![x, y, z] i j =
      b * c * x j + a * c * y j + a * b * z j := by
  have h0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have h2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  simp only [Fin.sum_univ_three, h0, h1, h2]
  rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]

/-- A clock quotient factors through any intermediate stage: `σ_p/σ_{j-1} = (σ_p/σ_m)(σ_m/σ_{j-1})`.
-/
private theorem V1_7_kap_factor (sig : ℕ → ℝ) (hsig : ∀ i, 0 < sig i) (p m j : ℕ) :
    TimeRegularity.clockQuot sig p j = sig p / sig m * TimeRegularity.clockQuot sig m j := by
  unfold TimeRegularity.clockQuot
  have := (hsig m).ne'
  field_simp

/-- Off the diagonal the top weight is `(T1² σ_{q-1} + 2 T_Ω T1 s_q)` times the clock quotient. -/
private theorem V1_7_aTop_high (s sig : ℕ → ℝ) (T1 TOm0 : ℝ) {q j : ℕ} (hq : 2 ≤ q) (hqj : q < j) :
    V1_7_aTop s sig T1 TOm0 q j = (T1 * T1 * sig (q - 1) + 2 * (TOm0 * T1 * s q)) *
      TimeRegularity.clockQuot sig (q - 1) j := by
  unfold V1_7_aTop
  rw [V1_7_sum3_erase]
  unfold V1_7_aE4 V1_7_aE1
  rw [show q - 1 + 1 = q by omega, ite_eq_left (by omega), ite_eq_left (by omega)]
  ring

/-- Off the diagonal the weight of layer `p` is the explicit combination of clock quotients. -/
private theorem V1_7_aOld_high (cT : ℝ) (s sig : ℕ → ℝ) (T1 : ℝ) (TOm T3 : ℕ → ℝ)
    {p q j : ℕ} (hp : 1 ≤ p)
    (hpq : p + 2 ≤ q) (hqj : q < j) :
    V1_7_aOld cT s sig T1 TOm T3 p q j =
      T1 * T3 p * (sig p * TimeRegularity.clockQuot sig p j) +
        TOm p * T3 p * (s q * TimeRegularity.clockQuot sig (q - 1) j) +
        TOm p * T1 * (cT * (s q * TimeRegularity.clockQuot sig (q - 1) j) +
          cT * (s (q - 1) * TimeRegularity.clockQuot sig (q - 2) j)) := by
  unfold V1_7_aOld
  rw [V1_7_sum3_erase]
  unfold V1_7_aF3 V1_7_aE7 V1_7_aE4 V1_7_aE1 sHat
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega),
    min_eq_right (by omega : q ≤ j), min_eq_right (by omega : q - 1 ≤ j), show q - 1 - 1 =
      q - 2 by omega]

/-- The constant that bounds the weight off the diagonal, in terms of the bounds `c1`, `c2`, `c3` on
the sizes. -/
def V1_7_Mhigh (cT : ℝ) (s sig : ℕ → ℝ) (c1 c2 c3 : ℝ) (q : ℕ) : ℝ :=
  (c1 ^ 2 + 2 * c1 * c2) * (s q * sig (q - 1)) +
    ∑ p ∈ Finset.Icc 1 (q - 2), (c1 * c3 * (s (p + 1) * sig p ^ 2 / sig (q - 1)) +
      c2 * c3 * (sig p * s (p + 1)) +
        c1 * c2 * cT * (sig p * (s q + s (q - 1) * sig (q - 2) / sig (q - 1))))

/-- Off the diagonal, `ampV` is at most `V1_7_Mhigh` times the clock quotient, given the size
bounds. -/
private theorem V1_7_aV_high_le_M {cT : ℝ} {s sig : ℕ → ℝ} {T1 TOm0 : ℝ} {TOm T3 : ℕ → ℝ}
    {c1 c2 c3 : ℝ} {q j : ℕ}
    (hq : 2 ≤ q) (hqj : q < j) (hsig : ∀ i, 0 < sig i) (hs : ∀ i, 0 ≤ s i) (hcT : 0 ≤ cT)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hT1 : 0 ≤ T1) (hT1le : T1 ≤ c1 * s q) (hTOm0le : TOm0 ≤ c2 * sig (q - 1))
    (hTOm : ∀ p, 1 ≤ p → p + 2 ≤ q → 0 ≤ TOm p ∧ TOm p ≤ c2 * sig p)
    (hT3 : ∀ p, 1 ≤ p → p + 2 ≤ q → 0 ≤ T3 p ∧ T3 p ≤ c3 * s (p + 1)) :
    V1_7_aV cT s sig T1 TOm0 TOm T3 q j ≤
      V1_7_Mhigh cT s sig c1 c2 c3 q * (s q * TimeRegularity.clockQuot sig (q - 1) j) := by
  have hk0 : 0 ≤ TimeRegularity.clockQuot sig (q - 1) j := div_nonneg (hsig _).le (hsig _).le
  have htau : 0 ≤ s q * TimeRegularity.clockQuot sig (q - 1) j := mul_nonneg (hs q) hk0
  unfold V1_7_aV V1_7_Mhigh
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ?_ (Finset.sum_le_sum fun p hp ↦ ?_)
  · rw [V1_7_aTop_high s sig T1 TOm0 hq hqj]
    have h1 : T1 * T1 * sig (q - 1) ≤ c1 ^ 2 * (s q * sig (q - 1)) * s q := by
      calc T1 * T1 * sig (q - 1) ≤ (c1 * s q) * (c1 * s q) * sig (q - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hT1le hT1le hT1 (mul_nonneg hc1 (hs q))) (hsig _).le
        _ = c1 ^ 2 * (s q * sig (q - 1)) * s q := by ring
    have h2 : TOm0 * T1 * s q ≤ c2 * sig (q - 1) * (c1 * s q) * s q :=
      mul_le_mul_of_nonneg_right (mul_le_mul hTOm0le hT1le hT1 (mul_nonneg hc2 (hsig _).le)) (hs q)
    calc (T1 * T1 * sig (q - 1) + 2 * (TOm0 * T1 * s q)) * TimeRegularity.clockQuot sig (q - 1) j
        ≤ (c1 ^ 2 * (s q * sig (q - 1)) * s q + 2 * (c2 * sig (q - 1) * (c1 * s q) * s q)) *
          TimeRegularity.clockQuot sig (q - 1) j :=
          mul_le_mul_of_nonneg_right
            (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))) hk0
      _ = (c1 ^ 2 + 2 * c1 * c2) * (s q * sig (q - 1)) *
          (s q * TimeRegularity.clockQuot sig (q - 1) j) := by ring
  · obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.1 hp
    have hpq : p + 2 ≤ q := by omega
    obtain ⟨_, hTOmp⟩ := hTOm p hp1 hpq
    obtain ⟨hT3p0, hT3p⟩ := hT3 p hp1 hpq
    rw [V1_7_aOld_high cT s sig T1 TOm T3 hp1 hpq hqj, V1_7_kap_factor sig hsig p (q - 1) j,
      V1_7_kap_factor sig hsig (q - 2) (q - 1) j]
    have hA : T1 * T3 p * (sig p * (sig p / sig (q - 1) * TimeRegularity.clockQuot sig (q - 1) j)) ≤
        c1 * c3 * (s (p + 1) * sig p ^ 2 / sig (q - 1)) *
          (s q * TimeRegularity.clockQuot sig (q - 1) j) := by
      calc T1 * T3 p * (sig p * (sig p / sig (q - 1) * TimeRegularity.clockQuot sig (q - 1) j))
          ≤ (c1 * s q) * (c3 * s (p + 1)) *
            (sig p * (sig p / sig (q - 1) * TimeRegularity.clockQuot sig (q - 1) j)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hT1le hT3p hT3p0 (mul_nonneg hc1 (hs q)))
              (mul_nonneg (hsig p).le (mul_nonneg (div_nonneg (hsig p).le (hsig _).le) hk0))
        _ = c1 * c3 * (s (p + 1) * sig p ^ 2 / sig (q - 1)) *
            (s q * TimeRegularity.clockQuot sig (q - 1) j) := by ring
    have hB : TOm p * T3 p * (s q * TimeRegularity.clockQuot sig (q - 1) j) ≤
        c2 * c3 * (sig p * s (p + 1)) * (s q * TimeRegularity.clockQuot sig (q - 1) j) := by
      calc TOm p * T3 p * (s q * TimeRegularity.clockQuot sig (q - 1) j) ≤
            (c2 * sig p) * (c3 * s (p + 1)) * (s q * TimeRegularity.clockQuot sig (q - 1) j) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hTOmp hT3p hT3p0 (mul_nonneg hc2 (hsig p).le)) htau
        _ = c2 * c3 * (sig p * s (p + 1)) *
            (s q * TimeRegularity.clockQuot sig (q - 1) j) := by ring
    have hC : TOm p * T1 * (cT * (s q * TimeRegularity.clockQuot sig (q - 1) j) +
          cT * (s (q - 1) * (sig (q - 2) / sig (q - 1) * TimeRegularity.clockQuot sig (q - 1) j))) ≤
        c1 * c2 * cT * (sig p * (s q + s (q - 1) * sig (q - 2) / sig (q - 1))) *
          (s q * TimeRegularity.clockQuot sig (q - 1) j) := by
      have hin : 0 ≤ cT * (s q * TimeRegularity.clockQuot sig (q - 1) j) +
          cT * (s (q - 1) * (sig (q - 2) / sig (q - 1) * TimeRegularity.clockQuot sig (q - 1) j)) :=
        add_nonneg (mul_nonneg hcT htau)
          (mul_nonneg hcT (mul_nonneg (hs _) (mul_nonneg (div_nonneg (hsig _).le (hsig _).le) hk0)))
      calc TOm p * T1 * (cT * (s q * TimeRegularity.clockQuot sig (q - 1) j) +
            cT * (s (q - 1) * (sig (q - 2) / sig (q - 1) * TimeRegularity.clockQuot sig (q - 1) j)))
          ≤ (c2 * sig p) * (c1 * s q) * (cT * (s q * TimeRegularity.clockQuot sig (q - 1) j) +
            cT * (s (q - 1) *
                (sig (q - 2) / sig (q - 1) * TimeRegularity.clockQuot sig (q - 1) j))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hTOmp hT1le hT1 (mul_nonneg hc2 (hsig p).le)) hin
        _ = c1 * c2 * cT * (sig p * (s q + s (q - 1) * sig (q - 2) / sig (q - 1))) *
            (s q * TimeRegularity.clockQuot sig (q - 1) j) := by
            ring
    calc _ ≤ _ := add_le_add (add_le_add hA hB) hC
      _ = _ := by ring

/-- `V1_7_Mhigh` is at most `ε` times a constant times `X_q`, using `s_k σ_{k-1} ≤ (1 + ε) Γ_k` and
`σ_i ≤ ε σ_{i+1}`. -/
private theorem V1_7_Mhigh_le {cT : ℝ} {s sig Gam : ℕ → ℝ} {c1 c2 c3 eps : ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hsig : ∀ i, 0 < sig i) (hs : ∀ i, 0 ≤ s i) (hGam : ∀ i, 0 ≤ Gam i) (hcT : 0 ≤ cT)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (h_ssig : ∀ k, 2 ≤ k → s k * sig (k - 1) ≤ (1 + eps) * Gam k)
    (h_sigratio : ∀ i, sig i ≤ eps * sig (i + 1))
    (h_Gamratio : ∀ k, 1 ≤ k → Gam k ≤ eps * Gam (k + 1))
    (h_sigsum : ∀ m, ∑ p ∈ Finset.Icc 1 m, sig p ≤ (1 + eps) * sig m)
    (h_sigs : ∀ q, 3 ≤ q → ∑ p ∈ Finset.Icc 1 (q - 2), sig p * s (p + 1) ≤
      (1 + eps) * (s (q - 1) * sig (q - 2)))
    (h_ssig2 : ∀ q, 3 ≤ q →
      ∑ p ∈ Finset.Icc 1 (q - 2), s (p + 1) * sig p ^ 2 ≤
        (1 + eps) * (s (q - 1) * sig (q - 2) ^ 2)) :
    V1_7_Mhigh cT s sig c1 c2 c3 q ≤
      (2 * (c1 ^ 2 + 2 * c1 * c2) + 4 * (c1 * c3 + c2 * c3) + 8 * (c1 * c2 * cT)) * Gam q := by
  have hG : 0 ≤ Gam q := hGam q
  have h0 : (c1 ^ 2 + 2 * c1 * c2) * (s q * sig (q - 1)) ≤ 2 * (c1 ^ 2 + 2 * c1 * c2) * Gam q := by
    have h := h_ssig q hq
    have hc : 0 ≤ c1 ^ 2 + 2 * c1 * c2 := by positivity
    calc (c1 ^ 2 + 2 * c1 * c2) * (s q * sig (q - 1)) ≤
          (c1 ^ 2 + 2 * c1 * c2) * ((1 + eps) * Gam q) :=
          mul_le_mul_of_nonneg_left h hc
      _ ≤ (c1 ^ 2 + 2 * c1 * c2) * (2 * Gam q) := by gcongr; linarith
      _ = 2 * (c1 ^ 2 + 2 * c1 * c2) * Gam q := by ring
  unfold V1_7_Mhigh
  rcases Nat.lt_or_ge q 3 with hq2 | hq3
  · have : Finset.Icc 1 (q - 2) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty, add_zero]
    nlinarith [mul_nonneg (mul_nonneg hc1 hc3) hG, mul_nonneg (mul_nonneg hc2 hc3) hG,
      mul_nonneg (mul_nonneg (mul_nonneg hc1 hc2) hcT) hG]
  · have hq1 : q - 2 + 1 = q - 1 := by omega
    have hσ := hsig (q - 1)
    have hr : sig (q - 2) ≤ eps * sig (q - 1) := by have := h_sigratio (q - 2); rwa [hq1] at this
    have hu : s (q - 1) * sig (q - 2) ≤ (1 + eps) * Gam (q - 1) := by grind
    have hv : s q * sig (q - 1) ≤ (1 + eps) * Gam q := h_ssig q hq
    have hGq : Gam (q - 1) ≤ eps * Gam q := by
      have := h_Gamratio (q - 1) (by omega); rwa [show q - 1 + 1 = q by omega] at this
    have hG1 : 0 ≤ Gam (q - 1) := hGam _
    have hu0 : 0 ≤ s (q - 1) * sig (q - 2) := mul_nonneg (hs _) (hsig _).le
    have hsum : ∑ p ∈ Finset.Icc 1 (q - 2), (c1 * c3 * (s (p + 1) * sig p ^ 2 / sig (q - 1)) +
          c2 * c3 * (sig p * s (p + 1)) +
            c1 * c2 * cT * (sig p * (s q + s (q - 1) * sig (q - 2) / sig (q - 1))))
        = c1 * c3 * ((∑ p ∈ Finset.Icc 1 (q - 2), s (p + 1) * sig p ^ 2) / sig (q - 1)) +
          c2 * c3 * (∑ p ∈ Finset.Icc 1 (q - 2), sig p * s (p + 1)) +
          c1 * c2 * cT * ((∑ p ∈ Finset.Icc 1 (q - 2), sig p) *
            (s q + s (q - 1) * sig (q - 2) / sig (q - 1))) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum,
        Finset.sum_div, Finset.sum_mul]
    rw [hsum]
    have h1e : 0 ≤ 1 + eps := by linarith
    have h4 : (1 + eps) ^ 2 * eps ^ 2 ≤ 4 := by
      have ha : (1 + eps) ^ 2 ≤ 4 := by nlinarith
      have hb : eps ^ 2 ≤ 1 := by nlinarith
      calc (1 + eps) ^ 2 * eps ^ 2 ≤ 4 * 1 := mul_le_mul ha hb (by positivity) (by norm_num)
        _ = 4 := by ring
    have h4' : (1 + eps) ^ 2 * eps ≤ 4 := by
      have ha : (1 + eps) ^ 2 ≤ 4 := by nlinarith
      calc (1 + eps) ^ 2 * eps ≤ 4 * 1 := mul_le_mul ha he1 he0 (by norm_num)
        _ = 4 := by ring
    have hA : (∑ p ∈ Finset.Icc 1 (q - 2), s (p + 1) * sig p ^ 2) / sig (q - 1) ≤ 4 * Gam q := by
      rw [div_le_iff₀ hσ]
      calc ∑ p ∈ Finset.Icc 1 (q - 2), s (p + 1) * sig p ^ 2 ≤
            (1 + eps) * (s (q - 1) * sig (q - 2) ^ 2) := h_ssig2 q hq3
        _ = (1 + eps) * (s (q - 1) * sig (q - 2)) * sig (q - 2) := by ring
        _ ≤ (1 + eps) * ((1 + eps) * Gam (q - 1)) * (eps * sig (q - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu h1e) hr (hsig _).le
              (mul_nonneg h1e (mul_nonneg h1e hG1))
        _ ≤ (1 + eps) * ((1 + eps) * (eps * Gam q)) * (eps * sig (q - 1)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGq h1e) h1e)
              (mul_nonneg he0 hσ.le)
        _ = ((1 + eps) ^ 2 * eps ^ 2) * (Gam q * sig (q - 1)) := by ring
        _ ≤ 4 * (Gam q * sig (q - 1)) := mul_le_mul_of_nonneg_right h4 (mul_nonneg hG hσ.le)
        _ = 4 * Gam q * sig (q - 1) := by ring
    have hB : ∑ p ∈ Finset.Icc 1 (q - 2), sig p * s (p + 1) ≤ 4 * Gam q := by
      calc ∑ p ∈ Finset.Icc 1 (q - 2), sig p * s (p + 1) ≤
            (1 + eps) * (s (q - 1) * sig (q - 2)) := h_sigs q hq3
        _ ≤ (1 + eps) * ((1 + eps) * Gam (q - 1)) := mul_le_mul_of_nonneg_left hu h1e
        _ ≤ (1 + eps) * ((1 + eps) * (eps * Gam q)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGq h1e) h1e
        _ = ((1 + eps) ^ 2 * eps) * Gam q := by ring
        _ ≤ 4 * Gam q := mul_le_mul_of_nonneg_right h4' hG
    have hC : (∑ p ∈ Finset.Icc 1 (q - 2), sig p) * (s q + s (q - 1) * sig (q - 2) / sig (q - 1)) ≤
        8 * Gam q := by
      have hw0 : 0 ≤ s q + s (q - 1) * sig (q - 2) / sig (q - 1) :=
        add_nonneg (hs q) (div_nonneg hu0 hσ.le)
      calc (∑ p ∈ Finset.Icc 1 (q - 2), sig p) * (s q + s (q - 1) * sig (q - 2) / sig (q - 1))
          ≤ ((1 + eps) * (eps * sig (q - 1))) * (s q + s (q - 1) * sig (q - 2) / sig (q - 1)) :=
            mul_le_mul_of_nonneg_right
              ((h_sigsum (q - 2)).trans (mul_le_mul_of_nonneg_left hr h1e)) hw0
        _ = (1 + eps) * eps * (s q * sig (q - 1) +
            sig (q - 1) * (s (q - 1) * sig (q - 2) / sig (q - 1))) := by
            linarith
        _ = (1 + eps) * eps * (s q * sig (q - 1) + s (q - 1) * sig (q - 2)) := by grind
        _ ≤ (1 + eps) * eps * ((1 + eps) * Gam q + (1 + eps) * (eps * Gam q)) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg h1e he0)
            exact add_le_add hv (hu.trans (mul_le_mul_of_nonneg_left hGq h1e))
        _ = ((1 + eps) ^ 2 * eps) * Gam q + ((1 + eps) ^ 2 * eps ^ 2) * Gam q := by ring
        _ ≤ 4 * Gam q + 4 * Gam q :=
            add_le_add (mul_le_mul_of_nonneg_right h4' hG) (mul_le_mul_of_nonneg_right h4 hG)
        _ = 8 * Gam q := by ring
    have hA' := mul_le_mul_of_nonneg_left hA (mul_nonneg hc1 hc3)
    have hB' := mul_le_mul_of_nonneg_left hB (mul_nonneg hc2 hc3)
    have hC' := mul_le_mul_of_nonneg_left hC (mul_nonneg (mul_nonneg hc1 hc2) hcT)
    nlinarith

/-- The tilt sizes from `k` on sum to at most `(1 + ε) s_k`. -/
private theorem V1_7_s_sum_le (run : MasterRun) (H : run.Facts) (k m : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (m + 1), (if k ≤ j then run.s j else 0) ≤ (1 + run.eps) * run.s k := by
  rw [← Finset.sum_filter]
  have hfil : (Finset.range (m + 1)).filter (fun j ↦ k ≤ j) = Finset.Icc k m := by grind
  rw [hfil]
  rcases Nat.lt_or_ge m k with hmk | hkm
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (by linarith [H.eps_nonneg]) (H.s_nonneg k)
  · rw [← Finset.insert_Icc_add_one_left_eq_Icc hkm, Finset.sum_insert (by simp)]
    have := H.s_tail_le k m hk
    linarith

/-- The size `T1 l q` is at most `(C_ϑ + 1 + 2ε) s_q`. -/
private theorem V1_7_T1_le (run : MasterRun) (H : run.Facts) {l q : ℕ} (hq : 1 ≤ q) :
    run.T1 l q ≤ (run.W.Cvth + (1 + 2 * run.eps)) * run.s q := by
  have hs := H.s_nonneg q
  have he := H.eps_nonneg
  have hsum : ∑ j ∈ Finset.range (l + 1), run.ampE1 q j =
      run.s q * ∑ j ∈ Finset.range (l + 1),
        (if q - 1 + 1 ≤ j then clockQuot run.sig (q - 1) j else 0) := by
    rw [Finset.mul_sum, Nat.sub_add_cancel hq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold MasterRun.ampE1
    split_ifs <;> simp
  unfold MasterRun.T1 hatS
  rw [Ladder.ampSum_ofFn, hsum]
  refine max_le ?_ ?_
  · nlinarith [run.Cvth_nonneg H]
  · calc run.s q * ∑ j ∈ Finset.range (l + 1), (if q - 1 + 1 ≤
        j then clockQuot run.sig (q - 1) j else 0)
        ≤ run.s q * (1 + 2 * run.eps) := mul_le_mul_of_nonneg_left (H.kap_sum_le (q - 1) l) hs
      _ ≤ (run.W.Cvth + (1 + 2 * run.eps)) * run.s q := by nlinarith [run.Cvth_nonneg H]

/-- Pointwise bound on the E7 weights by tilt sizes and clock quotients. -/
private theorem V1_7_ampE7theta_le (run : MasterRun) (H : run.Facts) {p k j : ℕ} (hp : 1 ≤ p)
    (hpk : p + 1 ≤ k) :
    run.ampE7theta p k j ≤ (TimeRegularity.cSharpTheta run.W) *
      ((if p + 1 ≤ j then run.s j else 0) +
        run.s k * (if k - 1 + 1 ≤ j then clockQuot run.sig (k - 1) j else 0)) := by
  have hc := (run.cSharpTheta_nonneg H)
  have hk0 : ∀ j, 0 ≤ clockQuot run.sig (k - 1) j := fun j ↦ run.clockQuot_nonneg H _ _
  have hin : 0 ≤ (if p + 1 ≤ j then run.s j else 0) +
      run.s k * (if k - 1 + 1 ≤ j then clockQuot run.sig (k - 1) j else 0) :=
    add_nonneg (ite_nonneg (H.s_nonneg j) le_rfl)
      (mul_nonneg (H.s_nonneg k) (ite_nonneg (hk0 j) le_rfl))
  unfold MasterRun.ampE7theta
  by_cases h : max (p + 1) 2 ≤ j
  · rw [ite_eq_left h, ite_eq_left (show p + 1 ≤ j by omega)]
    refine mul_le_mul_of_nonneg_left ?_ hc
    unfold sHat
    rcases Nat.lt_or_ge k j with hkj | hjk
    swap
    · rw [min_eq_left hjk]
      have h1 : clockQuot run.sig (j - 1) j = 1 := by
        unfold clockQuot; exact div_self (H.sig_pos _).ne'
      rw [h1, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (H.s_nonneg k) (ite_nonneg (hk0 j) le_rfl))
    · rw [min_eq_right hkj.le, ite_eq_left (show k - 1 + 1 ≤ j by omega)]
      exact le_add_of_nonneg_left (H.s_nonneg j)
  · rw [ite_eq_right h]
    exact mul_nonneg hc hin

/-- The E7 weights of `θ_{p,k}` sum to at most `cSharpTheta (1 + ε)(2 + 2ε) s_{p+1}`. -/
private theorem V1_7_ampE7theta_sum_le (run : MasterRun) (H : run.Facts) {l p k : ℕ} (hp : 1 ≤ p)
    (hpk : p + 1 ≤ k) (hkl : k ≤ l) :
    ∑ j ∈ Finset.range (l + 1), run.ampE7theta p k j ≤
      (TimeRegularity.cSharpTheta run.W) * ((1 + run.eps) * (2 + 2 * run.eps)) * run.s (p + 1) := by
  have hc := (run.cSharpTheta_nonneg H)
  have he := H.eps_nonneg
  have hs1 := H.s_nonneg (p + 1)
  have h1 : ∑ j ∈ Finset.range (l + 1), (if p + 1 ≤ j then run.s j else 0) ≤
      (1 + run.eps) * run.s (p + 1) :=
    V1_7_s_sum_le run H (p + 1) l (by omega)
  have h2 : ∑ j ∈ Finset.range (l + 1), (if k - 1 + 1 ≤ j then clockQuot run.sig (k - 1) j else 0) ≤
      1 + 2 * run.eps :=
    H.kap_sum_le (k - 1) l
  have hk : run.s k ≤ (1 + run.eps) * run.s (p + 1) := by
    refine le_trans ?_ h1
    have hmem : k ∈ Finset.range (l + 1) := Finset.mem_range.2 (by omega)
    have hk' : (if p + 1 ≤ k then run.s k else 0) ≤ ∑ j ∈ Finset.range (l + 1),
        (if p + 1 ≤ j then run.s j else 0) :=
      Finset.single_le_sum (f := fun j ↦ if p + 1 ≤ j then run.s j else 0)
        (fun j _ ↦ ite_nonneg (H.s_nonneg j) le_rfl) hmem
    rwa [ite_eq_left hpk] at hk'
  calc ∑ j ∈ Finset.range (l + 1), run.ampE7theta p k j
      ≤ ∑ j ∈ Finset.range (l + 1), (TimeRegularity.cSharpTheta run.W) *
          ((if p + 1 ≤ j then run.s j else 0) +
            run.s k * (if k - 1 + 1 ≤ j then clockQuot run.sig (k - 1) j else 0)) :=
        Finset.sum_le_sum fun j _ ↦ V1_7_ampE7theta_le run H hp hpk
    _ = (TimeRegularity.cSharpTheta run.W) * (∑ j ∈ Finset.range (l + 1),
        (if p + 1 ≤ j then run.s j else 0) +
          run.s k * ∑ j ∈ Finset.range (l + 1),
            (if k - 1 + 1 ≤ j then clockQuot run.sig (k - 1) j else 0)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (TimeRegularity.cSharpTheta run.W) *
        ((1 + run.eps) * run.s (p + 1) + ((1 + run.eps) * run.s (p + 1)) * (1 + 2 * run.eps)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add h1 ?_) hc
        exact mul_le_mul hk h2 (Finset.sum_nonneg fun j _ ↦
            ite_nonneg (run.clockQuot_nonneg H _ _) le_rfl)
          (mul_nonneg (by linarith) hs1)
    _ = (TimeRegularity.cSharpTheta run.W) * ((1 + run.eps) * (2 + 2 * run.eps)) *
        run.s (p + 1) := by ring

/-- The size `T3 l p q` is at most a constant times `s_{p+1}`. -/
private theorem V1_7_T3_le (run : MasterRun) (H : run.Facts) {l p q : ℕ} (hp : 1 ≤ p)
    (hpq : p + 2 ≤ q) (hql : q ≤ l) :
    run.T3 l p q ≤ (2 * (1 + run.eps) * run.W.Cvth +
      2 * ((TimeRegularity.cSharpTheta run.W) * ((1 + run.eps) * (2 + 2 * run.eps)))) *
      run.s (p + 1) := by
  have he := H.eps_nonneg
  have hs1 := H.s_nonneg (p + 1)
  have hcv := run.Cvth_nonneg H
  have hc := (run.cSharpTheta_nonneg H)
  have hF : ∑ j ∈ Finset.range (l + 1), run.ampF3 p q j ≤
      2 * ((TimeRegularity.cSharpTheta run.W) * ((1 + run.eps) * (2 + 2 * run.eps))) *
          run.s (p + 1) := by
    unfold MasterRun.ampF3
    rw [Finset.sum_add_distrib]
    have ha := V1_7_ampE7theta_sum_le run H (l := l) (k := q) hp (by omega) hql
    have hb := V1_7_ampE7theta_sum_le run H (l := l) (k := q - 1) hp (by omega) (by omega)
    linarith
  unfold MasterRun.T3 hatS
  rw [Ladder.ampSum_ofFn]
  refine max_le ?_ (hF.trans ?_)
  · have h12 : (0 : ℝ) ≤ (1 + run.eps) * (2 + 2 * run.eps) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg hc (mul_nonneg h12 hs1)]
  · have h2 : (0 : ℝ) ≤ 2 * (1 + run.eps) := by linarith
    nlinarith [mul_nonneg (mul_nonneg h2 hcv) hs1]

/-- The constant `C_ϑ + 1 + 2ε` bounding `T1 / s_q`. -/
def V1_7_c1 (run : MasterRun) : ℝ := run.W.Cvth + (1 + 2 * run.eps)
/-- The constant `C_W + 1 + 2ε` bounding `T_Ω / σ`. -/
def V1_7_c2 (run : MasterRun) : ℝ := run.W.CW + (1 + 2 * run.eps)
/-- The constant bounding `T3 / s_{p+1}`. -/
def V1_7_c3 (run : MasterRun) : ℝ :=
  2 * (1 + run.eps) * run.W.Cvth +
    2 * ((TimeRegularity.cSharpTheta run.W) * ((1 + run.eps) * (2 + 2 * run.eps)))
/-- The coefficient of `ε` in the ratio, built from `c1`, `c2`, `c3` and `cSharpTheta`. -/
def V1_7_Mcoef (run : MasterRun) : ℝ :=
  2 * (V1_7_c1 run ^ 2 + 2 * V1_7_c1 run * V1_7_c2 run) +
    4 * (V1_7_c1 run * V1_7_c3 run + V1_7_c2 run * V1_7_c3 run) +
    8 * (V1_7_c1 run * V1_7_c2 run * (TimeRegularity.cSharpTheta run.W))
/-- The ratio `ε V1_7_Mcoef` of the comparison. -/
def V1_7_ratio (run : MasterRun) : ℝ := run.eps * V1_7_Mcoef run

/-- `V1_7_c1` is nonnegative. -/
private theorem V1_7_c1_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤ V1_7_c1 run :=
  add_nonneg (run.Cvth_nonneg H) (by linarith [H.eps_nonneg])
/-- `V1_7_c2` is nonnegative. -/
private theorem V1_7_c2_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤ V1_7_c2 run :=
  add_nonneg (run.CW_nonneg H) (by linarith [H.eps_nonneg])
/-- `V1_7_c3` is nonnegative. -/
private theorem V1_7_c3_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤ V1_7_c3 run := by
  unfold V1_7_c3
  have h1 := run.Cvth_nonneg H; have h2 := (run.cSharpTheta_nonneg H); have h3 := H.eps_nonneg
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h1)
    (mul_nonneg (by norm_num) (mul_nonneg h2 (mul_nonneg (by linarith) (by linarith))))
/-- `V1_7_Mcoef` is nonnegative. -/
private theorem V1_7_Mcoef_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤ V1_7_Mcoef run := by
  unfold V1_7_Mcoef
  have h1 := V1_7_c1_nonneg run H; have h2 := V1_7_c2_nonneg run H; have h3 :=
    V1_7_c3_nonneg run H; have h4 := (run.cSharpTheta_nonneg H)
  have := mul_nonneg h1 h2; have := mul_nonneg h1 h3; have := mul_nonneg h2 h3; have :=
    mul_nonneg (mul_nonneg h1 h2) h4
  nlinarith [sq_nonneg (V1_7_c1 run)]
/-- The ratio is nonnegative. -/
private theorem V1_7_ratio_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤ V1_7_ratio run :=
  mul_nonneg H.eps_nonneg (V1_7_Mcoef_nonneg run H)

/-- The ratio is at most `ρ = gauge^8`, by `EpsSmall`. -/
private theorem V1_7_ratio_le_rho (run : MasterRun) (H : run.Facts) :
    V1_7_ratio run ≤ MasterPhi.rho run.phiEnv := by
  set G0 : ℝ := 2 + run.W.CW ^ 2 + run.W.Cvth ^ 2 with hG0
  have hG0le : G0 ≤ MasterPhi.gauge run.phiEnv := by
    have h : 0 ≤ TimeRegularity.letterGauge run.W run.A run.P - G0 := by
      rw [hG0]; unfold TimeRegularity.letterGauge; ring_nf; positivity
    rw [show MasterPhi.gauge run.phiEnv = TimeRegularity.letterGauge run.W run.A run.P from rfl]
    linarith
  have hcv := run.Cvth_nonneg H
  have hcv1 : 1 < run.W.Cvth := H.hW.Cvth_gt
  have hct := (run.cSharpTheta_nonneg H)
  have he := H.eps_nonneg
  have he1 := H.eps_le_one
  have hG3 : 3 ≤ G0 := by nlinarith
  have hG0pos : 0 ≤ G0 := by linarith
  have ha : run.W.Cvth ≤ G0 := by
    rw [hG0]; linarith [MasterPhi.le_one_add_sq run.W.Cvth, sq_nonneg run.W.CW]
  have hb : run.W.CW ≤ G0 := by
    rw [hG0]; linarith [MasterPhi.le_one_add_sq run.W.CW, sq_nonneg run.W.Cvth]
  have hc : (TimeRegularity.cSharpTheta run.W) ≤ G0 := by
    change run.W.Cvth ≤ G0
    exact ha
  have h1 : V1_7_c1 run ≤ 2 * G0 := by unfold V1_7_c1; linarith
  have h2 : V1_7_c2 run ≤ 2 * G0 := by unfold V1_7_c2; linarith
  have hεh := H.eps_le_half
  have h3 : V1_7_c3 run ≤ 16 * G0 := by
    unfold V1_7_c3
    have t0 : (1 + run.eps) * (2 + 2 * run.eps) ≤ 6 := by nlinarith
    have t1 : (1 + run.eps) * run.W.Cvth ≤ 2 * run.W.Cvth := by nlinarith
    have t2 : (TimeRegularity.cSharpTheta run.W) * ((1 + run.eps) * (2 + 2 * run.eps)) ≤
        (TimeRegularity.cSharpTheta run.W) * 6 :=
      mul_le_mul_of_nonneg_left t0 hct
    nlinarith
  have hM : V1_7_Mcoef run ≤ 280 * G0 ^ 2 + 32 * G0 ^ 3 := by
    unfold V1_7_Mcoef
    have h1' := V1_7_c1_nonneg run H; have h2' := V1_7_c2_nonneg run H; have h3' :=
      V1_7_c3_nonneg run H
    have e1 : V1_7_c1 run ^ 2 ≤ (2 * G0) ^ 2 := pow_le_pow_left₀ h1' h1 2
    have e2 : V1_7_c1 run * V1_7_c2 run ≤ (2 * G0) * (2 * G0) := mul_le_mul h1 h2 h2' (by linarith)
    have e3 : V1_7_c1 run * V1_7_c3 run ≤ (2 * G0) * (16 * G0) := mul_le_mul h1 h3 h3' (by linarith)
    have e4 : V1_7_c2 run * V1_7_c3 run ≤ (2 * G0) * (16 * G0) := mul_le_mul h2 h3 h3' (by linarith)
    have e5 : V1_7_c1 run * V1_7_c2 run * (TimeRegularity.cSharpTheta run.W) ≤ (2 * G0) *
        (2 * G0) * G0 :=
      mul_le_mul e2 hc hct (mul_nonneg (by linarith) (by linarith))
    linarith
  have hpow : 280 * G0 ^ 2 + 32 * G0 ^ 3 ≤ G0 ^ 8 := by
    have h5 : (3 : ℝ) ^ 5 ≤ G0 ^ 5 := pow_le_pow_left₀ (by norm_num) hG3 5
    have h5' : 243 * G0 ≤ G0 ^ 5 * G0 := by
      have := mul_le_mul_of_nonneg_right h5 hG0pos
      norm_num at this ⊢
      linarith
    have hlin : 280 + 32 * G0 ≤ 243 * G0 := by linarith
    have hsq : 0 ≤ G0 ^ 2 := sq_nonneg _
    calc 280 * G0 ^ 2 + 32 * G0 ^ 3 = G0 ^ 2 * (280 + 32 * G0) := by ring
      _ ≤ G0 ^ 2 * (G0 ^ 5 * G0) := mul_le_mul_of_nonneg_left (hlin.trans h5') hsq
      _ = G0 ^ 8 := by ring
  calc V1_7_ratio run = run.eps * V1_7_Mcoef run := rfl
    _ ≤ 1 * V1_7_Mcoef run := mul_le_mul_of_nonneg_right he1 (V1_7_Mcoef_nonneg run H)
    _ ≤ G0 ^ 8 := by linarith
    _ ≤ MasterPhi.gauge run.phiEnv ^ 8 := pow_le_pow_left₀ hG0pos hG0le 8
    _ = MasterPhi.rho run.phiEnv := rfl

/-- `ampV` of the run is the abstract weight `V1_7_aV` with the run's sizes. -/
private theorem V1_7_ampV_eq_aV (run : MasterRun) (l q j : ℕ) :
    run.ampV l q j = V1_7_aV (TimeRegularity.cSharpTheta run.W) run.s run.sig (run.T1 l q)
      (run.TOm l (q - 1))
      (fun p ↦ run.TOm l p) (fun p ↦ run.T3 l p q) q j := rfl

/-- The comparison `V1_7_stmt` holds with the ratio `V1_7_ratio`. -/
private theorem V1_7_with_ratio (run : MasterRun) (H : run.Facts) {l q : ℕ} (hq : 2 ≤ q)
    (hql : q ≤ l) :
    run.V1_7_stmt l q (V1_7_ratio run) := by
  intro j hqj _
  have hkap0 : 0 ≤ TimeRegularity.clockQuot run.sig (q - 1) j :=
    div_nonneg (H.sig_pos _).le (H.sig_pos _).le
  have htau0 : 0 ≤ run.s q * TimeRegularity.clockQuot run.sig (q - 1) j := mul_nonneg
      (H.s_nonneg q) hkap0
  have htau : run.ampE1 q j = run.s q * TimeRegularity.clockQuot run.sig (q - 1) j :=
      ite_eq_left hqj.le
  have hc1 := V1_7_c1_nonneg run H; have hc2 := V1_7_c2_nonneg run H; have hc3 :=
    V1_7_c3_nonneg run H
  have hM : V1_7_Mhigh (TimeRegularity.cSharpTheta run.W) run.s run.sig (V1_7_c1 run) (V1_7_c2 run)
      (V1_7_c3 run) q ≤ V1_7_ratio run * run.X q := by
    have he2 : 0 ≤ 2 * run.eps := by linarith [H.eps_nonneg]
    have he21 : 2 * run.eps ≤ 1 := by linarith [H.eps_le_half]
    have hsig2 : ∀ i, run.sig i ≤ 2 * run.eps * run.sig (i + 1) := fun i ↦
      (H.sig_le_eps_sig_succ i).trans (by nlinarith [H.eps_nonneg, (H.sig_pos (i + 1)).le])
    have hGam2 : ∀ k, 1 ≤ k → run.Gam k ≤ 2 * run.eps * run.Gam (k + 1) := fun k hk ↦
      (H.Gam_le_eps_Gam_succ k hk).trans (by nlinarith [H.eps_nonneg, H.Gam_nonneg (k + 1)])
    refine (V1_7_Mhigh_le hq H.sig_pos H.s_nonneg H.Gam_nonneg (run.cSharpTheta_nonneg H)
        hc1 hc2 hc3 he2
      he21 H.s_sig_le_Gam hsig2 hGam2 H.sig_sum_le H.sig_s_sum_le
      H.s_sig_sq_sum_le).trans ?_
    unfold V1_7_ratio V1_7_Mcoef
    have := mul_le_mul_of_nonneg_left (H.Gam_le_eps_X q hq) (V1_7_Mcoef_nonneg run H)
    unfold V1_7_Mcoef at this
    nlinarith
  rw [div_le_iff₀ (H.X_pos j), V1_7_ampV_eq_aV]
  calc V1_7_aV (TimeRegularity.cSharpTheta run.W) run.s run.sig (run.T1 l q) (run.TOm l (q - 1))
        (fun p ↦ run.TOm l p)
        (fun p ↦ run.T3 l p q) q j
      ≤ V1_7_Mhigh (TimeRegularity.cSharpTheta run.W) run.s run.sig (V1_7_c1 run) (V1_7_c2 run)
        (V1_7_c3 run) q * (run.s q * TimeRegularity.clockQuot run.sig (q - 1) j) :=
        V1_7_aV_high_le_M hq hqj H.sig_pos H.s_nonneg (run.cSharpTheta_nonneg H) hc1 hc2
          (run.T1_nonneg H l q) (V1_7_T1_le run H (by omega))
            (AffineCore.AmplitudeLowStageStatement.V4_8_TOm_le run H l (q - 1))
          (fun p _ _ ↦ ⟨run.TOm_nonneg H l p,
            AffineCore.AmplitudeLowStageStatement.V4_8_TOm_le run H l p⟩)
          (fun p hp hpq ↦ ⟨run.T3_nonneg H l p q, V1_7_T3_le run H hp hpq hql⟩)
    _ ≤ V1_7_ratio run * run.X q * (run.s q * TimeRegularity.clockQuot run.sig (q - 1) j) :=
      mul_le_mul_of_nonneg_right hM htau0
    _ ≤ V1_7_ratio run * run.X j * (run.s q * TimeRegularity.clockQuot run.sig (q - 1) j) := by
        have := H.X_mono q j hqj.le
        have := V1_7_ratio_nonneg run H
        gcongr
    _ = V1_7_ratio run * run.ampE1 q j * run.X j := by rw [htau]; ring

end AngleGapHighStageStatement

open AffineCore.AngleGapHighStageStatement in
/-- The leaf `V1_7` of Proposition 4.11 for every readout run. -/
theorem AngleGapHighStageStatement.proof : AngleGapHighStageStatement := by
  intro run H l q _ hq hql j hqj hjl
  exact (V1_7_with_ratio run H hq hql j hqj hjl).trans
    (mul_le_mul_of_nonneg_right (V1_7_ratio_le_rho run H) (run.ampE1_nonneg H q j))

end AffineCore

end
