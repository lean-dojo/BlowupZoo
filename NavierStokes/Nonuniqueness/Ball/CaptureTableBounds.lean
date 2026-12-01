/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureMatrices
public import CAS.Numerics.PackedSlots

/-!
# Real bounds from the integer table checks of the capture certificates

The per-mode tables of the capture certificates are checked by inequalities of natural numbers (the
checks `evenCapModeOk` and `oddCapModeOk` of `CaptureCertificates/Even` and `Odd`). These checks
give the real statements the reductions use, for a scaling `σ = 2 ^ q (2 ^ p)⁻¹` and a root
`α ∈ [(n - 1) / 2 ^ 64, (n + 1) / 2 ^ 64]` (natural subtraction, so `n = 0` is the root `0`):
* `abs_center_entry_le`: the integer entry check of a center gives
  `|σ_a σ_b ρ̂_a ρ̂_b E / 2 ^ 35 + d - c| ≤ 2 ^ (-41)`;
* `abs_massShift_sub_le`: the diagonal mass shift within `T / 2 ^ 40` of `δ_Q σ² M`;
* `energy_ge_of_check`, `energy_le_of_check`: the energy weight `((α / 32)² + η₂) M` scaled by
  `σ²` against rational bounds on a grid.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- A root within `2 ^ (-64)` of `n / 2 ^ 64`, `n ≠ 0`, lies in the root interval. -/
theorem root_bounds {n : ℕ} {α : ℝ} (hn : n ≠ 0) (h : |α - (n : ℝ) / 2 ^ 64| < 1 / 2 ^ 64) :
    0 ≤ α ∧ (((n - 1 : ℕ) : ℝ)) / 2 ^ 64 ≤ α ∧ α ≤ ((n : ℝ) + 1) / 2 ^ 64 := by
  rw [abs_lt] at h
  have h64 : (0 : ℝ) < 2 ^ 64 := by positivity
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]; simp
  have hlo : ((n : ℝ) - 1) / 2 ^ 64 ≤ α := by
    have : ((n : ℝ) - 1) / 2 ^ 64 = (n : ℝ) / 2 ^ 64 - 1 / 2 ^ 64 := by ring
    linarith
  have hhi : α ≤ ((n : ℝ) + 1) / 2 ^ 64 := by
    have : ((n : ℝ) + 1) / 2 ^ 64 = (n : ℝ) / 2 ^ 64 + 1 / 2 ^ 64 := by ring
    linarith
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  refine ⟨le_trans (div_nonneg (by linarith) h64.le) hlo, ?_, hhi⟩
  rw [hn1]
  exact hlo

/-- Converting a scale-`2^40` value minus a scale-`2^60` center to a common numerator introduces the
factor `2^20`. -/
theorem sub_div_two_pow_sixty (x c : ℝ) : (x * 2 ^ 20 - c) / 2 ^ 60 = x / 2 ^ 40 - c / 2 ^ 60 := by
  field_simp

/-- Converting a scale-`2^40` value plus a scale-`2^60` center to a common numerator introduces the
factor `2^20`. -/
theorem add_div_two_pow_sixty (x c : ℝ) : (x * 2 ^ 20 + c) / 2 ^ 60 = x / 2 ^ 40 + c / 2 ^ 60 := by
  field_simp

/-- The scaled energy factor `(α / 32)² + η₂` at the lower end of the root interval. -/
theorem energy_factor_ge {n : ℕ} {α : ℝ} (hα : (((n - 1 : ℕ) : ℝ)) / 2 ^ 64 ≤ α) :
    (((n - 1 : ℕ) : ℝ) ^ 2 * 200 + 2 ^ 138) / (200 * 2 ^ 138) ≤
      (α / 32) ^ 2 + (Frozen.eta2 : ℝ) := by
  have h0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / 2 ^ 64 := by positivity
  have h1 : (((n - 1 : ℕ) : ℝ) / 2 ^ 64) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ h0 hα 2
  have e : (((n - 1 : ℕ) : ℝ) ^ 2 * 200 + 2 ^ 138) / (200 * 2 ^ 138) =
      (((n - 1 : ℕ) : ℝ) / 2 ^ 64 / 32) ^ 2 + 1 / 200 := by field_simp; ring
  rw [e, show (Frozen.eta2 : ℝ) = 1 / 200 by norm_num [Frozen.eta2]]
  have : (((n - 1 : ℕ) : ℝ) / 2 ^ 64 / 32) ^ 2 ≤ (α / 32) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hα (by norm_num)) 2
  linarith

/-- The scaled energy factor at the upper end of the root interval. -/
theorem energy_factor_le {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ ((n : ℝ) + 1) / 2 ^ 64) :
    (α / 32) ^ 2 + (Frozen.eta2 : ℝ) ≤
      ((((n + 1 : ℕ) : ℝ)) ^ 2 * 200 + 2 ^ 138) / (200 * 2 ^ 138) := by
  have e : ((((n + 1 : ℕ) : ℝ)) ^ 2 * 200 + 2 ^ 138) / (200 * 2 ^ 138) =
      ((((n + 1 : ℕ) : ℝ)) / 2 ^ 64 / 32) ^ 2 + 1 / 200 := by field_simp; ring
  rw [e, show (Frozen.eta2 : ℝ) = 1 / 200 by norm_num [Frozen.eta2]]
  have hα' : α ≤ (((n + 1 : ℕ) : ℝ)) / 2 ^ 64 := by push_cast; exact hα
  have : (α / 32) ^ 2 ≤ ((((n + 1 : ℕ) : ℝ)) / 2 ^ 64 / 32) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hα' (by norm_num)) 2
  linarith

/-- The scaling `σ² = 2 ^ (2q) / 2 ^ (2p)`. -/
theorem sigma_sq_eq (q p : ℕ) :
    ((2 : ℝ) ^ q * ((2 : ℝ) ^ p)⁻¹) ^ 2 = 2 ^ (2 * q) / 2 ^ (2 * p) := by
  rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm q 2, mul_comm p 2, div_eq_mul_inv]

/-- **Lower energy weights.** `g (200 2 ^ 178) 2 ^ (2p) ≤ c 2 ^ (2q + s) E_lo` with
`E_lo = ((n - 1)² 200 + 2 ^ 138) M_lo` and `M_lo / 2 ^ 40 ≤ M` gives
`g / 2 ^ s ≤ c σ² ((α / 32)² + η₂) M` for `c = cn / cd`. -/
theorem energy_ge_of_check {q p n lo g cn cd s : ℕ} {α M : ℝ} (hcd : 0 < cd)
    (hα : (((n - 1 : ℕ) : ℝ)) / 2 ^ 64 ≤ α) (hM : (lo : ℝ) / 2 ^ 40 ≤ M)
    (h : g * (cd * 200) * 2 ^ 178 * 2 ^ (2 * p) ≤
      cn * 2 ^ (2 * q + s) * (((n - 1) ^ 2 * 200 + 2 ^ 138) * lo)) :
    (g : ℝ) / 2 ^ s ≤ (cn : ℝ) / cd * (((2 : ℝ) ^ q * ((2 : ℝ) ^ p)⁻¹) ^ 2 *
      (((α / 32) ^ 2 + (Frozen.eta2 : ℝ)) * M)) := by
  rw [sigma_sq_eq]
  have hf := energy_factor_ge hα
  have hcd' : (0 : ℝ) < cd := by exact_mod_cast hcd
  have h' : (g : ℝ) * (cd * 200) * 2 ^ 178 * 2 ^ (2 * p) ≤
      cn * 2 ^ (2 * q + s) * ((((n - 1 : ℕ) : ℝ) ^ 2 * 200 + 2 ^ 138) * lo) := by
    exact_mod_cast h
  have hlo0 : (0 : ℝ) ≤ (lo : ℝ) / 2 ^ 40 := by positivity
  have hF0 : (0 : ℝ) ≤ (((n - 1 : ℕ) : ℝ) ^ 2 * 200 + 2 ^ 138) / (200 * 2 ^ 138) := by positivity
  have hf0 : (0 : ℝ) ≤ (α / 32) ^ 2 + (Frozen.eta2 : ℝ) := by
    have : (0 : ℝ) ≤ (Frozen.eta2 : ℝ) := by norm_num [Frozen.eta2]
    positivity
  calc (g : ℝ) / 2 ^ s ≤ (cn : ℝ) / cd * (2 ^ (2 * q) / 2 ^ (2 * p) *
        ((((n - 1 : ℕ) : ℝ) ^ 2 * 200 + 2 ^ 138) / (200 * 2 ^ 138) * ((lo : ℝ) / 2 ^ 40))) := by
        rw [div_le_iff₀ (by positivity)]
        have e : (cn : ℝ) / cd * (2 ^ (2 * q) / 2 ^ (2 * p) *
            ((((n - 1 : ℕ) : ℝ) ^ 2 * 200 + 2 ^ 138) / (200 * 2 ^ 138) * ((lo : ℝ) / 2 ^ 40))) *
            2 ^ s = cn * 2 ^ (2 * q + s) * ((((n - 1 : ℕ) : ℝ) ^ 2 * 200 + 2 ^ 138) * lo) /
              ((cd * 200) * 2 ^ 178 * 2 ^ (2 * p)) := by
          rw [pow_add, show (2 : ℝ) ^ 178 = 2 ^ 138 * 2 ^ 40 by norm_num]
          field_simp
        rw [e, le_div_iff₀ (by positivity)]
        linarith
    _ ≤ _ := by gcongr

/-- **Upper energy weights.** `2 ^ (2q + s) E_hi ≤ u (200 2 ^ 178) 2 ^ (2p)` with
`E_hi = ((n + 1)² 200 + 2 ^ 138) M_hi` and `M ≤ M_hi / 2 ^ 40` gives
`σ² ((α / 32)² + η₂) M ≤ u / 2 ^ s`. -/
theorem energy_le_of_check {q p n hi u s : ℕ} {α M : ℝ} (hα0 : 0 ≤ α)
    (hα : α ≤ ((n : ℝ) + 1) / 2 ^ 64) (hM0 : 0 ≤ M) (hM : M ≤ (hi : ℝ) / 2 ^ 40)
    (h : 2 ^ (2 * q + s) * (((n + 1) ^ 2 * 200 + 2 ^ 138) * hi) ≤
      u * 200 * 2 ^ 178 * 2 ^ (2 * p)) :
    ((2 : ℝ) ^ q * ((2 : ℝ) ^ p)⁻¹) ^ 2 * (((α / 32) ^ 2 + (Frozen.eta2 : ℝ)) * M) ≤
      (u : ℝ) / 2 ^ s := by
  rw [sigma_sq_eq]
  have hf := energy_factor_le hα0 hα
  have h' : (2 : ℝ) ^ (2 * q + s) * ((((n + 1 : ℕ) : ℝ) ^ 2 * 200 + 2 ^ 138) * hi) ≤
      u * 200 * 2 ^ 178 * 2 ^ (2 * p) := by exact_mod_cast h
  have hf0 : (0 : ℝ) ≤ (α / 32) ^ 2 + (Frozen.eta2 : ℝ) := by
    have : (0 : ℝ) ≤ (Frozen.eta2 : ℝ) := by norm_num [Frozen.eta2]
    positivity
  calc 2 ^ (2 * q) / 2 ^ (2 * p) * (((α / 32) ^ 2 + (Frozen.eta2 : ℝ)) * M)
      ≤ 2 ^ (2 * q) / 2 ^ (2 * p) * (((((n + 1 : ℕ) : ℝ)) ^ 2 * 200 + 2 ^ 138) /
          (200 * 2 ^ 138) * ((hi : ℝ) / 2 ^ 40)) := by
        gcongr
    _ ≤ (u : ℝ) / 2 ^ s := by
        rw [le_div_iff₀ (by positivity)]
        have e : 2 ^ (2 * q) / 2 ^ (2 * p) * (((((n + 1 : ℕ) : ℝ)) ^ 2 * 200 + 2 ^ 138) /
            (200 * 2 ^ 138) * ((hi : ℝ) / 2 ^ 40)) * 2 ^ s =
            2 ^ (2 * q + s) * ((((n + 1 : ℕ) : ℝ) ^ 2 * 200 + 2 ^ 138) * hi) /
              (200 * 2 ^ 178 * 2 ^ (2 * p)) := by
          rw [pow_add, show (2 : ℝ) ^ 178 = 2 ^ 138 * 2 ^ 40 by norm_num]
          field_simp
        rw [e, div_le_iff₀ (by positivity)]
        linarith

/-- **The diagonal mass shift.** `(dg - T) 5000 2 ^ (2p) ≤ 2 ^ (2q) M_lo` and
`2 ^ (2q) M_hi ≤ (dg + T) 5000 2 ^ (2p)` with `M ∈ [M_lo, M_hi] / 2 ^ 40` give
`|δ_Q σ² M - dg / 2 ^ 40| ≤ T / 2 ^ 40`. -/
theorem abs_massShift_sub_le {q p dg T lo hi : ℕ} {M : ℝ} (hT : T ≤ dg)
    (hlo : (lo : ℝ) / 2 ^ 40 ≤ M) (hhi : M ≤ (hi : ℝ) / 2 ^ 40)
    (h1 : (dg - T) * 5000 * 2 ^ (2 * p) ≤ 2 ^ (2 * q) * lo)
    (h2 : 2 ^ (2 * q) * hi ≤ (dg + T) * 5000 * 2 ^ (2 * p)) :
    |(Frozen.deltaQ : ℝ) * ((2 : ℝ) ^ q * ((2 : ℝ) ^ p)⁻¹) ^ 2 * M - (dg : ℝ) / 2 ^ 40| ≤
      (T : ℝ) / 2 ^ 40 := by
  rw [sigma_sq_eq, show (Frozen.deltaQ : ℝ) = 1 / 5000 by norm_num [Frozen.deltaQ]]
  have h1' : ((dg : ℝ) - T) * 5000 * 2 ^ (2 * p) ≤ 2 ^ (2 * q) * lo := by
    have := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast [Nat.cast_sub hT] at this
    exact this
  have h2' : (2 : ℝ) ^ (2 * q) * hi ≤ ((dg : ℝ) + T) * 5000 * 2 ^ (2 * p) := by exact_mod_cast h2
  have hp : (0 : ℝ) < 2 ^ (2 * p) := by positivity
  have hq : (0 : ℝ) < 2 ^ (2 * q) := by positivity
  rw [abs_le]
  constructor
  · have : ((dg : ℝ) - T) / 2 ^ 40 ≤ 1 / 5000 * (2 ^ (2 * q) / 2 ^ (2 * p)) * M := by
      calc ((dg : ℝ) - T) / 2 ^ 40 ≤
            1 / 5000 * (2 ^ (2 * q) / 2 ^ (2 * p)) * ((lo : ℝ) / 2 ^ 40) := by
            rw [div_le_iff₀ (by positivity)]
            have e : 1 / 5000 * (2 ^ (2 * q) / 2 ^ (2 * p)) * ((lo : ℝ) / 2 ^ 40) * 2 ^ 40 =
                2 ^ (2 * q) * lo / (5000 * 2 ^ (2 * p)) := by field_simp
            rw [e, le_div_iff₀ (by positivity)]
            linarith
        _ ≤ _ := by gcongr
    have e2 : ((dg : ℝ) - T) / 2 ^ 40 = (dg : ℝ) / 2 ^ 40 - (T : ℝ) / 2 ^ 40 := by ring
    linarith
  · have : 1 / 5000 * (2 ^ (2 * q) / 2 ^ (2 * p)) * M ≤ ((dg : ℝ) + T) / 2 ^ 40 := by
      calc 1 / 5000 * (2 ^ (2 * q) / 2 ^ (2 * p)) * M ≤
            1 / 5000 * (2 ^ (2 * q) / 2 ^ (2 * p)) * ((hi : ℝ) / 2 ^ 40) := by gcongr
        _ ≤ _ := by
            rw [le_div_iff₀ (by positivity)]
            have e : 1 / 5000 * (2 ^ (2 * q) / 2 ^ (2 * p)) * ((hi : ℝ) / 2 ^ 40) * 2 ^ 40 =
                2 ^ (2 * q) * hi / (5000 * 2 ^ (2 * p)) := by field_simp
            rw [e, div_le_iff₀ (by positivity)]
            linarith
    have e2 : ((dg : ℝ) + T) / 2 ^ 40 = (dg : ℝ) / 2 ^ 40 + (T : ℝ) / 2 ^ 40 := by ring
    linarith

/-- **A center entry.** The integer check
`|m_a m_b E + (B + d) 2 ^ K - (c + B) 2 ^ K| ≤ 2 ^ (K - 1)` with `m = r 2 ^ (P - p)`,
`K + 40 + 2q = 2P + 159` and `p ≤ P` gives
`|σ_a σ_b (ρ̂_a ρ̂_b E / 2 ^ 35) + d / 2 ^ 40 - c / 2 ^ 40| ≤ 2 ^ (-41)` for `σ = 2 ^ q (2 ^ p)⁻¹`
and `ρ̂ = r / 2 ^ 62`. -/
theorem abs_center_entry_le {q P K ra rb pa pb B d : ℕ} {E c : ℤ}
    (hKP : K + 40 + 2 * q = 2 * P + 159) (hpa : pa ≤ P) (hpb : pb ≤ P)
    (h : |((ra * 2 ^ (P - pa) * (rb * 2 ^ (P - pb)) : ℕ) : ℤ) * E + ((B + d) * 2 ^ K : ℕ) -
      (c + B) * (2 ^ K : ℕ)| ≤ ((2 ^ (K - 1) : ℕ) : ℤ)) :
    |(2 : ℝ) ^ q * ((2 : ℝ) ^ pa)⁻¹ * ((2 : ℝ) ^ q * ((2 : ℝ) ^ pb)⁻¹) *
        ((ra : ℝ) / 2 ^ 62 * ((rb : ℝ) / 2 ^ 62) * ((E : ℝ) / 2 ^ 35)) + (d : ℝ) / 2 ^ 40 -
        (c : ℝ) / 2 ^ 40| ≤ 1 / 2 ^ 41 := by
  have hK : 1 ≤ K := by omega
  have h' := (Int.cast_le (R := ℝ)).mpr ((abs_le.mp h).2)
  have h'' := (Int.cast_le (R := ℝ)).mpr ((abs_le.mp h).1)
  push_cast at h' h''
  have hW : (0 : ℝ) < 2 ^ K := by positivity
  have hpa' : (2 : ℝ) ^ P = 2 ^ (P - pa) * 2 ^ pa := by rw [← pow_add, Nat.sub_add_cancel hpa]
  have hpb' : (2 : ℝ) ^ P = 2 ^ (P - pb) * 2 ^ pb := by rw [← pow_add, Nat.sub_add_cancel hpb]
  have hK1 : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hKe : (2 : ℝ) ^ K * 2 ^ 40 * 2 ^ (2 * q) = 2 ^ (2 * P) * 2 ^ 159 := by
    rw [← pow_add, ← pow_add, ← pow_add, hKP]
  set X := (2 : ℝ) ^ q * ((2 : ℝ) ^ pa)⁻¹ * ((2 : ℝ) ^ q * ((2 : ℝ) ^ pb)⁻¹) *
      ((ra : ℝ) / 2 ^ 62 * ((rb : ℝ) / 2 ^ 62) * ((E : ℝ) / 2 ^ 35)) + (d : ℝ) / 2 ^ 40 -
      (c : ℝ) / 2 ^ 40
  have hσa : (2 : ℝ) ^ q * ((2 : ℝ) ^ pa)⁻¹ * ((ra : ℝ) / 2 ^ 62) =
      2 ^ q * ((ra : ℝ) * 2 ^ (P - pa)) / (2 ^ P * 2 ^ 62) := by
    rw [hpa']; field_simp
  have hσb : (2 : ℝ) ^ q * ((2 : ℝ) ^ pb)⁻¹ * ((rb : ℝ) / 2 ^ 62) =
      2 ^ q * ((rb : ℝ) * 2 ^ (P - pb)) / (2 ^ P * 2 ^ 62) := by
    rw [hpb']; field_simp
  have hX : X = ((ra : ℝ) * 2 ^ (P - pa) * ((rb : ℝ) * 2 ^ (P - pb)) * E + (B + d) * 2 ^ K -
      (c + B) * 2 ^ K) / (2 ^ K * 2 ^ 40) := by
    have e1 : X = (2 : ℝ) ^ q * ((2 : ℝ) ^ pa)⁻¹ * ((ra : ℝ) / 2 ^ 62) *
        ((2 : ℝ) ^ q * ((2 : ℝ) ^ pb)⁻¹ * ((rb : ℝ) / 2 ^ 62)) * ((E : ℝ) / 2 ^ 35) +
        (d : ℝ) / 2 ^ 40 - (c : ℝ) / 2 ^ 40 := by simp only [X]; ring
    rw [e1, hσa, hσb]
    have e2 : (2 : ℝ) ^ K * 2 ^ 40 = 2 ^ P * 2 ^ P * 2 ^ 159 / (2 ^ q * 2 ^ q) := by
      rw [eq_div_iff (by positivity)]
      have : (2 : ℝ) ^ P * 2 ^ P = 2 ^ (2 * P) := by rw [two_mul, pow_add]
      have h' : (2 : ℝ) ^ q * 2 ^ q = 2 ^ (2 * q) := by rw [two_mul, pow_add]
      rw [this, h', ← hKe]
    rw [e2]
    field_simp
    linear_combination (-((d : ℝ) - c) / 2 ^ 40) * hKe
  have hpos : (0 : ℝ) < 2 ^ K * 2 ^ 40 := by positivity
  rw [hX, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_le]
  have : 1 / 2 ^ 41 * (2 ^ K * 2 ^ 40) = (2 : ℝ) ^ (K - 1) := by
    rw [hK1]; field_simp
  rw [this]
  constructor <;> linarith

/-- `abs_center_entry_le` for the form of `centerEntryOk_spec`: the product `U`, the biased
entry `Eb` and the biased center slot `cb`. -/
theorem abs_center_entry_le' {q P K ra rb pa pb B d U Eb cb : ℕ} {E c : ℤ}
    (hKP : K + 40 + 2 * q = 2 * P + 159) (hpa : pa ≤ P) (hpb : pb ≤ P)
    (hU : U = ra * 2 ^ (P - pa) * (rb * 2 ^ (P - pb))) (hE : (Eb : ℤ) - 2 ^ 63 = E)
    (hc : (cb : ℤ) = c + (B : ℕ))
    (h : |(U : ℤ) * ((Eb : ℤ) - 2 ^ 63) + (((B + d) * 2 ^ K : ℕ) : ℤ) -
      (cb : ℤ) * ((2 ^ K : ℕ) : ℤ)| ≤ ((2 ^ (K - 1) : ℕ) : ℤ)) :
    |(2 : ℝ) ^ q * ((2 : ℝ) ^ pa)⁻¹ * ((2 : ℝ) ^ q * ((2 : ℝ) ^ pb)⁻¹) *
        ((ra : ℝ) / 2 ^ 62 * ((rb : ℝ) / 2 ^ 62) * ((E : ℝ) / 2 ^ 35)) + (d : ℝ) / 2 ^ 40 -
        (c : ℝ) / 2 ^ 40| ≤ 1 / 2 ^ 41 := by
  have hK : 1 ≤ K := by omega
  rw [hU, hE, hc] at h
  exact abs_center_entry_le hKP hpa hpb h

/-- **Weighted norms of the scaled frame scales.** With `σ_a = 2 ^ q (2 ^ p_a)⁻¹`, `p_a ≤ P`,
`ρ_a` within relative `η` of `r_a / 2 ^ 62` and weights `F_a / 2 ^ e`,
`∑ (σ_a ρ_a F_a / 2 ^ e)² ≤ (1 + η)² 2 ^ (2q) / 2 ^ (2P + 124 + 2e) ∑ (r_a 2 ^ (P - p_a))² F_a²`. -/
theorem sum_sq_scaled_le {N q P e : ℕ} {ρ : Fin N → ℝ} {r p F : ℕ → ℕ} {η S : ℝ} (hη : 0 ≤ η)
    (hp : ∀ a : Fin N, p a ≤ P) (hρ0 : ∀ a, 0 ≤ ρ a)
    (hrel : ∀ a : Fin N, |ρ a - (r a : ℝ) / 2 ^ 62| ≤ η * ((r a : ℝ) / 2 ^ 62))
    (hS : (natSum N (fun a ↦ (r a * 2 ^ (P - p a)) ^ 2 * F a ^ 2) : ℝ) ≤ S) :
    ∑ a : Fin N, ((2 : ℝ) ^ q * ((2 : ℝ) ^ p a)⁻¹ * ρ a * ((F a : ℝ) / 2 ^ e)) ^ 2 ≤
      (1 + η) ^ 2 * 2 ^ (2 * q) / 2 ^ (2 * P + 124 + 2 * e) * S := by
  have hterm : ∀ a : Fin N, ((2 : ℝ) ^ q * ((2 : ℝ) ^ p a)⁻¹ * ρ a * ((F a : ℝ) / 2 ^ e)) ^ 2 ≤
      (1 + η) ^ 2 * 2 ^ (2 * q) / 2 ^ (2 * P + 124 + 2 * e) *
        (((r a * 2 ^ (P - p a)) ^ 2 * F a ^ 2 : ℕ) : ℝ) := by
    intro a
    have hρ : ρ a ≤ (1 + η) * ((r a : ℝ) / 2 ^ 62) := by
      have := (abs_le.mp (hrel a)).2; linarith
    have h0 : 0 ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ p a)⁻¹ * ρ a * ((F a : ℝ) / 2 ^ e) := by
      have := hρ0 a; positivity
    have h1 : (2 : ℝ) ^ q * ((2 : ℝ) ^ p a)⁻¹ * ρ a * ((F a : ℝ) / 2 ^ e) ≤
        (2 : ℝ) ^ q * ((2 : ℝ) ^ p a)⁻¹ * ((1 + η) * ((r a : ℝ) / 2 ^ 62)) *
          ((F a : ℝ) / 2 ^ e) := by
      gcongr
    have hP : (2 : ℝ) ^ P = 2 ^ (P - p a) * 2 ^ p a := by rw [← pow_add, Nat.sub_add_cancel (hp a)]
    calc _ ≤ ((2 : ℝ) ^ q * ((2 : ℝ) ^ p a)⁻¹ * ((1 + η) * ((r a : ℝ) / 2 ^ 62)) *
          ((F a : ℝ) / 2 ^ e)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = _ := by
          push_cast
          rw [show (2 : ℝ) ^ (2 * P + 124 + 2 * e) = (2 ^ P) ^ 2 * 2 ^ 124 * (2 ^ e) ^ 2 by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf, hP,
            show (2 : ℝ) ^ (2 * q) = (2 ^ q) ^ 2 by rw [← pow_mul, mul_comm],
            show (2 : ℝ) ^ 124 = (2 ^ 62) ^ 2 by norm_num]
          field_simp
  calc _ ≤ ∑ a : Fin N, (1 + η) ^ 2 * 2 ^ (2 * q) / 2 ^ (2 * P + 124 + 2 * e) *
        (((r a * 2 ^ (P - p a)) ^ 2 * F a ^ 2 : ℕ) : ℝ) := Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (1 + η) ^ 2 * 2 ^ (2 * q) / 2 ^ (2 * P + 124 + 2 * e) *
        (natSum N (fun a ↦ (r a * 2 ^ (P - p a)) ^ 2 * F a ^ 2) : ℝ) := by
        rw [← Finset.mul_sum, natSum_eq_sum, Nat.cast_sum, Finset.sum_range]
    _ ≤ _ := by gcongr

end NavierStokes.Nonuniqueness.Ball
