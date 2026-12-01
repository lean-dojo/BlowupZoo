/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.AngularRows
public import PDE.Analysis.SpecialFunctions.Trigonometric.QuarterSinModes

/-!
# The sine-rule Gram matrices of the velocity angular parts

The angular parts of the three velocity factors of a decaying field (radial, polar, swirl:
kinds `0`, `2`, `4`) divided by the row scales `scₗ` are combinations of single modes with
rational coefficients (`angularPart_eq_modes`). Rounding the coefficients to `2^-64` gives
the tables `massTheta c l` (`c = 0, 1, 2` for the kinds `2c`), within `151 / 2^65` of the
angular parts over `scₗ` (`abs_angularPart_div_sub_massTheta_le`). The sine rule on a product
of two of them is exact in the moments `μₖ = 1 / (1 - 4k²)`
(`PDE.Analysis.sum_quarterSinWeight_mul_trigMode_mul_trigMode`), and with the moments rounded
to `2^-64` the Gram matrix `∑_b w_b massTheta c l (θ_b) massTheta c l' (θ_b)` is
`2^-193 massHat c l l'` up to `2^-193 (∑ₖ K̃ₗₖ)(∑ₖ K̃ₗ'ₖ)`, with the integer matrix `massHat` of
the rounded coefficients `K̃ = massConv` and moments `massMu` (`abs_sum_massTheta_sub_massHat_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open CAS.Analysis
open NavierStokes.SpectralProfile (centralBinomLiteral)

/-! ### Rounded conversion coefficients -/

/-- The coefficient of mode `k` of the angular part of kind `2c` and index `l`, over the row
scale, rounded to `2^-64`: `⌊K 2^64 / (sc 2^e) + 1/2⌋`. -/
def massConv (c l k : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul (angularCoeffPair 150 (2 * c) l k).1 (2 ^ 65))
      (Nat.mul (angularScale (2 * c) l) (2 ^ angularDenExp 150 (2 * c))))
    (Nat.mul 2 (Nat.mul (angularScale (2 * c) l) (2 ^ angularDenExp 150 (2 * c))))

/-- The rounded angular part of component `c`: the modes with the coefficients `massConv`. -/
def massTheta (c l : ℕ) (θ : ℝ) : ℝ :=
  ∑ k ∈ range 151, (massConv c l k : ℝ) / 2 ^ 64 *
    trigMode (angularIota (2 * c)) (angularFreq (2 * c) k * θ)

/-- The mass-relevant angular kinds 0, 2 and 4 have no negative part in their coefficient pairs. -/
theorem angularCoeffPair_snd {c l k : ℕ} (hc : c < 3) :
    (angularCoeffPair 150 (2 * c) l k).2 = 0 := by
  interval_cases c <;> rfl

/-- Every angular normalization scale is strictly positive. -/
theorem angularScale_pos (κ l : ℕ) : 0 < angularScale κ l := by
  unfold angularScale
  cases (Nat.beq κ 2 || Nat.beq κ 3) <;> simp

/-- Rounding to the nearest integer. -/
theorem abs_div_sub_round_le {K d : ℕ} (hd : 0 < d) :
    |(K : ℝ) * 2 ^ 64 / d - ((K * 2 ^ 65 + d) / (2 * d) : ℕ)| ≤ 1 / 2 := by
  set q := (K * 2 ^ 65 + d) / (2 * d)
  have h1 := Nat.div_mul_le_self (K * 2 ^ 65 + d) (2 * d)
  have h2 := Nat.lt_div_mul_add (a := K * 2 ^ 65 + d) (b := 2 * d) (by omega)
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have e1 : ((q * (2 * d) : ℕ) : ℝ) ≤ ((K * 2 ^ 65 + d : ℕ) : ℝ) := by exact_mod_cast h1
  have e2 : ((K * 2 ^ 65 + d : ℕ) : ℝ) < ((q * (2 * d) + 2 * d : ℕ) : ℝ) := by exact_mod_cast h2
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at e1 e2
  have h65 : (2 : ℝ) ^ 65 = 2 * 2 ^ 64 := by norm_num
  rw [h65] at e1 e2
  have key : |(K : ℝ) * 2 ^ 64 - (q : ℝ) * d| ≤ (d : ℝ) / 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hx : (K : ℝ) * 2 ^ 64 / d - (q : ℝ) = ((K : ℝ) * 2 ^ 64 - (q : ℝ) * d) / d := by
    field_simp
  rw [hx, abs_div, abs_of_pos hdr, div_le_iff₀ hdr]
  linarith

/-- For the mass-relevant angular kinds, the signed coefficient pair equals its nonnegative first
component. -/
theorem natAbs_pairValue_angularCoeffPair {c l k : ℕ} (hc : c < 3) :
    pairValue (angularCoeffPair 150 (2 * c) l k) = (angularCoeffPair 150 (2 * c) l k).1 := by
  rw [pairValue, angularCoeffPair_snd hc]
  simp

/-- **The rounded angular parts.** -/
theorem abs_angularPart_div_sub_massTheta_le (hcb : ∀ n < 303, slot 640 n centralBinomLiteral =
    centralBinomRec n) {c : ℕ} (hc : c < 3) (l : Fin 150) (θ : ℝ) :
    |angularPart 150 (2 * c) (trigModes θ) l / angularScale (2 * c) l - massTheta c l θ| ≤
      151 / 2 ^ 65 := by
  set κ := 2 * c
  set sc := angularScale κ l
  set e := angularDenExp 150 κ
  have hsc : (0 : ℝ) < sc := by exact_mod_cast angularScale_pos κ l
  have hcount : angularCount 150 κ ≤ 151 := by
    simp only [κ]; interval_cases c <;> decide
  have hzero : ∀ k ∈ range 151, angularCount 150 κ ≤ k → (angularCoeffPair 150 κ l k).1 = 0 := by
    intro k hk hk'
    have hk151 := mem_range.mp hk
    simp only [κ] at hk' ⊢
    interval_cases c
    · simp [angularCount] at hk'; omega
    · simp [angularCount] at hk'; omega
    · simp only [angularCoeffPair]
      have : k ≠ l.val := by have := l.isLt; simp [angularCount] at hk'; omega
      simp [this]
  rw [angularPart_eq_modes hcb (by norm_num) κ (trigModes θ) l]
  -- extend the sum to 151 modes
  have hext : ∑ k ∈ range (angularCount 150 κ),
      (pairValue (angularCoeffPair 150 κ l k) : ℝ) / 2 ^ e *
        trigModes θ (angularIota κ) (angularFreq κ k) =
      ∑ k ∈ range 151, ((angularCoeffPair 150 κ l k).1 : ℝ) / 2 ^ e *
        trigMode (angularIota κ) (angularFreq κ k * θ) := by
    rw [← sum_range_add_sum_Ico _ hcount]
    rw [sum_eq_zero (s := Ico _ _) fun k hk ↦ by
      rw [hzero k (mem_range.mpr (mem_Ico.mp hk).2) (mem_Ico.mp hk).1]; simp, add_zero]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [natAbs_pairValue_angularCoeffPair hc]
    rfl
  rw [hext, sum_div, massTheta, ← sum_sub_distrib]
  calc |∑ k ∈ range 151, (((angularCoeffPair 150 κ l k).1 : ℝ) / 2 ^ e *
        trigMode (angularIota κ) (angularFreq κ k * θ) / sc -
        (massConv c l k : ℝ) / 2 ^ 64 *
          trigMode (angularIota (2 * c)) (angularFreq (2 * c) k * θ))|
      ≤ ∑ k ∈ range 151, |(((angularCoeffPair 150 κ l k).1 : ℝ) / 2 ^ e *
        trigMode (angularIota κ) (angularFreq κ k * θ) / sc -
        (massConv c l k : ℝ) / 2 ^ 64 *
          trigMode (angularIota (2 * c)) (angularFreq (2 * c) k * θ))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range 151, 1 / 2 ^ 65 := by
        refine sum_le_sum fun k _ ↦ ?_
        set tr := trigMode (angularIota κ) (angularFreq κ k * θ)
        have htr : |tr| ≤ 1 := by
          simp only [tr]
          unfold trigMode
          split_ifs
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
        have hd : 0 < sc * 2 ^ e := Nat.mul_pos (angularScale_pos κ l) (by positivity)
        have hr := abs_div_sub_round_le (K := (angularCoeffPair 150 κ l k).1) hd
        have hmc : (massConv c l k : ℝ) = (((angularCoeffPair 150 κ l k).1 * 2 ^ 65 +
            sc * 2 ^ e) / (2 * (sc * 2 ^ e)) : ℕ) := rfl
        have hfac : ((angularCoeffPair 150 κ l k).1 : ℝ) / 2 ^ e * tr / sc -
            (massConv c l k : ℝ) / 2 ^ 64 * tr =
            (((angularCoeffPair 150 κ l k).1 : ℝ) * 2 ^ 64 / ((sc * 2 ^ e : ℕ) : ℝ) -
              (massConv c l k : ℝ)) / 2 ^ 64 * tr := by
          push_cast
          field_simp
        change |((angularCoeffPair 150 κ l k).1 : ℝ) / 2 ^ e * tr / sc -
          (massConv c l k : ℝ) / 2 ^ 64 * tr| ≤ _
        rw [hfac, abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 64), hmc]
        calc |((angularCoeffPair 150 κ l k).1 : ℝ) * 2 ^ 64 / ((sc * 2 ^ e : ℕ) : ℝ) -
              ((((angularCoeffPair 150 κ l k).1 * 2 ^ 65 + sc * 2 ^ e) /
                (2 * (sc * 2 ^ e)) : ℕ) : ℝ)| / 2 ^ 64 * |tr| ≤ (1 / 2) / 2 ^ 64 * 1 := by
              gcongr
          _ = 1 / 2 ^ 65 := by norm_num
    _ = 151 / 2 ^ 65 := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ### Rounded moments and the Gram matrices -/

set_option exponentiation.threshold 400

/-- `2^64 / (4d² - 1)` rounded to the nearest integer. -/
def massMuNeg (d : ℕ) : ℕ :=
  Nat.div (Nat.add (2 ^ 65) (Nat.sub (4 * (d * d)) 1)) (Nat.mul 2 (Nat.sub (4 * (d * d)) 1))

/-- The rounded moment `2^64 μ_d`: `2^64` at `d = 0` and `-massMuNeg d` otherwise. -/
def massMu (d : ℕ) : ℤ := if d = 0 then 2 ^ 64 else -(massMuNeg d : ℤ)

/-- The sign of the second moment: `+1` for the cosine modes (`c = 0`), `-1` for the sines. -/
def massSign (c : ℕ) : ℤ := if c = 0 then 1 else -1

/-- The shift of the frequency sum: `1` for the swirl (`c = 2`), whose frequencies are odd. -/
def massShift (c : ℕ) : ℕ := if c = 2 then 1 else 0

/-- The rounded sine-rule product `2^65 ∑_b w_b trig (f_k θ_b) trig (f_k' θ_b)`. -/
def massS (c k k' : ℕ) : ℤ :=
  massMu (max k k' - min k k') + massSign c * massMu (k + k' + massShift c)

/-- The integer Gram matrix `∑ₖ ∑ₖ' K̃ₗₖ K̃ₗ'ₖ' massS c k k'`. -/
def massHat (c l l' : ℕ) : ℤ :=
  ∑ k ∈ range 151, ∑ k' ∈ range 151, (massConv c l k : ℤ) * massConv c l' k' * massS c k k'

/-- Each integer mass moment approximates `2^64` times the exact quarter-sine moment within one
half. -/
theorem abs_massMu_sub_le (d : ℕ) :
    |(2 : ℝ) ^ 64 * quarterSinMoment d - massMu d| ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [massMu, quarterSinMoment]
    norm_num
  · have hdd : 1 ≤ d * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' hd.ne')
    have hD : 0 < 4 * (d * d) - 1 := by omega
    have h := abs_div_sub_round_le (K := 1) hD
    have hcast : ((4 * (d * d) - 1 : ℕ) : ℝ) = 4 * (d : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hmu : (2 : ℝ) ^ 64 * quarterSinMoment d =
        -((1 : ℕ) * 2 ^ 64 / ((4 * (d * d) - 1 : ℕ) : ℝ)) := by
      rw [quarterSinMoment, hcast]
      have : (1 : ℝ) - 4 * (d : ℝ) ^ 2 = -(4 * (d : ℝ) ^ 2 - 1) := by ring
      rw [this]
      have hne : (4 * (d : ℝ) ^ 2 - 1) ≠ 0 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      field_simp
      norm_num
    have hm : (massMu d : ℝ) =
        -(((1 * 2 ^ 65 + (4 * (d * d) - 1)) / (2 * (4 * (d * d) - 1)) : ℕ) : ℝ) := by
      simp only [massMu, (Nat.pos_iff_ne_zero.mp hd), ↓reduceIte, massMuNeg]
      push_cast
      rfl
    rw [hmu, hm, show ∀ x y : ℝ, -x - -y = -(x - y) from fun x y ↦ by ring, abs_neg]
    exact h

/-- **The sine rule on two rounded angular parts.** -/
theorem sum_quarterSinWeight_mul_massTheta {c : ℕ} (hc : c < 3) (l l' : ℕ) :
    ∑ b : Fin 613, quarterSinWeight 612 b *
      (massTheta c l (b * Real.pi / (2 * 612)) * massTheta c l' (b * Real.pi / (2 * 612))) =
      ∑ k ∈ range 151, ∑ k' ∈ range 151, (massConv c l k : ℝ) * massConv c l' k' / 2 ^ 128 *
        ((quarterSinMoment (max k k' - min k k') +
          trigModeSign (angularIota (2 * c)) * quarterSinMoment (k + k' + massShift c)) / 2) := by
  have hfreq : ∀ k, angularFreq (2 * c) k = 2 * k + massShift c := fun k ↦ by
    interval_cases c <;> simp [angularFreq, massShift]
  have hprod : ∀ b : Fin 613, quarterSinWeight 612 b * (massTheta c l (b * Real.pi / (2 * 612)) *
      massTheta c l' (b * Real.pi / (2 * 612))) =
      ∑ k ∈ range 151, ∑ k' ∈ range 151, (massConv c l k : ℝ) * massConv c l' k' / 2 ^ 128 *
        (quarterSinWeight 612 b * (trigMode (angularIota (2 * c))
          (angularFreq (2 * c) k * (b * Real.pi / (2 * 612))) *
          trigMode (angularIota (2 * c)) (angularFreq (2 * c) k' * (b * Real.pi / (2 * 612))))) :=
    fun b ↦ by
    rw [massTheta, massTheta, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun k' _ ↦ by ring
  rw [sum_congr rfl fun b _ ↦ hprod b, sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun k' hk' ↦ ?_
  rw [← mul_sum]
  have hk1 := mem_range.mp hk
  have hk2 := mem_range.mp hk'
  have hpar : angularFreq (2 * c) k % 2 = angularFreq (2 * c) k' % 2 := by
    rw [hfreq, hfreq]; omega
  have hsum : angularFreq (2 * c) k + angularFreq (2 * c) k' ≤ 2 * 612 := by
    rw [hfreq, hfreq]; unfold massShift; split_ifs <;> omega
  have hrule := sum_quarterSinWeight_mul_trigMode_mul_trigMode (P := 612) (by norm_num)
    (angularIota (2 * c)) hpar hsum
  have e1 : (max (angularFreq (2 * c) k) (angularFreq (2 * c) k') -
      min (angularFreq (2 * c) k) (angularFreq (2 * c) k')) / 2 = max k k' - min k k' := by
    rw [hfreq, hfreq]; unfold massShift; split_ifs <;> omega
  have e2 : (angularFreq (2 * c) k + angularFreq (2 * c) k') / 2 = k + k' + massShift c := by
    rw [hfreq, hfreq]; unfold massShift; split_ifs <;> omega
  rw [e1, e2] at hrule
  have hcast : ∀ b : Fin 613, ((b : ℕ) : ℝ) * Real.pi / (2 * ((612 : ℕ) : ℝ)) =
      (b : ℝ) * Real.pi / (2 * 612) := fun b ↦ by push_cast; rfl
  simp only [hcast] at hrule
  rw [hrule]

/-- **The Gram matrix from the integers `massHat`.** -/
theorem abs_sum_massTheta_sub_massHat_le {c : ℕ} (hc : c < 3) (l l' : ℕ) :
    |(2 : ℝ) ^ 193 * ∑ b : Fin 613, quarterSinWeight 612 b *
      (massTheta c l (b * Real.pi / (2 * 612)) * massTheta c l' (b * Real.pi / (2 * 612))) -
        massHat c l l'| ≤
      (∑ k ∈ range 151, (massConv c l k : ℝ)) * ∑ k' ∈ range 151, (massConv c l' k' : ℝ) := by
  rw [sum_quarterSinWeight_mul_massTheta hc, massHat, mul_sum, sum_mul_sum]
  push_cast
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k' _ ↦ ?_)
  have hsign : (massSign c : ℝ) = trigModeSign (angularIota (2 * c)) := by
    interval_cases c <;> simp [massSign, trigModeSign, angularIota]
  have hs1 : |trigModeSign (angularIota (2 * c))| = 1 := by
    unfold trigModeSign; split_ifs <;> simp
  have h1 := abs_massMu_sub_le (max k k' - min k k')
  have h2 := abs_massMu_sub_le (k + k' + massShift c)
  have hK : (0 : ℝ) ≤ (massConv c l k : ℝ) * massConv c l' k' := by positivity
  have key : (2 : ℝ) ^ 193 * ((massConv c l k : ℝ) * massConv c l' k' / 2 ^ 128 *
      ((quarterSinMoment (max k k' - min k k') + trigModeSign (angularIota (2 * c)) *
        quarterSinMoment (k + k' + massShift c)) / 2)) -
      (massConv c l k : ℝ) * massConv c l' k' * (massS c k k' : ℝ) =
      (massConv c l k : ℝ) * massConv c l' k' *
        (((2 : ℝ) ^ 64 * quarterSinMoment (max k k' - min k k') - massMu (max k k' - min k k')) +
          trigModeSign (angularIota (2 * c)) * ((2 : ℝ) ^ 64 *
            quarterSinMoment (k + k' + massShift c) - massMu (k + k' + massShift c))) := by
    simp only [massS]
    push_cast
    rw [hsign]
    ring
  rw [key, abs_mul, abs_of_nonneg hK]
  calc (massConv c l k : ℝ) * massConv c l' k' *
        |(2 : ℝ) ^ 64 * quarterSinMoment (max k k' - min k k') - massMu (max k k' - min k k') +
          trigModeSign (angularIota (2 * c)) * ((2 : ℝ) ^ 64 *
            quarterSinMoment (k + k' + massShift c) - massMu (k + k' + massShift c))| ≤
      (massConv c l k : ℝ) * massConv c l' k' * (1 / 2 + 1 * (1 / 2)) := by
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 ?_)) hK
        rw [abs_mul, hs1]
        exact mul_le_mul_of_nonneg_left h2 zero_le_one
    _ = (massConv c l k : ℝ) * massConv c l' k' := by ring

end NavierStokes.Nonuniqueness.FiniteRank
