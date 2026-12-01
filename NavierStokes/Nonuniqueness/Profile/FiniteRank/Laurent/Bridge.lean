/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Angular
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FactorNodes
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.ProgramSpec
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionPolynomial
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FactorModes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentParts

/-!
# Velocity factors from the rounded Laurent rows

A separable factor table `∑_l (∑_m c_{ml} β_m) τ_l` whose angular parts are `s(θ)` times
Laurent cosine series `Lc_l` is, at the `β` node of the words `A'` and for every `θ`, within an
explicit error of `s(θ)` times the Laurent series of the program's rounded rows
`⌊(∑_l ⌊S_l / 2^r₁⌋ Λ_{l,i}) / 2^r₂⌋ / 2^p`, where `S_l` are the first-stage integers and
`Λ_{l,i}` the rounded coefficients `2^q Lc_{l,i} / λ_l` (`abs_factor_sub_laurent_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

/-- The absolute value of a Laurent cosine series is bounded by the sum of absolute coefficients on
its centered window. -/
theorem abs_laurentCos_le (T : ℕ) (φ : ℕ → ℝ) (θ : ℝ) :
    |laurentCos T φ θ| ≤ ∑ i ∈ range (2 * T + 1), |φ i| := by
  have := abs_laurentCos_sub_le' T φ (fun _ ↦ 0) θ
  simp only [sub_zero] at this
  have h0 : laurentCos T (fun _ ↦ 0) θ = 0 := by simp [laurentCos]
  rwa [h0, sub_zero] at this

/-- The floor of an integer at a power of two is within one unit of the quotient. -/
theorem abs_ediv_two_pow_sub_le (x : ℤ) (r : ℕ) :
    |((x / 2 ^ r : ℤ) : ℝ) - (x : ℝ) / 2 ^ r| ≤ 1 := by
  have hpos : (0 : ℤ) < 2 ^ r := by positivity
  have h1 := Int.mul_ediv_add_emod x (2 ^ r)
  have h2 := Int.emod_nonneg x hpos.ne'
  have h3 := Int.emod_lt_of_pos x hpos
  have hr : (0 : ℝ) < 2 ^ r := by positivity
  have e : (x : ℝ) = 2 ^ r * ((x / 2 ^ r : ℤ) : ℝ) + ((x % 2 ^ r : ℤ) : ℝ) := by
    exact_mod_cast h1.symm
  have h2' : (0 : ℝ) ≤ ((x % 2 ^ r : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((x % 2 ^ r : ℤ) : ℝ) < 2 ^ r := by exact_mod_cast h3
  have hq : (2 ^ r * ((x / 2 ^ r : ℤ) : ℝ) + ((x % 2 ^ r : ℤ) : ℝ)) / 2 ^ r =
      ((x / 2 ^ r : ℤ) : ℝ) + ((x % 2 ^ r : ℤ) : ℝ) / 2 ^ r := by field_simp
  have h4 : ((x % 2 ^ r : ℤ) : ℝ) / 2 ^ r < 1 := by rw [div_lt_one hr]; exact h3'
  have h5 : (0 : ℝ) ≤ ((x % 2 ^ r : ℤ) : ℝ) / 2 ^ r := div_nonneg h2' hr.le
  rw [e, hq, abs_le]
  constructor <;> linarith

/-- The floor of an integer at `2^r` times `2^r`, below the integer by less than `2^r`. -/
theorem ediv_two_pow_bounds (x : ℤ) (r : ℕ) :
    2 ^ r * (x / 2 ^ r) ≤ x ∧ x < 2 ^ r * (x / 2 ^ r) + 2 ^ r := by
  have hpos : (0 : ℤ) < 2 ^ r := by positivity
  have h1 := Int.mul_ediv_add_emod x (2 ^ r)
  have h2 := Int.emod_nonneg x hpos.ne'
  have h3 := Int.emod_lt_of_pos x hpos
  constructor <;> linarith

/-- One coefficient of the rounded rows: within `L Smax / 2^(63+D+q) + L Lmax 2^r₁ / 2^(62+D+q)
+ 2^-p` of the exact coefficient `∑_l S_l Lc_{l,i} / (2^(62+D) λ_l)`. -/
theorem abs_roundedCoeff_sub_le {L D q r₁ r₂ p : ℕ} (hp : p + r₂ + r₁ = 62 + D + q)
    (lam : Fin L → ℝ) (hlam : ∀ l, 0 < lam l) (S : Fin L → ℤ) (Λ : Fin L → ℤ) (Lc : Fin L → ℝ)
    (hΛ : ∀ l, |(Λ l : ℝ) - 2 ^ q * Lc l / lam l| ≤ 1 / 2) {Smax Lmax : ℝ}
    (hSm : ∀ l, |(S l : ℝ)| ≤ Smax) (hLm : ∀ l, |(Λ l : ℝ)| ≤ Lmax) :
    |(((∑ l, S l / 2 ^ r₁ * Λ l) / 2 ^ r₂ : ℤ) : ℝ) / 2 ^ p -
        ∑ l, (S l : ℝ) / (2 ^ (62 + D) * lam l) * Lc l| ≤
      L * Smax / 2 ^ (63 + D + q) + L * Lmax * 2 ^ r₁ / 2 ^ (62 + D + q) + 1 / 2 ^ p := by
  set X : ℤ := ∑ l, S l / 2 ^ r₁ * Λ l
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have hE : (2 : ℝ) ^ (62 + D + q) = 2 ^ p * 2 ^ r₂ * 2 ^ r₁ := by rw [← pow_add, ← pow_add, hp]
  -- the floor at `2^r₂`
  have h1 : |(((X / 2 ^ r₂ : ℤ) : ℝ)) / 2 ^ p - (X : ℝ) / 2 ^ (p + r₂)| ≤ 1 / 2 ^ p := by
    have := abs_ediv_two_pow_sub_le X r₂
    rw [pow_add, show (X : ℝ) / (2 ^ p * 2 ^ r₂) = ((X : ℝ) / 2 ^ r₂) / 2 ^ p by ring,
      ← sub_div, abs_div, abs_of_pos hP]
    exact div_le_div_of_nonneg_right this hP.le
  -- the floors at `2^r₁`
  have h2 : |(X : ℝ) / 2 ^ (p + r₂) - ∑ l, (S l : ℝ) * Λ l / 2 ^ (62 + D + q)| ≤
      L * Lmax * 2 ^ r₁ / 2 ^ (62 + D + q) := by
    have hX : (X : ℝ) / 2 ^ (p + r₂) = ∑ l, ((S l / 2 ^ r₁ : ℤ) : ℝ) * 2 ^ r₁ * Λ l /
        2 ^ (62 + D + q) := by
      rw [hE, pow_add]
      simp only [X]
      push_cast
      rw [sum_div]
      exact sum_congr rfl fun l _ ↦ by field_simp
    rw [hX, ← sum_sub_distrib]
    calc _ ≤ ∑ l : Fin L, |((S l / 2 ^ r₁ : ℤ) : ℝ) * 2 ^ r₁ * Λ l / 2 ^ (62 + D + q) -
          (S l : ℝ) * Λ l / 2 ^ (62 + D + q)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin L, Lmax * 2 ^ r₁ / 2 ^ (62 + D + q) := by
          refine sum_le_sum fun l _ ↦ ?_
          have hb := ediv_two_pow_bounds (S l) r₁
          have hb1 : ((2 : ℝ) ^ r₁ * ((S l / 2 ^ r₁ : ℤ) : ℝ)) ≤ (S l : ℝ) := by exact_mod_cast hb.1
          have hb2 : (S l : ℝ) < 2 ^ r₁ * ((S l / 2 ^ r₁ : ℤ) : ℝ) + 2 ^ r₁ := by
            exact_mod_cast hb.2
          rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (62 + D + q))]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [show ((S l / 2 ^ r₁ : ℤ) : ℝ) * 2 ^ r₁ * Λ l - (S l : ℝ) * Λ l =
            (2 ^ r₁ * ((S l / 2 ^ r₁ : ℤ) : ℝ) - S l) * Λ l by ring, abs_mul]
          have h3 : |2 ^ r₁ * ((S l / 2 ^ r₁ : ℤ) : ℝ) - S l| ≤ 2 ^ r₁ := by
            rw [abs_le]; constructor <;> linarith
          calc _ ≤ 2 ^ r₁ * Lmax := mul_le_mul h3 (hLm l) (abs_nonneg _) (by positivity)
            _ = Lmax * 2 ^ r₁ := by ring
      _ = L * Lmax * 2 ^ r₁ / 2 ^ (62 + D + q) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- the rounding of the Laurent coefficients
  have h3 : |∑ l, (S l : ℝ) * Λ l / 2 ^ (62 + D + q) -
      ∑ l, (S l : ℝ) / (2 ^ (62 + D) * lam l) * Lc l| ≤ L * Smax / 2 ^ (63 + D + q) := by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ l : Fin L, |(S l : ℝ) * Λ l / 2 ^ (62 + D + q) -
          (S l : ℝ) / (2 ^ (62 + D) * lam l) * Lc l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin L, Smax / 2 ^ (63 + D + q) := by
          refine sum_le_sum fun l _ ↦ ?_
          have hl := hlam l
          have e : (S l : ℝ) * Λ l / 2 ^ (62 + D + q) - (S l : ℝ) / (2 ^ (62 + D) * lam l) * Lc l =
              (S l : ℝ) / 2 ^ (62 + D + q) * ((Λ l : ℝ) - 2 ^ q * Lc l / lam l) := by
            rw [pow_add (2 : ℝ) (62 + D) q]; field_simp
          rw [e, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (62 + D + q))]
          calc _ ≤ Smax / 2 ^ (62 + D + q) * (1 / 2) :=
                mul_le_mul (div_le_div_of_nonneg_right (hSm l) (by positivity)) (hΛ l)
                  (abs_nonneg _) (by have := (abs_nonneg _).trans (hSm l); positivity)
            _ = Smax / 2 ^ (63 + D + q) := by
                rw [show 63 + D + q = (62 + D + q) + 1 by ring, pow_succ]; ring
      _ = L * Smax / 2 ^ (63 + D + q) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc _ ≤ |(((X / 2 ^ r₂ : ℤ) : ℝ)) / 2 ^ p - (X : ℝ) / 2 ^ (p + r₂)| +
        |(X : ℝ) / 2 ^ (p + r₂) - ∑ l, (S l : ℝ) * Λ l / 2 ^ (62 + D + q)| +
        |∑ l, (S l : ℝ) * Λ l / 2 ^ (62 + D + q) -
          ∑ l, (S l : ℝ) / (2 ^ (62 + D) * lam l) * Lc l| := by
        have := abs_sub_le ((((X / 2 ^ r₂ : ℤ) : ℝ)) / 2 ^ p)
          (∑ l, (S l : ℝ) * Λ l / 2 ^ (62 + D + q)) (∑ l, (S l : ℝ) / (2 ^ (62 + D) * lam l) * Lc l)
        have := abs_sub_le ((((X / 2 ^ r₂ : ℤ) : ℝ)) / 2 ^ p) ((X : ℝ) / 2 ^ (p + r₂))
          (∑ l, (S l : ℝ) * Λ l / 2 ^ (62 + D + q))
        linarith
    _ ≤ _ := by linarith

/-- A finite linear combination of Laurent cosine series evaluates by combining their
coefficients. -/
theorem laurentCos_smul_sum {ι : Type*} (s : Finset ι) (T : ℕ) (h : ι → ℝ) (φ : ι → ℕ → ℝ)
    (θ : ℝ) : ∑ x ∈ s, h x * laurentCos T (φ x) θ =
      laurentCos T (fun i ↦ ∑ x ∈ s, h x * φ x i) θ := by
  rw [laurentCos_sum]
  exact sum_congr rfl fun x _ ↦ by rw [← laurentCos_smul]

/-- **A factor from the rounded Laurent rows.** -/
theorem abs_factor_sub_laurent_le {Mβ Mθ n₁ L T D q r₁ r₂ p : ℕ} (Tb : TrigPoly2 Mβ Mθ ℝ)
    (c : Fin n₁ → Fin L → ℝ) (βp : (Fin 2 → ℕ → ℝ) → ℕ → ℝ)
    (θp : (Fin 2 → ℕ → ℝ) → Fin L → ℝ)
    (hF : ∀ A Θ, Tb.approxEval A Θ = ∑ l : Fin L, (∑ m : Fin n₁, c m l * βp A m) * θp Θ l)
    (A' : Fin 2 → ℕ → ℝ) (β θ : ℝ) (w : ℕ → ℝ)
    (hβ1 : ∀ m : Fin n₁, |βp (trigModes β) m| ≤ w m)
    (hβ2 : ∀ m : Fin n₁, |βp (trigModes β) m - βp A' m| ≤ w m * (1 / 2 ^ 62))
    (sθ : ℝ) (hs : |sθ| ≤ 1) (Lc : Fin L → ℕ → ℝ)
    (hθp : ∀ l, θp (trigModes θ) l = sθ * laurentCos T (Lc l) θ)
    {Tθ : ℝ} (hT : ∀ l, |θp (trigModes θ) l| ≤ Tθ)
    (hp : p + r₂ + r₁ = 62 + D + q) (lam : Fin L → ℝ) (hlam : ∀ l, 0 < lam l)
    (S : Fin L → ℤ) (hS : ∀ l, (S l : ℝ) = 2 ^ (62 + D) * lam l * ∑ m, c m l * βp A' m)
    (Λ : Fin L → ℕ → ℤ) (hΛ : ∀ l, ∀ i < 2 * T + 1, |(Λ l i : ℝ) - 2 ^ q * Lc l i / lam l| ≤ 1 / 2)
    {Smax Lmax : ℝ} (hSm : ∀ l, |(S l : ℝ)| ≤ Smax)
    (hLm : ∀ l, ∀ i < 2 * T + 1, |(Λ l i : ℝ)| ≤ Lmax) :
    |Tb.eval β θ - sθ * laurentCos T (fun i ↦
        (((∑ l, S l / 2 ^ r₁ * Λ l i) / 2 ^ r₂ : ℤ) : ℝ) / 2 ^ p) θ| ≤
      (∑ l : Fin L, ∑ m : Fin n₁, |c m l| * w m) * (1 / 2 ^ 62 * Tθ) +
        (2 * T + 1) * (L * Smax / 2 ^ (63 + D + q) + L * Lmax * 2 ^ r₁ / 2 ^ (62 + D + q) +
          1 / 2 ^ p) := by
  have hstep1 : |Tb.eval β θ - Tb.approxEval A' (trigModes θ)| ≤
      (∑ l : Fin L, ∑ m : Fin n₁, |c m l| * w m) * (1 / 2 ^ 62 * Tθ) := by
    rw [Tb.eval_eq_approxEval, hF, hF]
    have := abs_sepSum_sub_le univ univ c (fun m : Fin n₁ ↦ βp (trigModes β) m)
      (fun m : Fin n₁ ↦ βp A' m) (fun m : Fin n₁ ↦ w m) (θp (trigModes θ)) (θp (trigModes θ))
      (ε := 1 / 2 ^ 62) (et := 0) (by positivity) (fun m _ ↦ hβ2 m) (fun m _ ↦ hβ1 m)
      (fun l _ ↦ hT l) (fun l _ ↦ by simp)
    simpa using this
  have hstep2 : Tb.approxEval A' (trigModes θ) = sθ * laurentCos T (fun i ↦
      ∑ l : Fin L, (S l : ℝ) / (2 ^ (62 + D) * lam l) * Lc l i) θ := by
    rw [hF]
    have hh : ∀ l, ∑ m, c m l * βp A' m = (S l : ℝ) / (2 ^ (62 + D) * lam l) := by
      intro l; rw [hS l]; have := hlam l; field_simp
    simp only [hh, hθp]
    rw [← laurentCos_smul_sum, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  have hstep3 : |sθ * laurentCos T (fun i ↦ ∑ l : Fin L, (S l : ℝ) / (2 ^ (62 + D) * lam l) *
      Lc l i) θ - sθ * laurentCos T (fun i ↦ (((∑ l, S l / 2 ^ r₁ * Λ l i) / 2 ^ r₂ : ℤ) : ℝ) /
        2 ^ p) θ| ≤ (2 * T + 1) * (L * Smax / 2 ^ (63 + D + q) +
          L * Lmax * 2 ^ r₁ / 2 ^ (62 + D + q) + 1 / 2 ^ p) := by
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hs).trans ?_
    refine (abs_laurentCos_sub_le' _ _ _ _).trans ?_
    calc _ ≤ ∑ _i ∈ range (2 * T + 1), (L * Smax / 2 ^ (63 + D + q) +
          L * Lmax * 2 ^ r₁ / 2 ^ (62 + D + q) + 1 / 2 ^ p) := by
          refine sum_le_sum fun i hi ↦ ?_
          rw [abs_sub_comm]
          exact abs_roundedCoeff_sub_le hp lam hlam S (fun l ↦ Λ l i) (fun l ↦ Lc l i)
            (fun l ↦ hΛ l i (mem_range.mp hi)) hSm (fun l ↦ hLm l i (mem_range.mp hi))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  calc _ ≤ |Tb.eval β θ - Tb.approxEval A' (trigModes θ)| +
        |Tb.approxEval A' (trigModes θ) - sθ * laurentCos T (fun i ↦
          (((∑ l, S l / 2 ^ r₁ * Λ l i) / 2 ^ r₂ : ℤ) : ℝ) / 2 ^ p) θ| := abs_sub_le _ _ _
    _ ≤ _ := by
        have h1 := hstep1
        rw [hstep2] at h1 ⊢
        exact add_le_add h1 hstep3

/-! ### The rounded Laurent coefficients -/

/-- Rounding a nonnegative rational to an integer incurs absolute error at most one half for a
positive denominator. -/
theorem abs_roundNat_sub_le (n : ℕ) {d : ℕ} (hd : 0 < d) :
    |(roundNat n d : ℝ) - (n : ℝ) / d| ≤ 1 / 2 := by
  unfold roundNat
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := Nat.div_add_mod (2 * n + d) (2 * d)
  have h2 := Nat.mod_lt (2 * n + d) (show 0 < 2 * d by omega)
  set Q := (2 * n + d) / (2 * d)
  set R := (2 * n + d) % (2 * d)
  have e : (2 * (n : ℝ) + d) = 2 * d * Q + R := by exact_mod_cast h1.symm
  have hR : (R : ℝ) < 2 * d := by exact_mod_cast h2
  have hR0 : (0 : ℝ) ≤ R := by positivity
  have hn : (n : ℝ) / d = Q + (R - d) / (2 * d) := by field_simp; linarith
  rw [hn, abs_le]
  constructor
  · have : ((R : ℝ) - d) / (2 * d) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · have : -(1 / 2 : ℝ) ≤ ((R : ℝ) - d) / (2 * d) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith

/-- Every angular-kind normalization scale is strictly positive. -/
theorem kindScale_pos (κ l : ℕ) : 0 < kindScale κ l := by
  unfold kindScale; split_ifs <;> positivity

/-- Every cosine-coefficient denominator is strictly positive. -/
theorem cosDenom_pos (L κ : ℕ) : 0 < cosDenom L κ := by
  unfold cosDenom; split_ifs <;> positivity

/-- The sign attached to each cosine kind has absolute value one. -/
theorem cosSign_abs (κ : ℕ) : |(cosSign κ : ℝ)| = 1 := by
  unfold cosSign; split_ifs <;> simp

/-- The rounded Laurent coefficients are within `1/2` of `2^q` times the exact ones over the
angular scale. -/
theorem abs_laurentCoeffInt_sub_le (L T q κ l i : ℕ) :
    |(laurentCoeffInt L T q κ l i : ℝ) - 2 ^ q * laurentExact L T κ l i / kindScale κ l| ≤
      1 / 2 := by
  have hks := kindScale_pos κ l
  have hd := cosDenom_pos L κ
  set m : ℕ := if freqOf T i = 0 then 2 else 1 with hm
  have hex : 2 ^ q * laurentExact L T κ l i / kindScale κ l = (cosSign κ : ℝ) *
      ((2 ^ q * cosNumer L κ l (freqOf T i) * m : ℕ) : ℝ) /
        ((2 * cosDenom L κ * kindScale κ l : ℕ) : ℝ) := by
    unfold laurentExact
    by_cases h0 : freqOf T i = 0
    · rw [ite_eq_left h0, show m = 2 by rw [hm, ite_eq_left h0], h0]
      push_cast
      field_simp
    · rw [ite_eq_right h0, show m = 1 by rw [hm, ite_eq_right h0]]
      push_cast
      field_simp
  rw [hex]
  unfold laurentCoeffInt laurentCoeffNat
  rw [← hm]
  set N := 2 ^ q * cosNumer L κ l (freqOf T i) * m
  set Dd := 2 * cosDenom L κ * kindScale κ l
  have h := abs_roundNat_sub_le N (d := Dd) (by positivity)
  have e : ((cosSign κ * (roundNat N Dd : ℤ) : ℤ) : ℝ) - (cosSign κ : ℝ) * (N : ℝ) / (Dd : ℝ) =
      (cosSign κ : ℝ) * ((roundNat N Dd : ℝ) - (N : ℝ) / Dd) := by push_cast; ring
  rw [e, abs_mul, cosSign_abs, one_mul]
  exact h

/-! ### The cosine parts of the program -/

namespace LaurentKernel

variable {K : LaurentKernel} {Dmax Lmax : ℕ}

/-- The data of the field `j` of the program are the coefficients of `F`. -/
structure FieldData (K : LaurentKernel) (F : DecayingCoefficients K.M K.L) (j D : ℕ) : Prop where
  /-- For m < K.M and l < K.L, the radial coefficient is dataVal 0 m (K.L*j+l) divided by 2^D. -/
  rad : ∀ (m : Fin K.M) (l : Fin K.L),
    F.radial m l = (K.dataVal 0 m (K.L * j + l) : ℝ) / (angularScale 0 l * 2 ^ D)
  /-- For m < K.M + 1 and l < K.L, the overwritten polar coefficient is dataVal 1 m (K.L*j+l)
  divided by 4*(2*l+2)*(2*l+3)*2^D. -/
  pol : ∀ (m : Fin (K.M + 1)) (l : Fin K.L),
    F.overwrittenPolar m l = (K.dataVal 1 m (K.L * j + l) : ℝ) / (angularScale 2 l * 2 ^ D)
  /-- For m < K.M and l < K.L, the swirl coefficient is dataVal 2 m (K.L*j+l) divided by 2^D. -/
  sw : ∀ (m : Fin K.M) (l : Fin K.L),
    F.swirl m l = (K.dataVal 2 m (K.L * j + l) : ℝ) / (angularScale 4 l * 2 ^ D)

/-- The signed β coefficient word equals `2^62` times the corresponding weighted word-mode β
factor. -/
theorem cast_coefVal {βk : Bool} (a : ℕ) {m : ℕ} (hm : m ≤ K.M) :
    (K.coefVal βk a m : ℝ) = 2 ^ 62 * betaPart βk (wordModes K.N K.lit a) m := by
  cases βk
  · unfold coefVal
    rw [betaOffset_false]
    unfold betaCoef
    rw [Bool.cond_false, betaPart, Bool.cond_false, ← betaSinCoef_sub K.N K.lit a m]
    push_cast; rfl
  · unfold coefVal betaCoef
    rw [betaOffset_true, Bool.cond_true, betaPart, Bool.cond_true,
      ← betaDSinCoef_sub (N := K.N) (lit := K.lit) (a := a) hm]
    push_cast; rfl

/-- The first-stage integer of a column: `2^(62+D) λ ∑_m c_{ml} β_m` at the words. -/
theorem cast_stageOneVal (a A : ℕ) (βk : Bool) {j : ℕ} (l : ℕ) {D : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (c : Fin (K.nrows A) → ℝ)
    (hc : ∀ m : Fin (K.nrows A), c m = (K.dataVal A m (K.L * j + l) : ℝ) / (lam * 2 ^ D)) :
    (K.stageOneVal a A βk (K.L * j + l) : ℝ) =
      2 ^ (62 + D) * lam * ∑ m, c m * betaPart βk (wordModes K.N K.lit a) m := by
  unfold stageOneVal
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ (K.coefVal βk a m : ℝ) *
    (K.dataVal A m (K.L * j + l) : ℝ)), mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [cast_coefVal a (by have := m.isLt; have := nrows_le (K := K) A; omega), hc m, pow_add]
  field_simp

/-- The cosine kind of the block `t` of the group `g`. -/
def groupKind (g t : ℕ) : ℕ :=
  match g, t with
  | 0, 0 => 0
  | 0, _ => 1
  | 1, 0 => 2
  | 1, _ => 3
  | 2, 0 => 5
  | 2, _ => 4
  | 3, _ => 0
  | 4, _ => 2
  | _, _ => 5

/-- A decoded cosine-part coefficient is the sum of first-stage values times Laurent coefficients,
with shifts `r₁` and `r₂`. -/
theorem cosPartVal_eq (a v j i : ℕ) :
    K.cosPartVal a v j i = (∑ l : Fin K.L, K.stageOneVal a (groupArray (partGroup v).1)
      (groupBeta (partGroup v).1) (K.L * j + l) / 2 ^ K.r₁ *
        K.lamVal (partGroup v).1 l (K.q * (partGroup v).2 + i)) / 2 ^ K.r₂ := by
  unfold cosPartVal blockVal stageTwoVal shiftedVal
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ K.stageOneVal a (groupArray (partGroup v).1)
    (groupBeta (partGroup v).1) (K.L * j + l) / 2 ^ K.r₁ *
      K.lamVal (partGroup v).1 l (K.q * (partGroup v).2 + i))]

/-- **One factor of one field.** The bridge for the cosine part `v` with group `(g, t)`, data
array `A`, `β` kind `βk`, data scale `lam`, old angular kind `κ₀` and cosine kind `κ`. -/
theorem abs_factor_sub_cosPart_le (hK : K.Valid Dmax Lmax) (hN : 0 < K.N)
    (hlit : WordsSound K.N K.lit) {j D qΛ p : ℕ}
    (hp : p + K.r₂ + K.r₁ = 62 + D + qΛ) (a v : ℕ) {g t A n₁ : ℕ} {βk : Bool}
    (hgt : partGroup v = (g, t)) (hA : groupArray g = A) (hβ : groupBeta g = βk)
    (hn₁ : K.nrows A = n₁) {Mβ Mθ : ℕ} (Tb : TrigPoly2 Mβ Mθ ℝ)
    (c : Fin n₁ → Fin K.L → ℝ) (κ₀ κ : ℕ)
    (hF : ∀ A' Θ, Tb.approxEval A' Θ = ∑ l : Fin K.L,
      (∑ m : Fin n₁, c m l * betaPart βk A' m) * angularPart K.L κ₀ Θ l)
    (lam : Fin K.L → ℝ) (hlam0 : ∀ l, 0 < lam l)
    (hc : ∀ m l, c m l = (K.dataVal A m (K.L * j + l) : ℝ) / (lam l * 2 ^ D))
    (hscale : ∀ l : Fin K.L, (kindScale κ l : ℝ) = lam l)
    (hlam : ∀ l < K.L, ∀ i < K.q, K.lamVal g l (K.q * t + i) =
      laurentCoeffInt K.L K.T qΛ κ l i)
    (θ sθ : ℝ) (hs : |sθ| ≤ 1)
    (hθp : ∀ l : Fin K.L, angularPart K.L κ₀ (trigModes θ) l =
      sθ * laurentCos K.T (laurentExact K.L K.T κ l) θ)
    {Tθ : ℝ} (hTθ : ∀ l, |angularPart K.L κ₀ (trigModes θ) l| ≤ Tθ) {Smax : ℝ}
    (hSm : ∀ l < K.L, |(K.stageOneVal a A βk (K.L * j + l) : ℝ)| ≤ Smax) :
    |Tb.eval ((a : ℝ) * Real.pi / (2 * K.N)) θ -
        sθ * laurentCos K.T (fun i ↦ (K.cosPartVal a v j i : ℝ) / 2 ^ p) θ| ≤
      (∑ l : Fin K.L, ∑ m : Fin n₁, |c m l| * betaWeight βk m) * (1 / 2 ^ 62 * Tθ) +
        (2 * K.T + 1) * (K.L * Smax / 2 ^ (63 + D + qΛ) +
          K.L * Lmax * 2 ^ K.r₁ / 2 ^ (62 + D + qΛ) + 1 / 2 ^ p) := by
  subst hn₁
  have hq : K.q = 2 * K.T + 1 := rfl
  have hcp : (fun i ↦ (K.cosPartVal a v j i : ℝ) / 2 ^ p) = fun i ↦
      (((∑ l : Fin K.L, K.stageOneVal a A βk (K.L * j + l) / 2 ^ K.r₁ *
          K.lamVal g l (K.q * t + i)) / 2 ^ K.r₂ : ℤ) : ℝ) / 2 ^ p := by
    funext i; rw [cosPartVal_eq, hgt]; simp only [hA, hβ]
  have hgt' := partGroup_lt v
  rw [hgt] at hgt'
  rw [hcp]
  refine abs_factor_sub_laurent_le Tb c (betaPart βk)
    (angularPart K.L κ₀) hF (wordModes K.N K.lit a) _ θ
    (betaWeight βk) (fun m ↦ ?_) (fun m ↦ ?_) sθ hs
    (fun l ↦ laurentExact K.L K.T κ l) hθp hTθ hp lam hlam0
    (fun l ↦ K.stageOneVal a A βk (K.L * j + l))
    (fun l ↦ ?_) (fun l i ↦ K.lamVal g l (K.q * t + i))
    (fun l i hi ↦ ?_) (fun l ↦ hSm l l.isLt) (fun l i hi ↦ ?_)
  · cases βk
    · simpa [betaPart, betaWeight] using abs_sinPart_trigModes_le _ m
    · simpa [betaPart, betaWeight] using abs_dsinPart_trigModes_le _ m
  · cases βk
    · simpa [betaPart, betaWeight] using abs_sinPart_sub_le hN hlit a m
    · simpa [betaPart, betaWeight] using abs_dsinPart_sub_le hN hlit a m
  · exact cast_stageOneVal a _ _ l (lam l) (hlam0 l) (fun m ↦ c m l) (fun m ↦ hc m l)
  · rw [hlam l l.isLt i (by rw [hq]; exact hi), ← hscale l]
    exact abs_laurentCoeffInt_sub_le _ _ _ _ _ _
  · have := hK.lam_bound g hgt'.1 l l.isLt (K.q * t + i) (by
      have ht := hgt'.2
      have : K.q * t + i < K.q * (t + 1) := by rw [hq] at *; nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_left _ ht))
    unfold lamVal at this ⊢
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast this

/-- The factor `sin θ` of the transported values `1, 2, 4, 5, 6`. -/
def sinFactor (v : ℕ) (θ : ℝ) : ℝ :=
  if v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5 ∨ v = 6 then Real.sin θ else 1

/-- The error of the transported value `v` of a field from the rounded Laurent rows. -/
def partError (K : LaurentKernel) (F : DecayingCoefficients K.M K.L) (Tang : ℕ → ℝ)
    (D qΛ p : ℕ) (Lmax : ℕ) (Smax : ℝ) (v : ℕ) : ℝ :=
  fieldCoeffSum F (factorArray v) (factorBeta v) * (1 / 2 ^ 62 * Tang (factorAngular v)) +
    (2 * K.T + 1) * (K.L * Smax / 2 ^ (63 + D + qΛ) +
      K.L * Lmax * 2 ^ K.r₁ / 2 ^ (62 + D + qΛ) + 1 / 2 ^ p)

/-- **The transported values from the cosine parts of the program.** -/
theorem abs_transportedValue_sub_cosPart_le (hK : K.Valid Dmax Lmax) (hT : K.T = 2 * K.L)
    (hN : 0 < K.N) (hlit : WordsSound K.N K.lit) {F : DecayingCoefficients K.M K.L}
    {j D : ℕ} (hF : K.FieldData F j D) {qΛ p : ℕ}
    (hlam : ∀ g < 6, ∀ t < groupSize g, ∀ l < K.L, ∀ i < K.q,
      K.lamVal g l (K.q * t + i) = laurentCoeffInt K.L K.T qΛ (groupKind g t) l i)
    (hp : p + K.r₂ + K.r₁ = 62 + D + qΛ) (a : ℕ) {Smax : ℝ}
    (hSm : ∀ g < 6, ∀ l < K.L,
      |(K.stageOneVal a (groupArray g) (groupBeta g) (K.L * j + l) : ℝ)| ≤ Smax)
    {Tang : ℕ → ℝ} (hTa : ∀ κ < 7, ∀ (l : Fin K.L) (θ : ℝ),
      |angularPart K.L κ (trigModes θ) l| ≤ Tang κ) (v : Fin 10) (θ : ℝ) :
    |transportedValues F ((a : ℝ) * Real.pi / (2 * K.N)) θ v -
        sinFactor v θ * laurentCos K.T (fun i ↦ (K.cosPartVal a v j i : ℝ) / 2 ^ p) θ| ≤
      partError K F Tang D qΛ p Lmax Smax v := by
  have hs1 : ∀ l : Fin K.L, (kindScale 0 l : ℝ) = angularScale 0 l := fun l ↦ by
    simp [kindScale, angularScale]
  have hs2 : ∀ l : Fin K.L, (kindScale 2 l : ℝ) = angularScale 2 l := fun l ↦ by
    simp [kindScale, angularScale]
  have hs3 : ∀ l : Fin K.L, (kindScale 3 l : ℝ) = angularScale 2 l := fun l ↦ by
    simp [kindScale, angularScale]
  have hs1' : ∀ l : Fin K.L, (kindScale 1 l : ℝ) = angularScale 0 l := fun l ↦ by
    simp [kindScale, angularScale]
  have hs4 : ∀ l : Fin K.L, (kindScale 4 l : ℝ) = angularScale 4 l := fun l ↦ by
    simp [kindScale, angularScale]
  have hs5 : ∀ l : Fin K.L, (kindScale 5 l : ℝ) = angularScale 4 l := fun l ↦ by
    simp [kindScale, angularScale]
  have hpos : ∀ κ (l : Fin K.L), (0 : ℝ) < angularScale κ l := fun κ l ↦ by
    unfold angularScale
    cases (Nat.beq κ 2 || Nat.beq κ 3)
    · simp
    · simp only [Bool.cond_true]; positivity
  have hW : K.T = 2 * K.L := hT
  unfold partError
  fin_cases v
  · have := abs_factor_sub_cosPart_le hK hN hlit hp a 0 (g := 0) (t := 0) (A := 0)
      (βk := false) rfl rfl rfl (by simp only [nrows]; rfl) F.radialTrig F.radial 0 0
      (fun A Θ ↦ by rw [DecayingCoefficients.approxEval_radialTrig]; rfl)
      (fun l ↦ (angularScale 0 l : ℝ)) (fun l ↦ hpos 0 l) (fun m l ↦ hF.rad m l) hs1
      (fun l hl i hi ↦ hlam 0 (by norm_num) 0 (by simp [groupSize]) l hl i hi) θ 1 (by simp)
      (fun l ↦ by rw [one_mul, hW]; exact radialPart_eq_laurent l θ)
      (hTa 0 (by norm_num) · θ) (fun l hl ↦ hSm 0 (by norm_num) l hl)
    have hsf : sinFactor 0 θ = 1 := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_factor_sub_cosPart_le hK hN hlit hp a 1 (g := 1) (t := 0) (A := 1)
      (βk := false) rfl rfl rfl (by simp only [nrows]; rfl) F.polarTrig F.overwrittenPolar 2 2
      (fun A Θ ↦ by rw [DecayingCoefficients.approxEval_polarTrig]; rfl)
      (fun l ↦ (angularScale 2 l : ℝ)) (fun l ↦ hpos 2 l) (fun m l ↦ hF.pol m l) hs2
      (fun l hl i hi ↦ hlam 1 (by norm_num) 0 (by simp [groupSize]) l hl i hi)
      θ (Real.sin θ) (Real.abs_sin_le_one θ)
      (fun l ↦ by rw [hW]; exact polarPart_eq_laurent l θ)
      (hTa 2 (by norm_num) · θ) (fun l hl ↦ hSm 1 (by norm_num) l hl)
    have hsf : sinFactor 1 θ = Real.sin θ := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_factor_sub_cosPart_le hK hN hlit hp a 2 (g := 2) (t := 0) (A := 2)
      (βk := false) rfl rfl rfl (by simp only [nrows]; rfl) F.swirlTrig F.swirl 4 5
      (fun A Θ ↦ by rw [DecayingCoefficients.approxEval_swirlTrig]; rfl)
      (fun l ↦ (angularScale 4 l : ℝ)) (fun l ↦ hpos 4 l) (fun m l ↦ hF.sw m l) hs5
      (fun l hl i hi ↦ hlam 2 (by norm_num) 0 (by simp [groupSize]) l hl i hi)
      θ (Real.sin θ) (Real.abs_sin_le_one θ)
      (fun l ↦ by rw [hW]; exact swirlPart_eq_laurent l θ)
      (hTa 4 (by norm_num) · θ) (fun l hl ↦ hSm 2 (by norm_num) l hl)
    have hsf : sinFactor 2 θ = Real.sin θ := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_factor_sub_cosPart_le hK hN hlit hp a 3 (g := 3) (t := 0) (A := 0)
      (βk := true) rfl rfl rfl (by simp only [nrows]; rfl) F.radialTrig.dβ F.radial 0 0
      (fun A Θ ↦ by rw [DecayingCoefficients.approxEval_dβ_radialTrig]; rfl)
      (fun l ↦ (angularScale 0 l : ℝ)) (fun l ↦ hpos 0 l) (fun m l ↦ hF.rad m l) hs1
      (fun l hl i hi ↦ hlam 3 (by norm_num) 0 (by simp [groupSize]) l hl i hi) θ 1 (by simp)
      (fun l ↦ by rw [one_mul, hW]; exact radialPart_eq_laurent l θ)
      (hTa 0 (by norm_num) · θ) (fun l hl ↦ hSm 3 (by norm_num) l hl)
    have hsf : sinFactor 3 θ = 1 := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_factor_sub_cosPart_le hK hN hlit hp a 4 (g := 4) (t := 0) (A := 1)
      (βk := true) rfl rfl rfl (by simp only [nrows]; rfl) F.polarTrig.dβ F.overwrittenPolar 2 2
      (fun A Θ ↦ by rw [DecayingCoefficients.approxEval_dβ_polarTrig]; rfl)
      (fun l ↦ (angularScale 2 l : ℝ)) (fun l ↦ hpos 2 l) (fun m l ↦ hF.pol m l) hs2
      (fun l hl i hi ↦ hlam 4 (by norm_num) 0 (by simp [groupSize]) l hl i hi)
      θ (Real.sin θ) (Real.abs_sin_le_one θ)
      (fun l ↦ by rw [hW]; exact polarPart_eq_laurent l θ)
      (hTa 2 (by norm_num) · θ) (fun l hl ↦ hSm 4 (by norm_num) l hl)
    have hsf : sinFactor 4 θ = Real.sin θ := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_factor_sub_cosPart_le hK hN hlit hp a 5 (g := 5) (t := 0) (A := 2)
      (βk := true) rfl rfl rfl (by simp only [nrows]; rfl) F.swirlTrig.dβ F.swirl 4 5
      (fun A Θ ↦ by rw [DecayingCoefficients.approxEval_dβ_swirlTrig]; rfl)
      (fun l ↦ (angularScale 4 l : ℝ)) (fun l ↦ hpos 4 l) (fun m l ↦ hF.sw m l) hs5
      (fun l hl i hi ↦ hlam 5 (by norm_num) 0 (by simp [groupSize]) l hl i hi)
      θ (Real.sin θ) (Real.abs_sin_le_one θ)
      (fun l ↦ by rw [hW]; exact swirlPart_eq_laurent l θ)
      (hTa 4 (by norm_num) · θ) (fun l hl ↦ hSm 5 (by norm_num) l hl)
    have hsf : sinFactor 5 θ = Real.sin θ := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_factor_sub_cosPart_le hK hN hlit hp a 6 (g := 0) (t := 1) (A := 0)
      (βk := false) rfl rfl rfl (by simp only [nrows]; rfl) F.radialTrig.dθ F.radial 1 1
      (fun A Θ ↦ by rw [DecayingCoefficients.approxEval_dθ_radialTrig]; rfl)
      (fun l ↦ (angularScale 0 l : ℝ)) (fun l ↦ hpos 0 l) (fun m l ↦ hF.rad m l) hs1'
      (fun l hl i hi ↦ hlam 0 (by norm_num) 1 (by simp [groupSize]) l hl i hi)
      θ (Real.sin θ) (Real.abs_sin_le_one θ)
      (fun l ↦ by rw [hW]; exact radialDθPart_eq_laurent l θ)
      (hTa 1 (by norm_num) · θ) (fun l hl ↦ hSm 0 (by norm_num) l hl)
    have hsf : sinFactor 6 θ = Real.sin θ := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_factor_sub_cosPart_le hK hN hlit hp a 7 (g := 1) (t := 1) (A := 1)
      (βk := false) rfl rfl rfl (by simp only [nrows]; rfl) F.polarTrig.dθ F.overwrittenPolar 3 3
      (fun A Θ ↦ by rw [DecayingCoefficients.approxEval_dθ_polarTrig]; rfl)
      (fun l ↦ (angularScale 2 l : ℝ)) (fun l ↦ hpos 2 l) (fun m l ↦ hF.pol m l) hs3
      (fun l hl i hi ↦ hlam 1 (by norm_num) 1 (by simp [groupSize]) l hl i hi) θ 1 (by simp)
      (fun l ↦ by rw [one_mul, hW]; exact polarDθPart_eq_laurent l θ)
      (hTa 3 (by norm_num) · θ) (fun l hl ↦ hSm 1 (by norm_num) l hl)
    have hsf : sinFactor 7 θ = 1 := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_factor_sub_cosPart_le hK hN hlit hp a 8 (g := 2) (t := 1) (A := 2)
      (βk := false) rfl rfl rfl (by simp only [nrows]; rfl) F.swirlTrig.dθ F.swirl 5 4
      (fun A Θ ↦ by rw [DecayingCoefficients.approxEval_dθ_swirlTrig]; rfl)
      (fun l ↦ (angularScale 4 l : ℝ)) (fun l ↦ hpos 4 l) (fun m l ↦ hF.sw m l) hs4
      (fun l hl i hi ↦ hlam 2 (by norm_num) 1 (by simp [groupSize]) l hl i hi) θ 1 (by simp)
      (fun l ↦ by rw [one_mul, hW]; exact swirlDθPart_eq_laurent l θ)
      (hTa 5 (by norm_num) · θ) (fun l hl ↦ hSm 2 (by norm_num) l hl)
    have hsf : sinFactor 8 θ = 1 := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
  · have := abs_factor_sub_cosPart_le hK hN hlit hp a 9 (g := 2) (t := 0) (A := 2)
      (βk := false) rfl rfl rfl (by simp [nrows]) (divSinθ F.swirlTrig) F.swirl 6 5
      (fun A Θ ↦ by rw [DecayingCoefficients.approxEval_divSinθ_swirlTrig]; rfl)
      (fun l ↦ (angularScale 4 l : ℝ)) (fun l ↦ hpos 4 l) (fun m l ↦ hF.sw m l) hs5
      (fun l hl i hi ↦ hlam 2 (by norm_num) 0 (by simp [groupSize]) l hl i hi) θ 1 (by simp)
      (fun l ↦ by rw [one_mul, hW]; exact swirlDivSinPart_eq_laurent l θ)
      (hTa 6 (by norm_num) · θ) (fun l hl ↦ hSm 2 (by norm_num) l hl)
    have hsf : sinFactor 9 θ = 1 := by simp [sinFactor]
    dsimp only
    rw [hsf]
    exact this
end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
