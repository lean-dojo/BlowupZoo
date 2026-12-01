/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FactorModes
public import CAS.Numerics.TwoStageRows
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Factor values of decaying fields at the nodes from packed rows

A factor table of a decaying field is separable (`FactorModes`): its value at `(β, θ)` is
`∑_l (∑_m c_{ml} α_m) τ_l` with the true `β` parts `α_m` (`sin ((2m+2) β)` or
`(2m+2) cos ((2m+2) β)`) and the true angular parts `τ_l`. At the node `β_a = a π / (2N)` the
stored trigonometric words give `β` parts `α̂_m` within `w_m 2^-62` (`wordModes`,
`abs_wordModes_sub_le`), and stored rows give angular values `τ̂_l` within `et`. The value
computed from these in two packed stages (`CAS.Numerics.twoStageRow`) is then within
`(∑ |c_{ml}| w_m) (2^-62 T + (1 + 2^-62) et)` of the exact value, `T` a bound of the angular
parts (`abs_sepSum_sub_le`, `abs_factor_sub_twoStageRow_le`).

The words are those of a literal of 64-bit slots: slot `2k` of `2^62 cos (k π / (2N))` and slot
`2k + 1` of `2^62 sin (k π / (2N))`, within one unit (`WordsSound`), the layout of
`SpectralProfile.trigTableLiteral606` and its companions.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

/-! ### Separable sums -/

/-- Replacing the parts of a separable sum by approximations: `β` parts within `w_m ε` of parts
bounded by `w_m`, angular parts within `et` of parts bounded by `T`. -/
theorem abs_sepSum_sub_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : κ → ι → ℝ)
    (α α' w : κ → ℝ) (τ τ' : ι → ℝ) {ε T et : ℝ} (hε : 0 ≤ ε)
    (hα : ∀ m ∈ t, |α m - α' m| ≤ w m * ε) (hαb : ∀ m ∈ t, |α m| ≤ w m)
    (hτ : ∀ l ∈ s, |τ l| ≤ T) (hτ' : ∀ l ∈ s, |τ l - τ' l| ≤ et) :
    |∑ l ∈ s, (∑ m ∈ t, c m l * α m) * τ l - ∑ l ∈ s, (∑ m ∈ t, c m l * α' m) * τ' l| ≤
      (∑ l ∈ s, ∑ m ∈ t, |c m l| * w m) * (ε * T + (1 + ε) * et) := by
  have hw : ∀ m ∈ t, 0 ≤ w m := fun m hm ↦ (abs_nonneg _).trans (hαb m hm)
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl ↦ ?_)
  set h := ∑ m ∈ t, c m l * α m
  set h' := ∑ m ∈ t, c m l * α' m
  set W := ∑ m ∈ t, |c m l| * w m
  have hhh : |h - h'| ≤ W * ε := by
    rw [← sum_sub_distrib, mul_comm, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
    rw [← mul_sub, abs_mul]
    calc |c m l| * |α m - α' m| ≤ |c m l| * (w m * ε) :=
          mul_le_mul_of_nonneg_left (hα m hm) (abs_nonneg _)
      _ = ε * (|c m l| * w m) := by ring
  have hhb : |h| ≤ W := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hαb m hm) (abs_nonneg _)
  have hh'b : |h'| ≤ W * (1 + ε) := by
    have h1 := abs_sub_abs_le_abs_sub h' h
    rw [abs_sub_comm] at h1
    linarith
  have hW : 0 ≤ W := sum_nonneg fun m hm ↦ mul_nonneg (abs_nonneg _) (hw m hm)
  rw [show h * τ l - h' * τ' l = (h - h') * τ l + h' * (τ l - τ' l) by ring]
  calc |(h - h') * τ l + h' * (τ l - τ' l)| ≤ |h - h'| * |τ l| + |h'| * |τ l - τ' l| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ W * ε * T + W * (1 + ε) * et :=
        add_le_add (mul_le_mul hhh (hτ l hl) (abs_nonneg _) (by positivity))
          (mul_le_mul hh'b (hτ' l hl) (abs_nonneg _) (by positivity))
    _ = W * (ε * T + (1 + ε) * et) := by ring

/-! ### Trigonometric words -/

/-- The literal holds within one unit `2^62 cos (k π / (2N))` in slot `2k` and
`2^62 sin (k π / (2N))` in slot `2k + 1` of width `64`, for `k ≤ 4N`. -/
def WordsSound (N lit : ℕ) : Prop :=
  ∀ k ≤ 4 * N, |(signedSlot 64 (2 * k) lit : ℝ) - 2 ^ 62 * Real.cos (k * Real.pi / (2 * N))| ≤ 1 ∧
    |(signedSlot 64 (2 * k + 1) lit : ℝ) - 2 ^ 62 * Real.sin (k * Real.pi / (2 * N))| ≤ 1

/-- The modes at the node `a π / (2N)` read from the words: `cos` (`i = 0`) and `sin` (`i = 1`) of
frequency `k`, at the reduced index `k a mod 4N`. -/
def wordModes (N lit a : ℕ) : Fin 2 → ℕ → ℝ :=
  fun i k ↦ (signedSlot 64 (2 * (k * a % (4 * N)) + i) lit : ℝ) / 2 ^ 62

/-- The trigonometric functions at `k a π / (2N)` are those at the reduced index. -/
theorem trigMode_mul_node (N : ℕ) (hN : 0 < N) (i : Fin 2) (k a : ℕ) :
    trigMode i ((k : ℝ) * ((a : ℕ) * Real.pi / (2 * N))) =
      trigMode i (((k * a % (4 * N) : ℕ) : ℝ) * Real.pi / (2 * N)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hdiv := Nat.div_add_mod (k * a) (4 * N)
  have hcast : ((k * a : ℕ) : ℝ) = 4 * (N : ℝ) * ((k * a / (4 * N) : ℕ) : ℝ) +
      ((k * a % (4 * N) : ℕ) : ℝ) := by
    have := congrArg (fun n : ℕ ↦ (n : ℝ)) hdiv.symm
    push_cast at this ⊢
    linarith
  have h : (k : ℝ) * ((a : ℕ) * Real.pi / (2 * N)) =
      ((k * a % (4 * N) : ℕ) : ℝ) * Real.pi / (2 * N) + ((k * a / (4 * N) : ℕ) : ℝ) *
        (2 * Real.pi) := by
    have e1 : (k : ℝ) * ((a : ℕ) * Real.pi / (2 * N)) = ((k * a : ℕ) : ℝ) * Real.pi / (2 * N) := by
      push_cast; ring
    rw [e1, hcast]
    field_simp
    ring
  rw [h]
  fin_cases i
  · exact Real.cos_add_nat_mul_two_pi _ _
  · exact Real.sin_add_nat_mul_two_pi _ _

/-- The word modes are within `2^-62` of the exact modes at the node. -/
theorem abs_wordModes_sub_le {N lit : ℕ} (hN : 0 < N) (h : WordsSound N lit) (a : ℕ)
    (i : Fin 2) (k : ℕ) :
    |trigMode i ((k : ℝ) * ((a : ℕ) * Real.pi / (2 * N))) - wordModes N lit a i k| ≤
      1 / 2 ^ 62 := by
  rw [trigMode_mul_node N hN i k a, wordModes]
  have hk : k * a % (4 * N) ≤ 4 * N := (Nat.mod_lt _ (by omega)).le
  obtain ⟨hc, hs⟩ := h _ hk
  have h62 : (0 : ℝ) < 2 ^ 62 := by positivity
  rw [show trigMode i (((k * a % (4 * N) : ℕ) : ℝ) * Real.pi / (2 * N)) -
      (signedSlot 64 (2 * (k * a % (4 * N)) + i) lit : ℝ) / 2 ^ 62 =
      -(((signedSlot 64 (2 * (k * a % (4 * N)) + i) lit : ℝ) -
        2 ^ 62 * trigMode i (((k * a % (4 * N) : ℕ) : ℝ) * Real.pi / (2 * N))) / 2 ^ 62) by
    field_simp; ring, abs_neg, abs_div, abs_of_pos h62]
  refine div_le_div_of_nonneg_right ?_ h62.le
  fin_cases i
  · simpa [trigMode] using hc
  · simpa [trigMode] using hs

/-! ### The `β` parts -/

/-- Each exact β sine factor has absolute value at most one. -/
theorem abs_sinPart_trigModes_le (β : ℝ) (m : ℕ) : |sinPart (trigModes β) m| ≤ 1 := by
  simp only [sinPart, trigModes, trigMode_one]
  exact Real.abs_sin_le_one _

/-- The differentiated β sine factor of index `m` has magnitude at most `2m + 2`. -/
theorem abs_dsinPart_trigModes_le (β : ℝ) (m : ℕ) :
    |dsinPart (trigModes β) m| ≤ 2 * (m : ℝ) + 2 := by
  simp only [dsinPart, trigModes, trigMode_zero, abs_mul]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Sound trigonometric words approximate each β sine factor with absolute error at most `2^-62`. -/
theorem abs_sinPart_sub_le {N lit : ℕ} (hN : 0 < N) (h : WordsSound N lit) (a m : ℕ) :
    |sinPart (trigModes ((a : ℕ) * Real.pi / (2 * N))) m - sinPart (wordModes N lit a) m| ≤
      1 * (1 / 2 ^ 62) := by
  rw [one_mul]
  have := abs_wordModes_sub_le hN h a 1 (2 * m + 2)
  simpa only [sinPart, trigModes, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using this

/-- Sound trigonometric words approximate each differentiated β sine factor with error at most
`(2m + 2) * 2^-62`. -/
theorem abs_dsinPart_sub_le {N lit : ℕ} (hN : 0 < N) (h : WordsSound N lit) (a m : ℕ) :
    |dsinPart (trigModes ((a : ℕ) * Real.pi / (2 * N))) m - dsinPart (wordModes N lit a) m| ≤
      (2 * (m : ℝ) + 2) * (1 / 2 ^ 62) := by
  have := abs_wordModes_sub_le hN h a 0 (2 * m + 2)
  simp only [dsinPart, trigModes, ← mul_sub, abs_mul]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using this

/-! ### A factor value from the two packed stages -/

/-- A separable factor table at the node `(a π / (2N), b π / (2P))` from the two packed stages:
data rows `D m` with `c m l = D_{ml} / (λ_l 2^D)`, biased `β` coefficients `R m` with
`R m - α = 2^62 α̂_m` (`α̂` the word `β` part), angular rows `Θ l` with
`|τ_l - λ_l Θ_{lb} / 2^q| ≤ et`. -/
theorem abs_factor_sub_twoStageRow_le {Mβ Mθ n₁ L : ℕ} (F : TrigPoly2 Mβ Mθ ℝ)
    (c : Fin n₁ → Fin L → ℝ) (βp : (Fin 2 → ℕ → ℝ) → ℕ → ℝ)
    (θp : (Fin 2 → ℕ → ℝ) → Fin L → ℝ)
    (hF : ∀ A Θ, F.approxEval A Θ = ∑ l : Fin L, (∑ m : Fin n₁, c m l * βp A m) * θp Θ l)
    (A' : Fin 2 → ℕ → ℝ) (β θ : ℝ) (w : ℕ → ℝ)
    (hβ1 : ∀ m : Fin n₁, |βp (trigModes β) m| ≤ w m)
    (hβ2 : ∀ m : Fin n₁, |βp (trigModes β) m - βp A' m| ≤ w m * (1 / 2 ^ 62))
    {T et : ℝ} (hT : ∀ l, |θp (trigModes θ) l| ≤ T)
    {w₁ D α ρ d w₂ q₂ t q b : ℕ} (lam : Fin L → ℝ) (R Drow Θrow : ℕ → ℕ)
    (hc : ∀ m l, c m l = (signedSlot w₁ l (Drow m) : ℝ) / (lam l * 2 ^ D))
    (hlam : ∀ l, lam l ≠ 0)
    (hR : ∀ m < n₁, ((R m : ℤ) - α : ℝ) = 2 ^ 62 * βp A' m)
    (het : ∀ l : Fin L, |θp (trigModes θ) l - lam l * (signedSlot w₂ b (Θrow l) : ℝ) / 2 ^ q|
      ≤ et)
    (hD : ∀ m < n₁, Drow m < 2 ^ (w₁ * L)) (hΘ : ∀ l < L, Θrow l < 2 ^ (w₂ * q₂))
    (hRb : ∀ m < n₁, ((R m : ℤ) - α).natAbs ≤ ρ)
    (hDb : ∀ m < n₁, ∀ l < L, (signedSlot w₁ l (Drow m)).natAbs ≤ d)
    (hΘb : ∀ l < L, ∀ n < q₂, (signedSlot w₂ n (Θrow l)).natAbs ≤ t)
    (h₁ : 2 * n₁ * ρ * d < 2 ^ w₁) (h₂ : 2 * L * (n₁ * ρ * d) * t < 2 ^ w₂) (hb : b < q₂) :
    |F.eval β θ - (signedSlot w₂ b (twoStageRow w₁ L n₁ α R Drow w₂ q₂ Θrow) : ℝ) /
      2 ^ (D + 62 + q)| ≤
      (∑ l : Fin L, ∑ m : Fin n₁, |c m l| * w m) * (1 / 2 ^ 62 * T + (1 + 1 / 2 ^ 62) * et) := by
  rw [signedSlot_twoStageRow hD hΘ hRb hDb hΘb h₁ h₂ hb]
  have hval : ((∑ l ∈ range L, (∑ m ∈ range n₁, ((R m : ℤ) - α) * signedSlot w₁ l (Drow m)) *
      signedSlot w₂ b (Θrow l) : ℤ) : ℝ) / 2 ^ (D + 62 + q) =
      ∑ l : Fin L, (∑ m : Fin n₁, c m l * βp A' m) *
        (lam l * (signedSlot w₂ b (Θrow l) : ℝ) / 2 ^ q) := by
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ (∑ m ∈ range n₁, ((R m : ℝ) - α) *
      (signedSlot w₁ l (Drow m) : ℝ)) * (signedSlot w₂ b (Θrow l) : ℝ)), sum_div]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ ((R m : ℝ) - α) * (signedSlot w₁ l (Drow m) : ℝ)),
      sum_mul, sum_div, sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    have hRm := hR m m.isLt
    push_cast at hRm
    rw [hRm, hc m l]
    have := hlam l
    field_simp
    ring
  rw [hval, F.eval_eq_approxEval, hF]
  exact abs_sepSum_sub_le univ univ c (fun m : Fin n₁ ↦ βp (trigModes β) m)
    (fun m : Fin n₁ ↦ βp A' m) (fun m : Fin n₁ ↦ w m)
    (θp (trigModes θ)) (fun l ↦ lam l * (signedSlot w₂ b (Θrow l) : ℝ) / 2 ^ q)
    (by norm_num) (fun m _ ↦ hβ2 m) (fun m _ ↦ hβ1 m) (fun l _ ↦ hT l) (fun l _ ↦ het l)

end NavierStokes.Nonuniqueness.FiniteRank
