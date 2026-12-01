/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientFactorValues
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientNodeCheck
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2MeshNodes

/-!
# The quadratic form of the gradient tables at a node

At a node `(β, θ)` of `[0, π/2] × [0, π]` the scaled gradient matrix `2^60 · 8 s G` is a sum of the
ten factor values times `2^60` (`GradientFactorValues`); the node program reads them, shifted to
`2^60` units, from the slots of the ten factor rows, together with the word of `cos θ`
(`GradientNodeCheck`). With every factor value within `η` units of its slot and the cosine word
within `2^-62`, every entry of the integer matrix is within `Δ = 3 η + 1 + V/4` of the scaled
gradient matrix, `V` a bound of the factor of the entry `(1, 2)`; a passing node test with
`μ = σ²` then gives `quadForm G (β, θ) u ≤ ((σ + 3Δ) / (2^60 · 8 s))² |u|²`
(`quadForm_gradientTrig_le_of_gradientNodeCheck`). `sum_sq_le_of_perturb` is the perturbation
of a quadratic bound by a matrix with small entries.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

/-! ### Perturbation of a quadratic bound -/

/-- If `|h v|² ≤ σ² |v|²` and every entry of `H - h` is at most `Δ`, then
`|H v|² ≤ (σ + 3Δ)² |v|²`. -/
theorem sum_sq_le_of_perturb {H h : Fin 3 → Fin 3 → ℝ} {Δ σ : ℝ} (hΔ : 0 ≤ Δ) (hσ : 0 ≤ σ)
    (hHh : ∀ i k, |H i k - h i k| ≤ Δ) (u : Fin 3 → ℝ)
    (hh : ∑ i, (∑ k, h i k * u k) ^ 2 ≤ σ ^ 2 * ∑ k, u k ^ 2) :
    ∑ i, (∑ k, H i k * u k) ^ 2 ≤ (σ + 3 * Δ) ^ 2 * ∑ k, u k ^ 2 := by
  set U := ∑ k, u k ^ 2
  have hU : 0 ≤ U := sum_nonneg fun k _ ↦ sq_nonneg _
  set p : Fin 3 → ℝ := fun i ↦ ∑ k, h i k * u k
  set q : Fin 3 → ℝ := fun i ↦ ∑ k, (H i k - h i k) * u k
  have hpq : ∀ i, ∑ k, H i k * u k = p i + q i := fun i ↦ by
    simp only [p, q, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have habs : (∑ k, |u k|) ^ 2 ≤ 3 * U := by
    simp only [Fin.sum_univ_three, U]
    nlinarith [sq_abs (u 0), sq_abs (u 1), sq_abs (u 2), sq_nonneg (|u 0| - |u 1|),
      sq_nonneg (|u 1| - |u 2|), sq_nonneg (|u 0| - |u 2|)]
  have hq : ∀ i, q i ^ 2 ≤ Δ ^ 2 * (3 * U) := fun i ↦ by
    have h1 : |q i| ≤ Δ * ∑ k, |u k| := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun k _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hHh i k) (abs_nonneg _)
    have h2 : q i ^ 2 ≤ (Δ * ∑ k, |u k|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc q i ^ 2 ≤ (Δ * ∑ k, |u k|) ^ 2 := h2
      _ = Δ ^ 2 * (∑ k, |u k|) ^ 2 := by ring
      _ ≤ Δ ^ 2 * (3 * U) := mul_le_mul_of_nonneg_left habs (sq_nonneg _)
  have hQ : ∑ i, q i ^ 2 ≤ (3 * Δ) ^ 2 * U := by
    calc ∑ i, q i ^ 2 ≤ ∑ _i : Fin 3, Δ ^ 2 * (3 * U) := sum_le_sum fun i _ ↦ hq i
      _ = (3 * Δ) ^ 2 * U := by simp; ring
  have hPQ : ∑ i, p i * q i ≤ (σ * √U) * (3 * Δ * √U) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ p q).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
      (by positivity))
    · rw [show σ * √U = √(σ ^ 2 * U) by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ]]
      exact Real.sqrt_le_sqrt hh
    · rw [show 3 * Δ * √U = √((3 * Δ) ^ 2 * U) by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hQ
  have hsq : √U * √U = U := Real.mul_self_sqrt hU
  calc ∑ i, (∑ k, H i k * u k) ^ 2 = ∑ i, p i ^ 2 + 2 * ∑ i, p i * q i + ∑ i, q i ^ 2 := by
        simp only [hpq, add_sq, sum_add_distrib, mul_sum]; ring_nf
    _ ≤ σ ^ 2 * U + 2 * ((σ * √U) * (3 * Δ * √U)) + (3 * Δ) ^ 2 * U := by
        gcongr
    _ = (σ + 3 * Δ) ^ 2 * U := by
        have : (σ * √U) * (3 * Δ * √U) = 3 * σ * Δ * (√U * √U) := by ring
        rw [this, hsq]; ring

/-! ### The slots of the factor rows in `2^60` units -/

/-- The factor value read at a node: slot `b` of the row less `c`, shifted right by `sh`. With
`c + 2^(112 + sh) = 2^(w₂ - 1)` it carries the offset `2^112`. -/
def gradientSlotValue (w₂ sh c b R : ℕ) : ℕ := Nat.shiftRight (Nat.sub (slot w₂ b R) c) sh

/-- For a signed slot below `2^(112 + sh)` in absolute value, the shifted slot is below `2^113`
and within one unit of the signed slot over `2^sh`. -/
theorem gradientSlotValue_spec {w₂ sh c : ℕ} (hc : c + 2 ^ (112 + sh) = slotBias w₂) {b R : ℕ}
    (hX : (signedSlot w₂ b R).natAbs < 2 ^ (112 + sh)) :
    gradientSlotValue w₂ sh c b R < 2 ^ 113 ∧
      |(signedSlot w₂ b R : ℝ) / 2 ^ sh - ((gradientSlotValue w₂ sh c b R : ℝ) - 2 ^ 112)| ≤
        1 := by
  have hv : gradientSlotValue w₂ sh c b R = (slot w₂ b R - c) / 2 ^ sh := by
    rw [gradientSlotValue, show ∀ x : ℕ, Nat.shiftRight x sh = x >>> sh from fun _ ↦ rfl,
      Nat.shiftRight_eq_div_pow, Nat.sub_eq]
  have hss : (signedSlot w₂ b R : ℤ) = (slot w₂ b R : ℤ) - slotBias w₂ := rfl
  have hab : |(signedSlot w₂ b R : ℤ)| < 2 ^ (112 + sh) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hX
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hab
  have hc' : ((slotBias w₂ : ℕ) : ℤ) = c + 2 ^ (112 + sh) := by rw [← hc]; push_cast; ring
  have hle : c ≤ slot w₂ b R := by
    have : (c : ℤ) < slot w₂ b R := by linarith
    exact_mod_cast this.le
  set S := slot w₂ b R - c with hS
  have hSz : (S : ℤ) = (signedSlot w₂ b R : ℤ) + 2 ^ (112 + sh) := by
    rw [hS, Nat.cast_sub hle, hss, hc']; ring
  have hSlt : S < 2 ^ (113 + sh) := by
    have : (S : ℤ) < 2 ^ (113 + sh) := by
      rw [hSz, show 113 + sh = (112 + sh) + 1 by ring, pow_succ]; linarith
    exact_mod_cast this
  constructor
  · rw [hv]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, show sh + 113 = 113 + sh by ring]
    exact hSlt
  · have hdiv := Nat.div_add_mod S (2 ^ sh)
    have hmod := Nat.mod_lt S (show 0 < 2 ^ sh by positivity)
    have h1 : ((2 ^ sh * (S / 2 ^ sh) + S % 2 ^ sh : ℕ) : ℝ) = (S : ℝ) := by
      exact_mod_cast hdiv
    have h2 : ((S % 2 ^ sh : ℕ) : ℝ) < 2 ^ sh := by exact_mod_cast hmod
    have h3 : (0 : ℝ) ≤ ((S % 2 ^ sh : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    have hs : (signedSlot w₂ b R : ℝ) = (S : ℝ) - 2 ^ (112 + sh) := by
      have := congrArg (fun x : ℤ ↦ (x : ℝ)) hSz
      push_cast at this
      linarith
    rw [hv, hs]
    set Q : ℝ := ((S / 2 ^ sh : ℕ) : ℝ)
    set r : ℝ := ((S % 2 ^ sh : ℕ) : ℝ)
    have e : (S : ℝ) - 2 ^ (112 + sh) = 2 ^ sh * (Q - 2 ^ 112) + r := by
      rw [← h1, pow_add]; ring
    have hsh : (0 : ℝ) < 2 ^ sh := by positivity
    rw [e, show (2 ^ sh * (Q - 2 ^ 112) + r) / 2 ^ sh - (Q - 2 ^ 112) = r / 2 ^ sh by
      field_simp; ring, abs_of_nonneg (by positivity)]
    exact (div_le_one hsh).mpr h2.le

/-! ### The quadratic form at a node -/

variable {M L : ℕ}

/-- **The entries at a node.** If `8 s G` is given by the factor values `F` as at a node, the
factor values are within `η` of the node values `Y v`, the word `C` is within `2^-62` of `cos θ`
and `|F 8| ≤ V`, every entry of `2^60 · 8 s G` is within `3η + 1 + V/4` of the node matrix. -/
theorem abs_gradientNodeMatrix_sub_le {G : Fin 3 → Fin 3 → ℝ} {F : ℕ → ℝ} {s cθ : ℝ}
    {Y : ℕ → ℕ} {C : ℕ} {η V : ℝ} (hη : 0 ≤ η) (hV : 0 ≤ V)
    (g00 : 8 * s * G 0 0 = F 0) (g01 : 8 * s * G 0 1 = F 3 - F 4) (g02 : 8 * s * G 0 2 = -F 5)
    (g10 : 8 * s * G 1 0 = F 1) (g11 : 8 * s * G 1 1 = F 6 + F 7)
    (g12 : 8 * s * G 1 2 = -(cθ * F 8)) (g20 : 8 * s * G 2 0 = F 2) (g21 : 8 * s * G 2 1 = F 9)
    (g22 : 8 * s * G 2 2 = -(F 0 + F 6 + F 7))
    (hY : ∀ v, Y v < 2 ^ 113) (hC : C < 2 ^ 64)
    (hYV : ∀ v < 10, |2 ^ 60 * F v - gradientNodeValue Y v| ≤ η)
    (hcos : |((C : ℝ) - 2 ^ 63) / 2 ^ 62 - cθ| ≤ 1 / 2 ^ 62) (hcθ : |cθ| ≤ 1) (hV8 : |F 8| ≤ V)
    (i k : Fin 3) :
    |2 ^ 60 * (8 * s * G i k) - (gradientNodeMatrix Y C i k : ℝ)| ≤ 3 * η + 1 + V / 4 := by
  have hΔ : 0 ≤ 3 * η + 1 + V / 4 := by positivity
  -- the entry (1, 2)
  have hq := gradientNodeQuot_spec (hY 8) hC
  have hq1 : (2 : ℝ) ^ 62 * (gradientNodeQuot Y C : ℝ) ≤
      ((C : ℝ) - 2 ^ 63) * ((Y 8 : ℝ) - 2 ^ 112) + 2 ^ 176 := by exact_mod_cast hq.1
  have hq2 : ((C : ℝ) - 2 ^ 63) * ((Y 8 : ℝ) - 2 ^ 112) + 2 ^ 176 <
      (2 : ℝ) ^ 62 * ((gradientNodeQuot Y C : ℝ) + 1) := by exact_mod_cast hq.2
  have hc1 : |((C : ℝ) - 2 ^ 63) / 2 ^ 62| ≤ 1 + 1 / 2 ^ 62 := by
    have := abs_sub_abs_le_abs_sub (((C : ℝ) - 2 ^ 63) / 2 ^ 62) cθ
    linarith
  have hy8 : (gradientNodeValue Y 8 : ℝ) = (Y 8 : ℝ) - 2 ^ 112 := by
    simp only [gradientNodeValue]; push_cast; ring
  have h12 : |2 ^ 60 * (8 * s * G 1 2) - ((2 ^ 114 - (gradientNodeQuot Y C : ℤ) : ℤ) : ℝ)| ≤
      3 * η + 1 + V / 4 := by
    set c := ((C : ℝ) - 2 ^ 63) / 2 ^ 62
    set y8 := (gradientNodeValue Y 8 : ℝ)
    have hcy : ((C : ℝ) - 2 ^ 63) * ((Y 8 : ℝ) - 2 ^ 112) = 2 ^ 62 * (c * y8) := by
      simp only [c, y8, hy8]; field_simp
    rw [hcy] at hq1 hq2
    have hh : |((2 ^ 114 - (gradientNodeQuot Y C : ℤ) : ℤ) : ℝ) + c * y8| ≤ 1 := by
      push_cast; rw [abs_le]; constructor <;> nlinarith
    have e : 2 ^ 60 * (8 * s * G 1 2) - ((2 ^ 114 - (gradientNodeQuot Y C : ℤ) : ℤ) : ℝ) =
        -(((2 ^ 114 - (gradientNodeQuot Y C : ℤ) : ℤ) : ℝ) + c * y8) +
          (c * (y8 - 2 ^ 60 * F 8) + (c - cθ) * (2 ^ 60 * F 8)) := by
      rw [g12]; ring
    have t2 : |c * (y8 - 2 ^ 60 * F 8)| ≤ (1 + 1 / 2 ^ 62) * η := by
      rw [abs_mul]
      refine mul_le_mul hc1 ?_ (abs_nonneg _) (by positivity)
      rw [abs_sub_comm]; exact hYV 8 (by norm_num)
    have t3 : |(c - cθ) * (2 ^ 60 * F 8)| ≤ V / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
      calc |c - cθ| * (2 ^ 60 * |F 8|) ≤ 1 / 2 ^ 62 * (2 ^ 60 * V) :=
            mul_le_mul hcos (mul_le_mul_of_nonneg_left hV8 (by positivity))
              (by positivity) (by positivity)
        _ = V / 4 := by ring
    rw [e]
    have t1 := abs_neg (((2 ^ 114 - (gradientNodeQuot Y C : ℤ) : ℤ) : ℝ) + c * y8)
    calc _ ≤ |-(((2 ^ 114 - (gradientNodeQuot Y C : ℤ) : ℤ) : ℝ) + c * y8)| +
          (|c * (y8 - 2 ^ 60 * F 8)| + |(c - cθ) * (2 ^ 60 * F 8)|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ 1 + ((1 + 1 / 2 ^ 62) * η + V / 4) := by
          rw [t1]; exact add_le_add hh (add_le_add t2 t3)
      _ ≤ 3 * η + 1 + V / 4 := by
          have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) + 1 / 2 ^ 62 ≤ 3) hη
          linarith
  clear hq hq1 hq2 hc1
  have e : ∀ v < 10, |2 ^ 60 * F v - (gradientNodeValue Y v : ℝ)| ≤ η := hYV
  have h1 : ∀ x, x ≤ η → x ≤ 3 * η + 1 + V / 4 := fun x hx ↦ by linarith
  have h2 : ∀ x, x ≤ η + η → x ≤ 3 * η + 1 + V / 4 := fun x hx ↦ by linarith
  have h3 : ∀ x, x ≤ η + η + η → x ≤ 3 * η + 1 + V / 4 := fun x hx ↦ by linarith
  have hent : ∀ i k, |2 ^ 60 * (8 * s * G i k) - (gradientNodeMatrix Y C i k : ℝ)| ≤
      3 * η + 1 + V / 4 := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [gradientNodeMatrix_zero_zero, g00]; exact h1 _ (e 0 (by norm_num))
    · rw [gradientNodeMatrix_zero_one hY, g01]; push_cast
      rw [show 2 ^ 60 * (F 3 - F 4) - ((gradientNodeValue Y 3 : ℝ) - gradientNodeValue Y 4) =
        (2 ^ 60 * F 3 - gradientNodeValue Y 3) - (2 ^ 60 * F 4 - gradientNodeValue Y 4) by ring]
      exact h2 _ ((abs_sub _ _).trans (add_le_add (e 3 (by norm_num)) (e 4 (by norm_num))))
    · rw [gradientNodeMatrix_zero_two hY, g02]; push_cast
      rw [show 2 ^ 60 * -F 5 - -(gradientNodeValue Y 5 : ℝ) =
        -(2 ^ 60 * F 5 - gradientNodeValue Y 5) by ring, abs_neg]
      exact h1 _ (e 5 (by norm_num))
    · rw [gradientNodeMatrix_one_zero, g10]; exact h1 _ (e 1 (by norm_num))
    · rw [gradientNodeMatrix_one_one, g11]; push_cast
      rw [show 2 ^ 60 * (F 6 + F 7) - ((gradientNodeValue Y 6 : ℝ) + gradientNodeValue Y 7) =
        (2 ^ 60 * F 6 - gradientNodeValue Y 6) + (2 ^ 60 * F 7 - gradientNodeValue Y 7) by ring]
      exact h2 _ ((abs_add_le _ _).trans (add_le_add (e 6 (by norm_num)) (e 7 (by norm_num))))
    · rw [gradientNodeMatrix_one_two hY hC]; exact h12
    · rw [gradientNodeMatrix_two_zero, g20]; exact h1 _ (e 2 (by norm_num))
    · rw [gradientNodeMatrix_two_one, g21]; exact h1 _ (e 9 (by norm_num))
    · rw [gradientNodeMatrix_two_two hY, g22]; push_cast
      rw [show 2 ^ 60 * -(F 0 + F 6 + F 7) - -((gradientNodeValue Y 0 : ℝ) +
        gradientNodeValue Y 6 + gradientNodeValue Y 7) = -((2 ^ 60 * F 0 - gradientNodeValue Y 0) +
        (2 ^ 60 * F 6 - gradientNodeValue Y 6) + (2 ^ 60 * F 7 - gradientNodeValue Y 7)) by ring,
        abs_neg]
      exact h3 _ ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (e 0 (by norm_num)) (e 6 (by norm_num)))) (e 7 (by norm_num))))
  exact hent i k

/-- **The node test for an abstract matrix.** If `8 s G` is given by the factor values `F` as at
a node, the factor values are within `η` of the node values `Y v`, the word `C` is within `2^-62`
of `cos θ`, `|F 8| ≤ V`, and the node test passes with `μ = σ²`, then
`|G u|² ≤ ((σ + 3Δ) / (2^60 · 8 s))² |u|²` with `Δ = 3η + 1 + V/4`. -/
theorem sum_sq_le_of_gradientNodeCheck {G : Fin 3 → Fin 3 → ℝ} {F : ℕ → ℝ} {s cθ : ℝ}
    (hs : 0 < s) {Y : ℕ → ℕ} {C σ : ℕ} {η V : ℝ} (hη : 0 ≤ η) (hV : 0 ≤ V)
    (g00 : 8 * s * G 0 0 = F 0) (g01 : 8 * s * G 0 1 = F 3 - F 4) (g02 : 8 * s * G 0 2 = -F 5)
    (g10 : 8 * s * G 1 0 = F 1) (g11 : 8 * s * G 1 1 = F 6 + F 7)
    (g12 : 8 * s * G 1 2 = -(cθ * F 8)) (g20 : 8 * s * G 2 0 = F 2) (g21 : 8 * s * G 2 1 = F 9)
    (g22 : 8 * s * G 2 2 = -(F 0 + F 6 + F 7))
    (hY : ∀ v, Y v < 2 ^ 113) (hC : C < 2 ^ 64)
    (hYV : ∀ v < 10, |2 ^ 60 * F v - gradientNodeValue Y v| ≤ η)
    (hcos : |((C : ℝ) - 2 ^ 63) / 2 ^ 62 - cθ| ≤ 1 / 2 ^ 62) (hcθ : |cθ| ≤ 1) (hV8 : |F 8| ≤ V)
    (h : gradientNodeCheck Y C (σ * σ) = true) (u : Fin 3 → ℝ) :
    ∑ i, (∑ k, u k * G i k) ^ 2 ≤
      ((σ + 3 * (3 * η + 1 + V / 4)) / (2 ^ 60 * (8 * s))) ^ 2 * ∑ k, u k ^ 2 := by
  have hΔ : 0 ≤ 3 * η + 1 + V / 4 := by positivity
  have hent := abs_gradientNodeMatrix_sub_le hη hV g00 g01 g02 g10 g11 g12 g20 g21 g22 hY hC hYV
    hcos hcθ hV8
  have hm := sum_sq_gradientNodeMatrix_le hY hC h u
  have hm' : ∑ i, (∑ k, (gradientNodeMatrix Y C i k : ℝ) * u k) ^ 2 ≤
      (σ : ℝ) ^ 2 * ∑ k, u k ^ 2 := by
    calc _ ≤ ((σ * σ : ℕ) : ℝ) * ∑ k, u k ^ 2 := hm
      _ = (σ : ℝ) ^ 2 * ∑ k, u k ^ 2 := by push_cast; ring
  have hp := sum_sq_le_of_perturb hΔ (Nat.cast_nonneg σ) hent u hm'
  have hscale : (0 : ℝ) < 2 ^ 60 * (8 * s) := by positivity
  have hq' : ∑ i, (∑ k, u k * G i k) ^ 2 =
      (∑ i, (∑ k, 2 ^ 60 * (8 * s * G i k) * u k) ^ 2) / (2 ^ 60 * (8 * s)) ^ 2 := by
    rw [eq_div_iff (by positivity), sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_pow, sum_mul]
    congr 1
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hq', div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  exact hp

variable {M L : ℕ}

/-- **The quadratic form of the gradient tables at a node.** -/
theorem quadForm_gradientTrig_le_of_gradientNodeCheck (B : DecayingCoefficients M L)
    (hs : 0 < B.scale) {β θ : ℝ} (hβ : β ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : θ ∈ Set.Icc 0 Real.pi) {Y : ℕ → ℕ} {C σ : ℕ} {η V : ℝ} (hη : 0 ≤ η) (hV : 0 ≤ V)
    (hY : ∀ v, Y v < 2 ^ 113) (hC : C < 2 ^ 64)
    (hYV : ∀ v < 10, |2 ^ 60 * gradientFactorValue B (trigModes β) (trigModes θ) v -
      gradientNodeValue Y v| ≤ η)
    (hcos : |((C : ℝ) - 2 ^ 63) / 2 ^ 62 - Real.cos θ| ≤ 1 / 2 ^ 62)
    (hV8 : |gradientFactorValue B (trigModes β) (trigModes θ) 8| ≤ V)
    (h : gradientNodeCheck Y C (σ * σ) = true) (u : Fin 3 → ℝ) :
    quadForm B.gradientTrig β θ u ≤
      ((σ + 3 * (3 * η + 1 + V / 4)) / (2 ^ 60 * (8 * B.scale))) ^ 2 * ∑ k, u k ^ 2 := by
  obtain ⟨g00, g01, g02, g10, g11, g12, g20, g21⟩ :=
    B.eight_mul_scale_mul_eval_gradientTrig hs.ne' β θ
  exact sum_sq_le_of_gradientNodeCheck hs hη hV g00 g01 g02 g10 g11 g12 g20 g21
    (B.eight_mul_scale_mul_eval_gradientTrig_two_two hs hβ hθ) hY hC hYV hcos
    (Real.abs_cos_le_one θ) hV8 h u

end NavierStokes.Nonuniqueness.FiniteRank
