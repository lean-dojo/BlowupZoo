/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

public import BoussinesqBlowup.Analysis.PolynomialTransport.Bounds.MovingFrame

/-!
# Bounds on transported polynomials

Turns the bounds on the moving-frame velocity into bounds on the coefficients of a solution of the
truncated transport equation: `abs_coeff_le_succ_degree` bounds the coefficients of degree `n + 1`
from those of degree `n`. `exists_jet_comp_coeff_le` bounds the jet of a polynomial composed with
a matrix, and `eq_jet_conjJet_comp_inv` recovers the solution from its conjugated jet. The moving
frame, the conjugated jet and the bounds on its velocity are in
`BoussinesqBlowup.Analysis.PolynomialTransport.Bounds.MovingFrame`.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace BoussinesqBlowup.Analysis

/-- The induction step for the coefficient bounds of a solution `F` of the truncated equation,
for a velocity with no jets of order at most two and higher jets bounded by
`Wc M^(a+b+1) max 1 U`: bounds of the form `Dn M^(2(n-1)) (1 + |T - s|)^(n-1) max 1 U^(n-1)` on
the coefficients of degree `n ≤ n₀` give the same form with `Dn1` in degree `n₀ + 1`. -/
theorem abs_coeff_le_succ_degree (k l : ℕ) (v : ℝ → ℝ^2 → ℝ^2) (t T : ℝ)
    (Wc Dn Dn1 M U : ℝ) (n₀ : ℕ)
    (hn₀ : 1 ≤ n₀) (hn₀l : n₀ + 1 ≤ l) (hM : 1 ≤ M) (hWc : 0 ≤ Wc) (hDn : 0 ≤ Dn)
    (hv0 : ∀ s ∈ uIcc t T, ∀ (m : Fin 2) (a b : ℕ), a + b ≤ 2 → truncJet k (v s) m a b = 0)
    (hvb : ∀ s ∈ uIcc t T, ∀ (m : Fin 2) (a b : ℕ), 3 ≤ a + b → a + b ≤ n₀ + 1 →
      |truncJet k (v s) m a b| ≤ Wc * M ^ (a + b + 1) * max 1 U)
    (F : ℝ → Poly l) (hF : SolvesTrunc k l v (uIcc t T) F) (θ : ℝ^2)
          (hdat : F T = jet l (linForm θ))
    (ih : ∀ s ∈ uIcc t T, ∀ i j : ℕ, 1 ≤ i + j → i + j ≤ n₀ →
      |(F s).coeff i j| ≤ Dn * M ^ (2 * (i + j - 1)) * (1 + |T - s|) ^ (i + j - 1) *
          max 1 U ^ (i + j - 1))
    (hstep : 2 ^ (n₀ + 2) * ((n₀ : ℝ) + 2) ^ 2 * Wc * Dn ≤ Dn1) :
    ∀ s ∈ uIcc t T, ∀ i j : ℕ, i + j = n₀ + 1 →
      |(F s).coeff i j| ≤ Dn1 * M ^ (2 * n₀) * (1 + |T - s|) ^ n₀ * max 1 U ^ n₀ := by
  obtain ⟨n, rfl⟩ : ∃ n, n₀ = n + 1 := ⟨n₀ - 1, by omega⟩
  have hDn1 : 0 ≤ Dn1 := le_trans (by positivity) hstep
  have hA : ∀ s ∈ uIcc t T, ∀ i j : ℕ, i + j = n + 1 + 1 →
      |(truncField k l v s (F s)).coeff i j| ≤ 2 * ((↑(n + 1) : ℝ) + 2) ^ 2 * 2 ^ (n + 2) * Wc *
          Dn * M ^ (2 * (n + 1)) * (1 + |T - s|) ^ n * max 1 U ^ (n + 1) := by
    intro s hs i j hij
    have hM1 : (1 : ℝ) ≤ max 1 U := le_max_left _ _
    have hP1' : (1 : ℝ) ≤ (1 + |T - s|) := by linarith [abs_nonneg (T - s)]
    have hB0 : (0 : ℝ) ≤ 2 ^ (n + 2) * Wc * Dn * M ^ (2 * (n + 1)) * (1 + |T - s|) ^ n * max 1 U ^
        (n + 1) := by positivity
    have key : ∀ (m : Fin 2) (a b p q : ℕ), a ∈ Finset.range (i + 1) → b ∈ Finset.range (j + 1) →
        p + q + (a + b) = n + 3 →
        |truncJet k (v s) m a b *
            ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
          (F s).coeff p q / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))| ≤
            2 ^ (n + 2) * Wc * Dn * M ^ (2 * (n + 1)) * (1 + |T - s|) ^ n * max 1 U ^ (n + 1) := by
      intro m a b p q ha hb hpq
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      by_cases hab : a + b ≤ 2
      · rw [hv0 s hs m a b hab, zero_mul, zero_mul, zero_div, abs_zero]; exact hB0
      have hpq1 : 1 ≤ p + q := by omega
      have hpqn : p + q ≤ n + 1 := by omega
      have htJ : |truncJet k (v s) m a b| ≤ Wc * M ^ (a + b + 1) * max 1 U :=
        hvb s hs m a b (by omega) (by omega)
      have hg := ih s hs p q hpq1 hpqn
      have hratio :
          ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) /
          ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b)) =
            (i.choose a : ℝ) * (j.choose b : ℝ) := by
        rw [← factorial_div_eq_choose i a (by omega), ← factorial_div_eq_choose j b (by omega)]
        field_simp
      have hch : (i.choose a : ℝ) * (j.choose b : ℝ) ≤ 2 ^ (n + 2) := by
        have h1 : (i.choose a : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.choose_le_two_pow i a
        have h2 : (j.choose b : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j b
        calc (i.choose a : ℝ) * (j.choose b : ℝ) ≤ 2 ^ i * 2 ^ j :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 2 ^ (n + 2) := by rw [← pow_add, show i + j = n + 2 by omega]
      have hMpow : M ^ (a + b + 1) * M ^ (2 * (p + q - 1)) ≤ M ^ (2 * (n + 1)) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hM (by omega)
      have hPpow : (1 + |T - s|) ^ (p + q - 1) ≤ (1 + |T - s|) ^ n :=
        pow_le_pow_right₀ hP1' (by omega)
      have hMUpow : max 1 U * max 1 U ^ (p + q - 1) ≤ max 1 U ^ (n + 1) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hM1 (by omega)
      rw [show ∀ x y z w : ℝ, x * y * z / w = x * z * (y / w) from fun x y z w ↦ by ring, hratio]
      simp only [abs_mul, Nat.abs_cast]
      calc _ ≤ (Wc * M ^ (a + b + 1) * max 1 U) *
            (Dn * M ^ (2 * (p + q - 1)) * (1 + |T - s|) ^ (p + q - 1) * max 1 U ^ (p + q - 1)) * 2 ^
              (n + 2) :=
            mul_le_mul (mul_le_mul htJ hg (abs_nonneg _) (by positivity)) hch (by positivity)
              (by positivity)
        _ = 2 ^ (n + 2) * Wc * Dn * (M ^ (a + b + 1) * M ^ (2 * (p + q - 1))) *
            (1 + |T - s|) ^ (p + q - 1) *
            (max 1 U * max 1 U ^ (p + q - 1)) := by ring
        _ ≤ 2 ^ (n + 2) * Wc * Dn * M ^ (2 * (n + 1)) * (1 + |T - s|) ^ n * max 1 U ^ (n + 1) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hMpow (by positivity)) hPpow
              (by positivity) (by positivity)) hMUpow (by positivity) (by positivity)
    have key1 : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1),
        |truncJet k (v s) 0 a b *
            ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
          (F s).coeff (i - a + 1) (j - b) / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))| ≤
            2 ^ (n + 2) * Wc * Dn * M ^ (2 * (n + 1)) * (1 + |T - s|) ^ n * max 1 U ^ (n + 1) :=
      fun a ha b hb ↦ key 0 a b _ _ ha hb
        (by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
    have key2 : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1),
        |truncJet k (v s) 1 a b *
            ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
          (F s).coeff (i - a) (j - b + 1) / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))| ≤
            2 ^ (n + 2) * Wc * Dn * M ^ (2 * (n + 1)) * (1 + |T - s|) ^ n * max 1 U ^ (n + 1) :=
      fun a ha b hb ↦ key 1 a b _ _ ha hb
        (by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
    have hcnt : ((i : ℝ) + 1) * ((j : ℝ) + 1) ≤ ((↑(n + 1) : ℝ) + 2) ^ 2 := by
      have h : (i + 1) * (j + 1) ≤ (n + 1 + 2) ^ 2 := by nlinarith [hij]
      exact_mod_cast h
    have hl' : i + j ≤ l := by omega
    rw [Poly.coeff, dite_eq_left hl']
    simp only [truncField, Poly.ofFn]
    rw [← neg_add', abs_neg]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_sum_range_sum_range_le i j _ _ key1)
        (abs_sum_range_sum_range_le i j _ _ key2)).trans ?_
    have h2 := mul_le_mul_of_nonneg_right hcnt hB0
    have e : 2 * ((↑(n + 1) : ℝ) + 2) ^ 2 * 2 ^ (n + 2) * Wc * Dn * M ^ (2 * (n + 1)) *
        (1 + |T - s|) ^ n * max 1 U ^ (n + 1) =
        2 * (((↑(n + 1) : ℝ) + 2) ^ 2 * (2 ^ (n + 2) * Wc * Dn * M ^ (2 * (n + 1)) * (1 + |T - s|) ^
          n * max 1 U ^ (n + 1))) := by ring
    rw [e]; linarith
  intro s hs i j hij
  have hl' : i + j ≤ l := by omega
  set idx : Idx l := ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hl'⟩
  have hco : ∀ P : Poly l, P.coeff i j = P idx := by
    intro P; rw [Poly.coeff, dite_eq_left hl']
  have hsub : uIcc s T ⊆ uIcc t T := uIcc_subset_uIcc hs right_mem_uIcc
  have hder : ∀ r ∈ uIcc s T,
      HasDerivWithinAt (fun r ↦ F r idx) (truncField k l v r (F r) idx) (uIcc s T) r :=
    fun r hr ↦ (hasDerivWithinAt_pi.mp (hF r (hsub hr)) idx).mono hsub
  have hbound : ∀ r ∈ uIcc s T, ‖truncField k l v r (F r) idx‖ ≤
      2 * ((↑(n + 1) : ℝ) + 2) ^ 2 * 2 ^ (n + 2) * Wc * Dn * M ^ (2 * (n + 1)) * (1 + |T - s|) ^ n *
      max 1 U ^ (n + 1) := by
    intro r hr
    rw [Real.norm_eq_abs, ← hco (truncField k l v r (F r))]
    refine (hA r (hsub hr) i j hij).trans ?_
    have hrs : |T - r| ≤ |T - s| := abs_sub_right_of_mem_uIcc hr
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_uIcc s T)
    right_mem_uIcc left_mem_uIcc
  have hT0 : F T idx = 0 := by
    rw [← hco (F T), hdat, jet_linForm, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hT0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm s T] at hmv
  rw [hco]
  have hTs : |T - s| ≤ (1 + |T - s|) := by linarith [abs_nonneg (T - s)]
  calc |F s idx| ≤ 2 * ((↑(n + 1) : ℝ) + 2) ^ 2 * 2 ^ (n + 2) * Wc * Dn * M ^ (2 * (n + 1)) *
        (1 + |T - s|) ^ n * max 1 U ^ (n + 1) * |T - s| := hmv
    _ = (2 ^ (n + 1 + 2) * ((↑(n + 1) : ℝ) + 2) ^ 2 * Wc * Dn) *
          (M ^ (2 * (n + 1)) * max 1 U ^ (n + 1) * (1 + |T - s|) ^ n * |T - s|) := by ring
    _ ≤ Dn1 * (M ^ (2 * (n + 1)) * max 1 U ^ (n + 1) * (1 + |T - s|) ^ n * (1 + |T - s|)) :=
        mul_le_mul hstep (mul_le_mul_of_nonneg_left hTs (by positivity)) (by positivity) hDn1
    _ = Dn1 * M ^ (2 * (n + 1)) * (1 + |T - s|) ^ (n + 1) * max 1 U ^ (n + 1) := by ring

/-- The jet of a polynomial composed with a matrix: the coefficients of degree `n` of
`jet l (H ∘ Am)` are at most `C n M^n` times the largest coefficient of degree `n` of `H`, when
the entries of `Am` are bounded by `M`. -/
theorem exists_jet_comp_coeff_le :
    ∃ C : ℕ → ℝ, ∀ (l l' : ℕ) (H : Poly l') (Am : Matrix (Fin 2) (Fin 2) ℝ) (M : ℝ),
    (∀ i j : Fin 2, |Am i j| ≤ M) → 0 ≤ M →
    ∀ i j : ℕ, i + j ≤ l →
      |(jet l (fun x ↦ Poly.eval H (linMap Am x))).coeff i j| ≤
        C (i + j) * M ^ (i + j) * ⨆ ij' : Idx (i + j), if (ij'.val.1 : ℕ) + (ij'.val.2 : ℕ) = i + j
          then |H.coeff ij'.val.1 ij'.val.2| else 0 := by
  refine ⟨fun d ↦ ((d : ℝ) + 1) ^ 3 * 2 ^ d * (Nat.factorial d : ℝ), ?_⟩
  intro l l' H Am M hA hM i j hij
  dsimp only
  set S : ℝ := ⨆ ij' : Idx (i + j), (if (ij'.val.1 : ℕ) + (ij'.val.2 : ℕ) = i + j
    then |H.coeff ij'.val.1 ij'.val.2| else 0)
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun ij' ↦ by positivity
  have hH : ∀ i' j' : ℕ, i' + j' = i + j → |H.coeff i' j'| ≤ S := by
    intro i' j' h
    have hle := le_ciSup (f := fun ij' : Idx (i + j) ↦ if (ij'.val.1 : ℕ) + (ij'.val.2 : ℕ) = i + j
      then |H.coeff ij'.val.1 ij'.val.2| else 0) (Set.finite_range _).bddAbove
      ⟨(⟨i', by omega⟩, ⟨j', by omega⟩), show i' + j' ≤ i + j by omega⟩
    simp only [h, ite_true] at hle
    exact hle
  rw [Poly.coeff, dite_eq_left hij]
  exact LA9_iv_auxB H Am M S hM hS0 hA i j (i + j) rfl hH

/-- The solution is recovered from its conjugated jet:
`G s = jet l ((conjJet l G Φ s).eval ∘ Φ(s)⁻¹)` when `Φ s` is invertible. -/
theorem eq_jet_conjJet_comp_inv (l : ℕ) (G : ℝ → Poly l) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)
    (hΦ : Matrix.det (Φ s) ≠ 0) :
    G s = jet l (fun x ↦ (conjJet l G Φ s).eval (linMap (Φ s)⁻¹ x)) := by
  have hev : Poly.eval (conjJet l G Φ s) = fun y ↦ (G s).eval (linMap (Φ s) y) := by
    unfold conjJet
    rw [D3_1_eval_jet, LA8]
    funext y
    rw [← D3_1_eval_jet l (Poly.eval (G s)), D3_1_jet_eval]
  have hmul : Φ s * (Φ s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΦ)
  have h00 := congrFun (congrFun hmul 0) 0
  have h01 := congrFun (congrFun hmul 0) 1
  have h10 := congrFun (congrFun hmul 1) 0
  have h11 := congrFun (congrFun hmul 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h01 h10 h11
  simp only [Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false] at h00 h01 h10 h11
  have hid : ∀ x : ℝ^2, linMap (Φ s) (linMap (Φ s)⁻¹ x) = x := by
    intro x; ext i
    fin_cases i
    · simp [linMap]
      linear_combination (x 0) * h00 + (x 1) * h01
    · simp [linMap]
      linear_combination (x 0) * h10 + (x 1) * h11
  rw [hev]
  simp only [hid]
  exact (D3_1_jet_eval l (G s)).symm

end BoussinesqBlowup.Analysis
