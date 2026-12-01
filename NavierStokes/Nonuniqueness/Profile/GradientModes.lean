/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Multiplier
public import NavierStokes.Nonuniqueness.Profile.ResidualFactorModes

/-!
# The gradient tables with replaced modes

The entries of `CompactifiedTrig.gradient` are products of `cos β`, `sin β` and `cos θ` with
derivatives and quotients of the velocity tables. With the modes replaced by `A` in `β` and `B`
in `θ`, every entry of the gradient of the tables `radialTable a`, `polarTable b` and
`swirlTable c` is a double sum over one coefficient array of a transformed mode in `β` times a
transformed angular sum in `θ` (`approxEval_gradient_zero_zero` and its companions).

Only two transformed modes in `β` occur. With `Z i` the replaced mode of `cos² β cos (2 i β)`,
`gradientZ A i = (A 0 (2 i + 2) + 2 A 0 (2 i) + A 0 (2 |i - 1|)) / 4`, they are
`gradientRadialMode A m = (m + 1) Z (m + 1) + m Z m`, the mode of
`cos² β ((2 m + 1) cos β cos ((2 m + 1) β) - sin β sin ((2 m + 1) β))`, and
`gradientQuotientMode A m = Z 0 + 2 ∑_{i < m} Z (i + 1)`, the mode of
`cos² β sin ((2 m + 1) β) / sin β`. Both read only the cosines of even multiples of `β`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

variable {M L Nβ Nθ : ℕ}

/-! ### The modes in `β` -/

/-- The replaced mode of `cos² β cos (2 i β)`. -/
def gradientZ (A : Fin 2 → ℕ → ℝ) (i : ℕ) : ℝ := mulModes 0 1 (mulModes 0 1 A) 0 (2 * i)

/-- The replaced mode of `cos² β ((2 m + 1) cos β cos ((2 m + 1) β) - sin β sin ((2 m + 1) β))`,
the radial derivative mode of the gradient. -/
def gradientRadialMode (A : Fin 2 → ℕ → ℝ) (m : ℕ) : ℝ :=
  ((m : ℝ) + 1) * gradientZ A (m + 1) + m * gradientZ A m

/-- The replaced mode of `cos² β sin ((2 m + 1) β) / sin β`, the quotient mode of the
gradient. -/
def gradientQuotientMode (A : Fin 2 → ℕ → ℝ) (m : ℕ) : ℝ :=
  gradientZ A 0 + 2 * ∑ i ∈ range m, gradientZ A (i + 1)

/-- Two cosine multiplications replace the even mode by weights `(1,2,1)/4` at frequencies
`2*i+2`, `2*i`, and `2*Nat.dist i 1`. The distance folds the lower mode at zero. -/
theorem gradientZ_eq (A : Fin 2 → ℕ → ℝ) (i : ℕ) :
    gradientZ A i = (A 0 (2 * i + 2) + 2 * A 0 (2 * i) + A 0 (2 * Nat.dist i 1)) / 4 := by
  rw [gradientZ, mulModes_cos_cos, mulModes_cos_cos, mulModes_cos_cos]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · norm_num [Nat.dist]
    ring
  · have h1 : Nat.dist 1 (2 * i + 1) = 2 * i := by unfold Nat.dist; omega
    have h2 : Nat.dist 1 (2 * i) + 1 = 2 * i := by unfold Nat.dist; omega
    have h3 : Nat.dist 1 (Nat.dist 1 (2 * i)) = 2 * Nat.dist i 1 := by unfold Nat.dist; omega
    rw [h1, h2, h3, show 2 * i + 1 + 1 = 2 * i + 2 by ring]
    ring

/-- The replaced radial derivative of an odd sine mode, after the two outer cosine factors, is
`(m+1) * gradientZ A (m+1) + m * gradientZ A m` for arbitrary mode values `A`. -/
theorem gradientRadialMode_eq (A : Fin 2 → ℕ → ℝ) (m : ℕ) :
    derivModes (mulModes 0 1 (mulModes 0 1 (mulModes 0 1 A))) 1 (2 * m + 1) -
        mulModes 1 1 (mulModes 0 1 (mulModes 0 1 A)) 1 (2 * m + 1) = gradientRadialMode A m := by
  have h1 : Nat.dist 1 (2 * m + 1) = 2 * m := by unfold Nat.dist; omega
  rw [derivModes_one, mulModes_cos_cos, mulModes_sin_sin, h1,
    show 2 * m + 1 + 1 = 2 * (m + 1) by ring, gradientRadialMode]
  simp only [gradientZ]
  push_cast
  ring

/-- Dividing the odd sine mode by `sin β`, with two outer cosine factors, gives `gradientZ A 0 + 2
* ∑ i < m, gradientZ A (i+1)`, including the constant mode at `m = 0`. -/
theorem gradientQuotientMode_eq (A : Fin 2 → ℕ → ℝ) (m : ℕ) :
    divSinModes (mulModes 0 1 (mulModes 0 1 A)) 1 (2 * m + 1) = gradientQuotientMode A m := by
  induction m with
  | zero => simp [divSinModes_one_one, gradientQuotientMode, gradientZ]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, divSinModes_one_add_two, ih,
      gradientQuotientMode, gradientQuotientMode, sum_range_succ,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    simp only [gradientZ]
    ring

/-! ### The angular sums in `θ` -/

/-- The angular sum `∑_j conv l j B₀ (2 j)` of the radial table, `P_{2 l + 2} (cos θ)`. -/
def gradientThetaY (L : ℕ) (l : Fin L) (B : Fin 2 → ℕ → ℝ) : ℝ :=
  ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) * B 0 (2 * j)

/-- The angular sum of the polar table, `∑_j conv l j 2 j B₁ (2 j)`. -/
def gradientThetaPol (L : ℕ) (l : Fin L) (B : Fin 2 → ℕ → ℝ) : ℝ :=
  ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) * (2 * (j : ℝ) * B 1 (2 * j))

/-- The angular sum of the swirl table, `B₁ (2 l + 1)`. -/
def gradientThetaSw (l : ℕ) (B : Fin 2 → ℕ → ℝ) : ℝ := B 1 (2 * l + 1)

/-! ### The nine entries -/

variable (s : ℚ) (a : Fin M → Fin L → ℚ) (b : Fin (M + 1) → Fin L → ℚ) (c : Fin M → Fin L → ℚ)
  (A B : Fin 2 → ℕ → ℝ)

/-- The velocity tables of coefficient arrays `a` (radial), `b` (polar) and `c` (swirl). -/
def velocityTables : Fin 3 → TrigPoly2 (2 * M + 1) (2 * L) ℚ :=
  ![radialTable a, polarTable b, swirlTable c]

/-- Entry `(0,0)` of the resized gradient evaluates as radial coefficients with the radial
derivative mode and the radial angular sum, scaled by `(s : ℝ)⁻¹`. The bounds `2*M+4 ≤ Nβ` and
`2*L ≤ Nθ` prevent truncation; `A` and `B` are arbitrary replaced modes, and the identity also
holds at `s = 0`. -/
theorem approxEval_gradient_zero_zero (h₁ : 2 * M + 4 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) :
    (gradient s (velocityTables a b c) 0 0 : TrigPoly2 Nβ Nθ ℚ).approxEval A B =
      (s : ℝ)⁻¹ * ∑ m : Fin M, ∑ l : Fin L,
        (a m l : ℝ) * gradientRadialMode A m * gradientThetaY L l B := by
  simp only [gradient, velocityTables, Matrix.cons_val_zero, approxEval_smul]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_sub, approxEval_cosβ_mul, approxEval_sinβ_mul, approxEval_dβ, approxEval_radial,
    approxEval_radial]
  simp only [one_div, map_inv₀, eq_ratCast, mul_sum, ← sum_sub_distrib, gradientThetaY]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [← gradientRadialMode_eq]
  ring


/-- Entry `(0,1)` of the resized gradient evaluates as the difference of the radial angular
derivative and the polar angular sum, with the quotient mode in `β`, scaled by `(s : ℝ)⁻¹`.
The bounds `2*M+4 ≤ Nβ` and `2*L ≤ Nθ` prevent truncation; `A` and `B` are arbitrary replaced
modes, and the identity also holds at `s = 0`. -/
theorem approxEval_gradient_zero_one (h₁ : 2 * M + 4 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) :
    (gradient s (velocityTables a b c) 0 1 : TrigPoly2 Nβ Nθ ℚ).approxEval A B =
      (s : ℝ)⁻¹ * (∑ m : Fin M, ∑ l : Fin L,
          (a m l : ℝ) * gradientQuotientMode A m * gradientThetaY L l (derivModes B) -
        ∑ m : Fin (M + 1), ∑ l : Fin L,
          (b m l : ℝ) * gradientQuotientMode A m * gradientThetaPol L l B) := by
  simp only [gradient, velocityTables, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, approxEval_smul]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_sub, approxEval_dθ, approxEval_divSinβ, approxEval_divSinβ, approxEval_radial,
    approxEval_polar]
  simp only [one_div, map_inv₀, eq_ratCast, gradientThetaY, gradientThetaPol,
    gradientQuotientMode_eq]

/-- Entry `(0,2)` of the resized gradient evaluates as the negative swirl sum with the quotient
mode in `β`, scaled by `(s : ℝ)⁻¹`. The bounds `2*M+4 ≤ Nβ` and `2*L ≤ Nθ` prevent truncation;
`A` and `B` are arbitrary replaced modes, and the identity also holds at `s = 0`. -/
theorem approxEval_gradient_zero_two (h₁ : 2 * M + 4 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) :
    (gradient s (velocityTables a b c) 0 2 : TrigPoly2 Nβ Nθ ℚ).approxEval A B =
      -((s : ℝ)⁻¹ * ∑ m : Fin M, ∑ l : Fin L,
        (c m l : ℝ) * gradientQuotientMode A m * gradientThetaSw l B) := by
  simp only [gradient, velocityTables, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, approxEval_smul]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_divSinβ, approxEval_swirl]
  simp only [one_div, eq_ratCast, gradientThetaSw, gradientQuotientMode_eq]
  push_cast
  ring

/-- Entry `(1,0)` of the resized gradient evaluates as polar coefficients with the radial
derivative mode and the polar angular sum, scaled by `(s : ℝ)⁻¹`. The bounds `2*M+4 ≤ Nβ` and
`2*L ≤ Nθ` prevent truncation; `A` and `B` are arbitrary replaced modes, and the identity also
holds at `s = 0`. -/
theorem approxEval_gradient_one_zero (h₁ : 2 * M + 4 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) :
    (gradient s (velocityTables a b c) 1 0 : TrigPoly2 Nβ Nθ ℚ).approxEval A B =
      (s : ℝ)⁻¹ * ∑ m : Fin (M + 1), ∑ l : Fin L,
        (b m l : ℝ) * gradientRadialMode A m * gradientThetaPol L l B := by
  simp only [gradient, velocityTables, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, approxEval_smul]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_sub, approxEval_cosβ_mul, approxEval_sinβ_mul, approxEval_dβ, approxEval_polar,
    approxEval_polar]
  simp only [one_div, map_inv₀, eq_ratCast, mul_sum, ← sum_sub_distrib, gradientThetaPol]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [← gradientRadialMode_eq]
  ring

/-- Entry `(1,1)` of the resized gradient evaluates as the sum of the polar angular derivative and
the radial angular sum, with the quotient mode in `β`, scaled by `(s : ℝ)⁻¹`. The bounds
`2*M+4 ≤ Nβ` and `2*L ≤ Nθ` prevent truncation; `A` and `B` are arbitrary replaced modes, and
the identity also holds at `s = 0`. -/
theorem approxEval_gradient_one_one (h₁ : 2 * M + 4 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) :
    (gradient s (velocityTables a b c) 1 1 : TrigPoly2 Nβ Nθ ℚ).approxEval A B =
      (s : ℝ)⁻¹ * (∑ m : Fin (M + 1), ∑ l : Fin L,
          (b m l : ℝ) * gradientQuotientMode A m * gradientThetaPol L l (derivModes B) +
        ∑ m : Fin M, ∑ l : Fin L,
          (a m l : ℝ) * gradientQuotientMode A m * gradientThetaY L l B) := by
  simp only [gradient, velocityTables, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, approxEval_smul]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_add, approxEval_dθ, approxEval_divSinβ, approxEval_divSinβ, approxEval_polar,
    approxEval_radial]
  simp only [one_div, map_inv₀, eq_ratCast, gradientThetaY, gradientThetaPol,
    gradientQuotientMode_eq]

/-- Entry `(1,2)` of the resized gradient evaluates as the negative swirl sum with the quotient
mode in `β` and the `cos θ / sin θ` transformed angular mode, scaled by `(s : ℝ)⁻¹`. The
bounds `2*M+4 ≤ Nβ` and `2*L + 2 ≤ Nθ` prevent truncation; `A` and `B` are arbitrary replaced
modes, and the identity also holds at `s = 0`. -/
theorem approxEval_gradient_one_two (h₁ : 2 * M + 4 ≤ Nβ) (h₂ : 2 * L + 2 ≤ Nθ) :
    (gradient s (velocityTables a b c) 1 2 : TrigPoly2 Nβ Nθ ℚ).approxEval A B =
      -((s : ℝ)⁻¹ * ∑ m : Fin M, ∑ l : Fin L,
        (c m l : ℝ) * gradientQuotientMode A m *
          gradientThetaSw l (divSinModes (mulModes 0 1 B))) := by
  simp only [gradient, velocityTables, swirlDivSinβθ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, approxEval_smul]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_cosθ_mul, approxEval_divSinθ, approxEval_divSinβ, approxEval_swirl]
  simp only [one_div, eq_ratCast, gradientThetaSw, gradientQuotientMode_eq]
  push_cast
  ring

/-- Entry `(2,0)` of the resized gradient evaluates as swirl coefficients with the radial
derivative mode and the swirl angular sum, scaled by `(s : ℝ)⁻¹`. The bounds `2*M+4 ≤ Nβ` and
`2*L ≤ Nθ` prevent truncation; `A` and `B` are arbitrary replaced modes, and the identity also
holds at `s = 0`. -/
theorem approxEval_gradient_two_zero (h₁ : 2 * M + 4 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) :
    (gradient s (velocityTables a b c) 2 0 : TrigPoly2 Nβ Nθ ℚ).approxEval A B =
      (s : ℝ)⁻¹ * ∑ m : Fin M, ∑ l : Fin L,
        (c m l : ℝ) * gradientRadialMode A m * gradientThetaSw l B := by
  simp only [gradient, velocityTables, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, approxEval_smul]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_sub, approxEval_cosβ_mul, approxEval_sinβ_mul, approxEval_dβ, approxEval_swirl,
    approxEval_swirl]
  simp only [one_div, map_inv₀, eq_ratCast, mul_sum, ← sum_sub_distrib, gradientThetaSw]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
  rw [← gradientRadialMode_eq]
  ring

/-- Entry `(2,1)` of the resized gradient evaluates as swirl coefficients with the quotient mode
in `β` and the angular derivative, scaled by `(s : ℝ)⁻¹`. The bounds `2*M+4 ≤ Nβ` and `2*L ≤
Nθ` prevent truncation; `A` and `B` are arbitrary replaced modes, and the identity also holds
at `s = 0`. -/
theorem approxEval_gradient_two_one (h₁ : 2 * M + 4 ≤ Nβ) (h₂ : 2 * L ≤ Nθ) :
    (gradient s (velocityTables a b c) 2 1 : TrigPoly2 Nβ Nθ ℚ).approxEval A B =
      (s : ℝ)⁻¹ * ∑ m : Fin M, ∑ l : Fin L,
        (c m l : ℝ) * gradientQuotientMode A m * gradientThetaSw l (derivModes B) := by
  simp only [gradient, velocityTables, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, approxEval_smul]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_dθ, approxEval_divSinβ, approxEval_swirl]
  simp only [one_div, map_inv₀, eq_ratCast, gradientThetaSw, gradientQuotientMode_eq]

/-- Entry `(2,2)` of the resized gradient evaluates as the radial angular sum plus the polar `cos
θ / sin θ` transformed sum, with the quotient mode in `β`, scaled by `(s : ℝ)⁻¹`. The bounds
`2*M+4 ≤ Nβ` and `2*L + 2 ≤ Nθ` prevent truncation; `A` and `B` are arbitrary replaced modes,
and the identity also holds at `s = 0`. -/
theorem approxEval_gradient_two_two (h₁ : 2 * M + 4 ≤ Nβ) (h₂ : 2 * L + 2 ≤ Nθ) :
    (gradient s (velocityTables a b c) 2 2 : TrigPoly2 Nβ Nθ ℚ).approxEval A B =
      (s : ℝ)⁻¹ * (∑ m : Fin M, ∑ l : Fin L,
          (a m l : ℝ) * gradientQuotientMode A m * gradientThetaY L l B +
        ∑ m : Fin (M + 1), ∑ l : Fin L,
          (b m l : ℝ) * gradientQuotientMode A m *
            gradientThetaPol L l (divSinModes (mulModes 0 1 B))) := by
  simp only [gradient, velocityTables, polarDivSinβθ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, approxEval_smul, approxEval_add]
  rw [approxEval_resize _ (by omega) (by omega), approxEval_resize _ (by omega) (by omega),
    approxEval_cosβ_mul, approxEval_cosβ_mul, approxEval_cosβ_mul, approxEval_cosβ_mul,
    approxEval_cosθ_mul, approxEval_divSinθ, approxEval_divSinβ, approxEval_divSinβ,
    approxEval_radial, approxEval_polar]
  simp only [one_div, map_inv₀, eq_ratCast, gradientThetaY, gradientThetaPol,
    gradientQuotientMode_eq]

end NavierStokes.SpectralProfile.CompactifiedTrig
