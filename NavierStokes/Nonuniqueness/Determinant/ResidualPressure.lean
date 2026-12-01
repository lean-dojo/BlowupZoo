/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualShapes

/-!
# The pressure gradients of an odd field at a fixed `β` as series in `θ`

The pressure table of an odd field is `∑_{m,l} p_{ml} sin ((2m+2)β) cos ((2l+1)θ)`. Its quotient by
`cos β` has the modes `sin ((2m+2)β) / cos β = 2 ∑_{k ≤ m} (-1)^(m-k) sin ((2k+1)β)`
(`pressModeQuot`) at every `β`, so the reduced pressure gradient is a series on the window `2L` at
every node, `reducedRow0` (cosine) and `reducedRow1` (sine)
(`eval_reducedPressureGradientTrig_zero`, `eval_reducedPressureGradientTrig_one`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile FiniteRank
  FiniteRank.OddCoefficients
open NavierStokes.SpectralProfile.CompactifiedTrig (pressureGradient eval_pressureGradient_zero
  eval_pressureGradient_one eval_pressureGradient_two)

variable {M L : ℕ} (B : OddCoefficients M L)

/-! ### Modes -/

/-- The pressure modes `sin ((2m+2)β)`. -/
def pressMode (m : ℕ) (β : ℝ) : ℝ := Real.sin ((2 * (m : ℝ) + 2) * β)

/-- Their derivatives `(2m+2) cos ((2m+2)β)`. -/
def pressModeDeriv (m : ℕ) (β : ℝ) : ℝ :=
  (2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * β)

/-- Their quotients by `cos β`: `2 ∑_{k ≤ m} (-1)^(m-k) sin ((2k+1)β)`. -/
def pressModeQuot (m : ℕ) (β : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), 2 * (-1) ^ (m - k) * Real.sin ((2 * (k : ℝ) + 1) * β)

/-- Multiplying the regularized odd-sine quotient by `cos β` recovers the even pressure sine mode at
every β, including zeros of the denominator. -/
theorem cos_mul_pressModeQuot (m : ℕ) (β : ℝ) :
    Real.cos β * pressModeQuot m β = pressMode m β := by
  induction m with
  | zero =>
    simp only [pressModeQuot, pressMode, zero_add, range_one, sum_singleton, Nat.sub_self,
      pow_zero, mul_one, Nat.cast_zero, mul_zero]
    rw [show (2 : ℝ) * β = 2 * β from rfl, Real.sin_two_mul]
    ring_nf
  | succ n ih =>
    have h : pressModeQuot (n + 1) β = -pressModeQuot n β +
        2 * Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * β) := by
      simp only [pressModeQuot]
      rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      have := mem_range.mp hk
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
      ring
    rw [h, mul_add, mul_neg, ih]
    simp only [pressMode]
    push_cast
    set x := (2 * (n : ℝ) + 2) * β
    rw [show (2 * ((n : ℝ) + 1) + 2) * β = x + β + β by simp only [x]; ring,
      show (2 * ((n : ℝ) + 1) + 1) * β = x + β by simp only [x]; ring]
    rw [Real.sin_add, Real.sin_add, Real.cos_add, Real.sin_add]
    linear_combination Real.sin x * Real.sin_sq_add_cos_sq β

/-- The derivative of the even pressure sine mode is its frequency-weighted cosine mode. -/
theorem hasDerivAt_pressMode (m : ℕ) (β : ℝ) :
    HasDerivAt (pressMode m) (pressModeDeriv m β) β := by
  have h := ((hasDerivAt_id β).const_mul (2 * (m : ℝ) + 2)).sin
  rw [show pressMode m = fun x ↦ Real.sin ((2 * (m : ℝ) + 2) * id x) from rfl]
  convert h using 1
  simp only [pressModeDeriv, id_eq]
  ring

/-- The first-stage coefficient of the pressure array at the angular index `l` with the mode
transform `κ`. -/
def pressRow (κ : ℕ → ℝ → ℝ) (l : Fin L) (β : ℝ) : ℝ := ∑ m : Fin M, B.pressure m l * κ m β

/-- At fixed β, the odd-field pressure table is an odd-frequency angular cosine series, with
first-stage coefficients from the even radial pressure sine modes. -/
theorem eval_pressureTrig_eq (β θ : ℝ) :
    B.pressureTrig.eval β θ =
      ∑ l : Fin L, pressRow B pressMode l β * Real.cos ((2 * (l : ℝ) + 1) * θ) := by
  rw [B.eval_pressureTrig, compactifiedPressure, sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [pressRow, sum_mul]
  rfl

/-- The β derivative of the pressure table replaces its even radial sine modes by their
frequency-weighted cosine derivatives. -/
theorem eval_dβ_pressureTrig (β θ : ℝ) :
    B.pressureTrig.dβ.eval β θ =
      ∑ l : Fin L, pressRow B pressModeDeriv l β * Real.cos ((2 * (l : ℝ) + 1) * θ) :=
  eval_dβ_of_eq_sum _ _ _ _ _ (eval_pressureTrig_eq B) (fun _ β ↦ HasDerivAt.fun_sum
    fun m _ ↦ (hasDerivAt_pressMode m β).const_mul _) β θ

/-- The regularized pressure quotient by `cos β` uses the finite odd-sine quotient rows, and the
series identity extends to zeros of `cos β` by continuity. -/
theorem eval_divCosβ_pressureTrig (β θ : ℝ) :
    (divCosβ B.pressureTrig).eval β θ =
      ∑ l : Fin L, pressRow B pressModeQuot l β * Real.cos ((2 * (l : ℝ) + 1) * θ) := by
  have hcont : Continuous fun β ↦ ∑ l : Fin L, pressRow B pressModeQuot l β *
      Real.cos ((2 * (l : ℝ) + 1) * θ) := by
    unfold pressRow pressModeQuot; fun_prop
  refine congrFun (Continuous.ext_on dense_cos_ne_zero
    ((divCosβ B.pressureTrig).continuous_eval_β θ) hcont
    fun β (hβ : Real.cos β ≠ 0) ↦ ?_) β
  rw [eval_divCosβ_eq_div _ (fun i j k l h ↦ B.pressureTrig_coeff_of_even i j k l h) hβ,
    eval_pressureTrig_eq, div_eq_iff hβ, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [pressRow, sum_mul]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [← cos_mul_pressModeQuot]
  ring

/-- The angular derivative of the regularized pressure quotient uses the negative odd-frequency sine
derivative of each angular cosine, with the radial quotient coefficients fixed. -/
theorem eval_dθ_divCosβ_pressureTrig (β θ : ℝ) :
    (divCosβ B.pressureTrig).dθ.eval β θ = ∑ l : Fin L, pressRow B pressModeQuot l β *
      (-(2 * (l : ℝ) + 1) * Real.sin ((2 * (l : ℝ) + 1) * θ)) := by
  refine eval_dθ_of_eq_sum _ _ _ (fun (l : Fin L) θ ↦ Real.cos ((2 * (l : ℝ) + 1) * θ))
    (fun (l : Fin L) θ ↦ -(2 * (l : ℝ) + 1) * Real.sin ((2 * (l : ℝ) + 1) * θ))
    (eval_divCosβ_pressureTrig B) (fun l θ ↦ ?_) β θ
  have h := ((hasDerivAt_id θ).const_mul (2 * ((l : ℕ) : ℝ) + 1)).cos
  rw [show (fun x ↦ Real.cos ((2 * ((l : ℕ) : ℝ) + 1) * x)) =
    fun x ↦ Real.cos ((2 * ((l : ℕ) : ℝ) + 1) * id x) from rfl]
  convert h using 1
  simp only [id_eq]
  ring

/-! ### The reduced pressure gradient -/

/-- The coefficients of `-(2l+1) sin ((2l+1)θ)`. -/
def pressureDerivLaurent (L : ℕ) (l : Fin L) : ℕ → ℝ :=
  sinLaurent (2 * L) (2 * l + 1) (-(2 * (l : ℝ) + 1))

/-- The coefficients of the radial reduced pressure gradient at `β`. -/
def reducedRow0 (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ 1 / B.scale * (Real.sin β * pressRow B pressModeDeriv l β -
    Real.sin β ^ 2 * pressRow B pressModeQuot l β)) (pressureLaurent L)

/-- The coefficients of the polar reduced pressure gradient at `β`. -/
def reducedRow1 (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ 1 / B.scale * pressRow B pressModeQuot l β) (pressureDerivLaurent L)

/-- The radial reduced pressure gradient is the cosine synthesis of `sin β` times the pressure
derivative minus `sin² β` times its regularized quotient, divided by the field scale. -/
theorem eval_reducedPressureGradientTrig_zero (β θ : ℝ) :
    (B.reducedPressureGradientTrig 0).eval β θ = laurentCos (2 * L) (reducedRow0 B β) θ := by
  simp (disch := omega) only [reducedPressureGradientTrig, Matrix.cons_val_zero, eval_smul,
    eval_sub, eval_resize, eval_mul, eval_sinβ, Algebra.algebraMap_self, RingHom.id_apply]
  rw [eval_dβ_pressureTrig, eval_divCosβ_pressureTrig, reducedRow0, laurentCos_rowCombination]
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [laurentCos_pressureLaurent]
  ring

/-- The polar reduced pressure gradient is the sine synthesis of the angular derivative of the
regularized pressure quotient divided by the field scale. -/
theorem eval_reducedPressureGradientTrig_one (β θ : ℝ) :
    (B.reducedPressureGradientTrig 1).eval β θ = laurentSin (2 * L) (reducedRow1 B β) θ := by
  simp (disch := omega) only [reducedPressureGradientTrig, Matrix.cons_val_one,
    Matrix.cons_val_zero, eval_smul, eval_resize, Algebra.algebraMap_self, RingHom.id_apply]
  rw [eval_dθ_divCosβ_pressureTrig, reducedRow1, laurentSin_rowCombination, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have hl := l.isLt
  rw [pressureDerivLaurent, laurentSin_sinLaurent (by omega)]
  push_cast
  ring_nf

/-- The odd-field radial reduced pressure row is symmetric about `2*L` and supported on odd indices,
hence has odd cosine frequencies. -/
theorem reducedRow0_shape (β : ℝ) :
    IsLaurentSymm (2 * L) (reducedRow0 B β) ∧ HasLaurentParity 1 (reducedRow0 B β) :=
  ⟨IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_pressureLaurent l) _,
    HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_pressureLaurent l) _⟩

/-- The odd-field polar reduced pressure row is antisymmetric about `2*L` and supported on odd
indices, hence has odd sine frequencies. -/
theorem reducedRow1_shape (β : ℝ) :
    IsLaurentAnti (2 * L) (reducedRow1 B β) ∧ HasLaurentParity 1 (reducedRow1 B β) :=
  ⟨IsLaurentAnti.rowCombination (fun _ ↦ isLaurentAnti_sinLaurent _ _ _) _,
    HasLaurentParity.rowCombination (fun _ ↦ hasLaurentParity_sinLaurent_of (by omega) _) _⟩

end NavierStokes.Nonuniqueness.Determinant
