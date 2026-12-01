/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.FieldRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.OperatorTrig

/-!
# The reduced pressure gradient of an even field at a fixed `β`

The pressure of an even field has the modes `cos ((2m+1)β) cos (2lθ)`, and its quotient by
`cos β` the modes `q_m(β) cos (2lθ)` with `q_m(β) = cos ((2m+1)β) / cos β`, a cosine sum in `2iβ`
(`cosQuotMode`, `cos_mul_cosQuotMode`). At every `β` the reduced pressure gradient tables
`fieldPressureQuotientTrig` are the series of the rows (`eval_fieldPressureQuotientTrig_zero_eq`,
`eval_fieldPressureQuotientTrig_one_eq`)
`(1/s) ∑_l (sin β ∂_β π_l - sin² β q_l) cos (2lθ)` and `(1/s) ∑_l q_l (-2l sin (2lθ))`,
with the first-stage rows `π_l = ∑_m p_{m l} cos ((2m+1)β)`, its `β` derivative and
`q_l = ∑_m p_{m l} q_m(β)` (`pressRow`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination
  laurentCos_rowCombination laurentSin_rowCombination cosQuotientCoeff
  cos_mul_sum_cosQuotientCoeff pressureQuotientTable pressureQuotientGradient)

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-! ### Modes -/

/-- The pressure modes `cos ((2m+1) β)`. -/
def pressMode (m : ℕ) (β : ℝ) : ℝ := Real.cos ((2 * (m : ℝ) + 1) * β)

/-- Their derivatives `-(2m+1) sin ((2m+1) β)`. -/
def pressModeDeriv (m : ℕ) (β : ℝ) : ℝ := -(2 * (m : ℝ) + 1) * Real.sin ((2 * (m : ℝ) + 1) * β)

/-- The quotients `cos ((2m+1) β) / cos β = ∑_{i ≤ m} c_{m i} cos (2iβ)`. -/
def cosQuotMode (m : ℕ) (β : ℝ) : ℝ :=
  ∑ i ∈ range (m + 1), (cosQuotientCoeff m i : ℝ) * Real.cos (2 * i * β)

/-- The `β` derivatives of the quotients. -/
def cosQuotModeDeriv (m : ℕ) (β : ℝ) : ℝ :=
  ∑ i ∈ range (m + 1), (cosQuotientCoeff m i : ℝ) * (-(2 * (i : ℝ)) * Real.sin (2 * i * β))

/-- The finite cosine representative of the pressure quotient cancels `cos β` exactly to the
odd-frequency pressure mode, including where `cos β` vanishes. -/
theorem cos_mul_cosQuotMode (m : ℕ) (β : ℝ) : Real.cos β * cosQuotMode m β = pressMode m β :=
  cos_mul_sum_cosQuotientCoeff m β

/-- The pressure quotient differentiates as its finite even-frequency cosine expansion, so its
derivative is defined continuously across the apparent quotient singularities. -/
theorem hasDerivAt_cosQuotMode (m : ℕ) (β : ℝ) :
    HasDerivAt (cosQuotMode m) (cosQuotModeDeriv m β) β := by
  have h : HasDerivAt (fun t ↦ ∑ i ∈ range (m + 1), (cosQuotientCoeff m i : ℝ) *
      Real.cos (2 * (i : ℝ) * t)) (∑ i ∈ range (m + 1), (cosQuotientCoeff m i : ℝ) *
      (-Real.sin (2 * (i : ℝ) * β) * (2 * (i : ℝ) * 1))) β :=
    HasDerivAt.fun_sum fun i _ ↦ (((hasDerivAt_id β).const_mul _).cos).const_mul _
  refine h.congr_deriv ?_
  unfold cosQuotModeDeriv
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- `sin β cos β q_m' - 2 sin² β q_m = sin β p_m' - sin² β q_m`. -/
theorem pressQuot_identity (m : ℕ) (β : ℝ) :
    Real.sin β * Real.cos β * cosQuotModeDeriv m β - 2 * Real.sin β ^ 2 * cosQuotMode m β =
      Real.sin β * pressModeDeriv m β - Real.sin β ^ 2 * cosQuotMode m β := by
  have h1 := (Real.hasDerivAt_cos β).fun_mul (hasDerivAt_cosQuotMode m β)
  have h2 : HasDerivAt (pressMode m) (pressModeDeriv m β) β := by
    have h := ((hasDerivAt_id β).const_mul (2 * (m : ℝ) + 1)).cos
    simp only [id_eq, mul_one] at h
    unfold pressMode pressModeDeriv
    convert h using 1
    ring
  rw [show (fun t ↦ Real.cos t * cosQuotMode m t) = pressMode m from
    funext fun t ↦ cos_mul_cosQuotMode m t] at h1
  have e := h1.unique h2
  linear_combination Real.sin β * e

/-- The first-stage rows of the pressure at the angular index `l` with the transform `κ`. -/
def pressRow (κ : ℕ → ℝ → ℝ) (l : Fin L) (β : ℝ) : ℝ := ∑ m : Fin M, B.pressure m l * κ m β

/-- The rows `cos (2lθ)` of the pressure. -/
def pressLaurent (L : ℕ) (l : Fin L) : ℕ → ℝ := cosLaurent (2 * L) (2 * l) 1

/-- The rows `-2l sin (2lθ)` of the pressure derivative. -/
def pressDerivLaurent (L : ℕ) (l : Fin L) : ℕ → ℝ := sinLaurent (2 * L) (2 * l) (-(2 * (l : ℝ)))

/-- The radial reduced pressure gradient row at `β`. -/
def evPressRow0 (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ Real.sin β / B.scale * pressRow B pressModeDeriv l β -
    Real.sin β ^ 2 / B.scale * pressRow B cosQuotMode l β) (pressLaurent L)

/-- The polar reduced pressure gradient row at `β`. -/
def evPressRow1 (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ 1 / B.scale * pressRow B cosQuotMode l β) (pressDerivLaurent L)

private theorem sum_fin_cosQuot (m : Fin M) (f : ℕ → ℝ) :
    ∑ i : Fin M, (cosQuotientCoeff m i : ℝ) * f i =
      ∑ i ∈ range (m + 1), (cosQuotientCoeff m i : ℝ) * f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (cosQuotientCoeff m i : ℝ) * f i) M]
  have hm : m.1 + 1 ≤ M := m.isLt
  rw [← sum_range_add_sum_Ico _ hm]
  have hz : ∑ i ∈ Ico (m.1 + 1) M, (cosQuotientCoeff m i : ℝ) * f i = 0 :=
    sum_eq_zero fun i hi ↦ by
      have : m.1 < i := (mem_Ico.mp hi).1
      simp [cosQuotientCoeff, this]
  rw [hz, add_zero]

/-- At fixed β the regularized pressure quotient is an even-frequency angular cosine series with
first-stage coefficients formed from `cosQuotMode`. -/
theorem eval_pressureQuotientTrig (β θ : ℝ) :
    B.pressureQuotientTrig.eval β θ =
      ∑ l : Fin L, pressRow B cosQuotMode l β * Real.cos (((2 * l : ℕ) : ℝ) * θ) := by
  simp only [FiniteRank.DecayingCoefficients.pressureQuotientTrig, pressureQuotientTable,
    eval_sum, eval_monomial, trigMode_zero, Algebra.algebraMap_self, RingHom.id_apply, pressRow,
    cosQuotMode, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  have := sum_fin_cosQuot m (fun i ↦ B.pressure m l * Real.cos (2 * i * β) *
    Real.cos (((2 * l : ℕ) : ℝ) * θ))
  rw [mul_sum, sum_mul]
  convert this using 2 with i _ i _ <;> push_cast <;> ring

/-- Differentiating the pressure quotient in β replaces its first-stage quotient modes by their
derivatives while preserving the angular cosine rows. -/
theorem eval_dβ_pressureQuotientTrig (β θ : ℝ) :
    B.pressureQuotientTrig.dβ.eval β θ =
      ∑ l : Fin L, pressRow B cosQuotModeDeriv l β * Real.cos (((2 * l : ℕ) : ℝ) * θ) := by
  simp only [FiniteRank.DecayingCoefficients.pressureQuotientTrig, pressureQuotientTable,
    dβ_sum, dβ_monomial_zero, eval_sum, eval_monomial, trigMode_zero, trigMode_one,
    Algebra.algebraMap_self, RingHom.id_apply, pressRow, cosQuotModeDeriv, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  have := sum_fin_cosQuot m (fun i ↦ B.pressure m l * (-(2 * (i : ℝ)) * Real.sin (2 * i * β)) *
    Real.cos (((2 * l : ℕ) : ℝ) * θ))
  rw [mul_sum, sum_mul]
  convert this using 2 with i _ i _ <;> push_cast <;> ring

/-- The angular derivative of the pressure quotient multiplies each even angular frequency by its
negative sine factor, leaving the radial quotient coefficients fixed. -/
theorem eval_dθ_pressureQuotientTrig (β θ : ℝ) :
    B.pressureQuotientTrig.dθ.eval β θ =
      ∑ l : Fin L, pressRow B cosQuotMode l β *
        (-((2 * l : ℕ) : ℝ) * Real.sin (((2 * l : ℕ) : ℝ) * θ)) := by
  simp only [FiniteRank.DecayingCoefficients.pressureQuotientTrig, pressureQuotientTable,
    dθ_sum, dθ_monomial_zero, eval_sum, eval_monomial, trigMode_zero, trigMode_one,
    Algebra.algebraMap_self, RingHom.id_apply, pressRow, cosQuotMode, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  have := sum_fin_cosQuot m (fun i ↦ B.pressure m l * Real.cos (2 * i * β) *
    (-((2 * l : ℕ) : ℝ) * Real.sin (((2 * l : ℕ) : ℝ) * θ)))
  rw [mul_sum, sum_mul]
  convert this using 2 with i _ i _ <;> push_cast <;> ring

/-- **The radial reduced pressure gradient at every node.** -/
theorem eval_fieldPressureQuotientTrig_zero_eq {Nβ Nθ : ℕ} (h₁ : 2 * M + 2 ≤ Nβ)
    (h₂ : 2 * L ≤ Nθ) (β θ : ℝ) :
    (B.fieldPressureQuotientTrig Nβ Nθ 0).eval β θ =
      laurentCos (2 * L) (evPressRow0 B β) θ := by
  simp (disch := omega) only [FiniteRank.DecayingCoefficients.fieldPressureQuotientTrig,
    pressureQuotientGradient, Matrix.cons_val_zero, eval_smul, eval_sub, eval_resize, eval_mul,
    eval_sinβ, eval_cosβ, Algebra.algebraMap_self, RingHom.id_apply]
  rw [eval_dβ_pressureQuotientTrig, eval_pressureQuotientTrig, evPressRow0,
    laurentCos_rowCombination]
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [pressLaurent, laurentCos_cosLaurent (by omega)]
  have : Real.sin β * Real.cos β * pressRow B cosQuotModeDeriv l β -
      2 * Real.sin β ^ 2 * pressRow B cosQuotMode l β =
      Real.sin β * pressRow B pressModeDeriv l β - Real.sin β ^ 2 * pressRow B cosQuotMode l β := by
    simp only [pressRow, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun m _ ↦ by linear_combination B.pressure m l * pressQuot_identity m β
  linear_combination (1 / B.scale) * Real.cos (((2 * l : ℕ) : ℝ) * θ) * this

/-- **The polar reduced pressure gradient at every node.** -/
theorem eval_fieldPressureQuotientTrig_one_eq {Nβ Nθ : ℕ} (h₁ : 2 * M ≤ Nβ) (h₂ : 2 * L ≤ Nθ)
    (β θ : ℝ) :
    (B.fieldPressureQuotientTrig Nβ Nθ 1).eval β θ =
      laurentSin (2 * L) (evPressRow1 B β) θ := by
  simp (disch := omega) only [FiniteRank.DecayingCoefficients.fieldPressureQuotientTrig,
    pressureQuotientGradient, Matrix.cons_val_one, Matrix.cons_val_zero, eval_smul, eval_resize,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [eval_dθ_pressureQuotientTrig, evPressRow1, laurentSin_rowCombination, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [pressDerivLaurent, laurentSin_sinLaurent (by omega)]
  push_cast
  ring

/-- An axisymmetric pressure has zero azimuthal reduced gradient, independently of the ambient table
dimensions. -/
theorem eval_fieldPressureQuotientTrig_two {Nβ Nθ : ℕ} (β θ : ℝ) :
    (B.fieldPressureQuotientTrig Nβ Nθ 2).eval β θ = 0 := by
  simp [FiniteRank.DecayingCoefficients.fieldPressureQuotientTrig, pressureQuotientGradient]

end NavierStokes.Nonuniqueness.EvenResidual
