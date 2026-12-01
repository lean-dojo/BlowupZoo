/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientFactorValues
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientMesh

/-!
# The operator norm of the derivative from the quarter plane

The derivative of a decaying field at `x ≠ 0` has the frame matrix of the gradient tables at
`(arctan (|x| / s), θ(x))` with `θ(x) ∈ [0, π]`; the reflection `θ ↦ π - θ` changes the entries by
signs, so a bound `ρ² |u|²` of the quadratic form on `[0, π/2] × [0, π/2]` bounds the operator
norm by `ρ` everywhere off the origin (`norm_fderiv_cartesianVelocity_le_of_quadForm_le`).
`gradientTrigTrace` is the matrix of tables with the entry `(2, 2)` replaced by
`-(G₀₀ + G₁₁)`, which has the same values on `[0, π/2] × [0, π]` by the vanishing trace
(`quadForm_gradientTrigTrace`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open Finset Set
open scoped RealInnerProductSpace

variable {M L : ℕ}

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L)

/-- The gradient tables with the entry `(2, 2)` replaced by `-(G₀₀ + G₁₁)`. -/
def gradientTrigTrace (i k : Fin 3) : TrigPoly2 (2 * M + 5) (2 * L + 1) ℝ :=
  if i = 2 ∧ k = 2 then -(B.gradientTrig 0 0 + B.gradientTrig 1 1) else B.gradientTrig i k

/-- For positive spatial scale, replacing the final diagonal entry by minus the other two preserves
every evaluated gradient entry on the closed coordinate domain. -/
theorem eval_gradientTrigTrace (hs : 0 < B.scale) {β θ : ℝ} (hβ : β ∈ Icc 0 (Real.pi / 2))
    (hθ : θ ∈ Icc 0 Real.pi) (i k : Fin 3) :
    (B.gradientTrigTrace i k).eval β θ = (B.gradientTrig i k).eval β θ := by
  unfold gradientTrigTrace
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have := B.sum_eval_gradientTrig_diag_eq_zero hs hβ hθ
    rw [Fin.sum_univ_three] at this
    rw [eval_neg, eval_add]
    linarith
  · rfl

/-- The trace-replaced gradient tables have the same evaluated squared matrix-action form as the
original gradient on the closed coordinate domain. -/
theorem quadForm_gradientTrigTrace (hs : 0 < B.scale) {β θ : ℝ}
    (hβ : β ∈ Icc 0 (Real.pi / 2)) (hθ : θ ∈ Icc 0 Real.pi) (u : Fin 3 → ℝ) :
    quadForm B.gradientTrigTrace β θ u = quadForm B.gradientTrig β θ u := by
  simp only [quadForm, B.eval_gradientTrigTrace hs hβ hθ]

/-- **The operator norm from the quarter plane.** -/
theorem norm_fderiv_cartesianVelocity_le_of_quadForm_le (hs : 0 < B.scale) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ β ∈ Icc 0 (Real.pi / 2), ∀ θ ∈ Icc 0 (Real.pi / 2), ∀ u : Fin 3 → ℝ,
      quadForm B.gradientTrig β θ u ≤ ρ ^ 2 * ∑ k, u k ^ 2) {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ B.cartesianVelocity x‖ ≤ ρ := by
  set β := Real.arctan (‖x‖ / B.scale)
  set θ := polarAngle x
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hβ : β ∈ Icc 0 (Real.pi / 2) :=
    ⟨(Real.arctan_pos.mpr (div_pos hn hs)).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hθ : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hq : ∀ u : Fin 3 → ℝ, quadForm B.gradientTrig β θ u ≤ ρ ^ 2 * ∑ k, u k ^ 2 := by
    intro u
    rcases le_total θ (Real.pi / 2) with hle | hle
    · exact h β hβ θ ⟨hθ.1, hle⟩ u
    · have hr : ∀ i k, (B.gradientTrig i k).eval β θ =
          ![1, -1, 1] i * ![1, -1, 1] k * (B.gradientTrig i k).eval β (Real.pi - θ) := by
        intro i k
        have := (B.gradientTrig_reflections β (Real.pi - θ) i k).2
        rw [sub_sub_cancel] at this
        rw [this]
      have hs1 : ∀ i : Fin 3, (![1, -1, 1] : Fin 3 → ℝ) i ^ 2 = 1 := fun i ↦ by
        fin_cases i <;> norm_num
      rw [quadForm_sign B.gradientTrig hs1 hr u]
      have hu : ∑ k, ((![1, -1, 1] : Fin 3 → ℝ) k * u k) ^ 2 = ∑ k, u k ^ 2 :=
        sum_congr rfl fun k _ ↦ by rw [mul_pow, hs1 k, one_mul]
      rw [← hu]
      exact h β hβ (Real.pi - θ) ⟨by linarith [hθ.2], by linarith⟩ _
  have h2 := norm_le_sqrt_of_quadForm_le (fderiv ℝ B.cartesianVelocity x) θ (azimuthalAngle x)
    (sq_nonneg ρ) fun c ↦ by
      have := hq c
      simp only [quadForm] at this
      have hf : ∀ i k, ⟪frame θ (azimuthalAngle x) i,
          fderiv ℝ B.cartesianVelocity x (frame θ (azimuthalAngle x) k)⟫ =
            (B.gradientTrig i k).eval β θ := B.frame_fderiv_cartesianVelocity hs hx
      simp only [hf]
      exact this
  rwa [Real.sqrt_sq hρ] at h2

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
