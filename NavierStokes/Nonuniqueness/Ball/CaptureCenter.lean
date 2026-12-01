/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Matrix.CenterCertificates

/-!
# The distance of a shifted pairing matrix from a rational center

The certified pairing matrices of the ball modes come as entries `ρ_a ρ_b Q_ab` with errors
`ρ_a ρ_b (ε_A μ_a μ_b + ε_R ν_a ν_b + ε_N (μ_a + μ_b) + ε_B)`, where `ρ_a` are irrational frame
weights and `μ_a`, `ν_a` magnitude and amplitude bounds of the modes. The capture certificates
need the scaled shifted matrix `σ (A + δ M) σ` within a bilinear bound of a rational center `c`.
`bilinearBound_shifted_sub_center` gives that bound from rational approximations `ρ̂_a` of the
weights (`|ρ_a - ρ̂_a| ≤ η ρ̂_a`), an entrywise check that `c` rounds
`σ_a σ_b ρ̂_a ρ̂_b Q_ab` plus a diagonal approximation `dg` of `δ σ² M` (the mass matrix is
diagonal), and norms of the scaled weight vectors: four envelopes from the entry errors, one
uniform term for the rounding and the weight approximation, and the diagonal mass term.
-/

@[expose] public section

open Finset

namespace NavierStokes.Nonuniqueness.Ball

open PDE.Analysis.Matrix

/-- The product of two approximate weights: `|ρ_a ρ_b - ρ̂_a ρ̂_b| ≤ η (2 + η) ρ̂_a ρ̂_b`. -/
theorem abs_mul_sub_mul_le_of_rel {ρa ρb ha hb η : ℝ} (hη : 0 ≤ η) (ha0 : 0 ≤ ha) (hb0 : 0 ≤ hb)
    (hra : |ρa - ha| ≤ η * ha) (hrb : |ρb - hb| ≤ η * hb) :
    |ρa * ρb - ha * hb| ≤ η * (2 + η) * (ha * hb) := by
  have he : ρa * ρb - ha * hb = (ρa - ha) * hb + ha * (ρb - hb) + (ρa - ha) * (ρb - hb) := by
    ring
  rw [he]
  calc |(ρa - ha) * hb + ha * (ρb - hb) + (ρa - ha) * (ρb - hb)|
      ≤ |ρa - ha| * hb + ha * |ρb - hb| + |ρa - ha| * |ρb - hb| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
        · rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg ha0]
        · rw [abs_mul]
    _ ≤ η * ha * hb + ha * (η * hb) + η * ha * (η * hb) := by
        gcongr
    _ = η * (2 + η) * (ha * hb) := by ring

/-- **The shifted pairing matrix at a rational center.** With the entry errors of `A`, a diagonal
`M`, weights `ρ̂` within relative `η` of `ρ`, a center `c` within `τ` of
`σ_a σ_b ρ̂_a ρ̂_b Q_ab` plus `dg` on the diagonal, `|σ_a σ_b ρ̂_a ρ̂_b Q_ab| ≤ Γ`,
`|δ σ_a² M_aa - dg_a| ≤ τ_d` and the norms `X₀ ≥ |σ ρ|`, `X₁ ≥ |σ ρ μ|`, `X₂ ≥ |σ ρ ν|`,
`s² ≥ N`, the matrix `σ (A + δ M) σ - c` has the bilinear bound
`ε_A X₁² + ε_R X₂² + 2 ε_N X₁ X₀ + ε_B X₀² + (τ + η (2 + η) Γ) s² + τ_d`. -/
theorem bilinearBound_shifted_sub_center {N : ℕ} {A M Q c : Fin N → Fin N → ℝ}
    {σ ρ ρh μ ν dg : Fin N → ℝ} {δ εA εR εN εB η τ τd Γ X₀ X₁ X₂ s : ℝ}
    (hσ : ∀ a, 0 ≤ σ a) (hρ0 : ∀ a, 0 ≤ ρ a) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hεA : 0 ≤ εA) (hεR : 0 ≤ εR) (hεN : 0 ≤ εN) (hεB : 0 ≤ εB)
    (hA : ∀ a b, |A a b - ρ a * ρ b * Q a b| ≤
      ρ a * ρ b * (εA * μ a * μ b + εR * ν a * ν b + εN * (μ a + μ b) + εB))
    (hM : ∀ a b, a ≠ b → M a b = 0)
    (hη : 0 ≤ η) (hρh0 : ∀ a, 0 ≤ ρh a) (hρ : ∀ a, |ρ a - ρh a| ≤ η * ρh a)
    (hc : ∀ a b, |σ a * σ b * (ρh a * ρh b * Q a b) + (if a = b then dg a else 0) - c a b| ≤ τ)
    (hΓ : ∀ a b, |σ a * σ b * (ρh a * ρh b * Q a b)| ≤ Γ)
    (hdg : ∀ a, |δ * σ a ^ 2 * M a a - dg a| ≤ τd)
    (hX₀ : ∑ a, (σ a * ρ a) ^ 2 ≤ X₀ ^ 2) (hX₁ : ∑ a, (σ a * ρ a * μ a) ^ 2 ≤ X₁ ^ 2)
    (hX₂ : ∑ a, (σ a * ρ a * ν a) ^ 2 ≤ X₂ ^ 2) (h₀ : 0 ≤ X₀) (h₁ : 0 ≤ X₁) (h₂ : 0 ≤ X₂)
    (hs0 : 0 ≤ s) (hs : (N : ℝ) ≤ s ^ 2) (hu : 0 ≤ τ + η * (2 + η) * Γ) (hτd : 0 ≤ τd) :
    BilinearBound (fun a b ↦ σ a * (A a b + δ * M a b) * σ b - c a b)
      (εA * X₁ ^ 2 + εR * X₂ ^ 2 + 2 * (εN * X₁ * X₀) + εB * X₀ ^ 2 +
        (τ + η * (2 + η) * Γ) * s ^ 2 + τd) := by
  set u := τ + η * (2 + η) * Γ
  set x₀ : Fin N → ℝ := fun a ↦ σ a * ρ a
  set x₁ : Fin N → ℝ := fun a ↦ σ a * ρ a * μ a
  set x₂ : Fin N → ℝ := fun a ↦ σ a * ρ a * ν a
  have hx₀ : ∀ a, 0 ≤ x₀ a := fun a ↦ mul_nonneg (hσ a) (hρ0 a)
  have hx₁ : ∀ a, 0 ≤ x₁ a := fun a ↦ mul_nonneg (hx₀ a) (hμ a)
  have hx₂ : ∀ a, 0 ≤ x₂ a := fun a ↦ mul_nonneg (hx₀ a) (hν a)
  let t : Fin 5 → Fin N → ℝ := ![fun a ↦ εA / 2 * x₁ a, fun a ↦ εR / 2 * x₂ a,
    fun a ↦ εN * x₁ a, fun a ↦ εB / 2 * x₀ a, fun _ ↦ u / 2]
  let v : Fin 5 → Fin N → ℝ := ![x₁, x₂, x₀, x₀, fun _ ↦ 1]
  let T : Fin 5 → ℝ := ![εA / 2 * X₁, εR / 2 * X₂, εN * X₁, εB / 2 * X₀, u / 2 * s]
  let U : Fin 5 → ℝ := ![X₁, X₂, X₀, X₀, s]
  have hsq : ∀ (w F : ℝ) (f : Fin N → ℝ), ∑ k, f k ^ 2 ≤ F ^ 2 →
      ∑ k, (w * f k) ^ 2 ≤ (w * F) ^ 2 := fun w F f h ↦ by
    simp only [mul_pow, ← mul_sum]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hone : ∑ _k : Fin N, (1 : ℝ) ^ 2 ≤ s ^ 2 := by simpa using hs
  have hdiag : BilinearBound (fun a b ↦ δ * σ a * σ b * M a b - if a = b then dg a else 0) τd := by
    refine bilinearBound_of_diagonal hτd (fun a b hab ↦ ?_) (fun a ↦ ?_)
    · simp only [hab, ite_false, hM a b hab, mul_zero, sub_zero]
    · simp only [ite_true]
      have := hdg a
      rwa [show δ * σ a * σ a * M a a = δ * σ a ^ 2 * M a a by ring]
  have key := bilinearBound_of_envelopes (D := fun a b ↦ σ a * σ b * (A a b - ρ a * ρ b * Q a b) +
      σ a * σ b * ((ρ a * ρ b - ρh a * ρh b) * Q a b) +
      (σ a * σ b * (ρh a * ρh b * Q a b) + (if a = b then dg a else 0) - c a b))
    (t := t) (u := v) (T := T) (U := U) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hsum := key.add hdiag
    have hfun : (fun a b ↦ σ a * (A a b + δ * M a b) * σ b - c a b) = fun a b ↦
        (σ a * σ b * (A a b - ρ a * ρ b * Q a b) +
          σ a * σ b * ((ρ a * ρ b - ρh a * ρh b) * Q a b) +
          (σ a * σ b * (ρh a * ρh b * Q a b) + (if a = b then dg a else 0) - c a b)) +
        (δ * σ a * σ b * M a b - if a = b then dg a else 0) := by
      funext a b; ring
    rw [hfun]
    convert hsum using 1
    simp [Fin.sum_univ_five, T, U]
    ring
  · intro a b
    have hσσ : 0 ≤ σ a * σ b := mul_nonneg (hσ a) (hσ b)
    have e1 : |σ a * σ b * (A a b - ρ a * ρ b * Q a b)| ≤ εA * x₁ a * x₁ b +
        εR * x₂ a * x₂ b + εN * (x₁ a * x₀ b + x₀ a * x₁ b) + εB * x₀ a * x₀ b := by
      rw [abs_mul, abs_of_nonneg hσσ]
      calc σ a * σ b * |A a b - ρ a * ρ b * Q a b|
          ≤ σ a * σ b * (ρ a * ρ b * (εA * μ a * μ b + εR * ν a * ν b + εN * (μ a + μ b) + εB)) :=
            mul_le_mul_of_nonneg_left (hA a b) hσσ
        _ = _ := by simp only [x₀, x₁, x₂]; ring
    have e2 : |σ a * σ b * ((ρ a * ρ b - ρh a * ρh b) * Q a b)| ≤ η * (2 + η) * Γ := by
      have hp := abs_mul_sub_mul_le_of_rel hη (hρh0 a) (hρh0 b) (hρ a) (hρ b)
      calc |σ a * σ b * ((ρ a * ρ b - ρh a * ρh b) * Q a b)|
          = |ρ a * ρ b - ρh a * ρh b| * (σ a * σ b * |Q a b|) := by
            rw [abs_mul (σ a * σ b), abs_of_nonneg hσσ, abs_mul]; ring
        _ ≤ η * (2 + η) * (ρh a * ρh b) * (σ a * σ b * |Q a b|) := by gcongr
        _ = η * (2 + η) * |σ a * σ b * (ρh a * ρh b * Q a b)| := by
            rw [abs_mul (σ a * σ b), abs_of_nonneg hσσ, abs_mul (ρh a * ρh b),
              abs_of_nonneg (mul_nonneg (hρh0 a) (hρh0 b))]
            ring
        _ ≤ η * (2 + η) * Γ := mul_le_mul_of_nonneg_left (hΓ a b) (by positivity)
    have e3 := hc a b
    have hbound : |σ a * σ b * (A a b - ρ a * ρ b * Q a b) +
        σ a * σ b * ((ρ a * ρ b - ρh a * ρh b) * Q a b) +
        (σ a * σ b * (ρh a * ρh b * Q a b) + (if a = b then dg a else 0) - c a b)| ≤
        εA * x₁ a * x₁ b + εR * x₂ a * x₂ b + εN * (x₁ a * x₀ b + x₀ a * x₁ b) +
          εB * x₀ a * x₀ b + u := by
      have h3 := abs_add_le (σ a * σ b * (A a b - ρ a * ρ b * Q a b) +
          σ a * σ b * ((ρ a * ρ b - ρh a * ρh b) * Q a b))
        (σ a * σ b * (ρh a * ρh b * Q a b) + (if a = b then dg a else 0) - c a b)
      have h2 := abs_add_le (σ a * σ b * (A a b - ρ a * ρ b * Q a b))
        (σ a * σ b * ((ρ a * ρ b - ρh a * ρh b) * Q a b))
      simp only [u]
      linarith
    refine hbound.trans (le_of_eq ?_)
    simp [Fin.sum_univ_five, t, v]
    ring
  · intro r a
    fin_cases r
    · exact mul_nonneg (by positivity) (hx₁ a)
    · exact mul_nonneg (by positivity) (hx₂ a)
    · exact mul_nonneg hεN (hx₁ a)
    · exact mul_nonneg (by positivity) (hx₀ a)
    · exact div_nonneg hu zero_le_two
  · intro r a
    fin_cases r
    · exact hx₁ a
    · exact hx₂ a
    · exact hx₀ a
    · exact hx₀ a
    · exact zero_le_one
  · intro r
    fin_cases r
    · exact mul_nonneg (by positivity) h₁
    · exact mul_nonneg (by positivity) h₂
    · exact mul_nonneg hεN h₁
    · exact mul_nonneg (by positivity) h₀
    · exact mul_nonneg (div_nonneg hu zero_le_two) hs0
  · intro r
    fin_cases r
    · exact h₁
    · exact h₂
    · exact h₀
    · exact h₀
    · exact hs0
  · intro r
    fin_cases r
    · exact hsq _ _ x₁ hX₁
    · exact hsq _ _ x₂ hX₂
    · exact hsq _ _ x₁ hX₁
    · exact hsq _ _ x₀ hX₀
    · have h := hsq (u / 2) s (fun _ ↦ 1) hone
      simp only [mul_one] at h
      exact h
  · intro r
    fin_cases r
    · exact hX₁
    · exact hX₂
    · exact hX₀
    · exact hX₀
    · exact hone

end NavierStokes.Nonuniqueness.Ball
