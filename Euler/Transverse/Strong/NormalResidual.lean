/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Strong.Algebra

/-!
# Recovering the normal residual

A residual killed by the adjoint of a frame spanning `m⊥` equals its normal component. Applied
to the projected equation (3.28), this gives the pressure coefficient `(m·f - 2m·MA)/Dm` of
(3.29).

## Main definitions

* `normalCoefficient`: the normal component `m·r / |m|²`.

## Main results

* `eq_normal_of_tangent_orthogonal`, `eq_normal_of_adjoint_zero`: a residual orthogonal to `m⊥`
  is `(m·r / |m|²) m`.
* `physical_velocity_balance`: (3.28) and `Q_t = MQ` give the velocity equation (3.29).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransverseNormalResidual

open InnerProductSpace ContinuousLinearMap Euler.TransverseGramInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normal component `m·r / D_m` of `r`, with `D_m = |m|²` as in (3.7). -/
def normalCoefficient (m r : E) : ℝ := ⟪m, r⟫_ℝ / ‖m‖ ^ 2

/-- If `r` is orthogonal to `m⊥`, then `r = (m·r / |m|²) m`. -/
private theorem eq_normal_of_tangent_orthogonal (m r : E) (hm : m ≠ 0)
    (hr : ∀ x : E, ⟪m, x⟫_ℝ = 0 → ⟪r, x⟫_ℝ = 0) :
    r = normalCoefficient m r • m := by
  let w := r - normalCoefficient m r • m
  have hw : ⟪m, w⟫_ℝ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, normalCoefficient]
    field_simp
    ring
  have hz : w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪r - normalCoefficient m r • m, w⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, hr w hw, hw, mul_zero, sub_self]
  exact sub_eq_zero.mp hz

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [CompleteSpace U] [CompleteSpace E]

/-- If `Q` spans `m⊥` and `Qᵀr = 0`, then `r = (m·r / |m|²) m`. -/
private theorem eq_normal_of_adjoint_zero (Q : U →L[ℝ] E) (m r : E) (hm : m ≠ 0)
    (hRange : ∀ η, ⟪m, η⟫_ℝ = 0 → ∃ x : U, Q x = η)
    (hr : Q.adjoint r = 0) : r = normalCoefficient m r • m := by
  apply eq_normal_of_tangent_orthogonal m r hm
  intro η hη
  obtain ⟨x, rfl⟩ := hRange η hη
  rw [← adjoint_inner_left, hr, inner_zero_left]

/-- If `Q` spans `m⊥`, `Q_t = M Q` and (3.28) holds, then `A = Q v` satisfies the velocity
equation `A_t + MA + ((m·f - 2 m·MA) / |m|²) m = f` of (3.29). -/
theorem physical_velocity_balance (Q Q₁ : U →L[ℝ] E) (M : E →L[ℝ] E)
    (m : E) (hm : m ≠ 0)
    (hTangent : ∀ x, ⟪m, Q x⟫_ℝ = 0)
    (hRange : ∀ η, ⟪m, η⟫_ℝ = 0 → ∃ x : U, Q x = η)
    (hflow : Q₁ = M.comp Q) (v a : U) (f : E)
    (heq : gram Q a = Q.adjoint (f - (2 : ℝ) • Q₁ v)) :
    (Q₁ v + Q a) + M (Q v) +
      ((⟪m, f⟫_ℝ - 2 * ⟪m, M (Q v)⟫_ℝ) / ‖m‖ ^ 2) • m = f := by
  let r := f - (Q₁ v + Q a) - M (Q v)
  have hQr : Q.adjoint r = 0 := by
    dsimp only [r]
    rw [hflow] at heq ⊢
    simp only [gram, comp_apply, map_sub, map_add, map_smul] at heq ⊢
    linear_combination (norm := module) -heq
  have hr := eq_normal_of_adjoint_zero Q m r hm hRange hQr
  have hco : normalCoefficient m r = (⟪m, f⟫_ℝ - 2 * ⟪m, M (Q v)⟫_ℝ) / ‖m‖^2 := by
    simp only [normalCoefficient, r, inner_sub_right, inner_add_right, hTangent,
      add_zero, hflow, comp_apply]
    ring
  rw [hco] at hr
  calc
    (Q₁ v + Q a) + M (Q v) +
        ((⟪m, f⟫_ℝ - 2 * ⟪m, M (Q v)⟫_ℝ) / ‖m‖^2) • m =
        (Q₁ v + Q a) + M (Q v) + r := by rw [hr]
    _ = f := by dsimp only [r]; abel

end Euler.TransverseNormalResidual
