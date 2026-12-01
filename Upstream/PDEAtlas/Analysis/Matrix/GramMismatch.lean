/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Matrix.CenterCertificates
public import Upstream.SymLean.Numerics.MatrixPerturbation
import Mathlib.Algebra.BigOperators.Field

/-!
# The Gram mismatch and the residual angle from Frobenius norms

## Motivation

The capture of a positive form by approximate eigenpairs needs two small constants: `ε₃`, how
far the Gram matrix `G` of the modes in the form is from `Λ = diag(μ)`, and `ε₄`, the angle
between the modes and the complement, from the residuals of the eigenvalue problem. How do
Frobenius norms of explicit matrices bound them?

## The idea

For `ε₃`, write `e` for a bound of the form of `G - Λ` relative to `Λ`:
`|dᵀ G d - dᵀ Λ d| ≤ e dᵀ Λ d`. This is `‖1 - Λ^{-1/2} G Λ^{-1/2}‖ ≤ e` without square roots,
and the Frobenius sum `∑ᵢⱼ (G i j - δᵢⱼ μᵢ)² / (μᵢ μⱼ) ≤ e²` implies it. Then
`|dᵀ G d - ∑ⱼ ((G d)ⱼ)² / μⱼ| ≤ e dᵀ G d` for every `d`, which is
`‖1 - G^{1/2} Λ⁻¹ G^{1/2}‖ ≤ e` without square roots. The proof uses two Cauchy-Schwarz
inequalities, one with the weights `μ` and one in the form `G`, and the relative bound at the
two vectors `d` and `Λ⁻¹ G d`.

For `ε₄`, let `P` be the matrix of the residuals against the trial family and `e k > 0` the
diagonal energy matrix. The Cauchy-Schwarz inequality in each row bounds
`∑ₖ ((P Λ⁻¹ b)ₖ)² / eₖ` by the Frobenius sum `ρ² = ∑ₖⱼ (P k j / μⱼ)² / eₖ` times `|b|²`, and a
lower bound `1 - γ` of the energy Gram matrix of the modes turns `|b|²` into the energy of the
combination. This gives `ε₄² = ρ² / (1 - γ)`.

## Main results

* `abs_sub_sum_sq_div_le_of_relative` (all symmetric positive semidefinite `G`, all positive
  `μ`): the two-sided Gram mismatch from the relative bound.
* `abs_sub_sum_mul_sq_le_of_frobenius` (all matrices, all positive `μ`): the relative bound
  from the Frobenius sum.
* `sub_sum_sq_div_le_of_frobenius` (all symmetric positive semidefinite `G`): the one-sided
  mismatch in the form that `PDE.Analysis.Operator.sub_sum_sq_div_le_of_matrix` takes.
* `sum_sq_le_quadForm_of_frobenius_sub_one` (all matrices): `G ⪰ (1 - γ) I` when
  `‖G - I‖_F ≤ γ`.
* `residual_form_le_of_frobenius` (all matrices, all positive `e`): the residual bound with
  `ε₄² = ρ² / (1 - γ)`.

## Relations

`abs_sub_sum_sq_div_le_of_relative` strengthens the hypothesis of
`PDE.Analysis.Operator.sub_sum_sq_div_le_of_matrix` (Lemma 1 of Hou, Wang and Yang) to both
signs. `gram_form_ge_of_center` of `PDE.Analysis.Matrix.CenterCertificates` certifies the
one-sided bound `G ⪰ θ Λ` from a centre. `residual_form_le_of_frobenius` has the conclusion of
`residual_form_le_of_center` there. `sum_sq_le_quadForm_of_frobenius_sub_one` gives the
hypothesis `τ_E |b|² ≤ bᵀ G_E b` of `PDE.Analysis.Operator.form_residual_le_of_gram_lower`,
which is Lemma 2 with the printed `ε₄`. The Cauchy-Schwarz inequality of a positive
semidefinite matrix is `CAS.Numerics.sq_dotProduct_mulVec_le`.

## What stays open

The bound of `ε₄` is for a diagonal energy matrix, the case of an energy-orthogonal trial
family. For a general energy matrix, `form_residual_le_of_block` of
`PDE.Analysis.Operator.FiniteRankCaptureCertificates` is the certificate.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, Lemmas 1 and 2 and (4.16),
  pp. 31-32, and their proofs in Appendix B, pp. 71-72. <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public section

open Finset Matrix

namespace PDE.Analysis.Matrix

open CAS.Analysis.Matrix

variable {κ : Type*} [Fintype κ]

/-! ### The Gram mismatch -/

/-- The scalar step of the Gram mismatch. With `a = dᵀ Λ d`, `g = dᵀ G d`,
`s = ∑ⱼ ((G d)ⱼ)² / μⱼ` and `h` the form of `G` at `Λ⁻¹ G d`: if `g² ≤ a s`, `s² ≤ h g`,
`h ≤ (1 + e) s` and `(1 - e) a ≤ g`, then `|g - s| ≤ e g`. -/
theorem abs_sub_le_of_sq_le_mul {a g s h e : ℝ} (hg : 0 ≤ g) (hs : 0 ≤ s) (he : 0 ≤ e)
    (h1 : g ^ 2 ≤ a * s) (h2 : s ^ 2 ≤ h * g) (h3 : h ≤ (1 + e) * s) (h4 : (1 - e) * a ≤ g) :
    |g - s| ≤ e * g := by
  have hup : s ≤ (1 + e) * g := by
    rcases hs.eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    · have h5 : s * s ≤ s * ((1 + e) * g) := by
        nlinarith [mul_le_mul_of_nonneg_right h3 hg]
      exact le_of_mul_le_mul_left h5 hpos
  have hlow : (1 - e) * g ≤ s := by
    rcases hg.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      exact hs
    · rcases le_or_gt (1 - e) 0 with hneg | hpos'
      · have h6 : 0 ≤ (e - 1) * g := mul_nonneg (by linarith) hg
        linarith
      · have h7 : g * ((1 - e) * g) ≤ g * s := by
          nlinarith [mul_le_mul_of_nonneg_left h1 hpos'.le, mul_le_mul_of_nonneg_right h4 hs]
        exact le_of_mul_le_mul_left h7 hpos
  rw [abs_le]
  constructor <;> linarith

/-- **Gram mismatch from a relative bound.** Let `G` be symmetric with a nonnegative form, `μ`
positive and `|dᵀ G d - ∑ⱼ μⱼ dⱼ²| ≤ e ∑ⱼ μⱼ dⱼ²` for every `d`. Then
`|dᵀ G d - ∑ⱼ ((d G)ⱼ)² / μⱼ| ≤ e dᵀ G d` for every `d`. With square roots the hypothesis is
`‖1 - Λ^{-1/2} G Λ^{-1/2}‖ ≤ e` and the conclusion is `‖1 - G^{1/2} Λ⁻¹ G^{1/2}‖ ≤ e`, the
constant `ε₃` of Hou, Wang and Yang, (4.16), in the form its use in Lemma 1 needs. -/
theorem abs_sub_sum_sq_div_le_of_relative {G : _root_.Matrix κ κ ℝ} (hG : G.IsSymm)
    (hG0 : ∀ d : κ → ℝ, 0 ≤ d ⬝ᵥ G *ᵥ d) {μ : κ → ℝ} (hμ : ∀ j, 0 < μ j) {e : ℝ} (he : 0 ≤ e)
    (hrel : ∀ d : κ → ℝ, |d ⬝ᵥ G *ᵥ d - ∑ j, μ j * d j ^ 2| ≤ e * ∑ j, μ j * d j ^ 2)
    (d : κ → ℝ) :
    |d ⬝ᵥ G *ᵥ d - ∑ j, (d ᵥ* G) j ^ 2 / μ j| ≤ e * (d ⬝ᵥ G *ᵥ d) := by
  have hs : 0 ≤ ∑ j, (d ᵥ* G) j ^ 2 / μ j :=
    sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hμ j).le
  -- `d G = G d` for the symmetric `G`
  have hvm : d ᵥ* G = G *ᵥ d := by rw [← mulVec_transpose, hG.eq]
  have hg : d ⬝ᵥ G *ᵥ d = ∑ j, (d ᵥ* G) j * d j := by
    rw [dotProduct_mulVec]
    rfl
  -- the Cauchy-Schwarz inequality with the weights `μ`
  have h1 : (d ⬝ᵥ G *ᵥ d) ^ 2 ≤ (∑ j, μ j * d j ^ 2) * ∑ j, (d ᵥ* G) j ^ 2 / μ j := by
    rw [hg]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun j _ ↦ mul_nonneg (hμ j).le (sq_nonneg _))
      (fun j _ ↦ div_nonneg (sq_nonneg _) (hμ j).le) fun j _ ↦ le_of_eq ?_
    have hj := (hμ j).ne'
    field
  -- the vector `u = Λ⁻¹ G d`
  obtain ⟨u, hu⟩ : ∃ u : κ → ℝ, ∀ j, u j = (d ᵥ* G) j / μ j :=
    ⟨fun j ↦ (d ᵥ* G) j / μ j, fun _ ↦ rfl⟩
  have hus : ∑ j, μ j * u j ^ 2 = ∑ j, (d ᵥ* G) j ^ 2 / μ j :=
    sum_congr rfl fun j _ ↦ by
      have hj := (hμ j).ne'
      rw [hu j]
      field
  have hud : u ⬝ᵥ G *ᵥ d = ∑ j, (d ᵥ* G) j ^ 2 / μ j := by
    rw [← hvm]
    simp only [dotProduct]
    exact sum_congr rfl fun j _ ↦ by rw [hu j]; ring
  -- the Cauchy-Schwarz inequality in the form `G`
  have h2 : (∑ j, (d ᵥ* G) j ^ 2 / μ j) ^ 2 ≤ (u ⬝ᵥ G *ᵥ u) * (d ⬝ᵥ G *ᵥ d) := by
    rw [← hud]
    exact CAS.Numerics.sq_dotProduct_mulVec_le hG hG0 u d
  -- the relative bound at `u` and at `d`
  have h3 : u ⬝ᵥ G *ᵥ u ≤ (1 + e) * ∑ j, (d ᵥ* G) j ^ 2 / μ j := by
    have h := (abs_le.mp (hrel u)).2
    rw [hus] at h
    linarith
  have h4 : (1 - e) * ∑ j, μ j * d j ^ 2 ≤ d ⬝ᵥ G *ᵥ d := by
    have h := (abs_le.mp (hrel d)).1
    linarith
  exact abs_sub_le_of_sq_le_mul (hG0 d) hs he h1 h2 h3 h4

/-- **The relative bound from a Frobenius sum.** If `μ` is positive and
`∑ᵢⱼ (G i j - δᵢⱼ μᵢ)² / (μᵢ μⱼ) ≤ e²`, then `|dᵀ G d - ∑ⱼ μⱼ dⱼ²| ≤ e ∑ⱼ μⱼ dⱼ²` for every
`d`. The sum is the squared Frobenius norm of `1 - Λ^{-1/2} G Λ^{-1/2}`, the quantity that the
authors' code computes for `ε₃`. -/
theorem abs_sub_sum_mul_sq_le_of_frobenius [DecidableEq κ] {G : _root_.Matrix κ κ ℝ}
    {μ : κ → ℝ} (hμ : ∀ j, 0 < μ j) {e : ℝ} (he : 0 ≤ e)
    (hF : ∑ i, ∑ j, (G i j - if i = j then μ i else 0) ^ 2 / (μ i * μ j) ≤ e ^ 2)
    (d : κ → ℝ) :
    |d ⬝ᵥ G *ᵥ d - ∑ j, μ j * d j ^ 2| ≤ e * ∑ j, μ j * d j ^ 2 := by
  -- the Cauchy-Schwarz inequality over all pairs of indices, with the weights `μᵢ μⱼ`
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (κ × κ))
    (r := fun p ↦ (G p.1 p.2 - if p.1 = p.2 then μ p.1 else 0) * d p.1 * d p.2)
    (f := fun p ↦ (G p.1 p.2 - if p.1 = p.2 then μ p.1 else 0) ^ 2 / (μ p.1 * μ p.2))
    (g := fun p ↦ μ p.1 * d p.1 ^ 2 * (μ p.2 * d p.2 ^ 2))
    (fun p _ ↦ div_nonneg (sq_nonneg _) (mul_pos (hμ _) (hμ _)).le)
    (fun p _ ↦ mul_nonneg (mul_nonneg (hμ _).le (sq_nonneg _))
      (mul_nonneg (hμ _).le (sq_nonneg _)))
    (fun p _ ↦ le_of_eq (by
      have h1 := (hμ p.1).ne'
      have h2 := (hμ p.2).ne'
      field))
  simp only [← univ_product_univ, sum_product] at hcs
  have hgg : ∑ i, ∑ j, μ i * d i ^ 2 * (μ j * d j ^ 2) = (∑ j, μ j * d j ^ 2) ^ 2 := by
    rw [sq, sum_mul_sum]
  rw [hgg] at hcs
  -- the form of `G - Λ`
  have hform : d ⬝ᵥ G *ᵥ d - ∑ j, μ j * d j ^ 2 =
      ∑ i, ∑ j, (G i j - if i = j then μ i else 0) * d i * d j := by
    rw [← sum_sum_mul_mul_eq_dotProduct_mulVec G d, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have hi : ∑ j, (if i = j then μ i else 0) * d i * d j = μ i * d i ^ 2 := by
      rw [sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
      simp only [↓reduceIte]
      ring
    rw [← hi, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  have ha : 0 ≤ ∑ j, μ j * d j ^ 2 :=
    sum_nonneg fun j _ ↦ mul_nonneg (hμ j).le (sq_nonneg _)
  rw [hform]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg he ha)
  rw [mul_pow]
  exact hcs.trans (mul_le_mul_of_nonneg_right hF (sq_nonneg _))

/-- **`ε₃` from a Frobenius sum.** For a symmetric `G` with a nonnegative form and positive
`μ`, the Frobenius sum `∑ᵢⱼ (G i j - δᵢⱼ μᵢ)² / (μᵢ μⱼ) ≤ ε₃²` gives
`dᵀ G d - ∑ⱼ ((d G)ⱼ)² / μⱼ ≤ ε₃ dᵀ G d` for every `d`, the hypothesis of
`PDE.Analysis.Operator.sub_sum_sq_div_le_of_matrix`. -/
theorem sub_sum_sq_div_le_of_frobenius [DecidableEq κ] {G : _root_.Matrix κ κ ℝ}
    (hG : G.IsSymm) (hG0 : ∀ d : κ → ℝ, 0 ≤ d ⬝ᵥ G *ᵥ d) {μ : κ → ℝ} (hμ : ∀ j, 0 < μ j)
    {ε₃ : ℝ} (hε₃ : 0 ≤ ε₃)
    (hF : ∑ i, ∑ j, (G i j - if i = j then μ i else 0) ^ 2 / (μ i * μ j) ≤ ε₃ ^ 2)
    (d : κ → ℝ) :
    d ⬝ᵥ G *ᵥ d - ∑ j, (d ᵥ* G) j ^ 2 / μ j ≤ ε₃ * (d ⬝ᵥ G *ᵥ d) :=
  (abs_le.mp (abs_sub_sum_sq_div_le_of_relative hG hG0 hμ hε₃
    (abs_sub_sum_mul_sq_le_of_frobenius hμ hε₃ hF) d)).2

/-! ### The residual angle -/

/-- **A Gram matrix near the identity.** If `∑ᵢⱼ (G i j - δᵢⱼ)² ≤ γ²`, then
`(1 - γ) |b|² ≤ bᵀ G b` for every `b`. With `γ = ‖1 - G_E‖_F` this is the lower bound of the
energy Gram matrix in the proof of Lemma 2 of Hou, Wang and Yang. -/
theorem sum_sq_le_quadForm_of_frobenius_sub_one [DecidableEq κ] {G : κ → κ → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hF : ∑ i, ∑ j, (G i j - if i = j then 1 else 0) ^ 2 ≤ γ ^ 2) (b : κ → ℝ) :
    (1 - γ) * ∑ j, b j ^ 2 ≤ ∑ i, ∑ j, G i j * b i * b j := by
  have h : |∑ i, ∑ j, (G i j - if i = j then 1 else 0) * b i * b j| ≤ γ * ∑ i, b i ^ 2 :=
    abs_quadForm_le_of_frobenius (R := fun i j ↦ G i j - if i = j then 1 else 0) hγ hF b
  have hform : ∑ i, ∑ j, (G i j - if i = j then 1 else 0) * b i * b j =
      ∑ i, ∑ j, G i j * b i * b j - ∑ i, b i ^ 2 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have hi : ∑ j, (if i = j then (1 : ℝ) else 0) * b i * b j = b i ^ 2 := by
      rw [sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
      simp only [↓reduceIte]
      ring
    rw [← hi, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hform] at h
  have h1 := (abs_le.mp h).1
  linarith

/-- **`ε₄` from a Frobenius sum.** Let `e k > 0` be a diagonal energy matrix, `P` the matrix
of the residuals and `C` the coefficient columns of the modes. If
`∑ₖⱼ (P k j / μⱼ)² / eₖ ≤ ρ²` and `(1 - γ) |b|² ≤ ∑ₖ eₖ ((C b)ₖ)²` with `γ < 1`, then
`∑ₖ ((P Λ⁻¹ b)ₖ)² / eₖ ≤ ρ² / (1 - γ) ∑ₖ eₖ ((C b)ₖ)²` for every `b`. The left side is the
energy of the residual combination `∑ⱼ (bⱼ / μⱼ) rⱼ` and the right side `ε₄²` times the energy
of `∑ⱼ bⱼ ψ̄ⱼ`, with `ε₄ = ρ / √(1 - γ)`: the constant of Lemma 2 of Hou, Wang and Yang, with
`ρ = ‖B^{-1/2} (A V Λ⁻¹ - B V)‖_F` and `γ = ‖1 - G_E‖_F` as the authors' code computes them. -/
theorem residual_form_le_of_frobenius {ι : Type*} [Fintype ι] {P C : ι → κ → ℝ} {e : ι → ℝ}
    (he : ∀ k, 0 < e k) {μ : κ → ℝ} {ρ γ : ℝ} (hγ : γ < 1)
    (hρ : ∑ k, ∑ j, (P k j / μ j) ^ 2 / e k ≤ ρ ^ 2)
    (hgram : ∀ b : κ → ℝ, (1 - γ) * ∑ j, b j ^ 2 ≤ ∑ k, e k * (∑ j, C k j * b j) ^ 2)
    (b : κ → ℝ) :
    ∑ k, (∑ j, P k j * (b j / μ j)) ^ 2 / e k ≤
      ρ ^ 2 / (1 - γ) * ∑ k, e k * (∑ j, C k j * b j) ^ 2 := by
  have hB : 0 ≤ ∑ j, b j ^ 2 := sum_nonneg fun j _ ↦ sq_nonneg _
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ
  -- the Cauchy-Schwarz inequality in each row
  have hrow : ∀ k, (∑ j, P k j * (b j / μ j)) ^ 2 / e k ≤
      (∑ j, (P k j / μ j) ^ 2 / e k) * ∑ j, b j ^ 2 := by
    intro k
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun j ↦ P k j / μ j) b
    have hre : ∑ j, P k j * (b j / μ j) = ∑ j, P k j / μ j * b j :=
      sum_congr rfl fun j _ ↦ by ring
    rw [hre, ← sum_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcs (he k).le
  calc ∑ k, (∑ j, P k j * (b j / μ j)) ^ 2 / e k
      ≤ ∑ k, (∑ j, (P k j / μ j) ^ 2 / e k) * ∑ j, b j ^ 2 := sum_le_sum fun k _ ↦ hrow k
    _ = (∑ k, ∑ j, (P k j / μ j) ^ 2 / e k) * ∑ j, b j ^ 2 := (sum_mul _ _ _).symm
    _ ≤ ρ ^ 2 * ∑ j, b j ^ 2 := mul_le_mul_of_nonneg_right hρ hB
    _ ≤ ρ ^ 2 / (1 - γ) * ∑ k, e k * (∑ j, C k j * b j) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        have h := mul_le_mul_of_nonneg_left (hgram b) (sq_nonneg ρ)
        linarith

end PDE.Analysis.Matrix
