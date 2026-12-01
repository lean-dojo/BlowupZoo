/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Operator.FiniteRankDeterminant
public import PDE.Analysis.Variational.QuadraticBudget

/-!
# Theorem 3 of Hou, Wang and Yang: exact solutions in the abstract case

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 3.2, pp. 24-27:
Assumptions 2 to 5, Theorem 3 with (3.16) to (3.18), and its proof with (3.19) to (3.25). The
theorem reads:

> If Assumptions 2 and 5 hold, Assumption 3 holds for sufficiently large `n` and a sufficiently
> small `ε₁`, ensuring `K₁ - K₀ K₂ δ₁(n) - K₀ γ₁(n) ε₁ > 0` (3.16), and Assumption 4 holds with a
> sufficiently small `ε₂` such that the determinant
> `M₄ := (K₁ - K₀ K₂ δ₁ - K₀ γ₁ ε₁)² - 4 ε₂ K₀ K₃ (1 + γ₁ γ₂)² ⩾ 0` (3.17), then the equation
> (3.13) has a solution `w₁` with
> `‖w₁‖_{H₁} ⩽ R_w := (K₁ - K₀ K₂ δ₁ - K₀ γ₁ ε₁ - √M₄) / (2 K₃ (1 + γ₁ γ₂)²)` (3.18).
> Consequently, there exists a solution `w̃` to equation (3.1) such that
> `‖w̄ - w̃‖_{H₁} ⩽ (1 + γ₁ γ₂) R_w`.

## Motivation

Given an approximate solution `w̄` of a nonlinear equation with a small residual `E`, when is
there an exact solution nearby, and how near? The correction `w = w̃ - w̄` solves
`L w + N(w) + E = 0` (3.2). The linear operator `L = L₁ + L₂` is coercive only up to a compact
part `L₂`, and inverting it on the whole space is not something a computer can check.

## The idea

The compact part is replaced by a finite-rank operator. One picks `n` functionals `sⱼ` and
vectors `ψⱼ` so that `Iₙ f = ∑ⱼ sⱼ(f) ψⱼ` approximates the identity, and solves the `n` linear
problems `L φⱼ = -L₂ ψⱼ + rⱼ` numerically, with residuals `rⱼ` (3.11). With `G w₁ = ∑ⱼ sⱼ(w₁) φⱼ`
the unknown splits as `w = w₁ + G w₁`, and `w₁` solves `(L₁ + L_res) w₁ = -E - N(w₁ + G w₁)`,
where `L_res = L₂(I - Iₙ) + ∑ⱼ sⱼ rⱼ` is small (3.12), (3.13). So `L₁ + L_res` is still coercive
(3.20), and the Lax–Milgram theorem defines the map `w₁ ↦ w₁*` of (3.21). The bound (3.24) on
the nonlinear term gives `κ ‖w₁*‖ ≤ ε₂ K₀ + K₃ (1 + γ₁ γ₂)² ‖w₁‖²` with `κ` the constant of
(3.16). The ball of radius `R_w`, the smaller root of the quadratic, is therefore kept. The map
is continuous for the weaker norm of `B` (3.25), the ball is compact there, and Schauder's
theorem gives a fixed point.

## Main results

* `AprioriBounds`, `FiniteRankApproximation`, `ResidualEstimate`, `NonlinearEstimate`: the four
  assumptions, one field for each printed clause.
* `Lres_apply`, `norm_Lres_le`, `coercivity_mul_norm_sq_le`, `abs_inner_residual_le`,
  `norm_solutionMap_le`, `abs_nonlinear_le`, `exists_abs_nonlinear_sub_le` (**all** data with the
  assumptions): the numbered steps of the proof.
* `exists_splitSystem_norm_le` (**all** data with the assumptions): Theorem 3, the solution `w₁` of
  (3.13) with `‖w₁‖ ≤ R_w`.
* `exists_errorEquation_norm_le` (**all**): its last sentence, a solution `w = w₁ + G w₁` of (3.2)
  with `‖w‖ ≤ (1 + γ₁ γ₂) R_w`.

## Readings

* `H₁ ⊂ B ⊂ H₀` are a real Hilbert space (not printed: the paper says "endowed with stronger
  norms"; the Lax–Milgram step needs it), a normed space and a real inner product space, with
  bounded linear maps `ι : H₁ → B` and `j : B → H₀` for the inclusions; `ι` is injective and
  compact. The second half of (3.7), `‖f‖_{H₀} ≲ ‖f‖_B`, is the boundedness of `j`. The words
  "dense subsets" and the injectivity of `j` are not used by the proof and are not asked.
* The operators `L₁` and `N` act on `H₁` and enter only through the pairings `⟨L₁ f, g⟩_{H₀}`
  and `⟨N(u), w⟩_{H₀}` with `g, w ∈ H₁`. So `L₁` is a bounded bilinear form on `H₁`, which is
  (3.9), and `N` is a map from `H₁` to its dual. All equations are tested with `g ∈ H₁`.
* `|S(f)|` is the Euclidean length, and `‖R‖_{H₀}`, `‖Φ‖_{H₁}` are `(∑ⱼ ‖rⱼ‖²)^{1/2}`,
  `(∑ⱼ ‖φⱼ‖²)^{1/2}`: the proof uses them through the Cauchy–Schwarz inequality.
* `|S(f)| ≲ ‖f‖_{H₀}` in (3.15) is the boundedness of `S` on `H₀`.
* `K₃ > 0` and `γ₁ ≥ 0` are asked. The radius (3.18) divides by `K₃`, and for `γ₁ < 0` the
  last bound of the theorem fails on the zero space.
* Remarks 4 and 5 (pp. 25-26) comment on the assumptions and have no statement of their own.

## Relations

`exists_splitSystem_norm_le` is `PDE.Analysis.Variational.exists_solution_of_quadratic_bound` with
the key estimates `coercivity_mul_norm_sq_le`, `abs_inner_residual_le`, `abs_nonlinear_le` and
`exists_abs_nonlinear_sub_le` as inputs, and
`Constants.Rw_eq_quadraticRadius` identifies `R_w`. That theorem is Remark 7 (p. 28) in Lean:
Section 4 verifies the key estimates directly, in place of Assumptions 3 and 5. It rests on
`PDE.Analysis.Variational.exists_solution_of_compact_embedding`, which uses
`PDE.Analysis.Variational.solveCLM` (Lax–Milgram) and
`PDE.FixedPoint.exists_isFixedPt_of_compact_embedding` (Schauder). `exists_errorEquation_norm_le`
uses `SplitSystem.errorEquation`.

## What stays open

The toy model of Section 3.1 as an instance. Two scalar instances of the four assumptions are in
`Exact.Framework.ScalarInstances` (`Scalar.exists_root`, `RankOne.exists_root`).
-/

@[expose] public noncomputable section

open PDE.Analysis.Operator PDE.Analysis.Variational
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.Framework

set_option linter.missingDocs true

/-- The constants of Section 3.2: `K₀` of (3.7), `K₁` of (3.8), `K₂` of (3.10), `K₃` of
Assumption 5, `δ₁` of (3.14), `ε₁` and `γ₁`, `γ₂` of Assumption 3, and `ε₂` of Assumption 4. -/
structure Constants where
  /-- The embedding constant of (3.7). -/
  K₀ : ℝ
  /-- The coercivity constant of (3.8). -/
  K₁ : ℝ
  /-- The bound of `L₂` in (3.10). -/
  K₂ : ℝ
  /-- The constant of the nonlinear estimate in Assumption 5. -/
  K₃ : ℝ
  /-- The interpolation error of (3.14). -/
  δ₁ : ℝ
  /-- The bound of the residuals `R` in Assumption 3. -/
  ε₁ : ℝ
  /-- The bound of the residual `E` in Assumption 4. -/
  ε₂ : ℝ
  /-- The bound of the coefficients `S` in (3.15). -/
  γ₁ : ℝ
  /-- The bound of the solutions `Φ` in (3.15). -/
  γ₂ : ℝ

namespace Constants

/-- The left side of (3.16), `K₁ - K₀ K₂ δ₁ - K₀ γ₁ ε₁`: the coercivity constant of `L₁ + L_res`
in (3.20). -/
def coercivity (c : Constants) : ℝ :=
  c.K₁ - c.K₀ * c.K₂ * c.δ₁ - c.K₀ * c.γ₁ * c.ε₁

/-- (3.17): `M₄ := (K₁ - K₀ K₂ δ₁ - K₀ γ₁ ε₁)² - 4 ε₂ K₀ K₃ (1 + γ₁ γ₂)²`. -/
def M₄ (c : Constants) : ℝ :=
  c.coercivity ^ 2 - 4 * c.ε₂ * c.K₀ * c.K₃ * (1 + c.γ₁ * c.γ₂) ^ 2

/-- (3.18): `R_w := (K₁ - K₀ K₂ δ₁ - K₀ γ₁ ε₁ - √M₄) / (2 K₃ (1 + γ₁ γ₂)²)`. -/
def Rw (c : Constants) : ℝ :=
  (c.coercivity - √c.M₄) / (2 * c.K₃ * (1 + c.γ₁ * c.γ₂) ^ 2)

/-- `R_w` is the smaller root of `K₃ (1 + γ₁ γ₂)² r² - κ r + ε₂ K₀`, with `κ` the left side of
(3.16). This is how the proof on p. 27 "solves the inequality as in (3.18)". -/
theorem Rw_eq_quadraticRadius (c : Constants) :
    c.Rw = quadraticRadius c.coercivity (c.K₃ * (1 + c.γ₁ * c.γ₂) ^ 2) (c.ε₂ * c.K₀) := by
  have h1 : c.coercivity ^ 2 - 4 * (c.ε₂ * c.K₀) * (c.K₃ * (1 + c.γ₁ * c.γ₂) ^ 2) = c.M₄ := by
    simp only [M₄]
    ring
  have h2 : 2 * (c.K₃ * (1 + c.γ₁ * c.γ₂) ^ 2) = 2 * c.K₃ * (1 + c.γ₁ * c.γ₂) ^ 2 := by ring
  rw [quadraticRadius, h1, h2, Rw]

end Constants

variable {H₀ H₁ B : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}

/-! ### The operators of Section 3.2.1 -/

/-- The pairing `(f, g) ↦ ⟨T f, g⟩_{H₀}` of an operator `T` on `H₀`, as a bounded bilinear form
on `H₁`. -/
def pairing (ι : H₁ →L[ℝ] B) (j : B →L[ℝ] H₀) (T : H₀ →L[ℝ] H₀) : H₁ →L[ℝ] StrongDual ℝ H₁ :=
  (innerSL ℝ).bilinearComp (T.comp (j.comp ι)) (j.comp ι)

/-- The pairing of `T` is `⟨T f, g⟩_{H₀}`. -/
@[simp]
theorem pairing_apply (ι : H₁ →L[ℝ] B) (j : B →L[ℝ] H₀) (T : H₀ →L[ℝ] H₀) (f g : H₁) :
    pairing ι j T f g = ⟪T (j (ι f)), j (ι g)⟫ :=
  rfl

/-- The interpolation operator `Iₙ f = ∑ⱼ sⱼ(f) ψⱼ` of Section 3.2.1 (p. 24). -/
def interpolation (S : H₀ →L[ℝ] EuclideanSpace ℝ (Fin n)) (Ψ : Fin n → H₀) : H₀ →L[ℝ] H₀ :=
  (reconstruction Ψ).comp S

/-- The finite-rank approximation `L_ap w₁ = ∑ⱼ sⱼ(w₁) (L₂ ψⱼ - rⱼ)` of `L₂` (p. 24). -/
def Lap (L₂ : H₀ →L[ℝ] H₀) (S : H₀ →L[ℝ] EuclideanSpace ℝ (Fin n)) (Ψ r : Fin n → H₀) :
    H₀ →L[ℝ] H₀ :=
  (reconstruction fun i ↦ L₂ (Ψ i) - r i).comp S

/-- `L_ap w = ∑ⱼ sⱼ(w) (L₂ ψⱼ - rⱼ)`. -/
theorem Lap_apply (L₂ : H₀ →L[ℝ] H₀) (S : H₀ →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Ψ r : Fin n → H₀) (w : H₀) : Lap L₂ S Ψ r w = ∑ i, S w i • (L₂ (Ψ i) - r i) :=
  reconstruction_apply _ _

/-- The residual `L_res := L₂ - L_ap` of the approximation, the left side of (3.12). -/
def Lres (L₂ : H₀ →L[ℝ] H₀) (S : H₀ →L[ℝ] EuclideanSpace ℝ (Fin n)) (Ψ r : Fin n → H₀) :
    H₀ →L[ℝ] H₀ :=
  L₂ - Lap L₂ S Ψ r

/-- **(3.12)**: `L_res w = L₂ (I - Iₙ) w + ∑ⱼ sⱼ(w) rⱼ`. -/
theorem Lres_apply (L₂ : H₀ →L[ℝ] H₀) (S : H₀ →L[ℝ] EuclideanSpace ℝ (Fin n)) (Ψ r : Fin n → H₀)
    (w : H₀) :
    Lres L₂ S Ψ r w = L₂ (w - interpolation S Ψ w) + reconstruction r (S w) := by
  simp only [Lres, Lap, interpolation, sub_apply,
    ContinuousLinearMap.comp_apply, reconstruction_apply, map_sub, map_sum, map_smul, smul_sub,
    Finset.sum_sub_distrib]
  abel

/-- The solution map `G w₁ = ∑ⱼ sⱼ(w₁) φⱼ` (p. 25), which gives `w₂ = G w₁`. -/
def solutionMap (ι : H₁ →L[ℝ] B) (j : B →L[ℝ] H₀) (S : H₀ →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Φ : Fin n → H₁) : H₁ →L[ℝ] H₁ :=
  (reconstruction Φ).comp (S.comp (j.comp ι))

/-- `G f = ∑ⱼ sⱼ(f) φⱼ`. -/
theorem solutionMap_apply (ι : H₁ →L[ℝ] B) (j : B →L[ℝ] H₀)
    (S : H₀ →L[ℝ] EuclideanSpace ℝ (Fin n)) (Φ : Fin n → H₁) (f : H₁) :
    solutionMap ι j S Φ f = ∑ i, S (j (ι f)) i • Φ i :=
  reconstruction_apply _ _

/-! ### The assumptions -/

/-- **Assumption 2 (a priori bounds)** (p. 24): `H₁ ⊂ B ⊂ H₀` with a compact embedding
`H₁ → B`, the bound (3.7) with `K₀ > 0`, and `L = L₁ + L₂` with `L₁` coercive with constant
`K₁ > 0` (3.8) and bounded (3.9), and `L₂` bounded on `H₀` by `K₂ > 0` (3.10).

`L₁` is a bounded bilinear form on `H₁`, so (3.9) is in its type, and the second half of (3.7)
is the boundedness of `j`. -/
structure AprioriBounds (ι : H₁ →L[ℝ] B) (j : B →L[ℝ] H₀) (L₁ : H₁ →L[ℝ] StrongDual ℝ H₁)
    (L₂ : H₀ →L[ℝ] H₀) (c : Constants) : Prop where
  /-- "`H₁ ⊂ B`": the embedding is injective. -/
  injective : Function.Injective ι
  /-- "the identity embedding `H₁ → B` is compact". -/
  compact : IsCompactOperator ι
  /-- "there exists a constant `K₀ > 0`". -/
  K₀_pos : 0 < c.K₀
  /-- (3.7): `‖f‖_{H₀} ⩽ K₀ ‖f‖_{H₁}` for `f ∈ H₁`. -/
  norm_embedding_le : ∀ f : H₁, ‖j (ι f)‖ ≤ c.K₀ * ‖f‖
  /-- "for a constant `K₁ > 0`". -/
  K₁_pos : 0 < c.K₁
  /-- (3.8): `⟨L₁ f, f⟩_{H₀} ⩾ K₁ ‖f‖²_{H₁}` for `f ∈ H₁`. -/
  K₁_mul_norm_sq_le : ∀ f : H₁, c.K₁ * ‖f‖ ^ 2 ≤ L₁ f f
  /-- "for a constant `K₂ > 0`". -/
  K₂_pos : 0 < c.K₂
  /-- (3.10): `‖L₂ f‖_{H₀} ⩽ K₂ ‖f‖_{H₀}` for `f ∈ H₀`. -/
  norm_L₂_le : ∀ f : H₀, ‖L₂ f‖ ≤ c.K₂ * ‖f‖

/-- **Assumption 3 (finite-rank approximation)** (p. 25): the interpolation error (3.14), the
approximate solutions `φᵢ` of (3.11) with residuals `rᵢ` of total size at most `ε₁`, and the
bounds (3.15) on the coefficients `S` and on `Φ`.

The first bound of (3.15), `|S(f)| ≲ ‖f‖_{H₀}`, is the boundedness of `S` on `H₀`. -/
structure FiniteRankApproximation (ι : H₁ →L[ℝ] B) (j : B →L[ℝ] H₀) (L₁ : H₁ →L[ℝ] StrongDual ℝ H₁)
    (L₂ : H₀ →L[ℝ] H₀) (S : H₀ →L[ℝ] EuclideanSpace ℝ (Fin n)) (Ψ : Fin n → H₀)
    (Φ : Fin n → H₁) (r : Fin n → H₀) (c : Constants) : Prop where
  /-- (3.14): `‖Iₙ f - f‖_{H₀} ⩽ δ₁ ‖f‖_{H₁}` for `f ∈ H₁`. -/
  norm_interpolation_sub_le : ∀ f : H₁, ‖interpolation S Ψ (j (ι f)) - j (ι f)‖ ≤ c.δ₁ * ‖f‖
  /-- (3.11): `L φᵢ = -L₂ ψᵢ + rᵢ`, tested with `g ∈ H₁`, where `L = L₁ + L₂`. -/
  inverseField_eq : ∀ (i : Fin n) (g : H₁),
    L₁ (Φ i) g + ⟪L₂ (j (ι (Φ i))), j (ι g)⟫ = ⟪-L₂ (Ψ i) + r i, j (ι g)⟫
  /-- "`‖R‖_{H₀} ⩽ ε₁`". -/
  norm_R_le : √(∑ i, ‖r i‖ ^ 2) ≤ c.ε₁
  /-- `γ₁` is a bound, so it is not negative. -/
  γ₁_nonneg : 0 ≤ c.γ₁
  /-- (3.15): `|S(f)| ⩽ γ₁ ‖f‖_{H₁}` for `f ∈ H₁`. -/
  norm_coefficients_le : ∀ f : H₁, ‖S (j (ι f))‖ ≤ c.γ₁ * ‖f‖
  /-- (3.15): `‖Φ‖_{H₁} ⩽ γ₂`. -/
  eq_3_15_Φ : √(∑ i, ‖Φ i‖ ^ 2) ≤ c.γ₂

/-- **Assumption 4 (residual estimate)** (p. 25): `‖E‖_{H₀} ⩽ ε₂`. -/
def ResidualEstimate (E : H₀) (c : Constants) : Prop :=
  ‖E‖ ≤ c.ε₂

/-- **Assumption 5 (nonlinear estimate)** (p. 25): the bounded estimate
`|⟨N(u), w⟩_{H₀}| ⩽ K₃ ‖u‖²_{H₁} ‖w‖_{H₁}` and the continuous estimate
`|⟨N(u₁) - N(u₂), w⟩_{H₀}| ≲ (‖u₁‖_{H₁} + ‖u₂‖_{H₁}) ‖u₁ - u₂‖_B ‖w‖_B`. The paper writes the
test vector of the second one as a difference `w₁ - w₂`. -/
structure NonlinearEstimate (ι : H₁ →L[ℝ] B) (N : H₁ → StrongDual ℝ H₁) (c : Constants) : Prop where
  /-- `K₃` is positive: (3.18) divides by it. -/
  K₃_pos : 0 < c.K₃
  /-- "the bounded estimate". -/
  bounded : ∀ u w : H₁, |N u w| ≤ c.K₃ * ‖u‖ ^ 2 * ‖w‖
  /-- "the continuous estimate". -/
  continuous : ∃ C, ∀ u₁ u₂ w : H₁,
    |N u₁ w - N u₂ w| ≤ C * (‖u₁‖ + ‖u₂‖) * ‖ι (u₁ - u₂)‖ * ‖ι w‖

/-! ### The equations -/

/-- **Equation (3.2)**, `L w + N(w) + E = 0` with `L = L₁ + L₂`, tested with every `g ∈ H₁`.
A solution `w` gives the solution `w̃ = w̄ + w` of (3.1). -/
def ErrorEquation (ι : H₁ →L[ℝ] B) (j : B →L[ℝ] H₀) (L₁ : H₁ →L[ℝ] StrongDual ℝ H₁)
    (L₂ : H₀ →L[ℝ] H₀) (N : H₁ → StrongDual ℝ H₁) (E : H₀) (w : H₁) : Prop :=
  ∀ g : H₁, L₁ w g + ⟪L₂ (j (ι w)), j (ι g)⟫ + N w g + ⟪E, j (ι g)⟫ = 0

/-- **The system (3.13)** for `w₁`, with `w₂ = G w₁`:
`L₁ w₁ + L_res w₁ = -E - N(w₁ + w₂)` and `L w₂ = -L_ap w₁`, both tested with every `g ∈ H₁`. -/
structure SplitSystem (ι : H₁ →L[ℝ] B) (j : B →L[ℝ] H₀) (L₁ : H₁ →L[ℝ] StrongDual ℝ H₁)
    (L₂ : H₀ →L[ℝ] H₀) (N : H₁ → StrongDual ℝ H₁) (S : H₀ →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Ψ : Fin n → H₀) (Φ : Fin n → H₁) (r : Fin n → H₀) (E : H₀) (w₁ : H₁) : Prop where
  /-- "`L₁ w₁ + L_res w₁ = -E - N(w₁ + w₂)`". -/
  fst : ∀ g : H₁, L₁ w₁ g + ⟪Lres L₂ S Ψ r (j (ι w₁)), j (ι g)⟫ =
    -⟪E, j (ι g)⟫ - N (w₁ + solutionMap ι j S Φ w₁) g
  /-- "`L w₂ = -L_ap w₁`", with `w₂ = G w₁`. -/
  snd : ∀ g : H₁, L₁ (solutionMap ι j S Φ w₁) g +
    ⟪L₂ (j (ι (solutionMap ι j S Φ w₁))), j (ι g)⟫ = -⟪Lap L₂ S Ψ r (j (ι w₁)), j (ι g)⟫

variable {ι : H₁ →L[ℝ] B} {j : B →L[ℝ] H₀} {L₁ : H₁ →L[ℝ] StrongDual ℝ H₁}
  {L₂ : H₀ →L[ℝ] H₀} {N : H₁ → StrongDual ℝ H₁} {S : H₀ →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {Ψ : Fin n → H₀} {Φ : Fin n → H₁} {r : Fin n → H₀} {E : H₀} {c : Constants}

/-- "Summing up the two equations" (p. 22, p. 25): a solution `w₁` of the system (3.13) gives the
solution `w = w₁ + G w₁` of (3.2). -/
theorem SplitSystem.errorEquation {w₁ : H₁} (h : SplitSystem ι j L₁ L₂ N S Ψ Φ r E w₁) :
    ErrorEquation ι j L₁ L₂ N E (w₁ + solutionMap ι j S Φ w₁) := fun g ↦ by
  have h1 := h.fst g
  have h2 := h.snd g
  simp only [Lres, sub_apply, inner_sub_left] at h1
  simp only [map_add, add_apply, inner_add_left]
  linarith

/-- The second equation of (3.13) holds for every `w₁`: `w₂ = G w₁` solves `L w₂ = -L_ap w₁`,
by (3.11) and linearity. "Then `w₂` […] solves the equation precisely" (p. 23). -/
theorem splitSystem_snd (h3 : FiniteRankApproximation ι j L₁ L₂ S Ψ Φ r c) (f g : H₁) :
    L₁ (solutionMap ι j S Φ f) g + ⟪L₂ (j (ι (solutionMap ι j S Φ f))), j (ι g)⟫ =
      -⟪Lap L₂ S Ψ r (j (ι f)), j (ι g)⟫ := by
  simp only [solutionMap_apply, Lap_apply, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, sum_inner, real_inner_smul_left]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := h3.inverseField_eq i g
  rw [inner_add_left, inner_neg_left] at h
  rw [inner_sub_left, ← mul_add, h]
  ring

/-! ### The key estimates of the proof -/

/-- **(3.23)**: `‖G w₁‖_{H₁} ⩽ γ₁ γ₂ ‖w₁‖_{H₁}`, by the Cauchy–Schwarz inequality and (3.15). -/
theorem norm_solutionMap_le (h3 : FiniteRankApproximation ι j L₁ L₂ S Ψ Φ r c) (f : H₁) :
    ‖solutionMap ι j S Φ f‖ ≤ c.γ₁ * c.γ₂ * ‖f‖ :=
  calc ‖solutionMap ι j S Φ f‖ ≤ ‖S (j (ι f))‖ * √(∑ i, ‖Φ i‖ ^ 2) :=
        norm_reconstruction_le _ _
    _ ≤ c.γ₁ * ‖f‖ * c.γ₂ := mul_le_mul (h3.norm_coefficients_le f) h3.eq_3_15_Φ
        (Real.sqrt_nonneg _)
        (mul_nonneg h3.γ₁_nonneg (norm_nonneg _))
    _ = c.γ₁ * c.γ₂ * ‖f‖ := by ring

/-- The reconstruction `w₁ ↦ w₁ + G w₁` is bounded by `1 + γ₁ γ₂`, from (3.23). -/
theorem norm_add_solutionMap_le (h3 : FiniteRankApproximation ι j L₁ L₂ S Ψ Φ r c) (f : H₁) :
    ‖f + solutionMap ι j S Φ f‖ ≤ (1 + c.γ₁ * c.γ₂) * ‖f‖ :=
  (norm_add_le _ _).trans (by linarith [norm_solutionMap_le h3 f])

/-- **(3.19)**: `‖L_res f‖_{H₀} ⩽ (K₂ δ₁ + γ₁ ε₁) ‖f‖_{H₁}`, from (3.12): the first term by
(3.10) and (3.14), the second by the Cauchy–Schwarz inequality and Assumption 3. -/
theorem norm_Lres_le (h2 : AprioriBounds ι j L₁ L₂ c)
    (h3 : FiniteRankApproximation ι j L₁ L₂ S Ψ Φ r c)
    (f : H₁) : ‖Lres L₂ S Ψ r (j (ι f))‖ ≤ (c.K₂ * c.δ₁ + c.γ₁ * c.ε₁) * ‖f‖ := by
  rw [Lres_apply]
  have h1 : ‖L₂ (j (ι f) - interpolation S Ψ (j (ι f)))‖ ≤ c.K₂ * (c.δ₁ * ‖f‖) :=
    (h2.norm_L₂_le _).trans
      (mul_le_mul_of_nonneg_left
          ((norm_sub_rev _ _).trans_le (h3.norm_interpolation_sub_le f)) h2.K₂_pos.le)
  have h2' : ‖reconstruction r (S (j (ι f)))‖ ≤ c.γ₁ * ‖f‖ * c.ε₁ :=
    (norm_reconstruction_le _ _).trans (mul_le_mul (h3.norm_coefficients_le f) h3.norm_R_le
      (Real.sqrt_nonneg _) (mul_nonneg h3.γ₁_nonneg (norm_nonneg _)))
  calc ‖L₂ (j (ι f) - interpolation S Ψ (j (ι f))) + reconstruction r (S (j (ι f)))‖
      ≤ c.K₂ * (c.δ₁ * ‖f‖) + c.γ₁ * ‖f‖ * c.ε₁ := (norm_add_le _ _).trans (add_le_add h1 h2')
    _ = (c.K₂ * c.δ₁ + c.γ₁ * c.ε₁) * ‖f‖ := by ring

/-- **(3.20)**: `⟨(L₁ + L_res) f, f⟩_{H₀} ⩾ (K₁ - K₀ K₂ δ₁ - K₀ γ₁ ε₁) ‖f‖²_{H₁}`, from the
coercivity (3.8), the bound (3.19) and the embedding (3.7). -/
theorem coercivity_mul_norm_sq_le (h2 : AprioriBounds ι j L₁ L₂ c)
    (h3 : FiniteRankApproximation ι j L₁ L₂ S Ψ Φ r c) (f : H₁) :
    c.coercivity * ‖f‖ ^ 2 ≤ (L₁ + pairing ι j (Lres L₂ S Ψ r)) f f := by
  have hres : |⟪Lres L₂ S Ψ r (j (ι f)), j (ι f)⟫| ≤
      (c.K₂ * c.δ₁ + c.γ₁ * c.ε₁) * ‖f‖ * (c.K₀ * ‖f‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_Lres_le h2 h3 f) (h2.norm_embedding_le f)
      (norm_nonneg _) ((norm_nonneg _).trans (norm_Lres_le h2 h3 f)))
  rw [add_apply, add_apply, pairing_apply]
  calc c.coercivity * ‖f‖ ^ 2
      = c.K₁ * ‖f‖ ^ 2 - (c.K₂ * c.δ₁ + c.γ₁ * c.ε₁) * ‖f‖ * (c.K₀ * ‖f‖) := by
        simp only [Constants.coercivity]
        ring
    _ ≤ L₁ f f + ⟪Lres L₂ S Ψ r (j (ι f)), j (ι f)⟫ := by
        linarith [h2.K₁_mul_norm_sq_le f, neg_abs_le ⟪Lres L₂ S Ψ r (j (ι f)), j (ι f)⟫]

/-- **(3.22)**: `|⟨E, w⟩_{H₀}| ⩽ ε₂ ‖w‖_{H₀} ⩽ ε₂ K₀ ‖w‖_{H₁}`, from Assumption 4 and (3.7). -/
theorem abs_inner_residual_le (h2 : AprioriBounds ι j L₁ L₂ c) (h4 : ResidualEstimate E c)
    (w : H₁) :
    |⟪E, j (ι w)⟫| ≤ c.ε₂ * c.K₀ * ‖w‖ :=
  calc |⟪E, j (ι w)⟫| ≤ ‖E‖ * ‖j (ι w)‖ := abs_real_inner_le_norm _ _
    _ ≤ c.ε₂ * (c.K₀ * ‖w‖) :=
        mul_le_mul h4 (h2.norm_embedding_le w) (norm_nonneg _) ((norm_nonneg _).trans h4)
    _ = c.ε₂ * c.K₀ * ‖w‖ := by ring

/-- **(3.24)**: `|⟨N(w₁ + G w₁), w⟩_{H₀}| ⩽ K₃ (1 + γ₁ γ₂)² ‖w₁‖²_{H₁} ‖w‖_{H₁}`, from the
bounded estimate of Assumption 5 and (3.23). -/
theorem abs_nonlinear_le (h3 : FiniteRankApproximation ι j L₁ L₂ S Ψ Φ r c)
    (h5 : NonlinearEstimate ι N c) (w₁ w : H₁) :
    |N (w₁ + solutionMap ι j S Φ w₁) w| ≤ c.K₃ * (1 + c.γ₁ * c.γ₂) ^ 2 * ‖w₁‖ ^ 2 * ‖w‖ :=
  calc |N (w₁ + solutionMap ι j S Φ w₁) w|
      ≤ c.K₃ * ‖w₁ + solutionMap ι j S Φ w₁‖ ^ 2 * ‖w‖ := h5.bounded _ _
    _ ≤ c.K₃ * ((1 + c.γ₁ * c.γ₂) * ‖w₁‖) ^ 2 * ‖w‖ := by
        have hK := h5.K₃_pos.le
        gcongr
        exact norm_add_solutionMap_le h3 w₁
    _ = c.K₃ * (1 + c.γ₁ * c.γ₂) ^ 2 * ‖w₁‖ ^ 2 * ‖w‖ := by ring

/-- "The gain of regularity in `G` by (3.15)" (p. 27): `‖G f‖_{H₁} ≲ ‖f‖_{H₀} ≲ ‖f‖_B`, so the
reconstruction `f ↦ f + G f` is bounded for the norm of `B`. -/
theorem norm_ι_add_solutionMap_le (h3 : FiniteRankApproximation ι j L₁ L₂ S Ψ Φ r c) (f : H₁) :
    ‖ι (f + solutionMap ι j S Φ f)‖ ≤ (1 + ‖ι‖ * (‖S‖ * ‖j‖ * c.γ₂)) * ‖ι f‖ := by
  have hG : ‖solutionMap ι j S Φ f‖ ≤ ‖S‖ * ‖j‖ * ‖ι f‖ * c.γ₂ :=
    (norm_reconstruction_le _ _).trans (mul_le_mul
      ((S.le_opNorm _).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (j.le_opNorm _) (norm_nonneg _)))
      h3.eq_3_15_Φ (Real.sqrt_nonneg _) (by positivity))
  calc ‖ι (f + solutionMap ι j S Φ f)‖ ≤ ‖ι f‖ + ‖ι‖ * ‖solutionMap ι j S Φ f‖ := by
        rw [map_add]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (ι.le_opNorm _))
    _ ≤ ‖ι f‖ + ‖ι‖ * (‖S‖ * ‖j‖ * ‖ι f‖ * c.γ₂) := by gcongr
    _ = (1 + ‖ι‖ * (‖S‖ * ‖j‖ * c.γ₂)) * ‖ι f‖ := by ring

/-- **(3.25)**: the continuity estimate of the nonlinear term in the weaker norm,
`|⟨N(ŵ₁ + G ŵ₁) - N(w₁ + G w₁), w⟩_{H₀}| ≲ (‖w₁‖_{H₁} + ‖ŵ₁‖_{H₁}) ‖ŵ₁ - w₁‖_B ‖w‖_B`, from the
continuous estimate of Assumption 5, (3.23) and the gain of regularity in `G`. -/
theorem exists_abs_nonlinear_sub_le (h3 : FiniteRankApproximation ι j L₁ L₂ S Ψ Φ r c)
    (h5 : NonlinearEstimate ι N c) :
    ∃ C, ∀ u v w : H₁, |N (u + solutionMap ι j S Φ u) w - N (v + solutionMap ι j S Φ v) w| ≤
      C * (‖u‖ + ‖v‖) * ‖ι (u - v)‖ * ‖ι w‖ := by
  obtain ⟨C, hC⟩ := h5.continuous
  have hγ₁ := h3.γ₁_nonneg
  have hγ₂ : 0 ≤ c.γ₂ := (Real.sqrt_nonneg _).trans h3.eq_3_15_Φ
  refine ⟨max C 0 * (1 + c.γ₁ * c.γ₂) * (1 + ‖ι‖ * (‖S‖ * ‖j‖ * c.γ₂)), fun u v w ↦ ?_⟩
  have hsub : u + solutionMap ι j S Φ u - (v + solutionMap ι j S Φ v) =
      (u - v) + solutionMap ι j S Φ (u - v) := by
    rw [map_sub]
    abel
  calc |N (u + solutionMap ι j S Φ u) w - N (v + solutionMap ι j S Φ v) w|
      ≤ C * (‖u + solutionMap ι j S Φ u‖ + ‖v + solutionMap ι j S Φ v‖) *
          ‖ι (u + solutionMap ι j S Φ u - (v + solutionMap ι j S Φ v))‖ * ‖ι w‖ := hC _ _ _
    _ ≤ max C 0 * ((1 + c.γ₁ * c.γ₂) * ‖u‖ + (1 + c.γ₁ * c.γ₂) * ‖v‖) *
          ((1 + ‖ι‖ * (‖S‖ * ‖j‖ * c.γ₂)) * ‖ι (u - v)‖) * ‖ι w‖ := by
        rw [hsub]
        gcongr
        · exact le_max_left C 0
        · exact norm_add_solutionMap_le h3 u
        · exact norm_add_solutionMap_le h3 v
        · exact norm_ι_add_solutionMap_le h3 (u - v)
    _ = max C 0 * (1 + c.γ₁ * c.γ₂) * (1 + ‖ι‖ * (‖S‖ * ‖j‖ * c.γ₂)) * (‖u‖ + ‖v‖) *
          ‖ι (u - v)‖ * ‖ι w‖ := by ring

/-! ### The theorem -/

/-- **Theorem 3 of Hou, Wang and Yang** (p. 26): existence of exact solutions in the abstract
case. If Assumptions 2 and 5 hold, Assumption 3 holds with
`K₁ - K₀ K₂ δ₁ - K₀ γ₁ ε₁ > 0` (3.16), and Assumption 4 holds with `M₄ ⩾ 0` (3.17), then the
system (3.13) has a solution `w₁` with `‖w₁‖_{H₁} ⩽ R_w` (3.18).

This is what a computer-assisted proof needs: the hypotheses are inequalities between a few
numbers, and the conclusion is an exact solution at a known distance.

The proof is the paper's. The form `L₁ + L_res` is coercive (3.20), so the Lax–Milgram theorem
defines the map `w₁ ↦ w₁*` of (3.21). By (3.22) and (3.24) it keeps the ball of radius `R_w`,
the smaller root of the quadratic. By (3.25) it is continuous for the norm of `B`, in which the
ball is compact, and Schauder's theorem gives the fixed point. In Lean these steps are
`PDE.Analysis.Variational.exists_solution_of_quadratic_bound`. The second equation of (3.13)
holds for every `w₁` (`splitSystem_snd`). -/
theorem exists_splitSystem_norm_le [CompleteSpace H₁] (h2 : AprioriBounds ι j L₁ L₂ c)
    (h5 : NonlinearEstimate ι N c) (h3 : FiniteRankApproximation ι j L₁ L₂ S Ψ Φ r c)
    (h316 : 0 < c.coercivity) (h4 : ResidualEstimate E c) (h317 : 0 ≤ c.M₄) :
    ∃ w₁ : H₁, ‖w₁‖ ≤ c.Rw ∧ SplitSystem ι j L₁ L₂ N S Ψ Φ r E w₁ := by
  have hγ₁ := h3.γ₁_nonneg
  have hγ₂ : 0 ≤ c.γ₂ := (Real.sqrt_nonneg _).trans h3.eq_3_15_Φ
  have hK₃ := h5.K₃_pos
  obtain ⟨C, hC⟩ := exists_abs_nonlinear_sub_le h3 h5
  -- The load `-⟨E, ·⟩` has dual norm at most `ε₂ K₀`, by (3.22).
  have hell : ‖-((innerSL ℝ E).comp (j.comp ι))‖ ≤ c.ε₂ * c.K₀ := by
    rw [norm_neg]
    exact ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg ((norm_nonneg _).trans h4) h2.K₀_pos.le) fun w ↦ abs_inner_residual_le h2 h4 w
  obtain ⟨w₁, hw₁, heq⟩ := exists_solution_of_quadratic_bound
    (L₁ + pairing ι j (Lres L₂ S Ψ r)) ι h2.injective h2.compact
    (fun u ↦ N (u + solutionMap ι j S Φ u)) (-((innerSL ℝ E).comp (j.comp ι)))
    (κ := c.coercivity) (a := c.K₃ * (1 + c.γ₁ * c.γ₂) ^ 2) (β := c.ε₂ * c.K₀) (C := C)
    h316 (by positivity)
        (fun u ↦ by simpa only [mul_assoc, ← pow_two] using coercivity_mul_norm_sq_le h2 h3 u)
    hell (abs_nonlinear_le h3 h5) hC (by
      have h := h317
      simp only [Constants.M₄] at h
      linarith)
  refine ⟨w₁, c.Rw_eq_quadraticRadius ▸ hw₁, fun g ↦ ?_, splitSystem_snd h3 w₁⟩
  have h := heq g
  simp only [add_apply, pairing_apply, neg_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
  linarith

/-- **The last sentence of Theorem 3** (p. 26): under its hypotheses the equation (3.2) has a
solution `w` with `‖w‖_{H₁} ⩽ (1 + γ₁ γ₂) R_w`, namely `w = w₁ + G w₁`. Then `w̃ = w̄ + w` solves
(3.1) and `‖w̄ - w̃‖_{H₁} ⩽ (1 + γ₁ γ₂) R_w`. The bound is (3.23). -/
theorem exists_errorEquation_norm_le [CompleteSpace H₁] (h2 : AprioriBounds ι j L₁ L₂ c)
    (h5 : NonlinearEstimate ι N c) (h3 : FiniteRankApproximation ι j L₁ L₂ S Ψ Φ r c)
    (h316 : 0 < c.coercivity) (h4 : ResidualEstimate E c) (h317 : 0 ≤ c.M₄) :
    ∃ w : H₁, ‖w‖ ≤ (1 + c.γ₁ * c.γ₂) * c.Rw ∧ ErrorEquation ι j L₁ L₂ N E w := by
  obtain ⟨w₁, hw₁, h⟩ := exists_splitSystem_norm_le h2 h5 h3 h316 h4 h317
  have hγ₂ : 0 ≤ c.γ₂ := (Real.sqrt_nonneg _).trans h3.eq_3_15_Φ
  refine ⟨w₁ + solutionMap ι j S Φ w₁, (norm_add_solutionMap_le h3 w₁).trans ?_, h.errorEquation⟩
  exact mul_le_mul_of_nonneg_left hw₁ (by have := mul_nonneg h3.γ₁_nonneg hγ₂; linarith)

end NavierStokes.Nonuniqueness.Exact.Framework
