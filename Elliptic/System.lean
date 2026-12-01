/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Elliptic.Frob

/-!
# Linear elliptic systems: integrable energies, and weak solutions as minimizers

## Motivation

When is `A(x)(∇u, ∇v)` integrable for the coefficients of a linear elliptic system, and why does a
weak solution of a system with symmetric coefficients minimize the energy among all maps with the
same boundary values?

## The idea

At each point `A(x)` is a bilinear form on the matrices, which are a space of finite dimension.
In a basis `b` of that space, `A(x)(ξ, η) = ∑ ξ_p η_q A(x)(b_p, b_q)`. Each `A(x)(b_p, b_q)` is
measurable in `x` and each coordinate `ξ_p` is continuous in `ξ`, so `x ↦ A(x)(G(x), H(x))` is
measurable when the matrix fields `G` and `H` are. Its absolute value is at most `Λ |G| |H|`, so
it is integrable when `G` and `H` are square integrable, by the inequality of Hölder, and its
integral is at most `|Λ| n ‖G‖_{L²} ‖H‖_{L²}`.

Let `u` be a weak solution on `Ω` with gradient `G`, let `U ⊆ Ω`, and let `ψ` be in `W₀^{1,2}(U)`
with gradient `H`: the limit of smooth maps `φ_k` with compact support in `U`. The weak equation
gives `∫_U A(G, ∇φ_k) = 0` for each `k`, and the bound above lets `k` tend to infinity:
`∫_U A(G, H) = 0`. Bilinearity and symmetry give
`A(G + H, G + H) = A(G, G) + 2 A(G, H) + A(H, H)`. The middle term integrates to zero, so the
energy of `u + ψ` on `U` is the energy of `u` plus the energy of `ψ`, and the latter is
nonnegative by ellipticity.

The coefficients of an integral `∫ |∇u|² + (b : ∇u)²` are `A(ξ, η) = ξ : η + (b : ξ)(b : η)`.
They are elliptic with constant `1`, and bounded by `1 + K` when `|b|² ≤ K`.

## Main results

* `Elliptic.Legendre.aestronglyMeasurable`, `Elliptic.Legendre.integrable` (all): the function
  `x ↦ A(x)(G(x), H(x))` is measurable when `G` and `H` are, and integrable when they are square
  integrable; `Elliptic.Legendre.eNorm_integral_le` (all) bounds its integral.
* `Elliptic.legendre_of_weight` (all): the coefficients `ξ : η + (b : ξ)(b : η)` are elliptic with
  constant `1` and bounded by `1 + K` when `|b|² ≤ K`.
* `Elliptic.memLp_fderiv_of_hasCompactSupport`, `Elliptic.memH10_of_test` (all): the gradient of a
  smooth map with compact support is square integrable, and such a map is in `W₀^{1,2}`.
* `Elliptic.IsWeakSolution.integral_eq_zero_of_memH10` (all): the weak equation holds against
  every `ψ ∈ W₀^{1,2}(U)`, `U ⊆ Ω`.
* `Elliptic.IsWeakSolution.integral_add_eq` (all): the energy identity
  `∫_U A(G + H, G + H) = ∫_U A(G, G) + ∫_U A(H, H)` for symmetric coefficients.
* `Elliptic.IsWeakSolution.isMinimizer` (all): a weak solution of a system with symmetric
  coefficients and `λ ≥ 0` minimizes the energy on every open `U ⊆ Ω`, among the maps `u + ψ`
  with `ψ ∈ W₀^{1,2}(U)`. `Elliptic.IsMinimizer.le_add_test` (all) is the case of a smooth
  variation with compact support.

Smaller lemmas carry the steps (all): `Elliptic.Legendre.mono` weakens the two constants,
`Elliptic.Legendre.eq_sum_repr` is the expansion in a basis, `Elliptic.Legendre.abs_le_norm` the
bound in the operator norm, `Elliptic.Legendre.integral_add_eq` the sum of the energies when the
cross term vanishes, and `Elliptic.Legendre.integral_self_nonneg` the sign of an energy.

## Relations

Uses `Elliptic.Legendre`, `Elliptic.IsWeakSolution`, `Elliptic.MemH10` and `Elliptic.IsMinimizer`
of `Elliptic.Defs`, and `Elliptic.abs_frob_add_mul_le`, `Elliptic.sqrt_frob_self_le` and
`Elliptic.frob_self_nonneg` of `Elliptic.Frob`. From Mathlib it uses
`LinearMap.sum_repr_mul_repr_mul`, `LinearMap.continuous_of_finiteDimensional`,
`MeasureTheory.MemLp.integrable_mul`, `Continuous.memLp_of_hasCompactSupport` and
`MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos`. `Elliptic.DeGiorgi.Family` uses
`legendre_of_weight`, `Legendre.integrable`, `memLp_fderiv_of_hasCompactSupport` and
`IsWeakSolution.isMinimizer`, and `Elliptic.GiustiMiranda` uses `legendre_of_weight`. PDEAtlas has
the same principle for a symmetric bilinear form on a normed space
(`PDE.Analysis.Variational.energy_sub_energy_eq`,
`PDE.Analysis.Variational.IsWeakSolution.energy_le`). The theorems here are its form for the
integral of a coefficient field, with the weak equation extended from the test maps. The lemmas
are general facts about linear systems: candidates for PDEAtlas.

## What stays open

The space `W₀^{1,2}(U)` is the closure of the test maps, as `Elliptic.MemH10` defines it. That a
map of `W^{1,2}` with zero trace on a smooth boundary is in it is not proved here, and neither is
the closedness of the weak gradient: that the field `H` of `MemH10 U ψ H` is the weak gradient of
`ψ` on an open `U`. The energy identity shows that another minimizer `u + ψ` has
`∫_U A(H, H) = 0`, hence `H = 0` almost everywhere on `U` when `λ > 0`. That `ψ` is then zero,
which is the uniqueness of the minimizer, needs the inequality of Poincaré. PDEAtlas has it for
its space of zero boundary values (`SobolevSpace.GraphSpace.exists_poincare_H10` for
`SobolevSpace.GraphSpace.H10SpaceOn`); the link from `MemH10` to that space is not proved here.
-/

open MeasureTheory Filter
open scoped ContDiff Topology

namespace Elliptic

local notation "ℝ^" n:max => EuclideanSpace ℝ (Fin n)

variable {n m : ℕ} {A : Coeff n m} {lam Lam : ℝ}

/-- A smaller ellipticity constant and a larger bound hold as well: `Legendre A lam Lam` gives
`Legendre A lam' Lam'` for `lam' ≤ lam` and `Lam ≤ Lam'`. -/
theorem Legendre.mono (hA : Legendre A lam Lam) {lam' Lam' : ℝ} (hlam : lam' ≤ lam)
    (hLam : Lam ≤ Lam') : Legendre A lam' Lam' where
  add_left := hA.add_left
  smul_left := hA.smul_left
  add_right := hA.add_right
  smul_right := hA.smul_right
  measurable := hA.measurable
  lower x ξ :=
    (mul_le_mul_of_nonneg_right hlam (frob_self_nonneg ξ)).trans (hA.lower x ξ)
  upper x ξ η :=
    (hA.upper x ξ η).trans (mul_le_mul_of_nonneg_right hLam (by positivity))

/-- **Coefficients of the form `ξ : η + (b : ξ)(b : η)`.** For a matrix field `b` whose pairings
`b(x) : ξ` are measurable in `x` and with `|b(x)|² ≤ K`, the coefficients
`A(x)(ξ, η) = ξ : η + (b(x) : ξ)(b(x) : η)` are bilinear, measurable, elliptic with constant `1`
and bounded by `1 + K`. These are the coefficients of the integral `∫ |∇u|² + (b : ∇u)²`, and no
continuity of `b` is asked. -/
theorem legendre_of_weight {b : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m} {K : ℝ}
    (hb : ∀ ξ, Measurable fun x ↦ frob (b x) ξ) (hK : ∀ x, frob (b x) (b x) ≤ K) :
    Legendre (fun x ξ η ↦ frob ξ η + frob (b x) ξ * frob (b x) η) 1 (1 + K) where
  add_left x ξ₁ ξ₂ η := by
    simp only [frob_add_left, frob_add_right]
    ring
  smul_left x t ξ η := by
    simp only [frob_smul_left, frob_smul_right]
    ring
  add_right x ξ η₁ η₂ := by
    simp only [frob_add_right]
    ring
  smul_right x t ξ η := by
    simp only [frob_smul_right]
    ring
  measurable ξ η := measurable_const.add ((hb ξ).mul (hb η))
  lower x ξ := by
    rw [one_mul]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  upper x ξ η := (abs_frob_add_mul_le (b x) ξ η).trans
    (mul_le_mul_of_nonneg_right (by linarith [hK x]) (by positivity))

/-- The coefficients vanish on the zero matrix in the second argument: `A(x)(ξ, 0) = 0`. -/
theorem Legendre.zero_right (hA : Legendre A lam Lam) (x : ℝ^n) (ξ : (ℝ^n) →L[ℝ] ℝ^m) :
    A x ξ 0 = 0 := by
  have h := hA.add_right x ξ 0 0
  rw [add_zero] at h
  linarith

/-- A difference in the second argument: `A(x)(ξ, η₁ - η₂) = A(x)(ξ, η₁) - A(x)(ξ, η₂)`. -/
theorem Legendre.sub_right (hA : Legendre A lam Lam) (x : ℝ^n) (ξ η₁ η₂ : (ℝ^n) →L[ℝ] ℝ^m) :
    A x ξ (η₁ - η₂) = A x ξ η₁ - A x ξ η₂ :=
  eq_sub_of_add_eq (by rw [← hA.add_right, sub_add_cancel])

/-- In a finite basis `b` of the matrices, `A(x)(ξ, η) = ∑ ξ_p η_q A(x)(b_p, b_q)`. -/
theorem Legendre.eq_sum_repr (hA : Legendre A lam Lam) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ ((ℝ^n) →L[ℝ] ℝ^m)) (x : ℝ^n) (ξ η : (ℝ^n) →L[ℝ] ℝ^m) :
    A x ξ η = ∑ p, ∑ q, b.repr ξ p * b.repr η q * A x (b p) (b q) := by
  -- `A x` as a bilinear map, so that Mathlib's expansion in a basis applies.
  let B : ((ℝ^n) →L[ℝ] ℝ^m) →ₗ[ℝ] ((ℝ^n) →L[ℝ] ℝ^m) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (A x) (hA.add_left x) (hA.smul_left x) (hA.add_right x) (hA.smul_right x)
  calc A x ξ η = B ξ η := rfl
    _ = ∑ p, ∑ q, b.repr ξ p * b.repr η q * A x (b p) (b q) := by
      -- Mathlib's sums run over the supports of the coordinates. Here they are over all indices.
      rw [← LinearMap.sum_repr_mul_repr_mul b b ξ η, Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp [B, mul_assoc]

/-- The coefficients are bounded in the operator norm: `|A(x)(ξ, η)| ≤ |Λ| n ‖ξ‖ ‖η‖`. -/
theorem Legendre.abs_le_norm (hA : Legendre A lam Lam) (x : ℝ^n) (ξ η : (ℝ^n) →L[ℝ] ℝ^m) :
    |A x ξ η| ≤ |Lam| * n * (‖ξ‖ * ‖η‖) := by
  have h1 := sqrt_frob_self_le ξ
  have h2 := sqrt_frob_self_le η
  calc |A x ξ η| ≤ Lam * (√(frob ξ ξ) * √(frob η η)) := hA.upper x ξ η
    -- `Lam` may be negative, so replace it by `|Lam|` before enlarging the factors.
    _ ≤ |Lam| * (√(frob ξ ξ) * √(frob η η)) := by gcongr; exact le_abs_self Lam
    _ ≤ |Lam| * ((√n * ‖ξ‖) * (√n * ‖η‖)) := by gcongr
    _ = |Lam| * n * (‖ξ‖ * ‖η‖) := by
        have h : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
        linear_combination (|Lam| * ‖ξ‖ * ‖η‖) * h

/-- For coefficients `A` as in `Legendre`, the function `x ↦ A(x)(G(x), H(x))` is almost
everywhere strongly measurable when the matrix fields `G` and `H` are. In a basis of the matrices
it is a finite sum of products of a coordinate of `G`, a coordinate of `H` and a coefficient
`A(x)(b_p, b_q)`, and each factor is measurable. -/
theorem Legendre.aestronglyMeasurable (hA : Legendre A lam Lam) {μ : Measure (ℝ^n)}
    {G H : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m} (hG : AEStronglyMeasurable G μ)
    (hH : AEStronglyMeasurable H μ) : AEStronglyMeasurable (fun x ↦ A x (G x) (H x)) μ := by
  let b := Module.finBasis ℝ ((ℝ^n) →L[ℝ] ℝ^m)
  -- A coordinate in the basis is a linear functional on a space of finite dimension, so it is
  -- continuous, and the coordinates of a measurable field are measurable.
  have hcoord : ∀ F : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m, AEStronglyMeasurable F μ → ∀ p,
      AEStronglyMeasurable (fun x ↦ b.repr (F x) p) μ := fun F hF p ↦
    (LinearMap.continuous_of_finiteDimensional (b.coord p)).comp_aestronglyMeasurable hF
  -- Expand in the basis. Every term is a product of three measurable functions.
  have h : (fun x ↦ A x (G x) (H x)) =
      fun x ↦ ∑ p, ∑ q, b.repr (G x) p * b.repr (H x) q * A x (b p) (b q) :=
    funext fun x ↦ hA.eq_sum_repr b x (G x) (H x)
  rw [h]
  exact Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦
    Finset.aestronglyMeasurable_fun_sum _ fun q _ ↦
      ((hcoord G hG p).mul (hcoord H hH q)).mul (hA.measurable (b p) (b q)).aestronglyMeasurable

/-- For coefficients `A` as in `Legendre`, the function `x ↦ A(x)(G(x), H(x))` is integrable when
the matrix fields `G` and `H` are square integrable. It is measurable by
`Legendre.aestronglyMeasurable`, and its absolute value is at most `|Λ| n ‖G‖ ‖H‖`, which is
integrable by the inequality of Hölder. -/
theorem Legendre.integrable (hA : Legendre A lam Lam) {μ : Measure (ℝ^n)}
    {G H : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m} (hG : MemLp G 2 μ) (hH : MemLp H 2 μ) :
    Integrable (fun x ↦ A x (G x) (H x)) μ := by
  -- The product of the norms of two square integrable fields is integrable.
  have hprod : Integrable (fun x ↦ |Lam| * n * (‖G x‖ * ‖H x‖)) μ :=
    (hG.norm.integrable_mul hH.norm).const_mul _
  exact hprod.mono' (hA.aestronglyMeasurable hG.aestronglyMeasurable hH.aestronglyMeasurable)
    (ae_of_all μ fun x ↦ hA.abs_le_norm x (G x) (H x))

/-- The gradient of a smooth map `φ : ℝⁿ → ℝᵐ` with compact support is square integrable for
every measure that is finite on compact sets, because it is continuous with compact support. -/
theorem memLp_fderiv_of_hasCompactSupport {φ : (ℝ^n) → ℝ^m} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (μ : Measure (ℝ^n)) [IsFiniteMeasureOnCompacts μ] :
    MemLp (fderiv ℝ φ) 2 μ :=
  (hφ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)

/-- The inequality of Hölder for the coefficients: `|∫ A(G, H) dμ| ≤ |Λ| n ‖G‖_{L²} ‖H‖_{L²}`. -/
theorem Legendre.eNorm_integral_le (hA : Legendre A lam Lam) {μ : Measure (ℝ^n)}
    {G H : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m} (hG : AEStronglyMeasurable G μ)
    (hH : AEStronglyMeasurable H μ) :
    ‖∫ x, A x (G x) (H x) ∂μ‖ₑ ≤ ENNReal.ofReal (|Lam| * n) * eLpNorm G 2 μ * eLpNorm H 2 μ := by
  -- At each point `|A(G, H)| ≤ |Λ| n ‖G‖ ‖H‖`, here with values in `[0, ∞]`.
  have hpt : ∀ x, ‖A x (G x) (H x)‖ₑ ≤ ENNReal.ofReal (|Lam| * n) * (‖G x‖ₑ * ‖H x‖ₑ) := by
    intro x
    calc ‖A x (G x) (H x)‖ₑ = ENNReal.ofReal |A x (G x) (H x)| := Real.eNorm_eq_ofReal_abs _
      _ ≤ ENNReal.ofReal (|Lam| * n * (‖G x‖ * ‖H x‖)) :=
          ENNReal.ofReal_le_ofReal (hA.abs_le_norm x (G x) (H x))
      _ = ENNReal.ofReal (|Lam| * n) * (‖G x‖ₑ * ‖H x‖ₑ) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (abs_nonneg Lam) n.cast_nonneg),
            ENNReal.ofReal_mul (norm_nonneg (G x)), ofReal_norm, ofReal_norm]
  -- The inequality of Hölder with the exponents `2`, `2` and `1`, for the two norms.
  have hholder : ∫⁻ x, ‖G x‖ₑ * ‖H x‖ₑ ∂μ ≤ eLpNorm G 2 μ * eLpNorm H 2 μ :=
    calc ∫⁻ x, ‖G x‖ₑ * ‖H x‖ₑ ∂μ ≤ eLpNorm ((fun x ↦ ‖G x‖ₑ) * fun x ↦ ‖H x‖ₑ) 1 μ :=
          lintegral_eNorm_le_eLpNorm_one (f := (fun x ↦ ‖G x‖ₑ) * fun x ↦ ‖H x‖ₑ)
      _ ≤ eLpNorm (fun x ↦ ‖G x‖ₑ) 2 μ * eLpNorm (fun x ↦ ‖H x‖ₑ) 2 μ :=
          eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos one_pos
      _ = eLpNorm G 2 μ * eLpNorm H 2 μ := by rw [eLpNorm_eNorm G hG, eLpNorm_eNorm H hH]
  calc ‖∫ x, A x (G x) (H x) ∂μ‖ₑ ≤ ∫⁻ x, ‖A x (G x) (H x)‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x, ENNReal.ofReal (|Lam| * n) * (‖G x‖ₑ * ‖H x‖ₑ) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (|Lam| * n) * ∫⁻ x, ‖G x‖ₑ * ‖H x‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (|Lam| * n) * (eLpNorm G 2 μ * eLpNorm H 2 μ) := by gcongr
    _ = ENNReal.ofReal (|Lam| * n) * eLpNorm G 2 μ * eLpNorm H 2 μ := (mul_assoc _ _ _).symm

/-- For symmetric `A` and square integrable `G` and `H` with `∫ A(G, H) = 0`, the energy of
`G + H` is the sum of the two energies: `∫ A(G + H, G + H) = ∫ A(G, G) + ∫ A(H, H)`. Bilinearity
and symmetry give `A(G + H, G + H) = A(G, G) + 2 A(G, H) + A(H, H)`. -/
theorem Legendre.integral_add_eq (hA : Legendre A lam Lam)
    (hsymm : ∀ x ξ η, A x ξ η = A x η ξ) {μ : Measure (ℝ^n)} {G H : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m}
    (hG : MemLp G 2 μ) (hH : MemLp H 2 μ) (hcross : ∫ x, A x (G x) (H x) ∂μ = 0) :
    ∫ x, A x (G x + H x) (G x + H x) ∂μ =
      ∫ x, A x (G x) (G x) ∂μ + ∫ x, A x (H x) (H x) ∂μ := by
  -- The densities `A(G, G)`, `A(G, H)` and `A(H, H)` are integrable.
  have hGG := hA.integrable hG hG
  have hGH := hA.integrable hG hH
  have hHH := hA.integrable hH hH
  have hrest : Integrable (fun x ↦ 2 * A x (G x) (H x) + A x (H x) (H x)) μ :=
    (hGH.const_mul 2).add hHH
  -- Bilinearity and symmetry expand the energy density of `G + H`.
  have hpt : ∀ x, A x (G x + H x) (G x + H x) =
      A x (G x) (G x) + (2 * A x (G x) (H x) + A x (H x) (H x)) := by
    intro x
    rw [hA.add_left, hA.add_right, hA.add_right, hsymm x (H x) (G x)]
    ring
  -- Integrate. The cross term vanishes by hypothesis.
  simp only [hpt]
  rw [integral_add hGG hrest, integral_add (hGH.const_mul 2) hHH, integral_const_mul, hcross]
  ring

/-- The energy of a matrix field is nonnegative when `λ ≥ 0`, by ellipticity. -/
theorem Legendre.integral_self_nonneg (hA : Legendre A lam Lam) (hlam : 0 ≤ lam)
    {μ : Measure (ℝ^n)} (H : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m) : 0 ≤ ∫ x, A x (H x) (H x) ∂μ :=
  integral_nonneg fun x ↦ (mul_nonneg hlam (frob_self_nonneg _)).trans (hA.lower x (H x))

/-- A smooth map with compact support in `U` is in `W₀^{1,2}(U)`, with its gradient: it is the
limit of the constant sequence. -/
theorem memH10_of_test {U : Set (ℝ^n)} {φ : (ℝ^n) → ℝ^m} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) : MemH10 U φ (fderiv ℝ φ) := by
  -- The distance in `L²(U)` from a map to itself is zero, for the maps and for their gradients.
  have hself : ∀ {E : Type} [NormedAddCommGroup E] (f : (ℝ^n) → E),
      Tendsto (fun _ : ℕ ↦ eLpNorm (fun x ↦ f x - f x) 2 (volume.restrict U)) atTop (𝓝 0) :=
    fun f ↦ by simp
  exact ⟨hφ.continuous.memLp_of_hasCompactSupport hc, memLp_fderiv_of_hasCompactSupport hφ hc _,
    fun _ ↦ φ, fun _ ↦ ⟨hφ, hc, hs⟩, hself φ, hself (fderiv ℝ φ)⟩

/-- **The weak equation on `W₀^{1,2}`.** For a weak solution on `Ω` with gradient `G`, a set
`U ⊆ Ω` and `ψ ∈ W₀^{1,2}(U)` with gradient `H`, `∫_U A(G, H) = 0`: the weak equation extends from
the test maps to their limits.

The equation holds for each test map `φ_k` of the sequence that approximates `ψ`, so
`∫_U A(G, H) = ∫_U A(G, H - ∇φ_k)` for every `k`. By the inequality of Hölder its absolute value is
at most `|Λ| n ‖G‖_{L²(U)} ‖H - ∇φ_k‖_{L²(U)}`, which tends to zero. -/
theorem IsWeakSolution.integral_eq_zero_of_memH10 {Ω U : Set (ℝ^n)} {u : (ℝ^n) → ℝ^m}
    {G : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m} (hA : Legendre A lam Lam) (h : IsWeakSolution Ω A u G)
    (hUΩ : U ⊆ Ω) {ψ : (ℝ^n) → ℝ^m} {H : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m} (hψ : MemH10 U ψ H) :
    ∫ x in U, A x (G x) (H x) = 0 := by
  obtain ⟨-, hH, φ, hφ, -, hlim⟩ := hψ
  -- On `U` the gradients `G` and `∇φ_k` are square integrable, and so is `H - ∇φ_k`.
  have hG : MemLp G 2 (volume.restrict U) :=
    h.memLp_gradient.mono_measure (Measure.restrict_mono_set volume hUΩ)
  have hD : ∀ k, MemLp (fderiv ℝ (φ k)) 2 (volume.restrict U) := fun k ↦
    memLp_fderiv_of_hasCompactSupport (hφ k).1 (hφ k).2.1 _
  have hsub : ∀ k, MemLp (fun x ↦ H x - fderiv ℝ (φ k) x) 2 (volume.restrict U) := fun k ↦
    hH.sub (hD k)
  -- The weak equation for `φ_k` holds on `U`: the integrand vanishes off the support of `φ_k`,
  -- so its integrals over `U` and over `Ω` are both the integral over that support.
  have hzero : ∀ k, ∫ x in U, A x (G x) (fderiv ℝ (φ k) x) = 0 := by
    intro k
    obtain ⟨hk, hck, hsk⟩ := hφ k
    have hoff : ∀ x, x ∉ tsupport (φ k) → A x (G x) (fderiv ℝ (φ k) x) = 0 := fun x hx ↦ by
      rw [fderiv_of_notMem_tsupport ℝ hx, hA.zero_right]
    have key : ∀ t : Set (ℝ^n), tsupport (φ k) ⊆ t →
        ∫ x in t, A x (G x) (fderiv ℝ (φ k) x) =
          ∫ x in tsupport (φ k), A x (G x) (fderiv ℝ (φ k) x) := by
      intro t ht
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict t) hoff,
        Measure.restrict_restrict (isClosed_tsupport (φ k)).measurableSet,
        Set.inter_eq_left.mpr ht]
    rw [key U hsk, ← key Ω (hsk.trans hUΩ)]
    exact h.equation (φ k) hk hck (hsk.trans hUΩ)
  -- By bilinearity, the integral of `A(G, H)` is that of `A(G, H - ∇φ_k)`, for every `k`.
  have hdiff : ∀ k, ∫ x in U, A x (G x) (H x - fderiv ℝ (φ k) x) =
      ∫ x in U, A x (G x) (H x) := by
    intro k
    simp only [hA.sub_right]
    rw [integral_sub (hA.integrable hG hH) (hA.integrable hG (hD k)), hzero k, sub_zero]
  -- The inequality of Hölder bounds it by the distance in `L²(U)` from `H` to `∇φ_k`.
  have hbound : ∀ k, ‖∫ x in U, A x (G x) (H x)‖ₑ ≤
      ENNReal.ofReal (|Lam| * n) * eLpNorm G 2 (volume.restrict U) *
        eLpNorm (fun x ↦ H x - fderiv ℝ (φ k) x) 2 (volume.restrict U) := by
    intro k
    rw [← hdiff k]
    exact hA.eNorm_integral_le hG.aestronglyMeasurable (hsub k).aestronglyMeasurable
  -- The bound tends to zero, and the left side does not depend on `k`, so it is zero.
  have hC : ENNReal.ofReal (|Lam| * n) * eLpNorm G 2 (volume.restrict U) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top
  have hlim' := ENNReal.Tendsto.const_mul hlim (Or.inr hC)
  rw [mul_zero] at hlim'
  exact eNorm_eq_zero.mp (nonpos_iff_eq_zero.mp (ge_of_tendsto' hlim' hbound))

/-- **The energy identity.** Let `u` be a weak solution on `Ω` of a system with symmetric
coefficients, `U ⊆ Ω`, and `ψ ∈ W₀^{1,2}(U)` with gradient `H`. Then the energy of `u + ψ` on `U`
is the energy of `u` plus the energy of `ψ`:
`∫_U A(G + H, G + H) = ∫_U A(G, G) + ∫_U A(H, H)`.

So `u + ψ` has the energy of `u` only when the energy of `ψ` vanishes. The cross term
`∫_U A(G, H)` is zero by `IsWeakSolution.integral_eq_zero_of_memH10`. -/
theorem IsWeakSolution.integral_add_eq {Ω U : Set (ℝ^n)} {u : (ℝ^n) → ℝ^m}
    {G : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m} (hA : Legendre A lam Lam)
    (hsymm : ∀ x ξ η, A x ξ η = A x η ξ) (h : IsWeakSolution Ω A u G) (hUΩ : U ⊆ Ω)
    {ψ : (ℝ^n) → ℝ^m} {H : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m} (hψ : MemH10 U ψ H) :
    ∫ x in U, A x (G x + H x) (G x + H x) =
      (∫ x in U, A x (G x) (G x)) + ∫ x in U, A x (H x) (H x) :=
  hA.integral_add_eq hsymm
    (h.memLp_gradient.mono_measure (Measure.restrict_mono_set volume hUΩ)) hψ.2.1
    (h.integral_eq_zero_of_memH10 hA hUΩ hψ)

/-- **A weak solution of a symmetric system minimizes the energy.** Let `u` be a weak solution of
`div (A ∇u) = 0` on `Ω`, with symmetric coefficients and `λ ≥ 0`. Then on every open `U ⊆ Ω` the
energy `∫_U A(x)(∇v, ∇v) dx` of `u` is at most that of `u + ψ`, for every `ψ ∈ W₀^{1,2}(U)`: `u`
minimizes among the maps with its boundary values, on `Ω` and on every open subset.

It matters for the examples of this library: their coefficients are symmetric, so the
discontinuous weak solutions are also minimizers, with no further computation.

By the energy identity `IsWeakSolution.integral_add_eq` the energy of `u + ψ` is that of `u` plus
that of `ψ`, which is nonnegative by ellipticity. -/
theorem IsWeakSolution.isMinimizer {Ω : Set (ℝ^n)} {u : (ℝ^n) → ℝ^m}
    {G : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m} (hA : Legendre A lam Lam) (hlam : 0 ≤ lam)
    (hsymm : ∀ x ξ η, A x ξ η = A x η ξ) (h : IsWeakSolution Ω A u G) : IsMinimizer Ω A G := by
  -- The gradient is square integrable on every subset of `Ω`.
  have hG : ∀ U ⊆ Ω, MemLp G 2 (volume.restrict U) := fun U hUΩ ↦
    h.memLp_gradient.mono_measure (Measure.restrict_mono_set volume hUΩ)
  refine ⟨hA.integrable h.memLp_gradient h.memLp_gradient, fun U hUΩ _ ψ H hψ ↦ ?_,
    fun U hUΩ _ ψ H hψ ↦ ?_⟩
  · exact hA.integrable ((hG U hUΩ).add hψ.2.1) ((hG U hUΩ).add hψ.2.1)
  · exact (le_add_of_nonneg_right (hA.integral_self_nonneg hlam H)).trans_eq
      (h.integral_add_eq hA hsymm hUΩ hψ).symm

/-- A minimizer on an open `Ω` does not lose energy under a smooth variation with compact support
in `Ω`: the case `U = Ω`, `ψ = φ` of `IsMinimizer`. -/
theorem IsMinimizer.le_add_test {Ω : Set (ℝ^n)} {G : (ℝ^n) → (ℝ^n) →L[ℝ] ℝ^m}
    (h : IsMinimizer Ω A G) (hΩ : IsOpen Ω) {φ : (ℝ^n) → ℝ^m} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x in Ω, A x (G x) (G x) ≤ ∫ x in Ω, A x (G x + fderiv ℝ φ x) (G x + fderiv ℝ φ x) :=
  h.le Ω subset_rfl hΩ φ (fderiv ℝ φ) (memH10_of_test hφ hc hs)

end Elliptic
