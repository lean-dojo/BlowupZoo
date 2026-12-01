/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.CoordinateSystems.Spherical.FrameComponents
public import PDE.CoordinateSystems.Spherical.CompactifiedField
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.LinearCombination

/-!
# Appendix D: the operators in spherical coordinates and in the variables of Section 5.5

## Motivation

Appendix D of arXiv:2509.25116v3 (p. 74) prints ten formulas: the Laplacian of a scalar, the
gradient, the Laplacian and the divergence of the velocity and the gradient of the pressure of an
axisymmetric flow in the spherical coordinates `(r, θ)`, and the same five operators in the
variables `(β, θ)` of Section 5.5, where `r = tan β` and the unknowns are divided by `cos β`. Are
these the Cartesian operators of the field with the given components?

## The idea

A field is given by its radial, polar and azimuthal components `(U_r, U_θ, U_φ)(r, θ)`, and the
pressure by a function `P(r, θ)`. At a point off the axis the derivatives of the field along the
coordinate lines are derivatives of the components plus the turning of the frame. This gives
Batchelor's formulas, which are in PDEAtlas. The printed formulas of the first half of the
appendix are these formulas after the product rule: the paper writes `r⁻² ∂_r(r² ∂_r f)` where
PDEAtlas writes `∂_r² f + (2/r) ∂_r f`, and its gradient matrix has the direction of
differentiation as the row index, where PDEAtlas has it as the column index.

For the second half the physical field is `Ũ(κ tan β, θ) = cos β Û(β, θ)`. The radial derivative
becomes `∂_r = (cos² β / κ) ∂_β`, and `1/r = cos β / (κ sin β)`. PDEAtlas has the operators of a
field in the variable `β` for every scale `κ`. Here the product rule with `cos β` is applied to
them, and what comes out is `κ⁻¹` or `κ⁻²` times the printed expression. The paper prints the
case `κ = 1`; the data of the paper have `κ = 22` (p. 65).

## Main results

All statements hold for all component functions that are `C¹` or `C²` at the point, at every
point off the axis (`r > 0`, `0 < θ < π`, and `0 < β < π/2` in the second half), and for every
scale `κ > 0`.

* `laplacianSph`, `laplacian_eq_laplacianSph`: `Δ_sph f` is the Laplacian.
* `gradientSph`, `fderiv_eq_gradientSph`, `advectiveDerivative_eq_vecMul_gradientSph`: `∇_sph Ũ`
  is the frame matrix of the derivative, and `Ũ · ∇_sph Ũ` contracts the direction index.
* `vectorLaplacianSph`, `laplacian_eq_vectorLaplacianSph`: `Δ_sph Ũ`.
* `pressureGradientSph`, `gradient_eq_pressureGradientSph`: `∇_sph P̃`.
* `divergenceSph`, `divergence_eq_divergenceSph`, `divergenceSph_eq_trace`: `div_sph Ũ`, which is
  the trace of `∇_sph Ũ`.
* `unhat`, `unhatScalar`, `hat`, `hatScalar`, `unhat_hat`, `hat_unhat`: the variables of
  Section 5.5, `Ũ(κ tan β, θ) = cos β Û(β, θ)` and `Û(β, θ) = Ũ(κ tan β, θ) / cos β`.
* `hatDeriv`, `deriv_unhatScalar`: `∂_r (cos β f) = κ⁻¹ (cos² β / sin β) ∂̂_β f`.
* `hatGradient`, `fderiv_unhat_eq_hatGradient`, `gradientSph_unhat`: `∇̂_sph Û`.
* `hatLaplacianScalar`, `hatLaplacian`, `laplacian_unhatScalar_eq_hatLaplacianScalar`,
  `laplacian_unhat_eq_hatLaplacian`, `vectorLaplacianSph_unhat`: `Δ̂_sph Û`.
* `hatPressureGradient`, `gradient_unhatScalar_eq_hatPressureGradient`,
  `pressureGradientSph_unhatScalar`: `∇̂_sph P̂`.
* `hatDivergence`, `divergence_unhat_eq_hatDivergence`, `divergenceSph_unhat`: `d̂iv_sph Û`.
* The theorems with the suffix `_tan` are the case `κ = 1`, the form the paper prints.

## Relations

The first half uses `laplacian_axisymmetricFunction_point`, `frame_fderiv_axisymmetricField`,
`frame_laplacian_axisymmetricField`, `frame_gradient_axisymmetricFunction` and
`divergence_axisymmetricField_point` (`PDE.CoordinateSystems.Spherical.AxisymmetricField`).
`laplacianSph_eq_sphericalLaplacian` and `gradientSph_eq_transpose` link the printed expressions
to `sphericalLaplacian` and `sphericalGradientMatrix`.

The second half uses `sphericalGradientMatrix_compactifiedProfile`,
`frame_laplacian_axisymmetricField_compactifiedProfile`,
`frame_gradient_axisymmetricFunction_compactifiedProfile`,
`laplacian_axisymmetricFunction_compactifiedProfile` and `deriv_compactifiedProfile_radial`
(`PDE.CoordinateSystems.Spherical.CompactifiedField`) for the profile `cos β Û`.
`compactifiedSphericalLaplacian_cos_mul` links `compactifiedSphericalLaplacian` to the printed
scalar operator. The sections and the linearity of the frame components come from
`Upstream.PDEAtlas.CoordinateSystems.Spherical.FrameComponents`.

`NavierStokes.Nonuniqueness.Exact.Construction.WeakForms` uses these operators for (5.6), the
transformed system of p. 52 and the weak forms (5.7), (5.8) and (5.9).

## What stays open

Nothing is said on the axis `θ ∈ {0, π}`, at the origin or at `β = π/2`: the boundary conditions
of Section 5.2 treat these. The printed formulas were checked against the authors' note
`docs/technical_notes/ns_terms.md` (commit `1e20aa4`): no misprint was found in Appendix D.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Construction

open Set Real PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open scoped RealInnerProductSpace Matrix Topology

variable {r θ φ κ β : ℝ}

/-! ### Product rules -/

/-- The product rule for `s ↦ s² g s`. -/
private theorem hasDerivAt_sq_mul {g : ℝ → ℝ} {g' r : ℝ} (hg : HasDerivAt g g' r) :
    HasDerivAt (fun s ↦ s ^ 2 * g s) (2 * r * g r + r ^ 2 * g') r := by
  have h := (hasDerivAt_pow 2 r).mul hg
  convert h using 1
  simp

/-- The product rule for `b ↦ cos b · G b`. -/
private theorem hasDerivAt_cos_mul {G : ℝ → ℝ} {β : ℝ} (hG : DifferentiableAt ℝ G β) :
    HasDerivAt (fun b ↦ cos b * G b) (-sin β * G β + cos β * deriv G β) β :=
  (Real.hasDerivAt_cos β).fun_mul hG.hasDerivAt

/-- The second derivative of `b ↦ cos b · G b` at a point where `G` is `C²`. -/
private theorem deriv_deriv_cos_mul {G : ℝ → ℝ} {β : ℝ} (hG : ContDiffAt ℝ 2 G β) :
    deriv (deriv fun b ↦ cos b * G b) β =
      -cos β * G β - 2 * sin β * deriv G β + cos β * deriv (deriv G) β := by
  have hG1 : DifferentiableAt ℝ G β := hG.differentiableAt (by norm_num)
  have hG2 : DifferentiableAt ℝ (deriv G) β := differentiableAt_deriv_of_contDiffAt hG
  -- near `β` the first derivative is given by the product rule
  have hev : (deriv fun b ↦ cos b * G b) =ᶠ[𝓝 β] fun b ↦ -sin b * G b + cos b * deriv G b := by
    filter_upwards [eventually_differentiableAt_of_contDiffAt hG] with b hb
    exact (hasDerivAt_cos_mul hb).deriv
  have h := ((Real.hasDerivAt_sin β).fun_neg.fun_mul hG1.hasDerivAt).fun_add
    ((Real.hasDerivAt_cos β).fun_mul hG2.hasDerivAt)
  rw [hev.deriv_eq, h.deriv]
  ring

/-- The second derivative of a constant multiple. No differentiability is needed. -/
private theorem deriv_deriv_const_mul (c : ℝ) (G : ℝ → ℝ) (x : ℝ) :
    deriv (deriv fun t ↦ c * G t) x = c * deriv (deriv G) x := by
  rw [deriv_const_mul_field', deriv_const_mul_field]

/-! ### The five operators in `(r, θ)` -/

/-- **Appendix D, first display (p. 74): `Δ_sph f`.** "`Δ_sph f = r⁻² ∂_r(r² ∂_r f) +
(r² sin θ)⁻¹ ∂_θ(sin θ ∂_θ f)`", for an axisymmetric scalar `f(r, θ)`. -/
def laplacianSph (f : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  1 / r ^ 2 * deriv (fun s ↦ s ^ 2 * deriv (fun s' ↦ f s' θ) s) r +
    1 / (r ^ 2 * sin θ) * deriv (fun t ↦ sin t * deriv (fun t' ↦ f r t') t) θ

/-- The cancellations behind `laplacianSph_eq_sphericalLaplacian`. -/
private theorem laplacianSph_algebra {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (c a b x y : ℝ) :
    1 / r ^ 2 * (2 * r * a + r ^ 2 * b) + 1 / (r ^ 2 * s) * (c * x + s * y) =
      b + 2 / r * a + (r ^ 2)⁻¹ * (y + c / s * x) := by
  have h1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  have h2 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  linear_combination (b * r * r⁻¹ + 2 * a * r⁻¹ + b) * h1 + (r⁻¹ ^ 2 * y) * h2

/-- The printed `Δ_sph f` is the expanded form `∂_r² f + (2/r) ∂_r f + r⁻² (∂_θ² f + cot θ ∂_θ f)`
of PDEAtlas, `sphericalLaplacian`, at every point with `r ≠ 0` and `sin θ ≠ 0` where `f` is `C²`.
The proof is the product rule in `r` and in `θ`. -/
theorem laplacianSph_eq_sphericalLaplacian {f : ℝ → ℝ → ℝ} (hr : r ≠ 0) (hs : sin θ ≠ 0)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (r, θ)) :
    laplacianSph f r θ = sphericalLaplacian f r θ := by
  have hrad := differentiableAt_deriv_of_contDiffAt (contDiffAt_radialSection hf)
  have hpol := differentiableAt_deriv_of_contDiffAt (contDiffAt_polarSection hf)
  rw [laplacianSph, sphericalLaplacian, (hasDerivAt_sq_mul hrad.hasDerivAt).deriv,
    deriv_fun_mul Real.differentiableAt_sin hpol, Real.deriv_sin]
  simp only [smul_eq_mul]
  linear_combination laplacianSph_algebra hr hs (cos θ) (deriv (fun s ↦ f s θ) r)
    (deriv (deriv fun s ↦ f s θ) r) (deriv (fun t ↦ f r t) θ) (deriv (deriv fun t ↦ f r t) θ)

/-- **Appendix D, `Δ_sph f` is the Laplacian.** For a scalar function `f(r, θ)` that is `C²` at
`(r, θ)`, with `r > 0` and `0 < θ < π`, the Cartesian Laplacian of the axisymmetric function
`x ↦ f(|x|, θ(x))` at the point with spherical coordinates `(r, θ, φ)` is the printed
`Δ_sph f`. This is `laplacian_axisymmetricFunction_point` and the product rule. -/
theorem laplacian_eq_laplacianSph {f : ℝ → ℝ → ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 π)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (r, θ)) :
    PDE.laplacian (axisymmetricFunction f) (point r θ φ) = laplacianSph f r θ := by
  rw [laplacian_axisymmetricFunction_point hr hθ hf,
    laplacianSph_eq_sphericalLaplacian hr.ne' (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' hf]

/-- **Appendix D, second display (p. 74): `∇_sph Ũ`.** The matrix with the rows
`(∂_r Ũ_r, ∂_r Ũ_θ, ∂_r Ũ_φ)`, `(r⁻¹ ∂_θ Ũ_r - Ũ_θ/r, r⁻¹ ∂_θ Ũ_θ + Ũ_r/r, r⁻¹ ∂_θ Ũ_φ)` and
`(-Ũ_φ/r, -Ũ_φ cot θ/r, Ũ_θ cot θ/r + Ũ_r/r)`. The row index is the direction of
differentiation `e_r, e_θ, e_φ`, the column index is the component. -/
def gradientSph (U : ℝ → ℝ → Fin 3 → ℝ) (r θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![deriv (fun s ↦ U s θ 0) r, deriv (fun s ↦ U s θ 1) r, deriv (fun s ↦ U s θ 2) r;
    1 / r * deriv (fun t ↦ U r t 0) θ - U r θ 1 / r,
      1 / r * deriv (fun t ↦ U r t 1) θ + U r θ 0 / r, 1 / r * deriv (fun t ↦ U r t 2) θ;
    -(U r θ 2 / r), -(U r θ 2 * cot θ / r), U r θ 1 * cot θ / r + U r θ 0 / r]

/-- The printed matrix `∇_sph Ũ` is the transpose of `sphericalGradientMatrix` of PDEAtlas, whose
entry `(i, j)` is the component `i` of the derivative in the direction `j`. This holds for every
`r` and `θ`. -/
theorem gradientSph_eq_transpose (U : ℝ → ℝ → Fin 3 → ℝ) (r θ : ℝ) :
    gradientSph U r θ = (sphericalGradientMatrix U r θ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gradientSph, sphericalGradientMatrix, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cot_eq_cos_div_sin] <;>
    ring

/-- **Appendix D, `∇_sph Ũ` is the gradient.** For a field with components `U(r, θ)` that are
`C¹` at `(r, θ)`, with `r > 0` and `0 < θ < π`: the entry `(i, j)` of the printed matrix is the
component `j` of the derivative of the field in the direction `i` of the spherical frame. -/
theorem fderiv_eq_gradientSph {U : ℝ → ℝ → Fin 3 → ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 π)
    (hU : ContDiffAt ℝ 1 (Function.uncurry U) (r, θ)) (i j : Fin 3) :
    ⟪frame θ φ j, fderiv ℝ (axisymmetricField U) (point r θ φ) (frame θ φ i)⟫ =
      gradientSph U r θ i j := by
  rw [frame_fderiv_axisymmetricField hr hθ hU, gradientSph_eq_transpose,
    Matrix.transpose_apply]

/-- **The term `Ũ · ∇_sph Ũ` of (5.6).** For two fields with components `A` and `U`, the second
`C¹` at `(r, θ)`, the frame components of the transport term `(A·∇)U` are `A ᵥ* ∇_sph U`: the
component `j` is `∑ᵢ Aᵢ (∇_sph U)ᵢⱼ`, the direction index of the printed matrix is contracted with
the transporting field. The authors' code contracts the same index (`mul_A_gradB_local`). -/
theorem advectiveDerivative_eq_vecMul_gradientSph {A U : ℝ → ℝ → Fin 3 → ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 π) (hU : ContDiffAt ℝ 1 (Function.uncurry U) (r, θ)) :
    frameCoords (point r θ φ)
        (PDE.advectiveDerivative (axisymmetricField A) (axisymmetricField U) (point r θ φ)) =
      A r θ ᵥ* gradientSph U r θ := by
  rw [PDE.advectiveDerivative, axisymmetricField_point A hr hθ φ,
    frameCoords_clm_frameVector hr hθ φ]
  funext k
  simp only [fderiv_eq_gradientSph hr hθ hU, Matrix.vecMul_apply_eq_sum]

/-- **Appendix D, third display (p. 74): `Δ_sph Ũ`.** "`(ΔŨ_r - 2Ũ_r/r² - 2∂_θŨ_θ/r² -
2Ũ_θ cot θ/r², ΔŨ_θ + 2∂_θŨ_r/r² - Ũ_θ/(r² sin² θ), ΔŨ_φ - Ũ_φ/(r² sin² θ))`", with `Δ` the
scalar `Δ_sph` of the first display. -/
def vectorLaplacianSph (U : ℝ → ℝ → Fin 3 → ℝ) (r θ : ℝ) : Fin 3 → ℝ :=
  ![laplacianSph (fun s t ↦ U s t 0) r θ - 2 * U r θ 0 / r ^ 2 -
      2 * deriv (fun t ↦ U r t 1) θ / r ^ 2 - 2 * U r θ 1 * cot θ / r ^ 2,
    laplacianSph (fun s t ↦ U s t 1) r θ + 2 * deriv (fun t ↦ U r t 0) θ / r ^ 2 -
      U r θ 1 / (r ^ 2 * sin θ ^ 2),
    laplacianSph (fun s t ↦ U s t 2) r θ - U r θ 2 / (r ^ 2 * sin θ ^ 2)]

/-- **Appendix D, `Δ_sph Ũ` is the vector Laplacian.** For a field with components `U(r, θ)`
that are `C²` at `(r, θ)`, with `r > 0` and `0 < θ < π`, the frame components of the Cartesian
Laplacian of the field are the printed `Δ_sph Ũ`. This is `frame_laplacian_axisymmetricField`;
the term `(2/(r² sin θ)) ∂_θ(sin θ Ũ_θ)` of PDEAtlas is expanded by the product rule. -/
theorem laplacian_eq_vectorLaplacianSph {U : ℝ → ℝ → Fin 3 → ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 π) (hU : ContDiffAt ℝ 2 (Function.uncurry U) (r, θ)) :
    frameCoords (point r θ φ) (PDE.laplacian (axisymmetricField U) (point r θ φ)) =
      vectorLaplacianSph U r θ := by
  have hs := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hU1 : ContDiffAt ℝ 1 (Function.uncurry U) (r, θ) := hU.of_le (by norm_num)
  have hL (k : Fin 3) : laplacianSph (fun s t ↦ U s t k) r θ =
      sphericalLaplacian (fun s t ↦ U s t k) r θ :=
    laplacianSph_eq_sphericalLaplacian (f := fun s t ↦ U s t k) hr.ne' hs (contDiffAt_pi.mp hU k)
  have hprod : deriv (fun t ↦ sin t * U r t 1) θ =
      cos θ * U r θ 1 + sin θ * deriv (fun t ↦ U r t 1) θ := by
    rw [deriv_fun_mul Real.differentiableAt_sin (differentiableAt_polarSection_apply hU1 1),
      Real.deriv_sin]
  rw [frame_laplacian_axisymmetricField hr hθ hU, hprod]
  ext k
  fin_cases k <;>
    simp only [vectorLaplacianSph, hL, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, cot_eq_cos_div_sin] <;>
    first
      | ring1
      | linear_combination (-2 * deriv (fun t ↦ U r t 1) θ * r⁻¹ ^ 2) * mul_inv_cancel₀ hs

/-- **Appendix D, fourth display (p. 74): `∇_sph P̃`.** "`(∂_r P̃, r⁻¹ ∂_θ P̃, 0)`". -/
def pressureGradientSph (P : ℝ → ℝ → ℝ) (r θ : ℝ) : Fin 3 → ℝ :=
  ![deriv (fun s ↦ P s θ) r, 1 / r * deriv (fun t ↦ P r t) θ, 0]

/-- **Appendix D, `∇_sph P̃` is the gradient of the pressure.** For a function `P(r, θ)` that is
`C¹` at `(r, θ)`, with `r > 0` and `0 < θ < π`, the frame components of the Cartesian gradient of
the axisymmetric function are the printed `∇_sph P̃`. This is
`frame_gradient_axisymmetricFunction`. -/
theorem gradient_eq_pressureGradientSph {P : ℝ → ℝ → ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 π)
    (hP : ContDiffAt ℝ 1 (Function.uncurry P) (r, θ)) :
    frameCoords (point r θ φ) (gradient (axisymmetricFunction P) (point r θ φ)) =
      pressureGradientSph P r θ := by
  rw [frame_gradient_axisymmetricFunction hr hθ hP]
  ext k
  fin_cases k <;>
    simp only [pressureGradientSph, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
  ring

/-- **Appendix D, fifth display (p. 74): `div_sph Ũ`.** "`r⁻² ∂_r(r² Ũ_r) +
(r sin θ)⁻¹ ∂_θ(Ũ_θ sin θ)`". -/
def divergenceSph (U : ℝ → ℝ → Fin 3 → ℝ) (r θ : ℝ) : ℝ :=
  1 / r ^ 2 * deriv (fun s ↦ s ^ 2 * U s θ 0) r +
    1 / (r * sin θ) * deriv (fun t ↦ U r t 1 * sin t) θ

/-- The cancellations behind `divergenceSph_eq_trace`. -/
private theorem divergenceSph_algebra {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (c u0 a0 u1 d1 : ℝ) :
    1 / r ^ 2 * (2 * r * u0 + r ^ 2 * a0) + 1 / (r * s) * (d1 * s + u1 * c) =
      a0 + (1 / r * d1 + u0 / r) + (u1 * (c / s) / r + u0 / r) := by
  have h1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  have h2 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  linear_combination (a0 * r * r⁻¹ + 2 * r⁻¹ * u0 + a0) * h1 + (d1 * r⁻¹) * h2

/-- The printed `div_sph Ũ` is the trace of the printed `∇_sph Ũ`, at every point with `r ≠ 0`
and `sin θ ≠ 0` where the radial section of `Ũ_r` and the polar section of `Ũ_θ` are
differentiable. The proof is the product rule in `r` and in `θ`. -/
theorem divergenceSph_eq_trace {U : ℝ → ℝ → Fin 3 → ℝ} (hr : r ≠ 0) (hs : sin θ ≠ 0)
    (hrad : DifferentiableAt ℝ (fun s ↦ U s θ 0) r)
    (hpol : DifferentiableAt ℝ (fun t ↦ U r t 1) θ) :
    divergenceSph U r θ = (gradientSph U r θ).trace := by
  rw [divergenceSph, (hasDerivAt_sq_mul hrad.hasDerivAt).deriv,
    deriv_fun_mul hpol Real.differentiableAt_sin, Real.deriv_sin, Matrix.trace_fin_three]
  simp only [gradientSph, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, cot_eq_cos_div_sin]
  linear_combination divergenceSph_algebra hr hs (cos θ) (U r θ 0)
    (deriv (fun s ↦ U s θ 0) r) (U r θ 1) (deriv (fun t ↦ U r t 1) θ)

/-- **Appendix D, `div_sph Ũ` is the divergence.** For a field with components `U(r, θ)` that
are `C¹` at `(r, θ)`, with `r > 0` and `0 < θ < π`, the Cartesian divergence of the field is the
printed `div_sph Ũ`. The swirl `Ũ_φ` does not enter. This is
`divergence_axisymmetricField_point` and the product rule. -/
theorem divergence_eq_divergenceSph {U : ℝ → ℝ → Fin 3 → ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 π)
    (hU : ContDiffAt ℝ 1 (Function.uncurry U) (r, θ)) :
    PDE.divergence (axisymmetricField U) (point r θ φ) = divergenceSph U r θ := by
  rw [divergence_axisymmetricField_point hr hθ hU,
    divergenceSph_eq_trace hr.ne' (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
      (differentiableAt_radialSection_apply hU 0) (differentiableAt_polarSection_apply hU 1),
    Matrix.trace_fin_three]
  simp only [gradientSph, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, cot_eq_cos_div_sin]
  ring

/-! ### The variables of Section 5.5 -/

/-- **Section 5.5 (p. 52), the physical velocity of a hatted one.** "`Û(β, θ) =
Ũ(tan β, θ) / cos β`", read from right to left and with a scale `κ`: the components of the
physical field at the radius `κ tan β` are `cos β Û(β, θ)`. The paper has `κ = 1` in Appendix D;
with `r = tan β` the rescaled radius of Section 5.5, the physical radius is `κ r` (p. 53). -/
def unhat (κ : ℝ) (U : ℝ → ℝ → Fin 3 → ℝ) : ℝ → ℝ → Fin 3 → ℝ :=
  compactifiedProfile κ fun b t k ↦ cos b * U b t k

/-- **Section 5.5 (p. 52), the physical pressure of a hatted one.** "`P̂(β, θ) =
P̃(tan β, θ) / cos β`", read from right to left and with a scale `κ`: the physical function at
the radius `κ tan β` is `cos β P̂(β, θ)`. -/
def unhatScalar (κ : ℝ) (P : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  compactifiedProfile κ fun b t ↦ cos b * P b t

/-- **Section 5.5 (p. 52): `Û(β, θ) = Ũ(tan β, θ) / cos β`**, with a scale `κ`. -/
def hat (κ : ℝ) (U : ℝ → ℝ → Fin 3 → ℝ) (β θ : ℝ) : Fin 3 → ℝ :=
  fun k ↦ U (κ * tan β) θ k / cos β

/-- **Section 5.5 (p. 52): `P̂(β, θ) = P̃(tan β, θ) / cos β`**, with a scale `κ`. -/
def hatScalar (κ : ℝ) (P : ℝ → ℝ → ℝ) (β θ : ℝ) : ℝ :=
  P (κ * tan β) θ / cos β

/-- An angle in `(0, π/2)` lies in `(-π/2, π/2)`. -/
private theorem mem_Ioo_of_mem_Ioo_zero {β : ℝ} (hβ : β ∈ Ioo 0 (π / 2)) :
    β ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨by linarith [hβ.1, pi_pos], hβ.2⟩

/-- Every component function is the physical one of its hatted function: with
`Û = Ũ(κ tan β, θ) / cos β`, the function `cos β Û` at `β = arctan (r/κ)` is `Ũ(r, θ)`, for
every `r`. So the statements below, made for a given `Û`, cover every physical field. -/
theorem unhat_hat (hκ : κ ≠ 0) (U : ℝ → ℝ → Fin 3 → ℝ) : unhat κ (hat κ U) = U := by
  funext ρ t k
  have hc := (Real.cos_arctan_pos (ρ / κ)).ne'
  simp only [unhat, hat, compactifiedProfile]
  rw [tan_arctan, mul_div_cancel₀ ρ hκ, mul_div_cancel₀ _ hc]

/-- The hatted function of the physical one of `Û` is `Û`, for `β ∈ (-π/2, π/2)`. -/
theorem hat_unhat (hκ : κ ≠ 0) (hβ : β ∈ Ioo (-(π / 2)) (π / 2)) (U : ℝ → ℝ → Fin 3 → ℝ)
    (θ : ℝ) : hat κ (unhat κ U) β θ = U β θ := by
  funext k
  have hc := (cos_pos_of_mem_Ioo hβ).ne'
  simp only [hat, unhat, compactifiedProfile_mul_tan _ hκ hβ]
  rw [mul_div_cancel_left₀ _ hc]

/-- The physical pressure of the hatted pressure of `P̃` is `P̃`. -/
theorem unhatScalar_hatScalar (hκ : κ ≠ 0) (P : ℝ → ℝ → ℝ) :
    unhatScalar κ (hatScalar κ P) = P := by
  funext ρ t
  have hc := (Real.cos_arctan_pos (ρ / κ)).ne'
  simp only [unhatScalar, hatScalar, compactifiedProfile]
  rw [tan_arctan, mul_div_cancel₀ ρ hκ, mul_div_cancel₀ _ hc]

/-- At the radius `κ tan β` the physical velocity has the components `cos β Û(β, θ)`. -/
theorem unhat_mul_tan (hκ : 0 < κ) (hβ : β ∈ Ioo 0 (π / 2)) (U : ℝ → ℝ → Fin 3 → ℝ) (θ : ℝ) :
    unhat κ U (κ * tan β) θ = fun k ↦ cos β * U β θ k := by
  rw [unhat, compactifiedProfile_mul_tan _ hκ.ne' (mem_Ioo_of_mem_Ioo_zero hβ)]

/-- At the radius `κ tan β` the physical pressure is `cos β P̂(β, θ)`. -/
theorem unhatScalar_mul_tan (hκ : 0 < κ) (hβ : β ∈ Ioo 0 (π / 2)) (P : ℝ → ℝ → ℝ) (θ : ℝ) :
    unhatScalar κ P (κ * tan β) θ = cos β * P β θ := by
  rw [unhatScalar, compactifiedProfile_mul_tan _ hκ.ne' (mem_Ioo_of_mem_Ioo_zero hβ)]

/-- The product `cos β F(β, θ)` is as regular as `F`. -/
private theorem contDiffAt_cos_mul {n : WithTop ℕ∞} {F : ℝ → ℝ → ℝ} {β θ : ℝ}
    (hF : ContDiffAt ℝ n (Function.uncurry F) (β, θ)) :
    ContDiffAt ℝ n (Function.uncurry fun b t ↦ cos b * F b t) (β, θ) := by
  have hc : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ cos p.1) (β, θ) :=
    (Real.contDiff_cos.comp contDiff_fst).contDiffAt
  have h := hc.mul hF
  exact h

/-- The products `cos β U_k(β, θ)` are as regular as `U`. -/
private theorem contDiffAt_cos_mul_pi {n : WithTop ℕ∞} {U : ℝ → ℝ → Fin 3 → ℝ} {β θ : ℝ}
    (hU : ContDiffAt ℝ n (Function.uncurry U) (β, θ)) :
    ContDiffAt ℝ n (Function.uncurry fun b t k ↦ cos b * U b t k) (β, θ) :=
  contDiffAt_pi.mpr fun k ↦
    contDiffAt_cos_mul (F := fun b t ↦ U b t k) (contDiffAt_pi.mp hU k)

/-- The physical velocity is as regular at `(r, θ)` as the hatted one is at
`(arctan (r/κ), θ)`. -/
theorem contDiffAt_unhat_arctan {n : WithTop ℕ∞} {U : ℝ → ℝ → Fin 3 → ℝ}
    (hU : ContDiffAt ℝ n (Function.uncurry U) (arctan (r / κ), θ)) :
    ContDiffAt ℝ n (Function.uncurry (unhat κ U)) (r, θ) := by
  rw [unhat]
  exact contDiffAt_compactifiedProfile (contDiffAt_cos_mul_pi hU)

/-- The physical velocity is as regular at `(κ tan β, θ)` as the hatted one is at `(β, θ)`. -/
theorem contDiffAt_unhat {n : WithTop ℕ∞} {U : ℝ → ℝ → Fin 3 → ℝ} (hκ : 0 < κ)
    (hβ : β ∈ Ioo 0 (π / 2)) (hU : ContDiffAt ℝ n (Function.uncurry U) (β, θ)) :
    ContDiffAt ℝ n (Function.uncurry (unhat κ U)) (κ * tan β, θ) := by
  have hg : ContDiffAt ℝ n (Function.uncurry fun b t k ↦ cos b * U b t k) (β, θ) :=
    contDiffAt_cos_mul_pi hU
  rw [unhat]
  apply contDiffAt_compactifiedProfile
  rwa [arctan_mul_tan_div hκ.ne' (mem_Ioo_of_mem_Ioo_zero hβ)]

/-- The physical pressure is as regular at `(κ tan β, θ)` as the hatted one is at `(β, θ)`. -/
theorem contDiffAt_unhatScalar {n : WithTop ℕ∞} {P : ℝ → ℝ → ℝ} (hκ : 0 < κ)
    (hβ : β ∈ Ioo 0 (π / 2)) (hP : ContDiffAt ℝ n (Function.uncurry P) (β, θ)) :
    ContDiffAt ℝ n (Function.uncurry (unhatScalar κ P)) (κ * tan β, θ) := by
  have hg : ContDiffAt ℝ n (Function.uncurry fun b t ↦ cos b * P b t) (β, θ) :=
    contDiffAt_cos_mul hP
  rw [unhatScalar]
  apply contDiffAt_compactifiedProfile
  rwa [arctan_mul_tan_div hκ.ne' (mem_Ioo_of_mem_Ioo_zero hβ)]

/-- The radial derivative of a component of the physical velocity at `κ tan β`:
`(cos² β / κ) ∂_β (cos β Û_k)`, with the product rule applied. -/
theorem deriv_unhat {U : ℝ → ℝ → Fin 3 → ℝ} {k : Fin 3} (hκ : 0 < κ)
    (hβ : β ∈ Ioo 0 (π / 2)) (hU : DifferentiableAt ℝ (fun b ↦ U b θ k) β) :
    deriv (fun s ↦ unhat κ U s θ k) (κ * tan β) =
      cos β ^ 2 / κ * (-sin β * U β θ k + cos β * deriv (fun b ↦ U b θ k) β) := by
  have hd := hasDerivAt_cos_mul hU
  have h := deriv_compactifiedProfile_radial (g := fun b t ↦ cos b * U b t k) (θ := θ) hκ.ne'
    (mem_Ioo_of_mem_Ioo_zero hβ) hd.differentiableAt
  rw [hd.deriv, smul_eq_mul] at h
  exact h

/-! ### The five operators in `(β, θ)` -/

/-- **Appendix D, sixth display (p. 74): `∂̂_β f := sin β (cos β ∂_β f - sin β f)`.** -/
def hatDeriv (f : ℝ → ℝ → ℝ) (β θ : ℝ) : ℝ :=
  sin β * (cos β * deriv (fun b ↦ f b θ) β - sin β * f β θ)

/-- The factor `cos² β / sin β` in front of `∂̂_β f` cancels the factor `sin β` in it. -/
private theorem div_sin_mul_hatDeriv (hsb : sin β ≠ 0) (f : ℝ → ℝ → ℝ) (θ : ℝ) :
    cos β ^ 2 / sin β * hatDeriv f β θ =
      cos β ^ 2 * (cos β * deriv (fun b ↦ f b θ) β - sin β * f β θ) := by
  have h1 : sin β * (sin β)⁻¹ = 1 := mul_inv_cancel₀ hsb
  rw [hatDeriv]
  linear_combination
    (-cos β ^ 2 * f β θ * sin β + cos β ^ 3 * deriv (fun b ↦ f b θ) β) * h1

/-- **Appendix D, `∂̂_β` is the radial derivative.** For `f(β, θ)` with a differentiable section
in `β`, with `0 < β < π/2` and `κ > 0`: the radial derivative of the physical function
`cos β f` at the radius `κ tan β` is `κ⁻¹ (cos² β / sin β) ∂̂_β f`. This is the first row of
`∇̂_sph Û` and the first entry of `∇̂_sph P̂`. The proof is `∂_r = (cos² β / κ) ∂_β`
(`deriv_compactifiedProfile_radial`) and the product rule. -/
theorem deriv_unhatScalar {f : ℝ → ℝ → ℝ} (hκ : 0 < κ) (hβ : β ∈ Ioo 0 (π / 2))
    (hf : DifferentiableAt ℝ (fun b ↦ f b θ) β) :
    deriv (fun ρ ↦ unhatScalar κ f ρ θ) (κ * tan β) =
      κ⁻¹ * (cos β ^ 2 / sin β * hatDeriv f β θ) := by
  have hsb := (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
  have hd := hasDerivAt_cos_mul hf
  rw [unhatScalar, deriv_compactifiedProfile_radial (g := fun b t ↦ cos b * f b t) (θ := θ)
    hκ.ne' (mem_Ioo_of_mem_Ioo_zero hβ) hd.differentiableAt, hd.deriv,
    div_sin_mul_hatDeriv hsb, smul_eq_mul]
  ring

/-- **Appendix D, seventh display (p. 74): `∇̂_sph Û`.** The factor `cos² β / sin β` times the
matrix with the rows `(∂̂_β Û_r, ∂̂_β Û_θ, ∂̂_β Û_φ)`, `(∂_θ Û_r - Û_θ, ∂_θ Û_θ + Û_r, ∂_θ Û_φ)`
and `(-Û_φ, -Û_φ cot θ, Û_θ cot θ + Û_r)`. -/
def hatGradient (U : ℝ → ℝ → Fin 3 → ℝ) (β θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (cos β ^ 2 / sin β) •
    !![hatDeriv (fun b t ↦ U b t 0) β θ, hatDeriv (fun b t ↦ U b t 1) β θ,
        hatDeriv (fun b t ↦ U b t 2) β θ;
      deriv (fun t ↦ U β t 0) θ - U β θ 1, deriv (fun t ↦ U β t 1) θ + U β θ 0,
        deriv (fun t ↦ U β t 2) θ;
      -U β θ 2, -U β θ 2 * cot θ, U β θ 1 * cot θ + U β θ 0]

/-- **"The hatted operators are the tilded operators after the change of variables" (p. 52),
for the gradient.** For `Û` that is `C¹` at `(β, θ)`, with `0 < β < π/2` and `κ > 0`: the printed
`∇_sph` of the physical components `cos β Û` at the radius `κ tan β` is `κ⁻¹ ∇̂_sph Û`. The proof
is `sphericalGradientMatrix_compactifiedProfile` and the product rule with `cos β`. -/
theorem gradientSph_unhat {U : ℝ → ℝ → Fin 3 → ℝ} (hκ : 0 < κ) (hβ : β ∈ Ioo 0 (π / 2))
    (hU : ContDiffAt ℝ 1 (Function.uncurry U) (β, θ)) :
    gradientSph (unhat κ U) (κ * tan β) θ = κ⁻¹ • hatGradient U β θ := by
  have hsb := (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
  have hrad (k : Fin 3) : deriv (fun b ↦ cos b * U b θ k) β =
      -sin β * U β θ k + cos β * deriv (fun b ↦ U b θ k) β :=
    (hasDerivAt_cos_mul (differentiableAt_radialSection_apply hU k)).deriv
  have hpol (k : Fin 3) : deriv (fun t ↦ cos β * U β t k) θ =
      cos β * deriv (fun t ↦ U β t k) θ :=
    deriv_const_mul_field (cos β)
  have hD (k : Fin 3) : cos β ^ 2 / sin β * hatDeriv (fun b t ↦ U b t k) β θ =
      cos β ^ 2 * (cos β * deriv (fun b ↦ U b θ k) β - sin β * U β θ k) :=
    div_sin_mul_hatDeriv hsb (fun b t ↦ U b t k) θ
  rw [gradientSph_eq_transpose, unhat,
    sphericalGradientMatrix_compactifiedProfile hκ hβ (contDiffAt_cos_mul_pi hU)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, compactifiedGradientMatrix, hatGradient,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hrad, hpol, hD, cot_eq_cos_div_sin] <;>
    ring

/-- **Appendix D, `∇̂_sph Û` is the gradient in the variables of Section 5.5.** For `Û` that is
`C¹` at `(β, θ)`, with `0 < β < π/2`, `0 < θ < π` and `κ > 0`: at the point of radius `κ tan β`
the component `j` of the derivative of the physical field in the direction `i` of the frame is
`κ⁻¹ (∇̂_sph Û)ᵢⱼ`. -/
theorem fderiv_unhat_eq_hatGradient {U : ℝ → ℝ → Fin 3 → ℝ} (hκ : 0 < κ)
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hU : ContDiffAt ℝ 1 (Function.uncurry U) (β, θ)) (i j : Fin 3) :
    ⟪frame θ φ j, fderiv ℝ (axisymmetricField (unhat κ U)) (point (κ * tan β) θ φ)
        (frame θ φ i)⟫ = κ⁻¹ * hatGradient U β θ i j := by
  rw [fderiv_eq_gradientSph (mul_tan_pos hκ hβ) hθ (contDiffAt_unhat hκ hβ hU),
    gradientSph_unhat hκ hβ hU, Matrix.smul_apply, smul_eq_mul]

/-- **Appendix D, eighth display (p. 74), first line: the scalar part of `Δ̂_sph`.**
"`cot² β cos β (cot θ ∂_θ Û + ¼ (2 sin 4β ∂_β Û + sin² 2β (∂_ββ Û - 3Û)) + ∂_θθ Û)`", applied to
one component. It is the hatted form of the scalar Laplacian `Δ_sph (cos β f)`. -/
def hatLaplacianScalar (f : ℝ → ℝ → ℝ) (β θ : ℝ) : ℝ :=
  cot β ^ 2 * cos β *
    (cot θ * deriv (fun t ↦ f β t) θ +
      1 / 4 * (2 * sin (4 * β) * deriv (fun b ↦ f b θ) β +
        sin (2 * β) ^ 2 * (deriv (deriv fun b ↦ f b θ) β - 3 * f β θ)) +
      deriv (deriv fun t ↦ f β t) θ)

/-- **Appendix D, eighth display (p. 74): `Δ̂_sph Û`.** The scalar part applied to each
component, plus "`cot² β cos β (-2Û_r - 2(cot θ Û_θ + ∂_θ Û_θ), 2∂_θ Û_r - Û_θ/sin² θ,
-Û_φ/sin² θ)`". -/
def hatLaplacian (U : ℝ → ℝ → Fin 3 → ℝ) (β θ : ℝ) : Fin 3 → ℝ :=
  ![hatLaplacianScalar (fun b t ↦ U b t 0) β θ +
      cot β ^ 2 * cos β * (-2 * U β θ 0 - 2 * (cot θ * U β θ 1 + deriv (fun t ↦ U β t 1) θ)),
    hatLaplacianScalar (fun b t ↦ U b t 1) β θ +
      cot β ^ 2 * cos β * (2 * deriv (fun t ↦ U β t 0) θ - U β θ 1 / sin θ ^ 2),
    hatLaplacianScalar (fun b t ↦ U b t 2) β θ +
      cot β ^ 2 * cos β * (-(U β θ 2 / sin θ ^ 2))]

/-- The identity behind `compactifiedSphericalLaplacian_cos_mul`, with `sb`, `cb` for
`sin β`, `cos β`, the double angles written out, and letters for the derivatives. -/
private theorem hatLaplacianScalar_algebra {sb cb : ℝ} (hsb : sb ≠ 0)
    (hb : sb ^ 2 + cb ^ 2 = 1) (k st ct F Fb Fbb Ft Ftt : ℝ) :
    (cb / k) ^ 2 * (cb ^ 2 * (-cb * F - 2 * sb * Fb + cb * Fbb) +
        2 * cb ^ 3 / sb * (-sb * F + cb * Fb) +
        (sb ^ 2)⁻¹ * (cb * Ftt + ct / st * (cb * Ft))) =
      (k ^ 2)⁻¹ * ((cb / sb) ^ 2 * cb * (ct / st * Ft +
        1 / 4 * (2 * (2 * (2 * sb * cb) * (2 * cb ^ 2 - 1)) * Fb +
          (2 * sb * cb) ^ 2 * (Fbb - 3 * F)) + Ftt)) := by
  have h1 : sb * sb⁻¹ = 1 := mul_inv_cancel₀ hsb
  linear_combination (3 * F * cb ^ 5 * k⁻¹ ^ 2 * sb * sb⁻¹ - 4 * Fb * cb ^ 6 * k⁻¹ ^ 2 * sb⁻¹ -
    Fbb * cb ^ 5 * k⁻¹ ^ 2 * sb * sb⁻¹ + F * cb ^ 5 * k⁻¹ ^ 2 + 2 * Fb * cb ^ 4 * k⁻¹ ^ 2 * sb +
    2 * Fb * cb ^ 4 * k⁻¹ ^ 2 * sb⁻¹ - Fbb * cb ^ 5 * k⁻¹ ^ 2) * h1 +
    (-2 * Fb * cb ^ 4 * k⁻¹ ^ 2 * sb⁻¹) * hb

/-- The spherical Laplacian of PDEAtlas in the variable `β`, applied to `cos β F`, is `κ⁻²` times
the printed scalar part of `Δ̂_sph`, at every point with `sin β ≠ 0` where `F` is `C²`. The proof
is the product rule with `cos β`, twice in `β`, the double angle formulas and
`sin² β + cos² β = 1`. -/
theorem compactifiedSphericalLaplacian_cos_mul {F : ℝ → ℝ → ℝ} (hsb : sin β ≠ 0)
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (β, θ)) :
    compactifiedSphericalLaplacian κ (fun b t ↦ cos b * F b t) β θ =
      (κ ^ 2)⁻¹ * hatLaplacianScalar F β θ := by
  have hrad := contDiffAt_radialSection hF
  have h4 : sin (4 * β) = 2 * sin (2 * β) * cos (2 * β) := by
    rw [show (4 : ℝ) * β = 2 * (2 * β) by ring, Real.sin_two_mul]
  rw [compactifiedSphericalLaplacian, hatLaplacianScalar, deriv_deriv_cos_mul hrad,
    (hasDerivAt_cos_mul (hrad.differentiableAt (by norm_num))).deriv,
    deriv_deriv_const_mul (cos β) (fun t ↦ F β t) θ, deriv_const_mul_field (cos β)]
  simp only [smul_eq_mul, cot_eq_cos_div_sin, h4, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination hatLaplacianScalar_algebra hsb (Real.sin_sq_add_cos_sq β) κ (sin θ)
    (cos θ) (F β θ) (deriv (fun b ↦ F b θ) β) (deriv (deriv fun b ↦ F b θ) β)
    (deriv (fun t ↦ F β t) θ) (deriv (deriv fun t ↦ F β t) θ)

/-- **Appendix D, the scalar part of `Δ̂_sph` is the Laplacian of `cos β f`.** For `f(β, θ)` that
is `C²` at `(β, θ)`, with `0 < β < π/2`, `0 < θ < π` and `κ > 0`: the Cartesian Laplacian of the
axisymmetric function with physical profile `cos β f` at the point of radius `κ tan β` is `κ⁻²`
times the printed scalar operator. -/
theorem laplacian_unhatScalar_eq_hatLaplacianScalar {f : ℝ → ℝ → ℝ} (hκ : 0 < κ)
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (β, θ)) :
    PDE.laplacian (axisymmetricFunction (unhatScalar κ f)) (point (κ * tan β) θ φ) =
      (κ ^ 2)⁻¹ * hatLaplacianScalar f β θ := by
  have hsb := (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
  rw [unhatScalar, laplacian_axisymmetricFunction_compactifiedProfile hκ hβ hθ
    (contDiffAt_cos_mul hf), compactifiedSphericalLaplacian_cos_mul hsb hf]

/-- **Appendix D, `Δ̂_sph Û` is the vector Laplacian in the variables of Section 5.5.** For `Û`
that is `C²` at `(β, θ)`, with `0 < β < π/2`, `0 < θ < π` and `κ > 0`: at the point of radius
`κ tan β` the frame components of the Cartesian Laplacian of the physical field are
`κ⁻² Δ̂_sph Û`. This is `frame_laplacian_axisymmetricField_compactifiedProfile` for the profile
`cos β Û`, with `compactifiedSphericalLaplacian_cos_mul` for the scalar part. -/
theorem laplacian_unhat_eq_hatLaplacian {U : ℝ → ℝ → Fin 3 → ℝ} (hκ : 0 < κ)
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hU : ContDiffAt ℝ 2 (Function.uncurry U) (β, θ)) :
    frameCoords (point (κ * tan β) θ φ)
        (PDE.laplacian (axisymmetricField (unhat κ U)) (point (κ * tan β) θ φ)) =
      (κ ^ 2)⁻¹ • hatLaplacian U β θ := by
  have hsb := (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
  have hsθ := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hU1 : ContDiffAt ℝ 1 (Function.uncurry U) (β, θ) := hU.of_le (by norm_num)
  have hL (k : Fin 3) : compactifiedSphericalLaplacian κ (fun b t ↦ cos b * U b t k) β θ =
      (κ ^ 2)⁻¹ * hatLaplacianScalar (fun b t ↦ U b t k) β θ :=
    compactifiedSphericalLaplacian_cos_mul (F := fun b t ↦ U b t k) hsb (contDiffAt_pi.mp hU k)
  have hp0 : deriv (fun t ↦ cos β * U β t 0) θ = cos β * deriv (fun t ↦ U β t 0) θ :=
    deriv_const_mul_field (cos β)
  have hp1 : deriv (fun t ↦ sin t * (cos β * U β t 1)) θ =
      cos θ * (cos β * U β θ 1) + sin θ * (cos β * deriv (fun t ↦ U β t 1) θ) := by
    rw [deriv_fun_mul Real.differentiableAt_sin
      ((differentiableAt_polarSection_apply hU1 1).const_mul (cos β)), Real.deriv_sin,
      deriv_const_mul_field (cos β)]
  rw [unhat, frame_laplacian_axisymmetricField_compactifiedProfile hκ hβ hθ
    (contDiffAt_cos_mul_pi hU), hp0, hp1]
  ext k
  fin_cases k <;>
    simp only [hatLaplacian, hL, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cot_eq_cos_div_sin] <;>
    first
      | ring1
      | linear_combination
          (-2 * cos β ^ 3 * deriv (fun t ↦ U β t 1) θ * κ⁻¹ ^ 2 * (sin β)⁻¹ ^ 2) *
            mul_inv_cancel₀ hsθ

/-- **"The hatted operators are the tilded operators after the change of variables" (p. 52),
for the vector Laplacian.** The printed `Δ_sph` of the physical components `cos β Û` at the
radius `κ tan β` is `κ⁻² Δ̂_sph Û`. Both sides are the frame components of the same Cartesian
Laplacian. -/
theorem vectorLaplacianSph_unhat {U : ℝ → ℝ → Fin 3 → ℝ} (hκ : 0 < κ)
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hU : ContDiffAt ℝ 2 (Function.uncurry U) (β, θ)) :
    vectorLaplacianSph (unhat κ U) (κ * tan β) θ = (κ ^ 2)⁻¹ • hatLaplacian U β θ :=
  (laplacian_eq_vectorLaplacianSph (φ := 0) (mul_tan_pos hκ hβ) hθ
    (contDiffAt_unhat hκ hβ hU)).symm.trans (laplacian_unhat_eq_hatLaplacian hκ hβ hθ hU)

/-- **Appendix D, ninth display (p. 74): `∇̂_sph P̂ := (cos² β / sin β)(∂̂_β P̂, ∂_θ P̂, 0)`.** -/
def hatPressureGradient (P : ℝ → ℝ → ℝ) (β θ : ℝ) : Fin 3 → ℝ :=
  (cos β ^ 2 / sin β) • ![hatDeriv P β θ, deriv (fun t ↦ P β t) θ, 0]

/-- **Appendix D, `∇̂_sph P̂` is the pressure gradient in the variables of Section 5.5.** For
`P̂` that is `C¹` at `(β, θ)`, with `0 < β < π/2`, `0 < θ < π` and `κ > 0`: at the point of
radius `κ tan β` the frame components of the Cartesian gradient of the physical pressure
`cos β P̂` are `κ⁻¹ ∇̂_sph P̂`. This is `frame_gradient_axisymmetricFunction_compactifiedProfile`
and the product rule with `cos β`. -/
theorem gradient_unhatScalar_eq_hatPressureGradient {P : ℝ → ℝ → ℝ} (hκ : 0 < κ)
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hP : ContDiffAt ℝ 1 (Function.uncurry P) (β, θ)) :
    frameCoords (point (κ * tan β) θ φ)
        (gradient (axisymmetricFunction (unhatScalar κ P)) (point (κ * tan β) θ φ)) =
      κ⁻¹ • hatPressureGradient P β θ := by
  have hsb := (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
  have hd := hasDerivAt_cos_mul ((contDiffAt_radialSection hP).differentiableAt (by norm_num))
  have hpol : deriv (fun t ↦ cos β * P β t) θ = cos β * deriv (fun t ↦ P β t) θ :=
    deriv_const_mul_field (cos β)
  rw [unhatScalar, frame_gradient_axisymmetricFunction_compactifiedProfile hκ hβ hθ
    (contDiffAt_cos_mul hP), hd.deriv, hpol]
  ext k
  fin_cases k <;>
    simp only [hatPressureGradient, div_sin_mul_hatDeriv hsb, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    ring

/-- **"The hatted operators are the tilded operators after the change of variables" (p. 52),
for the pressure gradient**: "for example, `∇̃_sph f = ∇_sph (cos β f)`". The printed `∇_sph` of
the physical pressure `cos β P̂` at the radius `κ tan β` is `κ⁻¹ ∇̂_sph P̂`. -/
theorem pressureGradientSph_unhatScalar {P : ℝ → ℝ → ℝ} (hκ : 0 < κ)
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hP : ContDiffAt ℝ 1 (Function.uncurry P) (β, θ)) :
    pressureGradientSph (unhatScalar κ P) (κ * tan β) θ = κ⁻¹ • hatPressureGradient P β θ :=
  (gradient_eq_pressureGradientSph (φ := 0) (mul_tan_pos hκ hβ) hθ
    (contDiffAt_unhatScalar hκ hβ hP)).symm.trans
    (gradient_unhatScalar_eq_hatPressureGradient hκ hβ hθ hP)

/-- **Appendix D, tenth display (p. 74): `d̂iv_sph Û`.** "`(cos² β / sin β)(½ sin 2β ∂_β Û_r +
½ (3 + cos 2β) Û_r + (sin θ)⁻¹ ∂_θ(Û_θ sin θ))`". -/
def hatDivergence (U : ℝ → ℝ → Fin 3 → ℝ) (β θ : ℝ) : ℝ :=
  cos β ^ 2 / sin β *
    (1 / 2 * sin (2 * β) * deriv (fun b ↦ U b θ 0) β + 1 / 2 * (3 + cos (2 * β)) * U β θ 0 +
      1 / sin θ * deriv (fun t ↦ U β t 1 * sin t) θ)

/-- The identity behind `divergenceSph_unhat`, with `sb`, `cb` for `sin β`, `cos β`, `st`, `ct`
for `sin θ`, `cos θ`, the double angles written out, and letters for the derivatives. -/
private theorem hatDivergence_algebra {sb st cb : ℝ} (hsb : sb ≠ 0) (hst : st ≠ 0)
    (hb : sb ^ 2 + cb ^ 2 = 1) (k ct u0 a0 u1 d1 : ℝ) :
    k⁻¹ * (cb ^ 2 * (cb * a0 - sb * u0)) + k⁻¹ * (cb ^ 2 / sb * (d1 + u0)) +
        k⁻¹ * (cb ^ 2 / sb * (u1 * (ct / st) + u0)) =
      k⁻¹ * (cb ^ 2 / sb * (1 / 2 * (2 * sb * cb) * a0 +
        1 / 2 * (3 + (2 * cb ^ 2 - 1)) * u0 + 1 / st * (d1 * st + u1 * ct))) := by
  have h1 : sb * sb⁻¹ = 1 := mul_inv_cancel₀ hsb
  have h2 : st * st⁻¹ = 1 := mul_inv_cancel₀ hst
  linear_combination (-a0 * cb ^ 3 * k⁻¹ + cb ^ 2 * k⁻¹ * sb * u0) * h1 +
    (-cb ^ 2 * d1 * k⁻¹ * sb⁻¹) * h2 + (-cb ^ 2 * k⁻¹ * sb⁻¹ * u0) * hb

/-- **"The hatted operators are the tilded operators after the change of variables" (p. 52),
for the divergence.** For `Û` that is `C¹` at `(β, θ)`, with `0 < β < π/2`, `0 < θ < π` and
`κ > 0`: the printed `div_sph` of the physical components `cos β Û` at the radius `κ tan β` is
`κ⁻¹ d̂iv_sph Û`. The proof takes the trace of `gradientSph_unhat`; the coefficient
`½ (3 + cos 2β)` is `1 + cos² β`. -/
theorem divergenceSph_unhat {U : ℝ → ℝ → Fin 3 → ℝ} (hκ : 0 < κ) (hβ : β ∈ Ioo 0 (π / 2))
    (hθ : θ ∈ Ioo 0 π) (hU : ContDiffAt ℝ 1 (Function.uncurry U) (β, θ)) :
    divergenceSph (unhat κ U) (κ * tan β) θ = κ⁻¹ * hatDivergence U β θ := by
  have hsb := (sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])).ne'
  have hsθ := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hf := contDiffAt_unhat hκ hβ hU
  have hprod : deriv (fun t ↦ U β t 1 * sin t) θ =
      deriv (fun t ↦ U β t 1) θ * sin θ + U β θ 1 * cos θ := by
    rw [deriv_fun_mul (differentiableAt_polarSection_apply hU 1) Real.differentiableAt_sin,
      Real.deriv_sin]
  rw [divergenceSph_eq_trace (mul_tan_pos hκ hβ).ne' hsθ
    (differentiableAt_radialSection_apply hf 0) (differentiableAt_polarSection_apply hf 1),
    gradientSph_unhat hκ hβ hU, Matrix.trace_fin_three]
  simp only [Matrix.smul_apply, smul_eq_mul, hatGradient, hatDivergence, hprod,
    div_sin_mul_hatDeriv hsb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, cot_eq_cos_div_sin,
    Real.sin_two_mul, Real.cos_two_mul]
  linear_combination hatDivergence_algebra hsb hsθ (Real.sin_sq_add_cos_sq β) κ (cos θ)
    (U β θ 0) (deriv (fun b ↦ U b θ 0) β) (U β θ 1) (deriv (fun t ↦ U β t 1) θ)

/-- **Appendix D, `d̂iv_sph Û` is the divergence in the variables of Section 5.5.** For `Û` that
is `C¹` at `(β, θ)`, with `0 < β < π/2`, `0 < θ < π` and `κ > 0`: at the point of radius
`κ tan β` the Cartesian divergence of the physical field is `κ⁻¹ d̂iv_sph Û`. -/
theorem divergence_unhat_eq_hatDivergence {U : ℝ → ℝ → Fin 3 → ℝ} (hκ : 0 < κ)
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hU : ContDiffAt ℝ 1 (Function.uncurry U) (β, θ)) :
    PDE.divergence (axisymmetricField (unhat κ U)) (point (κ * tan β) θ φ) =
      κ⁻¹ * hatDivergence U β θ := by
  rw [divergence_eq_divergenceSph (mul_tan_pos hκ hβ) hθ (contDiffAt_unhat hκ hβ hU),
    divergenceSph_unhat hκ hβ hθ hU]

/-! ### The printed case `r = tan β` -/

/-- **Appendix D as printed, `∂̂_β`:** with `r = tan β`, `∂_r (cos β f) = (cos² β / sin β) ∂̂_β f`.
This is `deriv_unhatScalar` at `κ = 1`. -/
theorem deriv_unhatScalar_tan {f : ℝ → ℝ → ℝ} (hβ : β ∈ Ioo 0 (π / 2))
    (hf : DifferentiableAt ℝ (fun b ↦ f b θ) β) :
    deriv (fun ρ ↦ unhatScalar 1 f ρ θ) (tan β) = cos β ^ 2 / sin β * hatDeriv f β θ := by
  have h := deriv_unhatScalar (κ := 1) one_pos hβ hf
  rw [one_mul, inv_one, one_mul] at h
  exact h

/-- **Appendix D as printed, `∇̂_sph Û`:** with `r = tan β` and `Ũ = cos β Û`, the component `j`
of the derivative of the field in the direction `i` is `(∇̂_sph Û)ᵢⱼ`. This is
`fderiv_unhat_eq_hatGradient` at `κ = 1`. -/
theorem fderiv_unhat_eq_hatGradient_tan {U : ℝ → ℝ → Fin 3 → ℝ} (hβ : β ∈ Ioo 0 (π / 2))
    (hθ : θ ∈ Ioo 0 π) (hU : ContDiffAt ℝ 1 (Function.uncurry U) (β, θ)) (i j : Fin 3) :
    ⟪frame θ φ j, fderiv ℝ (axisymmetricField (unhat 1 U)) (point (tan β) θ φ)
        (frame θ φ i)⟫ = hatGradient U β θ i j := by
  have h := fderiv_unhat_eq_hatGradient (φ := φ) (κ := 1) one_pos hβ hθ hU i j
  rw [one_mul, inv_one, one_mul] at h
  exact h

/-- **Appendix D as printed, the scalar part of `Δ̂_sph`:** with `r = tan β`, the Laplacian of
`cos β f` is the printed scalar operator. This is
`laplacian_unhatScalar_eq_hatLaplacianScalar` at `κ = 1`. -/
theorem laplacian_unhatScalar_eq_hatLaplacianScalar_tan {f : ℝ → ℝ → ℝ}
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (β, θ)) :
    PDE.laplacian (axisymmetricFunction (unhatScalar 1 f)) (point (tan β) θ φ) =
      hatLaplacianScalar f β θ := by
  have h := laplacian_unhatScalar_eq_hatLaplacianScalar (φ := φ) (κ := 1) one_pos hβ hθ hf
  rw [one_mul, one_pow, inv_one, one_mul] at h
  exact h

/-- **Appendix D as printed, `Δ̂_sph Û`:** with `r = tan β` and `Ũ = cos β Û`, the frame
components of the Laplacian of the field are `Δ̂_sph Û`. This is
`laplacian_unhat_eq_hatLaplacian` at `κ = 1`. -/
theorem laplacian_unhat_eq_hatLaplacian_tan {U : ℝ → ℝ → Fin 3 → ℝ} (hβ : β ∈ Ioo 0 (π / 2))
    (hθ : θ ∈ Ioo 0 π) (hU : ContDiffAt ℝ 2 (Function.uncurry U) (β, θ)) :
    frameCoords (point (tan β) θ φ)
        (PDE.laplacian (axisymmetricField (unhat 1 U)) (point (tan β) θ φ)) =
      hatLaplacian U β θ := by
  have h := laplacian_unhat_eq_hatLaplacian (φ := φ) (κ := 1) one_pos hβ hθ hU
  rw [one_mul, one_pow, inv_one, one_smul] at h
  exact h

/-- **Appendix D as printed, `∇̂_sph P̂`:** with `r = tan β` and `P̃ = cos β P̂`, the frame
components of the gradient of the pressure are `∇̂_sph P̂`. This is
`gradient_unhatScalar_eq_hatPressureGradient` at `κ = 1`. -/
theorem gradient_unhatScalar_eq_hatPressureGradient_tan {P : ℝ → ℝ → ℝ}
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hP : ContDiffAt ℝ 1 (Function.uncurry P) (β, θ)) :
    frameCoords (point (tan β) θ φ)
        (gradient (axisymmetricFunction (unhatScalar 1 P)) (point (tan β) θ φ)) =
      hatPressureGradient P β θ := by
  have h := gradient_unhatScalar_eq_hatPressureGradient (φ := φ) (κ := 1) one_pos hβ hθ hP
  rw [one_mul, inv_one, one_smul] at h
  exact h

/-- **Appendix D as printed, `d̂iv_sph Û`:** with `r = tan β` and `Ũ = cos β Û`, the divergence
of the field is `d̂iv_sph Û`. This is `divergence_unhat_eq_hatDivergence` at `κ = 1`. -/
theorem divergence_unhat_eq_hatDivergence_tan {U : ℝ → ℝ → Fin 3 → ℝ}
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hU : ContDiffAt ℝ 1 (Function.uncurry U) (β, θ)) :
    PDE.divergence (axisymmetricField (unhat 1 U)) (point (tan β) θ φ) =
      hatDivergence U β θ := by
  have h := divergence_unhat_eq_hatDivergence (φ := φ) (κ := 1) one_pos hβ hθ hU
  rw [one_mul, inv_one, one_mul] at h
  exact h

end NavierStokes.Nonuniqueness.Exact.Construction
