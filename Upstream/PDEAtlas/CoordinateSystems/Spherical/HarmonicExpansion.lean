/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Legendre.ZonalCalculus
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.FrameComponents
public import PDE.CoordinateSystems.Spherical.AxisymmetricField
public import PDE.CoordinateSystems.Radial
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Order.Filter.Finite

/-!
# Gradient, divergence and Laplacian of expansions in axisymmetric harmonics

## Motivation

An axisymmetric function is expanded as `∑ a_i (r) S_{d i} (θ)` and an axisymmetric vector field
as `∑ (uY_i (r) Y + uX_i (r) X + uZ_i (r) Z)` in the vector harmonics `Y_l = S_l e_r`,
`X_l = S_l' e_θ`, `Z_l = S_l' e_φ`. What are the gradient, the divergence and the Laplacian of
such an expansion, mode by mode?

## The idea

In the spherical frame the operators are known for every axisymmetric profile
(`AxisymmetricField`). For a finite expansion every derivative in `r` falls on the radial
factors and every derivative in `θ` on `S_l` or `S_l'`. The angular derivatives are removed by
the Legendre equation `S_l'' + cot θ S_l' = -μ_l S_l`, `μ_l = l (l + 1)`, and by the equation of
`S_l'`, `S_l''' + cot θ S_l'' = (1 / sin² θ - μ_l) S_l'`. What is left is again an expansion,
with new radial factors. The terms `1 / sin² θ` of the vector Laplacian cancel. Since the `S_l`
are independent on `(0, π)`, a field of this form is divergence free at a radius exactly when
every radial factor of its divergence vanishes there.

## Main results

All for every finite index set `s`, every assignment of degrees `d`, `dM`, `dZ`, all radial
factors that are `C¹` (first order operators) or `C²` (Laplacians) at the radius `r > 0`, every
`θ ∈ (0, π)` and every azimuth.

* `gradient_zonalSum`: `∇ ∑ a_i S = ∑ (a_i' Y + (a_i / r) X)`.
* `laplacian_zonalSum`: `Δ ∑ a_i S = ∑ (Δ_r a_i - μ a_i / r²) S`, with
  `Δ_r = radialLaplacian 3`.
* `divergence_harmonicProfile`: `div u = ∑ (uY_i' + (2 / r) uY_i - (μ / r) uX_i) S`.
* `frameCoords_laplacian_harmonicProfile`, `laplacian_harmonicProfile`: `Δ u` is the expansion
  with the factors `Δ_r uY + (2 μ uX - (μ + 2) uY) / r²`, `Δ_r uX + (2 uY - μ uX) / r²` and
  `Δ_r uZ - μ uZ / r²`.
* `divergence_harmonicProfile_eq_zero_iff` (distinct degrees `dM`): `div u = 0` at every point
  of the sphere of radius `r` off the axis if and only if `uY_i' + (2 / r) uY_i - (μ / r) uX_i`
  vanishes at `r` for every `i`.

## Relations

Uses `frame_gradient_axisymmetricFunction`, `laplacian_axisymmetricFunction_point`,
`divergence_axisymmetricField_point` and `frame_laplacian_axisymmetricField`, the equations of
`ZonalCalculus`, and `PDE.CoordinateSystems.radialLaplacian`. These are the formulas (5.11) to
(5.14) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 54), which BlowupZoo states in the printed
form. `frameVector_harmonicProfile` writes the field at a point as the sum of the vector
harmonics `vectorHarmonicAt`. The regularity of sections is
`eventually_differentiableAt_of_contDiffAt` and `differentiableAt_deriv_of_contDiffAt` of
`FrameComponents`.

## What stays open

The expansions are finite. For an infinite series the same formulas need the convergence of the
differentiated series, which is not treated. The coefficient form for a general smooth field
(the radial factors as moments of the field) is not treated either.
-/

@[expose] public noncomputable section

namespace PDE.CoordinateSystems.Spherical

open PDE.Analysis.SpecialFunctions
open Set
open scoped RealInnerProductSpace Topology

variable {ι : Type*}

/-! ### Derivatives of finite sums of separated terms -/

/-- The derivative of `∑ i, a i t · c i` in `t`, for constants `c i` and factors `a i`
differentiable at the point. -/
theorem deriv_sum_mul_const {s : Finset ι} {a : ι → ℝ → ℝ} {r : ℝ}
    (ha : ∀ i ∈ s, DifferentiableAt ℝ (a i) r) (c : ι → ℝ) :
    deriv (fun t ↦ ∑ i ∈ s, a i t * c i) r = ∑ i ∈ s, deriv (a i) r * c i := by
  rw [deriv_fun_sum fun i hi ↦ (ha i hi).mul_const (c i)]
  exact Finset.sum_congr rfl fun i _ ↦ deriv_mul_const_field (c i)

/-- The second derivative of `∑ i, a i t · c i` in `t`, for constants `c i` and factors `a i`
that are `C²` at the point. -/
theorem deriv_deriv_sum_mul_const {s : Finset ι} {a : ι → ℝ → ℝ} {r : ℝ}
    (ha : ∀ i ∈ s, ContDiffAt ℝ 2 (a i) r) (c : ι → ℝ) :
    deriv (deriv fun t ↦ ∑ i ∈ s, a i t * c i) r = ∑ i ∈ s, deriv (deriv (a i)) r * c i := by
  have hev : ∀ᶠ t in 𝓝 r, ∀ i ∈ s, DifferentiableAt ℝ (a i) t :=
    (Filter.eventually_all_finset s).mpr fun i hi ↦
      eventually_differentiableAt_of_contDiffAt (ha i hi)
  have heq : (deriv fun t ↦ ∑ i ∈ s, a i t * c i) =ᶠ[𝓝 r]
      fun t ↦ ∑ i ∈ s, deriv (a i) t * c i :=
    hev.mono fun t ht ↦ deriv_sum_mul_const ht c
  rw [heq.deriv_eq]
  exact deriv_sum_mul_const (a := fun i ↦ deriv (a i))
    (fun i hi ↦ differentiableAt_deriv_of_contDiffAt (ha i hi)) c

/-- The derivative of `∑ i, b i · T i t` in `t`, for constants `b i` and differentiable
functions `T i`. -/
theorem deriv_sum_const_mul {s : Finset ι} {T : ι → ℝ → ℝ}
    (hT : ∀ i ∈ s, Differentiable ℝ (T i)) (b : ι → ℝ) (θ : ℝ) :
    deriv (fun t ↦ ∑ i ∈ s, b i * T i t) θ = ∑ i ∈ s, b i * deriv (T i) θ := by
  rw [deriv_fun_sum fun i hi ↦ (hT i hi θ).const_mul (b i)]
  exact Finset.sum_congr rfl fun i _ ↦ deriv_const_mul_field (b i)

/-- The second derivative of `∑ i, b i · T i t` in `t`, for constants `b i` and functions `T i`
of class `C²`. -/
theorem deriv_deriv_sum_const_mul {s : Finset ι} {T : ι → ℝ → ℝ}
    (hT : ∀ i ∈ s, ContDiff ℝ 2 (T i)) (b : ι → ℝ) (θ : ℝ) :
    deriv (deriv fun t ↦ ∑ i ∈ s, b i * T i t) θ = ∑ i ∈ s, b i * deriv (deriv (T i)) θ := by
  have h1 : (deriv fun t ↦ ∑ i ∈ s, b i * T i t) = fun t ↦ ∑ i ∈ s, b i * deriv (T i) t :=
    funext fun t ↦
      deriv_sum_const_mul (fun i hi ↦ (hT i hi).differentiable (by norm_num)) b t
  rw [h1]
  exact deriv_sum_const_mul (T := fun i ↦ deriv (T i))
    (fun i hi ↦ (hT i hi).differentiable_deriv_two) b θ

/-- The scalar spherical Laplacian of a finite sum of separated terms `a i (r) · T i (θ)`:
the radial part is `radialLaplacian 3` of the radial factors, and the angular part
`T'' + cot θ T'` stays on the angular factors. -/
theorem sphericalLaplacian_sum_mul {s : Finset ι} {a T : ι → ℝ → ℝ} {r : ℝ}
    (ha : ∀ i ∈ s, ContDiffAt ℝ 2 (a i) r) (hT : ∀ i ∈ s, ContDiff ℝ 2 (T i)) (θ : ℝ) :
    sphericalLaplacian (fun t τ ↦ ∑ i ∈ s, a i t * T i τ) r θ =
      ∑ i ∈ s, (radialLaplacian 3 (a i) r * T i θ + (r ^ 2)⁻¹ *
        (a i r * (deriv (deriv (T i)) θ + Real.cos θ / Real.sin θ * deriv (T i) θ))) := by
  rw [sphericalLaplacian, deriv_deriv_sum_mul_const ha (fun i ↦ T i θ),
    deriv_sum_mul_const (fun i hi ↦ (ha i hi).differentiableAt (by norm_num)) (fun i ↦ T i θ),
    deriv_deriv_sum_const_mul hT (fun i ↦ a i r) θ,
    deriv_sum_const_mul (fun i hi ↦ (hT i hi).differentiable (by norm_num)) (fun i ↦ a i r) θ]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [radialLaplacian]
  push_cast
  ring

/-- The derivative of `sin θ · ∑ i, b i · S_{d i}' (θ)`: each term is
`-μ sin θ · S_{d i}` by the Legendre equation. -/
theorem deriv_sin_mul_sum_zonalHarmonicDeriv (s : Finset ι) (d : ι → ℕ) (b : ι → ℝ) (θ : ℝ) :
    deriv (fun t ↦ Real.sin t * ∑ i ∈ s, b i * zonalHarmonicDeriv (d i) t) θ =
      ∑ i ∈ s, b i * (-((d i : ℝ) * ((d i : ℝ) + 1)) *
        (Real.sin θ * zonalHarmonic (d i) θ)) := by
  have h : HasDerivAt (fun t ↦ ∑ i ∈ s, b i * (Real.sin t * zonalHarmonicDeriv (d i) t))
      (∑ i ∈ s, b i * (-((d i : ℝ) * ((d i : ℝ) + 1)) *
        (Real.sin θ * zonalHarmonic (d i) θ))) θ :=
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_sin_mul_zonalHarmonicDeriv (d i) θ).const_mul (b i)
  have hfun : (fun t ↦ Real.sin t * ∑ i ∈ s, b i * zonalHarmonicDeriv (d i) t) =
      fun t ↦ ∑ i ∈ s, b i * (Real.sin t * zonalHarmonicDeriv (d i) t) := by
    funext t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]
  exact h.deriv

/-! ### Expansions in harmonics -/

/-- `μ_l = l (l + 1)`, the eigenvalue of the zonal harmonic `S_l` for the Laplacian of the
sphere: `S_l'' + cot θ S_l' = -μ_l S_l`. -/
def zonalEigenvalue (l : ℕ) : ℝ :=
  (l : ℝ) * ((l : ℝ) + 1)

/-- The profile `∑_{i ∈ s} a i (r) · S_{d i} (θ)` of a finite expansion of an axisymmetric
function in zonal harmonics; `d i` is the degree of the term `i`. -/
def zonalSum (s : Finset ι) (d : ι → ℕ) (a : ι → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ i ∈ s, a i r * zonalHarmonic (d i) θ

/-- The frame components of the finite expansion
`∑_{i ∈ s} (uY i (r) Y_{dM i} + uX i (r) X_{dM i} + uZ i (r) Z_{dZ i})` of an axisymmetric
vector field in vector harmonics: the radial component `∑ uY i · S`, the polar component
`∑ uX i · S'` and the azimuthal component `∑ uZ i · S'`. The term `i` has the degree `dM i` in
`Y` and `X` and the degree `dZ i` in `Z`. -/
def harmonicProfile (s : Finset ι) (dM dZ : ι → ℕ) (uY uX uZ : ι → ℝ → ℝ) (r θ : ℝ) :
    Fin 3 → ℝ :=
  ![∑ i ∈ s, uY i r * zonalHarmonic (dM i) θ, ∑ i ∈ s, uX i r * zonalHarmonicDeriv (dM i) θ,
    ∑ i ∈ s, uZ i r * zonalHarmonicDeriv (dZ i) θ]

/-- The vector with the frame components of a harmonic expansion is the sum of the vector
harmonics with the radial factors as coefficients. -/
theorem frameVector_harmonicProfile (s : Finset ι) (dM dZ : ι → ℕ) (uY uX uZ : ι → ℝ → ℝ)
    (r θ φ : ℝ) :
    frameVector θ φ (harmonicProfile s dM dZ uY uX uZ r θ) =
      ∑ i ∈ s, (uY i r • vectorHarmonicAt (dM i) 0 θ φ + uX i r • vectorHarmonicAt (dM i) 1 θ φ +
        uZ i r • vectorHarmonicAt (dZ i) 2 θ φ) := by
  rw [frameVector_apply]
  change (∑ i ∈ s, uY i r * zonalHarmonic (dM i) θ) • radialFrame θ φ +
    (∑ i ∈ s, uX i r * zonalHarmonicDeriv (dM i) θ) • polarFrame θ φ +
    (∑ i ∈ s, uZ i r * zonalHarmonicDeriv (dZ i) θ) • azimuthalFrame φ = _
  rw [Finset.sum_smul, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vectorHarmonicAt_radial, vectorHarmonicAt_polar, vectorHarmonicAt_azimuthal, smul_smul,
    smul_smul, smul_smul]

/-- A zonal expansion is as regular in `(r, θ)` as its radial factors are at `r`. -/
theorem contDiffAt_zonalSum {n : WithTop ℕ∞} {s : Finset ι} {d : ι → ℕ} {a : ι → ℝ → ℝ} {r : ℝ}
    (ha : ∀ i ∈ s, ContDiffAt ℝ n (a i) r) (θ : ℝ) :
    ContDiffAt ℝ n (Function.uncurry (zonalSum s d a)) (r, θ) := by
  change ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ ∑ i ∈ s, a i q.1 * zonalHarmonic (d i) q.2) (r, θ)
  exact ContDiffAt.sum fun i hi ↦
    (ha i hi).fst'.mul (contDiff_zonalHarmonic (d i)).contDiffAt.snd'

/-- A harmonic expansion is as regular in `(r, θ)` as its radial factors are at `r`. -/
theorem contDiffAt_harmonicProfile {n : WithTop ℕ∞} {s : Finset ι} {dM dZ : ι → ℕ}
    {uY uX uZ : ι → ℝ → ℝ} {r : ℝ} (hY : ∀ i ∈ s, ContDiffAt ℝ n (uY i) r)
    (hX : ∀ i ∈ s, ContDiffAt ℝ n (uX i) r) (hZ : ∀ i ∈ s, ContDiffAt ℝ n (uZ i) r) (θ : ℝ) :
    ContDiffAt ℝ n (Function.uncurry (harmonicProfile s dM dZ uY uX uZ)) (r, θ) := by
  refine contDiffAt_pi.mpr fun k ↦ ?_
  fin_cases k
  · change ContDiffAt ℝ n
      (fun q : ℝ × ℝ ↦ ∑ i ∈ s, uY i q.1 * zonalHarmonic (dM i) q.2) (r, θ)
    exact ContDiffAt.sum fun i hi ↦
      (hY i hi).fst'.mul (contDiff_zonalHarmonic (dM i)).contDiffAt.snd'
  · change ContDiffAt ℝ n
      (fun q : ℝ × ℝ ↦ ∑ i ∈ s, uX i q.1 * zonalHarmonicDeriv (dM i) q.2) (r, θ)
    exact ContDiffAt.sum fun i hi ↦
      (hX i hi).fst'.mul (contDiff_zonalHarmonicDeriv (dM i)).contDiffAt.snd'
  · change ContDiffAt ℝ n
      (fun q : ℝ × ℝ ↦ ∑ i ∈ s, uZ i q.1 * zonalHarmonicDeriv (dZ i) q.2) (r, θ)
    exact ContDiffAt.sum fun i hi ↦
      (hZ i hi).fst'.mul (contDiff_zonalHarmonicDeriv (dZ i)).contDiffAt.snd'

/-! ### The gradient and the Laplacian of a zonal expansion -/

variable {s : Finset ι} {r θ : ℝ}

/-- **The gradient of a zonal expansion.** At a point of radius `r > 0` and polar angle
`θ ∈ (0, π)`, for radial factors of class `C¹` at `r`,
`∇ ∑ᵢ a i (r) S_{d i} (θ) = ∑ᵢ (a i' (r) S_{d i} e_r + (a i (r) / r) S_{d i}' e_θ)`:
the radial component differentiates the radial factors, and the polar component is
`(1 / r) ∂_θ`. The proof is `frame_gradient_axisymmetricFunction` applied to the sum. -/
theorem gradient_zonalSum {d : ι → ℕ} {a : ι → ℝ → ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi)
    (φ : ℝ) (ha : ∀ i ∈ s, ContDiffAt ℝ 1 (a i) r) :
    gradient (axisymmetricFunction (zonalSum s d a)) (point r θ φ) =
      (∑ i ∈ s, deriv (a i) r * zonalHarmonic (d i) θ) • radialFrame θ φ +
        (∑ i ∈ s, a i r / r * zonalHarmonicDeriv (d i) θ) • polarFrame θ φ := by
  have key := congrArg (fun c ↦ frameVector θ φ c)
    (frame_gradient_axisymmetricFunction hr hθ (φ := φ) (contDiffAt_zonalSum (d := d) ha θ))
  rw [frameCoords_point hr hθ, frameVector_inner_frame, frameVector_apply] at key
  rw [key]
  change deriv (fun t ↦ ∑ i ∈ s, a i t * zonalHarmonic (d i) θ) r • radialFrame θ φ +
    (deriv (fun t ↦ ∑ i ∈ s, a i r * zonalHarmonic (d i) t) θ / r) • polarFrame θ φ +
    (0 : ℝ) • azimuthalFrame φ = _
  have hB : ∑ i ∈ s, a i r * deriv (zonalHarmonic (d i)) θ / r =
      ∑ i ∈ s, a i r / r * zonalHarmonicDeriv (d i) θ :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [deriv_zonalHarmonic]
      ring
  rw [deriv_sum_mul_const (fun i hi ↦ (ha i hi).differentiableAt (by norm_num))
      (fun i ↦ zonalHarmonic (d i) θ),
    deriv_sum_const_mul (T := fun i ↦ zonalHarmonic (d i))
      (fun i _ ↦ (contDiff_zonalHarmonic (d i) (n := 1)).differentiable (by norm_num))
      (fun i ↦ a i r) θ,
    zero_smul, add_zero, Finset.sum_div, hB]

/-- **The Laplacian of a zonal expansion.** At a point of radius `r > 0` and polar angle
`θ ∈ (0, π)`, for radial factors of class `C²` at `r`,
`Δ ∑ᵢ a i (r) S_{d i} (θ) = ∑ᵢ (Δ_r a i (r) - μ_{d i} a i (r) / r²) S_{d i} (θ)` with
`Δ_r f = f'' + (2 / r) f'` and `μ_l = l (l + 1)`. The proof is
`laplacian_axisymmetricFunction_point` and the Legendre equation. -/
theorem laplacian_zonalSum {d : ι → ℕ} {a : ι → ℝ → ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi)
    (φ : ℝ) (ha : ∀ i ∈ s, ContDiffAt ℝ 2 (a i) r) :
    PDE.laplacian (axisymmetricFunction (zonalSum s d a)) (point r θ φ) =
      ∑ i ∈ s, (radialLaplacian 3 (a i) r - zonalEigenvalue (d i) / r ^ 2 * a i r) *
        zonalHarmonic (d i) θ := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  rw [laplacian_axisymmetricFunction_point hr hθ (φ := φ) (contDiffAt_zonalSum ha θ)]
  change sphericalLaplacian (fun t τ ↦ ∑ i ∈ s, a i t * zonalHarmonic (d i) τ) r θ = _
  rw [sphericalLaplacian_sum_mul ha (T := fun i ↦ zonalHarmonic (d i))
    (fun i _ ↦ contDiff_zonalHarmonic (d i)) θ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hE := deriv_zonalHarmonicDeriv_add_cot (d i) hs
  rw [deriv_zonalHarmonic, hE]
  unfold zonalEigenvalue
  ring

/-! ### The divergence and the Laplacian of a harmonic expansion -/

variable {dM dZ : ι → ℕ} {uY uX uZ : ι → ℝ → ℝ}

/-- **The divergence of a harmonic expansion.** At a point of radius `r > 0` and polar angle
`θ ∈ (0, π)`, for radial factors of class `C¹` at `r`,
`div ∑ᵢ (uY i · Y + uX i · X + uZ i · Z) = ∑ᵢ (uY i' + (2 / r) uY i - (μ / r) uX i) S_{dM i}`,
with `μ = μ_{dM i}`. The swirl does not contribute. The proof is
`divergence_axisymmetricField_point` and the Legendre equation. -/
theorem divergence_harmonicProfile (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (hY : ∀ i ∈ s, ContDiffAt ℝ 1 (uY i) r) (hX : ∀ i ∈ s, ContDiffAt ℝ 1 (uX i) r)
    (hZ : ∀ i ∈ s, ContDiffAt ℝ 1 (uZ i) r) :
    PDE.divergence (axisymmetricField (harmonicProfile s dM dZ uY uX uZ)) (point r θ φ) =
      ∑ i ∈ s, (deriv (uY i) r + 2 / r * uY i r - zonalEigenvalue (dM i) / r * uX i r) *
        zonalHarmonic (dM i) θ := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  rw [divergence_axisymmetricField_point hr hθ (φ := φ) (contDiffAt_harmonicProfile hY hX hZ θ)]
  change deriv (fun t ↦ ∑ i ∈ s, uY i t * zonalHarmonic (dM i) θ) r +
      2 * (∑ i ∈ s, uY i r * zonalHarmonic (dM i) θ) / r +
      (deriv (fun t ↦ ∑ i ∈ s, uX i r * zonalHarmonicDeriv (dM i) t) θ +
        Real.cos θ / Real.sin θ * ∑ i ∈ s, uX i r * zonalHarmonicDeriv (dM i) θ) / r = _
  rw [deriv_sum_mul_const (fun i hi ↦ (hY i hi).differentiableAt (by norm_num))
      (fun i ↦ zonalHarmonic (dM i) θ),
    deriv_sum_const_mul (T := fun i ↦ zonalHarmonicDeriv (dM i))
      (fun i _ ↦ (contDiff_zonalHarmonicDeriv (dM i) (n := 1)).differentiable (by norm_num))
      (fun i ↦ uX i r) θ]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hE := deriv_zonalHarmonicDeriv_add_cot (dM i) hs
  unfold zonalEigenvalue
  linear_combination (uX i r / r) * hE

/-- **The vector Laplacian of a harmonic expansion, in frame components.** At a point of radius
`r > 0` and polar angle `θ ∈ (0, π)`, for radial factors of class `C²` at `r`, the frame
components of `Δ ∑ᵢ (uY i · Y + uX i · X + uZ i · Z)` are those of the expansion with the radial
factors

`Δ_r uY + (2 μ uX - (μ + 2) uY) / r²`, `Δ_r uX + (2 uY - μ uX) / r²`, `Δ_r uZ - ν uZ / r²`,

with `μ = μ_{dM i}`, `ν = μ_{dZ i}` and `Δ_r f = f'' + (2 / r) f'`. The proof is
`frame_laplacian_axisymmetricField`, the Legendre equation for `S_l` and the equation of `S_l'`.
The terms `1 / sin² θ` cancel. -/
theorem frameCoords_laplacian_harmonicProfile (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (hY : ∀ i ∈ s, ContDiffAt ℝ 2 (uY i) r) (hX : ∀ i ∈ s, ContDiffAt ℝ 2 (uX i) r)
    (hZ : ∀ i ∈ s, ContDiffAt ℝ 2 (uZ i) r) :
    frameCoords (point r θ φ)
        (PDE.laplacian (axisymmetricField (harmonicProfile s dM dZ uY uX uZ)) (point r θ φ)) =
      harmonicProfile s dM dZ
        (fun i t ↦ radialLaplacian 3 (uY i) t +
          (2 * zonalEigenvalue (dM i) * uX i t - (zonalEigenvalue (dM i) + 2) * uY i t) / t ^ 2)
        (fun i t ↦ radialLaplacian 3 (uX i) t +
          (2 * uY i t - zonalEigenvalue (dM i) * uX i t) / t ^ 2)
        (fun i t ↦ radialLaplacian 3 (uZ i) t - zonalEigenvalue (dZ i) * uZ i t / t ^ 2)
        r θ := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hinv : Real.sin θ * (Real.sin θ)⁻¹ = 1 := mul_inv_cancel₀ hs
  rw [frame_laplacian_axisymmetricField hr hθ (φ := φ) (contDiffAt_harmonicProfile hY hX hZ θ)]
  funext k
  fin_cases k
  · -- the radial component
    change sphericalLaplacian (fun t τ ↦ ∑ i ∈ s, uY i t * zonalHarmonic (dM i) τ) r θ -
        2 * (∑ i ∈ s, uY i r * zonalHarmonic (dM i) θ) / r ^ 2 -
        2 / (r ^ 2 * Real.sin θ) *
          deriv (fun t ↦ Real.sin t * ∑ i ∈ s, uX i r * zonalHarmonicDeriv (dM i) t) θ =
      ∑ i ∈ s, (radialLaplacian 3 (uY i) r +
        (2 * zonalEigenvalue (dM i) * uX i r - (zonalEigenvalue (dM i) + 2) * uY i r) / r ^ 2) *
          zonalHarmonic (dM i) θ
    rw [sphericalLaplacian_sum_mul hY (T := fun i ↦ zonalHarmonic (dM i))
        (fun i _ ↦ contDiff_zonalHarmonic (dM i)) θ,
      deriv_sin_mul_sum_zonalHarmonicDeriv s dM (fun i ↦ uX i r) θ]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hE := deriv_zonalHarmonicDeriv_add_cot (dM i) hs
    rw [deriv_zonalHarmonic]
    unfold zonalEigenvalue
    linear_combination ((r ^ 2)⁻¹ * uY i r) * hE +
      (2 * (r ^ 2)⁻¹ * ((dM i : ℝ) * ((dM i : ℝ) + 1)) * uX i r * zonalHarmonic (dM i) θ) * hinv
  · -- the polar component
    change sphericalLaplacian (fun t τ ↦ ∑ i ∈ s, uX i t * zonalHarmonicDeriv (dM i) τ) r θ +
        2 / r ^ 2 * deriv (fun t ↦ ∑ i ∈ s, uY i r * zonalHarmonic (dM i) t) θ -
        (∑ i ∈ s, uX i r * zonalHarmonicDeriv (dM i) θ) / (r ^ 2 * Real.sin θ ^ 2) =
      ∑ i ∈ s, (radialLaplacian 3 (uX i) r +
        (2 * uY i r - zonalEigenvalue (dM i) * uX i r) / r ^ 2) * zonalHarmonicDeriv (dM i) θ
    rw [sphericalLaplacian_sum_mul hX (T := fun i ↦ zonalHarmonicDeriv (dM i))
        (fun i _ ↦ contDiff_zonalHarmonicDeriv (dM i)) θ,
      deriv_sum_const_mul (T := fun i ↦ zonalHarmonic (dM i))
        (fun i _ ↦ (contDiff_zonalHarmonic (dM i) (n := 1)).differentiable (by norm_num))
        (fun i ↦ uY i r) θ]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hE := deriv_deriv_zonalHarmonicDeriv_add_cot (dM i) hs
    rw [deriv_zonalHarmonic]
    unfold zonalEigenvalue
    linear_combination ((r ^ 2)⁻¹ * uX i r) * hE
  · -- the azimuthal component
    change sphericalLaplacian (fun t τ ↦ ∑ i ∈ s, uZ i t * zonalHarmonicDeriv (dZ i) τ) r θ -
        (∑ i ∈ s, uZ i r * zonalHarmonicDeriv (dZ i) θ) / (r ^ 2 * Real.sin θ ^ 2) =
      ∑ i ∈ s, (radialLaplacian 3 (uZ i) r - zonalEigenvalue (dZ i) * uZ i r / r ^ 2) *
        zonalHarmonicDeriv (dZ i) θ
    rw [sphericalLaplacian_sum_mul hZ (T := fun i ↦ zonalHarmonicDeriv (dZ i))
      (fun i _ ↦ contDiff_zonalHarmonicDeriv (dZ i)) θ]
    simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hE := deriv_deriv_zonalHarmonicDeriv_add_cot (dZ i) hs
    unfold zonalEigenvalue
    linear_combination ((r ^ 2)⁻¹ * uZ i r) * hE

/-- **The vector Laplacian of a harmonic expansion.** At a point of radius `r > 0` and polar
angle `θ ∈ (0, π)`, for radial factors of class `C²` at `r`, the Laplacian of the expansion
with the radial factors `uY`, `uX`, `uZ` is the expansion with the radial factors of
`frameCoords_laplacian_harmonicProfile`, as a vector. -/
theorem laplacian_harmonicProfile (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (hY : ∀ i ∈ s, ContDiffAt ℝ 2 (uY i) r) (hX : ∀ i ∈ s, ContDiffAt ℝ 2 (uX i) r)
    (hZ : ∀ i ∈ s, ContDiffAt ℝ 2 (uZ i) r) :
    PDE.laplacian (axisymmetricField (harmonicProfile s dM dZ uY uX uZ)) (point r θ φ) =
      frameVector θ φ (harmonicProfile s dM dZ
        (fun i t ↦ radialLaplacian 3 (uY i) t +
          (2 * zonalEigenvalue (dM i) * uX i t - (zonalEigenvalue (dM i) + 2) * uY i t) / t ^ 2)
        (fun i t ↦ radialLaplacian 3 (uX i) t +
          (2 * uY i t - zonalEigenvalue (dM i) * uX i t) / t ^ 2)
        (fun i t ↦ radialLaplacian 3 (uZ i) t - zonalEigenvalue (dZ i) * uZ i t / t ^ 2)
        r θ) := by
  have key := congrArg (fun c ↦ frameVector θ φ c)
    (frameCoords_laplacian_harmonicProfile (dM := dM) (dZ := dZ) hr hθ φ hY hX hZ)
  rw [frameCoords_point hr hθ, frameVector_inner_frame] at key
  exact key

/-- **The divergence-free condition of a harmonic expansion.** Let the degrees `dM i`, `i ∈ s`,
be distinct, and let the radial factors be of class `C¹` at `r > 0`. The expansion is
divergence free at every point of radius `r` off the axis if and only if
`uY i' (r) + (2 / r) uY i (r) - (μ_{dM i} / r) uX i (r) = 0` for every `i ∈ s`.

One direction is `divergence_harmonicProfile`. The other uses that the zonal harmonics of
distinct degrees are independent on `(0, π)`. -/
theorem divergence_harmonicProfile_eq_zero_iff (hr : 0 < r)
    (hd : ∀ i ∈ s, ∀ j ∈ s, dM i = dM j → i = j)
    (hY : ∀ i ∈ s, ContDiffAt ℝ 1 (uY i) r) (hX : ∀ i ∈ s, ContDiffAt ℝ 1 (uX i) r)
    (hZ : ∀ i ∈ s, ContDiffAt ℝ 1 (uZ i) r) :
    (∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ,
      PDE.divergence (axisymmetricField (harmonicProfile s dM dZ uY uX uZ)) (point r θ φ) = 0) ↔
      ∀ i ∈ s, deriv (uY i) r + 2 / r * uY i r - zonalEigenvalue (dM i) / r * uX i r = 0 := by
  constructor
  · intro h
    refine eq_zero_of_sum_mul_zonalHarmonic_eq_zero hd fun θ hθ ↦ ?_
    rw [← divergence_harmonicProfile (dZ := dZ) hr hθ 0 hY hX hZ]
    exact h θ hθ 0
  · intro h θ hθ φ
    rw [divergence_harmonicProfile hr hθ φ hY hX hZ]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, zero_mul]

end PDE.CoordinateSystems.Spherical
