/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.CoordinateSystems.Spherical.HarmonicExpansion
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Legendre.CosineNormalization
public import NavierStokes.Nonuniqueness.Profile.CartesianReconstruction
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.AngularConversion
public import PDE.CoordinateSystems.Spherical.CompactifiedField
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Module

/-!
# Section 5.6, first part: the axisymmetric vector harmonics, (5.10) to (5.16)

## Motivation

Section 5.6 of arXiv:2509.25116v3 (pp. 53-55) expands the profile and the eigenfunction in the
axisymmetric vector harmonics `Y_l`, `X_l`, `Z_l` and reads off, mode by mode, when a field is
divergence free. What do the displays (5.10) to (5.16) state exactly, and where are they proved?

## The idea

`S_l (θ) = P_l (cos θ)`, `Y_l = S_l e_r`, `X_l = S_l' e_θ`, `Z_l = S_l' e_φ` (5.10). The
operators of Appendix D act on a finite expansion term by term: derivatives in `r` fall on the
radial factors, and derivatives in `θ` are removed by the Legendre equation
`S_l'' + cot θ S_l' = -μ_l S_l`, `μ_l = l (l + 1)`. This gives (5.11) to (5.14). The harmonics
have the parity `(-1)^l` (`Y_l`, `X_l`) and `(-1)^(l+1)` (`Z_l`) under the reflection in the
equatorial plane, which selects the degrees of (5.15). The divergence of an expansion is a sum
of zonal harmonics, and these are independent, so the field is divergence free exactly when each
radial factor of the divergence vanishes. With `r = κ tan β` and `Ũ = cos β · Û` this factor is
`cos β` times the left side of (5.16).

The polar basis of the stored fields is `-S_l'`, the sign of the authors' code. The paper prints
`X_l = +S_l' e_θ`. The statements here use the printed sign, and the bridge lemmas say that the
polar coefficient of level 8 is minus the `X` coefficient of the paper.

## Main results

* `harmonic_eq_smul_frame` (all `l`): the three harmonics, with `S_l'` the derivative of `S_l`.
* `integral_harmonicY`, `integral_harmonicX`, `integral_harmonicZ`, `integral_harmonic_of_ne`
  (all degrees): the orthogonality and the norms `2 / (2l + 1)`, `2 l (l + 1) / (2l + 1)` of
  p. 54.
* `gradient_zonalSum_id`, `laplacian_zonalSum_id`, `divergence_harmonicProfile_id`,
  `laplacian_harmonicProfile_id` (all finite expansions, all points off the axis): the four
  displays.
* `radialLaplacian_three_eq` (all `C²` functions): `Δ_r = (1 / r²) d/dr r² d/dr`.
* `harmonic_parity` (all `l`), `coeff_eq_zero_of_even`, `coeff_eq_zero_of_odd` (all profiles in
  `L²`): the parity rule and the selection of the degrees in (5.15).
* `axisymmetricField_evenProfile`, `axisymmetricField_oddProfile` (all finite expansions): the two
  expansions as fields.
* `divergence_evenProfile`, `divergenceFree_iff` (all finite expansions with distinct degrees):
  the divergence of (5.15) and the condition `r d/dr Ũ^Y + 2 Ũ^Y - μ Ũ^X = 0`.
* `physicalRadial_balance`, `physicalRadial_divergence_eq`, `physicalRadial_divergence_iff`,
  `physicalRadial_divergence_iff_at_tan` (all differentiable `Û^Y`, every scale): the compactified
  form (5.16).
* `scalarAngularBasis_eq_zonalHarmonic`, `polarAngularBasis_eq_neg_zonalHarmonicDeriv`,
  `eigenScalarAngularBasis_eq_zonalHarmonic`, `eigenPolarAngularBasis_eq_neg_zonalHarmonicDeriv`
  (every truncation, every column) and `cartesianMeridionalMode_point_harmonic` (every candidate):
  the bridge between the angular tables of level 8 and the harmonics of the paper.

## Relations

The general theorems are `gradient_zonalSum`, `laplacian_zonalSum`, `divergence_harmonicProfile`,
`laplacian_harmonicProfile` and `divergence_harmonicProfile_eq_zero_iff` of
`PDE.CoordinateSystems.Spherical.HarmonicExpansion`. The orthogonality is
`integral_inner_vectorHarmonicAt_mul_sin`, the parity is `vectorHarmonic_pi_sub` and
`vectorHarmonicCoeff_eq_zero_of_parity` of PDEAtlas. The compactified balance generalizes
`NavierStokes.SpectralProfile.Eigenpair.physicalRadialMode_balance_eq` of level 8 from the
stored trigonometric sums to every differentiable function; it uses
`physical_radius_mul_compactification_derivative` and `radialDivergence` of level 8. The bridge
uses `zonalHarmonic_even_eq_cosineSeries` and `zonalHarmonic_odd_eq_cosineSeries`.
`Reconstruction` uses `divergenceFree_iff` and `physicalRadial_divergence_eq`.

## What stays open

The expansions are finite sums, as in the truncated construction ("we truncate the series in
(5.15) up to `L` terms", p. 55). The paper prints infinite series; for them the formulas need the
convergence of the differentiated series, which the paper does not discuss. The coefficient form
of (5.11) to (5.14) for a general smooth field is not proved. The swirl of the stored fields is
kept in the sine basis of the code and is not rewritten in the harmonics `Z_l`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Construction

open MeasureTheory Set
open PDE.Common PDE.Analysis.SpecialFunctions PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.SpectralProfile
open scoped RealInnerProductSpace

/-! ### (5.10): the harmonics -/

/-- `Y_l (θ) = S_l (θ) e_r` of (5.10) (arXiv:2509.25116v3, p. 53), with the frame at the
azimuth `φ`. -/
abbrev harmonicY (l : ℕ) (θ φ : ℝ) : ℝ^3 :=
  vectorHarmonicAt l 0 θ φ

/-- `X_l (θ) = S_l' (θ) e_θ` of (5.10) (p. 53), with the frame at the azimuth `φ`. -/
abbrev harmonicX (l : ℕ) (θ φ : ℝ) : ℝ^3 :=
  vectorHarmonicAt l 1 θ φ

/-- `Z_l (θ) = S_l' (θ) e_φ` of (5.10) (p. 53), with the frame at the azimuth `φ`. -/
abbrev harmonicZ (l : ℕ) (θ φ : ℝ) : ℝ^3 :=
  vectorHarmonicAt l 2 θ φ

/-- **(5.10), p. 53.** "`Y_l (θ) = S_l (θ) e_r`, `X_l (θ) = S_l' (θ) e_θ`,
`Z_l (θ) = e_φ S_l' (θ)`, `S_l (θ) = P_l (cos θ)`."

For every degree `l` and all angles: the three harmonics are the zonal harmonic or its
derivative in `θ` times the radial, polar and azimuthal vector of the spherical frame, and the
zonal harmonic is the Legendre polynomial at `cos θ`. The sign of `X_l` is the printed one,
`+S_l'`. The proof unfolds the definitions of PDEAtlas, where `zonalHarmonicDeriv` is the
derivative of `zonalHarmonic` (`deriv_zonalHarmonic`). -/
theorem harmonic_eq_smul_frame (l : ℕ) (θ φ : ℝ) :
    harmonicY l θ φ = zonalHarmonic l θ • radialFrame θ φ ∧
      harmonicX l θ φ = deriv (zonalHarmonic l) θ • polarFrame θ φ ∧
      harmonicZ l θ φ = deriv (zonalHarmonic l) θ • azimuthalFrame φ ∧
      zonalHarmonic l θ = (CAS.Analysis.SpecialFunctions.legendre l).eval (Real.cos θ) := by
  rw [deriv_zonalHarmonic]
  exact ⟨vectorHarmonicAt_radial l θ φ, vectorHarmonicAt_polar l θ φ,
    vectorHarmonicAt_azimuthal l θ φ, rfl⟩

/-- `μ_{2l} = 2l (2l + 1)` (p. 54). -/
theorem zonalEigenvalue_two_mul (l : ℕ) :
    zonalEigenvalue (2 * l) = 2 * (l : ℝ) * (2 * (l : ℝ) + 1) := by
  rw [zonalEigenvalue, Nat.cast_mul, Nat.cast_ofNat]

/-! ### Orthogonality and norms (p. 54) -/

/-- **Orthogonality of the `Y_l`, p. 54.** "`∫₀^π Y_l (θ) Y_m (θ) sin θ dθ = 2 δ_{lm} / (2l + 1)`."
For all degrees and every azimuth. This is `integral_inner_vectorHarmonicAt_mul_sin`. -/
theorem integral_harmonicY (l m : ℕ) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, ⟪harmonicY l θ φ, harmonicY m θ φ⟫ * Real.sin θ =
      if l = m then 2 / (2 * (l : ℝ) + 1) else 0 := by
  have h := integral_inner_vectorHarmonicAt_mul_sin l m 0 0 φ
  simp only [and_true, vectorHarmonicNormSq, ↓reduceIte] at h
  exact h

/-- **Orthogonality of the `X_l`, p. 54.**
"`∫₀^π X_l (θ) X_m (θ) sin θ dθ = 2 l (l + 1) δ_{lm} / (2l + 1)`." For all degrees and every
azimuth. This is `integral_inner_vectorHarmonicAt_mul_sin`. -/
theorem integral_harmonicX (l m : ℕ) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, ⟪harmonicX l θ φ, harmonicX m θ φ⟫ * Real.sin θ =
      if l = m then 2 * (l : ℝ) * (l + 1) / (2 * l + 1) else 0 := by
  have h := integral_inner_vectorHarmonicAt_mul_sin l m 1 1 φ
  simp only [and_true, vectorHarmonicNormSq, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at h
  exact h

/-- **Orthogonality of the `Z_l`, p. 54.**
"`∫₀^π Z_l (θ) Z_m (θ) sin θ dθ = 2 l (l + 1) δ_{lm} / (2l + 1)`." For all degrees and every
azimuth. This is `integral_inner_vectorHarmonicAt_mul_sin`. -/
theorem integral_harmonicZ (l m : ℕ) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, ⟪harmonicZ l θ φ, harmonicZ m θ φ⟫ * Real.sin θ =
      if l = m then 2 * (l : ℝ) * (l + 1) / (2 * l + 1) else 0 := by
  have h := integral_inner_vectorHarmonicAt_mul_sin l m 2 2 φ
  simp only [and_true, vectorHarmonicNormSq, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] at h
  exact h

/-- **Mutual orthogonality, p. 54.** "`X_l`, `Y_m`, `Z_n` are mutually orthogonal for all
indices `l`, `m`, `n`." Two harmonics of different kinds `k ≠ j` (`0` for `Y`, `1` for `X`, `2`
for `Z`) have the integral `0` for `sin θ dθ` on `(0, π)`, for all degrees. -/
theorem integral_harmonic_of_ne (l m : ℕ) {k j : Fin 3} (hkj : k ≠ j) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      ⟪vectorHarmonicAt l k θ φ, vectorHarmonicAt m j θ φ⟫ * Real.sin θ = 0 := by
  rw [integral_inner_vectorHarmonicAt_mul_sin,
    ite_eq_right (c := l = m ∧ k = j) fun h ↦ hkj h.2]

/-! ### (5.11) to (5.14): the operators on an expansion -/

section Operators

variable {s : Finset ℕ} {r θ : ℝ}

/-- **(5.11), p. 54.** "`∇_sph p = ∑_l (p_l' (r) Y_l (θ) + (1 / r) p_l (r) X_l (θ))`."

Let `p (r, θ) = ∑_{l ∈ s} p_l (r) S_l (θ)` be a finite expansion with radial factors of class
`C¹` at `r > 0`. At every point of radius `r` and polar angle `θ ∈ (0, π)` the gradient of `p`
is the printed sum. The proof is `gradient_zonalSum`, which applies the gradient of Appendix D
(`frame_gradient_axisymmetricFunction`) to the sum. -/
theorem gradient_zonalSum_id {p : ℕ → ℝ → ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (hp : ∀ l ∈ s, ContDiffAt ℝ 1 (p l) r) :
    gradient (axisymmetricFunction (zonalSum s (fun l ↦ l) p)) (point r θ φ) =
      ∑ l ∈ s, (deriv (p l) r • harmonicY l θ φ + (1 / r * p l r) • harmonicX l θ φ) := by
  rw [gradient_zonalSum (d := fun l ↦ l) hr hθ φ hp, Finset.sum_smul, Finset.sum_smul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [show 1 / r * p l r = p l r / r by ring, harmonicY, harmonicX, vectorHarmonicAt_radial,
    vectorHarmonicAt_polar, smul_smul, smul_smul]

/-- **The radial operator `Δ_r`, p. 54.** "`Δ_r = (1 / r²) d/dr r² d/dr`." For a function `f`
whose derivative is differentiable at `r ≠ 0`, `radialLaplacian 3 f r = f'' + (2 / r) f'` is
`(1 / r²) (r² f')'`. The proof is the product rule. -/
theorem radialLaplacian_three_eq {f : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf : DifferentiableAt ℝ (deriv f) r) :
    radialLaplacian 3 f r = 1 / r ^ 2 * deriv (fun t ↦ t ^ 2 * deriv f t) r := by
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hderiv : deriv (fun t ↦ t ^ 2 * deriv f t) r =
      2 * r * deriv f r + r ^ 2 * deriv (deriv f) r :=
    (h2.mul hf.hasDerivAt).deriv
  have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  rw [radialLaplacian, hderiv]
  push_cast
  linear_combination (-(deriv (deriv f) r * (1 + r⁻¹ * r) + 2 * r⁻¹ * deriv f r)) * hri

/-- **(5.12), p. 54.** "`Δ_sph p = ∑_l (Δ_r p_l (r) - (μ_l / r²) p_l (r)) S_l (θ)`", with
`μ_l = l (l + 1)`.

Let `p (r, θ) = ∑_{l ∈ s} p_l (r) S_l (θ)` be a finite expansion with radial factors of class
`C²` at `r > 0`. At every point of radius `r` and polar angle `θ ∈ (0, π)` the Laplacian of `p`
is the printed sum, with `Δ_r = radialLaplacian 3` (`radialLaplacian_three_eq`). The proof is
`laplacian_zonalSum`: the Laplacian of Appendix D and the Legendre equation. -/
theorem laplacian_zonalSum_id {p : ℕ → ℝ → ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (hp : ∀ l ∈ s, ContDiffAt ℝ 2 (p l) r) :
    PDE.laplacian (axisymmetricFunction (zonalSum s (fun l ↦ l) p)) (point r θ φ) =
      ∑ l ∈ s, (radialLaplacian 3 (p l) r - zonalEigenvalue l / r ^ 2 * p l r) *
        zonalHarmonic l θ :=
  laplacian_zonalSum (d := fun l ↦ l) hr hθ φ hp

variable {uY uX uZ : ℕ → ℝ → ℝ}

/-- The field of a finite expansion at a point off the axis is the sum of the harmonics with
the radial factors as coefficients: `u = ∑_l (u_l^Y Y_l + u_l^X X_l + u_l^Z Z_l)`, the
"reduced expansion" of p. 54. -/
theorem axisymmetricField_harmonicProfile_point (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    axisymmetricField (harmonicProfile s (fun l ↦ l) (fun l ↦ l) uY uX uZ) (point r θ φ) =
      ∑ l ∈ s, (uY l r • harmonicY l θ φ + uX l r • harmonicX l θ φ +
        uZ l r • harmonicZ l θ φ) :=
  (axisymmetricField_point _ hr hθ φ).trans
    (frameVector_harmonicProfile s (fun l ↦ l) (fun l ↦ l) uY uX uZ r θ φ)

/-- **(5.13), p. 54.**
"`div_sph u = ∑_l (d/dr u_l^Y + (2 / r) u_l^Y - (μ_l / r) u_l^X) S_l`."

Let `u = ∑_{l ∈ s} (u_l^Y Y_l + u_l^X X_l + u_l^Z Z_l)` be a finite expansion with radial
factors of class `C¹` at `r > 0`. At every point of radius `r` and polar angle `θ ∈ (0, π)` the
divergence of `u` is the printed sum. The proof is `divergence_harmonicProfile`: the divergence
of Appendix D and the Legendre equation. -/
theorem divergence_harmonicProfile_id (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (hY : ∀ l ∈ s, ContDiffAt ℝ 1 (uY l) r) (hX : ∀ l ∈ s, ContDiffAt ℝ 1 (uX l) r)
    (hZ : ∀ l ∈ s, ContDiffAt ℝ 1 (uZ l) r) :
    PDE.divergence (axisymmetricField (harmonicProfile s (fun l ↦ l) (fun l ↦ l) uY uX uZ))
        (point r θ φ) =
      ∑ l ∈ s, (deriv (uY l) r + 2 / r * uY l r - zonalEigenvalue l / r * uX l r) *
        zonalHarmonic l θ :=
  divergence_harmonicProfile (dM := fun l ↦ l) (dZ := fun l ↦ l) hr hθ φ hY hX hZ

/-- **(5.14), p. 54.**
"`Δ_sph u = ∑_l (Δ_r u_l^Y Y_l + Δ_r u_l^X X_l + Δ_r u_l^Z Z_l) +
(1 / r²) ∑_l ((2 μ_l u_l^X - (μ_l + 2) u_l^Y) Y_l + (2 u_l^Y - μ_l u_l^X) X_l - μ_l u_l^Z Z_l)`."

Let `u = ∑_{l ∈ s} (u_l^Y Y_l + u_l^X X_l + u_l^Z Z_l)` be a finite expansion with radial
factors of class `C²` at `r > 0`. At every point of radius `r` and polar angle `θ ∈ (0, π)` the
vector Laplacian of `u` is the printed expression. The proof is `laplacian_harmonicProfile`: the
vector Laplacian of Appendix D, the Legendre equation and the equation of `S_l'`. -/
theorem laplacian_harmonicProfile_id (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (hY : ∀ l ∈ s, ContDiffAt ℝ 2 (uY l) r) (hX : ∀ l ∈ s, ContDiffAt ℝ 2 (uX l) r)
    (hZ : ∀ l ∈ s, ContDiffAt ℝ 2 (uZ l) r) :
    PDE.laplacian (axisymmetricField (harmonicProfile s (fun l ↦ l) (fun l ↦ l) uY uX uZ))
        (point r θ φ) =
      ∑ l ∈ s, (radialLaplacian 3 (uY l) r • harmonicY l θ φ +
        radialLaplacian 3 (uX l) r • harmonicX l θ φ +
        radialLaplacian 3 (uZ l) r • harmonicZ l θ φ) +
      (1 / r ^ 2) • ∑ l ∈ s,
        ((2 * zonalEigenvalue l * uX l r - (zonalEigenvalue l + 2) * uY l r) • harmonicY l θ φ +
          (2 * uY l r - zonalEigenvalue l * uX l r) • harmonicX l θ φ -
          (zonalEigenvalue l * uZ l r) • harmonicZ l θ φ) := by
  rw [laplacian_harmonicProfile (dM := fun l ↦ l) (dZ := fun l ↦ l) hr hθ φ hY hX hZ,
    frameVector_harmonicProfile, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [harmonicY, harmonicX, harmonicZ]
  module

end Operators

/-! ### The parity rule and (5.15) -/

/-- **The parity rule, p. 54.** "When `l` is even, the vector field `(Y_l, X_l, 0)` is even with
respect to `z` while `(0, 0, Z_l)` is odd. When `l` is odd, they have the opposite parities."

For every degree `l` and every angle, with `σ` the reflection in the equatorial plane and the
harmonics on the meridian of azimuth zero: `Y_l (π - θ) = (-1)^l σ Y_l (θ)`,
`X_l (π - θ) = (-1)^l σ X_l (θ)` and `Z_l (π - θ) = (-1)^(l+1) σ Z_l (θ)`. A field is even with
respect to `z` when the sign is `+1` and odd when it is `-1`. This is `vectorHarmonic_pi_sub`. -/
theorem harmonic_parity (l : ℕ) (θ : ℝ) :
    vectorHarmonic l 0 (Real.pi - θ) =
        (-1 : ℝ) ^ l • coordinateReflection 2 (vectorHarmonic l 0 θ) ∧
      vectorHarmonic l 1 (Real.pi - θ) =
        (-1 : ℝ) ^ l • coordinateReflection 2 (vectorHarmonic l 1 θ) ∧
      vectorHarmonic l 2 (Real.pi - θ) =
        (-1 : ℝ) ^ (l + 1) • coordinateReflection 2 (vectorHarmonic l 2 θ) :=
  ⟨vectorHarmonic_pi_sub l 0 θ, vectorHarmonic_pi_sub l 1 θ, vectorHarmonic_pi_sub l 2 θ⟩

/-- **The degrees of an even field, p. 54.** "For the even `Ũ`, we choose even `l` for `Y_l`,
`X_l` and odd `l` for `Z_l`."

Let `v` be a profile in `L²((0, π), sin θ dθ; ℝ³)` that is even with respect to `z`:
`v (π - θ) = σ (v θ)` almost everywhere. Then its coefficients on `Y_{2l+1}`, on `X_{2l+1}` and
on `Z_{2l}` vanish, for every `l`. With `hasSum_vectorHarmonicCoeff_smul` this is the first
expansion of (5.15). The proof is `vectorHarmonicCoeff_eq_zero_of_parity`. -/
theorem coeff_eq_zero_of_even {v : Lp (ℝ^3) 2 polarAngleMeasure}
    (hv : ∀ᵐ θ ∂polarAngleMeasure, v (Real.pi - θ) = coordinateReflection 2 (v θ)) (l : ℕ) :
    vectorHarmonicCoeff v (2 * l + 1) 0 = 0 ∧ vectorHarmonicCoeff v (2 * l + 1) 1 = 0 ∧
      vectorHarmonicCoeff v (2 * l) 2 = 0 := by
  have hv' : ∀ᵐ θ ∂polarAngleMeasure,
      v (Real.pi - θ) = (1 : ℝ) • coordinateReflection 2 (v θ) := by
    filter_upwards [hv] with θ hθ
    rw [hθ, one_smul]
  have hodd : (-1 : ℝ) ^ (2 * l + 1) = -1 := (odd_two_mul_add_one l).neg_one_pow
  have hne : (1 : ℝ) ≠ (-1 : ℝ) ^ (2 * l + 1) := by
    rw [hodd]
    norm_num
  exact ⟨vectorHarmonicCoeff_eq_zero_of_parity hv' hne,
    vectorHarmonicCoeff_eq_zero_of_parity hv' hne,
    vectorHarmonicCoeff_eq_zero_of_parity hv' hne⟩

/-- **The degrees of an odd field, p. 54.** "For the odd `ṽ`, it is the other way around."

Let `v` be a profile in `L²((0, π), sin θ dθ; ℝ³)` that is odd with respect to `z`:
`v (π - θ) = -σ (v θ)` almost everywhere. Then its coefficients on `Y_{2l}`, on `X_{2l}` and on
`Z_{2l+1}` vanish, for every `l`. With `hasSum_vectorHarmonicCoeff_smul` this is the second
expansion of (5.15). The proof is `vectorHarmonicCoeff_eq_zero_of_parity`. -/
theorem coeff_eq_zero_of_odd {v : Lp (ℝ^3) 2 polarAngleMeasure}
    (hv : ∀ᵐ θ ∂polarAngleMeasure, v (Real.pi - θ) = -coordinateReflection 2 (v θ)) (l : ℕ) :
    vectorHarmonicCoeff v (2 * l) 0 = 0 ∧ vectorHarmonicCoeff v (2 * l) 1 = 0 ∧
      vectorHarmonicCoeff v (2 * l + 1) 2 = 0 := by
  have hv' : ∀ᵐ θ ∂polarAngleMeasure,
      v (Real.pi - θ) = (-1 : ℝ) • coordinateReflection 2 (v θ) := by
    filter_upwards [hv] with θ hθ
    rw [hθ, neg_one_smul]
  have heven : (-1 : ℝ) ^ (2 * l) = 1 := (even_two_mul l).neg_one_pow
  have heven' : (-1 : ℝ) ^ (2 * l + 1 + 1) = 1 := Even.neg_one_pow ⟨l + 1, by omega⟩
  have hne : (-1 : ℝ) ≠ (-1 : ℝ) ^ (2 * l) := by
    rw [heven]
    norm_num
  have hne' : (-1 : ℝ) ≠ (-1 : ℝ) ^ (2 * l + 1 + 1) := by
    rw [heven']
    norm_num
  exact ⟨vectorHarmonicCoeff_eq_zero_of_parity hv' hne,
    vectorHarmonicCoeff_eq_zero_of_parity hv' hne,
    vectorHarmonicCoeff_eq_zero_of_parity hv' hne'⟩

/-- The frame components of the even expansion of (5.15):
`∑_{l ∈ s} (Ũ_l^Y Y_{2l} + Ũ_l^X X_{2l} + Ũ_l^Z Z_{2l-1})`. The index set `s` is the finite set
of the `l` that are kept; `Z_{2l-1}` is read as `Z_0 = 0` for `l = 0`, so the swirl starts at
`l = 1` as printed. -/
abbrev evenProfile (s : Finset ℕ) (UY UX UZ : ℕ → ℝ → ℝ) : ℝ → ℝ → Fin 3 → ℝ :=
  harmonicProfile s (fun l ↦ 2 * l) (fun l ↦ 2 * l - 1) UY UX UZ

/-- The frame components of the odd expansion of (5.15):
`∑_{l ∈ s} (ṽ_l^Y Y_{2l-1} + ṽ_l^X X_{2l-1} + ṽ_l^Z Z_{2l})`. The printed sum starts at `l = 1`,
so `s` is a set of positive integers. -/
abbrev oddProfile (s : Finset ℕ) (vY vX vZ : ℕ → ℝ → ℝ) : ℝ → ℝ → Fin 3 → ℝ :=
  harmonicProfile s (fun l ↦ 2 * l - 1) (fun l ↦ 2 * l) vY vX vZ

section Expansion

variable {s : Finset ℕ} {r θ : ℝ} {UY UX UZ : ℕ → ℝ → ℝ}

/-- **(5.15), first line, p. 54.**
"`Ũ (r, θ) = ∑_l (Ũ_l^Y (r) Y_{2l} (θ) + Ũ_l^X (r) X_{2l} (θ)) + ∑_l Ũ_l^Z (r) Z_{2l-1} (θ)`."
The field with the frame components `evenProfile` is this sum at every point off the axis. -/
theorem axisymmetricField_evenProfile (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    axisymmetricField (evenProfile s UY UX UZ) (point r θ φ) =
      ∑ l ∈ s, (UY l r • harmonicY (2 * l) θ φ + UX l r • harmonicX (2 * l) θ φ +
        UZ l r • harmonicZ (2 * l - 1) θ φ) :=
  (axisymmetricField_point _ hr hθ φ).trans
    (frameVector_harmonicProfile s (fun l ↦ 2 * l) (fun l ↦ 2 * l - 1) UY UX UZ r θ φ)

/-- **(5.15), second line, p. 54.**
"`ṽ (r, θ) = ∑_l (ṽ_l^Y (r) Y_{2l-1} (θ) + ṽ_l^X (r) X_{2l-1} (θ) + ṽ_l^Z (r) Z_{2l} (θ))`."
The field with the frame components `oddProfile` is this sum at every point off the axis. -/
theorem axisymmetricField_oddProfile (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    axisymmetricField (oddProfile s UY UX UZ) (point r θ φ) =
      ∑ l ∈ s, (UY l r • harmonicY (2 * l - 1) θ φ + UX l r • harmonicX (2 * l - 1) θ φ +
        UZ l r • harmonicZ (2 * l) θ φ) :=
  (axisymmetricField_point _ hr hθ φ).trans
    (frameVector_harmonicProfile s (fun l ↦ 2 * l - 1) (fun l ↦ 2 * l) UY UX UZ r θ φ)

/-- **The divergence of (5.15), p. 54.**
"`div Ũ = ∑_l (d/dr Ũ_l^Y + (2 / r) Ũ_l^Y - (μ_{2l} / r) Ũ_l^X) S_{2l}`, `μ_{2l} = 2l (2l + 1)`."
For radial factors of class `C¹` at `r > 0`, at every point of radius `r` off the axis. This is
(5.13) with the degrees of (5.15). -/
theorem divergence_evenProfile (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (hY : ∀ l ∈ s, ContDiffAt ℝ 1 (UY l) r) (hX : ∀ l ∈ s, ContDiffAt ℝ 1 (UX l) r)
    (hZ : ∀ l ∈ s, ContDiffAt ℝ 1 (UZ l) r) :
    PDE.divergence (axisymmetricField (evenProfile s UY UX UZ)) (point r θ φ) =
      ∑ l ∈ s, (deriv (UY l) r + 2 / r * UY l r - zonalEigenvalue (2 * l) / r * UX l r) *
        zonalHarmonic (2 * l) θ :=
  divergence_harmonicProfile (dM := fun l ↦ 2 * l) (dZ := fun l ↦ 2 * l - 1) hr hθ φ hY hX hZ

end Expansion

/-- **The divergence-free condition, p. 54.** "Therefore, the divergence-free condition is
`r d/dr Ũ_l^Y + 2 Ũ_l^Y - μ Ũ_l^X = 0`."

Let a finite expansion have the degrees `dM l` in `Y` and `X`, distinct for the `l ∈ s`, and
radial factors of class `C¹` at `r > 0`. The field is divergence free at every point of radius
`r` off the axis if and only if `r d/dr Ũ_l^Y + 2 Ũ_l^Y - μ_{dM l} Ũ_l^X = 0` at `r`, for every
`l ∈ s`. For the even field of (5.15) the degrees are `dM l = 2l`, for the odd field
`dM l = 2l - 1`. The proof is `divergence_harmonicProfile_eq_zero_iff`, which uses the
independence of the zonal harmonics, and a multiplication by `r`. -/
theorem divergenceFree_iff {s : Finset ℕ} {dM dZ : ℕ → ℕ} {UY UX UZ : ℕ → ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hd : ∀ i ∈ s, ∀ j ∈ s, dM i = dM j → i = j)
    (hY : ∀ l ∈ s, ContDiffAt ℝ 1 (UY l) r) (hX : ∀ l ∈ s, ContDiffAt ℝ 1 (UX l) r)
    (hZ : ∀ l ∈ s, ContDiffAt ℝ 1 (UZ l) r) :
    (∀ θ ∈ Ioo 0 Real.pi, ∀ φ : ℝ,
      PDE.divergence (axisymmetricField (harmonicProfile s dM dZ UY UX UZ)) (point r θ φ) = 0) ↔
      ∀ l ∈ s, r * deriv (UY l) r + 2 * UY l r - zonalEigenvalue (dM l) * UX l r = 0 := by
  have hri : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hmul (l : ℕ) : r * (deriv (UY l) r + 2 / r * UY l r - zonalEigenvalue (dM l) / r * UX l r) =
      r * deriv (UY l) r + 2 * UY l r - zonalEigenvalue (dM l) * UX l r := by
    linear_combination (2 * UY l r - zonalEigenvalue (dM l) * UX l r) * hri
  rw [divergence_harmonicProfile_eq_zero_iff (dZ := dZ) hr hd hY hX hZ]
  refine forall₂_congr fun l _ ↦ ?_
  rw [← hmul l]
  exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hr.ne'⟩

/-- The degrees `2l` of the even field are distinct. -/
theorem injOn_two_mul (s : Finset ℕ) :
    ∀ i ∈ s, ∀ j ∈ s, (fun l ↦ 2 * l) i = (fun l ↦ 2 * l) j → i = j := by
  intro i _ j _ h
  have h' : 2 * i = 2 * j := h
  omega

/-- The degrees `2l - 1` of the odd field are distinct for `l ≥ 1`. -/
theorem injOn_two_mul_sub_one {s : Finset ℕ} (hs : ∀ l ∈ s, 1 ≤ l) :
    ∀ i ∈ s, ∀ j ∈ s, (fun l ↦ 2 * l - 1) i = (fun l ↦ 2 * l - 1) j → i = j := by
  intro i hi j hj h
  have h' : 2 * i - 1 = 2 * j - 1 := h
  have h1 := hs i hi
  have h2 := hs j hj
  omega

/-! ### (5.16): the compactified radius -/

/-- The physical radial factor `Ũ (r) = cos β · Û (β)` with `β = arctan (r / κ)`, that is
`r = κ tan β` (Section 5.5, p. 52, where `κ = 1`; the data have `κ = 22`). -/
def physicalRadial (κ : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.cos (Real.arctan (r / κ)) * g (Real.arctan (r / κ))

/-- The stored radial evaluator of level 8 is the physical radial factor of its finite sine
sum. -/
theorem physicalRadialMode_eq {M : ℕ} (κ : ℝ) (c : Fin M → ℝ) :
    physicalRadialMode κ c = physicalRadial κ fun β ↦ oddSineEvaluation M β c :=
  rfl

/-- The derivative of the physical radial factor through the compactification. -/
theorem hasDerivAt_physicalRadial (κ : ℝ) {g : ℝ → ℝ} (r : ℝ)
    (hg : DifferentiableAt ℝ g (Real.arctan (r / κ))) :
    HasDerivAt (physicalRadial κ g)
      ((-Real.sin (Real.arctan (r / κ)) * g (Real.arctan (r / κ)) +
          Real.cos (Real.arctan (r / κ)) * deriv g (Real.arctan (r / κ))) *
        ((1 / κ) / (1 + (r / κ) ^ 2))) r := by
  have hβ := ((hasDerivAt_id r).div_const κ).arctan
  have hf := hg.hasDerivAt.comp r hβ
  have hd := hβ.cos.mul hf
  convert hd using 1
  · ext t
    rfl
  · simp only [id_eq, Function.comp_def]
    ring

/-- **The compactified balance.** For every scale `κ`, every radius `r` and every function `g`
differentiable at `β = arctan (r / κ)`, the physical factor `Ũ (r) = cos β · g (β)` satisfies
`r Ũ' (r) + 2 Ũ (r) = cos β · (½ sin 2β g' (β) + ½ (3 + cos 2β) g (β))`. The bracket is
`radialDivergence g β` of level 8. The proof is the chain rule with
`r β' (r) = sin β cos β`. -/
theorem physicalRadial_balance (κ : ℝ) {g : ℝ → ℝ} (r : ℝ)
    (hg : DifferentiableAt ℝ g (Real.arctan (r / κ))) :
    r * deriv (physicalRadial κ g) r + 2 * physicalRadial κ g r =
      Real.cos (Real.arctan (r / κ)) * radialDivergence g (Real.arctan (r / κ)) := by
  have hδ := physical_radius_mul_compactification_derivative κ r
  have hsq := Real.sin_sq_add_cos_sq (Real.arctan (r / κ))
  rw [(hasDerivAt_physicalRadial κ r hg).deriv, radialDivergence, physicalRadial,
    Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (-Real.sin (Real.arctan (r / κ)) * g (Real.arctan (r / κ)) +
      Real.cos (Real.arctan (r / κ)) * deriv g (Real.arctan (r / κ))) * hδ -
    Real.cos (Real.arctan (r / κ)) * g (Real.arctan (r / κ)) * hsq

/-- **(5.16), p. 55, as an identity.** "Under the previously introduced coordinate
transformation, the divergence-free condition becomes
`½ sin 2β d/dβ Û_l^Y + ½ (3 + cos 2β) Û_l^Y - μ_{2l} Û_l^X = 0`."

For every scale `κ`, every number `μ`, every radius `r` and all functions `Û^Y`, `Û^X` with
`Û^Y` differentiable at `β = arctan (r / κ)`: with `Ũ = cos β · Û`, the left side
`r d/dr Ũ^Y + 2 Ũ^Y - μ Ũ^X` of the divergence-free condition is `cos β` times the left side of
(5.16). The proof is `physicalRadial_balance`. -/
theorem physicalRadial_divergence_eq (κ μ : ℝ) {UY UX : ℝ → ℝ} (r : ℝ)
    (hY : DifferentiableAt ℝ UY (Real.arctan (r / κ))) :
    r * deriv (physicalRadial κ UY) r + 2 * physicalRadial κ UY r - μ * physicalRadial κ UX r =
      Real.cos (Real.arctan (r / κ)) *
        (1 / 2 * Real.sin (2 * Real.arctan (r / κ)) * deriv UY (Real.arctan (r / κ)) +
          1 / 2 * (3 + Real.cos (2 * Real.arctan (r / κ))) * UY (Real.arctan (r / κ)) -
          μ * UX (Real.arctan (r / κ))) := by
  have h := physicalRadial_balance κ r hY
  rw [radialDivergence] at h
  rw [h, physicalRadial]
  ring

/-- **(5.16), p. 55, as an equivalence.** For every scale `κ`, every `μ`, every radius `r` and
`Û^Y` differentiable at `β = arctan (r / κ)`: the divergence-free condition
`r d/dr Ũ^Y + 2 Ũ^Y - μ Ũ^X = 0` at `r` holds if and only if (5.16) holds at `β`. The factor
`cos β` is positive. -/
theorem physicalRadial_divergence_iff (κ μ : ℝ) {UY UX : ℝ → ℝ} (r : ℝ)
    (hY : DifferentiableAt ℝ UY (Real.arctan (r / κ))) :
    r * deriv (physicalRadial κ UY) r + 2 * physicalRadial κ UY r -
        μ * physicalRadial κ UX r = 0 ↔
      1 / 2 * Real.sin (2 * Real.arctan (r / κ)) * deriv UY (Real.arctan (r / κ)) +
        1 / 2 * (3 + Real.cos (2 * Real.arctan (r / κ))) * UY (Real.arctan (r / κ)) -
        μ * UX (Real.arctan (r / κ)) = 0 := by
  rw [physicalRadial_divergence_eq κ μ (UX := UX) r hY]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (Real.cos_arctan_pos _).ne',
    fun h ↦ by rw [h, mul_zero]⟩

/-- **(5.16) in the variable `β`, p. 55.** For `κ ≠ 0`, `β ∈ (-π/2, π/2)` and `Û^Y`
differentiable at `β`: the divergence-free condition at the radius `r = κ tan β` holds if and
only if `½ sin 2β d/dβ Û^Y + ½ (3 + cos 2β) Û^Y - μ Û^X = 0` at `β`. The paper has `κ = 1`,
`r = tan β`. -/
theorem physicalRadial_divergence_iff_at_tan {κ : ℝ} (hκ : κ ≠ 0) (μ : ℝ) {UY UX : ℝ → ℝ} {β : ℝ}
    (hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hY : DifferentiableAt ℝ UY β) :
    κ * Real.tan β * deriv (physicalRadial κ UY) (κ * Real.tan β) +
        2 * physicalRadial κ UY (κ * Real.tan β) - μ * physicalRadial κ UX (κ * Real.tan β) = 0 ↔
      1 / 2 * Real.sin (2 * β) * deriv UY β + 1 / 2 * (3 + Real.cos (2 * β)) * UY β -
        μ * UX β = 0 := by
  have harc : Real.arctan (κ * Real.tan β / κ) = β := arctan_mul_tan_div hκ hβ
  have hY' : DifferentiableAt ℝ UY (Real.arctan (κ * Real.tan β / κ)) := by
    rw [harc]
    exact hY
  have h := physicalRadial_divergence_iff κ μ (UX := UX) (κ * Real.tan β) hY'
  rw [harc] at h
  exact h

/-! ### The bridge to the angular tables of level 8 -/

/-- **The scalar angular table of the profile is `S_{2(l+1)}`.** For every truncation `L`, every
column `l` and every angle, the cosine sum `scalarAngularBasis L l` that level 8 evaluates is the
zonal harmonic of degree `2 (l + 1)`: the column `l` of the stored array is the mode `Y_{2l}`,
`l ≥ 1`, of (5.15), counted from zero. The proof is the cosine series of `P_{2N}` with the sum
of its coefficients equal to one (`zonalHarmonic_even_eq_cosineSeries`). -/
theorem scalarAngularBasis_eq_zonalHarmonic (L : ℕ) (l : Fin L) (θ : ℝ) :
    scalarAngularBasis L l θ = zonalHarmonic (2 * (l.val + 1)) θ := by
  have hl : l.val + 1 + 1 ≤ L + 1 := by
    have := l.isLt
    omega
  calc scalarAngularBasis L l θ
      = ∑ j ∈ Finset.range (L + 1), (PDE.Analysis.evenCosineCoefficient (l.val + 1) j : ℝ) *
          Real.cos ((2 * j : ℕ) * θ) := by
        rw [scalarAngularBasis, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [evenAngularConversion, Nat.cast_mul, Nat.cast_ofNat]
    _ = ∑ j ∈ Finset.range (l.val + 1 + 1),
          (PDE.Analysis.evenCosineCoefficient (l.val + 1) j : ℝ) *
            Real.cos ((2 * j : ℕ) * θ) := by
        refine (Finset.sum_subset (Finset.range_mono hl) fun j _ hj ↦ ?_).symm
        have hj' : ¬ j ≤ l.val + 1 := by
          rw [Finset.mem_range] at hj
          omega
        simp only [PDE.Analysis.evenCosineCoefficient, hj', ↓reduceIte, Rat.cast_zero, zero_mul]
    _ = zonalHarmonic (2 * (l.val + 1)) θ :=
        (zonalHarmonic_even_eq_cosineSeries (l.val + 1) θ).symm

/-- **The sign of the polar basis.** For every truncation `L`, every column `l` and every angle,
the polar angular table of level 8 is minus the derivative of the zonal harmonic:
`polarAngularBasis L l θ = -S_{2(l+1)}' (θ)`. This is the sign of the authors' code
(`docs/paper_code_map.md`, Section 4: "the evaluation table stores `-S_l'`"). The paper prints
`X_l = +S_l' e_θ`, so a polar coefficient of level 8 is minus the `X` coefficient of the paper.
The proof differentiates `scalarAngularBasis_eq_zonalHarmonic`. -/
theorem polarAngularBasis_eq_neg_zonalHarmonicDeriv (L : ℕ) (l : Fin L) (θ : ℝ) :
    polarAngularBasis L l θ = -zonalHarmonicDeriv (2 * (l.val + 1)) θ := by
  have hfun : scalarAngularBasis L l = zonalHarmonic (2 * (l.val + 1)) :=
    funext (scalarAngularBasis_eq_zonalHarmonic L l)
  have h1 := hasDerivAt_scalarAngularBasis L l θ
  rw [hfun] at h1
  have h := h1.unique (hasDerivAt_zonalHarmonic (2 * (l.val + 1)) θ)
  linarith

/-- **The scalar angular table of the eigenfunction is `S_{2l+1}`.** For every truncation `L`,
every column `l` and every angle, the cosine sum `Eigenpair.scalarAngularBasis L l` is the zonal
harmonic of degree `2l + 1`: the column `l` is the mode `Y_{2l-1}`, `l ≥ 1`, of (5.15), counted
from zero. The proof is `zonalHarmonic_odd_eq_cosineSeries`. -/
theorem eigenScalarAngularBasis_eq_zonalHarmonic (L : ℕ) (l : Fin L) (θ : ℝ) :
    Eigenpair.scalarAngularBasis L l θ = zonalHarmonic (2 * l.val + 1) θ := by
  have hl : l.val + 1 ≤ L := l.isLt
  calc Eigenpair.scalarAngularBasis L l θ
      = ∑ j ∈ Finset.range L, (PDE.Analysis.oddCosineCoefficient l.val j : ℝ) *
          Real.cos ((2 * j + 1 : ℕ) * θ) := by
        rw [Eigenpair.scalarAngularBasis, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Eigenpair.angularConversion, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one]
    _ = ∑ j ∈ Finset.range (l.val + 1), (PDE.Analysis.oddCosineCoefficient l.val j : ℝ) *
          Real.cos ((2 * j + 1 : ℕ) * θ) := by
        refine (Finset.sum_subset (Finset.range_mono hl) fun j _ hj ↦ ?_).symm
        have hj' : ¬ j ≤ l.val := by
          rw [Finset.mem_range] at hj
          omega
        simp only [PDE.Analysis.oddCosineCoefficient, hj', ↓reduceIte, Rat.cast_zero, zero_mul]
    _ = zonalHarmonic (2 * l.val + 1) θ := (zonalHarmonic_odd_eq_cosineSeries l.val θ).symm

/-- **The sign of the polar basis of the eigenfunction.** For every truncation `L`, every column
`l` and every angle, `Eigenpair.polarAngularBasis L l θ = -S_{2l+1}' (θ)`. The proof
differentiates `eigenScalarAngularBasis_eq_zonalHarmonic`. -/
theorem eigenPolarAngularBasis_eq_neg_zonalHarmonicDeriv (L : ℕ) (l : Fin L) (θ : ℝ) :
    Eigenpair.polarAngularBasis L l θ = -zonalHarmonicDeriv (2 * l.val + 1) θ := by
  have hfun : Eigenpair.scalarAngularBasis L l = zonalHarmonic (2 * l.val + 1) :=
    funext (eigenScalarAngularBasis_eq_zonalHarmonic L l)
  have h1 := Eigenpair.hasDerivAt_scalarAngularBasis L l θ
  rw [hfun] at h1
  have h := h1.unique (hasDerivAt_zonalHarmonic (2 * l.val + 1) θ)
  linarith

/-- **A meridional mode of level 8 in the harmonics of the paper.** For every candidate, every
column `l`, every radius `r > 0` and all angles, the mode `cartesianMeridionalMode l` of level 8
is `Ũ^Y (r) Y_{2(l+1)} + Ũ^X (r) X_{2(l+1)}` with `Ũ^Y = physicalRadialMode` of the radial column
and `Ũ^X = -physicalPolarMode`: the polar factor of level 8 enters with a minus sign, because its
angular table is `-S'`. This is `cartesianMeridionalMode_point` with the two bridge lemmas. -/
theorem cartesianMeridionalMode_point_harmonic {M L : ℕ} (B : CandidateCoefficients M L)
    (l : Fin L) {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianMeridionalMode l (point r θ φ) =
      physicalRadialMode B.scale (fun m ↦ B.radial m l) r • harmonicY (2 * (l.val + 1)) θ φ -
        physicalPolarMode B.scale (fun m ↦ B.radial m l) l r •
          harmonicX (2 * (l.val + 1)) θ φ := by
  rw [B.cartesianMeridionalMode_point l hr θ φ, scalarAngularBasis_eq_zonalHarmonic,
    polarAngularBasis_eq_neg_zonalHarmonicDeriv, harmonicY, harmonicX, vectorHarmonicAt_radial,
    vectorHarmonicAt_polar, smul_smul, smul_smul, mul_neg, neg_smul, sub_eq_add_neg]

end NavierStokes.Nonuniqueness.Exact.Construction
