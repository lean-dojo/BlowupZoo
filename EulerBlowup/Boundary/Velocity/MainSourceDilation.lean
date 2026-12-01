/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.MainTerms
public import EulerBlowup.Boundary.Stability.Linearization
public import EulerBlowup.Boundary.Normalization.Scaling
public import PDE.FDeriv.PartialDeriv.DilationFamily

/-!
# The main source under the dilations of the cell

## Motivation

The scale `C_l` of the rescaled Euler system changes in time, and the main source of the 3D
velocity depends on the scale. How does the main source at one scale relate to the main source
at another scale, when the vorticity and the stream are dilated accordingly? (step 2 of the
Euler outline, the main terms of the velocity; the continuity of the scale functionals in step
4 uses it; question `bb-steps`)

## The idea

For `a, l > 0` the dilation `x ↦ l x` maps the cell at the scale `a l` onto the cell at the
scale `a`, and a stream function `φ` of `ω` at the scale `a` gives the stream function
`l⁻² φ(l x)` of `ω(l x)` at the scale `a l` (`IsRescaledStream.const_mul_comp_smul`). The
radius, the integrating factor and the cutoffs `χᵢ` of Part I (6.18) are functions of `a l x`,
so the localized quantities of Section 6.2 at the scale `a l` are the dilations of those at the
scale `a`; the factor `l⁻²` of the stream is absorbed by the two derivatives of the cutoff in the
commutator source `Z₁,₄` and by the factor `C_l²` of the potential source `Z₂,₄`. The one term of
the main source `Ω = Ω† χ₄ - Z` of (6.40) that is not covariant is the rank-one correction
`∂_xy Z₂,₄(0) (-Δκ)` with the fixed profile `κ`:

`Ω(a l, ω(l ·), l⁻² φ(l ·))(x) = Ω(a, ω, φ)(l x) + ∂_xy Z₂,₄(0) (l² (-Δκ)(x) - (-Δκ)(l x))`,

and the last factor vanishes on the disc of radius `min(1, 1/l)`, where `-Δκ = x y`. The strain
`u_x(0)` does not change. The identities of the localized quantities and of the main source need
no regularity: the derivatives of a dilation are the dilated derivatives for every function
(`partialDeriv_comp_smul`).

## Main results

* `mainSource_mul_comp_smul`: the main source under a dilation, with the rank-one term (all
  `l ≠ 0`, all scales, all functions `ω`, `φ`).
* `rescaledStrain_mul_comp_smul`: the strain of `l⁻² φ(l ·)` at the scale `a l` is the strain of
  `φ` at the scale `a` (all differentiable streams).
* `commutatorSource_mul_comp_smul`, `potentialSource_mul_comp_smul`: the two sources are
  covariant; `localCutoff_mul`, `integratingFactor_mul`,
  `weightedVorticity_mul_comp_smul`, `weightedStream_mul_comp_smul`: the localized quantities.

## Relations

The localized quantities and the main source are defined in `Localized/Setting.lean` and
`MainTerms.lean`, the strain in `Stability/Linearization.lean`, the dilation of a rescaled
stream in `Normalization/Scaling.lean`. `Stability/ScaleContinuity.lean` uses the two headline
identities to compare the scale functionals of an admissible history at two times. No other
module uses them.

## What stays open

Nothing in this module: it proves identities.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.12)-(6.19), (6.34), (6.40).
-/

@[expose] public noncomputable section

open PDE (laplacian)

open PDE (laplacian_comp_smul partialDeriv_comp_smul partialDeriv_comp_smul_eq
  partialDeriv_const_smul)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

variable {a l : ℝ}

/-- A coordinate derivative of `y ↦ A f(y)` is `A ∂ᵢf`, for every `f`. -/
private theorem partialDeriv_const_mul (i : Fin 2) (A : ℝ) (f : ℝ^2 → ℝ) (x : ℝ^2) :
    (∂[i] (fun y ↦ A * f y)) x = A * (∂[i] f) x := by
  have h := partialDeriv_const_smul (i := i) (f := f) (x := x) A
  simpa only [smul_eq_mul] using h

/-- The cutoff `χᵢ` at the scale `a l` is the dilation by `l` of the cutoff at the scale `a`. -/
theorem localCutoff_mul (a l : ℝ) (i : ℕ) (x : ℝ^2) :
    localCutoff (a * l) i x = localCutoff a i (l • x) := by
  simp only [localCutoff, SobolevSpace.Approximation.radialCutoff, cutoffRadius, inv_inv,
    smul_smul, mul_assoc]

/-- The integrating factor at the scale `a l` is the dilation of that at the scale `a`. -/
theorem integratingFactor_mul (a l : ℝ) (x : ℝ^2) :
    integratingFactor (a * l) x = integratingFactor a (l • x) := by
  simp only [integratingFactor, ← radius_smul]

/-- The weighted vorticity of the dilated vorticity is the dilated weighted vorticity. -/
theorem weightedVorticity_mul_comp_smul (a l : ℝ) (ω : ℝ^2 → ℝ) (x : ℝ^2) :
    weightedVorticity (a * l) (fun y ↦ ω (l • y)) x = weightedVorticity a ω (l • x) := by
  simp only [weightedVorticity, ← radius_smul, integratingFactor_mul]

/-- The weighted stream of `l⁻² φ(l ·)` is `l⁻²` times the dilated weighted stream of `φ`. -/
theorem weightedStream_mul_comp_smul (a l : ℝ) (φ : ℝ^2 → ℝ) :
    weightedStream (a * l) (fun y ↦ 1 / l ^ 2 * φ (l • y)) =
      fun x ↦ (fun z ↦ 1 / l ^ 2 * weightedStream a φ z) (l • x) := by
  funext x
  simp only [weightedStream, integratingFactor_mul]
  ring

/-- The coordinate derivatives of the cutoff at the scale `a l` are the dilations of `l` times
those at the scale `a`. -/
theorem partialDeriv_localCutoff_mul (a l : ℝ) (i : ℕ) (j : Fin 2) (x : ℝ^2) :
    (∂[j] (localCutoff (a * l) i)) x = l * (∂[j] (localCutoff a i)) (l • x) := by
  rw [show localCutoff (a * l) i = fun y ↦ localCutoff a i (l • y) from
    funext (localCutoff_mul a l i), partialDeriv_comp_smul, smul_eq_mul]

/-- The Laplacian of the cutoff at the scale `a l` is the dilation of `l²` times that at the
scale `a`. -/
theorem laplacian_localCutoff_mul (a l : ℝ) (i : ℕ) (x : ℝ^2) :
    laplacian (localCutoff (a * l) i) x = l ^ 2 * laplacian (localCutoff a i) (l • x) := by
  rw [show localCutoff (a * l) i = fun y ↦ localCutoff a i (l • y) from
    funext (localCutoff_mul a l i), laplacian_comp_smul, smul_eq_mul]

/-- **The commutator source is covariant**: `Z₁,ᵢ` of `l⁻² φ(l ·)` at the scale `a l` is the
dilation of `Z₁,ᵢ` of `φ` at the scale `a`. -/
theorem commutatorSource_mul_comp_smul (hl : l ≠ 0) (a : ℝ) (i : ℕ) (φ : ℝ^2 → ℝ)
    (x : ℝ^2) :
    commutatorSource (a * l) i (fun y ↦ 1 / l ^ 2 * φ (l • y)) x =
      commutatorSource a i φ (l • x) := by
  unfold commutatorSource
  rw [weightedStream_mul_comp_smul, laplacian_localCutoff_mul]
  have hs : ∀ j : Fin 2,
      (∂[j] (fun x ↦ (fun z ↦ 1 / l ^ 2 * weightedStream a φ z) (l • x))) x *
          (∂[j] (localCutoff (a * l) i)) x =
        (∂[j] (weightedStream a φ)) (l • x) * (∂[j] (localCutoff a i)) (l • x) := by
    intro j
    rw [partialDeriv_comp_smul j (fun z ↦ 1 / l ^ 2 * weightedStream a φ z) l x, smul_eq_mul,
      partialDeriv_const_mul, partialDeriv_localCutoff_mul]
    field_simp
  simp only [hs]
  field_simp

/-- **The potential source is covariant**: `Z₂,ᵢ` of `l⁻² φ(l ·)` at the scale `a l` is the
dilation of `Z₂,ᵢ` of `φ` at the scale `a`. -/
theorem potentialSource_mul_comp_smul (hl : l ≠ 0) (a : ℝ) (i : ℕ) (φ : ℝ^2 → ℝ) :
    potentialSource (a * l) i (fun y ↦ 1 / l ^ 2 * φ (l • y)) =
      fun x ↦ potentialSource a i φ (l • x) := by
  funext x
  unfold potentialSource
  rw [weightedStream_mul_comp_smul, localCutoff_mul, ← radius_smul]
  field_simp

/-- The mixed derivative at the origin of the dilated potential source is `l²` times the
original one. -/
theorem mixedDeriv_potentialSource_mul_comp_smul (hl : l ≠ 0) (a : ℝ) (i : ℕ)
    (φ : ℝ^2 → ℝ) :
    (∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
        (potentialSource (a * l) i (fun y ↦ 1 / l ^ 2 * φ (l • y))))) 0 =
      l ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource a i φ))) 0 := by
  rw [potentialSource_mul_comp_smul hl, partialDeriv_comp_smul_eq]
  have h : (fun x : ℝ^2 ↦ l • (∂[(1 : Fin 2)] (potentialSource a i φ)) (l • x)) =
      fun x ↦ (fun z ↦ l * (∂[(1 : Fin 2)] (potentialSource a i φ)) z) (l • x) := rfl
  rw [h, partialDeriv_comp_smul 0 (fun z ↦ l * (∂[(1 : Fin 2)] (potentialSource a i φ)) z) l 0,
    smul_eq_mul, partialDeriv_const_mul, smul_zero]
  ring

/-- **The main source under dilations of the cell**, Part I (6.40): for `l ≠ 0`, the main
source of `(ω(l ·), l⁻² φ(l ·))` at the scale `a l` is the dilation of the main source of
`(ω, φ)` at the scale `a`, up to the rank-one term `∂_xy Z₂,₄(0) (l² (-Δκ) - (-Δκ)(l ·))` of the
fixed profile `κ`. -/
theorem mainSource_mul_comp_smul (hl : l ≠ 0) (a : ℝ) (ω φ : ℝ^2 → ℝ) (x : ℝ^2) :
    mainSource (a * l) (fun y ↦ ω (l • y)) (fun y ↦ 1 / l ^ 2 * φ (l • y)) x =
      mainSource a ω φ (l • x) + (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (potentialSource a 4 φ))) 0 *
        (l ^ 2 * -laplacian correctionProfile x - -laplacian correctionProfile (l • x)) := by
  unfold mainSource correctedSource
  rw [localCutoff_mul, weightedVorticity_mul_comp_smul, commutatorSource_mul_comp_smul hl,
    mixedDeriv_potentialSource_mul_comp_smul hl, potentialSource_mul_comp_smul hl]
  ring

/-- **The strain does not change under dilations of the cell**: the strain of `l⁻² φ(l ·)` at
the scale `a l` is the strain of `φ` at the scale `a`. -/
theorem rescaledStrain_mul_comp_smul (hl : l ≠ 0) (a : ℝ) {φ : ℝ^2 → ℝ}
    (hφ : Differentiable ℝ φ) :
    rescaledStrain (a * l) (fun y ↦ 1 / l ^ 2 * φ (l • y)) = rescaledStrain a φ := by
  unfold rescaledStrain
  have h : (fun x ↦ rescaledVelocity (a * l) (fun y ↦ 1 / l ^ 2 * φ (l • y)) x 0) =
      fun x ↦ (fun z ↦ 1 / l * rescaledVelocity a φ z 0) (l • x) := by
    funext x
    rw [rescaledVelocity_const_mul_comp_smul hφ 1 hl rfl x, PiLp.smul_apply, smul_eq_mul]
  rw [h, partialDeriv_comp_smul 0 (fun z ↦ 1 / l * rescaledVelocity a φ z 0) l 0, smul_eq_mul,
    partialDeriv_const_mul, smul_zero]
  field_simp

end Euler.BoundaryBlowup
