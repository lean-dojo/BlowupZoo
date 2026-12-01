/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Stationary.ConvectionStrain

/-!
# Appendix A of Hou, Wang and Yang: the Sobolev and strain estimates

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Appendix A (pp. 70-71):

> **Lemma 6 (Sobolev estimates)** For `f, g ∈ H¹(ℝ³; ℝᵐ)`, we have
> `‖f g‖_{L²} ≤ K₄ ‖∇f‖_{L²} ‖g‖_{L²}^{1/2} ‖∇g‖_{L²}^{1/2}`, `K₄ := 2 / (3^{3/4} π)` (A.1).
> In particular, taking `g = f` gives
> `‖f‖²_{L⁴} ≤ K₄ ‖f‖_{L²}^{1/2} ‖∇f‖_{L²}^{3/2} ≤ (‖f‖²_{L²} + ‖∇f‖²_{L²}) / (2π)`.
>
> **Lemma 7** Let `f ∈ H¹_σ(ℝ³)` and `Sf = (∇f + ∇ᵀf)/2`. For vector fields `g, h` with
> `gh := g ⊗ h ∈ L²(ℝ³)`, `|⟨g ⊗ h, Sf⟩| ≤ (1/√3) ‖∇f‖₂ ‖gh‖₂` (A.2).

## Motivation

Which two inequalities carry the constants `K₄` and `1/√3` into the quadratic estimates
(4.40) and (4.54) of the paper, and on what do they rest?

## The idea

Lemma 6 is Hölder's inequality and interpolation between `L²` and `L⁶`, with the sharp
constant `K_s = 2^{2/3} / (√3 π^{2/3})` of the Sobolev inequality `‖u‖₆ ≤ K_s ‖∇u‖₂` on `ℝ³`,
which the paper quotes from Talenti and which is proved in
`SobolevSpace.Inequalities.toReal_eLpNorm_six_le_sharp`.
Lemma 7 is a pointwise inequality for symmetric trace-free matrices, together with
`‖Sf‖₂² = ½ ‖∇f‖₂²` for a divergence-free `f`.

## Main results

* `sobolev_six_le` (all `m`): `‖u‖₆ ≤ K_s ‖∇u‖₂` for `u ∈ H¹(ℝ³; ℝᵐ)`.
* `sobolev_product_le` (all `m`): (A.1).
* `sobolev_four_sq_le`, `sobolev_four_sq_le_add` (all `m`): the two `L⁴` bounds.
* `integral_strain_sq_eq` (all divergence-free `f ∈ H¹(ℝ³)³`): `‖Sf‖₂² = ½ ‖∇f‖₂²`.
* `abs_tensor_strain_le` (all divergence-free `f ∈ H¹(ℝ³)³`, all `g`, `h` with `|g| |h| ∈ L²`):
  (A.2).

Neither lemma has a hypothesis beyond the printed ones.

## Readings

* An element of `H¹(ℝ³; ℝᵐ)` is a family `f : Fin m → H¹(ℝ³)`, with
  `‖f‖₂² = ∑ᵢ ‖fᵢ‖₂²` and `‖∇f‖₂² = ∑ᵢ ‖∇fᵢ‖₂²`. `f g` is the tensor product, whose length at a
  point is the product of the lengths, and `‖f‖_{L⁴}` is the `L⁴` norm of the length of `f`.
* The paper passes from the scalar Sobolev inequality to fields by applying it to `|u|` with
  `|∇|u|| ≤ |∇u|`. The proof here applies it to each component and uses Minkowski's inequality
  in `L³` for the squares of the components. The constant is the same.
* In Lemma 7, `gh ∈ L²` is read as `|g| |h| ∈ L²` (norms of matrices are Frobenius norms,
  Section 1.7), and `⟨g ⊗ h, Sf⟩ = ∫ ∑ᵢⱼ gᵢ hⱼ (Sf)ᵢⱼ`.

## Relations

These are the theorems of
`PDE/Fluid/NavierStokes/Stationary/SharpProduct.lean`
and `PDE/Fluid/NavierStokes/Stationary/StrainPairing.lean` under the names of the
paper. The scalar Sobolev inequality of the proof of Lemma 6 is in
`PDE/Fluid/NavierStokes/Stationary/SharpSobolev.lean`, and the value of its
constant (`SobolevSpace.Inequalities.sharpSobolevConstant_three`) in
`Upstream/PDEAtlas/Spaces/Sobolev/Inequalities/Sobolev/Sharp/`. `Profile.abs_convectionTrilinear_le`
and the estimates of `Eigenpair/Coercivity.lean` use them through
`NavierStokes.Stationary.abs_convectionTrilinear_self_le` and its companions.

## What stays open

Nothing in Lemmas 6 and 7. That `K_s` is the best constant is not proved and is not used.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Inequalities
open scoped ENNReal Sobolev SobolevSpace.WholeSpaceHilbert Real

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-- **The Sobolev inequality in the proof of Lemma 6**, p. 70: `‖u‖_{L⁶} ≤ K_s ‖∇u‖_{L²}`,
`K_s = 2^{2/3} / (√3 π^{2/3})`, for `u ∈ H¹(ℝ³; ℝᵐ)`. The case `m = 1` is
`SobolevSpace.Inequalities.toReal_eLpNorm_six_le_sharp`. -/
theorem sobolev_six_le {m : ℕ} (u : Fin m → H¹(ℝ^3)) :
    (eLpNorm (familyRepresentative u) 6 volume).toReal ≤
      2 ^ (2 / 3 : ℝ) / (√3 * π ^ (2 / 3 : ℝ)) *
        √(∑ i, ‖Stationary.scalarGradientCLM (u i)‖ ^ 2) := by
  rw [← sharpSobolevConstant_three]
  exact toReal_eLpNorm_six_familyRepresentative_le u

/-- **Lemma 6, (A.1)**, p. 70: for `f, g ∈ H¹(ℝ³; ℝᵐ)`,
`‖f g‖_{L²} ≤ K₄ ‖∇f‖_{L²} ‖g‖_{L²}^{1/2} ‖∇g‖_{L²}^{1/2}` with `K₄ = 2 / (3^{3/4} π)`. -/
theorem sobolev_product_le {m : ℕ} (f g : Fin m → H¹(ℝ^3)) :
    (eLpNorm (fun x ↦ ‖familyRepresentative f x‖ * ‖familyRepresentative g x‖) 2
        volume).toReal ≤
      2 / (3 ^ (3 / 4 : ℝ) * π) * √(∑ i, ‖Stationary.scalarGradientCLM (f i)‖ ^ 2) *
        √(∑ i, ‖wkpBaseCoordinateCLM (g i)‖ ^ 2) ^ (1 / 2 : ℝ) *
        √(∑ i, ‖Stationary.scalarGradientCLM (g i)‖ ^ 2) ^ (1 / 2 : ℝ) :=
  toReal_eLpNorm_norm_mul_norm_familyRepresentative_le f g

/-- **Lemma 6, the first `L⁴` bound**, p. 70: for `f ∈ H¹(ℝ³; ℝᵐ)`,
`‖f‖²_{L⁴} ≤ K₄ ‖f‖_{L²}^{1/2} ‖∇f‖_{L²}^{3/2}`. -/
theorem sobolev_four_sq_le {m : ℕ} (f : Fin m → H¹(ℝ^3)) :
    (eLpNorm (familyRepresentative f) 4 volume).toReal ^ 2 ≤
      2 / (3 ^ (3 / 4 : ℝ) * π) * √(∑ i, ‖wkpBaseCoordinateCLM (f i)‖ ^ 2) ^ (1 / 2 : ℝ) *
        √(∑ i, ‖Stationary.scalarGradientCLM (f i)‖ ^ 2) ^ (3 / 2 : ℝ) :=
  toReal_eLpNorm_four_familyRepresentative_sq_le f

/-- **Lemma 6, the second `L⁴` bound**, p. 70: for `f ∈ H¹(ℝ³; ℝᵐ)`,
`‖f‖²_{L⁴} ≤ (‖f‖²_{L²} + ‖∇f‖²_{L²}) / (2π)`. -/
theorem sobolev_four_sq_le_add {m : ℕ} (f : Fin m → H¹(ℝ^3)) :
    (eLpNorm (familyRepresentative f) 4 volume).toReal ^ 2 ≤
      (∑ i, ‖wkpBaseCoordinateCLM (f i)‖ ^ 2 +
        ∑ i, ‖Stationary.scalarGradientCLM (f i)‖ ^ 2) / (2 * π) :=
  toReal_eLpNorm_four_familyRepresentative_sq_le_add f

/-- **The norm of the strain in the proof of Lemma 7**, p. 71: for a divergence-free
`f ∈ H¹(ℝ³)³`, `‖Sf‖₂² = ½ ‖∇f‖₂²`, with the Frobenius norm of the matrix `Sf`. -/
theorem integral_strain_sq_eq {f : H} (hf : Stationary.divergenceCLM f = 0) :
    ∫ x, ∑ i, ∑ j, Stationary.strain f x i j ^ 2 = 1 / 2 * ‖Stationary.gradientCLM f‖ ^ 2 :=
  Stationary.integral_sum_strain_sq hf

/-- **Lemma 7, (A.2)**, p. 71: for a divergence-free `f ∈ H¹(ℝ³)³` with strain
`Sf = (∇f + ∇ᵀf)/2` and vector fields `g`, `h` with `|g| |h| ∈ L²(ℝ³)`,
`|⟨g ⊗ h, Sf⟩| ≤ (1/√3) ‖∇f‖₂ ‖gh‖₂`. -/
theorem abs_tensor_strain_le {f : H} (hf : Stationary.divergenceCLM f = 0) {g h : ℝ^3 → ℝ^3}
    (hgh : MemLp (fun x ↦ ‖g x‖ * ‖h x‖) 2 volume) :
    |∫ x, ∑ i, ∑ j, g x i * h x j * Stationary.strain f x i j| ≤
      1 / √3 * ‖Stationary.gradientCLM f‖ *
        (eLpNorm (fun x ↦ ‖g x‖ * ‖h x‖) 2 volume).toReal :=
  Stationary.abs_integral_tensor_strain_le hf hgh

end NavierStokes.Nonuniqueness.Exact
