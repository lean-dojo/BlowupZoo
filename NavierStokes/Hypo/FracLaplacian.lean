/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Hypo.Dissipation
import NavierStokes.Hypo.TranslateAverage
import Euler.Analysis.IsometricAction.DerivativeBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Questions.NavierStokes

/-!
# Dissipation by jumps with a Lévy kernel, and the fractional Laplacian `(-Δ)^s`, `0 < s < 1`

## Motivation

Question `unforced` (from Hou's second question), thought experiment `hypo` (the order of the
dissipation): is the fractional Laplacian `(-Δ)^s`, for every `0 < s < 1`, one of the
dissipation operators for which the theorems of this folder are proved? The folder studies
the equation `∂ₜu + (u · ∇)u + ∇p = -ν (-Δ)^s u` without a force, between the unforced Euler
blowup of level 6 and the forced Navier–Stokes blowup of level 7. Its theorems are stated for
an abstract operator, a `Dissipation` of `NavierStokes/Hypo/Dissipation.lean`. The kernel of
the fractional Laplacian is not integrable and the operator is not bounded on `L²`, so the
lift `Dissipation.ofMultiplier` of bounded operators of that module does not apply. This
module builds the operator directly on the smooth fields, for every kernel `k ≥ 0` with
`∫ k(z) min(1, |z|²) dz < ∞`.

## The idea

A kernel `k` on `ℝ³` defines the symmetric singular integral

`𝓛u = ½ ∫ k(z) (2u - u(· + z) - u(· - z)) dz`.

For a smooth field `A` all of whose derivatives are square integrable, the second difference
under the integral is small for short jumps and bounded for long ones:

`‖2A - A(· + z) - A(· - z)‖₂ ≤ min(4‖A‖₂, ‖∇²A‖₂ |z|²)`.

So the integral converges absolutely in `L²` when the weight `k(z) min(1, |z|²)` is integrable,
and no principal value is needed. This is the only hypothesis on the kernel; for `k ≥ 0` it
says that `k(z) dz` is a Lévy measure. The operator commutes with the translations, and the
translation orbit of `𝓛A` can be differentiated under the integral sign. So `𝓛A` is again a
smooth field all of whose derivatives are square integrable, and the derivatives commute with
`𝓛`. The pairing of a field with its image is `½ ∫ k(z) ‖u - u(· + z)‖₂² dz`, which is
nonnegative for `k ≥ 0`. These are the properties that a dissipation operator must have. The
kernel `|z|^{-(3 + 2s)}` has an integrable weight for `0 < s < 1`.

In Lean the integral is a Bochner integral in `L²(ℝ³; V)` (`levyIntegral`), for a real normed
value space `V`, with `u(· ± z)` the translates `EulerLpTranslation.translation (±z) u`. The
second difference is written as the sum of the two first differences,
`2u - u(· + z) - u(· - z) = (u - u(· + z)) + (u - u(· - z))`, and the integrand is defined in
that form with the factor `½` inside (`levyIntegrand`); `levyIntegral_eq` is the displayed
formula. Below, `∇A`, `∇²A`, `∇³A` stand for the `L²` classes `A.derivative.toLp`,
`A.derivative.derivative.toLp`, `A.derivative.derivative.derivative.toLp` of the Fréchet
derivatives, with the operator norm at each point. The final statements for values in `ℝ³`
write the translates as `EulerMeanSolenoidal.translation (±z) u`, the same map by `rfl`, as in
`NavierStokes/Hypo/Dissipation.lean`.

The steps, for a kernel `k` with integrable weight `w` (`levyWeight`) and smooth fields `A`,
`B` with values in `V`:

* `norm_secondDifference_le`: `‖2A - A(· + z) - A(· - z)‖₂ ≤ ‖∇²A‖₂ |z|²`. The second difference
  is a first difference of the first difference `A - A(· + z)`, whose translation orbit has the
  derivative `∇A - ∇A(· + z)`.
* `levyIntegrand_integrable`: the integrand of `𝓛A` is integrable, and `norm_levyIntegral_le`:
  `‖𝓛A‖₂ ≤ (∫ |w|) (2‖A‖₂ + ‖∇²A‖₂)`.
* `norm_levyIntegral_sub_le`: `‖𝓛A - 𝓛B‖₂ ≤ (∫ |w|) (2‖A - B‖₂ + ‖∇²A - ∇²B‖₂)`, from
  `levyIntegral_sub`: `𝓛(u - v) = 𝓛u - 𝓛v` when both integrands are integrable.
* `translation_levyIntegral`: `𝓛` commutes with the translations (every `k`, every `u` in `L²`,
  complete `V`).
* `levyIntegral_hasFDerivAt`: for complete `V` the orbit `a ↦ 𝓛(A(· + a))` is differentiable,
  with derivative the curried singular integral of the translated derivative field
  (differentiation under the integral, with the derivatives of the integrands dominated by
  `|w| (2‖∇A‖₂ + ‖∇³A‖₂)` uniformly in `a`), and `levyIntegral_contDiff`: the orbit is smooth.
  The induction on the order of differentiability runs over all complete value spaces, as the
  induction for the translation orbit in `Euler/Analysis/Lp/Smooth/Field/Basic.lean`.
* `levyField`: for values in `ℝ³`, the smooth field with `L²` class `𝓛A` (`levyField_toLp`);
  `levyField_word`: `∂^w 𝓛A = 𝓛 ∂^w A` in `L²` for every word `w`; `levyField_continuous`: `𝓛`
  maps a path of fields with continuous jets to such a path. So the `L²` classes of the images
  under the two dissipation operators of this module are the singular integrals
  (`Dissipation.ofLevyKernel_toLp`, `Dissipation.fractional_toLp`).
* `inner_levyIntegral`: for `u` in `L²(ℝ³; H)`, `H` a real Hilbert space, and every kernel `k`,
  `⟨u, 𝓛u⟩ = ½ ∫ k(z) ‖u - u(· + z)‖₂² dz` when the integrand of `𝓛u` is integrable;
  `inner_levyIntegral_nonneg`: `⟨u, 𝓛u⟩ ≥ 0` for `k ≥ 0` and every `u` in `L²`;
  `inner_levyIntegral_comm`: `⟨v, 𝓛u⟩ = ⟨𝓛v, u⟩` when the integrands of `𝓛u` and `𝓛v` are
  integrable.
* `integrable_levyWeight_fracKernel`: for `k(z) = |z|^{-(3 + 2s)}` (`fracKernel`) the weight
  times the surface factor `r²` is, in the radial variable, `r^{1-2s}` on `(0, 1]` and
  `r^{-1-2s}` on `(1, ∞)`; so the weight is integrable on `ℝ³` for `0 < s < 1`.

For an integrable kernel `q` the singular integral splits. For every `u` in `L²(ℝ³; V)`, `V`
complete, `𝓛u = (∫ q) u - ∫ p(z) u(· + z) dz` with `p(z) = ½ (q(z) + q(-z))`
(`levyIntegral_of_integrable`), that is `𝓛u = (∫ q) u - p * u` with the convolution of the PDE
library on `L²` (`levyIntegral_eq_smul_sub_convolution`). So for an integrable kernel the
singular integral depends only on the even part of the kernel, and it is the bounded jump
operator `u ↦ (∫ p) u - p * u` of `NavierStokes/Hypo/Dissipation.lean`.

## Main results

* **definition** `NavierStokes.Hypo.levyIntegral`: the singular integral
  `½ ∫ k(z) (2u - u(· + z) - u(· - z)) dz` of a kernel `k` on `ℝ³` at `u` in `L²(ℝ³; V)`, a
  Bochner integral in `L²`. By the convention of the Bochner integral it is zero when the
  integrand is not integrable.
* **definition** `NavierStokes.Hypo.Dissipation.ofLevyKernel`: for every kernel `k ≥ 0` on `ℝ³`
  with `k(z) min(1, |z|²)` integrable (a Lévy measure), the singular integral of `k` is a
  dissipation operator on the smooth fields all of whose derivatives are square integrable.
  The kernel need not be integrable.
* **definition** `NavierStokes.Hypo.Dissipation.fractional`: the case `k(z) = |z|^{-(3 + 2s)}`,
  `0 < s < 1`: the singular integral of the fractional Laplacian `(-Δ)^s` without its
  normalizing constant. So every theorem of this folder about an abstract dissipation operator
  holds for it, for the whole range `0 < s < 1`.
* **general lemma** `NavierStokes.Hypo.Dissipation.ofKernel_eq_ofLevyKernel`: for every even
  integrable kernel `k ≥ 0` the two constructions of its jump operator give the same dissipation
  operator: `Dissipation.ofKernel k = Dissipation.ofLevyKernel k`. For a kernel that is not
  even they need not agree (on paper; no Lean statement).
* **general lemma** `NavierStokes.Hypo.Dissipation.ofLevyKernel_eq_ofKernel`: for every integrable
  `q ≥ 0`, even or not, `Dissipation.ofLevyKernel q = Dissipation.ofKernel p` with `p` the
  symmetrization `½ (q(z) + q(-z))` of `q`.
* **family** `NavierStokes.Hypo.Dissipation.truncatedFractional_eq_ofLevyKernel`: the kernel
  `|z|^{-(3 + 2s)}` cut off below a length `ε`, for every `s > 0` and `ε > 0`: the operator
  `Dissipation.truncatedFractional s ε` is `Dissipation.ofLevyKernel` of that kernel.
* **general lemma** `NavierStokes.Hypo.levyIntegral_eq_smul_sub_convolution`: for all integrable
  kernels `q` and `p` with `p(z) = ½ (q(z) + q(-z))`, a complete value space `V` and every `u` in
  `L²(ℝ³; V)`: `𝓛u = (∫ q) u - p * u`, with `𝓛` the singular integral of `q`.
* **general lemma** `NavierStokes.Hypo.Dissipation.inner_ofLevyKernel`: for every kernel `k ≥ 0`
  with integrable weight and every smooth field `A`, the dissipated energy is
  `⟨A, 𝓛A⟩ = ½ ∫ k(z) ‖A - A(· + z)‖₂² dz`.
* **general lemma** `NavierStokes.Hypo.Dissipation.inner_ofLevyKernel_comm`: for every kernel
  `k ≥ 0` with integrable weight the operator is symmetric on the smooth fields:
  `⟨B, 𝓛A⟩ = ⟨𝓛B, A⟩`.

## Relations

Used here: the structure `NavierStokes.Hypo.Dissipation`, the bounded jump operators
`NavierStokes.Hypo.Dissipation.ofKernel` and `NavierStokes.Hypo.Dissipation.truncatedFractional`
and `NavierStokes.Hypo.Dissipation.ext` (two dissipation operators that agree in `L²` on every
smooth field are equal), all of `NavierStokes/Hypo/Dissipation.lean`;
`NavierStokes.Hypo.integrable_smul_translation` of `NavierStokes/Hypo/TranslateAverage.lean`;
the translations of `Euler/Analysis/Lp/Translation.lean`;
`Euler.IsometricAction.norm_sub_le_of_hasFDerivAt` (a difference along an orbit of isometries
is bounded by the derivative of the orbit); the `L²` convolution
`PDE.Analysis.convolutionL2CLM` of the PDE library; the lemmas `derivativeMap_translation` of
`Euler/Analysis/Lp/Smooth/Field/Basic.lean` and `jetLp_eq_word_reassembly` of
`Euler/LocalTheory/Sobolev/HelmholtzField.lean`.

Generalized here: `NavierStokes.Hypo.Dissipation.ofKernel` (integrable kernels, bounded
operators) to the kernels with integrable Lévy weight. On the even integrable kernels the two
constructions agree: `NavierStokes.Hypo.Dissipation.ofKernel_eq_ofLevyKernel` is a corollary of
`NavierStokes.Hypo.Dissipation.ofLevyKernel_eq_ofKernel`, and
`NavierStokes.Hypo.Dissipation.truncatedFractional_eq_ofLevyKernel` is an instance of the
first. `NavierStokes.Hypo.Dissipation.ofLevyKernel_eq_ofKernel_evenPart` is the second with the
symmetrization written out. The equalities are equalities of the structures `Dissipation`.

Used later: `NavierStokes/Hypo/FourierSymbol.lean` computes the quadratic form `⟨A, 𝓛A⟩` of the
fractional kernel on the Fourier side
(`NavierStokes.Hypo.Dissipation.inner_fractional_eq_fourierSq`), in the convention
`e^{2πi x · ξ}` of Mathlib's Fourier transform; its
`NavierStokes.Hypo.integral_fracKernel_mul_one_sub_cos` is the homogeneity of the symbol in
that convention. `NavierStokes/Hypo/FourierMultiplier.lean` proves that the singular integral
of a kernel is the Fourier multiplier with the symbol `∫ k(z) (1 - cos (2π z·ξ)) dz` on the
fields at which it converges absolutely in `L²` (`NavierStokes.Hypo.fourier_levyIntegral`,
`NavierStokes.Hypo.Dissipation.fourier_fractional`). `NavierStokes/Hypo/Normalization.lean`
names the constant (`NavierStokes.Hypo.Dissipation.fourier_fractional_eq_fracConstant_mul`).
The comparison theorems for these operators are
`NavierStokes.Hypo.initialDatum_gradient_gt_of_small_viscosity_fractional`
(`NavierStokes/Hypo/Vanishing.lean`), `NavierStokes.Hypo.exists_gradient_gt_of_farMass_le` and
`NavierStokes.Hypo.exists_gradient_gt_of_small_order` (`NavierStokes/Hypo/SmallOrder.lean`) and
`NavierStokes.Hypo.exists_gradient_gt_of_small_order_normalized`
(`NavierStokes/Hypo/Normalization.lean`).

## What stays open

* The operator `Dissipation.fractional` is not normalized. On a plane wave `e^{i x · ξ}`
  (frequency `ξ` in radians per unit length) the singular integral of the kernel
  `|z|^{-(3 + 2s)}` acts as the multiplication by
  `∫ (1 - cos (z · ξ)) |z|^{-(3 + 2s)} dz = C_s |ξ|^{2s}`, by the scaling and the rotation
  invariance of the kernel. Hence `𝓛 = C_s (-Δ)^s` with the positive constant
  `C_s = ∫ (1 - cos z₁) |z|^{-(3 + 2s)} dz = π^{3/2} |Γ(-s)| / (4^s Γ(3/2 + s))`, and `C_s` is
  not divided out. No statement of this file mentions the Fourier transform, the constant
  `C_s` or the pointwise values of `𝓛u`. The identity of the integral with `C_s |ξ|^{2s}` is
  `integral_fracKernel_mul_one_sub_cos_inner` of `NavierStokes/Hypo/Normalization.lean`
  (`C_s = fracConstant s`); the value in Gamma functions is on paper only. The constant is not
  evaluated in `NavierStokes/Hypo/FourierSymbol.lean` or
  `NavierStokes/Hypo/FourierMultiplier.lean` either.
* No operator `(-Δ)^s` on a domain is defined. Nothing is said about a domain of `𝓛` or about
  self-adjointness: the symmetry is proved where the integrands are integrable.
* On paper the operator depends only on the even part of the kernel on smooth fields: for a
  kernel that is not even it is the operator of the symmetrized kernel `½ (k(z) + k(-z))`. In
  Lean this is proved for integrable kernels (`levyIntegral_of_integrable`).
* For an even kernel `k` and a field `u` such that `z ↦ k(z) (u - u(· + z))` is integrable in
  `L²`, the singular integral is `∫ k(z) (u - u(· + z)) dz` (`levyIntegral_eq_of_even`). On
  paper this hypothesis holds for a smooth field when `∫ |k(z)| min(1, |z|) dz < ∞`, which for
  the kernel `|z|^{-(3 + 2s)}` means `0 < s < 1/2`; that is not proved in this file.
* The module builds operators. It constructs no solution of an equation with one of them.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. 136 (2012), 521–573: the fractional Laplacian as a singular integral
  of second differences (Lemma 3.2), its Fourier symbol (Proposition 3.3) and its normalizing
  constant.
* M. Kwaśnicki, *Ten equivalent definitions of the fractional Laplace operator*, Fract. Calc.
  Appl. Anal. 20 (2017), 7–51, [arXiv:1507.07356](https://arxiv.org/abs/1507.07356): the
  singular-integral definitions and the constant.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanClassical
  EulerOrdinarySobolev Euler.VolterraConvolution Euler.MeanSmoothRepresentative
  Euler.ParameterWordGevrey Euler.LpFiniteTensor Euler.LpDerivative Finset
open scoped ContDiff Topology

namespace NavierStokes.Hypo

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

/-! ### The singular integral of a Lévy kernel on `L²` -/

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The weight `k(z) min(1, |z|²)` of a kernel `k` on `ℝ³`. Its integrability is the hypothesis
on the kernel in this file: `|k(z)| min(1, |z|²)` times `2‖A‖₂ + ‖∇²A‖₂` bounds the `L²` norm of
the integrand `½ k(z) (2A - A(· + z) - A(· - z))` at a smooth field `A`
(`norm_levyIntegrand_le`). -/
def levyWeight (k : ℝ^3 → ℝ) (z : ℝ^3) : ℝ := k z * min 1 (‖z‖ ^ 2)

/-- A kernel with integrable weight is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_of_levyWeight {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) :
    AEStronglyMeasurable k volume := by
  have hm : Measurable fun z : ℝ^3 ↦ (min 1 (‖z‖ ^ 2))⁻¹ :=
    (measurable_const.min (measurable_norm.pow_const 2)).inv
  refine (hk.aestronglyMeasurable.mul hm.aestronglyMeasurable).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ^3))] with z hz
  have hz0 : z ≠ 0 := hz
  have h0 : min 1 (‖z‖ ^ 2) ≠ 0 := (lt_min one_pos (pow_pos (norm_pos_iff.mpr hz0) 2)).ne'
  change k z * min 1 (‖z‖ ^ 2) * (min 1 (‖z‖ ^ 2))⁻¹ = k z
  rw [mul_inv_cancel_right₀ h0]

/-- An integrable kernel has integrable Lévy weight. -/
theorem integrable_levyWeight_of_integrable {k : ℝ^3 → ℝ} (hk : Integrable k) :
    Integrable (levyWeight k) := by
  have hm : Measurable fun z : ℝ^3 ↦ min 1 (‖z‖ ^ 2) :=
    measurable_const.min (measurable_norm.pow_const 2)
  refine hk.norm.mono' (hk.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  rw [levyWeight, norm_mul, Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]
  exact mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)

/-- The integrand `½ k(z) (2u - u(· + z) - u(· - z))` of the singular integral of a kernel `k`,
with the second difference written as the sum of the two first differences: for each jump `z`
an element of `L²(ℝ³; V)`. -/
def levyIntegrand (k : ℝ^3 → ℝ) (u : L2Space V) (z : ℝ^3) : L2Space V :=
  (k z / 2) • ((u - translation z u) + (u - translation (-z) u))

/-- The singular integral `½ ∫ k(z) (2u - u(· + z) - u(· - z)) dz` of a kernel `k`, a Bochner
integral in `L²(ℝ³; V)` (`levyIntegral_eq` is this formula). By the convention of the Bochner
integral it is zero when the integrand is not integrable, and when `V` is not complete. -/
def levyIntegral (k : ℝ^3 → ℝ) (u : L2Space V) : L2Space V := ∫ z, levyIntegrand k u z

/-- The singular integral is `½ ∫ k(z) (2u - u(· + z) - u(· - z)) dz`. -/
theorem levyIntegral_eq (k : ℝ^3 → ℝ) (u : L2Space V) :
    levyIntegral k u =
      (1 / 2 : ℝ) • ∫ z, k z • ((2 : ℝ) • u - translation z u - translation (-z) u) := by
  rw [levyIntegral, ← integral_smul]
  congr 1
  funext z
  have hv : (u - translation z u) + (u - translation (-z) u) =
      (2 : ℝ) • u - translation z u - translation (-z) u := by
    rw [two_smul]
    abel
  rw [levyIntegrand, hv, smul_smul, one_div_mul_eq_div]

/-- For a kernel with integrable weight the integrand is almost everywhere strongly measurable
in the jump. -/
theorem levyIntegrand_aestronglyMeasurable {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    (u : L2Space V) : AEStronglyMeasurable (levyIntegrand k u) volume :=
  ((aestronglyMeasurable_of_levyWeight hk).aemeasurable.div_const 2).aestronglyMeasurable.smul
    ((continuous_const.sub (translation_continuous u)).add
      (continuous_const.sub ((translation_continuous u).comp continuous_neg))).aestronglyMeasurable

/-- Translations commute. -/
theorem translation_comm (a z : ℝ^3) (u : L2Space V) :
    translation a (translation z u) = translation z (translation a u) := by
  rw [translation_add, translation_add, add_comm]

/-- The integrand commutes with the translations. -/
theorem levyIntegrand_translation (k : ℝ^3 → ℝ) (a : ℝ^3) (u : L2Space V) (z : ℝ^3) :
    levyIntegrand k (translation a u) z = translation a (levyIntegrand k u z) := by
  rw [levyIntegrand, levyIntegrand, map_smul, map_add, map_sub, map_sub, translation_comm a z,
    translation_comm a (-z)]

/-- `‖A - A(· + z)‖₂ ≤ ‖∇A‖₂ |z|` for a smooth field `A`. -/
theorem norm_sub_translation_le (A : SmoothL2Field V) (z : ℝ^3) :
    ‖A.toLp - translation z A.toLp‖ ≤ ‖A.derivative.toLp‖ * ‖z‖ := by
  have h := A.translation_hasFDerivAt 0
  rw [translation_zero] at h
  have hb := Euler.IsometricAction.norm_sub_le_of_hasFDerivAt (translation (V := V))
    translation_add translation_zero A.toLp _ h z
  rw [norm_sub_rev]
  exact hb.trans (mul_le_mul_of_nonneg_right (derivativeMap_norm_le _ _) (norm_nonneg _))

/-- Currying a first difference of an `L²` field of derivatives `D`: the result is the
difference of the curried field and its translate. -/
theorem derivativeBundling_sub_translation (D : L2Space (ℝ^3 →L[ℝ] V)) (z : ℝ^3) :
    derivativeBundling volume (D - translation z D) = derivativeBundling volume D -
      (translation z).toContinuousLinearMap.comp (derivativeBundling volume D) :=
  ((derivativeBundling volume).map_sub D (translation z D)).trans
    (congrArg (fun X ↦ derivativeBundling volume D - X) (derivativeMap_translation D z))

/-- The translation orbit of the first difference `A - A(· + z)` of a smooth field `A` is
differentiable at the origin; its derivative is the curried first difference of the derivative
field. -/
theorem sub_translation_hasFDerivAt (A : SmoothL2Field V) (z : ℝ^3) :
    HasFDerivAt (fun b : ℝ^3 ↦ translation b (A.toLp - translation z A.toLp))
      (derivativeBundling volume (A.derivative.toLp - translation z A.derivative.toLp)) 0 := by
  have h1 : HasFDerivAt (fun b : ℝ^3 ↦ translation b A.toLp)
      (derivativeBundling volume A.derivative.toLp) 0 := by
    have h := A.translation_hasFDerivAt 0
    rwa [translation_zero] at h
  have h2 := (translation z).toContinuousLinearMap.hasFDerivAt.comp 0 h1
  have h3 : HasFDerivAt
      (fun b : ℝ^3 ↦ translation b A.toLp - translation z (translation b A.toLp))
      (derivativeBundling volume (A.derivative.toLp - translation z A.derivative.toLp)) 0 := by
    rw [derivativeBundling_sub_translation]
    exact h1.sub h2
  have hf (b : ℝ^3) : translation b (A.toLp - translation z A.toLp) =
      translation b A.toLp - translation z (translation b A.toLp) := by
    rw [map_sub, translation_comm]
  exact h3.congr_of_eventuallyEq (Eventually.of_forall hf)

/-- The second difference `2u - u(· + z) - u(· - z)`, written as the sum of the two first
differences, is the first difference in the direction `-z` of the first difference
`w = u - u(· + z)`, that is `w - w(· - z)`. -/
theorem secondDifference_eq (u : L2Space V) (z : ℝ^3) :
    (u - translation z u) + (u - translation (-z) u) =
      -(translation (-z) (u - translation z u) - (u - translation z u)) := by
  rw [map_sub, translation_add, neg_add_cancel, translation_zero]
  abel

/-- `‖2A - A(· + z) - A(· - z)‖₂ ≤ ‖∇²A‖₂ |z|²` for a smooth field `A`, with the second
difference written as the sum of the two first differences. -/
theorem norm_secondDifference_le (A : SmoothL2Field V) (z : ℝ^3) :
    ‖(A.toLp - translation z A.toLp) + (A.toLp - translation (-z) A.toLp)‖ ≤
      ‖A.derivative.derivative.toLp‖ * ‖z‖ ^ 2 := by
  have hb := Euler.IsometricAction.norm_sub_le_of_hasFDerivAt (translation (V := V))
    translation_add translation_zero _ _ (sub_translation_hasFDerivAt A z) (-z)
  rw [secondDifference_eq, norm_neg]
  refine hb.trans ?_
  rw [norm_neg, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((derivativeMap_norm_le volume _).trans (norm_sub_translation_le A.derivative z))
    (norm_nonneg z)

/-- The integrand at a translate of a smooth field `A` has norm at most the absolute value of
the weight `k(z) min(1, |z|²)` times `2‖A‖₂ + ‖∇²A‖₂`. -/
theorem norm_levyIntegrand_le (k : ℝ^3 → ℝ) (A : SmoothL2Field V) (a z : ℝ^3) :
    ‖levyIntegrand k (translation a A.toLp) z‖ ≤
      ‖levyWeight k z‖ * (2 * ‖A.toLp‖ + ‖A.derivative.derivative.toLp‖) := by
  have hw : ‖levyWeight k z‖ = ‖k z‖ * min 1 (‖z‖ ^ 2) := by
    rw [levyWeight, norm_mul, Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]
  have hk2 : ‖k z / 2‖ = ‖k z‖ / 2 := by rw [norm_div, Real.norm_two]
  rw [levyIntegrand_translation, LinearIsometry.norm_map, levyIntegrand, norm_smul, hk2, hw,
    div_mul_eq_mul_div, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 := norm_secondDifference_le A z
  have h2 (y : ℝ^3) : ‖A.toLp - translation y A.toLp‖ ≤ 2 * ‖A.toLp‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometry.norm_map, two_mul]
  have h3 := (norm_add_le (A.toLp - translation z A.toLp)
    (A.toLp - translation (-z) A.toLp)).trans (add_le_add (h2 z) (h2 (-z)))
  rcases le_total 1 (‖z‖ ^ 2) with hz | hz
  · rw [min_eq_left hz, one_mul]
    linarith [norm_nonneg A.derivative.derivative.toLp]
  · rw [min_eq_right hz]
    nlinarith [mul_nonneg (sq_nonneg ‖z‖) (norm_nonneg A.toLp),
      mul_nonneg (sq_nonneg ‖z‖) (norm_nonneg A.derivative.derivative.toLp)]

/-- For a kernel with integrable weight the integrand at a translate of a smooth field is
integrable. -/
theorem levyIntegrand_translation_integrable {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    (A : SmoothL2Field V) (a : ℝ^3) : Integrable (levyIntegrand k (translation a A.toLp)) :=
  (hk.norm.mul_const _).mono' (levyIntegrand_aestronglyMeasurable hk _)
    (Eventually.of_forall (norm_levyIntegrand_le k A a))

/-- For a kernel with integrable weight the integrand at a smooth field is integrable. -/
theorem levyIntegrand_integrable {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    (A : SmoothL2Field V) : Integrable (levyIntegrand k A.toLp) := by
  simpa only [translation_zero] using levyIntegrand_translation_integrable hk A 0

/-- For a kernel `k` with integrable weight `w` and a smooth field `A`,
`‖𝓛A‖₂ ≤ (∫ |w|) (2‖A‖₂ + ‖∇²A‖₂)`, where `𝓛` is the singular integral of `k`. -/
theorem norm_levyIntegral_le {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    (A : SmoothL2Field V) :
    ‖levyIntegral k A.toLp‖ ≤
      (∫ z, ‖levyWeight k z‖) * (2 * ‖A.toLp‖ + ‖A.derivative.derivative.toLp‖) := by
  have h := norm_integral_le_of_norm_le
    (hk.norm.mul_const (2 * ‖A.toLp‖ + ‖A.derivative.derivative.toLp‖))
    (f := levyIntegrand k A.toLp) (Eventually.of_forall fun z ↦ by
      simpa only [translation_zero] using norm_levyIntegrand_le k A 0 z)
  rwa [integral_mul_const] at h

/-- The singular integral of a difference is the difference of the singular integrals, when both
integrands are integrable. -/
theorem levyIntegral_sub (k : ℝ^3 → ℝ) {u v : L2Space V} (hu : Integrable (levyIntegrand k u))
    (hv : Integrable (levyIntegrand k v)) :
    levyIntegral k (u - v) = levyIntegral k u - levyIntegral k v := by
  rw [levyIntegral, levyIntegral, levyIntegral, ← integral_sub hu hv]
  congr 1
  funext z
  simp only [levyIntegrand, map_sub, ← smul_sub]
  congr 1
  abel

/-- For an even kernel `k` and a field `u` such that `z ↦ k(z) (u - u(· + z))` is integrable in
`L²`, the singular integral is the integral of the first differences:
`𝓛u = ∫ k(z) (u - u(· + z)) dz`. The integrability of the weight does not imply this
hypothesis. -/
theorem levyIntegral_eq_of_even {k : ℝ^3 → ℝ} (hk : ∀ z, k (-z) = k z) (u : L2Space V)
    (hu : Integrable (fun z : ℝ^3 ↦ k z • (u - translation z u))) :
    levyIntegral k u = ∫ z, k z • (u - translation z u) := by
  have hn : Integrable (fun z : ℝ^3 ↦ k z • (u - translation (-z) u)) := by
    simpa only [hk] using hu.comp_neg
  have he : ∫ z, k z • (u - translation (-z) u) = ∫ z, k z • (u - translation z u) := by
    simpa only [hk] using integral_neg_eq_self (fun z : ℝ^3 ↦ k z • (u - translation z u)) volume
  have hi : levyIntegrand k u = fun z : ℝ^3 ↦
      (1 / 2 : ℝ) • (k z • (u - translation z u) + k z • (u - translation (-z) u)) := by
    funext z
    rw [levyIntegrand, ← smul_add, smul_smul, one_div_mul_eq_div]
  rw [levyIntegral, hi, integral_smul, integral_add hu hn, he, ← two_smul ℝ, smul_smul]
  norm_num

/-- The derivative field of a difference is the difference of the derivative fields. -/
theorem derivative_fieldSub (A B : SmoothL2Field V) :
    (fieldSub A B).derivative = fieldSub A.derivative B.derivative := by
  apply field_ext
  funext x
  have hf : (fieldSub A B).field = A.field - B.field := funext (fieldSub_field A B)
  change fderiv ℝ (fieldSub A B).field x = (fieldSub A.derivative B.derivative).field x
  rw [fieldSub_field, hf,
    fderiv_sub (A.smooth.differentiable (by simp) x) (B.smooth.differentiable (by simp) x)]
  rfl

/-- For a kernel `k` with integrable weight `w` and smooth fields `A` and `B`,
`‖𝓛A - 𝓛B‖₂ ≤ (∫ |w|) (2‖A - B‖₂ + ‖∇²A - ∇²B‖₂)`. -/
theorem norm_levyIntegral_sub_le {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    (A B : SmoothL2Field V) :
    ‖levyIntegral k A.toLp - levyIntegral k B.toLp‖ ≤ (∫ z, ‖levyWeight k z‖) *
      (2 * ‖A.toLp - B.toLp‖ +
        ‖A.derivative.derivative.toLp - B.derivative.derivative.toLp‖) := by
  have h := norm_levyIntegral_le hk (fieldSub A B)
  rwa [derivative_fieldSub, derivative_fieldSub, toLp_fieldSub, toLp_fieldSub,
    levyIntegral_sub k (levyIntegrand_integrable hk A) (levyIntegrand_integrable hk B)] at h

/-- For a kernel with integrable weight the singular integral is continuous in `L²` along a path
of smooth fields whose `L²` classes and whose classes of second derivatives are continuous. -/
theorem continuous_levyIntegral {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k)) {K : Type*}
    [TopologicalSpace K] (X : K → SmoothL2Field V) (h0 : Continuous fun t ↦ (X t).toLp)
    (h2 : Continuous fun t ↦ (X t).derivative.derivative.toLp) :
    Continuous fun t ↦ levyIntegral k (X t).toLp := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have ha := tendsto_iff_norm_sub_tendsto_zero.mp (h0.tendsto t₀)
  have hb := tendsto_iff_norm_sub_tendsto_zero.mp (h2.tendsto t₀)
  have hlim := ((ha.const_mul 2).add hb).const_mul (∫ z, ‖levyWeight k z‖)
  rw [mul_zero, add_zero, mul_zero] at hlim
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ norm_levyIntegral_sub_le hk (X t) (X t₀)) hlim

/-! ### Smoothness of the translation orbit -/

/-- The `L²` class of a directional derivative is the curried class of the derivative field at
that direction. -/
theorem toLp_directionalField (A : SmoothL2Field V) (v : ℝ^3) :
    (A.directionalField v).toLp = derivativeMap volume A.derivative.toLp v := rfl

/-- Currying the integrand of an `L²` field of derivatives `D`: the result is half the kernel
times the sum of the two first differences of the curried field. -/
theorem derivativeBundling_levyIntegrand (k : ℝ^3 → ℝ) (D : L2Space (ℝ^3 →L[ℝ] V)) (z : ℝ^3) :
    derivativeBundling volume (levyIntegrand k D z) =
      (k z / 2) • ((derivativeBundling volume D -
          (translation z).toContinuousLinearMap.comp (derivativeBundling volume D)) +
        (derivativeBundling volume D -
          (translation (-z)).toContinuousLinearMap.comp (derivativeBundling volume D))) :=
  ((derivativeBundling volume).map_smul (k z / 2) _).trans (congrArg (fun X ↦ (k z / 2) • X)
    (((derivativeBundling volume).map_add _ _).trans (congrArg₂ (fun X Y ↦ X + Y)
      (derivativeBundling_sub_translation D z) (derivativeBundling_sub_translation D (-z)))))

/-- Currying commutes with the integrand: the integrand of an `L²` field of derivatives,
evaluated in a direction `v`, is the integrand of the evaluated field. -/
theorem derivativeMap_levyIntegrand (k : ℝ^3 → ℝ) (D : L2Space (ℝ^3 →L[ℝ] V)) (z v : ℝ^3) :
    derivativeMap volume (levyIntegrand k D z) v =
      levyIntegrand k (derivativeMap volume D v) z :=
  congrArg (fun L : ℝ^3 →L[ℝ] L2Space V ↦ L v) (derivativeBundling_levyIntegrand k D z)

/-- The integrand along the translation orbit of a smooth field `A` is differentiable in the
translation; its derivative is the curried integrand of the translated derivative field. -/
theorem levyIntegrand_hasFDerivAt (k : ℝ^3 → ℝ) (A : SmoothL2Field V) (z a : ℝ^3) :
    HasFDerivAt (fun b : ℝ^3 ↦ levyIntegrand k (translation b A.toLp) z)
      (derivativeBundling volume (levyIntegrand k (translation a A.derivative.toLp) z)) a := by
  have h1 : HasFDerivAt (fun b : ℝ^3 ↦ translation b A.toLp)
      (derivativeBundling volume (translation a A.derivative.toLp)) a :=
    A.translation_hasFDerivAt a
  have h2 := (translation z).toContinuousLinearMap.hasFDerivAt.comp a h1
  have h3 := (translation (-z)).toContinuousLinearMap.hasFDerivAt.comp a h1
  rw [derivativeBundling_levyIntegrand]
  exact ((h1.sub h2).add (h1.sub h3)).const_smul (k z / 2)

variable [CompleteSpace V]

/-- For a complete value space the singular integral commutes with the translations, for every
kernel and every `u` in `L²`. When the integrand is not integrable both sides are zero. -/
theorem translation_levyIntegral (k : ℝ^3 → ℝ) (a : ℝ^3) (u : L2Space V) :
    translation a (levyIntegral k u) = levyIntegral k (translation a u) := by
  rw [levyIntegral, levyIntegral, ← LinearIsometry.integral_comp_comm]
  simp only [levyIntegrand_translation]

/-- For a complete value space, currying commutes with the singular integral when the integrand
is integrable. -/
theorem derivativeMap_levyIntegral (k : ℝ^3 → ℝ) (D : L2Space (ℝ^3 →L[ℝ] V))
    (hD : Integrable (levyIntegrand k D)) (v : ℝ^3) :
    derivativeMap volume (levyIntegral k D) v = levyIntegral k (derivativeMap volume D v) := by
  have h := ((ContinuousLinearMap.apply ℝ (L2Space V) v).comp
    (derivativeBundling (p := 2) volume)).integral_comp_comm hD
  simp only [comp_apply, apply_apply, derivativeBundling_apply, derivativeMap_levyIntegrand] at h
  exact h.symm

/-- For a kernel with integrable weight and a complete value space, the singular integral along
the translation orbit of a smooth field `A` is differentiable: the derivative at `a` is the
curried singular integral of the translated derivative field. -/
theorem levyIntegral_hasFDerivAt {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    (A : SmoothL2Field V) (a : ℝ^3) :
    HasFDerivAt (fun b : ℝ^3 ↦ levyIntegral k (translation b A.toLp))
      (derivativeBundling volume (levyIntegral k (translation a A.derivative.toLp))) a := by
  have hD : derivativeBundling volume (levyIntegral k (translation a A.derivative.toLp)) =
      ∫ z, derivativeBundling volume (levyIntegrand k (translation a A.derivative.toLp) z) :=
    ((derivativeBundling volume).integral_comp_comm
      (levyIntegrand_translation_integrable hk A.derivative a)).symm
  rw [hD]
  have hb (z b : ℝ^3) :
      ‖derivativeBundling volume (levyIntegrand k (translation b A.derivative.toLp) z)‖ ≤
        ‖levyWeight k z‖ *
          (2 * ‖A.derivative.toLp‖ + ‖A.derivative.derivative.derivative.toLp‖) :=
    (derivativeMap_norm_le volume _).trans (norm_levyIntegrand_le k A.derivative b z)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun (b : ℝ^3) (z : ℝ^3) ↦ levyIntegrand k (translation b A.toLp) z)
    (F' := fun (b : ℝ^3) (z : ℝ^3) ↦
      derivativeBundling volume (levyIntegrand k (translation b A.derivative.toLp) z))
    (bound := fun z ↦ ‖levyWeight k z‖ *
      (2 * ‖A.derivative.toLp‖ + ‖A.derivative.derivative.derivative.toLp‖))
    univ_mem
    (Eventually.of_forall fun b ↦ levyIntegrand_aestronglyMeasurable hk _)
    (levyIntegrand_translation_integrable hk A a)
    ((derivativeBundling volume).continuous.comp_aestronglyMeasurable
      (levyIntegrand_aestronglyMeasurable hk _))
    (Eventually.of_forall fun z b _ ↦ hb z b)
    (hk.norm.mul_const _)
    (Eventually.of_forall fun z b _ ↦ levyIntegrand_hasFDerivAt k A z b)

/-- For a kernel with integrable weight, the singular integral along the translation orbit of a
smooth field is `n` times continuously differentiable, for every `n` and every complete value
space: the induction behind `levyIntegral_contDiff`. -/
private theorem contDiff_levyIntegral_nat {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    (n : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (A : SmoothL2Field V),
      ContDiff ℝ n (fun a : ℝ^3 ↦ levyIntegral k (translation a A.toLp)) := by
  induction n with
  | zero =>
    intro V _ _ _ A
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      fun a ↦ (levyIntegral_hasFDerivAt hk A a).continuousAt)
  | succ n ih =>
    intro V _ _ _ A
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun a ↦ (levyIntegral_hasFDerivAt hk A a).differentiableAt, by simp, ?_⟩
    rw [funext fun a ↦ (levyIntegral_hasFDerivAt hk A a).fderiv]
    exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := (n : WithTop ℕ∞))
      (E := L2Space (ℝ^3 →L[ℝ] V)) (F := ℝ^3 →L[ℝ] L2Space V)
      (derivativeBundling (p := 2) volume)).comp (ih (ℝ^3 →L[ℝ] V) A.derivative)

/-- For a kernel with integrable weight and a complete value space, the singular integral of a
smooth field has a smooth translation orbit. -/
theorem levyIntegral_contDiff {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    (A : SmoothL2Field V) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translation a (levyIntegral k A.toLp)) := by
  simp only [translation_levyIntegral]
  exact contDiff_infty.mpr (fun n ↦ contDiff_levyIntegral_nat hk n V A)

/-- For a kernel with integrable weight and a complete value space: if the `L²` class of a
smooth field `B` is the singular integral of a smooth field `C`, then the class of `∂ᵥB` is the
singular integral of `∂ᵥC`, for every direction `v`. -/
theorem toLp_directionalField_of_levyIntegral {k : ℝ^3 → ℝ} (hk : Integrable (levyWeight k))
    {B C : SmoothL2Field V} (h : B.toLp = levyIntegral k C.toLp) (v : ℝ^3) :
    (B.directionalField v).toLp = levyIntegral k (C.directionalField v).toLp := by
  have h1 := B.translation_hasFDerivAt 0
  have h2 := levyIntegral_hasFDerivAt hk C 0
  have he : (fun b : ℝ^3 ↦ translation b B.toLp) =
      fun b : ℝ^3 ↦ levyIntegral k (translation b C.toLp) :=
    funext fun b ↦ by rw [h, translation_levyIntegral]
  rw [he] at h1
  have h3 := h1.unique h2
  rw [translation_zero, translation_zero, derivativeBundling_apply] at h3
  rw [toLp_directionalField, toLp_directionalField, h3]
  exact derivativeMap_levyIntegral k _ (levyIntegrand_integrable hk C.derivative) v

/-! ### The dissipation operator of a Lévy kernel -/

section Pairing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The pairing of `u` with the integrand of the singular integral of a kernel `k` at the jump
`z` is `½ k(z) ‖u - u(· + z)‖₂²`, for every kernel `k` and every `u` in `L²(ℝ³; H)`, `H` a real
inner product space. -/
theorem inner_levyIntegrand (k : ℝ^3 → ℝ) (u : L2Space H) (z : ℝ^3) :
    ⟪u, levyIntegrand k u z⟫_ℝ = k z * ‖u - translation z u‖ ^ 2 / 2 := by
  have hn : ‖translation z u‖ = ‖u‖ := LinearIsometry.norm_map _ _
  have hs : ⟪u, translation (-z) u⟫_ℝ = ⟪u, translation z u⟫_ℝ := by
    have h1 := (translation z).inner_map_map u (translation (-z) u)
    rw [translation_add, add_neg_cancel, translation_zero] at h1
    rw [← h1, real_inner_comm]
  rw [levyIntegrand, inner_smul_right, inner_add_right, inner_sub_right, inner_sub_right, hs,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, hn]
  ring

/-- The integrand of the singular integral of a kernel `k` is symmetric for the pairing of
`L²(ℝ³; H)`, `H` a real inner product space: `⟨v, ℓ_z u⟩ = ⟨ℓ_z v, u⟩` with
`ℓ_z u = ½ k(z) (2u - u(· + z) - u(· - z))`, for every jump `z` and all `u`, `v`. -/
theorem inner_levyIntegrand_comm (k : ℝ^3 → ℝ) (u v : L2Space H) (z : ℝ^3) :
    ⟪v, levyIntegrand k u z⟫_ℝ = ⟪levyIntegrand k v z, u⟫_ℝ := by
  have h (a : ℝ^3) : ⟪v, translation a u⟫_ℝ = ⟪translation (-a) v, u⟫_ℝ := by
    have h1 := (translation (-a)).inner_map_map v (translation a u)
    rw [translation_add, neg_add_cancel, translation_zero] at h1
    exact h1.symm
  rw [levyIntegrand, levyIntegrand, inner_smul_right, real_inner_smul_left, inner_add_right,
    inner_sub_right, inner_sub_right, inner_add_left, inner_sub_left, inner_sub_left, h z,
    h (-z), neg_neg]
  ring

variable [CompleteSpace H]

/-- The quadratic form of the singular integral on `L²(ℝ³; H)`, `H` a real Hilbert space:
`⟨u, 𝓛u⟩ = ½ ∫ k(z) ‖u - u(· + z)‖₂² dz`, when the integrand of `𝓛u` is integrable. -/
theorem inner_levyIntegral (k : ℝ^3 → ℝ) {u : L2Space H} (h : Integrable (levyIntegrand k u)) :
    ⟪u, levyIntegral k u⟫_ℝ = ∫ z, k z * ‖u - translation z u‖ ^ 2 / 2 := by
  rw [levyIntegral, ← integral_inner h]
  exact integral_congr_ae (Eventually.of_forall (inner_levyIntegrand k u))

/-- The singular integral of a nonnegative kernel is nonnegative on `L²(ℝ³; H)`, `H` a real
Hilbert space: `⟨u, 𝓛u⟩ ≥ 0` for every `u`. When the integrand is not integrable the singular
integral is zero by convention. -/
theorem inner_levyIntegral_nonneg {k : ℝ^3 → ℝ} (hk0 : ∀ z, 0 ≤ k z) (u : L2Space H) :
    0 ≤ ⟪u, levyIntegral k u⟫_ℝ := by
  by_cases h : Integrable (levyIntegrand k u)
  · rw [inner_levyIntegral k h]
    exact integral_nonneg fun z ↦ div_nonneg (mul_nonneg (hk0 z) (sq_nonneg _)) zero_le_two
  · rw [levyIntegral, integral_undef h, inner_zero_right]

/-- **The singular integral is symmetric.** For every kernel `k` and all `u`, `v` in
`L²(ℝ³; H)`, `H` a real Hilbert space, at which the integrand of the singular integral is
integrable: `⟨v, 𝓛u⟩ = ⟨𝓛v, u⟩`. -/
theorem inner_levyIntegral_comm (k : ℝ^3 → ℝ) {u v : L2Space H}
    (hu : Integrable (levyIntegrand k u)) (hv : Integrable (levyIntegrand k v)) :
    ⟪v, levyIntegral k u⟫_ℝ = ⟪levyIntegral k v, u⟫_ℝ :=
  calc ⟪v, levyIntegral k u⟫_ℝ = ∫ z, ⟪v, levyIntegrand k u z⟫_ℝ := (integral_inner hu v).symm
    _ = ∫ z, ⟪u, levyIntegrand k v z⟫_ℝ :=
        integral_congr_ae (Eventually.of_forall fun z ↦
          (inner_levyIntegrand_comm k u v z).trans (real_inner_comm _ _))
    _ = ⟪u, levyIntegral k v⟫_ℝ := integral_inner hv u
    _ = ⟪levyIntegral k v, u⟫_ℝ := real_inner_comm _ _

end Pairing

/-- For a kernel with integrable weight, the singular integral of a smooth field as a smooth
field: the smooth representative of its `L²` class. -/
def levyField (k : ℝ^3 → ℝ) (hk : Integrable (levyWeight k)) (A : SmoothL2Field ℝ^3) :
    SmoothL2Field ℝ^3 :=
  smoothL2Field (levyIntegral k A.toLp) (levyIntegral_contDiff hk A)

/-- The `L²` class of `levyField k hk A` is the singular integral of `A`. -/
@[simp] theorem levyField_toLp (k : ℝ^3 → ℝ) (hk : Integrable (levyWeight k))
    (A : SmoothL2Field ℝ^3) : (levyField k hk A).toLp = levyIntegral k A.toLp :=
  smoothL2Field_toLp _ _

/-- Word derivatives commute with the singular integral: `∂^w 𝓛A = 𝓛 ∂^w A` in `L²`. -/
theorem levyField_word (k : ℝ^3 → ℝ) (hk : Integrable (levyWeight k)) (A : SmoothL2Field ℝ^3) :
    ∀ {n : ℕ} (w : Fin n → Fin 3),
      (wordField (levyField k hk A) w).toLp = levyIntegral k (wordField A w).toLp
  | 0, _ => levyField_toLp k hk A
  | _ + 1, w => toLp_directionalField_of_levyIntegral hk (levyField_word k hk A (Fin.tail w)) _

/-- The jets of the word derivatives are continuous along a path with continuous jets. -/
theorem continuous_jetLp_wordField {K : Type*} [TopologicalSpace K] (A : K → SmoothL2Field ℝ^3)
    (hA : ∀ m, Continuous (fun t ↦ (A t).jetLp m)) :
    ∀ {n : ℕ} (w : Fin n → Fin 3) (m : ℕ), Continuous (fun t ↦ (wordField (A t) w).jetLp m)
  | 0, _ => hA
  | _ + 1, w => continuous_jetLp_directionalField _
      (continuous_jetLp_wordField A hA (Fin.tail w)) _

/-- For a kernel with integrable weight the singular integral preserves continuity of jet
paths. -/
theorem levyField_continuous (k : ℝ^3 → ℝ) (hk : Integrable (levyWeight k)) {K : Type*}
    [TopologicalSpace K] (A : K → SmoothL2Field ℝ^3)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) (n : ℕ) :
    Continuous (fun t ↦ (levyField k hk (A t)).jetLp n) := by
  simp_rw [jetLp_eq_word_reassembly, levyField_word]
  apply (tensorLpReassembly (V := ℝ^3) (volume : Measure ℝ^3) n).continuous.comp
  apply continuous_pi
  intro w
  have hw := continuous_jetLp_wordField A hA w
  exact continuous_levyIntegral hk (fun t ↦ wordField (A t) w) (continuous_toLp _ (hw 0))
    (continuous_toLp _ (continuous_jetLp_derivative _ (continuous_jetLp_derivative _ hw) 0))

/-- The dissipation by jumps of a kernel `k ≥ 0` with `∫ k(z) min(1, |z|²) dz < ∞`: the jump
operator of the symmetrized Lévy measure `½ (k(z) + k(-z)) dz` (of `k(z) dz` when `k` is even). It
maps a smooth field `A` to the smooth field whose `L²` class is the Bochner integral
`½ ∫ k(z) (2A - A(· + z) - A(· - z)) dz` (`Dissipation.ofLevyKernel_toLp`). The kernel need not be
integrable. -/
def Dissipation.ofLevyKernel (k : ℝ^3 → ℝ) (hk : Integrable (levyWeight k))
    (hk0 : ∀ z, 0 ≤ k z) : Dissipation where
  op := levyField k hk
  map_sub := fun A B ↦ by
    rw [levyField_toLp, levyField_toLp, levyField_toLp, toLp_fieldSub,
      levyIntegral_sub k (levyIntegrand_integrable hk A) (levyIntegrand_integrable hk B)]
  word := fun A n w ↦ by rw [levyField_word, levyField_toLp]
  nonneg := fun A ↦ by
    rw [levyField_toLp]
    exact inner_levyIntegral_nonneg hk0 _
  continuous := fun A hA n ↦ levyField_continuous k hk A hA n

/-- The `L²` class of the image of a smooth field `A` under `Dissipation.ofLevyKernel` is the
Bochner integral `½ ∫ k(z) (2A - A(· + z) - A(· - z)) dz` in `L²`. The integrand is twice
`levyIntegrand k A.toLp`, which is integrable (`levyIntegrand_integrable`). -/
theorem Dissipation.ofLevyKernel_toLp (k : ℝ^3 → ℝ) (hk : Integrable (levyWeight k))
    (hk0 : ∀ z, 0 ≤ k z) (A : SmoothL2Field ℝ^3) :
    ((Dissipation.ofLevyKernel k hk hk0).op A).toLp =
      (1 / 2 : ℝ) • ∫ z, k z • ((2 : ℝ) • A.toLp - EulerMeanSolenoidal.translation z A.toLp -
        EulerMeanSolenoidal.translation (-z) A.toLp) :=
  (levyField_toLp k hk A).trans (levyIntegral_eq k A.toLp)

/-- The energy dissipated by `Dissipation.ofLevyKernel` on a smooth field `A`, for a kernel
`k ≥ 0` with integrable Lévy weight: `⟨A, 𝓛A⟩ = ½ ∫ k(z) ‖A - A(· + z)‖₂² dz`. The integrand is
the pairing of `A` with `levyIntegrand k A.toLp`, which is integrable
(`levyIntegrand_integrable`).

Why it matters: this pairing is the quadratic form of the dissipation, and its sign is the
property `nonneg` of a dissipation operator. For the fractional kernel
`NavierStokes/Hypo/FourierSymbol.lean` computes it on the Fourier side.
Proof idea: the pairing passes under the Bochner integral (`inner_levyIntegral`), and
`⟨u, 2u - u(· + z) - u(· - z)⟩ = ‖u - u(· + z)‖₂²` because the translations are isometries. -/
theorem Dissipation.inner_ofLevyKernel (k : ℝ^3 → ℝ) (hk : Integrable (levyWeight k))
    (hk0 : ∀ z, 0 ≤ k z) (A : SmoothL2Field ℝ^3) :
    ⟪A.toLp, ((Dissipation.ofLevyKernel k hk hk0).op A).toLp⟫_ℝ =
      ∫ z, k z * ‖A.toLp - EulerMeanSolenoidal.translation z A.toLp‖ ^ 2 / 2 :=
  (congrArg (fun v ↦ ⟪A.toLp, v⟫_ℝ) (levyField_toLp k hk A)).trans
    (inner_levyIntegral k (levyIntegrand_integrable hk A))

/-- **The jump operators are symmetric on the smooth fields.** For every kernel `k ≥ 0` with
integrable Lévy weight and all smooth fields `A`, `B`: `⟨B, 𝓛A⟩ = ⟨𝓛B, A⟩` in `L²`, with `𝓛` the
operator `Dissipation.ofLevyKernel k`.

Why it matters: on the Fourier side the operator is the multiplication by a real symbol
(`NavierStokes/Hypo/FourierMultiplier.lean`), and this is the symmetry that goes with it.
Nothing is said about a domain of `𝓛` or about self-adjointness.
Proof idea: `inner_levyIntegral_comm`. The integrand is symmetric at each jump, because the
translations are isometries, and the pairing passes under the integral. -/
theorem Dissipation.inner_ofLevyKernel_comm (k : ℝ^3 → ℝ) (hk : Integrable (levyWeight k))
    (hk0 : ∀ z, 0 ≤ k z) (A B : SmoothL2Field ℝ^3) :
    ⟪B.toLp, ((Dissipation.ofLevyKernel k hk hk0).op A).toLp⟫_ℝ =
      ⟪((Dissipation.ofLevyKernel k hk hk0).op B).toLp, A.toLp⟫_ℝ := by
  rw [show ((Dissipation.ofLevyKernel k hk hk0).op A).toLp = levyIntegral k A.toLp from
      levyField_toLp k hk A,
    show ((Dissipation.ofLevyKernel k hk hk0).op B).toLp = levyIntegral k B.toLp from
      levyField_toLp k hk B]
  exact inner_levyIntegral_comm k (levyIntegrand_integrable hk A) (levyIntegrand_integrable hk B)

/-! ### The fractional Laplacian -/

/-- The function `|z|^{-(3 + 2s)}` on `ℝ³`, defined for every real `s`. For `0 < s < 1` it is
the kernel of the fractional Laplacian `(-Δ)^s`, without the normalizing constant. -/
def fracKernel (s : ℝ) (z : ℝ^3) : ℝ := ‖z‖ ^ (-(3 + 2 * s))

/-- The kernel `|z|^{-(3 + 2s)}` is nonnegative. -/
theorem fracKernel_nonneg (s : ℝ) (z : ℝ^3) : 0 ≤ fracKernel s z :=
  Real.rpow_nonneg (norm_nonneg z) _

/-- The weight `|z|^{-(3 + 2s)} min(1, |z|²)` of the kernel of the fractional Laplacian is
integrable on `ℝ³` for `0 < s < 1`: in the radial variable, the weight times the surface factor
`r²` is `r^{1-2s}` on `(0, 1]` and `r^{-1-2s}` on `(1, ∞)`. -/
theorem integrable_levyWeight_fracKernel {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Integrable (levyWeight (fracKernel s)) := by
  refine (integrable_fun_norm_addHaar (volume : Measure ℝ^3)
    (f := fun r : ℝ ↦ r ^ (-(3 + 2 * s)) * min 1 (r ^ 2))).mpr ?_
  rw [finrank_euclideanSpace_fin, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun y : ℝ ↦ y ^ (1 - 2 * s)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine h1.congr_fun (fun y hy ↦ ?_) measurableSet_Ioc
    have h4 : y ^ (4 : ℝ) = y ^ 2 * y ^ 2 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    change y ^ (1 - 2 * s) = y ^ (3 - 1) • (y ^ (-(3 + 2 * s)) * min 1 (y ^ 2))
    rw [min_eq_right (pow_le_one₀ hy.1.le hy.2), smul_eq_mul, show (3 - 1 : ℕ) = 2 by norm_num,
      show 1 - 2 * s = 4 + -(3 + 2 * s) by ring, Real.rpow_add hy.1, h4]
    ring
  · have h2 : IntegrableOn (fun y : ℝ ↦ y ^ (-(1 + 2 * s))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine h2.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    have hy0 : 0 < y := zero_lt_one.trans hy
    have h3 : y ^ (2 : ℝ) = y ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    change y ^ (-(1 + 2 * s)) = y ^ (3 - 1) • (y ^ (-(3 + 2 * s)) * min 1 (y ^ 2))
    rw [min_eq_left (one_le_pow₀ (le_of_lt hy)), smul_eq_mul, show (3 - 1 : ℕ) = 2 by norm_num,
      show -(1 + 2 * s) = 2 + -(3 + 2 * s) by ring, Real.rpow_add hy0, h3]
    ring

/-- The fractional Laplacian of order `2s`, `0 < s < 1`, not normalized, as a dissipation
operator: the dissipation by jumps with the kernel `|z|^{-(3 + 2s)}`. It maps a smooth field `A`
to the smooth field whose `L²` class is the Bochner integral
`½ ∫ |z|^{-(3 + 2s)} (2A - A(· + z) - A(· - z)) dz` (`Dissipation.fractional_toLp`). This field is
`C_s (-Δ)^s A` with a constant `C_s > 0`, in the sense that its Fourier transform is
`C_s (2π|ξ|)^{2s}` times that of `A`: `Dissipation.fourier_fractional_eq_fracConstant_mul` of
`NavierStokes/Hypo/Normalization.lean`. This file does not use it. Every theorem of this folder
about an abstract dissipation operator applies to this operator, for every `0 < s < 1`. -/
def Dissipation.fractional (s : ℝ) (hs : 0 < s) (hs1 : s < 1) : Dissipation :=
  Dissipation.ofLevyKernel (fracKernel s) (integrable_levyWeight_fracKernel hs hs1)
    (fracKernel_nonneg s)

/-- The `L²` class of the image of a smooth field `A` under `Dissipation.fractional` is the
Bochner integral `½ ∫ |z|^{-(3 + 2s)} (2A - A(· + z) - A(· - z)) dz` in `L²`. The integrand is
twice `levyIntegrand (fracKernel s) A.toLp`, which is integrable (`levyIntegrand_integrable`). -/
theorem Dissipation.fractional_toLp (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (A : SmoothL2Field ℝ^3) :
    ((Dissipation.fractional s hs hs1).op A).toLp =
      (1 / 2 : ℝ) • ∫ z, fracKernel s z • ((2 : ℝ) • A.toLp -
        EulerMeanSolenoidal.translation z A.toLp -
          EulerMeanSolenoidal.translation (-z) A.toLp) :=
  Dissipation.ofLevyKernel_toLp _ _ _ A

/-! ### Integrable kernels: the two constructions of a jump operator -/

section Integrable

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **The singular integral of an integrable kernel.** For an integrable kernel `q` and every
`u` in `L²`: `𝓛u = (∫ q) u - ∫ ½ (q(z) + q(-z)) u(· + z) dz`, the mass of the kernel times `u`
minus the average of the translates of `u` with the symmetrized kernel as the weight. -/
theorem levyIntegral_of_integrable {q : ℝ^3 → ℝ} (hq : Integrable q) (u : L2Space V) :
    levyIntegral q u = (∫ z, q z) • u - ∫ z, ((q z + q (-z)) / 2) • translation z u := by
  have h1 : Integrable (fun z ↦ q z • u) := hq.smul_const u
  have h2 : Integrable (fun z ↦ (q z / 2) • translation z u) :=
    integrable_smul_translation (hq.div_const 2) u
  have h3 : Integrable (fun z ↦ (q (-z) / 2) • translation z u) :=
    integrable_smul_translation (hq.comp_neg.div_const 2) u
  have h4 : Integrable (fun z ↦ (q z / 2) • translation (-z) u) := by
    simpa only [neg_neg] using h3.comp_neg
  have h12 : Integrable (fun z ↦ q z • u - (q z / 2) • translation z u) := h1.sub h2
  have he : levyIntegral q u =
      ∫ z, (q z • u - (q z / 2) • translation z u - (q z / 2) • translation (-z) u) := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change (q z / 2) • ((u - translation z u) + (u - translation (-z) u)) = _
    module
  have hr : ∫ z, (q z / 2) • translation (-z) u = ∫ z, (q (-z) / 2) • translation z u := by
    simpa only [neg_neg] using
      integral_neg_eq_self (fun z : ℝ^3 ↦ (q (-z) / 2) • translation z u) volume
  rw [he, integral_sub h12 h4, integral_sub h1 h2, integral_smul_const, hr, sub_sub,
    ← integral_add h2 h3]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change (q z / 2) • translation z u + (q (-z) / 2) • translation z u =
    ((q z + q (-z)) / 2) • translation z u
  rw [← add_smul, add_div]

end Integrable

/-- **The singular integral of an integrable kernel is a multiple of the identity minus a
convolution.** For integrable kernels `q` and `p` on `ℝ³` with `p(z) = ½ (q(z) + q(-z))`, a
complete value space `V` and every `u` in `L²(ℝ³; V)`: `𝓛u = (∫ q) u - p * u`, where `𝓛` is the
singular integral of `q` and `p * u` is the `L²` convolution `PDE.Analysis.convolutionL2CLM` of
the PDE library, the Bochner integral `∫ p(y) u(· - y) dy` in `L²`.

Why it matters: it identifies the singular integral of an integrable kernel with the bounded
operator behind `Dissipation.ofKernel`, on all of `L²`.
Proof idea: `levyIntegral_of_integrable` writes `𝓛u` as `(∫ q) u` minus the average
`∫ p(z) u(· + z) dz` of translates. That average is the convolution with `p` because `p` is
even. -/
theorem levyIntegral_eq_smul_sub_convolution {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {q p : ℝ^3 → ℝ} (hq : Integrable q) (hp : Integrable p)
    (h : ∀ z, p z = (q z + q (-z)) / 2) (u : L2Space V) :
    levyIntegral q u = (∫ z, q z) • u - PDE.Analysis.convolutionL2CLM p hp u := by
  have hpe (z : ℝ^3) : p (-z) = p z := by rw [h, h, neg_neg, add_comm]
  have hc : ∫ y, p y • PDE.Analysis.translateL2 ℝ y u = ∫ z, p z • translation z u := by
    have hr := integral_neg_eq_self (fun z : ℝ^3 ↦ p z • translation z u) volume
    simp only [hpe] at hr
    rw [← hr]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change p y • PDE.Analysis.translateL2 ℝ y u = p y • translation (-y) u
    rw [translation_eq_translateL2, neg_neg]
  rw [PDE.Analysis.convolutionL2CLM_apply, hc, levyIntegral_of_integrable hq u]
  simp only [h]

/-- **The dissipation by jumps of an integrable kernel is a bounded jump operator.** For
integrable kernels `q ≥ 0` and `p ≥ 0` on `ℝ³` with `p(z) = ½ (q(z) + q(-z))`, the singular
integral `Dissipation.ofLevyKernel q` is the operator `Dissipation.ofKernel p`, that is
`u ↦ (∫ p) u - p * u`. The hypothesis `hw` follows from `hq`
(`integrable_levyWeight_of_integrable`).

Why it matters: for an integrable kernel the dissipation by jumps depends only on the even
part of the kernel, and it is a bounded operator on `L²`.
Proof idea: two dissipation operators that agree in `L²` on every smooth field are equal
(`Dissipation.ext`). On `L²` the identity is `levyIntegral_eq_smul_sub_convolution`, and `p` and
`q` have the same integral. -/
theorem Dissipation.ofLevyKernel_eq_ofKernel {q p : ℝ^3 → ℝ} (hq : Integrable q)
    (hw : Integrable (levyWeight q)) (hq0 : ∀ z, 0 ≤ q z) (hp : Integrable p)
    (hp0 : ∀ z, 0 ≤ p z) (h : ∀ z, p z = (q z + q (-z)) / 2) :
    Dissipation.ofLevyKernel q hw hq0 = Dissipation.ofKernel p hp hp0 := by
  refine Dissipation.ext fun A ↦ ?_
  have hint : ∫ z, p z = ∫ z, q z := by
    simp only [h]
    rw [integral_div, integral_add hq hq.comp_neg, integral_neg_eq_self q volume,
      add_self_div_two]
  change (levyField q hw A).toLp = ((Dissipation.kernelMultiplier p hp).field A).toLp
  rw [levyField_toLp, Multiplier.field_toLp, Dissipation.kernelMultiplier_apply, hint]
  exact levyIntegral_eq_smul_sub_convolution hq hp h A.toLp

/-- For an integrable kernel `q ≥ 0` on `ℝ³`, which need not be even, the singular integral
`Dissipation.ofLevyKernel q` is the operator `Dissipation.ofKernel` of the even part
`½ (q(z) + q(-z))` of `q`. -/
theorem Dissipation.ofLevyKernel_eq_ofKernel_evenPart {q : ℝ^3 → ℝ} (hq : Integrable q)
    (hw : Integrable (levyWeight q)) (hq0 : ∀ z, 0 ≤ q z) :
    Dissipation.ofLevyKernel q hw hq0 = Dissipation.ofKernel (fun z ↦ (q z + q (-z)) / 2)
      ((hq.add hq.comp_neg).div_const 2)
      (fun z ↦ div_nonneg (add_nonneg (hq0 z) (hq0 (-z))) zero_le_two) :=
  Dissipation.ofLevyKernel_eq_ofKernel hq hw hq0 _ _ fun _ ↦ rfl

/-- **The two constructions of a jump operator agree.** For an even integrable kernel `k ≥ 0` on
`ℝ³`, the operator `Dissipation.ofKernel k` (built from the `L²` convolution of the PDE library)
and the singular integral `Dissipation.ofLevyKernel k` are the same dissipation operator. The
hypothesis `hw` follows from `hk` (`integrable_levyWeight_of_integrable`).

Why it matters: the singular integrals of this file extend the bounded jump operators of
`NavierStokes/Hypo/Dissipation.lean`. So a statement about `Dissipation.ofLevyKernel` contains
the statement about `Dissipation.ofKernel` of an even kernel.
Proof idea: `Dissipation.ofLevyKernel_eq_ofKernel` with `p = q = k`. For an even kernel the
symmetrization `½ (k(z) + k(-z))` is `k`. -/
@[answers unforced : lemma]
theorem Dissipation.ofKernel_eq_ofLevyKernel {k : ℝ^3 → ℝ} (hk : Integrable k)
    (hw : Integrable (levyWeight k)) (hk0 : ∀ z, 0 ≤ k z) (he : ∀ z, k (-z) = k z) :
    Dissipation.ofKernel k hk hk0 = Dissipation.ofLevyKernel k hw hk0 :=
  (Dissipation.ofLevyKernel_eq_ofKernel hk hw hk0 hk hk0 fun z ↦ by
    rw [he, add_self_div_two]).symm

/-- The jump operator of the power kernel `|z|^{-(3 + 2s)}` cut off below the length `ε`, `s > 0`
and `ε > 0`, is the dissipation by jumps of that kernel: an instance of
`Dissipation.ofKernel_eq_ofLevyKernel`.

Why it matters: the two constructions of a jump operator have a common concrete instance, the
truncated operator `Dissipation.truncatedFractional` of `NavierStokes/Hypo/Dissipation.lean`.
Proof idea: the truncated kernel depends on `|z|` only, so it is even. -/
theorem Dissipation.truncatedFractional_eq_ofLevyKernel (s ε : ℝ) (hs : 0 < s) (hε : 0 < ε) :
    Dissipation.truncatedFractional s ε hs hε =
      Dissipation.ofLevyKernel (Dissipation.truncatedKernel s ε)
        (integrable_levyWeight_of_integrable (Dissipation.truncatedKernel_integrable hs hε))
        (Dissipation.truncatedKernel_nonneg s ε) :=
  Dissipation.ofKernel_eq_ofLevyKernel _ _ _ fun z ↦ by
    simp only [Dissipation.truncatedKernel, norm_neg]

end NavierStokes.Hypo
