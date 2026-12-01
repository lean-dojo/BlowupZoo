/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Hypo.FracLaplacian
import PDE.Analysis.MeasureTheory.Lp.FiniteCoordinates.Hilbert
import PDE.Spaces.Sobolev.Fractional.Domain.GagliardoFourier
import Questions.NavierStokes

/-!
# The quadratic form of the fractional Laplacian on the Fourier side

## Motivation

Question `unforced` (from Hou's second question), thought experiment `hypo`: the fractional
Laplacian of this folder is a singular integral without a normalizing constant. Is it, up to a
positive constant, the operator `(-Δ)^s` of the hypodissipative Navier–Stokes equations? This
module answers for the quadratic form of the operator: on the Fourier side it is the quadratic
form of the multiplier `(J/2) |ξ|^{2s}`, with a positive constant `J`.

## The idea

The energy that the singular integral takes from a field `u` is half the integral, over the
jumps `z`, of the kernel times the squared `L²` norm of the increment `u - u(· + z)`. For the
kernel `|z|^{-(3 + 2s)}` and one component `w` of `u`, a change of variables turns this integral
of increments into the Gagliardo double integral `∫∫ |w(x) - w(y)|² / |x - y|^{3 + 2s} dx dy`.
The Gagliardo double integral is a Fourier integral: the squared norm of an increment is
`∫ |e^{2πi z·ξ} - 1|² |𝓕w(ξ)|² dξ`, and the integral of `|e^{2πi z·ξ} - 1|² |z|^{-(3 + 2s)}` over
the jumps is a constant `J` times `|ξ|^{2s}`. The PDE library has this identity. This module
connects the singular integral with it, component by component, and does no Fourier analysis
of its own.

## Main results

Here `𝓛ₛ` is `NavierStokes.Hypo.Dissipation.fractional s`, `0 < s < 1`, of
`NavierStokes/Hypo/FracLaplacian.lean`: the singular integral

`𝓛ₛu = ½ ∫ |z|^{-(3 + 2s)} (2u - u(· + z) - u(· - z)) dz`

on the smooth fields on `ℝ³` all of whose derivatives are square integrable (`SmoothL2Field`),
without a normalizing constant. `𝓕` is the Fourier transform of Mathlib on `L²`, the unitary
extension of `𝓕f(ξ) = ∫ f(x) e^{-2πi x·ξ} dx`. The number `J = gagJ 3 s e` is the kernel integral
`∫ |e^{2πi h·e} - 1|² |h|^{-(3 + 2s)} dh` of the PDE library
(`SobolevSpace.Fractional.GagliardoKernel.gagJ`) at a unit vector `e` of `ℝ³`. It is the same for
all unit vectors (`SobolevSpace.Fractional.GagliardoKernel.gagJ_eq_mul_rpow`);
`EuclideanSpace.single 0 1` is one.

* **definition** `NavierStokes.Hypo.componentLp`: the `j`-th component of a field of
  `L²(ℝ³; ℝᵐ)` as an element of `L²(ℝ³; ℂ)`. For a smooth field `A` the component `Aⱼ` is the
  class of the smooth function `x ↦ (A(x)ⱼ : ℂ)`.
* **general lemma** `NavierStokes.Hypo.Dissipation.inner_fractional_eq_fourierSq`: for every smooth
  field `A` of the class (no condition on the divergence), every `0 < s < 1` and every unit vector
  `e`: `⟨A, 𝓛ₛA⟩ = (J/2) ∑ⱼ ∫ |ξ|^{2s} |𝓕Aⱼ(ξ)|² dξ`. Each integral is `fourierSq 3 s (𝓕Aⱼ)` of the
  PDE library, an extended real; it is finite (`NavierStokes.Hypo.fourierSq_componentLp_lt_top`).
  The constant `J/2` is positive (`NavierStokes.Hypo.gagJ_div_two_pos`). So the quadratic form
  of `𝓛ₛ` on these fields is the quadratic form of the Fourier multiplier with the symbol
  `(J/2) |ξ|^{2s}`: a positive constant times the symbol `(2π|ξ|)^{2s}` of `(-Δ)^s` in the
  normalization of Mathlib's Fourier transform.
* **general lemma** `NavierStokes.Hypo.Dissipation.inner_fractional_eq_integral`: the same identity,
  with each Fourier integral written as the Bochner integral of the integrable function
  `ξ ↦ |ξ|^{2s} |𝓕Aⱼ(ξ)|²`.
* **general lemma** `NavierStokes.Hypo.inner_levyIntegral_fracKernel`: the identity holds, with the
  same proof, for every `u` in `L²(ℝ³; ℝᵐ)` at which the integrand of the singular integral is
  integrable. The smooth fields are the fields for which the library proves that.
* **general lemma** `NavierStokes.Hypo.integral_fracKernel_mul_one_sub_cos`: the symbol. For
  `s > 0`, a unit vector `e` and every frequency `ξ`:
  `∫ |z|^{-(3 + 2s)} (1 - cos (2π z·ξ)) dz = (J/2) |ξ|^{2s}`. The number `J` is not evaluated: `J/2`
  is this integral at a unit vector.
* **general lemma** `NavierStokes.Hypo.lintegral_fracKernel_eq_fourierSq`: the identities of the
  increments hold on all of `L²(ℝ³; ℝᵐ)` as identities of extended reals, where both sides may
  be infinite. For `0 < s < 1`:
  `∫ |z|^{-(3 + 2s)} ‖u - u(· + z)‖₂² dz = J ∑ⱼ ∫ |ξ|^{2s} |𝓕uⱼ(ξ)|² dξ`. Before it,
  `NavierStokes.Hypo.lintegral_fracKernel_eq_sum_gagDouble`, for every real `s`:
  `∫ |z|^{-(3 + 2s)} ‖u - u(· + z)‖₂² dz = ∑ⱼ ∫∫ |uⱼ(x) - uⱼ(y)|² / |x - y|^{3 + 2s} dx dy` (for
  `s ≤ 0` and for `s ≥ 1` both sides are infinite on paper unless `u = 0`). After it,
  `NavierStokes.Hypo.lintegral_fracKernel_lt_top_iff`: the left side is finite exactly when
  every Fourier integral on the right is.
* **general lemma** `NavierStokes.Hypo.ofReal_inner_levyIntegral`: when the integrand of the
  singular integral of a kernel `k ≥ 0` at `u` is integrable, the integral of the increments with
  `k` in the place of the power kernel is `2⟨u, 𝓛u⟩`, a finite number. For a smooth field and a
  kernel with integrable Lévy weight this is
  `NavierStokes.Hypo.Dissipation.ofReal_inner_ofLevyKernel`.

## Relations

* The proof of the quadratic form. By `NavierStokes.Hypo.inner_levyIntegral` of
  `NavierStokes/Hypo/FracLaplacian.lean`, `⟨A, 𝓛ₛA⟩ = ½ ∫ |z|^{-(3 + 2s)} ‖A - A(· + z)‖₂² dz`. The
  squared `L²` norm of an increment is the sum over the components
  (`NavierStokes.Hypo.norm_sq_eq_sum_componentLp`, `NavierStokes.Hypo.componentLp_translation`).
  For one complex function `w` in `L²(ℝ³)`, the integral over the increments is the Gagliardo
  double integral (`NavierStokes.Hypo.lintegral_fracKernel_eq_gagDouble`, from
  `SobolevSpace.Fractional.gagDouble_eq_lintegral_shift` of the PDE library), and the
  Gagliardo–Fourier identity `SobolevSpace.Fractional.gagDouble_eq_gagJ_mul_fourierSq` of the
  PDE library turns it into `J ∫ |ξ|^{2s} |𝓕w(ξ)|² dξ`.
* `NavierStokes.Hypo.Dissipation.inner_fractional_eq_fourierSq` is the case `u = A.toLp` of
  `NavierStokes.Hypo.inner_levyIntegral_fracKernel`, by
  `NavierStokes.Hypo.levyIntegrand_integrable`. The form with Bochner integrals,
  `NavierStokes.Hypo.Dissipation.inner_fractional_eq_integral`, is its corollary by
  `NavierStokes.Hypo.toReal_fourierSq`; the integrands are integrable
  (`NavierStokes.Hypo.integrable_fourier_componentLp`). The component of a smooth field is the
  class of a smooth function by `NavierStokes.Hypo.componentLp_toLp`.
* The singular integral is symmetric: `⟨v, 𝓛u⟩ = ⟨𝓛v, u⟩` when both integrands are integrable,
  for every kernel (`NavierStokes.Hypo.inner_levyIntegral_comm` of
  `NavierStokes/Hypo/FracLaplacian.lean`).
* `NavierStokes/Hypo/FourierMultiplier.lean` proves the identity for the operator,
  `𝓕(𝓛u) = m 𝓕u` for every kernel (`NavierStokes.Hypo.fourier_levyIntegral`,
  `NavierStokes.Hypo.Dissipation.fourier_fractional`), with the bilinear form. Its symbol for
  the power kernel, `NavierStokes.Hypo.levySymbol_fracKernel`, is
  `NavierStokes.Hypo.integral_fracKernel_mul_one_sub_cos` of this module. The quadratic form
  that follows from the operator identity
  (`NavierStokes.Hypo.inner_levyIntegral_self_eq_sum_integral`) agrees with the one of this
  module. The two are proved independently, here through the Gagliardo seminorm.
* `NavierStokes/Hypo/Normalization.lean` names the constant
  (`NavierStokes.Hypo.fracConstant s = (J/2)/(2π)^{2s}`) and restates the quadratic form in the
  standard normalization (`NavierStokes.Hypo.Dissipation.inner_fractional_eq_fracConstant_mul`,
  a corollary of `NavierStokes.Hypo.Dissipation.inner_fractional_eq_integral`).

## What stays open

* A closed form of `J`. The constant is the integral
  `J/2 = ∫ |z|^{-(3 + 2s)} (1 - cos (2π z·e)) dz`
  (`NavierStokes.Hypo.integral_fracKernel_mul_one_sub_cos`). It is `(2π)^{2s} C_s` with
  `C_s = ∫ (1 - cos z₁) |z|^{-(3 + 2s)} dz`: `NavierStokes/Hypo/Normalization.lean` names the
  constant (`fracConstant s = (J/2)/(2π)^{2s}`), proves that it is this integral at a unit
  vector, and proves `s · fracConstant s → 2π` as `s → 0+`. The value of `C_s` in Gamma functions
  is not formalized, and no operator `(-Δ)^s` is defined here: the statements are about the
  symbol `|ξ|^{2s}`.
* In this module: an identity for the operator, the bilinear form `⟨A, 𝓛ₛB⟩`, or the symbol of
  another kernel. Only the quadratic form `A ↦ ⟨A, 𝓛ₛA⟩` of the power kernel is computed here,
  through the Gagliardo seminorm; the identities in extended reals hold on all of `L²`. The
  identity `𝓕(𝓛u) = m 𝓕u` for every kernel, with the bilinear form, is proved in
  `NavierStokes/Hypo/FourierMultiplier.lean`, for the fields at which the integrand of the
  singular integral is integrable.
* The quadratic form at a field at which the integrand of the singular integral is not
  integrable. There the singular integral is zero by the convention of the Bochner integral,
  and the identity with real numbers is not claimed.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. 136 (2012), 521–573: Proposition 3.4 is the identity of the
  Gagliardo seminorm and the Fourier integral, formalized in the PDE library
  (`PDE/Spaces/Sobolev/Fractional/Domain/GagliardoFourier.lean`) and used here.
-/

noncomputable section

open MeasureTheory Filter InnerProductSpace EulerLpTranslation EulerLpTranslation.SmoothL2Field
  SobolevSpace.Fractional SobolevSpace.Fractional.GagliardoKernel
open scoped ENNReal FourierTransform

namespace NavierStokes.Hypo

/-! ### Components of an `L²` field -/

section Components

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Postcomposition with a continuous linear map commutes with the translations of `L²`. -/
theorem compLpL_translation (L : V →L[ℝ] W) (z : ℝ^3) (u : L2Space V) :
    L.compLpL 2 volume (translation z u) = translation z (L.compLpL 2 volume u) := by
  rw [translation_eq_translateL2, translation_eq_translateL2]
  exact PDE.Analysis.compLp_translateL2 ℝ L (-z) u

variable {ι : Type*} [Fintype ι]

/-- The `j`-th component of an `L²` field on `ℝ³` with values in a Euclidean space, as a complex
function: the class in `L²(ℝ³; ℂ)` of `x ↦ (u(x)ⱼ : ℂ)` (`componentLp_ae`). It is a continuous
real-linear map of the field. -/
def componentLp (j : ι) : L2Space (EuclideanSpace ℝ ι) →L[ℝ] L2Space ℂ :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ)).compLpL 2 volume

/-- The component `componentLp j u` is almost everywhere `x ↦ (u(x)ⱼ : ℂ)`. -/
theorem componentLp_ae (j : ι) (u : L2Space (EuclideanSpace ℝ ι)) :
    componentLp j u =ᵐ[volume] fun x ↦ ((u x j : ℝ) : ℂ) := by
  filter_upwards [(Complex.ofRealCLM.comp
    (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ)).coeFn_compLpL u] with x hx
  exact hx

/-- The component of the class of a smooth field `A` is the class of the smooth field
`x ↦ (A(x)ⱼ : ℂ)` (`mapField`), all of whose derivatives are square integrable. -/
theorem componentLp_toLp (j : ι) (A : SmoothL2Field (EuclideanSpace ℝ ι)) :
    componentLp j A.toLp = (mapField (Complex.ofRealCLM.comp
      (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ)) A).toLp :=
  (toLp_mapField _ A).symm

/-- The components commute with the translations. -/
theorem componentLp_translation (j : ι) (z : ℝ^3) (u : L2Space (EuclideanSpace ℝ ι)) :
    componentLp j (translation z u) = translation z (componentLp j u) :=
  compLpL_translation _ z u

/-- The squared `L²` norm of a field with values in a Euclidean space is the sum of the squared
`L²` norms of its components: `MeasureTheory.Lp.norm_sq_piLp_of_ae_coordinates` of the PDE library
for the real components, which have the norms of the complex ones. -/
theorem norm_sq_eq_sum_componentLp (u : L2Space (EuclideanSpace ℝ ι)) :
    ‖u‖ ^ 2 = ∑ j, ‖componentLp j u‖ ^ 2 := by
  let P (j : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj j
  have hv : ∀ᵐ x ∂(volume : Measure ℝ^3), ∀ j, u x j = (P j).compLpL 2 volume u x := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (P j).coeFn_compLpL u] with x hx j
    exact (hx j).symm
  have hn (j : ι) : ‖componentLp j u‖ = ‖(P j).compLpL 2 volume u‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [componentLp_ae j u, (P j).coeFn_compLpL u] with x h1 h2
    rw [h1, h2, Complex.norm_real]
    rfl
  rw [Lp.norm_sq_piLp_of_ae_coordinates (E := fun _ : ι ↦ ℝ) u
    (fun j ↦ (P j).compLpL 2 volume u) hv]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hn]

end Components

/-! ### The Gagliardo form and the Fourier form of the increments -/

section Increments

variable {ι : Type*} [Fintype ι]

/-- For a complex function `w` in `L²(ℝ³)` and every real `s`, the integral over the increments
`z` of `|z|^{-(3 + 2s)} ‖w - w(· + z)‖₂²` is the Gagliardo double integral
`∫∫ |w(x) - w(y)|² / |x - y|^{3 + 2s} dx dy` of the PDE library. Both sides are extended reals
and may be infinite; for `s ≤ 0` and for `s ≥ 1` they are infinite on paper unless `w = 0`. -/
theorem lintegral_fracKernel_eq_gagDouble (s : ℝ) (w : L2Space ℂ) :
    ∫⁻ z, ENNReal.ofReal (fracKernel s z * ‖w - translation z w‖ ^ 2) = gagDouble 3 s w := by
  rw [gagDouble_eq_lintegral_shift (Lp.stronglyMeasurable w).measurable]
  refine lintegral_congr fun z ↦ ?_
  have hae : (w - translation z w : L2Space ℂ) =ᵐ[volume] fun x ↦ w x - w (x + z) := by
    filter_upwards [Lp.coeFn_sub w (translation z w), translation_ae z w] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hx (x : ℝ^3) : ENNReal.ofReal (‖w (x + z) - w x‖ ^ 2 / ‖z‖ ^ (((3 : ℕ) : ℝ) + 2 * s)) =
      ENNReal.ofReal (fracKernel s z) * ‖w x - w (x + z)‖ₑ ^ 2 := by
    rw [fracKernel, Real.rpow_neg (norm_nonneg z), Nat.cast_ofNat, norm_sub_rev, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg z) _)),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc ENNReal.ofReal (fracKernel s z * ‖w - translation z w‖ ^ 2)
      = ENNReal.ofReal (fracKernel s z) * ENNReal.ofReal (‖w - translation z w‖ ^ 2) :=
        ENNReal.ofReal_mul (fracKernel_nonneg s z)
    _ = ENNReal.ofReal (fracKernel s z) * ∫⁻ x, ‖w x - w (x + z)‖ₑ ^ 2 :=
        congrArg (ENNReal.ofReal (fracKernel s z) * ·)
          (Lp.lintegral_nnnorm_sq_eq_norm_sq_of_ae_eq _ hae).symm
    _ = ∫⁻ x, ENNReal.ofReal (fracKernel s z) * ‖w x - w (x + z)‖ₑ ^ 2 :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ x, ENNReal.ofReal (‖w (x + z) - w x‖ ^ 2 / ‖z‖ ^ (((3 : ℕ) : ℝ) + 2 * s)) :=
        lintegral_congr fun x ↦ (hx x).symm

/-- The Gagliardo form of the increments. For a field `u` in `L²(ℝ³)` with values in a Euclidean
space and every real `s`, the integral over the increments `z` of
`|z|^{-(3 + 2s)} ‖u - u(· + z)‖₂²` is the sum of the Gagliardo double integrals of the components
of `u`. Both sides are extended reals and may be infinite; for `s ≤ 0` and for `s ≥ 1` they are
infinite on paper unless `u = 0`.

Why it matters: it connects the energy of the singular integral with the Gagliardo seminorm of
the PDE library, on all of `L²`.
Proof idea: the squared norm of an increment is the sum over the components
(`norm_sq_eq_sum_componentLp`), and for one component the integral of the increments is the
double integral (`lintegral_fracKernel_eq_gagDouble`). -/
theorem lintegral_fracKernel_eq_sum_gagDouble (s : ℝ) (u : L2Space (EuclideanSpace ℝ ι)) :
    ∫⁻ z, ENNReal.ofReal (fracKernel s z * ‖u - translation z u‖ ^ 2) =
      ∑ j, gagDouble 3 s (componentLp j u) := by
  have hk : Measurable (fracKernel s) := measurable_norm.pow_const _
  have hm (j : ι) : Measurable fun z : ℝ^3 ↦ ENNReal.ofReal
      (fracKernel s z * ‖componentLp j u - translation z (componentLp j u)‖ ^ 2) :=
    (hk.mul ((continuous_const.sub
      (translation_continuous (componentLp j u))).norm.pow 2).measurable).ennreal_ofReal
  calc ∫⁻ z, ENNReal.ofReal (fracKernel s z * ‖u - translation z u‖ ^ 2)
      = ∫⁻ z, ∑ j, ENNReal.ofReal
          (fracKernel s z * ‖componentLp j u - translation z (componentLp j u)‖ ^ 2) := by
        refine lintegral_congr fun z ↦ ?_
        rw [norm_sq_eq_sum_componentLp, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
          mul_nonneg (fracKernel_nonneg s z) (sq_nonneg _)]
        simp only [map_sub, componentLp_translation]
    _ = ∑ j, ∫⁻ z, ENNReal.ofReal
          (fracKernel s z * ‖componentLp j u - translation z (componentLp j u)‖ ^ 2) :=
        lintegral_finsetSum _ fun j _ ↦ hm j
    _ = ∑ j, gagDouble 3 s (componentLp j u) :=
        Finset.sum_congr rfl fun j _ ↦ lintegral_fracKernel_eq_gagDouble s (componentLp j u)

/-- The Fourier form of the increments. For `0 < s < 1`, a unit vector `e` of `ℝ³` and a field
`u` in `L²(ℝ³)` with values in a Euclidean space, the integral over the increments `z` of
`|z|^{-(3 + 2s)} ‖u - u(· + z)‖₂²` is `gagJ 3 s e` times the sum over the components of the
Fourier integrals `∫ |ξ|^{2s} |𝓕uⱼ(ξ)|² dξ`. Both sides are extended reals and may be infinite.

Why it matters: it is the identity behind the quadratic form of the fractional Laplacian, on
all of `L²` and with no hypothesis of integrability.
Proof idea: `lintegral_fracKernel_eq_sum_gagDouble`, and for each component the
Gagliardo–Fourier identity `gagDouble_eq_gagJ_mul_fourierSq` of the PDE library. -/
theorem lintegral_fracKernel_eq_fourierSq {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {e : ℝ^3}
    (he : ‖e‖ = 1) (u : L2Space (EuclideanSpace ℝ ι)) :
    ∫⁻ z, ENNReal.ofReal (fracKernel s z * ‖u - translation z u‖ ^ 2) =
      ENNReal.ofReal (gagJ 3 s e) * ∑ j, fourierSq 3 s (𝓕 (componentLp j u) : L2Space ℂ) := by
  rw [lintegral_fracKernel_eq_sum_gagDouble, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    gagDouble_eq_gagJ_mul_fourierSq hs hs1 he (componentLp j u)

/-- For `0 < s < 1` and a field `u` in `L²(ℝ³)` with values in a Euclidean space, the integral
over the increments `z` of `|z|^{-(3 + 2s)} ‖u - u(· + z)‖₂²` is finite exactly when the Fourier
integral `∫ |ξ|^{2s} |𝓕uⱼ(ξ)|² dξ` of every component is finite.

Why it matters: it describes on the Fourier side the fields of `L²` whose integral of
increments is finite: each component satisfies the homogeneous Sobolev condition of order `s`.
Proof idea: `lintegral_fracKernel_eq_sum_gagDouble`, and for each component
`gagDouble_lt_top_iff` of the PDE library. -/
theorem lintegral_fracKernel_lt_top_iff {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (u : L2Space (EuclideanSpace ℝ ι)) :
    ∫⁻ z, ENNReal.ofReal (fracKernel s z * ‖u - translation z u‖ ^ 2) < ⊤ ↔
      ∀ j, fourierSq 3 s (𝓕 (componentLp j u) : L2Space ℂ) < ⊤ := by
  rw [lintegral_fracKernel_eq_sum_gagDouble, ENNReal.sum_lt_top]
  exact ⟨fun h j ↦ (gagDouble_lt_top_iff hs hs1 _).mp (h j (Finset.mem_univ j)),
    fun h j _ ↦ (gagDouble_lt_top_iff hs hs1 _).mpr (h j)⟩

end Increments

/-! ### The energy of a singular integral as an extended real -/

section Energy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- When the integrand of the singular integral of a kernel `k` at `u` in `L²(ℝ³; H)`, `H` a
real inner product space, is integrable, so is `z ↦ k(z) ‖u - u(· + z)‖₂²`. -/
theorem integrable_mul_norm_sub_translation_sq {k : ℝ^3 → ℝ} {u : L2Space H}
    (h : Integrable (levyIntegrand k u)) :
    Integrable fun z ↦ k z * ‖u - translation z u‖ ^ 2 := by
  refine ((h.const_inner (𝕜 := ℝ) u).const_mul 2).congr (Eventually.of_forall fun z ↦ ?_)
  change 2 * ⟪u, levyIntegrand k u z⟫_ℝ = k z * ‖u - translation z u‖ ^ 2
  rw [inner_levyIntegrand]
  ring

/-- The energy identity of the singular integral of a kernel `k ≥ 0`, as an extended real:
`2⟨u, 𝓛u⟩ = ∫ k(z) ‖u - u(· + z)‖₂² dz` for `u` in `L²(ℝ³; H)`, `H` a real Hilbert space, such
that the integrand of `𝓛u` is integrable. In particular the right side is finite.

Why it matters: in this form the energy identity can be compared with the Gagliardo double
integral, which is an extended real.
Proof idea: `inner_levyIntegral` of `NavierStokes/Hypo/FracLaplacian.lean`, and the Bochner
integral of a nonnegative integrable function is its lower integral. -/
theorem ofReal_inner_levyIntegral [CompleteSpace H] {k : ℝ^3 → ℝ} (hk0 : ∀ z, 0 ≤ k z)
    {u : L2Space H} (h : Integrable (levyIntegrand k u)) :
    ENNReal.ofReal (2 * ⟪u, levyIntegral k u⟫_ℝ) =
      ∫⁻ z, ENNReal.ofReal (k z * ‖u - translation z u‖ ^ 2) := by
  have h2 : 2 * ⟪u, levyIntegral k u⟫_ℝ = ∫ z, k z * ‖u - translation z u‖ ^ 2 := by
    rw [inner_levyIntegral k h, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z ↦
      show 2 * (k z * ‖u - translation z u‖ ^ 2 / 2) = k z * ‖u - translation z u‖ ^ 2 by ring)
  rw [h2, ofReal_integral_eq_lintegral_ofReal (integrable_mul_norm_sub_translation_sq h)
    (Eventually.of_forall fun z ↦ mul_nonneg (hk0 z) (sq_nonneg _))]

end Energy

/-- The energy dissipated by `Dissipation.ofLevyKernel` on a smooth field `A`, as an extended
real: `2⟨A, 𝓛A⟩ = ∫ k(z) ‖A - A(· + z)‖₂² dz`, for every kernel `k ≥ 0` with integrable Lévy
weight. In particular the right side is finite. This is `Dissipation.inner_ofLevyKernel` in
extended reals.

Why it matters: for a smooth field the energy that a jump operator removes is the integral of
the increments, a finite number.
Proof idea: `ofReal_inner_levyIntegral`; the integrand of the singular integral at a smooth
field is integrable (`levyIntegrand_integrable`). -/
theorem Dissipation.ofReal_inner_ofLevyKernel (k : ℝ^3 → ℝ) (hk : Integrable (levyWeight k))
    (hk0 : ∀ z, 0 ≤ k z) (A : SmoothL2Field ℝ^3) :
    ENNReal.ofReal (2 * ⟪A.toLp, ((Dissipation.ofLevyKernel k hk hk0).op A).toLp⟫_ℝ) =
      ∫⁻ z, ENNReal.ofReal
        (k z * ‖A.toLp - EulerMeanSolenoidal.translation z A.toLp‖ ^ 2) :=
  (congrArg (fun v ↦ ENNReal.ofReal (2 * ⟪A.toLp, v⟫_ℝ)) (levyField_toLp k hk A)).trans
    (ofReal_inner_levyIntegral hk0 (levyIntegrand_integrable hk A))

/-! ### The Fourier symbol of the fractional Laplacian -/

/-- For `0 < s < 1` and `u` in `L²(ℝ³; ℝᵐ)` such that the integrand of the singular integral of
the kernel `|z|^{-(3 + 2s)}` at `u` is integrable, the Fourier integral
`∫ |ξ|^{2s} |𝓕uⱼ(ξ)|² dξ` of every component is finite. -/
theorem fourierSq_componentLp_lt_top_of_integrable {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s)
    (hs1 : s < 1) {u : L2Space (EuclideanSpace ℝ ι)}
    (h : Integrable (levyIntegrand (fracKernel s) u)) (j : ι) :
    fourierSq 3 s (𝓕 (componentLp j u) : L2Space ℂ) < ⊤ := by
  refine (lintegral_fracKernel_lt_top_iff hs hs1 u).mp ?_ j
  rw [← ofReal_inner_levyIntegral (fracKernel_nonneg s) h]
  exact ENNReal.ofReal_lt_top

/-- For `0 < s < 1` and a smooth field `A` on `ℝ³` all of whose derivatives are square
integrable, the Fourier integral `∫ |ξ|^{2s} |𝓕Aⱼ(ξ)|² dξ` of every component is finite.

Why it matters: the right side of `Dissipation.inner_fractional_eq_fourierSq` is a sum of
finite numbers.
Proof idea: `fourierSq_componentLp_lt_top_of_integrable`; the integrand of the singular
integral at a smooth field is integrable (`levyIntegrand_integrable`). -/
theorem fourierSq_componentLp_lt_top {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (A : SmoothL2Field ℝ^3)
    (j : Fin 3) : fourierSq 3 s (𝓕 (componentLp j A.toLp) : L2Space ℂ) < ⊤ :=
  fourierSq_componentLp_lt_top_of_integrable hs hs1
    (levyIntegrand_integrable (integrable_levyWeight_fracKernel hs hs1) A) j

/-- **The quadratic form of the singular integral of the kernel `|z|^{-(3 + 2s)}` on the Fourier
side.** For `0 < s < 1`, a unit vector `e` of `ℝ³` and every `u` in `L²(ℝ³; ℝᵐ)` such that the
integrand of the singular integral `𝓛ₛu` is integrable:
`⟨u, 𝓛ₛu⟩ = (J/2) ∑ⱼ ∫ |ξ|^{2s} |𝓕uⱼ(ξ)|² dξ` with `J = gagJ 3 s e`. Each integral is the real
value of `fourierSq 3 s`, which is finite (`fourierSq_componentLp_lt_top_of_integrable`). The
hypothesis holds for the class of a smooth field all of whose derivatives are square integrable
(`levyIntegrand_integrable`).

Why it matters: the identity is a fact about the singular integral on `L²`. It holds wherever
the singular integral converges absolutely in `L²`, not only at smooth fields.
Proof idea: `ofReal_inner_levyIntegral` writes `2⟨u, 𝓛ₛu⟩` as the integral of the increments,
and `lintegral_fracKernel_eq_fourierSq` is the Fourier form of that integral. Both sides are
finite, so the identity of extended reals gives the identity of real numbers. -/
theorem inner_levyIntegral_fracKernel {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {e : ℝ^3} (he : ‖e‖ = 1) {u : L2Space (EuclideanSpace ℝ ι)}
    (h : Integrable (levyIntegrand (fracKernel s) u)) :
    ⟪u, levyIntegral (fracKernel s) u⟫_ℝ = gagJ 3 s e / 2 *
      ∑ j, (fourierSq 3 s (𝓕 (componentLp j u) : L2Space ℂ)).toReal := by
  have h2 := congrArg ENNReal.toReal ((ofReal_inner_levyIntegral (fracKernel_nonneg s) h).trans
    (lintegral_fracKernel_eq_fourierSq hs hs1 he u))
  rw [ENNReal.toReal_ofReal
      (mul_nonneg zero_le_two (inner_levyIntegral_nonneg (fracKernel_nonneg s) u)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (gagJ_nonneg e),
    ENNReal.toReal_sum fun j _ ↦ (fourierSq_componentLp_lt_top_of_integrable hs hs1 h j).ne]
    at h2
  linarith

/-- **The Fourier symbol of the fractional Laplacian, as a quadratic form.** For `0 < s < 1`, a
unit vector `e` of `ℝ³` and a smooth field `A` on `ℝ³` all of whose derivatives are square
integrable:

`⟨A, 𝓛ₛA⟩ = (J/2) ∑ⱼ ∫ |ξ|^{2s} |𝓕Aⱼ(ξ)|² dξ`.

Here `𝓛ₛ` is `Dissipation.fractional s`, the singular integral of the kernel `|z|^{-(3 + 2s)}`
without a normalizing constant; `J = gagJ 3 s e` is the kernel integral
`∫ |e^{2πi h·e} - 1|² |h|^{-(3 + 2s)} dh` of the PDE library, which is positive
(`gagJ_div_two_pos`), the same for all unit vectors, and not evaluated in closed form;
`Aⱼ = componentLp j A.toLp` is the `j`-th component as a complex function in `L²`; `𝓕` is the
Fourier transform of Mathlib on `L²`; and each integral is the real value of `fourierSq 3 s` of
the PDE library, an extended real that is finite (`fourierSq_componentLp_lt_top`). The statement
covers every field of the class and every `0 < s < 1`. It computes the quadratic form
`A ↦ ⟨A, 𝓛ₛA⟩`, not the operator. It is the case `u = A.toLp` of
`inner_levyIntegral_fracKernel`.

Why it matters: the dissipation `𝓛ₛ` of this folder is a singular integral. The identity shows
that the energy it removes is the energy that the Fourier multiplier `(J/2) |ξ|^{2s}` removes, a
positive multiple of the symbol of `(-Δ)^s`.
Proof idea: `inner_levyIntegral_fracKernel` at `u = A.toLp`; the integrand of the singular
integral at a smooth field is integrable (`levyIntegrand_integrable`). -/
@[answers unforced : lemma]
theorem Dissipation.inner_fractional_eq_fourierSq {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {e : ℝ^3}
    (he : ‖e‖ = 1) (A : SmoothL2Field ℝ^3) :
    ⟪A.toLp, ((Dissipation.fractional s hs hs1).op A).toLp⟫_ℝ = gagJ 3 s e / 2 *
      ∑ j, (fourierSq 3 s (𝓕 (componentLp j A.toLp) : L2Space ℂ)).toReal :=
  (congrArg (fun v ↦ ⟪A.toLp, v⟫_ℝ)
    (levyField_toLp (fracKernel s) (integrable_levyWeight_fracKernel hs hs1) A)).trans
      (inner_levyIntegral_fracKernel hs hs1 he
        (levyIntegrand_integrable (integrable_levyWeight_fracKernel hs hs1) A))

/-- The kernel integral `gagJ n s e` of the PDE library is positive at a unit vector `e` of
`ℝⁿ`, for `0 < s < 1`. A unit vector exists only in positive dimension. -/
theorem gagJ_pos_of_norm_eq_one {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {e : ℝ^n}
    (he : ‖e‖ = 1) : 0 < gagJ n s e := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h ↦ by
    subst h
    simp [Subsingleton.elim e 0] at he
  exact gagJ_pos hn hs hs1 fun h ↦ by simp [h] at he

/-- The constant `gagJ 3 s e / 2` of `Dissipation.inner_fractional_eq_fourierSq` is positive, for
`0 < s < 1` and a unit vector `e` of `ℝ³`.

Why it matters: the symbol `(J/2) |ξ|^{2s}` is then a positive multiple of the symbol
`(2π|ξ|)^{2s}` of `(-Δ)^s`.
Proof idea: `gagJ_pos_of_norm_eq_one`, which is `gagJ_pos` of the PDE library at a unit
vector. -/
theorem gagJ_div_two_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {e : ℝ^3} (he : ‖e‖ = 1) :
    0 < gagJ 3 s e / 2 :=
  half_pos (gagJ_pos_of_norm_eq_one hs hs1 he)

-- A unit vector of `ℝ³`: the premise `‖e‖ = 1` of the theorems of this section holds for it.
example : ‖(EuclideanSpace.single 0 1 : ℝ^3)‖ = 1 := by simp

/-- For every real `s`, every frequency `ξ` and every jump `z` of `ℝ³`:
`|z|^{-(3 + 2s)} (1 - cos (2π z·ξ))` is half the kernel `gagKernel 3 s ξ z` of the PDE library,
that is `½ |e^{2πi z·ξ} - 1|² / |z|^{3 + 2s}`. -/
theorem fracKernel_mul_one_sub_cos (s : ℝ) (ξ z : ℝ^3) :
    fracKernel s z * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ)) = gagKernel 3 s ξ z / 2 := by
  have hc (t : ℝ) : ‖(𝐞 t : ℂ) - 1‖ ^ 2 = 2 * (1 - Real.cos (2 * Real.pi * t)) := by
    have h : ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I = Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) :=
      mul_comm _ _
    rw [Real.fourierChar_apply, h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      sq_abs, mul_pow, Real.sin_sq_eq_half_sub,
      show 2 * (2 * Real.pi * t / 2) = 2 * Real.pi * t by ring]
    ring
  rw [gagKernel, fourierCharFn_apply, hc, fracKernel, Real.rpow_neg (norm_nonneg z),
    Nat.cast_ofNat]
  ring

/-- For `0 < s < 1` and every frequency `ξ`, the function
`z ↦ |z|^{-(3 + 2s)} (1 - cos (2π z·ξ))` is integrable on `ℝ³`. -/
theorem integrable_fracKernel_mul_one_sub_cos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (ξ : ℝ^3) :
    Integrable fun z ↦ fracKernel s z * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ)) :=
  ((integrable_gagKernel (by norm_num) hs hs1 ξ).div_const 2).congr
    (Eventually.of_forall fun z ↦ (fracKernel_mul_one_sub_cos s ξ z).symm)

/-- **The symbol of the fractional kernel.** For `s > 0`, a unit vector `e` of `ℝ³` and every
frequency `ξ`: `∫ |z|^{-(3 + 2s)} (1 - cos (2π z·ξ)) dz = (J/2) |ξ|^{2s}` with `J = gagJ 3 s e`. For
`0 < s < 1` the left side is the factor by which the singular integral of the kernel
`|z|^{-(3 + 2s)}` multiplies the plane wave `e^{2πi x·ξ}` on paper. At `ξ = e` the identity only
unfolds the constant: `J/2 = ∫ |z|^{-(3 + 2s)} (1 - cos (2π z·e)) dz`; it does not evaluate it.
For `0 < s < 1` the integrand is integrable (`integrable_fracKernel_mul_one_sub_cos`). For
`s ≥ 1` and `ξ ≠ 0` it is not integrable on paper, and then both sides are zero by the
convention of the Bochner integral.

Why it matters: it is the symbol of the singular integral of the power kernel.
`levySymbol_fracKernel` of `NavierStokes/Hypo/FourierMultiplier.lean` is this identity, and
`NavierStokes/Hypo/Normalization.lean` restates it with the constant `fracConstant`.
Proof idea: `1 - cos (2π z·ξ) = ½ |e^{2πi z·ξ} - 1|²` (`fracKernel_mul_one_sub_cos`), so the left
side is `gagJ 3 s ξ / 2`, and `gagJ_eq_mul_rpow` of the PDE library gives
`gagJ 3 s ξ = gagJ 3 s e · |ξ|^{2s}`. -/
theorem integral_fracKernel_mul_one_sub_cos {s : ℝ} (hs : 0 < s) {e : ℝ^3} (he : ‖e‖ = 1)
    (ξ : ℝ^3) :
    ∫ z, fracKernel s z * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ)) =
      gagJ 3 s e / 2 * ‖ξ‖ ^ (2 * s) := by
  have h : ∫ z, fracKernel s z * (1 - Real.cos (2 * Real.pi * ⟪z, ξ⟫_ℝ)) = gagJ 3 s ξ / 2 := by
    rw [gagJ, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ fracKernel_mul_one_sub_cos s ξ z)
  rw [h, gagJ_eq_mul_rpow hs he ξ]
  ring

/-! ### The Fourier integral as a Bochner integral -/

section Bochner

variable {n : ℕ}

/-- The Fourier integral `fourierSq n s g` of the PDE library is the lower integral of
`|ξ|^{2s} |g(ξ)|²`. -/
theorem fourierSq_eq_lintegral (s : ℝ) (g : ℝ^n → ℂ) :
    fourierSq n s g = ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖g ξ‖ ^ 2) := by
  rw [fourierSq]
  refine lintegral_congr fun ξ ↦ ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg ξ) _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- For an almost everywhere strongly measurable `g`, the real value of the Fourier integral
`fourierSq n s g` is the Bochner integral `∫ |ξ|^{2s} |g(ξ)|² dξ`. Both are zero when the Fourier
integral is infinite. -/
theorem toReal_fourierSq (s : ℝ) {g : ℝ^n → ℂ} (hg : AEStronglyMeasurable g volume) :
    (fourierSq n s g).toReal = ∫ ξ, ‖ξ‖ ^ (2 * s) * ‖g ξ‖ ^ 2 := by
  have hm : AEStronglyMeasurable (fun ξ : ℝ^n ↦ ‖ξ‖ ^ (2 * s) * ‖g ξ‖ ^ 2) volume :=
    (measurable_norm.pow_const (2 * s)).aestronglyMeasurable.mul (hg.norm.pow 2)
  rw [fourierSq_eq_lintegral, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ξ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (sq_nonneg _)) hm]

/-- For an almost everywhere strongly measurable `g`, the function `ξ ↦ |ξ|^{2s} |g(ξ)|²` is
integrable exactly when the Fourier integral `fourierSq n s g` is finite. -/
theorem integrable_iff_fourierSq_lt_top {s : ℝ} {g : ℝ^n → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ (2 * s) * ‖g ξ‖ ^ 2) ↔ fourierSq n s g < ⊤ := by
  have hm : AEStronglyMeasurable (fun ξ : ℝ^n ↦ ‖ξ‖ ^ (2 * s) * ‖g ξ‖ ^ 2) volume :=
    (measurable_norm.pow_const (2 * s)).aestronglyMeasurable.mul (hg.norm.pow 2)
  have h0 : 0 ≤ᵐ[volume] fun ξ : ℝ^n ↦ ‖ξ‖ ^ (2 * s) * ‖g ξ‖ ^ 2 :=
    Eventually.of_forall fun ξ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (sq_nonneg _)
  rw [fourierSq_eq_lintegral, ← hasFiniteIntegral_iff_ofReal h0]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hm, h⟩⟩

end Bochner

/-- For `0 < s < 1` and `u` in `L²(ℝ³; ℝᵐ)` such that the integrand of the singular integral of
the kernel `|z|^{-(3 + 2s)}` at `u` is integrable, the function `ξ ↦ |ξ|^{2s} |𝓕uⱼ(ξ)|²` is
integrable, for every component. -/
theorem integrable_fourier_componentLp {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {u : L2Space (EuclideanSpace ℝ ι)} (h : Integrable (levyIntegrand (fracKernel s) u)) (j : ι) :
    Integrable fun ξ ↦ ‖ξ‖ ^ (2 * s) * ‖(𝓕 (componentLp j u) : L2Space ℂ) ξ‖ ^ 2 :=
  (integrable_iff_fourierSq_lt_top (Lp.aestronglyMeasurable _)).mpr
    (fourierSq_componentLp_lt_top_of_integrable hs hs1 h j)

/-- The Fourier symbol of the fractional Laplacian as a quadratic form, with Bochner integrals:
`Dissipation.inner_fractional_eq_fourierSq` with each Fourier integral written as
`∫ |ξ|^{2s} |𝓕Aⱼ(ξ)|² dξ`. The integrands are integrable (`integrable_fourier_componentLp` at
`A.toLp`, with `levyIntegrand_integrable`). The hypotheses are those of that theorem: `0 < s < 1`,
a unit vector `e` of `ℝ³` and a smooth field `A` all of whose derivatives are square integrable.

Why it matters: the Fourier integrals are integrals of integrable functions. In this form
`NavierStokes/Hypo/Normalization.lean` uses the identity
(`Dissipation.inner_fractional_eq_fracConstant_mul`).
Proof idea: `Dissipation.inner_fractional_eq_fourierSq`, and `toReal_fourierSq` for each
component. -/
theorem Dissipation.inner_fractional_eq_integral {s : ℝ} (hs : 0 < s) (hs1 : s < 1) {e : ℝ^3}
    (he : ‖e‖ = 1) (A : SmoothL2Field ℝ^3) :
    ⟪A.toLp, ((Dissipation.fractional s hs hs1).op A).toLp⟫_ℝ = gagJ 3 s e / 2 *
      ∑ j, ∫ ξ, ‖ξ‖ ^ (2 * s) * ‖(𝓕 (componentLp j A.toLp) : L2Space ℂ) ξ‖ ^ 2 := by
  rw [Dissipation.inner_fractional_eq_fourierSq hs hs1 he A]
  exact congrArg (gagJ 3 s e / 2 * ·) (Finset.sum_congr rfl fun j _ ↦
    toReal_fourierSq s (Lp.aestronglyMeasurable _))

end NavierStokes.Hypo
