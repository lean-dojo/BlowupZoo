/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/FourierConvolution.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.TorusFourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The frequency cutoff as a convolution on `ℝ³`

Convolution on `ℝ³` with an integrable kernel `K` multiplies the `k`-th coefficient of a
trigonometric polynomial by `K̂(k)`, and it maps a field bounded by `M` to one bounded by
`‖K‖_{L¹} M`. `TorusEuler.liftConvolution_lift_finiteFourierSum` is the first statement, for the
convolution `TorusEuler.liftConvolution`, `∫ K(y) f(x - y) dy`, and
`TorusEuler.norm_liftConvolution_le` is the second. We also define the dilated kernel `Λ³ K(Λy)`
and, for a smooth `ψ` supported in `|ξ| ≤ 2`, the Schwartz kernel `TorusEuler.cutoffSchwartzKernel`
with `K̂ = ψ`. `Euler.Torus.Fourier.CutoffBounds` shows that convolution with its dilation is the
frequency cutoff.

## Motivation

How can the cutoff `S_Λ` be estimated in supremum and Hölder norms? The proof of Lemma B.1 of the
paper computes `S_Λ f` as the convolution of the periodic extension of `f` to `ℝ³` with the kernel
`K_Λ(y) = Λ³ K(Λy)`, where `K` is the inverse Fourier transform of the symbol `ψ`. This module
defines that Euclidean convolution and that kernel and proves what does not depend on `f`: the modes
are eigenfunctions, the scaling rules of the kernel, and the two elementary norm bounds. The bounds
of Lemma B.1, and with them the frequency truncation of Subsection 5.7, rest on these facts.

## The idea

A mode `e^{2πi k·x}` is an eigenfunction of the convolution with any kernel `K`, and the eigenvalue
is the Fourier transform of `K` at `k`. So the convolution multiplies the `k`-th coefficient of a
trigonometric polynomial by `K̂(k)`. Let `K` be the inverse Fourier transform of `ψ`. It is a
Schwartz function, because `ψ` is smooth with compact support, and `K̂ = ψ`. The dilated kernel
`K_Λ` has the transform `ψ(·/Λ)`, which is the symbol of the cutoff. The dilation keeps the `L¹`
norm, multiplies the `j`-th absolute moment by `Λ⁻ʲ`, and keeps the integral `ψ(0)`. The convolution
of a field bounded by `M` is bounded by `‖K‖_{L¹} M`, and the same holds for increments. This bounds
the supremum and the Hölder quotients of the cutoff by constants that do not depend on `Λ`.

## Main results

* **definition** `TorusEuler.liftConvolution`: the convolution `∫ K(y) f(x - y) dy` of a field on
  `ℝ³` with values in a normed space against a scalar kernel.
* **lemma** `TorusEuler.norm_liftConvolution_le`: for an integrable kernel and a field bounded by
  `M`, the convolution is bounded by `‖K‖_{L¹} M` at every point.
* **lemma** `TorusEuler.norm_liftConvolution_increment_le`: for an integrable kernel and a bounded
  continuous field with values in a Banach space whose increments by a vector `v` are at most `D`,
  the increments by `v` of the convolution are at most `‖K‖_{L¹} D`.
* **lemma** `TorusEuler.liftConvolution_lift_finiteFourierSum`: for an integrable kernel, the
  convolution multiplies the `k`-th coefficient of every trigonometric polynomial by `K̂(k)`.
* **definition** `TorusEuler.scaledLiftKernel`: the dilated kernel `K_Λ(y) = Λ³ K(Λy)`.
* **lemma** `TorusEuler.fourier_scaledLiftKernel`: for `Λ > 0`, `K̂_Λ(ξ) = K̂(ξ/Λ)`.
* **lemma** `TorusEuler.integral_norm_pow_scaledLiftKernel`: for `Λ > 0` and every `j`,
  `∫ |y|ʲ |K_Λ(y)| dy = Λ⁻ʲ ∫ |y|ʲ |K(y)| dy`.
* **definition** `TorusEuler.cutoffSchwartzKernel`: for a smooth `ψ` that vanishes outside the ball
  of radius two, the Schwartz function `K` with `K̂ = ψ`
  (`TorusEuler.fourier_cutoffSchwartzKernel`).

## Relations

The module uses `fourierMode`, `fourierMode_eq_exp` and `finiteFourierSum` of
`Euler.Torus.Fourier.TorusFourier` and Mathlib's Fourier inversion on Schwartz functions.
`Euler.Torus.Fourier.KernelMoments` proves the moment conditions of the dilated kernel.
`Euler.Torus.Fourier.CutoffBounds` proves that the convolution of the lift of a continuous field
with the dilated kernel is its cutoff (`TorusEuler.liftConvolution_cutoffSchwartzKernel`), and
`Euler.Torus.Fourier.HolderTail` and `Euler.Torus.Fourier.PhysicalCutoffEstimates` derive the Hölder
bounds. `Euler.Torus.Paper.AppendixB` states the operator bounds of Lemma B.1
(`TorusEuler.paperLemmaB1_cutoff_sup`, `TorusEuler.paperLemmaB1_cutoff_holder`) from
`norm_liftConvolution_le` and `norm_liftConvolution_increment_le`.
`Euler.Torus.Endpoint.PressureRecovery` and `Euler.Torus.Endpoint.DyadicMultiplierKernel` use the
change of variables `integral_scaled`.

## What stays open

The module does not show that the convolution of a periodic field is its cutoff. That passage from
trigonometric polynomials to continuous fields is in `Euler.Torus.Fourier.CutoffBounds`. The kernel
is defined for every smooth `ψ` that vanishes outside the ball of radius two, and no other property
of `ψ` is used here. The constants of the two bounds are `‖K‖_{L¹}`, which is finite for the kernel
of the cutoff but is not computed.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace TorusEuler

noncomputable section

section Convolution

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]

/-- Convolution of a field on the Euclidean lift against a scalar integrable kernel:
`liftConvolution K f x = ∫ K(y) f(x - y) dy`, for a kernel with real or complex values and a field
with values in a normed space. The cutoff of a periodic field is such a convolution with the dilated
kernel of the symbol (`liftConvolution_cutoffSchwartzKernel` in `Euler.Torus.Fourier.CutoffBounds`),
and the bounds of Lemma B.1 of the paper are derived from this form. -/
def liftConvolution (K : Vec3 → 𝕜) (f : Vec3 → E) (x : Vec3) : E :=
  ∫ y, K y • f (x - y)

omit [NormedSpace ℝ E] in
/-- For an integrable kernel and a bounded continuous field, the integrand `y ↦ K(y) f(x - y)` of
the convolution is integrable at every point `x`. -/
theorem integrable_liftConvolution {K : Vec3 → 𝕜} (hK : Integrable K)
    {f : Vec3 → E} (hf : Continuous f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (x : Vec3) :
    Integrable (fun y => K y • f (x - y)) := by
  apply (hK.norm.mul_const M).mono'
    (hK.aestronglyMeasurable.smul (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => by
    change ‖K y • f (x - y)‖ ≤ ‖K y‖ * M
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM (x - y)) (norm_nonneg _)

/-- The convolution of a bounded field with an integrable kernel is bounded: if `|f| ≤ M`
everywhere, then `|K * f(x)| ≤ ‖K‖_{L¹} M` at every point `x`. With the dilated kernel of the symbol
this is the bound of the cutoff on bounded fields in Lemma B.1 of the paper, with a constant that
depends on the symbol alone. The proof bounds the integrand by `|K(y)| M`. -/
theorem norm_liftConvolution_le {K : Vec3 → 𝕜} (hK : Integrable K)
    {f : Vec3 → E} {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (x : Vec3) :
    ‖liftConvolution K f x‖ ≤ (∫ y, ‖K y‖) * M := by
  have h := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y => norm_nonneg (K y • f (x - y)))
    (hK.norm.mul_const M) (Filter.Eventually.of_forall fun y => by
      change ‖K y • f (x - y)‖ ≤ ‖K y‖ * M
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hM (x - y)) (norm_nonneg _))
  rw [integral_mul_const] at h
  exact (norm_integral_le_integral_norm _).trans h

/-- Convolution with an integrable kernel does not increase increments: if `f` is continuous and
bounded with values in a Banach space and `|f(z + v) - f(z)| ≤ D` for all `z`, then
`|K * f(x + v) - K * f(x)| ≤ ‖K‖_{L¹} D`. Applied with `D = [f]_{1/2} |v|^{1/2}` it bounds the
Hölder seminorm of exponent one half of the cutoff, as in Lemma B.1 of the paper. The proof applies
`norm_liftConvolution_le` to the increment of `f`, which commutes with the convolution. -/
theorem norm_liftConvolution_increment_le {K : Vec3 → 𝕜} (hK : Integrable K)
    [CompleteSpace E] {f : Vec3 → E} (hf : Continuous f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (x v : Vec3) {D : ℝ} (hD : ∀ z, ‖f (z + v) - f z‖ ≤ D) :
    ‖liftConvolution K f (x + v) - liftConvolution K f x‖ ≤ (∫ y, ‖K y‖) * D := by
  have h := norm_liftConvolution_le hK hD x
  unfold liftConvolution at *
  rw [← integral_sub (integrable_liftConvolution hK hf hM _)
    (integrable_liftConvolution hK hf hM _)]
  simpa only [smul_sub, show ∀ y : Vec3, x + v - y = x - y + v by intro y; abel] using h

end Convolution

private theorem fourierMode_sub (k : Fin 3 → ℤ) (x y : Vec3) :
    fourierMode k (x - y) = fourierMode k x * fourierMode k (-y) := by
  rw [fourierMode_eq_exp, fourierMode_eq_exp k x, fourierMode_eq_exp k (-y), ← Complex.exp_add]
  congr 1
  simp only [PiLp.sub_apply, PiLp.neg_apply, Complex.ofReal_sub, Complex.ofReal_neg,
    mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

private theorem fourierMode_neg_eq_fourierFactor (k : Fin 3 → ℤ) (y : Vec3) :
    fourierMode k (-y) = Complex.exp ((↑(-2 * Real.pi * ⟪y, latticeVector k⟫) : ℂ) * Complex.I) := by
  rw [fourierMode_eq_exp]
  congr 1
  simp only [PiLp.neg_apply, Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    latticeVector, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_sum]
  simp only [Complex.ofReal_intCast]
  ring

/-- A Fourier character lifted from the torus is an eigenfunction of Euclidean convolution. -/
theorem liftConvolution_fourierMode_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (K : Vec3 → ℂ) (k : Fin 3 → ℤ) (a : E) (x : Vec3) :
    liftConvolution K (fun z => fourierMode k z • a) x =
      fourierMode k x • ((𝓕 K) (latticeVector k) • a) := by
  rw [Real.fourier_eq', liftConvolution]
  simp only [← fourierMode_neg_eq_fourierFactor, smul_eq_mul]
  rw [← integral_smul_const, ← integral_smul]
  congr 1
  funext y
  rw [fourierMode_sub, smul_smul, smul_smul]
  congr 1
  ring

/-- Convolution with a kernel `K` multiplies the scalar mode of frequency `k` by the Fourier
transform of `K` at `k`. -/
theorem liftConvolution_fourierMode (K : Vec3 → ℂ) (k : Fin 3 → ℤ) (x : Vec3) :
    liftConvolution K (fourierMode k) x = (𝓕 K) (latticeVector k) * fourierMode k x := by
  rw [mul_comm]
  simpa only [smul_eq_mul, mul_one] using liftConvolution_fourierMode_smul K k (1 : ℂ) x

/-- The Euclidean dilation of the Appendix B kernel, including its Jacobian: `K_Λ(y) = Λ³ K(Λy)`.
For `Λ > 0` it has the `L¹` norm of `K` (`integral_norm_scaledLiftKernel`) and the Fourier transform
`ξ ↦ K̂(ξ/Λ)` (`fourier_scaledLiftKernel`). So the convolution with it is the cutoff at the
frequency `Λ` when `K̂ = ψ`. -/
def scaledLiftKernel (Λ : ℝ) (K : Vec3 → ℂ) (y : Vec3) : ℂ :=
  Λ ^ 3 • K (Λ • y)

/-- The dilation of an integrable kernel is integrable, for `Λ > 0`. -/
theorem integrable_scaledLiftKernel {Λ : ℝ} (hΛ : 0 < Λ) {K : Vec3 → ℂ} (hK : Integrable K) :
    Integrable (scaledLiftKernel Λ K) := by
  change Integrable ((Λ ^ 3 : ℝ) • (fun y : Vec3 => K (Λ • y)))
  exact ((integrable_comp_smul_iff volume K hΛ.ne').mpr hK).smul (Λ ^ 3 : ℝ)

/-- A dilation by `Λ > 0` with the Jacobian factor `Λ ^ 3` does not change the integral of a
function on `Vec3`. -/
theorem integral_scaled {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Λ : ℝ} (hΛ : 0 < Λ) (g : Vec3 → F) :
    (∫ y : Vec3, Λ ^ 3 • g (Λ • y)) = ∫ y, g y := by
  rw [integral_smul, integral_comp_smul_of_nonneg volume g Λ (hR := hΛ.le),
    finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hΛ.ne'), one_smul]

/-- For `Λ > 0` the dilated kernel has the same `L¹` norm as the kernel. This is why the operator
bounds of the cutoff do not depend on `Λ`. -/
theorem integral_norm_scaledLiftKernel {Λ : ℝ} (hΛ : 0 < Λ) (K : Vec3 → ℂ) :
    (∫ y, ‖scaledLiftKernel Λ K y‖) = ∫ y, ‖K y‖ := by
  simpa only [scaledLiftKernel, norm_smul, Real.norm_of_nonneg (pow_nonneg hΛ.le _),
    smul_eq_mul] using integral_scaled hΛ (fun y => ‖K y‖)

/-- Dilation rescales each absolute kernel moment by the inverse power of the scale: for `Λ > 0` and
every `j`, `∫ |y|ʲ |K_Λ(y)| dy = Λ⁻ʲ ∫ |y|ʲ |K(y)| dy`. This is the source of the factor `Λ^{s-M}`
in the tail bound (B.2) of the paper, and `Euler.Torus.Fourier.KernelMoments` uses it. The proof is
the change of variables `y ↦ Λy`. -/
theorem integral_norm_pow_scaledLiftKernel {Λ : ℝ} (hΛ : 0 < Λ) (K : Vec3 → ℂ) (j : ℕ) :
    (∫ y, ‖y‖ ^ j * ‖scaledLiftKernel Λ K y‖) =
      (Λ⁻¹) ^ j * ∫ y, ‖y‖ ^ j * ‖K y‖ := by
  let g (y : Vec3) := ‖y‖ ^ j * ‖K y‖
  change (∫ y, ‖y‖ ^ j * ‖scaledLiftKernel Λ K y‖) = (Λ⁻¹) ^ j * ∫ y, g y
  rw [← integral_scaled hΛ g, ← integral_const_mul]
  congr 1
  funext y
  simp only [scaledLiftKernel, norm_smul, Real.norm_of_nonneg hΛ.le,
    Real.norm_of_nonneg (pow_nonneg hΛ.le _), g, smul_eq_mul, mul_pow, inv_pow]
  field_simp

/-- The Fourier transform of the dilated kernel is the dilated transform: for `Λ > 0`,
`K̂_Λ(ξ) = K̂(ξ/Λ)`. With `K̂ = ψ` this is the symbol `ψ(k/Λ)` of the cutoff, and
`Euler.Torus.Fourier.CutoffBounds` uses it to identify the convolution with the cutoff. The proof is
the change of variables `y ↦ Λy` in the Fourier integral. -/
theorem fourier_scaledLiftKernel {Λ : ℝ} (hΛ : 0 < Λ) (K : Vec3 → ℂ) (ξ : Vec3) :
    (𝓕 (scaledLiftKernel Λ K)) ξ = (𝓕 K) (Λ⁻¹ • ξ) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  let g (y : Vec3) :=
    Complex.exp ((↑(-2 * Real.pi * ⟪y, Λ⁻¹ • ξ⟫) : ℂ) * Complex.I) • K y
  rw [← integral_scaled hΛ g]
  congr 1
  funext y
  have hinner : ⟪Λ • y, Λ⁻¹ • ξ⟫ = ⟪y, ξ⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul]
  dsimp only [g]
  rw [hinner, scaledLiftKernel, smul_comm]

/-- A real symbol that vanishes outside the closed ball of radius two has compact support when it is
read as a complex function. -/
theorem hasCompactSupport_complexSymbol {ψ : Vec3 → ℝ}
    (hψ : ∀ x, 2 < ‖x‖ → ψ x = 0) : HasCompactSupport (fun x => (ψ x : ℂ)) := by
  apply (isCompact_closedBall (0 : Vec3) 2).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change (ψ x : ℂ) ≠ 0 at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun h => hx (by rw [hψ x h, Complex.ofReal_zero]))

/-- The Schwartz kernel obtained by inverting a smooth compactly supported real symbol on the
Euclidean lift: for a smooth `ψ` that vanishes outside the ball of radius two,
`cutoffSchwartzKernel` is the inverse Fourier transform `K` of `ψ`, a Schwartz function on `ℝ³` with
`K̂ = ψ` (`fourier_cutoffSchwartzKernel`). It is the kernel `K` of the proof of Lemma B.1 of the
paper, and the constants of the cutoff estimates of the library are integrals of it. -/
def cutoffSchwartzKernel {ψ : Vec3 → ℝ} (hψ : ∀ x, 2 < ‖x‖ → ψ x = 0)
    (hs : ContDiff ℝ ∞ ψ) : 𝓢(Vec3, ℂ) :=
  𝓕⁻ ((hasCompactSupport_complexSymbol hψ).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs))

/-- The Fourier transform of the kernel of a symbol `ψ` is `ψ`, by Fourier inversion on Schwartz
functions. -/
theorem fourier_cutoffSchwartzKernel {ψ : Vec3 → ℝ} (hψ : ∀ x, 2 < ‖x‖ → ψ x = 0)
    (hs : ContDiff ℝ ∞ ψ) (ξ : Vec3) :
    (𝓕 (cutoffSchwartzKernel hψ hs : Vec3 → ℂ)) ξ = (ψ ξ : ℂ) := by
  rw [← SchwartzMap.fourier_coe, cutoffSchwartzKernel, FourierTransform.fourier_fourierInv_eq]
  rfl

/-- For `Λ > 0` the dilated kernel of a symbol `ψ` has integral `ψ(0)`. So it has integral one when
the symbol is one at the origin. -/
theorem integral_scaledCutoffSchwartzKernel {ψ : Vec3 → ℝ}
    (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ) {Λ : ℝ} (hΛ : 0 < Λ) :
    (∫ y, scaledLiftKernel Λ (cutoffSchwartzKernel hψ hs) y) = (ψ 0 : ℂ) := by
  have h := fourier_cutoffSchwartzKernel hψ hs 0
  rw [Real.fourier_eq'] at h
  exact (integral_scaled hΛ (cutoffSchwartzKernel hψ hs : Vec3 → ℂ)).trans
    (by simpa only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul] using h)

section FourierSynthesis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Convolution acts on trigonometric polynomials as a Fourier multiplier: for an integrable kernel
`K` and coefficients in a complex Banach space, the convolution of the lift of `Σ e^{2πi k·x} a k`
with `K` is the lift of `Σ e^{2πi k·x} K̂(k) a k`. `Euler.Torus.Fourier.CutoffBounds` uses it to
prove that the convolution with the dilated kernel is the cutoff. The proof exchanges the finite sum
with the integral and uses that each mode is an eigenfunction. -/
theorem liftConvolution_lift_finiteFourierSum {K : Vec3 → ℂ} (hK : Integrable K)
    (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → E) (x : Vec3) :
    liftConvolution K (fun z => finiteFourierSum s a (toUnitTorus z)) x =
      finiteFourierSum s (fun k => (𝓕 K) (latticeVector k) • a k) (toUnitTorus x) := by
  change (∫ y, K y • ∑ k ∈ s, fourierMode k (x - y) • a k) = _
  simp only [Finset.smul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => liftConvolution_fourierMode_smul K k (a k) x
  · intro k _
    refine integrable_liftConvolution hK ((contDiff_fourierMode k).continuous.smul continuous_const)
      (M := ‖a k‖) (fun y => ?_) x
    change ‖fourierMode k y • a k‖ ≤ ‖a k‖
    simp only [norm_smul, norm_fourierMode, one_mul, le_refl]

end FourierSynthesis

end

end TorusEuler
