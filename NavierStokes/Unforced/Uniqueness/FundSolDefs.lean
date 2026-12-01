/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.Basic

/-!
# The Newtonian potential on `ℝ³`: kernel, potential, second derivatives, mollifier

On `ℝ³` the Newtonian kernel is `-1/(4π |z|)`, and the potential of a function `g` is the
convolution of `g` with it. `Breakdown.FundSol.potential` is that convolution,
`Breakdown.FundSol.secondPartial` reads `∂ᵢ∂ⱼθ` off the second Fréchet derivative of `θ`, and
`Breakdown.FundSol.mollifier` is a radial bump at the scale `ρ`, normalized to integral one. The
other `FundSol` modules of this folder prove the properties of these objects, and 62 modules in all
use a declaration of this file.

## Motivation

A smooth solution of bounded energy has a pressure that is determined by the velocity
through the inverse of the Laplacian. This module defines that inverse and the objects
around it (question `unforced`), for the uniqueness step of the chain `space`.

## The idea

The kernel is `-1/(4π |z|)`, the fundamental solution of the Laplacian on `ℝ³` with the sign
for which the potential `g * kernel` satisfies `Δ (potential g) = g`. Its gradient and its
second derivatives are written out as explicit functions, so that they are defined at the
origin too. The second partial derivative of a function is read off its second Fréchet
derivative. The mollifier is a radial bump of integral one supported in the ball of radius
`ρ`; mollifying a field is convolution with it.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.FundSol.kernel`, `Breakdown.FundSol.kernelGrad`,
  `Breakdown.FundSol.kernelSecondDeriv`: `-1/(4π |z|)`, `z/(4π |z|³)` and
  `(δᵢⱼ |z|⁻³ - 3 zᵢ zⱼ |z|⁻⁵)/(4π)`.
* **definition** `Breakdown.FundSol.potential`: the convolution of `g` with the kernel.
* **definition** `Breakdown.FundSol.secondPartial`, `Breakdown.FundSol.scalarSumSecondPartials`:
  `∂ᵢ∂ⱼθ` and the sum `∑ᵢ ∂ᵢ∂ᵢθ`.
* **definition** `Breakdown.FundSol.bumpProfile`, `Breakdown.FundSol.mollifier`,
  `Breakdown.FundSol.mollify`: a radial bump supported in the unit ball, its rescaling to the
  radius `ρ` normalized to integral one, and the convolution of a field with it.
* **definition** `Breakdown.FundSol.bilinearStress`, `Breakdown.FundSol.quadraticStress`; **general
  lemma** `Breakdown.FundSol.contDiff_mollifier_aux`,
  `Breakdown.FundSol.continuous_secondPartial_of_smooth`,
  `Breakdown.FundSol.hasCompactSupport_mollifier`, `Breakdown.FundSol.secondPartial_eq`,
  `Breakdown.FundSol.abs_secondPartial_le` and 15 more, in the last section of the file: definitions
  and basic facts that several modules use. Each has its own docstring.

## Relations

The module imports only `NavierStokes.Unforced.Uniqueness.Basic`. The other `FundSol` modules
of this folder prove the properties of these objects. The potential is used in thirty-seven
modules, among them the pressure estimates of the folders `CertTorus`, `Frac` and `FracCert`.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. -/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FundSol

def kernel (z : Space) : ℝ := -(4 * π)⁻¹ * ‖z‖⁻¹

def kernelGrad (z : Space) : Space := ((4 * π)⁻¹ * ‖z‖⁻¹ ^ 3) • z

def kernelSecondDeriv (i j : Fin 3) (z : Space) : ℝ :=
  (4 * π)⁻¹ * ((if i = j then (1 : ℝ) else 0) * ‖z‖⁻¹ ^ 3 - 3 * z i * z j * ‖z‖⁻¹ ^ 5)

/-- The Newtonian potential of `g`: the convolution of `g` with the kernel `-1/(4π |z|)` on `ℝ³`. -/
def potential (g : Space → ℝ) : Space → ℝ :=
  convolution g kernel (ContinuousLinearMap.lsmul ℝ ℝ) volume

def secondPartial (θ : Space → ℝ) (i j : Fin 3) (x : Space) : ℝ :=
  iteratedFDeriv ℝ 2 θ x ![unitVector i, unitVector j]

def scalarSumSecondPartials (θ : Space → ℝ) (x : Space) : ℝ := ∑ i, secondPartial θ i i x

def bumpProfile (x : Space) : ℝ := smoothTransition (1 - 2 * ‖x‖ ^ 2)

def mollifier (ρ : ℝ) (x : Space) : ℝ := (ρ ^ 3 * ∫ y, bumpProfile y)⁻¹ * bumpProfile (ρ⁻¹ • x)

def mollify (ρ : ℝ) (ϕ : Space → Space) : Space → Space :=
  convolution (mollifier ρ) ϕ (ContinuousLinearMap.lsmul ℝ ℝ) volume

end Breakdown.FundSol

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FundSol

section

open MeasureTheory Set Real
open scoped ContDiff ENNReal

/-- For every `θ : ℝ³ → ℝ`, all indices `i`, `j` and every point `x`,
`|secondPartial θ i j x| ≤ ‖iteratedFDeriv ℝ 2 θ x‖`. The second derivative is evaluated at
two unit vectors. -/
theorem abs_secondPartial_le (θ : Space → ℝ) (i j : Fin 3) (x : Space) :
    |secondPartial θ i j x| ≤ ‖iteratedFDeriv ℝ 2 θ x‖ := by
  have h := (iteratedFDeriv ℝ 2 θ x).le_opNorm ![unitVector i, unitVector j]
  simpa [secondPartial, Fin.prod_univ_two, unitVector, PiLp.norm_single] using h

/-- If `g : ℝ³ → ℝ` is smooth, then `secondPartial g i j` is smooth for all indices `i` and `j`.
It is the second derivative of `g`, which is smooth, evaluated at two fixed vectors. -/
theorem contDiff_secondPartial {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (i j : Fin 3) :
    ContDiff ℝ ∞ (secondPartial g i j) := by
  have h : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 g) := hg.iteratedFDeriv_right (le_of_eq rfl)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space) ℝ
    ![unitVector i, unitVector j]).contDiff.comp h

end

open MeasureTheory Set Real in
open scoped ContDiff ENNReal Convolution in
/-- The function `kernel z = -(4 * π)⁻¹ * ‖z‖⁻¹` on `ℝ³` is measurable. -/
theorem measurable_kernel : Measurable kernel := by
  unfold kernel; fun_prop

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal Topology

/-- If `x` in `ℝ³` satisfies `1 / 2 ≤ ‖x‖ ^ 2`, then `bumpProfile x = 0`. -/
theorem bumpProfile_eq_zero {x : Space} (hx : 1 / 2 ≤ ‖x‖ ^ 2) : bumpProfile x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The function `bumpProfile x = smoothTransition (1 - 2 * ‖x‖ ^ 2)` on `ℝ³` is smooth. It is
the smooth transition function composed with a smooth function of `x`. -/
theorem contDiff_bumpProfile : ContDiff ℝ ∞ bumpProfile := by
  unfold bumpProfile
  exact smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

/-- If `θ : ℝ³ → ℝ` is smooth, then `secondPartial θ i j` is continuous for all indices `i` and
`j`. -/
theorem continuous_secondPartial_of_smooth {θ : Space → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (i j : Fin 3) : Continuous (secondPartial θ i j) := by
  unfold secondPartial
  exact (hθ.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).eval_const _

/-- If `‖iteratedFDeriv ℝ 2 θ x‖ ≤ C * (1 + ‖x‖)⁻¹ ^ (2 + 1)` for every `x`, then
`|secondPartial θ i j x| ≤ |C| * (1 + ‖x‖)⁻¹` for all indices `i`, `j` and every `x`. A
second partial derivative is at most the norm of the second derivative, and
`(1 + ‖x‖)⁻¹ ≤ 1`. -/
theorem abs_secondPartial_le_decay {θ : Space → ℝ} {C : ℝ}
    (hC : ∀ x, ‖iteratedFDeriv ℝ 2 θ x‖ ≤ C * (1 + ‖x‖)⁻¹ ^ (2 + 1)) (i j : Fin 3) (x : Space) :
    |secondPartial θ i j x| ≤ |C| * (1 + ‖x‖)⁻¹ := by
  have h1 : |secondPartial θ i j x| ≤ ‖iteratedFDeriv ℝ 2 θ x‖ := by
    unfold secondPartial
    rw [← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp [unitVector, Fin.prod_univ_two]
  have h0 : 0 ≤ (1 + ‖x‖)⁻¹ := by positivity
  have h01 : (1 + ‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])
  have h3 : (1 + ‖x‖)⁻¹ ^ (2 + 1) ≤ (1 + ‖x‖)⁻¹ := pow_le_of_le_one h0 h01 (by norm_num)
  calc |secondPartial θ i j x| ≤ C * (1 + ‖x‖)⁻¹ ^ (2 + 1) := h1.trans (hC x)
    _ ≤ |C| * (1 + ‖x‖)⁻¹ ^ (2 + 1) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (1 + ‖x‖)⁻¹ := mul_le_mul_of_nonneg_left h3 (abs_nonneg C)

end

open MeasureTheory Set Real Filter Topology in
open scoped ContDiff in
/-- For `0 < t` and every `x` in `ℝ³`, `kernelGrad (t • x) = (t ^ 2)⁻¹ • kernelGrad x`. By
`‖t • x‖ = t * ‖x‖` and `t⁻¹ ^ 3 * t = (t ^ 2)⁻¹`. -/
theorem kernelGrad_smul {t : ℝ} (ht : 0 < t) (x : Space) :
    kernelGrad (t • x) = (t ^ 2)⁻¹ • kernelGrad x := by
  unfold kernelGrad
  rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul, smul_smul]
  congr 1
  rw [mul_inv t ‖x‖, mul_pow]
  have ht3 : t⁻¹ ^ 3 * t = (t ^ 2)⁻¹ := by
    have := ht.ne'
    field_simp
  linear_combination ((4 * π)⁻¹ * ‖x‖⁻¹ ^ 3) * ht3

section

open MeasureTheory Set Real Metric Filter Topology
open scoped ContDiff ENNReal

/-- If `x` in `ℝ³` satisfies `1 < ‖x‖`, then `bumpProfile x = 0`. -/
theorem bump_eq_zero_aux {x : Space} (hx : 1 < ‖x‖) : bumpProfile x = 0 := by
  unfold bumpProfile
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith

/-- For a smooth `h : ℝ³ → ℝ`, indices `a`, `b` and a point `y`, `secondPartial h a b y` is the
derivative at `y`, in the direction `unitVector a`, of the function
`z ↦ fderiv ℝ h z (unitVector b)`. -/
theorem secondPartial_eq {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) (a b : Fin 3) (y : Space) :
    secondPartial h a b y =
      fderiv ℝ (fun y => fderiv ℝ h y (unitVector b)) y (unitVector a) := by
  have hd : Differentiable ℝ (fderiv ℝ h) :=
    (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hh).2).1
  unfold secondPartial
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply (hd y) (differentiableAt_const _)]
  simp

end

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal Topology

/-- For `0 < ρ`, if `x` in `ℝ³` satisfies `ρ ^ 2 / 2 ≤ ‖x‖ ^ 2`, then `mollifier ρ x = 0`. In
this case `1 / 2 ≤ ‖ρ⁻¹ • x‖ ^ 2`, where `bumpProfile` vanishes. -/
theorem mollifier_eq_zero_of_sq {ρ : ℝ} (hρ : 0 < ρ) {x : Space} (hx : ρ ^ 2 / 2 ≤ ‖x‖ ^ 2) :
    mollifier ρ x = 0 := by
  unfold mollifier
  rw [bumpProfile_eq_zero, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, mul_pow, inv_pow,
    le_inv_mul_iff₀ (by positivity)]
  linarith

/-- The function `bumpProfile` on `ℝ³` has compact support. It vanishes outside the closed unit
ball. -/
theorem hasCompactSupport_bumpProfile : HasCompactSupport bumpProfile := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space) 1)
  intro x hx
  apply bumpProfile_eq_zero
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  nlinarith

/-- For every real `ρ` the function `mollifier ρ` on `ℝ³` is smooth. It is a constant times
`bumpProfile` composed with the linear map `x ↦ ρ⁻¹ • x`. -/
theorem contDiff_mollifier_aux (ρ : ℝ) : ContDiff ℝ ∞ (mollifier ρ) := by
  unfold mollifier
  exact contDiff_const.mul (contDiff_bumpProfile.comp (contDiff_const_smul ρ⁻¹))

end

open MeasureTheory Set Real Metric Filter Topology in
open scoped ContDiff ENNReal in
/-- For `0 < ρ` the function `mollifier ρ` on `ℝ³` has compact support. It vanishes outside the
closed ball of radius `ρ` about zero. -/
theorem hasCompactSupport_mollifier {ρ : ℝ} (hρ : 0 < ρ) :
    HasCompactSupport (mollifier ρ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space) ρ) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    simp only [mollifier]
    rw [bump_eq_zero_aux, mul_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_eq_div, one_lt_div hρ]
    exact hx

end Breakdown.FundSol

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FundSol

open MeasureTheory Set Real in
open scoped ContDiff ENNReal in
/-- The product of two fields contracted with the second derivatives of `θ` at `x`:
`bilinearStress a b θ x = ∑ i, ∑ j, a x i * b x j * secondPartial θ i j x`. -/
def bilinearStress (a b : Space → Space) (θ : Space → ℝ) (x : Space) : ℝ :=
  ∑ i, ∑ j, a x i * b x j * secondPartial θ i j x

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal Topology in
/-- The product of `v t` with itself contracted with the second derivatives of `θ` at `x`:
`quadraticStress v θ t x = ∑ i, ∑ j, v t x i * v t x j * secondPartial θ i j x`. -/
def quadraticStress (v : ℝ → Space → Space) (θ : Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  ∑ i, ∑ j, v t x i * v t x j * secondPartial θ i j x

end Breakdown.FundSol

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FundSol

section

open MeasureTheory Set Real
open scoped ContDiff ENNReal

/-- For continuous square integrable fields `a`, `b` and a weight `θ` whose second partial derivatives
are continuous and bounded by `K`, the function `bilinearStress a b θ` is integrable. -/
theorem integrable_bilinearStress {a b : Space → Space} {θ : Space → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (ha2 : Integrable (fun x => ‖a x‖ ^ 2)) (hb2 : Integrable (fun x => ‖b x‖ ^ 2))
    (hm : ∀ i j, Continuous (secondPartial θ i j)) {K : ℝ}
    (hK : ∀ i j x, |secondPartial θ i j x| ≤ K) :
    Integrable (bilinearStress a b θ) := by
  have hcont : Continuous (bilinearStress a b θ) := by
    unfold bilinearStress
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp ha).mul
      ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp hb)).mul (hm i j)
  have hs : Integrable (fun x => ‖a x‖ ^ 2 + ‖b x‖ ^ 2) := ha2.add hb2
  refine (hs.const_mul (9 * K)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  show ‖bilinearStress a b θ x‖ ≤ 9 * K * (‖a x‖ ^ 2 + ‖b x‖ ^ 2)
  rw [Real.norm_eq_abs]
  unfold bilinearStress
  have hai : ∀ i, |a x i| ≤ ‖a x‖ := fun i => by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (a x) i
  have hbj : ∀ j, |b x j| ≤ ‖b x‖ := fun j => by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (b x) j
  have hab : ‖a x‖ * ‖b x‖ ≤ ‖a x‖ ^ 2 + ‖b x‖ ^ 2 := by
    nlinarith [norm_nonneg (a x), norm_nonneg (b x)]
  have ht : ∀ i j, |a x i * b x j * secondPartial θ i j x| ≤
      K * (‖a x‖ ^ 2 + ‖b x‖ ^ 2) := fun i j => by
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK i j x)
    rw [abs_mul, abs_mul]
    calc |a x i| * |b x j| * |secondPartial θ i j x| ≤ ‖a x‖ * ‖b x‖ * K := by
          gcongr
          · exact hai i
          · exact hbj j
          · exact hK i j x
      _ ≤ (‖a x‖ ^ 2 + ‖b x‖ ^ 2) * K := mul_le_mul_of_nonneg_right hab hK0
      _ = K * (‖a x‖ ^ 2 + ‖b x‖ ^ 2) := by ring
  calc |∑ i, ∑ j, a x i * b x j * secondPartial θ i j x|
      ≤ ∑ i, ∑ j, |a x i * b x j * secondPartial θ i j x| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, K * (‖a x‖ ^ 2 + ‖b x‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ht i j
    _ = 9 * K * (‖a x‖ ^ 2 + ‖b x‖ ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- At every point, `bilinearStress a a θ - bilinearStress b b θ` is
`bilinearStress (a - b) (a - b) θ + bilinearStress b (a - b) θ + bilinearStress (a - b) b θ`. -/
theorem bilinearStress_self_sub (a b : Space → Space) (θ : Space → ℝ) (x : Space) :
    bilinearStress a a θ x - bilinearStress b b θ x =
      bilinearStress (a - b) (a - b) θ x + bilinearStress b (a - b) θ x +
        bilinearStress (a - b) b θ x := by
  unfold bilinearStress
  simp only [Pi.sub_apply, PiLp.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end

end Breakdown.FundSol

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FundSol

open MeasureTheory Set Real in
open scoped ContDiff ENNReal in
/-- For a smooth `f : ℝ³ → ℝ`, the second partial derivative `secondPartial f i j` is the derivative
in the direction `unitVector i` of the derivative in the direction `unitVector j`. -/
theorem secondPartial_eq_dirDeriv {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3)
    (x : Space) :
    secondPartial f i j x = dirDeriv (unitVector i) (dirDeriv (unitVector j) f) x := by
  rw [dirDeriv_dirDeriv hf, secondPartial, iteratedFDeriv_two_apply]
  simp

section

open MeasureTheory Set Real
open scoped ContDiff ENNReal

/-- For a smooth field `w` on `ℝ³` with divergence zero, the divergence of the advection term is
`∑ i, ∑ j, secondPartial (fun y => w y i * w y j) i j x`. -/
theorem sum_dirDeriv_advectionAt {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hdiv : ∀ y, divergenceAt w y = 0) (x : Space) :
    ∑ i, dirDeriv (unitVector i) (fun y => advectionAt w y i) x =
      ∑ i, ∑ j, secondPartial (fun y => w y i * w y j) i j x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [advectionAt_component_of_divergence_free hw hdiv,
    dirDeriv_sum (fun j => contDiff_dirDeriv ((coord_smooth hw i).mul (coord_smooth hw j)) _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [secondPartial_eq_dirDeriv ((coord_smooth hw i).mul (coord_smooth hw j))]

/-- For a smooth `p : ℝ³ → ℝ`, the sum of the second partial derivatives of `p` is the sum over `i` of
the derivative in the direction `unitVector i` of the coordinate `i` of the gradient of `p`. -/
theorem scalarSumSecondPartials_eq_sum_dirDeriv {p : Space → ℝ} (hp : ContDiff ℝ ∞ p) (x : Space) :
    scalarSumSecondPartials p x = ∑ i, dirDeriv (unitVector i) (fun y => gradientAt p y i) x := by
  have hg : ∀ i, (fun y => gradientAt p y i) = dirDeriv (unitVector i) p := by
    intro i
    funext y
    simp [gradientAt, dirDeriv, unitVector, Pi.single_apply]
  simp only [scalarSumSecondPartials, hg, secondPartial_eq_dirDeriv hp]

end

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- For a smooth `P : ℝ³ → ℝ`, the sum of the second partial derivatives of `P` is the divergence of
its gradient: `scalarSumSecondPartials P y = divergenceAt (gradientAt P) y`. -/
theorem scalarSumSecondPartials_eq_divergenceAt_gradientAt {P : Space → ℝ} (hP : ContDiff ℝ ∞ P) (y : Space) :
    scalarSumSecondPartials P y = divergenceAt (Breakdown.gradientAt P) y := by
  have hg : Breakdown.gradientAt P = fun x => ∑ k : Fin 3, Breakdown.dirDeriv (Breakdown.unitVector k) P x • Breakdown.unitVector k := rfl
  have hd : ∀ k : Fin 3, DifferentiableAt ℝ (Breakdown.dirDeriv (Breakdown.unitVector k) P) y :=
    fun k => (contDiff_dirDeriv hP _).differentiable (by simp) y
  have hfd : fderiv ℝ (Breakdown.gradientAt P) y =
      ∑ k : Fin 3, (fderiv ℝ (Breakdown.dirDeriv (Breakdown.unitVector k) P) y).smulRight (Breakdown.unitVector k) := by
    rw [hg, fderiv_fun_sum (fun k _ => (hd k).smul_const _)]
    exact Finset.sum_congr rfl fun k _ => fderiv_smul_const (hd k) _
  unfold divergenceAt scalarSumSecondPartials
  rw [hfd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [secondPartial_eq_dirDeriv hP]
  simp [Breakdown.unitVector, Breakdown.dirDeriv, Pi.single_apply]

end Breakdown.FundSol
