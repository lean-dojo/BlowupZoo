/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.MassMatrix
public import PDE.Analysis.SpecialFunctions.SphericalBessel.Enclosure
import PDE.Analysis.SpecialFunctions.SphericalBessel.Lommel

/-!
# The norms of the meridional basis functions

On the unit ball the meridional profiles are `y(s) = l A s^(l-1) + B j_l(α s) / s` and
`x(s) = A s^(l-1) + B (α j_l'(α s) + j_l(α s) / s) / (l (l + 1))`. With `f(s) = s j_l(α s)` and
the Riccati-Bessel equation `f'' = (l (l + 1) / s² - α²) f`, the radial integrand of the norm is a
derivative plus two explicit terms:

`s² (y² + l (l + 1) x²) = G' + l (2l + 1) A² s^(2l) + B² α² s² j_l(α s)² / (l (l + 1))`,
`G = 2AB s^l f + B² f f' / (l (l + 1))`.

The terms `2lAB s^l j_l` and `B² j_l²` cancel between the radial and polar components, and
Lommel's integral gives the last term. At a nonzero root the squared norm on `B(0, R)` is
therefore `4π R³ / (2l + 1)` times
`l A² + 2AB j + c j (j + α j') + c ((α² - l (l + 1)) j² + α² j'² + α j j') / 2`,
with `j = j_l(α)`, `j' = j_l'(α)` and `c = B² / (l (l + 1))`
(`integral_ball_norm_sq_meridional_eq`).

## References

* *NIST Digital Library of Mathematical Functions*, Release 1.2.8,
  [dlmf.nist.gov](https://dlmf.nist.gov/). Equations (10.22.5), (10.47.3) and (10.51.2).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Set Metric Real
open PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball CAS.Continuum
open scoped RealInnerProductSpace ContDiff

/-- The closed form of the squared norm of the meridional basis function. -/
def meridionalNormClosedForm (R : ℝ) (l : ℕ) (α : ℝ) : ℝ :=
  let A := besselBasisCoefficientA l α
  let B := besselBasisCoefficientB l α
  let j := sphericalBesselJ l α
  let d := deriv (sphericalBesselJ l) α
  let c := B ^ 2 / (l * (l + 1))
  4 * π * R ^ 3 / (2 * l + 1) * (l * A ^ 2 + 2 * A * B * j + c * j * (j + α * d) +
    c * ((α ^ 2 - l * (l + 1)) * j ^ 2 + α ^ 2 * d ^ 2 + α * j * d) / 2)

/-! ### The Riccati-Bessel function and the primitive -/

/-- The Riccati-Bessel function `f(s) = s j_l(α s)`. -/
def riccatiBessel (l : ℕ) (α s : ℝ) : ℝ := s * sphericalBesselJ l (α * s)

/-- The derivative `f'(s) = j_l(α s) + α s j_l'(α s)`. -/
def riccatiBesselDeriv (l : ℕ) (α s : ℝ) : ℝ :=
  sphericalBesselJ l (α * s) + α * s * deriv (sphericalBesselJ l) (α * s)

/-- The second derivative `f''(s) = 2α j_l'(α s) + α² s j_l''(α s)`. -/
def riccatiBesselDeriv2 (l : ℕ) (α s : ℝ) : ℝ :=
  2 * α * deriv (sphericalBesselJ l) (α * s) +
    α ^ 2 * s * deriv (deriv (sphericalBesselJ l)) (α * s)

/-- The Riccati–Bessel radial factor has the specified first derivative at every real argument. -/
theorem hasDerivAt_riccatiBessel (l : ℕ) (α s : ℝ) :
    HasDerivAt (riccatiBessel l α) (riccatiBesselDeriv l α s) s := by
  have hj : HasDerivAt (fun t ↦ sphericalBesselJ l (α * t))
      (deriv (sphericalBesselJ l) (α * s) * α) s :=
    ((differentiable_sphericalBesselJ l (α * s)).hasDerivAt).comp s
      ((hasDerivAt_id s).const_mul α |>.congr_deriv (by simp))
  have h := (hasDerivAt_id s).mul hj
  refine h.congr_deriv ?_
  simp only [riccatiBesselDeriv, id]
  ring

/-- The first Riccati–Bessel derivative has the specified second derivative at every real
argument. -/
theorem hasDerivAt_riccatiBesselDeriv (l : ℕ) (α s : ℝ) :
    HasDerivAt (riccatiBesselDeriv l α) (riccatiBesselDeriv2 l α s) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α s :=
    (hasDerivAt_id s).const_mul α |>.congr_deriv (by simp)
  have hj : HasDerivAt (fun t ↦ sphericalBesselJ l (α * t))
      (deriv (sphericalBesselJ l) (α * s) * α) s :=
    ((differentiable_sphericalBesselJ l (α * s)).hasDerivAt).comp s hlin
  have hd : HasDerivAt (fun t ↦ deriv (sphericalBesselJ l) (α * t))
      (deriv (deriv (sphericalBesselJ l)) (α * s) * α) s :=
    (hasDerivAt_deriv_sphericalBesselJ l (α * s)).comp s hlin
  have h := hj.add (((hasDerivAt_id s).const_mul α).mul hd)
  refine h.congr_deriv ?_
  simp only [riccatiBesselDeriv2, id]
  ring

/-- The primitive `G(s) = 2AB s^l f + B² f f' / (l (l + 1))`. -/
def meridionalNormPrimitive (l : ℕ) (α A B s : ℝ) : ℝ :=
  2 * A * B * s ^ l * riccatiBessel l α s +
    B ^ 2 / (l * (l + 1)) * (riccatiBessel l α s * riccatiBesselDeriv l α s)

/-- The derivative of the primitive. -/
def meridionalNormPrimitiveDeriv (l : ℕ) (α A B s : ℝ) : ℝ :=
  2 * A * B * (l * s ^ (l - 1) * riccatiBessel l α s + s ^ l * riccatiBesselDeriv l α s) +
    B ^ 2 / (l * (l + 1)) * (riccatiBesselDeriv l α s ^ 2 +
      riccatiBessel l α s * riccatiBesselDeriv2 l α s)

/-- The meridional norm primitive differentiates to its specified radial integrand. -/
theorem hasDerivAt_meridionalNormPrimitive (l : ℕ) (α A B s : ℝ) :
    HasDerivAt (meridionalNormPrimitive l α A B) (meridionalNormPrimitiveDeriv l α A B s) s := by
  have hf := hasDerivAt_riccatiBessel l α s
  have hf' := hasDerivAt_riccatiBesselDeriv l α s
  have hp := hasDerivAt_pow l s
  have h := ((hp.const_mul (2 * A * B)).mul hf).add
    ((hf.mul hf').const_mul (B ^ 2 / (l * (l + 1))))
  refine h.congr_deriv ?_
  simp only [meridionalNormPrimitiveDeriv]
  ring

/-- The radial integrand of the meridional norm on the unit ball, for `s ≠ 0`, as the derivative
of the primitive plus two explicit terms. -/
theorem meridionalNorm_integrand_eq {l : ℕ} (hl : 1 ≤ l) (α A B : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s ^ 2 * ((l * A * s ^ (l - 1) + B * (sphericalBesselJ l (α * s) / s)) ^ 2 +
      l * (l + 1) * (A * s ^ (l - 1) + B / (l * (l + 1)) *
        (α * deriv (sphericalBesselJ l) (α * s) + sphericalBesselJ l (α * s) / s)) ^ 2) =
      meridionalNormPrimitiveDeriv l α A B s + l * (2 * l + 1) * A ^ 2 * s ^ (2 * l) +
        B ^ 2 / (l * (l + 1)) * α ^ 2 * (s ^ 2 * sphericalBesselJ l (α * s) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hll : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1) ≠ 0 := by positivity
  set β := B / (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1)) with hβ
  have hB : B = β * (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1)) := by
    rw [hβ, div_mul_cancel₀ _ hll]
  set q := sphericalBesselJ (m + 1) (α * s) / s with hq
  have hj : sphericalBesselJ (m + 1) (α * s) = q * s := by rw [hq, div_mul_cancel₀ _ hs]
  have hode := sphericalBesselJ_ode (m + 1) (α * s)
  simp only [meridionalNormPrimitiveDeriv, riccatiBessel, riccatiBesselDeriv,
    riccatiBesselDeriv2, Nat.add_sub_cancel] at hode ⊢
  rw [hj] at hode ⊢
  rw [hB]
  have hc : (β * (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1))) ^ 2 /
      (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1)) =
        β ^ 2 * (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1)) := by
    field_simp
  rw [hc]
  push_cast at hode ⊢
  linear_combination (-(β ^ 2 * (((m : ℝ) + 1) * ((m : ℝ) + 1 + 1)) * q * s)) * hode

/-- The radial integral of the meridional norm on the unit ball. -/
theorem integral_meridionalNorm_unit {l : ℕ} (hl : 1 ≤ l) (α A B : ℝ) :
    ∫ s in (0 : ℝ)..1, s ^ 2 * ((l * A * s ^ (l - 1) + B * (sphericalBesselJ l (α * s) / s)) ^ 2 +
      l * (l + 1) * (A * s ^ (l - 1) + B / (l * (l + 1)) *
        (α * deriv (sphericalBesselJ l) (α * s) + sphericalBesselJ l (α * s) / s)) ^ 2) =
      2 * A * B * sphericalBesselJ l α + B ^ 2 / (l * (l + 1)) * (sphericalBesselJ l α *
        (sphericalBesselJ l α + α * deriv (sphericalBesselJ l) α)) + l * A ^ 2 +
      B ^ 2 / (l * (l + 1)) * ((α ^ 2 - l * (l + 1)) * sphericalBesselJ l α ^ 2 +
        α ^ 2 * deriv (sphericalBesselJ l) α ^ 2 +
          α * sphericalBesselJ l α * deriv (sphericalBesselJ l) α) / 2 := by
  rw [PDE.CoordinateSystems.Spherical.intervalIntegral_congr_Ioo (by norm_num)
    fun s hs ↦ meridionalNorm_integrand_eq hl α A B hs.1.ne']
  have hd1 : Continuous (deriv (sphericalBesselJ l)) :=
    (contDiff_sphericalBesselJ l (n := ∞)).continuous_deriv (by simp)
  have hd2 : Continuous (deriv (deriv (sphericalBesselJ l))) := by
    have h := (contDiff_sphericalBesselJ l (n := ∞)).iterate_deriv 2
    simpa using h.continuous
  have hj := continuous_sphericalBesselJ l
  have hG' : Continuous (meridionalNormPrimitiveDeriv l α A B) := by
    unfold meridionalNormPrimitiveDeriv riccatiBessel riccatiBesselDeriv riccatiBesselDeriv2
    fun_prop
  have hint1 : IntervalIntegrable (meridionalNormPrimitiveDeriv l α A B) MeasureTheory.volume 0 1 :=
    hG'.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ (l : ℝ) * (2 * l + 1) * A ^ 2 * s ^ (2 * l))
      MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun s : ℝ ↦ B ^ 2 / (l * (l + 1)) * α ^ 2 *
      (s ^ 2 * sphericalBesselJ l (α * s) ^ 2)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_meridionalNormPrimitive l α A B s) hint1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
  have hL := integral_sq_mul_sphericalBesselJ_sq l α 1
  simp only [mul_one, one_pow] at hL
  rw [mul_assoc (B ^ 2 / _), hL]
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  simp only [meridionalNormPrimitive, riccatiBessel, riccatiBesselDeriv, mul_one, one_pow,
    zero_mul, mul_zero, zero_pow (show l ≠ 0 by omega), sub_zero, add_zero]
  push_cast
  field_simp
  ring

/-- The radial profile at `r = R s` in the unit-ball form `l A s^(l-1) + B j_l(α s) / s`. -/
theorem basisRadialProfile_mul {R : ℝ} (hR : R ≠ 0) {l : ℕ} (hl : 1 ≤ l) (α : ℝ) {s : ℝ}
    (hs : s ≠ 0) :
    basisRadialProfile R l α (R * s) = l * besselBasisCoefficientA l α * s ^ (l - 1) +
      besselBasisCoefficientB l α * (sphericalBesselJ l (α * s) / s) := by
  have hRs : R * s / R = s := by field_simp
  rw [basisRadialProfile, hRs, sphericalBesselJ_mul_div hl α hs]
  ring

/-- The polar profile at `r = R s` in the unit-ball form
`A s^(l-1) + B (α j_l'(α s) + j_l(α s) / s) / (l (l + 1))`. -/
theorem basisPolarProfile_mul {R : ℝ} (hR : R ≠ 0) {l : ℕ} (hl : 1 ≤ l) {α : ℝ} (hα : α ≠ 0)
    {s : ℝ} (hs : s ≠ 0) :
    basisPolarProfile R l α (R * s) = besselBasisCoefficientA l α * s ^ (l - 1) +
      besselBasisCoefficientB l α / (l * (l + 1)) *
        (α * deriv (sphericalBesselJ l) (α * s) + sphericalBesselJ l (α * s) / s) := by
  have hRs : R * s / R = s := by field_simp
  have hu : α * s ≠ 0 := mul_ne_zero hα hs
  have hj := sphericalBesselJ_mul_div hl α hs
  have hd := deriv_sphericalBesselJ_eq hu l
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  have h2l : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
  rw [basisPolarProfile, hRs, hd]
  have key : α * ((l / (α * s)) * sphericalBesselJ l (α * s) - sphericalBesselJ (l + 1) (α * s)) +
      sphericalBesselJ l (α * s) / s = α * (((l : ℝ) + 1) * sphericalBesselJ (l - 1) (α * s) -
        l * sphericalBesselJ (l + 1) (α * s)) / (2 * l + 1) := by
    have e1 : (l / (α * s)) * sphericalBesselJ l (α * s) =
        l / α * (sphericalBesselJ l (α * s) / s) := by
      field_simp
    rw [e1, hj]
    field_simp
    ring
  rw [key]
  field_simp

/-- At a nonzero root of degree `l ≥ 1` the squared norm of the meridional basis function on
`B(0, R)` is `meridionalNormClosedForm R l α`. -/
theorem integral_ball_norm_sq_meridional_eq {R : ℝ} (hR : 0 < R) {l : ℕ} (hl : 1 ≤ l) {α : ℝ}
    (hα0 : α ≠ 0) (hroot : boundaryFunction .meridional l α = 0) :
    ∫ x in ball (0 : ℝ^3) R,
        ⟪besselBasis R .meridional l α x, besselBasis R .meridional l α x⟫ =
      meridionalNormClosedForm R l α := by
  have hp : BasisParameters .meridional l α := ⟨hl, fun h ↦ (hα0 h).elim, fun _ ↦ hroot⟩
  rw [integral_ball_inner_besselBasis hR hp hp]
  have hsub : ∫ r in (0 : ℝ)..R, massRadialFunction R .meridional l α .meridional l α r =
      R * ∫ s in (0 : ℝ)..1, massRadialFunction R .meridional l α .meridional l α (R * s) := by
    rw [intervalIntegral.integral_comp_mul_left _ hR.ne', smul_eq_mul, mul_zero, mul_one,
      ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  rw [hsub]
  set A := besselBasisCoefficientA l α
  set B := besselBasisCoefficientB l α
  have hpt : ∀ s ∈ Ioo (0 : ℝ) 1,
      massRadialFunction R .meridional l α .meridional l α (R * s) =
        R ^ 2 * (2 / (2 * l + 1)) * (s ^ 2 *
          ((l * A * s ^ (l - 1) + B * (sphericalBesselJ l (α * s) / s)) ^ 2 +
            l * (l + 1) * (A * s ^ (l - 1) + B / (l * (l + 1)) *
              (α * deriv (sphericalBesselJ l) (α * s) + sphericalBesselJ l (α * s) / s)) ^ 2)) := by
    intro s hs
    rw [massRadialFunction_self]
    simp only [basisFrameRadial, hα0, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [basisRadialProfile_mul hR.ne' hl α hs.1.ne', basisPolarProfile_mul hR.ne' hl hα0 hs.1.ne']
    have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    field_simp
    ring
  rw [PDE.CoordinateSystems.Spherical.intervalIntegral_congr_Ioo (by norm_num) hpt,
    intervalIntegral.integral_const_mul, integral_meridionalNorm_unit hl α A B]
  simp only [meridionalNormClosedForm]
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  field_simp
  ring

/-! ### Rational enclosures -/

/-- The closed form on `B(0, 32)` as a function of `α`, `ι = 1 / α`, `j = j_l(α)` and
`p = j_{l+1}(α)`, without the factor `√(2/π)` of the coefficients. -/
def meridionalNormExpr (l : ℕ) (α ι j p : ℝ) : ℝ :=
  let L : ℝ := l
  let a : ℝ := -(α ^ 2 - (L + 2) * (L - 1)) * j * ι
  let b : ℝ := (α ^ 2 - L * (L - 1) * (L + 2)) * ι
  let d : ℝ := L * ι * j - p
  let c : ℝ := b ^ 2 / (L * (L + 1))
  (262144 : ℝ) / (2 * L + 1) * (L * a ^ 2 + 2 * a * b * j + c * j * (j + α * d) +
    c * ((α ^ 2 - L * (L + 1)) * j ^ 2 + α ^ 2 * d ^ 2 + α * j * d) / 2)

/-- The closed form on `B(0, 32)` is `meridionalNormExpr` at `α`, `1 / α`, `j_l(α)` and
`j_{l+1}(α)`. -/
theorem meridionalNormClosedForm_eq_expr {l : ℕ} {α : ℝ} (hα : α ≠ 0) :
    meridionalNormClosedForm 32 l α = meridionalNormExpr l α (1 / α) (sphericalBesselJ l α)
      (sphericalBesselJ (l + 1) α) := by
  have hd := deriv_sphericalBesselJ_eq hα l
  set t := √(2 / π) with htdef
  have ht : t ^ 2 = 2 / π := Real.sq_sqrt (by positivity)
  have hA : besselBasisCoefficientA l α =
      t * (-(α ^ 2 - ((l : ℝ) + 2) * ((l : ℝ) - 1)) * sphericalBesselJ l α * (1 / α)) := by
    simp only [besselBasisCoefficientA, ← htdef]
    ring
  have hB : besselBasisCoefficientB l α =
      t * ((α ^ 2 - (l : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) + 2)) * (1 / α)) := by
    simp only [besselBasisCoefficientB, ← htdef]
    ring
  simp only [meridionalNormClosedForm, meridionalNormExpr, hA, hB, hd]
  ring_nf
  simp only [ht]
  have hpi := pi_pos.ne'
  field_simp
  ring

/-- The interval version of `meridionalNormExpr`. -/
def meridionalNormIntervalExpr (l : ℕ) (Iα Iι Ij Ip : RationalInterval) : RationalInterval :=
  let k := RationalInterval.const
  let L : ℚ := l
  let Iα2 := Iα.mul Iα
  let Ia := (((Iα2.sub (k ((L + 2) * (L - 1)))).neg).mul Ij).mul Iι
  let Ib := (Iα2.sub (k (L * (L - 1) * (L + 2)))).mul Iι
  let Id := ((k L).mul (Iι.mul Ij)).sub Ip
  let Ic := (Ib.mul Ib).mul (k (1 / (L * (L + 1))))
  (k (262144 / (2 * L + 1))).mul ((((((k L).mul (Ia.mul Ia)).add
    (((k 2).mul (Ia.mul Ib)).mul Ij)).add ((Ic.mul Ij).mul (Ij.add (Iα.mul Id)))).add
      ((Ic.mul ((((Iα2.sub (k (l * (l + 1)))).mul (Ij.mul Ij)).add (Iα2.mul (Id.mul Id))).add
        ((Iα.mul Ij).mul Id))).mul (k (1 / 2)))))

/-- Interval enclosures of the root and three radial quantities enclose the meridional norm
expression. -/
theorem meridionalNormIntervalExpr_sound (l : ℕ) {Iα Iι Ij Ip : RationalInterval}
    {α ι j p : ℝ} (hα : Iα.MemReal α) (hι : Iι.MemReal ι) (hj : Ij.MemReal j)
    (hp : Ip.MemReal p) :
    (meridionalNormIntervalExpr l Iα Iι Ij Ip).MemReal (meridionalNormExpr l α ι j p) := by
  open RationalInterval in
  have hk (q : ℚ) := memReal_const q
  have hα2 := mul_sound hα hα
  have ha := mul_sound (mul_sound (neg_sound (sub_sound hα2 (hk ((l + 2) * (l - 1))))) hj) hι
  have hb := mul_sound (sub_sound hα2 (hk (l * (l - 1) * (l + 2)))) hι
  have hd := sub_sound (mul_sound (hk l) (mul_sound hι hj)) hp
  have hc := mul_sound (mul_sound hb hb) (hk (1 / (l * (l + 1))))
  have h := mul_sound (hk (262144 / (2 * l + 1))) (add_sound (add_sound (add_sound
    (mul_sound (hk l) (mul_sound ha ha)) (mul_sound (mul_sound (hk 2) (mul_sound ha hb)) hj))
      (mul_sound (mul_sound hc hj) (add_sound hj (mul_sound hα hd))))
    (mul_sound (mul_sound hc (add_sound (add_sound (mul_sound (sub_sound hα2
      (hk (l * (l + 1)))) (mul_sound hj hj)) (mul_sound hα2 (mul_sound hd hd)))
        (mul_sound (mul_sound hα hj) hd))) (hk (1 / 2))))
  convert h using 1
  · rfl
  · unfold meridionalNormExpr
    push_cast
    ring

/-- A rational enclosure of the squared norm of the meridional basis function on `B(0, 32)` for
every `α ∈ [αlo, αhi]`, `αlo > 0`. -/
def meridionalNormEnclosure (l : ℕ) (αlo αhi : ℚ) : RationalInterval :=
  let k := RationalInterval.const
  meridionalNormIntervalExpr l ((k αlo).hull (k αhi)) ((k (1 / αhi)).hull (k (1 / αlo)))
    (sphericalBesselIntervalOn l ((αlo + αhi) / 2) ((αhi - αlo) / 2))
    (sphericalBesselIntervalOn (l + 1) ((αlo + αhi) / 2) ((αhi - αlo) / 2))

/-- The squared norm of the meridional basis function at every nonzero root of degree `l ≥ 1`
in `[αlo, αhi]`, `αlo > 0`, lies in `meridionalNormEnclosure l αlo αhi`. -/
theorem integral_ball_norm_sq_meridional_mem {l : ℕ} (hl : 1 ≤ l) {αlo αhi : ℚ} (hlo : 0 < αlo)
    {α : ℝ} (hα : α ∈ Icc (αlo : ℝ) αhi) (hroot : boundaryFunction .meridional l α = 0) :
    (meridionalNormEnclosure l αlo αhi).MemReal
      (∫ x in ball (0 : ℝ^3) 32,
        ⟪besselBasis 32 .meridional l α x, besselBasis 32 .meridional l α x⟫) := by
  have hlo' : (0 : ℝ) < αlo := by exact_mod_cast hlo
  have hαpos : 0 < α := hlo'.trans_le hα.1
  rw [integral_ball_norm_sq_meridional_eq (by norm_num) hl hαpos.ne' hroot,
    meridionalNormClosedForm_eq_expr hαpos.ne']
  have hhull {a b : ℚ} {y : ℝ} (h1 : (a : ℝ) ≤ y) (h2 : y ≤ b) :
      ((RationalInterval.const a).hull (RationalInterval.const b)).MemReal y := by
    constructor
    · rw [RationalInterval.hull_lo, RationalInterval.const_lo, RationalInterval.const_lo,
        Rat.cast_min]
      exact min_le_of_left_le h1
    · rw [RationalInterval.hull_hi, RationalInterval.const_hi, RationalInterval.const_hi,
        Rat.cast_max]
      exact le_max_of_le_right h2
  have hdist : |α - (((αlo + αhi) / 2 : ℚ) : ℝ)| ≤ (((αhi - αlo) / 2 : ℚ) : ℝ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith [hα.1, hα.2]
  refine meridionalNormIntervalExpr_sound l (hhull hα.1 hα.2) (hhull ?_ ?_)
    (sphericalBesselIntervalOn_sound l _ _ hdist)
    (sphericalBesselIntervalOn_sound (l + 1) _ _ hdist)
  · push_cast
    exact one_div_le_one_div_of_le hαpos hα.2
  · push_cast
    exact one_div_le_one_div_of_le hlo' hα.1

end NavierStokes.Nonuniqueness.Ball
