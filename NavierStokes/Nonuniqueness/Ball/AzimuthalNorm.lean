/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.MassMatrix
public import NavierStokes.Nonuniqueness.Ball.Quadrature
public import NavierStokes.Nonuniqueness.Ball.RadialBounds
public import PDE.Analysis.SpecialFunctions.SphericalBessel.Enclosure
import PDE.Analysis.SpecialFunctions.SphericalBessel.Lommel

/-!
# Certified norms of the azimuthal basis functions

The squared norm of the azimuthal basis function `ψ = besselBasis 32 azimuthal l α` on
`B(0, 32)` is `2π ∫₀³² r² Z(r)² 2l (l + 1) / (2l + 1) dr` with `Z(r)² = (2α / π) j_l (α r / 32)²`.

At a root, `j_l' (α) = 0`, Lommel's integral gives the closed form
`65536 · 2l (l + 1) / (2l + 1) · (α² - l (l + 1)) j_l (α)² / α`
(`integral_ball_norm_sq_azimuthal_eq`), which needs one Bessel value; `azimuthalNormClosedForm`
encloses it for `α` in a rational interval (`integral_ball_norm_sq_azimuthal_mem_closedForm`).

## References

* *NIST Digital Library of Mathematical Functions*, Release 1.2.8,
  [dlmf.nist.gov](https://dlmf.nist.gov/). Equations (10.22.38) and (10.47.3).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory Set Metric Real
open CAS.Continuum PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The angular weight `2l (l + 1) / (2l + 1)` of the azimuthal norm. -/
def azimuthalNormWeight (l : ℕ) : ℚ := 2 * l * (l + 1) / (2 * l + 1)

/-! ### The closed form at a root -/

/-- At a positive azimuthal root (`j_l' (α) = 0`) the squared norm of the azimuthal basis
function on `B(0, 32)` is `65536 · 2l (l + 1) / (2l + 1) · (α² - l (l + 1)) j_l (α)² / α`, from
Lommel's integral. -/
theorem integral_ball_norm_sq_azimuthal_eq {l : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα : boundaryFunction .azimuthal l α = 0) :
    ∫ x in ball (0 : ℝ^3) 32,
        ⟪besselBasis 32 .azimuthal l α x, besselBasis 32 .azimuthal l α x⟫ =
      65536 * (2 * l * (l + 1) / (2 * l + 1)) * (α ^ 2 - l * (l + 1)) *
        sphericalBesselJ l α ^ 2 / α := by
  rw [integral_ball_inner_besselBasis (by norm_num) (k := .azimuthal) (k' := .azimuthal)
    (l := l) (l' := l) (α := α) (α' := α) trivial trivial]
  have h2a : 0 ≤ 2 * α / π := div_nonneg (by linarith) pi_pos.le
  have hfun (r : ℝ) : massRadialFunction 32 .azimuthal l α .azimuthal l α r =
      2 * α / π * (2 * l * (l + 1) / (2 * l + 1)) *
        (r ^ 2 * sphericalBesselJ l (α / 32 * r) ^ 2) := by
    rw [massRadialFunction_self]
    simp only [basisFrameRadial, basisAzimuthalProfile, Fin.isValue, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [mul_pow, Real.sq_sqrt h2a, show α * (r / 32) = α / 32 * r by ring]
    ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul]
  have hd : deriv (sphericalBesselJ l) α = 0 := by
    have h := pow_mul_boundaryFunction_azimuthal_eq_deriv l α
    rw [hα, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hα0.ne'
  have hL := integral_sq_mul_sphericalBesselJ_sq l (α / 32) 32
  rw [show α / 32 * 32 = α by ring, hd] at hL
  have hI : ∫ r in (0 : ℝ)..32, r ^ 2 * sphericalBesselJ l (α / 32 * r) ^ 2 =
      16384 * (α ^ 2 - l * (l + 1)) * sphericalBesselJ l α ^ 2 / α ^ 2 := by
    have hα2 : (α / 32) ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff (by positivity)]
    have h' := hL
    field_simp at h' ⊢
    linear_combination h' / 2
  rw [hI]
  field_simp
  ring

/-- An enclosure of the closed form `65536 · 2l (l + 1) / (2l + 1) · (α² - l (l + 1)) j_l (α)² / α`
for every `α ∈ [αlo, αhi]`, `αlo > 0`. -/
def azimuthalNormClosedForm (l : ℕ) (αlo αhi : ℚ) : RationalInterval :=
  let J := sphericalBesselIntervalOn l ((αlo + αhi) / 2) ((αhi - αlo) / 2)
  (RationalInterval.const (65536 * azimuthalNormWeight l)).mul
    ((((RationalInterval.const (αlo ^ 2 - l * (l + 1))).hull
      (RationalInterval.const (αhi ^ 2 - l * (l + 1)))).mul (J.mul J)).mul
        ((RationalInterval.const (1 / αhi)).hull (RationalInterval.const (1 / αlo))))

/-- The closed-form enclosure of the squared norm at every positive azimuthal root in
`[αlo, αhi]`. -/
theorem integral_ball_norm_sq_azimuthal_mem_closedForm (l : ℕ) {αlo αhi : ℚ} (hlo : 0 < αlo)
    {α : ℝ} (hα : α ∈ Icc (αlo : ℝ) αhi) (hroot : boundaryFunction .azimuthal l α = 0) :
    (azimuthalNormClosedForm l αlo αhi).MemReal
      (∫ x in ball (0 : ℝ^3) 32,
        ⟪besselBasis 32 .azimuthal l α x, besselBasis 32 .azimuthal l α x⟫) := by
  have hlo' : (0 : ℝ) < αlo := by exact_mod_cast hlo
  have hαpos : 0 < α := hlo'.trans_le hα.1
  rw [integral_ball_norm_sq_azimuthal_eq hαpos hroot]
  unfold azimuthalNormClosedForm
  have hhull {a b : ℚ} {y : ℝ} (h1 : (a : ℝ) ≤ y) (h2 : y ≤ b) :
      ((RationalInterval.const a).hull (RationalInterval.const b)).MemReal y := by
    constructor
    · rw [RationalInterval.hull_lo, RationalInterval.const_lo, RationalInterval.const_lo,
        Rat.cast_min]
      exact min_le_of_left_le h1
    · rw [RationalInterval.hull_hi, RationalInterval.const_hi, RationalInterval.const_hi,
        Rat.cast_max]
      exact le_max_of_le_right h2
  have hJ : (sphericalBesselIntervalOn l ((αlo + αhi) / 2) ((αhi - αlo) / 2)).MemReal
      (sphericalBesselJ l α) := by
    refine sphericalBesselIntervalOn_sound l _ _ ?_
    push_cast
    rw [abs_le]
    constructor <;> linarith [hα.1, hα.2]
  have hsq : ((RationalInterval.const (αlo ^ 2 - l * (l + 1))).hull
      (RationalInterval.const (αhi ^ 2 - l * (l + 1)))).MemReal (α ^ 2 - l * (l + 1)) := by
    refine hhull ?_ ?_ <;> push_cast <;> nlinarith [hα.1, hα.2]
  have hinv : ((RationalInterval.const (1 / αhi)).hull (RationalInterval.const (1 / αlo))).MemReal
      (1 / α) := by
    refine hhull ?_ ?_ <;> push_cast
    · exact one_div_le_one_div_of_le hαpos hα.2
    · exact one_div_le_one_div_of_le hlo' hα.1
  have h := RationalInterval.mul_sound (RationalInterval.memReal_const (65536 *
    azimuthalNormWeight l)) (RationalInterval.mul_sound (RationalInterval.mul_sound hsq
      (RationalInterval.mul_sound hJ hJ)) hinv)
  convert h using 1
  simp only [azimuthalNormWeight]
  push_cast
  field_simp

end NavierStokes.Nonuniqueness.Ball
