/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Terminal.EdgeChart
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Edge factorization of the terminal stresses through both endpoints

The physical chart of `NavierStokes.Profiles.Terminal.EdgeChart` factors the terminal stresses as in
(A.48) and (A.49) of Proposition A.10 for `η² < 1`. A second chart, in the normalization `q = 1`,
covers the closed range `-1 ≤ η ≤ 1` and agrees with the physical chart for `η² < 1`. On it
`b_θ(0, η) > 0`, the tilt `T_z/T_θ = δ⁶ b_z/b_θ` extends smoothly by zero, and the shear ratio `a`
of (A.56) exceeds two at the edge. These are the inputs of the uniform margin
`TerminalCone.profile_cone_margin` for `b_θ`, `a - 2` and the cone gap `2 - (a - 2)(T_z/T_θ)²` on a
collar of the edge.

## Main definitions

* `profileStress`, `profileStressFactor`: the stress pair on the closed chart and its direction
  factor `(b_θ, δ⁶ b_z)`.
* `profileTilt`, `profileSpeed`, `profileConeGap`: the tilt, the shear ratio `a` and the cone gap.
* `profileP`, `profileJ`: the cone variables `P_c` and `J_c`.

## Main results

* `profileStress_factorization`: the stress pair is `e^{-4/δ²} δ^{-3}` times its direction factor.
* `profileAngularFactor_zero_pos`: `b_θ(0, η) > 0` for `η ∈ [-1, 1]`.
* `profileTilt_zero`: the tilt vanishes at the outer edge.
* `profileSpeed_zero_gt_two`: at the outer edge the shear ratio exceeds two.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition A.10: the factorizations (A.48) and (A.49) on `-1 ≤ η ≤ 1`, with
  `b_θ(0, η) > 0`, the limit (A.50) and the bound (A.56) at the edge.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff
open NavierStokes.OutgoingTail NavierStokes.TerminalStress

namespace NavierStokes.TerminalEdgeFactor

open TerminalPressure (outgoingTaper)

/-! ## A profile chart including both endpoints `η = ±1`

These expressions use the heat profile on `|η| ≤ 1`. Its proven
smooth extension and a positive extension of `L` supply coefficients on a
neighborhood of that closed interval. No value of the implicit coordinates
at zero backward time is used.
-/

/-- A smooth function equal to `x` for `x ≥ m` and bounded below by `m/2`, used to keep `L` away
from zero off `[-1, 1]`. -/
noncomputable def positiveExtension (m x : ℝ) : ℝ :=
  m / 2 + (x - m / 2) * OutgoingSchedule.sigma ((x - m / 2) / (m / 2))

/-- The positive extension is smooth. -/
theorem positiveExtension_contDiff (m : ℝ) :
    ContDiff ℝ ∞ (positiveExtension m) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (OutgoingSchedule.sigma_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

/-- The positive extension is positive when `m > 0`. -/
theorem positiveExtension_pos {m : ℝ} (hm : 0 < m) (x : ℝ) :
    0 < positiveExtension m x := by
  unfold positiveExtension
  by_cases hx : x ≤ m / 2
  · rw [OutgoingSchedule.sigma_zero (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) (by positivity)), mul_zero, add_zero]
    positivity
  · exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hx)) (OutgoingSchedule.sigma_nonneg _))

/-- The positive extension is the identity on `[m, ∞)`. -/
theorem positiveExtension_eq {m x : ℝ} (hm : 0 < m) (hx : m ≤ x) :
    positiveExtension m x = x := by
  unfold positiveExtension
  rw [OutgoingSchedule.sigma_one ((le_div_iff₀ (by positivity : 0 < m / 2)).mpr
    (by linarith))]
  ring

/-- The factor `L(η)`, extended smoothly and positively beyond `|η| ≤ 1`. -/
noncomputable def profileL (d : TailData) (η : ℝ) : ℝ :=
  positiveExtension (1 - 2 * d.h) (CoordinateAlgebra.L d.h η)

/-- The extended factor `L` is smooth. -/
theorem profileL_contDiff (d : TailData) : ContDiff ℝ ∞ (profileL d) :=
  (positiveExtension_contDiff _).comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

/-- The extended factor `L` is positive. -/
theorem profileL_pos (d : TailData) (η : ℝ) : 0 < profileL d η :=
  positiveExtension_pos (by linarith [d.h_lt_half]) _

/-- On `η² ≤ 1` the extended factor is `L(η)` itself, since there `L ≥ 1 - 2h`. -/
theorem profileL_eq (d : TailData) {η : ℝ} (hη : η ^ 2 ≤ 1) :
    profileL d η = CoordinateAlgebra.L d.h η := by
  apply positiveExtension_eq (by linarith [d.h_lt_half])
  unfold CoordinateAlgebra.L
  nlinarith [d.h_pos]

/-- `η ∈ [-1, 1]` gives `η² ≤ 1`. -/
theorem eta_sq_le_one {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) : η ^ 2 ≤ 1 := by cega

/-- The regular variable `s = e^{y₀+3-δ}` in the normalization `q = 1`. -/
noncomputable def profileS (y0 x : ℝ) : ℝ := Real.exp (y0 + 3 - x)
/-- The radius `r = √(2 e^{y₀+3}) e^{-δ/2}` in the normalization `q = 1`. -/
noncomputable def profileRadius (y0 x : ℝ) : ℝ :=
  Real.sqrt (2 * Real.exp (y0 + 3)) * Real.exp (-x / 2)
/-- The heat profile variable `Z = 2(1 - η²)/s`. -/
noncomputable def profileZ (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  2 * (1 - y.1 ^ 2) / profileS y0 y.2

/-- The profile variable `s` is positive. -/
theorem profileS_pos (y0 x : ℝ) : 0 < profileS y0 x := Real.exp_pos _
/-- The profile variable `s` is smooth in `δ`. -/
private theorem profileS_contDiff (y0 : ℝ) : ContDiff ℝ ∞ (profileS y0) :=
  (contDiff_const.sub contDiff_id).exp

/-- The profile radius is positive. -/
theorem profileRadius_pos (y0 x : ℝ) : 0 < profileRadius y0 x :=
  mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)

/-- The profile radius is smooth in `δ`. -/
theorem profileRadius_contDiff (y0 : ℝ) : ContDiff ℝ ∞ (profileRadius y0) :=
  contDiff_const.mul (contDiff_id.neg.div_const 2).exp

/-- The profile radius satisfies `r² = 2s`. -/
theorem profileRadius_square (y0 x : ℝ) :
    profileRadius y0 x ^ 2 = 2 * profileS y0 x := by
  unfold profileRadius profileS
  cas

/-- The heat variable `Z` is smooth in `(η, δ)`. -/
private theorem profileZ_contDiff (y0 : ℝ) : ContDiff ℝ ∞ (profileZ y0) :=
  (contDiff_const.mul (contDiff_const.sub (contDiff_fst.pow 2))).div
    ((profileS_contDiff y0).comp contDiff_snd) (fun y ↦ (profileS_pos y0 y.2).ne')

/-- The heat variable `Z` is nonnegative for `η² ≤ 1`. -/
theorem profileZ_nonneg (y0 : ℝ) {y : ℝ × ℝ} (hη : y.1 ^ 2 ≤ 1) :
    0 ≤ profileZ y0 y := div_nonneg (by nlinarith) (profileS_pos y0 y.2).le

/-- The heat carrier `K = C s^A H(Z)` in profile coordinates, with the smooth extension of `H`
through `Z = 0`. -/
noncomputable def profileCarrier (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  C * (profileS y0 y.2) ^ RadialHeatProfile.spatialExponent (1 + d.h) *
    HeatProfileExtension.extension (1 + d.h) (profileZ y0 y)

/-- The radial derivative `K_r = C s^{A-1}(A H(Z) - Z H'(Z)) r` in profile coordinates. -/
noncomputable def profileCarrierRadial (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  C * (profileS y0 y.2) ^ (RadialHeatProfile.spatialExponent (1 + d.h) - 1) *
    (RadialHeatProfile.spatialExponent (1 + d.h) *
        HeatProfileExtension.extension (1 + d.h) (profileZ y0 y) -
      profileZ y0 y * deriv (HeatProfileExtension.extension (1 + d.h)) (profileZ y0 y)) *
    profileRadius y0 y.2

/-- The profile carrier is smooth in `(η, δ)`, including the endpoints `η = ±1`. -/
theorem profileCarrier_contDiff (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (profileCarrier C d y0) :=
  (contDiff_const.mul (((profileS_contDiff y0).comp contDiff_snd).rpow_const_of_ne
    (fun y ↦ (profileS_pos y0 y.2).ne'))).mul
      ((HeatProfileExtension.extension_contDiff (by linarith [d.h_pos])).comp
        (profileZ_contDiff y0))

/-- The profile radial carrier is smooth in `(η, δ)`. -/
private theorem profileCarrierRadial_contDiff (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (profileCarrierRadial C d y0) := by
  have hH : ContDiff ℝ ∞ (HeatProfileExtension.extension (1 + d.h)) :=
    HeatProfileExtension.extension_contDiff (by linarith [d.h_pos])
  have hH' : ContDiff ℝ ∞ (deriv (HeatProfileExtension.extension (1 + d.h))) :=
    (contDiff_infty_iff_deriv.mp hH).2
  exact ((contDiff_const.mul
    (((profileS_contDiff y0).comp contDiff_snd).rpow_const_of_ne
      (fun y ↦ (profileS_pos y0 y.2).ne'))).mul
    ((contDiff_const.mul (hH.comp (profileZ_contDiff y0))).sub
      ((profileZ_contDiff y0).mul (hH'.comp (profileZ_contDiff y0))))).mul
    ((profileRadius_contDiff y0).comp contDiff_snd)

/-- The profile carrier is positive for `C > 0` and `η² ≤ 1`. -/
theorem profileCarrier_pos {C : ℝ} (hC : 0 < C) (d : TailData) (y0 : ℝ)
    {y : ℝ × ℝ} (hη : y.1 ^ 2 ≤ 1) : 0 < profileCarrier C d y0 y :=
  mul_pos (mul_pos hC (Real.rpow_pos_of_pos (profileS_pos y0 y.2) _))
    (HeatProfileExtension.extension_pos (by linarith [d.h_pos]) (profileZ_nonneg y0 hη))

/-- The pressure prefactor `2η/L` in the normalization `q = 1`. -/
noncomputable def profileChi (d : TailData) (η : ℝ) : ℝ := 2 * η / profileL d η

/-- The profile pressure prefactor is smooth. -/
theorem profileChi_contDiff (d : TailData) : ContDiff ℝ ∞ (profileChi d) :=
  (contDiff_const.mul contDiff_id).div (profileL_contDiff d) (fun η ↦ (profileL_pos d η).ne')

/-- The boundary coefficient `2K/r` times the slope factor, in profile coordinates. -/
noncomputable def profileBoundaryCoefficient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : ℝ × ℝ) : ℝ :=
  (2 * profileCarrier C d y0 y / profileRadius y0 y.2) * taperSlopeFactor d y.2

/-- The time coefficient `r³K/(2L)` times the slope factor, in profile coordinates. -/
noncomputable def profileTimeCoefficient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : ℝ × ℝ) : ℝ :=
  (profileRadius y0 y.2 ^ 3 * profileCarrier C d y0 y / (2 * profileL d y.1)) *
    taperSlopeFactor d y.2

/-- The correction coefficient `(rK - r²K_r)` times the slope factor, in profile coordinates. -/
noncomputable def profileCorrectionCoefficient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : ℝ × ℝ) : ℝ :=
  (profileRadius y0 y.2 * profileCarrier C d y0 y -
    profileRadius y0 y.2 ^ 2 * profileCarrierRadial C d y0 y) * taperSlopeFactor d y.2

/-- The angular factor `b_θ` of (A.48) in profile coordinates. -/
noncomputable def profileAngularFactor (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  profileBoundaryCoefficient C d y0 y + (y.2 ^ 3 / profileRadius y0 y.2 ^ 2) *
    (ParametricFlatFactor.factor 4 3 (profileTimeCoefficient C d y0) y +
      ParametricFlatFactor.factor 4 3 (profileCorrectionCoefficient C d y0) y)

/-- The angular stress `T_θ` in profile coordinates: the boundary term of (A.54) plus the two flat
primitives over `r²`. -/
noncomputable def profileAngularStress (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  (FlatCutoff.edge 4 y.2 / y.2 ^ 3) * profileBoundaryCoefficient C d y0 y +
    (ParametricFlatFactor.primitive 4 3 (profileTimeCoefficient C d y0) y +
      ParametricFlatFactor.primitive 4 3 (profileCorrectionCoefficient C d y0) y) /
      profileRadius y0 y.2 ^ 2

/-- The angular edge factorization (A.48) in profile coordinates. -/
private theorem profileAngularStress_factorization (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) :
    profileAngularStress C d y0 y =
      (FlatCutoff.edge 4 y.2 / y.2 ^ 3) * profileAngularFactor C d y0 y := by
  unfold profileAngularStress profileAngularFactor
  rw [ParametricFlatFactor.primitive_eq_scale_mul_factor,
    ParametricFlatFactor.primitive_eq_scale_mul_factor]
  unfold FlatPrimitive.scale
  ring

/-- The angular factor is positive at the outer edge for `η ∈ [-1, 1]`, the condition
`b_θ(0, η) > 0` of (A.48). -/
theorem profileAngularFactor_zero_pos {C : ℝ} (hC : 0 < C) (d : TailData) (y0 : ℝ)
    {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) : 0 < profileAngularFactor C d y0 (η, 0) := by
  simp only [profileAngularFactor, zero_pow (by norm_num : 3 ≠ 0), zero_div, zero_mul,
    add_zero, profileBoundaryCoefficient]
  exact mul_pos (div_pos (mul_pos (by norm_num)
    (profileCarrier_pos hC d y0 (eta_sq_le_one hη))) (profileRadius_pos y0 0))
    (taperSlopeFactor_zero_pos d)

/-- The pressure coefficient `K² f f'` in profile coordinates. -/
noncomputable def profilePressureCoefficient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : ℝ × ℝ) : ℝ :=
  profileCarrier C d y0 y ^ 2 * tailShape d (3 - y.2) * taperSlopeFactor d y.2

/-- The smooth factor of `p_z` in profile coordinates. -/
noncomputable def profilePressureFactor (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : ℝ × ℝ) : ℝ :=
  profileChi d y.1 * ParametricFlatFactor.factor 4 3 (profilePressureCoefficient C d y0) y

/-- The pressure gradient `p_z` of (A.53) in profile coordinates, as `χ` times a flat primitive,
before factoring. -/
noncomputable def profilePressureGradient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : ℝ × ℝ) : ℝ :=
  profileChi d y.1 * ParametricFlatFactor.primitive 4 3 (profilePressureCoefficient C d y0) y

/-- With `j = 3` the flat primitive scale is exactly the cutoff `e^{-c/x²}`. -/
private theorem scale_three (c x : ℝ) : FlatPrimitive.scale c 3 x = FlatCutoff.edge c x := by
  by_cases hx : x = 0
  · subst x
    simp [FlatPrimitive.scale, FlatCutoff.edge_zero]
  · simp only [FlatPrimitive.scale, div_mul_cancel₀ _ (pow_ne_zero 3 hx)]

/-- The pressure gradient factors as `p_z = e^{-4/δ²}` times the smooth pressure factor. -/
private theorem profilePressureGradient_factorization (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : ℝ × ℝ) : profilePressureGradient C d y0 y =
      FlatCutoff.edge 4 y.2 * profilePressureFactor C d y0 y := by
  unfold profilePressureGradient profilePressureFactor
  rw [ParametricFlatFactor.primitive_eq_scale_mul_factor, scale_three]
  ring

/-- The axial coefficient `s · (pressure factor)` in profile coordinates. -/
noncomputable def profileAxialCoefficient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : ℝ × ℝ) : ℝ := profileS y0 y.2 * profilePressureFactor C d y0 y

/-- The axial factor `b_z` of (A.49) in profile coordinates. -/
noncomputable def profileAxialFactor (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  ParametricFlatFactor.factor 4 0 (profileAxialCoefficient C d y0) y / profileRadius y0 y.2

/-- The axial stress `T_z` in profile coordinates, as `r⁻¹ ∫₀^δ s p_z dδ'`, using the Jacobian
`ds = -s dδ`. -/
noncomputable def profileAxialStress (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..y.2, profileS y0 u * profilePressureGradient C d y0 (y.1, u)) /
    profileRadius y0 y.2

/-- The axial edge factorization (A.49) in profile coordinates: `T_z = e^{-4/δ²} δ³ b_z`, since
`T_z` is the `j = 0` flat primitive of the axial coefficient divided by `r`. -/
private theorem profileAxialStress_factorization (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) :
    profileAxialStress C d y0 y =
      FlatCutoff.edge 4 y.2 * y.2 ^ 3 * profileAxialFactor C d y0 y := by
  have he : profileAxialStress C d y0 y =
      ParametricFlatFactor.primitive 4 0 (profileAxialCoefficient C d y0) y /
        profileRadius y0 y.2 := by
    unfold profileAxialStress ParametricFlatFactor.primitive FlatPrimitive.primitive
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [profilePressureGradient_factorization]
    simp only [FlatPrimitive.integrand, pow_zero, div_one, profileAxialCoefficient]
    ring
  rw [he, ParametricFlatFactor.primitive_eq_scale_mul_factor]
  simp only [FlatPrimitive.scale, pow_zero, div_one, profileAxialFactor]
  ring

/-! ## Identification of both physical pressure primitives -/

/-- An integral over `s > r²/2` whose integrand is the scalar flat density of a smooth chart
coefficient `b` is the flat primitive of `b`. -/
private theorem integral_eq_primitive (d : TailData) (y0 : ℝ) (j : ℕ) {b : EdgeParam × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (y : EdgeParam × ℝ) {g : ℝ → ℝ}
    (hg : ∀ s, 0 < s → g s = scalarFlatDensity 4 j (fun v ↦ b (y.1, v)) (outerS d y0 y.1) s) :
    (∫ s in Ioi (radius d y0 y ^ 2 / 2), g s) = ParametricFlatFactor.primitive 4 j b y := by
  have hr := div_pos (sq_pos_of_pos (radius_pos d y0 y)) (by norm_num : (0 : ℝ) < 2)
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hg s (hr.trans hs),
    scalarFlatDensity_integral (by norm_num) (outerS_pos d y0 y.1) hr j
      ((hb.prod_right_slice y.1).continuous),
    logCoordinate_radialS]
  rfl

/-- The chart pressure gradient factors as `p_z = e^{-4/δ²}` times the smooth pressure factor,
since it is `χ` times the flat primitive of the pressure coefficient. -/
private theorem pressureGradient_factorization (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : EdgeParam × ℝ) : pressureGradient C d y0 y =
      FlatCutoff.edge 4 y.2 * pressureFactor C d y0 y := by
  have he : pressureGradient C d y0 y =
      chi d y.1 * ParametricFlatFactor.primitive 4 3 (pressureCoefficient C d y0) y := by
    change SimilarityProfile.partialZ (TerminalPressure.outgoingPressure C d y0)
      (chartPoint d y0 y) = _
    rw [TerminalPressure.outgoingPressure_partialZ C d y0 (timeOf_lt_one y.1)
      (div_pos (sq_pos_of_pos (radius_pos d y0 y)) (by norm_num)),
      show TerminalPressure.logScaleDerivative d.h (chartPoint d y0 y) = chi d y.1 from
        (chi_eq_logScale d y.1).symm]
    congr 1
    refine integral_eq_primitive d y0 3 (pressureCoefficient_contDiff C d y0) y fun s hs ↦ ?_
    change physicalHeat C (1 + d.h) (timeOf y.1, (s, y.1.2)) ^ 2 *
      tailShape d (Real.log (s / chartQ d y.1) - y0) *
      tailShapeDeriv d (Real.log (s / chartQ d y.1) - y0) / s = _
    unfold scalarFlatDensity FlatPrimitive.integrand pressureCoefficient
    dsimp only
    rw [carrier_at_s C d y0 y.1 hs, physical_logX_s d y0 y.1 hs,
      show y0 + 3 - logCoordinate (outerS d y0 y.1) s - y0 =
          3 - logCoordinate (outerS d y0 y.1) s by
        ring, tailShapeDeriv_factorization]
    ring
  rw [he, ParametricFlatFactor.primitive_eq_scale_mul_factor, scale_three]
  unfold pressureFactor
  ring

/-- The pressure gradient at `s` is the `j = 0` scalar flat density of the axial coefficient. -/
private theorem axial_density_eq (C : ℝ) (d : TailData) (y0 : ℝ) (p : EdgeParam)
    {s : ℝ} (hs : 0 < s) :
    SimilarityProfile.partialZ (canonicalPressure (swirlCoefficient C d.h (outgoingTaper d y0)))
      (timeOf p, (s, p.2)) =
      scalarFlatDensity 4 0 (fun v ↦ axialCoefficient C d y0 (p, v)) (outerS d y0 p) s := by
  have he := pressureGradient_factorization C d y0 (p, logCoordinate (outerS d y0 p) s)
  unfold pressureGradient chartPoint radiusPoint at he
  dsimp only at he
  rw [radialS_logCoordinate d y0 p hs] at he
  rw [he]
  unfold scalarFlatDensity FlatPrimitive.integrand axialCoefficient
  dsimp only
  rw [radialS_logCoordinate d y0 p hs]
  simp only [pow_zero, div_one]
  cas

/-- The axial edge factorization (A.49) on the chart: `T_z = e^{-4/δ²} δ³ b_z`, since `T_z` is the
`j = 0` flat primitive of the axial coefficient divided by `r`. -/
private theorem axialStress_factorization (C : ℝ) (d : TailData) (y0 : ℝ) (y : EdgeParam × ℝ) :
    axialStress C d y0 y = FlatCutoff.edge 4 y.2 * y.2 ^ 3 * axialFactor C d y0 y := by
  have he : axialStress C d y0 y =
      ParametricFlatFactor.primitive 4 0 (axialCoefficient C d y0) y / radius d y0 y := by
    unfold axialStress
    congr 1
    exact integral_eq_primitive d y0 0 (axialCoefficient_contDiff C d y0) y
      fun s hs ↦ axial_density_eq C d y0 y.1 hs
  rw [he, ParametricFlatFactor.primitive_eq_scale_mul_factor]
  simp only [FlatPrimitive.scale, pow_zero, div_one, axialFactor]
  ring

/-! ## Agreement with the physical section away from the endpoints -/

/-- The chart parameter `(log(1 - η²), η)` whose time is `t = η²`, so that `q = 1`. -/
noncomputable def normalizedParam (η : ℝ) : EdgeParam := (Real.log (1 - η ^ 2), η)

/-- The normalized parameter has time `η²`. -/
theorem timeOf_normalizedParam {η : ℝ} (hη : η ^ 2 < 1) :
    timeOf (normalizedParam η) = η ^ 2 := by
  simp only [timeOf, normalizedParam, Real.exp_log (sub_pos.mpr hη)]
  ring

/-- The normalized parameter has scale `q = 1`. -/
private theorem chartQ_normalizedParam (d : TailData) {η : ℝ} (hη : η ^ 2 < 1) :
    chartQ d (normalizedParam η) = 1 := by
  unfold chartQ axisPoint
  rw [timeOf_normalizedParam hη]
  exact PhysicalHeatCoordinates.q_normalizedSection d.h_pos d.h_lt_half hη 0

/-- The normalized parameter has chart coordinate `η`. -/
private theorem chartEta_normalizedParam (d : TailData) {η : ℝ} (hη : η ^ 2 < 1) :
    chartEta d (normalizedParam η) = η := by
  unfold chartEta axisPoint
  rw [timeOf_normalizedParam hη]
  exact PhysicalHeatCoordinates.eta_normalizedSection d.h_pos d.h_lt_half hη 0

/-- At the normalized parameter the chart radius is the profile radius. -/
theorem radius_normalizedParam (d : TailData) (y0 x : ℝ) {η : ℝ} (hη : η ^ 2 < 1) :
    radius d y0 (normalizedParam η, x) = profileRadius y0 x := by
  unfold radius outerRadius
  dsimp only
  rw [chartQ_normalizedParam d hη]
  simp only [mul_one]
  rfl

/-- At the normalized parameter `r²/2` is the profile variable `s`. -/
private theorem radialS_normalizedParam (d : TailData) (y0 x : ℝ) {η : ℝ} (hη : η ^ 2 < 1) :
    radius d y0 (normalizedParam η, x) ^ 2 / 2 = profileS y0 x := by
  rw [radius_normalizedParam d y0 x hη, profileRadius_square]
  ring

/-- At the normalized parameter the chart carrier is the profile carrier. -/
theorem carrier_normalizedParam (C : ℝ) (d : TailData) (y0 x : ℝ)
    {η : ℝ} (hη : η ^ 2 < 1) :
    carrier C d y0 (normalizedParam η, x) = profileCarrier C d y0 (η, x) := by
  unfold carrier physicalHeat chartPoint radiusPoint RadialHeatProfile.spatialProfile
  dsimp only
  rw [timeOf_normalizedParam hη, radialS_normalizedParam d y0 x hη]
  unfold profileCarrier
  dsimp only
  rw [HeatProfileExtension.extension_eq_profile _ (profileZ_nonneg y0 hη.le)]
  unfold profileZ
  ring

/-- At the normalized parameter the chart radial carrier is the profile radial carrier. -/
private theorem carrierRadial_normalizedParam (C : ℝ) (d : TailData) (y0 x : ℝ)
    {η : ℝ} (hη : η ^ 2 < 1) :
    carrierRadial C d y0 (normalizedParam η, x) = profileCarrierRadial C d y0 (η, x) := by
  rw [carrierRadial_eq]
  unfold heatAmplitude
  rw [deriv_const_mul_field,
    RadialHeatProfile.radialProfile_first_derivative (by linarith [d.h_pos])
      (sub_pos.mpr (timeOf_lt_one (normalizedParam η))) (radius_pos d y0 (normalizedParam η, x))]
  unfold RadialHeatProfile.radialFirst RadialHeatProfile.spatialFirst
  rw [timeOf_normalizedParam hη, radialS_normalizedParam d y0 x hη,
    radius_normalizedParam d y0 x hη]
  have hder := HeatProfileExtension.iteratedDeriv_extension_eq_profileJet
    (a := 1 + d.h) (by linarith [d.h_pos]) 1 (profileZ_nonneg y0 (y := (η, x)) hη.le)
  simp only [iteratedDeriv_one] at hder
  unfold profileCarrierRadial
  dsimp only
  rw [hder, HeatProfileExtension.extension_eq_profile _ (profileZ_nonneg y0 hη.le)]
  unfold profileZ
  ring

/-- At the normalized parameter the time denominator is the extended `L(η)`. -/
theorem denominator_normalizedParam (d : TailData) {η : ℝ} (hη : η ^ 2 < 1) :
    denominator d (normalizedParam η) = profileL d η := by
  change chartQ d (normalizedParam η) * CoordinateAlgebra.L d.h (chartEta d (normalizedParam η)) = _
  rw [chartQ_normalizedParam d hη, chartEta_normalizedParam d hη, one_mul, profileL_eq d hη.le]

/-- Flat factors agree at `(p, x)` and `(q, x)` when the coefficients agree on the whole slices
through `p` and `q`. -/
private theorem factor_congr_slice {P Q : Type*} (c : ℝ) (j : ℕ) (b : P × ℝ → ℝ)
    (a : Q × ℝ → ℝ) (p : P) (q : Q) (x : ℝ) (he : ∀ u, b (p, u) = a (q, u)) :
    ParametricFlatFactor.factor c j b (p, x) = ParametricFlatFactor.factor c j a (q, x) := by
  unfold ParametricFlatFactor.factor ParametricFlatFactor.kernel
  apply integral_congr_ae
  filter_upwards with t
  rw [he]

/-- At the normalized parameter the chart angular stress is the profile one. -/
theorem angularStress_normalizedParam (C : ℝ) (d : TailData) (y0 x : ℝ)
    {η : ℝ} (hη : η ^ 2 < 1) :
    angularStress C d y0 (normalizedParam η, x) = profileAngularStress C d y0 (η, x) := by
  have ht u : timeCoefficient C d y0 (normalizedParam η, u) =
      profileTimeCoefficient C d y0 (η, u) := by
    unfold timeCoefficient profileTimeCoefficient
    rw [carrier_normalizedParam C d y0 u hη, radius_normalizedParam d y0 u hη,
      denominator_normalizedParam d hη]
  have hc u : correctionCoefficient C d y0 (normalizedParam η, u) =
      profileCorrectionCoefficient C d y0 (η, u) := by
    unfold correctionCoefficient profileCorrectionCoefficient
    rw [carrier_normalizedParam C d y0 u hη, radius_normalizedParam d y0 u hη,
      carrierRadial_normalizedParam C d y0 u hη]
  rw [angularStress_factorization, profileAngularStress_factorization]
  unfold angularFactor profileAngularFactor boundaryCoefficient profileBoundaryCoefficient
  rw [carrier_normalizedParam C d y0 x hη, radius_normalizedParam d y0 x hη,
    factor_congr_slice 4 3 _ _ _ _ x ht, factor_congr_slice 4 3 _ _ _ _ x hc]

/-- At the normalized parameter the chart axial stress is the profile one. -/
theorem axialStress_normalizedParam (C : ℝ) (d : TailData) (y0 x : ℝ)
    {η : ℝ} (hη : η ^ 2 < 1) :
    axialStress C d y0 (normalizedParam η, x) = profileAxialStress C d y0 (η, x) := by
  have hp u : pressureCoefficient C d y0 (normalizedParam η, u) =
      profilePressureCoefficient C d y0 (η, u) := by
    unfold pressureCoefficient profilePressureCoefficient
    rw [carrier_normalizedParam C d y0 u hη]
  have hχ : chi d (normalizedParam η) = profileChi d η := by
    unfold chi profileChi
    rw [chartQ_normalizedParam d hη, chartEta_normalizedParam d hη, Real.one_rpow,
      one_mul, profileL_eq d hη.le]
  have ha u : axialCoefficient C d y0 (normalizedParam η, u) =
      profileAxialCoefficient C d y0 (η, u) := by
    unfold axialCoefficient profileAxialCoefficient pressureFactor profilePressureFactor
    rw [radialS_normalizedParam d y0 u hη, hχ, factor_congr_slice 4 3 _ _ _ _ u hp]
  rw [axialStress_factorization, profileAxialStress_factorization]
  unfold axialFactor profileAxialFactor
  rw [radius_normalizedParam d y0 x hη, factor_congr_slice 4 0 _ _ _ _ x ha]

/-! ## Full profile stress, all jets, and the edge direction -/

/-- The stress pair `(T_θ, T_z)` in profile coordinates. -/
noncomputable def profileStress (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (profileAngularStress C d y0 y, profileAxialStress C d y0 y)

/-- The smooth stress direction factor `(b_θ, δ⁶ b_z)`. -/
noncomputable def profileStressFactor (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (profileAngularFactor C d y0 y, y.2 ^ 6 * profileAxialFactor C d y0 y)

/-- The stress direction factor is smooth. -/
theorem profileStressFactor_contDiff (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (profileStressFactor C d y0) := by
  have h2 : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
  have hr := (profileRadius_contDiff y0).comp h2
  have hK := profileCarrier_contDiff C d y0
  have hf := (taperSlopeFactor_contDiff d).comp h2
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hb : ContDiff ℝ ∞ (profileBoundaryCoefficient C d y0) :=
    ((contDiff_const.mul hK).div hr fun y ↦ (profileRadius_pos y0 y.2).ne').mul hf
  have hT : ContDiff ℝ ∞ (profileTimeCoefficient C d y0) :=
    (((hr.pow 3).mul hK).div (contDiff_const.mul ((profileL_contDiff d).comp contDiff_fst))
      fun y ↦ (mul_pos (by norm_num) (profileL_pos d y.1)).ne').mul hf
  have hc : ContDiff ℝ ∞ (profileCorrectionCoefficient C d y0) :=
    ((hr.mul hK).sub ((hr.pow 2).mul (profileCarrierRadial_contDiff C d y0))).mul hf
  have hP : ContDiff ℝ ∞ (profilePressureCoefficient C d y0) :=
    ((hK.pow 2).mul ((tailShape_contDiff d).comp (contDiff_const.sub contDiff_snd))).mul hf
  have hPF : ContDiff ℝ ∞ (profilePressureFactor C d y0) :=
    ((profileChi_contDiff d).comp contDiff_fst).mul (ParametricFlatFactor.factor_contDiff h4 3 hP)
  have hA : ContDiff ℝ ∞ (profileAxialCoefficient C d y0) :=
    ((profileS_contDiff y0).comp contDiff_snd).mul hPF
  have hθ : ContDiff ℝ ∞ (profileAngularFactor C d y0) :=
    hb.add (((contDiff_snd.pow 3).div (hr.pow 2)
      fun y ↦ (sq_pos_of_pos (profileRadius_pos y0 y.2)).ne').mul
      ((ParametricFlatFactor.factor_contDiff h4 3 hT).add
          (ParametricFlatFactor.factor_contDiff h4 3 hc)))
  have hz : ContDiff ℝ ∞ (profileAxialFactor C d y0) :=
    (ParametricFlatFactor.factor_contDiff h4 0 hA).div hr fun y ↦ (profileRadius_pos y0 y.2).ne'
  exact hθ.prodMk ((contDiff_snd.pow 6).mul hz)

/-- The stress pair factors as `e^{-4/δ²} δ^{-3}` times the direction factor `(b_θ, δ⁶ b_z)`. -/
theorem profileStress_factorization (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) :
    profileStress C d y0 y =
      (FlatCutoff.edge 4 y.2 / y.2 ^ 3) • profileStressFactor C d y0 y := by
  apply Prod.ext
  · exact profileAngularStress_factorization C d y0 y
  · change profileAxialStress C d y0 y =
      (FlatCutoff.edge 4 y.2 / y.2 ^ 3) * (y.2 ^ 6 * profileAxialFactor C d y0 y)
    rw [profileAxialStress_factorization]
    by_cases hx : y.2 = 0
    · simp [hx]
    · cas

/-- The profile stress pair is smooth in `(η, δ)`, including through the edge `δ = 0`. -/
theorem profileStress_contDiff (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiff ℝ ∞ (profileStress C d y0) := by
  rw [funext (profileStress_factorization C d y0)]
  exact ((FlatCutoff.edge_div_pow_contDiff (by norm_num : (0 : ℝ) < 4) 3).comp
    contDiff_snd).smul (profileStressFactor_contDiff C d y0)

/-- At the outer edge the direction factor is `(b_θ(η, 0), 0)`. -/
theorem profileStressFactor_zero (C : ℝ) (d : TailData) (y0 η : ℝ) :
    profileStressFactor C d y0 (η, 0) = (profileAngularFactor C d y0 (η, 0), 0) := by
  simp [profileStressFactor]

/-- The direction factor does not vanish at the outer edge for `η ∈ [-1, 1]`. -/
theorem profileStressFactor_zero_ne {C : ℝ} (hC : 0 < C) (d : TailData) (y0 : ℝ)
    {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) : profileStressFactor C d y0 (η, 0) ≠ 0 := fun he ↦
  (profileAngularFactor_zero_pos hC d y0 hη).ne' (congrArg Prod.fst he)

/-- The stress tilt `δ⁶ b_z / b_θ`, the smooth extension of `T_z/T_θ` in (A.50). -/
noncomputable def profileTilt (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  y.2 ^ 6 * profileAxialFactor C d y0 y / profileAngularFactor C d y0 y

/-- For `δ > 0` the tilt equals the stress ratio `T_z/T_θ`, as in (A.50). -/
theorem profileTilt_eq_ratio (C : ℝ) (d : TailData) (y0 η : ℝ) {x : ℝ} (hx : 0 < x) :
    profileAxialStress C d y0 (η, x) / profileAngularStress C d y0 (η, x) =
      profileTilt C d y0 (η, x) := by
  have hw : FlatCutoff.edge 4 x / x ^ 3 ≠ 0 := div_ne_zero (FlatCutoff.edge_pos 4 hx).ne'
    (pow_ne_zero 3 hx.ne')
  have hvec := congrArg Prod.snd (profileStress_factorization C d y0 (η, x))
  change profileAxialStress C d y0 (η, x) =
    (FlatCutoff.edge 4 x / x ^ 3) * (x ^ 6 * profileAxialFactor C d y0 (η, x)) at hvec
  rw [hvec, profileAngularStress_factorization]
  exact mul_div_mul_left _ _ hw

/-- The tilt vanishes at the outer edge. -/
theorem profileTilt_zero (C : ℝ) (d : TailData) (y0 η : ℝ) : profileTilt C d y0 (η, 0) = 0 := by cas

/-- The shear ratio `a = 1 - r K_r/K - 2 f'/f` of the terminal swirl `K f_o`, as in (A.56). -/
noncomputable def profileSpeed (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  1 - profileRadius y0 y.2 * profileCarrierRadial C d y0 y / profileCarrier C d y0 y -
    2 * tailShapeDeriv d (3 - y.2) / tailShape d (3 - y.2)

/-- The open set where the profile carrier is nonzero. -/
noncomputable def profileDomain (C : ℝ) (d : TailData) (y0 : ℝ) : Set (ℝ × ℝ) :=
  {y | profileCarrier C d y0 y ≠ 0}

/-- The carrier-nonzero set is open. -/
theorem profileDomain_open (C : ℝ) (d : TailData) (y0 : ℝ) :
    IsOpen (profileDomain C d y0) :=
  isOpen_ne.preimage (profileCarrier_contDiff C d y0).continuous

/-- The carrier-nonzero set contains the closed strip `[-1, 1] × ℝ`. -/
theorem profileDomain_contains_closed {C : ℝ} (hC : 0 < C) (d : TailData) (y0 : ℝ) :
    (Icc (-1 : ℝ) 1) ×ˢ (univ : Set ℝ) ⊆ profileDomain C d y0 := fun _ hy ↦
  (profileCarrier_pos hC d y0 (eta_sq_le_one hy.1)).ne'

/-- The shear ratio is smooth on the carrier-nonzero set. -/
theorem profileSpeed_contDiffOn (C : ℝ) (d : TailData) (y0 : ℝ) :
    ContDiffOn ℝ ∞ (profileSpeed C d y0) (profileDomain C d y0) := fun _ hK ↦ by
  refine (ContDiffAt.sub
      (contDiffAt_const.sub ((((profileRadius_contDiff y0).comp contDiff_snd).contDiffAt.mul
      (profileCarrierRadial_contDiff C d y0).contDiffAt).div
      (profileCarrier_contDiff C d y0).contDiffAt hK)) ?_).contDiffWithinAt
  exact ((contDiffAt_const.mul ((tailShapeDeriv_contDiff d).comp
      (contDiff_const.sub contDiff_snd)).contDiffAt).div
      ((tailShape_contDiff d).comp (contDiff_const.sub contDiff_snd)).contDiffAt
      (tailShape_pos d _).ne')

/-- At the outer edge the shear ratio exceeds two, so `a - 2 > 0` there. -/
theorem profileSpeed_zero_gt_two {C : ℝ} (hC : 0 < C) (d : TailData) (y0 : ℝ)
    {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) : 2 < profileSpeed C d y0 (η, 0) := by
  have hK := profileCarrier_pos hC d y0 (y := (η, 0)) (eta_sq_le_one hη)
  -- the extended heat profile obeys `-z H'(z) < h H(z)` for `z ≥ 0`
  have hslope (z : ℝ) (hz : 0 ≤ z) : -z * deriv (HeatProfileExtension.extension (1 + d.h)) z <
      d.h * HeatProfileExtension.extension (1 + d.h) z := by
    rcases eq_or_lt_of_le hz with he | hp
    · subst z
      simpa only [neg_zero, zero_mul, HeatProfileExtension.extension_zero
        (a := 1 + d.h) (by linarith [d.h_pos]), mul_one] using d.h_pos
    · have he := HeatProfileExtension.iteratedDeriv_extension_eq_profileJet
        (a := 1 + d.h) (by linarith [d.h_pos]) 1 hp.le
      simp only [iteratedDeriv_one] at he
      rw [he, HeatProfileExtension.extension_eq_profile _ hp.le,
        ← (RadialHeatProfile.profile_hasDerivAt (by linarith [d.h_pos]) hp).deriv]
      exact (div_lt_iff₀ (RadialHeatProfile.profile_pos (by linarith [d.h_pos]) hp.le)).mp
        (RadialHeatProfile.profile_h_logSlope_lt d.h_pos hp)
  -- the radial carrier dominates: `r K_r + K < 0`
  have hgap : profileRadius y0 0 * profileCarrierRadial C d y0 (η, 0) +
      profileCarrier C d y0 (η, 0) < 0 := by
    have hs := profileS_pos y0 0
    have hlog := hslope _ (profileZ_nonneg y0 (y := (η, 0)) (eta_sq_le_one hη))
    have hb : 2 * (RadialHeatProfile.spatialExponent (1 + d.h) *
        HeatProfileExtension.extension (1 + d.h) (profileZ y0 (η, 0)) -
        profileZ y0 (η, 0) * deriv (HeatProfileExtension.extension (1 + d.h)) (profileZ y0 (η, 0)))
            +
        HeatProfileExtension.extension (1 + d.h) (profileZ y0 (η, 0)) < 0 := by
      unfold RadialHeatProfile.spatialExponent
      nlinarith
    have hi := mul_neg_of_pos_of_neg
      (mul_pos hC (Real.rpow_pos_of_pos hs (RadialHeatProfile.spatialExponent (1 + d.h)))) hb
    convert! hi using 1
    unfold profileCarrierRadial profileCarrier
    rw [Real.rpow_sub hs, Real.rpow_one]
    cas using [profileRadius_square y0 0]
  have hdiv : profileRadius y0 0 * profileCarrierRadial C d y0 (η, 0) /
      profileCarrier C d y0 (η, 0) < -1 := (div_lt_iff₀ hK).mpr (by linarith)
  have hz : tailShapeDeriv d 3 = 0 := by
    simpa only [sub_zero, FlatCutoff.edge_zero, zero_div, zero_mul] using
      tailShapeDeriv_factorization d 0
  simp only [profileSpeed, sub_zero, hz, mul_zero, zero_div]
  linarith

/-- The cone gap `2 - (a - 2)(T_z/T_θ)²` of Proposition A.10, with the ratio replaced by the smooth
tilt. -/
noncomputable def profileConeGap (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  2 - (profileSpeed C d y0 y - 2) * profileTilt C d y0 y ^ 2

/-! ## The shear ratio as a logarithmic derivative of the profile swirl -/

/-- The terminal swirl `u_θ = K f_o` in profile coordinates. -/
noncomputable def profileAngularVelocity (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  profileCarrier C d y0 y * tailShape d (3 - y.2)

/-- The `δ`-derivative of the terminal swirl `K f_o`, by the product rule. -/
theorem profileAngularVelocity_hasDerivAt_edge (C : ℝ) (d : TailData) (y0 η x : ℝ) :
    HasDerivAt (fun u ↦ profileAngularVelocity C d y0 (η, u))
      (-(profileRadius y0 x * profileCarrierRadial C d y0 (η, x)) / 2 * tailShape d (3 - x) -
        profileCarrier C d y0 (η, x) * tailShapeDeriv d (3 - x)) x := by
  have hs := profileS_pos y0 x
  have hS : HasDerivAt (profileS y0) (-profileS y0 x) x := by cas
  have hZ : HasDerivAt (fun u ↦ profileZ y0 (η, u)) (profileZ y0 (η, x)) x := by
    convert! (hasDerivAt_const x (2 * (1 - η ^ 2))).div hS hs.ne' using 1
    unfold profileZ
    dsimp only
    cas
  -- `∂_δ K = -r K_r/2`
  have hK : HasDerivAt (fun u ↦ profileCarrier C d y0 (η, u))
      (-(profileRadius y0 x * profileCarrierRadial C d y0 (η, x)) / 2) x := by
    have hpow := hS.rpow_const (p := RadialHeatProfile.spatialExponent (1 + d.h)) (Or.inl hs.ne')
    have hH := ((HeatProfileExtension.extension_contDiff (a := 1 + d.h)
      (by linarith [d.h_pos])).differentiable (by simp) (profileZ y0 (η, x))).hasDerivAt
    have hp := (hpow.fun_mul (hH.comp x hZ)).const_mul C
    simp only [Function.comp_def] at hp
    convert! hp using 1
    · funext u
      unfold profileCarrier
      dsimp only [Function.comp_apply]
      ring
    · unfold profileCarrierRadial
      dsimp only
      rw [Real.rpow_sub hs, Real.rpow_one]
      cas using [profileRadius_square y0 x]
  have hf := (tailShape_hasDerivAt d (3 - x)).comp x
    ((hasDerivAt_const x 3).sub (hasDerivAt_id x))
  convert! hK.mul hf using 1
  dsimp only [Function.comp_apply]
  ring

/-- Since `δ = Y - 2 log r`, the shear ratio is `a = 1 + 2 ∂_δ log(K f_o)`. -/
theorem profileSpeed_eq_log_deriv {C : ℝ} (hC : 0 < C) (d : TailData) (y0 η x : ℝ)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    profileSpeed C d y0 (η, x) =
      1 + 2 * deriv (fun u ↦ profileAngularVelocity C d y0 (η, u)) x /
        profileAngularVelocity C d y0 (η, x) := by
  rw [(profileAngularVelocity_hasDerivAt_edge C d y0 η x).deriv]
  unfold profileSpeed profileAngularVelocity
  dsimp only
  field_simp [(profileCarrier_pos hC d y0 (y := (η, x)) (eta_sq_le_one hη)).ne',
    (tailShape_pos d (3 - x)).ne']
  ring

/-! ## Vanishing beyond the outer edge -/

/-- The profile stress pair vanishes for `δ ≤ 0`, beyond the outer edge. -/
theorem profileStress_of_nonpos (C : ℝ) (d : TailData) (y0 : ℝ)
    {y : ℝ × ℝ} (hy : y.2 ≤ 0) : profileStress C d y0 y = 0 := by
  rw [profileStress_factorization, FlatCutoff.edge_of_nonpos 4 hy, zero_div, zero_smul]

/-! ## The cone variables on the terminal collar -/

/-- The swirl coefficient `F = u_θ / r`. -/
noncomputable def profileSwirlCoefficient (C : ℝ) (d : TailData) (y0 : ℝ)
    (y : ℝ × ℝ) : ℝ := profileAngularVelocity C d y0 y / profileRadius y0 y.2

/-- The swirl coefficient is positive on `η ∈ [-1, 1]`. -/
theorem profileSwirlCoefficient_pos {C : ℝ} (hC : 0 < C) (d : TailData) (y0 : ℝ)
    {y : ℝ × ℝ} (hη : y.1 ∈ Icc (-1 : ℝ) 1) :
    0 < profileSwirlCoefficient C d y0 y :=
  div_pos (mul_pos (profileCarrier_pos hC d y0 (eta_sq_le_one hη)) (tailShape_pos d _))
    (profileRadius_pos y0 y.2)

/-- The cone variable `P_c = a + T_θ/F`, from the proof of Proposition A.10. -/
noncomputable def profileP (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  profileSpeed C d y0 y + profileAngularStress C d y0 y / profileSwirlCoefficient C d y0 y

/-- The cone variable `J_c = T_z/F`, from the proof of Proposition A.10. -/
noncomputable def profileJ (C : ℝ) (d : TailData) (y0 : ℝ) (y : ℝ × ℝ) : ℝ :=
  profileAxialStress C d y0 y / profileSwirlCoefficient C d y0 y

end NavierStokes.TerminalEdgeFactor
