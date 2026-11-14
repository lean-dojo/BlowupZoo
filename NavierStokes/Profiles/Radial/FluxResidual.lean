/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Axis.Regularity.Axisymmetric.Residual
import NavierStokes.Profiles.Axis.Regularity.Axisymmetric.LocalResidual
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Radial flux coordinates for the axisymmetric residual

Section 4.1 writes the axisymmetric residual in the similarity variable `s = r²/2` and the radial
flux `V = r u_r`. The convention in `AxisymmetricResidual` is `u_r = -r B`, hence `B = -V/(2s)`.
The first and second derivatives of this quotient are computed, and `2s` times the radial
residual is `fluxResidual` (`residualRadial_radialB`). All derivatives are Fréchet derivatives
at a point with `s > 0`.

## Main definitions

* `radialB`: the radial coefficient `B = -V/(2s)` of the flux `V`.
* `fluxResidual`: the radial momentum residual written in the flux `V`.

## Main results

* `partialS_radialB`, `partialS_partialS_radialB`: the `s` derivatives of `B`.
* `residualRadial_radialB`: `2s` times the radial residual is `fluxResidual`.
-/

namespace NavierStokes.RadialFluxResidual

noncomputable section

open ProblemStatement AxisymmetricFields AxisymmetricResidual Filter
open scoped BigOperators ContDiff Topology

/-- The radial coefficient `B = -V/(2s)` of the flux `V = r u_r`. -/
noncomputable def radialB (V : Profile) : Profile :=
  fun p ↦ -V p / (2 * p.2.1)

/-- The coordinate `s` of a profile point as a continuous linear map. -/
private noncomputable def sProjection : ProfilePoint →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The `s` projection of a profile point. -/
@[simp] private theorem sProjection_apply (p : ProfilePoint) : sProjection p = p.2.1 := rfl

/-- `B` is as smooth as `V` wherever `s ≠ 0`. -/
theorem contDiffAt_radialB {V : Profile} {p : ProfilePoint} {n : WithTop ℕ∞}
    (hV : ContDiffAt ℝ n V p) (hs : p.2.1 ≠ 0) :
    ContDiffAt ℝ n (radialB V) p :=
  hV.neg.div (contDiffAt_const.mul sProjection.contDiff.contDiffAt)
    (mul_ne_zero (by norm_num) hs)

/-- The quotient rule for `B = -V/(2s)`. -/
private theorem fderiv_radialB_apply {V : Profile} {p : ProfilePoint}
    (hV : DifferentiableAt ℝ V p) (hs : p.2.1 ≠ 0) (v : ProfilePoint) :
    fderiv ℝ (radialB V) p v =
      -fderiv ℝ V p v / (2 * p.2.1) + V p * v.2.1 / (2 * p.2.1 ^ 2) := by
  have hi := (hasDerivAt_inv (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hs)).comp_hasFDerivAt p
    (sProjection.hasFDerivAt.const_mul 2)
  have hb := hV.hasFDerivAt.neg.fun_mul hi
  simp only [Function.comp_def, Pi.neg_apply] at hb
  change fderiv ℝ (fun q ↦ -V q * (2 * sProjection q)⁻¹) p v = _
  rw [hb.fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, _root_.neg_apply,
    sProjection_apply, smul_eq_mul]
  field_simp [hs]; ring

/-- `B` is differentiable wherever `V` is and `s ≠ 0`. -/
private theorem differentiableAt_radialB {V : Profile} {p : ProfilePoint}
    (hV : DifferentiableAt ℝ V p) (hs : p.2.1 ≠ 0) :
    DifferentiableAt ℝ (radialB V) p := by
  have hi := (hasDerivAt_inv (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hs)).comp_hasFDerivAt p
    (sProjection.hasFDerivAt.const_mul 2)
  exact hV.neg.mul hi.differentiableAt

/-- The axial derivative commutes with `V ↦ B`. -/
private theorem partialZ_radialB {V : Profile} {p : ProfilePoint}
    (hV : DifferentiableAt ℝ V p) (hs : p.2.1 ≠ 0) :
    partialZ (radialB V) p = radialB (partialZ V) p := by
  rw [partialZ, fderiv_radialB_apply hV hs]
  simp [radialB, partialZ]

/-- The `s` derivative of `B` by the quotient rule. -/
private theorem partialS_radialB_explicit {V : Profile} {p : ProfilePoint}
    (hV : DifferentiableAt ℝ V p) (hs : p.2.1 ≠ 0) :
    partialS (radialB V) p =
      -partialS V p / (2 * p.2.1) + V p / (2 * p.2.1 ^ 2) := by
  rw [partialS, fderiv_radialB_apply hV hs]
  simp [partialS]

/-- The `s` derivative of `B` is `B(∂_s V) + 2 B(B V)`. -/
private theorem partialS_radialB {V : Profile} {p : ProfilePoint}
    (hV : DifferentiableAt ℝ V p) (hs : p.2.1 ≠ 0) :
    partialS (radialB V) p =
      radialB (partialS V) p + 2 * radialB (radialB V) p := by
  rw [partialS_radialB_explicit hV hs]
  unfold radialB
  field_simp [hs]

/-- The `s` derivative of a `C²` profile is differentiable. -/
private theorem differentiableAt_partialS {V : Profile} {p : ProfilePoint}
    (hV : ContDiffAt ℝ 2 V p) : DifferentiableAt ℝ (partialS V) p :=
  (((hV.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiffAt_const).differentiableAt (by norm_num))

/-- The axial derivative of a `C²` profile is differentiable. -/
private theorem differentiableAt_partialZ {V : Profile} {p : ProfilePoint}
    (hV : ContDiffAt ℝ 2 V p) : DifferentiableAt ℝ (partialZ V) p :=
  (((hV.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiffAt_const).differentiableAt (by norm_num))

/-- The second `s` derivative of `B`. -/
private theorem partialS_partialS_radialB {V : Profile} {p : ProfilePoint}
    (hV : ContDiffAt ℝ 2 V p) (hs : p.2.1 ≠ 0) :
    partialS (partialS (radialB V)) p =
      -partialS (partialS V) p / (2 * p.2.1) +
        partialS V p / p.2.1 ^ 2 - V p / p.2.1 ^ 3 := by
  have hd := hV.differentiableAt (by norm_num)
  have hds := differentiableAt_partialS hV
  have hdb := differentiableAt_radialB hd hs
  have hdbs := differentiableAt_radialB hds hs
  have hdbb := differentiableAt_radialB hdb hs
  have he : partialS (radialB V) =ᶠ[𝓝 p]
      (fun q ↦ radialB (partialS V) q + 2 * radialB (radialB V) q) := by
    filter_upwards [hV.eventually (by norm_num),
      sProjection.continuous.continuousAt.eventually_ne hs] with q hq hsq
    exact partialS_radialB (hq.differentiableAt (by norm_num)) hsq
  change fderiv ℝ (partialS (radialB V)) p (0, (1, 0)) = _
  rw [he.fderiv_eq, fderiv_fun_add hdbs (hdbb.const_mul 2), fderiv_const_mul hdbb]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  change partialS (radialB (partialS V)) p +
    2 * partialS (radialB (radialB V)) p = _
  rw [partialS_radialB hds hs, partialS_radialB hdb hs]
  simp only [radialB]
  rw [partialS_radialB_explicit hd hs]
  field_simp [hs]; ring

/-- The radial momentum residual written in the flux `V`, the swirl `F`, the axial velocity `U` and
the pressure `P`. -/
noncomputable def fluxResidual (V F U P : Profile) (p : ProfilePoint) : ℝ :=
  partialT V p + V p * (partialS V p - V p / (2 * p.2.1)) + U p * partialZ V p -
    2 * p.2.1 * partialS (partialS V) p - partialZ (partialZ V) p +
      2 * p.2.1 * (partialS P p - (F p) ^ 2)

/-- The radial residual coefficient in `AxisymmetricResidual` multiplies
`(x₀,x₁,0)`. Thus its product with `2s=r²` is `r` times the cylindrical
radial residual, with the positive sign in this identity. -/
theorem residualRadial_radialB {V : Profile} (F U P : Profile) {p : ProfilePoint}
    (hV : ContDiffAt ℝ 2 V p) (hs : 0 < p.2.1) :
    2 * p.2.1 * residualRadial (radialB V) F U P p = fluxResidual V F U P p := by
  have laplaceWeighted_radialB {V : Profile} {p : ProfilePoint}
      (hV : ContDiffAt ℝ 2 V p) (hs : p.2.1 ≠ 0) :
      laplaceWeighted (radialB V) p =
        -partialS (partialS V) p - partialZ (partialZ V) p / (2 * p.2.1) := by
    have partialZ_partialZ_radialB {V : Profile} {p : ProfilePoint}
        (hV : ContDiffAt ℝ 2 V p) (hs : p.2.1 ≠ 0) :
        partialZ (partialZ (radialB V)) p = radialB (partialZ (partialZ V)) p := by
      have he : partialZ (radialB V) =ᶠ[𝓝 p] radialB (partialZ V) := by
        filter_upwards [hV.eventually (by norm_num),
          sProjection.continuous.continuousAt.eventually_ne hs] with q hq hsq
        exact partialZ_radialB (hq.differentiableAt (by norm_num)) hsq
      change fderiv ℝ (partialZ (radialB V)) p (0, (0, 1)) = _
      rw [he.fderiv_eq]
      exact partialZ_radialB (differentiableAt_partialZ hV) hs
    have hd := hV.differentiableAt (by norm_num)
    unfold laplaceWeighted
    rw [partialS_partialS_radialB hV hs, partialS_radialB_explicit hd hs,
      partialZ_partialZ_radialB hV hs]
    unfold radialB
    field_simp [hs]; ring
  have partialT_radialB {V : Profile} {p : ProfilePoint}
      (hV : DifferentiableAt ℝ V p) (hs : p.2.1 ≠ 0) :
      partialT (radialB V) p = radialB (partialT V) p := by
    rw [partialT, fderiv_radialB_apply hV hs]
    simp [radialB, partialT]
  have hne := ne_of_gt hs
  have hd := hV.differentiableAt (by norm_num)
  unfold residualRadial advectionRadial
  rw [partialT_radialB hd hne, partialS_radialB_explicit hd hne,
    partialZ_radialB hd hne, laplaceWeighted_radialB hV hne]
  unfold fluxResidual radialB
  field_simp [hne]; ring

end

end NavierStokes.RadialFluxResidual
