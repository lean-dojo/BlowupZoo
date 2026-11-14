/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Axis.Regularity.Axisymmetric.Residual
import PDE.FDeriv.Calculus

/-!
# Local Cartesian residual formulas for axisymmetric profiles

These are pointwise versions of the residual formulas of Section 4.1 in
`AxisymmetricResidual`, with velocity `(-(x₀ B + x₁ F), x₀ F - x₁ B, U)`
written in the variable `s` of (4.1). Each formula needs regularity of the
profiles only at the evaluated profile point. The second derivative
formulas use equality of germs of first derivatives, so they put no
condition on other profile points such as the axis. The last theorem gives
the Navier-Stokes residual through the three profile coefficients.
The coordinate derivative and Laplacian rules are LeanPDE's `partialDeriv` and `laplacian`
lemmas from `PDE.FDeriv.Calculus`.

## Main results

* `advection_velocity`, `spatialLaplacian_velocity`, `temporalDerivative_velocity`:
  the terms of the residual at one point.
* `navierStokesResidual_velocity`: the Navier-Stokes residual through the profiles.
-/

noncomputable section

namespace NavierStokes.LocalAxisymmetricResidual

open PDE (partialDeriv laplacian)
open ProblemStatement Filter
open AxisymmetricFields (Profile ProfilePoint profilePoint partialS partialZ radialEnergy
  projection hasFDerivAt_profile_composition profileDerivative_apply contDiff_profilePoint_slice)
open AxisymmetricResidual PDE
open scoped BigOperators ContDiff Topology

/-- The Laplacian of a packed field is the packed scalar Laplacians. -/
private theorem laplacian_pack {a b c : ℝ^3 → ℝ} {x : ℝ^3}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) (hc : ContDiffAt ℝ 2 c x) :
    laplacian (fun y ↦ pack (a y) (b y) (c y)) x =
      pack (laplacian a x) (laplacian b x) (laplacian c x) := by
  have hterm (i : Fin 3) :
      (∂[i] fun y ↦ ∂[i] (fun z ↦ pack (a z) (b z) (c z)) y) x =
      pack ((∂[i] fun y ↦ ∂[i] a y) x) ((∂[i] fun y ↦ ∂[i] b y) x)
        ((∂[i] fun y ↦ ∂[i] c y) x) := by
    have heq : (fun y ↦ ∂[i] (fun z ↦ pack (a z) (b z) (c z)) y) =ᶠ[𝓝 x]
        (fun y ↦ pack (∂[i] a y) (∂[i] b y) (∂[i] c y)) := by
      filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num),
        hc.eventually (by norm_num)] with y hay hby hcy
      exact fderiv_pack_apply (hay.differentiableAt (by norm_num))
        (hby.differentiableAt (by norm_num)) (hcy.differentiableAt (by norm_num)) _
    rw [partialDeriv, heq.fderiv_eq]
    exact fderiv_pack_apply ((contDiffAt_partialDeriv 1 ha i).differentiableAt (by norm_num))
      ((contDiffAt_partialDeriv 1 hb i).differentiableAt (by norm_num))
      ((contDiffAt_partialDeriv 1 hc i).differentiableAt (by norm_num)) _
  unfold laplacian
  simp_rw [hterm]
  simp only [pack, Finset.sum_add_distrib, ← Finset.sum_smul]

/-- The lift of a profile is `C^n` at `x` when the profile is `C^n` at the profile point. -/
private theorem contDiffAt_lift {G : Profile} {t : ℝ} {x : ℝ^3} {n : WithTop ℕ∞}
    (hG : ContDiffAt ℝ n G (profilePoint t x)) : ContDiffAt ℝ n (lift G t) x :=
  hG.comp x (contDiff_profilePoint_slice t).contDiffAt

/-- The derivative of the lift in direction `v` is `(x₀ v₀ + x₁ v₁) ∂_s G + v₂ ∂_z G`. -/
private theorem fderiv_lift_apply {G : Profile} {t : ℝ} {x : ℝ^3}
    (hG : DifferentiableAt ℝ G (profilePoint t x)) (v : ℝ^3) :
    fderiv ℝ (lift G t) x v =
      (x 0 * v 0 + x 1 * v 1) * partialS G (profilePoint t x) +
        v 2 * partialZ G (profilePoint t x) := by
  change (fderiv ℝ (fun y ↦ G (profilePoint t y)) x) v = _
  rw [(hasFDerivAt_profile_composition G t x hG).fderiv]
  exact profileDerivative_apply G t x v

/-- A horizontal derivative of the lift is `x_i ∂_s G`. -/
private theorem partialDeriv_lift_horizontal {G : Profile} {t : ℝ} {x : ℝ^3}
    (hG : DifferentiableAt ℝ G (profilePoint t x)) {i : Fin 3} (hi : i ≠ 2) :
    ∂[i] (lift G t) x = x i * lift (partialS G) t x := by
  rw [partialDeriv, fderiv_lift_apply hG]
  fin_cases i <;> simp_all [lift]

/-- The scalar Laplacian of the lift is `laplaceScalar G` at the profile point. -/
private theorem scalarLaplacian_lift {G : Profile} {t : ℝ} {x : ℝ^3}
    (hG : ContDiffAt ℝ 2 G (profilePoint t x)) :
    laplacian (lift G t) x = laplaceScalar G (profilePoint t x) := by
  have hs : DifferentiableAt ℝ (partialS G) (profilePoint t x) :=
    (((hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        (by norm_num))
  have hz : DifferentiableAt ℝ (partialZ G) (profilePoint t x) :=
    (((hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        (by norm_num))
  have hls : DifferentiableAt ℝ (lift (partialS G) t) x :=
    (hasFDerivAt_profile_composition (partialS G) t x hs).differentiableAt
  have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 G (profilePoint t y) :=
    (contDiff_profilePoint_slice t (n := 0)).continuous.continuousAt
      (hG.eventually (by norm_num))
  have he0 : (fun y ↦ ∂[0] (lift G t) y) =ᶠ[𝓝 x] fun y ↦ y 0 * lift (partialS G) t y := by
    filter_upwards [hnear] with y hy
    exact partialDeriv_lift_horizontal (hy.differentiableAt (by norm_num)) (by decide)
  have he1 : (fun y ↦ ∂[1] (lift G t) y) =ᶠ[𝓝 x] fun y ↦ y 1 * lift (partialS G) t y := by
    filter_upwards [hnear] with y hy
    exact partialDeriv_lift_horizontal (hy.differentiableAt (by norm_num)) (by decide)
  have he2 : (fun y ↦ ∂[2] (lift G t) y) =ᶠ[𝓝 x] lift (partialZ G) t := by
    filter_upwards [hnear] with y hy
    rw [partialDeriv, fderiv_lift_apply (hy.differentiableAt (by norm_num))]
    simp [lift]
  rw [laplacian, Fin.sum_univ_three, partialDeriv_congr_nhds 0 he0, partialDeriv_congr_nhds 1 he1,
    partialDeriv_congr_nhds 2 he2,
    partialDeriv_mul (f := fun y ↦ y 0) (projection 0).differentiableAt hls,
    partialDeriv_mul (f := fun y ↦ y 1) (projection 1).differentiableAt hls, partialDeriv_coord,
    partialDeriv_coord, partialDeriv_lift_horizontal hs (i := 0) (by decide),
    partialDeriv_lift_horizontal hs (i := 1) (by decide), partialDeriv, fderiv_lift_apply hz]
  simp [lift, laplaceScalar, profilePoint, radialEnergy]
  ring

/-- For a horizontal coordinate, the scalar Laplacian of `y_i G` is `x_i laplaceWeighted G`. -/
private theorem scalarLaplacian_weighted {G : Profile} {t : ℝ} {x : ℝ^3}
    (hG : ContDiffAt ℝ 2 G (profilePoint t x)) (i : Fin 3) (hi : i ≠ 2) :
    laplacian (fun y ↦ y i * lift G t y) x = x i * laplaceWeighted G (profilePoint t x) := by
  rw [laplacian_coordinate_mul i _ x (contDiffAt_lift hG), scalarLaplacian_lift hG,
    partialDeriv_lift_horizontal (hG.differentiableAt (by norm_num)) hi]
  unfold lift laplaceScalar laplaceWeighted
  ring

/-- The advection term of the axisymmetric velocity in terms of the three profile coefficients. -/
private theorem advection_velocity {B F U : Profile} {t : ℝ} {x : ℝ^3}
    (hB : DifferentiableAt ℝ B (profilePoint t x))
    (hF : DifferentiableAt ℝ F (profilePoint t x))
    (hU : DifferentiableAt ℝ U (profilePoint t x)) :
    advection (velocity B F U) t x =
      pack (x 0 * advectionRadial B F U (profilePoint t x) +
        x 1 * advectionAngular B F U (profilePoint t x))
      (x 1 * advectionRadial B F U (profilePoint t x) -
        x 0 * advectionAngular B F U (profilePoint t x))
      (advectionAxial B U (profilePoint t x)) := by
  change (fderiv ℝ (fun y ↦ velocity B F U (t, y)) x) (velocity B F U (t, x)) = _
  have hb := hasFDerivAt_profile_composition B t x hB
  have hf := hasFDerivAt_profile_composition F t x hF
  have hu := hasFDerivAt_profile_composition U t x hU
  have hv : HasFDerivAt (fun y ↦ velocity B F U (t, y)) (velocityJacobian B F U t x) x :=
    hasFDerivAt_pack
      ((((projection 0).hasFDerivAt.mul hb).add ((projection 1).hasFDerivAt.mul hf)).neg)
      (((projection 0).hasFDerivAt.mul hf).sub ((projection 1).hasFDerivAt.mul hb)) hu
  rw [hv.fderiv]
  simp only [velocityJacobian, packDerivative_apply]
  ext i
  fin_cases i <;> simp [profileDerivative_apply, velocity, componentX, componentY, lift,
    advectionRadial, advectionAngular, advectionAxial, profilePoint, radialEnergy,
    pack, coordinateVector] <;> ring

/-- The physical vector Laplacian is local in all three profiles. In
particular this applies to a radial quotient at any point where it is C². -/
private theorem spatialLaplacian_velocity {B F U : Profile} {t : ℝ} {x : ℝ^3}
    (hB : ContDiffAt ℝ 2 B (profilePoint t x))
    (hF : ContDiffAt ℝ 2 F (profilePoint t x))
    (hU : ContDiffAt ℝ 2 U (profilePoint t x)) :
    spatialLaplacian (velocity B F U) t x =
      pack (-x 0 * laplaceWeighted B (profilePoint t x) -
        x 1 * laplaceWeighted F (profilePoint t x))
      (-x 1 * laplaceWeighted B (profilePoint t x) +
        x 0 * laplaceWeighted F (profilePoint t x))
      (laplaceScalar U (profilePoint t x)) := by
  have hb := contDiffAt_lift hB
  have hf := contDiffAt_lift hF
  have hu := contDiffAt_lift hU
  have h0b : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ y 0 * lift B t y) x :=
    (projection 0).contDiff.contDiffAt.mul hb
  have h1b : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ y 1 * lift B t y) x :=
    (projection 1).contDiff.contDiffAt.mul hb
  have h0f : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ y 0 * lift F t y) x :=
    (projection 0).contDiff.contDiffAt.mul hf
  have h1f : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ y 1 * lift F t y) x :=
    (projection 1).contDiff.contDiffAt.mul hf
  have hx : ContDiffAt ℝ 2 (componentX B F t) x := (h0b.add h1f).neg
  have hy : ContDiffAt ℝ 2 (componentY B F t) x := h0f.sub h1b
  change laplacian (fun y ↦ pack (componentX B F t y) (componentY B F t y)
    (lift U t y)) x = _
  rw [laplacian_pack hx hy hu,
    show componentX B F t = -fun y ↦ y 0 * lift B t y + y 1 * lift F t y from rfl]
  unfold componentY
  rw [laplacian_neg, laplacian_add _ _ x h0b h1f, laplacian_sub _ _ x h0f h1b,
    scalarLaplacian_weighted hB 0 (by decide), scalarLaplacian_weighted hF 1 (by decide),
    scalarLaplacian_weighted hF 0 (by decide), scalarLaplacian_weighted hB 1 (by decide),
    scalarLaplacian_lift hU]
  ext i
  fin_cases i <;> simp [pack, coordinateVector] <;> ring

/-- The pressure gradient of a lifted pressure is `(x₀ ∂_s P, x₁ ∂_s P, ∂_z P)`. -/
private theorem pressureGradient_pressure {P : Profile} {t : ℝ} {x : ℝ^3}
    (hP : DifferentiableAt ℝ P (profilePoint t x)) :
    pressureGradient (pressure P) t x =
      pack (x 0 * partialS P (profilePoint t x)) (x 1 * partialS P (profilePoint t x))
        (partialZ P (profilePoint t x)) := by
  change (∑ i : Fin 3, fderiv ℝ (lift P t) x (coordinateVector i) • coordinateVector i) = _
  simp_rw [fderiv_lift_apply hP]
  rw [Fin.sum_univ_three]
  simp [pack, coordinateVector]

/-- The time derivative of the axisymmetric velocity in terms of the profile time derivatives.
Joint profile differentiability at the evaluated point is enough. -/
private theorem temporalDerivative_velocity {B F U : Profile} {t : ℝ} {x : ℝ^3}
    (hB : DifferentiableAt ℝ B (profilePoint t x))
    (hF : DifferentiableAt ℝ F (profilePoint t x))
    (hU : DifferentiableAt ℝ U (profilePoint t x)) :
    temporalDerivative (velocity B F U) t x =
      pack (-x 0 * partialT B (profilePoint t x) - x 1 * partialT F (profilePoint t x))
        (-x 1 * partialT B (profilePoint t x) + x 0 * partialT F (profilePoint t x))
        (partialT U (profilePoint t x)) := by
  have hp : HasFDerivAt (fun s ↦ profilePoint s x) timeProfileJacobian t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const (radialEnergy x, x 2) t)
  have hl {G : Profile} (hG : DifferentiableAt ℝ G (profilePoint t x)) :
      HasFDerivAt (fun s ↦ lift G s x) (timeProfileDerivative G (profilePoint t x)) t :=
    hG.hasFDerivAt.comp t hp
  have hb := hl hB
  have hf := hl hF
  have hu := hl hU
  have hv := hasFDerivAt_pack (((hb.const_mul (x 0)).fun_add (hf.const_mul (x 1))).fun_neg)
    ((hf.const_mul (x 0)).fun_sub (hb.const_mul (x 1))) hu
  change (fderiv ℝ (fun s ↦ pack (-(x 0 * lift B s x + x 1 * lift F s x))
    (x 0 * lift F s x - x 1 * lift B s x) (lift U s x)) t) 1 = _
  rw [hv.fderiv]
  simp only [Fin.isValue, neg_add_rev, packDerivative_apply, add_apply, neg_apply, smul_apply,
    timeProfileDerivative_one, smul_eq_mul, sub_apply, neg_mul]
  ext i
  fin_cases i <;> simp [pack, coordinateVector] <;> ring

/-- The exact physical residual at viscosity one, from regularity only at
the evaluated joint profile point. No regularity hypothesis on the slices
occurs. This does not assert that a radial quotient is smooth
at a point where its denominator vanishes. -/
theorem navierStokesResidual_velocity {B F U P : Profile} {t : ℝ} {x : ℝ^3}
    (hB : ContDiffAt ℝ 2 B (profilePoint t x))
    (hF : ContDiffAt ℝ 2 F (profilePoint t x))
    (hU : ContDiffAt ℝ 2 U (profilePoint t x))
    (hP : DifferentiableAt ℝ P (profilePoint t x)) :
    navierStokesResidual (velocity B F U) (pressure P) t x =
      pack (x 0 * residualRadial B F U P (profilePoint t x) +
        x 1 * residualAngular B F U (profilePoint t x))
      (x 1 * residualRadial B F U P (profilePoint t x) -
        x 0 * residualAngular B F U (profilePoint t x))
      (residualAxial B U P (profilePoint t x)) := by
  have hb := hB.differentiableAt (by norm_num)
  have hf := hF.differentiableAt (by norm_num)
  have hu := hU.differentiableAt (by norm_num)
  unfold navierStokesResidual
  rw [temporalDerivative_velocity hb hf hu, advection_velocity hb hf hu,
    spatialLaplacian_velocity hB hF hU, pressureGradient_pressure hP]
  ext i
  fin_cases i <;> simp [pack, coordinateVector,
    residualRadial, residualAngular, residualAxial] <;> ring

end NavierStokes.LocalAxisymmetricResidual
