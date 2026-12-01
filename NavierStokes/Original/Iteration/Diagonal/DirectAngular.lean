/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Diagonal.Solenoidal
import NavierStokes.Profiles.Axis.Regularity.Axisymmetric.Residual
import NavierStokes.Waves.Physical.Sum
import NavierStokes.Original.Mean.Gauge.Potential.VariableMean
import NavierStokes.Profiles.Residual.Stress.Calculus
import NavierStokes.Iteration.Localization.Spacetime.Spatial
import NavierStokes.Original.Iteration.Endpoint.OffplaneCorrectionExtensions
import NavierStokes.Original.Mean.Local.RankDefect
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Direct angular means in the physical diagonal

In Step 1 of the proof of Proposition 9.9 the representatives of each stage
include direct angular means `B_j = b_j e_θ` with `∂_θ b_j = 0`. They
stay direct fields instead of curls of axial primitives.
Axisymmetry gives their zero divergence, multiplication by a function of
`q` preserves it, and vanishing inside a moving positive inner radius
removes the coordinate singularity on the axis. The cut angular sums are
then smooth and divergence free, and `MixedDiagonalResidual.velocity`
adds them to the curl sum of `SolenoidalDiagonal`.

## Main definitions

* `angularField`: the angular velocity `b e_θ` of a scalar.
* `AngularData`: an angular scalar vanishing below a positive inner radius.
* `angularSum`: the cut sum of angular fields.

## Main results

* `field_smoothAt`: the angular field is smooth.
* `angularSum_divergence`: the angular sum is divergence free on the physical domain.
* `angularSum_axis`: the angular sum vanishes on the axis.
* `spatialCut_angularSum_divergence`: the spatially localized sum is divergence free.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Step 1: the direct angular fields `B_j = b_j e_θ` and their zero
  divergence; the proof of Lemma 5.4, Step 2.
-/

noncomputable section

namespace NavierStokes.DirectAngularDiagonal

open AnnularEndpoint (radius radius_nonneg radius_continuous)

open Set Function Filter ProblemStatement
open scoped Topology ContDiff BigOperators

/-- Slow coordinates `(t, z)`. -/
abbrev Slow := ℝ × ℝ
/-- Cylindrical coordinates `(t, (r, z))`. -/
abbrev CylPoint := ℝ × (ℝ × ℝ)
/-- Scalar coefficients in cylindrical coordinates. -/
abbrev Coefficient := CylPoint → ℝ

/-- The slow coordinates `(t, z)` of a space-time point. -/
noncomputable def slowPoint (w : SpaceTime) : Slow := (w.1, w.2 2)

/-- The cylindrical coordinates `(t, (r, z))` of a space-time point. -/
noncomputable def cylPoint (w : SpaceTime) : CylPoint := (w.1, (radius w, w.2 2))

/-- The slow coordinates of a cylindrical point. -/
noncomputable def slowOfCyl (p : CylPoint) : Slow := (p.1, p.2.2)

/-- Space-time points whose slow coordinates lie in `U`. -/
noncomputable def physicalDomain (U : Set Slow) : Set SpaceTime := slowPoint ⁻¹' U

/-- Cylindrical points with slow coordinates in `U` and positive radius. -/
noncomputable def positiveDomain (U : Set Slow) : Set CylPoint :=
  {p | slowOfCyl p ∈ U ∧ 0 < p.2.1}

/-- The slow projection is smooth. -/
theorem slowPoint_smooth : ContDiff ℝ ∞ slowPoint :=
  contDiff_fst.prodMk ((AxisymmetricFields.projection 2).contDiff.comp contDiff_snd)

/-- The physical domain over an open slow set is open. -/
private theorem physicalDomain_open {U : Set Slow} (hU : IsOpen U) : IsOpen (physicalDomain U) :=
  hU.preimage slowPoint_smooth.continuous

/-- A coefficient whose composite with the cylindrical coordinates is smooth on the physical domain
is smooth on the positive domain: there it is that composite along the linear embedding
`(t, (r, z)) ↦ (t, r e₀ + z e₂)`, whose cylindrical coordinates are `(t, (r, z))` for `r > 0`. -/
private theorem contDiffOn_positiveDomain {U : Set Slow} {q : Coefficient}
    (hqp : ContDiffOn ℝ ∞ (fun x ↦ q (cylPoint x)) (physicalDomain U)) :
    ContDiffOn ℝ ∞ q (positiveDomain U) := by
  have hι : ContDiff ℝ ∞ fun p : CylPoint ↦
      ((p.1, p.2.1 • coordinateVector 0 + p.2.2 • coordinateVector 2) : SpaceTime) :=
    contDiff_fst.prodMk ((contDiff_snd.fst.smul contDiff_const).add
      (contDiff_snd.snd.smul contDiff_const))
  have hcyl (p : CylPoint) (hp : 0 < p.2.1) :
      cylPoint (p.1, p.2.1 • coordinateVector 0 + p.2.2 • coordinateVector 2) = p := by
    simp [cylPoint, radius, PolarCharts.radius, coordinateVector, Real.sqrt_sq hp.le]
  refine (hqp.comp (hι.contDiffOn (s := positiveDomain U)) fun p hp ↦ ?_).congr fun p hp ↦ ?_
  · simpa [physicalDomain, slowPoint, slowOfCyl, coordinateVector] using hp.1
  · exact congrArg q (hcyl p hp.2).symm

/-- Cylindrical coordinates of a profile point `(t, (s, z))` with `s = r²/2`. -/
noncomputable def profileToCyl (p : AxisymmetricFields.ProfilePoint) : CylPoint :=
  (p.1, (Real.sqrt (2 * p.2.1), p.2.2))

/-- The angular rate `b / r` as a function of profile coordinates. -/
noncomputable def rate (b : Coefficient) (p : AxisymmetricFields.ProfilePoint) : ℝ :=
  b (profileToCyl p) / Real.sqrt (2 * p.2.1)

/-- Angular velocity with physical tangential magnitude `b`. -/
noncomputable def angularField (b : Coefficient) (w : SpaceTime) : ℝ^3 :=
  (-w.2 1 / radius w * b (cylPoint w)) • coordinateVector 0 +
    (w.2 0 / radius w * b (cylPoint w)) • coordinateVector 1

/-- The rotation field `F · (-y, x, 0)` of an axisymmetric profile `F`. -/
noncomputable def rotationField (F : AxisymmetricFields.Profile) (w : SpaceTime) : ℝ^3 :=
  AxisymmetricResidual.pack (-w.2 1 * F (AxisymmetricFields.profilePoint w.1 w.2))
    (w.2 0 * F (AxisymmetricFields.profilePoint w.1 w.2)) 0

/-- Profile coordinates of a space-time point convert back to its cylindrical coordinates. -/
private theorem profileToCyl_profilePoint (w : SpaceTime) :
    profileToCyl (AxisymmetricFields.profilePoint w.1 w.2) = cylPoint w := by
  have he : 2 * AxisymmetricFields.radialEnergy w.2 = w.2 0 ^ 2 + w.2 1 ^ 2 := by
    unfold AxisymmetricFields.radialEnergy
    ring
  simp only [profileToCyl, AxisymmetricFields.profilePoint, he, cylPoint, radius,
    PolarCharts.radius, PhysicalGraphBounds.radialProjection_apply]

/-- The angular field of `b` is the rotation field of the rate `b / r`. -/
private theorem angularField_eq_rotationField (b : Coefficient) :
    angularField b = rotationField (rate b) := by
  funext w
  have hr : Real.sqrt (2 * AxisymmetricFields.radialEnergy w.2) = radius w :=
    congrArg (fun p : CylPoint ↦ p.2.1) (profileToCyl_profilePoint w)
  simp only [angularField, rotationField, rate]
  rw [profileToCyl_profilePoint]
  simp only [AxisymmetricFields.profilePoint, hr, AxisymmetricResidual.pack, zero_smul, add_zero]
  congr 1 <;> congr 1 <;> ring

/-- The angular rate is smooth off the axis where the coefficient is smooth. -/
private theorem rate_smoothAt {U : Set Slow} (hU : IsOpen U) {b : Coefficient}
    (hb : ContDiffOn ℝ ∞ b (positiveDomain U)) {w : SpaceTime}
    (hw : w ∈ physicalDomain U) (hr : 0 < radius w) :
    ContDiffAt ℝ ∞ (rate b) (AxisymmetricFields.profilePoint w.1 w.2) := by
  have he : 2 * AxisymmetricFields.radialEnergy w.2 = w.2 0 ^ 2 + w.2 1 ^ 2 := by
    unfold AxisymmetricFields.radialEnergy
    ring
  have hpos : 0 < 2 * AxisymmetricFields.radialEnergy w.2 := by
    rw [he]
    exact Real.sqrt_pos.mp hr
  have hs : ContDiffAt ℝ ∞ (fun p : AxisymmetricFields.ProfilePoint ↦ Real.sqrt (2 * p.2.1))
      (AxisymmetricFields.profilePoint w.1 w.2) :=
    (contDiffAt_const.mul contDiffAt_snd.fst).sqrt hpos.ne'
  have hp : profileToCyl (AxisymmetricFields.profilePoint w.1 w.2) ∈ positiveDomain U := by
    rw [profileToCyl_profilePoint]
    exact ⟨hw, hr⟩
  have hb' := hb.contDiffAt ((show IsOpen (positiveDomain U) from
    (hU.preimage (continuous_fst.prodMk continuous_snd.snd)).inter
      (isOpen_lt continuous_const continuous_snd.fst)).mem_nhds hp)
  exact (hb'.comp _ (contDiffAt_fst.prodMk (hs.prodMk contDiffAt_snd.snd))).div hs
    (Real.sqrt_pos.mpr hpos).ne'

/-- An angular scalar, smooth on the positive domain over `U`, that vanishes below a positive
inner radius. The inner radius depends continuously on the slow point and may shrink as the
physical terminal point is approached. -/
structure AngularData (U : Set Slow) where
  /-- The angular scalar. -/
  scalar : Coefficient
  /-- The angular scalar is smooth on the positive radial domain. -/
  smooth : ContDiffOn ℝ ∞ scalar (positiveDomain U)
  /-- The inner support radius at each slow point. -/
  inner : Slow → ℝ
  /-- The inner support radius depends continuously on the slow parameter. -/
  inner_continuous : ContinuousOn inner U
  /-- The inner support radius is positive throughout the slow region. -/
  inner_pos : ∀ s ∈ U, 0 < inner s
  /-- The angular scalar vanishes at nonnegative radius strictly below the inner support radius. -/
  vanishes : ∀ p, slowOfCyl p ∈ U → 0 ≤ p.2.1 → p.2.1 < inner (slowOfCyl p) → scalar p = 0

namespace AngularData

variable {U : Set Slow} (D : AngularData U)

/-- Inside the inner radius the angular field vanishes on a neighborhood. -/
theorem field_zero_germ (hU : IsOpen U) {w : SpaceTime} (hw : w ∈ physicalDomain U)
    (hr : radius w < D.inner (slowPoint w)) :
    angularField D.scalar =ᶠ[𝓝 w] fun _ ↦ 0 := by
  have hi : ContinuousAt (fun y ↦ D.inner (slowPoint y)) w :=
    (D.inner_continuous.continuousAt (hU.mem_nhds hw)).comp slowPoint_smooth.continuous.continuousAt
  have hp := (hi.sub radius_continuous.continuousAt)
    (lt_mem_nhds (sub_pos.mpr hr))
  filter_upwards [(physicalDomain_open hU).mem_nhds hw, hp] with y hy hpy
  have hz := D.vanishes (cylPoint y) hy (radius_nonneg y) (sub_pos.mp hpy)
  simp only [angularField, hz, mul_zero, zero_smul, add_zero]

/-- The angular field is smooth at every point of the physical domain, including the axis. Off
the axis it is the rotation field `F · (-y, x, 0)` of the smooth rate `F = b / r`. -/
theorem field_smoothAt (hU : IsOpen U) {w : SpaceTime} (hw : w ∈ physicalDomain U) :
    ContDiffAt ℝ ∞ (angularField D.scalar) w := by
  by_cases hr : 0 < radius w
  · rw [angularField_eq_rotationField]
    have hf := (rate_smoothAt hU D.smooth hw hr).comp w
      AxisymmetricFields.contDiff_profilePoint.contDiffAt
    exact (((((AxisymmetricFields.projection 1).contDiff.comp contDiff_snd).contDiffAt.neg.mul
      hf).smul contDiffAt_const).add
      ((((AxisymmetricFields.projection 0).contDiff.comp contDiff_snd).contDiffAt.mul hf).smul
        contDiffAt_const)).add
      (show ContDiffAt ℝ ∞ (fun _ : SpaceTime ↦ (0 : ℝ) • coordinateVector 2) w from
        contDiffAt_const)
  · have hz : radius w = 0 := le_antisymm (le_of_not_gt hr) (radius_nonneg w)
    exact contDiffAt_const.congr_of_eventuallyEq
      (D.field_zero_germ hU hw (hz ▸ D.inner_pos _ hw))

/-- The angular field is divergence free on the physical domain. Off the axis the divergence of
the rotation field is computed from Cartesian derivatives and cancels. -/
private theorem field_divergence (hU : IsOpen U) {w : SpaceTime} (hw : w ∈ physicalDomain U) :
    spatialDivergence (angularField D.scalar) w.1 w.2 = 0 := by
  by_cases hr : 0 < radius w
  · rw [angularField_eq_rotationField]
    have hf := AxisymmetricFields.hasFDerivAt_profile_composition (rate D.scalar) w.1 w.2
      ((rate_smoothAt hU D.smooth hw hr).differentiableAt (by simp))
    have hd := AxisymmetricResidual.hasFDerivAt_pack
      ((AxisymmetricFields.projection 1).hasFDerivAt.neg.mul hf)
      ((AxisymmetricFields.projection 0).hasFDerivAt.mul hf)
      (hasFDerivAt_const (0 : ℝ) w.2)
    unfold spatialDivergence spatialDerivative
    change (∑ i : Fin 3, fderiv ℝ (fun x ↦ rotationField (rate D.scalar) (w.1, x)) w.2
      (coordinateVector i) i) = 0
    rw [show fderiv ℝ (fun x ↦ rotationField (rate D.scalar) (w.1, x)) w.2 = _ from hd.fderiv,
      Fin.sum_univ_three]
    simp [AxisymmetricResidual.packDerivative_apply, AxisymmetricFields.profileDerivative_apply,
      AxisymmetricFields.projection, coordinateVector]
    ring
  · have hz : radius w = 0 := le_antisymm (le_of_not_gt hr) (radius_nonneg w)
    have he := (D.field_zero_germ hU hw (hz ▸ D.inner_pos _ hw)).comp_tendsto
      (continuous_const.prodMk continuous_id).continuousAt
    have he' : (fun y : ℝ^3 ↦ angularField D.scalar (w.1, y)) =ᶠ[𝓝 w.2] fun _ ↦ 0 := he
    unfold spatialDivergence spatialDerivative
    rw [he'.fderiv_eq]
    simp

/-- Angular data multiplied by a smooth coefficient. -/
private noncomputable def multiply (f : Coefficient)
    (hf : ContDiffOn ℝ ∞ f (positiveDomain U)) : AngularData U where
  scalar p := f p * D.scalar p
  smooth := hf.mul D.smooth
  inner := D.inner
  inner_continuous := D.inner_continuous
  inner_pos := D.inner_pos
  vanishes p hp hr hi := by rw [D.vanishes p hp hr hi, mul_zero]

end AngularData

/-- The angular field of a product is the pointwise product with the cylindrical coefficient. -/
private theorem angularField_mul (f b : Coefficient) :
    angularField (fun p ↦ f p * b p) = fun w ↦ f (cylPoint w) • angularField b w := by
  funext w
  simp only [angularField, smul_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-! ## Locally finite direct angular sums -/

/-- The cut sum of angular fields. -/
noncomputable def angularSum (a : ℕ → ℝ) (q : SpaceTime → ℝ)
    (b : ℕ → Coefficient) : VelocityField :=
  SolenoidalDiagonal.potentialSum a q (fun j ↦ angularField (b j))

/-- The first `N` terms of the cut sum of angular fields. -/
private noncomputable def angularPartial (a : ℕ → ℝ) (q : SpaceTime → ℝ)
    (b : ℕ → Coefficient) (N : ℕ) : VelocityField :=
  SolenoidalDiagonal.partialPotential a q (fun j ↦ angularField (b j)) N

/-- The spatial divergence of a finite sum of differentiable fields is the sum of the divergences.
-/
private theorem divergence_finset_sum {I : Type} (J : Finset I) (v : I → VelocityField)
    (x : SpaceTime) (hv : ∀ j ∈ J, DifferentiableAt ℝ (fun y : ℝ^3 ↦ v j (x.1, y)) x.2) :
    spatialDivergence (fun y ↦ ∑ j ∈ J, v j y) x.1 x.2 =
      ∑ j ∈ J, spatialDivergence (v j) x.1 x.2 := by
  unfold spatialDivergence spatialDerivative
  rw [fderiv_fun_sum hv]
  simp only [_root_.sum_apply]
  calc
    _ = ∑ i : Fin 3, ∑ j ∈ J, (fderiv ℝ (fun y ↦ v j (x.1, y)) x.2 (coordinateVector i)) i := by
      norm_num
    _ = _ := Finset.sum_comm

/-- The angular sum is divergence free on the physical domain. -/
theorem angularSum_divergence {U : Set Slow} (hU : IsOpen U) (D : ℕ → AngularData U)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (q : Coefficient)
    (hqp : ContDiffOn ℝ ∞ (fun x ↦ q (cylPoint x)) (physicalDomain U))
    (hpos : ∀ x ∈ physicalDomain U, 0 < q (cylPoint x))
    {x : SpaceTime} (hx : x ∈ physicalDomain U) :
    spatialDivergence (angularSum a (fun x ↦ q (cylPoint x)) (fun j ↦ (D j).scalar))
      x.1 x.2 = 0 := by
  have hqAt := hqp.contDiffAt ((physicalDomain_open hU).mem_nhds hx)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, angularSum a (fun x ↦ q (cylPoint x)) (fun j ↦ (D j).scalar) =ᶠ[𝓝 x]
      angularPartial a (fun x ↦ q (cylPoint x)) (fun j ↦ (D j).scalar) N :=
    SolenoidalDiagonal.potentialSum_eventuallyEq_partial ha hqAt.continuousAt (hpos x hx) _
  rw [ResidualRegularity.spatialDivergence_congr hN]
  have hs (j : ℕ) : DifferentiableAt ℝ
      (fun y : ℝ^3 ↦ SolenoidalDiagonal.cutStage a (fun x ↦ q (cylPoint x))
        (fun j ↦ angularField (D j).scalar) j (x.1, y)) x.2 :=
    ((SolenoidalDiagonal.cutStage_contDiffAt hqAt
      (fun j ↦ (D j).field_smoothAt hU hx) j).comp x.2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  change spatialDivergence (fun y ↦ ∑ j ∈ Finset.range N,
    SolenoidalDiagonal.cutStage a (fun x ↦ q (cylPoint x))
      (fun j ↦ angularField (D j).scalar) j y) x.1 x.2 = 0
  rw [divergence_finset_sum _ _ x (fun j _ ↦ hs j)]
  apply Finset.sum_eq_zero
  intro j _
  have h := ((D j).multiply _
    ((SmoothCutoffs.scaledCutoff_contDiff (a j)).comp_contDiffOn
      (contDiffOn_positiveDomain hqp))).field_divergence hU hx
  change spatialDivergence (angularField (fun p ↦ _ * (D j).scalar p)) x.1 x.2 = 0 at h
  rwa [angularField_mul] at h

/-- The angular sum vanishes on the axis. -/
theorem angularSum_axis (a : ℕ → ℝ) (q : SpaceTime → ℝ) (b : ℕ → Coefficient)
    (t : ℝ) (x : ℝ^3) (h0 : x 0 = 0) (h1 : x 1 = 0) :
    angularSum a q b (t, x) = 0 := by
  simp only [angularSum, SolenoidalDiagonal.potentialSum, SolenoidalDiagonal.cutStage,
    angularField, h0, h1, neg_zero, zero_div, zero_mul, zero_smul, add_zero, smul_zero, tsum_zero]

/-! ## The similarity cutoff -/

/-- Slow points before the terminal time `t = 1`. -/
noncomputable def preterminalSlow : Set Slow := {s | s.1 < 1}

/-- The preterminal slow set is open. -/
theorem preterminalSlow_open : IsOpen preterminalSlow := isOpen_lt continuous_fst continuous_const

/-- The similarity scale `q` as a cylindrical coefficient. -/
noncomputable def qCoefficient (h : ℝ) : Coefficient := SimilarityProfile.q h

/-! ## The Cartesian spatial cutoff is axisymmetric -/

/-- The spatial localization profile as a cylindrical coefficient. -/
private noncomputable def spatialProfile (p : CylPoint) : ℝ :=
  SpatialLocalization.cutoffProfile (p.2.1 ^ 2, p.2.2)

/-- Multiplying the coefficients by `f` multiplies the angular sum by `f`. -/
private theorem angularSum_multiply (a : ℕ → ℝ) (q : SpaceTime → ℝ) (f : Coefficient)
    (b : ℕ → Coefficient) :
    angularSum a q (fun j p ↦ f p * b j p) = fun w ↦ f (cylPoint w) • angularSum a q b w := by
  funext w
  simp only [angularSum, SolenoidalDiagonal.potentialSum, SolenoidalDiagonal.cutStage,
    angularField_mul]
  simp_rw [smul_comm (SmoothCutoffs.scaledCutoff _ _) (f (cylPoint w))]
  exact tsum_const_smul'' _

/-- The spatially localized angular sum is divergence free on the physical domain: the spatial
cutoff is the profile `spatialProfile` of the cylindrical point, so it only multiplies the
coefficients. -/
theorem spatialCut_angularSum_divergence {U : Set Slow} (hU : IsOpen U) (D : ℕ → AngularData U)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (q : Coefficient)
    (hqp : ContDiffOn ℝ ∞ (fun x ↦ q (cylPoint x)) (physicalDomain U))
    (hpos : ∀ x ∈ physicalDomain U, 0 < q (cylPoint x))
    {x : SpaceTime} (hx : x ∈ physicalDomain U) :
    spatialDivergence (SpatialLocalization.cutPotential
      (angularSum a (fun x ↦ q (cylPoint x)) (fun j ↦ (D j).scalar))) x.1 x.2 = 0 := by
  have hcut : SpatialLocalization.cutPotential
      (angularSum a (fun x ↦ q (cylPoint x)) (fun j ↦ (D j).scalar)) =
        angularSum a (fun x ↦ q (cylPoint x)) (fun j p ↦ spatialProfile p * (D j).scalar p) := by
    rw [angularSum_multiply]
    funext w
    have hr : radius w ^ 2 = w.2 0 ^ 2 + w.2 1 ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    simp only [spatialProfile, cylPoint, hr]
    rfl
  rw [hcut]
  exact angularSum_divergence hU (fun j ↦ (D j).multiply spatialProfile
    (SpatialLocalization.cutoffProfile_contDiff.comp
      ((contDiff_snd.fst.pow 2).prodMk contDiff_snd.snd)).contDiffOn) ha q hqp hpos hx

end NavierStokes.DirectAngularDiagonal
