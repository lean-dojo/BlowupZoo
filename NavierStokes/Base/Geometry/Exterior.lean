/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Bounds.Residual
import NavierStokes.Base.Construction.ModifiedSlowBase
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# The pure-heat exterior of the summed slow base

Section 5.5 keeps the exact heat exterior (4.29) of the leading profile in the realized base field.
Outside a fixed similarity radius the axial coefficients and the positive-order azimuthal and
pressure coefficients of the summed slow base vanish, so the base velocity is the physical radial
heat solution and its pressure is the canonical improper radial integral. The heat pair solves the
Navier–Stokes equations there, which makes the base residual zero on the exterior. The heat fields
extend smoothly up to the terminal time away from the axis.

## Main definitions

* `heatCoefficient`, `heatPressure`: the swirl coefficient and pressure of the radial heat
  solution.
* `ExteriorCoefficients`: vanishing of the coefficients beyond a similarity radius.
* `nominalExteriorRadius`: the exterior radius of the nominal slow base.

## Main results

* `heat_navierStokesResidual_zero`: the heat pair solves the Navier–Stokes equations.
* `exterior_base_eq_heat`, `exterior_base_residual_zero`: on the exterior the base is the heat
  pair and its residual vanishes.
* `nominal_angular_pure_heat`, `nominal_pressure_pure_heat`: the nominal base is pure heat on
  its exterior.
* `heatVelocity_contDiffOn_closed`, `heatPressureField_contDiffOn_closed`: the heat fields are
  smooth up to the terminal time.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 5.5: the positive-order corrections vanish for `X ≥ X+`, so the exact heat exterior
  (4.29) of the leading profile is preserved.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators

namespace NavierStokes.BaseExterior

open SimilarityProfile ProblemStatement SlowBorelBase

section PureHeat

/-- The regular Cartesian swirl coefficient of the physical heat solution. -/
noncomputable def heatCoefficient (C h : ℝ) : PhysicalProfile :=
  TerminalStress.swirlCoefficient C h (fun _ ↦ 1)

/-- The pressure is the canonical radial integral of the squared coefficient. -/
noncomputable def heatPressure (C h : ℝ) : PhysicalProfile :=
  TerminalStress.canonicalPressure (heatCoefficient C h)

/-- The pure-swirl velocity field with the heat coefficient as its angular part. -/
noncomputable def heatVelocity (C h : ℝ) : VelocityField :=
  AxisymmetricResidual.velocity (fun _ ↦ 0) (heatCoefficient C h) (fun _ ↦ 0)

/-- The Cartesian pressure field of the canonical heat pressure. -/
noncomputable def heatPressureField (C h : ℝ) : PressureField :=
  AxisymmetricResidual.pressure (heatPressure C h)

/-- The heat coefficient is the physical heat solution at time `1 + h` divided by `√(2s)`. -/
theorem heatCoefficient_eq (C h : ℝ) (p : PhysicalPoint) :
    heatCoefficient C h p = TerminalStress.physicalHeat C (1 + h) p / Real.sqrt (2 * p.2.1) := by
  simp [heatCoefficient, TerminalStress.swirlCoefficient, TerminalStress.flattening]

/-- Before time `1` and off the axis, the heat coefficient is smooth. -/
private theorem heatCoefficient_smoothAt (C : ℝ) {h : ℝ} (hh : 0 < h)
    {p : PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    ContDiffAt ℝ ∞ (heatCoefficient C h) p := by
  rw [funext (heatCoefficient_eq C h)]
  exact (TerminalStress.physicalHeat_contDiffAt C (by linarith) ht hs).div
    ((contDiffAt_const.mul contDiffAt_snd.fst).sqrt (by positivity))
    (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

/-- Before time `1` and off the axis, the heat pressure is smooth. -/
private theorem heatPressure_smoothAt (C : ℝ) {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    ContDiffAt ℝ ∞ (heatPressure C h) p :=
  TerminalPressure.canonicalPressure_contDiffAt (Y := 0) C hh hh1 ht hs contDiff_const
    (fun _ ↦ by norm_num) (fun _ _ ↦ rfl)

/-- A profile that is constant along `z` has zero `z`-derivative. -/
private theorem partialZ_of_invariant {f : PhysicalProfile} {p : PhysicalPoint}
    (hf : DifferentiableAt ℝ f p)
    (he : ∀ z : ℝ, f (p.1, (p.2.1, z)) = f p) : partialZ f p = 0 := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt p.2.2
    ((hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2)))
  have hz : HasDerivAt (fun z ↦ f (p.1, (p.2.1, z))) 0 p.2.2 := by
    simpa only [he] using hasDerivAt_const p.2.2 (f p)
  exact hd.unique hz

/-- The second `z`-derivative of the heat coefficient vanishes. -/
private theorem heatCoefficient_partialZZ (C : ℝ) {h : ℝ} (hh : 0 < h)
    {p : PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    partialZ (partialZ (heatCoefficient C h)) p = 0 := by
  have he : partialZ (heatCoefficient C h) =ᶠ[𝓝 p] (fun _ ↦ 0) := by
    filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds ht),
      continuousAt_snd.fst.eventually (Ioi_mem_nhds hs)] with y hyt hys
    exact partialZ_of_invariant ((heatCoefficient_smoothAt C hh hyt hys).differentiableAt
      (by simp)) fun _ ↦ rfl
  simp [partialZ, he.fderiv_eq]

/-- The radial derivative of the canonical heat pressure is the squared coefficient. -/
private theorem heatPressure_partialS (C : ℝ) {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    partialS (heatPressure C h) p = heatCoefficient C h p ^ 2 :=
  TerminalStress.canonicalPressure_partialS (a := p.2.1 / 2) (by linarith)
    (TerminalPressure.swirlCoefficient_sq_integrable (p := (p.1, (p.2.1 / 2, p.2.2))) C hh hh1 ht
      (by positivity) continuous_const fun _ ↦ by norm_num)
    (fun x hx ↦ (((heatCoefficient_smoothAt C hh (p := (p.1, (x, p.2.2))) ht
      ((half_pos hs).trans hx)).comp x (contDiffAt_const.prodMk
        (contDiffAt_id.prodMk contDiffAt_const))).pow 2).continuousAt.continuousWithinAt)
    ((heatPressure_smoothAt C hh hh1 ht hs).differentiableAt (by simp))

/-- The heat coefficient solves the pure-swirl residual equation. -/
private theorem heatCoefficient_residual_zero (C : ℝ) {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    TerminalStress.residualCoefficient (heatCoefficient C h) p = 0 := by
  let r := Real.sqrt (2 * p.2.1)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have he : TerminalStress.radiusPoint p.1 r p.2.2 = p := by
    have hr2 : r ^ 2 = 2 * p.2.1 := Real.sq_sqrt (by positivity)
    simp only [TerminalStress.radiusPoint, hr2]
    congr 1
    ext <;> simp
  have hd := TerminalStress.swirlCoefficient_leading_residual C (z := p.2.2) hh hh1 ht hr
    (f := fun _ ↦ 1) contDiffAt_const
  rw [he] at hd
  have hzero : TerminalStress.leadingResidual C h (fun _ ↦ 1) p.1 r p.2.2 = 0 := by
    have hc : TerminalStress.radialSlice (TerminalStress.flattening h (fun _ ↦ 1)) p.1 p.2.2 =
        (fun _ ↦ 1) := rfl
    simp [TerminalStress.leadingResidual, TerminalStress.viscousResidual,
      hc]
  rw [hzero] at hd
  have hmain := (mul_eq_zero.mp hd).resolve_left hr.ne'
  unfold TerminalStress.residualCoefficient
  rw [heatCoefficient_partialZZ C hh ht hs, sub_zero]
  exact hmain

/-- The physical heat exterior solves the unforced Cartesian equations
exactly. Both the heat equation and canonical pressure balance are proved. -/
theorem heat_navierStokesResidual_zero (C : ℝ) {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {t : ℝ} {x : ℝ^3} (ht : t < 1) (hs : 0 < AxisymmetricFields.radialEnergy x) :
    navierStokesResidual (heatVelocity C h) (heatPressureField C h) t x = 0 := by
  unfold heatVelocity heatPressureField
  rw [TerminalStress.pureSwirl_navierStokesResidual
    ((heatCoefficient_smoothAt C hh ht hs).of_le (by simp))
    ((heatPressure_smoothAt C hh hh1 ht hs).differentiableAt (by simp)),
    heatPressure_partialS C hh hh1 ht hs, partialZ_of_invariant
      ((heatPressure_smoothAt C hh hh1 ht hs).differentiableAt (by simp)) fun _ ↦ rfl,
    heatCoefficient_residual_zero C hh hh1 ht hs]
  simp [AxisymmetricResidual.pack]

end PureHeat

section ExteriorSummation

/-- Beyond the similarity radius `R`, for `|η| ≤ 1`, the axial coefficients and their mass
primitives vanish at every order, and the azimuthal and pressure coefficients vanish at every
positive order. -/
structure ExteriorCoefficients (d : Coefficients) (R : ℝ) : Prop where
  /-- Every axial coefficient vanishes for `X > R` and `-1 ≤ η ≤ 1`. -/
  axial : ∀ n : ℕ, ∀ w : Inner, R < w.1 → w.2 ∈ Icc (-1) 1 → d.axial n w = 0
  /-- Every axial primitive vanishes for `X > R` and `-1 ≤ η ≤ 1`. -/
  mass : ∀ n : ℕ, ∀ w : Inner, R < w.1 → w.2 ∈ Icc (-1) 1 →
    ProfileHistories.primitive (d.axial n) w = 0
  /-- Each positive-order stream coefficient vanishes for `X > R` and `-1 ≤ η ≤ 1`. -/
  phi : ∀ n : ℕ, 0 < n → ∀ w : Inner, R < w.1 → w.2 ∈ Icc (-1) 1 → d.phi n w = 0
  /-- Each positive-order pressure coefficient vanishes for `X > R` and `-1 ≤ η ≤ 1`. -/
  pressure : ∀ n : ℕ, 0 < n → ∀ w : Inner, R < w.1 → w.2 ∈ Icc (-1) 1 → d.pressure n w = 0

/-- The exterior coefficient identities make every axial average vanish past `R`. -/
theorem ExteriorCoefficients.average {d : Coefficients} {R : ℝ}
    (hd : ExteriorCoefficients d R) (hR : 0 ≤ R) (n : ℕ) {w : Inner}
    (hw : R < w.1) (he : w.2 ∈ Icc (-1) 1) : ProfileHistories.average (d.axial n) w = 0 := by
  have hm := hd.mass n w hw he
  rw [ProfileHistories.primitive_eq_mul_average] at hm
  exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt (hR.trans_lt hw))

/-- The physical chart sends points before time `1` into the band `η ∈ [-1, 1]`. -/
theorem physical_eta_mem {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (ht : p.1 < 1) : (physicalChart h p).2.2 ∈ Icc (-1) 1 :=
  (physicalChart_inner_mem (lo := (physicalChart h p).2.1) (hi := (physicalChart h p).2.1)
    hh hh1 ht ⟨le_rfl, le_rfl⟩).2

/-- Points before time `1` whose chart radius exceeds `R`. -/
noncomputable def exteriorDomain (h R : ℝ) : Set PhysicalPoint :=
  {p | p.1 < 1 ∧ R < (physicalChart h p).2.1}

/-- The Cartesian form of `exteriorDomain`. -/
noncomputable def cartesianExterior (h R : ℝ) : Set SpaceTime :=
  {z | z.1 < 1 ∧ R < (cartesianChart h z).2.1}

/-- The exterior domain is open. -/
private theorem exteriorDomain_isOpen {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (R : ℝ) :
    IsOpen (exteriorDomain h R) := by
  simpa [exteriorDomain, SimilarityProfile.physicalDomain] using
    SimilarityProfile.isOpen_physicalDomain hh hh1
      ((isOpen_Ioi : IsOpen (Ioi R)).prod (isOpen_univ : IsOpen (univ : Set ℝ)))

/-- The Cartesian exterior domain is open. -/
theorem cartesianExterior_isOpen {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (R : ℝ) :
    IsOpen (cartesianExterior h R) :=
  (exteriorDomain_isOpen hh hh1 R).preimage
    (AxisymmetricFields.contDiff_profilePoint (n := ∞)).continuous

/-- When every higher coefficient vanishes at the chart point, the summed profile is its
leading pullback. -/
private theorem physicalProfile_eq_leading {a : ℕ → ℕ} {h b : ℝ} {f : ℕ → Inner → ℝ}
    {p : PhysicalPoint} (hf : ∀ n : ℕ, 0 < n → f n (physicalChart h p).2 = 0) :
    physicalProfile a h b f p = SimilarityProfile.pullback h b (f 0) p := by
  unfold physicalProfile
  rw [show slowSum a h f (physicalChart h p) = f 0 (physicalChart h p).2 from
    BaseResidual.slowSum_eq_leading_of_positive_zero a h _ hf]
  rfl

/-- On the exterior domain the stream factor of the summed base vanishes. -/
theorem exterior_stream_zero {a : ℕ → ℕ} {h C R : ℝ} {d : Coefficients}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R) (hd : ExteriorCoefficients d R)
    {p : PhysicalPoint} (hp : p ∈ exteriorDomain h R) : streamFactor a h C d p = 0 :=
  BaseResidual.physicalProfile_zero_of_all _ _ _ fun n ↦
    hd.average hR n hp.2 (physical_eta_mem hh hh1 hp.1)

/-- The leading angular coefficient: the pullback of `φ₀` with the weight `-A - 1/2`,
divided by `C`. -/
noncomputable def leadingAngular (h C : ℝ) (d : Coefficients) : PhysicalProfile :=
  fun p ↦ C⁻¹ * SimilarityProfile.pullback h (-CoordinateAlgebra.A h - 1 / 2) (d.phi 0) p

/-- The leading pressure: the pullback of the zeroth pressure coefficient with weight `-2A`. -/
noncomputable def leadingPressure (h : ℝ) (d : Coefficients) : PhysicalProfile :=
  SimilarityProfile.pullback h (-2 * CoordinateAlgebra.A h) (d.pressure 0)

/-- On the exterior domain the radial derivative of the swirl potential is minus the
leading angular coefficient. -/
theorem exterior_swirl_derivative {a : ℕ → ℕ} (ha : StrictMono a) {h C R : ℝ}
    {d : Coefficients} (hh : 0 < h) (hh1 : h < 1 / 2) (hds : SmoothCoefficients d)
    (hd : ExteriorCoefficients d R) {p : PhysicalPoint} (hp : p ∈ exteriorDomain h R) :
    AxisymmetricFields.partialS (swirlPotential a h C d) p = -leadingAngular h C d p := by
  rw [partialS_swirlPotential ha hh hh1 hds C hp.1,
    physicalProfile_eq_leading (fun n hn ↦ hd.phi n hn _ hp.2 (physical_eta_mem hh hh1 hp.1))]
  simp only [leadingAngular]
  ring

/-- On the Cartesian exterior the summed base velocity is the pure swirl of the leading
angular coefficient. -/
theorem exterior_velocity_eq_leading {a : ℕ → ℕ} (ha : StrictMono a) {h C R : ℝ}
    {d : Coefficients} (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R)
    (hds : SmoothCoefficients d) (hd : ExteriorCoefficients d R)
    {z : SpaceTime} (hz : z ∈ cartesianExterior h R) :
    baseVelocity a h C d z =
      AxisymmetricResidual.velocity (fun _ ↦ 0) (leadingAngular h C d) (fun _ ↦ 0) z := by
  let p := AxisymmetricFields.profilePoint z.1 z.2
  have hp : p ∈ exteriorDomain h R := hz
  have hH : DifferentiableAt ℝ (streamFactor a h C d) p :=
    (physicalProfile_smoothAt ha hh hh1 (bundleComponent_smooth hds C 0) _ hp.1).differentiableAt
        (by simp)
  have hK : DifferentiableAt ℝ (swirlPotential a h C d) p :=
    (physicalProfile_smoothAt ha hh hh1 (bundleComponent_smooth hds C 1) _ hp.1).differentiableAt
        (by simp)
  have he : streamFactor a h C d =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [(exteriorDomain_isOpen hh hh1 R).mem_nhds hp] with y hy
    exact exterior_stream_zero hh hh1 hR hd hy
  have h0 := he.self_of_nhds
  have hS : AxisymmetricFields.partialS (streamFactor a h C d) p = 0 := by
    simp [AxisymmetricFields.partialS, he.fderiv_eq]
  have hZ : AxisymmetricFields.partialZ (streamFactor a h C d) p = 0 := by
    simp [AxisymmetricFields.partialZ, he.fderiv_eq]
  have hsw := exterior_swirl_derivative (C := C) ha hh hh1 hds hd hp
  dsimp only [p] at h0 hS hZ hsw
  ext i
  fin_cases i
  · change baseVelocity a h C d z 0 = _
    rw [show baseVelocity a h C d z 0 = _ from AxisymmetricFields.velocity_zero _ _ _ _ hH hK]
    simp [hZ, hsw, AxisymmetricResidual.velocity, AxisymmetricResidual.componentX,
      AxisymmetricResidual.componentY, AxisymmetricResidual.pack, AxisymmetricResidual.lift,
      coordinateVector]
  · change baseVelocity a h C d z 1 = _
    rw [show baseVelocity a h C d z 1 = _ from AxisymmetricFields.velocity_one _ _ _ _ hH hK]
    simp [hZ, hsw, AxisymmetricResidual.velocity, AxisymmetricResidual.componentX,
      AxisymmetricResidual.componentY, AxisymmetricResidual.pack, AxisymmetricResidual.lift,
      coordinateVector]
  · change baseVelocity a h C d z 2 = _
    rw [show baseVelocity a h C d z 2 = _ from AxisymmetricFields.velocity_two _ _ _ _ hH hK]
    simp [h0, hS, AxisymmetricResidual.velocity, AxisymmetricResidual.componentX,
      AxisymmetricResidual.componentY, AxisymmetricResidual.pack, AxisymmetricResidual.lift,
      coordinateVector, Fin.ext_iff]

/-- If the leading angular coefficient and pressure agree with a heat pair on the exterior
domain, the summed base velocity and pressure are that heat pair on the Cartesian exterior. -/
theorem exterior_base_eq_heat {a : ℕ → ℕ} (ha : StrictMono a) {h C R K : ℝ}
    {d : Coefficients} (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R)
    (hds : SmoothCoefficients d) (hd : ExteriorCoefficients d R)
    (hphi : EqOn (leadingAngular h C d) (heatCoefficient K h) (exteriorDomain h R))
    (hp : EqOn (leadingPressure h d) (heatPressure K h) (exteriorDomain h R)) :
    EqOn (baseVelocity a h C d) (heatVelocity K h) (cartesianExterior h R) ∧
      EqOn (basePressure a h C d) (heatPressureField K h) (cartesianExterior h R) := by
  constructor
  · intro z hz
    rw [exterior_velocity_eq_leading ha hh hh1 hR hds hd hz]
    unfold AxisymmetricResidual.velocity heatVelocity AxisymmetricResidual.componentX
      AxisymmetricResidual.componentY AxisymmetricResidual.lift
    rw [hphi hz]
    rfl
  · exact fun z hz ↦ (physicalProfile_eq_leading fun n hn ↦
      hd.pressure n hn _ hz.2 (physical_eta_mem hh hh1 hz.1)).trans (hp hz)

/-- On the Cartesian exterior the summed slow base solves the Navier-Stokes equations
with zero residual. -/
theorem exterior_base_residual_zero {a : ℕ → ℕ} (ha : StrictMono a) {h C R K : ℝ}
    {d : Coefficients} (hh : 0 < h) (hh1 : h < 1 / 2) (hR : 0 ≤ R)
    (hds : SmoothCoefficients d) (hd : ExteriorCoefficients d R)
    (hphi : EqOn (leadingAngular h C d) (heatCoefficient K h) (exteriorDomain h R))
    (hp : EqOn (leadingPressure h d) (heatPressure K h) (exteriorDomain h R))
    {z : SpaceTime} (hz : z ∈ cartesianExterior h R) :
    navierStokesResidual (baseVelocity a h C d) (basePressure a h C d) z.1 z.2 = 0 := by
  have he := exterior_base_eq_heat ha hh hh1 hR hds hd hphi hp
  have heq := ResidualRegularity.residual_eqOn (cartesianExterior_isOpen hh hh1 R) he.1 he.2 hz
  change navierStokesResidual (baseVelocity a h C d) (basePressure a h C d) z.1 z.2 =
    navierStokesResidual (heatVelocity K h) (heatPressureField K h) z.1 z.2 at heq
  rw [heq]
  apply heat_navierStokesResidual_zero K hh hh1 hz.1
  have hx : 0 < (cartesianChart h z).2.1 := hR.trans_lt hz.2
  change 0 < AxisymmetricFields.radialEnergy z.2 / _ at hx
  exact (div_pos_iff.mp hx).resolve_right (fun h ↦
    (not_lt_of_ge (AxisymmetricFields.radialEnergy_nonneg z.2)) h.1) |>.1

end ExteriorSummation

section PressureScaling

/-- Dilation of the improper pressure integral. No pressure
regularity or pressure identity is assumed. -/
private theorem canonicalPressure_pullback (h b : ℝ) (f : InnerProfile) {p : PhysicalPoint}
    (hq : 0 < q h p) :
    TerminalStress.canonicalPressure (pullback h b f) p =
      q h p ^ (2 * b + 1) * (-(∫ u in Ioi (X h p), f (u, eta h p) ^ 2)) := by
  let g : ℝ → ℝ := fun s ↦ pullback h b f (p.1, (s, p.2.2)) ^ 2
  have hscale := integral_comp_mul_left_Ioi g (X h p) hq
  have hqx : q h p * X h p = p.2.1 := by
    unfold X
    exact mul_div_cancel₀ _ hq.ne'
  rw [hqx] at hscale
  have he : (∫ s in Ioi p.2.1, g s) = q h p * (∫ u in Ioi (X h p), g (q h p * u)) := by cas
  have hg : (fun u ↦ g (q h p * u)) =
      (fun u ↦ (q h p ^ b) ^ 2 * f (u, eta h p) ^ 2) := by
    funext u
    change (q h p ^ b * f (q h p * u / q h p, eta h p)) ^ 2 = _
    rw [mul_div_cancel_left₀ _ hq.ne', mul_pow]
  have hpow : q h p * (q h p ^ b) ^ 2 = q h p ^ (2 * b + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, Real.rpow_add hq, Real.rpow_one]
    norm_num only
    rw [mul_comm b 2]
    ring
  change -(∫ s in Ioi p.2.1, g s) = _
  rw [he, hg, integral_const_mul, ← mul_assoc, hpow]
  ring

/-- The angular pullback written through the Cartesian profile `E = √(2X) f`. -/
private theorem physical_angular_from_profile (h : ℝ) {f E : InnerProfile} {p : PhysicalPoint}
    (hs : 0 < p.2.1)
    (he : E (inner h p) = Real.sqrt (2 * X h p) * f (inner h p)) :
    pullback h (-CoordinateAlgebra.A h - 1 / 2) f p =
      q h p ^ (-CoordinateAlgebra.A h) * E (inner h p) / Real.sqrt (2 * p.2.1) := by
  -- `q` is positive everywhere: the positive root, or the default value `1`.
  have hq : 0 < q h p := by
    by_cases hp : 0 < 2 * h ∧ 2 * h < 1 ∧ 0 < (1 - p.1, p.2.2).1
    · exact (SimilarityCoordinates.coordinateQ_spec hp.1 hp.2.1 hp.2.2).1
    · unfold q SimilarityCoordinates.coordinateQ
      split_ifs with h
      · exact absurd h hp
      · exact one_pos
  have hroot : Real.sqrt (2 * p.2.1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [he]
  unfold pullback
  rw [X, show 2 * (p.2.1 / q h p) = (2 * p.2.1) / q h p by ring,
    Real.sqrt_div (by positivity : 0 ≤ 2 * p.2.1) (q h p), Real.sqrt_eq_rpow (q h p),
    Real.rpow_sub hq]
  field_simp

end PressureScaling

section ClosedTimeRegularity

/-- Points up to and including time `1` off the axis. -/
noncomputable def closedHeatDomain : Set PhysicalPoint := {p | p.1 ≤ 1 ∧ 0 < p.2.1}

/-- Radial rescaling of the squared heat coefficient factors through the heat density. -/
private theorem heatCoefficient_sq_scaled (C h : ℝ) {p : PhysicalPoint} (hs : 0 < p.2.1)
    {v : ℝ} (hv : 0 < v) :
    heatCoefficient C h (p.1, (p.2.1 * v, p.2.2)) ^ 2 =
      (C ^ 2 / 2 * p.2.1 ^ (-2 * TerminalPressure.amplitudeExponent h - 1)) *
        TerminalPressure.heatDensity h ((1 - p.1) / p.2.1) v := by
  rw [heatCoefficient, TerminalPressure.swirlCoefficient_sq C h (fun _ ↦ 1) (mul_pos hs hv),
    Real.mul_rpow hs.le hv.le]
  have he : 2 * (1 - p.1) / (p.2.1 * v) = 2 * ((1 - p.1) / p.2.1) / v := by ring
  rw [he]
  unfold TerminalPressure.heatDensity TerminalPressure.pressureWeight
  ring

/-- A formula for the canonical heat pressure valid also at zero time
remaining. Its factor is the convergent pressure integral. -/
private theorem heatPressure_formula (C h : ℝ) {p : PhysicalPoint} (hs : 0 < p.2.1) :
    heatPressure C h p =
      -(C ^ 2 / 2) * p.2.1 ^ (-2 * TerminalPressure.amplitudeExponent h) *
        TerminalPressure.heatPressureFactor h ((1 - p.1) / p.2.1) := by
  let g : ℝ → ℝ := fun s ↦ heatCoefficient C h (p.1, (s, p.2.2)) ^ 2
  have hscale := integral_comp_mul_left_Ioi g 1 hs
  have he : (∫ s in Ioi p.2.1, g s) = p.2.1 * (∫ v in Ioi (1 : ℝ), g (p.2.1 * v)) := by cas
  have hd : (∫ v in Ioi (1 : ℝ), g (p.2.1 * v)) =
      (C ^ 2 / 2 * p.2.1 ^ (-2 * TerminalPressure.amplitudeExponent h - 1)) *
        TerminalPressure.heatPressureFactor h ((1 - p.1) / p.2.1) := by
    rw [TerminalPressure.heatPressureFactor, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact heatCoefficient_sq_scaled C h hs (zero_lt_one.trans hv)
  change -(∫ s in Ioi p.2.1, g s) = _
  rw [he, hd, Real.rpow_sub hs, Real.rpow_one]
  field_simp

/-- Joint one-sided smoothness at `t=1` at every positive physical radius. -/
theorem heatCoefficient_contDiffOn_closed (C : ℝ) {h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ ∞ (heatCoefficient C h) closedHeatDomain := by
  have hheat : ContDiffOn ℝ ∞ (fun p : PhysicalPoint ↦
      RadialHeatProfile.spatialProfile (1 + h) (1 - p.1) p.2.1) closedHeatDomain :=
    (RadialHeatProfile.spatialProfile_joint_contDiffOn (by linarith)).comp
      (contDiffOn_snd.fst.prodMk (contDiffOn_const.sub contDiffOn_fst))
      (fun _ hp ↦ ⟨hp.2, sub_nonneg.mpr hp.1⟩)
  have hr : ContDiffOn ℝ ∞ (fun p : PhysicalPoint ↦ Real.sqrt (2 * p.2.1)) closedHeatDomain :=
    (contDiffOn_const.mul contDiffOn_snd.fst).sqrt (fun _ hp ↦ by have := hp.2; positivity)
  rw [funext (heatCoefficient_eq C h)]
  exact ((contDiffOn_const (c := C)).mul hheat).div hr
    (fun _ hp ↦ (Real.sqrt_pos.mpr (by have := hp.2; positivity)).ne')

/-- The heat pressure is smooth up to and including time `1`. -/
private theorem heatPressure_contDiffOn_closed (C : ℝ) {h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ ∞ (heatPressure C h) closedHeatDomain := by
  have hnu : ContDiffOn ℝ ∞ (fun p : PhysicalPoint ↦ (1 - p.1) / p.2.1) closedHeatDomain :=
    (contDiffOn_const.sub contDiffOn_fst).div contDiffOn_snd.fst (fun _ hp ↦ hp.2.ne')
  have hfac := (TerminalPressure.heatPressureFactor_contDiffOn hh).comp hnu
    (fun _ hp ↦ div_nonneg (sub_nonneg.mpr hp.1) hp.2.le)
  have hpow : ContDiffOn ℝ ∞ (fun p : PhysicalPoint ↦
      p.2.1 ^ (-2 * TerminalPressure.amplitudeExponent h)) closedHeatDomain :=
    contDiffOn_snd.fst.rpow_const_of_ne (fun _ hp ↦ hp.2.ne')
  exact ((contDiffOn_const.mul hpow).mul hfac).congr fun p hp ↦ heatPressure_formula C h hp.2

end ClosedTimeRegularity

section NominalExterior

open AssembledSlowBase

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

/-- The switch radius of the outgoing dilation at the witness radius. -/
noncomputable def nominalHeatSwitch : ℝ := OutgoingDilation.switchRadius F W.controls.radius

/-- The exterior radius of the nominal base: past the outer radius, the witness radius
and `e³` times the heat switch. -/
noncomputable def nominalExteriorRadius : ℝ :=
  max (nominalOuterX W) (max W.controls.radius (nominalHeatSwitch W * Real.exp 3))

/-- The heat normalization at the nominal switch radius. -/
noncomputable def nominalHeatNormalization : ℝ :=
  PhysicalHeatCoordinates.normalization F.data (nominalHeatSwitch W)

/-- The nominal heat switch is positive. -/
theorem nominalHeatSwitch_pos : 0 < nominalHeatSwitch W :=
  OutgoingDilation.switchRadius_pos F W.controls.radius W.controls.radius_pos

/-- The nominal exterior radius is positive. -/
theorem nominalExteriorRadius_pos : 0 < nominalExteriorRadius W :=
  (nominalOuterX_pos W).trans_le (le_max_left _ _)

/-- The nominal exterior radius is at least the nominal outer radius. -/
theorem nominalExteriorRadius_ge_outer : nominalOuterX W ≤ nominalExteriorRadius W :=
    le_max_left _ _

/-- The nominal leading angular coefficient is the pullback of the witness profile `W.f`. -/
private theorem nominal_leadingAngular_eq_pullback {p : PhysicalPoint}
    (ht : p.1 < 1) (hX : 0 ≤ X F.data.h p) :
    leadingAngular F.data.h W.axis.normalization (nominalCoefficients W) p =
      pullback F.data.h (-CoordinateAlgebra.A F.data.h - 1 / 2) W.f p := by
  have he := physical_eta_mem F.data.h_pos F.data.h_lt_half ht
  have hc := (nominalCoefficients_zero_fields W hX (abs_le.mpr he)).1
  simp only [physicalChart_eq] at hc
  unfold leadingAngular pullback
  rw [hc]
  field_simp [W.axis.normalization_pos.ne']

/-- On the nominal exterior domain the leading angular coefficient is the pure heat coefficient. -/
theorem nominal_angular_pure_heat {p : PhysicalPoint}
    (hp : p ∈ exteriorDomain F.data.h (nominalExteriorRadius W)) :
    leadingAngular F.data.h W.axis.normalization (nominalCoefficients W) p =
      heatCoefficient (nominalHeatNormalization W) F.data.h p := by
  have hq := q_pos F.data.h_pos F.data.h_lt_half hp.1
  have hX : 0 < X F.data.h p := (nominalExteriorRadius_pos W).trans hp.2
  have hs : 0 < p.2.1 := (div_pos_iff.mp hX).resolve_right
    (fun h ↦ (not_lt_of_ge hq.le) h.2) |>.1
  have he : eta F.data.h p ∈ HeatedOutgoing.parameterDomain :=
    physical_eta_mem F.data.h_pos F.data.h_lt_half hp.1
  have hc := nominalHeatSwitch_pos W
  have hjoin : W.controls.heatJoin < X F.data.h p :=
    (W.controls.heatJoin_lt_radius.trans_le ((le_max_left _ _).trans (le_max_right _ _))).trans hp.2
  have hlate : nominalHeatSwitch W * Real.exp 3 < X F.data.h p :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hp.2
  have hswitch : nominalHeatSwitch W ≤ X F.data.h p :=
    (le_mul_of_one_le_right hc.le (Real.one_le_exp (by norm_num))).trans hlate.le
  have hlog := (Real.lt_log_iff_exp_lt (div_pos hX hc)).mpr
    ((lt_div_iff₀ hc).mpr (by rwa [mul_comm]))
  have hE : W.E (inner F.data.h p) =
      ParametricHeatTail.physicalEdit F.data (nominalHeatSwitch W) (eta F.data.h p)
          (X F.data.h p) :=
    (W.heat_agreement hjoin he).2.1.trans
      (HeatedOutgoing.E_after_switch F W.controls.radius W.heat.physical.coefficients
        (eta F.data.h p) (X F.data.h p) W.controls.radius_pos hswitch)
  rw [nominal_leadingAngular_eq_pullback W hp.1 hX.le,
    physical_angular_from_profile F.data.h hs (W.E_eq_sqrt_f hX), hE]
  change PhysicalHeatCoordinates.editedAngular F.data (nominalHeatSwitch W) p /
    Real.sqrt (2 * p.2.1) = _
  rw [PhysicalHeatCoordinates.editedAngular_eq_pure_heat F.data (nominalHeatSwitch_pos W)
    F.data.h_lt_half hp.1 hs (by linarith), heatCoefficient_eq]
  rfl

/-- The nominal pressure is the squared regular swirl integral. -/
private theorem nominal_pressure_regular_integral {X eta : ℝ} (hX : 0 ≤ X)
    (he : eta ∈ HeatedOutgoing.parameterDomain) :
    W.Pi (X, eta) = -(∫ u in Ioi X, W.f (u, eta) ^ 2) := by
  rw [W.pressure_canonical hX he]
  have hi : (∫ u in Ioi X, W.E (u, eta) ^ 2 / u) =
      ∫ u in Ioi X, 2 * W.f (u, eta) ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 := hX.trans_lt hu
    change W.E (u, eta) ^ 2 / u = 2 * W.f (u, eta) ^ 2
    rw [W.E_eq_sqrt_f (p := (u, eta)) hu0, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [hi, integral_const_mul]
  ring

/-- The nominal leading pressure is the canonical pressure of the witness pullback. -/
private theorem nominal_pressure_pullback {p : PhysicalPoint}
    (ht : p.1 < 1) (hX : 0 ≤ X F.data.h p) :
    leadingPressure F.data.h (nominalCoefficients W) p =
      TerminalStress.canonicalPressure
        (pullback F.data.h (-CoordinateAlgebra.A F.data.h - 1 / 2) W.f) p := by
  have he := physical_eta_mem F.data.h_pos F.data.h_lt_half ht
  have hc := (nominalCoefficients_zero_fields W hX (abs_le.mpr he)).2.2
  simp only [physicalChart_eq] at hc
  have hp := canonicalPressure_pullback F.data.h (-CoordinateAlgebra.A F.data.h - 1 / 2) W.f
    (q_pos F.data.h_pos F.data.h_lt_half ht)
  rw [show 2 * (-CoordinateAlgebra.A F.data.h - 1 / 2) + 1 =
    -2 * CoordinateAlgebra.A F.data.h by ring] at hp
  unfold leadingPressure pullback
  rw [hc]
  change q F.data.h p ^ (-2 * CoordinateAlgebra.A F.data.h) *
    W.Pi (X F.data.h p, eta F.data.h p) = _
  rw [nominal_pressure_regular_integral W hX
      (show eta F.data.h p ∈ HeatedOutgoing.parameterDomain from he)]
  exact hp.symm

/-- On the nominal exterior domain the leading pressure is the pure heat pressure. -/
theorem nominal_pressure_pure_heat {p : PhysicalPoint}
    (hp : p ∈ exteriorDomain F.data.h (nominalExteriorRadius W)) :
    leadingPressure F.data.h (nominalCoefficients W) p =
      heatPressure (nominalHeatNormalization W) F.data.h p := by
  have hX : 0 < X F.data.h p := (nominalExteriorRadius_pos W).trans hp.2
  rw [nominal_pressure_pullback W hp.1 hX.le]
  unfold TerminalStress.canonicalPressure
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ congrArg (· ^ 2) ?_
  have hx' : nominalExteriorRadius W < X F.data.h (p.1, (s, p.2.2)) :=
    hp.2.trans (div_lt_div_of_pos_right hs (q_pos F.data.h_pos F.data.h_lt_half hp.1))
  rw [← nominal_leadingAngular_eq_pullback W (p := (p.1, (s, p.2.2))) hp.1
    ((nominalExteriorRadius_pos W).trans hx').le]
  exact nominal_angular_pure_heat W ⟨hp.1, hx'⟩

end NominalExterior

section TerminalExtension

/-- Cartesian points up to and including time `1` off the axis. -/
noncomputable def closedCartesianHeatDomain : Set SpaceTime :=
  {z | z.1 ≤ 1 ∧ 0 < AxisymmetricFields.radialEnergy z.2}

/-- The heat velocity is the heat coefficient times the angular unit vector. -/
theorem heatVelocity_eq_angularVector (C h : ℝ) (z : SpaceTime) :
    heatVelocity C h z = heatCoefficient C h (AxisymmetricFields.profilePoint z.1 z.2) •
      BaseResidual.angularVector z := by
  ext i
  fin_cases i <;>
    simp [heatVelocity, AxisymmetricResidual.velocity, AxisymmetricResidual.componentX,
      AxisymmetricResidual.componentY, AxisymmetricResidual.lift, AxisymmetricResidual.pack,
      BaseResidual.angularVector, coordinateVector, Fin.ext_iff] <;> ring

/-- The exact exterior solution is jointly smooth up to the terminal time
on every region of positive physical radius, in Cartesian coordinates. -/
theorem heatVelocity_contDiffOn_closed (C : ℝ) {h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ ∞ (heatVelocity C h) closedCartesianHeatDomain := by
  have hs := (heatCoefficient_contDiffOn_closed C hh).comp
    (AxisymmetricFields.contDiff_profilePoint (n := ∞)).contDiffOn
    (show MapsTo (fun z : SpaceTime ↦ AxisymmetricFields.profilePoint z.1 z.2)
      closedCartesianHeatDomain closedHeatDomain from fun _ hz ↦ hz)
  have he : heatVelocity C h = (fun z ↦
      heatCoefficient C h (AxisymmetricFields.profilePoint z.1 z.2) •
          BaseResidual.angularVector z) :=
    funext (heatVelocity_eq_angularVector C h)
  rw [he]
  exact hs.smul BaseResidual.angularVector_smooth.contDiffOn

/-- The Cartesian heat pressure field is smooth up to and including time `1`. -/
theorem heatPressureField_contDiffOn_closed (C : ℝ) {h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ ∞ (heatPressureField C h) closedCartesianHeatDomain :=
  (heatPressure_contDiffOn_closed C hh).comp
    (AxisymmetricFields.contDiff_profilePoint (n := ∞)).contDiffOn
    (show MapsTo (fun z : SpaceTime ↦ AxisymmetricFields.profilePoint z.1 z.2)
      closedCartesianHeatDomain closedHeatDomain from fun _ hz ↦ hz)

end TerminalExtension

end NavierStokes.BaseExterior
