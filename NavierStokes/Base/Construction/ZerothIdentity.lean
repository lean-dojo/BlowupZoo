/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Construction.ModifiedSlowBase
import NavierStokes.Profiles.Residual.Leading.Stress

/-!
# The canonical zeroth stress is the explicit leading stress

Order zero of Step 1 in the proof of Proposition 5.3: the canonical negative primitives of the
order-zero residual densities are the leading stress pair (4.11) of Proposition 4.2. The
weighted stresses `R² T_θ` and `R T_z` have regular primitives through the axis whose
derivatives are the negative weighted residuals, so the value zero on the axis fixes the
constant.

## Main definitions

* `leadingProfiles`: the slow profiles whose only nonzero order is the leading one.
* `weightedTheta`, `weightedAxial`: regular formulas for `R² T_θ` and `R T_z`.

## Main results

* `raw_stresses_eq`: the canonical order-zero stresses of the scheme are the leading stresses.
* `coefficients_stress_zero_eq`: the extended stress slots equal the leading stress pair.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 5.3, Step 1: order zero, by Proposition 4.2.
-/

noncomputable section

namespace NavierStokes.ZerothStressIdentity

open Set Filter MeasureTheory ProfileHistories
open SimilarityProfile (InnerPoint InnerProfile partialX partialEta T Z)
open SlowExpansionResidual
open scoped Topology ContDiff BigOperators

variable {Ω : RadialDomain} (P : Profiles Ω)

/-- The slow profiles whose order-zero fields come from `P` and vanish at higher orders. -/
noncomputable def leadingProfiles (h C : ℝ) : SlowProfiles where
  phi := NaturalCoefficientBridge.zeroSequence (fun w ↦ C * P.f w)
  axial := NaturalCoefficientBridge.zeroSequence P.U
  flux := NaturalCoefficientBridge.zeroSequence (SlowDivergence.radialFlux h 0 P.U)
  pressure := NaturalCoefficientBridge.zeroSequence P.pressure

/-- The transport operator `T` is linear in constant multiples. -/
private theorem T_const_mul (h b C : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f w) : T h b (fun p ↦ C * f p) w = C * T h b f w := by
  simp only [T, CoordinateAlgebra.timeCoeff,
    NaturalCoefficientBridge.partialX_const_mul C hf,
    NaturalCoefficientBridge.partialEta_const_mul C hf]
  ring

/-- The axial operator `Z` is linear in constant multiples. -/
private theorem Z_const_mul (h b C : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f w) : Z h b (fun p ↦ C * f p) w = C * Z h b f w := by
  simp only [Z, CoordinateAlgebra.axialCoeff,
    NaturalCoefficientBridge.partialX_const_mul C hf,
    NaturalCoefficientBridge.partialEta_const_mul C hf]
  ring

/-- Regular formula for R² times the angular stress, with no inverse X. -/
noncomputable def weightedTheta (h R eta : ℝ) : ℝ :=
  primitive (P.angularSource h) (R ^ 2 / 2, eta) / CoordinateAlgebra.L h eta +
    R ^ 4 * partialX P.f (R ^ 2 / 2, eta)

/-- Regular formula for R times the axial stress. -/
noncomputable def weightedAxial (h R eta : ℝ) : ℝ :=
  primitive (P.axialSource h) (R ^ 2 / 2, eta) / CoordinateAlgebra.L h eta +
    R ^ 2 * partialX P.U (R ^ 2 / 2, eta)

/-- The radial derivative of the weighted angular stress. -/
private theorem weightedTheta_hasDerivAt (h : ℝ) {R eta : ℝ}
    (hw : (R ^ 2 / 2, eta) ∈ Ω.carrier) :
    HasDerivAt (fun r ↦ weightedTheta P h r eta)
      (R * P.angularSource h (R ^ 2 / 2, eta) / CoordinateAlgebra.L h eta +
        4 * R ^ 3 * partialX P.f (R ^ 2 / 2, eta) +
        R ^ 5 * partialX (partialX P.f) (R ^ 2 / 2, eta)) R := by
  have hprim :=
    (primitive_hasDerivAt Ω
      (P.angularSource_smooth h) hw).comp R (RadialHeatProfile.radiusSquared_hasDerivAt R)
  have hfx := (LeadingStress.partialX_hasDerivAt
    (((radialPartial_smooth Ω P.f_smooth).contDiffAt (Ω.isOpen.mem_nhds hw)).differentiableAt
      (by simp))).comp R
      (RadialHeatProfile.radiusSquared_hasDerivAt R)
  change HasDerivAt ((fun x ↦ partialX P.f (x, eta)) ∘ fun r ↦ r ^ 2 / 2)
    (partialX (partialX P.f) (R ^ 2 / 2, eta) * R) R at hfx
  have hd := (hprim.div_const (CoordinateAlgebra.L h eta)).add (((hasDerivAt_id R).pow 4).mul hfx)
  convert! hd using 1
  dsimp [weightedTheta, Function.comp_def]
  ring

/-- The radial derivative of the weighted axial stress. -/
private theorem weightedAxial_hasDerivAt (h : ℝ) {R eta : ℝ}
    (hw : (R ^ 2 / 2, eta) ∈ Ω.carrier) :
    HasDerivAt (fun r ↦ weightedAxial P h r eta)
      (R * P.axialSource h (R ^ 2 / 2, eta) / CoordinateAlgebra.L h eta +
        2 * R * partialX P.U (R ^ 2 / 2, eta) +
        R ^ 3 * partialX (partialX P.U) (R ^ 2 / 2, eta)) R := by
  have hprim :=
    (primitive_hasDerivAt Ω
      (P.axialSource_smooth h) hw).comp R (RadialHeatProfile.radiusSquared_hasDerivAt R)
  have hux := (LeadingStress.partialX_hasDerivAt
    (((radialPartial_smooth Ω P.U_smooth).contDiffAt (Ω.isOpen.mem_nhds hw)).differentiableAt
      (by simp))).comp R
      (RadialHeatProfile.radiusSquared_hasDerivAt R)
  change HasDerivAt ((fun x ↦ partialX P.U (x, eta)) ∘ fun r ↦ r ^ 2 / 2)
    (partialX (partialX P.U) (R ^ 2 / 2, eta) * R) R at hux
  have hd := (hprim.div_const (CoordinateAlgebra.L h eta)).add (((hasDerivAt_id R).pow 2).mul hux)
  convert! hd using 1
  dsimp [weightedAxial, Function.comp_def]
  ring

/-- The angular density of the leading profiles is minus the weighted angular derivative. -/
private theorem leading_thetaDensity (h C : ℝ) (hC : C ≠ 0) {R eta : ℝ} (hR : 0 < R)
    (hw : (R ^ 2 / 2, eta) ∈ Ω.carrier) (hf : P.f (R ^ 2 / 2, eta) ≠ 0)
    (hL : CoordinateAlgebra.L h eta ≠ 0) :
    SlowResidualMatching.thetaDensity h C (leadingProfiles P h C) 0 (R, eta) =
      -(R * P.angularSource h (R ^ 2 / 2, eta) / CoordinateAlgebra.L h eta +
        4 * R ^ 3 * partialX P.f (R ^ 2 / 2, eta) +
        R ^ 5 * partialX (partialX P.f) (R ^ 2 / 2, eta)) := by
  have hs := P.f_smooth.contDiffAt (Ω.isOpen.mem_nhds hw)
  have hd := hs.differentiableAt (by simp)
  have hA : angularCoefficient h (leadingProfiles P h C) 0 (R ^ 2 / 2, eta) =
      C * (-P.f (R ^ 2 / 2, eta) * LeadingStress.sourceTheta P h (R ^ 2 / 2, eta) /
          CoordinateAlgebra.L h eta -
        2 * (R ^ 2 / 2 * partialX (partialX P.f) (R ^ 2 / 2, eta) +
          2 * partialX P.f (R ^ 2 / 2, eta))) := by
    rw [NaturalCoefficientBridge.angular_zero_formula]
    simp only [leadingProfiles, NaturalCoefficientBridge.zeroSequence, ↓reduceIte,
      T_const_mul h (angularExponent h) C hd, Z_const_mul h (angularExponent h) C hd,
      NaturalCoefficientBridge.partialX_const_mul C hd,
      NaturalCoefficientBridge.secondX_const_mul C hs]
    simp only [angularExponent] at ⊢
    linear_combination C * LeadingStress.theta_transport_coefficient P h hw (by positivity) hf hL
  unfold SlowResidualMatching.thetaDensity SlowResidualMatching.radiusPoint
  rw [hA]
  unfold LeadingStress.sourceTheta Profiles.H
  dsimp only
  field_simp ; ring

/-- The axial density of the leading profiles is minus the weighted axial derivative. -/
private theorem leading_zDensity (h C : ℝ) {R eta : ℝ}
    (hw : (R ^ 2 / 2, eta) ∈ Ω.carrier) (hL : CoordinateAlgebra.L h eta ≠ 0) :
    SlowResidualMatching.zDensity h (leadingProfiles P h C) 0 (R, eta) =
      -(R * P.axialSource h (R ^ 2 / 2, eta) / CoordinateAlgebra.L h eta +
        2 * R * partialX P.U (R ^ 2 / 2, eta) +
        R ^ 3 * partialX (partialX P.U) (R ^ 2 / 2, eta)) := by
  have hA : axialCoefficient h (leadingProfiles P h C) 0 (R ^ 2 / 2, eta) =
      -LeadingStress.sourceAxial P h (R ^ 2 / 2, eta) / CoordinateAlgebra.L h eta -
        2 * (R ^ 2 / 2 * partialX (partialX P.U) (R ^ 2 / 2, eta) + partialX P.U
          (R ^ 2 / 2, eta)) := by
    rw [NaturalCoefficientBridge.axial_zero_formula]
    simp only [leadingProfiles, NaturalCoefficientBridge.zeroSequence, ↓reduceIte]
    simp only [axialExponent, pressureExponent] at ⊢
    linear_combination LeadingStress.axial_transport_coefficient P h hw hL
  unfold SlowResidualMatching.zDensity SlowResidualMatching.radiusPoint
  rw [hA]
  unfold LeadingStress.sourceAxial
  dsimp only
  ring

/-- FTC determines the constant of the canonical negative primitive from
the zero-axis value of the weighted potential. -/
private theorem stress_eq_of_weighted_derivative (m : ℕ) (F : InnerProfile) (G : ℝ → ℝ)
    {R eta : ℝ} (hR : 0 < R) (hG : ContinuousOn G (Icc 0 R)) (hG0 : G 0 = 0)
    (hD : ∀ r ∈ Ioo 0 R, HasDerivAt G (-F (r, eta)) r)
    (hF : IntervalIntegrable (fun r ↦ F (r, eta)) volume 0 R) :
    SlowStressSupport.stress m F (R, eta) = G R / R ^ m := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hG hD hF.neg
  rw [intervalIntegral.integral_neg, hG0, sub_zero] at hi
  rw [SlowStressSupport.stress_of_pos m F hR]
  change -(∫ r in (0 : ℝ)..R, F (r, eta)) / R ^ m = _
  rw [hi]

/-! ## A scheme whose order-zero fields come from P -/

/-- The scheme and the leading profiles have the same order-zero densities. -/
private theorem scheme_zero_densities_eq {S : Set ℝ} {h C : ℝ}
    (s : GlobalSlowProfiles.Scheme S h C)
    (hD : ∀ X, 0 ≤ X → ∀ eta ∈ S, (X, eta) ∈ Ω.carrier)
    (hbase : s.base = AssembledSlowBase.baseFields s.domain C P hD)
    (R : ℝ) {eta : ℝ} (heta : eta ∈ S) :
    SlowResidualMatching.thetaDensity h C (GlobalSlowProfiles.asSlowProfiles s) 0 (R, eta) =
        SlowResidualMatching.thetaDensity h C (leadingProfiles P h C) 0 (R, eta) ∧
    SlowResidualMatching.zDensity h (GlobalSlowProfiles.asSlowProfiles s) 0 (R, eta) =
        SlowResidualMatching.zDensity h (leadingProfiles P h C) 0 (R, eta) := by
  by_cases hR : R = 0
  · subst R
    simp [SlowResidualMatching.thetaDensity, SlowResidualMatching.zDensity]
  have hX : 0 < R ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hR) (by norm_num)
  have hn := (isOpen_Ioi.prod s.domain.isOpen).mem_nhds
    (show (R ^ 2 / 2, eta) ∈ Ioi 0 ×ˢ S from ⟨hX, heta⟩)
  have hphi : ∀ j ≤ 0, (GlobalSlowProfiles.asSlowProfiles s).phi j =ᶠ[𝓝 (R ^ 2 / 2, eta)]
      (leadingProfiles P h C).phi j := by
    intro j hj
    obtain rfl := Nat.le_zero.mp hj
    filter_upwards [hn] with q hq
    change GlobalSlowProfiles.xProfile (GlobalSlowProfiles.profiles s 0).phi q = C * P.f q
    rw [GlobalSlowProfiles.profiles_zero, hbase]
    exact AssembledSlowBase.baseFields_phi s.domain C P hD hq.1.le
  have hu : ∀ j ≤ 0, (GlobalSlowProfiles.asSlowProfiles s).axial j =ᶠ[𝓝 (R ^ 2 / 2, eta)]
      (leadingProfiles P h C).axial j := by
    intro j hj
    obtain rfl := Nat.le_zero.mp hj
    filter_upwards [hn] with q hq
    change GlobalSlowProfiles.xProfile (GlobalSlowProfiles.profiles s 0).axial q = P.U q
    rw [GlobalSlowProfiles.profiles_zero, hbase]
    exact AssembledSlowBase.baseFields_axial s.domain C P hD hq.1.le
  have hv : ∀ j ≤ 0, (GlobalSlowProfiles.asSlowProfiles s).flux j =ᶠ[𝓝 (R ^ 2 / 2, eta)]
      (leadingProfiles P h C).flux j := by
    intro j hj
    obtain rfl := Nat.le_zero.mp hj
    filter_upwards [hn] with q hq
    change q.1 * GlobalSlowProfiles.xProfile (GlobalSlowProfiles.profiles s 0).beta q =
      SlowDivergence.radialFlux h 0 P.U q
    rw [GlobalSlowProfiles.profiles_zero, hbase,
      AssembledSlowBase.baseFields_beta_value s.domain C P hD hq.1 hq.2]
    field_simp [(show 0 < q.1 from hq.1).ne']
  have hp : (GlobalSlowProfiles.asSlowProfiles s).pressure 0 =ᶠ[𝓝 (R ^ 2 / 2, eta)]
      (leadingProfiles P h C).pressure 0 := by
    filter_upwards [hn] with q hq
    change GlobalSlowProfiles.xProfile (GlobalSlowProfiles.profiles s 0).pressure q = P.pressure q
    rw [GlobalSlowProfiles.profiles_zero, hbase]
    exact AssembledSlowBase.baseFields_pressure s.domain C P hD hq.1.le
  simp only [SlowResidualMatching.thetaDensity, SlowResidualMatching.zDensity,
    SlowResidualMatching.radiusPoint,
    SlowResidualMatching.angularCoefficient_congr_germ h 0 hv hu hphi,
    SlowResidualMatching.axialCoefficient_congr_germ h 0 hv hu hp, and_self]

section Canonical

variable {S : Set ℝ} {h C rho core : ℝ} {U : Set ℂ}
  {base : Fin 5 → InnerProfile} {s : GlobalSlowProfiles.Scheme S h C}
  {A : SlowRecursion.LocalHierarchy rho U h C base}
  (L : GlobalSlowProfiles.Localization s A core)
  (B0 : GlobalSlowProfiles.BaseAgreement s A core)
  (Z0 : AssembledSlowBase.ZeroOrderSolved s core)

include L B0 Z0

/-- The canonical order-zero stresses of the scheme are the leading stresses. -/
theorem raw_stresses_eq
    (hD : ∀ X, 0 ≤ X → ∀ eta ∈ S, (X, eta) ∈ Ω.carrier)
    (hbase : s.base = AssembledSlowBase.baseFields s.domain C P hD)
    {R eta : ℝ} (hR : 0 < R) (heta : eta ∈ S)
    (hf : ∀ X, 0 < X → X ≤ R ^ 2 / 2 → P.f (X, eta) ≠ 0) :
    SlowStressSupport.stress 2
        (SlowResidualMatching.thetaDensity h C (GlobalSlowProfiles.asSlowProfiles s) 0) (R, eta) =
      LeadingStress.theta P h (R ^ 2 / 2, eta) ∧
    SlowStressSupport.stress 1
        (SlowResidualMatching.zDensity h (GlobalSlowProfiles.asSlowProfiles s) 0) (R, eta) =
      LeadingStress.axial P h (R ^ 2 / 2, eta) := by
  have hL : CoordinateAlgebra.L h eta ≠ 0 := s.domain.denominator eta heta
  have hslice : ∀ X, 0 ≤ X → (X, eta) ∈ Ω.carrier := fun X hX ↦ hD X hX eta heta
  constructor
  · have hd : ∀ r ∈ Ioo 0 R, HasDerivAt (fun t ↦ weightedTheta P h t eta)
        (-SlowResidualMatching.thetaDensity h C (GlobalSlowProfiles.asSlowProfiles s) 0
          (r, eta)) r := by
      intro r hr
      have hrpos : 0 < r := hr.1
      have hxr : r ^ 2 / 2 ≤ R ^ 2 / 2 :=
        div_le_div_of_nonneg_right ((sq_le_sq₀ hr.1.le hR.le).2 hr.2.le) (by norm_num)
      have hden := (scheme_zero_densities_eq P s hD hbase r heta).1.trans
        (leading_thetaDensity P h C s.nonzero_scale hr.1
          (hslice _ (by positivity)) (hf _ (by positivity) hxr) hL)
      rw [hden, neg_neg]
      exact weightedTheta_hasDerivAt P h (hslice _ (by positivity))
    have he := stress_eq_of_weighted_derivative 2
      (SlowResidualMatching.thetaDensity h C (GlobalSlowProfiles.asSlowProfiles s) 0)
      (fun r ↦ weightedTheta P h r eta) hR
      (continuous_iff_continuousAt.mpr fun r ↦
        (weightedTheta_hasDerivAt P h
          (hslice (r ^ 2 / 2) (by positivity))).continuousAt).continuousOn
      (by simp [weightedTheta, primitive_at_axis]) hd
      ((SlowStressSupport.slice_smooth
        (AssembledSlowBase.thetaDensity_smooth L B0 Z0 0) heta).continuous.intervalIntegrable 0 R)
    have hf0 := hf _ (by positivity) le_rfl
    rw [he]
    unfold weightedTheta LeadingStress.theta Profiles.angularLag Profiles.H
    dsimp only
    field_simp
  · have hd : ∀ r ∈ Ioo 0 R, HasDerivAt (fun t ↦ weightedAxial P h t eta)
        (-SlowResidualMatching.zDensity h (GlobalSlowProfiles.asSlowProfiles s) 0 (r, eta)) r := by
      intro r _
      have hden := (scheme_zero_densities_eq P s hD hbase r heta).2.trans
        (leading_zDensity P h C (hslice _ (by positivity)) hL)
      rw [hden, neg_neg]
      exact weightedAxial_hasDerivAt P h (hslice _ (by positivity))
    have he := stress_eq_of_weighted_derivative 1
      (SlowResidualMatching.zDensity h (GlobalSlowProfiles.asSlowProfiles s) 0)
      (fun r ↦ weightedAxial P h r eta) hR
      (continuous_iff_continuousAt.mpr fun r ↦
        (weightedAxial_hasDerivAt P h
          (hslice (r ^ 2 / 2) (by positivity))).continuousAt).continuousOn
      (by simp [weightedAxial, primitive_at_axis]) hd
      ((SlowStressSupport.slice_smooth
        (AssembledSlowBase.zDensity_smooth L B0 Z0 0) heta).continuous.intervalIntegrable 0 R)
    rw [he]
    unfold weightedAxial LeadingStress.axial Profiles.axialLag
    dsimp only
    rw [show 2 * (R ^ 2 / 2) = R ^ 2 by ring, Real.sqrt_sq hR.le]
    field_simp
    ring

/-- The extended stress slots equal the leading stress pair. The nonvanishing
condition is on the radial slice being evaluated. -/
theorem coefficients_stress_zero_eq (hI : Icc (-1 : ℝ) 1 ⊆ S)
    (hD : ∀ X, 0 ≤ X → ∀ eta ∈ S, (X, eta) ∈ Ω.carrier)
    (hbase : s.base = AssembledSlowBase.baseFields s.domain C P hD)
    {p : InnerPoint} (hX : 0 ≤ p.1) (heta : |p.2| ≤ 1)
    (hf : ∀ X, 0 < X → X ≤ p.1 → P.f (X, p.2) ≠ 0) :
    (AssembledSlowBase.coefficients L B0 Z0 hI).stressTheta 0 p = LeadingStress.theta P h p ∧
      (AssembledSlowBase.coefficients L B0 Z0 hI).stressAxial 0 p = LeadingStress.axial P h p := by
  have hc := AssembledSlowBase.coefficients_stress_eq L B0 Z0 hI 0 hX heta
  rcases p with ⟨X, eta⟩
  dsimp only at hX heta hf hc ⊢
  by_cases hzero : X = 0
  · subst X
    constructor
    · rw [hc.1]
      simp [SlowResidualMatching.thetaStress, SlowResidualMatching.fromRadius,
        SlowStressSupport.stress, LeadingStress.theta]
    · rw [hc.2]
      simp [SlowResidualMatching.zStress, SlowResidualMatching.fromRadius,
        SlowStressSupport.stress, LeadingStress.axial]
  let R := Real.sqrt (2 * X)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 / 2 = X := by grind
  have hs := raw_stresses_eq P L B0 Z0 hD hbase hR (hI (abs_le.mp heta))
    (fun Y hY hYX ↦ hf Y hY (by simpa only [hR2] using hYX))
  constructor
  · rw [hc.1]
    change SlowStressSupport.stress 2 _ (R, eta) = _
    simpa only [hR2] using hs.1
  · rw [hc.2]
    change SlowStressSupport.stress 1 _ (R, eta) = _
    simpa only [hR2] using hs.2

end Canonical

end NavierStokes.ZerothStressIdentity
