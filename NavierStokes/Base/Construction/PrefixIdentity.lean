/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Bounds.Residual
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# The curl of the finite slow potentials

Section 5.4 applies the Borel cutoffs to vector potentials, so the summed field stays
divergence-free. The finite prefixes use the average of the axial coefficient as streamfunction
and the primitive of the angular coefficient. By the radial flux formula and the fundamental
theorem of calculus their curl is the finite slow field, and the prefix stress force is the
tangential stress force of the slow stresses.

## Main results

* `prefixVelocity_eq_slowVelocity`: off the axis the prefix velocity is the finite slow velocity.
* `prefixStressForce_eq`: the prefix stress force is the tangential stress force.
* `finiteIdentities_of_coefficients`: the finite identity required by the Borel residual
  estimates.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 5.4: the Stokes streamfunctions and vector potentials (5.27), whose curl gives the radial
  and axial velocity coefficients.
-/

noncomputable section

namespace NavierStokes.BasePrefixIdentity

open Set Filter
open scoped Topology ContDiff


open SlowBorelBase (Inner Chart Coefficients SmoothCoefficients)

/-- Differentiating the primitive gives the radial average identity. -/
private theorem average_radial_identity {U : Inner → ℝ} (hU : ContDiff ℝ ∞ U) (w : Inner) :
    ProfileHistories.average U w + w.1 * SimilarityProfile.partialX (ProfileHistories.average U) w =
      U w := by
  have he : ProfileHistories.primitive U =
      fun y ↦ y.1 * ProfileHistories.average U y :=
    funext (ProfileHistories.primitive_eq_mul_average U)
  have hf : HasFDerivAt (fun y : Inner ↦ y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    hasFDerivAt_fst
  have hd := hf.fun_mul
    ((SlowBorelBase.average_smooth hU).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hi := congrFun (SlowBorelBase.partialX_primitive hU) w
  rw [he] at hi
  unfold SimilarityProfile.partialX at hi ⊢
  rw [hd.fderiv] at hi
  simpa [add_comm] using hi

/-- The direct finite profile and the finite Borel prefix have the same local
germ throughout the past-time chart. -/
theorem physicalUncutPrefix_germ {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (b : ℝ) (f : ℕ → Inner → ℝ) (J : ℕ) {p : Chart} (hp : p.1 < 1) :
    SlowBorelBase.physicalUncutPrefix h b f J =ᶠ[𝓝 p] SlowExpansionResidual.finiteProfile J h b
        f := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with y hy
  exact SlowBorelBase.physicalUncutPrefix_eq_finiteProfile hh hh1 b f J hy

/-- The radial derivative of an uncut physical prefix is the finite profile of the `X` derivatives,
with exponent lowered by one. -/
private theorem partialS_physicalUncutPrefix {h b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (J : ℕ) (f : ℕ → Inner → ℝ) {p : Chart} (hp : p.1 < 1)
    (hf : ∀ n ≤ J, DifferentiableAt ℝ (f n) (SimilarityProfile.inner h p)) :
    AxisymmetricFields.partialS (SlowBorelBase.physicalUncutPrefix h b f J) p =
      SlowExpansionResidual.finiteProfile J h (b - 1) (fun n ↦ SimilarityProfile.partialX (f n))
          p := by
  change fderiv ℝ _ p (0, (1, 0)) = _
  rw [(physicalUncutPrefix_germ hh hh1 b f J hp).fderiv_eq]
  exact SlowExpansionResidual.partialS_finiteProfile hh hh1 J f hp hf

/-- The coefficient family whose flux is constructed from its axial history. -/
noncomputable def profiles (h : ℝ) (d : Coefficients) : SlowExpansionResidual.SlowProfiles where
  phi := d.phi
  axial := d.axial
  pressure := d.pressure
  flux n := SlowDivergence.radialFlux h (SlowExpansionResidual.slowOrder h n) (d.axial n)

/-- The prefix stream gives the slow axial velocity through `ψ + s ∂_s ψ`. -/
private theorem prefixStream_axial {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {d : Coefficients} (hd : SmoothCoefficients d) (J : ℕ) (C : ℝ)
    {p : Chart} (hp : p.1 < 1) :
    BaseResidual.prefixStream J h C d p + p.2.1 *
        AxisymmetricFields.partialS (BaseResidual.prefixStream J h C d) p =
      SlowExpansionResidual.slowAxial J h (profiles h d) p := by
  have hq := SimilarityProfile.q_pos hh hh1 hp
  rw [BaseResidual.prefixStream, SlowBorelBase.physicalUncutPrefix_eq_finiteProfile hh hh1 _ _ _ hp]
  rw [partialS_physicalUncutPrefix hh hh1 J _ hp
    (fun n
        _ ↦ ((SlowBorelBase.bundleComponent_smooth hd C 0 n).differentiable
          (by simp)).differentiableAt)]
  simp only [SlowExpansionResidual.slowAxial, SlowExpansionResidual.axialExponent, profiles,
      SlowExpansionResidual.finiteProfile, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  change SimilarityProfile.pullback h (-CoordinateAlgebra.A h + SlowExpansionResidual.slowOrder h n)
      (ProfileHistories.average (d.axial n)) p +
      p.2.1 *
          SimilarityProfile.pullback h
          (-CoordinateAlgebra.A h - 1 + SlowExpansionResidual.slowOrder h n)
        (SimilarityProfile.partialX (ProfileHistories.average (d.axial n))) p =
    SimilarityProfile.pullback h (-CoordinateAlgebra.A h + SlowExpansionResidual.slowOrder h n)
        (d.axial n) p
  have hi := average_radial_identity (hd.axial n) (SimilarityProfile.inner h p)
  rw [show -CoordinateAlgebra.A h - 1 + SlowExpansionResidual.slowOrder h n =
    (-CoordinateAlgebra.A h + SlowExpansionResidual.slowOrder h n) - 1 by ring]
  simp only [SimilarityProfile.pullback, Real.rpow_sub_one hq.ne']
  rw [← hi]
  simp only [SimilarityProfile.inner, SimilarityProfile.X]
  ring

/-- The radial derivative of the prefix swirl potential gives the slow swirl, up to sign. -/
private theorem prefixSwirl_radial {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {d : Coefficients} (hd : SmoothCoefficients d) (J : ℕ) (C : ℝ)
    {p : Chart} (hp : p.1 < 1) :
    -AxisymmetricFields.partialS (BaseResidual.prefixSwirl J h C d) p =
      SlowExpansionResidual.slowSwirl J h C (profiles h d) p := by
  rw [BaseResidual.prefixSwirl, partialS_physicalUncutPrefix hh hh1 J _ hp
    (fun n
        _ ↦ ((SlowBorelBase.bundleComponent_smooth hd C 1 n).differentiable
          (by simp)).differentiableAt)]
  have he : (fun n ↦ SimilarityProfile.partialX (SlowBorelBase.bundleComponent C d 1 n)) =
      fun n w ↦ -C⁻¹ * d.phi n w := by
    funext n
    exact SlowBorelBase.partialX_swirl_primitive (hd.phi n) C
  rw [he]
  simp only [SlowExpansionResidual.slowSwirl, SlowExpansionResidual.angularExponent, profiles,
      SlowExpansionResidual.finiteProfile, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  simp only [SimilarityProfile.pullback]
  rw [show 1 / 2 - CoordinateAlgebra.A h - 1 + SlowExpansionResidual.slowOrder h n =
    -CoordinateAlgebra.A h - 1 / 2 + SlowExpansionResidual.slowOrder h n by ring]
  ring

/-- The axial derivative of the prefix stream gives the slow radial flux. -/
private theorem prefixStream_flux {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {d : Coefficients} (hd : SmoothCoefficients d) (J : ℕ) (C : ℝ)
    {p : Chart} (hp : p.1 < 1) :
    -p.2.1 * AxisymmetricFields.partialZ (BaseResidual.prefixStream J h C d) p =
      SlowExpansionResidual.slowFlux J h (profiles h d) p := by
  have hq := SimilarityProfile.q_pos hh hh1 hp
  have hZ : AxisymmetricFields.partialZ (BaseResidual.prefixStream J h C d) p =
      SlowExpansionResidual.finiteProfile J h (-CoordinateAlgebra.A h - CoordinateAlgebra.D h)
        (fun n ↦
            SimilarityProfile.Z h (-CoordinateAlgebra.A h + SlowExpansionResidual.slowOrder h n)
          (SlowBorelBase.bundleComponent C d 0 n)) p := by
    change fderiv ℝ _ p (0, (0, 1)) = _
    rw [BaseResidual.prefixStream, (physicalUncutPrefix_germ hh hh1 _ _ J hp).fderiv_eq]
    exact SlowExpansionResidual.partialZ_finiteProfile hh hh1 J _ hp
      (fun n
          _ ↦ ((SlowBorelBase.bundleComponent_smooth hd C 0 n).differentiable
            (by simp)).differentiableAt)
  rw [hZ]
  simp only [SlowExpansionResidual.slowFlux, profiles, SlowExpansionResidual.finiteProfile,
      Finset.mul_sum, zero_add]
  apply Finset.sum_congr rfl
  intro n _
  change -p.2.1 * SimilarityProfile.pullback h
      (-CoordinateAlgebra.A h - CoordinateAlgebra.D h + SlowExpansionResidual.slowOrder h n)
      (SimilarityProfile.Z h (-CoordinateAlgebra.A h + SlowExpansionResidual.slowOrder h n)
        (ProfileHistories.average (d.axial n))) p =
    SimilarityProfile.pullback h (SlowExpansionResidual.slowOrder h n)
      (SlowDivergence.radialFlux h (SlowExpansionResidual.slowOrder h n) (d.axial n)) p
  rw [show -CoordinateAlgebra.A h - CoordinateAlgebra.D h + SlowExpansionResidual.slowOrder h n =
    SlowExpansionResidual.slowOrder h n - 1 by unfold CoordinateAlgebra.A CoordinateAlgebra.D; ring]
  -- The history flux is `-X` times the `Z` derivative of the averaged stream coefficient.
  have hflux : SlowDivergence.radialFlux h (SlowExpansionResidual.slowOrder h n) (d.axial n)
      (SimilarityProfile.inner h p) = -(SimilarityProfile.inner h p).1 *
        SimilarityProfile.Z h (-CoordinateAlgebra.A h + SlowExpansionResidual.slowOrder h n)
          (ProfileHistories.average (d.axial n)) (SimilarityProfile.inner h p) := by
    have hi := average_radial_identity (hd.axial n) (SimilarityProfile.inner h p)
    unfold SlowDivergence.radialFlux SimilarityProfile.Z CoordinateAlgebra.axialCoeff
    rw [← hi]
    simp only [CoordinateAlgebra.A, CoordinateAlgebra.D, div_eq_mul_inv]
    ring
  simp only [SimilarityProfile.pullback, Real.rpow_sub_one hq.ne', hflux]
  simp only [SimilarityProfile.inner, SimilarityProfile.X]
  ring

/-- The physical similarity coordinates range inside this open half strip. -/
noncomputable def profileWindow : Set Inner := Ioi 0 ×ˢ Ioo (-1) 1

/-- Before the terminal time and off the axis, the inner similarity point lies in the profile
window. -/
private theorem inner_mem_profileWindow {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : Chart} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    SimilarityProfile.inner h p ∈ profileWindow := by
  refine ⟨LeadingStress.inner_X_pos hh hh1 ht hs, ?_⟩
  have he := SimilarityProfile.eta_sq_lt_one hh hh1 ht
  exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp he)

/-- Only scalar coefficient values and the flux identity are needed
to identify the reconstructed velocity. -/
structure VelocityMatches (h : ℝ) (d : Coefficients)
    (f : SlowExpansionResidual.SlowProfiles) : Prop where
  /-- Every angular profile coefficient agrees with the slow profile on the profile window. -/
  phi : ∀ n, EqOn (d.phi n) (f.phi n) profileWindow
  /-- Every axial profile coefficient agrees with the slow profile on the profile window. -/
  axial : ∀ n, EqOn (d.axial n) (f.axial n) profileWindow
  /-- The radial flux reconstructed from each axial coefficient agrees with the slow-profile
  flux. -/
  flux : ∀ n, EqOn
    (SlowDivergence.radialFlux h (SlowExpansionResidual.slowOrder h n) (d.axial n))
    (f.flux n) profileWindow

/-- Finite profiles agree when their coefficients agree at the inner similarity point. -/
private theorem finiteProfile_eq_of_values (J : ℕ) (h b : ℝ)
    {f g : ℕ → Inner → ℝ} {p : Chart}
    (he : ∀ n ≤ J, f n (SimilarityProfile.inner h p) = g n (SimilarityProfile.inner h p)) :
    SlowExpansionResidual.finiteProfile J h b f p =
      SlowExpansionResidual.finiteProfile J h b g p := by
  apply Finset.sum_congr rfl
  intro n hn
  unfold SimilarityProfile.pullback
  rw [he n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]

/-- Off the axis and before the terminal time, the prefix velocity is the finite slow velocity. -/
private theorem prefixVelocity_eq_slowVelocity {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {d : Coefficients} (hd : SmoothCoefficients d) {f : SlowExpansionResidual.SlowProfiles}
    (hm : VelocityMatches h d f) (J : ℕ) (C : ℝ)
    {t : ℝ} (ht : t < 1) (x : ℝ^3)
    (hs : 0 < AxisymmetricFields.radialEnergy x) :
    BaseResidual.prefixVelocity J h C d (t, x) =
      SlowExpansionResidual.slowVelocity J h C f (t, x) := by
  -- The finite curl is the slow field with the flux built from the axial history.
  have hprof : BaseResidual.prefixVelocity J h C d (t, x) =
      SlowExpansionResidual.slowVelocity J h C (profiles h d) (t, x) := by
    have hH := (SlowBorelBase.physicalUncutPrefix_smoothAt hh hh1
      (SlowBorelBase.bundleComponent_smooth hd C 0) (-CoordinateAlgebra.A h) J
      (p := AxisymmetricFields.profilePoint t x) ht).differentiableAt (by simp)
    have hK := (SlowBorelBase.physicalUncutPrefix_smoothAt hh hh1
      (SlowBorelBase.bundleComponent_smooth hd C 1) (1 / 2 - CoordinateAlgebra.A h) J
      (p := AxisymmetricFields.profilePoint t x) ht).differentiableAt (by simp)
    change DifferentiableAt ℝ (BaseResidual.prefixStream J h C d)
      (AxisymmetricFields.profilePoint t x) at hH
    change DifferentiableAt ℝ (BaseResidual.prefixSwirl J h C d)
      (AxisymmetricFields.profilePoint t x) at hK
    have hu := prefixStream_axial hh hh1 hd J C (p := AxisymmetricFields.profilePoint t x) ht
    have hf := prefixSwirl_radial hh hh1 hd J C (p := AxisymmetricFields.profilePoint t x) ht
    have hv := prefixStream_flux hh hh1 hd J C (p := AxisymmetricFields.profilePoint t x) ht
    change AxisymmetricFields.velocity (BaseResidual.prefixStream J h C d)
      (BaseResidual.prefixSwirl J h C d) (t, x) = _
    rw [SlowExpansionResidual.slowVelocity_components]
    ext i
    fin_cases i
    · change AxisymmetricFields.velocity (BaseResidual.prefixStream J h C d)
        (BaseResidual.prefixSwirl J h C d) (t, x) 0 = _
      rw [AxisymmetricFields.velocity_zero _ _ _ _ hH hK, ← hf, ← hv]
      norm_num [AxisymmetricResidual.pack, ProblemStatement.coordinateVector, PiLp.single_apply]
      dsimp only [AxisymmetricFields.profilePoint]
      field_simp [hs.ne']
    · change AxisymmetricFields.velocity (BaseResidual.prefixStream J h C d)
        (BaseResidual.prefixSwirl J h C d) (t, x) 1 = _
      rw [AxisymmetricFields.velocity_one _ _ _ _ hH hK, ← hf, ← hv]
      norm_num [AxisymmetricResidual.pack, ProblemStatement.coordinateVector, PiLp.single_apply]
      dsimp only [AxisymmetricFields.profilePoint]
      field_simp [hs.ne']; ring
    · change AxisymmetricFields.velocity (BaseResidual.prefixStream J h C d)
        (BaseResidual.prefixSwirl J h C d) (t, x) 2 = _
      rw [AxisymmetricFields.velocity_two _ _ _ _ hH hK]
      simp only [Fin.isValue, Fin.reduceFinMk, AxisymmetricResidual.pack_two] at hu ⊢
      exact hu
  rw [hprof]
  have hw := inner_mem_profileWindow hh hh1 (p := AxisymmetricFields.profilePoint t x) ht hs
  have hv : SlowExpansionResidual.slowFlux J h (profiles h d)
      (AxisymmetricFields.profilePoint t x) =
      SlowExpansionResidual.slowFlux J h f (AxisymmetricFields.profilePoint t x) :=
    finiteProfile_eq_of_values J h 0 (fun n _ ↦ hm.flux n hw)
  have hu : SlowExpansionResidual.slowAxial J h (profiles h d)
      (AxisymmetricFields.profilePoint t x) =
      SlowExpansionResidual.slowAxial J h f (AxisymmetricFields.profilePoint t x) :=
    finiteProfile_eq_of_values J h _ (fun n _ ↦ hm.axial n hw)
  have hf : SlowExpansionResidual.slowSwirl J h C (profiles h d)
      (AxisymmetricFields.profilePoint t x) =
      SlowExpansionResidual.slowSwirl J h C f (AxisymmetricFields.profilePoint t x) := by
    exact congrArg (fun r : ℝ ↦ C⁻¹ * r)
      (finiteProfile_eq_of_values J h _ (fun n _ ↦ hm.phi n hw))
  rw [SlowExpansionResidual.slowVelocity_components, SlowExpansionResidual.slowVelocity_components,
    hv, hu, hf]

/-- The remaining agreements concern scalar pressure and the canonical
stress primitives. No finite-field or residual identity is an input. -/
structure CoefficientMatches (h C : ℝ) (d : Coefficients)
    (f : SlowExpansionResidual.SlowProfiles) : Prop extends VelocityMatches h d f where
  /-- Every pressure coefficient agrees with the slow profile on the profile window. -/
  pressure : ∀ n, EqOn (d.pressure n) (f.pressure n) profileWindow
  /-- Every angular stress coefficient agrees with the slow residual on the profile window. -/
  stressTheta : ∀ n, EqOn (d.stressTheta n) (SlowResidualMatching.thetaStress h C f n) profileWindow
  /-- Every axial stress coefficient agrees with the slow residual on the profile window. -/
  stressAxial : ∀ n, EqOn (d.stressAxial n) (SlowResidualMatching.zStress h f n) profileWindow

/-- Coefficients that agree on the open profile window have the same germ at each window point. -/
private theorem coefficient_germ {f g : Inner → ℝ} (he : EqOn f g profileWindow)
    {w : Inner} (hw : w ∈ profileWindow) : f =ᶠ[𝓝 w] g := by
  filter_upwards [(isOpen_Ioi.prod isOpen_Ioo).mem_nhds hw] with y hy
  exact he hy

/-- Coefficients that agree on the window give prefixes with the same germ as the finite
profile. -/
private theorem prefixProfile_germ_of_coefficients {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (J : ℕ) (b : ℝ) {f g : ℕ → Inner → ℝ}
    (he : ∀ n, EqOn (f n) (g n) profileWindow)
    {p : Chart} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    SlowBorelBase.physicalUncutPrefix h b f J =ᶠ[𝓝 p]
      SlowExpansionResidual.finiteProfile J h b g := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds ht,
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).mem_nhds hs]
    with y hyt hys
  rw [SlowBorelBase.physicalUncutPrefix_eq_finiteProfile hh hh1 b f J hyt]
  exact finiteProfile_eq_of_values J h b (fun n _ ↦ he n (inner_mem_profileWindow hh hh1 hyt hys))

/-- On the annular past the prefix stress force is the tangential stress force of the slow
stresses. -/
theorem prefixStressForce_eq {h C : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {d : Coefficients} {f : SlowExpansionResidual.SlowProfiles}
    (hm : CoefficientMatches h C d f) (J : ℕ) {z : ProblemStatement.SpaceTime}
    (hz : z ∈ BaseResidual.annularPast) :
    BaseResidual.prefixStressForce J h C d z =
      SlowResidualMatching.tangentialStressForce
        (SlowResidualMatching.physicalThetaStress J h C f)
        (SlowResidualMatching.physicalZStress J h f) z.1 z.2 := by
  have htheta := prefixProfile_germ_of_coefficients hh hh1 J (-CoordinateAlgebra.A h - 1 / 2)
    (f := SlowBorelBase.bundleComponent C d 3) hm.stressTheta
    (p := AxisymmetricFields.profilePoint z.1 z.2) hz.1 hz.2
  have haxial := prefixProfile_germ_of_coefficients hh hh1 J (-CoordinateAlgebra.A h - 1 / 2)
    (f := SlowBorelBase.bundleComponent C d 4) hm.stressAxial
    (p := AxisymmetricFields.profilePoint z.1 z.2) hz.1 hz.2
  change BaseResidual.prefixStressTheta J h C d =ᶠ[𝓝 (AxisymmetricFields.profilePoint z.1 z.2)]
    SlowResidualMatching.physicalThetaStress J h C f at htheta
  change BaseResidual.prefixStressAxial J h C d =ᶠ[𝓝 (AxisymmetricFields.profilePoint z.1 z.2)]
    SlowResidualMatching.physicalZStress J h f at haxial
  unfold BaseResidual.prefixStressForce BaseResidual.stressForce
    SlowResidualMatching.tangentialStressForce
  unfold LeadingStress.radialDivergence SimilarityProfile.partialS
  rw [htheta.eq_of_nhds, htheta.fderiv_eq, haxial.eq_of_nhds, haxial.fderiv_eq]

/-- The finite identity required by the Borel residual estimates, derived
from the finite potentials and scalar recurrence data. -/
theorem finiteIdentities_of_coefficients {h C : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {d : Coefficients} (hd : SmoothCoefficients d) {f : SlowExpansionResidual.SlowProfiles}
    (hm : CoefficientMatches h C d f)
    (hTheta : ∀ n,
        SlowStressSupport.Smooth (Ioo (-1) 1) (SlowResidualMatching.thetaDensity h C f n))
    (hZ : ∀ n, SlowStressSupport.Smooth (Ioo (-1) 1) (SlowResidualMatching.zDensity h f n))
    (hp : ∀ n, ∀ w ∈ profileWindow, SlowExpansionResidual.pressureCoefficient h C f n w = 0) :
    BaseResidual.FiniteIdentities h C d f := by
  intro J z hz
  have hw := inner_mem_profileWindow hh hh1 (p := AxisymmetricFields.profilePoint z.1 z.2) hz.1 hz.2
  have hv :
      BaseResidual.prefixVelocity J h C d =ᶠ[𝓝 z] SlowExpansionResidual.slowVelocity J h C f := by
    filter_upwards [BaseResidual.annularPast_isOpen.mem_nhds hz] with w hw
    exact prefixVelocity_eq_slowVelocity hh hh1 hd hm.toVelocityMatches J C hw.1 w.2 hw.2
  have hpr :
      BaseResidual.prefixPressure J h C d =ᶠ[𝓝 z] SlowExpansionResidual.slowPressureField J h f :=
    (prefixProfile_germ_of_coefficients hh hh1 J (-2 * CoordinateAlgebra.A h)
      (f := SlowBorelBase.bundleComponent C d 2) hm.pressure
      (p := AxisymmetricFields.profilePoint z.1 z.2) hz.1 hz.2).comp_tendsto
        (AxisymmetricFields.contDiff_profilePoint (n := ∞)).continuous.continuousAt
  rw [ResidualRegularity.residual_congr hv hpr, prefixStressForce_eq hh hh1 hm J hz]
  -- Matched coefficients are smooth at the inner similarity point.
  have hsm {g k : Inner → ℝ} (hg : ContDiff ℝ ∞ g) (he : EqOn g k profileWindow) :
      ContDiffAt ℝ ∞ k (SimilarityProfile.inner h (AxisymmetricFields.profilePoint z.1 z.2)) :=
    hg.contDiffAt.congr_of_eventuallyEq (coefficient_germ he hw).symm
  have hflux (n : ℕ) : ContDiffAt ℝ ∞ (f.flux n)
      (SimilarityProfile.inner h (AxisymmetricFields.profilePoint z.1 z.2)) := by
    set w := SimilarityProfile.inner h (AxisymmetricFields.profilePoint z.1 z.2)
    have hs : w.2 ^ 2 ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨hw.2.1.le, hw.2.2.le⟩)
    exact (SlowDivergence.radialFlux_smoothAt SlowBorelBase.globalRadialDomain
      (hd.axial n).contDiffOn h (SlowExpansionResidual.slowOrder h n) (mem_univ _)
        (CoordinateAlgebra.L_pos hh.le hh1 hs).ne').congr_of_eventuallyEq
      (coefficient_germ (hm.flux n) hw).symm
  exact SlowResidualMatching.navierStokesResidual_eq_stress_add_truncation isOpen_Ioo hh hh1 J C f
    (fun n _ ↦ hTheta n) (fun n _ ↦ hZ n) hz.1 hz.2 hw.2
    (fun n _ ↦ (hflux n).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (fun n _ ↦ (hsm (hd.phi n) (hm.phi n)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (fun n _ ↦ (hsm (hd.axial n) (hm.axial n)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (fun n _ ↦ (hsm (hd.pressure n) (hm.pressure n)).differentiableAt (by simp))
    (fun n _ ↦ hp n _ hw)

end NavierStokes.BasePrefixIdentity
