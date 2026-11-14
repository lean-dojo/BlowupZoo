/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Torus.FourierAlias
public import NavierStokes.Profiles.Radial.Pullback
public import NavierStokes.Analysis.Smooth.Families.FamilyTorusInverse

/-!
# Uniform seminorm bounds for families of exact Fourier aliases

These bounds give the flatness (8.8) of the cutoff remainder in Lemma 8.2, which Sections 9.2 to 9.4
of the paper use. A compactly supported transport primitive differs from the exact one by an alias
term; since the torus inverse (8.10) has a finite derivative loss, finitely many integrations by
parts of the same exact integral give any chosen power of the inverse frequency, as in Step 3 of the
proof of Lemma 8.2.

Real sources are handled through `complexify` and the real part of the complex inverse, with the
torus mean removed first. The real inverse loses five derivatives and the mean removal four, with
constants independent of the source and the parameter set. The inverse of a smooth, periodic,
zero-mean and radially supported source has the same properties after one slow derivative, so the
class `Admissible` is closed under the integration by parts step.

## Main definitions

* `complexify`: a real function viewed as complex valued.
* `realInverse`, `realCentered`: the real directional torus inverse and the real mean removal.
* `familyInverse`: the family torus inverse with the radial and slow variables as parameters.
* `Admissible`: the sources to which integration by parts applies.

## Main results

* `realInverse_finiteJets`, `realCentered_finiteJets`: finite derivative loss of the real inverse
  and of the mean removal.
* `familyInverse_solves`: the family inverse solves the directional transport equation.
* `admissible_slowDeriv_familyInverse`, `admissible_complexify`: admissibility is preserved by one
  integration by parts, and holds for complexified real sources.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 8.2, Step 3: the torus inverse bound (8.10) and the repeated integration by
  parts in the full radial integral.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Interval Topology BigOperators

namespace NavierStokes.UniformFourierAlias

open TorusInverse JetBounds

section JetOperations

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A jet bound of order `m + 1` gives a jet bound of order `m` for a directional derivative along a
unit vector. -/
theorem finiteJetBound_fixedPartial {f : D → E} (hf : ContDiff ℝ ∞ f)
    {s : Set D} {C : ℝ} {m : ℕ} (hb : FiniteJetBound (m + 1) f s C)
    (v : D) (hv : ‖v‖ ≤ 1) :
    FiniteJetBound m (fun x ↦ fderiv ℝ f x v) s C := by
  intro j hj z hz
  have h := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (c := v)
    (hf.fderiv_right (by simp)).contDiffAt (Core.natCast_le_infty j) (x := z)
  rw [norm_iteratedFDeriv_fderiv] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans
    (by simpa only [one_mul] using hb (j + 1) (Nat.add_le_add_right hj 1) z hz))

end JetOperations

section IterationBounds

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A class closed under `slowDeriv ∘ J` contains every iterated source jet. -/
theorem sourceJet_mem (G : (ℝ × E → F) → Prop) (J : (ℝ × E → F) → ℝ × E → F)
    (hclosed : ∀ f, G f → G (RadialAlias.slowDeriv (J f))) (p : ℕ)
    {f : ℝ × E → F} (hf : G f) : G (RadialAlias.sourceJet J f p) := by
  induction p with
  | zero => exact hf
  | succ p ih =>
    rw [RadialAlias.sourceJet_succ]
    exact hclosed _ ih

end IterationBounds

section RealTransfer

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real function viewed as complex valued. -/
noncomputable def complexify (f : D → ℝ) (z : D) : ℂ := f z

/-- Complexification preserves smoothness. -/
private theorem complexify_smooth {f : D → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (complexify f) := Complex.ofRealCLM.contDiff.comp hf

/-- Complexification preserves the norms of all derivatives. -/
theorem norm_iteratedFDeriv_complexify {f : D → ℝ} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (z : D) :
    ‖iteratedFDeriv ℝ m (complexify f) z‖ = ‖iteratedFDeriv ℝ m f z‖ :=
  Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (Core.natCast_le_infty m)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Complexification preserves radial support. -/
private theorem complexify_supported {a b : ℝ} {f : ℝ × E → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (complexify f) :=
  fun _ hz ↦ hs fun h ↦ hz (by simp only [complexify, h, Complex.ofReal_zero])

/-- The transport primitive commutes with complexification. -/
private theorem totalIntegral_complexify (M : ℝ) (v : E) (f : ℝ × E → ℝ) :
    TransportPrimitive.totalIntegral M v (complexify f) =
      complexify (TransportPrimitive.totalIntegral M v f) := by
  funext z
  exact Complex.ofRealLI.integral_comp_comm (fun u ↦ f (TransportPrimitive.shift M v z u))

/-- The derivative norms of the transport primitive are unchanged by complexification. -/
theorem norm_iteratedFDeriv_totalIntegral_complexify {a b M : ℝ} {v : E}
    {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (m : ℕ) (z : ℝ × E) :
    ‖iteratedFDeriv ℝ m (TransportPrimitive.totalIntegral M v (complexify f)) z‖ =
      ‖iteratedFDeriv ℝ m (TransportPrimitive.totalIntegral M v f) z‖ := by
  rw [totalIntegral_complexify]
  exact norm_iteratedFDeriv_complexify (TransportPrimitive.totalIntegral_contDiff hf hs) m z

end RealTransfer

section ParameterGeometry

variable {S F : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Reassociate radial, slow, and torus variables without changing the norm. -/
noncomputable def toProduct (f : ℝ × (S × Plane) → F) (z : (ℝ × S) × Plane) : F :=
  f (z.1.1, (z.1.2, z.2))

/-- The inverse of `toProduct`. -/
noncomputable def fromProduct (f : (ℝ × S) × Plane → F) (z : ℝ × (S × Plane)) : F :=
  f ((z.1, z.2.1), z.2.2)

/-- Reassociation preserves smoothness. -/
theorem toProduct_smooth {f : ℝ × (S × Plane) → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (toProduct f) :=
  hf.comp (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).toContinuousLinearEquiv.contDiff

/-- The inverse reassociation preserves smoothness. -/
private theorem fromProduct_smooth {f : (ℝ × S) × Plane → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fromProduct f) :=
  hf.comp (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).symm.toContinuousLinearEquiv.contDiff

/-- Reassociation preserves derivative norms. -/
theorem norm_iteratedFDeriv_toProduct (f : ℝ × (S × Plane) → F)
    (m : ℕ) (z : (ℝ × S) × Plane) :
    ‖iteratedFDeriv ℝ m (toProduct f) z‖ =
      ‖iteratedFDeriv ℝ m f (z.1.1, (z.1.2, z.2))‖ :=
  (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).norm_iteratedFDeriv_comp_right f z m

/-- The inverse reassociation preserves derivative norms. -/
theorem norm_iteratedFDeriv_fromProduct (f : (ℝ × S) × Plane → F)
    (m : ℕ) (z : ℝ × (S × Plane)) :
    ‖iteratedFDeriv ℝ m (fromProduct f) z‖ =
      ‖iteratedFDeriv ℝ m f ((z.1, z.2.1), z.2.2)‖ :=
  (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).symm.norm_iteratedFDeriv_comp_right f z m

omit [NormedSpace ℝ F] [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- A radially supported source, reassociated, vanishes outside the radial parameter slab. -/
private theorem toProduct_eq_zero_of_radiallySupported {a b : ℝ} {f : ℝ × (S × Plane) → F}
    (hs : RadialAlias.RadiallySupported a b f) :
    ∀ p : ℝ × S, p ∉ Prod.fst ⁻¹' Icc a b → ∀ Y, toProduct f (p, Y) = 0 :=
  fun p hp Y ↦ by_contra fun hn ↦ hp (@hs (p.1, (p.2, Y)) hn)

omit [NormedSpace ℝ F] [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- A function whose reassociation vanishes outside the radial parameter slab is radially
supported. -/
private theorem radiallySupported_of_toProduct {a b : ℝ} {f : ℝ × (S × Plane) → F}
    (h : ∀ p : ℝ × S, p ∉ Prod.fst ⁻¹' Icc a b → ∀ Y, toProduct f (p, Y) = 0) :
    RadialAlias.RadiallySupported a b f :=
  fun z hz ↦ by_contra fun hn ↦ hz (h (z.1, z.2.1) hn z.2.2)

/-- The torus mean of a source at fixed radial and slow variables. -/
noncomputable def sourceMean (f : ℝ × (S × Plane) → F) (p : ℝ × S) : F :=
  FourierAlias.torusMean (fun Y ↦ f (p.1, (p.2, Y)))

/-- The source is torus periodic at every radial and slow point. -/
noncomputable def SourcePeriodic (f : ℝ × (S × Plane) → F) : Prop :=
  ∀ U s, FourierAlias.TorusPeriodic (fun Y ↦ f (U, (s, Y)))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
/-- The torus mean commutes with complexification. -/
private theorem sourceMean_complexify (f : ℝ × (S × Plane) → ℝ) (p : ℝ × S) :
    sourceMean (complexify f) p = ((sourceMean f p : ℝ) : ℂ) := by
  simp only [sourceMean, FourierAlias.torusMean, complexify, intervalIntegral.integral_ofReal]

end ParameterGeometry

section RealInverse

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The function is torus periodic for every parameter. -/
noncomputable def ParameterPeriodic {F : Type} (f : P × Plane → F) : Prop :=
  ∀ p, FourierAlias.TorusPeriodic (fun Y ↦ f (p, Y))

/-- The torus mean at a fixed parameter. -/
noncomputable def parameterMean {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P × Plane → F) (p : P) : F := FourierAlias.torusMean (fun Y ↦ f (p, Y))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Complexification preserves parameter periodicity. -/
private theorem complexify_parameterPeriodic {f : P × Plane → ℝ} (hp : ParameterPeriodic f) :
    SmoothFamilyTorusInverse.Periodic (complexify f) := by
  intro p Y k
  exact congrArg Complex.ofReal (hp p Y k)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The parameter mean commutes with complexification. -/
private theorem parameterMean_complexify (f : P × Plane → ℝ) (p : P) :
    parameterMean (complexify f) p = ((parameterMean f p : ℝ) : ℂ) := by
  simp only [parameterMean, FourierAlias.torusMean, complexify, intervalIntegral.integral_ofReal]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The mean of the family torus inverse file agrees with `parameterMean`. -/
private theorem familyMean_eq_parameterMean (f : P × Plane → ℂ) (p : P) :
    SmoothFamilyTorusInverse.mean f p = parameterMean f p :=
  SmoothFamilyTorusInverse.mean_eq_integral f p

/-- A real directional inverse, obtained from the complex
Fourier inverse by real part. -/
noncomputable def realInverse (d : Direction) (f : P × Plane → ℝ) (z : P × Plane) : ℝ :=
  Complex.re (SmoothFamilyTorusInverse.inverse d (complexify f) z)

/-- The function with its torus mean removed at each parameter. -/
noncomputable def realCentered (f : P × Plane → ℝ) (z : P × Plane) : ℝ :=
  f z - parameterMean f z.1

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Removing the mean of a real function is the nonzero-frequency part of its complexification. -/
private theorem complexify_realCentered (f : P × Plane → ℝ) :
    complexify (realCentered f) = SmoothFamilyTorusInverse.nonbarPart (complexify f) := by
  funext z
  change ((f z - parameterMean f z.1 : ℝ) : ℂ) =
    (f z : ℂ) - SmoothFamilyTorusInverse.mean (complexify f) z.1
  rw [Complex.ofReal_sub, familyMean_eq_parameterMean, parameterMean_complexify]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The centered function is the real part of the nonzero-frequency part. -/
private theorem realCentered_eq_re_nonbar (f : P × Plane → ℝ) :
    realCentered f = fun z ↦ Complex.re (SmoothFamilyTorusInverse.nonbarPart (complexify f) z) :=
  funext fun z ↦ congrArg Complex.re (congrFun (complexify_realCentered f) z)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Removing the mean preserves periodicity. -/
private theorem realCentered_periodic {f : P × Plane → ℝ} (hp : ParameterPeriodic f) :
    ParameterPeriodic (realCentered f) := by
  intro p Y k
  exact congrArg (fun c ↦ c - parameterMean f p) (hp p Y k)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Removing the mean preserves vanishing outside a parameter set. -/
private theorem realCentered_preserves_parameter_support (f : P × Plane → ℝ)
    (S : Set P) (hs : ∀ p, p ∉ S → ∀ Y, f (p, Y) = 0) :
    ∀ p, p ∉ S → ∀ Y, realCentered f (p, Y) = 0 := by
  have hc := SmoothFamilyTorusInverse.nonbarPart_preserves_parameter_support (complexify f) S
    (fun p hp Y ↦ by simp only [complexify, hs p hp Y, Complex.ofReal_zero])
  intro p hp Y
  rw [realCentered_eq_re_nonbar]
  change Complex.re (SmoothFamilyTorusInverse.nonbarPart (complexify f) (p, Y)) = 0
  rw [hc p hp Y, Complex.zero_re]

variable [FiniteDimensional ℝ P]

/-- The centered function of a smooth periodic function is smooth. -/
private theorem realCentered_smooth {f : P × Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ParameterPeriodic f) : ContDiff ℝ ∞ (realCentered f) := by
  rw [realCentered_eq_re_nonbar]
  exact Complex.reCLM.contDiff.comp
    (SmoothFamilyTorusInverse.nonbarPart_smooth (complexify_smooth hf)
      (complexify_parameterPeriodic hp))

omit [FiniteDimensional ℝ P] in
/-- The centered function has mean zero. -/
private theorem realCentered_zeroMean {f : P × Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ParameterPeriodic f) : ∀ p, parameterMean (realCentered f) p = 0 := by
  intro p
  have hc := SmoothFamilyTorusInverse.nonbarPart_zeroMean (complexify_smooth hf)
    (complexify_parameterPeriodic hp) p
  rw [familyMean_eq_parameterMean, ← complexify_realCentered, parameterMean_complexify] at hc
  exact Complex.ofReal_eq_zero.mp hc

/-- The derivatives of the real inverse are bounded by those of the complex inverse. -/
private theorem norm_iteratedFDeriv_realInverse_le (d : Direction) {f : P × Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ParameterPeriodic f) (m : ℕ) (z : P × Plane) :
    ‖iteratedFDeriv ℝ m (realInverse d f) z‖ ≤
      ‖iteratedFDeriv ℝ m (SmoothFamilyTorusInverse.inverse d (complexify f)) z‖ := by
  have hi := SmoothFamilyTorusInverse.inverse_smooth d (complexify_smooth hf)
    (complexify_parameterPeriodic hp)
  exact (Complex.reCLM.norm_iteratedFDeriv_comp_left hi.contDiffAt (Core.natCast_le_infty m)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun c ↦ by simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using
        Complex.abs_re_le_norm c))

/-- The real directional inverse loses five derivatives, with a constant independent of the function
and the parameter set. -/
theorem realInverse_finiteJets (d : Direction) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : P × Plane → ℝ) (A : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → ParameterPeriodic f → 0 ≤ C →
      (∀ j ≤ m + 5, ∀ p ∈ A, ∀ Y, ‖iteratedFDeriv ℝ j f (p, Y)‖ ≤ C) →
      ∀ j ≤ m, ∀ p ∈ A, ∀ Y, ‖iteratedFDeriv ℝ j (realInverse d f) (p, Y)‖ ≤ K * C := by
  obtain ⟨K, hK, hb⟩ := SmoothFamilyTorusInverse.inverse_finiteJets (P := P) d m
  refine ⟨K, hK, fun f A C hf hp hC hsource j hj p hpA Y ↦ ?_⟩
  apply (norm_iteratedFDeriv_realInverse_le d hf hp j (p, Y)).trans
  apply hb (complexify f) A C (complexify_smooth hf) (complexify_parameterPeriodic hp) hC
    (fun i hi q hq Z ↦ (norm_iteratedFDeriv_complexify hf i _).trans_le (hsource i hi q hq Z))
    j hj p hpA Y

/-- Removing the mean loses four derivatives, with a constant independent of the function and the
parameter set. -/
theorem realCentered_finiteJets (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : P × Plane → ℝ) (A : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → ParameterPeriodic f → 0 ≤ C →
      (∀ j ≤ m + 4, ∀ p ∈ A, ∀ Y, ‖iteratedFDeriv ℝ j f (p, Y)‖ ≤ C) →
      ∀ j ≤ m, ∀ p ∈ A, ∀ Y, ‖iteratedFDeriv ℝ j (realCentered f) (p, Y)‖ ≤ K * C := by
  obtain ⟨K, hK, hb⟩ := SmoothFamilyTorusInverse.nonbarPart_finiteJets (P := P) m
  refine ⟨K, hK, fun f A C hf hp hC hsource j hj p hpA Y ↦ ?_⟩
  rw [← norm_iteratedFDeriv_complexify (realCentered_smooth hf hp), complexify_realCentered]
  apply hb (complexify f) A C (complexify_smooth hf) (complexify_parameterPeriodic hp) hC
    (fun i hi q hq Z ↦ (norm_iteratedFDeriv_complexify hf i _).trans_le (hsource i hi q hq Z))
    j hj p hpA Y

end RealInverse

section TransportInverse

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- The family torus inverse applied with the radial and slow variables as parameters. -/
noncomputable def familyInverse (d : Direction) (f : ℝ × (S × Plane) → ℂ) :
    ℝ × (S × Plane) → ℂ := fromProduct (SmoothFamilyTorusInverse.inverse d (toProduct f))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
/-- The family mean of the reassociated source is `sourceMean`. -/
private theorem mean_toProduct (f : ℝ × (S × Plane) → ℂ) (p : ℝ × S) :
    SmoothFamilyTorusInverse.mean (toProduct f) p = sourceMean f p :=
  SmoothFamilyTorusInverse.mean_eq_integral _ _

/-- The source with its torus mean removed at each radial and slow point. -/
noncomputable def realCenterSource (f : ℝ × (S × Plane) → ℝ) : ℝ × (S × Plane) → ℝ :=
  fromProduct (realCentered (toProduct f))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
/-- Pointwise formula for the centered source. -/
theorem realCenterSource_apply (f : ℝ × (S × Plane) → ℝ) (z : ℝ × (S × Plane)) :
    realCenterSource f z = f z - sourceMean f (z.1, z.2.1) := by rfl

/-- The centered source is smooth. -/
theorem realCenterSource_smooth {f : ℝ × (S × Plane) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : SourcePeriodic f) : ContDiff ℝ ∞ (realCenterSource f) :=
  fromProduct_smooth (realCentered_smooth (toProduct_smooth hf) (fun p ↦ hp p.1 p.2))

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
/-- The centered source is periodic. -/
theorem realCenterSource_periodic {f : ℝ × (S × Plane) → ℝ} (hp : SourcePeriodic f) :
    SourcePeriodic (realCenterSource f) := by
  intro U s Y k
  exact realCentered_periodic (fun p ↦ hp p.1 p.2) (U, s) Y k

omit [FiniteDimensional ℝ S] in
/-- The centered source has mean zero. -/
theorem realCenterSource_zeroMean {f : ℝ × (S × Plane) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : SourcePeriodic f) : ∀ p, sourceMean (realCenterSource f) p = 0 :=
  realCentered_zeroMean (toProduct_smooth hf) (fun p ↦ hp p.1 p.2)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
/-- Centering preserves radial support. -/
theorem realCenterSource_supported {a b : ℝ} {f : ℝ × (S × Plane) → ℝ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (realCenterSource f) :=
  radiallySupported_of_toProduct (realCentered_preserves_parameter_support _ _
    (toProduct_eq_zero_of_radiallySupported hs))

/-- If the radial integral of the mean vanishes, centering does not change the transport primitive
along a torus direction. -/
theorem totalIntegral_realCenterSource {a b M : ℝ} {v : Plane}
    {f : ℝ × (S × Plane) → ℝ} (hf : ContDiff ℝ ∞ f) (hp : SourcePeriodic f)
    (hs : RadialAlias.RadiallySupported a b f)
    (hm : ∀ s, (∫ U in a..b, sourceMean f (U, s)) = 0) (z : ℝ × (S × Plane)) :
    TransportPrimitive.totalIntegral M ((0 : S), v) (realCenterSource f) z =
      TransportPrimitive.totalIntegral M ((0 : S), v) f z := by
  rw [TransportPrimitive.totalIntegral_eq_radialInterval (realCenterSource_smooth hf hp).continuous
      (realCenterSource_supported hs),
    TransportPrimitive.totalIntegral_eq_radialInterval hf.continuous hs]
  have hshift (U : ℝ) : z.2 + (M * (U - z.1)) • ((0 : S), v) =
      (z.2.1, z.2.2 + (M * (U - z.1)) • v) := by
    apply Prod.ext <;> simp
  simp_rw [hshift, realCenterSource_apply]
  have hc : Continuous (fun U ↦ f (U, (z.2.1, z.2.2 + (M * (U - z.1)) • v))) :=
    hf.continuous.comp (continuous_id.prodMk (continuous_const.prodMk
      (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).smul
        continuous_const))))
  have ht : Continuous (fun U ↦ Complex.re
      (SmoothFamilyTorusInverse.mean (toProduct (complexify f)) (U, z.2.1))) :=
    Complex.continuous_re.comp
      ((SmoothFamilyTorusInverse.coefficient_smooth
        (toProduct_smooth (complexify_smooth hf)) 0).continuous.comp
        (continuous_id.prodMk continuous_const))
  have hmc : Continuous (fun U ↦ sourceMean f (U, z.2.1)) := by
    simpa only [mean_toProduct, sourceMean_complexify, Complex.ofReal_re] using ht
  rw [intervalIntegral.integral_sub
    (f := fun U ↦ f (U, (z.2.1, z.2.2 + (M * (U - z.1)) • v)))
    (g := fun U ↦ sourceMean f (U, z.2.1)) (hc.intervalIntegrable _ _)
    (hmc.intervalIntegrable _ _),
    hm z.2.1, sub_zero]

/-- The family inverse of a smooth periodic source is smooth. -/
theorem familyInverse_smooth (d : Direction) {f : ℝ × (S × Plane) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : SmoothFamilyTorusInverse.Periodic (toProduct f)) :
    ContDiff ℝ ∞ (familyInverse d f) :=
  fromProduct_smooth (SmoothFamilyTorusInverse.inverse_smooth d (toProduct_smooth hf) hp)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
/-- The family inverse is periodic. -/
private theorem familyInverse_periodic (d : Direction) (f : ℝ × (S × Plane) → ℂ) :
    SmoothFamilyTorusInverse.Periodic (toProduct (familyInverse d f)) :=
  SmoothFamilyTorusInverse.inverse_periodic d _

omit [FiniteDimensional ℝ S] in
/-- The family inverse of a smooth periodic source has mean zero. -/
private theorem familyInverse_zeroMean (d : Direction) {f : ℝ × (S × Plane) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : SmoothFamilyTorusInverse.Periodic (toProduct f)) :
    SmoothFamilyTorusInverse.ZeroMean (toProduct (familyInverse d f)) :=
  SmoothFamilyTorusInverse.inverse_zeroMean d (toProduct_smooth hf) hp

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] in
/-- The family inverse preserves radial support. -/
theorem familyInverse_supported (d : Direction) {a b : ℝ} {f : ℝ × (S × Plane) → ℂ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (familyInverse d f) :=
  radiallySupported_of_toProduct (SmoothFamilyTorusInverse.inverse_preserves_parameter_support d _
    _ (toProduct_eq_zero_of_radiallySupported hs))

omit [FiniteDimensional ℝ S] in
/-- The radial slow derivative is the parameter partial along the radial coordinate. -/
private theorem toProduct_slowDeriv {f : ℝ × (S × Plane) → ℂ} (hf : ContDiff ℝ ∞ f) :
    toProduct (RadialAlias.slowDeriv f) =
      SmoothFamilyTorusInverse.parameterPartial ((1 : ℝ), (0 : S)) (toProduct f) := by
  funext z
  let e := (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).toContinuousLinearEquiv
  have he := (((hf.differentiable (by simp)) (e z)).hasFDerivAt.comp z e.hasFDerivAt).fderiv
  change fderiv ℝ f (e z) (1, 0) = fderiv ℝ (f ∘ e) z ((1, 0), 0)
  rw [he]
  rfl

/-- For zero-mean data the family inverse solves the directional equation along the torus direction
`d`. -/
theorem familyInverse_solves (d : Direction) {f : ℝ × (S × Plane) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : SmoothFamilyTorusInverse.Periodic (toProduct f))
    (hm : SmoothFamilyTorusInverse.ZeroMean (toProduct f)) :
    RadialAlias.directionalDeriv ((0 : S), vector d) (familyInverse d f) = f := by
  funext z
  let g := SmoothFamilyTorusInverse.inverse d (toProduct f)
  have hg : ContDiff ℝ ∞ g := SmoothFamilyTorusInverse.inverse_smooth d (toProduct_smooth hf) hp
  let e := (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).symm.toContinuousLinearEquiv
  have he := (((hg.differentiable (by simp)) (e z)).hasFDerivAt.comp z e.hasFDerivAt).fderiv
  change fderiv ℝ (g ∘ e) z (0, (0, vector d)) = f z
  rw [he]
  exact congrFun (SmoothFamilyTorusInverse.inverse_solves d (toProduct_smooth hf) hp hm) (e z)

/-- Smooth, periodic, zero-mean and radially supported in `[a, b]`: the sources to which integration
by parts applies. -/
noncomputable def Admissible (a b : ℝ) (f : ℝ × (S × Plane) → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ SmoothFamilyTorusInverse.Periodic (toProduct f) ∧
    SmoothFamilyTorusInverse.ZeroMean (toProduct f) ∧ RadialAlias.RadiallySupported a b f

/-- Admissibility passes from `f` to the slow derivative of its inverse. -/
theorem admissible_slowDeriv_familyInverse (d : Direction) {a b : ℝ} {f : ℝ × (S × Plane) → ℂ}
    (hf : Admissible a b f) : Admissible a b (RadialAlias.slowDeriv (familyInverse d f)) := by
  have hi := familyInverse_smooth d hf.1 hf.2.1
  refine ⟨TransportPrimitive.fixedDeriv_contDiff hi (1, 0), ?_, ?_,
    RadialAlias.radialSupport_slowDeriv (familyInverse_supported d hf.2.2.2)⟩
  · rw [toProduct_slowDeriv hi]
    exact SmoothFamilyTorusInverse.parameterPartial_periodic (familyInverse_periodic d f) (1, 0)
  · rw [toProduct_slowDeriv hi]
    exact SmoothFamilyTorusInverse.parameterPartial_zeroMean (toProduct_smooth hi)
      (familyInverse_zeroMean d hf.1 hf.2.1) (1, 0)

end TransportInverse

section UniformFamilies

open WeightedClasses WeightedRadialPrimitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

omit [FiniteDimensional ℝ S] in
/-- A smooth, periodic, zero-mean, radially supported real source is admissible after
complexification. -/
theorem admissible_complexify {a b : ℝ} {f : ℝ × (S × Plane) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : SourcePeriodic f) (hm : ∀ p, sourceMean f p = 0)
    (hs : RadialAlias.RadiallySupported a b f) : Admissible a b (complexify f) := by
  refine ⟨complexify_smooth hf, ?_, ?_, complexify_supported hs⟩
  · exact complexify_parameterPeriodic fun p ↦ hp p.1 p.2
  · intro p
    rw [mean_toProduct, sourceMean_complexify, hm p, Complex.ofReal_zero]

end UniformFamilies

end NavierStokes.UniformFourierAlias
