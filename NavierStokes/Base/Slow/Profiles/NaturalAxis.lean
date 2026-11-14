/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Base.Slow.Profiles.Recursion
public import NavierStokes.Profiles.Activation.Holomorphic

/-!
# The natural base in the local axis recursion

Lemma 5.1 solves every positive order of the axis recursion (5.2) to (5.6) near the axis,
starting from leading profiles that are smooth in `X` and holomorphic in the parameter `η`. The
leading profiles are the holomorphic natural profiles of Appendix B (Proposition B.2 and
Corollary B.10), packaged here as an `InitialTube`. Every regularity field that `SlowRecursion`
requires is derived from those functions: smoothness, holomorphy, evenness in the radius and
reality on real parameters. The angular base coefficient is `C * f`, and the base values of the
hierarchy are the profiles `C f`, `U`, `Ū - U` and the pressure (`hierarchy_base_values`). The
tube itself is obtained from the natural solution and the proved pressure integral
(`constructedTube`), and `fromNatural` is the resulting all-order hierarchy.

## Main definitions

* `base`: the base coefficient of the recursion.
* `hierarchy`: the all-order local axis hierarchy of Lemma 5.1 on the disk of radius
  `axisRadius`.
* `constructedTube`: the initial tube of the natural solution.
* `fromNatural`: the hierarchy of the constructed tube.

## Main results

* `hierarchy_base_values`, `fromNatural_base_values`: the base values of the hierarchy.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 5.1: every positive order of (5.2) to (5.6) near the axis, smooth in `X` and holomorphic in
  `η`; Proposition B.2 and Corollary B.10: the analytic axis profile and its continuation.
-/

public section

noncomputable section

namespace NavierStokes.SelectedSlowAxis

open Set Filter
open scoped Topology ContDiff
open ActivationHolomorphic (InitialTube CField signedSquare)
open SlowRecursion (AxisFunction Coefficient)

/-- A conjugation-invariant open set of complex parameters: points of `Ω` whose conjugates also lie
in `Ω` and whose real parts lie in the parameter interval. It contains every real parameter of the
closed physical window. -/
noncomputable def parameterDomain (Ω : Set ℂ) : Set ℂ :=
  Ω ∩ (starRingEnd ℂ) ⁻¹' Ω ∩ Complex.re ⁻¹' ReferencePath.parameterInterval

/-- The parameter domain of an open set is open. -/
theorem parameterDomain_open {Ω : Set ℂ} (hΩ : IsOpen Ω) : IsOpen (parameterDomain Ω) :=
  (hΩ.inter (hΩ.preimage Complex.continuous_conj)).inter
    (ReferencePath.parameterInterval_open.preimage Complex.continuous_re)

/-- The parameter domain of `Ω` is contained in `Ω`. -/
private theorem parameterDomain_subset (Ω : Set ℂ) : parameterDomain Ω ⊆ Ω := fun _ hz ↦ hz.1.1

/-- The parameter domain is closed under complex conjugation. -/
private theorem parameterDomain_conjugate {Ω : Set ℂ} {z : ℂ} (hz : z ∈ parameterDomain Ω) :
    starRingEnd ℂ z ∈ parameterDomain Ω := by
  exact ⟨⟨hz.1.2, by simpa using hz.1.1⟩, by simpa using hz.2⟩

/-- If `Ω` contains every real `η ∈ [-1, 1]`, so does its parameter domain. -/
theorem parameterDomain_real {Ω : Set ℂ}
    (hreal : ∀ eta ∈ Icc (-1 : ℝ) 1, (eta : ℂ) ∈ Ω)
    {eta : ℝ} (heta : eta ∈ Icc (-1 : ℝ) 1) : (eta : ℂ) ∈ parameterDomain Ω := by
  refine ⟨⟨hreal eta heta, ?_⟩, ?_⟩
  · simpa using hreal eta heta
  · exact NaturalAxisCoefficients.original_interval_interior heta

/-- A real point of the parameter domain lies in the parameter interval. -/
theorem parameterDomain_real_interval {Ω : Set ℂ} {eta : ℝ}
    (heta : (eta : ℂ) ∈ parameterDomain Ω) : eta ∈ ReferencePath.parameterInterval := heta.2

/-- Two profile histories whose base pressure agrees at `η` and whose profiles `f`, `U` agree on
`[0, X] × {η}` also agree in the radial average `Ū` and the pressure at `(X, η)`. Both are integrals
over `[0, X]`. -/
theorem histories_congr_below {D D' : ProfileHistories.RadialDomain}
    (P : ProfileHistories.Profiles D) (Q : ProfileHistories.Profiles D')
    {X eta : ℝ} (hX : 0 ≤ X) (hP0 : P.pressure0 eta = Q.pressure0 eta)
    (hf : ∀ Y ∈ Icc (0 : ℝ) X, P.f (Y, eta) = Q.f (Y, eta))
    (hu : ∀ Y ∈ Icc (0 : ℝ) X, P.U (Y, eta) = Q.U (Y, eta)) :
    P.Ubar (X, eta) = Q.Ubar (X, eta) ∧ P.pressure (X, eta) = Q.pressure (X, eta) := by
  constructor
  · unfold ProfileHistories.Profiles.Ubar ProfileHistories.average
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    exact hu (t * X) ⟨mul_nonneg ht'.1 hX, mul_le_of_le_one_left hX ht'.2⟩
  · unfold ProfileHistories.Profiles.pressure
    rw [hP0]
    congr 1
    unfold ProfileHistories.primitive
    apply intervalIntegral.integral_congr
    intro Y hY
    have hY' : Y ∈ Icc (0 : ℝ) X := by simpa only [uIcc_of_le hX] using hY
    change P.f (Y, eta) ^ 2 = Q.f (Y, eta) ^ 2
    rw [hf Y hY']

section Base

variable {N : ReferencePath.Input} {h R : ℝ} {P0 : ℝ → ℝ} {Ω : Set ℂ}
variable (E : InitialTube N h P0 R Ω)

include E in
/-- The recursion domain for radius `S` on the parameter domain of the tube: positive radius, open
and conjugation-invariant parameter set, and a nonvanishing elliptic denominator. -/
theorem domain {S : ℝ} (hS : 0 < S) : SlowRecursion.Domain S (parameterDomain Ω) h where
  positive := hS
  open_set := parameterDomain_open E.isOpen
  conjugate := fun _ hz ↦ parameterDomain_conjugate hz
  denominator := fun z hz ↦ E.elliptic_ne_zero z hz.1.1

/-- The four holomorphic base profiles `f, U, Ū, Π` of the initial tube. -/
noncomputable def fields (T κ δ : ℝ) : Fin 4 → CField :=
  ![E.f T κ δ, E.U T κ δ, E.Ubar T κ δ, E.Pi T κ δ]

/-- The four real base profiles `f, U, Ū, P` of the profile histories built from the reference path.
-/
noncomputable def realFields {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (hP0 : ContDiff ℝ ∞ P0) :
    Fin 4 → ProfileHistories.Field :=
  let P := StressActivation.FromReference.histories N hT hδ hδT κ P0 hP0
  ![P.f, P.U, P.Ubar, P.pressure]

/-- Each signed square `F(r², η)` of a holomorphic base profile is regular on `Ω`. -/
private theorem fields_regular {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (i : Fin 4) :
    ActivationHolomorphic.Regular univ Ω (signedSquare (fields E T κ δ i)) := by
  obtain ⟨hf, hu, hv, hp⟩ := E.signed_regular hT hδ hδT κ
  fin_cases i
  · exact hf
  · exact hu
  · exact hv
  · exact hp

/-- On real parameters, each holomorphic base profile equals the corresponding real profile. -/
private theorem fields_real {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (i : Fin 4) (x : ℝ) {eta : ℝ} (heta : eta ∈ ReferencePath.parameterInterval) :
    fields E T κ δ i (x, (eta : ℂ)) = (realFields (N := N) hT hδ hδT κ hP0 i (x, eta) : ℂ) := by
  obtain ⟨hf, hu, hv, hp⟩ := E.real_profiles hT hδ hδT κ hP0 x heta
  fin_cases i
  · exact hf
  · exact hu
  · exact hv
  · exact hp

/-- Each base profile as a member of the axis function algebra of `SlowRecursion`: its signed square
is smooth, holomorphic in `η`, even in the radius and real on real parameters. All fields are proved
from the tube, with no separate jet data or extension hypothesis. -/
noncomputable def element {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (S : ℝ) (i : Fin 4) : AxisFunction S (parameterDomain Ω) :=
  ⟨signedSquare (fields E T κ δ i), {
    smooth := (fields_regular E hT hδ hδT κ i).smooth.mono
      (Set.prod_mono (subset_univ _) (parameterDomain_subset Ω))
    holomorphic := fun r _ ↦ ((fields_regular E hT hδ hδT κ i).holomorphic r (mem_univ r)).mono
      (parameterDomain_subset Ω)
    even := fun z _ r _ ↦ ActivationHolomorphic.signedSquare_even _ z r
    real := by
      intro r _ eta heta
      change (fields E T κ δ i (r ^ 2, (eta : ℂ))).im = 0
      rw [fields_real E hT hδ hδT κ hP0 i _ (parameterDomain_real_interval heta)]
      rfl }⟩

/-- For `X ≥ 0`, the complex profile of a base element at `(X, z)` is the holomorphic base profile
at `(X, z)`. -/
private theorem element_complexProfile {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (S : ℝ) (i : Fin 4) {X : ℝ} (hX : 0 ≤ X) (z : ℂ) :
    SlowRecursion.complexProfile (element E hT hδ hδT κ hP0 S i) (X, z) =
      fields E T κ δ i (X, z) := by
  change fields E T κ δ i (Real.sqrt X ^ 2, z) = _
  rw [Real.sq_sqrt hX]

/-- For `X ≥ 0` and real `η` in the parameter interval, the real profile of a base element is the
corresponding real history profile. -/
private theorem element_profile {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (S : ℝ) (i : Fin 4) {X eta : ℝ} (hX : 0 ≤ X) (heta : eta ∈ ReferencePath.parameterInterval) :
    SlowRecursion.profile (element E hT hδ hδT κ hP0 S i) (X, eta) =
      realFields (N := N) hT hδ hδT κ hP0 i (X, eta) := by
  have hc := (element_complexProfile E hT hδ hδT κ hP0 S i hX (eta : ℂ)).trans
    (fields_real E hT hδ hδT κ hP0 i X heta)
  exact congrArg Complex.re hc

/-- Every point `(X, η)` with `X ≥ 0` and `η` in the parameter interval lies in the radial domain of
the reference input. -/
private theorem real_domain_mem (N : ReferencePath.Input) {X eta : ℝ} (hX : 0 ≤ X)
    (heta : eta ∈ ReferencePath.parameterInterval) : (X, eta) ∈ N.radialDomain.carrier := by
  refine ⟨?_, heta⟩
  have := mul_nonneg N.scale_pos.le hX
  linarith

/-- At `X > 0`, the real profile of a base element agrees with the real history profile on a
neighborhood of `(X, η)`. -/
private theorem element_profile_germ {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (S : ℝ) (i : Fin 4) {X eta : ℝ} (hX : 0 < X)
    (heta : eta ∈ ReferencePath.parameterInterval) :
    SlowRecursion.profile (element E hT hδ hδT κ hP0 S i) =ᶠ[𝓝 (X, eta)]
      realFields (N := N) hT hδ hδT κ hP0 i := by
  filter_upwards [(isOpen_Ioi.prod ReferencePath.parameterInterval_open).mem_nhds
    (show (X, eta) ∈ Ioi (0 : ℝ) ×ˢ ReferencePath.parameterInterval from ⟨hX, heta⟩)] with p hp
  exact element_profile E hT hδ hδT κ hP0 S i hp.1.le hp.2

/-- The base coefficient of the recursion: angular component `C f`, then `U`, `Ū` and `Π`, assembled
by `SlowRecursion.makeBase`. -/
noncomputable def base {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (C : ℝ) {S : ℝ} (hS : 0 < S) : Coefficient S (parameterDomain Ω) :=
  SlowRecursion.makeBase (domain E hS)
    (SlowRecursion.realConstant S (parameterDomain Ω) C * element E hT hδ hδT κ hP0 S 0)
    (element E hT hδ hδT κ hP0 S 1) (element E hT hδ hδT κ hP0 S 2)
    (element E hT hδ hδT κ hP0 S 3)

/-- The base coefficient takes the values `C f`, `U`, `Ū - U` and `P` of the profile histories at
every real point with `X ≥ 0`. -/
private theorem base_values {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (C : ℝ) {S : ℝ} (hS : 0 < S) {X eta : ℝ} (hX : 0 ≤ X)
    (heta : eta ∈ ReferencePath.parameterInterval) :
    let A := base E hT hδ hδT κ hP0 C hS
    let P := StressActivation.FromReference.histories N hT hδ hδT κ P0 hP0
    SlowRecursion.profile (A 0) (X, eta) = C * P.f (X, eta) ∧
    SlowRecursion.profile (A 1) (X, eta) = P.U (X, eta) ∧
    SlowRecursion.profile (A 2) (X, eta) = P.Ubar (X, eta) - P.U (X, eta) ∧
    SlowRecursion.profile (A 3) (X, eta) = P.pressure (X, eta) := by
  have hv (i : Fin 4) := element_profile E hT hδ hδT κ hP0 S i hX heta
  refine ⟨?_, hv 1, ?_, hv 3⟩
  · change ((C : ℂ) * element E hT hδ hδT κ hP0 S 0 (Real.sqrt X, (eta : ℂ))).re = _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (C * ·) (hv 0)
  · change (element E hT hδ hδT κ hP0 S 2 (Real.sqrt X, (eta : ℂ)) -
      element E hT hδ hδT κ hP0 S 1 (Real.sqrt X, (eta : ℂ))).re = _
    exact congrArg₂ (· - ·) (hv 2) (hv 1)

/-- The fifth base component, the radial velocity coefficient `β`, equals the radial flux of `U`
divided by `X` at every point with `0 < X < S²`. -/
theorem base_beta_value {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (C : ℝ) {S : ℝ} (hS : 0 < S) {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (S ^ 2))
    (heta : (eta : ℂ) ∈ parameterDomain Ω) :
    let P := StressActivation.FromReference.histories N hT hδ hδT κ P0 hP0
    SlowRecursion.profile (base E hT hδ hδT κ hP0 C hS 4) (X, eta) =
      SlowDivergence.radialFlux h 0 P.U (X, eta) / X := by
  let P := StressActivation.FromReference.histories N hT hδ hδT κ P0 hP0
  let u := element E hT hδ hδT κ hP0 S 1
  let k := element E hT hδ hδT κ hP0 S 2 - u
  have hu : SlowRecursion.profile u =ᶠ[𝓝 (X, eta)] P.U :=
    element_profile_germ E hT hδ hδT κ hP0 S 1 hX.1 (parameterDomain_real_interval heta)
  have hk : SlowRecursion.profile k =ᶠ[𝓝 (X, eta)] PositiveAxisSystem.averageDefect P.U := by
    filter_upwards [(isOpen_Ioi.prod ReferencePath.parameterInterval_open).mem_nhds
      (show (X, eta) ∈ Ioi (0 : ℝ) ×ˢ ReferencePath.parameterInterval from
        ⟨hX.1, parameterDomain_real_interval heta⟩)] with q hq
    change (element E hT hδ hδT κ hP0 S 2 (Real.sqrt q.1, (q.2 : ℂ)) -
      element E hT hδ hδT κ hP0 S 1 (Real.sqrt q.1, (q.2 : ℂ))).re = _
    exact congrArg₂ (· - ·)
      (element_profile E hT hδ hδT κ hP0 S 2 hq.1.le hq.2)
      (element_profile E hT hδ hδT κ hP0 S 1 hq.1.le hq.2)
  have hb := congrArg Complex.re (SlowRecursion.betaOperator_value (domain E hS) 0 u k hX heta)
  have hcompare : PositiveAxisExistence.newBeta h 0 (SlowRecursion.profile u)
    (SlowRecursion.profile k) (X, eta) =
      PositiveAxisSystem.betaValue h 0 eta (PositiveAxisSystem.profileJet P.U (X, eta))
        (PositiveAxisSystem.profileJet (PositiveAxisSystem.averageDefect P.U) (X, eta)) := by
    simp only [PositiveAxisExistence.newBeta, PositiveAxisSystem.slowPower, Nat.cast_zero,
      mul_zero, zero_mul,
      PositiveAxisSystem.betaValue, PositiveAxisSystem.profileJet, hu.eq_of_nhds, hk.eq_of_nhds,
      SimilarityProfile.partialEta, hu.fderiv_eq, hk.fderiv_eq]
  exact hb.trans (hcompare.trans
    (PositiveAxisSystem.betaValue_averageDefect N.radialDomain P.U_smooth h 0
    (real_domain_mem N hX.1.le (parameterDomain_real_interval heta)) hX.1.ne'))

/-- A fixed radius `sqrt(X_end e^δ) + 1`, whose square strictly exceeds the outer end of the initial
collar. -/
noncomputable def axisRadius (N : ReferencePath.Input) (δ : ℝ) : ℝ :=
  Real.sqrt (N.endpoint * Real.exp δ) + 1

/-- The axis radius is positive. -/
theorem axisRadius_pos (N : ReferencePath.Input) (δ : ℝ) : 0 < axisRadius N δ := by cas

/-- The outer end `X_end e^δ` of the initial collar is less than the square of the axis radius. -/
theorem collar_lt_square (N : ReferencePath.Input) (δ : ℝ) :
    N.endpoint * Real.exp δ < axisRadius N δ ^ 2 := by
  have hp : 0 ≤ N.endpoint * Real.exp δ := mul_nonneg N.endpoint_pos.le (Real.exp_pos δ).le
  have hs := Real.sq_sqrt hp
  have hn := Real.sqrt_nonneg (N.endpoint * Real.exp δ)
  unfold axisRadius
  nlinarith

/-- The all-order local axis hierarchy of Lemma 5.1 built from the base coefficient on the disk of
radius `axisRadius`. -/
noncomputable def hierarchy {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (hP0 : ContDiff ℝ ∞ P0) (C : ℝ) :=
  let hc := axisRadius_pos N δ
  let c := domain E (SlowRecursion.radius_pos (buffer := 1) hc zero_lt_one 0)
  SlowRecursion.buildLocalHierarchy c hc zero_lt_one C
    (base E hT hδ hδT κ hP0 C (SlowRecursion.radius_pos (buffer := 1) hc zero_lt_one 0))

/-- The order-zero coefficients of the hierarchy are the base profiles `C f`, `U`, `Ū - U` and `P`.
-/
theorem hierarchy_base_values {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (C : ℝ) {X eta : ℝ} (hX : 0 ≤ X) (heta : eta ∈ ReferencePath.parameterInterval) :
    let A := hierarchy E hT hδ hδT κ hP0 C
    let P := StressActivation.FromReference.histories N hT hδ hδT κ P0 hP0
    SlowRecursion.profile (A.coefficients 0 0) (X, eta) = C * P.f (X, eta) ∧
    SlowRecursion.profile (A.coefficients 0 1) (X, eta) = P.U (X, eta) ∧
    SlowRecursion.profile (A.coefficients 0 2) (X, eta) = P.Ubar (X, eta) - P.U (X, eta) ∧
    SlowRecursion.profile (A.coefficients 0 3) (X, eta) = P.pressure (X, eta) := by
  dsimp only
  simp only [(hierarchy E hT hδ hδT κ hP0 C).starts]
  exact base_values E hT hδ hδT κ hP0 C _ hX heta

end Base

section NaturalConstruction

variable {h j σ Λ C : ℝ} {g a : ℝ → ℝ} {cap : ℝ} {P0 : ℝ → ℝ}
variable (hp : PressureDatum.Admissible g a cap) (hP0 : P0 = PressureDatum.pressure g a)
variable {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
variable (F : NaturalEntrance.CoefficientProfile d Λ C) (hΛ : 0 < Λ)
variable (hsmall : NaturalAxisData.SmallParameters h j) (hσ : 0 < σ)

include hp hP0 hsmall hσ in
/-- For an admissible pressure datum, there is a width `ρ > 0` and an initial tube of that width
built on the natural reference input. -/
theorem exists_tube_of_pressure_eq :
    ∃ ρ : ℝ, 0 < ρ ∧ Nonempty (InitialTube (ReferenceJetBounds.referenceInput F hΛ) h P0 (5 / Λ)
      (AxisHolomorphic.parameterTube ActivationHolomorphic.parameterWindow ρ)) := by
  subst P0
  exact ActivationHolomorphic.exists_initialTube hp F hΛ hsmall hσ

/-- The tube width chosen in `exists_tube_of_pressure_eq`. -/
noncomputable def tubeWidth : ℝ :=
  Classical.choose (exists_tube_of_pressure_eq hp hP0 F hΛ hsmall hσ)

/-- The initial tube of width `tubeWidth`, obtained from the coefficient-space natural solution and
the proved pressure integral rather than supplied by the caller. -/
noncomputable def constructedTube :
    InitialTube (ReferenceJetBounds.referenceInput F hΛ) h P0 (5 / Λ)
    (AxisHolomorphic.parameterTube ActivationHolomorphic.parameterWindow
      (tubeWidth hp hP0 F hΛ hsmall hσ)) :=
  Classical.choice (Classical.choose_spec (exists_tube_of_pressure_eq hp hP0 F hΛ hsmall hσ)).2

include hp hP0 in
/-- The base pressure `P0`, defined from an admissible pressure datum, is smooth. -/
theorem basePressure_smooth : ContDiff ℝ ∞ P0 := by
  rw [hP0]
  exact PressureDatum.pressure_contDiff hp

/-- The local axis hierarchy built from the constructed natural tube. -/
noncomputable def fromNatural {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) :=
  hierarchy (constructedTube hp hP0 F hΛ hsmall hσ) hT hδ hδT κ (basePressure_smooth hp hP0) C

/-- The order-zero coefficients of `fromNatural` are the base profiles `C f`, `U`, `Ū - U` and `P`
of the natural histories. -/
theorem fromNatural_base_values {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) {X eta : ℝ} (hX : 0 ≤ X)
    (heta : eta ∈ ReferencePath.parameterInterval) :
    let A := fromNatural hp hP0 F hΛ hsmall hσ hT hδ hδT κ
    let P := StressActivation.FromReference.histories (ReferenceJetBounds.referenceInput F hΛ)
      hT hδ hδT κ P0 (basePressure_smooth hp hP0)
    SlowRecursion.profile (A.coefficients 0 0) (X, eta) = C * P.f (X, eta) ∧
    SlowRecursion.profile (A.coefficients 0 1) (X, eta) = P.U (X, eta) ∧
    SlowRecursion.profile (A.coefficients 0 2) (X, eta) = P.Ubar (X, eta) - P.U (X, eta) ∧
    SlowRecursion.profile (A.coefficients 0 3) (X, eta) = P.pressure (X, eta) :=
  hierarchy_base_values (constructedTube hp hP0 F hΛ hsmall hσ) hT hδ hδT κ
    (basePressure_smooth hp hP0) C hX heta

end NaturalConstruction

end NavierStokes.SelectedSlowAxis
