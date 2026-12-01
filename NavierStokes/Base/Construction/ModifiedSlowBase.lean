/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Construction.AssembledSlowBase

/-!
# The slow base of a finite modification of the nominal profile

A finite modification certificate records that the modified physical fields agree with the
nominal ones outside a window `[lo, hi]` of the radial coordinate and that the mass primitive is
unchanged at the outer support radius. The global recursive scheme of the modified profile keeps
the nominal hierarchy, solves the order-zero equations below the inner cutoff, and gives the
coefficient family that the slow base sums.

## Main definitions

* `FiniteModification`: a finite modification certificate.
* `modifiedScheme`, `modifiedCoefficients`: the recursive scheme and the coefficient family
  rebuilt from it.

## Main results

* `localization_modifiedScheme`: the modified scheme localizes to the nominal hierarchy below
  the inner cutoff.
* `zeroOrderSolved_modifiedScheme`: the modified scheme solves the order-zero equations below the
  inner cutoff.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators

namespace NavierStokes.AssembledSlowBase

open GlobalSlowProfiles

section ModifiedBase

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
  {D : ProfileHistories.RadialDomain} (Q : ProfileHistories.Profiles D)

/-- A finite modification certificate. These are identities of the
modified physical fields and their mass primitive, not assumptions about the
positive-order hierarchy or its infinite sum. A modulation construction can
obtain them from supported transplant and restoration of the five rows. -/
structure FiniteModification (S : Set ℝ) (lo hi : ℝ) : Prop where
  /-- The real parameter domain is open. -/
  isOpen : IsOpen S
  /-- The parameter domain contains the closed interval from minus one to one. -/
  contains : Icc (-1 : ℝ) 1 ⊆ S
  /-- The parameter domain lies in the nominal parameter domain. -/
  subset : S ⊆ nominalParameters W
  /-- The nonnegative squared-radius half-plane lies in the profile carrier. -/
  halfPlane : ∀ X, 0 ≤ X → ∀ eta ∈ S, (X, eta) ∈ D.carrier
  /-- The modification begins no earlier than the nominal inner squared radius. -/
  inner : nominalInner W ≤ lo
  /-- The modification interval has strictly ordered endpoints. -/
  ordered : lo < hi
  /-- The modification ends before the reserved positive repair patch. -/
  outer : hi ≤ ReservedPatches.left F W.controls.radius .positive
  /-- The modified and nominal profiles use the same axis pressure. -/
  pressure0 : Q.pressure0 = W.profiles.pressure0
  /-- The angular and axial profiles agree outside the modification interval. -/
  fields : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.2 ∈ S → p.1 ≤ lo ∨ hi ≤ p.1 →
    Q.f p = W.profiles.f p ∧ Q.U p = W.profiles.U p
  /-- The modified and nominal profiles have the same mass at the nominal outer radius. -/
  mass : ∀ eta ∈ S, Q.M (nominalOuterX W, eta) = W.profiles.M (nominalOuterX W, eta)

variable {S : Set ℝ} {lo hi : ℝ} (M : FiniteModification W Q S lo hi)

include M

/-- The slow domain on the modification parameter set. -/
theorem domain_modified : Domain S F.data.h where
  isOpen := M.isOpen
  denominator := fun eta heta ↦ (domain_nominalParameters W).denominator eta (M.subset heta)

/-- Every point `(X, eta)` with `X ≥ 0` and `eta ∈ S` lies in the witness domain. -/
theorem modified_original_domain (X : ℝ) (hX : 0 ≤ X) (eta : ℝ) (heta : eta ∈ S) :
    (X, eta) ∈ W.domain.carrier := nominalParameters_domain W X hX eta (M.subset heta)

/-- The modification window ends before the outer support coordinate. -/
theorem modification_before_outer : hi < nominalOuterX W :=
  (M.outer.trans_lt
      (ReservedPatches.left_lt_right F W.controls.radius W.controls.radius_pos .positive)).trans
    (nominalOuterX_gt_patch W)

/-- The modified axial profile vanishes beyond the outer support radius. -/
theorem modified_axial_exterior :
    ∀ eta ∈ S, ∀ X, nominalOuterRadius W ^ 2 / 2 ≤ X → Q.U (X, eta) = 0 := by
  intro eta heta X hX
  have hX' : nominalOuterX W ≤ X := by simpa only [nominalOuterRadius_square] using hX
  have hXp : 0 ≤ X := (nominalOuterX_pos W).le.trans hX'
  rw [(M.fields (X, eta) hXp heta (Or.inr ((modification_before_outer W Q M).le.trans hX'))).2]
  exact nominal_axial_exterior W (modified_original_domain W Q M) eta heta X hX

/-- The modified mass vanishes at the outer support radius. -/
theorem modified_mass_zero : ∀ eta ∈ S, Q.M (nominalOuterRadius W ^ 2 / 2, eta) = 0 := by
  intro eta heta
  rw [nominalOuterRadius_square, M.mass eta heta]
  have hm := nominal_mass_exterior W (modified_original_domain W Q M) eta heta
  simpa only [nominalOuterRadius_square] using hm

/-- On the reserved positive patch the modified `U` vanishes and `E` is the five-row
background with the patch amplitude. -/
private theorem modified_positive_patch {R eta : ℝ} (heta : eta ∈ S)
    (hR : R ∈ ReservedPatches.radialWindow F W.controls.radius .positive) :
    Q.U (R ^ 2 / 2, eta) = 0 ∧
    Q.E (R ^ 2 / 2, eta) =
      FiveRowRank.background F.data.core.lam
          (ReservedPatches.radialAmplitude F W.controls.radius eta) R := by
  have hx :=
      ReservedPatches.radial_mem_window F W.controls.radius W.controls.radius_pos .positive hR
  have hp := M.fields (R ^ 2 / 2, eta) (by positivity) heta (Or.inr (M.outer.trans hx.1.le))
  refine ⟨hp.2.trans (nominal_positive_patch W hR).1, ?_⟩
  change Real.sqrt (2 * (R ^ 2 / 2)) * Q.f (R ^ 2 / 2, eta) = _
  rw [hp.1]
  change Real.sqrt (2 * (R ^ 2 / 2)) * W.f (R ^ 2 / 2, eta) = _
  rw [← W.E_eq_sqrt_f (p := (R ^ 2 / 2, eta))
    (ReservedPatches.mem_window_pos F W.controls.radius W.controls.radius_pos .positive hx)]
  exact (nominal_positive_patch W hR).2

/-- The finite base input of the modified profile, with the same reserved patch and
outer radius as the nominal one. -/
noncomputable def modifiedBaseData :
    BaseData S W.axis.normalization F.data.core.lam
      (ReservedPatches.radialLeft F W.controls.radius .positive)
      (ReservedPatches.radialRight F W.controls.radius .positive) (nominalOuterRadius W) :=
  baseDataOfProfile (domain_modified W Q M) W.axis.normalization Q M.halfPlane
    W.axis.normalization_pos.ne'
    (ReservedPatches.radialLeft_pos F W.controls.radius W.controls.radius_pos .positive).le
    (nominalOuterRadius_pos W) (modified_axial_exterior W Q M) (modified_mass_zero W Q M)
    (ReservedPatches.radialAmplitude F W.controls.radius)
    (ReservedPatches.radialAmplitude_contDiff F W.controls.radius).contDiffOn
    (fun eta _ ↦ (ReservedPatches.radialAmplitude_pos F W.controls.radius eta).ne')
    (fun _ he _ hR ↦ (modified_positive_patch W Q M he hR).1)
    (fun _ he _ hR ↦ (modified_positive_patch W Q M he hR).2)

/-- The global recursive sequence built from the modified profile and the nominal hierarchy. -/
noncomputable def modifiedScheme : Scheme S F.data.h W.axis.normalization :=
  schemeFromHierarchy (nominalHierarchy W) (SelectedSlowAxis.axisRadius_pos _ _)
    (nominalComplexDomain_open W) (domain_modified W Q M) (fun _ heta ↦ (M.subset heta).2)
    W.axis.normalization_pos.ne' F.data.core.lam_pos (nominalInner_lt_stop W)
    (nominalStop_lt_radius W) (nominalStop_lt_patch W)
    (ReservedPatches.radialLeft_pos F W.controls.radius W.controls.radius_pos .positive)
    (ReservedPatches.radial_left_lt_right F W.controls.radius W.controls.radius_pos .positive)
    (nominal_patch_before_outer W).le (modifiedBaseData W Q M)

/-- The modified scheme localizes to the nominal hierarchy below the inner cutoff. -/
theorem localization_modifiedScheme :
    Localization (modifiedScheme W Q M) (nominalHierarchy W) (nominalInner W) :=
  localizationFromHierarchy (nominalHierarchy W) (SelectedSlowAxis.axisRadius_pos _ _)
    (nominalComplexDomain_open W) (domain_modified W Q M) (fun _ heta ↦ (M.subset heta).2)
    W.axis.normalization_pos.ne' F.data.core.lam_pos (nominalInner_pos W) (nominalInner_lt_stop W)
    (nominalStop_lt_radius W) (nominalStop_lt_patch W)
    (ReservedPatches.radialLeft_pos F W.controls.radius W.controls.radius_pos .positive)
    (ReservedPatches.radial_left_lt_right F W.controls.radius W.controls.radius_pos .positive)
    (nominal_patch_before_outer W).le (modifiedBaseData W Q M)

/-- Below the inner cutoff each modified base field equals the nominal base field. -/
private theorem modified_base_local (i : Fin 4) {p : ℝ × ℝ}
    (hX : 0 ≤ p.1) (hinner : p.1 < nominalInner W) (heta : p.2 ∈ S) :
    xProfile (component (modifiedScheme W Q M).base i) p =
      xProfile (component (nominalScheme W).base i) p := by
  have he := baseFields_local_eq (C := W.axis.normalization) (domain_modified W Q M) Q W.profiles
    M.halfPlane (modified_original_domain W Q M) (nominalInner_pos W) M.pressure0
    (fun y hy ↦ (M.fields y hy.1.1 hy.2 (Or.inl (hy.1.2.le.trans M.inner))).1)
    (fun y hy ↦ (M.fields y hy.1.1 hy.2 (Or.inl (hy.1.2.le.trans M.inner))).2)
    i (p := p) ⟨⟨hX, hinner⟩, heta⟩
  fin_cases i <;> exact he

/-- The modified scheme agrees with the hierarchy at order zero below the inner cutoff. -/
theorem baseAgreement_modifiedScheme :
    BaseAgreement (modifiedScheme W Q M) (nominalHierarchy W) (nominalInner W) := by
  constructor
  · intro p hx hi he
    exact (modified_base_local W Q M 0 hx hi he).trans
        ((baseAgreement_nominalScheme W).phi p hx hi (M.subset he))
  · intro p hx hi he
    exact (modified_base_local W Q M 1 hx hi he).trans
        ((baseAgreement_nominalScheme W).axial p hx hi (M.subset he))
  · intro p hx hi he
    exact (modified_base_local W Q M 2 hx hi he).trans
        ((baseAgreement_nominalScheme W).beta p hx hi (M.subset he))

/-- Below the inner cutoff the order-zero angular and axial residual coefficients of the
modified scheme vanish. -/
private theorem modified_zero_coefficients {p : ℝ × ℝ} (hX : 0 < p.1)
    (hinner : p.1 < nominalInner W) (heta : p.2 ∈ S) :
    SlowExpansionResidual.angularCoefficient F.data.h (asSlowProfiles (modifiedScheme W Q M)) 0 p =
        0 ∧
    SlowExpansionResidual.axialCoefficient F.data.h (asSlowProfiles (modifiedScheme W Q M)) 0 p =
        0 := by
  let f := asSlowProfiles (modifiedScheme W Q M)
  let g := asSlowProfiles (nominalScheme W)
  have hg (i : Fin 4) :
      xProfile (component (profiles (modifiedScheme W Q M) 0) i) =ᶠ[𝓝 p]
        xProfile (component (profiles (nominalScheme W) 0) i) := by
    filter_upwards [(isOpen_Ioo.prod M.isOpen).mem_nhds ⟨⟨hX, hinner⟩, heta⟩] with y hy
    rw [profiles_zero, profiles_zero]
    exact modified_base_local W Q M i hy.1.1.le hy.1.2 hy.2
  have hv0 : f.flux 0 =ᶠ[𝓝 p] g.flux 0 := by
    filter_upwards [hg 2] with y hy
    exact congrArg (y.1 * ·) hy
  have hz := nominal_zero_coefficients W hX hinner (M.subset heta)
  have he := zeroCoefficients_congr F.data.h hv0 (hg 1) (hg 0) (hg 3)
  exact ⟨he.1.trans hz.1, he.2.trans hz.2⟩

/-- The modified scheme solves the order-zero equations below the inner cutoff. -/
theorem zeroOrderSolved_modifiedScheme : ZeroOrderSolved (modifiedScheme W Q M) (nominalInner W) :=
  ⟨fun _ hx hi he ↦ (modified_zero_coefficients W Q M hx hi he).1,
   fun _ hx hi he ↦ (modified_zero_coefficients W Q M hx hi he).2⟩

/-- All positive profiles, canonical stress primitives, and global smooth
extensions are rebuilt from the finite modified profile. -/
noncomputable def modifiedCoefficients : SlowBorelBase.Coefficients :=
  coefficients (localization_modifiedScheme W Q M) (baseAgreement_modifiedScheme W Q M)
      (zeroOrderSolved_modifiedScheme W Q M)
      M.contains

/-- On `X ≥ 0` the order-zero profiles of the modified scheme are the normalization times `f`,
then `U` and the pressure of the modified profile. -/
theorem modifiedScheme_zero_fields {p : ℝ × ℝ} (hX : 0 ≤ p.1) :
    xProfile (profiles (modifiedScheme W Q M) 0).phi p = W.axis.normalization * Q.f p ∧
    xProfile (profiles (modifiedScheme W Q M) 0).axial p = Q.U p ∧
    xProfile (profiles (modifiedScheme W Q M) 0).pressure p = Q.pressure p := by
  rw [profiles_zero]
  exact ⟨baseFields_phi (domain_modified W Q M) W.axis.normalization Q M.halfPlane hX,
    baseFields_axial (domain_modified W Q M) W.axis.normalization Q M.halfPlane hX,
    baseFields_pressure (domain_modified W Q M) W.axis.normalization Q M.halfPlane hX⟩

/-- At order zero the modified coefficients are the normalization times `f`, then `U`
and the pressure of the modified profile. -/
theorem modifiedCoefficients_zero_fields {p : ℝ × ℝ} (hX : 0 ≤ p.1) (heta : |p.2| ≤ 1) :
    (modifiedCoefficients W Q M).phi 0 p = W.axis.normalization * Q.f p ∧
    (modifiedCoefficients W Q M).axial 0 p = Q.U p ∧
    (modifiedCoefficients W Q M).pressure 0 p = Q.pressure p := by
  have he := coefficients_fields_eq (localization_modifiedScheme W Q M)
      (baseAgreement_modifiedScheme W Q M)
    (zeroOrderSolved_modifiedScheme W Q M) M.contains 0 hX heta
  have hz := modifiedScheme_zero_fields W Q M hX
  exact ⟨he.1.trans hz.1, he.2.1.trans hz.2.1, he.2.2.trans hz.2.2⟩

/-- Away from the axis every pressure residual coefficient of the modified scheme vanishes. -/
theorem modified_pressureCoefficient (n : ℕ) {p : ℝ × ℝ}
    (hX : 0 < p.1) (heta : p.2 ∈ S) :
    SlowExpansionResidual.pressureCoefficient F.data.h W.axis.normalization
      (asSlowProfiles (modifiedScheme W Q M)) n p = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hpg : (asSlowProfiles (modifiedScheme W Q M)).pressure 0 =ᶠ[𝓝 p] Q.pressure := by
      filter_upwards [continuous_fst.continuousAt (Ioi_mem_nhds hX)] with y hy
      exact (modifiedScheme_zero_fields W Q M hy.le).2.2
    have hpr : SimilarityProfile.partialX ((asSlowProfiles (modifiedScheme W Q M)).pressure 0) p =
        Q.f p ^ 2 := by
      rw [SimilarityProfile.partialX, hpg.fderiv_eq]
      exact Q.radialPartial_pressure (M.halfPlane p.1 hX.le p.2 heta)
    have hphi : (asSlowProfiles (modifiedScheme W Q M)).phi 0 p = W.axis.normalization * Q.f p :=
      (modifiedScheme_zero_fields W Q M hX.le).1
    simp only [SlowExpansionResidual.pressureCoefficient, SlowExpansionResidual.previous,
      SlowExpansionResidual.convolution, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      hpr, hphi, zero_div, add_zero]
    field_simp [W.axis.normalization_pos.ne']; ring
  · exact profiles_pressureCoefficient (modifiedScheme W Q M) hn hX heta

end ModifiedBase

end NavierStokes.AssembledSlowBase
