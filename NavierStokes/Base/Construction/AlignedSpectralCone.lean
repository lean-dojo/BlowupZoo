/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Cone.Spectral
import NavierStokes.Base.Construction.EntranceAlignedBase

/-!
# The spectral cone of the aligned modulated base

The completed profile of Appendix C.3 needs the generic profile and physical-shear identities of
`NavierStokes.ProfileSpectralCone` for one finite modulation, its aligned coefficient family and
its covariance target. The leading frequency and shear of the aligned coefficients are
the modulated angular field and shears read in normalized coordinates (`modulated_frequency_eq`,
`modulated_shear_eq`). A unit direction is glued continuously through both flat edges of the active
annulus (`gluedDirection_continuousOn`). Under the full true cone, `exists_reference_direction`
gives a continuous unit direction meeting the reference cone on a compact reference set, and
`modulated_representative_bounds` collects the resulting bounds for the positive-time
representatives.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition C.3, part (iii): the stress direction through both edges, with the
  cone (7.1) of Section 7.1 on the closed annulus.
-/

open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.AlignedProfileSpectralCone

open Set Function Filter ProfileHistories ProfileSpectralCone
open scoped ContDiff Topology InnerProductSpace

/-! ## The same finite modulated profile and aligned slow coefficients -/

section Modulated

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    (H : NominalConeAssembly.Certificate W) {d : ModulatedProfileAssembly.LoopData W}
    (v : ModulatedProfileAssembly.Witness d)

/-- The leading frequency of the aligned coefficients, as a power of the normalized radius times the
modulated angular field. -/
private theorem modulated_frequency_eq {p : Slow} (hT : 0 < p.2.2) (hR : 0 < p.1) :
    BaseChartJets.leadingFrequency F.data.h W.axis.normalization
        (EntranceAlignedBase.modulatedCoefficients H v) p =
      (BaseChartJets.normalizedCoordinates F.data.h p).1 ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) *
        v.profiles.f (BaseChartJets.normalizedCoordinates F.data.h p).2 := by
  have hh := ConstructedSlowBase.height_pos W
  have hh1 := ConstructedSlowBase.height_lt_half W
  have hX := normalized_X_pos hh hh1 hT hR
  have heta := BaseChartJets.normalizedCoordinates_eta hh hh1 hT
  rw [BaseChartJets.leadingFrequency_eq hh hh1 hT hR,
    (EntranceAlignedBase.modulated_zero_fields H v hX.le heta.le).1]
  field_simp [W.axis.normalization_pos.ne']

/-- The leading shear vector of the aligned coefficients, in terms of the modulated shears. -/
private theorem modulated_shear_eq {p : Slow} (hT : 0 < p.2.2) (hR : 0 < p.1) :
    PhaseEstimates.shearVector
        (BaseChartJets.leadingFrequency F.data.h W.axis.normalization
          (EntranceAlignedBase.modulatedCoefficients H v))
        (BaseChartJets.leadingAxial F.data.h (EntranceAlignedBase.modulatedCoefficients H v)) p =
      BaseChartJets.leadingFrequency F.data.h W.axis.normalization
        (EntranceAlignedBase.modulatedCoefficients H v) p •
          !₂[-ModulatedCone.angularShear v.profiles.E
              (BaseChartJets.normalizedCoordinates F.data.h p).2,
            -ModulatedCone.signedAxialShear v.profiles.E v.profiles.U
              (BaseChartJets.normalizedCoordinates F.data.h p).2] := by
  have hh := ConstructedSlowBase.height_pos W
  have hh1 := ConstructedSlowBase.height_lt_half W
  have hX := normalized_X_pos hh hh1 hT hR
  have heta := (BaseChartJets.normalizedCoordinates_eta hh hh1 hT).le
  exact leading_shear_eq_profile v.profiles hh hh1 W.axis.normalization_pos.ne'
    (EntranceAlignedBase.modulated_smooth H v) hT hR
    (d.domain_nonnegative hX.le (d.parameters_contains (abs_le.mp heta)))
    (v.positive_f hX (abs_le.mp heta)).ne'
    (by filter_upwards [Ioi_mem_nhds hX] with X hXp
        exact (EntranceAlignedBase.modulated_zero_fields H v (p := (X, _)) hXp.le heta).1)
    (by filter_upwards [Ioi_mem_nhds hX] with X hXp
        exact (EntranceAlignedBase.modulated_zero_fields H v (p := (X, _)) hXp.le heta).2.1)

end Modulated

/-! ## A single Euclidean direction through both zero-amplitude edges -/

/-- The continuous linear map `(a, b) ↦ !₂[a, b]` from pairs to the Euclidean plane. -/
noncomputable def planeOfPair : (ℝ × ℝ) →L[ℝ] ℝ^2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p ↦ !₂[p.1, p.2]
    map_add' := by intro p q; ext i; fin_cases i <;> simp
    map_smul' := by intro c p; ext i; fin_cases i <;> simp }

/-- The map from pairs to the plane is injective. -/
private theorem planeOfPair_injective : Injective planeOfPair := by
  intro p q h
  apply Prod.ext
  · exact congrArg (fun z : ℝ^2 ↦ z 0) h
  · exact congrArg (fun z : ℝ^2 ↦ z 1) h

/-- An edge factor of a pair-valued map, transported to the plane. -/
private noncomputable def planeEdgeFactor {J : Set ℝ} {c : ℝ} {S : (ℝ × ℝ) → ℝ × ℝ}
    (F : ActiveAnnulusWeight.EdgeFactor J c S) :
    ActiveAnnulusWeight.EdgeFactor J c (fun p ↦ planeOfPair (S p)) where
  coefficient := fun p ↦ planeOfPair (F.coefficient p)
  order := F.order
  width := F.width
  width_pos := F.width_pos
  domain := F.domain
  domain_open := F.domain_open
  boundary_mem := F.boundary_mem
  smooth := planeOfPair.contDiff.comp_contDiffOn F.smooth
  boundary_ne_zero := by
    intro eta heta hz
    apply F.boundary_ne_zero eta heta
    apply planeOfPair_injective
    simpa only [map_zero] using hz
  identity := by
    intro eta heta x hx hxw
    rw [F.identity eta heta x hx hxw, map_smul]

/-- The normal direction is unchanged by positive scaling. -/
private theorem normalDirection_pos_smul (T : ℝ^2) {c : ℝ} (hc : 0 < c) :
    PrimaryRepresentatives.normalDirection (c • T) = PrimaryRepresentatives.normalDirection T := by
  simp only [PrimaryRepresentatives.normalDirection, norm_smul,
    Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The normal direction of a nonvanishing continuous field is continuous. -/
private theorem normalDirection_continuousAt {S : (ℝ × ℝ) → ℝ^2} {p : ℝ × ℝ}
    (hS : ContinuousAt S p) (hne : S p ≠ 0) :
    ContinuousAt (fun q ↦ PrimaryRepresentatives.normalDirection (S q)) p :=
  (hS.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hS

/-- In the interior this is the stress normalized in the Euclidean
norm. At the two endpoints it uses the corresponding flat factor. -/
noncomputable def gluedDirection (a b : ℝ) (S BL BR : (ℝ × ℝ) → ℝ^2)
    (p : ℝ × ℝ) : ℝ^2 :=
  if p.2 ≤ a then PrimaryRepresentatives.normalDirection (BL (p.1, p.2 - a))
  else if b ≤ p.2 then PrimaryRepresentatives.normalDirection (BR (p.1, b - p.2))
  else PrimaryRepresentatives.normalDirection (S p)

/-- In the interior the glued direction is the normal direction of the stress. -/
private theorem gluedDirection_interior {a b : ℝ} (S BL BR : (ℝ × ℝ) → ℝ^2)
    {p : ℝ × ℝ}
    (hp : p.2 ∈ Ioo a b) : gluedDirection a b S BL BR p =
        PrimaryRepresentatives.normalDirection (S p) := by
  simp [gluedDirection, not_le.mpr hp.1, not_le.mpr hp.2]

/-- The glued direction is continuous through both flat edges. -/
private theorem gluedDirection_continuousOn {J : Set ℝ} {a b cL cR : ℝ}
    {S : (ℝ × ℝ) → ℝ^2} (hab : a < b)
    (FL : ActiveAnnulusWeight.EdgeFactor J cL (ActiveAnnulusWeight.leftChart a S))
    (FR : ActiveAnnulusWeight.EdgeFactor J cR (ActiveAnnulusWeight.rightChart b S))
    (hS : ∀ p ∈ J ×ˢ Ioo a b, ContinuousAt S p)
    (hne : ∀ p ∈ J ×ˢ Ioo a b, S p ≠ 0) :
    ContinuousOn (gluedDirection a b S FL.coefficient FR.coefficient) (J ×ˢ Icc a b) := by
  rintro ⟨eta, y⟩ ⟨heta, hy⟩
  by_cases hl : y = a
  · subst y
    have hB : ContinuousAt FL.coefficient (eta, 0) := FL.smooth.continuousOn.continuousAt
      (FL.domain_open.mem_nhds (FL.boundary_mem ⟨heta, rfl⟩))
    have hn := normalDirection_continuousAt hB (FL.boundary_ne_zero eta heta)
    have hm : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1, q.2 - a)) (eta, a) :=
      continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.sub continuousAt_const)
    have hc := hn.comp_of_eq hm (by simp)
    have hg : gluedDirection a b S FL.coefficient FR.coefficient =ᶠ[𝓝[J ×ˢ Icc a b] (eta, a)]
        (fun q ↦ PrimaryRepresentatives.normalDirection (FL.coefficient (q.1, q.2 - a))) := by
      have hw : ∀ᶠ q : ℝ × ℝ in 𝓝 (eta, a), q.2 < a + FL.width :=
        continuous_snd.continuousAt.eventually (Iio_mem_nhds (by linarith [FL.width_pos]))
      have hb : ∀ᶠ q : ℝ × ℝ in 𝓝 (eta, a), q.2 < b :=
        continuous_snd.continuousAt.eventually (Iio_mem_nhds hab)
      filter_upwards [self_mem_nhdsWithin, hw.filter_mono nhdsWithin_le_nhds,
        hb.filter_mono nhdsWithin_le_nhds] with q hq hqw hqb
      by_cases hqa : q.2 ≤ a
      · simp only [gluedDirection, ite_eq_left hqa]
      · simp only [gluedDirection, ite_eq_right hqa, ite_eq_right (not_le.mpr hqb)]
        have hx : 0 < q.2 - a := sub_pos.mpr (lt_of_not_ge hqa)
        have he := FL.identity q.1 hq.1 (q.2 - a) hx (by linarith)
        simp only [ActiveAnnulusWeight.leftChart] at he
        rw [show a + (q.2 - a) = q.2 by ring] at he
        change S q = _ at he
        rw [he, normalDirection_pos_smul _ (div_pos (FlatCutoff.edge_pos _ hx) (pow_pos hx _))]
    exact hc.continuousWithinAt.congr_of_eventuallyEq_of_mem hg ⟨heta, hy⟩
  by_cases hr : y = b
  · subst y
    have hB : ContinuousAt FR.coefficient (eta, 0) := FR.smooth.continuousOn.continuousAt
      (FR.domain_open.mem_nhds (FR.boundary_mem ⟨heta, rfl⟩))
    have hn := normalDirection_continuousAt hB (FR.boundary_ne_zero eta heta)
    have hm : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1, b - q.2)) (eta, b) :=
      continuous_fst.continuousAt.prodMk (continuousAt_const.sub continuous_snd.continuousAt)
    have hc := hn.comp_of_eq hm (by simp)
    have hg : gluedDirection a b S FL.coefficient FR.coefficient =ᶠ[𝓝[J ×ˢ Icc a b] (eta, b)]
        (fun q ↦ PrimaryRepresentatives.normalDirection (FR.coefficient (q.1, b - q.2))) := by
      have hw : ∀ᶠ q : ℝ × ℝ in 𝓝 (eta, b), b - FR.width < q.2 :=
        continuous_snd.continuousAt.eventually (Ioi_mem_nhds (by linarith [FR.width_pos]))
      have ha : ∀ᶠ q : ℝ × ℝ in 𝓝 (eta, b), a < q.2 :=
        continuous_snd.continuousAt.eventually (Ioi_mem_nhds hab)
      filter_upwards [self_mem_nhdsWithin, hw.filter_mono nhdsWithin_le_nhds,
        ha.filter_mono nhdsWithin_le_nhds] with q hq hqw hqa
      simp only [gluedDirection, ite_eq_right (not_le.mpr hqa)]
      by_cases hqb : b ≤ q.2
      · simp only [ite_eq_left hqb]
      · simp only [ite_eq_right hqb]
        have hx : 0 < b - q.2 := sub_pos.mpr (lt_of_not_ge hqb)
        have he := FR.identity q.1 hq.1 (b - q.2) hx (by linarith)
        simp only [ActiveAnnulusWeight.rightChart] at he
        rw [show b - (b - q.2) = q.2 by ring] at he
        change S q = _ at he
        rw [he, normalDirection_pos_smul _ (div_pos (FlatCutoff.edge_pos _ hx) (pow_pos hx _))]
    exact hc.continuousWithinAt.congr_of_eventuallyEq_of_mem hg ⟨heta, hy⟩
  have hmid : y ∈ Ioo a b := ⟨lt_of_le_of_ne hy.1 (Ne.symm hl), lt_of_le_of_ne hy.2 hr⟩
  have hn := normalDirection_continuousAt (hS (eta, y) ⟨heta, hmid⟩) (hne (eta, y) ⟨heta, hmid⟩)
  apply (hn.continuousWithinAt (s := J ×ˢ Icc a b)).congr_of_eventuallyEq_of_mem _ ⟨heta, hy⟩
  have hm : ∀ᶠ q : ℝ × ℝ in 𝓝 (eta, y), q.2 ∈ Ioo a b :=
    continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hmid)
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with q hq
  exact gluedDirection_interior S FL.coefficient FR.coefficient hq

/-- The glued direction has unit norm. -/
private theorem gluedDirection_norm {J : Set ℝ} {a b cL cR : ℝ}
    {S : (ℝ × ℝ) → ℝ^2}
    (FL : ActiveAnnulusWeight.EdgeFactor J cL (ActiveAnnulusWeight.leftChart a S))
    (FR : ActiveAnnulusWeight.EdgeFactor J cR (ActiveAnnulusWeight.rightChart b S))
    (hne : ∀ p ∈ J ×ˢ Ioo a b, S p ≠ 0) {p : ℝ × ℝ} (hp : p ∈ J ×ˢ Icc a b) :
    ‖gluedDirection a b S FL.coefficient FR.coefficient p‖ = 1 := by
  by_cases hl : p.2 ≤ a
  · have he : p.2 = a := le_antisymm hl hp.2.1
    rw [gluedDirection, ite_eq_left hl, he, sub_self]
    exact PrimaryRepresentatives.normalDirection_unit (FL.boundary_ne_zero p.1 hp.1)
  by_cases hr : b ≤ p.2
  · have he : p.2 = b := le_antisymm hp.2.2 hr
    rw [gluedDirection, ite_eq_right hl, ite_eq_left hr, he, sub_self]
    exact PrimaryRepresentatives.normalDirection_unit (FR.boundary_ne_zero p.1 hp.1)
  rw [gluedDirection_interior S FL.coefficient FR.coefficient ⟨lt_of_not_ge hl, lt_of_not_ge hr⟩]
  exact PrimaryRepresentatives.normalDirection_unit (hne p ⟨hp.1, lt_of_not_ge hl, lt_of_not_ge hr⟩)

/-- A tilt with speed `a (1 + (c/a)²) > 2` lies in the reference cone. -/
private theorem referenceCone_of_speed {F a c : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hv : 2 < a * (1 + (c / a) ^ 2)) :
    PrimaryRepresentatives.ReferenceCone F (F • !₂[-a, -c]) := by
  apply PrimaryRepresentatives.referenceCone_of_shear_coordinates hF ha
  have he : a * (a * (1 + (c / a) ^ 2)) = a ^ 2 + c ^ 2 := by grind
  have hm := mul_lt_mul_of_pos_left hv ha
  nlinarith

/-- The normalized target inequality for a tilted direction. -/
private theorem normalized_target_of_tilt {F a c : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hv : 2 < a * (1 + (c / a) ^ 2)) (B : ℝ × ℝ) (hB : 0 < B.1)
    (hin : 0 < 1 + (c / a) * (B.2 / B.1))
    (hgap : 0 < 2 * (1 + (c / a) * (B.2 / B.1)) ^ 2 -
      (a * (1 + (c / a) ^ 2) - 2) * (B.2 / B.1 - c / a) ^ 2) :
    PrimaryRepresentatives.TargetCone F (F • !₂[-a, -c])
      (PrimaryRepresentatives.normalDirection (planeOfPair B)) := by
  have hne : planeOfPair B ≠ 0 := by
    intro hz
    have hb := congrArg (fun z : ℝ^2 ↦ z 0) hz
    change B.1 = 0 at hb
    exact hB.ne' hb
  exact (targetCone_of_tilt hF ha hv (planeOfPair B) hB hin hgap).pos_smul
    (inv_pos.mpr (norm_pos_iff.mpr hne))

section ClosedDirection

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    {d : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness d)

/-- The shear vector of the modulated profile in logarithmic coordinates, scaled by `omega`. -/
noncomputable def logShear (omega : ℝ) (p : ℝ × ℝ) : ℝ^2 :=
  omega • !₂[-LeadingStressWeights.logShearA v.profiles p,
    -LeadingStressWeights.logShearB v.profiles p]

/-- A single unit direction, continuous through both flat edges,
with the strict spectral target cone on the entire closed annulus. -/
private theorem exists_closed_direction (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ D : (ℝ × ℝ) → ℝ^2,
      ContinuousOn D
          (Icc (-1 : ℝ) 1 ×ˢ
            Icc (LeadingStressWeights.leftEdge W) (LeadingStressWeights.rightEdge W)) ∧
      (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ
          Icc (LeadingStressWeights.leftEdge W) (LeadingStressWeights.rightEdge W), ‖D p‖ = 1) ∧
      (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ
          Ioo (LeadingStressWeights.leftEdge W) (LeadingStressWeights.rightEdge W),
        D p = PrimaryRepresentatives.normalDirection
          (planeOfPair (LeadingStressWeights.logStress v.profiles F.data.h p))) ∧
      ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ
          Icc (LeadingStressWeights.leftEdge W) (LeadingStressWeights.rightEdge W),
        ∀ omega : ℝ, 0 < omega → PrimaryRepresentatives.ReferenceCone omega (logShear v omega p) ∧
          PrimaryRepresentatives.TargetCone omega (logShear v omega p) (D p) := by
  obtain ⟨FL, hFL, hDL⟩ := LeadingStressWeights.inner_direction_positive v hcone
  obtain ⟨FR, hFR, hDR⟩ := LeadingStressWeights.outer_direction_positive v
  let S : (ℝ × ℝ) → ℝ^2 :=
      fun p ↦ planeOfPair (LeadingStressWeights.logStress v.profiles F.data.h p)
  let L : ActiveAnnulusWeight.EdgeFactor (Icc (-1 : ℝ) 1) (W.controls.activationTime ^ 2)
      (ActiveAnnulusWeight.leftChart (LeadingStressWeights.leftEdge W) S) := planeEdgeFactor FL
  let R : ActiveAnnulusWeight.EdgeFactor (Icc (-1 : ℝ) 1) 4
      (ActiveAnnulusWeight.rightChart (LeadingStressWeights.rightEdge W) S) := planeEdgeFactor FR
  let D : (ℝ × ℝ) → ℝ^2 :=
      gluedDirection (LeadingStressWeights.leftEdge W) (LeadingStressWeights.rightEdge W)
    S L.coefficient R.coefficient
  have hab := LeadingStressWeights.edges_ordered W
  have hS (p : ℝ × ℝ) (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ
      Ioo (LeadingStressWeights.leftEdge W) (LeadingStressWeights.rightEdge W)) :
          ContinuousAt S p := by
    have hm := LeadingStressWeights.logStress_mem v (p := p) hp.1
    exact planeOfPair.continuous.continuousAt.comp_of_eq
      ((LeadingStressWeights.logStress_smooth v.profiles F.data.h).continuousOn.continuousAt
        ((LeadingStressWeights.logStressDomain_open v.profiles F.data.h).mem_nhds hm)) rfl
  have hne (p : ℝ × ℝ) (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ
      Ioo (LeadingStressWeights.leftEdge W) (LeadingStressWeights.rightEdge W)) : S p ≠ 0 := by
    intro hz
    apply LeadingStressWeights.logStress_ne_zero v hcone hp.1 hp.2
    apply planeOfPair_injective
    simpa only [map_zero] using hz
  refine ⟨D, gluedDirection_continuousOn hab L R hS hne,
    (fun p hp ↦ gluedDirection_norm L R hne hp),
    (fun p hp ↦ gluedDirection_interior S L.coefficient R.coefficient hp.2), ?_⟩
  rintro ⟨eta, y⟩ ⟨heta, hy⟩ omega homega
  have hspeed := LeadingStressWeights.closed_shear_positive v hcone heta hy
  have href : PrimaryRepresentatives.ReferenceCone omega (logShear v omega (eta, y)) :=
    referenceCone_of_speed homega hspeed.1 hspeed.2
  refine ⟨href, ?_⟩
  by_cases hl : y = LeadingStressWeights.leftEdge W
  · subst y
    obtain ⟨dl, el, O, hdl, _, hel, _, _, _, hmargin, _⟩ := hDL.1
    have hm := hmargin eta heta 0 ⟨le_rfl, hdl.le⟩
    have hin := hel.trans_le hm.1
    have hgap := hel.trans_le hm.2
    simp only [ActiveAnnulusWeight.leftChart, add_zero,
      ActiveAnnulusWeight.directionProjection, ActiveAnnulusWeight.directionGap,
      ActiveAnnulusWeight.tilt, LeadingStressWeights.logSlope,
      LeadingStressWeights.logSpeed, ActivationContinuation.shearSize] at hin hgap
    have ht := normalized_target_of_tilt homega hspeed.1 hspeed.2
      (FL.coefficient (eta, 0)) (hFL eta heta) hin hgap
    simpa only [D, gluedDirection, ite_eq_left le_rfl, sub_self, L, planeEdgeFactor,
      logShear] using ht
  by_cases hr : y = LeadingStressWeights.rightEdge W
  · subst y
    obtain ⟨dr, er, O, hdr, _, her, _, _, _, hmargin, _⟩ := hDR.1
    have hm := hmargin eta heta 0 ⟨le_rfl, hdr.le⟩
    have hin := her.trans_le hm.1
    have hgap := her.trans_le hm.2
    simp only [ActiveAnnulusWeight.rightChart, sub_zero,
      ActiveAnnulusWeight.directionProjection, ActiveAnnulusWeight.directionGap,
      ActiveAnnulusWeight.tilt, LeadingStressWeights.logSlope,
      LeadingStressWeights.logSpeed, ActivationContinuation.shearSize] at hin hgap
    have ht := normalized_target_of_tilt homega hspeed.1 hspeed.2
      (FR.coefficient (eta, 0)) (hFR eta heta) hin hgap
    simpa only [D, gluedDirection, ite_eq_right (not_le.mpr hab), ite_eq_left le_rfl,
      sub_self, R, planeEdgeFactor, logShear] using ht
  have hmid : y ∈ Ioo (LeadingStressWeights.leftEdge W) (LeadingStressWeights.rightEdge W) :=
    ⟨lt_of_le_of_ne hy.1 (Ne.symm hl), lt_of_le_of_ne hy.2 hr⟩
  have hx : 0 < Real.exp y := Real.exp_pos _
  have hleft : NominalConeAssembly.activeLeft W < Real.exp y :=
    (Real.log_lt_iff_lt_exp (NominalConeAssembly.activeLeft_pos W)).mp hmid.1
  have hright : Real.exp y < NominalConeAssembly.activeRight W :=
    (Real.lt_log_iff_exp_lt (LeadingStressWeights.activeRight_pos W)).mp hmid.2
  have hdom := d.domain_nonnegative (p := (Real.exp y, eta)) hx.le (d.parameters_contains heta)
  have hf := v.positive_f (p := (Real.exp y, eta)) hx heta
  have hs := NominalConeAssembly.modulated_shears_eq v.profiles hdom hx hf.ne'
  have ht := (profile_spectral_cones v.profiles F.data.h hdom hx hf homega
    (hcone (Real.exp y, eta) hleft hright heta)).2
  rw [hs.1, hs.2] at ht
  have he : S (eta, y) = stressVector v.profiles F.data.h (Real.exp y, eta) := rfl
  have ht' := ht.pos_smul (inv_pos.mpr (norm_pos_iff.mpr (hne (eta, y) ⟨heta, hmid⟩)))
  change PrimaryRepresentatives.TargetCone omega _ (D (eta, y))
  rw [show D (eta, y) = PrimaryRepresentatives.normalDirection (S (eta, y)) from
    gluedDirection_interior S L.coefficient R.coefficient hmid]
  simpa only [logShear, LeadingStressWeights.logShearA, LeadingStressWeights.logShearB,
    LeadingStressWeights.logPoint, PrimaryRepresentatives.normalDirection, he] using ht'

end ClosedDirection

/-- The compact reference set of slow parameters over the active interval. -/
noncomputable def referenceSet {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F) :
    Set Slow :=
  PrimaryRepresentatives.referenceCompact F.data.h (NominalConeAssembly.activeLeft W)
    (NominalConeAssembly.activeRight W)

/-- The logarithmic point `(eta, log X)` of the stable inner point. -/
noncomputable def referenceLogPoint {F : OutgoingProfile.Profile} (_W : NominalProfile.Witness F)
    (p : Slow) : ℝ × ℝ :=
  ((PositiveRepresentatives.stableInner F.data.h p).2,
    Real.log (PositiveRepresentatives.stableInner F.data.h p).1)

/-- The positivity facts at a reference parameter: stability, positive radius, positive scalar and
positive inner radius. -/
structure ReferencePointData {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    (p : Slow) : Prop where
  /-- The slow point lies in the stable reference domain. -/
  stable : p ∈ PositiveRepresentatives.stableDomain F.data.h
  /-- The slow radius is positive. -/
  radius : 0 < p.1
  /-- The stable similarity coordinate is positive. -/
  scalar : 0 < PositiveRepresentatives.stableQ F.data.h p
  /-- The normalized inner squared radius is positive. -/
  inner_pos : 0 < (PositiveRepresentatives.stableInner F.data.h p).1
  /-- The normalized inner parameter belongs to the closed interval from minus one to one. -/
  parameter : (PositiveRepresentatives.stableInner F.data.h p).2 ∈ Icc (-1 : ℝ) 1
  /-- The logarithmic reference point lies in the prescribed parameter and radial rectangle. -/
  log_mem : referenceLogPoint W p ∈ Icc (-1 : ℝ) 1 ×ˢ
    Icc (LeadingStressWeights.leftEdge W) (LeadingStressWeights.rightEdge W)

/-- The reference set is compact. -/
theorem referenceSet_compact {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F) :
    IsCompact (referenceSet W) :=
  PrimaryRepresentatives.referenceCompact_isCompact (ConstructedSlowBase.height_pos W).le
    (ConstructedSlowBase.height_lt_half W) (NominalConeAssembly.activeLeft_pos W)
        (LeadingStressWeights.activeLeft_lt_activeRight W).le

/-- Every point of the reference set satisfies the reference point data. -/
theorem reference_point {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    {p : Slow} (hp : p ∈ referenceSet W) : ReferencePointData W p := by
  have hh := (ConstructedSlowBase.height_pos W).le
  have hh1 := ConstructedSlowBase.height_lt_half W
  have ha := NominalConeAssembly.activeLeft_pos W
  have hab := (LeadingStressWeights.activeLeft_lt_activeRight W).le
  have hs := PositiveRepresentatives.referenceCompact_subset_stableDomain hh hh1 ha hab hp
  have hX := (PositiveRepresentatives.stableQ_bounds_reference hh hh1 ha hab hp).2
  have he := PositiveRepresentatives.stableEta_mem_reference hh hh1 ha hab hp
  have hx : 0 < (PositiveRepresentatives.stableInner F.data.h p).1 := ha.trans_le hX.1
  refine ⟨hs, hs.1, (PositiveRepresentatives.stableQ_spec hs).1, hx, he, he, ?_, ?_⟩
  · exact Real.log_le_log ha hX.1
  · exact Real.log_le_log hx hX.2

section ReferenceFunctions

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    {d : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness d)

/-- The reference frequency, the stable pullback of the modulated angular field. -/
noncomputable def referenceFrequency : Slow → ℝ :=
  PositiveRepresentatives.stablePullback F.data.h (-CoordinateAlgebra.A F.data.h - 1 / 2)
      v.profiles.f

/-- The reference shear vector, the reference frequency times the shears at the stable inner point.
-/
noncomputable def referenceShear (p : Slow) : ℝ^2 :=
  referenceFrequency v p •
      !₂[-ActivationContinuation.shearA v.profiles (PositiveRepresentatives.stableInner F.data.h p),
    -ActivationContinuation.shearB v.profiles (PositiveRepresentatives.stableInner F.data.h p)]

/-- The reference frequency is positive on the reference set. -/
private theorem referenceFrequency_pos {p : Slow} (hp : p ∈ referenceSet W) : 0 <
    referenceFrequency v p := by
  have h := reference_point W hp
  exact mul_pos (Real.rpow_pos_of_pos h.scalar _) (v.positive_f h.inner_pos h.parameter)

/-- The reference frequency, shear and logarithmic point are continuous on the reference set. -/
private theorem reference_continuous : ContinuousOn (referenceFrequency v) (referenceSet W) ∧
    ContinuousOn (referenceShear v) (referenceSet W) ∧
        ContinuousOn (referenceLogPoint W) (referenceSet W) := by
  have hh := (ConstructedSlowBase.height_pos W).le
  have hh1 := (ConstructedSlowBase.height_lt_half W).le
  have hF : ContinuousOn (referenceFrequency v) (referenceSet W) := by
    intro p hp
    have h := reference_point W hp
    exact (PositiveRepresentatives.stablePullback_smoothAt hh hh1 _ h.stable
      (v.profiles.f_smooth.contDiffAt (d.domain.isOpen.mem_nhds
        (d.domain_nonnegative h.inner_pos.le
            (d.parameters_contains h.parameter))))).continuousAt.continuousWithinAt
  have hs {p : Slow} (hp : p ∈ referenceSet W) := NominalConeAssembly.shears_smoothAt v.profiles
    (d.domain_nonnegative (reference_point W hp).inner_pos.le
      (d.parameters_contains (reference_point W hp).parameter)) (reference_point W hp).inner_pos
    (v.positive_f (reference_point W hp).inner_pos (reference_point W hp).parameter).ne'
  have hI {p : Slow} (hp : p ∈ referenceSet W) :=
    PositiveRepresentatives.stableInner_smoothAt hh hh1 (reference_point W hp).stable
  refine ⟨hF, signedShear_continuousOn hF
    (fun p hp ↦ ((hs hp).1.comp p (hI hp)).continuousAt.continuousWithinAt)
    (fun p hp ↦ ((hs hp).2.comp p (hI hp)).continuousAt.continuousWithinAt), ?_⟩
  intro p hp
  have h := reference_point W hp
  have hs := (PositiveRepresentatives.stableInner_smoothAt hh hh1 h.stable).continuousAt
  exact (hs.snd.prodMk (hs.fst.log h.inner_pos.ne')).continuousWithinAt

/-- The stable inner point is the normalized coordinate point. -/
theorem stableInner_eq_normalized (W : NominalProfile.Witness F) {p : Slow} (hT : 0 < p.2.2) :
    PositiveRepresentatives.stableInner F.data.h p =
        (BaseChartJets.normalizedCoordinates F.data.h p).2 := by
  rw [PositiveRepresentatives.stableInner_eq_chartInner (ConstructedSlowBase.height_pos W)
    (ConstructedSlowBase.height_lt_half W) hT, BaseChartJets.normalizedCoordinates_eq]
  rfl

/-- For positive times, the reference frequency is the leading frequency of the aligned
coefficients. -/
private theorem referenceFrequency_eq_modulated (H : NominalConeAssembly.Certificate W)
    {p : Slow} (hT : 0 < p.2.2) (hR : 0 < p.1) :
    referenceFrequency v p = BaseChartJets.leadingFrequency F.data.h W.axis.normalization
      (EntranceAlignedBase.modulatedCoefficients H v) p := by
  rw [modulated_frequency_eq H v hT hR]
  unfold referenceFrequency PositiveRepresentatives.stablePullback
  rw [stableInner_eq_normalized W hT, PositiveRepresentatives.stableQ_eq_chartQ
    (ConstructedSlowBase.height_pos W) (ConstructedSlowBase.height_lt_half W) hT,
    BaseChartJets.normalizedCoordinates_eq]

/-- For positive times, the reference shear is the leading shear of the aligned coefficients. -/
private theorem referenceShear_eq_modulated (H : NominalConeAssembly.Certificate W)
    {p : Slow} (hT : 0 < p.2.2) (hR : 0 < p.1) : referenceShear v p =
      PhaseEstimates.shearVector (BaseChartJets.leadingFrequency F.data.h W.axis.normalization
        (EntranceAlignedBase.modulatedCoefficients H v))
        (BaseChartJets.leadingAxial F.data.h (EntranceAlignedBase.modulatedCoefficients H v))
            p := by
  have hh := ConstructedSlowBase.height_pos W
  have hh1 := ConstructedSlowBase.height_lt_half W
  have hx := normalized_X_pos hh hh1 hT hR
  have he := abs_le.mp (BaseChartJets.normalizedCoordinates_eta hh hh1 hT).le
  have hs := NominalConeAssembly.modulated_shears_eq v.profiles
    (d.domain_nonnegative hx.le (d.parameters_contains he)) hx (v.positive_f hx he).ne'
  rw [referenceShear, referenceFrequency_eq_modulated v H hT hR, stableInner_eq_normalized W hT,
    modulated_shear_eq H v hT hR, hs.1, hs.2]

/-- The logarithmic point of the reference is the stable inner point. -/
private theorem referenceLogPoint_profile {p : Slow} (hp : p ∈ referenceSet W) :
    LeadingStressWeights.logPoint (referenceLogPoint W p) =
        PositiveRepresentatives.stableInner F.data.h p := by
  have h := reference_point W hp
  apply Prod.ext
  · exact Real.exp_log h.inner_pos
  · rfl

/-- Under the full true cone, the aligned coefficients satisfy the reference cone at every
positive-time point of the reference set. -/
theorem modulated_positive_reference_cone (H : NominalConeAssembly.Certificate W)
    (hcone : LeadingStressWeights.FullTrueCone v) {p : Slow}
    (hp : p ∈ PositiveRepresentatives.positivePart (referenceSet W)) :
    PrimaryRepresentatives.ReferenceCone
      (BaseChartJets.leadingFrequency F.data.h W.axis.normalization
        (EntranceAlignedBase.modulatedCoefficients H v) p)
      (PhaseEstimates.shearVector (BaseChartJets.leadingFrequency F.data.h W.axis.normalization
        (EntranceAlignedBase.modulatedCoefficients H v))
        (BaseChartJets.leadingAxial F.data.h (EntranceAlignedBase.modulatedCoefficients H v))
            p) := by
  have reference_cone (hcone : LeadingStressWeights.FullTrueCone v)
      {p : Slow} (hp : p ∈ referenceSet W) :
      PrimaryRepresentatives.ReferenceCone (referenceFrequency v p) (referenceShear v p) := by
    have h := reference_point W hp
    obtain ⟨ha, hv⟩ := LeadingStressWeights.closed_shear_positive v hcone h.parameter h.log_mem.2
    change 0 < LeadingStressWeights.logShearA v.profiles (referenceLogPoint W p) at ha
    change 2 < LeadingStressWeights.logSpeed v.profiles (referenceLogPoint W p) at hv
    simp only [LeadingStressWeights.logShearA, LeadingStressWeights.logShearB,
      LeadingStressWeights.logSpeed, referenceLogPoint_profile hp] at ha hv
    exact referenceCone_of_speed (referenceFrequency_pos v hp) ha hv
  have h := reference_cone hcone hp.1
  rwa [referenceFrequency_eq_modulated v H hp.2 (reference_point W hp.1).radius,
    referenceShear_eq_modulated v H hp.2 (reference_point W hp.1).radius] at h

/-- Under the full true cone, a continuous unit direction on the reference set, pulled back by the
stable similarity branch and including the regular zero-time boundary, meets the reference cone. -/
theorem exists_reference_direction (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ T : Slow → ℝ^2, ContinuousOn T (referenceSet W) ∧
      ∀ p ∈ referenceSet W, ‖T p‖ = 1 ∧
        PrimaryRepresentatives.ReferenceCone (referenceFrequency v p) (referenceShear v p) ∧
        PrimaryRepresentatives.TargetCone (referenceFrequency v p) (referenceShear v p) (T p) ∧
        ((PositiveRepresentatives.stableInner F.data.h p).1 ∈
          Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
          T p = PrimaryRepresentatives.normalDirection
            (stressVector v.profiles F.data.h
                (PositiveRepresentatives.stableInner F.data.h p))) := by
  obtain ⟨D, hDc, hDn, hDi, hDs⟩ := exists_closed_direction v hcone
  let T : Slow → ℝ^2 := fun p ↦ D (referenceLogPoint W p)
  refine ⟨T, hDc.comp (reference_continuous v).2.2 (fun p hp ↦ (reference_point W hp).log_mem), ?_⟩
  intro p hp
  have h := reference_point W hp
  have hs :=
      hDs (referenceLogPoint W p) h.log_mem (referenceFrequency v p) (referenceFrequency_pos v hp)
  have hshear : logShear v (referenceFrequency v p) (referenceLogPoint W p) =
      referenceShear v p := by
    unfold logShear referenceShear LeadingStressWeights.logShearA LeadingStressWeights.logShearB
    rw [referenceLogPoint_profile hp]
  rw [hshear] at hs
  refine ⟨hDn _ h.log_mem, hs.1, hs.2, ?_⟩
  intro hinner
  have hlog : (referenceLogPoint W p).2 ∈
      Ioo (LeadingStressWeights.leftEdge W) (LeadingStressWeights.rightEdge W) := by
    constructor
    · exact Real.log_lt_log (NominalConeAssembly.activeLeft_pos W) hinner.1
    · exact Real.log_lt_log h.inner_pos hinner.2
  have he := hDi (referenceLogPoint W p) ⟨h.parameter, hlog⟩
  change T p = _ at he
  rw [he]
  change PrimaryRepresentatives.normalDirection (stressVector v.profiles F.data.h
    (LeadingStressWeights.logPoint (referenceLogPoint W p))) = _
  rw [referenceLogPoint_profile hp]

/-- The reference parameters and the mixed target margin for the positive-time representatives of
the aligned base, with constants and one threshold chosen before every active band and label. -/
theorem modulated_representative_bounds (H : NominalConeAssembly.Certificate W)
    (hcone : LeadingStressWeights.FullTrueCone v) :
    let K := referenceSet W
    let F₀ := BaseChartJets.leadingFrequency F.data.h W.axis.normalization
      (EntranceAlignedBase.modulatedCoefficients H v)
    let G₀ := BaseChartJets.leadingAxial F.data.h (EntranceAlignedBase.modulatedCoefficients H v)
    let g₀ := PhaseEstimates.shearVector F₀ G₀
    ∃ (T : Slow → ℝ^2) (M u eta : ℝ), 1 ≤ M ∧ 0 < u ∧ 0 < eta ∧
      ContinuousOn T K ∧ (∀ p ∈ K, ‖T p‖ = 1) ∧
      (∀ p ∈ K, (PositiveRepresentatives.stableInner F.data.h p).1 ∈
        Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
        T p = PrimaryRepresentatives.normalDirection
          (stressVector v.profiles F.data.h (PositiveRepresentatives.stableInner F.data.h p))) ∧
      (∀ L : PositiveRepresentatives.ActiveLabel K,
        PrimaryRepresentatives.ParameterBounds M (PositiveRepresentatives.representative K L).1
          (F₀ (PositiveRepresentatives.representative K L))
          (g₀ (PositiveRepresentatives.representative K L))) ∧
      ∃ N : ℕ, ∀ L : PositiveRepresentatives.ActiveLabel K, N ≤ L.val.1 →
        ∀ p ∈ PositiveRepresentatives.positivePart K,
          p ∈ PrimaryRepresentatives.gridBox L.val.1 L.val.2 2 →
          ⟪T p,
              PrimaryRepresentatives.normalDirection
              (g₀ (PositiveRepresentatives.representative K L))⟫_ℝ ≤ -eta ∧
          |PrimaryRepresentatives.c0 (F₀ (PositiveRepresentatives.representative K L))
              (g₀ (PositiveRepresentatives.representative K L)) *
            ⟪T p,
                PrimaryRepresentatives.transverseDirection
                (g₀ (PositiveRepresentatives.representative K L))⟫_ℝ /
            ⟪T p,
                PrimaryRepresentatives.normalDirection
                (g₀ (PositiveRepresentatives.representative K L))⟫_ℝ| + eta ≤
            PrimaryRepresentatives.slopeRatio u := by
  dsimp only
  obtain ⟨T, hT, hspec⟩ := exists_reference_direction v hcone
  have hcont := reference_continuous v
  have hF : EqOn (BaseChartJets.leadingFrequency F.data.h W.axis.normalization
      (EntranceAlignedBase.modulatedCoefficients H v)) (referenceFrequency v)
      (PositiveRepresentatives.positivePart (referenceSet W)) := by
    intro p hp
    exact (referenceFrequency_eq_modulated v H hp.2 (reference_point W hp.1).radius).symm
  have hg : EqOn (PhaseEstimates.shearVector
      (BaseChartJets.leadingFrequency F.data.h W.axis.normalization
          (EntranceAlignedBase.modulatedCoefficients H v))
      (BaseChartJets.leadingAxial F.data.h (EntranceAlignedBase.modulatedCoefficients H v)))
      (referenceShear v) (PositiveRepresentatives.positivePart (referenceSet W)) := by
    intro p hp
    exact (referenceShear_eq_modulated v H hp.2 (reference_point W hp.1).radius).symm
  obtain ⟨M, hM, hMb⟩ := PositiveRepresentatives.representative_parameter_bounds
    (referenceSet_compact W) hcont.1 hcont.2.1 (fun p hp ↦ (reference_point W hp).radius)
      (fun p hp ↦ (hspec p hp).2.1) hF hg
  obtain ⟨u, eta, hu, he, N, hNb⟩ := PositiveRepresentatives.representative_target_margin
    (T := T) (Text := T) (referenceSet_compact W) hcont.1 hcont.2.1 hT
      (fun p hp ↦ (hspec p hp).2.1) (fun p hp ↦ (hspec p hp).2.2.1)
        hF hg (fun _ _ ↦ rfl)
  exact ⟨T, M, u, eta, hM, hu, he, hT, fun p hp ↦ (hspec p hp).1,
    fun p hp ↦ (hspec p hp).2.2.2, hMb, N, hNb⟩

end ReferenceFunctions

end NavierStokes.AlignedProfileSpectralCone
