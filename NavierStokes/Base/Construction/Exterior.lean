/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Geometry.Exterior
import NavierStokes.Base.Construction.ConstructedSlowBase

/-!
# Exact exterior of the repaired modulated slow base

The corrected profiles of Proposition C.2 leave the region beyond the outer radius untouched.
Here that becomes an exact exterior for the slow base, as used in the proof of Proposition C.3.
The pressure constant comes from the restored integral of the squared regular swirl together
with the unchanged axis pressure (`pressure_equal_after`); equality of the swirl alone beyond the
radius does not fix it. Beyond the nominal outer radius every positive-order coefficient vanishes
and the leading coefficients are the heat coefficients, so `realized_base_eq_heat` identifies the
realized base with the heat fields and `realized_base_residual_zero` shows that the residual
vanishes there. The scheme interface records the extended coefficient formulas and allows any
seed cutoff with the same order-zero profile and outer radius, including the entrance-aligned
scheme. `realized_terminal_extension` then glues the heat fields at time `1` smoothly onto the
realized base.

## Main definitions

* `RestoredSquaredSwirl`: the squared-swirl integral at the outer radius is the nominal one.
* `RealizesScheme`: the coefficients are the extended coefficients of a scheme.
* `completedVelocity`, `completedPressure`: a field continued by the heat fields from time `1`.

## Main results

* `realized_base_eq_heat`: on the exterior the realized base equals the heat fields.
* `realized_base_residual_zero`: the realized base has zero residual on the exterior.
* `realized_terminal_extension`: the heat fields glue smoothly onto the realized base at time `1`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition C.3, part (v): the heat exterior (4.29) of Theorem 4.6, retained by
  (C.17).
-/

namespace NavierStokes.ModulatedExterior

noncomputable section

open Set Filter MeasureTheory
open ProblemStatement SimilarityProfile SlowBorelBase BaseExterior
open GlobalSlowProfiles AssembledSlowBase
open scoped Topology ContDiff

section IntegralAnchors

/-- A primitive equality propagates through an unchanged tail. -/
private theorem integral_equal_after {f g : ℝ → ℝ} {B X : ℝ}
    (hB : 0 ≤ B) (hX : B ≤ X)
    (hf : ContinuousOn f (Icc 0 X)) (hg : ContinuousOn g (Icc 0 X))
    (hanchor : (∫ r in (0 : ℝ)..B, f r) = ∫ r in (0 : ℝ)..B, g r)
    (htail : EqOn f g (Icc B X)) :
    (∫ r in (0 : ℝ)..X, f r) = ∫ r in (0 : ℝ)..X, g r := by
  have hsplit {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 X)) :
      (∫ r in (0 : ℝ)..X, φ r) = (∫ r in (0 : ℝ)..B, φ r) + ∫ r in B..X, φ r :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hφ.mono (Icc_subset_Icc le_rfl hX)).intervalIntegrable_of_Icc hB)
      ((hφ.mono (Icc_subset_Icc hB le_rfl)).intervalIntegrable_of_Icc hX)).symm
  rw [hsplit hf, hsplit hg, hanchor,
    intervalIntegral.integral_congr (by rwa [uIcc_of_le hX] : EqOn f g (uIcc B X))]

/-- Two profiles with the same axis pressure, the same squared-swirl integral at `B` and the same
swirl on `[B, X]` have the same pressure at `X`. -/
private theorem pressure_equal_after {D D' : ProfileHistories.RadialDomain}
    (P : ProfileHistories.Profiles D) (Q : ProfileHistories.Profiles D')
    {B X eta : ℝ} (hB : 0 ≤ B) (hX : B ≤ X)
    (hP : ∀ r ∈ Icc 0 X, (r, eta) ∈ D.carrier)
    (hQ : ∀ r ∈ Icc 0 X, (r, eta) ∈ D'.carrier)
    (h0 : P.pressure0 = Q.pressure0)
    (hanchor : ProfileHistories.primitive (fun w ↦ P.f w ^ 2) (B, eta) =
      ProfileHistories.primitive (fun w ↦ Q.f w ^ 2) (B, eta))
    (htail : ∀ r ∈ Icc B X, P.f (r, eta) = Q.f (r, eta)) :
    P.pressure (X, eta) = Q.pressure (X, eta) := by
  have he := integral_equal_after hB hX
    ((P.f_smooth.pow 2).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hP)
    ((Q.f_smooth.pow 2).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hQ)
    hanchor (fun r hr ↦ congrArg (fun u : ℝ ↦ u ^ 2) (htail r hr))
  change (∫ r in (0 : ℝ)..X, P.f (r, eta) ^ 2) =
    ∫ r in (0 : ℝ)..X, Q.f (r, eta) ^ 2 at he
  change P.pressure0 eta + (∫ r in (0 : ℝ)..X, P.f (r, eta) ^ 2) =
    Q.pressure0 eta + (∫ r in (0 : ℝ)..X, Q.f (r, eta) ^ 2)
  rw [h0, he]

end IntegralAnchors

section FiniteModification

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    {D : ProfileHistories.RadialDomain} (Q : ProfileHistories.Profiles D)
    {S : Set ℝ} {lo hi : ℝ} (M : FiniteModification W Q S lo hi)

/-- For each parameter in `S`, the squared-swirl integral of `Q` at the nominal outer radius equals
the nominal one. -/
def RestoredSquaredSwirl : Prop := ∀ eta ∈ S,
  ProfileHistories.primitive (fun w ↦ Q.f w ^ 2) (nominalOuterX W, eta) =
    ProfileHistories.primitive (fun w ↦ W.profiles.f w ^ 2) (nominalOuterX W, eta)

include M

/-- Beyond the nominal outer radius the modified profile has the nominal fields. -/
private theorem modified_fields_after {X eta : ℝ} (hX : nominalOuterX W ≤ X) (heta : eta ∈ S) :
    Q.f (X, eta) = W.profiles.f (X, eta) ∧ Q.U (X, eta) = W.profiles.U (X, eta) :=
  M.fields (X, eta) ((nominalOuterX_pos W).le.trans hX) heta
    (Or.inr ((modification_before_outer W Q M).le.trans hX))

end FiniteModification

section SchemeRealization

/-- The coefficients `d` are the extended coefficients of the scheme `s`, with any inner cutoff. -/
structure RealizesScheme {S : Set ℝ} {h C : ℝ} (s : Scheme S h C)
    (hI : Icc (-1 : ℝ) 1 ⊆ S) (d : Coefficients) : Prop where
  /-- The angular coefficient sequence is the extended angular sequence of the scheme. -/
  phi : d.phi = fun n ↦ extendedCoefficient s hI n 0
  /-- The axial coefficient sequence is the extended axial sequence of the scheme. -/
  axial : d.axial = fun n ↦ extendedCoefficient s hI n 1
  /-- The pressure coefficient sequence is the extended pressure sequence of the scheme. -/
  pressure : d.pressure = fun n ↦ extendedCoefficient s hI n 3

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    {D : ProfileHistories.RadialDomain} (Q : ProfileHistories.Profiles D)
    {S : Set ℝ} {lo hi : ℝ} (M : FiniteModification W Q S lo hi)
    {s : Scheme S F.data.h W.axis.normalization} {d : Coefficients}
    (hd : RealizesScheme s M.contains d)
    (hbase : s.base = (modifiedScheme W Q M).base)
    (houter : s.B = nominalOuterRadius W)

include hd hbase in
/-- The order-zero realized coefficients are the normalized fields and pressure of the modified
profile. -/
private theorem realized_zero_fields {p : Inner} (hX : 0 ≤ p.1) (heta : |p.2| ≤ 1) :
    d.phi 0 p = W.axis.normalization * Q.f p ∧ d.axial 0 p = Q.U p ∧
      d.pressure 0 p = Q.pressure p := by
  have hs : profiles s 0 = profiles (modifiedScheme W Q M) 0 :=
    (profiles_zero s).trans (hbase.trans (profiles_zero (modifiedScheme W Q M)).symm)
  have hz := modifiedScheme_zero_fields W Q M hX
  rw [← hs] at hz
  rw [hd.phi, hd.axial, hd.pressure]
  exact ⟨(extendedCoefficient_eq s M.contains 0 0 hX heta).trans hz.1,
    (extendedCoefficient_eq s M.contains 0 1 hX heta).trans hz.2.1,
    (extendedCoefficient_eq s M.contains 0 3 hX heta).trans hz.2.2⟩

include hd houter in
/-- Beyond the nominal outer radius every positive-order realized coefficient vanishes. -/
theorem realized_positive_exterior {n : ℕ} (hn : 0 < n) {p : Inner}
    (hX : nominalOuterX W ≤ p.1) :
    d.phi n p = 0 ∧ d.axial n p = 0 ∧ d.pressure n p = 0 := by
  have hx : s.B ^ 2 / 2 ≤ p.1 := by rwa [houter, nominalOuterRadius_square]
  rw [hd.phi, hd.axial, hd.pressure]
  exact ⟨extendedCoefficient_zero_exterior s M.contains hn 0 hx,
    extendedCoefficient_zero_exterior s M.contains hn 1 hx,
    extendedCoefficient_zero_exterior s M.contains hn 3 hx⟩

include hd hbase houter

/-- Beyond the nominal outer radius every realized axial coefficient vanishes. -/
theorem realized_axial_zero_all (n : ℕ) {p : Inner}
    (hX : nominalOuterX W ≤ p.1) (heta : |p.2| ≤ 1) : d.axial n p = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(realized_zero_fields W Q M hd hbase ((nominalOuterX_pos W).le.trans hX) heta).2.1]
    exact ((modified_fields_after W Q M hX (M.contains (abs_le.mp heta))).2).trans
      (nominal_exterior_base W hX heta).1
  · exact (realized_positive_exterior W Q M hd houter hn hX).2.1

/-- Beyond the nominal outer radius the primitive of every realized axial coefficient vanishes. -/
theorem realized_primitive_zero_all (n : ℕ) {p : Inner}
    (hX : nominalOuterX W ≤ p.1) (heta : |p.2| ≤ 1) :
    ProfileHistories.primitive (d.axial n) p = 0 := by
  have modified_mass_after {X eta : ℝ} (hX : nominalOuterX W ≤ X) (heta : eta ∈ S) :
      Q.M (X, eta) = W.profiles.M (X, eta) := by
    apply integral_equal_after (nominalOuterX_pos W).le hX
      (Q.U_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr ↦ M.halfPlane r hr.1 eta heta))
      (W.profiles.U_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr ↦ modified_original_domain W Q M r hr.1 eta heta))
      (M.mass eta heta)
    exact fun r hr ↦ (modified_fields_after W Q M hr.1 heta).2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp0 : 0 ≤ p.1 := (nominalOuterX_pos W).le.trans hX
    have he : EqOn (fun r ↦ d.axial 0 (r, p.2)) (fun r ↦ Q.U (r, p.2)) (uIcc 0 p.1) := by
      intro r hr
      rw [uIcc_of_le hp0] at hr
      exact (realized_zero_fields W Q M hd hbase (p := (r, p.2)) hr.1 heta).2.1
    change (∫ r in (0 : ℝ)..p.1, d.axial 0 (r, p.2)) = 0
    rw [intervalIntegral.integral_congr he]
    exact (modified_mass_after hX (M.contains (abs_le.mp heta))).trans
      (nominal_exterior_base W hX heta).2
  · rw [hd.axial]
    apply extended_axial_primitive_zero s M.contains hn _ heta
    rwa [houter, nominalOuterRadius_square]

/-- The realized coefficients satisfy the exterior support and stream-mass identities for every
inner cutoff. -/
theorem realized_exterior_coefficients : ExteriorCoefficients d (nominalExteriorRadius W) := by
  constructor
  · intro n p hp heta
    exact realized_axial_zero_all W Q M hd hbase houter n
      ((nominalExteriorRadius_ge_outer W).trans hp.le) (abs_le.mpr heta)
  · intro n p hp heta
    exact realized_primitive_zero_all W Q M hd hbase houter n
      ((nominalExteriorRadius_ge_outer W).trans hp.le) (abs_le.mpr heta)
  · intro n hn p hp _
    exact (realized_positive_exterior W Q M hd houter hn
      ((nominalExteriorRadius_ge_outer W).trans hp.le)).1
  · intro n hn p hp _
    exact (realized_positive_exterior W Q M hd houter hn
      ((nominalExteriorRadius_ge_outer W).trans hp.le)).2.2

omit houter in
/-- On the exterior domain the leading angular coefficient is the heat coefficient. -/
theorem realized_angular_pure_heat {p : PhysicalPoint}
    (hp : p ∈ exteriorDomain F.data.h (nominalExteriorRadius W)) :
    leadingAngular F.data.h W.axis.normalization d p =
      heatCoefficient (nominalHeatNormalization W) F.data.h p := by
  have hx : nominalOuterX W ≤ X F.data.h p := (nominalExteriorRadius_ge_outer W).trans hp.2.le
  have hx0 : 0 ≤ X F.data.h p := (nominalOuterX_pos W).le.trans hx
  have he := physical_eta_mem F.data.h_pos F.data.h_lt_half hp.1
  have hc := (realized_zero_fields W Q M hd hbase (p := inner F.data.h p) hx0 (abs_le.mpr he)).1
  have hn := (nominalCoefficients_zero_fields W (p := inner F.data.h p) hx0 (abs_le.mpr he)).1
  have hf := (modified_fields_after W Q M hx (M.contains he)).1
  change Q.f (inner F.data.h p) = W.f (inner F.data.h p) at hf
  have hsame : leadingAngular F.data.h W.axis.normalization d p =
      leadingAngular F.data.h W.axis.normalization (nominalCoefficients W) p := by
    unfold leadingAngular pullback
    rw [hc, hn, hf]
  exact hsame.trans (nominal_angular_pure_heat W hp)

omit houter in
/-- On the exterior domain the realized pressure is the heat pressure. -/
private theorem realized_pressure_pure_heat (henergy : RestoredSquaredSwirl W Q (S := S))
    {p : PhysicalPoint} (hp : p ∈ exteriorDomain F.data.h (nominalExteriorRadius W)) :
    leadingPressure F.data.h d p = heatPressure (nominalHeatNormalization W) F.data.h p := by
  have modified_pressure_after (henergy : RestoredSquaredSwirl W Q (S := S))
      {X eta : ℝ} (hX : nominalOuterX W ≤ X) (heta : eta ∈ S) :
      Q.pressure (X, eta) = W.profiles.pressure (X, eta) := by
    apply pressure_equal_after Q W.profiles (nominalOuterX_pos W).le hX
      (fun r hr ↦ M.halfPlane r hr.1 eta heta)
      (fun r hr ↦ modified_original_domain W Q M r hr.1 eta heta)
      M.pressure0 (henergy eta heta)
    exact fun r hr ↦ (modified_fields_after W Q M hr.1 heta).1
  have hx : nominalOuterX W ≤ X F.data.h p := (nominalExteriorRadius_ge_outer W).trans hp.2.le
  have hx0 : 0 ≤ X F.data.h p := (nominalOuterX_pos W).le.trans hx
  have he := physical_eta_mem F.data.h_pos F.data.h_lt_half hp.1
  have hc := (realized_zero_fields W Q M hd hbase (p := inner F.data.h p) hx0 (abs_le.mpr he)).2.2
  have hn := (nominalCoefficients_zero_fields W (p := inner F.data.h p) hx0 (abs_le.mpr he)).2.2
  have hpq := modified_pressure_after henergy hx (M.contains he)
  change Q.pressure (inner F.data.h p) = W.Pi (inner F.data.h p) at hpq
  have hsame : leadingPressure F.data.h d p =
      leadingPressure F.data.h (nominalCoefficients W) p := by
    unfold leadingPressure pullback
    rw [hc, hn, hpq]
  exact hsame.trans (nominal_pressure_pure_heat W hp)

/-- On the Cartesian exterior the realized base velocity and pressure are the heat fields. -/
theorem realized_base_eq_heat (hds : SmoothCoefficients d)
    (henergy : RestoredSquaredSwirl W Q (S := S)) {a : ℕ → ℕ} (ha : StrictMono a) :
    EqOn (baseVelocity a F.data.h W.axis.normalization d)
      (heatVelocity (nominalHeatNormalization W) F.data.h)
      (cartesianExterior F.data.h (nominalExteriorRadius W)) ∧
    EqOn (basePressure a F.data.h W.axis.normalization d)
      (heatPressureField (nominalHeatNormalization W) F.data.h)
      (cartesianExterior F.data.h (nominalExteriorRadius W)) :=
  exterior_base_eq_heat ha F.data.h_pos F.data.h_lt_half (nominalExteriorRadius_pos W).le hds
    (realized_exterior_coefficients W Q M hd hbase houter)
    (fun _ hp ↦ realized_angular_pure_heat W Q M hd hbase hp)
    (fun _ hp ↦ realized_pressure_pure_heat W Q M hd hbase henergy hp)

/-- On the Cartesian exterior the realized base has zero Navier-Stokes residual. -/
theorem realized_base_residual_zero (hds : SmoothCoefficients d)
    (henergy : RestoredSquaredSwirl W Q (S := S)) {a : ℕ → ℕ} (ha : StrictMono a)
    {z : SpaceTime} (hz : z ∈ cartesianExterior F.data.h (nominalExteriorRadius W)) :
    navierStokesResidual (baseVelocity a F.data.h W.axis.normalization d)
      (basePressure a F.data.h W.axis.normalization d) z.1 z.2 = 0 :=
  exterior_base_residual_zero ha F.data.h_pos F.data.h_lt_half (nominalExteriorRadius_pos W).le hds
    (realized_exterior_coefficients W Q M hd hbase houter)
    (fun _ hp ↦ realized_angular_pure_heat W Q M hd hbase hp)
    (fun _ hp ↦ realized_pressure_pure_heat W Q M hd hbase henergy hp) hz

end SchemeRealization

section ModulatedBase

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
    {ld : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness ld)

/-- This finite anchor is derived from the solved modulation. -/
theorem squared_swirl_restored : RestoredSquaredSwirl W v.profiles (S := v.slowParameters) := by
  have squared_swirl_anchor_of_rows {D D' : ProfileHistories.RadialDomain}
      (P : ProfileHistories.Profiles D) (Q : ProfileHistories.Profiles D')
      (h0 : P.pressure0 = Q.pressure0) {p : ProfileHistories.Point}
      (hrows : ModulatedHistories.profileRows P p = ModulatedHistories.profileRows Q p) :
      ProfileHistories.primitive (fun w ↦ P.f w ^ 2) p =
        ProfileHistories.primitive (fun w ↦ Q.f w ^ 2) p := by
    have he := congrArg (fun row ↦ row (4 : Fin 5)) hrows
    change P.pressure0 p.2 + ProfileHistories.primitive (fun w ↦ P.f w ^ 2) p =
      Q.pressure0 p.2 + ProfileHistories.primitive (fun w ↦ Q.f w ^ 2) p at he
    rw [h0] at he
    exact add_left_cancel he
  intro eta heta
  apply squared_swirl_anchor_of_rows v.profiles W.profiles v.pressure0
  apply v.restored eta heta.1
  exact (ModulatedProfileAssembly.repairPatch_before_positive W).le.trans
    ((ReservedPatches.left_lt_right F W.controls.radius W.controls.radius_pos .positive).le.trans
      (nominalOuterX_gt_patch W).le)

end ModulatedBase

section JointTerminalExtension

/-- A strict upper test for the positive root of the coordinate
equation. It uses monotonicity only on the positive branch. -/
theorem coordinateQ_lt_of_forward_lt {a b : ℝ} {p : ℝ × ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hp : 0 < p.1)
    (hf : p.1 < SimilarityCoordinates.forwardScalar a p.2 b) :
    SimilarityCoordinates.coordinateQ a p < b := by
  obtain ⟨_, heq⟩ := SimilarityCoordinates.coordinateQ_spec ha ha1 hp
  by_contra h
  rcases lt_or_eq_of_le (le_of_not_gt h) with hlt | he
  · have hi := SimilarityCoordinates.forwardScalar_lt ha ha1 hb hlt (hp.trans hf)
    rw [heq] at hi
    exact (not_lt_of_gt hf) hi
  · rw [← he] at heq
    exact (ne_of_lt hf) heq.symm

/-- At every positive radius on the central plane, a full spacetime
neighborhood on the past side lies in the pure exterior. Spatial position
and time are allowed to approach together. -/
private theorem exists_terminal_exterior_neighborhood {h R : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2) {x : ℝ^3}
    (hx : x 2 = 0) (hs : 0 < AxisymmetricFields.radialEnergy x) :
    ∃ U : Set SpaceTime, IsOpen U ∧ (1, x) ∈ U ∧
      (∀ z ∈ U, 0 < AxisymmetricFields.radialEnergy z.2) ∧
      (∀ z ∈ U, z.1 < 1 → z ∈ cartesianExterior h R) := by
  -- The exterior of radius `max R 0` lies in the exterior of radius `R`.
  suffices key : ∀ R : ℝ, 0 ≤ R → ∃ U : Set SpaceTime, IsOpen U ∧ (1, x) ∈ U ∧
      (∀ z ∈ U, 0 < AxisymmetricFields.radialEnergy z.2) ∧
      (∀ z ∈ U, z.1 < 1 → z ∈ cartesianExterior h R) by
    obtain ⟨U, hU, hxU, hpos, hext⟩ := key (max R 0) (le_max_right R 0)
    exact ⟨U, hU, hxU, hpos, fun z hz ht ↦
      ⟨(hext z hz ht).1, (le_max_left R 0).trans_lt (hext z hz ht).2⟩⟩
  intro R hR
  let b : ℝ := AxisymmetricFields.radialEnergy x / (2 * (R + 1))
  have hb : 0 < b := div_pos hs (by positivity)
  let U : Set SpaceTime := {z | AxisymmetricFields.radialEnergy x / 2 <
      AxisymmetricFields.radialEnergy z.2 ∧
    1 - z.1 < SimilarityCoordinates.forwardScalar (2 * h) (z.2 2) b}
  have hfcont : Continuous (fun z : SpaceTime ↦
      SimilarityCoordinates.forwardScalar (2 * h) (z.2 2) b) :=
    continuous_const.sub
      ((((AxisymmetricFields.projection 2).continuous.comp continuous_snd).pow 2).mul
          continuous_const)
  have hU : IsOpen U :=
    (isOpen_lt continuous_const
      ((AxisymmetricFields.contDiff_radialEnergy (n := ∞)).continuous.comp continuous_snd)).inter
      (isOpen_lt (continuous_const.sub continuous_fst) hfcont)
  have hxU : (1, x) ∈ U := by
    constructor
    · linarith
    · simpa [SimilarityCoordinates.forwardScalar, hx] using hb
  refine ⟨U, hU, hxU, ?_, ?_⟩
  · intro z hz
    exact (half_pos hs).trans hz.1
  · intro z hz ht
    have hq : 0 < q h (AxisymmetricFields.profilePoint z.1 z.2) := q_pos hh hh1 ht
    have hqb : q h (AxisymmetricFields.profilePoint z.1 z.2) < b :=
      coordinateQ_lt_of_forward_lt (by linarith) (by linarith) hb (sub_pos.mpr ht) hz.2
    have hbeq : b * (2 * (R + 1)) = AxisymmetricFields.radialEnergy x :=
      div_mul_cancel₀ _ (by positivity)
    refine ⟨ht, ?_⟩
    change R < AxisymmetricFields.radialEnergy z.2 / q h (AxisymmetricFields.profilePoint z.1 z.2)
    apply (lt_div_iff₀ hq).mpr
    calc
      R * q h (AxisymmetricFields.profilePoint z.1 z.2) ≤ R * b :=
        mul_le_mul_of_nonneg_left hqb.le hR
      _ < AxisymmetricFields.radialEnergy x / 2 := by nlinarith
      _ < AxisymmetricFields.radialEnergy z.2 := hz.1

/-- The velocity equal to `u` before time `1` and to the heat velocity from time `1` on. -/
noncomputable def completedVelocity (C h : ℝ) (u : VelocityField) : VelocityField :=
  fun z ↦ if z.1 < 1 then u z else heatVelocity C h z

/-- The pressure equal to `p` before time `1` and to the heat pressure from time `1` on. -/
noncomputable def completedPressure (C h : ℝ) (p : PressureField) : PressureField :=
  fun z ↦ if z.1 < 1 then p z else heatPressureField C h z

/-- Before time `1` the completed velocity is `u`. -/
theorem completedVelocity_before (C h : ℝ) (u : VelocityField) {z : SpaceTime}
    (ht : z.1 < 1) : completedVelocity C h u z = u z := ite_eq_left ht

/-- Before time `1` the completed pressure is `p`. -/
theorem completedPressure_before (C h : ℝ) (p : PressureField) {z : SpaceTime}
    (ht : z.1 < 1) : completedPressure C h p z = p z := ite_eq_left ht

/-- Joint one-sided smooth extension of any fields with the proved heat
exterior. `realized_terminal_extension` instantiates the hypotheses from the coefficient and
integral construction, rather than imposed on the modulated output. -/
private theorem completed_fields_smooth_near_terminal {h R C : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2)
    {u : VelocityField} {p : PressureField}
    (hu : EqOn u (heatVelocity C h) (cartesianExterior h R))
    (hp : EqOn p (heatPressureField C h) (cartesianExterior h R))
    {x : ℝ^3} (hx : x 2 = 0) (hs : 0 < AxisymmetricFields.radialEnergy x) :
    ∃ U : Set SpaceTime, IsOpen U ∧ (1, x) ∈ U ∧
      EqOn (completedVelocity C h u) (heatVelocity C h) U ∧
      EqOn (completedPressure C h p) (heatPressureField C h) U ∧
      ContDiffOn ℝ ∞ (completedVelocity C h u) (U ∩ (Iic 1 ×ˢ (univ : Set ℝ^3))) ∧
      ContDiffOn ℝ ∞ (completedPressure C h p) (U ∩ (Iic 1 ×ˢ (univ : Set ℝ^3))) := by
  obtain ⟨U, hU, hUx, hrad, hExt⟩ := exists_terminal_exterior_neighborhood hh hh1 hx hs
  have heU : EqOn (completedVelocity C h u) (heatVelocity C h) U := by
    intro z hz
    by_cases ht : z.1 < 1
    · rw [completedVelocity_before C h u ht]
      exact hu (hExt z hz ht)
    · exact ite_eq_right ht
  have heP : EqOn (completedPressure C h p) (heatPressureField C h) U := by
    intro z hz
    by_cases ht : z.1 < 1
    · rw [completedPressure_before C h p ht]
      exact hp (hExt z hz ht)
    · exact ite_eq_right ht
  have hsub : U ∩ (Iic 1 ×ˢ (univ : Set ℝ^3)) ⊆ closedCartesianHeatDomain :=
    fun z hz ↦ ⟨hz.2.1, hrad z hz.1⟩
  exact ⟨U, hU, hUx, heU, heP,
    ((heatVelocity_contDiffOn_closed C hh).mono hsub).congr (fun _ hz ↦ heU hz.1),
    ((heatPressureField_contDiffOn_closed C hh).mono hsub).congr (fun _ hz ↦ heP hz.1)⟩

/-- Near each terminal point `(1, x)` off the axis, the completed realized fields are the heat
fields and are smooth up to time `1`. -/
theorem realized_terminal_extension {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    {D : ProfileHistories.RadialDomain} (Q : ProfileHistories.Profiles D)
    {S : Set ℝ} {lo hi : ℝ} (M : FiniteModification W Q S lo hi)
    {s : Scheme S F.data.h W.axis.normalization} {d : Coefficients}
    (hd : RealizesScheme s M.contains d)
    (hbase : s.base = (modifiedScheme W Q M).base) (houter : s.B = nominalOuterRadius W)
    (hds : SmoothCoefficients d) (henergy : RestoredSquaredSwirl W Q (S := S))
    {a : ℕ → ℕ} (ha : StrictMono a) {x : ℝ^3}
    (hx : x 2 = 0) (hs : 0 < AxisymmetricFields.radialEnergy x) :
    ∃ U : Set SpaceTime, IsOpen U ∧ (1, x) ∈ U ∧
      EqOn (completedVelocity (nominalHeatNormalization W) F.data.h
        (baseVelocity a F.data.h W.axis.normalization d))
        (heatVelocity (nominalHeatNormalization W) F.data.h) U ∧
      EqOn (completedPressure (nominalHeatNormalization W) F.data.h
        (basePressure a F.data.h W.axis.normalization d))
        (heatPressureField (nominalHeatNormalization W) F.data.h) U ∧
      ContDiffOn ℝ ∞ (completedVelocity (nominalHeatNormalization W) F.data.h
        (baseVelocity a F.data.h W.axis.normalization d)) (U ∩ (Iic 1 ×ˢ (univ : Set ℝ^3))) ∧
      ContDiffOn ℝ ∞ (completedPressure (nominalHeatNormalization W) F.data.h
        (basePressure a F.data.h W.axis.normalization d)) (U ∩ (Iic 1 ×ˢ (univ : Set ℝ^3))) := by
  have he := realized_base_eq_heat W Q M hd hbase houter hds henergy ha
  exact completed_fields_smooth_near_terminal F.data.h_pos F.data.h_lt_half he.1 he.2 hx hs

end JointTerminalExtension

end

end NavierStokes.ModulatedExterior
