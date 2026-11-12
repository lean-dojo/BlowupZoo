/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Local.Residual.PotentialRebundle
import NavierStokes.Local.Residual.Flatness
import NavierStokes.Local.Results.ScheduleWitness
import NavierStokes.Local.Bounds.ScaleApproach
import NavierStokes.Local.Bounds.JetBounds
import NavierStokes.Local.Heat.PaperDomain

-- OpenAI's sources state no copyright holder (see NOTICE), so the header above has no copyright
-- line in Mathlib's form.
set_option linter.style.header false

/-!
# Theorem 3.1: the local theorem

Theorem 3.1 describes the local field near the singular point `(x, t) = (0, 1)`. On
`Ω∗ = {τ > 0, q < q∗}` its velocity is `curl A + B e_θ` (3.3); the derivatives of `A`, `B e_θ`
and `p` stay bounded up to `τ = 0` where `q` lies between two positive constants, with compatible
limits; its residual is flat (3.4) and vanishes for `X ≥ X_ext`, where the fields are the heat
field (3.5); and its swirl grows like `τ^{-A}` along a ray (3.6). We prove it as
`NavierStokes.LocalPaper.local_theorem` by following the proof of Proposition 9.9 (§9.5) for the
run of `NavierStokes.Actual`, with all clauses for one choice of fields collected in
`NavierStokes.LocalPaper.Properties`. The proof of Theorem 1.1 does not use the theorem itself:
`NavierStokes.R3` builds its candidate from the same stages through
`NavierStokes.SelectedCandidateAssembly.selected_witness`.

## How it works

We choose the cutoff scales once, from the stage estimates of the selected run, so that the
residual of the sum vanishes at the singular point to every order and every power of `q`; the
choice comes before both quantifiers, so one sum serves all of (3.4). Part (i) is Step 2 of the
proof of Proposition 9.9: the potential series gives `A`, and the direct series, one axisymmetric
scalar times `e_θ`, gives `B e_θ`. The run keeps the swirl of the base in an axial potential, so
we move the axial part of the base potential into the direct field; the velocity does not change,
and `A` vanishes in the exterior, as (3.5) asks. Part (ii) is Step 3: away from the singular point
every field extends smoothly across `t = 1`, and compactness turns these extensions into bounds
that are uniform on each strip `c ≤ q ≤ c′`. Part (iii) is Step 4: while `X` stays bounded, `q`
controls the distance to the singular point, so the jet rates there give (3.4), and beyond the
active annulus and the exterior radius of the base every correction vanishes and the fields are
the heat swirl and its centrifugal pressure, with zero residual. Part (iv) is Step 5: on a ray at
half the inner edge of the annulus every correction vanishes, so once the first cutoff equals one
the swirl is that of the base, whose expansion gives (3.6).

## Main definitions

* `NavierStokes.LocalPaper.UniformJetsOnScaleStrips`: the bounds of part (ii), uniform on compact
  spatial sets and strips `c ≤ q ≤ c′` before `t = 1`.
* `NavierStokes.LocalPaper.AngularRayGrowth`: the growth (3.6) at a fixed radius
  `X_in ∈ (0, X_a)`.
* `NavierStokes.LocalPaper.Properties`: every clause of Theorem 3.1 for one choice of constants
  and fields. Its fields `decomposition`, `direct_angular`, `divergence_free` and the smoothness
  fields give (i), the extensions and jet bounds give (ii), `residual_flatness` and `exterior`
  give (3.4) and (3.5), and `angular_growth` gives (3.6).

## Main results

* `NavierStokes.LocalPaper.local_theorem`: Theorem 3.1.
* `NavierStokes.LocalPaper.properties_of_schedule`: every clause for the sum with any admissible
  schedule whose residual has jet rates of every order.
* `NavierStokes.LocalResidualFlatness.selected_schedule`: one schedule with the residual bounds of
  every order and every power of `q`.
* `NavierStokes.LocalAngularGrowth.selected_exponent_small`: the selected exponent satisfies
  `0 < h < 1/100`.
* `NavierStokes.LocalAngularGrowth.selected_candidate_one_with_angular_growth`: the whole-space
  candidate of Theorem 1.1 at viscosity one also has the growth (3.6).

## Layout

* `Angular` (part (iv), Step 5): the growth ray at half the inner edge of the active annulus, the
  growth (3.6) for the local and the localized velocity, and the direct field as one axisymmetric
  scalar times `e_θ`.
* `Bounds` (parts (ii) and (iii), Steps 3 and 4): jet bounds on scale strips by compactness, and
  bounds uniform in bounded `X` as `q → 0`, since `q` controls the distance to the singular point.
* `Heat` (part (iii), Step 4): the constants `q∗`, `X_a` and `X_ext`, the conditions under which a
  point lies in every exterior, and the axial part of the base potential there.
* `Residual` (part (iii), Steps 2 and 4): one schedule with the flat residual (3.4) of every
  order, and the move of the axial base potential into the direct field.
* `Results` (part (ii), Step 3): the one-sided extensions and the zero divergence of the sum for
  every admissible schedule.

## Implementation notes

We prove more than the theorem asks. The fields are smooth on all of `t < 1`, not only on `Ω∗`,
and each of `A`, `B e_θ` and `p` extends smoothly across `t = 1` near every point `(x, 1)` with
`x ≠ 0`, so the bounds of part (ii) hold on every strip `c ≤ q ≤ c′`, without `c′ < q∗`. We
record the one-sided limits as these smooth extensions, which makes them compatible with
differentiation.

The flat residual (3.4) is stated for the full `m`-th derivative and every real power of `q`,
with `X = r²/(2q)`, and (3.6) as an explicit bound `C τ^{2h}` for `0 < τ < δ` on the
`y`-component at the ray point `(√(2 X_in τ), 0, 0)`, which is `u_θ` there. The radius `X_in` is
half of `X_a`. Our `q∗` is the smaller of `q_big/2`, with `q_big` from Lemma 9.7, and
`1/(2(a₀ + 1))`, which keeps the first cutoff equal to one, so it depends on the schedule. The
exterior clause names the heat swirl `NavierStokes.BaseExterior.heatVelocity` and its pressure
`NavierStokes.BaseExterior.heatPressureField`, and states neither the form of `K` in (3.5) nor
its heat equation.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 3.4: Theorem 3.1 and equations (3.3) to (3.6); Section 9.5: Proposition 9.9
  and Steps 1 to 5 of its proof, through which we prove Theorem 3.1.
-/

noncomputable section

namespace NavierStokes.LocalPaper

open Set Filter ProblemStatement CorrectionInitialization
open scoped Topology ContDiff

/-- Uniform derivative bounds on compact spatial sets with scale bounded
above and separated from zero, up to the one-sided terminal boundary. -/
def UniformJetsOnScaleStrips {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : ℝ) (f : SpaceTime → V) : Prop :=
  ∀ K : Set ℝ^3, IsCompact K → ∀ c c' : ℝ, 0 < c → ∀ n : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ w : SpaceTime, w.1 < 1 → w.2 ∈ K →
      c ≤ PhysicalWaveSum.physicalQ h w → PhysicalWaveSum.physicalQ h w ≤ c' →
      ‖iteratedFDeriv ℝ n f w‖ ≤ C

/-- The paper's quantitative angular asymptotic at one fixed inner radius. -/
def AngularRayGrowth (h Xa : ℝ) (u : VelocityField) : Prop :=
  ∃ Xin : ℝ, 0 < Xin ∧ Xin < Xa ∧ ∃ e₀ C δ : ℝ,
    0 < e₀ ∧ 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ τ : ℝ, 0 < τ → τ < δ →
      |τ ^ CoordinateAlgebra.A h * u (1 - τ, BaseAngularGrowth.ray Xin τ) 1 - e₀| ≤
        C * τ ^ (2 * h)

/-- Every clause of the local theorem, with smoothness on all `t < 1` and compact
jet bounds on the nonsingular closed past. `AwayExtensions` records
smooth extensions, so the endpoint derivatives are compatible. -/
structure Properties (h qstar Xa Xext heatNormalization : ℝ)
    (A D u : VelocityField) (p : PressureField) : Prop where
  /-- The scaling exponent lies strictly between zero and one hundredth. -/
  exponent_small : 0 < h ∧ h < 1 / 100
  /-- The exterior matching scale is positive. -/
  scale_positive : 0 < qstar
  /-- The inner radial-energy edge is positive and below the exterior edge. -/
  edges_ordered : 0 < Xa ∧ Xa < Xext
  /-- The vector potential is smooth before the terminal time. -/
  potential_smooth : ContDiffOn ℝ ∞ A PhysicalWaveSum.preterminal
  /-- The direct velocity term is smooth before the terminal time. -/
  direct_smooth : ContDiffOn ℝ ∞ D PhysicalWaveSum.preterminal
  /-- The total velocity is smooth before the terminal time. -/
  velocity_smooth : ContDiffOn ℝ ∞ u PhysicalWaveSum.preterminal
  /-- The pressure is smooth before the terminal time. -/
  pressure_smooth : ContDiffOn ℝ ∞ p PhysicalWaveSum.preterminal
  /-- The direct term is an angular diagonal field before the terminal time. -/
  direct_angular : ∃ b : DirectAngularDiagonal.Coefficient,
    EqOn D (DirectAngularDiagonal.angularField b) PhysicalWaveSum.preterminal
  /-- The velocity is the spatial curl of the potential plus the direct term. -/
  decomposition : ∀ w : SpaceTime, w.1 < 1 →
    u w = SpatialCurl.spatialCurl A w + D w
  /-- The total velocity is divergence-free before the terminal time. -/
  divergence_free : ∀ w : SpaceTime, w.1 < 1 → spatialDivergence u w.1 w.2 = 0
  /-- The potential extends smoothly away from the singular point. -/
  potential_extensions : JointResidualLimits.AwayExtensions A
  /-- The direct term extends smoothly away from the singular point. -/
  direct_extensions : JointResidualLimits.AwayExtensions D
  /-- The pressure extends smoothly away from the singular point. -/
  pressure_extensions : JointResidualLimits.AwayExtensions p
  /-- The potential has uniform jet bounds on the scale strips. -/
  potential_jets_bounded : UniformJetsOnScaleStrips h A
  /-- The direct term has uniform jet bounds on the scale strips. -/
  direct_jets_bounded : UniformJetsOnScaleStrips h D
  /-- The pressure has uniform jet bounds on the scale strips. -/
  pressure_jets_bounded : UniformJetsOnScaleStrips h p
  /-- Every residual jet decays to arbitrary order on bounded scale regions. -/
  residual_flatness : ∀ m : ℕ, ∀ r : ℝ, 0 ≤ r → ∀ X : ℝ, 0 ≤ X →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ w : SpaceTime,
      w.1 < 1 → PhysicalWaveSum.physicalQ h w < δ →
      AxisymmetricFields.radialEnergy w.2 / PhysicalWaveSum.physicalQ h w ≤ X →
      ‖iteratedFDeriv ℝ m (fun z ↦ navierStokesResidual u p z.1 z.2) w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^ r
  /-- At small scales beyond the exterior edge, the fields equal the heat solution. -/
  exterior : ∀ w : SpaceTime, w.1 < 1 → PhysicalWaveSum.physicalQ h w < qstar →
    Xext ≤ AxisymmetricFields.radialEnergy w.2 / PhysicalWaveSum.physicalQ h w →
      A w = 0 ∧ D w = BaseExterior.heatVelocity heatNormalization h w ∧
      p w = BaseExterior.heatPressureField heatNormalization h w ∧
      navierStokesResidual u p w.1 w.2 = 0
  /-- The angular velocity grows along the prescribed approaching ray. -/
  angular_growth : AngularRayGrowth h Xa u

/-- A field smooth before time `1` with one-sided extensions away from the singular point has
uniform jet bounds on every scale strip. -/
private theorem uniformJetsOnScaleStrips_of_extensions {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : SpaceTime → V} {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hf : ContDiffOn ℝ ∞ f PhysicalWaveSum.preterminal)
    (he : JointResidualLimits.AwayExtensions f) : UniformJetsOnScaleStrips h f :=
  fun _ hK _ _ hc n ↦ LocalJetBounds.uniform_jets_on_scale_strip
      (hf.mono (fun _ hw ↦ hw.1)) he hh hh1 hK hc n

/-- Where `q < q∗` and `X ≥ Xext`, the Navier–Stokes residual of the selected fields vanishes. -/
private theorem selected_exterior_residual_zero {a : ℕ → ℕ}
    (ha : Tendsto (fun j ↦ (a j : ℝ)) atTop atTop) {w : SpaceTime}
    (hw : w ∈ SelectedExteriorPrefix.exteriorDomain LocalPaperDomain.residualBand)
    (he : w ∈ BaseExterior.cartesianExterior SelectedPrimary.h
      (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal))
    (hc : |(a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h w| < 1 / 2) :
    navierStokesResidual (LocalAngularGrowth.selectedRawVelocity a)
      (LocalPotentialRebundle.pressure a) w.1 w.2 = 0 := by
  have hnear := LocalPaperDomain.exterior_conditions_eventually hw he hc
  have hu : LocalAngularGrowth.selectedRawVelocity a =ᶠ[𝓝 w]
      AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper SelectedCandidateConstruction.selectedBudget := by
    filter_upwards [hnear] with z hz
    exact LocalAngularGrowth.rawVelocity_eq_base
      (SelectedCandidateAssembly.exteriorStages SelectedCandidateConstruction.selectedBudget
        SelectedCandidateConstruction.selectedThreshold
            SelectedCandidateConstruction.selectedThreshold_geometry)
      ha hz.1 hz.2.2
  have hp : LocalPotentialRebundle.pressure a =ᶠ[𝓝 w]
      AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper SelectedCandidateConstruction.selectedBudget := by
    filter_upwards [hnear] with z hz
    exact LocalPotentialRebundle.pressure_eq_base hz.1 hz.2.2
  rw [ResidualRegularity.residual_congr hu hp]
  exact AnnularSlowBase.exterior_residual_zero SelectedPrimary.certificate
      SelectedPrimary.modulation
    SelectedPrimary.upper SelectedCandidateConstruction.selectedBudget he

/-- Theorem 3.1 for the fields summed with any admissible schedule `a` whose residual has jet
rates of every order and every power of `q`. -/
theorem properties_of_schedule {a : ℕ → ℕ} (hs : LocalScheduleWitness.Selected a)
    (hr : LocalResidualFlatness.AllResidualJetRates SelectedPrimary.h
      SelectedCandidateAssembly.selectedPotentialStages
          SelectedCandidateAssembly.selectedDirectStages
      SelectedCandidateAssembly.selectedPressureStages a) :
    Properties SelectedPrimary.h (LocalPaperDomain.qstar a) LocalPaperDomain.innerEdge
      LocalPaperDomain.outerEdge (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
      (LocalPotentialRebundle.potential a) (LocalPotentialRebundle.direct a)
      (LocalAngularGrowth.selectedRawVelocity a) (LocalPotentialRebundle.pressure a) := by
  have hat := hs.2.2.2.2.1
  have hsm := hs.2.2.2.2.2.2.1
  obtain ⟨eA, eD, eP⟩ := LocalScheduleWitness.selected_awayExtensions hs
  obtain ⟨eA', eD'⟩ := LocalPotentialRebundle.awayExtensions eA eD
  have hAs := LocalPotentialRebundle.potential_smooth hsm
  have hDs := LocalPotentialRebundle.direct_smooth hsm
  refine {
    exponent_small := LocalAngularGrowth.selected_exponent_small
    scale_positive := LocalPaperDomain.qstar_pos a
    edges_ordered := ⟨LocalPaperDomain.innerEdge_pos, LocalPaperDomain.innerEdge_lt_outerEdge⟩
    potential_smooth := hAs
    direct_smooth := hDs
    velocity_smooth := MixedDiagonalResidual.velocity_smooth_of_sums
      PhysicalWaveSum.preterminal_open (hsm MixedDiagonalSchedule.Component.potential)
      (hsm MixedDiagonalSchedule.Component.direct)
    pressure_smooth := hsm MixedDiagonalSchedule.Component.pressure
    direct_angular := ?_
    decomposition := fun w hw ↦ (LocalPotentialRebundle.velocity_eq_original hsm hw).symm
    divergence_free := fun w hw ↦ LocalScheduleWitness.mixed_divergence hs hw
    potential_extensions := eA'
    direct_extensions := eD'
    pressure_extensions := eP
    potential_jets_bounded := uniformJetsOnScaleStrips_of_extensions
      SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half hAs eA'
    direct_jets_bounded := uniformJetsOnScaleStrips_of_extensions
      SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half hDs eD'
    pressure_jets_bounded := uniformJetsOnScaleStrips_of_extensions
      SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half
      (hsm MixedDiagonalSchedule.Component.pressure) eP
    residual_flatness := ?_
    exterior := ?_
    angular_growth := ?_
  }
  · exact ⟨LocalPotentialRebundle.angularScalar a,
      fun w hw ↦ LocalPotentialRebundle.direct_eq_angularField hat hw⟩
  · intro m r hr0 X hX
    exact LocalScaleApproach.jetRate_uniform_small_scale SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half (hr m r hr0) X hX
  · intro w ht hq hX
    obtain ⟨hw, he, hc⟩ := LocalPaperDomain.exterior_conditions ht hq hX
    obtain ⟨hA, hD, hP⟩ := LocalPotentialRebundle.exterior hw he hc
    exact ⟨hA, hD, hP, selected_exterior_residual_zero hat hw he hc⟩
  · exact ⟨LocalAngularGrowth.innerRadius, LocalAngularGrowth.innerRadius_pos,
      LocalAngularGrowth.innerRadius_lt_left,
          LocalAngularGrowth.selectedRawVelocity_angularGrowth hat⟩

/-- Theorem 3.1: some constants and fields have every property in `Properties`, with no
finite-stage or schedule hypotheses. -/
theorem local_theorem :
    ∃ h qstar Xa Xext heatNormalization : ℝ,
      ∃ A D u : VelocityField, ∃ p : PressureField,
        Properties h qstar Xa Xext heatNormalization A D u p := by
  obtain ⟨a, hs, _, hr⟩ := LocalResidualFlatness.selected_schedule
  exact ⟨_, _, _, _, _, _, _, _, _, properties_of_schedule hs hr⟩

end NavierStokes.LocalPaper
