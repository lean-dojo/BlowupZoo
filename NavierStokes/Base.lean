/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles
import NavierStokes.Base.Construction.Exterior
import NavierStokes.Base.Construction.AlignedSpectralCone

/-!
# Proposition 5.5: the base field

Proposition 5.5 (§5.5 of the paper) corrects the leading flow of Theorem 4.6 to every order. It
gives smooth axisymmetric fields `(u_B, p_B)` and a tangential stress `T_phys` supported in
`X_a ≤ X ≤ X_b`, with `div u_B = 0` and
`R(u_B, p_B) = -(∂_r + 2/r) T_phys,θ e_θ - (∂_r + 1/r) T_phys,z e_z + E_B` (5.41), where every
derivative of the error `E_B` is `O(q^M)` for every `M` on each profile rectangle
`0 ≤ X ≤ X_max`. The stress force is what the waves of §7 must produce: Propositions 7.5 and 7.6
choose the wave amplitudes from the comparison (5.43) of `T̂ = q^{A+1/2} T_phys` with the leading
stress `T₀`. In Lean the base is `NavierStokes.AnnularSlowBase.velocity` and
`NavierStokes.AnnularSlowBase.pressure`, built from the cone certificate and the modulation of
Theorem 4.6.

## How it works

We expand the field in powers `q^{2nh}` of the similarity scale, (5.1), with the profile of
Theorem 4.6 as order zero. Near the axis each higher order solves a linear system whose sources
come from the lower orders, and it has a unique solution with zero axis values that is analytic
in `η` (Lemma 5.1). We extend each order to all radii so that five radial moments vanish; then
the tangential residual of that order has zero total radial integral, and it is the radial
divergence of a stress supported inside the annulus (Lemma 5.2). By induction every finite
truncation is divergence free, and its residual beyond the stress force gains a factor `q^{2h}`
with each order, while each derivative costs a power of `q` that does not grow with the order
(Proposition 5.3). The series need not converge, so we multiply the `n`-th order by a cutoff
`χ(c_n q)` with `c_n → ∞` fast enough, and we cut off the streamfunctions before taking the curl,
so the divergence stays zero (Lemma 5.4). The cutoffs keep every finite truncation bound, and the
error is therefore smaller than every power of `q`.

## Main definitions

* `NavierStokes.AnnularSlowBase.velocity`, `NavierStokes.AnnularSlowBase.pressure`: the base
  fields `(u_B, p_B)`, the cutoff sum (5.34).
* `NavierStokes.AnnularSlowBase.stressForce`, `NavierStokes.AnnularSlowBase.error`: the stress
  force and the error `E_B` of (5.41).
* `NavierStokes.AnnularSlowBase.normalizedStress`: the normalized stress `T̂ = q^{A+1/2} T_phys`.
* `NavierStokes.AnnularSlowBase.coefficients`, `NavierStokes.AnnularSlowBase.scales`: the
  coefficient family of the modulated profile and the cutoff scales `a_j` of (5.34).
* `NavierStokes.AnnularSlowBase.annulus`, `NavierStokes.AnnularSlowBase.weight`,
  `NavierStokes.AnnularSlowBase.edgeDistance`: the annulus `X_a < X < X_b`, `-1 ≤ η ≤ 1`, and the
  weights `ζ` and `δ` of Theorem 4.6(iv), with exponent `NavierStokes.AnnularSlowBase.edgeExponent`.
* `NavierStokes.AnnularSlowBase.boxRadius`: the radius `X_max` of the profile rectangle.
* `NavierStokes.AnnularSlowBase.fixedProfile`: the profile of Theorem 4.6 fixed by choice.

## Main results

* `NavierStokes.AnnularSlowBase.divergence_zero`: `div u_B = 0` before time `1`.
* `NavierStokes.AnnularSlowBase.residual_identity`: the identity (5.41). The error is defined as
  the difference, so its content is the bound `NavierStokes.AnnularSlowBase.error_jetRate`:
  every derivative of `E_B` is `O(q^n)` for every `n` on the profile rectangle, axis included.
* `NavierStokes.AnnularSlowBase.weighted_jets`: the comparison (5.43) in its `O(q^h)` form.
* `NavierStokes.AnnularSlowBase.physical_stress_eq_normalized`: `T_phys = q^{-A-1/2} T̂`;
  `NavierStokes.AnnularSlowBase.normalizedStress_zero_left`,
  `NavierStokes.AnnularSlowBase.normalizedStress_zero_outside`,
  `NavierStokes.AnnularSlowBase.physicalStress_zero_right`,
  `NavierStokes.AnnularSlowBase.stressForce_zero_right`,
  `NavierStokes.AnnularSlowBase.stressForce_exterior_germ` and
  `NavierStokes.AnnularSlowBase.stressForce_core_germ`: the stress and its force vanish outside
  `X_a ≤ X ≤ X_b`.
* `NavierStokes.AnnularSlowBase.exterior_fields_eq_heat`,
  `NavierStokes.AnnularSlowBase.exterior_residual_zero`: past the exterior radius
  `NavierStokes.BaseExterior.nominalExteriorRadius` the base is the heat swirl (4.29) of the
  leading profile and solves the Navier–Stokes equations.
* `NavierStokes.AnnularSlowBase.origin`, `NavierStokes.AnnularSlowBase.axis_tendsto`: the
  velocity at the origin and its blowup.

The proof, in the paper's order:

* §5.1, Lemma 5.1: `NavierStokes.PositiveAxisExistence.positiveSolution_profiles_system` solves
  (5.3)–(5.5) on the axis interval with the matrices of (5.7), and
  `NavierStokes.SlowRecursion.LocalHierarchy.profiles_smooth` shows that every order of the local
  hierarchy is smooth up to the axis.
* §5.2, Lemma 5.2: `NavierStokes.PositiveOrderMoments.exists_parameterized_exact_repair` makes the
  five moments (5.10)–(5.11) of one order vanish (Step 2 of the proof);
  `NavierStokes.SlowStressSupport.angular_integral_zero` and
  `NavierStokes.SlowStressSupport.axial_integral_zero` are the vanishing total integrals that
  follow (5.21); and
  `NavierStokes.SlowResidualMatching.navierStokesResidual_eq_stress_add_truncation` writes a
  finite residual as the stress force plus explicit tails.
* §5.3, Proposition 5.3: `NavierStokes.GlobalSlowProfiles.profiles_moments` gives the five moments
  at every positive order of one sequence, `NavierStokes.GlobalStressSupport.raw_stresses_exterior`
  confines the stresses of order `n ≥ 2`, `NavierStokes.ZerothStressIdentity.raw_stresses_eq`
  identifies the order-zero stress with `T₀` of (4.11), as in Proposition 4.2, and
  `NavierStokes.ConstructedSlowBase.repaired_finiteIdentities` gives the finite residual
  identities.
* §5.4, Lemma 5.4: `NavierStokes.SlowBorelBase.exists_admissibleScales` chooses the doubling
  scales of (5.34) and (5.37), `NavierStokes.BasePrefixIdentity.prefixStressForce_eq` computes the
  stress force of the finite potentials (5.27),
  `NavierStokes.SlowBorelBase.baseVelocity_divergence_zero` is `div u = 0`, and
  `NavierStokes.BaseResidual.baseResidual_jetRate_axis` is the flat residual (5.36).
* §5.5, Proposition 5.5: `NavierStokes.ConstructedSlowBase.repaired_jetRate` is the error bound;
  `NavierStokes.SlowBorelBase.normalized_tangential_bounds` and
  `NavierStokes.SlowBorelBase.normalized_correction_bound` are (5.42), with the radial component
  in `NavierStokes.BaseRadialJets`; `NavierStokes.BaseResidual.normalizedTensor_weighted_bound`
  and `NavierStokes.EntranceAlignedBase.scales_weighted` are (5.43);
  `NavierStokes.SlowBaseEndpoint.final_fields_awayExtensions` is the extension to `η = ±1`,
  that is, across `t = 1` away from the origin; and
  `NavierStokes.ModulatedExterior.realized_base_eq_heat` and
  `NavierStokes.ModulatedExterior.realized_base_residual_zero` keep the exterior (4.29).

Sections 6–9 use the base as follows. Section 7.1 reads the chart velocity from (5.42), and
`NavierStokes.AlignedProfileSpectralCone.exists_reference_direction` gives the stress direction
for its cone condition (7.1). `NavierStokes.BaseStressClasses.correction_weighted_jets` starts
from `weighted_jets` to place the stress in the mean classes of Definition 6.4, and
Propositions 7.5 and 7.6 choose the wave amplitudes and their corrections from these classes.
Lemma 8.7 needs the base on the reserved interval `I_mean`, (5.44) through (8.24), which is
`NavierStokes.BaseRankPatch.normalized_mean_fields`. The iteration of §9 starts from
`residual_identity` and carries `error_jetRate` into its error bounds; `exterior_residual_zero`
gives the exact exterior, and `axis_tendsto` gives the blowup
(`NavierStokes.GermCandidateAssembly.origin_blowup`).

The theorems about `(u_B, p_B)` take the certificate `H` and the modulation `v` of Theorem 4.6,
a radius `upper` for the profile rectangle and a lower bound `B` for the first cutoff scale. The
lemmas `NavierStokes.AnnularSlowBase.leading_stress_eq`,
`NavierStokes.AnnularSlowBase.leading_stress_jets`,
`NavierStokes.AnnularSlowBase.leading_lowerBound`,
`NavierStokes.AnnularSlowBase.leading_radial_jets` and
`NavierStokes.AnnularSlowBase.leading_coefficient_jets` transfer the bounds (4.27) of
Theorem 4.6(iv) from the leading stress to the order-zero coefficient stress.

## Layout

* `Base/Axis/`: the positive-order solutions on the axis interval of Lemma 5.1, the explicit
  matrices of (5.7), and the regular finite tails at the axis.
* `Base/Slow/`: the local recursion of Lemma 5.1 and its natural base (`Profiles/`); the
  order-zero equations (4.13) of the natural core, the stress support of Lemma 5.2, the order-one
  stress at the outer edge (5.22) and the finite residual as stress force plus tails
  (`Residual/`); the cutoff sum (5.34)–(5.37) of Lemma 5.4, the tangential estimates (5.42) and
  the extension across `t = 1` away from the origin (`Base/`).
* `Base/Moments/`: the five-row moment repair (5.10)–(5.11) at one positive order.
* `Base/Construction/`: the induction of Proposition 5.3 with its moments and stress support, the
  order-zero stress of Proposition 4.2, the curl of the finite potentials (5.27), the assembled,
  modified, constructed and entrance-aligned bases of §5.5, the exterior (4.29), and the spectral
  cone of the base used in §7.1.
* `Base/Bounds/`: the weighted inputs and the full residual of the summed base ((5.35)–(5.36),
  (5.41)), the axis values and rates, the jets on every dyadic band and in the band charts of
  §6.1, the normalized radial component, and the swirl growth along rays of fixed `X`.
* `Base/Geometry/`: the pure-heat exterior (4.29), the first stress coefficient on the terminal
  collar, and the pulse geometry of §7.1 that the base estimates imply.

## Implementation notes

* The blowup observable differs from the paper's. The paper follows the swirl along the ray
  `x_τ = (√(2X_in τ), 0, 0)`, where `u_θ = τ^{-A}(e₀ + O(τ^{2h}))` by (3.6) and (10.21). We use
  the axial velocity at the origin, `u_B(t, 0) = (1 - t)^{-(1/2+h)} j e_z` exactly for every
  `t < 1` (`NavierStokes.AnnularSlowBase.origin`). It holds because the leading axial profile is
  `U(0, η) = 4η + j` on the axis, with `j > 0`
  (`NavierStokes.EntranceAlignedBase.modulated_leading_axis`), and every positive order vanishes
  on the axis, as in Lemma 5.1 (`NavierStokes.EntranceAlignedBase.modulated_positive_axis`).
  Every later stage vanishes near the axis, so at the origin the final velocity is the base
  velocity for `t` close to `1` (`NavierStokes.GermCandidateAssembly.origin_eventually_base`).
  The paper's route is formalized too
  (`NavierStokes.BaseAngularGrowth.normalized_velocity_ray_bound`,
  `NavierStokes.LocalAngularGrowth.selected_candidate_one_with_angular_growth`), but the main
  theorems do not use it.
* Proposition 5.5 states the error bound for every `X_max` with one base. We choose the cutoff
  scales after fixing `X_max = max(upper, X_b)` (`NavierStokes.AnnularSlowBase.boxRadius`) and
  the bound `B`, and the error bound holds on that rectangle.
* We measure the compositions `D^I` of `q∂_q, ∂_X, ∂_η` in (5.42) and (5.43) by the blown-up jets
  `NavierStokes.SlowBorelBase.blownJet`, the derivatives of `(s, X, η) ↦ f(qs, X, η)` at `s = 1`.
* `T₀` in `NavierStokes.AnnularSlowBase.weighted_jets` is the order-zero stress of the
  coefficient family; it has the jets of the leading stress on the closed band
  (`NavierStokes.AnnularSlowBase.leading_stress_jets`).
* The exponent `NavierStokes.AnnularSlowBase.edgeExponent` is `t₁²`, the square of the activation
  width of Proposition 4.10, so `NavierStokes.AnnularSlowBase.weight` is the weight `ζ` of (C.18).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Sections 5.1 to 5.5: Lemmas 5.1, 5.2 and 5.4 and Propositions 5.3 and 5.5, with the realized base
  field of Proposition 5.5 (the residual identity (5.41), the stress supported in `X_a ≤ X ≤ X_b`
  and the exact heat exterior (4.29)) and the cutoff sum (5.34) of Lemma 5.4; equations (3.6)
  and (10.21), for the paper's blowup observable.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology BigOperators EuclideanSpace

namespace NavierStokes.AnnularSlowBase

open SlowBorelBase GlobalSlowProfiles AssembledSlowBase
open LeadingStressWeights (leftEdge rightEdge)

section Geometry

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

/-- The weight exponent, the square of the activation time. -/
noncomputable def edgeExponent : ℝ := W.controls.activationTime ^ 2

/-- The weight exponent is positive. -/
theorem edgeExponent_pos : 0 < edgeExponent W := sq_pos_of_pos W.controls.activationTime_pos

/-- The active annulus between the entrance and terminal radii, over the band `η ∈ [-1, 1]`. -/
noncomputable def annulus : Set Inner :=
  Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) ×ˢ Icc (-1 : ℝ) 1

/-- The edge weight of the active annulus. -/
noncomputable def weight : Inner → ℝ :=
  BaseResidual.activeZeta (edgeExponent W) (leftEdge W) (rightEdge W)

/-- The logarithmic distance to the edges of the active annulus. -/
noncomputable def edgeDistance : Inner → ℝ := BaseResidual.activeDelta (leftEdge W) (rightEdge W)

/-- The radius of the compact profile box, at least the terminal radius. -/
noncomputable def boxRadius (upper : ℝ) : ℝ := max upper (NominalConeAssembly.activeRight W)

/-- The logarithmic terminal radius agrees with the constructed base. -/
private theorem logRight_eq : rightEdge W = ConstructedSlowBase.activeRight W := by
  have he := congrArg Real.log (EntranceAlignedBase.exp_right_eq_cone W)
  simp only [Real.log_exp] at he
  exact he.symm

/-- The box radius agrees with the constructed base's scale bound. -/
theorem boxRadius_eq (upper : ℝ) : boxRadius W upper = ConstructedSlowBase.scaleUpper W upper := by
  unfold boxRadius ConstructedSlowBase.scaleUpper ConstructedSlowBase.activeUpper
  rw [EntranceAlignedBase.exp_right_eq_cone]

/-- The active annulus is the active window of the residual layer. -/
theorem annulus_eq : annulus W = BaseResidual.activeWindow (leftEdge W) (rightEdge W) := by
  simp only [annulus, BaseResidual.activeWindow, leftEdge, rightEdge,
    Real.exp_log (NominalConeAssembly.activeLeft_pos W),
        Real.exp_log (LeadingStressWeights.activeRight_pos W)]

end Geometry

/-- Equality on a dense open part determines every ambient derivative when
both functions are smooth at the points of the larger set. -/
private theorem iteratedFDeriv_eq_on_dense {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : E → V} {s t : Set E} (hs : IsOpen s) (hst : s ⊆ t)
    (hts : t ⊆ closure s)
    (hf : ∀ p ∈ t, ContDiffAt ℝ ∞ f p)
    (hg : ∀ p ∈ t, ContDiffAt ℝ ∞ g p)
    (he : EqOn f g s) (m : ℕ) : EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) t := by
  have hj : EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) s := by
    intro p hp
    have hfg : f =ᶠ[𝓝 p] g := by
      filter_upwards [hs.mem_nhds hp] with q hq
      exact he hq
    exact (Filter.EventuallyEq.iteratedFDeriv ℝ hfg m).self_of_nhds
  apply hj.of_subset_closure _ _ hst hts
  · intro p hp
    have hd : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ m f) p :=
      (hf p hp).iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
    exact hd.continuousAt.continuousWithinAt
  · intro p hp
    have hd : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ m g) p :=
      (hg p hp).iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
    exact hd.continuousAt.continuousWithinAt

section Fields

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- The modulated coefficient family of the aligned entrance base. -/
noncomputable def coefficients : Coefficients := EntranceAlignedBase.modulatedCoefficients H v

/-- The slow profile sequence of the modulated scheme. -/
noncomputable def profileSequence : SlowExpansionResidual.SlowProfiles :=
  asSlowProfiles (EntranceAlignedBase.modulatedScheme H v)

/-- The modulated coefficients are smooth. -/
theorem coefficients_smooth : SmoothCoefficients (coefficients H v) :=
  EntranceAlignedBase.modulated_smooth H v

/-- The modulated coefficients satisfy the finite residual identities. -/
private theorem finiteIdentities :
    BaseResidual.FiniteIdentities F.data.h W.axis.normalization (coefficients H v)
        (profileSequence H v) :=
  EntranceAlignedBase.modulated_finiteIdentities H v

/-- The stress vanishes on the core inside the entrance radius. -/
private theorem stressZeroCore :
    BaseResidual.StressZeroCore (coefficients H v) (NominalConeAssembly.activeLeft W) :=
  EntranceAlignedBase.modulated_stressZeroCore H v

/-- The stress of the same finite modulated profile. -/
noncomputable def leadingStress : Inner → Inner := LeadingStressWeights.stress v.profiles F.data.h

/-- The leading stress is smooth off the axis in the band. -/
theorem leadingStress_smoothAt {p : Inner} (hX : 0 < p.1) (heta : p.2 ∈ Icc (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (leadingStress v) p :=
  LeadingStressWeights.stress_contDiffAt v.profiles F.data.h
    (ld.domain_nonnegative hX.le (ld.parameters_contains heta)) hX (v.positive_f hX heta).ne'
    (NaturalAxisData.L_pos W.axis.small heta).ne'

/-- In the band, the zeroth coefficient stress pair is the leading stress. -/
theorem leading_stress_eq {p : Inner} (hX : 0 ≤ p.1) (heta : |p.2| ≤ 1) :
    BaseResidual.stressPair (coefficients H v) 0 p = leadingStress v p :=
  EntranceAlignedBase.modulated_leading_pair_eq H v hX heta

/-- Off the axis and on the closed band `η ∈ [-1, 1]`, endpoints included, the zeroth
coefficient stress pair and the leading stress have the same iterated derivatives. -/
private theorem leading_stress_jets (m : ℕ) {p : Inner} (hX : 0 < p.1)
    (heta : p.2 ∈ Icc (-1 : ℝ) 1) :
    iteratedFDeriv ℝ m (BaseResidual.stressPair (coefficients H v) 0) p =
      iteratedFDeriv ℝ m (leadingStress v) p := by
  apply iteratedFDeriv_eq_on_dense (s := Ioi 0 ×ˢ Ioo (-1 : ℝ) 1)
    (t := Ioi 0 ×ˢ Icc (-1 : ℝ) 1) (isOpen_Ioi.prod isOpen_Ioo)
    (fun _ hp ↦ ⟨hp.1, hp.2.1.le, hp.2.2.le⟩) _
    (fun _ _ ↦ (BaseResidual.stressPair_smooth (coefficients_smooth H v) 0).contDiffAt)
    (fun _ hp ↦ leadingStress_smoothAt v hp.1 hp.2)
    (fun _ hp ↦ leading_stress_eq H v hp.1.le (abs_le.mpr ⟨hp.2.1.le, hp.2.2.le⟩)) m ⟨hX, heta⟩
  intro q hq
  simpa only [closure_prod_eq, closure_Ioi, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), mem_prod,
      mem_Ici] using (show q.1 ≥ 0 ∧ q.2 ∈ Icc (-1 : ℝ) 1 from ⟨hq.1.le, hq.2⟩)

/-- On the full true cone, the logarithmic leading stress satisfies the edge-weighted bounds. -/
private theorem leading_weighted (hcone : LeadingStressWeights.FullTrueCone v) :
    ActiveAnnulusWeight.WeightedBounds (Icc (-1 : ℝ) 1)
      (edgeExponent W) (leftEdge W) (rightEdge W)
      (LeadingStressWeights.logStress v.profiles F.data.h) :=
  LeadingStressWeights.weighted_bounds v hcone

/-- On the full true cone, the leading stress is bounded below by a multiple of the edge weight. -/
theorem leading_lowerBound (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ m : ℝ, 0 < m ∧ ∀ p ∈ annulus W, m * weight W p ≤ ‖leadingStress v p‖ := by
  obtain ⟨m, hm, hb⟩ := (leading_weighted v hcone).1
  refine ⟨m, hm, fun p hp ↦ ?_⟩
  have hx : 0 < p.1 := (NominalConeAssembly.activeLeft_pos W).trans hp.1.1
  have hy : Real.log p.1 ∈ Ioo (leftEdge W) (rightEdge W) :=
    ⟨Real.log_lt_log (NominalConeAssembly.activeLeft_pos W) hp.1.1, Real.log_lt_log hx hp.1.2⟩
  have he := hb p.2 hp.2 (Real.log p.1) hy
  simp only [weight, BaseResidual.activeZeta, ActiveAnnulusWeight.radialWeight, ite_eq_left hx,
    LeadingStressWeights.logStress, LeadingStressWeights.logPoint, Function.comp_apply,
    Real.exp_log hx, Prod.mk.eta] at he ⊢
  exact he

/-- On the full true cone, every jet of the leading stress is bounded by the weight
times a power of the inverse edge distance. -/
theorem leading_radial_jets (hcone : LeadingStressWeights.FullTrueCone v) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ w ∈ annulus W,
      ‖iteratedFDeriv ℝ m (leadingStress v) w‖ ≤
        D * weight W w * (edgeDistance W w)⁻¹ ^ N := by
  obtain ⟨D, hD, N, hb⟩ := (leading_weighted v hcone).2.2 m
  refine ⟨D, hD, N, fun w hw ↦ ?_⟩
  have hX := (NominalConeAssembly.activeLeft_pos W).trans hw.1.1
  have he : leadingStress v =ᶠ[𝓝 w]
      (ActiveAnnulusWeight.radialPullback (LeadingStressWeights.logStress v.profiles F.data.h) ∘
        BaseResidual.swapInner) := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hX)] with y hy
    simp only [Function.comp_apply]
    change LeadingStressWeights.stress v.profiles F.data.h y =
      LeadingStressWeights.stress v.profiles F.data.h (Real.exp (Real.log y.1), y.2)
    rw [Real.exp_log hy]
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he m).self_of_nhds,
    BaseResidual.swapInner.norm_iteratedFDeriv_comp_right]
  have hbound := hb w.2 hw.2 w.1
    (show w.1 ∈ Ioo (Real.exp (leftEdge W)) (Real.exp (rightEdge W)) from by
      simpa only [leftEdge, rightEdge, Real.exp_log (NominalConeAssembly.activeLeft_pos W),
        Real.exp_log (LeadingStressWeights.activeRight_pos W)] using hw.1)
  simp only [weight, edgeDistance, BaseResidual.activeZeta, BaseResidual.activeDelta,
    div_eq_mul_inv, inv_pow] at hbound ⊢
  exact hbound

/-- The same edge-weighted jet bounds for the zeroth coefficient stress pair. -/
theorem leading_coefficient_jets (hcone : LeadingStressWeights.FullTrueCone v) (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ w ∈ annulus W,
      ‖iteratedFDeriv ℝ m (BaseResidual.stressPair (coefficients H v) 0) w‖ ≤
        D * weight W w * (edgeDistance W w)⁻¹ ^ N := by
  obtain ⟨D, hD, N, hb⟩ := leading_radial_jets v hcone m
  refine ⟨D, hD, N, fun w hw ↦ ?_⟩
  rw [leading_stress_jets H v m ((NominalConeAssembly.activeLeft_pos W).trans hw.1.1) hw.2]
  exact hb w hw

/-- The cutoff scales `a_j` of (5.34), chosen once for the aligned coefficient family and the
profile rectangle of radius `boxRadius W upper`, with first scale at least `B`. -/
noncomputable def scales (upper : ℝ) (B : ℕ) : ℕ → ℕ :=
  EntranceAlignedBase.scales H v (edgeExponent W) (edgeExponent_pos W) upper B

/-- The scales are admissible for the coefficient bundle. -/
theorem scales_admissible (upper : ℝ) (B : ℕ) :
    AdmissibleScales F.data.h (coefficientBundle W.axis.normalization (coefficients H v))
      (innerBox 0 (boxRadius W upper)) (scales H v upper B) := by
  simpa only [scales, coefficients, ← boxRadius_eq W upper] using
    EntranceAlignedBase.scales_admissible H v (edgeExponent W) (edgeExponent_pos W) upper B

/-- The scales are strictly increasing. -/
theorem scales_strictMono (upper : ℝ) (B : ℕ) : StrictMono (scales H v upper B) :=
  (EntranceAlignedBase.scales_spec H v (edgeExponent W) (edgeExponent_pos W) upper B).2.strictMono

/-- The scales are admissible on every sub-box of the profile box. -/
theorem scales_admissible_on (upper : ℝ) (B : ℕ) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hhi : hi ≤ boxRadius W upper) :
    AdmissibleScales F.data.h (coefficientBundle W.axis.normalization (coefficients H v))
      (innerBox lo hi) (scales H v upper B) :=
  BaseResidual.admissible_mono (scales_admissible H v upper B)
    (fun _ hp ↦ ⟨⟨hlo.trans hp.1.1, hp.1.2.trans hhi⟩, hp.2⟩)

/-- The weighted stress bound of the constructed base holds for these scales. -/
theorem weighted_bound (upper : ℝ) (B : ℕ) :
    ConstructedSlowBase.WeightedStressBound (scales H v upper B) F.data.h (coefficients H v)
      (edgeExponent W) (leftEdge W) (rightEdge W) := by
  simpa only [scales, coefficients, leftEdge, ← logRight_eq W] using
    EntranceAlignedBase.scales_weighted H v (edgeExponent W) (edgeExponent_pos W) upper B

/-- The summed base velocity. -/
noncomputable def velocity (upper : ℝ) (B : ℕ) : ProblemStatement.VelocityField :=
  baseVelocity (scales H v upper B) F.data.h W.axis.normalization (coefficients H v)

/-- The summed base pressure. -/
noncomputable def pressure (upper : ℝ) (B : ℕ) : ProblemStatement.PressureField :=
  basePressure (scales H v upper B) F.data.h W.axis.normalization (coefficients H v)

/-- The stress force carried by the base. -/
noncomputable def stressForce (upper : ℝ) (B : ℕ) : ProblemStatement.SpaceTime →
    ℝ^3 :=
  BaseResidual.baseStressForce (scales H v upper B) F.data.h W.axis.normalization (coefficients H v)

/-- The residual error of the base beyond its stress force. -/
noncomputable def error (upper : ℝ) (B : ℕ) : ProblemStatement.SpaceTime → ℝ^3 :=
  BaseResidual.baseResidual (scales H v upper B) F.data.h W.axis.normalization (coefficients H v)

/-- The normalized stress tensor of the base. -/
noncomputable def normalizedStress (upper : ℝ) (B : ℕ) : Chart → Inner :=
  BaseResidual.normalizedTensor (scales H v upper B) F.data.h (coefficients H v)

/-- The normalized stress is smooth off the axis. -/
theorem normalizedStress_smoothAt (upper : ℝ) (B : ℕ) {y : Chart} (hy : 0 < y.1) :
    ContDiffAt ℝ ∞ (normalizedStress H v upper B) y :=
  slowSum_smoothAt (scales_strictMono H v upper B)
    (BaseResidual.stressPair_smooth (coefficients_smooth H v)) F.data.h hy

/-- The base velocity is smooth before time `1`. -/
theorem velocity_smooth (upper : ℝ) (B : ℕ) :
    ContDiffOn ℝ ∞ (velocity H v upper B) BaseResidual.past :=
  baseVelocity_smooth (scales_strictMono H v upper B) F.data.h_pos F.data.h_lt_half
    (coefficients_smooth H v) W.axis.normalization

/-- The base pressure is smooth before time `1`. -/
theorem pressure_smooth (upper : ℝ) (B : ℕ) :
    ContDiffOn ℝ ∞ (pressure H v upper B) BaseResidual.past :=
  BaseResidual.basePressure_smooth (scales_strictMono H v upper B) F.data.h_pos F.data.h_lt_half
    (coefficients_smooth H v) W.axis.normalization

/-- The stress force is smooth before time `1`. -/
private theorem stressForce_smooth (upper : ℝ) (B : ℕ) :
    ContDiffOn ℝ ∞ (stressForce H v upper B) BaseResidual.past :=
  BaseResidual.baseStressForce_smooth_past (scales_strictMono H v upper B) F.data.h_pos
      F.data.h_lt_half
    (NominalConeAssembly.activeLeft_pos W) (coefficients_smooth H v) (stressZeroCore H v)

/-- The error is smooth before time `1`. -/
theorem error_smooth (upper : ℝ) (B : ℕ) :
    ContDiffOn ℝ ∞ (error H v upper B) BaseResidual.past :=
  (ResidualRegularity.contDiffOn_residual BaseResidual.past_isOpen
    (velocity_smooth H v upper B) (pressure_smooth H v upper B)).sub
        (stressForce_smooth H v upper B)

/-- The base velocity is divergence free: `div u_B = 0` at every time `t < 1`, as in
Proposition 5.5. The velocity is the curl of the cut-off potentials of (5.34) plus the swirl
(Lemma 5.4). -/
theorem divergence_zero (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (x : ℝ^3) :
    ProblemStatement.spatialDivergence (velocity H v upper B) t x = 0 :=
  baseVelocity_divergence_zero (scales_strictMono H v upper B) F.data.h_pos F.data.h_lt_half
    (coefficients_smooth H v) W.axis.normalization ht x

/-- The residual identity (5.41) of Proposition 5.5: at every point the Navier–Stokes residual of
`(u_B, p_B)` is the stress force of `T_phys` plus the error `E_B`. The error is defined as the
difference; `error_jetRate` bounds it. -/
theorem residual_identity (upper : ℝ) (B : ℕ) (z : ProblemStatement.SpaceTime) :
    ProblemStatement.navierStokesResidual (velocity H v upper B) (pressure H v upper B) z.1 z.2 =
      stressForce H v upper B z + error H v upper B z :=
  BaseResidual.navierStokesResidual_eq_baseStressForce_add_baseResidual _ _ _ _ z

/-- The error bound of Proposition 5.5: along any approach to `q = 0` before time `1` that stays
in a compact set with `X ≤ radius ≤ boxRadius W upper`, the derivative of order `m` of the error
`E_B` is `O(q ^ n)` for every `n ≥ 0`, also at the axis. -/
theorem error_jetRate (upper : ℝ) (B : ℕ) {l : Filter ProblemStatement.SpaceTime} {radius : ℝ}
    (P : BaseResidual.PhysicalApproach l F.data.h 0 radius) (hr : radius ≤ boxRadius W upper)
    (m : ℕ) (n : ℝ) (hn : 0 ≤ n) :
    DiagonalResidual.JetRate l (fun z ↦ (cartesianChart F.data.h z).1) (error H v upper B) m n :=
  ConstructedSlowBase.repaired_jetRate
    (EntranceAlignedBase.smallLocalization W H v.profiles v.finiteModification ld.after_initial)
    (EntranceAlignedBase.smallBaseAgreement W H v.profiles v.finiteModification ld.after_initial)
    (EntranceAlignedBase.smallZeroOrder W H v.profiles v.finiteModification ld.after_initial)
    v.finiteModification.contains F.data.h_pos F.data.h_lt_half P
    (scales_admissible_on H v upper B le_rfl hr) (finiteIdentities H v) m n hn

/-- The leading axial coefficient at the origin is the axis amplitude `j`. -/
private theorem leading_origin : (coefficients H v).axial 0 (0, 0) = W.axis.j := by
  have he := EntranceAlignedBase.modulated_leading_axis H v (eta := 0) (by constructor <;> norm_num)
  simp only [mul_zero, zero_add] at he
  exact he

/-- At the origin the base velocity is `u_B(t, 0) = (1 - t)^{-A} j e_z` for every `t < 1`, with
`A = 1/2 + h`: the leading axial profile has `U(0, 0) = j`, and the positive orders vanish on the
axis. -/
theorem origin (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) :
    velocity H v upper B (t, 0) =
      ((1 - t) ^ (-CoordinateAlgebra.A F.data.h) * W.axis.j) •
          ProblemStatement.coordinateVector 2 :=
  (BaseResidual.baseVelocity_at_origin (scales_strictMono H v upper B) F.data.h_pos
    F.data.h_lt_half (coefficients_smooth H v) W.axis.normalization
    (fun _ hn ↦ (EntranceAlignedBase.modulated_positive_axis H v hn
      (by norm_num : |(0 : ℝ)| ≤ 1)).2.1) ht).trans (by rw [leading_origin])

/-- The speed `‖u_B(t, 0)‖` of the base at the origin tends to infinity as `t → 1⁻`, since
`j > 0`. It is the blowup observable of the Lean proof, in place of the swirl of (3.6) on the ray
`x_τ`. -/
theorem axis_tendsto (upper : ℝ) (B : ℕ) :
    Tendsto (fun t : ℝ ↦ ‖velocity H v upper B (t, 0)‖) (𝓝[<] 1) atTop := by
  apply BaseResidual.baseVelocity_axis_tendsto_atTop (scales_strictMono H v upper B)
    F.data.h_pos F.data.h_lt_half (coefficients_smooth H v) W.axis.normalization
    (fun _ hn ↦
        (EntranceAlignedBase.modulated_positive_axis H v hn (by norm_num : |(0 : ℝ)| ≤ 1)).2.1)
  rw [leading_origin]
  exact W.axis.small.j_pos

/-- The comparison (5.43) of Proposition 5.5 in its `O(q ^ h)` form: for `0 < q ≤ 1` and on the
annulus `X_a < X < X_b`, `-1 ≤ η ≤ 1`, every blown-up jet of order `m` of `T̂` minus the
order-zero coefficient stress `T₀` is at most `D q ^ h ζ δ ^ (-N)`, with `ζ`, `δ` the weights of
Theorem 4.6(iv). -/
theorem weighted_jets (upper : ℝ) (B m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ annulus W,
      ‖blownJet m (fun y ↦ normalizedStress H v upper B y -
        BaseResidual.stressPair (coefficients H v) 0 y.2) (q, w)‖ ≤
        D * q ^ F.data.h * weight W w * (edgeDistance W w)⁻¹ ^ N := by
  obtain ⟨D, hD, N, hb⟩ := weighted_bound H v upper B m
  exact ⟨D, hD, N, fun q hq hq1 w hw ↦ hb q hq hq1 w (by simpa only [← annulus_eq W] using hw)⟩

/-- The physical stress is the normalized stress times `q ^ (-A - 1/2)`, with `q` the
chart scale. -/
theorem physical_stress_eq_normalized (upper : ℝ) (B : ℕ) {p : Chart} (hp : p.1 < 1) :
    (baseStressTheta (scales H v upper B) F.data.h W.axis.normalization (coefficients H v) p,
      baseStressAxial (scales H v upper B) F.data.h W.axis.normalization (coefficients H v) p) =
      (physicalChart F.data.h p).1 ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) •
        normalizedStress H v upper B (physicalChart F.data.h p) :=
  BaseResidual.physicalTensor_eq_normalized (scales_strictMono H v upper B) F.data.h_pos
      F.data.h_lt_half
    W.axis.normalization (coefficients H v) hp

/-- The normalized stress vanishes inside the entrance radius. -/
theorem normalizedStress_zero_left (upper : ℝ) (B : ℕ) (q : ℝ) {w : Inner}
    (hw : w.1 ≤ NominalConeAssembly.activeLeft W) : normalizedStress H v upper B (q, w) = 0 :=
  BaseResidual.slowSum_zero_of_all (scales H v upper B) F.data.h q
    fun n ↦ Prod.ext (EntranceAlignedBase.aligned_stress_zero_left W H v.profiles
      v.finiteModification ld.after_initial n hw).1 (EntranceAlignedBase.aligned_stress_zero_left W
      H v.profiles v.finiteModification ld.after_initial n hw).2

/-- In the band, the normalized stress vanishes outside the active radial interval. -/
theorem normalizedStress_zero_outside (upper : ℝ) (B : ℕ) (q : ℝ) {w : Inner}
    (hw : w.1 ∉ Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W))
    (heta : w.2 ∈ Icc (-1 : ℝ) 1) : normalizedStress H v upper B (q, w) = 0 :=
  EntranceAlignedBase.modulated_normalizedTensor_zero H v (scales H v upper B) q hw heta

/-- The physical stress vanishes past the terminal radius. -/
private theorem physicalStress_zero_right (upper : ℝ) (B : ℕ) {p : Chart} (hp : p.1 < 1)
    (hX : NominalConeAssembly.activeRight W ≤ (physicalChart F.data.h p).2.1) :
    baseStressTheta (scales H v upper B) F.data.h W.axis.normalization (coefficients H v) p = 0 ∧
    baseStressAxial (scales H v upper B) F.data.h W.axis.normalization (coefficients H v) p =
        0 := by
  have heta := (physicalChart_inner_mem F.data.h_pos F.data.h_lt_half hp
    (show (physicalChart F.data.h p).2.1 ∈ Icc (physicalChart F.data.h p).2.1
      (physicalChart F.data.h p).2.1 from ⟨le_rfl, le_rfl⟩)).2
  constructor
  · apply BaseResidual.physicalProfile_zero_of_all
    exact fun n ↦ (EntranceAlignedBase.modulated_stress_zero_right H v n hX heta).1
  · apply BaseResidual.physicalProfile_zero_of_all
    exact fun n ↦ (EntranceAlignedBase.modulated_stress_zero_right H v n hX heta).2

/-- The stress force vanishes past the terminal radius. -/
theorem stressForce_zero_right (upper : ℝ) (B : ℕ) {z : ProblemStatement.SpaceTime}
    (ht : z.1 < 1) (hX : NominalConeAssembly.activeRight W < (cartesianChart F.data.h z).2.1) :
    stressForce H v upper B z = 0 := by
  let p := AxisymmetricFields.profilePoint z.1 z.2
  let theta := baseStressTheta (scales H v upper B) F.data.h W.axis.normalization (coefficients H v)
  let axial := baseStressAxial (scales H v upper B) F.data.h W.axis.normalization (coefficients H v)
  let O : Set Inner := Ioi (NominalConeAssembly.activeRight W) ×ˢ univ
  have hp : p ∈ SimilarityProfile.physicalDomain F.data.h O := ⟨ht, hX, mem_univ _⟩
  have htheta : theta =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [(SimilarityProfile.isOpen_physicalDomain F.data.h_pos F.data.h_lt_half
      (isOpen_Ioi.prod isOpen_univ)).mem_nhds hp] with y hy
    exact (physicalStress_zero_right H v upper B hy.1 hy.2.1.le).1
  have haxial : axial =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [(SimilarityProfile.isOpen_physicalDomain F.data.h_pos F.data.h_lt_half
      (isOpen_Ioi.prod isOpen_univ)).mem_nhds hp] with y hy
    exact (physicalStress_zero_right H v upper B hy.1 hy.2.1.le).2
  have ht0 := htheta.self_of_nhds
  have ha0 := haxial.self_of_nhds
  have htd : SimilarityProfile.partialS theta p = 0 := by
    simp [SimilarityProfile.partialS, htheta.fderiv_eq]
  have had : SimilarityProfile.partialS axial p = 0 := by
    simp [SimilarityProfile.partialS, haxial.fderiv_eq]
  change BaseResidual.stressForce theta axial z = 0
  simp only [BaseResidual.stressForce, SlowResidualMatching.tangentialStressForce,
    LeadingStress.radialDivergence]
  change AxisymmetricResidual.pack
    (_ * (Real.sqrt (2 * p.2.1) * SimilarityProfile.partialS theta p + 2 * theta p / _))
    (_ * (Real.sqrt (2 * p.2.1) * SimilarityProfile.partialS theta p + 2 * theta p / _))
    (-(Real.sqrt (2 * p.2.1) * SimilarityProfile.partialS axial p + 1 * axial p / _)) = _
  simp [ht0, ha0, htd, had, AxisymmetricResidual.pack]

/-- Past the terminal radius, the stress force vanishes on a neighborhood. -/
theorem stressForce_exterior_germ (upper : ℝ) (B : ℕ) {z : ProblemStatement.SpaceTime}
    (ht : z.1 < 1) (hX : NominalConeAssembly.activeRight W < (cartesianChart F.data.h z).2.1) :
    stressForce H v upper B =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hO : IsOpen {w : Inner | NominalConeAssembly.activeRight W < w.1} :=
    isOpen_lt continuous_const continuous_fst
  filter_upwards [(BaseResidual.chartedDomain_isOpen F.data.h_pos F.data.h_lt_half hO).mem_nhds
    (show z ∈
        BaseResidual.chartedDomain F.data.h {w : Inner | NominalConeAssembly.activeRight W < w.1}
      from ⟨ht, hX⟩)] with y hy
  exact stressForce_zero_right H v upper B hy.1 hy.2

/-- Inside the entrance radius, the stress force vanishes on a neighborhood. -/
theorem stressForce_core_germ (upper : ℝ) (B : ℕ) {z : ProblemStatement.SpaceTime}
    (ht : z.1 < 1) (hX : (cartesianChart F.data.h z).2.1 < NominalConeAssembly.activeLeft W) :
    stressForce H v upper B =ᶠ[𝓝 z] fun _ ↦ 0 :=
  BaseResidual.baseStressForce_core_germ F.data.h_pos F.data.h_lt_half (scales H v upper B)
    (stressZeroCore H v) ht hX

/-- The modulated coefficients are the extended coefficients of the modulated scheme. -/
theorem realizesScheme : ModulatedExterior.RealizesScheme (EntranceAlignedBase.modulatedScheme H v)
    v.finiteModification.contains (coefficients H v) := ⟨rfl, rfl, rfl⟩

/-- Before time `1` and past the exterior radius, the base velocity and pressure are the heat
swirl (4.29) of the leading profile and its pressure. -/
theorem exterior_fields_eq_heat (upper : ℝ) (B : ℕ) :
    EqOn (velocity H v upper B)
        (BaseExterior.heatVelocity (BaseExterior.nominalHeatNormalization W) F.data.h)
      (BaseExterior.cartesianExterior F.data.h (BaseExterior.nominalExteriorRadius W)) ∧
    EqOn (pressure H v upper B)
        (BaseExterior.heatPressureField (BaseExterior.nominalHeatNormalization W) F.data.h)
      (BaseExterior.cartesianExterior F.data.h (BaseExterior.nominalExteriorRadius W)) :=
  ModulatedExterior.realized_base_eq_heat W v.profiles v.finiteModification (realizesScheme H v)
    (EntranceAlignedBase.modulated_base_eq H v) (EntranceAlignedBase.modulated_outer H v)
    (coefficients_smooth H v) (ModulatedExterior.squared_swirl_restored v)
    (scales_strictMono H v upper B)

/-- Before time `1` and past the exterior radius, the base solves the Navier–Stokes equations
exactly: there the positive-order corrections vanish and the base is the heat swirl (4.29), which
Proposition 5.5 preserves. -/
theorem exterior_residual_zero (upper : ℝ) (B : ℕ) {z : ProblemStatement.SpaceTime}
    (hz : z ∈ BaseExterior.cartesianExterior F.data.h (BaseExterior.nominalExteriorRadius W)) :
    ProblemStatement.navierStokesResidual (velocity H v upper B) (pressure H v upper B) z.1 z.2 =
        0 :=
  ModulatedExterior.realized_base_residual_zero W v.profiles v.finiteModification
      (realizesScheme H v)
    (EntranceAlignedBase.modulated_base_eq H v) (EntranceAlignedBase.modulated_outer H v)
    (coefficients_smooth H v) (ModulatedExterior.squared_swirl_restored v)
    (scales_strictMono H v upper B) hz

end Fields

/-- The leading profile of Theorem 4.6 fixed by choice, before the scale lower bound and the
compact profile box are chosen. -/
noncomputable def fixedProfile : ProfileData := Classical.choice nonempty_profileData

end NavierStokes.AnnularSlowBase
