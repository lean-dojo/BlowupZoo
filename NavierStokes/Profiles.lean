/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Residual.Leading.StressWeights

/-!
# Theorem 4.6: the leading profile

Theorem 4.6 (§4.4 of the paper, proved in §4.6) fixes the profiles `E, U, Π` of the leading flow.
Its tangential residual is the stress force of a stress `T₀` that vanishes outside an annulus
`X_a ≤ X ≤ X_b` and lies inside it in the admissible stress cone of Lemma 4.5, where
Proposition 7.5 writes the stress as a positive combination of wave covariances. Section 5
corrects this flow to every order: Proposition 5.3 starts its coefficient induction from the
profile, and Proposition 5.5 sums the corrections into the base field `(u_B, p_B)`. In Lean the
theorem is `NavierStokes.AnnularSlowBase.nonempty_profileData`: a `ProfileData` exists.

## How it works

We write the leading field in the similarity variables of §4.1. There the tangential residual is
an exact radial divergence of a stress built from local values of the profiles and five
cumulative radial integrals (Proposition 4.2, Lemma 4.3). Two profiles that agree beyond a radius
and have the same five integrals there therefore have the same stress beyond it (Lemma 4.4), so we
build the profile in two pieces. The outer piece fixes the axis pressure and has an exact heat-flow
exterior and an admissible stress near the outer edge (Lemmas 4.8 and 4.9, Appendix A). The
inner piece is analytic and regular at the axis, has zero stress up to `X_a`, and matches the
five integrals of the outer piece at a joining radius (Proposition 4.10, Appendix B). After the
join only the relaxed cone holds in the middle of the annulus, without the speed bound `v_s > 2`
that the viscous waves need. The relaxed cone is enough to write the shear there as the mean of
a loop of admissible shears with the same integrated part `p_s` (Lemma 4.11, Appendix C).
We modulate the shear along this loop at a high radial frequency, which moves the five integrals
only slightly, and a finite moment solve on a reserved interval restores them exactly
(Lemma 4.7, Proposition C.2).

## The statement

Theorem 4.6 fixes `h ∈ (0, 1/100)`, `λ > 0`, `C > 1` and `0 < X_a < X_b`, and profiles
`E, U, Π` on `X ≥ 0`, `η ∈ [-1, 1]`, with the following properties.

* (i) `F = ϕ/C`, `U`, `Π` and `V₀/X` are smooth up to the axis, `ϕ > 0`, the fields are analytic
  in `η` on `[0, X_an]`, and the pressure is normalized by (4.25).
* (ii) The radial balance `Π_X = E²/(2X)` and the identities of Proposition 4.2 hold exactly with
  the physical stress `q^{-A-1/2} T₀`; `T₀ = 0` for `X ≤ X_a` and for `X ≥ X_b`, `T₀ ≠ 0` in
  between, and the profiles solve (4.13) for `X ≤ X_a`.
* (iii) `F`, `a` and `v_s - 2` have positive lower bounds on the closed annulus, and the
  direction `n = T₀/|T₀|` extends to it with the margins (4.26), `n(X_a)` parallel to
  `(a, -b_s)` and `n(X_b) = (1, 0)`.
* (iv) A flat weight `ζ` gives `|T₀| ≥ cζ` and `|∂^α T₀| ≤ C_α ζ δ^{-m_α}`, (4.27).
* (v) The moment identities (4.28) hold, and for `X ≥ X_b` the swirl is the exact radial heat
  solution (4.29) with `U = V₀ = 0`.
* (vi) Two reserved intervals `I_pos` and `I_mean` carry the explicit fields (4.30), for the
  corrections of Lemma 5.2 and Lemma 8.7.

All constants are independent of `q` and of the later stages.

## Main definitions

* `NavierStokes.AnnularSlowBase.ProfileData`: the data of Theorem 4.6. Its fields are the outgoing
  reference profile of Proposition A.4 (`outgoing`), the joined profile of Step 1 of §4.6
  (`nominal`) with its cone certificate (`certificate`), the loop data of Lemma 4.11 (`loop`),
  the modulated profile of Steps 2 and 3 (`modulation`), and the admissible cone on the whole
  active annulus (`fullTrueCone`).

Sections 5–10 use the profile only through these fields. The theorems of `NavierStokes.Base` take
a certificate and a modulation witness as arguments, and the one profile used from there on,
`NavierStokes.AnnularSlowBase.fixedProfile`, is `Classical.choice nonempty_profileData`.

## Main results

* `NavierStokes.AnnularSlowBase.nonempty_profileData`: Theorem 4.6, a `ProfileData` exists.

The proof, in the paper's order:

* §4.1: `NavierStokes.SimilarityCoordinates.exists_positive_solution` solves (4.1) for `q`;
  `NavierStokes.CoordinateAlgebra.time_chain_coefficient` and
  `NavierStokes.CoordinateAlgebra.axial_chain_coefficient` are the chain rules (4.2) of
  Lemma 4.1; `NavierStokes.LeadingStress.theta` and `NavierStokes.LeadingStress.axial` are the
  components of `T₀` in (4.11), and `NavierStokes.LeadingStress.radialDivergence_pullback` with
  `NavierStokes.LeadingStress.theta_transport_coefficient` and
  `NavierStokes.LeadingStress.axial_transport_coefficient` give the divergence form of
  Proposition 4.2.
* §4.2: `NavierStokes.ProfileHistories.Profiles.angularLag_integrated` and
  `NavierStokes.ProfileHistories.Profiles.axialLag_integrated` are the formulas (4.16) of
  Lemma 4.3; `NavierStokes.ActivationStocks.profiles_stocks_congr` (equal fields and histories
  give equal stocks) and `NavierStokes.ModulatedStockBounds.profile_stocks_lipschitz` (a
  Lipschitz bound for the stocks) are pointwise forms of the two parts of Lemma 4.4 for `p_s`.
* §4.3: `NavierStokes.ConeAlgebra.true_cone_iff` is the test (4.22) of Lemma 4.5 and
  `NavierStokes.ConeAlgebra.finite_amplitude_cone` a finite-amplitude form of its second part.
* Lemma 4.7 (Lemmas A.1 and A.2): `NavierStokes.SeparatedBumps.momentMatrix_det_ne_zero`,
  `NavierStokes.LocalizedMomentRepair.repair_exact` and, for the five moments of
  Corollary A.3, `NavierStokes.FiveProfileMoments.exists_normalized_repair`.
* Lemma 4.8 (Proposition A.4, Lemma A.5, Lemma A.6, Proposition A.7):
  `NavierStokes.PreparedOutgoing.exists_prepared` prepares the outgoing profile;
  `NavierStokes.PressureDatum.complexPressure_analytic` gives the analytic pressure datum (4.31),
  `NavierStokes.ReservedPatches.clean_fields` the reserved intervals of part (ii), and
  `NavierStokes.HeatedOutgoing.CompensationWitness.energy_zero`,
  `NavierStokes.HeatedOutgoing.CompensationWitness.renormalized_zero` and
  `NavierStokes.RadialHeatProfile.forward_radial_heat_equation` the moments and the heat exterior.
* Lemma 4.9 (Lemma A.8, Proposition A.10):
  `NavierStokes.TerminalEdgeFactor.profileStress_factorization` is the edge factorization (4.32)
  and `NavierStokes.TerminalCone.profile_cone_margin` the cone margin up to `X_b`.
* Proposition 4.10 (Appendix B): `NavierStokes.AxisContraction.exists_controlled_profiles`
  (Proposition B.2), `NavierStokes.NaturalEntrance.exists_entranceProfile` (Proposition B.3),
  `NavierStokes.ReferenceBounds.exists_reference_bounds` (Lemma B.4),
  `NavierStokes.ActivationContinuation.exists_continuation` (Proposition B.5),
  `NavierStokes.ActivationHolomorphic.exists_initialTube` (Corollary B.6),
  `NavierStokes.TransitionRamp.ordered_seed_bounds` (Lemma B.7),
  `NavierStokes.MatchingDebtBounds.exists_ordered_matching_continuation` and
  `NavierStokes.NominalProfile.resetSolver_exists` (Proposition B.8), with the joined profile
  `NavierStokes.NominalProfile.Witness` (Corollary B.10).
* Lemma 4.11 (Lemma C.1): `NavierStokes.TrueConeLoop.exists_family_choices` and
  `NavierStokes.TrueConeLoop.family_pointwise_properties`, a period-one loop with the prescribed
  mean in the admissible cone.
* Step 1 of §4.6: `NavierStokes.NominalConeAssembly.exists_nominal_cone`, a joined profile with
  its `NavierStokes.NominalConeAssembly.Certificate`.
* Steps 2 and 3 (Proposition C.2): `NavierStokes.ParametricModulation.exists_trueConeRealization`
  gives the loop choices of Lemma C.1 and a cutoff, `NavierStokes.ModulatedHistories.repair_family`
  solves the repair debt at each large frequency,
  `NavierStokes.ModulatedCone.Repaired.exists_with_moment_repair` fixes one finite frequency with
  the admissible cone and the five integrals restored, and
  `NavierStokes.ModulatedProfileAssembly.exists_of_certificate` gives the modulated profile.
* Step 4 (Proposition C.3): `NavierStokes.LeadingStressWeights.stress_zero_before`,
  `NavierStokes.LeadingStressWeights.stress_zero_after` and
  `NavierStokes.LeadingStressWeights.stress_ne_zero` are part (ii);
  `NavierStokes.LeadingStressWeights.closed_shear_positive`,
  `NavierStokes.LeadingStressWeights.inner_direction_positive` and
  `NavierStokes.LeadingStressWeights.outer_direction_positive` give `a > 0` and `v_s > 2` on the
  closed annulus and the margins (4.26) of part (iii) near its two edges; and
  `NavierStokes.LeadingStressWeights.weighted_bounds` is part (iv).

## Layout

The leading field and its stress (§4.1–§4.2):

* `Profiles/Similarity/`: the coordinates `q, X, η` of (4.1), their homogeneity and bounds, the
  chain rules (4.2) of Lemma 4.1, and the carrier frequency (7.2) used in §7.
* `Profiles/Residual/`: the stress `T₀` of (4.11), its divergence form and the bounds (4.27), and
  the positive-order radial flux (5.15) (`Leading/`); the identities behind (4.16), the calculus,
  regularity and flat stability of the residual, and the stress activation at `X_a` (`Stress/`);
  the slow expansions (5.1)–(5.6).
* `Profiles/Radial/`: the flux form of the radial residual, the heat profile of Lemma A.6, the
  rapid modulation of Proposition C.2, the jets of Gaussian edge weights, the pulse energy debt
  (A.19), and the radial primitives and pullbacks of Definition 6.4, (6.23) and §8.2.
* `Profiles/Histories/`: the cumulative integrals (4.15) as smooth histories, the lags
  (4.9)–(4.10) and the formulas (4.16) of Lemma 4.3.

The cone and the annulus (§4.3–§4.4):

* `Profiles/Cone/`: the algebra of the cone (Lemma 4.5), the certificate of the joined profile
  (Step 1 of §4.6), the loop of Lemma 4.11 built as in Lemma C.1, and the spectral cone (7.1).
* `Profiles/Uniform/`: the cone (4.21) and the angular reset of §A.2–§A.3, uniformly over
  compact parameter families.
* `Profiles/Annulus/`: the flat weight `ζ` and the edge distance `δ` of Theorem 4.6(iv), the
  edge factors behind (4.26) and (4.27), and smooth auxiliary fields on an annulus.

The outer profile (Lemmas 4.7–4.9, Appendix A):

* `Profiles/Moments/`: the moment solves of Lemma 4.7 (Lemmas A.1–A.2) and the five-moment map
  of Corollary A.3, used in Proposition B.8 and in Step 3 of §4.6; the angular-moment reset of
  Proposition A.4; the renormalized heat moment of Proposition A.7; and the release moments.
* `Profiles/Outgoing/`: the outgoing profile of Proposition A.4: its schedule, axial pulse,
  reset and tail, the four reserved intervals of Lemma 4.8(ii), its histories and cones (§A.5),
  and the prepared profile used in Step 1.
* `Profiles/Pulse/`: the axial pulse of Appendix A (energy, lag, amplitude, cone); the
  covariance, envelope and growth bounds serve §7.2–§7.3 (Proposition 7.2, Lemma 7.4).
* `Profiles/Pressure/`: the pressure datum (4.31) of Lemma 4.8(i) and §A.4, through the reset,
  with future-pressure bounds for the schedule.
* `Profiles/Heat/`: the heat replacement of the tail (§A.6, Lemma A.6, Proposition A.7), its
  compensation and cone; the viscous two-mode estimate of §7.2.
* `Profiles/Terminal/`: the terminal heat tail and its three compensating bumps (Proposition A.7),
  and its pressure, backward stress, edge factorization (4.32) and cone (§A.7, Lemma A.8 and
  Proposition A.10).

The inner profile (Proposition 4.10, Appendix B):

* `Profiles/Axis/`: the coefficient space of §B.2 and Lemma B.1 (`Coefficients/`), the axis data
  of §B.1, the fixed point of Proposition B.2, the comparison series of §B.3 with the bounds
  (B.11) and the growing mode of Lemma 7.4 (`Natural/`), and the Cartesian regularity across the
  axis, (4.4)–(4.5) and (5.6) (`Regularity/`).
* `Profiles/Natural/`: the axis profile in the radial variable (B.12) and the entrance estimates
  of Proposition B.3.
* `Profiles/Reference/`: the reference continuation of §B.5 and Lemma B.4.
* `Profiles/Activation/`: the relaxed continuation of Proposition B.5, the complex tube of
  Corollary B.6, the ramp bounds of Lemma B.7, and the stocks along the ramp.
* `Profiles/Matching/`: the shape transition (B.34) and the five-row matching of
  Proposition B.8 with its debt and cone bounds; the lag bounds (A.27) on the constant-slope
  interval of §A.5; and the label representatives of (6.8) used in §6.
* `Profiles/Assembly/`: the splice of the axis profile into the outer one (Corollary B.10), the
  join debt, the joined profile and the scheduled choice of parameters, for Step 1 of §4.6.

The modulation (Lemma 4.11, Appendix C):

* `Profiles/Modulated/`: Proposition C.2 for Steps 2 and 3 of §4.6: periodic realization of the
  loop, histories and moment repair, stock bounds, the cone after modulation, and the modulated
  joined profile.

## Implementation notes

* We state Theorem 4.6 as the existence of a `ProfileData`. Its conclusions are separate
  theorems about the fields, parts (ii)–(iv) in `NavierStokes.LeadingStressWeights` as in
  Proposition C.3, and the rest about the pieces of the construction; no theorem states (i)–(vi)
  as one conjunction.
* The parameters are smaller than the paper's. `NavierStokes.ScheduledProfileChoice.heightCap`
  bounds `h` by `λ/4` and `1/1000`, and `NavierStokes.NaturalAxisData.SmallParameters` asks
  `0 < h, j ≤ 1/1000`; Theorem 4.6 has `h < 1/100`.
* `X_a = 4/Λ` is `NavierStokes.NominalConeAssembly.activeLeft`, as in Proposition 4.10, and `X_b`
  is `NavierStokes.NominalConeAssembly.activeRight`, the end of the terminal interval three
  logarithmic units after `X_tail` (`NavierStokes.OutgoingTail.tailEnd`), as in Lemma 4.8(ii).
* The code calls `p_s = (p_{s,1}, p_{s,2})` the stocks
  (`NavierStokes.ActivationStocks.profileStockOne`, `NavierStokes.ActivationStocks.profileStockTwo`)
  and `(a, -b_s)` the shears (`NavierStokes.ModulatedCone.angularShear`,
  `NavierStokes.ModulatedCone.signedAxialShear`). `NavierStokes.TrueConeLoop.InAdmissibleCone`
  is the admissible cone of (4.21) with `v_s > 2`, written with `t_s = -b_s/a`. The outgoing
  construction uses the opposite sign for the axial shear.
* Proposition 4.2 is split: `NavierStokes.LeadingStress` proves the divergence identities for the
  stress (4.11), and `NavierStokes.ZerothStressIdentity.raw_stresses_eq` identifies it with the
  order-zero stress of the base scheme of §5.
* Lemma 4.9 has no single statement. As in its proof, it is Lemma A.8 and Proposition A.10,
  proved in `Profiles/Terminal/`.
* The weight of part (iv) is `NavierStokes.ActiveAnnulusWeight.weight`, `exp(-t₁²/y_a² - 4/y_b²)`
  in `y = log X`, the weight (C.18) of Proposition C.3. The bounds
  (`NavierStokes.ActiveAnnulusWeight.WeightedBounds`) hold in the logarithmic and in the radial
  chart.
* Several subdirectories also hold profile-level tools of later sections: the carrier frequency,
  the pulse growth and covariance, the viscous propagator, the spectral cone and the tangent
  equation serve §7, and the label representatives in `Profiles/Matching/` serve §6.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Sections 4.1 to 4.6 and Appendices A to C: Theorem 4.6, Propositions 4.2, 4.10, C.2 and C.3,
  and Lemmas 4.1, 4.3 to 4.5, 4.7 to 4.9 and 4.11.
-/

namespace NavierStokes.AnnularSlowBase

/-- The data of Theorem 4.6: an outgoing profile, the joined profile of Step 1 of §4.6 with its
cone certificate, and a solved finite modulation whose stocks and shears lie in the admissible
cone on the whole active annulus. -/
structure ProfileData where
  /-- The outgoing reference profile of Proposition A.4. -/
  outgoing : OutgoingProfile.Profile
  /-- The joined profile of Step 1 of §4.6, built on the outgoing profile. -/
  nominal : NominalProfile.Witness outgoing
  /-- The cone certificate of the joined profile: the relaxed cone on the active annulus and the
  admissible cone on the first collar and on the outgoing stage. -/
  certificate : NominalConeAssembly.Certificate nominal
  /-- The loop data of Lemma 4.11 for the finite modulation. -/
  loop : ModulatedProfileAssembly.LoopData nominal
  /-- The solved finite modulation of Proposition C.2 (Steps 2 and 3 of §4.6). -/
  modulation : ModulatedProfileAssembly.Witness loop
  /-- The stocks and shears of the modulation lie in the admissible cone on the open active
  annulus. -/
  fullTrueCone : LeadingStressWeights.FullTrueCone modulation

/-- **Theorem 4.6.** There is a leading profile whose stocks and shears lie in the admissible
stress cone of Lemma 4.5 on the whole active annulus: a joined profile of the outer profile of
Lemma 4.8 and the inner profile of Proposition 4.10 (Step 1 of §4.6), with its cone certificate,
and its finite radial modulation by Proposition C.2 (Steps 2 and 3). -/
theorem nonempty_profileData : Nonempty ProfileData := by
  obtain ⟨F, W, H⟩ := NominalConeAssembly.exists_nominal_cone
  obtain ⟨ld, v, hc⟩ := ModulatedProfileAssembly.exists_of_certificate W H
  exact ⟨⟨F, W, H, ld, v, hc⟩⟩

end NavierStokes.AnnularSlowBase
