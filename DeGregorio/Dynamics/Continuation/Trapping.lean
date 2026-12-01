/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Dynamics.Continuation.ContinuedSlab
public import DeGregorio.Dynamics.Continuation.EnergyCriterion
public import DeGregorio.Dynamics.Continuation.ReferenceVelocity
public import DeGregorio.Dynamics.Initialization.Trapping

/-!
# Weighted trapping on every continued slab

The continued-slab construction discharges all evolved regularity, weighted
domain and majorant inputs to the local trapping theorem
`LocalInitialization.weightedEnergySquared_le_threshold`. Its only
remaining inputs concern the fixed reference profile. The resulting energy
bound supplies H¹ and excludes finite maximal continuations.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 11, the conclusion of the bootstrap argument: `E(t) < E_*` for all
  `t > 0`.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis
open _root_.DeGregorio _root_.DeGregorio.LinearStability
open scoped Topology

namespace DeGregorio.Dynamics

open Profiles Stability EvolvedSpatial Certificates

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "F₀" => stationaryResidual 1 c₀ c₀ f₀ u₀

/-- Every time slice of a continued segment has finite paper energy. -/
theorem LocalInitialization.continuation_weightedEnergyIntegrable
    {ε : ℝ} (p : LocalInitialization ε) (a : NormalizedH2Segment p.datum)
    {t : ℝ} (ht : t ∈ Ico 0 a.duration) :
    WeightedEnergyIntegrable originCutoff rightCutoff f₀
      (fun x ↦ a.fields.vorticity x t - f₀ x) := by
  obtain ⟨s, hs, hts, _⟩ := a.trajectory.exists_restriction ht
  exact (p.continuedSlab a hs).weightedEnergyIntegrable hts

/-- Fixed-profile stability estimates trap the energy throughout
every continued segment. There are no evolved smoothness, majorant, energy
derivative or energy-bound hypotheses. -/
theorem LocalInitialization.continuation_weightedEnergySquared_le_threshold
    {ε : ℝ} (p : LocalInitialization ε) (a : NormalizedH2Segment p.datum)
    (hε : ε ≤ energyThreshold ^ 2)
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate)
    (herror : weightedEnergySquared originCutoff rightCutoff f₀ F₀ < maxForcingEnergy)
    {t : ℝ} (ht : t ∈ Ico 0 a.duration) :
    weightedEnergySquared originCutoff rightCutoff f₀
      (fun x ↦ a.fields.vorticity x t - f₀ x) ≤ energyThreshold ^ 2 := by
  obtain ⟨s, hs, hts, _⟩ := a.trajectory.exists_restriction ht
  exact (p.continuedSlab a hs).weightedEnergySquared_le_threshold
    hε nonlocalCert refinedCert
    (fun _ hx ↦ differentiableAt_deriv_interpolatedVelocity exactSlopes
      ⟨by linarith [hx.1], hx.2⟩) herror t hts

/-- Under the fixed-profile certificate inputs, every finite continuation extends. Uniform H¹ is
derived from trapped paper energy and
the weighted H¹ estimate; H² and terminal regularity are not new assumptions. -/
private theorem LocalInitialization.exists_extension_of_fixed_profile_bounds
    {ε : ℝ} (p : LocalInitialization ε) (a : NormalizedH2Segment p.datum)
    (hε : ε ≤ energyThreshold ^ 2)
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate)
    (herror : weightedEnergySquared originCutoff rightCutoff f₀ F₀ < maxForcingEnergy) :
    ∃ b : NormalizedH2Segment p.datum, a ≤ b ∧ a.duration < b.duration :=
  a.exists_extension_of_weighted_energy (by norm_num [energyThreshold])
    (fun _ ht ↦ p.continuation_weightedEnergyIntegrable a (Ioo_subset_Ico_self ht))
    (fun _ ht ↦ p.continuation_weightedEnergySquared_le_threshold a hε
      nonlocalCert refinedCert herror (Ioo_subset_Ico_self ht))

/-- Fixed-profile bounds exclude the finite maximal branch for the constructed datum. All continued
regularity and energy bounds have been proved from the PDE and the initial data. -/
theorem LocalInitialization.not_isMax_of_fixed_profile_bounds
    {ε : ℝ} (p : LocalInitialization ε) (a : NormalizedH2Segment p.datum)
    (hε : ε ≤ energyThreshold ^ 2)
    (nonlocalCert : NonlocalCertificate c₀) (refinedCert : RefinedCertificate)
    (herror : weightedEnergySquared originCutoff rightCutoff f₀ F₀ < maxForcingEnergy) :
    ¬IsMax a := by
  intro hmax
  obtain ⟨b, hab, hT⟩ := p.exists_extension_of_fixed_profile_bounds a
    hε nonlocalCert refinedCert herror
  exact hT.not_ge (NormalizedH2Segment.duration_le (hmax hab))

end DeGregorio.Dynamics
