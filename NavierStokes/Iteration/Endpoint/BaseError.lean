/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base
import NavierStokes.Iteration.Endpoint.SimilarityApproach
import NavierStokes.Iteration.Endpoint.JointResidualLimits

/-!
# Flatness of the slow-base error along any approach to the origin

The base error `AnnularSlowBase.error` is the Navier–Stokes residual of the slow base minus its
virtual stress force, the field `E_B` of Proposition 5.5. That proposition bounds its jets by
`O(q ^ M)` on each fixed similarity box. One fixed schedule controls the whole compact box, and
beyond the box the residual and the virtual stress force both vanish on an open set, so every jet
of the error vanishes there. The jet bound therefore holds along every approach to the origin,
with no upper bound on the similarity radius.

## Main definitions

* `originPast`: approach to the physical origin `(1, 0)` from the open past.

## Main results

* `error_jetRate`: the jet bound `O(q ^ r)` along a physical approach with compact carrier and
  `q → 0`.
* `error_joint_jetRate`: along `originPast`, the `m`-th jet of the error is `O(q ^ r)` for every
  `r ≥ 0`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 5.5: the bound `|∂^α E_B| ≤ C_{α,M} q^M` on the error in (5.41).
-/

noncomputable section

namespace NavierStokes.GlobalBaseError

open Set Filter ProblemStatement SlowBorelBase
open scoped Topology ContDiff

section Coordinates

/-- Before the terminal time the similarity scale `q` is positive. -/
private theorem cartesian_q_pos {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {z : SpaceTime} (ht : z.1 < 1) : 0 < (cartesianChart h z).1 :=
  physicalChart_positive hh hh1 ht

/-- The implicit scale tends to zero on a joint approach, without
any bound on `X = radialEnergy / q`. -/
private theorem cartesian_q_tendsto_zero {l : Filter SpaceTime} {h : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2)
    (hl : Tendsto (fun z : SpaceTime ↦ z) l (𝓝 ((1 : ℝ), (0 : ℝ^3))))
    (ht : ∀ᶠ z in l, z.1 < 1) :
    Tendsto (fun z ↦ (cartesianChart h z).1) l (𝓝 0) := by
  apply SimilarityApproach.physical_q_tendsto_zero
    (p := fun z : SpaceTime ↦ AxisymmetricFields.profilePoint z.1 z.2) hh hh1
  · exact continuous_fst.continuousAt.tendsto.comp hl
  · have hsp : Tendsto (fun z : SpaceTime ↦ z.2) l (𝓝 (0 : ℝ^3)) :=
      continuous_snd.continuousAt.tendsto.comp hl
    have he := ((AxisymmetricFields.projection 2).continuous.tendsto 0).comp hsp
    simp only [AxisymmetricFields.profilePoint, AxisymmetricFields.projection_apply,
      PiLp.zero_apply] at he ⊢
    exact he
  · exact ht

end Coordinates

section FixedSchedule

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- Outside the compact similarity box the base error vanishes. -/
private theorem error_zero_outside_box (upper : ℝ) (B : ℕ)
    (hupper : BaseExterior.nominalExteriorRadius W ≤ upper)
    {z : SpaceTime} (ht : z.1 < 1)
    (hX : AnnularSlowBase.boxRadius W upper < (cartesianChart F.data.h z).2.1) :
    AnnularSlowBase.error H v upper B z = 0 := by
  have hr := AnnularSlowBase.exterior_residual_zero H v upper B
    (show z ∈ BaseExterior.cartesianExterior F.data.h (BaseExterior.nominalExteriorRadius W) from
      ⟨ht, (hupper.trans (le_max_left _ _)).trans_lt hX⟩)
  have hs := AnnularSlowBase.stressForce_zero_right H v upper B ht
    ((le_max_right upper (NominalConeAssembly.activeRight W)).trans_lt hX)
  change navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) z.1 z.2 -
      AnnularSlowBase.stressForce H v upper B z = 0
  rw [hr, hs, sub_self]

/-- The exterior equalities hold on an open neighborhood, so they control
all derivatives of the error, not only its value. -/
private theorem error_germ_zero_outside_box (upper : ℝ) (B : ℕ)
    (hupper : BaseExterior.nominalExteriorRadius W ≤ upper)
    {z : SpaceTime} (ht : z.1 < 1)
    (hX : AnnularSlowBase.boxRadius W upper < (cartesianChart F.data.h z).2.1) :
    AnnularSlowBase.error H v upper B =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hO := BaseExterior.cartesianExterior_isOpen F.data.h_pos F.data.h_lt_half
    (AnnularSlowBase.boxRadius W upper)
  filter_upwards [hO.mem_nhds (show z ∈ BaseExterior.cartesianExterior F.data.h
    (AnnularSlowBase.boxRadius W upper) from ⟨ht, hX⟩)] with y hy
  exact error_zero_outside_box H v upper B hupper hy.1 hy.2

/-- Outside the compact similarity box every jet of the base error vanishes. -/
private theorem error_jets_zero_outside_box (upper : ℝ) (B m : ℕ)
    (hupper : BaseExterior.nominalExteriorRadius W ≤ upper)
    {z : SpaceTime} (ht : z.1 < 1)
    (hX : AnnularSlowBase.boxRadius W upper < (cartesianChart F.data.h z).2.1) :
    iteratedFDeriv ℝ m (AnnularSlowBase.error H v upper B) z = 0 := by
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ
    (error_germ_zero_outside_box H v upper B hupper ht hX) m).self_of_nhds,
    iteratedFDeriv_fun_zero, Pi.zero_apply]

/-- An arbitrary physical approach with compact carrier and `q → 0` is
allowed. Its similarity radius need not be bounded. The scale sequence in
`AnnularSlowBase.error H v upper B` is unchanged between the two regions. -/
theorem error_jetRate (upper : ℝ) (B : ℕ)
    (hupper : BaseExterior.nominalExteriorRadius W ≤ upper)
    {l : Filter SpaceTime} {K : Set SpaceTime} (hK : IsCompact K)
    (hcarrier : ∀ᶠ z in l, z ∈ K) (ht : ∀ᶠ z in l, z.1 < 1)
    (hq : Tendsto (fun z ↦ (cartesianChart F.data.h z).1) l (𝓝 0))
    (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    DiagonalResidual.JetRate l (fun z ↦ (cartesianChart F.data.h z).1)
      (AnnularSlowBase.error H v upper B) m r := by
  let S : Set SpaceTime :=
    {z | (cartesianChart F.data.h z).2.1 ≤ AnnularSlowBase.boxRadius W upper}
  have hS : ∀ᶠ z in l ⊓ 𝓟 S, z ∈ S :=
    (Filter.eventually_principal.mpr (fun _ hz ↦ hz)).filter_mono inf_le_right
  let P : BaseResidual.PhysicalApproach (l ⊓ 𝓟 S) F.data.h 0
      (AnnularSlowBase.boxRadius W upper) := {
    carrier := K
    compact := hK
    in_carrier := hcarrier.filter_mono inf_le_left
    past := ht.filter_mono inf_le_left
    radial := by
      filter_upwards [ht.filter_mono inf_le_left, hS] with z htz hSz
      exact ⟨div_nonneg (AxisymmetricFields.radialEnergy_nonneg z.2)
        (cartesian_q_pos F.data.h_pos F.data.h_lt_half htz).le, hSz⟩
    scale := hq.mono_left inf_le_left }
  obtain ⟨C, hC, hb⟩ := AnnularSlowBase.error_jetRate H v upper B P le_rfl m r hr
  have hb' := Filter.eventually_inf_principal.mp hb
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht, hb'] with z htz hbz
  by_cases hSz : z ∈ S
  · exact hbz hSz
  · have hX : AnnularSlowBase.boxRadius W upper < (cartesianChart F.data.h z).2.1 :=
      lt_of_not_ge hSz
    rw [error_jets_zero_outside_box H v upper B m hupper htz hX, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg
      (cartesian_q_pos F.data.h_pos F.data.h_lt_half htz).le r)

end FixedSchedule

/-! ## The joint past filter at the physical origin -/

/-- Approach to the physical origin `(1, 0)` from the open past. -/
noncomputable def originPast : Filter SpaceTime :=
  𝓝[SpacetimeEndpoint.openPast 1] ((1 : ℝ), (0 : ℝ^3))

/-- Along the origin filter the time is eventually before one. -/
theorem originPast_before : ∀ᶠ z in originPast, z.1 < 1 := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hz.1

/-- Along the origin filter the similarity scale `q` tends to zero. -/
theorem originPast_q_tendsto_zero {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) :
    Tendsto (fun z ↦ (cartesianChart h z).1) originPast (𝓝 0) :=
  cartesian_q_tendsto_zero hh hh1 nhdsWithin_le_nhds originPast_before

section JointOrigin

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- Along the origin filter, the `m`-th jet of the base error is `O(q ^ r)` for every `r ≥ 0`. -/
theorem error_joint_jetRate (upper : ℝ) (B : ℕ)
    (hupper : BaseExterior.nominalExteriorRadius W ≤ upper) (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    DiagonalResidual.JetRate originPast (fun z ↦ (cartesianChart F.data.h z).1)
      (AnnularSlowBase.error H v upper B) m r :=
  error_jetRate H v upper B hupper (isCompact_closedBall ((1 : ℝ), (0 : ℝ^3)) 1)
    (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds _ zero_lt_one))
    originPast_before (originPast_q_tendsto_zero F.data.h_pos F.data.h_lt_half) m r hr

end JointOrigin

end NavierStokes.GlobalBaseError
