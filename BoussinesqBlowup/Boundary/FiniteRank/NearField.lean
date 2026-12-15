/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.WellPosedSplit
public import BoussinesqBlowup.Boundary.FiniteRank.Operator
public import BoussinesqBlowup.Boundary.FiniteRank.Corrections
import BoussinesqBlowup.Boundary.Analysis.InitialData
import PDE.FDeriv.Reflection.Coordinate
import PDE.FDeriv.Calculus
import PDE.Fluid.Incompressible.HalfPlane.VelocityBoundary

/-!
# The near field of the time differences of `W₁`

## Motivation

Why is the energy `E₄(W₁(t), W(t))` continuous in time along the split of a solution given by
local well-posedness, and why does such a solution admit the split? This module proves the facts
about the split that the two statements need: the bounds of the time differences of `W₁` near
the origin and the continuity in time of the second-order jets of `W` at the origin (step 2 of
the outline, for the hypothesis `FiniteRankData.AdmitsSplitOn` of the split; steps 3 and 4, for
the continuity in time of the scalars of the energy and of `E₄`; question `bb-steps`).

## The idea

The continuity of `E₄` (`IsEnergyRegularOn`) needs, for `s` near `t`, the bounds
`|D(x)| ≤ ε x₁ |x|²` and `|∇D(x)| ≤ ε |x|²` on the quadrant for the time differences
`D = W₁(s) - W₁(t)`. They follow from three inputs:

* the time regularity of the total solution that local well-posedness provides
  (`HasContinuousSpatialJetsOn`: the spatial derivatives of the vorticity up to order three and of
  the temperature up to order four are continuous in space and time), a conclusion of
  `WellPosedness`;
* a separated representation `F̂_m(τ) = ∑_k φ_{mk}(τ) G_{mk}` of the approximate solutions with
  `C³` spatial states (`FiniteRankData.SeparatedSolution`), so that
  `Ŵ₂(t) = ∑_{m,k} C_{mk}(t) G_{mk}` with continuous `C_{mk}(t) = ∫₀ᵗ a_m(r) φ_{mk}(t - r) dr`;
* the vanishing of the jets `∇ʲ W₁(t, 0) = 0`, `j ≤ 2`, as limits from the open upper
  half-plane: the dynamic part of Part I, Lemma 4.7, which is a hypothesis in this module.

On the quadrant `D` agrees with the `C³` function
`g = (A(s) - A(t)) - ∑_{m,k} (C_{mk}(s) - C_{mk}(t)) G_{mk}`, `A(t) = (ω_tot, ∂ₓθ_tot, ∂_yθ_tot)(t)`
(the profile cancels). The jets of `g` of order at most two vanish at the origin, `g` vanishes on
the axis by the symmetry of the solution and of the modes, and its third derivative is small on a
ball for `s` near `t`. The Taylor expansion of `g` at the origin
(`abs_le_and_norm_fderiv_le_of_vanishing`) gives the bounds on the ball, and beyond the common
radius `D = 0` (`finiteRankRemainder_sub_eq_zero`).

The second-order jets of `W` at the origin are continuous in time for two reasons. Along the
split the second-order jets of `W₁(t)` vanish, so those of `W(t) = W₁(t) + Ŵ₂(t)` are the jets
`∑_{m,k} C_{mk}(t) ∂ₐ∂_b G_{mk}(0)` of `Ŵ₂(t)`. Without the split, `W(t) = A(t) - W̄` on the open
upper half-plane: the second derivatives of `A(t)` at the origin are continuous in time by the
regularity of the solution, and the jets of the profile are constants, limits from the open
half-plane that exist because the profile is `C⁴` up to the boundary. The second argument does
not use `W₁`, so it serves the construction of the split.

## Main results

* `eventually_norm_sub_le_of_continuousOn`: a family continuous on `ℝ² × [0, t₀]` is uniformly
  close to its value at `t` on every ball, for times near `t` (all such families).
* `totalState`: the state `A(t) = (ω_tot, ∂ₓθ_tot, ∂_yθ_tot)(t)` of a solution, with ordinary
  derivatives (a definition).
* `FiniteRankData.SeparatedSolution.remainderCoeff`,
  `FiniteRankData.SeparatedSolution.remainderField`: the coefficients `C_{mk}(t)` and the
  combination `∑_{m,k} C_{mk}(t) G_{mk}` (definitions).
* `FiniteRankData.SeparatedSolution.duhamelSum_eq_sum_sigma`,
  `FiniteRankData.SeparatedSolution.duhamelSum_component_eq`: the Duhamel sum of the modes is
  this combination (all separated representations, all coefficient functions continuous on
  `[0, t]`).
* `differentiableOn_finiteRankRemainder`: the components of `W₁(t)` are differentiable on the
  quadrant, the field `differentiableOn` of `IsEnergyRegularOn` (all splits `W₁ = W - Ŵ₂` on
  `[0, t₀]` of solutions with `C³` vorticity and `C⁴` temperature slices, all profiles with
  `P.Spec`, all separated representations with `C³` spatial states).
* `eventually_finiteRankRemainder_sub_le`: the near-field bounds, the field `sub_le` of
  `IsEnergyRegularOn` (all such splits with the three inputs above, the symmetry and a common
  support radius of the solution, and modes that vanish outside a box and on the axis).
* `continuousOn_originLimit_perturbation`: the second-order origin jets of `W(t)` are those of
  `Ŵ₂(t)`, hence continuous in time (all such splits with vanishing jets of `W₁`).
* `continuousOn_energy₄_of_separatedSolution`: the continuity of `E₄` on `[0, t₀]` (the scope of
  the near-field bounds, for solutions on their life span).
* `exists_tendsto_partialDeriv_partialDeriv`,
  `exists_tendsto_partialDeriv_partialDeriv_partialDeriv`: the second derivatives of a function
  `C²` up to the boundary, and the third derivatives of a function `C³` up to the boundary, have
  limits at the origin from the open upper half-plane (all such functions).
* `continuousOn_jets_perturbation`: the jets `ω_xy(t, 0)`, `η_xy(t, 0)`, `ξ_xx(t, 0)` of the
  perturbation are continuous in time (all profiles with `P.Spec`, all solutions with `C³`
  vorticity and `C⁴` temperature slices and `HasContinuousSpatialJetsOn`).
* `admitsSplitOn_perturbation_of_jets`: `FiniteRankData.AdmitsSplitOn` for the perturbation on
  `[0, t₀]`, given the continuity of the velocity functionals (all such solutions on their life
  span with odd vorticity and a common support radius, all separated representations of the
  vorticities of the modes).

## Relations

The structure `IsEnergyRegularOn` and the Taylor bounds `abs_le_and_norm_fderiv_le_of_vanishing`
are from `Analysis/EnergyContinuity.lean`. The time regularity `HasContinuousSpatialJetsOn` is a
conclusion of `WellPosedness` (`Interfaces/WellPosedness.lean`). The Duhamel integral of a mode
as a combination of its spatial states is `FiniteRankData.SeparatedSolution.duhamel_eq`
(`FiniteRank/Operator.lean`), the continuity of the coefficients `C_{mk}` is
`FiniteRankData.continuousOn_integral_mul_kernel` (`FiniteRank/Split.lean`), and the far field
is `finiteRankRemainder_sub_eq_zero` (`FiniteRank/Regularity.lean`).
`continuousOn_energy₄_of_separatedSolution` is `continuousOn_energy₄_of_solution`, and
`admitsSplitOn_perturbation_of_jets` is `admitsSplitOn_perturbation` (both in
`FiniteRank/WellPosedSplit.lean`), with their hypotheses on `W₁` and on the jets proved here.

Later modules use the results as follows. `FiniteRank/JetEvolution.lean` proves the vanishing of
the jets of `W₁` (`tendsto_iteratedFDeriv_finiteRankRemainder`) and so removes this hypothesis
from the continuity of `E₄` (`continuousOn_energy₄_of_normalizedSolution`), which the bootstrap
uses (`SplitHistory.IsSplit.continuousOn_energy`, `Stability/FiniteRankStability.lean`).
`Stability/StrainComponents.lean` uses `differentiableOn_finiteRankRemainder`,
`eventually_finiteRankRemainder_sub_le` and `continuousOn_originLimit_perturbation` for the
continuity in time of the scalars of `E₄` (`SplitHistory.IsSplit.continuousOn_scalarFunctional`).
`Stability/FiniteRankStability.lean` builds the split of an admissible history from
`admitsSplitOn_perturbation_of_jets` (`IsAdmissibleHistory.exists_isSplit`,
`IsAdmissibleHistory.exists_globalSplit`). The combination `remainderField`, with
`duhamelSum_component_eq`, is the form of `Ŵ₂` in `FiniteRank/JetEvolution.lean`,
`FiniteRank/RemainderBound.lean`, `Stability/SplitState.lean`, `Stability/SplitEvolution.lean`,
`Stability/RemainderTendency.lean` and `Stability/StrainRegularity.lean`; most of them also use
`totalState`. `Stability/VelocityFunctionals.lean` uses
`eventually_norm_sub_le_of_continuousOn`. For 3D Euler,
`EulerBlowup/Boundary/Stability/EnergyRegularity.lean` uses the combination and the lemma on
continuous families, and `EulerBlowup/Boundary/Stability/SplitConstruction.lean` uses
`duhamelSum_eq_sum_sigma` and the lemmas on the jets of a solution at the origin.

## What stays open

The vanishing of the jets `∇ʲ W₁(t, 0)`, `j ≤ 2`, is a hypothesis of the near-field bounds, of
the continuity of the jets along the split and of the continuity of `E₄`; it is proved in
`FiniteRank/JetEvolution.lean` (`tendsto_iteratedFDeriv_finiteRankRemainder`). The continuity
in time of the velocity functionals `aᵢ(ω(t))` is a hypothesis of
`admitsSplitOn_perturbation_of_jets`; it is proved in `Stability/VelocityFunctionals.lean`
(`IsAdmissibleHistory.continuousOn_functional`). The separated representation of the modes with
`C³` spatial states, their support in a box and their vanishing on the axis are hypotheses,
which the bundle provides (`FiniteRankData.Spec.separated`, `SpaceTimeSpec.support`,
`SpaceTimeSpec.odd`, `SpaceTimeSpec.even`). The regularity of the solution is a hypothesis; it
is a conclusion of `WellPosedness`, which is proved in `WellPosedness/Uniqueness.lean`
(`wellPosedness`).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory PDE.Common IncompressibleFlow
open scoped ENNReal Topology

open PDE (partialDeriv_add partialDeriv_neg partialDeriv_sub)

open IncompressibleFlow (uniqueDiffOn_closedUpper)
namespace Boussinesq.BoundaryBlowup

open FrozenProfile (closedUpperHalfPlane_mem_nhds_of_mem)

open HalfPlane (lifeSpan)

/-- A family continuous on `ℝ² × [0, t₀]` is uniformly close to its value at `t` on every ball,
for times near `t`: for every radius `ρ` and every `ε > 0`, `‖G(z, s) - G(z, t)‖ ≤ ε` for all
`|z| ≤ ρ` once `s ∈ [0, t₀]` is near `t`. It turns the continuity in space and time of the
derivatives of a solution into small time differences on a ball. Proof: `G` is uniformly
continuous on the compact set `{|z| ≤ ρ} × [0, t₀]`. -/
theorem eventually_norm_sub_le_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    {G : ℝ^2 × ℝ → F} {t₀ : ℝ} (hG : ContinuousOn G (univ ×ˢ Icc 0 t₀)) (ρ : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 t₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[Icc 0 t₀] t, ∀ z ∈ Metric.closedBall (0 : ℝ^2) ρ, ‖G (z, s) - G (z, t)‖ ≤ ε := by
  set K := Metric.closedBall (0 : ℝ^2) ρ ×ˢ Icc 0 t₀
  have hK : IsCompact K := (isCompact_closedBall 0 ρ).prod isCompact_Icc
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hG.mono fun p hp ↦ ⟨mem_univ _, hp.2⟩)) ε hε
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)]
    with s hs hsδ z hz
  have hd : dist (z, s) (z, t) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hsδ
  have := hu (z, s) ⟨hz, hs⟩ (z, t) ⟨hz, ht⟩ hd
  rw [dist_eq_norm] at this
  exact this.le

/-- The origin is a limit point of the quadrant. -/
theorem nhdsWithin_quadrant_neBot : (𝓝[quadrant] (0 : ℝ^2)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨EuclideanSpace.single 0 (ε / 4) + EuclideanSpace.single 1 (ε / 4), ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> simp <;> linarith
  · rw [dist_zero_left]
    calc ‖EuclideanSpace.single (0 : Fin 2) (ε / 4) + EuclideanSpace.single 1 (ε / 4)‖
        ≤ ‖EuclideanSpace.single (0 : Fin 2) (ε / 4)‖ +
            ‖EuclideanSpace.single (1 : Fin 2) (ε / 4)‖ := norm_add_le _ _
      _ = ε / 2 := by
          rw [PiLp.norm_single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
          ring
      _ < ε := by linarith

/-- The total state `A(t) = (ω_tot(t), ∂ₓθ_tot(t), ∂_yθ_tot(t))` of a solution, with ordinary
derivatives: the fields of a solution are smooth on the whole plane, and the components of the
state are then smooth there too. (`PerturbationState.ofScalars` takes the derivatives within the
closed upper half-plane, where it agrees with this state for differentiable fields.) -/
abbrev totalState (sol : VorticityStreamFields) (t : ℝ) : PerturbationState :=
  ⟨fun y ↦ sol.vorticity y t, ∂[(0 : Fin 2)] (fun y ↦ sol.temperature y t),
    ∂[(1 : Fin 2)] (fun y ↦ sol.temperature y t)⟩

/-- On the open upper half-plane the perturbation is the total state minus the profile,
`W(t) = A(t) - W̄`, when the temperature is differentiable there. -/
theorem perturbation_component_eq_sub {P : FrozenProfile} (hP : P.Spec)
    {sol : VorticityStreamFields} {t : ℝ} (hθ : Differentiable ℝ fun y ↦ sol.temperature y t)
    {y : ℝ^2} (hy : y ∈ upperHalfPlane) (j : Fin 3) :
    (perturbation P sol t).component j y =
      (totalState sol t).component j y - P.state.component j y := by
  have hθbar : DifferentiableAt ℝ P.temperature y :=
    (hP.temperature_regular.contDiffOn.contDiffAt (closedUpperHalfPlane_mem_nhds_of_mem hy))
      |>.differentiableAt (by norm_num)
  fin_cases j
  · rfl
  · change (PerturbationState.ofScalars _ _).eta y =
      (∂[(0 : Fin 2)] fun y ↦ sol.temperature y t) y - P.state.eta y
    rw [PerturbationState.ofScalars_eta_eqOn _ _ hy, P.state_eta_eqOn hy]
    exact partialDeriv_sub (hθ y) hθbar
  · change (PerturbationState.ofScalars _ _).xi y =
      (∂[(1 : Fin 2)] fun y ↦ sol.temperature y t) y - P.state.xi y
    rw [PerturbationState.ofScalars_xi_eqOn _ _ hy, P.state_xi_eqOn hy]
    exact partialDeriv_sub (hθ y) hθbar

/-- The profile state is `C³` near every point of the open upper half-plane. -/
theorem contDiffAt_state_component {P : FrozenProfile} (hP : P.Spec) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) (j : Fin 3) : ContDiffAt ℝ 3 (P.state.component j) y := by
  have hω := hP.vorticity_regular.contDiffOn.contDiffAt (closedUpperHalfPlane_mem_nhds_of_mem hy)
  have hθ := hP.temperature_regular.contDiffOn.contDiffAt (closedUpperHalfPlane_mem_nhds_of_mem hy)
  fin_cases j
  · exact hω.of_le (by norm_num)
  · exact (hθ.partialDeriv (k := 3) 0 (by norm_num)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hy) P.state_eta_eqOn)
  · exact (hθ.partialDeriv (k := 3) 1 (by norm_num)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hy) P.state_xi_eqOn)

/-- The total state is `C³` when the vorticity is `C³` and the temperature `C⁴`. -/
theorem contDiff_totalState_component {sol : VorticityStreamFields} {t : ℝ}
    (hω : ContDiff ℝ 3 fun y ↦ sol.vorticity y t) (hθ : ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (j : Fin 3) : ContDiff ℝ 3 ((totalState sol t).component j) := by
  fin_cases j
  · exact hω
  · exact hθ.partialDeriv 0
  · exact hθ.partialDeriv 1

/-- The third derivative of the total state at two times differs by at most the differences of
the third derivative of the vorticity and of the fourth derivative of the temperature. -/
theorem norm_iteratedFDeriv_totalState_sub_le {sol : VorticityStreamFields} {s t : ℝ}
    (hθs : ContDiff ℝ 4 fun y ↦ sol.temperature y s)
    (hθt : ContDiff ℝ 4 fun y ↦ sol.temperature y t) (i : Fin 3) (z : ℝ^2) :
    ‖iteratedFDeriv ℝ 3 ((totalState sol s).component i) z -
        iteratedFDeriv ℝ 3 ((totalState sol t).component i) z‖ ≤
      max ‖iteratedFDeriv ℝ 3 (fun y ↦ sol.vorticity y s) z -
          iteratedFDeriv ℝ 3 (fun y ↦ sol.vorticity y t) z‖
        ‖iteratedFDeriv ℝ 4 (fun y ↦ sol.temperature y s) z -
          iteratedFDeriv ℝ 4 (fun y ↦ sol.temperature y t) z‖ := by
  have key : ∀ k : Fin 2,
      ‖iteratedFDeriv ℝ 3 (∂[k] fun y ↦ sol.temperature y s) z -
          iteratedFDeriv ℝ 3 (∂[k] fun y ↦ sol.temperature y t) z‖ ≤
        ‖iteratedFDeriv ℝ 4 (fun y ↦ sol.temperature y s) z -
          iteratedFDeriv ℝ 4 (fun y ↦ sol.temperature y t) z‖ := by
    intro k
    have hsub : (∂[k] fun y ↦ sol.temperature y s - sol.temperature y t) =
        fun y ↦ (∂[k] fun y ↦ sol.temperature y s) y - (∂[k] fun y ↦ sol.temperature y t) y :=
      funext fun y ↦ partialDeriv_sub ((hθs.differentiable (by norm_num)) y)
        ((hθt.differentiable (by norm_num)) y)
    rw [← fun_iteratedFDeriv_sub_apply (hθs.partialDeriv k).contDiffAt
      (hθt.partialDeriv k).contDiffAt, ← hsub,
      ← fun_iteratedFDeriv_sub_apply hθs.contDiffAt hθt.contDiffAt]
    exact norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (hθs.sub hθt).contDiffAt k
  fin_cases i
  · exact le_max_left _ _
  · exact (key 0).trans (le_max_right _ _)
  · exact (key 1).trans (le_max_right _ _)

/-- A continuous function vanishing on the open half-axis `{x₁ = 0, x₂ > 0}` vanishes on the
closed one. -/
private theorem eq_zero_on_axis_of_continuous {f : ℝ^2 → ℝ} (hf : Continuous f)
    (h : ∀ q : ℝ^2, q 0 = 0 → 0 < q 1 → f q = 0) {p : ℝ^2} (hp0 : p 0 = 0) (hp1 : 0 ≤ p 1) :
    f p = 0 := by
  set A := {q : ℝ^2 | q 0 = 0 ∧ 0 < q 1}
  have hpA : p ∈ closure A := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨p + EuclideanSpace.single 1 (ε / 2), ⟨by simp [hp0], by simp; linarith⟩, ?_⟩
    rw [dist_self_add_right, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  exact (closure_minimal (fun q hq ↦ h q (And.left hq) (And.right hq))
    (isClosed_eq hf continuous_const)) hpA

/-- **The total state vanishes on the axis**: `ω_tot` is odd in `x₁`, so is `∂ₓθ_tot` (as `θ_tot`
is even), and `∂_yθ_tot = 0` there since `θ_tot` vanishes on the axis (Sym). -/
theorem totalState_component_eq_zero_of_axis {sol : VorticityStreamFields} {t : ℝ}
    (hθ : ContDiff ℝ 1 fun y ↦ sol.temperature y t)
    (hsym : IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    (j : Fin 3) {p : ℝ^2} (hp0 : p 0 = 0) (hp1 : 0 ≤ p 1) :
    (totalState sol t).component j p = 0 := by
  set θ := fun y ↦ sol.temperature y t
  have hθd : Differentiable ℝ θ := hθ.differentiable (by norm_num)
  have hcont : ∀ k : Fin 2, Continuous (∂[k] θ) := fun k ↦ (hθ.partialDeriv k).continuous
  -- the even derivative on the open half-axis
  have h₀ : ∀ q : ℝ^2, q 0 = 0 → 0 < q 1 → (∂[(0 : Fin 2)] θ) q = 0 := by
    intro q hq0 hq1
    have hfix : coordinateReflection (0 : Fin 2) q = q :=
      (coordinateReflection_eq_self_iff 0 q).2 hq0
    have hev : (fun y ↦ θ (coordinateReflection (0 : Fin 2) y)) =ᶠ[𝓝 q] θ := by
      filter_upwards [isOpen_upperHalfPlane.mem_nhds (show (0 : ℝ) < q 1 from hq1)] with y hy
      exact hsym.temperature_even y (le_of_lt hy)
    have hchain := partialDeriv_comp_coordinateReflection_same (0 : Fin 2) θ q
      (by rw [hfix]; exact hθd q)
    rw [(Filter.EventuallyEq.partialDeriv hev 0).eq_of_nhds, hfix] at hchain
    linarith
  -- the tangential derivative on the open half-axis
  have h₁ : ∀ q : ℝ^2, q 0 = 0 → 0 < q 1 → (∂[(1 : Fin 2)] θ) q = 0 := by
    intro q hq0 hq1
    set e : ℝ^2 := EuclideanSpace.single 1 1
    have hline : HasDerivAt (fun s : ℝ ↦ q + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
    have hd : HasDerivAt (fun s : ℝ ↦ θ (q + s • e)) ((∂[(1 : Fin 2)] θ) q) 0 := by
      have := (hθd (q + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      rw [zero_smul, add_zero] at this
      exact this
    have hzero : (fun s : ℝ ↦ θ (q + s • e)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds (show -q 1 < (0 : ℝ) by linarith)] with s hs
      refine hsym.temperature_axis _ (by simp [e, hq0]) ?_
      simp only [e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [mem_Ioi] at hs
      simp; linarith
    exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  fin_cases j
  · exact hsym.vorticity_odd.apply_eq_zero hp0 hp1
  · exact eq_zero_on_axis_of_continuous (hcont 0) h₀ hp0 hp1
  · exact eq_zero_on_axis_of_continuous (hcont 1) h₁ hp0 hp1

namespace FiniteRankData.SeparatedSolution

variable {D : FiniteRankData}

/-- The coefficient `C_{mk}(t) = ∫₀ᵗ a_m(r) φ_{mk}(t - r) dr` of the spatial state `G_{mk}` in the
Duhamel sum `∑_m ∫₀ᵗ a_m(r) F̂_m(t - r) dr` of the coefficient functions `a`. -/
def remainderCoeff (R : D.SeparatedSolution) (a : D.Mode → ℝ → ℝ) (m : D.Mode)
    (k : Fin (R.size m)) (t : ℝ) : ℝ :=
  ∫ r in 0..t, a m r * R.coeff m k (t - r)

/-- The component `j` of the Duhamel sum `∑_{m,k} C_{mk}(t) G_{mk}` as a fixed finite
combination. -/
def remainderField (R : D.SeparatedSolution) (a : D.Mode → ℝ → ℝ) (t : ℝ) (j : Fin 3) :
    ℝ^2 → ℝ :=
  fun x ↦ ∑ m, ∑ k, R.remainderCoeff a m k t * (R.field m k).component j x

/-- **The Duhamel sum as a finite combination of the spatial states** of a separated
representation, over the pairs `n = (m, k)`: `∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds = ∑_n C_n(t) G_n` for
coefficient functions continuous on `[0, t]`. So the finite-rank part depends on time only
through finitely many scalar functions `C_n`. Proof: the same identity for each mode
(`duhamel_eq`), summed over the modes. -/
theorem duhamelSum_eq_sum_sigma (R : D.SeparatedSolution) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    D.duhamelSum a t =
      ∑ n : (Σ m, Fin (R.size m)), R.remainderCoeff a n.1 n.2 t • R.field n.1 n.2 := by
  rw [FiniteRankData.duhamelSum, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun m _ ↦ R.duhamel_eq ht (ha m) m

/-- **The components of the Duhamel sum are the fixed finite combinations** `remainderField` for
coefficient functions continuous on `[0, t]`; with the coefficients of a split this is `Ŵ₂(t)`.
The modules on the split use this form of `Ŵ₂` for its regularity, its derivatives and its
dependence on time. Proof: `duhamelSum_eq_sum_sigma`, component by component. -/
theorem duhamelSum_component_eq (R : D.SeparatedSolution) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (ha : ∀ m, ContinuousOn (a m) (Icc 0 t)) (j : Fin 3) :
    (D.duhamelSum a t).component j = R.remainderField a t j := by
  funext x
  simp only [remainderField]
  rw [R.duhamelSum_eq_sum_sigma ht ha, PerturbationState.sum_component, Finset.sum_apply,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul]

/-- The combination of `C³` spatial states is `C³`. -/
theorem contDiff_remainderField (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) (a : D.Mode → ℝ → ℝ) (t : ℝ)
    (j : Fin 3) :
    ContDiff ℝ 3 (R.remainderField a t j) :=
  ContDiff.sum fun m _ ↦ ContDiff.sum fun k _ ↦ contDiff_const.mul (hfield m k j)

/-- The derivatives of the Duhamel sum of order at most three are the combinations of those of
the spatial states. -/
theorem iteratedFDeriv_remainderField (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) (a : D.Mode → ℝ → ℝ) (t : ℝ)
    (j : Fin 3) {n : ℕ} (hn : n ≤ 3) (z : ℝ^2) :
    iteratedFDeriv ℝ n (R.remainderField a t j) z =
      ∑ m, ∑ k, R.remainderCoeff a m k t • iteratedFDeriv ℝ n ((R.field m k).component j) z := by
  have hf : ∀ m k, ContDiff ℝ n ((R.field m k).component j) := fun m k ↦
    (hfield m k j).of_le (by exact_mod_cast hn)
  change iteratedFDeriv ℝ n (fun x ↦ ∑ m, ∑ k, R.remainderCoeff a m k t *
    (R.field m k).component j x) z = _
  rw [iteratedFDeriv_fun_sum_apply fun m _ ↦
    (ContDiff.sum fun k _ ↦ contDiff_const.mul (hf m k)).contDiffAt]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedFDeriv_fun_sum_apply fun k _ ↦ (contDiff_const.mul (hf m k)).contDiffAt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [← smul_eq_mul]
  exact iteratedFDeriv_const_smul_apply' (hf m k).contDiffAt

/-- The coefficients `C_{mk}` are continuous on `[0, t₀]` when the coefficient functions are. -/
theorem continuousOn_remainderCoeff (R : D.SeparatedSolution) {a : D.Mode → ℝ → ℝ} {t₀ : ℝ}
    (ha : ∀ m, ContinuousOn (a m) (Icc 0 t₀)) (m : D.Mode) (k : Fin (R.size m)) :
    ContinuousOn (R.remainderCoeff a m k) (Icc 0 t₀) :=
  continuousOn_integral_mul_kernel (R.aestronglyMeasurable_coeff m k t₀)
    (R.bounded_coeff m k t₀) (ha m)

end FiniteRankData.SeparatedSolution

/-! ### The near field of `W₁` -/

section Remainder

variable {P : FrozenProfile} {D : FiniteRankData} {sol : VorticityStreamFields}
  {W₁ : ℝ → PerturbationState} {t₀ : ℝ}

/-- On the open upper half-plane, `W₁(t) = A(t) - W̄ - Ŵ₂(t)` with `Ŵ₂(t)` the combination of the
spatial states of a separated representation. -/
theorem finiteRankRemainder_component_eq (hP : P.Spec) (R : D.SeparatedSolution)
    (hθ : ∀ t ∈ Icc 0 t₀, Differentiable ℝ fun y ↦ sol.temperature y t)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀))
    {t : ℝ} (ht : t ∈ Icc 0 t₀) (i : Fin 3) {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
    (W₁ t).component i y = (totalState sol t).component i y - P.state.component i y -
      R.remainderField (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t i y := by
  rw [hsplit t ht, PerturbationState.sub_component, Pi.sub_apply,
    perturbation_component_eq_sub hP (hθ t ht) hy i, finiteRankPart,
    R.duhamelSum_component_eq ht.1 (fun m ↦ (hc m).mono (Icc_subset_Icc_right ht.2)) i]

/-- The components of `W₁(t)` are `C³` near every point of the open upper half-plane. -/
theorem contDiffAt_finiteRankRemainder (hP : P.Spec) (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀))
    {t : ℝ} (ht : t ∈ Icc 0 t₀) (i : Fin 3) {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
    ContDiffAt ℝ 3 ((W₁ t).component i) y := by
  have hev : (W₁ t).component i =ᶠ[𝓝 y] fun z ↦ (totalState sol t).component i z -
      P.state.component i z -
        R.remainderField (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t i z := by
    filter_upwards [isOpen_upperHalfPlane.mem_nhds hy] with z hz using
      finiteRankRemainder_component_eq hP R
        (fun τ hτ ↦ (hθ τ hτ).differentiable (by norm_num)) hsplit hc ht i hz
  exact ((((contDiff_totalState_component (hω t ht) (hθ t ht) i).contDiffAt).sub
    (contDiffAt_state_component hP hy i)).sub
      (R.contDiff_remainderField hfield _ t i).contDiffAt).congr_of_eventuallyEq hev

/-- **The components of `W₁(t)` are differentiable on the quadrant** (the field
`differentiableOn` of `IsEnergyRegularOn`), for a split `W₁ = W - Ŵ₂` on `[0, t₀]` of a solution
with `C³` vorticity and `C⁴` temperature slices and modes with `C³` spatial states. It is one of
the hypotheses of the continuity of `E₄` and of its scalars. Proof: on the open upper half-plane
`W₁(t) = A(t) - W̄ - Ŵ₂(t)`, and each of the three terms is `C³` near every point there
(`contDiffAt_finiteRankRemainder`). -/
theorem differentiableOn_finiteRankRemainder (hP : P.Spec) (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀)) :
    ∀ t ∈ Icc 0 t₀, ∀ i, DifferentiableOn ℝ ((W₁ t).component i) quadrant :=
  fun t ht i y hy ↦ ((contDiffAt_finiteRankRemainder hP R hfield hω hθ hsplit hc ht i
    (show y ∈ upperHalfPlane from hy.2)).differentiableAt (by norm_num)).differentiableWithinAt

/-- **The near-field bounds of the time differences of `W₁`** (the field `sub_le` of
`IsEnergyRegularOn`): for `s` near `t` in `[0, t₀]`, `|D(x)| ≤ ε x₁ |x|²` and
`|∇D(x)| ≤ ε |x|²` on the quadrant for `D = W₁(s) - W₁(t)`. The inputs are the continuity in
time of the top spatial derivatives of the solution, a separated representation of the modes
with `C³` spatial states vanishing on the axis, the symmetry and the common support radius `ρ` of
the solution, and the vanishing of the jets `∇ʲ W₁(t, 0)`, `j ≤ 2`, as limits from the
open upper half-plane (Part I, Lemma 4.7). With these bounds the weighted norms of `D` are small
although the weights are singular at the origin and on the axis. Proof: on the quadrant `D`
agrees with a `C³` function whose jets of order at most two vanish at the origin, which vanishes
on the axis and whose third derivative is at most `ε` on a ball, so the Taylor bounds
`abs_le_and_norm_fderiv_le_of_vanishing` apply; beyond the ball `D = 0`. -/
theorem eventually_finiteRankRemainder_sub_le (hP : P.Spec) (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hjets : HasContinuousSpatialJetsOn sol (Icc 0 t₀))
    (hsym : ∀ t ∈ Icc 0 t₀,
      IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    {ρ L : ℝ}
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (hmode : ∀ m τ j (x : ℝ^2), 0 ≤ τ → 0 ≤ x 1 → (L < |x 0| ∨ L < x 1) →
      (D.solution m τ).component j x = 0)
    (haxis : ∀ m τ j (x : ℝ^2), 0 ≤ τ → x 0 = 0 → 0 ≤ x 1 → (D.solution m τ).component j x = 0)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀))
    (hjet : ∀ t ∈ Icc 0 t₀, ∀ i, ∀ j < 3,
      Tendsto (iteratedFDeriv ℝ j ((W₁ t).component i)) (𝓝[upperHalfPlane] 0) (𝓝 0)) :
    ∀ t ∈ Icc 0 t₀, ∀ ε > 0, ∀ᶠ s in 𝓝[Icc 0 t₀] t, ∀ i, ∀ x ∈ quadrant,
      |(W₁ s).component i x - (W₁ t).component i x| ≤ ε * (x 0 * ‖x‖ ^ 2) ∧
        ‖fderiv ℝ (fun y ↦ (W₁ s).component i y - (W₁ t).component i y) x‖ ≤ ε * ‖x‖ ^ 2 := by
  intro t ht ε hε
  set W := perturbation P sol
  set a : D.Mode → ℝ → ℝ := fun m s ↦ D.coefficient P (W₁ s) (W s) m
  set r := max ρ (2 * L)
  have hθd : ∀ τ ∈ Icc 0 t₀, Differentiable ℝ fun y ↦ sol.temperature y τ :=
    fun τ hτ ↦ (hθ τ hτ).differentiable (by norm_num)
  -- bounds of the third derivatives of the spatial states on the ball
  have hB : ∀ m (k : Fin (R.size m)) j, ∃ B, ∀ z ∈ Metric.closedBall (0 : ℝ^2) r,
      ‖iteratedFDeriv ℝ 3 ((R.field m k).component j) z‖ ≤ B := fun m k j ↦
    (isCompact_closedBall 0 r).exists_bound_of_continuousOn
      ((hfield m k j).continuous_iteratedFDeriv le_rfl).continuousOn
  choose B hB using hB
  set Btot := ∑ m, ∑ k, ∑ j, |B m k j|
  have hBtot : 0 ≤ Btot := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  set ε' := ε / (2 * (Btot + 1))
  have hε' : 0 < ε' := by positivity
  -- for `s` near `t` the coefficients `C_{mk}` change by at most `ε'`
  have hCev : ∀ᶠ s in 𝓝[Icc 0 t₀] t, ∀ m k,
      |R.remainderCoeff a m k s - R.remainderCoeff a m k t| ≤ ε' := by
    refine Filter.eventually_all.2 fun m ↦ Filter.eventually_all.2 fun k ↦ ?_
    filter_upwards [((R.continuousOn_remainderCoeff hc m k) t ht).tendsto
      (Metric.closedBall_mem_nhds _ hε')] with s hs
    rw [mem_preimage, Metric.mem_closedBall, Real.dist_eq] at hs
    exact hs
  -- and the top derivatives of the vorticity and of the temperature by at most `ε / 2` on the ball
  filter_upwards [hCev, eventually_norm_sub_le_of_continuousOn (hjets.vorticity 3 le_rfl) r ht
    (half_pos hε), eventually_norm_sub_le_of_continuousOn (hjets.temperature 4 le_rfl) r ht
      (half_pos hε),
    self_mem_nhdsWithin] with s hCs hωs hθs hsI i x hx
  by_cases hxr : r < ‖x‖
  · -- the far field: the difference vanishes near `x`
    have hzero : ∀ y ∈ quadrant, r < ‖y‖ →
        (W₁ s).component i y - (W₁ t).component i y = 0 := fun y hy hyr ↦ by
      rw [(finiteRankRemainder_sub_eq_zero hsupp hmode hsplit hsI ht hy.2 hyr).1 i, sub_self]
    have hev : (fun y ↦ (W₁ s).component i y - (W₁ t).component i y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      have hU : IsOpen {y : ℝ^2 | y ∈ quadrant ∧ r < ‖y‖} :=
        isOpen_quadrant.inter (isOpen_lt continuous_const continuous_norm)
      filter_upwards [hU.mem_nhds ⟨hx, hxr⟩] with y hy using hzero y hy.1 hy.2
    rw [hzero x hx hxr, abs_zero, hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv,
      norm_zero]
    have := hx.1
    exact ⟨by positivity, by positivity⟩
  push Not at hxr
  -- the `C³` representative of the difference
  set g : ℝ^2 → ℝ := fun z ↦ ((totalState sol s).component i z - R.remainderField a s i z) -
    ((totalState sol t).component i z - R.remainderField a t i z)
  have hgeq : ∀ y ∈ upperHalfPlane, (W₁ s).component i y - (W₁ t).component i y = g y :=
    fun y hy ↦ by
      rw [finiteRankRemainder_component_eq hP R hθd hsplit hc hsI i hy,
        finiteRankRemainder_component_eq hP R hθd hsplit hc ht i hy]
      ring
  have hAs := contDiff_totalState_component (hω s hsI) (hθ s hsI) i
  have hAt := contDiff_totalState_component (hω t ht) (hθ t ht) i
  have hFs := R.contDiff_remainderField hfield a s i
  have hFt := R.contDiff_remainderField hfield a t i
  have hgC : ContDiff ℝ 3 g := (hAs.sub hFs).sub (hAt.sub hFt)
  -- the jets of the representative vanish at the origin
  have h0 : ∀ j < 3, iteratedFDeriv ℝ j g 0 = 0 := by
    intro j hj
    have : (𝓝[quadrant] (0 : ℝ^2)).NeBot := nhdsWithin_quadrant_neBot
    have hT1 : Tendsto (iteratedFDeriv ℝ j g) (𝓝[quadrant] 0) (𝓝 (iteratedFDeriv ℝ j g 0)) :=
      ((hgC.continuous_iteratedFDeriv (by exact_mod_cast hj.le)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hT2 : Tendsto (iteratedFDeriv ℝ j g) (𝓝[quadrant] 0) (𝓝 0) := by
      have hQH : 𝓝[quadrant] (0 : ℝ^2) ≤ 𝓝[upperHalfPlane] 0 :=
        nhdsWithin_mono _ fun y hy ↦ hy.2
      have h := ((hjet s hsI i j hj).mono_left hQH).sub ((hjet t ht i j hj).mono_left hQH)
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hyH : y ∈ upperHalfPlane := hy.2
      have hev : (fun z ↦ (W₁ s).component i z - (W₁ t).component i z) =ᶠ[𝓝 y] g := by
        filter_upwards [isOpen_upperHalfPlane.mem_nhds hyH] with z hz using hgeq z hz
      rw [← (hev.iteratedFDeriv ℝ j).eq_of_nhds, fun_iteratedFDeriv_sub_apply
        ((contDiffAt_finiteRankRemainder hP R hfield hω hθ hsplit hc hsI i hyH).of_le
          (by exact_mod_cast hj.le))
        ((contDiffAt_finiteRankRemainder hP R hfield hω hθ hsplit hc ht i hyH).of_le
          (by exact_mod_cast hj.le))]
    exact tendsto_nhds_unique hT1 hT2
  -- the representative vanishes on the axis
  have haxisg : ∀ y : ℝ^2, y 0 = 0 → 0 ≤ y 1 → g y = 0 := by
    intro y hy0 hy1
    have hF : ∀ τ ∈ Icc 0 t₀, R.remainderField a τ i y = 0 := fun τ hτ ↦ by
      rw [← R.duhamelSum_component_eq hτ.1 (fun m ↦ (hc m).mono (Icc_subset_Icc_right hτ.2))]
      exact FiniteRankData.duhamelSum_component_eq_zero_of_forall hτ.1 i fun m τ' hτ' ↦
        haxis m τ' i y hτ' hy0 hy1
    simp only [g, hF s hsI, hF t ht,
      totalState_component_eq_zero_of_axis ((hθ s hsI).of_le (by norm_num)) (hsym s hsI) i hy0 hy1,
      totalState_component_eq_zero_of_axis ((hθ t ht).of_le (by norm_num)) (hsym t ht) i hy0 hy1,
      sub_self]
  -- the third derivative of the representative is small on the ball
  have hδ : ∀ z : ℝ^2, 0 ≤ z 0 → 0 ≤ z 1 → ‖z‖ ≤ r → ‖iteratedFDeriv ℝ 3 g z‖ ≤ ε := by
    intro z _ _ hzr
    have hz : z ∈ Metric.closedBall (0 : ℝ^2) r := mem_closedBall_zero_iff.2 hzr
    have hsplit3 : iteratedFDeriv ℝ 3 g z =
        (iteratedFDeriv ℝ 3 ((totalState sol s).component i) z -
          iteratedFDeriv ℝ 3 ((totalState sol t).component i) z) -
        (iteratedFDeriv ℝ 3 (R.remainderField a s i) z -
          iteratedFDeriv ℝ 3 (R.remainderField a t i) z) := by
      rw [fun_iteratedFDeriv_sub_apply (hAs.sub hFs).contDiffAt (hAt.sub hFt).contDiffAt,
        fun_iteratedFDeriv_sub_apply hAs.contDiffAt hFs.contDiffAt,
        fun_iteratedFDeriv_sub_apply hAt.contDiffAt hFt.contDiffAt]
      abel
    have hA : ‖iteratedFDeriv ℝ 3 ((totalState sol s).component i) z -
        iteratedFDeriv ℝ 3 ((totalState sol t).component i) z‖ ≤ ε / 2 :=
      (norm_iteratedFDeriv_totalState_sub_le (hθ s hsI) (hθ t ht) i z).trans
        (max_le (hωs z hz) (hθs z hz))
    have hF : ‖iteratedFDeriv ℝ 3 (R.remainderField a s i) z -
        iteratedFDeriv ℝ 3 (R.remainderField a t i) z‖ ≤ ε / 2 := by
      rw [R.iteratedFDeriv_remainderField hfield _ _ _ le_rfl,
        R.iteratedFDeriv_remainderField hfield _ _ _ le_rfl,
        ← Finset.sum_sub_distrib]
      calc ‖∑ m, ((∑ k, R.remainderCoeff a m k s •
              iteratedFDeriv ℝ 3 ((R.field m k).component i) z) -
            ∑ k, R.remainderCoeff a m k t •
              iteratedFDeriv ℝ 3 ((R.field m k).component i) z)‖
          ≤ ∑ m, ∑ k, ε' * |B m k i| := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
            rw [← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [← sub_smul, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hCs m k) ((hB m k i z hz).trans (le_abs_self _)) (norm_nonneg _)
              hε'.le
        _ ≤ ε' * Btot := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ hε'.le
            exact Finset.single_le_sum (f := fun j ↦ |B m k j|) (fun j _ ↦ abs_nonneg _)
              (Finset.mem_univ i)
        _ ≤ ε / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    rw [hsplit3]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hA hF
      _ = ε := by ring
  -- the Taylor bounds of the representative, which agrees with the difference near `x`
  obtain ⟨hval, hgrad⟩ := abs_le_and_norm_fderiv_le_of_vanishing hgC h0 haxisg hδ hx hxr
  have hev : (fun y ↦ (W₁ s).component i y - (W₁ t).component i y) =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_upperHalfPlane.mem_nhds (show x ∈ upperHalfPlane from hx.2)] with z hz
      using hgeq z hz
  refine ⟨?_, ?_⟩
  · rw [hgeq x hx.2]; exact hval
  · rw [hev.fderiv_eq]; exact hgrad

end Remainder

/-! ### The second-order jets of the full perturbation -/

/-- A mixed second partial derivative is the second derivative on two coordinate vectors. -/
theorem partialDeriv_partialDeriv_eq_iteratedFDeriv {f : ℝ^2 → ℝ} {y : ℝ^2}
    (hf : ContDiffAt ℝ 2 f y) (a b : Fin 2) :
    (∂[a] (∂[b] f)) y =
      iteratedFDeriv ℝ 2 f y ![EuclideanSpace.single a 1, EuclideanSpace.single b 1] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single b 1)) y
    (EuclideanSpace.single a 1) = _
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add]
  rfl

/-- A mixed second partial derivative is bounded by the second derivative. -/
theorem abs_partialDeriv_partialDeriv_le {f : ℝ^2 → ℝ} {y : ℝ^2} (hf : ContDiffAt ℝ 2 f y)
    (a b : Fin 2) : |(∂[a] (∂[b] f)) y| ≤ ‖iteratedFDeriv ℝ 2 f y‖ := by
  rw [partialDeriv_partialDeriv_eq_iteratedFDeriv hf, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 f y).le_opNorm _).trans (le_of_eq ?_)
  simp [Fin.prod_univ_two, PiLp.norm_single]

/-- **The origin jets of a sum.** If `f = g + h` on the open upper half-plane, `g` is `C²` there
with `∂ₐ∂_b g → L` at the origin, and `h` is `C²`, then the origin trace of `∂ₐ∂_b f` is
`L + ∂ₐ∂_b h(0)`. -/
theorem originLimit_partialDeriv_partialDeriv_add {f g h : ℝ^2 → ℝ} {L : ℝ} {a b : Fin 2}
    (hfgh : ∀ y ∈ upperHalfPlane, f y = g y + h y)
    (hg : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 2 g y)
    (hgL : Tendsto (∂[a] (∂[b] g)) (𝓝[upperHalfPlane] 0) (𝓝 L)) (hh : ContDiff ℝ 2 h) :
    originLimit (∂[a] (∂[b] f)) = L + (∂[a] (∂[b] h)) 0 := by
  have : (𝓝[upperHalfPlane] (0 : ℝ^2)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, upperHalfPlane, closure_coordinateUpperHalfSpace]
    simp
  have h1 : ContDiff ℝ 1 (∂[b] h) := hh.partialDeriv b (by norm_num)
  have hcont : Continuous (∂[a] (∂[b] h)) :=
    (h1.partialDeriv a (k := 0) (by norm_num)).continuous
  have hsum : ∀ y ∈ upperHalfPlane, (∂[a] (∂[b] f)) y = (∂[a] (∂[b] g)) y + (∂[a] (∂[b] h)) y := by
    intro y hy
    have hev : f =ᶠ[𝓝 y] fun z ↦ g z + h z := by
      filter_upwards [isOpen_upperHalfPlane.mem_nhds hy] with z hz using hfgh z hz
    have hev' : ∂[b] f =ᶠ[𝓝 y] fun z ↦ (∂[b] g) z + (∂[b] h) z := by
      filter_upwards [Filter.EventuallyEq.partialDeriv hev b,
        isOpen_upperHalfPlane.mem_nhds hy] with z hz hzH
      rw [hz]
      exact partialDeriv_add ((hg z hzH).differentiableAt (by norm_num))
        (hh.differentiable (by norm_num) z)
    rw [(Filter.EventuallyEq.partialDeriv hev' a).eq_of_nhds]
    exact partialDeriv_add (((hg y hy).partialDeriv b (k := 1) (by norm_num)).differentiableAt
      (by norm_num)) (h1.differentiable (by norm_num) y)
  have hlim : Tendsto (∂[a] (∂[b] f)) (𝓝[upperHalfPlane] 0) (𝓝 (L + (∂[a] (∂[b] h)) 0)) := by
    refine (hgL.add ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (hsum y hy).symm
  exact hlim.limUnder_eq

/-- **The origin jets of a sum with a vanishing part.** If `f = g + h` on the open upper
half-plane, `g` is `C²` there with second derivative tending to `0` at the origin, and `h` is
`C²`, then the origin trace of `∂ₐ∂_b f` is `∂ₐ∂_b h(0)`. -/
theorem originLimit_partialDeriv_partialDeriv_eq {f g h : ℝ^2 → ℝ}
    (hfgh : ∀ y ∈ upperHalfPlane, f y = g y + h y)
    (hg : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 2 g y)
    (hgjet : Tendsto (iteratedFDeriv ℝ 2 g) (𝓝[upperHalfPlane] 0) (𝓝 0)) (hh : ContDiff ℝ 2 h)
    (a b : Fin 2) : originLimit (∂[a] (∂[b] f)) = (∂[a] (∂[b] h)) 0 := by
  have hgto : Tendsto (∂[a] (∂[b] g)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hgjet.norm)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.norm_eq_abs]
    exact abs_partialDeriv_partialDeriv_le (hg y hy) a b
  rw [originLimit_partialDeriv_partialDeriv_add hfgh hg hgto hh, zero_add]

section Jets

variable {P : FrozenProfile} {D : FiniteRankData} {sol : VorticityStreamFields}
  {W₁ : ℝ → PerturbationState} {t₀ : ℝ}

/-- The full perturbation is `W(t) = W₁(t) + Ŵ₂(t)`, with `Ŵ₂(t)` the combination of the spatial
states of a separated representation. -/
theorem perturbation_component_eq_add (R : D.SeparatedSolution)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀))
    {t : ℝ} (ht : t ∈ Icc 0 t₀) (i : Fin 3) (y : ℝ^2) :
    (perturbation P sol t).component i y =
      (W₁ t).component i y + R.remainderField (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol
          s) m) t i y := by
  have h := congrArg (fun V : PerturbationState ↦ V.component i y) (hsplit t ht)
  simp only [PerturbationState.sub_component, Pi.sub_apply] at h
  rw [h, finiteRankPart,
    ← R.duhamelSum_component_eq ht.1 (fun m ↦ (hc m).mono (Icc_subset_Icc_right ht.2))]
  ring

/-- **The second-order origin jets of `W(t)` are those of `Ŵ₂(t)`** when the jets of `W₁(t)`
vanish from the open upper half-plane. -/
theorem originLimit_perturbation_eq (hP : P.Spec) (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀))
    (hjet : ∀ t ∈ Icc 0 t₀, ∀ i, ∀ j < 3,
      Tendsto (iteratedFDeriv ℝ j ((W₁ t).component i)) (𝓝[upperHalfPlane] 0) (𝓝 0))
    {t : ℝ} (ht : t ∈ Icc 0 t₀) (i : Fin 3) (a b : Fin 2) :
    originLimit (∂[a] (∂[b] ((perturbation P sol t).component i))) =
      (∂[a] (∂[b] (R.remainderField
        (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t i))) 0 :=
  originLimit_partialDeriv_partialDeriv_eq
    (fun y _ ↦ perturbation_component_eq_add R hsplit hc ht i y)
    (fun y hy ↦ (contDiffAt_finiteRankRemainder hP R hfield hω hθ hsplit hc ht i hy).of_le
      (by norm_num))
    (hjet t ht i 2 (by norm_num)) ((R.contDiff_remainderField hfield _ t i).of_le
      (by norm_num)) a b

/-- The second-order jets of the Duhamel sum at the origin are continuous in time for coefficient
functions continuous on `[0, t₀]`. -/
theorem continuousOn_partialDeriv_partialDeriv_remainderField (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j)) {c : D.Mode → ℝ → ℝ}
    (hc : ∀ m, ContinuousOn (c m) (Icc 0 t₀)) (i : Fin 3) (a b : Fin 2) :
    ContinuousOn (fun t ↦ (∂[a] (∂[b] (R.remainderField c t i))) 0) (Icc 0 t₀) := by
  set v : Fin 2 → ℝ^2 := ![EuclideanSpace.single a 1, EuclideanSpace.single b 1]
  have heq : (fun t ↦ (∂[a] (∂[b] (R.remainderField c t i))) 0) =
      fun t ↦ ∑ m, ∑ k, R.remainderCoeff c m k t *
        iteratedFDeriv ℝ 2 ((R.field m k).component i) 0 v := by
    funext t
    rw [partialDeriv_partialDeriv_eq_iteratedFDeriv
      ((R.contDiff_remainderField hfield _ t i).of_le (by norm_num)).contDiffAt,
      R.iteratedFDeriv_remainderField hfield _ _ _ (by norm_num)]
    simp [v]
  rw [heq]
  exact continuousOn_finsetSum _ fun m _ ↦ continuousOn_finsetSum _ fun k _ ↦
    (R.continuousOn_remainderCoeff hc m k).mul continuousOn_const

/-- **Continuity in time of the second-order jets of `W(t)`** (`∂ₐ∂_b W_i(t, 0)`, in
particular `ω_xy(t, 0)`, `η_xy(t, 0) = θ_xxy(t, 0)` and `ξ_xx(t, 0)`), for the split of a solution
with a separated representation and vanishing jets of `W₁`. The jets `ω_xy(t, 0)` and
`θ_xxy(t, 0)` are two of the scalars of `E₄`. Proof: the jets of `W(t)` are those of `Ŵ₂(t)`
(`originLimit_perturbation_eq`), a combination of fixed numbers with the coefficients
`C_{mk}(t)`, which are continuous. -/
theorem continuousOn_originLimit_perturbation (hP : P.Spec) (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀))
    (hjet : ∀ t ∈ Icc 0 t₀, ∀ i, ∀ j < 3,
      Tendsto (iteratedFDeriv ℝ j ((W₁ t).component i)) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (i : Fin 3) (a b : Fin 2) :
    ContinuousOn (fun t ↦ originLimit (∂[a] (∂[b] ((perturbation P sol t).component i))))
      (Icc 0 t₀) :=
  (continuousOn_partialDeriv_partialDeriv_remainderField R hfield hc i a b).congr
    fun _ ht ↦ originLimit_perturbation_eq hP R hfield hω hθ hsplit hc hjet ht i a b

end Jets

/-- The approximate space-time solutions vanish on the axis of the closed upper half-plane:
`ω̂`, `η̂` are odd in `x₁` and `ξ̂` vanishes there (Part I (4.22a)). -/
theorem SpaceTimeCertificates.solution_component_eq_zero_of_axis {P : FrozenProfile}
    {D : FiniteRankData} {strainDamping : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D strainDamping b) (m : D.Mode) {τ : ℝ} (j : Fin 3)
    {x : ℝ^2} (hτ : 0 ≤ τ) (hx0 : x 0 = 0) (hx1 : 0 ≤ x 1) :
    (D.solution m τ).component j x = 0 := by
  fin_cases j
  · exact (hb.odd m τ hτ).1.apply_eq_zero hx0 hx1
  · exact (hb.odd m τ hτ).2.apply_eq_zero hx0 hx1
  · exact (hb.even m τ hτ).2 x hx0 hx1

/-- **Continuity of `E₄` from local well-posedness, a separated representation and the jets of
`W₁`**. For a solution on its life span with `C³` vorticity and `C⁴`
temperature slices whose spatial derivatives are continuous in time
(`HasContinuousSpatialJetsOn`, a conclusion of `WellPosedness`), the symmetry and a
common support radius on `[0, t₀]`; modes with a separated representation by `C³` spatial states,
vanishing on the axis and outside the box `[-L, L] × [0, L]`; the split `W₁ = W - Ŵ₂` with
continuous coefficients on `[0, t₀]`; and the vanishing jets `∇ʲ W₁(t, 0) = 0`, `j ≤ 2` (Part I,
Lemma 4.7): the energy `t ↦ E₄(W₁(t), W(t))` is continuous on `[0, t₀]`, the continuity
hypothesis of `energy₄_lt_of_bootstrap_of_pos`. Proof: `continuousOn_energy₄_of_solution`, whose
hypotheses on `W₁` and on the jets of `W` are `differentiableOn_finiteRankRemainder`,
`eventually_finiteRankRemainder_sub_le` and `continuousOn_originLimit_perturbation`. -/
theorem continuousOn_energy₄_of_separatedSolution {P : FrozenProfile} (hP : P.Spec)
    {D : FiniteRankData} (R : D.SeparatedSolution)
    (hfield : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    {sol : VorticityStreamFields} {W₁ : ℝ → PerturbationState} {T : ℝ≥0∞} {t₀ ρ L : ℝ}
    (hreg : HasClassicalVorticityStreamRegularityOn sol (lifeSpan T))
    (ht₀ : t₀ ∈ lifeSpan T)
    (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hjets : HasContinuousSpatialJetsOn sol (Icc 0 t₀))
    (hsym : ∀ t ∈ Icc 0 t₀,
      IsSymmetricData (fun y ↦ sol.vorticity y t) (fun y ↦ sol.temperature y t))
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ →
      sol.vorticity x t = 0 ∧ sol.temperature x t = 0)
    (hmode : ∀ m τ j (x : ℝ^2), 0 ≤ τ → 0 ≤ x 1 → (L < |x 0| ∨ L < x 1) →
      (D.solution m τ).component j x = 0)
    (haxis : ∀ m τ j (x : ℝ^2), 0 ≤ τ → x 0 = 0 → 0 ≤ x 1 → (D.solution m τ).component j x = 0)
    (hsplit : ∀ t ∈ Icc 0 t₀,
      W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
      (Icc 0 t₀))
    (hjet : ∀ t ∈ Icc 0 t₀, ∀ i, ∀ j < 3,
      Tendsto (iteratedFDeriv ℝ j ((W₁ t).component i)) (𝓝[upperHalfPlane] 0) (𝓝 0)) :
    ContinuousOn (fun t ↦ energy₄ (W₁ t) (perturbation P sol t)) (Icc 0 t₀) :=
  continuousOn_energy₄_of_solution hP hreg ht₀ (fun t ht ↦ (hsym t ht).vorticity_odd) hsupp
    hmode hsplit (differentiableOn_finiteRankRemainder hP R hfield hω hθ hsplit hc)
    (eventually_finiteRankRemainder_sub_le hP R hfield hω hθ hjets hsym hsupp hmode haxis hsplit
      hc hjet)
    (continuousOn_originLimit_perturbation hP R hfield hω hθ hsplit hc hjet 1 0 1)
    (continuousOn_originLimit_perturbation hP R hfield hω hθ hsplit hc hjet 0 0 1)

/-! ### The second-order jets of a well-posed solution -/

/-- A partial derivative of a function `C^{k+1}` up to the boundary of the half-plane agrees on
the open half-plane with a function `C^k` up to the boundary (its derivative within the closed
half-plane). -/
theorem exists_contDiffOn_eqOn_partialDeriv {f : ℝ^2 → ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ (k + 1) f {x | 0 ≤ x 1}) (i : Fin 2) :
    ∃ g : ℝ^2 → ℝ, ContDiffOn ℝ k g {x | 0 ≤ x 1} ∧ EqOn (∂[i] f) g upperHalfPlane := by
  refine ⟨fun y ↦ fderivWithin ℝ f {x | 0 ≤ x 1} y (EuclideanSpace.single i 1),
    (hf.fderivWithin uniqueDiffOn_closedUpper le_rfl).clm_apply contDiffOn_const,
    fun y hy ↦ ?_⟩
  change fderiv ℝ f y (EuclideanSpace.single i 1) =
    fderivWithin ℝ f {x | 0 ≤ x 1} y (EuclideanSpace.single i 1)
  rw [fderivWithin_of_mem_nhds (closedUpperHalfPlane_mem_nhds_of_mem hy)]

/-- If `∂ᵢ f` agrees on the open half-plane with a function `C^{k+1}` up to the boundary, then
`∂ⱼ∂ᵢ f` agrees there with a function `C^k` up to the boundary. -/
theorem exists_contDiffOn_eqOn_partialDeriv_of_eqOn {f g : ℝ^2 → ℝ} {k : ℕ}
    (hg : ContDiffOn ℝ (k + 1) g {x | 0 ≤ x 1}) (hfg : EqOn f g upperHalfPlane) (j : Fin 2) :
    ∃ G : ℝ^2 → ℝ, ContDiffOn ℝ k G {x | 0 ≤ x 1} ∧ EqOn (∂[j] f) G upperHalfPlane := by
  obtain ⟨G, hG, hGeq⟩ := exists_contDiffOn_eqOn_partialDeriv hg j
  refine ⟨G, hG, fun y hy ↦ ?_⟩
  have hev : f =ᶠ[𝓝 y] g := by
    filter_upwards [isOpen_upperHalfPlane.mem_nhds hy] with z hz using hfg hz
  rw [(Filter.EventuallyEq.partialDeriv hev j).eq_of_nhds]
  exact hGeq hy

/-- A function continuous up to the boundary that agrees with `f` on the open half-plane gives the
origin limit of `f` from the open half-plane. -/
theorem tendsto_of_eqOn_continuousOn {f G : ℝ^2 → ℝ} (hG : ContinuousOn G {x | 0 ≤ x 1})
    (hfG : EqOn f G upperHalfPlane) : Tendsto f (𝓝[upperHalfPlane] 0) (𝓝 (G 0)) := by
  have hc : Tendsto G (𝓝[upperHalfPlane] 0) (𝓝 (G 0)) :=
    ((hG 0 (by simp)).mono (show upperHalfPlane ⊆ {x : ℝ^2 | 0 ≤ x 1} from
      fun y hy ↦ Set.mem_ofPred.2 (le_of_lt (show (0 : ℝ) < y 1 from hy)))).tendsto
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using (hfG hy).symm

/-- **The origin jets of the profile converge** (second order): `∂ₐ∂_b f` has a limit at the
origin from the open half-plane when `f` is `C²` up to the boundary. It is applied to the profile
vorticity: the jet `ω̄_xy(0)` is a limit that exists. Proof: on the open half-plane `∂ₐ∂_b f`
agrees with the second derivative within the closed half-plane, which is continuous up to the
boundary. -/
theorem exists_tendsto_partialDeriv_partialDeriv {f : ℝ^2 → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | 0 ≤ x 1}) (a b : Fin 2) :
    ∃ L, Tendsto (∂[a] (∂[b] f)) (𝓝[upperHalfPlane] 0) (𝓝 L) := by
  obtain ⟨g, hg, hgeq⟩ := exists_contDiffOn_eqOn_partialDeriv (k := 1) hf b
  obtain ⟨G, hG, hGeq⟩ := exists_contDiffOn_eqOn_partialDeriv_of_eqOn (k := 0) hg hgeq a
  exact ⟨G 0, tendsto_of_eqOn_continuousOn hG.continuousOn hGeq⟩

/-- **The origin jets of the profile converge** (third order): `∂ₐ∂_b∂_c f` has a limit at the
origin from the open half-plane when `f` is `C³` up to the boundary. It is applied to the profile
temperature: the second-order jets of `θ̄_x` and `θ̄_y` are limits that exist. Proof: as for the
second order, with one more derivative within the closed half-plane. -/
theorem exists_tendsto_partialDeriv_partialDeriv_partialDeriv {f : ℝ^2 → ℝ}
    (hf : ContDiffOn ℝ 3 f {x | 0 ≤ x 1}) (a b c : Fin 2) :
    ∃ L, Tendsto (∂[a] (∂[b] (∂[c] f))) (𝓝[upperHalfPlane] 0) (𝓝 L) := by
  obtain ⟨g, hg, hgeq⟩ := exists_contDiffOn_eqOn_partialDeriv (k := 2) hf c
  obtain ⟨g', hg', hgeq'⟩ := exists_contDiffOn_eqOn_partialDeriv_of_eqOn (k := 1) hg hgeq b
  obtain ⟨G, hG, hGeq⟩ := exists_contDiffOn_eqOn_partialDeriv_of_eqOn (k := 0) hg' hgeq' a
  exact ⟨G 0, tendsto_of_eqOn_continuousOn hG.continuousOn hGeq⟩

/-- The `m`-th derivatives of a partial derivative at two times differ by at most the
`(m + 1)`-th derivatives. -/
theorem norm_iteratedFDeriv_partialDeriv_sub_le {u v : ℝ^2 → ℝ} {m : ℕ}
    (hu : ContDiff ℝ (m + 1) u) (hv : ContDiff ℝ (m + 1) v) (c : Fin 2) (z : ℝ^2) :
    ‖iteratedFDeriv ℝ m (∂[c] u) z - iteratedFDeriv ℝ m (∂[c] v) z‖ ≤
      ‖iteratedFDeriv ℝ (m + 1) u z - iteratedFDeriv ℝ (m + 1) v z‖ := by
  have hsub : (∂[c] fun y ↦ u y - v y) = fun y ↦ (∂[c] u) y - (∂[c] v) y :=
    funext fun y ↦ partialDeriv_sub ((hu.differentiable (by simp)) y)
      ((hv.differentiable (by simp)) y)
  rw [← fun_iteratedFDeriv_sub_apply (hu.partialDeriv c).contDiffAt
    (hv.partialDeriv c).contDiffAt, ← hsub,
    ← fun_iteratedFDeriv_sub_apply hu.contDiffAt hv.contDiffAt]
  exact norm_iteratedFDeriv_partialDeriv_le_of_contDiffAt (hu.sub hv).contDiffAt c

section SolutionJets

variable {P : FrozenProfile} {sol : VorticityStreamFields} {I : Set ℝ}

/-- `t ↦ ∂ₐ∂_b u_t(0)` is continuous when the second derivatives of `u_t` at the origin are. -/
theorem continuousOn_partialDeriv_partialDeriv_zero {u : ℝ → ℝ^2 → ℝ}
    (hu : ∀ t ∈ I, ContDiff ℝ 2 (u t))
    (hcont : ContinuousOn (fun t ↦ iteratedFDeriv ℝ 2 (u t) 0) I) (a b : Fin 2) :
    ContinuousOn (fun t ↦ (∂[a] (∂[b] (u t))) 0) I := by
  have heq : EqOn (fun t ↦ (∂[a] (∂[b] (u t))) 0)
      (fun t ↦ iteratedFDeriv ℝ 2 (u t) 0 ![EuclideanSpace.single a 1,
        EuclideanSpace.single b 1]) I :=
    fun t ht ↦ partialDeriv_partialDeriv_eq_iteratedFDeriv (hu t ht).contDiffAt a b
  exact ((continuous_eval_const _).comp_continuousOn hcont).congr heq

/-- The origin traces of `∂ₐ∂_b f_t` for `f_t = u_t - v` on the open half-plane, with `u_t` `C²`
and continuous second-order jets in time, and `v` `C²` there with a jet limit at the origin, are
continuous in time. -/
theorem continuousOn_originLimit_of_sub {f u : ℝ → ℝ^2 → ℝ} {v : ℝ^2 → ℝ} {a b : Fin 2}
    (hf : ∀ t ∈ I, ∀ y ∈ upperHalfPlane, f t y = -v y + u t y)
    (hv : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 2 v y)
    (hL : ∃ L, Tendsto (∂[a] (∂[b] v)) (𝓝[upperHalfPlane] 0) (𝓝 L))
    (hu : ∀ t ∈ I, ContDiff ℝ 2 (u t)) (hcu : ContinuousOn (fun t ↦ (∂[a] (∂[b] (u t))) 0) I) :
    ContinuousOn (fun t ↦ originLimit (∂[a] (∂[b] (f t)))) I := by
  obtain ⟨L, hL⟩ := hL
  have hneg : ∂[a] (∂[b] fun y ↦ -v y) = fun y ↦ -(∂[a] (∂[b] v)) y := by
    have h1 : (∂[b] fun y ↦ -v y) = fun y ↦ -(∂[b] v) y := funext fun y ↦ partialDeriv_neg
    rw [h1]
    exact funext fun y ↦ partialDeriv_neg
  have hL' : Tendsto (∂[a] (∂[b] fun y ↦ -v y)) (𝓝[upperHalfPlane] 0) (𝓝 (-L)) := by
    rw [hneg]; exact hL.neg
  refine ((continuousOn_const (c := -L)).add hcu).congr fun t ht ↦ ?_
  exact originLimit_partialDeriv_partialDeriv_add (hf t ht) (fun y hy ↦ (hv y hy).neg) hL'
    (hu t ht)

/-- `t ↦ D²(∂_c θ_t)(0)` is continuous when `t ↦ D³θ_t(0)` is. -/
theorem continuousOn_iteratedFDeriv_two_partialDeriv
    (hθ : ∀ t ∈ I, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hjets : HasContinuousSpatialJetsOn sol I) (c : Fin 2) :
    ContinuousOn (fun t ↦ iteratedFDeriv ℝ 2 (∂[c] fun y ↦ sol.temperature y t) 0) I := by
  have hcont0 : Continuous fun t : ℝ ↦ ((0 : ℝ^2), t) := continuous_const.prodMk continuous_id
  have hmaps : MapsTo (fun t : ℝ ↦ ((0 : ℝ^2), t)) I (univ ×ˢ I) := fun t ht ↦ ⟨mem_univ _, ht⟩
  intro t ht
  have h3 : ContinuousWithinAt (fun s ↦ iteratedFDeriv ℝ 3 (fun y ↦ sol.temperature y s) 0)
      I t := ((hjets.temperature 3 (by norm_num)).comp hcont0.continuousOn hmaps) t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at h3 ⊢
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [norm_norm]
  exact norm_iteratedFDeriv_partialDeriv_sub_le (m := 2) ((hθ s hs).of_le (by norm_num))
    ((hθ t ht).of_le (by norm_num)) c 0

/-- **Continuity in time of `ω_xy(t, 0)`** for the full perturbation of a solution with `C³`
vorticity slices whose second spatial derivatives are continuous in `(x, t)`. -/
theorem continuousOn_mixedDerivAtOrigin_perturbation_omega (hP : P.Spec)
    (hω : ∀ t ∈ I, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hjets : HasContinuousSpatialJetsOn sol I) :
    ContinuousOn (fun t ↦ mixedDerivAtOrigin (perturbation P sol t).omega) I := by
  have hωbar := hP.vorticity_regular.contDiffOn
  have hcont0 : Continuous fun t : ℝ ↦ ((0 : ℝ^2), t) := continuous_const.prodMk continuous_id
  have hmaps : MapsTo (fun t : ℝ ↦ ((0 : ℝ^2), t)) I (univ ×ˢ I) := fun t ht ↦ ⟨mem_univ _, ht⟩
  have hω₂ := (hjets.vorticity 2 (by norm_num)).comp hcont0.continuousOn hmaps
  simp only [Function.comp_def] at hω₂
  have hu : ∀ t ∈ I, ContDiff ℝ 2 fun y ↦ sol.vorticity y t :=
    fun t ht ↦ (hω t ht).of_le (by norm_num)
  exact continuousOn_originLimit_of_sub (f := fun t ↦ (perturbation P sol t).omega)
    (u := fun t y ↦ sol.vorticity y t) (v := P.vorticity)
    (fun t _ y _ ↦ by rw [perturbation_omega_apply]; ring)
    (fun y hy ↦ (hωbar.contDiffAt (closedUpperHalfPlane_mem_nhds_of_mem hy)).of_le (by norm_num))
    (exists_tendsto_partialDeriv_partialDeriv (hωbar.of_le (by norm_num)) 0 1) hu
    (continuousOn_partialDeriv_partialDeriv_zero hu hω₂ 0 1)

/-- **Continuity in time of the temperature jets** `∂ₐ∂_b(∂_c θ)(t, 0)` of the full
perturbation (`η_xy(t, 0) = θ_xxy(t, 0)` and `ξ_xx(t, 0)`), for a solution with `C⁴`
temperature slices whose third spatial derivatives are continuous in `(x, t)`. -/
theorem continuousOn_originLimit_perturbation_temperature (hP : P.Spec)
    (hθ : ∀ t ∈ I, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hjets : HasContinuousSpatialJetsOn sol I) (c : Fin 2) (a b : Fin 2) :
    ContinuousOn (fun t ↦ originLimit (∂[a] (∂[b]
      ((perturbation P sol t).component (c.succ))))) I := by
  have hθbar := hP.temperature_regular.contDiffOn
  have hu : ∀ t ∈ I, ContDiff ℝ 2 (∂[c] fun y ↦ sol.temperature y t) :=
    fun t ht ↦ (hθ t ht).partialDeriv c (by norm_num)
  refine continuousOn_originLimit_of_sub (u := fun t ↦ ∂[c] fun y ↦ sol.temperature y t)
    (v := ∂[c] P.temperature) (fun t ht y hy ↦ ?_)
    (fun y hy ↦ (hθbar.contDiffAt (closedUpperHalfPlane_mem_nhds_of_mem hy)).partialDeriv c
      (by norm_num))
    (exists_tendsto_partialDeriv_partialDeriv_partialDeriv (hθbar.of_le (by norm_num)) a b c) hu
    (continuousOn_partialDeriv_partialDeriv_zero hu
      (continuousOn_iteratedFDeriv_two_partialDeriv hθ hjets c) a b)
  have htot : (totalState sol t).component c.succ = ∂[c] fun y ↦ sol.temperature y t := by
    fin_cases c <;> rfl
  have hstate : P.state.component c.succ y = (∂[c] P.temperature) y := by
    fin_cases c
    · exact P.state_eta_eqOn hy
    · exact P.state_xi_eqOn hy
  have := perturbation_component_eq_sub hP ((hθ t ht).differentiable (by norm_num)) hy c.succ
  rw [this, htot, hstate]
  ring

/-- **Continuity in time of the second-order origin jets of the full perturbation**
`ω_xy(t, 0)`, `η_xy(t, 0) = θ_xxy(t, 0)` and `ξ_xx(t, 0)`, the jets of the nonlinear functionals
of `AdmitsSplitOn`, for a solution with `C³` vorticity and `C⁴` temperature slices whose spatial
derivatives are continuous in `(x, t)`. The profile parts are constants: the origin jets of a
profile `C⁴` up to the boundary converge. The statement does not use the split, so it serves
its construction. Proof: on the open half-plane `W(t) = A(t) - W̄`; the jets of `A(t)` are
derivatives at the origin of the slices of the solution, continuous in time by
`HasContinuousSpatialJetsOn` (`continuousOn_originLimit_of_sub`). -/
theorem continuousOn_jets_perturbation (hP : P.Spec)
    (hω : ∀ t ∈ I, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ I, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hjets : HasContinuousSpatialJetsOn sol I) :
    ContinuousOn (fun t ↦ mixedDerivAtOrigin (perturbation P sol t).omega) I ∧
      ContinuousOn (fun t ↦ mixedDerivAtOrigin (perturbation P sol t).eta) I ∧
      ContinuousOn (fun t ↦ xxDerivAtOrigin (perturbation P sol t).xi) I :=
  ⟨continuousOn_mixedDerivAtOrigin_perturbation_omega hP hω hjets,
    continuousOn_originLimit_perturbation_temperature hP hθ hjets 0 0 1,
    continuousOn_originLimit_perturbation_temperature hP hθ hjets 1 0 0⟩

end SolutionJets

/-- Admissible data with `k ≥ 3` have `C³` vorticity. -/
theorem IsAdmissibleData.contDiff_vorticity {k : ℕ} {α : NNReal} {ω θ : ℝ^2 → ℝ}
    (h : IsAdmissibleData k α ω θ) (hk : 3 ≤ k) : ContDiff ℝ 3 ω :=
  h.vorticity_holder.1.of_le (by exact_mod_cast hk)

/-- Admissible data with `k ≥ 3` have `C⁴` temperature. -/
theorem IsAdmissibleData.contDiff_temperature {k : ℕ} {α : NNReal} {ω θ : ℝ^2 → ℝ}
    (h : IsAdmissibleData k α ω θ) (hk : 3 ≤ k) : ContDiff ℝ 4 θ :=
  h.temperature_holder.1.of_le (by exact_mod_cast (show 4 ≤ k + 1 by omega))

/-- **`AdmitsSplitOn` for a well-posed solution**: with a separated
representation of the vorticities of the modes, a solution on its life span whose slices are
`C³`/`C⁴` with spatial derivatives continuous in `(x, t)`, odd vorticity and a common support
radius on `[0, t₀]` admits the finite-rank split on `[0, t₀]` as soon as the velocity functionals
`aᵢ(ω(t))` are continuous in time. The strain functional, the integrability of `f_* ω(t)` and the
jets of the nonlinear functionals come from the solution. The split of an admissible history is
built from this statement (`IsAdmissibleHistory.exists_isSplit`). Proof:
`admitsSplitOn_perturbation`, with the continuity of the jets from
`continuousOn_jets_perturbation`. -/
theorem admitsSplitOn_perturbation_of_jets {P : FrozenProfile} (hP : P.Spec)
    {D : FiniteRankData} (R : D.SeparatedVorticity) {sol : VorticityStreamFields} {T : ℝ≥0∞}
    {t₀ ρ : ℝ} (hreg : HasClassicalVorticityStreamRegularityOn sol (lifeSpan T))
    (ht₀ : t₀ ∈ lifeSpan T) (hω : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 3 fun y ↦ sol.vorticity y t)
    (hθ : ∀ t ∈ Icc 0 t₀, ContDiff ℝ 4 fun y ↦ sol.temperature y t)
    (hjets : HasContinuousSpatialJetsOn sol (Icc 0 t₀))
    (hodd : ∀ t ∈ Icc 0 t₀, IsTangentiallyOdd fun x ↦ sol.vorticity x t)
    (hsupp : ∀ t ∈ Icc 0 t₀, ∀ x : ℝ^2, 0 ≤ x 1 → ρ < ‖x‖ → sol.vorticity x t = 0)
    (hvel : ∀ i, ContinuousOn (fun t ↦ D.approx.functional i (perturbation P sol t).omega)
      (Icc 0 t₀)) :
    D.AdmitsSplitOn P (perturbation P sol) (Icc 0 t₀) :=
  admitsSplitOn_perturbation hP R hreg ht₀ hodd hsupp hvel
    ((continuousOn_jets_perturbation hP hω hθ hjets).imp_right And.left)

end Boussinesq.BoundaryBlowup
