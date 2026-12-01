/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.FarField
public import PDE.Fluid.NavierStokes.Stationary.IsolatedPoint
import PDE.Analysis.Calculus.Gradient
import PDE.FDeriv.Calculus
import PDE.Spaces.Sobolev.Calculus.Differentiation.LocalSobolev

/-!
# The near field `U_near` of Hou, Wang and Yang

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.1, p. 10: "`P_c` [...]
decays sufficiently fast [...], ensuring `Ū - U_far = (1 - χ̃)Ū + ∇P_c ∈ H¹`. Then we decompose
`Ũ` into two components: `Ũ = U_near + U_far` (2.4). By Proposition 1 and (1.17), we know
`U ∈ H¹`, and thus `U_near = Ũ - U_far = Ū + U - U_far ∈ H¹`."

## Motivation

The exact profile `Ũ = Ū + U` is not square integrable. Is the part of it that the far field
`U_far` does not carry a finite-energy field? Yes: `U_near = Ũ - U_far` is a divergence-free
element of `H¹(ℝ³)³`. The whole regularity argument of Section 2.1 is run on `U_near`.

## The idea

`Ū - U_far = (1 - χ̃) Ū + ∇P_c`. Outside the ball of radius two this is `∇P_c`, which is
`O(|ξ|⁻³)` with gradient `O(|ξ|⁻⁴)`, so it is square integrable there with its derivatives.
Inside the ball of radius three it is an `H¹_loc` function, because `Ū` is one and `U_far` is
smooth. It is smooth away from the origin and its classical divergence vanishes there. A point
is removable for `H¹`, so the field is a divergence-free element of `H¹(ℝ³)³`. Adding the
correction `U ∈ H¹` of Proposition 1 gives `U_near`.

## Main results

* `exists_solenoidal_H1_sub_farField` (scope: all `Ū` that are smooth off the origin, in
  `H¹_loc` and divergence free in distributions): `Ū - U_far` is, almost everywhere, the
  representative of a divergence-free element of `H¹(ℝ³)³`.
* `exists_nearField` (scope: the same `Ū`, all divergence-free `U ∈ H¹(ℝ³)³`): equation (2.4),
  there is a divergence-free `u ∈ H¹(ℝ³)³` with `Ū + U = U_far + u` almost everywhere.

## Relations

Uses `NavierStokes.Stationary.exists_solenoidal_H1_of_contDiffOn` (a point is removable) and
`SobolevSpace.GraphSpace.IsLocallyWkpOn.memLp_partialDeriv_of_contDiffOn` (the classical
gradient of an `H¹_loc` function that is smooth off a point is locally square integrable).
Level 8 proves the same two statements for its own reference field and candidate,
`CandidateCoefficients.exists_solenoidal_H1_cartesianVelocity_sub_referenceField` and
`exists_exactProfile_ae_eq_referenceField_add`, from local Lipschitz bounds of the candidate.
Later modules take `u` with `divergenceCLM u = 0` and the weak profile equation of
`farField Ū + representative u` as their hypotheses on the near field.

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set SobolevSpace SobolevSpace.GraphSpace
open IncompressibleFlow (DistributionallyDivergenceFree)
open PDE.Analysis (HasSymbolDecay)
open scoped ContDiff Topology Gradient Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable {Ubar : ℝ^3 → ℝ^3}

/-- "`Ū - U_far = (1 - χ̃)Ū + ∇P_c ∈ H¹`" (p. 10): for `Ū` smooth away from the origin, in
`H¹_loc` and divergence free in the sense of distributions, the field `Ū - U_far` is almost
everywhere the representative of a divergence-free element of `H¹(ℝ³)³`. -/
theorem exists_solenoidal_H1_sub_farField (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ)
    (hloc : ∀ i : Fin 3, IsLocallyWkpOn 1 2 univ fun ξ ↦ Ubar ξ i)
    (hdiv : DistributionallyDivergenceFree Ubar) :
    ∃ w : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), Stationary.divergenceCLM w = 0 ∧
      Stationary.representative w =ᵐ[volume] fun ξ ↦ Ubar ξ - farField Ubar ξ := by
  set V : ℝ^3 → ℝ^3 := fun ξ ↦ Ubar ξ - farField Ubar ξ with hVdef
  set G : ℝ^3 → ℝ^3 := ∇ (farPotential Ubar) with hGdef
  have hWc := contDiff_farField hU
  have hGc : ContDiff ℝ ∞ G := PDE.Analysis.contDiff_top_gradient (contDiff_farPotential hU)
  have hGd : HasSymbolDecay (-3) G := (hasSymbolDecay_farPotential hU hdiv).gradient
  have hVs : ContDiffOn ℝ ∞ V {0}ᶜ := hU.sub hWc.contDiffOn
  -- Outside the ball of radius two the difference is `∇P_c`.
  have hout : ∀ ξ : ℝ^3, 2 < ‖ξ‖ → V ξ = G ξ := fun ξ hξ ↦ by
    simp only [hVdef, hGdef, farField, farCutoff_of_two_le_norm hξ.le, one_smul, sub_sub_cancel]
  have hopen : IsOpen {ξ : ℝ^3 | 2 < ‖ξ‖} := isOpen_lt continuous_const continuous_norm
  have hcompV : ∀ i, ContDiffOn ℝ 1 (fun ξ ↦ V ξ i) {0}ᶜ := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hVs).of_le (by simp)
  -- Each component is in `H¹_loc`: `Ū` is, and `U_far` is smooth.
  have hlocV : ∀ i, IsLocallyWkpOn 1 2 univ fun ξ ↦ V ξ i := fun i ↦ by
    have hsm : IsLocallyWkpOn 1 2 univ fun ξ ↦ -(farField Ubar ξ i) :=
      isLocallyWkpOn_of_contDiffOn isOpen_univ
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hWc).neg.of_le (by simp)).contDiffOn 2
    exact ((hloc i).add hsm).congr_ae (.of_forall fun ξ ↦ by
      simp [hVdef, sub_eq_add_neg])
  have hball : IsCompact (closure (Metric.ball (0 : ℝ^3) 3)) :=
    (isCompact_closedBall 0 3).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  -- A function square integrable on the ball of radius three that agrees outside the ball of
  -- radius two with a square-integrable function is square integrable.
  have hglue : ∀ {f g : ℝ^3 → ℝ}, MemLp f 2 (volume.restrict (Metric.ball 0 3)) →
      MemLp g 2 volume → (∀ ξ, 2 < ‖ξ‖ → f ξ = g ξ) → MemLp f 2 volume := by
    intro f g hf hg hfg
    classical
    have h := MemLp.piecewise (s := Metric.ball (0 : ℝ^3) 3)
      measurableSet_ball.nullMeasurableSet hf (hg.restrict _)
    refine h.ae_eq (.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Metric.ball (0 : ℝ^3) 3
    · rw [Set.piecewise_eq_of_mem _ _ _ hξ]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hξ]
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hξ
      exact (hfg ξ (by linarith)).symm
  have hG2 : ∀ i, MemLp (fun ξ ↦ G ξ i) 2 volume := fun i ↦ by
    have h := (hGd.memLp (μ := volume) (p := 2) hGc (by
      simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
      norm_num)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
    simpa only [EuclideanSpace.coe_proj, Function.comp_def] using h
  have hDG2 : ∀ i j, MemLp (PDE.partialDeriv j fun ξ ↦ G ξ i) 2 volume := fun i j ↦ by
    have hd : HasSymbolDecay (-3 - 1) (PDE.partialDeriv j fun ξ ↦ G ξ i) :=
      (hGd.clm_comp (EuclideanSpace.proj (𝕜 := ℝ) i)).partialDeriv j
    have hc : ContDiff ℝ ∞ (PDE.partialDeriv j fun ξ ↦ G ξ i) :=
      ContDiff.partialDeriv (k := ∞) ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hGc) j
    exact hd.memLp hc (by
      simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
      norm_num)
  have hV2 : ∀ i, MemLp (fun ξ ↦ V ξ i) 2 volume := fun i ↦
    hglue ((hlocV i).memLp Metric.isOpen_ball hball (subset_univ _)) (hG2 i)
      fun ξ hξ ↦ by rw [hout ξ hξ]
  have hD2 : ∀ i j, MemLp (PDE.partialDeriv j fun ξ ↦ V ξ i) 2 volume := fun i j ↦
    hglue ((hlocV i).memLp_partialDeriv_of_contDiffOn (hcompV i) j Metric.isOpen_ball hball)
      (hDG2 i j) fun ξ hξ ↦ by
        have hev : (fun y ↦ V y i) =ᶠ[𝓝 ξ] fun y ↦ G y i := by
          filter_upwards [hopen.mem_nhds hξ] with y hy
          rw [hout y hy]
        exact (Filter.EventuallyEq.partialDeriv hev j).eq_of_nhds
  -- Away from the origin both `Ū` and `U_far` are divergence free.
  have hdivV : ∀ x : ℝ^3, x ≠ 0 → PDE.divergence V x = 0 := fun x hx ↦ by
    have hUd : DifferentiableAt ℝ Ubar x :=
      (hU.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
    rw [hVdef, PDE.divergence_sub
      (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hUd)
      (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        (hWc.differentiable (by simp) x)),
      hdiv.divergence_eq_zero_of_contDiffOn isOpen_compl_singleton (hU.of_le (by simp)) hx,
      divergence_farField hU hdiv, sub_zero]
  obtain ⟨w, hw, hrep, -⟩ :=
    Stationary.exists_solenoidal_H1_of_contDiffOn (hVs.of_le (by simp)) hdivV hV2 hD2
  exact ⟨w, hw, hrep⟩

/-- **Equation (2.4)** (p. 10): `Ũ = U_near + U_far`. For every divergence-free
`U ∈ H¹(ℝ³)³`, the profile `Ũ = Ū + U` is almost everywhere `U_far + u` for a divergence-free
`u ∈ H¹(ℝ³)³`, the near field `U_near = Ū + U - U_far`. -/
theorem exists_nearField (hU : ContDiffOn ℝ ∞ Ubar {0}ᶜ)
    (hloc : ∀ i : Fin 3, IsLocallyWkpOn 1 2 univ fun ξ ↦ Ubar ξ i)
    (hdiv : DistributionallyDivergenceFree Ubar) (U : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)))
    (hUdiv : Stationary.divergenceCLM U = 0) :
    ∃ u : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), Stationary.divergenceCLM u = 0 ∧
      (fun ξ ↦ Ubar ξ + Stationary.representative U ξ) =ᵐ[volume]
        farField Ubar + Stationary.representative u := by
  obtain ⟨w, hw, hrep⟩ := exists_solenoidal_H1_sub_farField hU hloc hdiv
  refine ⟨U + w, by rw [map_add, hUdiv, hw, add_zero], ?_⟩
  filter_upwards [Stationary.representative_add_ae U w, hrep] with ξ h₁ h₂
  rw [Pi.add_apply, h₁, Pi.add_apply, h₂]
  abel

end NavierStokes.Nonuniqueness.Exact
