/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.SplitState
public import PDE.Fluid.Incompressible.HalfPlane.VelocityField
public import PDE.Hyperbolic.Transport.QuadrantFlow
import BoussinesqBlowup.Boundary.Stability.CombinedVelocity
import BoussinesqBlowup.Boundary.Stability.VelocityFunctionals
import BoussinesqBlowup.Boundary.Stream.ProfileStream
import PDE.Analysis.Calculus.SliceDerivative
import PDE.Analysis.Calculus.HolderInterpolation
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.FirstDerivative

/-!
# The transport field of the modified system along an admissible history

## Motivation

Along which field are the components of the energy transported, and does that field have unique
characteristics that stay in the quadrant? This module identifies the transport field of the
modified system with the transport of the solution and proves that it is Lipschitz and tangent
to the faces of the quadrant (step 3 of the outline, the energy; question `bb-steps`).

## The idea

The weighted modified equations (5.105)-(5.107) and the two-point equations of Lemma 2.4 transport
the energy component `W₁` along `c̄_l x + ū^N + U`, with `U = u(ω + ε̄)` the combined velocity
(5.93). On the closed upper half-plane `ū^N + U = ∇^⊥ψ` for the stream function `ψ` of the
solution, and `∇^⊥ψ` is the half-plane Biot-Savart velocity of the vorticity of the solution; with
`c_l(t) = c̄_l` this is the transport field of the rescaled equations themselves.

So the regularity of the field comes from the vorticity alone. On a compact interval of the life
span the vorticity slices have a common support disc and common bounds of their values and
Hölder quotients, and they are continuous in time uniformly in space. The Kato bound of the
velocity gradient then gives one Lipschitz constant on the closed quadrant. The field is tangent
to the two faces: `u₁ = 0` on the axis by the oddness of the stream function and `u₂ = 0` on the
boundary by the Dirichlet condition.

## Main results

* `IsAdmissibleHistory.planarStreamVelocity_eq`: on the closed upper half-plane the velocity of
  the solution is `halfPlaneVelocity` of its vorticity (all admissible histories, all times of
  the life span).
* `IsAdmissibleHistory.modifiedTransport_eq`: `c̄_l x + ū^N + U = c̄_l x + u(ω(t))` there (all
  admissible histories, with `P.Spec`).
* `IsAdmissibleHistory.exists_isVorticityHistory`: on every `[0, t₀]` in the life span the
  vorticity is a vorticity history with exponent `1/2`: common support disc, common bounds,
  continuity in time uniformly in space (all admissible histories; the constants are not
  computed).
* `IsAdmissibleHistory.exists_isTangentLipschitzField`: on every `[a, b] ⊆ [0, t₀]` the field
  `t ↦ c̄_l x + ū^N + U(t)` is continuous in time, Lipschitz on the closed quadrant with one
  constant and tangent to its faces (all admissible histories, with `P.Spec`).

## Relations

The combined velocity is the velocity of one stream function by
`FrozenProfile.Spec.modifiedVelocity_eq` (`Stability/CombinedVelocity.lean`), and the transport
field `FrozenProfile.modifiedTransport` is defined in `Stability/WeightedForcing.lean`. The
support and the regularity of the slices are from `Stability/SplitState.lean`. The half-plane
velocity, the vorticity histories and the Kato bound are of PDEAtlas
(`IncompressibleFlow.halfPlaneVelocity`, `IncompressibleFlow.IsVorticityHistory`).

`IsAdmissibleHistory.exists_isTangentLipschitzField` is the hypothesis on the field of the
characteristic forms `FrozenProfile.solvesAlongPaths_weighted`
(`Stability/WeightedCharacteristics.lean`) and `FrozenProfile.solvesAlongPaths_holder_table`
(`Stability/HolderEstimate.lean`); `Stability/TransportComponents.lean` applies it.
`Stability/RemainderTendency.lean`, `Stability/StateEvolution.lean` and
`Stability/StrainRegularity.lean` use the identification of the velocity and the vorticity
history.

## What stays open

Nothing in this module beyond its hypotheses: an admissible history and, for the modified
transport, `P.Spec`. The Lipschitz constant depends on the horizon `t₀` and is not computed.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.93), (5.105) and Lemma A.2.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter Metric IncompressibleFlow GreenFunction PDE.Hyperbolic.Transport PDE.Common
open HalfPlane (lifeSpan Icc_subset_lifeSpan)
open PDE (partialDerivWithin)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ} {T : ℝ≥0∞}
  {sol : VorticityStreamFields} {cl cω cθ : ℝ → ℝ}

namespace IsAdmissibleHistory

variable (h : IsAdmissibleHistory P k α ω₀ θ₀ T sol cl cω cθ)
include h

/-- The vorticity slices have compact support. -/
theorem hasCompactSupport_vorticity {t : ℝ} (ht : t ∈ lifeSpan T) :
    HasCompactSupport fun y ↦ sol.vorticity y t :=
  (h.admissible t ht).vorticity_compact

/-- On the closed upper half-plane the stream function of the solution is the Green potential of
its vorticity. -/
theorem streamFunction_eqOn {t : ℝ} (ht : t ∈ lifeSpan T) :
    EqOn (fun y ↦ sol.streamFunction y t) (halfSpaceGreenPotential fun y ↦ sol.vorticity y t)
      {x | 0 ≤ x 1} :=
  (h.solution.stream t ht).eqOn_halfSpaceGreenPotential
    ((h.contDiff_vorticity ht).of_le (by norm_num)) (h.hasCompactSupport_vorticity ht)
    (h.symmetric ht).vorticity_odd

/-- **The velocity of the solution** on the closed upper half-plane is the half-plane Biot-Savart
velocity of its vorticity. With it the bounds of PDEAtlas for that velocity apply to the
solution. Proof: the stream function is the Green potential of the vorticity on the closed
half-plane (`streamFunction_eqOn`), so the two gradients agree there. -/
theorem planarStreamVelocity_eq {t : ℝ} (ht : t ∈ lifeSpan T) {x : ℝ^2} (hx : 0 ≤ x 1) :
    planarStreamVelocity (fun y ↦ sol.streamFunction y t) x =
      halfPlaneVelocity (fun y ↦ sol.vorticity y t) x := by
  set ω : ℝ^2 → ℝ := fun y ↦ sol.vorticity y t
  have hφ : ContDiff ℝ 1 (halfSpaceGreenPotential ω) :=
    contDiff_one_halfSpaceGreenPotential (h.contDiff_vorticity ht).continuous
      (h.hasCompactSupport_vorticity ht)
  have hψ : ContDiff ℝ 2 (fun y ↦ sol.streamFunction y t) :=
    h.solution.regularity.streamFunction_spatial_contDiff ht
  have hu : UniqueDiffWithinAt ℝ {y : ℝ^2 | 0 ≤ y 1} x :=
    PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1 x hx
  have hderiv : fderiv ℝ (fun y ↦ sol.streamFunction y t) x =
      fderiv ℝ (halfSpaceGreenPotential ω) x := by
    have h1 := (hψ.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
      (s := {y : ℝ^2 | 0 ≤ y 1})
    have h2 := (hφ.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
      (s := {y : ℝ^2 | 0 ≤ y 1})
    exact hu.eq h1 (h2.congr (fun y hy ↦ h.streamFunction_eqOn ht hy) (h.streamFunction_eqOn ht hx))
  have hpartial (i : Fin 2) :
      (∂[i] (fun y ↦ sol.streamFunction y t)) x = (∂[i] (halfSpaceGreenPotential ω)) x := by
    simp only [PDE.partialDeriv, hderiv]
  ext j
  fin_cases j
  · simp [halfPlaneVelocity, planarStreamVelocity, hpartial]
  · simp [halfPlaneVelocity, planarStreamVelocity, hpartial]

/-- **The transport field of the modified system is the transport of the solution**: on the closed
upper half-plane `c̄_l x + ū^N + U = c̄_l x + u(ω(t))`, with `U` the combined velocity of the
perturbation stream `ψ(t) - ψ̄` and `u(ω(t))` the half-plane velocity of the vorticity. So the
characteristics of the modified system are those of the rescaled equations. Proof: the combined
stream `ψ(t) - ψ̄ + (ψ̄ - φ̄^N)` is `ψ(t) - φ̄^N`, and its velocity plus `ū^N` is `∇^⊥ψ(t)`. -/
theorem modifiedTransport_eq (hP : P.Spec) {t : ℝ} (ht : t ∈ lifeSpan T) {x : ℝ^2}
    (hx : 0 ≤ x 1) :
    P.modifiedTransport (perturbationStream P sol t) x =
      P.spatialRate • x + halfPlaneVelocity (fun y ↦ sol.vorticity y t) x := by
  rw [← h.planarStreamVelocity_eq ht hx]
  have hu : UniqueDiffWithinAt ℝ {y : ℝ^2 | 0 ≤ y 1} x :=
    PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1 x hx
  have hψs : ContDiff ℝ 2 (fun y ↦ sol.streamFunction y t) :=
    h.solution.regularity.streamFunction_spatial_contDiff ht
  have hΨ : ContDiffOn ℝ 2 P.streamFunction {y | 0 ≤ y 1} :=
    hP.streamFunction_regular.of_le (by norm_num)
  have hφ : ContDiffOn ℝ 2 P.numericalStream {y | 0 ≤ y 1} :=
    hP.numericalStream_regular.contDiffOn.of_le (by norm_num)
  have hψ : ContDiffOn ℝ 2 (perturbationStream P sol t) {y | 0 ≤ y 1} :=
    hψs.contDiffOn.sub hΨ
  have hcomb : (fun y ↦ perturbationStream P sol t y + P.poissonErrorStream y) =
      fun y ↦ sol.streamFunction y t - P.numericalStream y := by
    funext y
    simp only [perturbationStream, FrozenProfile.poissonErrorStream]
    ring
  have dψ := (hψs.differentiable (by norm_num) x).differentiableWithinAt
    (s := {y : ℝ^2 | 0 ≤ y 1})
  have dφ := (hφ.differentiableOn (by norm_num)) x hx
  have hU (f : VelocityComponent) := hP.modifiedVelocity_eq hψ hx f
  rw [hcomb] at hU
  ext j
  fin_cases j
  · simp only [FrozenProfile.modifiedTransport, FrozenProfile.numericalTransport,
      FrozenProfile.modifiedVelocityField, FrozenProfile.numericalVelocity, Fin.zero_eta,
      PiLp.add_apply, PiLp.smul_apply, hU, streamVelocity, planarStreamVelocity_apply_zero,
      PDE.partialDerivWithin_fun_sub _ hu dψ dφ,
      (hψs.differentiable (by norm_num) x).partialDerivWithin_eq 1 hu]
    simp only [Matrix.cons_val_zero]
    ring
  · simp only [FrozenProfile.modifiedTransport, FrozenProfile.numericalTransport,
      FrozenProfile.modifiedVelocityField, FrozenProfile.numericalVelocity, Fin.mk_one,
      PiLp.add_apply, PiLp.smul_apply, hU, streamVelocity, planarStreamVelocity_apply_one,
      PDE.partialDerivWithin_fun_sub _ hu dψ dφ,
      (hψs.differentiable (by norm_num) x).partialDerivWithin_eq 0 hu]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **The vorticity is a vorticity history** on every `[0, t₀]` with `0 < t₀` in the life span,
with exponent `1/2`: a common support disc on the closed upper half-plane, common bounds of the
values and of the Hölder quotients, and continuity in time uniformly on the closed half-plane.
Proof: the vorticity is jointly `C¹` on a compact set of space and time, with a common support
disc (`exists_support`). -/
theorem exists_isVorticityHistory {t₀ : ℝ} (ht₀ : t₀ ∈ lifeSpan T) (h0 : 0 < t₀) :
    ∃ R B M : ℝ, IsVorticityHistory (fun t x ↦ sol.vorticity x t) 0 t₀ (1 / 2) R B M := by
  obtain ⟨R, hR⟩ := h.exists_support ht₀
  obtain ⟨B, B₁, -, -, hB, hB₁, hu, -⟩ :=
    PDE.Analysis.exists_bounds_of_contDiffOn (f := sol.vorticity) h0 (Icc_subset_lifeSpan ht₀)
      h.solution.regularity.vorticity_contDiffOn fun t ht x hx hxR ↦ (hR t ht x hx hxR).1
  have hc (t : ℝ) (ht : t ∈ Icc 0 t₀) : ContDiff ℝ 1 (fun x ↦ sol.vorticity x t) :=
    (h.contDiff_vorticity (Icc_subset_lifeSpan ht₀ ht)).of_le (by norm_num)
  refine ⟨R, B, max B₁ (2 * B), IsVorticityHistory.of_fderivWithin_le
    (fun t ht ↦ (hc t ht).contDiffOn) (fun t ht x hx hxR ↦ (hR t ht x hx hxR).1) hB
    (fun t ht x hx ↦ ?_) hu (by norm_num) (by norm_num)⟩
  rw [((hc t ht).differentiable (by norm_num) x).fderivWithin
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1 x hx)]
  exact hB₁ t ht x hx

/-- **The transport field is a tangent Lipschitz field.** For `0 < t₀` in the life span and
`[a, b] ⊆ [0, t₀]`, the field `t ↦ c̄_l x + ū^N + U(t)` of the modified system is continuous in
time at every point of the closed quadrant, Lipschitz there with one constant on `[a, b]`, and
tangent to the two faces: `u₁ = 0` on the axis by the oddness of the stream function and `u₂ = 0`
on the boundary by the Dirichlet condition. The transport along characteristics in the quadrant
needs exactly this. Proof: by `modifiedTransport_eq` the field is `c̄_l x` plus the half-plane
velocity of the vorticity, whose gradient is bounded by the Kato bound of a vorticity history. -/
theorem exists_isTangentLipschitzField (hP : P.Spec) {t₀ : ℝ} (ht₀ : t₀ ∈ lifeSpan T)
    (h0 : 0 < t₀) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ t₀) :
    ∃ K : ℝ≥0, IsTangentLipschitzField univ
      (fun t ↦ P.modifiedTransport (perturbationStream P sol t)) a b K := by
  obtain ⟨R, B, M, hω⟩ := h.exists_isVorticityHistory ht₀ h0
  have hsub : Icc a b ⊆ Icc 0 t₀ := Icc_subset_Icc ha hb
  have hlife : ∀ t ∈ Icc a b, t ∈ lifeSpan T := fun t ht ↦ Icc_subset_lifeSpan ht₀ (hsub ht)
  have hH : ∀ x ∈ closedOrthant (univ : Set (Fin 2)), 0 ≤ x 1 := fun x hx ↦ hx 1 (mem_univ _)
  set K₀ : ℝ := katoBound (1 / 2) (max R 0) B M
  refine ⟨‖P.spatialRate‖₊ + Real.toNNReal K₀, ⟨fun x hx ↦ ?_, fun t ht ↦ ?_,
    fun t ht x hx j _ hxj ↦ ?_⟩⟩
  · -- continuity in time
    have heq : EqOn (fun t ↦ P.spatialRate • x + halfPlaneVelocity (fun y ↦ sol.vorticity y t) x)
        (fun t ↦ P.modifiedTransport (perturbationStream P sol t) x) (Icc a b) := fun t ht ↦
      (h.modifiedTransport_eq hP (hlife t ht) (hH x hx)).symm
    refine ContinuousOn.congr (fun t ht ↦ continuousWithinAt_const.add ?_) heq.symm
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδt⟩ := hω.exists_norm_halfPlaneVelocity_sub_le (hsub ht) (half_pos hε)
    refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hδt s (hsub hs) (by rwa [← Real.dist_eq]) x).trans_lt (half_lt_self hε)
  · -- one Lipschitz constant
    have hc := hω.contDiffOn_halfPlaneVelocity (by norm_num) (hsub ht)
    have hL : LipschitzOnWith (Real.toNNReal K₀) (halfPlaneVelocity fun y ↦ sol.vorticity y t)
        {y : ℝ^2 | 0 ≤ y 1} := by
      refine Convex.lipschitzOnWith_of_nnNorm_fderivWithin_le (hc.differentiableOn one_ne_zero)
        (fun x hx ↦ ?_) PDE.Analysis.convex_closedUpperHalfPlane
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
      exact (hω.norm_fderivWithin_le (by norm_num) (by norm_num) (hsub ht) hx).trans
        (le_max_left _ _)
    have hS : LipschitzOnWith (‖P.spatialRate‖₊ + Real.toNNReal K₀)
        (fun x ↦ P.spatialRate • x + halfPlaneVelocity (fun y ↦ sol.vorticity y t) x)
        {y : ℝ^2 | 0 ≤ y 1} :=
      (lipschitzWith_smul P.spatialRate).lipschitzOnWith.add hL
    intro x hx y hy
    rw [h.modifiedTransport_eq hP (hlife t ht) (hH x hx),
      h.modifiedTransport_eq hP (hlife t ht) (hH y hy)]
    exact hS (hH x hx) (hH y hy)
  · -- tangency
    have hx1 := hH x hx
    have hst := h.solution.stream t (hlife t ht)
    have hψ : ContDiff ℝ 2 (fun y ↦ sol.streamFunction y t) :=
      h.solution.regularity.streamFunction_spatial_contDiff (hlife t ht)
    have hd : DifferentiableAt ℝ (fun y ↦ sol.streamFunction y t) x :=
      hψ.differentiable (by norm_num) x
    rw [h.modifiedTransport_eq hP (hlife t ht) hx1, ← h.planarStreamVelocity_eq (hlife t ht) hx1]
    fin_cases j
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarStreamVelocity_apply_zero]
      simp only [Fin.zero_eta] at hxj
      rw [hxj, hst.odd.partialDeriv_one_eq_zero hxj hx1 hd]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarStreamVelocity_apply_one]
      simp only [Fin.mk_one] at hxj
      have htrace : VanishesOnCoordinateHyperplane (1 : Fin 2)
          (fun y ↦ sol.streamFunction y t) := by
        intro y hy
        have hyb : y = horizontalBoundaryPoint (y 0) := by
          ext i
          fin_cases i
          · simp
          · simpa [coordinateHyperplane] using hy
        rw [hyb]
        exact hst.boundary (y 0)
      rw [hxj, htrace.partialDeriv_eq_zero_of_ne (by decide) hxj hd]
      ring

end IsAdmissibleHistory

end Boussinesq.BoundaryBlowup
