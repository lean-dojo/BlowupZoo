/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TruncatedChildInductiveStage.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Induction.StageConstruction
public import Euler.Torus.Induction.TruncatedChildStage

/-!
# A truncated field with the scheduled bounds is a stage of the induction

A truncated field already has the qualitative properties of a stage of the induction, and four
bounds are missing. `TorusEuler.InductiveEulerStage.ofTruncatedChildStage` returns the stage of
index `n` from them: velocity at most `λ_n`, a flow `Y` with Jacobian and inverse Jacobian at most
`λ_n`, residual at most `λ_{n+1}⁻³`, Hessian of the pressure at most `∑_{i<n} λ_i⁻¹`. The stage
keeps the velocity and the pressure of the truncated field.
`Euler.Torus.Induction.PhysicalWaveStageClosure` uses it to make the new stage of a step.

## Motivation

In item 5 of the proof of Theorem 7.1 of the paper (Section 7.2) the new approximate solution is
the frequency truncation `U_j = S_Λ V` of Proposition 5.11, with `Λ = λ_j⁵`. Proposition 5.11
gives its regularity (T1), and items 5 and 6 give the sizes (T2) and the pressure bound (T3).
What exactly must be known about the truncated field for it to be the next stage of the
induction? This module answers with one definition: the truncated field together with four
bounds is a stage.

## The idea

The record of a truncated field already holds everything qualitative that a stage asks for: the
velocity is smooth on the closed time slab, odd, divergence free and has frequencies at most
`2Λ`; the pressure is smooth, periodic, of mean zero and solves the Poisson equation; and the
residual is the Leray projection of `∂ₜu + (u·∇)u`. With `Λ = λ_n⁵` and the slab of the stage,
this is (T1). A stage asks for four more facts, which are hypotheses here: the supremum of the
velocity is at most `λ_n`; there is a flow whose Jacobian and inverse Jacobian are at most `λ_n`;
the residual is at most `λ_{n+1}⁻³` at every point; and the Hessian of the pressure is at most
`∑_{i<n} λ_i⁻¹` as a quadratic form. The definition puts the fields together. The only
computation is that the real power `λ_{n+1}^(-3)` is the cube of the inverse. So the truncated
field of a step is a stage of the induction.

## Main results

* **definition** `TorusEuler.InductiveEulerStage.ofTruncatedChildStage`: for every truncated
  field on `[0, T]` with the cutoff at `Λ`, where `T` is the end of the slab of the index `n` and
  `Λ = λ_n⁵`, and for every flow `Y`, the four bounds above give a stage of index `n` whose flow
  is `Y`.
* **family** `TorusEuler.InductiveEulerStage.ofTruncatedChildStage_velocity` and
  `TorusEuler.InductiveEulerStage.ofTruncatedChildStage_pressure`: the velocity and the pressure
  of that stage are those of the truncated field.

## Relations

The definition joins `TorusEuler.TruncatedChildStage`
(`Euler.Torus.Induction.TruncatedChildStage`) to `TorusEuler.InductiveEulerStage`
(`Euler.Torus.Induction.StageConstruction`); the bound for the flow is
`TorusEuler.ChildFlow.DeformationOn` (`Euler.Torus.Hierarchy.ChildFlow`).
`TorusEuler.exists_inductiveEulerChild_of_physicalCutoff`
(`Euler.Torus.Induction.PhysicalWaveStageClosure`) applies it, with the four bounds from
`TorusEuler.TruncatedChildStage.scheduled_T2_T3`, and the two equations identify the new stage
with the truncated field in the base and in the steps of the induction.

## What stays open

The four bounds are hypotheses. The bounds for the velocity, the residual and the pressure are
proved in `Euler.Torus.Induction.TruncatedChildStage`, and the flow with its bound comes from
Lemma 5.10 through `TorusEuler.TruncatedChildStage.exists_childFlow_of_profile_jet_bounds`. The
definition does not say how the truncated field was obtained.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TorusEuler

noncomputable section

namespace InductiveEulerStage

/-- The cutoff child with the two scheduled bounds supplies the next physical stage. The two
bounds are (T2) and (T3) of Theorem 7.1.

Let `s` be a truncated field on `[0, T]` with the cutoff at `Λ`, where `T = P.slab n activation`
and `Λ = P.frequency n ^ 5`, and let `Y` be a family of maps. Assume: the supremum of the
velocity of `s` is at most `P.frequency n` at every time of the slab (`hU`); `Y` is a flow of
that velocity whose Jacobian and inverse Jacobian have norm at most `P.frequency n` (`hFlow`);
the residual of `s` is at most `P.frequency (n + 1) ^ (-3)` at every point (`hR`); and the
Hessian of the pressure of `s` is at most `∑ i < n, (P.frequency i)⁻¹` as a quadratic form
(`hP`). Then the definition returns the stage of index `n` with the velocity and the pressure of
`s` and the flow `Y`.

`TorusEuler.exists_inductiveEulerChild_of_physicalCutoff` uses it to make the new stage of a
step. The fields of (T1), the properties of the pressure and the identity for the residual are
fields of `s`; the four hypotheses fill the rest. -/
def ofTruncatedChildStage {P : InductiveEulerParameters} {n : ℕ} {activation T Λ : ℝ}
    {ψ : Vec3 → ℝ} {V RV : Velocity} {Y : ℝ → Velocity}
    (s : TruncatedChildStage T Λ ψ V RV)
    (hSlab : T = P.slab n activation) (hRadius : Λ = P.frequency n ^ 5)
    (hU : ∀ t ∈ Icc 0 T, ‖s.torusVelocity t‖ ≤ P.frequency n)
    (hFlow : ChildFlow.DeformationOn s.velocity Y T (P.frequency n))
    (hR : ∀ t ∈ Icc 0 T, ∀ x, ‖s.residual t x‖ ≤ P.frequency (n + 1) ^ (-3 : ℝ))
    (hP : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      ⟪v, fderiv ℝ (gradient (s.pressure t)) x v⟫_ℝ ≤
        (∑ i ∈ Finset.range n, (P.frequency i)⁻¹) * ‖v‖ ^ 2) :
    InductiveEulerStage P n activation := by
  subst T
  subst Λ
  refine {
    torusVelocity := s.torusVelocity
    pressure := s.pressure
    flow := Y
    smooth_velocity := s.smooth_velocity
    odd_velocity := s.odd_velocity
    divergence_free := s.divergence_free
    velocity_band := s.velocity_band
    velocity_bound := hU
    smooth_pressure := s.smooth_pressure
    periodic_pressure := s.periodic_pressure
    mean_zero_pressure := s.mean_zero_pressure
    poisson := s.poisson
    projected_eq := s.projected_eq
    residual_bound := ?_
    deformation := hFlow
    pressure_hessian := hP }
  intro t ht x
  have hpow : P.frequency (n + 1) ^ (-3 : ℝ) = ((P.frequency (n + 1))⁻¹)^3 := by
    calc
      _ = P.frequency (n + 1) ^ (-(3 : ℕ) : ℤ) := Real.rpow_neg_natCast _ 3
      _ = _ := by rw [zpow_neg, zpow_natCast, inv_pow]
  exact (hR t ht x).trans_eq hpow

/-- The lifted velocity of the stage made from a truncated field is the velocity of that truncated
field. -/
@[simp] theorem ofTruncatedChildStage_velocity {P : InductiveEulerParameters} {n : ℕ}
    {activation T Λ : ℝ} {ψ : Vec3 → ℝ} {V RV : Velocity} {Y : ℝ → Velocity}
    (s : TruncatedChildStage T Λ ψ V RV)
    (hSlab : T = P.slab n activation) (hRadius : Λ = P.frequency n ^ 5)
    (hU : ∀ t ∈ Icc 0 T, ‖s.torusVelocity t‖ ≤ P.frequency n)
    (hFlow : ChildFlow.DeformationOn s.velocity Y T (P.frequency n))
    (hR : ∀ t ∈ Icc 0 T, ∀ x, ‖s.residual t x‖ ≤ P.frequency (n + 1) ^ (-3 : ℝ))
    (hP : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      ⟪v, fderiv ℝ (gradient (s.pressure t)) x v⟫_ℝ ≤
        (∑ i ∈ Finset.range n, (P.frequency i)⁻¹) * ‖v‖ ^ 2) :
    (ofTruncatedChildStage s hSlab hRadius hU hFlow hR hP).velocity = s.velocity := by
  subst T
  subst Λ
  rfl

/-- The pressure of the stage made from a truncated field is the pressure of that truncated
field. -/
@[simp] theorem ofTruncatedChildStage_pressure {P : InductiveEulerParameters} {n : ℕ}
    {activation T Λ : ℝ} {ψ : Vec3 → ℝ} {V RV : Velocity} {Y : ℝ → Velocity}
    (s : TruncatedChildStage T Λ ψ V RV)
    (hSlab : T = P.slab n activation) (hRadius : Λ = P.frequency n ^ 5)
    (hU : ∀ t ∈ Icc 0 T, ‖s.torusVelocity t‖ ≤ P.frequency n)
    (hFlow : ChildFlow.DeformationOn s.velocity Y T (P.frequency n))
    (hR : ∀ t ∈ Icc 0 T, ∀ x, ‖s.residual t x‖ ≤ P.frequency (n + 1) ^ (-3 : ℝ))
    (hP : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      ⟪v, fderiv ℝ (gradient (s.pressure t)) x v⟫_ℝ ≤
        (∑ i ∈ Finset.range n, (P.frequency i)⁻¹) * ‖v‖ ^ 2) :
    (ofTruncatedChildStage s hSlab hRadius hU hFlow hR hP).pressure = s.pressure := by
  subst T
  subst Λ
  rfl

end InductiveEulerStage
end
end TorusEuler
