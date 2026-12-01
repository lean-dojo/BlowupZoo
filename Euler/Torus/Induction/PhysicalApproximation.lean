/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductivePhysicalApproximation.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.PhysicalWaveEnvelopeSupport
public import Euler.Torus.Hierarchy.PhysicalApproximation
public import Euler.Torus.Induction.ParentGeometry

/-!
# The expansion of a step over a stage of the induction

The expansion of a step has two data: a leading wave, and the residual of the parent stage in label
coordinates. `TorusEuler.InductiveEulerStage.OnSlab.physicalApproximation_oscillation_support`: if
the leading wave vanishes outside the envelope of radius `ℓ ≤ D⁻³`, where `2 ≤ λ_n ≤ D`, the
oscillation vanishes at every point farther than `λ_n⁻¹` from the lattice.
`TorusEuler.InductiveEulerStage.OnSlab.physicalApproximationProperties` gives the smoothness, the
periodicity, the parities, the divergence-free condition and the approximate equation of the
expansion at depth at least two. `Euler.Torus.Induction.FirstWaveSelection` and
`Euler.Torus.Induction.LaterWaveSelection` apply both.

## Motivation

Proposition 5.4 of the paper defines the finite expansion over a parent from two data: the
leading wave and the residual of the parent. Lemma 5.8 lists the properties of the approximate
solution that it gives. Which expansion does a step of Theorem 7.1 take, and what does it
inherit from the stage that is its parent? This module fixes it: the expansion over a stage
restricted to the time interval of the step, with the residual of that stage as the datum of
the first mean equation. It proves for it the properties of Lemma 5.8 other than the bounds,
and the statement of Theorem 7.1 that the oscillation `O_j` is supported within `λ_{j-1}⁻¹` of
the origin. The selection of the first wave and of every later wave uses these statements.

## The idea

Besides the coefficients of the parent the expansion has two inputs. One is the leading wave,
level one. The other is the residual of the parent in label coordinates, `R_U ∘ X`, which the
mean correction of level two removes together with the phase average of the first error, as in
(5.27). Here the second input is the profile of the residual that the record of the parent on
the interval already holds, so that the bounds proved for that profile apply to the expansion.
Smoothness, periodicity, the parities, the divergence-free condition and the approximate
equation (5.46) then follow from the theorem for expansions over a general parent, because a
stage is smooth, periodic, odd and divergence free.

For the support, the oscillatory profiles vanish at the labels outside the support of the
envelope, which lies within `2ℓ` of the lattice. A point where the oscillation does not vanish
has its label in that set. The flow of the parent fixes the lattice points and its Jacobian is
at most `D`, so the point is within `2Dℓ` of a lattice point, and
`2Dℓ ≤ 2D⁻² ≤ μ⁻¹` when `ℓ ≤ D⁻³` and `2 ≤ μ ≤ D`, with `μ` the frequency of the parent.

## Main results

* **definition** `TorusEuler.InductiveEulerStage.OnSlab.physicalApproximationData`: for a stage
  as a parent on `[0, T]`, `T ≤ 1`, a leading wave `L` and a depth, the data of the expansion
  over the stage with the leading wave `L` and the residual profile of the parent.
* **family** `TorusEuler.InductiveEulerStage.OnSlab.physicalApproximationProperties`: for every
  stage as a parent on `[0, T]`, `T ≤ 1`, every leading wave and every depth at least two, the
  fields of this expansion are smooth on `[0, T] × ℝ³`, periodic, of the parities of the
  construction, the velocity is divergence free, and the approximate equation holds.
* **family** `TorusEuler.InductiveEulerStage.OnSlab.physicalApproximation_oscillation_support`:
  if the leading wave vanishes outside the envelope of radius `ℓ` and before a time `τ`, with
  `0 < ℓ ≤ D⁻³` and `2 ≤ λ_n ≤ D`, then at every time of `[0, T]` each point where the
  oscillation does not vanish is within `λ_n⁻¹` of a lattice point.

## Relations

The properties are
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.assemble_of_parent` and the
vanishing outside the envelope is
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.inactive`
(`Euler.Torus.Hierarchy.PhysicalApproximation`). The distance to the lattice is
`TorusEuler.IsLabelFlowOn.exists_lattice_dist_le_inv_of_inverse_mem_periodicEnvelope_tsupport`
(`Euler.Torus.Flow.PhysicalWaveEnvelopeSupport`). The parent on the interval is
`TorusEuler.InductiveEulerStage.OnSlab` (`Euler.Torus.Induction.ParentGeometry`).

`Euler.Torus.Induction.FirstWaveSelection` and `Euler.Torus.Induction.LaterWaveSelection` apply
the three statements to the leading wave that they select.

## What stays open

The leading wave is an input, and so is the fact that it vanishes outside the envelope and
before its activation time; the two selection modules supply both. No bound for the expansion
is proved here: the bounds of Theorem 5.6 for this expansion are in
`Euler.Torus.Induction.ProfileBounds`.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.InductiveEulerStage.OnSlab

open HierarchyTwistedProfile

noncomputable section

variable {P : InductiveEulerParameters} {n : ℕ} {activation T : ℝ}
  {s : InductiveEulerStage P n activation} {hT : 0 < T} {k : Vec3}

/-- Use the same pulled-back residual furnished with the parent geometry,
so its quantitative estimates apply to the selected hierarchy. For a stage `s` as a parent on
`[0, T]` with `T ≤ 1`, a leading wave `L` over its coefficients and a depth, this is the data of
the finite expansion of Proposition 5.4: the leading wave `L`, and as the residual of the
parent in label coordinates the profile `d.residualProfile` of the record, with its value, its
independence of the phase and its oddness. The first wave and every later wave take their
expansion from this definition, so that all estimates of a step refer to the same residual
profile. -/
def physicalApproximationData (d : s.OnSlab hT k) (hT₁ : T ≤ 1)
    (L : PhysicalLeadingInput d.geometry) (depth : ℕ) : PhysicalApproximationData d.geometry s.pressure depth where
  time_le_one := hT₁
  leading := L
  parentResidual := d.residualProfile
  parentResidual_average := d.residualProfile_mean
  parentResidual_value z hz := (d.residualProfile_value z hz).trans
    (congrFun (d.momentum_same z.1 hz.1) _).symm
  parentResidual_odd := d.residualProfile_odd

/-- The leading wave of the expansion over a stage is the given leading wave. -/
@[simp] theorem physicalApproximationData_leading (d : s.OnSlab hT k) (hT₁ : T ≤ 1)
    (L : PhysicalLeadingInput d.geometry) (depth : ℕ) : (d.physicalApproximationData hT₁ L depth).leading = L :=
  rfl

/-- The residual datum of the expansion over a stage is the residual profile of the record of
the parent. -/
@[simp] theorem physicalApproximationData_parentResidual (d : s.OnSlab hT k) (hT₁ : T ≤ 1)
    (L : PhysicalLeadingInput d.geometry) (depth : ℕ) :
    (d.physicalApproximationData hT₁ L depth).parentResidual = d.residualProfile :=
  rfl

/-- The physical approximation over the restricted parent has all the
qualitative properties required as input to the actual periodic cutoff. For every stage as a
parent on `[0, T]` with `T ≤ 1`, every leading wave `L` and every depth at least two, the
approximate velocity, pressure and residual of the expansion and its oscillation and mean part
are smooth on `[0, T] × ℝ³` and periodic; the velocity, the residual, the oscillation and the
mean part are odd and the pressure is even; the velocity is divergence free; and the residual
of the approximate velocity and pressure is the stated residual, which is the equation (5.46).
This is Lemma 5.8 without its bounds. The frequency cutoff of Proposition 5.11 is applied to
fields with these properties. The proof is `assemble_of_parent` for the velocity, the pressure
and the flow of the stage, which are smooth, periodic, odd and divergence free on `[0, T]`. -/
theorem physicalApproximationProperties (d : s.OnSlab hT k) (hT₁ : T ≤ 1)
    (L : PhysicalLeadingInput d.geometry) {depth : ℕ} (hDepth : 2 ≤ depth) :
    PhysicalApproximationProperties (d.physicalApproximationData hT₁ L depth) :=
  (d.physicalApproximationData hT₁ L depth).assemble_of_parent hDepth d.deformationOn.flow
    d.smooth_velocity d.smooth_pressure (fun t _ => s.periodic_velocity t)
    (fun t ht => s.periodic_pressure t (d.subset ht)) (fun t ht => s.odd_velocity t (d.subset ht))
    (fun t ht => s.divergence_free t (d.subset ht))

/-- Nonzero oscillation lies within inverse parent-frequency distance of
some lattice point in the actual Eulerian coordinates. Let `s` be a stage of index `n` as a
parent on `[0, T]`, `T ≤ 1`, with `2 ≤ λ_n ≤ D`, and let `L` be a leading wave that vanishes,
with its pressure and its switching terms, before a time `τ` and at the labels outside the
support of the periodic envelope of radius `ℓ`, where `0 < ℓ ≤ (D ^ 3)⁻¹`. Then for every depth
at least one, every time of `[0, T]` and every point `x` where the oscillation of the expansion
is not zero, there is a lattice point at distance at most `λ_n⁻¹` from `x`. This is the
statement of Theorem 7.1 that `O_j` is supported in the ball of radius `λ_{j-1}⁻¹` about the
origin, read on the lift of the torus; the limits away from the origin use it. In the proof
the oscillation vanishes where the label of `x` is outside the envelope, and the flow of the
parent moves the envelope by at most the factor `D`. -/
theorem physicalApproximation_oscillation_support (d : s.OnSlab hT k) (hT₁ : T ≤ 1)
    (L : PhysicalLeadingInput d.geometry) {depth : ℕ} (hDepth : 1 ≤ depth)
    {τ ℓ D : ℝ} (hℓ : 0 < ℓ) (hμ : 2 ≤ P.frequency n) (hD : P.frequency n ≤ D)
    (hRadius : ℓ ≤ (D ^ (3 : ℕ))⁻¹)
    (hL : L.Inactive τ (tsupport (periodizeCentered (radialEnvelope ℓ)))) :
    ∀ t ∈ Icc 0 T, ∀ x, (d.physicalApproximationData hT₁ L depth).oscillation t x ≠ 0 →
      ∃ z : Fin 3 → ℤ, dist (latticeVector z) x ≤ (P.frequency n)⁻¹ := by
  let b := d.physicalApproximationData hT₁ L depth
  intro t ht x hV
  have hLabel : s.flow t 0 x ∈ tsupport (periodizeCentered (radialEnvelope ℓ)) := by
    by_contra h
    exact hV (b.inactive hDepth (isClosed_tsupport (periodizeCentered (radialEnvelope ℓ))) hL ht x (Or.inr h)).1
  exact d.deformationOn.flow.exists_lattice_dist_le_inv_of_inverse_mem_periodicEnvelope_tsupport
    hT hℓ (d.smooth_velocity.of_le (by simp)) (fun t _ => s.periodic_velocity t)
    (fun t ht => s.odd_velocity t (d.subset ht)) ht hμ hD hRadius
    (fun a => ((d.deformationOn.bounds t ht).2.1 a).2.trans hD) hLabel

end

end TorusEuler.InductiveEulerStage.OnSlab
