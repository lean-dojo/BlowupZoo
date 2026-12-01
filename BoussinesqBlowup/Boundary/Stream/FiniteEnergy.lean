/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stream.HalfPlaneStream
public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.DipoleDecay

/-!
# Finite energy of the half-plane velocity

## Motivation

The blowup statement asks for a solution of finite energy. Why is the velocity of a compactly
supported vorticity square integrable on the half-plane? (step 6 of the outline, blowup;
question `bb-steps`)

## The idea

A compactly supported `C²` vorticity odd in `x₁` has, for every half-plane stream function `ψ`
(`IsHalfPlaneStream`), a square integrable velocity `∇^⊥ψ` on the upper half-plane: on the open
half-plane `ψ` is the Green stream function, whose gradient decays like `|x|⁻²` by the
image-charge cancellation. A field that decays like `|x|⁻²` is square integrable at infinity in
two dimensions. This is the finite-energy condition of the blowup statement for compactly
supported data, at every time at which the vorticity has compact support.

## Main results

* `IsHalfPlaneStream.memLp_planarStreamVelocity`: the velocity of every half-plane stream
  function is in `L²` of the upper half-plane (all compactly supported `C²` vorticities odd in
  `x₁`).

## Relations

The identification of `ψ` with the Green stream function is
`IsHalfPlaneStream.eventuallyEq_halfSpaceGreenPotential` of `Stream/HalfPlaneStream.lean`; the
square integrability of the Green velocity is
`GreenFunction.memLp_planarStreamVelocity_halfSpaceGreenPotential` of PDEAtlas.

`Blowup/FiniteTime.lean` and `Blowup/SmoothData.lean` use the theorem for the finite energy of
the blowup solution and of its data.

## What stays open

Nothing in this module.
-/

@[expose] public section

noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Filter Set
open GreenFunction IncompressibleFlow

set_option linter.missingDocs true

/-- **Finite energy.** For a compactly supported `C²` vorticity odd in `x₁`, the velocity of every
half-plane stream function is square integrable on the upper half-plane. The blowup statement
asks for it. Proof: on the open half-plane the stream function is the Green stream function,
whose velocity is square integrable by a theorem of PDEAtlas. -/
theorem IsHalfPlaneStream.memLp_planarStreamVelocity {ω ψ : ℝ^2 → ℝ} (hω : ContDiff ℝ 2 ω)
    (hc : HasCompactSupport ω) (hodd : IsTangentiallyOdd ω) (hψ : IsHalfPlaneStream ω ψ) :
    MemLp (planarStreamVelocity ψ) 2 (volume.restrict upperHalfPlane) := by
  have hG := (memLp_planarStreamVelocity_halfSpaceGreenPotential hω.continuous hc).restrict
    upperHalfPlane
  refine hG.ae_eq ?_
  filter_upwards [ae_restrict_mem isOpen_upperHalfPlane.measurableSet] with x hx
  have heq := hψ.eventuallyEq_halfSpaceGreenPotential hω hc hodd hx
  ext i
  fin_cases i <;>
    simp [planarStreamVelocity, PDE.partialDeriv, heq.fderiv_eq]

end Boussinesq.BoundaryBlowup
