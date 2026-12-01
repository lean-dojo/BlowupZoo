/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Eigenpair.EigenpairPerturbation
public import PDE.Fluid.NavierStokes.Nonuniqueness.BallClosure

/-!
# Remark 6 of Hou, Wang and Yang: the truncated spaces `H¹_R` as printed

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Remark 6 (p. 28):

> it is crucial that we work in the truncated spaces `H₁ = H¹_R` defined as the closure in
> `H¹(ℝ³)` of functions in `H₁` with compact support in the open ball `B_R(0)`. `H₁` consists
> of some subspaces of divergence-free functions measured in `H¹` norm, whose definition will
> be made precise in (4.2) and (4.10).

## Motivation

The fixed-point problems of Propositions 1 and 2 are solved here on the divergence-free
zero-boundary fields of each ball, in a symmetry class (`evenSector`, `oddSector`,
`Eigenpair.truncatedSpace`). The paper defines `H¹_R` as a closure in `H¹(ℝ³)`. Are these the
same spaces?

## The idea

A field of `H¹(ℝ³)³` with compact support in the open ball restricts to `H¹₀` of the ball
and is the zero extension of its restriction, and the zero extensions form a closed set. So
the closure lies in the zero extensions. Conversely the zero extension `f` of a field of the
ball is the limit of its dilations `f(s ·)`, `s ↓ 1`, which have compact support in the open
ball and keep the divergence and the symmetry class. With the constraint `⟨f, v̄⟩ = 0` of
(4.10) the dilations are corrected by a multiple of one fixed field of the class.

## Main results

* `truncatedH1`: the closure of Remark 6, for a class `S` and a linear constraint `ℓ`.
* `truncatedH1_even` (all radii `R > 0`): for the even class it is the set of zero extensions
  of `evenSector R`, the space of Proposition 1.
* `truncatedH1_odd` (all `R > 0`): the same for the odd class.
* `truncatedH1_orthogonal` (all `R > 0`, all `v̄`): for the odd class with `⟨f, v̄⟩ = 0`
  ((4.10)) it is the set of zero extensions of `Eigenpair.truncatedSpace v̄ R`, the space of
  Proposition 2.

## Readings

* "Compact support in the open ball" for a class of `H¹(ℝ³)³`: its representative agrees
  almost everywhere with a function whose topological support is compact and lies in the
  open ball (`IsSupportedInBall`).
* The classes are `evenSectorH1` and `oddSectorH1`, the axisymmetric even and odd fields.

## Relations

All three are cases of `NavierStokes.Nonuniqueness.closure_isSupportedInBall_eq`, through
`closure_isSupportedInBall_evenSectorH1` and `closure_isSupportedInBall_oddSectorH1`. The zero
extension is `zeroExtendBall`, an isometry (`norm_zeroExtendBall`).

## What stays open

Nothing for the spaces of Propositions 1 and 2.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

/-- **The truncated space `H¹_R` of Remark 6, as printed**: the closure in `H¹(ℝ³)³` of the
divergence-free fields of the class `S` with `ℓ f = 0` that have compact support in the open
ball `B(0, R)`. -/
def truncatedH1 (R : ℝ) (S : Submodule ℝ H) (ℓ : StrongDual ℝ H) : Set H :=
  closure {f : H | f ∈ S ∧ ℓ f = 0 ∧ Stationary.divergenceCLM f = 0 ∧ IsSupportedInBall R f}

/-- A divergence-free zero-boundary field of the ball is in the even class when its zero
extension is. -/
theorem mem_evenSector_iff_zeroExtendBall {R : ℝ} {u : Vb R} :
    u ∈ evenSector R ↔
      zeroExtendBall R (u : H¹₀(Metric.ball (0 : ℝ^3) R; ℝ^3)) ∈ evenSectorH1 :=
  ⟨zeroExtendBall_mem_evenSectorH1, fun h ↦ mem_evenSector_iff.mpr
    ((mem_evenSectorH1_iff.mp h).congr_ae (representative_zeroExtendBall R u))⟩

/-- A divergence-free zero-boundary field of the ball is in the odd class when its zero
extension is. -/
theorem mem_oddSector_iff_zeroExtendBall {R : ℝ} {u : Vb R} :
    u ∈ oddSector R ↔
      zeroExtendBall R (u : H¹₀(Metric.ball (0 : ℝ^3) R; ℝ^3)) ∈ oddSectorH1 :=
  ⟨zeroExtendBall_mem_oddSectorH1, fun h ↦ mem_oddSector_iff.mpr
    ((mem_oddSectorH1_iff.mp h).congr_ae (representative_zeroExtendBall R u))⟩

/-- **Remark 6 for Proposition 1.** For `R > 0` the printed space `H¹_R` of the even class is
the set of zero extensions of the divergence-free zero-boundary fields of `B(0, R)` in the
even class, `evenSector R`. -/
theorem truncatedH1_even {R : ℝ} (hR : 0 < R) :
    truncatedH1 R evenSectorH1 0 =
      (fun u : Vb R ↦ zeroExtendBall R (u : H¹₀(Metric.ball (0 : ℝ^3) R; ℝ^3))) ''
        (evenSector R : Set (Vb R)) := by
  rw [truncatedH1, closure_isSupportedInBall_evenSectorH1 hR 0]
  ext f
  constructor
  · rintro ⟨hf, -, u, rfl⟩
    exact ⟨u, mem_evenSector_iff_zeroExtendBall.mpr hf, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mem_evenSector_iff_zeroExtendBall.mp hu, rfl, u, rfl⟩

/-- **Remark 6 for the odd class.** For `R > 0` the printed space `H¹_R` of the odd class is
the set of zero extensions of `oddSector R`. -/
theorem truncatedH1_odd {R : ℝ} (hR : 0 < R) :
    truncatedH1 R oddSectorH1 0 =
      (fun u : Vb R ↦ zeroExtendBall R (u : H¹₀(Metric.ball (0 : ℝ^3) R; ℝ^3))) ''
        (oddSector R : Set (Vb R)) := by
  rw [truncatedH1, closure_isSupportedInBall_oddSectorH1 hR 0]
  ext f
  constructor
  · rintro ⟨hf, -, u, rfl⟩
    exact ⟨u, mem_oddSector_iff_zeroExtendBall.mpr hf, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mem_oddSector_iff_zeroExtendBall.mp hu, rfl, u, rfl⟩

/-- **Remark 6 for Proposition 2, (4.10).** For `R > 0` the printed space `H¹_R` of the odd
class with the constraint `⟨f, v̄⟩ = 0` is the set of zero extensions of
`Eigenpair.truncatedSpace v̄ R`. -/
theorem truncatedH1_orthogonal (vbar : H) {R : ℝ} (hR : 0 < R) :
    truncatedH1 R oddSectorH1 ((innerSL ℝ (Stationary.massCLM vbar)).comp Stationary.massCLM) =
      (fun u : Vb R ↦ zeroExtendBall R (u : H¹₀(Metric.ball (0 : ℝ^3) R; ℝ^3))) ''
        (Eigenpair.truncatedSpace vbar R : Set (Vb R)) := by
  rw [truncatedH1, closure_isSupportedInBall_oddSectorH1 hR _]
  ext f
  constructor
  · rintro ⟨hf, hℓ, u, rfl⟩
    exact ⟨u, Eigenpair.mem_truncatedSpace.mpr ⟨mem_oddSector_iff_zeroExtendBall.mpr hf, hℓ⟩,
      rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hodd, hℓ⟩ := Eigenpair.mem_truncatedSpace.mp hu
    exact ⟨mem_oddSector_iff_zeroExtendBall.mp hodd, hℓ, u, rfl⟩

end NavierStokes.Nonuniqueness.Exact
