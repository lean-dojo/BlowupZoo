/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Base.StaticEuler
public import Euler.Construction.Base.Euler.Regularity.Uniform

/-!
# The base solution for the compact family

For `|β| ≤ 1` the base datum `field (linear β)` has L² jet bound `uniformL2Amplitude` with radius
`uniformRadius`, independent of `β`. Feeding these constants into the static Euler construction of
`Euler.Static` (with `P = 1`) gives one positive time `solutionTime` and one label constant
`solutionLabelConstant` that serve the whole family. The base parent, its label data, its inverse
particle map, its Euler evolution and its oddness specialize to the datum `field (linear β)`. This
is the base solution `U_B` of §5.1 of the paper, with `β = x₀⁻²`.

## Main definitions

* `solutionTime`: the common existence time of the base solutions for `|β| ≤ 1`
* `solutionLabelConstant`: the common label constant of the base solutions for `|β| ≤ 1`
* `solutionParent`: the parent particle data of the base solution with datum `field (linear β)` at
  label scale `ell`
* `solutionLabelData`: label data of the base parent, with constant `solutionLabelConstant`
* `solutionEvolution`: the Euler evolution of the base solution: velocity, pressure and pressure
  force solving the Euler equation along the base parent

## Main results

* `oddData_solutionParent`: the base parent is odd, since the base datum is odd
* `solution_initial_velocity`: at time zero the base velocity is the base datum

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.BaseDatum

open Set Euler.ParentPacketFrames

/-- The common existence time of the base solutions for `|β| ≤ 1`. -/
@[expose] def solutionTime : ℝ :=
  Euler.Static.baseTime 1 uniformL2Amplitude uniformRadius uniformL2Amplitude_nonneg
      (by norm_num [uniformRadius])

/-- The common existence time is positive. -/
theorem solutionTime_pos : 0 < solutionTime :=
  Euler.Static.baseTime_pos 1 uniformL2Amplitude uniformRadius uniformL2Amplitude_nonneg
      (by norm_num [uniformRadius])

/-- The common label constant of the base solutions for `|β| ≤ 1`. -/
@[expose] def solutionLabelConstant : ℝ :=
  Euler.Static.baseLabelConstant 1 uniformL2Amplitude uniformRadius uniformL2Amplitude_nonneg
      (by norm_num [uniformRadius])

variable (β : ℝ) (hβ : |β| ≤ 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)

/-- The parent particle data of the base solution with datum `field (linear β)` at label scale
`ell`. -/
@[expose] def solutionParent : Parent :=
  Euler.Static.baseParent 1 (field (linear β)) uniformL2Amplitude uniformRadius
    uniformL2Amplitude_nonneg (by norm_num [uniformRadius]) (field_uniform_jet β hβ)
    (velocity_divergence (linear β)) ell hell hell1

/-- Label data of the base parent, with constant `solutionLabelConstant`. -/
@[expose] def solutionLabelData : LabelData (solutionParent β hβ ell hell hell1) :=
  Euler.Static.baseLabelData 1 (field (linear β)) uniformL2Amplitude uniformRadius
    uniformL2Amplitude_nonneg (by norm_num [uniformRadius]) (field_uniform_jet β hβ)
    (velocity_divergence (linear β)) ell hell hell1

/-- The Euler evolution of the base solution: velocity, pressure and pressure force solving the
Euler equation along the base parent. -/
@[expose] def solutionEvolution : Evolution (solutionParent β hβ ell hell hell1) :=
  Euler.Static.baseEvolution 1 (field (linear β)) uniformL2Amplitude uniformRadius
    uniformL2Amplitude_nonneg (by norm_num [uniformRadius]) (field_uniform_jet β hβ)
    (velocity_divergence (linear β)) ell hell hell1

/-- The base parent is odd, since the base datum is odd. -/
theorem oddData_solutionParent : OddData (solutionParent β hβ ell hell hell1) :=
  Euler.Static.oddData_baseParent 1 (field (linear β)) uniformL2Amplitude uniformRadius
    uniformL2Amplitude_nonneg (by norm_num [uniformRadius]) (field_uniform_jet β hβ)
    (velocity_divergence (linear β)) ell hell hell1 (velocity_odd (linear β))

/-- At time zero the base velocity is the base datum. -/
theorem solution_initial_velocity (x : ℝ^3) :
    (solutionParent β hβ ell hell hell1).velocity.field ⟨0,le_rfl,solutionTime_pos.le⟩ x=
      velocity (linear β) x :=
  Euler.Static.baseParent_initial_velocity 1 (field (linear β)) uniformL2Amplitude uniformRadius
    uniformL2Amplitude_nonneg (by norm_num [uniformRadius]) (field_uniform_jet β hβ)
    (velocity_divergence (linear β)) ell hell hell1 x

omit β hβ ell hell hell1 in
/-- The common label constant is at least one. -/
theorem one_le_solutionLabelConstant : 1 ≤ solutionLabelConstant :=
  (solutionLabelData 0 (by norm_num) 1 zero_lt_one le_rfl).K_one

end Euler.BaseDatum
