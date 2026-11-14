/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Base.Euler.Regularity.FlowL2

/-!
# Label bounds for the base flow

The displacement, material velocity and material acceleration of the base flow satisfy the
fixed-order label bound `HasLabelBound K` of `Euler.PacketParentLabelBounds` with one constant
`labelCost`, independent of the derivative order. The constant sums the H⁶ Sobolev coefficient
amplitudes and radii of the three L² jet bounds from
`Euler.Construction.Base.Euler.Regularity.FlowL2`. `labelData` packages the three fields and their
bounds as `LabelData` for the base parent, which is the input format of the packet construction in
§5.1 and §5.6 of the paper.

## Main definitions

* `labelCost`: the label constant `1 + (H⁶ amplitudes of displacement, velocity, acceleration) +
  (Sobolev radii of velocity and acceleration)`
* `labelData`: the label data of the base parent at scale `ell ∈ (0,1]`, with constant `labelCost`

## Main results

* `displacement_labelBound`: the displacement satisfies the label bound with constant `labelCost`
* `velocity_labelBound`: the material velocity satisfies the label bound with constant `labelCost`
* `acceleration_labelBound`: the material acceleration satisfies the label bound with constant
  `labelCost`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 5.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.1 to 16.3.
-/

public section

noncomputable section

namespace Euler.BaseParent.L2Data

open Euler.ParentPacketFrames EulerLpTranslation Euler.ParameterWordGevrey
  Euler.PacketParentLabelBounds Set

variable {I : Input} (L : L2Data I)

/-- The label constant
`1 + (H⁶ amplitudes of displacement, velocity, acceleration) + (Sobolev radii of velocity and
acceleration)`. -/
@[expose] def labelCost : ℝ :=
  1 + sobolevCoefficientAmplitude (Fin 3) 6 L.velocityRadius (I.T*L.C) +
    sobolevCoefficientAmplitude (Fin 3) 6 L.velocityRadius L.C +
    sobolevCoefficientAmplitude (Fin 3) 6 L.accelerationRadius L.accelerationAmplitude +
    sobolevCoefficientRadius (Fin 3) L.velocityRadius +
    sobolevCoefficientRadius (Fin 3) L.accelerationRadius

private theorem costs_nonneg :
    0 ≤ sobolevCoefficientAmplitude (Fin 3) 6 L.velocityRadius (I.T*L.C) ∧
    0 ≤ sobolevCoefficientAmplitude (Fin 3) 6 L.velocityRadius L.C ∧
    0 ≤ sobolevCoefficientAmplitude (Fin 3) 6 L.accelerationRadius L.accelerationAmplitude ∧
    0 ≤ sobolevCoefficientRadius (Fin 3) L.velocityRadius ∧
    0 ≤ sobolevCoefficientRadius (Fin 3) L.accelerationRadius :=
  ⟨sobolevCoefficientAmplitude_nonneg 6 L.velocityRadius (I.T*L.C)
      L.velocityRadius_nonneg (mul_nonneg I.T_pos.le L.C_nonneg),
    sobolevCoefficientAmplitude_nonneg 6 L.velocityRadius L.C L.velocityRadius_nonneg L.C_nonneg,
    sobolevCoefficientAmplitude_nonneg 6 L.accelerationRadius L.accelerationAmplitude
      L.accelerationRadius_nonneg L.accelerationAmplitude_nonneg,
    sobolevCoefficientRadius_nonneg L.velocityRadius L.velocityRadius_nonneg,
    sobolevCoefficientRadius_nonneg L.accelerationRadius L.accelerationRadius_nonneg⟩

/-- The label constant is at least one. -/
theorem one_le_labelCost : 1 ≤ L.labelCost := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := L.costs_nonneg
  dsimp [labelCost]
  linarith

/-- The displacement satisfies the label bound with constant `labelCost`. -/
theorem displacement_labelBound (t : Icc (0 : ℝ) I.T) :
    HasLabelBound L.labelCost (L.displacementField t) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := L.costs_nonneg
  apply SmoothL2Field.hasLabelBound_of_jet_bound (L.displacementField t)
    (I.T*L.C) L.velocityRadius L.labelCost (mul_nonneg I.T_pos.le L.C_nonneg)
    L.velocityRadius_nonneg (L.displacementField_bound t)
  · dsimp [labelCost]; linarith
  · dsimp [labelCost]; linarith

/-- The material velocity satisfies the label bound with constant `labelCost`. -/
theorem velocity_labelBound (t : Icc (0 : ℝ) I.T) :
    HasLabelBound L.labelCost (L.velocityField t) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := L.costs_nonneg
  apply SmoothL2Field.hasLabelBound_of_jet_bound (L.velocityField t)
    L.C L.velocityRadius L.labelCost L.C_nonneg L.velocityRadius_nonneg (L.velocityField_bound t)
  · dsimp [labelCost]; linarith
  · dsimp [labelCost]; linarith

/-- The material acceleration satisfies the label bound with constant `labelCost`. -/
theorem acceleration_labelBound (t : Icc (0 : ℝ) I.T) :
    HasLabelBound L.labelCost (L.accelerationField t) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := L.costs_nonneg
  apply SmoothL2Field.hasLabelBound_of_jet_bound (L.accelerationField t)
    L.accelerationAmplitude L.accelerationRadius L.labelCost L.accelerationAmplitude_nonneg
    L.accelerationRadius_nonneg (L.accelerationField_bound t)
  · dsimp [labelCost]; linarith
  · dsimp [labelCost]; linarith

/-- The label data of the base parent at scale `ell ∈ (0,1]`, with constant `labelCost`. -/
@[expose] def labelData (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1) :
    LabelData (I.parent ell hell hell1) where
  K := L.labelCost
  K_one := L.one_le_labelCost
  displacement := L.displacementField
  velocity := L.velocityField
  acceleration := L.accelerationField
  displacement_match _ _ := rfl
  velocity_match := L.velocityField_apply
  acceleration_match := L.accelerationField_apply
  displacement_bound := L.displacement_labelBound
  velocity_bound := L.velocity_labelBound
  acceleration_bound := L.acceleration_labelBound

end Euler.BaseParent.L2Data
