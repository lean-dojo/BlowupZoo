/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Base.Euler.Data.Input
public import Euler.Construction.Parent.Evolution.Sobolev.Basic
public import Euler.Construction.Base.Euler.Sign

/-!
# The initial induction state

The induction of §5.6 and §5.7 starts from the base solution `U_B` of §5.1 of the paper, restricted
to a short uniform time. The pressure force of the static Euler construction, rescaled by `ε⁻²`, is
a smooth L² field at every time with continuous L² jets. Together with the velocity this gives
`SobolevData` for the base evolution, so its Euler equation holds strongly in every Sobolev order.
`initialTime` shortens `solutionTime` to the guard time of `Euler.BaseGuards`, on which the
low-order guards hold. The restricted parent, label data, evolution, Sobolev data, oddness and low
bounds are the initial induction state. The initial strain equals `linear β` on the plateau
`‖ell·x‖ < 1`, and strain and curvature are bounded by `initialCoefficientCost` for every `|β| ≤ 1`.

## Main definitions

* `Euler.BaseDatum.solutionSobolevData`: Sobolev data for the base evolution with datum
  `field (linear β)`
* `Euler.BaseDatum.initialTime`: the initial time: the guard time of the base parent,
  `guardTime solutionTime solutionLabelConstant`
* `Euler.BaseDatum.initialCoefficientCost`: the uniform strain and curvature bound
  `coefficientCost solutionLabelConstant` of the base parents
* `Euler.BaseDatum.initialParent`: the base parent restricted to `[0, initialTime]`
* `Euler.BaseDatum.initialLabelData`: the label data of the restricted base parent
* `Euler.BaseDatum.initialEvolution`: the Euler evolution of the restricted base parent
* `Euler.BaseDatum.initialSobolevData`: the Sobolev data of the restricted base evolution
* `Euler.BaseDatum.initialLowBounds`: low-order bounds for the restricted base parent

## Main results

* `localForceField_jetLp_continuous`: the L² jets of the force field are continuous in time
* `Euler.BaseDatum.initialTime_small`: the two short-time guards `c·T ≤ 1/4` and
  `firstSignRate c c·T ≤ 1/4` at the initial time
* `Euler.BaseDatum.oddData_initialParent`: the restricted base parent is odd
* `Euler.BaseDatum.initial_velocity`: at time zero the restricted base velocity is the base datum
* `Euler.BaseDatum.solution_initialStrain`: on the plateau `‖ell·x‖ < 1` the initial strain of the
  base parent is `linear β`
* `Euler.BaseDatum.initialStrain_plateau`: on the plateau `‖ell·x‖ < 1` the initial strain of the
  restricted base parent is `linear β`
* `Euler.BaseDatum.initial_strain_bound`: the strain of the restricted base parent is bounded by
  `initialCoefficientCost`
* `Euler.BaseDatum.initial_curvature_bound`: the curvature of the restricted base parent is bounded
  by `initialCoefficientCost`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1, 5.6 and 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14, 16.1 to 16.3 and 17.2.
-/

public section

noncomputable section

namespace Euler.Static

open Set ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  Euler.AllOrderCorrectionData Euler.AllOrderDriftCorrection

variable (P : ℝ) [Fact (0 < P)] (u : SmoothL2Field ℝ^3) (C R : ℝ)
  (hC : 0 ≤ C) (hR : 0 ≤ R) (hu : u.HasJetBound C R) (hdiv : ∀ x, divergence u.field x = 0)

/-- The rescaled pressure force `ε⁻² ∇p(t/ε)` at time `t ∈ [0,ε]` as a smooth L² field. -/
def localForceField (t : Icc (0 : ℝ) (amplitude P C R hC hR)) : SmoothL2Field ℝ^3 :=
  SmoothL2Field.mapField (((amplitude P C R hC hR)⁻¹)^2 • ContinuousLinearMap.id ℝ ℝ^3)
    ((exactPacket P u C R hC hR hu hdiv).pressure.zeroGraphField
      (Euler.TimeRescaling.timeMap (amplitude P C R hC hR) (amplitude_pos P C R hC hR) t))

/-- The L² force field agrees pointwise with `localForce`. -/
private theorem localForceField_apply (t : Icc (0 : ℝ) (amplitude P C R hC hR)) (x : ℝ^3) :
    (localForceField P u C R hC hR hu hdiv t).field x=localForce P u C R hC hR hu hdiv (t,x) := by
  change ((amplitude P C R hC hR)⁻¹)^2 •
    ((exactPacket P u C R hC hR hu hdiv).pressure.zeroGraphField _).field x = _
  rw [FieldTower.zeroGraphField_apply]
  change ((amplitude P C R hC hR)⁻¹)^2 •
    (exactPacket P u C R hC hR hu hdiv).pressure.pointField _ _ =
      ((amplitude P C R hC hR)⁻¹)^2 •
        Euler.Constant.force (exactPacket P u C R hC hR hu hdiv)
            ((amplitude P C R hC hR)⁻¹*(t : ℝ),x)
  have ht :=
      (Euler.TimeRescaling.timeMap (amplitude P C R hC hR) (amplitude_pos P C R hC hR) t).property
  change (t : ℝ)/amplitude P C R hC hR ∈ Icc (0 : ℝ) 1 at ht
  have he : (amplitude P C R hC hR)⁻¹*(t : ℝ)=(t : ℝ)/amplitude P C R hC hR := by ring
  rw [he]
  simp only [Euler.Constant.force,ExactLiftedPacket.rawPressure,FieldTower.rawField,
    projIcc_of_mem zero_le_one ht]
  rfl

/-- The L² jets of the force field are continuous in time. -/
private theorem localForceField_jetLp_continuous (n : ℕ) :
    Continuous (fun t ↦ (localForceField P u C R hC hR hu hdiv t).jetLp n) :=
  SmoothL2Field.continuous_jetLp_mapField _ _
    (fun n ↦ ((exactPacket P u C R hC hR hu hdiv).pressure.zeroGraphField_jetLp_continuous n).comp
      (Euler.TimeRescaling.timeMap (amplitude P C R hC hR)
          (amplitude_pos P C R hC hR)).continuous) n

end Euler.Static

namespace Euler.Static

open Set EulerSmoothLimit EulerLpTranslation Euler.ParentPacketFrames

variable (P : ℝ) [Fact (0 < P)] (u : SmoothL2Field ℝ^3) (C R : ℝ)
  (hC : 0 ≤ C) (hR : 0 ≤ R) (hu : u.HasJetBound C R)
  (hdiv : ∀ x, divergence u.field x = 0) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)

/-- Sobolev data for the base evolution: velocity and force as smooth L² fields with continuous
jets. -/
def baseSobolevData : SobolevData (baseEvolution P u C R hC hR hu hdiv ell hell hell1) where
  velocity t := localField P u C R hC hR hu hdiv (baseInclusion P C R hC hR t)
  force t := localForceField P u C R hC hR hu hdiv (baseInclusion P C R hC hR t)
  velocity_match t x :=
      (localField_apply P u C R hC hR hu hdiv (baseInclusion P C R hC hR t) x).symm
  force_match t x :=
      (localForceField_apply P u C R hC hR hu hdiv (baseInclusion P C R hC hR t) x).symm
  velocity_continuous n := (localField_jetLp_continuous P u C R hC hR hu hdiv n).comp
    (baseInclusion P C R hC hR).continuous
  force_continuous n := (localForceField_jetLp_continuous P u C R hC hR hu hdiv n).comp
    (baseInclusion P C R hC hR).continuous

end Euler.Static

namespace Euler.BaseDatum

open Euler.ParentPacketFrames

/-- Sobolev data for the base evolution with datum `field (linear β)`. -/
def solutionSobolevData (β : ℝ) (hβ : |β| ≤ 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1) :
    SobolevData (solutionEvolution β hβ ell hell hell1) :=
  Euler.Static.baseSobolevData 1 (field (linear β)) uniformL2Amplitude uniformRadius
    uniformL2Amplitude_nonneg (by norm_num [uniformRadius]) (field_uniform_jet β hβ)
    (velocity_divergence (linear β)) ell hell hell1

end Euler.BaseDatum

namespace Euler.BaseDatum

open Set InnerProductSpace ContinuousLinearMap EulerSmoothLimit Euler.ParentPacketFrames
  Euler.BaseGuards

/-- The initial time: the guard time of the base parent,
`guardTime solutionTime solutionLabelConstant`. -/
@[expose] def initialTime : ℝ := guardTime solutionTime solutionLabelConstant

/-- The initial time is positive. -/
theorem initialTime_pos : 0 < initialTime :=
  guardTime_pos _ _ solutionTime_pos

/-- The initial time is at most the existence time. -/
theorem initialTime_le : initialTime ≤ solutionTime := guardTime_le _ _

/-- The initial time is at most one. -/
theorem initialTime_le_one : initialTime ≤ 1 := guardTime_le_one _ _

/-- The uniform strain and curvature bound `coefficientCost solutionLabelConstant` of the base
parents. -/
@[expose] def initialCoefficientCost : ℝ := coefficientCost solutionLabelConstant

/-- The strain and curvature bound of the base parents is nonnegative. -/
theorem initialCoefficientCost_nonneg : 0 ≤ initialCoefficientCost := coefficientCost_nonneg _

/-- The two short-time guards `c·T ≤ 1/4` and `firstSignRate c c·T ≤ 1/4` at the initial time. -/
theorem initialTime_small :
    initialCoefficientCost*initialTime ≤ 1/4 ∧
      Euler.PacketFirstPressureSign.firstSignRate initialCoefficientCost
        initialCoefficientCost*initialTime ≤ 1/4 :=
  guardTime_small _ _

variable (β : ℝ) (hβ : |β| ≤ 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)

/-- The base parent restricted to `[0, initialTime]`. -/
@[expose] def initialParent : Parent :=
  (solutionParent β hβ ell hell hell1).restrictTime initialTime initialTime_pos initialTime_le

/-- The label data of the restricted base parent. -/
@[expose] def initialLabelData : LabelData (initialParent β hβ ell hell hell1) :=
  (solutionLabelData β hβ ell hell hell1).restrictTime initialTime initialTime_pos initialTime_le

/-- The Euler evolution of the restricted base parent. -/
@[expose] def initialEvolution : Evolution (initialParent β hβ ell hell hell1) :=
  (solutionEvolution β hβ ell hell hell1).restrictTime initialTime initialTime_pos initialTime_le

/-- The Sobolev data of the restricted base evolution. -/
def initialSobolevData : SobolevData (initialEvolution β hβ ell hell hell1) :=
  (solutionSobolevData β hβ ell hell hell1).restrictTime initialTime initialTime_pos initialTime_le

/-- The restricted base parent is odd. -/
theorem oddData_initialParent : OddData (initialParent β hβ ell hell hell1) :=
  (oddData_solutionParent β hβ ell hell hell1).restrictTime initialTime initialTime_pos
      initialTime_le

/-- Low-order bounds for the restricted base parent. -/
@[expose] def initialLowBounds : LowBounds (initialParent β hβ ell hell hell1) :=
  lowBounds (solutionLabelData β hβ ell hell hell1)

/-- At time zero the restricted base velocity is the base datum. -/
theorem initial_velocity (x : ℝ^3) :
    (initialParent β hβ ell hell hell1).velocity.field ⟨0,le_rfl,initialTime_pos.le⟩ x=
      velocity (linear β) x :=
  solution_initial_velocity β hβ ell hell hell1 x

/-- On the plateau `‖ell·x‖ < 1` the initial strain of the base parent is `linear β`. -/
private theorem solution_initialStrain (x : ℝ^3) (hx : ‖ell • x‖ < 1) :
    (solutionParent β hβ ell hell hell1).initialStrain.field x=linear β := by
  rw [Parent.initialStrain_apply,Parent.first_apply]
  have he : ((solutionParent β hβ ell hell hell1).velocity.field
      (solutionParent β hβ ell hell hell1).zeroTime : ℝ^3 → ℝ^3)=velocity (linear β) :=
    funext (solution_initial_velocity β hβ ell hell hell1)
  rw [he]
  exact velocity_fderiv_plateau _ (linear_trace β) (ell • x) hx

/-- On the plateau `‖ell·x‖ < 1` the initial strain of the restricted base parent is `linear β`. -/
theorem initialStrain_plateau (x : ℝ^3) (hx : ‖ell • x‖ < 1) :
    (initialParent β hβ ell hell hell1).initialStrain.field x=linear β := by
  change ((solutionParent β hβ ell hell hell1).restrictTime initialTime initialTime_pos
    initialTime_le).initialStrain.field x=linear β
  erw [Parent.restrictTime_initialStrain]
  exact solution_initialStrain β hβ ell hell hell1 x hx

/-- The strain of the restricted base parent is bounded by `initialCoefficientCost`. -/
theorem initial_strain_bound (t : Icc (0 : ℝ) initialTime) (x : ℝ^3) :
    ‖(initialParent β hβ ell hell hell1).strain.field t x‖ ≤ initialCoefficientCost :=
  strain_norm (initialLabelData β hβ ell hell hell1) t x

/-- The curvature of the restricted base parent is bounded by `initialCoefficientCost`. -/
theorem initial_curvature_bound (t : Icc (0 : ℝ) initialTime) (x : ℝ^3) :
    ‖(initialParent β hβ ell hell hell1).curvature.field t x‖ ≤ initialCoefficientCost :=
  curvature_norm (initialLabelData β hβ ell hell hell1) t x

end Euler.BaseDatum
