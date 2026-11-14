/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Smooth.Flow.Geometry.Volume

public import Euler.Construction.Base.Euler.Data.Parent
import Euler.Analysis.Lp.ParameterIntegral
import Euler.Analysis.Smooth.TimeField.Paths.TimeJets

/-!
# L² jet bounds for the base flow

L² Gevrey bounds for the base velocity and its time derivative give L² Gevrey bounds for the
displacement `X − id`, the material velocity and the material acceleration of the base flow. These
are the factorial bounds for `X_B − id`, `X_{B,t}` and `X_{B,tt}` stated at the end of §5.1 of the
paper. The velocity and acceleration bounds compose an L² field with the measure-preserving forward
flow, which enlarges the radius to `flowRadius B R T S = (4R+1)((1+BT)S+2)`. The displacement bound
integrates the jets of the material velocity in time, which costs a factor `T`. The acceleration
source is `∂ₜ u + (∇u) u`, bounded by a product estimate with amplitude `C₁ + 3BR·C`.

## Main definitions

* `L2Data.velocityRadius`: the Gevrey radius of the material velocity, `flowRadius B R T S`
* `L2Data.velocityField`: the material velocity at time `t` as a smooth L² field: the velocity
  composed with the forward flow
* `L2Data.displacementField`: the displacement at time `t` as a smooth L² field
* `L2Data.accelerationProduct`: the transport term `(∇u) u` at time `t` as a smooth L² field
* `L2Data.accelerationSource`: the acceleration source `∂ₜ u + (∇u) u` at time `t`, before
  composition with the flow
* `L2Data.accelerationAmplitude`: the amplitude `C₁ + 3BR·C` of the acceleration source
* `L2Data.accelerationRadius`: the Gevrey radius of the material acceleration,
  `flowRadius B R T accelerationSourceRadius`
* `L2Data.accelerationField`: the material acceleration at time `t` as a smooth L² field: the
  acceleration source composed with the forward flow

## Main results

* `L2Data.velocityField_bound`: L² jet bound for the material velocity with amplitude `C` and radius
  `velocityRadius`
* `L2Data.velocityField_jet`: the jets of the L² material velocity are the jets of the parent
  velocity
* `L2Data.displacement_jet_integral`: each spatial jet of the displacement is the time integral of
  the corresponding jet of the material velocity
* `L2Data.displacement_memLp_and_bound`: every jet of the displacement is in L², with norm at most
  `T·C·velocityRadiusⁿ·(n!)²`
* `L2Data.displacementField_bound`: L² jet bound for the displacement with amplitude `T·C` and
  radius `velocityRadius`
* `L2Data.field_derivative_bound`: sup bound for the jets of `∇u` with amplitude `B R` and radius
  `accelerationSourceRadius`
* `L2Data.accelerationSource_bound`: L² jet bound for the acceleration source
* `L2Data.accelerationField_bound`: L² jet bound for the material acceleration with amplitude
  `accelerationAmplitude` and radius `accelerationRadius`

## Implementation notes

The `private local instance` lines only speed up elaboration.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.BaseParent

open Set MeasureTheory Filter Euler.SmoothBanachFlow Euler.SmoothFlowGevrey EulerLpTranslation
  Euler.Gevrey Euler.VolterraConvolution
open scoped ContDiff BoundedContinuousFunction Interval

private local instance (n : ℕ) : NormedAddCommGroup (ℝ^3 [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (ℝ^3 [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) :=
  inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (ℝ^3 →ᵇ (ℝ^3 [×n]→L[ℝ] ℝ^3)) := inferInstance

/-- L² Gevrey data for a base flow input `I`: the velocity and its time derivative as smooth L²
fields at each time, matching `I.field` and `I.derivative` pointwise, with jet bounds of
amplitude `C`, radius `S` for the velocity and amplitude `C₁`, radius `S₁` for the time
derivative. -/
structure L2Data (I : Input) where
  /-- The velocity at time `t` as a smooth L² field. -/
  velocity : Icc (0 : ℝ) I.T → SmoothL2Field ℝ^3
  /-- The time derivative of the velocity at time `t` as a smooth L² field. -/
  derivative : Icc (0 : ℝ) I.T → SmoothL2Field ℝ^3
  /-- `velocity t` is the input velocity at time `t`. -/
  velocity_match : ∀ t x, (velocity t).field x = I.field.field t x
  /-- `derivative t` is the input time derivative at time `t`. -/
  derivative_match : ∀ t x, (derivative t).field x = I.derivative.field t x
  /-- The amplitude of the L² jet bound on the velocity. -/
  C : ℝ
  /-- The radius of the L² jet bound on the velocity. -/
  S : ℝ
  /-- The amplitude of the L² jet bound on the time derivative. -/
  C₁ : ℝ
  /-- The radius of the L² jet bound on the time derivative. -/
  S₁ : ℝ
  /-- The velocity amplitude is nonnegative. -/
  C_nonneg : 0 ≤ C
  /-- The velocity radius is nonnegative. -/
  S_nonneg : 0 ≤ S
  /-- The time-derivative amplitude is nonnegative. -/
  C₁_nonneg : 0 ≤ C₁
  /-- The time-derivative radius is nonnegative. -/
  S₁_nonneg : 0 ≤ S₁
  /-- The L² jet bound `C Sⁿ (n!)²` on the velocity at every time. -/
  velocity_bound : ∀ t, (velocity t).HasJetBound C S
  /-- The L² jet bound `C₁ S₁ⁿ (n!)²` on the time derivative at every time. -/
  derivative_bound : ∀ t, (derivative t).HasJetBound C₁ S₁

namespace L2Data

variable {I : Input} (L : L2Data I)

/-- The Gevrey radius of the material velocity, `flowRadius B R T S`. -/
@[expose] def velocityRadius : ℝ := flowRadius I.B I.R I.T L.S

/-- The velocity radius `flowRadius B R T S` is nonnegative. -/
theorem velocityRadius_nonneg : 0 ≤ L.velocityRadius :=
  flowRadius_nonneg I.B_nonneg I.R_pos.le I.T_pos.le L.S_nonneg

/-- The material velocity at time `t` as a smooth L² field: the velocity composed with the
forward flow. -/
def velocityField (t : Icc (0 : ℝ) I.T) : SmoothL2Field ℝ^3 :=
  SmoothL2Field.composeField ((flowData I.T I.T_pos.le I.field).forward t)
    (forward_contDiff I.T I.T_pos.le I.field t)
    (forward_measurePreserving I.T I.T_pos.le I.field I.divergence volume t)
    (1+I.B*I.T) (4*I.R+1)
    (add_nonneg zero_le_one (mul_nonneg I.B_nonneg I.T_pos.le))
    (add_nonneg (mul_nonneg (by norm_num) I.R_pos.le) zero_le_one)
    (fun n hn ↦ forward_positive_bound I.T I.T_pos.le I.field I.B I.R I.B_nonneg I.R_pos
      I.small I.bound n hn t)
    (L.velocity t) L.C L.S (L.velocity_bound t)

/-- L² jet bound for the material velocity with amplitude `C` and radius `velocityRadius`. -/
theorem velocityField_bound (t : Icc (0 : ℝ) I.T) :
    (L.velocityField t).HasJetBound L.C L.velocityRadius := by
  unfold velocityField velocityRadius
  apply SmoothL2Field.composeField_bound

/-- The L² material velocity agrees pointwise with the parent velocity. -/
theorem velocityField_apply (t : Icc (0 : ℝ) I.T) (x : ℝ^3) :
    (L.velocityField t).field x=I.velocity.field t x := by
  change (L.velocity t).field ((flowData I.T I.T_pos.le I.field).forward t x)=_
  rw [L.velocity_match,I.velocity_apply]
  rfl

/-- The jets of the L² material velocity are the jets of the parent velocity. -/
private theorem velocityField_jet (n : ℕ) (t : Icc (0 : ℝ) I.T) :
    iteratedFDeriv ℝ n (L.velocityField t).field =
      fun x ↦ I.velocity.jet n t x := by
  rw [show (L.velocityField t).field = (I.velocity.field t : ℝ^3 → ℝ^3) from
    funext (L.velocityField_apply t)]
  exact funext (fun x ↦ (I.velocity.jet_eq n t x).symm)

/-- Each spatial jet of the displacement is the time integral of the corresponding jet of the
material velocity. -/
private theorem displacement_jet_integral (n : ℕ) (t : Icc (0 : ℝ) I.T) (x : ℝ^3) :
    I.displacement.jet n t x =
      ∫ s in (0 : ℝ)..(t : ℝ), extendPath I.T I.T_pos.le (I.velocity.jet n) s x := by
  let f : C(Icc (0 : ℝ) I.T,ℝ^3 [×n]→L[ℝ] ℝ^3) :=
    ⟨fun s ↦ I.velocity.jet n s x,
      (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp (I.velocity.jet n).continuous⟩
  have h := Euler.ContinuousTimeIntegral.eq_initial_add_integral I.T I.T_pos.le f
    (fun s ↦ extendPath I.T I.T_pos.le (I.displacement.jet n) s x)
    (fun s ↦ SmoothTimeField.TimeDerivative.jet_pointwise I.T I.T_pos.le
      I.displacement I.velocity I.displacement_time n x s) t
  have hz : I.displacement.jet n ⟨0,le_rfl,I.T_pos.le⟩ x=0 := by
    rw [I.displacement.jet_eq]
    have he : (I.displacement.field ⟨0,le_rfl,I.T_pos.le⟩ : ℝ^3 → ℝ^3)=0 :=
      funext I.displacement_initial
    rw [he,iteratedFDeriv_zero]
    rfl
  simp only [extendPath,projIcc_of_mem I.T_pos.le t.property,
    projIcc_of_mem I.T_pos.le (show (0 : ℝ) ∈ Icc 0 I.T from ⟨le_rfl,I.T_pos.le⟩),hz,
    zero_add,Euler.ContinuousTimeIntegral.integral_apply,Euler.ContinuousTimeIntegral.realIntegral]
        at h
  exact h

/-- Every jet of the displacement is in L², with norm at most `T·C·velocityRadiusⁿ·(n!)²`. -/
private theorem displacement_memLp_and_bound (n : ℕ) (t : Icc (0 : ℝ) I.T) :
    MemLp (iteratedFDeriv ℝ n (I.displacement.field t : ℝ^3 → ℝ^3)) 2 volume ∧
      (eLpNorm (iteratedFDeriv ℝ n (I.displacement.field t : ℝ^3 → ℝ^3)) 2 volume).toReal ≤
        I.T*L.C*L.velocityRadius^n*(n.factorial : ℝ)^2 := by
  let f : ℝ × ℝ^3 → ℝ^3 [×n]→L[ℝ] ℝ^3 :=
    fun p ↦ extendPath I.T I.T_pos.le (I.velocity.jet n) p.1 p.2
  have hc : Continuous f := by
    have ht := extendPath_continuous I.T I.T_pos.le (I.velocity.jet n)
    dsimp [f]
    fun_prop
  have hb : ∀ s : ℝ, MemLp (fun x ↦ f (s,x)) 2 volume ∧
      (eLpNorm (fun x ↦ f (s,x)) 2 volume).toReal ≤
        L.C*L.velocityRadius^n*(n.factorial : ℝ)^2 := by
    intro s
    have he : (fun x ↦ f (s,x)) =
        iteratedFDeriv ℝ n (L.velocityField (projIcc 0 I.T I.T_pos.le s)).field :=
      (L.velocityField_jet n (projIcc 0 I.T I.T_pos.le s)).symm
    rw [he]
    exact ⟨(L.velocityField _).integrable n,by
      rw [← SmoothL2Field.norm_jetLp]
      exact L.velocityField_bound _ n⟩
  have hp := Euler.LpParameterIntegral.intervalIntegral_memLp_and_bound (t : ℝ) t.property.1
    volume f hc.aestronglyMeasurable (L.C*L.velocityRadius^n*(n.factorial : ℝ)^2)
    (mul_nonneg (mul_nonneg L.C_nonneg (pow_nonneg L.velocityRadius_nonneg n)) (sq_nonneg _))
    (Eventually.of_forall hb)
  have he : (fun x ↦ ∫ s in (0 : ℝ)..(t : ℝ), f (s,x)) =
      iteratedFDeriv ℝ n (I.displacement.field t : ℝ^3 → ℝ^3) := by
    funext x
    exact (displacement_jet_integral (I := I) n t x).symm.trans (I.displacement.jet_eq n t x)
  rw [he] at hp
  refine ⟨hp.1,hp.2.trans ?_⟩
  have ht := mul_le_mul_of_nonneg_right t.property.2
    (mul_nonneg (mul_nonneg L.C_nonneg (pow_nonneg L.velocityRadius_nonneg n))
      (sq_nonneg (n.factorial : ℝ)))
  exact ht.trans_eq (by ring)

/-- The displacement at time `t` as a smooth L² field. -/
@[expose] def displacementField (t : Icc (0 : ℝ) I.T) : SmoothL2Field ℝ^3 where
  field := I.displacement.field t
  smooth := I.displacement.smooth t
  integrable n := by exact (L.displacement_memLp_and_bound n t).1

/-- L² jet bound for the displacement with amplitude `T·C` and radius `velocityRadius`. -/
theorem displacementField_bound (t : Icc (0 : ℝ) I.T) :
    (L.displacementField t).HasJetBound (I.T*L.C) L.velocityRadius := by
  intro n
  rw [SmoothL2Field.norm_jetLp]
  exact (L.displacement_memLp_and_bound n t).2

/-- The radius `4R + S + S₁` used for the acceleration source. -/
@[expose] def accelerationSourceRadius : ℝ := 4*I.R+L.S+L.S₁

/-- The radius `4R + S + S₁` of the acceleration source is nonnegative. -/
theorem accelerationSourceRadius_nonneg : 0 ≤ L.accelerationSourceRadius := by
  have hr := I.R_pos
  have hs := L.S_nonneg
  have hs₁ := L.S₁_nonneg
  dsimp [accelerationSourceRadius]
  positivity

/-- Sup bound for the jets of `∇u` with amplitude `B R` and radius `accelerationSourceRadius`. -/
theorem field_derivative_bound (t : Icc (0 : ℝ) I.T) :
    HasSupBound (fderiv ℝ (I.field.field t : ℝ^3 → ℝ^3))
    (I.B*I.R) L.accelerationSourceRadius := by
  have h : HasSupBound (I.field.field t : ℝ^3 → ℝ^3) I.B I.R :=
    fun n x ↦ field_jet_bound I.T I.field I.B I.R I.bound n t x
  exact (h.derivative I.B_nonneg I.R_pos.le).mono (mul_nonneg I.B_nonneg I.R_pos.le)
    (mul_nonneg (by norm_num) I.R_pos.le) le_rfl
    (by dsimp [accelerationSourceRadius]; linarith [L.S_nonneg,L.S₁_nonneg])

/-- The transport term `(∇u) u` at time `t` as a smooth L² field. -/
def accelerationProduct (t : Icc (0 : ℝ) I.T) : SmoothL2Field ℝ^3 :=
  SmoothL2Field.productField (fderiv ℝ (I.field.field t : ℝ^3 → ℝ^3))
    ((I.field.smooth t).fderiv_right (m := ∞) (by simp)) (L.velocity t)
    (I.B*I.R) L.C L.accelerationSourceRadius (mul_nonneg I.B_nonneg I.R_pos.le) L.C_nonneg
    L.accelerationSourceRadius_nonneg (L.field_derivative_bound t)
    ((L.velocity_bound t).mono L.C_nonneg L.S_nonneg le_rfl
      (by dsimp [accelerationSourceRadius]; linarith [I.R_pos,L.S₁_nonneg]))

/-- The acceleration source `∂ₜ u + (∇u) u` at time `t`, before composition with the flow. -/
def accelerationSource (t : Icc (0 : ℝ) I.T) : SmoothL2Field ℝ^3 :=
  SmoothL2Field.addField (L.derivative t) (L.accelerationProduct t)

/-- The amplitude `C₁ + 3BR·C` of the acceleration source. -/
@[expose] def accelerationAmplitude : ℝ := L.C₁+3*(I.B*I.R)*L.C

/-- The amplitude `C₁ + 3BR·C` of the acceleration source is nonnegative. -/
theorem accelerationAmplitude_nonneg : 0 ≤ L.accelerationAmplitude := by
  have hb := I.B_nonneg
  have hr := I.R_pos
  have hc := L.C_nonneg
  have hc₁ := L.C₁_nonneg
  dsimp [accelerationAmplitude]
  positivity

/-- L² jet bound for the acceleration source. -/
theorem accelerationSource_bound (t : Icc (0 : ℝ) I.T) :
    (L.accelerationSource t).HasJetBound L.accelerationAmplitude L.accelerationSourceRadius := by
  apply SmoothL2Field.HasJetBound.add
  · exact (L.derivative_bound t).mono L.C₁_nonneg L.S₁_nonneg le_rfl
      (by dsimp [accelerationSourceRadius]; linarith [I.R_pos,L.S_nonneg])
  · exact SmoothL2Field.productField_bound _ _ _ _ _ _ _ _ _ _ _

/-- The Gevrey radius of the material acceleration, `flowRadius B R T accelerationSourceRadius`. -/
@[expose] def accelerationRadius : ℝ := flowRadius I.B I.R I.T L.accelerationSourceRadius

/-- The acceleration radius `flowRadius B R T (4R + S + S₁)` is nonnegative. -/
theorem accelerationRadius_nonneg : 0 ≤ L.accelerationRadius :=
  flowRadius_nonneg I.B_nonneg I.R_pos.le I.T_pos.le L.accelerationSourceRadius_nonneg

/-- The material acceleration at time `t` as a smooth L² field: the acceleration source composed
with the forward flow. -/
def accelerationField (t : Icc (0 : ℝ) I.T) : SmoothL2Field ℝ^3 :=
  SmoothL2Field.composeField ((flowData I.T I.T_pos.le I.field).forward t)
    (forward_contDiff I.T I.T_pos.le I.field t)
    (forward_measurePreserving I.T I.T_pos.le I.field I.divergence volume t)
    (1+I.B*I.T) (4*I.R+1)
    (add_nonneg zero_le_one (mul_nonneg I.B_nonneg I.T_pos.le))
    (add_nonneg (mul_nonneg (by norm_num) I.R_pos.le) zero_le_one)
    (fun n hn ↦ forward_positive_bound I.T I.T_pos.le I.field I.B I.R I.B_nonneg I.R_pos
      I.small I.bound n hn t)
    (L.accelerationSource t) L.accelerationAmplitude L.accelerationSourceRadius
    (L.accelerationSource_bound t)

/-- L² jet bound for the material acceleration with amplitude `accelerationAmplitude` and radius
`accelerationRadius`. -/
theorem accelerationField_bound (t : Icc (0 : ℝ) I.T) :
    (L.accelerationField t).HasJetBound L.accelerationAmplitude L.accelerationRadius := by
  unfold accelerationField accelerationRadius
  apply SmoothL2Field.composeField_bound

/-- The L² material acceleration agrees pointwise with the parent acceleration. -/
theorem accelerationField_apply (t : Icc (0 : ℝ) I.T) (x : ℝ^3) :
    (L.accelerationField t).field x=I.acceleration.field t x := by
  change (L.derivative t).field ((flowData I.T I.T_pos.le I.field).forward t x) +
    fderiv ℝ (I.field.field t : ℝ^3 → ℝ^3) ((flowData I.T I.T_pos.le I.field).forward t x)
      ((L.velocity t).field ((flowData I.T I.T_pos.le I.field).forward t x)) = _
  rw [L.derivative_match,L.velocity_match,I.acceleration_apply,accelerationFamily_apply]

end L2Data
end Euler.BaseParent
