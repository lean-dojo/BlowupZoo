/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.Divergence
public import Euler.Analysis.Cylinder.Lifted.Exact.JointDifferentiability

/-!
# Divergence-free fields and pressure potentials on the physical graph

A lifted field in `divergenceFreeSpace κ m` with a smooth representative restricts to a classically
divergence-free field on the oscillating graph `θ = k ⟪m, x⟫` when `k κ = 1`
(`divergenceFree_graph`). The second half of the file normalizes the pressure of an exact lifted
packet: the restricted pressure gradient `κ π(t, graph x)` is curl-free, so it has the radial
potential `graphPotential`, which vanishes at the origin and is smooth and jointly continuous. This
is the restriction to the physical graph at the end of §3.6 of the paper.

## Main definitions

* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.graphPressure`: the pressure field of an exact
  lifted packet restricted to the physical graph and scaled by `κ`
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.graphPotential`: the radial potential of the
  restricted pressure, normalized to vanish at the origin
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.rawGraphPotential`: the graph potential extended
  to all times by clamping to `[0, T]`

## Main results

* `divergenceFree_graph`: the restriction to the physical graph of a smooth representative of a
  lifted solenoidal L² field is classically divergence-free
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.graphPressure_joint_continuous`: the restricted
  pressure is jointly continuous in time and space
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.graphPressure_has_potential`: for `k κ = 1` the
  restricted pressure is the gradient of a smooth scalar at each time
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.graphPotential_smooth`: the graph potential is
  smooth in space for `k κ = 1`
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.graphPotential_gradient`: the gradient of the
  graph potential is the restricted pressure
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.rawGraphPotential_smooth`: the extended graph
  potential is smooth in space at every time
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.rawGraphPotential_gradient`: the gradient of the
  extended graph potential is `κ` times the raw pressure on the graph
* `Euler.AllOrderDriftCorrection.ExactLiftedPacket.graphVelocity_divergence`: the restricted
  velocity of an exact lifted packet is divergence-free on the physical graph

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

noncomputable section

namespace Euler.GraphDivergence

open MeasureTheory Set InnerProductSpace Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.ClassicalDivergence Euler.GraphPullback Euler.GraphPressurePotential
  Euler.TransportDerivatives
open scoped ContDiff Topology Gradient

variable (period : ℝ) [Fact (0 < period)]

/-- The restriction to the physical graph of a smooth representative of a lifted solenoidal L² field
is classically divergence-free. -/
private theorem divergenceFree_graph (κ k : ℝ) (hκ : k * κ = 1) (m : ℝ^3)
    (u : LiftL2 period) (hu : u ∈ divergenceFreeSpace period κ m)
    (g : LiftDomain period → ℝ^3)
    (hrep : (u : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∀ x, (∑ i : Fin 3,
      (fderiv ℝ (fun y ↦ g (cylinderGraph period k m y)) x (EuclideanSpace.single i 1)) i) =
        0 := by
  let P : LiftTangent → ℝ^3 := localFieldLift period g 0
  have heq : (fun y ↦ P (graphMap k m y)) = fun y ↦ g (cylinderGraph period k m y) := by
    funext y
    simp only [P,localFieldLift,Prod.fst_zero,Prod.snd_zero,zero_add,graphMap_apply,cylinderGraph]
  have hdir (i : Fin 3) : liftedDirection κ m (EuclideanSpace.single i 1) =
      coordinateDirection κ m i := by
    simp [liftedDirection_apply,coordinateDirection,EuclideanSpace.inner_single_right]
  intro x
  have hzero := sum_fieldDerivative_eq_zero_of_mem_divergenceFreeSpace period κ m u hu g hrep hg
    (cylinderGraph period k m x)
  have hd : fderiv ℝ P (graphMap k m x) =
      fderiv ℝ (localFieldLift period g (cylinderGraph period k m x)) 0 := by
    have h := (fderiv_localFieldLift_cover period g (graphMap k m x)).symm
    simpa only [P,coveringMap,graphMap_apply,cylinderGraph] using h
  calc
    _ = ∑ i : Fin 3,
        k*(fieldDerivative period (coordinateDirection κ m i) g (cylinderGraph period k m x))
            i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← heq,graph_fderiv P k κ hκ m x (EuclideanSpace.single i 1)
          ((hg 0).differentiable (by simp) _),hdir,hd]
      rfl
    _ = k*(∑ i : Fin 3,
        (fieldDerivative period (coordinateDirection κ m i) g (cylinderGraph period k m x)) i) :=
      (Finset.mul_sum ..).symm
    _ = 0 := by rw [hzero,mul_zero]

end Euler.GraphDivergence

end

end

section

/-! The total pressure of an exact lifted packet has a canonically
normalized scalar pressure on the oscillating graph. -/

noncomputable section

namespace Euler.AllOrderDriftCorrection.ExactLiftedPacket

open Set InnerProductSpace Euler.LiftedGradientSpace Euler.AllOrderCorrectionData
  Euler.GraphPressurePotential Euler.CanonicalGraphPotential
open scoped ContDiff Gradient

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 < T} {A : Data P T} {B : Budget P hT A}
  (S : ExactLiftedPacket P hT A B)

/-- The pressure field of an exact lifted packet restricted to the physical graph and scaled by `κ`.
-/
@[expose] def graphPressure (k : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ^3) : ℝ^3 :=
  A.κ • S.pressure.pointField t (cylinderGraph P k A.direction x)

/-- The restricted pressure is jointly continuous in time and space. -/
theorem graphPressure_joint_continuous (k : ℝ) :
    Continuous (S.graphPressure k).uncurry :=
  (S.pressure.pointField_joint_continuous.comp
    (continuous_fst.prodMk ((Euler.GraphPressurePotential.cylinderGraph_continuous
      P k A.direction).comp continuous_snd))).const_smul A.κ

/-- For `k κ = 1` the restricted pressure is the gradient of a smooth scalar at each time. -/
private theorem graphPressure_has_potential (k : ℝ) (hk : k * A.κ = 1) (t : Icc (0 : ℝ) T) :
    ∃ q : ℝ^3 → ℝ, ContDiff ℝ ∞ q ∧
      ∀ x, ∇ q x = S.graphPressure k t x :=
  gradientSpace_has_graph_potential P A.κ k hk A.direction
    (S.pressure.field t) (S.gradient t) (S.pressure.pointField t)
    (S.pressure.pointField_ae t) (S.pressure.pointField_smooth t)

/-- The radial potential of the restricted pressure, normalized to vanish at the origin. -/
@[expose] def graphPotential (k : ℝ) (t : Icc (0 : ℝ) T) : ℝ^3 → ℝ :=
  radialPotential (S.graphPressure k t)

/-- The graph potential is smooth in space for `k κ = 1`. -/
theorem graphPotential_smooth (k : ℝ) (hk : k * A.κ = 1) (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (S.graphPotential k t) := by
  obtain ⟨q,hq,hgrad⟩ := S.graphPressure_has_potential k hk t
  exact radialPotential_smooth _
    (Continuous.uncurry_left t (S.graphPressure_joint_continuous k)) q hq hgrad

/-- The gradient of the graph potential is the restricted pressure. -/
theorem graphPotential_gradient (k : ℝ) (hk : k * A.κ = 1)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ∇ (S.graphPotential k t) x =
      A.κ • S.pressure.pointField t (cylinderGraph P k A.direction x) := by
  obtain ⟨q,hq,hgrad⟩ := S.graphPressure_has_potential k hk t
  exact radialPotential_gradient _
    (Continuous.uncurry_left t (S.graphPressure_joint_continuous k)) q hq hgrad x

/-- The graph potential extended to all times by clamping to `[0, T]`. -/
@[expose] def rawGraphPotential (k : ℝ) (q : ℝ × ℝ^3) : ℝ :=
  S.graphPotential k (projIcc 0 T hT.le q.1) q.2

/-- The extended graph potential is smooth in space at every time. -/
theorem rawGraphPotential_smooth (k : ℝ) (hk : k * A.κ = 1) (t : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ S.rawGraphPotential k (t,x)) := by
  change ContDiff ℝ ∞ (S.graphPotential k (projIcc 0 T hT.le t))
  exact S.graphPotential_smooth k hk (projIcc 0 T hT.le t)

/-- The gradient of the extended graph potential is `κ` times the raw pressure on the graph. -/
theorem rawGraphPotential_gradient (k : ℝ) (hk : k * A.κ = 1) (t : ℝ) (x : ℝ^3) :
    ∇ (fun y ↦ S.rawGraphPotential k (t,y)) x =
      A.κ • S.rawPressure (t,(x,k*⟪A.direction,x⟫_ℝ)) := by
  change ∇ (S.graphPotential k (projIcc 0 T hT.le t)) x =
    A.κ • S.pressure.pointField (projIcc 0 T hT.le t) (cylinderGraph P k A.direction x)
  exact S.graphPotential_gradient k hk (projIcc 0 T hT.le t) x

/-- The restricted velocity of an exact lifted packet is divergence-free on the physical graph. -/
theorem graphVelocity_divergence (k : ℝ) (hk : k * A.κ = 1)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (∑ i : Fin 3, (fderiv ℝ (fun y ↦
      S.velocity.pointField t (cylinderGraph P k A.direction y)) x
        (EuclideanSpace.single i 1)) i) = 0 :=
  Euler.GraphDivergence.divergenceFree_graph P A.κ k hk A.direction
    (S.velocity.field t) (S.divergence t) (S.velocity.pointField t)
    (S.velocity.pointField_ae t) (S.velocity.pointField_smooth t) x

end Euler.AllOrderDriftCorrection.ExactLiftedPacket

end

end
