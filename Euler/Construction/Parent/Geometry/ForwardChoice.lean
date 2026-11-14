/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets
public import Euler.Construction.Parent.InitializedState
public import Euler.Construction.Stage.Child.ForwardLowBounds
public import Euler.Construction.Parent.Forward.Uniform.Costs

/-!
# Choosing the forward packet

The forward step starts a packet from zero history at activation time `0`, the first normal stage
`j = J` of §5.4 (ii) of the paper. `GeometryForwardInput` collects its data: a parent with label
data and low bounds, a unit normal with reference coordinates, a compact support inside an open
neighbourhood of radius `1/2`, an older frame at time zero with its forward guards, and the
positivity of `δ` and of the child scale. From it come the transverse and mean data, the parameter
size, the primary amplitude `alpha`, the frequency guard and the correction budget.

`GeometryForwardChoice` bundles what the forward step selects at frequency `k`: the correction
budget, the graph flow, child labels with constant `k^80` as in (3.16), the displacement bound
`k^(-1/4)` and the source errors. `exists_geometryForwardChoice` produces one under the frequency
guard, the label bound and `ℓ⁻¹ ≤ k^(3/4)`.

## Main definitions

* `GeometryForwardInput`: the data of a forward step.
* `GeometryForwardChoice`: the choices of the forward step at frequency `k`.

## Main results

* `exists_geometryForwardChoice`: a forward choice exists above the frequency guard.

## Implementation notes

The section `ConstructorInjectivity` makes `Parent.child` locally irreducible while the structure
`GeometryForwardChoice` elaborates, so that its fields do not unfold the child.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 17.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketSourceGeometry
  Euler.PacketCylinderField Euler.PacketTerminalDatum Euler.PacketSourceFrequency
  Euler.PacketUniformSource Euler.AllOrderDriftCorrection Euler.GraphInvariantFlow
  Euler.PacketPhysicalLowBounds

/-- The data of a forward step: parent, labels, low bounds, normal and support, older frame at
time zero and its forward guards. -/
structure GeometryForwardInput (U : Type) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] where
  /-- The parent packet: flow, scale `ℓ` and lifespan `T`. -/
  parent : Parent
  /-- The label bounds of the parent flow. -/
  label : LabelData parent
  /-- The low bounds of the parent source coefficients. -/
  low : LowBounds parent
  /-- The unit normal of the new packet. -/
  normal : ℝ^3
  /-- The packet phase normal has norm one. -/
  normal_unit : ‖normal‖=1
  /-- Coordinates on the plane orthogonal to `normal`. -/
  coordinates : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane normal
  /-- The compact spatial support of the packet. -/
  support : Set ℝ^3
  /-- The packet spatial support is compact. -/
  support_compact : IsCompact support
  /-- The parent lifespan T is at most one. -/
  total_le_one : parent.T ≤ 1
  /-- The older frame at time zero of the parent transverse data. -/
  frame : ParentFrame
      (parent.transverseData normal normal_unit coordinates support support_compact) 0
  /-- The forward guards on the parameters of the frame. -/
  geometry : ForwardGuards frame
  /-- The geometry control radius is at least 1/2. -/
  halfBall : (1/2 : ℝ) ≤ geometry.radius
  /-- An open neighbourhood of the support inside the ball of radius `1/2`. -/
  neighborhood : Set ℝ^3
  /-- The chosen neighborhood of the support is measurable. -/
  neighborhood_measurable : MeasurableSet neighborhood
  /-- The chosen neighborhood of the support is open. -/
  neighborhood_open : IsOpen neighborhood
  /-- The packet support lies in the chosen neighborhood. -/
  support_subset : support ⊆ neighborhood
  /-- Every point of the neighborhood has norm at most 1/2. -/
  neighborhood_bound : ∀ x ∈ neighborhood, ‖x‖ ≤ (1/2 : ℝ)
  /-- The closed support of innerCutoff lies inside the packet support. -/
  cutoff_support : tsupport innerCutoff ⊆ support
  /-- The packet width δ is strictly positive. -/
  delta_pos : 0 < geometry.δ
  /-- The packet width δ is at most one. -/
  delta_le_one : geometry.δ ≤ 1
  /-- The proposed child shear is strictly positive. -/
  child_pos : 0 < geometry.hchild

namespace GeometryForwardInput

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (I : GeometryForwardInput U)

/-- The transverse data of the forward input. -/
abbrev data : Data U :=
  I.parent.transverseData I.normal I.normal_unit I.coordinates I.support I.support_compact
/-- The mean data of the forward input. -/
abbrev meanData : Euler.MeanPacketProvider.Data := I.parent.meanData I.low
/-- The agreement between the source coefficients of the mean and transverse data. -/
abbrev agreement : SourceCoefficientAgreement I.meanData I.data :=
  I.parent.sourceAgreement I.normal I.normal_unit I.coordinates I.support I.support_compact I.low

/-- The parameter size of the forward input, which controls all its polynomial bounds. -/
@[expose] def parameterSize : ℝ :=
  I.label.geometryForwardParameterSize I.low I.normal I.normal_unit I.coordinates
  I.support I.support_compact I.frame I.geometry I.parent.T⁻¹ I.geometry.initialCoordinate

/-- The primary amplitude of the forward packet. -/
def alpha : ℝ := I.geometry.primaryAmplitude I.halfBall

/-- The primary amplitude is positive. -/
private theorem alpha_pos : 0 < I.alpha :=
  I.geometry.primaryAmplitude_pos I.halfBall I.delta_pos I.child_pos

/-- The frequency guard `frequencyConstant * parameterSize^frequencyPower ≤ smallPower k`. -/
@[expose]
def FrequencyGuard (k : ℝ) : Prop := frequencyConstant*I.parameterSize^frequencyPower ≤ smallPower k

/-- The correction budget of the forward packet at frequency `k`. -/
abbrev CorrectionBudget (k : ℝ) (hk : 4 ≤ k) (hn : 1 ≤ truncation k) :=
  Budget period I.data.T_pos
    (forwardInitializedCorrectionData I.meanData I.data rfl I.geometry.δ I.delta_pos
      I.geometry.initialCoordinate I.cutoff_support I.alpha I.agreement (truncation k) hn k hk)

end GeometryForwardInput

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (I : GeometryForwardInput U) (S : SmoothState I.parent)
  (k : ℝ) (hk : UniversalFrequency k)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

section ConstructorInjectivity

attribute [local irreducible] Parent.child

/-- The data selected by the forward step at frequency `k`: budget, graph flow, child labels,
displacement bound and source errors. -/
structure GeometryForwardChoice where
  /-- The truncation order at frequency k is at least one. -/
  hn : 1 ≤ truncation k
  /-- The correction budget at frequency `k`. -/
  Q : I.CorrectionBudget k hk.four hn
  /-- The graph flow of the corrected packet coefficient, with its bounds. -/
  flow : Euler.PhysicalGraphFlowBounds.Data period I.parent.T
  /-- The graph-flow coefficient satisfies the graph constraint at every time and label. -/
  graph : ∀ t q, graphConstraint k I.normal (flow.A.field t q)=0
  /-- The graph-flow coefficient is exactly the correction of the forward initialized normalized
  packet at truncation k. -/
  coefficient : flow.A=Q.liftedPacketCoefficient period
    (forwardInitializedNormalizedField I.meanData I.data rfl I.geometry.δ I.delta_pos
      I.geometry.initialCoordinate I.cutoff_support I.alpha (truncation k) k)
  /-- The label bounds of the child parent, with constant `k^80`. -/
  labels : LabelData (I.parent.child flow k I.normal graph nextEll hnext hnext1)
  /-- The child physical-label bound constant is exactly k^80. -/
  label_constant : labels.K=k^80
  /-- The change-of-labels displacement has norm at most k^(-1/4) throughout [0,T] × ℝ³. -/
  displacement_bound : ∀ (t : Icc (0 : ℝ) I.parent.T) (x : ℝ^3),
    ‖(flow.displacementField k I.normal I.parent.ell I.parent.ell_pos t).field x‖ ≤ k^(-(1/4 : ℝ))
  /-- The forward packet approximation and correction errors satisfy ForwardSourceErrors with
  both requested tolerances k^(-1/4). -/
  errors : S.evolution.ForwardSourceErrors I.normal I.normal_unit I.coordinates I.support
    I.support_compact Q
    (forwardInitializedApproximationResidual I.meanData I.data rfl I.geometry.δ I.delta_pos
      I.geometry.initialCoordinate I.cutoff_support I.alpha I.agreement (truncation k) hn k hk.four)
    k I.geometry I.halfBall (k^(-(1/4 : ℝ))) (k^(-(1/4 : ℝ)))

end ConstructorInjectivity

/-- A forward choice exists at every frequency `k` that passes the frequency guard and bounds the
labels and the inverse scale. -/
theorem exists_geometryForwardChoice
    (hfrequency : I.FrequencyGuard k) (hK : I.label.K ≤ k)
    (hell : I.parent.ell⁻¹ ≤ k ^ (3 / 4 : ℝ)) :
    Nonempty (GeometryForwardChoice I S k hk nextEll hnext hnext1) := by
  let J := I.label.geometryForwardInputs I.low I.normal I.normal_unit I.coordinates
    I.support I.support_compact I.frame I.geometry I.halfBall
    I.neighborhood I.neighborhood_measurable I.neighborhood_open I.support_subset
        I.neighborhood_bound
    I.parent.T⁻¹ I.total_le_one le_rfl
  have hp := I.label.geometryForward_uniform_primitives I.low I.normal I.normal_unit I.coordinates
    I.support I.support_compact I.frame I.geometry I.halfBall
    I.parent.T⁻¹ I.total_le_one le_rfl
    I.neighborhood I.neighborhood_measurable I.neighborhood_open I.support_subset
        I.neighborhood_bound
    I.geometry.initialCoordinate I.delta_pos I.delta_le_one
  obtain ⟨hn,Q,G,hgraph,hG,herror,hdisplacement,LC,hLC⟩ := I.label.forward_uniform_child
    S.evolution.inverse I.low
    I.normal I.normal_unit I.coordinates I.support I.support_compact J
    I.geometry.δ I.delta_pos I.delta_le_one I.geometry.initialCoordinate I.cutoff_support I.alpha
        I.alpha_pos
    (profileEnvelope I.parameterSize) hp.1 hp.2.1 k hk (hp.2.2.trans hfrequency)
    hK hell nextEll hnext hnext1
  refine ⟨⟨hn,Q,G,hgraph,hG,LC,hLC,hdisplacement,?_⟩⟩
  intro t x
  constructor
  · exact (herror t x).1
  · erw [forwardPressureTerm_eq_coefficient]
    exact (herror t x).2

namespace GeometryForwardChoice

variable (F : GeometryForwardChoice I S k hk nextEll hnext hnext1)

/-- The child parent of a forward choice. -/
@[expose] def parent : Parent := I.parent.child F.flow k I.normal F.graph nextEll hnext hnext1

/-- The smooth child state of a forward choice, for a support symmetric under `x ↦ -x`. -/
@[expose] def state (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support) : SmoothState F.parent :=
  S.forwardChild I.low I.normal I.normal_unit I.coordinates I.support I.support_compact hSym
    I.geometry.δ I.delta_pos I.geometry.initialCoordinate I.cutoff_support I.alpha
    (truncation k) F.hn k hk.four F.Q F.flow F.coefficient F.graph nextEll hnext hnext1 F.labels

/-- The label constant of the child state is `k^80`. -/
theorem state_label_constant (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support) :
    (state I S k hk nextEll hnext hnext1 F hSym).labels.K=k^80 := F.label_constant

end GeometryForwardChoice
end Euler.ParentPacketFrames
