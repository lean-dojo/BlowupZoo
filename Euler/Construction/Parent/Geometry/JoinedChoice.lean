/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets
public import Euler.Construction.Parent.InitializedState
public import Euler.Construction.Stage.Child.LowBounds
public import Euler.Construction.Stage.InitialExact

/-!
# Choosing the joined packet

A stage `j > J` of the inductive step (§5.7 of the paper) builds its packet over a positive history
interval. `GeometryJoinedChoice` bundles what this joined step selects for a frequency `k`: the
truncation guard, a correction budget `Q`, a graph flow whose coefficient is the lifted packet
coefficient of `Q`, label data for the child parent with constant `k^80` as in (3.16), the
displacement bound `k^(-1/4)`, and the two source errors of the state `S`.
`exists_geometryJoinedChoice` produces such a choice from the frequency guard, the label bound, the
scale bound `ℓ⁻¹ ≤ k^(3/4)`, and the hypothesis that the terminal data of the input agree with the
geometry. From a choice, `parent` and `state` give the child parent and its smooth state.

## Main definitions

* `GeometryJoinedChoice`: the choices of the joined step at frequency `k`.
* `GeometryJoinedChoice.parent`, `GeometryJoinedChoice.state`: the child parent and its state.

## Main results

* `exists_geometryJoinedChoice`: a joined choice exists above the frequency guard.
* `GeometryJoinedChoice.state_label_constant`: the child state has label constant `k^80`.

## Implementation notes

The section `ConstructorInjectivity` makes `Parent.child` locally irreducible so that elaborating
the structure does not unfold the child.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14 and 17.2.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set Euler.PacketTerminalDatum Euler.PacketSourceFrequency Euler.PacketUniformSource
  Euler.AllOrderDriftCorrection Euler.GraphInvariantFlow Euler.PacketPhysicalLowBounds

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (I : Euler.PacketInitial.Input U) (S : SmoothState I.parent)
  (k : ℝ) (hk : UniversalFrequency k)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

section ConstructorInjectivity

attribute [local irreducible] Parent.child

/-- The data selected by the joined step at frequency `k`: budget, graph flow, child labels,
displacement bound and source errors. -/
structure GeometryJoinedChoice where
  /-- The truncation order at frequency k is at least one. -/
  hn : 1 ≤ truncation k
  /-- The correction budget at frequency `k`. -/
  Q : I.CorrectionBudget k hk.four hn
  /-- The graph flow of the corrected packet coefficient, with its bounds. -/
  flow : Euler.PhysicalGraphFlowBounds.Data period I.parent.T
  /-- The graph-flow coefficient satisfies the graph constraint at every time and label. -/
  graph : ∀ t q, graphConstraint k I.normal (flow.A.field t q)=0
  /-- The graph-flow coefficient is exactly the correction of the initialized packet joining its
  history to the terminal datum at truncation k. -/
  coefficient : flow.A=Q.liftedPacketCoefficient period
    (initializedNormalizedField I.meanData I.data rfl I.historyTime I.history_pos I.history_lt
      I.history
      I.geometry.δ I.delta_pos I.terminal I.cutoff_support I.alpha (truncation k) k)
  /-- The label bounds of the child parent, with constant `k^80`. -/
  labels : LabelData (I.parent.child flow k I.normal graph nextEll hnext hnext1)
  /-- The child physical-label bound constant is exactly k^80. -/
  label_constant : labels.K=k^80
  /-- The change-of-labels displacement has norm at most k^(-1/4) throughout [0,T] × ℝ³. -/
  displacement_bound : ∀ (t : Icc (0 : ℝ) I.parent.T) (x : ℝ^3),
    ‖(flow.displacementField k I.normal I.parent.ell I.parent.ell_pos t).field x‖ ≤ k^(-(1/4 : ℝ))
  /-- The joined packet approximation and correction errors satisfy SourceErrors with both
  requested tolerances k^(-1/4). -/
  errors : S.evolution.SourceErrors I.normal I.normal_unit I.coordinates I.support I.support_compact
    Q
    (initializedApproximationResidual I.meanData I.data rfl I.historyTime I.history_pos I.history_lt
      I.history I.geometry.δ I.delta_pos I.terminal I.cutoff_support I.alpha I.agreement
      (truncation k) hn k hk.four)
    k I.geometry I.halfBall I.cutoff_support (k^(-(1/4 : ℝ))) (k^(-(1/4 : ℝ)))

end ConstructorInjectivity

/-- A joined choice exists at every frequency `k` that passes the frequency guard and bounds the
labels and the inverse scale. -/
theorem exists_geometryJoinedChoice
    (hfrequency : I.FrequencyGuard k) (hK : I.label.K ≤ k)
    (hell : I.parent.ell⁻¹ ≤ k ^ (3 / 4 : ℝ)) :
    Nonempty (GeometryJoinedChoice I S k hk nextEll hnext hnext1) := by
  let J := I.label.geometryInputs I.low I.normal I.normal_unit I.coordinates
    I.support I.support_compact I.historyTime I.history_pos I.history_lt I.frame I.geometry
        I.halfBall
    I.historyTime⁻¹ I.parent.T⁻¹ (I.history_lt.le.trans I.total_le_one) le_rfl I.total_le_one le_rfl
    I.neighborhood I.neighborhood_measurable I.neighborhood_open I.support_subset
        I.neighborhood_bound
  have hp := I.label.geometry_uniform_primitives I.low I.normal I.normal_unit I.coordinates
    I.support I.support_compact I.historyTime I.history_pos I.history_lt I.frame I.geometry
        I.halfBall
    I.historyTime⁻¹ I.parent.T⁻¹ (I.history_lt.le.trans I.total_le_one) le_rfl I.total_le_one le_rfl
    I.neighborhood I.neighborhood_measurable I.neighborhood_open I.support_subset
        I.neighborhood_bound
    I.terminal I.delta_pos I.delta_le_one
  obtain ⟨hn,Q,G,hgraph,hG,herror,hdisplacement,LC,hLC⟩ := I.label.joined_uniform_child
    S.evolution.inverse I.low
    I.normal I.normal_unit I.coordinates I.support I.support_compact
    I.historyTime I.history_pos I.history_lt J I.geometry.δ I.delta_pos I.delta_le_one
    I.terminal I.cutoff_support I.alpha I.alpha_pos (profileEnvelope I.parameterSize) hp.1 hp.2.1
    k hk (hp.2.2.trans hfrequency) hK hell nextEll hnext hnext1
  refine ⟨⟨hn,Q,G,hgraph,hG,LC,hLC,hdisplacement,?_⟩⟩
  intro t x
  constructor
  · exact (herror t x).1
  · erw [pressureTerm_eq_coefficient]
    exact (herror t x).2

namespace GeometryJoinedChoice

variable (F : GeometryJoinedChoice I S k hk nextEll hnext hnext1)

/-- The child parent of a joined choice. -/
@[expose] def parent : Parent := I.parent.child F.flow k I.normal F.graph nextEll hnext hnext1

/-- The smooth child state of a joined choice, for a support symmetric under `x ↦ -x`. -/
@[expose] def state (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support) : SmoothState F.parent :=
  S.joinedChild I.low I.normal I.normal_unit I.coordinates I.support I.support_compact hSym
    I.geometry.δ I.delta_pos I.terminal I.cutoff_support I.alpha (truncation k) F.hn k hk.four
    I.historyTime I.history_pos I.history_lt F.Q F.flow F.coefficient F.graph nextEll hnext hnext1
        F.labels

/-- The label constant of the child state is `k^80`. -/
theorem state_label_constant (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support) :
    (state I S k hk nextEll hnext hnext1 F hSym).labels.K=k^80 := F.label_constant

end GeometryJoinedChoice
end Euler.ParentPacketFrames
