/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Parent.Budgets.HomogeneousPacketLowBounds
public import Euler.Construction.Parent.InitializedState
public import Euler.Construction.Parent.Budgets.FirstPacketLowGuards
import Euler.Construction.Parent.Forward.InitialSupport
public import Euler.Construction.Base.Packet.UniformCosts
public import Euler.Packets

/-!
# The first packet over the base solution

The first packet comes from the packet construction of Proposition 3.1, applied once over the
restricted base solution as in §5.6 of the paper. The transverse data use the normal `e₀`, the frame
direction `e₁` and the support `tsupport innerCutoff`. Along the packet, the primary amplitude
`|m|·|v|` is at most `firstRatio` and the flux `⟨m, M v⟩` is nonnegative. The base velocity gradient
and pressure-force gradient are bounded by `initialCoefficientCost`. Given a correction budget, a
physical graph flow and label data, `firstPacketState` is the resulting smooth child state and
`firstPacketLowBounds` its low-order bounds. `FirstPacketChoice` bundles one such choice at
truncation `truncation k`, with label constant `k⁸⁰` and source errors at most `k^{−1/4}`.
`exists_firstPacketChoice` shows one exists under the frequency guard, `K ≤ k` and
`ell⁻¹ ≤ k^{3/4}`. The structure is declared with `Parent.child` and `initialParent`
irreducible so that its fields elaborate without unfolding the base flow.

## Main definitions

* `firstPacketData`: the transverse packet data of the first packet over the restricted base parent
* `firstPacketMeanData`: the mean packet data of the restricted base parent and its low bounds
* `firstPacketState`: the smooth child state produced by the first packet from a correction budget
  `Q`, a physical graph flow `G` and label data
* `firstPacketLowBounds`: low-order bounds for the first child, given homogeneous source errors
  `ev`, `ep` and the localized smallness condition on `[0,T]`
* `FirstPacketChoice.parent`: the child parent of a first-packet choice
* `FirstPacketChoice.state`: the smooth child state of a first-packet choice
* `FirstPacketChoice.lowBounds`: low-order bounds for the child of a first-packet choice, under the
  localized smallness condition

## Main results

* `firstPacket_primary_size`: the first packet has primary amplitude `|m|·|v| ≤ firstRatio`
* `firstPacket_primary_flux`: the first packet has nonnegative primary flux `⟨m, M v⟩ ≥ 0`
* `packetBase_physical_strain`: the base velocity gradient is bounded by `initialCoefficientCost` on
  `[0,T]`
* `packetBase_physical_force`: the gradient of the base pressure force is bounded by
  `initialCoefficientCost` on `[0,T]`
* `firstPacketAgreement`: the mean and transverse source coefficients of the first packet agree
* `exists_firstPacketChoice`: a first-packet choice exists when `δ ≤ 1`, the shear is positive, the
  output cost is at most `smallPower k`, `solutionLabelConstant ≤ k` and `ell⁻¹ ≤ k^{3/4}`
* `FirstPacketChoice.state_label_constant`: the child label constant is `k⁸⁰`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.6 and Proposition 3.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 13.1, 16.2 and 16.3.
-/

public section

noncomputable section

namespace Euler.BaseDatum

open Set InnerProductSpace Euler.ParentPacketFrames Euler.BaseGuards Euler.PacketSupport
  Euler.PacketFirstLowBounds

variable (β : ℝ) (hβ : |β| ≤ 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
  (T : ℝ) (hT : 0 < T) (hTB : T ≤ initialTime)

/-- The transverse packet data of the first packet over the restricted base parent. -/
@[expose] def firstPacketData : Euler.TransversePacketProvider.Data FirstPlane :=
  (packetBaseParent β hβ ell hell hell1 T hT hTB).transverseData
    firstNormal firstNormal_unit firstFrame support compact

/-- The first packet has primary amplitude `|m|·|v| ≤ firstRatio`. -/
theorem firstPacket_primary_size (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ‖(firstPacketData β hβ ell hell hell1 T hT hTB).normal.field t x‖*
      ‖Euler.PacketForwardFactorization.canonicalVelocity
        (firstPacketData β hβ ell hell hell1 T hT hTB) firstCoordinate t x‖ ≤ firstRatio := by
  apply primary_size_le (firstPacketData β hβ ell hell hell1 T hT hTB)
    initialCoefficientCost initialCoefficientCost_nonneg x
    (fun s ↦ packetBase_strain_bound β hβ ell hell hell1 T hT hTB s x)
    (packetBase_short T hTB) firstCoordinate
  · change ‖((packetBaseParent β hβ ell hell hell1 T hT hTB).transverseData
      firstNormal firstNormal_unit firstFrame support compact).normal.field
        (packetBaseParent β hβ ell hell hell1 T hT hTB).zeroTime x‖=1
    rw [source_normal_initial]
    exact firstNormal_unit
  · change ‖((packetBaseParent β hβ ell hell hell1 T hT hTB).transverseData
      firstNormal firstNormal_unit firstFrame support compact).frame.field
        (packetBaseParent β hβ ell hell hell1 T hT hTB).zeroTime x firstCoordinate‖=1
    rw [source_frame_initial,firstCoordinate_map]
    simp

/-- The first packet has nonnegative primary flux `⟨m, M v⟩ ≥ 0`. -/
theorem firstPacket_primary_flux (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    0 ≤ ⟪(firstPacketData β hβ ell hell hell1 T hT hTB).normal.field t x,
      (firstPacketData β hβ ell hell hell1 T hT hTB).M.field t x
        (Euler.PacketForwardFactorization.canonicalVelocity
          (firstPacketData β hβ ell hell hell1 T hT hTB) firstCoordinate t x)⟫_ℝ := by
  apply primary_flux_nonneg (firstPacketData β hβ ell hell hell1 T hT hTB) x firstCoordinate t
  intro hx
  exact (by norm_num : (0 : ℝ) ≤ 1/2).trans
    (firstPacket_pressure_numerator β hβ ell hell hell1 T hT hTB t x hx)

/-- The base velocity gradient is bounded by `initialCoefficientCost` on `[0,T]`. -/
theorem packetBase_physical_strain (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ‖fderiv ℝ
    (fun y ↦ (packetBaseState β hβ ell hell hell1 T hT hTB).evolution.velocity (t,y)) x‖ ≤
      initialCoefficientCost := by
  rw [← (packetBaseState β hβ ell hell hell1 T hT hTB).evolution.strain_at_normalized_inverse t x]
  exact packetBase_strain_bound β hβ ell hell hell1 T hT hTB t _

/-- The gradient of the base pressure force is bounded by `initialCoefficientCost` on `[0,T]`. -/
theorem packetBase_physical_force (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ‖fderiv ℝ ((packetBaseState β hβ ell hell hell1 T hT hTB).evolution.force t) x‖ ≤
      initialCoefficientCost := by
  let E := (packetBaseState β hβ ell hell hell1 T hT hTB).evolution
  have h := packetBase_curvature_bound β hβ ell hell hell1 T hT hTB t
    (ell⁻¹ • E.inverse.field t x)
  erw [E.curvature_eq] at h
  change ‖fderiv ℝ (E.force t)
    ((packetBaseParent β hβ ell hell hell1 T hT hTB).position t
        (ell • (ell⁻¹ • E.inverse.field t x)))‖ ≤ _ at h
  simp only [smul_smul,mul_inv_cancel₀ hell.ne',one_smul] at h
  erw [E.inverse.right_inverse] at h
  exact h

end Euler.BaseDatum

namespace Euler.BaseDatum

open Set Euler.ParentPacketFrames Euler.PacketSupport Euler.AllOrderDriftCorrection
  Euler.GraphInvariantFlow Euler.PacketTerminalDatum Euler.PacketFirstLowBounds EulerMeanHarmonic

variable (β : ℝ) (hβ : |β| ≤ 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
  (T : ℝ) (hT : 0 < T) (hTB : T ≤ initialTime)

/-- The mean packet data of the restricted base parent and its low bounds. -/
@[expose] def firstPacketMeanData : Euler.MeanPacketProvider.Data :=
  (packetBaseParent β hβ ell hell hell1 T hT hTB).meanData
    (packetBaseLowBounds β hβ ell hell hell1 T hT hTB)

/-- The mean and transverse source coefficients of the first packet agree. -/
theorem firstPacketAgreement : Euler.PacketCylinderField.SourceCoefficientAgreement
    (firstPacketMeanData β hβ ell hell hell1 T hT hTB)
    (firstPacketData β hβ ell hell hell1 T hT hTB) :=
  (packetBaseParent β hβ ell hell hell1 T hT hTB).sourceAgreement
    firstNormal firstNormal_unit firstFrame support compact
    (packetBaseLowBounds β hβ ell hell hell1 T hT hTB)

variable (δ : ℝ) (hδ : 0 < δ) (hchild : ℝ)
  (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
  (Q : Budget period hT
    (forwardInitializedCorrectionData (firstPacketMeanData β hβ ell hell hell1 T hT hTB)
      (firstPacketData β hβ ell hell hell1 T hT hTB) rfl δ hδ firstCoordinate
      (subset_refl _) (δ * hchild) (firstPacketAgreement β hβ ell hell hell1 T hT hTB) N hN k hk))
  (G : Euler.PhysicalGraphFlowBounds.Data period T)
  (hG : G.A = Q.liftedPacketCoefficient period
    (forwardInitializedNormalizedField (firstPacketMeanData β hβ ell hell hell1 T hT hTB)
      (firstPacketData β hβ ell hell hell1 T hT hTB) rfl δ hδ firstCoordinate (subset_refl _)
      (δ * hchild) N k))
  (hgraph : ∀ t q, graphConstraint k firstNormal (G.A.field t q) = 0)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

/-- The smooth child state produced by the first packet from a correction budget `Q`, a physical
graph flow `G` and label data. -/
@[expose] def firstPacketState
    (labels : LabelData ((packetBaseParent β hβ ell hell hell1 T hT hTB).child
      G k firstNormal hgraph nextEll hnext hnext1)) :
    SmoothState ((packetBaseParent β hβ ell hell hell1 T hT hTB).child
      G k firstNormal hgraph nextEll hnext hnext1) :=
  (packetBaseState β hβ ell hell hell1 T hT hTB).forwardChild
    (packetBaseLowBounds β hβ ell hell hell1 T hT hTB)
    firstNormal firstNormal_unit firstFrame support compact symmetric
    δ hδ firstCoordinate (subset_refl _)
        (δ*hchild) N hN k hk Q G hG hgraph nextEll hnext hnext1 labels

/-- Low-order bounds for the first child, given homogeneous source errors `ev`, `ep` and the
localized smallness condition on `[0,T]`. -/
@[expose] def firstPacketLowBounds (hquarter : ell ≤ 1 / 4) (hδ1 : δ ≤ 1) (hhchild : 0 ≤ hchild)
    (ev ep : ℝ)
    (herr : (packetBaseState β hβ ell hell hell1 T hT hTB).evolution.HomogeneousSourceErrors
      firstNormal firstNormal_unit firstFrame support compact Q
      (forwardInitializedApproximationResidual (firstPacketMeanData β hβ ell hell hell1 T hT hTB)
        (firstPacketData β hβ ell hell hell1 T hT hTB) rfl δ hδ firstCoordinate (subset_refl _)
        (δ * hchild)
        (firstPacketAgreement β hβ ell hell hell1 T hT hTB) N hN k hk)
      k δ hchild firstCoordinate ev ep)
    (hsmall : (initialCoefficientCost + 2 * initialCoefficientCost * δ * (hchild * firstRatio) + ep)
      * (T ^ 2 / 2) +
      initialCoefficientCost * T +
      boundaryLocalizationC2 * (initialCoefficientCost + hchild * firstRatio + ev) * ell ^ 3 * T ≤
        1 / 2) :
    LowBounds ((packetBaseParent β hβ ell hell hell1 T hT hTB).child
      G k firstNormal hgraph nextEll hnext hnext1) :=
  (packetBaseState β hβ ell hell hell1 T hT hTB).evolution.firstChildLowBounds
    (packetBaseLowBounds β hβ ell hell hell1 T hT hTB)
    firstNormal firstNormal_unit firstFrame support compact δ hδ hδ1 hchild hhchild
    firstCoordinate (subset_refl _) N hN k hk Q G hG hgraph nextEll hnext hnext1
    rfl hquarter (subset_halfBall.trans Metric.ball_subset_closedBall)
    ev ep initialCoefficientCost initialCoefficientCost herr
    (firstPacket_primary_size β hβ ell hell hell1 T hT hTB)
    (firstPacket_primary_flux β hβ ell hell hell1 T hT hTB)
    (packetBase_physical_strain β hβ ell hell hell1 T hT hTB)
    (packetBase_physical_force β hβ ell hell hell1 T hT hTB) hsmall

end Euler.BaseDatum

namespace Euler.BaseDatum

open Set Euler.ParentPacketFrames Euler.PacketSupport Euler.AllOrderDriftCorrection
  Euler.GraphInvariantFlow Euler.PacketTerminalDatum Euler.PacketSourceFrequency
  Euler.PacketUniformSource Euler.PacketPhysicalLowBounds Euler.PacketFirstLowBounds
  EulerMeanHarmonic

variable (β : ℝ) (hβ : |β| ≤ 1) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
  (T : ℝ) (hT : 0 < T) (hTB : T ≤ initialTime)
  (δ : ℝ) (hδ : 0 < δ) (hchild k : ℝ) (hk : UniversalFrequency k)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

section ConstructorInjectivity

attribute [local irreducible] Parent.child initialParent

/-- One first-packet construction at frequency `k`: the truncation order is at least one, `Q` is
a correction budget, `G` a physical graph flow satisfying the graph constraint and matching
the lifted coefficient, `labels` label data of the child with constant `k⁸⁰`, and the
homogeneous source errors are at most `k^{−1/4}`. -/
structure FirstPacketChoice where
  /-- The truncation order is at least one. -/
  hn : 1 ≤ truncation k
  /-- The correction budget of the first packet. -/
  Q : Budget period hT
    (forwardInitializedCorrectionData (firstPacketMeanData β hβ ell hell hell1 T hT hTB)
      (firstPacketData β hβ ell hell hell1 T hT hTB) rfl δ hδ firstCoordinate
      (subset_refl _) (δ*hchild) (firstPacketAgreement β hβ ell hell hell1 T hT hTB)
      (truncation k) hn k hk.four)
  /-- The physical graph flow of the first packet. -/
  G : Euler.PhysicalGraphFlowBounds.Data period T
  /-- The graph flow satisfies the graph constraint for the normal `firstNormal`. -/
  graph : ∀ t q, graphConstraint k firstNormal (G.A.field t q)=0
  /-- The lifted velocity of the graph flow is the lifted packet coefficient of the budget. -/
  coefficient : G.A=Q.liftedPacketCoefficient period
    (forwardInitializedNormalizedField (firstPacketMeanData β hβ ell hell hell1 T hT hTB)
      (firstPacketData β hβ ell hell hell1 T hT hTB) rfl δ hδ firstCoordinate (subset_refl _)
      (δ*hchild) (truncation k) k)
  /-- Label data for the child of the restricted base parent along the graph flow. -/
  labels : LabelData ((packetBaseParent β hβ ell hell hell1 T hT hTB).child
    G k firstNormal graph nextEll hnext hnext1)
  /-- The label constant of the child is `k⁸⁰`. -/
  label_constant : labels.K=k^80
  /-- The homogeneous source errors of the base evolution are at most `k^{−1/4}`. -/
  errors : (packetBaseState β hβ ell hell hell1 T hT hTB).evolution.HomogeneousSourceErrors
    firstNormal firstNormal_unit firstFrame support compact Q
    (forwardInitializedApproximationResidual (firstPacketMeanData β hβ ell hell hell1 T hT hTB)
      (firstPacketData β hβ ell hell hell1 T hT hTB) rfl δ hδ firstCoordinate (subset_refl _)
      (δ*hchild) (firstPacketAgreement β hβ ell hell hell1 T hT hTB) (truncation k) hn k hk.four)
    k δ hchild firstCoordinate (k^(-(1/4 : ℝ))) (k^(-(1/4 : ℝ)))

end ConstructorInjectivity

/-- A first-packet choice exists when `δ ≤ 1`, the shear is positive, the output cost is at most
`smallPower k`, `solutionLabelConstant ≤ k` and `ell⁻¹ ≤ k^{3/4}`. -/
theorem exists_firstPacketChoice (hδ1 : δ ≤ 1) (hh : 0 < hchild)
    (hfrequency : Euler.PacketInitializedOutputCost.uniformConstant *
      (profileEnvelope (firstParameterSize T δ hchild)) ^
        Euler.PacketInitializedOutputCost.uniformPower ≤
        smallPower k)
    (hKk : solutionLabelConstant ≤ k) (hinv : ell⁻¹ ≤ k ^ (3 / 4 : ℝ)) :
    Nonempty
    (FirstPacketChoice β hβ ell hell hell1 T hT hTB δ hδ hchild k hk nextEll hnext hnext1) := by
  let A := packetBaseParent β hβ ell hell hell1 T hT hTB
  let S := packetBaseState β hβ ell hell hell1 T hT hTB
  let H := packetBaseLowBounds β hβ ell hell hell1 T hT hTB
  let J := firstPacketInputs β hβ ell hell hell1 T hT hTB
  have hp := firstPacket_uniform_primitives β hβ ell hell hell1 T hT hTB δ hδ hδ1 hchild hh.le
  obtain ⟨hn,Q,G,hgraph,hG,herror,_,LC,hLC⟩ := S.labels.forward_uniform_child
    S.evolution.inverse H
    firstNormal firstNormal_unit firstFrame support compact J δ hδ hδ1 firstCoordinate
        (subset_refl _)
    (δ*hchild) (mul_pos hδ hh) (profileEnvelope (firstParameterSize T δ hchild)) hp.1 hp.2.1
    k hk hfrequency hKk hinv nextEll hnext hnext1
  refine ⟨⟨hn,Q,G,hgraph,hG,LC,hLC,?_⟩⟩
  intro t x
  constructor
  · erw [A.normalizedPacketVelocity_forwardInitialized H firstNormal firstNormal_unit
      firstFrame support compact δ hδ firstCoordinate (subset_refl _) (δ*hchild)
      (truncation k) hn k hk.four Q S.evolution.inverse t]
    exact (herror t x).1
  · erw [A.normalizedPacketPressure_forwardInitialized H firstNormal firstNormal_unit
      firstFrame support compact δ hδ firstCoordinate (subset_refl _) (δ*hchild)
      (truncation k) hn k hk.four Q S.evolution.inverse t]
    conv_lhs =>
      enter [1, 2]
      erw [forwardPressureTerm_eq_coefficient
        (D := A.transverseData firstNormal firstNormal_unit firstFrame support compact)
        firstCoordinate]
    exact (herror t x).2

namespace FirstPacketChoice

variable (F : FirstPacketChoice β hβ ell hell hell1 T hT hTB δ hδ hchild k hk nextEll hnext hnext1)

/-- The child parent of a first-packet choice. -/
@[expose] def parent : Parent := (packetBaseParent β hβ ell hell hell1 T hT hTB).child
  F.G k firstNormal F.graph nextEll hnext hnext1

/-- The smooth child state of a first-packet choice. -/
@[expose] def state : SmoothState F.parent :=
  firstPacketState β hβ ell hell hell1 T hT hTB δ hδ hchild (truncation k) F.hn k hk.four
    F.Q F.G F.coefficient F.graph nextEll hnext hnext1 F.labels

/-- The child label constant is `k⁸⁰`. -/
theorem state_label_constant : F.state.labels.K=k^80 := F.label_constant

/-- Low-order bounds for the child of a first-packet choice, under the localized smallness
condition. -/
@[expose] def lowBounds (hquarter : ell ≤ 1 / 4) (hδ1 : δ ≤ 1) (hh : 0 ≤ hchild)
    (hsmall :
      (initialCoefficientCost + 2 * initialCoefficientCost * δ * (hchild * firstRatio) + k ^
        (-(1 / 4 : ℝ))) * (T ^ 2 / 2) +
      initialCoefficientCost * T +
      boundaryLocalizationC2 * (initialCoefficientCost + hchild * firstRatio + k ^ (-(1 / 4 : ℝ))) *
        ell ^ 3 * T ≤ 1 / 2) :
    LowBounds F.parent :=
  firstPacketLowBounds β hβ ell hell hell1 T hT hTB δ hδ hchild (truncation k) F.hn k hk.four
    F.Q F.G F.coefficient F.graph nextEll hnext hnext1 hquarter hδ1 hh
    (k^(-(1/4 : ℝ))) (k^(-(1/4 : ℝ))) F.errors hsmall

end FirstPacketChoice
end Euler.BaseDatum
