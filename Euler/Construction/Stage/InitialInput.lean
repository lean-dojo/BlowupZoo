/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cutoffs.Spatial
import Euler.Packets.Initialized.InitialExact
import Euler.Analysis.Lp.Smooth.Field.Basic
public import Euler.Construction.Parent.Geometry.InitialBounds

/-!
# Inputs for an initial increment

An initial increment is determined by the parent flow, its label and low bounds, the phase
normal, the transverse support, the history time `t₀` and the frame and geometry guards of §4.
`Input` collects these data. From them the oscillatory and mean initial increments of (3.60) are
the solved profiles at time zero, realized as smooth square-integrable fields.

## Main definitions

* `Euler.PacketInitial.Input`: the parent, frame and geometry data of one initial increment.
* `Euler.PacketInitial.Input.high`, `Euler.PacketInitial.Input.mean`: the oscillatory and mean
  initial increments at frequency `k`.

## Main results

* `Euler.PacketInitial.Input.initial_bounds`: the bounds (3.17), with the prefactor `ℓ^{-s}k^s`
  and the decay `exp(−x/8)` of the amplitude for the oscillatory increment.
* `Euler.PacketInitial.Input.initial_support`: both increments are supported in the closed ball
  of radius `2`.
* `Euler.PacketInitial.Input.sameQ_initial`: for every correction, the exact physical velocity at
  time zero is the sum of the two increments.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

section

/-! Smooth square-integrable fields realizing both initial increments. -/

noncomputable section

namespace Euler.PacketTerminalDatum

open Set MeasureTheory Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketCylinderField
  Euler.PhysicalL2Scaling EulerLpTranslation

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

/-- The oscillatory initial increment as a smooth `L²` field. -/
@[expose] def initializedInitialHighField (N : ℕ) (k : ℝ) : SmoothL2Field ℝ^3 where
  field := initializedInitialHigh M D τ hτ hτT B δ hδ ξ hs α N k
  smooth := by
    let G := Euler.PacketInitial.highField
      (fun i (_ : i ≤ N) ↦ initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α i)
      ⟨0, le_rfl, M.T_pos.le⟩ k⁻¹
    exact scale_contDiff M.ℓ _ (G.raw_graph_contDiff ⟨0, le_rfl, M.T_pos.le⟩ k D.m₀)
  integrable n := by
    exact initializedInitialHigh_memLp M D hTime τ hτ hτT B δ hδ ξ hs α N n k

/-- The mean initial increment as a smooth `L²` field. -/
@[expose] def initializedInitialMeanField (N : ℕ) (k : ℝ) : SmoothL2Field ℝ^3 where
  field := initializedInitialMean M D τ hτ hτT B δ hδ ξ hs α N k
  smooth := by
    let G := Euler.PacketInitial.meanField
      (fun i (_ : i ≤ N) ↦ initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α i)
      ⟨0, le_rfl, M.T_pos.le⟩ k⁻¹
    exact scale_contDiff M.ℓ _ (G.raw_graph_contDiff ⟨0, le_rfl, M.T_pos.le⟩ k D.m₀)
  integrable n := by
    exact initializedInitialMean_memLp M D hTime τ hτ hτT B δ hδ ξ hs α N n k

end Euler.PacketTerminalDatum

end

end

section

/-! Parent and geometry inputs for an initial increment. The fields `high` and `mean` are the
solved profiles at time zero, not prescribed bounds. -/

noncomputable section

namespace Euler.PacketInitial

open Set Euler.SpatialCutoffs Euler.ParentPacketFrames Euler.TransversePacketProvider
  Euler.PacketSourceGeometry Euler.PacketCylinderField Euler.PacketTerminalDatum
  Euler.PacketUniformSource Euler.PhysicalL2Scaling Euler.PacketSourceFrequency EulerLpTranslation
  Euler.AllOrderDriftCorrection

/-- The parent, label, frame and geometry data that determine one initial increment. -/
structure Input (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] where
  /-- The parent flow on which the packet is placed. -/
  parent : Parent
  /-- The physical-label bounds of the parent. -/
  label : LabelData parent
  /-- The low-order strain, curvature and lifetime guards of the parent. -/
  low : LowBounds parent
  /-- The unit phase normal `m₀`. -/
  normal : ℝ^3
  /-- The packet phase normal has norm one. -/
  normal_unit : ‖normal‖=1
  /-- An isometry of `U` onto the plane orthogonal to `normal`. -/
  coordinates : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane normal
  /-- The compact transverse support of the packet. -/
  support : Set ℝ^3
  /-- The packet spatial support is compact. -/
  support_compact : IsCompact support
  /-- The history time `t₀`: the parent history is used on `[0, t₀]`, the frame on `[t₀, T]`. -/
  historyTime : ℝ
  /-- The history time is strictly positive. -/
  history_pos : 0 < historyTime
  /-- The history ends strictly before the parent lifespan T. -/
  history_lt : historyTime < parent.T
  /-- The parent lifespan T is at most one. -/
  total_le_one : parent.T ≤ 1
  /-- The parent frame of §4.1 on `[t₀, T]`. -/
  frame : ParentFrame
      (parent.transverseData normal normal_unit coordinates support support_compact) historyTime
  /-- The numerical guards of §4.1 for the parent frame. -/
  geometry : Guards history_pos history_lt frame
    (parent.historyOn low normal normal_unit coordinates support support_compact historyTime
      history_pos history_lt)
  /-- The geometry control radius is at least 1/2. -/
  halfBall : (1/2 : ℝ) ≤ geometry.radius
  /-- An open set around the support, inside the ball of radius `1/2`. -/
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

namespace Input

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (A : Input U)

/-- The terminal coordinate of the input, the one selected by its geometry guards. -/
abbrev terminal : U := A.geometry.terminal
/-- The transverse packet data of the input. -/
abbrev data : Data U :=
    A.parent.transverseData A.normal A.normal_unit A.coordinates A.support A.support_compact
/-- The mean packet data of the input. -/
abbrev meanData : Euler.MeanPacketProvider.Data := A.parent.meanData A.low
/-- The history data on `[0, t₀]`. -/
abbrev history : HistoryData (A.data.initial A.historyTime A.history_pos A.history_lt.le) :=
  A.parent.historyOn A.low A.normal A.normal_unit A.coordinates A.support A.support_compact
    A.historyTime A.history_pos A.history_lt

/-- The packet parameter `P` of the input. -/
@[expose]
def parameterSize : ℝ := A.label.geometryParameterSize A.low A.normal A.normal_unit A.coordinates
  A.support A.support_compact A.historyTime A.history_pos A.history_lt A.frame A.geometry
  A.historyTime⁻¹ A.parent.T⁻¹ A.terminal

/-- The primary amplitude `α`. -/
@[expose] def alpha : ℝ := A.geometry.primaryAmplitude A.halfBall

/-- The primary amplitude is positive. -/
theorem alpha_pos : 0 < A.alpha :=
    A.geometry.primaryAmplitude_pos A.halfBall A.delta_pos A.child_pos

/-- The frequency condition `frequencyConstant · P^{frequencyPower} ≤ smallPower k`. -/
@[expose]
def FrequencyGuard (k : ℝ) : Prop := frequencyConstant*A.parameterSize^frequencyPower ≤ smallPower k

/-- The oscillatory initial increment `u_high,0` at frequency `k`. -/
@[expose] def high (k : ℝ) : ℝ^3 → ℝ^3 :=
  initializedInitialHigh A.meanData A.data A.historyTime A.history_pos A.history_lt A.history
    A.geometry.δ A.delta_pos A.terminal A.cutoff_support A.alpha (truncation k) k

/-- The mean initial increment `u_mean,0` at frequency `k`. -/
@[expose] def mean (k : ℝ) : ℝ^3 → ℝ^3 :=
  initializedInitialMean A.meanData A.data A.historyTime A.history_pos A.history_lt A.history
    A.geometry.δ A.delta_pos A.terminal A.cutoff_support A.alpha (truncation k) k

/-- The oscillatory initial increment as a smooth `L²` field. -/
@[expose] def highField (k : ℝ) : SmoothL2Field ℝ^3 :=
  initializedInitialHighField A.meanData A.data rfl A.historyTime A.history_pos A.history_lt
      A.history
    A.geometry.δ A.delta_pos A.terminal A.cutoff_support A.alpha (truncation k) k

/-- The mean initial increment as a smooth `L²` field. -/
@[expose] def meanField (k : ℝ) : SmoothL2Field ℝ^3 :=
  initializedInitialMeanField A.meanData A.data rfl A.historyTime A.history_pos A.history_lt
      A.history
    A.geometry.δ A.delta_pos A.terminal A.cutoff_support A.alpha (truncation k) k

/-- The field of `highField` is `high`. -/
theorem highField_field (k : ℝ) : (A.highField k).field=A.high k := by rfl
/-- The field of `meanField` is `mean`. -/
theorem meanField_field (k : ℝ) : (A.meanField k).field=A.mean k := by rfl

/-- The packet parameter is at least one. -/
theorem parameterSize_one : 1 ≤ A.parameterSize :=
  (A.label.geometry_initial_primitives A.low A.normal A.normal_unit A.coordinates
    A.support A.support_compact A.historyTime A.history_pos A.history_lt A.frame A.geometry
    A.halfBall A.historyTime⁻¹ A.parent.T⁻¹ (A.history_lt.le.trans A.total_le_one) le_rfl
    A.total_le_one le_rfl A.neighborhood A.neighborhood_measurable A.neighborhood_open
    A.support_subset A.neighborhood_bound A.terminal A.delta_pos).1

/-- The initial bounds (3.17): `‖u_high,0‖_{H^s}` is at most `ℓ^{-s}k^s` times a fixed power of `P`
times `exp(−x/8)`, and `‖u_mean,0‖_{H^s}` is at most `ℓ^{-s}k^{-2}` times a fixed power of `P`. -/
theorem initial_bounds (x : ℝ) (hσ : A.frame.sigma * x ≤ 2) (k : ℝ)
    (hk : 4 ≤ k) (hfrequency : A.FrequencyGuard k) (s : ℕ) :
    derivativeSum s (A.high k) ≤
      (A.parent.ell⁻¹) ^ s * k ^ s *
        (Euler.PacketInitialAmplitude.constant * Euler.PacketInitialCost.sourceConstant s *
          A.parameterSize ^
            (Euler.PacketInitialAmplitude.degree + Euler.PacketInitialCost.sourcePower s)) *
        Real.exp (-x / 8) ∧
    derivativeSum s (A.mean k) ≤
      (A.parent.ell⁻¹) ^ s / k ^ 2 * (Euler.PacketInitialCost.sourceConstant s *
        A.parameterSize ^ Euler.PacketInitialCost.sourcePower s) :=
  A.label.geometry_initial_bounds A.low A.normal A.normal_unit A.coordinates
    A.support A.support_compact A.historyTime A.history_pos A.history_lt A.frame A.geometry
    A.halfBall A.historyTime⁻¹ A.parent.T⁻¹ (A.history_lt.le.trans A.total_le_one) le_rfl
    A.total_le_one le_rfl A.neighborhood A.neighborhood_measurable A.neighborhood_open
    A.support_subset A.neighborhood_bound A.terminal A.cutoff_support A.delta_pos A.delta_le_one
    A.child_pos x hσ k hk hfrequency s

/-- Both initial increments are supported in the closed ball of radius `2`. -/
theorem initial_support (k : ℝ) :
    tsupport (A.high k) ⊆ Metric.closedBall 0 2 ∧ tsupport (A.mean k) ⊆ Metric.closedBall 0 2 := by
  apply initializedInitial_common_support A.meanData A.data rfl A.historyTime A.history_pos
      A.history_lt
    A.history A.geometry.δ A.delta_pos A.terminal A.cutoff_support A.alpha ?_ (truncation k) k
  intro x hx
  have hb := A.neighborhood_bound x (A.support_subset hx)
  simpa only [Metric.mem_closedBall, dist_zero_right] using hb

/-- The agreement of source coefficients between the mean and transverse data. -/
abbrev agreement : SourceCoefficientAgreement A.meanData A.data :=
  A.parent.sourceAgreement A.normal A.normal_unit A.coordinates A.support A.support_compact A.low

/-- For every correction `Q`, the exact physical velocity at time zero is `high k + mean k`. -/
theorem sameQ_initial (k : ℝ) (hk : 4 ≤ k) (hn : 1 ≤ truncation k)
    (Q : Budget period A.data.T_pos
      (initializedCorrectionData A.meanData A.data rfl A.historyTime A.history_pos A.history_lt
        A.history
        A.geometry.δ A.delta_pos A.terminal A.cutoff_support A.alpha A.agreement
            (truncation k) hn k hk)) :
    scale A.parent.ell
      (initializedExactPhysicalVelocity A.meanData A.data rfl A.historyTime A.history_pos
        A.history_lt
        A.history A.geometry.δ A.delta_pos A.terminal A.cutoff_support A.alpha A.agreement
        (truncation k) hn k hk Q ⟨0, le_rfl, A.data.T_pos.le⟩ id)=A.high k+A.mean k :=
  initializedExactPhysicalVelocity_initial_split A.meanData A.data rfl A.historyTime A.history_pos
      A.history_lt
    A.history A.geometry.δ A.delta_pos A.terminal A.cutoff_support A.alpha A.agreement
        (truncation k) hn k hk Q

end Input
end Euler.PacketInitial

end

end
