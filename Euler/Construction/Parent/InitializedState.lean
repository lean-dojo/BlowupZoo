/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.State
public import Euler.Packets.Forward.Initialized.Flow.Shear

/-!
# Child states for the two initialized branches

Both initialized packet branches produce the next `SmoothState`. `forwardChild` handles the
zero-history forward packet and `joinedChild` the packet joined at activation time `τ > 0`. In both
cases the residual and the parity data come from the source formulas of the branch and the oddness
of the parent state; only the label data of the child is an input. The forward branch is the first
stage `j = J` of §5.4 of the paper and the joined branch a later stage of the inductive step of
§5.7.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.4 and 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14, 17.1 and 17.2.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.SmoothState

open Set Euler.TransverseFrameCoordinates Euler.AllOrderDriftCorrection Euler.GraphInvariantFlow
  Euler.PacketTerminalDatum Euler.SpatialCutoffs

variable {A : Parent} (S : SmoothState A) (H : LowBounds A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  (hSym : ∀ x, -x ∈ support ↔ x ∈ support)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ support) (α : ℝ)
  (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)

/-- The smooth state over the child of a forward-initialized packet, given label data for the
child. -/
@[expose] def forwardChild
    (Q : Budget period A.T_pos
      (forwardInitializedCorrectionData (A.meanData H) (A.transverseData m hm J support hSupport)
        rfl δ hδ ξ hs α (A.sourceAgreement m hm J support hSupport H) N hN k hk))
    (G : Euler.PhysicalGraphFlowBounds.Data period A.T)
    (hG : G.A = Q.liftedPacketCoefficient period
      (forwardInitializedNormalizedField (A.meanData H) (A.transverseData m hm J support hSupport)
        rfl δ hδ ξ hs α N k))
    (hgraph : ∀ t q, graphConstraint k m (G.A.field t q) = 0)
    (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
    (labels : LabelData (A.child G k m hgraph nextEll hnext hnext1)) :
    SmoothState (A.child G k m hgraph nextEll hnext hnext1) :=
  S.packetChild m hm J support hSupport Q
    (forwardInitializedApproximationResidual (A.meanData H)
      (A.transverseData m hm J support hSupport)
      rfl δ hδ ξ hs α (A.sourceAgreement m hm J support hSupport H) N hN k hk)
    (forwardInitializedNormalizedField (A.meanData H) (A.transverseData m hm J support hSupport)
      rfl δ hδ ξ hs α N k) rfl
    (S.odd.parityData_forwardCorrection H m hm J support hSupport hSym δ hδ ξ hs α N hN k hk)
    G hG k (mul_inv_cancel₀ (by linarith : k ≠ 0)) hgraph nextEll hnext hnext1 labels

/-- The smooth state over the child of a joined initialized packet at activation time `τ`, given
label data for the child. -/
@[expose] def joinedChild (τ : ℝ) (hτ : 0 < τ) (hτT : τ < A.T)
    (Q : Budget period A.T_pos
      (initializedCorrectionData (A.meanData H) (A.transverseData m hm J support hSupport)
        rfl τ hτ hτT (A.historyOn H m hm J support hSupport τ hτ hτT) δ hδ ξ hs α
        (A.sourceAgreement m hm J support hSupport H) N hN k hk))
    (G : Euler.PhysicalGraphFlowBounds.Data period A.T)
    (hG : G.A = Q.liftedPacketCoefficient period
      (initializedNormalizedField (A.meanData H) (A.transverseData m hm J support hSupport)
        rfl τ hτ hτT (A.historyOn H m hm J support hSupport τ hτ hτT) δ hδ ξ hs α N k))
    (hgraph : ∀ t q, graphConstraint k m (G.A.field t q) = 0)
    (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
    (labels : LabelData (A.child G k m hgraph nextEll hnext hnext1)) :
    SmoothState (A.child G k m hgraph nextEll hnext hnext1) :=
  S.packetChild m hm J support hSupport Q
    (initializedApproximationResidual (A.meanData H) (A.transverseData m hm J support hSupport)
      rfl τ hτ hτT (A.historyOn H m hm J support hSupport τ hτ hτT) δ hδ ξ hs α
      (A.sourceAgreement m hm J support hSupport H) N hN k hk)
    (initializedNormalizedField (A.meanData H) (A.transverseData m hm J support hSupport)
      rfl τ hτ hτT (A.historyOn H m hm J support hSupport τ hτ hτT) δ hδ ξ hs α N k) rfl
    (S.odd.parityData_joinedCorrection H m hm J support hSupport hSym δ hδ ξ hs α
      τ hτ hτT N hN k hk)
    G hG k (mul_inv_cancel₀ (by linarith : k ≠ 0)) hgraph nextEll hnext hnext1 labels

end Euler.ParentPacketFrames.SmoothState
