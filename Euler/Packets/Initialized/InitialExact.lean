/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Initialized.Initial
public import Euler.Packets.Exact.ShearError

/-!
# Initial value of the exact initialized packet

The exact correction has zero initial value. So the initial value of the exact packet is the sum
of the high and mean fields of the finite packet, whose Sobolev bounds give (3.17).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set MeasureTheory Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketCylinderField
  Euler.PhysicalL2Scaling Euler.AllOrderDriftCorrection

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

/-- The initial velocity is the sum of the high and mean parts. -/
private theorem initializedInitial_split (N : ℕ) (k : ℝ) :
    scale M.ℓ (fun x ↦ initializedVelocity M D τ hτ hτT B δ hδ ξ hs α N k⁻¹
      (0, (x, k*inner ℝ D.m₀ x))) =
      initializedInitialHigh M D τ hτ hτT B δ hδ ξ hs α N k +
      initializedInitialMean M D τ hτ hτT B δ hδ ξ hs α N k := by
  funext x
  have h := congrFun (Euler.PacketInitial.packet_split N k⁻¹ 0
    (initializedProfiles M D τ hτ hτT B δ hδ ξ hs α))
    (0, (M.ℓ⁻¹ • x, k*inner ℝ D.m₀ (M.ℓ⁻¹ • x)))
  simp only [Euler.PacketInitial.timeSlice, Pi.add_apply] at h
  simpa only [initializedInitialHigh, initializedInitialMean, scale, Pi.add_apply,
    smul_add, initializedVelocity, sourceVelocity, initializedProfiles] using congrArg
      (fun v : ℝ^3 ↦ M.ℓ • v) h

include hTime in
/-- Every derivative of the high part is square integrable. -/
theorem initializedInitialHigh_memLp (N n : ℕ) (k : ℝ) :
    MemLp (iteratedFDeriv ℝ n (initializedInitialHigh M D τ hτ hτT B δ hδ ξ hs α N k)) 2 volume :=
        by
  let G := Euler.PacketInitial.highField
    (fun i (_ : i ≤ N) ↦ initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α i)
    ⟨0, le_rfl, M.T_pos.le⟩ k⁻¹
  exact scale_jet_memLp M.ℓ M.ℓ_pos _ (G.raw_graph_contDiff ⟨0, le_rfl, M.T_pos.le⟩ k D.m₀) n
    (G.raw_graph_tensor_memLp ⟨0, le_rfl, M.T_pos.le⟩ k D.m₀ n)

include hTime in
/-- Every derivative of the mean part is square integrable. -/
theorem initializedInitialMean_memLp (N n : ℕ) (k : ℝ) :
    MemLp (iteratedFDeriv ℝ n (initializedInitialMean M D τ hτ hτT B δ hδ ξ hs α N k)) 2 volume :=
        by
  let G := Euler.PacketInitial.meanField
    (fun i (_ : i ≤ N) ↦ initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α i)
    ⟨0, le_rfl, M.T_pos.le⟩ k⁻¹
  exact scale_jet_memLp M.ℓ M.ℓ_pos _ (G.raw_graph_contDiff ⟨0, le_rfl, M.T_pos.le⟩ k D.m₀) n
    (G.raw_graph_tensor_memLp ⟨0, le_rfl, M.T_pos.le⟩ k D.m₀ n)

variable (Cagree : SourceCoefficientAgreement M D) (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
  (Q : Budget period D.T_pos
    (initializedCorrectionData M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk))

/-- The exact physical velocity at time zero is the initialized velocity. -/
private theorem initializedExactPhysicalVelocity_initial (x : ℝ^3) :
    initializedExactPhysicalVelocity M D hTime τ hτ hτT B δ hδ ξ hs α Cagree N hN k hk Q
      ⟨0, le_rfl, D.T_pos.le⟩ id x =
      initializedVelocity M D τ hτ hτT B δ hδ ξ hs α N k⁻¹ (0, (x, k*inner ℝ D.m₀ x)) := by
  rw [initializedExactPhysicalVelocity_eq, Q.pointField_initial, map_zero, smul_zero, add_zero]
  rfl

/-- The exact physical velocity at time zero is the sum of the high and mean parts. -/
theorem initializedExactPhysicalVelocity_initial_split :
    scale M.ℓ (initializedExactPhysicalVelocity M D hTime τ hτ hτT B δ hδ ξ hs α
      Cagree N hN k hk Q ⟨0, le_rfl, D.T_pos.le⟩ id) =
      initializedInitialHigh M D τ hτ hτT B δ hδ ξ hs α N k +
      initializedInitialMean M D τ hτ hτT B δ hδ ξ hs α N k := by
  rw [funext (initializedExactPhysicalVelocity_initial M D hTime τ hτ hτT B δ hδ ξ hs α
    Cagree N hN k hk Q)]
  exact initializedInitial_split M D τ hτ hτT B δ hδ ξ hs α N k

end Euler.PacketTerminalDatum
