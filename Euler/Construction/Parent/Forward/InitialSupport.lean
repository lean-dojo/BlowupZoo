/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Child.FieldMatch
public import Euler.Packets.Forward.InitialSupport

/-!
# Initial support of the first forward packet

For the zero-history (forward) packet, the normalized packet velocity and pressure built by the
parent are, by definition, the forward-initialized exact physical fields of the Packets library.
When the mean boundary parameter `H.L` vanishes and the cutoff support lies in the ball of radius
`1/2`, the initial velocity increment of the exact packet is supported in the closed ball of radius
`ℓ/2`, and outside the ball of radius `ℓ` the initial velocity gradient is unchanged. This is
Claim 3 of Proposition 3.1 (§3.9 of the paper) in the form used for the first packet in §5.6.

## Main results

* `Euler.ParentPacketFrames.Parent.normalizedPacketVelocity_forwardInitialized`,
  `Euler.ParentPacketFrames.Parent.normalizedPacketPressure_forwardInitialized`: the packet fields
  are the forward-initialized exact fields.
* `Euler.ParentPacketFrames.Parent.exactForwardPacket_initial_increment_support`: the initial
  increment is supported in the ball of radius `ℓ/2`.
* `Euler.ParentPacketFrames.Parent.exactForwardPacket_initial_gradient_exterior`: outside the ball
  of radius `ℓ` the initial velocity gradient is unchanged.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.9 and 5.6; Proposition 3.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 12, 13.1, 13.2, 16.2 and 16.3.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.ParticleInverse

open Set

variable {A : Parent} (I : ParticleInverse A)

/-- At time zero the normalized inverse is the identity. -/
theorem normalized_initial (x : ℝ^3) : I.normalized A.zeroTime x=x := by
  simp only [normalized,Parent.packetInverse,Parent.zeroTime,
    projIcc_of_mem A.T_pos.le (show (0 : ℝ) ∈ Icc 0 A.T from ⟨le_rfl,A.T_pos.le⟩)]
  change A.ell⁻¹ • I.field A.zeroTime (A.ell • x)=x
  rw [I.field_initial,smul_smul,inv_mul_cancel₀ A.ell_pos.ne',one_smul]

end Euler.ParentPacketFrames.ParticleInverse

namespace Euler.ParentPacketFrames.Parent

open Set Euler.SpatialCutoffs Euler.TransverseFrameCoordinates Euler.AllOrderDriftCorrection
  Euler.PacketTerminalDatum

variable (A : Parent) (H : LowBounds A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ support) (α : ℝ)
  (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
  (Q : Budget period A.T_pos
    (forwardInitializedCorrectionData (A.meanData H) (A.transverseData m hm J support hSupport) rfl
      δ hδ ξ hs α
      (A.sourceAgreement m hm J support hSupport H) N hN k hk))
  (I : ParticleInverse A)

/-- The normalized packet velocity of the forward packet is the forward-initialized exact
physical velocity composed with the normalized inverse. -/
theorem normalizedPacketVelocity_forwardInitialized (t : Icc (0 : ℝ) A.T) :
    A.normalizedPacketVelocity m hm J support hSupport Q
      (forwardInitializedApproximationResidual (A.meanData H)
        (A.transverseData m hm J support hSupport) rfl
        δ hδ ξ hs α
        (A.sourceAgreement m hm J support hSupport H) N hN k hk) k I t =
    forwardInitializedExactPhysicalVelocity (A.meanData H)
    (A.transverseData m hm J support hSupport) rfl
      δ hδ ξ hs α
      (A.sourceAgreement m hm J support hSupport H) N hN k hk Q t (I.normalized t) := by rfl

/-- The normalized packet pressure of the forward packet is the forward-initialized exact
physical pressure composed with the normalized inverse. -/
theorem normalizedPacketPressure_forwardInitialized (t : Icc (0 : ℝ) A.T) :
    A.normalizedPacketPressure m hm J support hSupport Q
      (forwardInitializedApproximationResidual (A.meanData H)
        (A.transverseData m hm J support hSupport) rfl
        δ hδ ξ hs α
        (A.sourceAgreement m hm J support hSupport H) N hN k hk) k I t =
    forwardInitializedExactPhysicalPressure (A.meanData H)
    (A.transverseData m hm J support hSupport) rfl
      δ hδ ξ hs α
      (A.sourceAgreement m hm J support hSupport H) N hN k hk Q t (I.normalized t) := by rfl


/-- If `H.L = 0` and the support set lies in the ball of radius `1/2`, the initial increment
`x ↦ u_exact(0,x) - u(0,x)` is supported in the closed ball of radius `ℓ/2`. -/
theorem exactForwardPacket_initial_increment_support (hL : H.L = 0)
    (hS : support ⊆ Metric.closedBall 0 (1 / 2 : ℝ)) (u : ℝ × ℝ^3 → ℝ^3) :
    tsupport (fun x ↦ A.exactPacketVelocity m hm J support hSupport Q
      (forwardInitializedApproximationResidual (A.meanData H)
        (A.transverseData m hm J support hSupport) rfl
        δ hδ ξ hs α (A.sourceAgreement m hm J support hSupport H) N hN k hk) k I.field u (0,x)-u
          (0,x)) ⊆
      Metric.closedBall 0 (A.ell/2) := by
  have hi : I.normalized A.zeroTime=id := funext I.normalized_initial
  have hv := A.normalizedPacketVelocity_forwardInitialized H m hm J support hSupport
    δ hδ ξ hs α N hN k hk Q I A.zeroTime
  rw [hi] at hv
  have he : (fun x ↦ A.exactPacketVelocity m hm J support hSupport Q
      (forwardInitializedApproximationResidual (A.meanData H)
        (A.transverseData m hm J support hSupport) rfl
        δ hδ ξ hs α (A.sourceAgreement m hm J support hSupport H) N hN k hk) k I.field u (0,x)-u
            (0,x)) =
    Euler.PhysicalL2Scaling.scale A.ell
      (forwardInitializedExactPhysicalVelocity (A.meanData H)
        (A.transverseData m hm J support hSupport) rfl
        δ hδ ξ hs α (A.sourceAgreement m hm J support hSupport H) N hN k hk Q A.zeroTime id) := by
    funext x
    calc
      _ = Euler.PacketPhysicalLowBounds.addVelocity A.ell (fun y ↦ u (0,y))
          (A.normalizedPacketVelocity m hm J support hSupport Q
            (forwardInitializedApproximationResidual (A.meanData H)
              (A.transverseData m hm J support hSupport) rfl
              δ hδ ξ hs α (A.sourceAgreement m hm J support hSupport H) N hN k hk) k I A.zeroTime)
                  x-u (0,x) :=
        congrArg (fun v : ℝ^3 ↦ v-u (0,x))
          (A.exactPacketVelocity_eq_addVelocity m hm J support hSupport Q
            (forwardInitializedApproximationResidual (A.meanData H)
              (A.transverseData m hm J support hSupport) rfl
              δ hδ ξ hs α (A.sourceAgreement m hm J support hSupport H) N hN k hk) k I u A.zeroTime
                  x)
      _ = _ := by
        simp only [Euler.PacketPhysicalLowBounds.addVelocity, add_sub_cancel_left, hv,
            Euler.PhysicalL2Scaling.scale]
  rw [he]
  exact forwardInitializedExactPhysicalVelocity_initial_support (A.meanData H)
    (A.transverseData m hm J support hSupport) rfl δ hδ ξ hs α
    (A.sourceAgreement m hm J support hSupport H) N hN k hk Q hL hS

/-- Under the same hypotheses, for `|x| ≥ ℓ` the initial velocity gradient of the exact packet
equals that of the parent velocity `u`. -/
theorem exactForwardPacket_initial_gradient_exterior (hL : H.L = 0)
    (hS : support ⊆ Metric.closedBall 0 (1 / 2 : ℝ)) (u : ℝ × ℝ^3 → ℝ^3)
    (x : ℝ^3) (hx : A.ell ≤ ‖x‖) :
    fderiv ℝ (fun y ↦ A.exactPacketVelocity m hm J support hSupport Q
      (forwardInitializedApproximationResidual (A.meanData H)
        (A.transverseData m hm J support hSupport) rfl
        δ hδ ξ hs α (A.sourceAgreement m hm J support hSupport H) N hN k hk) k I.field u (0,y)) x=
      fderiv ℝ (fun y ↦ u (0,y)) x := by
  have hnot : x ∉ tsupport (fun y ↦ A.exactPacketVelocity m hm J support hSupport Q
      (forwardInitializedApproximationResidual (A.meanData H)
        (A.transverseData m hm J support hSupport) rfl
        δ hδ ξ hs α (A.sourceAgreement m hm J support hSupport H) N hN k hk) k I.field u (0,y)-u
            (0,y)) := by
    intro h
    have hh := A.exactForwardPacket_initial_increment_support H m hm J support hSupport
      δ hδ ξ hs α N hN k hk Q I hL hS u h
    rw [Metric.mem_closedBall,dist_zero_right] at hh
    linarith only [hh,hx,A.ell_pos]
  have heq := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfun : (fun y ↦ A.exactPacketVelocity m hm J support hSupport Q
      (forwardInitializedApproximationResidual (A.meanData H)
        (A.transverseData m hm J support hSupport) rfl
        δ hδ ξ hs α (A.sourceAgreement m hm J support hSupport H) N hN k hk) k I.field u (0,y))
            =ᶠ[nhds x]
      (fun y ↦ u (0,y)) := by
    filter_upwards [heq] with y hy
    exact sub_eq_zero.mp hy
  exact hfun.fderiv_eq

end Euler.ParentPacketFrames.Parent
