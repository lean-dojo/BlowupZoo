/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Geometry.JoinedChoice
public import Euler.Construction.Parent.Geometry.ForwardChoice
public import Euler.Construction.Parent.Geometry.Packet.StateGeometry

/-!
# Center error of a geometric packet choice

For a joined or forward packet choice, the velocity increment between the old state `S` and the
child state is the normalized packet velocity read at `ℓ⁻¹ x`, so its gradient is the gradient of
that packet velocity (`increment_fderiv`). At the origin this gradient differs from the rank-one
shear term of the primary amplitude by at most `k^(-1/4)` (`center_error`), the central target
gradient `h_child q₂ p₂ᵀ + O(k^(-1/4))` of (4.14) in the paper. The two namespaces repeat the
argument for the joined and the forward choice, which differ only in their residual and canonical
velocity.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2.1 and 3.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set InnerProductSpace Euler.PacketTerminalDatum Euler.PacketSourceFrequency
  Euler.PacketPhysicalLowBounds
open scoped ContDiff

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

namespace GeometryJoinedChoice

variable (I : Euler.PacketInitial.Input U) (S : SmoothState I.parent)
  (k : ℝ) (hk : UniversalFrequency k)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
  (F : GeometryJoinedChoice I S k hk nextEll hnext hnext1)
  (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support)

/-- The approximation residual of the joined choice at frequency `k`. -/
abbrev residual := initializedApproximationResidual I.meanData I.data rfl
  I.historyTime I.history_pos I.history_lt I.history I.geometry.δ I.delta_pos
  I.terminal I.cutoff_support I.alpha I.agreement (truncation k) F.hn k hk.four

local notation "T" => state I S k hk nextEll hnext hnext1 F hSym
local notation "res" => residual I S k hk nextEll hnext hnext1 F

/-- The gradient of the velocity increment of a joined choice is the gradient of the normalized
packet velocity at `ℓ⁻¹ x`. -/
private theorem increment_fderiv (t : Icc (0 : ℝ) I.parent.T) (x : ℝ^3) :
    fderiv ℝ (S.velocityIncrement T t) x =
      fderiv ℝ (I.parent.normalizedPacketVelocity I.normal I.normal_unit I.coordinates
        I.support I.support_compact F.Q res k S.evolution.inverse t) (I.parent.ell⁻¹ • x) := by
  have hnew := ((T).evolution.velocity_smooth t).differentiable (by simp) x
  have hold := (S.evolution.velocity_smooth t).differentiable (by simp) x
  change fderiv ℝ (fun y ↦ (T).evolution.velocity (t,y)-S.evolution.velocity (t,y)) x = _
  rw [fderiv_fun_sub hnew hold]
  have he : fderiv ℝ (fun y ↦ (T).evolution.velocity (t,y)) x =
      fderiv ℝ (fun y ↦ S.evolution.velocity (t,y)) x +
        fderiv ℝ (I.parent.normalizedPacketVelocity I.normal I.normal_unit I.coordinates
          I.support I.support_compact F.Q res k S.evolution.inverse t) (I.parent.ell⁻¹ • x) :=
    I.parent.exactPacketVelocity_fderiv I.normal I.normal_unit I.coordinates
      I.support I.support_compact F.Q res k S.evolution.inverse S.evolution.velocity t x hold
  rw [he,add_sub_cancel_left]

/-- At the origin the gradient of the increment is within `k^(-1/4)` of the primary shear term. -/
theorem center_error (t : Icc (0 : ℝ) I.parent.T) :
    ‖fderiv ℝ (S.velocityIncrement T t) 0-
      shearTerm (I.geometry.primaryAmplitude I.halfBall)
        (deriv (Euler.PeriodicProfile.profile I.geometry.δ)
          (k*⟪I.normal,S.evolution.inverse.normalized t 0⟫_ℝ))
        (I.data.normal.field t (S.evolution.inverse.normalized t 0))
        (Euler.PacketPrimaryFactorization.canonicalVelocity I.historyTime I.history_pos I.history_lt
          I.history I.geometry.terminal I.cutoff_support t (S.evolution.inverse.normalized t 0))‖ ≤
      k^(-(1/4 : ℝ)) := by
  rw [increment_fderiv I S k hk nextEll hnext hnext1 F hSym t 0,smul_zero]
  exact (F.errors t 0).1

end GeometryJoinedChoice

namespace GeometryForwardChoice

variable (I : GeometryForwardInput U) (S : SmoothState I.parent)
  (k : ℝ) (hk : UniversalFrequency k)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
  (F : GeometryForwardChoice I S k hk nextEll hnext hnext1)
  (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support)

/-- The approximation residual of the forward choice at frequency `k`. -/
abbrev residual := forwardInitializedApproximationResidual I.meanData I.data rfl
  I.geometry.δ I.delta_pos I.geometry.initialCoordinate I.cutoff_support I.alpha
  I.agreement (truncation k) F.hn k hk.four

local notation "T" => state I S k hk nextEll hnext hnext1 F hSym
local notation "res" => residual I S k hk nextEll hnext hnext1 F

/-- The gradient of the velocity increment of a forward choice is the gradient of the normalized
packet velocity at `ℓ⁻¹ x`. -/
private theorem increment_fderiv (t : Icc (0 : ℝ) I.parent.T) (x : ℝ^3) :
    fderiv ℝ (S.velocityIncrement T t) x =
      fderiv ℝ (I.parent.normalizedPacketVelocity I.normal I.normal_unit I.coordinates
        I.support I.support_compact F.Q res k S.evolution.inverse t) (I.parent.ell⁻¹ • x) := by
  have hnew := ((T).evolution.velocity_smooth t).differentiable (by simp) x
  have hold := (S.evolution.velocity_smooth t).differentiable (by simp) x
  change fderiv ℝ (fun y ↦ (T).evolution.velocity (t,y)-S.evolution.velocity (t,y)) x = _
  rw [fderiv_fun_sub hnew hold]
  have he : fderiv ℝ (fun y ↦ (T).evolution.velocity (t,y)) x =
      fderiv ℝ (fun y ↦ S.evolution.velocity (t,y)) x +
        fderiv ℝ (I.parent.normalizedPacketVelocity I.normal I.normal_unit I.coordinates
          I.support I.support_compact F.Q res k S.evolution.inverse t) (I.parent.ell⁻¹ • x) :=
    I.parent.exactPacketVelocity_fderiv I.normal I.normal_unit I.coordinates
      I.support I.support_compact F.Q res k S.evolution.inverse S.evolution.velocity t x hold
  rw [he,add_sub_cancel_left]

/-- At the origin the gradient of the increment is within `k^(-1/4)` of the primary shear term. -/
theorem center_error (t : Icc (0 : ℝ) I.parent.T) :
    ‖fderiv ℝ (S.velocityIncrement T t) 0-
      shearTerm (I.geometry.primaryAmplitude I.halfBall)
        (deriv (Euler.PeriodicProfile.profile I.geometry.δ)
          (k*⟪I.normal,S.evolution.inverse.normalized t 0⟫_ℝ))
        (I.data.normal.field t (S.evolution.inverse.normalized t 0))
        (Euler.PacketForwardFactorization.canonicalVelocity I.data
          I.geometry.initialCoordinate t (S.evolution.inverse.normalized t 0))‖ ≤
      k^(-(1/4 : ℝ)) := by
  rw [increment_fderiv I S k hk nextEll hnext hnext1 F hSym t 0,smul_zero]
  exact (F.errors t 0).1

end GeometryForwardChoice
end Euler.ParentPacketFrames
