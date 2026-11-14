/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Geometry.Choice.Center
public import Euler.Construction.Parent.Forward.InitialSupport

/-!
# Initial traces of the chosen states

At time zero the child state of a joined or forward packet choice differs from the old state `S` by
the compact increment `high k + mean k`, the initial increment `u_high,0 + u_mean,0` of (3.60) in
§3.9 of the paper. The same functions appear in the convergence proof for the initial data (§6.1).
`normalized_initial` identifies the normalized packet velocity at time zero with the exact
initialized velocity, `initial_increment` and `initial_increment_eq` turn this into the statement
about the velocity increment, and `state_velocity_initial` writes the child velocity at time zero as
the old velocity plus the increment. The forward input gets its own `high`, `mean` and
`exactInitial`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.9 and 6.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 12, 13.2 and 18.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set Euler.PacketTerminalDatum Euler.PacketSourceFrequency Euler.PacketPhysicalLowBounds
  Euler.PhysicalL2Scaling

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

namespace GeometryJoinedChoice

variable (I : Euler.PacketInitial.Input U) (S : SmoothState I.parent)
  (k : ℝ) (hk : UniversalFrequency k)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
  (F : GeometryJoinedChoice I S k hk nextEll hnext hnext1)

local notation "res" => residual I S k hk nextEll hnext hnext1 F

/-- At time zero the normalized packet velocity of a joined choice is the exact initialized
velocity. -/
private theorem normalized_initial :
    I.parent.normalizedPacketVelocity I.normal I.normal_unit I.coordinates I.support
      I.support_compact
      F.Q res k S.evolution.inverse I.parent.zeroTime =
    initializedExactPhysicalVelocity I.meanData I.data rfl I.historyTime I.history_pos I.history_lt
      I.history I.geometry.δ I.delta_pos I.terminal I.cutoff_support I.alpha I.agreement
      (truncation k) F.hn k hk.four F.Q I.parent.zeroTime id := by
  change initializedExactPhysicalVelocity I.meanData I.data rfl I.historyTime I.history_pos
      I.history_lt
      I.history I.geometry.δ I.delta_pos I.terminal I.cutoff_support I.alpha I.agreement
      (truncation k) F.hn k hk.four F.Q I.parent.zeroTime
      (S.evolution.inverse.normalized I.parent.zeroTime) = _
  rw [show S.evolution.inverse.normalized I.parent.zeroTime=id from
    funext S.evolution.inverse.normalized_initial]

variable (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support)
local notation "T" => state I S k hk nextEll hnext hnext1 F hSym

/-- At time zero the velocity increment of a joined choice is the rescaled exact initial
velocity. -/
private theorem initial_increment :
    S.velocityIncrement T 0 = I.exactInitial k hk.four F.hn F.Q := by
  funext x
  have he : (T).evolution.velocity (0,x) =
      addVelocity I.parent.ell (fun y ↦ S.evolution.velocity (0,y))
        (I.parent.normalizedPacketVelocity I.normal I.normal_unit I.coordinates
          I.support I.support_compact F.Q res k S.evolution.inverse I.parent.zeroTime) x :=
    I.parent.exactPacketVelocity_eq_addVelocity I.normal I.normal_unit I.coordinates
      I.support I.support_compact F.Q res k S.evolution.inverse S.evolution.velocity
          I.parent.zeroTime x
  change (T).evolution.velocity (0,x)-S.evolution.velocity (0,x)=_
  rw [he]
  simp only [addVelocity,add_sub_cancel_left,
    normalized_initial I S k hk nextEll hnext hnext1 F,Euler.PacketInitial.Input.exactInitial,scale]
  rfl

/-- At time zero the velocity increment of a joined choice is `high k + mean k`. -/
private theorem initial_increment_eq : S.velocityIncrement T 0 = I.high k+I.mean k :=
  (initial_increment I S k hk nextEll hnext hnext1 F hSym).trans
    (I.exactInitial_eq k hk.four F.hn F.Q)

/-- At time zero the child velocity is the old velocity plus `high k + mean k`. -/
theorem state_velocity_initial :
    (fun x ↦ (T).evolution.velocity (0,x)) =
      (fun x ↦ S.evolution.velocity (0,x))+(I.high k+I.mean k) := by
  funext x
  have he := congrFun (initial_increment_eq I S k hk nextEll hnext hnext1 F hSym) x
  change (T).evolution.velocity (0,x)-S.evolution.velocity (0,x)=(I.high k+I.mean k) x at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

end GeometryJoinedChoice

namespace GeometryForwardInput

variable (I : GeometryForwardInput U)

/-- The high-frequency part of the forward initial increment at frequency `k`. -/
@[expose] def high (k : ℝ) : ℝ^3 → ℝ^3 := forwardInitializedInitialHigh I.meanData I.data
  I.geometry.δ I.delta_pos I.geometry.initialCoordinate I.cutoff_support I.alpha (truncation k) k

/-- The mean part of the forward initial increment at frequency `k`. -/
@[expose] def mean (k : ℝ) : ℝ^3 → ℝ^3 := forwardInitializedInitialMean I.meanData I.data
  I.geometry.δ I.delta_pos I.geometry.initialCoordinate I.cutoff_support I.alpha (truncation k) k

/-- The exact forward initial velocity at time zero, rescaled by the parent scale. -/
def exactInitial (k : ℝ) (hk : 4 ≤ k) (hn : 1 ≤ truncation k) (Q : I.CorrectionBudget k hk hn) :
    ℝ^3 → ℝ^3 := scale I.parent.ell
  (forwardInitializedExactPhysicalVelocity I.meanData I.data rfl I.geometry.δ I.delta_pos
    I.geometry.initialCoordinate I.cutoff_support I.alpha I.agreement
    (truncation k) hn k hk Q I.parent.zeroTime id)

/-- The exact forward initial velocity is `high k + mean k`. -/
private theorem exactInitial_eq (k : ℝ) (hk : 4 ≤ k) (hn : 1 ≤ truncation k)
    (Q : I.CorrectionBudget k hk hn) :
    I.exactInitial k hk hn Q=I.high k+I.mean k :=
  forwardInitializedExactPhysicalVelocity_initial_split I.meanData I.data rfl I.geometry.δ
    I.delta_pos
    I.geometry.initialCoordinate I.cutoff_support I.alpha I.agreement (truncation k) hn k hk Q

end GeometryForwardInput

namespace GeometryForwardChoice

variable (I : GeometryForwardInput U) (S : SmoothState I.parent)
  (k : ℝ) (hk : UniversalFrequency k)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
  (F : GeometryForwardChoice I S k hk nextEll hnext hnext1)

local notation "res" => residual I S k hk nextEll hnext hnext1 F

/-- At time zero the normalized packet velocity of a forward choice is the exact initialized
velocity. -/
private theorem normalized_initial :
    I.parent.normalizedPacketVelocity I.normal I.normal_unit I.coordinates I.support
      I.support_compact
      F.Q res k S.evolution.inverse I.parent.zeroTime =
    forwardInitializedExactPhysicalVelocity I.meanData I.data rfl I.geometry.δ I.delta_pos
      I.geometry.initialCoordinate I.cutoff_support I.alpha I.agreement
      (truncation k) F.hn k hk.four F.Q I.parent.zeroTime id := by
  change forwardInitializedExactPhysicalVelocity I.meanData I.data rfl I.geometry.δ I.delta_pos
      I.geometry.initialCoordinate I.cutoff_support I.alpha I.agreement
      (truncation k) F.hn k hk.four F.Q I.parent.zeroTime
      (S.evolution.inverse.normalized I.parent.zeroTime) = _
  rw [show S.evolution.inverse.normalized I.parent.zeroTime=id from
    funext S.evolution.inverse.normalized_initial]

variable (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support)
local notation "T" => state I S k hk nextEll hnext hnext1 F hSym

/-- At time zero the velocity increment of a forward choice is the rescaled exact initial
velocity. -/
private theorem initial_increment :
    S.velocityIncrement T 0 = I.exactInitial k hk.four F.hn F.Q := by
  funext x
  have he : (T).evolution.velocity (0,x) =
      addVelocity I.parent.ell (fun y ↦ S.evolution.velocity (0,y))
        (I.parent.normalizedPacketVelocity I.normal I.normal_unit I.coordinates
          I.support I.support_compact F.Q res k S.evolution.inverse I.parent.zeroTime) x :=
    I.parent.exactPacketVelocity_eq_addVelocity I.normal I.normal_unit I.coordinates
      I.support I.support_compact F.Q res k S.evolution.inverse S.evolution.velocity
          I.parent.zeroTime x
  change (T).evolution.velocity (0,x)-S.evolution.velocity (0,x)=_
  rw [he]
  simp only [addVelocity,add_sub_cancel_left,
    normalized_initial I S k hk nextEll hnext hnext1 F,GeometryForwardInput.exactInitial,scale]

/-- At time zero the velocity increment of a forward choice is `high k + mean k`. -/
private theorem initial_increment_eq : S.velocityIncrement T 0 = I.high k+I.mean k :=
  (initial_increment I S k hk nextEll hnext hnext1 F hSym).trans
    (I.exactInitial_eq k hk.four F.hn F.Q)

/-- At time zero the child velocity is the old velocity plus `high k + mean k`. -/
theorem state_velocity_initial :
    (fun x ↦ (T).evolution.velocity (0,x)) =
      (fun x ↦ S.evolution.velocity (0,x))+(I.high k+I.mean k) := by
  funext x
  have he := congrFun (initial_increment_eq I S k hk nextEll hnext hnext1 F hSym) x
  change (T).evolution.velocity (0,x)-S.evolution.velocity (0,x)=(I.high k+I.mean k) x at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

end GeometryForwardChoice
end Euler.ParentPacketFrames
