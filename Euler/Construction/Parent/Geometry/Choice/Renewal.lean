/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Geometry.Choice.Center
public import Euler.Construction.Parent.Renewal.Target

/-!
# Frame renewal for a geometric packet choice

A forward or joined packet choice fixes a correction and a graph flow, hence a child state. This
file renews the parent frame at the target time of the low geometry for that child state. The center
source bound needed by the renewal is `center_error`, and the strain and curvature bounds at the
center follow from uniform bounds on the velocity gradient and the force gradient
(`centerStrain_bound`, `centerCurvature_bound`). For each branch, `renewal` is the new frame and
`renewal_matches` states that it renews the old one at the target. This is the frame transfer of
Claim 2 of Proposition 4.1 (§4.6 of the paper).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.6 and Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.Evolution

open Set

variable {A : Parent} (E : Evolution A)

/-- A uniform bound on the spatial velocity gradient bounds the center strain. -/
private theorem centerStrain_bound (CM : ℝ)
    (hCM : ∀ (t : Icc (0 : ℝ) A.T) x, ‖fderiv ℝ (fun y ↦ E.velocity (t, y)) x‖ ≤ CM)
    (t : ℝ) : ‖A.centerStrain t‖ ≤ CM := by
  change ‖A.strain.field (projIcc 0 A.T A.T_pos.le t) 0‖ ≤ CM
  rw [E.strain_eq]
  exact hCM _ _

/-- A uniform bound on the gradient of the force bounds the center curvature. -/
private theorem centerCurvature_bound (CH : ℝ)
    (hCH : ∀ (t : Icc (0 : ℝ) A.T) x, ‖fderiv ℝ (E.force t) x‖ ≤ CH)
    (t : ℝ) : ‖A.centerCurvature t‖ ≤ CH := by
  change ‖A.curvature.field (projIcc 0 A.T A.T_pos.le t) 0‖ ≤ CH
  rw [E.curvature_eq]
  exact hCH _ _

end Euler.ParentPacketFrames.Evolution

namespace Euler.ParentPacketFrames.GeometryForwardChoice

open Set Real InnerProductSpace Euler.TransverseFrameCoordinates Euler.PacketSourceGeometry
  Euler.PacketSourceFrequency Euler.PacketMovingFrame

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {I : GeometryForwardInput U} {S : SmoothState I.parent}
  {k : ℝ} {hk : UniversalFrequency k}
  {nextEll : ℝ} {hnext : 0 < nextEll} {hnext1 : nextEll ≤ 1}
  (F : GeometryForwardChoice I S k hk nextEll hnext hnext1)
  (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support)
  (CM CH K : ℝ) (hCM0 : 0 ≤ CM) (hK : 1 ≤ K) (hMK : CM ≤ K) (hHK : CM ^ 2 + CH ≤ K ^ 2)
  (hCM : ∀ (t : Icc (0 : ℝ) I.parent.T) x, ‖fderiv ℝ (fun y ↦ S.evolution.velocity (t, y)) x‖ ≤ CM)
  (hCH : ∀ (t : Icc (0 : ℝ) I.parent.T) x, ‖fderiv ℝ (S.evolution.force t) x‖ ≤ CH)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : V ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)

/-- The renewed frame of the forward choice at the target time of the low geometry. -/
@[expose] def renewal : ParentFrame (F.parent.transverseData m hm R support hSupport)
    (I.geometry.lowGeometry I.halfBall).targetTime :=
  S.forwardTargetRenewal (state I S k hk nextEll hnext hnext1 F hSym) rfl
    I.normal I.normal_unit I.coordinates I.support I.support_compact
    m hm R support hSupport I.geometry I.halfBall CM CH K (k^(-(1/4 : ℝ)))
    hCM0 hK (rpow_nonneg hk.pos.le _) hMK hHK
    (fun t _ ↦ by exact S.evolution.centerStrain_bound CM hCM t)
    (fun t _ ↦ by exact S.evolution.centerCurvature_bound CH hCH t)
    I.delta_pos k (fun t _ ↦ center_error I S k hk nextEll hnext hnext1 F hSym t)

local notation "Pnew" => F.renewal hSym CM CH K hCM0 hK hMK hHK hCM hCH m hm R support hSupport

/-- The renewed forward frame matches the renewal conditions at the target time. -/
theorem renewal_matches : RenewalAtTarget (I.geometry.lowGeometry I.halfBall) Pnew := by
  unfold renewal
  apply SmoothState.forwardTargetRenewal_matches

end Euler.ParentPacketFrames.GeometryForwardChoice

namespace Euler.ParentPacketFrames.GeometryJoinedChoice

open Set Real InnerProductSpace Euler.TransverseFrameCoordinates Euler.PacketSourceGeometry
  Euler.PacketSourceFrequency Euler.PacketMovingFrame

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {I : Euler.PacketInitial.Input U} {S : SmoothState I.parent}
  {k : ℝ} {hk : UniversalFrequency k}
  {nextEll : ℝ} {hnext : 0 < nextEll} {hnext1 : nextEll ≤ 1}
  (F : GeometryJoinedChoice I S k hk nextEll hnext hnext1)
  (hSym : ∀ x, -x ∈ I.support ↔ x ∈ I.support)
  (CM CH K : ℝ) (hCM0 : 0 ≤ CM) (hK : 1 ≤ K) (hMK : CM ≤ K) (hHK : CM ^ 2 + CH ≤ K ^ 2)
  (hCM : ∀ (t : Icc (0 : ℝ) I.parent.T) x, ‖fderiv ℝ (fun y ↦ S.evolution.velocity (t, y)) x‖ ≤ CM)
  (hCH : ∀ (t : Icc (0 : ℝ) I.parent.T) x, ‖fderiv ℝ (S.evolution.force t) x‖ ≤ CH)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : V ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)

/-- The renewed frame of the joined choice at the target time of the low geometry. -/
@[expose] def renewal : ParentFrame (F.parent.transverseData m hm R support hSupport)
    (I.geometry.lowGeometry I.halfBall).targetTime :=
  S.joinedTargetRenewal (state I S k hk nextEll hnext hnext1 F hSym) rfl
    I.normal I.normal_unit I.coordinates I.support I.support_compact
    m hm R support hSupport I.historyTime I.history_pos I.history_lt I.history I.geometry I.halfBall
    I.cutoff_support CM CH K (k^(-(1/4 : ℝ)))
    hCM0 hK (rpow_nonneg hk.pos.le _) hMK hHK
    (fun t _ ↦ by exact S.evolution.centerStrain_bound CM hCM t)
    (fun t _ ↦ by exact S.evolution.centerCurvature_bound CH hCH t)
    I.delta_pos k (fun t _ ↦ center_error I S k hk nextEll hnext hnext1 F hSym t)

local notation "Pnew" => F.renewal hSym CM CH K hCM0 hK hMK hHK hCM hCH m hm R support hSupport

/-- The renewed joined frame matches the renewal conditions at the target time. -/
theorem renewal_matches : RenewalAtTarget (I.geometry.lowGeometry I.halfBall) Pnew := by
  unfold renewal
  apply SmoothState.joinedTargetRenewal_matches

end Euler.ParentPacketFrames.GeometryJoinedChoice
