/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Renewal.Parameters
public import Euler.Construction.Stage.Geometry.Forward.LowBounds
public import Euler.Construction.Parent.Geometry.StateGeometry

/-!
# The target of a primary is the next activation time

The geometric target of the forward or joined primary is the activation time of the next parent
frame. `forwardTargetRenewal` and `joinedTargetRenewal` build the next frame from the `SmoothState`
renewals, with the source-selected amplitude and primary. `forwardTargetRenewal_matches` and
`joinedTargetRenewal_matches` prove, from these definitions, that the new frame satisfies
`RenewalAtTarget`: its ray and primary are the ray and primary of the old source at the target.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14 and 17.2.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.SmoothState

open Set InnerProductSpace ContinuousLinearMap Euler.TransverseFrameCoordinates
  Euler.TransversePacketProvider Euler.PacketSourceGeometry Euler.SpatialCutoffs
  Euler.PeriodicProfile Euler.PacketMovingFrame

variable {A N : Parent} (S : SmoothState A) (T : SmoothState N) (hTime : N.T = A.T)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (J : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hSupport : IsCompact support)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (mNext : ℝ^3) (hmNext : ‖mNext‖ = 1) (JNext : V ≃ₗᵢ[ℝ] referencePlane mNext)
  (supportNext : Set ℝ^3) (hSupportNext : IsCompact supportNext)

local notation "D" => A.transverseData m hm J support hSupport
local notation "DNext" => N.transverseData mNext hmNext JNext supportNext hSupportNext

section Forward

variable {P : ParentFrame (A.transverseData m hm J support hSupport) 0} (G : ForwardGuards P)
    (hball : (1 / 2 : ℝ) ≤ G.radius)

local notation "Geo" => ForwardGuards.lowGeometry G hball
local notation "tNext" => PhysicalGeometryData.targetTime (ForwardGuards.lowGeometry G hball)

variable (CM CH K error : ℝ) (hCM : 0 ≤ CM) (hK : 1 ≤ K) (he : 0 ≤ error)
  (hMK : CM ≤ K) (hHK : CM ^ 2 + CH ≤ K ^ 2)
  (hM : ∀ t ∈ Icc (G.lowGeometry hball).targetTime N.T, ‖A.centerStrain t‖ ≤ CM)
  (hH : ∀ t ∈ Icc (G.lowGeometry hball).targetTime N.T, ‖A.centerCurvature t‖ ≤ CH)
  (hδ : 0 < G.δ) (k : ℝ)
  (hsource : ∀ t : Icc (0 : ℝ) A.T, (G.lowGeometry hball).targetTime ≤ (t : ℝ) →
    ‖fderiv ℝ (S.velocityIncrement T t) 0 -
      (G.primaryAmplitude hball * deriv (profile G.δ)
        (k * ⟪m, S.evolution.inverse.normalized t 0⟫_ℝ)) •
        rankOne ℝ (Euler.PacketForwardFactorization.canonicalVelocity
          (A.transverseData m hm J support hSupport) G.initialCoordinate t
          (S.evolution.inverse.normalized t 0))
          ((A.transverseData m hm J support hSupport).normal.field t
            (S.evolution.inverse.normalized t 0))‖ ≤ error)

/-- The next parent frame in the forward branch, built from the forward source primary and its
target-normalized amplitude. -/
@[expose] def forwardTargetRenewal : ParentFrame DNext tNext :=
  S.forwardRenewal T hTime m hm J support hSupport
    mNext hmNext JNext supportNext hSupportNext
    tNext ((G.lowGeometry hball).target_time_mem).1 CM CH K error
    hCM hK he hMK hHK hM hH G.δ hδ (G.primaryAmplitude hball) k
    G.initialCoordinate G.initialCoordinate_ne_zero hsource

local notation "Q" => forwardTargetRenewal S T hTime m hm J support hSupport
  mNext hmNext JNext supportNext hSupportNext G hball CM CH K error
  hCM hK he hMK hHK hM hH hδ k hsource

/-- The forward renewal matches the geometry at the target. -/
theorem forwardTargetRenewal_matches : RenewalAtTarget Geo Q := by
  let t : Icc (0 : ℝ) A.T := ⟨tNext,(G.lowGeometry hball).target_time_mem⟩
  constructor
  · change A.centerStrain t = (D).M.field ((D).clamp (t : ℝ)) 0
    rw [Data.clamp_coe D t]
    exact (A.source_strain_eq m hm J support hSupport t).symm
  · change A.sourceNormal m t = (D).normal.field ((D).clamp (t : ℝ)) 0
    rw [Data.clamp_coe D t]
    exact (A.source_normal_eq m hm J support hSupport t).symm
  · rfl
  · rfl

end Forward

section Joined

variable (s : ℝ) (hs : 0 < s) (hsT : s < A.T)
  (H : HistoryData ((A.transverseData m hm J support hSupport).initial s hs hsT.le))
  {P : ParentFrame (A.transverseData m hm J support hSupport) s}
  (G : Guards hs hsT P H) (hball : (1 / 2 : ℝ) ≤ G.radius)
  (hcut : tsupport innerCutoff ⊆ support)

local notation "Geo" => Guards.lowGeometry G hball
local notation "tNext" => PhysicalGeometryData.targetTime (Guards.lowGeometry G hball)

variable (CM CH K error : ℝ) (hCM : 0 ≤ CM) (hK : 1 ≤ K) (he : 0 ≤ error)
  (hMK : CM ≤ K) (hHK : CM ^ 2 + CH ≤ K ^ 2)
  (hM : ∀ t ∈ Icc (G.lowGeometry hball).targetTime N.T, ‖A.centerStrain t‖ ≤ CM)
  (hH : ∀ t ∈ Icc (G.lowGeometry hball).targetTime N.T, ‖A.centerCurvature t‖ ≤ CH)
  (hδ : 0 < G.δ) (k : ℝ)
  (hsource : ∀ t : Icc (0 : ℝ) A.T, (G.lowGeometry hball).targetTime ≤ (t : ℝ) →
    ‖fderiv ℝ (S.velocityIncrement T t) 0 -
      (G.primaryAmplitude hball * deriv (profile G.δ)
        (k * ⟪m, S.evolution.inverse.normalized t 0⟫_ℝ)) •
        rankOne ℝ (Euler.PacketPrimaryFactorization.canonicalVelocity
          s hs hsT H G.terminal hcut t (S.evolution.inverse.normalized t 0))
          ((A.transverseData m hm J support hSupport).normal.field t
            (S.evolution.inverse.normalized t 0))‖ ≤ error)

/-- The next parent frame in the joined branch, keeping the activation-selected endpoint and the
stationary-history initial trace. -/
@[expose] def joinedTargetRenewal : ParentFrame DNext tNext :=
  S.joinedRenewal T hTime m hm J support hSupport
    mNext hmNext JNext supportNext hSupportNext
    tNext (hs.le.trans ((G.lowGeometry hball).target_time_mem).1) CM CH K error
    hCM hK he hMK hHK hM hH G.δ hδ (G.primaryAmplitude hball) k
    s hs hsT H G.terminal G.terminal_properties.1 hcut hsource

local notation "Q" => joinedTargetRenewal S T hTime m hm J support hSupport
  mNext hmNext JNext supportNext hSupportNext s hs hsT H G hball hcut CM CH K error
  hCM hK he hMK hHK hM hH hδ k hsource

/-- The joined renewal matches the geometry at the target. -/
theorem joinedTargetRenewal_matches : RenewalAtTarget Geo Q := by
  let t : Icc (0 : ℝ) A.T :=
    ⟨tNext,hs.le.trans ((G.lowGeometry hball).target_time_mem).1,
      ((G.lowGeometry hball).target_time_mem).2⟩
  constructor
  · change A.centerStrain t = (D).M.field ((D).clamp (t : ℝ)) 0
    rw [Data.clamp_coe D t]
    exact (A.source_strain_eq m hm J support hSupport t).symm
  · change A.sourceNormal m t = (D).normal.field ((D).clamp (t : ℝ)) 0
    rw [Data.clamp_coe D t]
    exact (A.source_normal_eq m hm J support hSupport t).symm
  · rfl
  · rfl

end Joined
end Euler.ParentPacketFrames.SmoothState
