/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Stage.Geometry.Forward.Assembly
public import Euler.Construction.Stage.Geometry.LowBounds

/-!
# Primary size of the first stage

The forward primary has the same good-time size bound and pressure sign as the joined primary.
At time zero and on the early interval its size has the exponential gain of the target ratio.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.PacketSourceGeometry.ForwardGuards

open Set InnerProductSpace ContinuousLinearMap Euler.SpatialCutoffs Euler.PacketMovingFrame
  Euler.TransversePacketProvider Euler.PacketGeometryLowBounds Euler.PacketForwardFactorization

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {P : ParentFrame D 0} (G : ForwardGuards P)
  (hball : (1 / 2 : ℝ) ≤ G.radius)

/-- The geometry data on the half ball. -/
@[expose] def lowGeometry : PhysicalGeometryData {x : ℝ^3 // ‖x‖ ≤ (1/2 : ℝ)} :=
  G.geometryData {x | ‖x‖ ≤ (1/2 : ℝ)} (by norm_num) (fun _ hx ↦ hx.trans hball)

/-- The amplitude of the half-ball geometry. -/
@[expose] def primaryAmplitude : ℝ := (G.lowGeometry hball).amplitude

/-- The primary amplitude is nonnegative. -/
theorem primaryAmplitude_nonneg : 0 ≤ G.primaryAmplitude hball :=
  Euler.PacketGeometryLowBounds.amplitude_nonneg (G.lowGeometry hball)

/-- The early ratio, with the factor `exp(-1/(4σ))`. -/
@[expose] def earlyRatio (_G : ForwardGuards P) : ℝ :=
  cutoffBound*(earlyPrefactor*P.horizon^5*Real.exp (-(1/(4*P.sigma))))

omit [CompleteSpace U] in
/-- The early ratio is nonnegative. -/
theorem earlyRatio_nonneg : 0 ≤ G.earlyRatio := by
  unfold earlyRatio
  positivity [cutoffBound_pos, G.horizon_lower, earlyPrefactor_pos]

include G in
omit [CompleteSpace U] in
/-- The scaled time lies in `[0, horizon]`. -/
private theorem scaledTime_mem (t : Icc (0 : ℝ) D.T) :
    scaledTime 0 P.a P.epsilon t ∈ Icc 0 P.horizon := by
  have ha := G.a_pos
  have he := G.epsilon_pos
  constructor
  · unfold scaledTime
    exact mul_nonneg (div_nonneg ha.le he.le) (by simpa using t.property.1)
  · have hh := mul_le_mul_of_nonneg_left t.property.2 (div_nonneg ha.le he.le)
    calc
      _ = (P.a/P.epsilon)*(t : ℝ) := by unfold scaledTime; ring
      _ ≤ (P.a/P.epsilon)*D.T := hh
      _ = _ := by unfold ParentFrame.horizon; ring

/-- The size of the half-ball geometry is `|n| |v|`. -/
private theorem lowGeometry_size (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (hx : ‖x‖ ≤ (1 / 2 : ℝ)) :
    (G.lowGeometry hball).size ⟨x, hx⟩ (scaledTime 0 P.a P.epsilon t) =
      ‖D.normal.field t x‖*‖uncutVelocity D G.initialCoordinate t x‖ := by
  change ‖D.normal.field (D.clamp (physicalTime 0 P.a P.epsilon (scaledTime 0 P.a P.epsilon t))) x‖*
    ‖uncutVelocity D G.initialCoordinate
        (physicalTime 0 P.a P.epsilon (scaledTime 0 P.a P.epsilon t)) x‖ = _
  rw [physicalTime_scaledTime G.a_pos.ne' G.epsilon_pos.ne', Data.clamp_coe]

/-- The cut-off size is the inner cutoff times the uncut size. -/
private theorem cutoff_amplitude_size (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    G.primaryAmplitude hball*(‖D.normal.field t x‖*‖canonicalVelocity D G.initialCoordinate t x‖) =
      innerCutoff
          x*(G.primaryAmplitude
              hball*(‖D.normal.field t x‖*‖uncutVelocity D G.initialCoordinate t x‖)) := by
  rw [canonicalVelocity, norm_smul, Real.norm_of_nonneg (innerCutoff_nonneg x)]
  ring

/-- On the good interval the primary size is at most `δ h goodRatio`. -/
theorem good_primary_size (t : Icc (0 : ℝ) D.T)
    (ht : 1 ≤ scaledTime 0 P.a P.epsilon t) (x : ℝ^3) :
    G.primaryAmplitude hball*(‖D.normal.field t x‖*‖canonicalVelocity D G.initialCoordinate t x‖) ≤
      G.δ*G.hchild*goodRatio := by
  rw [G.cutoff_amplitude_size hball t x]
  calc
    _ ≤ cutoffBound*(G.δ*G.hchild*(64*Real.exp 6)) :=
      innerCutoff_mul_le (by positivity [G.delta_nonneg, G.child_nonneg]) fun hx ↦ by
        have hg := good_amplitude_size (G.lowGeometry hball) ⟨x, hx⟩
          (scaledTime 0 P.a P.epsilon t) ⟨ht, (G.scaledTime_mem t).2⟩
        rw [G.lowGeometry_size hball t x hx] at hg
        exact hg
    _ = _ := by unfold goodRatio; ring

include hball in
/-- On the good interval the primary flux is nonnegative. -/
theorem good_primary_flux (t : Icc (0 : ℝ) D.T)
    (ht : 1 ≤ scaledTime 0 P.a P.epsilon t) (x : ℝ^3) :
    0 ≤ ⟪D.normal.field t x, D.M.field t x (canonicalVelocity D G.initialCoordinate t x)⟫_ℝ := by
  rw [canonicalVelocity, map_smul, real_inner_smul_right]
  refine innerCutoff_mul_nonneg fun hx ↦ ?_
  have hg := good_flux (G.lowGeometry hball) ⟨x, hx⟩ (scaledTime 0 P.a P.epsilon t)
    ⟨ht, (G.scaledTime_mem t).2⟩
  change 0 <
      ⟪D.normal.field (D.clamp (physicalTime 0 P.a P.epsilon (scaledTime 0 P.a P.epsilon t))) x,
    D.M.field (D.clamp (physicalTime 0 P.a P.epsilon (scaledTime 0 P.a P.epsilon t))) x
      (uncutVelocity D G.initialCoordinate
        (physicalTime 0 P.a P.epsilon (scaledTime 0 P.a P.epsilon t)) x)⟫_ℝ at hg
  rw [physicalTime_scaledTime G.a_pos.ne' G.epsilon_pos.ne', Data.clamp_coe] at hg
  exact hg.le

/-- On the early interval the primary size is at most `δ h earlyRatio`. -/
theorem early_primary_size (t : Icc (0 : ℝ) D.T)
    (ht : scaledTime 0 P.a P.epsilon t ≤ 1) (x : ℝ^3) :
    G.primaryAmplitude hball*(‖D.normal.field t x‖*‖canonicalVelocity D G.initialCoordinate t x‖) ≤
      G.δ*G.hchild*G.earlyRatio := by
  rw [G.cutoff_amplitude_size hball t x]
  calc
    _ ≤ cutoffBound*(G.δ*G.hchild*(earlyPrefactor*P.horizon^5*Real.exp (-(1/(4*P.sigma))))) :=
      innerCutoff_mul_le
        (by positivity [G.delta_nonneg, G.child_nonneg, G.horizon_lower, earlyPrefactor_pos])
        fun hx ↦ by
          have hg := early_amplitude_size (G.lowGeometry hball) ⟨x, hx⟩
            (scaledTime 0 P.a P.epsilon t) ⟨(G.scaledTime_mem t).1, ht⟩
          rw [G.lowGeometry_size hball t x hx] at hg
          exact hg
    _ = _ := by unfold earlyRatio; ring

end Euler.PacketSourceGeometry.ForwardGuards
