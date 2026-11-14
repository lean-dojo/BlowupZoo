/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Stage.Activation.SourceData

public import Euler.Construction.Stage.Geometry.JoinedBudget
public import Euler.Construction.Parent.Forward.Geometry.Input
import Euler.Packets.Profile.Envelope

/-!
# Amplitude envelope of the full time profile

The grade scale of a stage is built from the time profile `α g` extended to the whole interval
`[0, T]` (history plus the stage itself), so a bound `B ≥ 1` on this profile also bounds the base
scale `H0` of the resulting `Scales` (`Scales.ofTimeProfile_H0_le`). The profile is at most
`8 exp 6 · δ hchild (1 + C₀)`, where `C₀` bounds the parent deformation gradient. For the first
stage (`ForwardGuards`) there is no history part and the bound is `8 exp 6 · δ hchild`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.4 and 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14, 17.1 and 17.2.
-/

public section

noncomputable section

namespace Euler.PacketSourceGeometry.ParentFrame

open Set InnerProductSpace Euler.PacketMovingFrame Euler.PacketNormalizedPrimary
  Euler.PacketCrossProduct Euler.TransversePacketProvider

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} {τ : ℝ} (P : ParentFrame D τ) (hτ : 0 < τ) (hτT : τ < D.T)

/-- The inverse ray scale at activation is bounded by the frame bound of the source data, because
`m × v / (|m||v|)` is a unit vector. -/
theorem rayScale_inv_le_frameBound : (P.rayScale hτ hτT)⁻¹ ≤ D.frameBound := by
  have hn := (frame_orthonormal (unit (P.m τ)) (unit (P.v τ))
    (unit_inner_self (P.ray_nonzero τ ⟨le_rfl, hτT.le⟩))
    (unit_inner_self (P.velocity_nonzero τ ⟨le_rfl, hτT.le⟩))
    (unit_inner_zero (P.tangent τ ⟨le_rfl, hτT.le⟩))).norm_eq_one 2
  change ‖cross (unit (P.m τ)) (unit (P.v τ))‖=1 at hn
  exact (D.activationRayScale_bounds ⟨τ, hτ.le, hτT.le⟩
    (cross (unit (P.m τ)) (unit (P.v τ))) hn).2.2

end Euler.PacketSourceGeometry.ParentFrame

namespace Euler.PacketSourceGeometry.Guards

open Set Euler.TransversePacketProvider Euler.Gevrey

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {τ : ℝ} {hτ : 0 < τ} {hτT : τ < D.T} {P : ParentFrame D τ}
  {H : HistoryData (D.initial τ hτ hτT.le)} (J : Guards hτ hτT P H)
  (hball : (1 / 2 : ℝ) ≤ J.radius)

/-- The amplitude bound along the chosen growth profile with `1/s₀` replaced by the frame bound. -/
private theorem sourceGrowthProfile_amplitude_frame (t : Icc (0 : ℝ) (D.T - τ)) :
    J.primaryAmplitude hball*J.sourceGrowthProfile hball t ≤
      8*Real.exp 6*J.δ*J.hchild*D.frameBound := by
  apply (J.sourceGrowthProfile_amplitude hball t).trans
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (P.rayScale_inv_le_frameBound hτ hτT)
    (by positivity [J.delta_nonneg, J.child_nonneg])

variable (L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6)
  (hg : L.g = J.sourceGrowthProfile hball)

include hg in
/-- The full time profile of a joined budget whose growth profile is the chosen one satisfies
`α g ≤ 8 exp 6 · δ hchild (1 + C₀)` on `[0, T]`. -/
theorem budget_fullProfile_amplitude (t : Icc (0 : ℝ) D.T) :
    J.primaryAmplitude hball*L.fullProfile t ≤
      8*Real.exp 6*J.δ*J.hchild*(1+L.C₀) := by
  have hF : ∀ t x, ‖D.F.field t x‖ ≤ L.C₀ := by
    intro t x
    simpa only [norm_iteratedFDeriv_zero, majorant, Nat.zero_add, Nat.factorial_zero,
      Nat.cast_one, pow_zero, mul_one, one_pow] using L.frame_bound 0 t x
  have hframe := D.frameBound_le_of_frame L.C₀ L.C₀_nonneg hF
  have hf (s : Icc (0 : ℝ) (D.T-τ)) :
      J.primaryAmplitude hball*L.g s ≤ 8*Real.exp 6*J.δ*J.hchild*(1+L.C₀) := by
    rw [hg]
    exact (J.sourceGrowthProfile_amplitude_frame hball s).trans
      (mul_le_mul_of_nonneg_left hframe (by positivity [J.delta_nonneg, J.child_nonneg]))
  have ha := hf ⟨0, le_rfl, (sub_pos.mpr hτT).le⟩
  rw [L.initial_one, mul_one] at ha
  exact Euler.ElapsedTimePathGluing.smul_profile_le D.T τ hτ.le hτT.le L.g L.initial_one
    (J.primaryAmplitude hball) _ ha hf t

end Euler.PacketSourceGeometry.Guards

namespace Euler.PacketSourceGeometry.ForwardGuards

open Set Euler.TransversePacketProvider

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {P : ParentFrame D 0} (J : ForwardGuards P)
  (hball : (1 / 2 : ℝ) ≤ J.radius)
  (L : Euler.TransversePacketForward.Budget D (Fin 4) 6)
  (hg : L.g = J.sourceGrowthProfile hball)

include hg in
/-- For the first stage, `α g ≤ 8 exp 6 · δ hchild` along the budget's growth profile. -/
theorem budget_profile_amplitude (t : Icc (0 : ℝ) D.T) :
    J.primaryAmplitude hball*L.g t ≤ 8*Real.exp 6*J.δ*J.hchild := by
  rw [hg]
  exact J.sourceGrowthProfile_amplitude hball t

end Euler.PacketSourceGeometry.ForwardGuards
