/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Mean.Packets.Regularity.Homogeneity
public import Euler.Original.Mean.Packets.Data.SobolevData
import Euler.Analysis.Parameters.Sobolev.Algebra.Scaling

/-!
# Mean estimates with a forcing envelope

In §3.5 the mean force at order `p` carries a scalar envelope that grows with `p`. The forcing
is normalized by this envelope before the solve and the envelope is restored by homogeneity, so
every radius condition depends only on the source data and the normalized forcing scale, never
on the grade. A zero envelope is handled by zero forcing, whose solution fields vanish.

## Main results

* `envelope_bounds`: Lemma 3.2 for a forcing with a nonnegative scalar envelope.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5 and Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 7.4, 8.3, 8.4 and 9.
-/

public section

section

noncomputable section

namespace Euler.MeanPacketProvider.Forcing

open Set MeasureTheory EulerMeanSolenoidal Euler.PacketProfileRecursion

variable {D : Data} {raw : VectorField} (G : Forcing D raw)

/-- A forcing with zero path vanishes pointwise. -/
private theorem raw_zero_of_path_zero (hp : G.path = 0) (t : Icc (0 : ℝ) D.T) (x : ℝ^3) (θ : ℝ) :
    raw (t,(x,θ)) = 0 := by
  have hpt : G.path t = 0 := congrArg (fun p : C(Icc (0 : ℝ) D.T,L2) ↦ p t) hp
  have hz : (G.path t : ℝ^3 → ℝ^3) =ᵐ[volume] (fun _ ↦ (0 : ℝ^3)) := by
    rw [hpt]
    exact Lp.coeFn_zero ℝ^3 2 volume
  have hc : Continuous (fun y ↦ raw (t,(y,θ))) := by
    have he : (fun y ↦ raw (t,(y,θ))) = (G.slices t).field := funext (fun y ↦ G.raw_eq t y θ)
    rw [he]
    exact (G.slices t).smooth.continuous
  exact congrFun (Measure.eq_of_ae_eq ((G.path_ae_raw t θ).symm.trans hz) hc continuous_const) x

/-- Zero forcing gives zero velocity, time derivative and pressure force. -/
private theorem paths_zero_of_raw_zero
    (hz : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t, (x, θ)) = 0) :
    G.velocityPath = 0 ∧ G.derivativePath = 0 ∧ G.pressureForcePath = 0 := by
  have hs : ∀ (t : Icc (0 : ℝ) D.T) x θ, raw (t,(x,θ)) = (0 : ℝ) • raw (t,(x,θ)) := by
    intro t x θ
    rw [hz t x θ, zero_smul]
  exact ⟨by simpa only [zero_smul] using velocityPath_smul G G 0 hs,
    by simpa only [zero_smul] using derivativePath_smul G G 0 hs,
    by simpa only [zero_smul] using pressureForcePath_smul G G 0 hs⟩

/-- A forcing with zero path gives zero velocity, time derivative and pressure force. -/
private theorem paths_zero_of_path_zero (hp : G.path = 0) :
    G.velocityPath = 0 ∧ G.derivativePath = 0 ∧ G.pressureForcePath = 0 :=
  paths_zero_of_raw_zero G (raw_zero_of_path_zero G hp)

end Euler.MeanPacketProvider.Forcing

end

end

section

/-!
## Estimates with an external forcing envelope

The scalar amplitude is normalized before the solve and restored by homogeneity. Every
radius condition depends only on the source data and the normalized forcing scale, never
on the grade or its envelope. A zero envelope is handled by zero forcing.
-/

noncomputable section

namespace Euler.MeanPacketProvider.SobolevData

open Set EulerMeanSolenoidal Euler.MeanTimeTranslation Euler.MeanTimeContinuousTranslation
  Euler.ParameterWordGevrey Euler.Gevrey Euler.PacketProfileRecursion
open scoped ContDiff

variable {D : Data} {ι : Type*} [Fintype ι] {q : ℕ} {R : ℝ}

/-- Lemma 3.2 for a forcing bounded by `A` times a majorant, for any `A ≥ 0`, with the same
external radius. -/
theorem envelope_bounds (E : SobolevData D ι q R)
    (directions : ι → ℝ^3) (hd : ∀ i, ‖directions i‖ ≤ 1)
    {raw : VectorField} (G : Forcing D raw) (d : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hfb : ∀ n a, block directions q (fun b : ℝ^3 ↦ timeTranslation D.T b G.lp) n a ≤
      A*(E.Cf*majorant R d n))
    (hfCb : ∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b G.path) n a ≤
      A*(E.Cf*majorant R d n)) :
    (∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b G.velocityPath) n a ≤
      A*(E.velocityAmplitude*majorant R (d+2) n)) ∧
    (∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b G.derivativePath) n a ≤
      A*(E.derivativeAmplitude*majorant R (d+3) n)) ∧
    (∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b G.pressureForcePath) n a ≤
      A*(E.pressureAmplitude*majorant R (d+3) n)) := by
  rcases eq_or_lt_of_le hA with hzero | hpos
  · subst A
    have hv := value_zero_of_block_zero_bound directions q
      (fun b : ℝ^3 ↦ pathTranslation D.T b G.path) 0 (by simpa only [zero_mul] using hfCb 0 0)
    have he : pathTranslation D.T 0 G.path = G.path := by
      apply ContinuousMap.ext
      intro t
      exact translation_zero (G.path t)
    have hp : G.path = 0 := he.symm.trans hv
    have hzero := G.paths_zero_of_path_zero hp
    simp only [hzero.1, hzero.2.1, hzero.2.2, map_zero, block_zero_function, zero_mul,
      le_refl, implies_true, and_self]
  · let H : Forcing D (A⁻¹ • raw) := G.smul A⁻¹
    have hscale : ∀ (t : Icc (0 : ℝ) D.T) x θ,
        (A⁻¹ • raw) (t,(x,θ)) = A⁻¹ • raw (t,(x,θ)) := fun _ _ _ ↦ rfl
    have hLp : (fun b : ℝ^3 ↦ timeTranslation D.T b H.lp) =
        fun b : ℝ^3 ↦ A⁻¹ • timeTranslation D.T b G.lp := by
      funext b
      exact (congrArg (timeTranslation D.T b) (Forcing.lp_smul G H A⁻¹ hscale)).trans
        ((timeTranslation D.T b).map_smul A⁻¹ G.lp)
    have hPath : (fun b : ℝ^3 ↦ pathTranslation D.T b H.path) =
        fun b : ℝ^3 ↦ A⁻¹ • pathTranslation D.T b G.path := by
      funext b
      exact (congrArg (pathTranslation D.T b) (Forcing.path_smul G H A⁻¹ hscale)).trans
        ((pathTranslation D.T b).map_smul A⁻¹ G.path)
    have hn : ∀ n a, block directions q (fun b : ℝ^3 ↦ timeTranslation D.T b H.lp) n a ≤
        E.Cf*majorant R d n := by
      intro n a
      refine (congrArg (fun g : ℝ^3 → Euler.TimeLp D.T L2 ↦
        block directions q g n a) hLp).trans_le ?_
      exact block_normalize_bound directions q _ G.lp_orbit A hpos R E.Cf d n a (hfb n a)
    have hnC : ∀ n a, block directions q (fun b : ℝ^3 ↦ pathTranslation D.T b H.path) n a ≤
        E.Cf*majorant R d n := by
      intro n a
      refine (congrArg (fun g : ℝ^3 → C(Icc (0 : ℝ) D.T,L2) ↦
        block directions q g n a) hPath).trans_le ?_
      exact block_normalize_bound directions q _ G.path_orbit A hpos R E.Cf d n a (hfCb n a)
    have hbounds := E.normalized_bounds directions hd H d hn hnC
    have hback : ∀ (t : Icc (0 : ℝ) D.T) x θ,
        raw (t,(x,θ)) = A • (A⁻¹ • raw) (t,(x,θ)) := by
      intro t x θ
      simp only [Pi.smul_apply, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hVB := Forcing.velocityPath_smul H G A hback
    have hVD := Forcing.derivativePath_smul H G A hback
    have hVP := Forcing.pressureForcePath_smul H G A hback
    refine ⟨?_, ?_, ?_⟩
    · intro n a
      apply block_restore_bound directions q _ _ H.velocityPath_orbit A hpos.le
        (fun b ↦ (congrArg (pathTranslation D.T b) hVB).trans
          ((pathTranslation D.T b).map_smul A H.velocityPath)) R E.velocityAmplitude (d+2) n a
              (hbounds.1 n a)
    · intro n a
      apply block_restore_bound directions q _ _ H.derivativePath_orbit A hpos.le
        (fun b ↦ (congrArg (pathTranslation D.T b) hVD).trans
          ((pathTranslation D.T b).map_smul A H.derivativePath)) R E.derivativeAmplitude (d+3) n a
              (hbounds.2.1 n a)
    · intro n a
      apply block_restore_bound directions q _ _ H.pressureForcePath_orbit A hpos.le
        (fun b ↦ (congrArg (pathTranslation D.T b) hVP).trans
          ((pathTranslation D.T b).map_smul A H.pressureForcePath)) R E.pressureAmplitude (d+3) n a
              (hbounds.2.2 n a)

end Euler.MeanPacketProvider.SobolevData

end

end
