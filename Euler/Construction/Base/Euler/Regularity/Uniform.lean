/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Base.Euler.Regularity.Gevrey

/-!
# Uniform bounds for the base family

For `|β| ≤ 1`, the map `linear β` has norm at most two, so a single amplitude bounds every base
datum of the family `curl(χ_B · (−x × (linear β) x)/3)`. This covers `β = x₀⁻²` for every `x₀ ≥ 1`,
so the base flow constants of §5.1 do not depend on the scale parameter `x₀`.

## Main definitions

* `uniformAmplitude`: the sup amplitude `1 + ‖curl‖ · 3 · (3 · cutoffAmplitude · 48) · 256`, the
  value of `velocityAmplitude` at `‖L‖ = 2` plus one
* `uniformL2Amplitude`: the uniform `L²` amplitude `uniformAmplitude · volumeFactor`
* `uniformRadius`: the Gevrey radius `1024` of every base datum in the family, see `field_jet_bound`

## Main results

* `velocityAmplitude_le_uniform`: for `|β| ≤ 1`, `velocityAmplitude (linear β) ≤ uniformAmplitude`
* `field_uniform_jet`: for `|β| ≤ 1` the base datum has `L²` jet bound `uniformL2Amplitude` with
  radius `uniformRadius`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.BaseDatum

open Set EulerLpTranslation
open Core.SpatialCurl (curlLinear curlLinear_apply)

/-- The sup amplitude `1 + ‖curl‖ · 3 · (3 · cutoffAmplitude · 48) · 256`, the value of
`velocityAmplitude` at `‖L‖ = 2` plus one. -/
def uniformAmplitude : ℝ := 1+‖curlLinear‖*(3*(3*cutoffAmplitude*(24*2))*256)

/-- The uniform amplitude is positive. -/
private theorem uniformAmplitude_pos : 0 < uniformAmplitude := by
  have h := cutoffAmplitude_nonneg
  unfold uniformAmplitude
  positivity

/-- For `|β| ≤ 1`, `velocityAmplitude (linear β) ≤ uniformAmplitude`. -/
private theorem velocityAmplitude_le_uniform (β : ℝ) (hβ : |β| ≤ 1) :
    velocityAmplitude (linear β) ≤ uniformAmplitude := by
  have hL : ‖linear β‖ ≤ 2 := (linear_norm β).trans (by linarith)
  have hc := cutoffAmplitude_nonneg
  calc
    velocityAmplitude (linear β) ≤ ‖curlLinear‖*(3*(3*cutoffAmplitude*(24*2))*256) := by
      unfold velocityAmplitude potentialAmplitude
      gcongr
    _ ≤ uniformAmplitude := by unfold uniformAmplitude; linarith

/-- The uniform `L²` amplitude `uniformAmplitude · volumeFactor`. -/
def uniformL2Amplitude : ℝ := uniformAmplitude*volumeFactor

/-- The uniform `L²` amplitude is nonnegative. -/
theorem uniformL2Amplitude_nonneg : 0 ≤ uniformL2Amplitude :=
  mul_nonneg uniformAmplitude_pos.le volumeFactor_nonneg

/-- The Gevrey radius `1024` of every base datum in the family, see `field_jet_bound`. -/
abbrev uniformRadius : ℝ := 1024

/-- For `|β| ≤ 1` the base datum has `L²` jet bound `uniformL2Amplitude` with radius
`uniformRadius`. -/
theorem field_uniform_jet (β : ℝ) (hβ : |β| ≤ 1) :
    (field (linear β)).HasJetBound uniformL2Amplitude uniformRadius :=
  (field_jet_bound (linear β)).mono
    (mul_nonneg (velocityAmplitude_nonneg _) volumeFactor_nonneg) (by norm_num)
    (mul_le_mul_of_nonneg_right (velocityAmplitude_le_uniform β hβ) volumeFactor_nonneg) le_rfl

end Euler.BaseDatum
