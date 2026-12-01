/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Actual.Stage.InitialCopies
import NavierStokes.Precision.BaseFloor
import Questions.NavierStokes

/-!
# The size of one pulse in the chart of a band

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? The first step of the answer: how
large is one pulse of the construction, as an inequality at every point of its chart? The library
proves that the pulses lie in a weighted class of order `1/2`. This file turns that membership into
a pointwise bound for the velocity of one pulse.

## The idea

The primary waves of the forced Navier–Stokes blowup are sums of pieces, one for each label and each
of the two signs. In the chart of band `n` the velocity of a piece is the real part of a complex
amplitude times a carrier of modulus one, so each velocity component is at most the norm of the
amplitude. The amplitude after the curl correction is the cut amplitude plus the correction, and
both lie in the uniform wave class of order `1/2`: one constant and one degree serve all labels and
all bands. The class bound at order zero of differentiation, with the edge weight absorbed on the
strip, is `‖amplitude‖ ≤ A ε_n^(1/2) (max 1 S_n)^d`.

## Main results

Every statement is for the selected construction with every budget `B` and every threshold `N0`,
and there for every signed label, every band and every strip point. The constants `A` and `d` are
existential.

* **construction** `exact_amplitude_uniform`: the corrected amplitudes of the pieces are a uniform
  wave class of order `1/2` on the product strip, with the envelope of the label as weight.
* **construction** `exact_amplitude_bound`: there are `A ≥ 0` and a natural number `d` such that
  for every signed label, every band `n` and every point `x` of the strip of the chart,
  `‖amplitude n x‖ ≤ A ε_n^(1/2) (max 1 S_n)^d`, with `ε_n = Q_n^h` and `S_n = n²`.
* **construction** `abs_velocity_le`: the same bound for each component of the velocity of the
  piece.

## Relations

* Uses `LabelSumBounds.UniformWaveClass`, the class statements `chart_cut_amplitude_uniform` and
  `chart_curl_uniform` for the pieces, and `PhysicalClassBounds.UniformClass.edge_absorbed` (the
  edge weight is bounded on the strip).

* `exact_amplitude_bound` is `exact_amplitude_uniform` read at order zero; `abs_velocity_le` follows
  because the carrier has modulus one.

* Used by `WaveSize.abs_seed_oscillation_le`: at a strip point at most one piece is not zero, so the
  bound for one piece is the bound for the sum.

## What stays open

`A` and `d` come from existence statements (the constants of the wave classes) and are not
computed; they depend on `B` and `N0`. The power of `S_n` is not shown to be `1/4`. The bounds are
for one piece in normalized chart variables. `NavierStokes.Precision.WaveSize` bounds the
normalized seed sum; its physical reading uses the graph identity
`InitialPhysicalData.velocity_chart_slow`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.5: the primary waves lie in the wave class of order `1/2`; Lemma 7.7: the curl
  correction.
-/

noncomputable section

namespace NavierStokes.Precision.PulseSize

open WeightedClasses CorrectionInitialization SelectedPrimaryBounds HarmonicCalculus

variable {B N0 : ℕ}

/-- The product strip of the selected primary family has flat edge geometry. -/
private theorem fullStrip_flat_geometry :
    ∃ cL cR L : ℝ, ∃ ρ : SelectedPrimary.FullPoint → ℝ,
      PhysicalClassBounds.FlatGeometry fullStrip cL cR L ρ := by
  obtain ⟨cL, cR, L, ρ, h⟩ := InitialPhysicalData.strip_flat_geometry
  exact ⟨cL, cR, L, fun x ↦ ρ x.1, h.left_pos, h.right_pos, fun x hx ↦ h.position x.1 hx,
    fun x hx ↦ h.delta_eq x.1 hx, fun x hx ↦ h.zeta_eq x.1 hx⟩

/-- **The corrected amplitudes are a uniform wave class of order `1/2`.** For the selected
construction, the amplitudes of the primary pieces after the curl correction lie in the wave class
of order `1/2` on the product strip, with one constant and one degree for all labels, both signs
and all bands, for each jet order.

Why it matters: one constant and one degree for all labels and all bands make the pointwise bound
`exact_amplitude_bound` uniform. Proof idea: the corrected amplitude is the cut amplitude plus the
curl correction. The first is a uniform class of order `1/2` (`chart_cut_amplitude_uniform`), the
second of the order `1 - κ ≥ 1/2` (`chart_curl_uniform`), and a class of higher order lies in the
class of lower order. -/
theorem exact_amplitude_uniform :
    LabelSumBounds.UniformWaveClass fullStrip (fullEnvelope (B := B) (N0 := N0)) (1 / 2)
      (fun l : SignedLabel B N0 ↦
        (SelectedPrimary.piece region l.1 l.2).exactCoefficients.amplitude) :=
  chart_cut_amplitude_uniform.add (chart_curl_uniform.mono_exponent
    (show (1 / 2 : ℝ) ≤ 1 - ChartScales.kappa by norm_num [ChartScales.kappa]))

/-- **The corrected amplitude of a pulse.** For the selected construction with budget `B` and
threshold `N0` there are `A ≥ 0` and `d` such that for every signed label `l`, every band `n` and
every point `x` of the strip of the chart, the amplitude of the piece of `l` after the curl
correction has norm at most `A ε_n^(1/2) (max 1 S_n)^d`.

Why it matters: it is the upper bound for the size of a pulse that the folder uses; its constants
are those of the wave class and are not computed. Proof idea: the class bound of
`exact_amplitude_uniform` at order zero of differentiation, with the edge weight absorbed on the
strip (`PhysicalClassBounds.UniformClass.edge_absorbed`). -/
@[answers precision : construction]
theorem exact_amplitude_bound (B N0 : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ (l : SignedLabel B N0) (n : ℕ) (x : SelectedPrimary.FullPoint),
      x ∈ fullStrip.domain →
      ‖(SelectedPrimary.piece region l.1 l.2).exactCoefficients.amplitude n x‖ ≤
        A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d := by
  obtain ⟨cL, cR, L, ρ, hflat⟩ := fullStrip_flat_geometry
  have hw : ∀ (l : SignedLabel B N0) (n : ℕ) (x : SelectedPrimary.FullPoint),
      x ∈ fullStrip.domain →
      Real.sqrt (fullStrip.zeta x) * fullEnvelope l n x ≤ fullStrip.zeta x ^ (1 / 2 : ℝ) := by
    intro l n x _
    rw [← Real.sqrt_eq_rpow]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (fullEnvelope_le_one l n x)
  obtain ⟨A, hA, d, hb⟩ := PhysicalClassBounds.UniformClass.edge_absorbed hflat
    (by norm_num : (0 : ℝ) < 1 / 2) (exact_amplitude_uniform (B := B) (N0 := N0)) hw 0
  refine ⟨A, hA, d, fun l n x hx ↦ ?_⟩
  have h0 := hb l n x hx 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at h0
  exact h0

/-- The carrier `e^{iκΦ}` has modulus one. -/
private theorem norm_carrier {E : Type*} (κ : ℝ) (Φ : E → ℝ) (x : E) : ‖carrier κ Φ x‖ = 1 := by
  rw [carrier, Complex.norm_exp]
  simp [phaseFactor]

/-- Each component of the velocity of a primary piece is at most the norm of its corrected
amplitude. -/
private theorem abs_velocity_le_norm_amplitude {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PrimaryPiece X) (n : ℕ) (x : X) (i : Fin 3) :
    |p.velocity n x i| ≤ ‖p.exactCoefficients.amplitude n x‖ := by
  have h1 : |p.velocity n x i| ≤
      ‖p.exactCoefficients.amplitude n x i *
        carrier (p.coefficients.frequency n) (p.coefficients.phase n) x‖ :=
    Complex.abs_re_le_norm _
  rw [norm_mul, norm_carrier, mul_one] at h1
  exact h1.trans (norm_le_pi_norm (p.exactCoefficients.amplitude n x) i)

/-- **The velocity of a pulse.** There are `A ≥ 0` and `d` such that for every signed label `l`,
every band `n`, every point `x` of the strip of the chart and every component `i`, the velocity
of the piece of `l` in the chart of band `n` satisfies
`|velocity n x i| ≤ A ε_n^(1/2) (max 1 S_n)^d` (the proof reuses a pair given by
`exact_amplitude_bound`).

Why it matters: the velocity is the quantity that is compared with the base flow;
`WaveSize.abs_seed_oscillation_le` uses this bound. Proof idea: a velocity component is the real
part of an amplitude component times a carrier of modulus one, so `exact_amplitude_bound`
applies. -/
theorem abs_velocity_le (B N0 : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ d : ℕ, ∀ (l : SignedLabel B N0) (n : ℕ) (x : SelectedPrimary.FullPoint),
      x ∈ fullStrip.domain → ∀ i : Fin 3,
      |(SelectedPrimary.piece region l.1 l.2).velocity n x i| ≤
        A * ChartScales.epsilon SelectedPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ d := by
  obtain ⟨A, hA, d, hb⟩ := exact_amplitude_bound B N0
  exact ⟨A, hA, d, fun l n x hx i ↦
    (abs_velocity_le_norm_amplitude _ n x i).trans (hb l n x hx)⟩

end NavierStokes.Precision.PulseSize
