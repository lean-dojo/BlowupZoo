/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Label.Bounds
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Multiplier inputs from the particle-map bounds

The particle-map estimate (3.15) supplies the coefficient bounds of hypothesis (i) of §3.2. The
displacement, velocity and acceleration are the given `L²` fields. The identity part of the
deformation is never placed in `L²`. The coefficient radius is `max 1024 (4K)`, and the frame
amplitude is `1 + c_S K²`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketParentLabelBounds

open MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerMeanSolenoidal
  Euler.MeanSmoothRepresentative Euler.MeanClassicalWordBounds Euler.ParameterWordGevrey
  Euler.Gevrey Euler.OperatorGevreyCalculus
open scoped ContDiff

/-- The coefficient radius `max 1024 (4K)`. -/
@[expose] def coefficientRadius (K : ℝ) : ℝ := max 1024 (4*K)
/-- The gradient amplitude `c_S K²`. -/
@[expose] def gradientAmplitude (K : ℝ) : ℝ := embeddingCost*K^2
/-- The frame amplitude `1 + c_S K²`. -/
@[expose] def frameAmplitude (K : ℝ) : ℝ := 1+gradientAmplitude K

/-- The coefficient radius is at least `1024`. -/
theorem coefficientRadius_lower (K : ℝ) : 1024 ≤ coefficientRadius K := le_max_left _ _
/-- The coefficient radius is nonnegative. -/
theorem coefficientRadius_nonneg (K : ℝ) : 0 ≤ coefficientRadius K :=
  (by norm_num : (0 : ℝ) ≤ 1024).trans (coefficientRadius_lower K)
/-- The gradient amplitude is nonnegative. -/
theorem gradientAmplitude_nonneg (K : ℝ) : 0 ≤ gradientAmplitude K :=
  mul_nonneg embeddingCost_nonneg (sq_nonneg K)
/-- The frame amplitude is nonnegative. -/
theorem frameAmplitude_nonneg (K : ℝ) : 0 ≤ frameAmplitude K :=
  add_nonneg zero_le_one (gradientAmplitude_nonneg K)

/-- A label scaling by `0 ≤ ℓ ≤ 1` is a contraction. -/
theorem labelScaling_norm_le (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ‖ℓ • ContinuousLinearMap.id ℝ ℝ^3‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg hℓ]
  exact (mul_le_mul_of_nonneg_left norm_id_le hℓ).trans (by simpa only [mul_one] using hℓ1)

/-- The factorial bound on classical blocks gives the block bound at order six. -/
theorem source_block_bound (u : L2) (hu : SmoothOrbit u) (K : ℝ)
    (hb : ∀ n, classicalBlockSize basisVector 6 u hu n ≤ K ^ (n + 1) * (n.factorial : ℝ) ^ 2)
    (n : ℕ) : block basisVector 6 (fun a : ℝ^3 ↦ translation a u) n 0 ≤ K*majorant K 0 n := by
  have h := hb n
  rw [classicalBlockSize_eq] at h
  convert h using 1
  simp only [majorant, Nat.add_zero, pow_succ]
  ring

/-- A velocity or acceleration bounded in the physical-label `H⁶` word norm has its spatial Jacobian
bounded at one polynomial coefficient radius. -/
theorem source_gradient_bound (u : L2) (hu : SmoothOrbit u)
    (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f) (hrep : (u : ℝ^3 → ℝ^3) =ᵐ[volume] f)
    (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ n, classicalBlockSize basisVector 6 u hu n ≤ K ^ (n + 1) * (n.factorial : ℝ) ^ 2)
    (L : ℝ^3 →L[ℝ] ℝ^3) (hL : ‖L‖ ≤ 1) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ f (L y)) x‖ ≤
      gradientAmplitude K*majorant (coefficientRadius K) 0 n := by
  have h := gradient_scaled_gevrey u hu f hf hrep 6 (by omega) K K hK hK
    (source_block_bound u hu K hb) L hL n x
  have hr := majorant_radius_mono (4*K) (coefficientRadius K) (by positivity) (le_max_right _ _) 0 n
  have he : embeddingCost*K*K = gradientAmplitude K := by unfold gradientAmplitude; ring
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left hr (gradientAmplitude_nonneg K))

/-- The parent displacement bound gives the full deformation, including
its constant identity, without making the identity an L² datum. -/
theorem source_deformation_bound (u : L2) (hu : SmoothOrbit u)
    (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f) (hrep : (u : ℝ^3 → ℝ^3) =ᵐ[volume] f)
    (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ n, classicalBlockSize basisVector 6 u hu n ≤ K ^ (n + 1) * (n.factorial : ℝ) ^ 2)
    (L : ℝ^3 →L[ℝ] ℝ^3) (hL : ‖L‖ ≤ 1) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (fun y ↦ ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ f (L y)) x‖ ≤
      frameAmplitude K*majorant (coefficientRadius K) 0 n := by
  have h := deformation_scaled_gevrey u hu f hf hrep 6 (by omega) K K hK hK
    (source_block_bound u hu K hb) L hL n x
  have hr := majorant_radius_mono (4*K) (coefficientRadius K) (by positivity) (le_max_right _ _) 0 n
  have he : 1+embeddingCost*K*K = frameAmplitude K :=
      by unfold frameAmplitude gradientAmplitude; ring
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left hr (frameAmplitude_nonneg K))

end Euler.PacketParentLabelBounds
