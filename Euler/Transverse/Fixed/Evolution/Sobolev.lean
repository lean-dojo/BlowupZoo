/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Fixed.Sobolev
public import Euler.Analysis.Time.Lp.Acceleration.Sobolev
import Euler.Analysis.Time.H1.SobolevReconstruction
import Euler.Analysis.Continuous.Acceleration.Sobolev
import Euler.Mean.Sobolev.PathLpBlocks
import Euler.Packets.Grades.MajorantShift
import CAS.CEGA

/-!
# Same-radius history acceleration and time trace

The shift bounds of Lemma 3.2 for the transverse inverse of §3.4 pass through the Gram
acceleration and the bounded `H¹` reconstruction. For continuous forcing, the continuous
Gram formula also gives a bound on the acceleration uniform in time. The derivative
majorant radius is the same for input and output.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4: Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.FixedEvolutionSobolev

open Set ContinuousLinearMap InnerProductSpace Euler.TimeLp Euler.VolterraConvolution
  Euler.TransverseFixedSobolev Euler.TransverseFixedEvolution Euler.TimeLpAccelerationSobolev
  Euler.TimeLpGramSobolev Euler.TimeH1Reconstruction Euler.TimeH1SobolevReconstruction
  Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff

/-- The time trace constant `T⁻¹ √T + 2 √T` bounding the continuous velocity by its `H¹` norm. -/
@[expose] def traceCost (T : ℝ) : ℝ := T⁻¹ * Real.sqrt T + 2 * Real.sqrt T

/-- The trace constant is nonnegative. -/
theorem traceCost_nonneg (T : ℝ) (hT : 0 ≤ T) : 0 ≤ traceCost T := by cas

/-- A radius at least `2 M (R_c + 1)`, with `M` the block cost, is at least `1` and at least
the coefficient radius `R_c`. -/
theorem weak_radius_bounds (ι : Type*) [Fintype ι] (q : ℕ) (T Rc C₀ C₁ c Cf R : ℝ)
    (hT : 0 ≤ T) (hRc : 0 ≤ Rc) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCf : 0 ≤ Cf)
    (hR : 2 * blockCost ι q T Rc C₀ C₁ c Cf * (sobolevCoefficientRadius ι Rc + 1) ≤ R) :
    1 ≤ R ∧ sobolevCoefficientRadius ι Rc ≤ R := by
  have hM := blockCost_one_le ι q T Rc C₀ C₁ c Cf hT hRc hC₀ hC₁ hCf
  have hRc0 := sobolevCoefficientRadius_nonneg (ι := ι) Rc hRc
  constructor <;> nlinarith

variable {X U E ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]
  (directions : ι → X) (hdir : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
  (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : X → C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : X → C(Icc (0 : ℝ) T, E →L[ℝ] E))
  (c : ℝ) (hc : 0 < c) (hLower : ∀ x t v, c * ‖v‖ ^ 2 ≤ ‖Q x t v‖ ^ 2)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q x)) (Q₁ x t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hPotential : ∀ x t v, ⟪H x t v, v⟫_ℝ ≤ K * ‖v‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)
  (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
  (Q₂ : X → C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (hd₁ : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (Q₁ x)) (Q₂ x t) (Icc (0 : ℝ) T) t)
  (hframe : ∀ x t, Q₂ x t = -((H x t).comp (Q x t)))
  (Rc C₀ C₁ Cf R : ℝ) (hRc : 0 ≤ Rc)
  (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCf : 0 ≤ Cf)
  (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant Rc 0 n)
  (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant Rc 0 n)
  (hRweak : 2 * blockCost ι q T Rc C₀ C₁ c Cf * (sobolevCoefficientRadius ι Rc + 1) ≤ R)
  (hRstrong : 2 * gramBlockCost ι q c Rc C₀ (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf 1) *
    (sobolevCoefficientRadius ι Rc + 1) ≤ R)

include hdir hQ hQ₁ hd₁ hframe hRc hC₀ hC₁ hCf hbQ hbQ₁ hRweak hRstrong

/-- L² acceleration has the second shift, in the same fixed Hq block. -/
private theorem accelerationLp_block_gevrey (f : X → TimeLp T E) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hfb : ∀ n x, block directions q f n x ≤ Cf * majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y ↦ accelerationLp T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (f y)) n x ≤ majorant R (d + 2) n := by
  let v := fun y ↦ velocityLp T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (f y)
  have hv : ContDiff ℝ ∞ v := velocityLp_contDiff T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe f hf
  obtain ⟨hR1, hRcR⟩ := weak_radius_bounds ι q T Rc C₀ C₁ c Cf R hT hRc hC₀ hC₁ hCf hRweak
  have hbv (k y) : block directions q v k y ≤ 1 * majorant R (d + 1) k := by
    simpa only [one_mul] using velocityLp_block_gevrey directions hdir q T hT Q Q₁ H
      c hc hLower hd K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe Rc C₀ C₁ Cf R hRc hC₀ hC₁ hCf
      hbQ hbQ₁ hRweak f hf d hfb k y
  have hbf (k y) : block directions q f k y ≤ Cf * majorant R (d + 1) k :=
    (hfb k y).trans
        (mul_le_mul_of_nonneg_left (majorant_mono_shift R hR1 d (d + 1) k (by omega)) hCf)
  exact solution_block_bound directions hdir q T hT Q Q₁ c hc hLower f v hQ hQ₁ hf hv
    Rc R C₀ C₁ Cf 1 hRc hRcR hC₀ hC₁ hCf zero_le_one hRstrong hbQ hbQ₁ (d + 1) hbf hbv n x

/-- The H¹ representative has a uniform-time block estimate with
the explicit time-trace cost, and no new external-radius factor. -/
theorem velocityPath_block_gevrey (hTpos : 0 < T)
    (f : X → TimeLp T E) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hfb : ∀ n x, block directions q f n x ≤ Cf * majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y ↦ velocityPath T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (f y)) n x ≤ traceCost T * majorant R (d + 2) n := by
  let v := fun y ↦ velocityLp T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (f y)
  let a := fun y ↦ accelerationLp T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (f y)
  have hv : ContDiff ℝ ∞ v := velocityLp_contDiff T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe f hf
  have ha : ContDiff ℝ ∞ a := accelerationLp_contDiff T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe f hf
  have hR1 := (weak_radius_bounds ι q T Rc C₀ C₁ c Cf R hT hRc hC₀ hC₁ hCf hRweak).1
  have hbv (k y) : block directions q v k y ≤ 1 * majorant R (d + 2) k := by
    have hb := velocityLp_block_gevrey directions hdir q T hT Q Q₁ H
      c hc hLower hd K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe Rc C₀ C₁ Cf R hRc hC₀ hC₁ hCf
      hbQ hbQ₁ hRweak f hf d hfb k y
    simpa only [one_mul] using hb.trans (majorant_mono_shift R hR1 (d + 1) (d + 2) k (by omega))
  have hba (k y) : block directions q a k y ≤ 1 * majorant R (d + 2) k := by
    simpa only [one_mul] using accelerationLp_block_gevrey directions hdir q T hT Q Q₁ H
      c hc hLower hd K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe Rc C₀ C₁ Cf R hRc hC₀ hC₁ hCf
      hbQ hbQ₁ hRweak hRstrong f hf d hfb k y
  have h := reconstruction_block_gevrey directions q T hTpos v a hv ha R 1 1 (d + 2) hbv hba n x
  change block directions q (fun y ↦ reconstruction T hTpos.le (v y, a y)) n x ≤
    traceCost T * majorant R (d + 2) n
  simpa only [mul_one, traceCost] using h

/-- A bounded continuous-time forcing family enters the time-L² space
with no amplitude loss on a source interval of length at most one. -/
theorem continuousVelocity_block_gevrey (hTpos : 0 < T) (hT1 : T ≤ 1)
    (f : X → C(Icc (0 : ℝ) T, E)) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hfb : ∀ n x, block directions q f n x ≤ Cf * majorant R d n) (n : ℕ) (x : X) :
    block directions q (fun y ↦ velocityPath T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (pathLp T hT (f y))) n x ≤ traceCost T * majorant R (d + 2) n := by
  have hsqrt : Real.sqrt T ≤ 1 := by simpa using Real.sqrt_le_sqrt hT1
  have hn : ‖pathLpOperator (E := E) T hT‖ ≤ 1 :=
    (Euler.MeanTimeContinuousTranslation.pathLpOperator_norm_sqrt T hT).trans hsqrt
  let flp := fun y ↦ pathLp T hT (f y)
  have hflp : ContDiff ℝ ∞ flp := (pathLpOperator (E := E) T hT).contDiff.comp hf
  have hb (k y) : block directions q flp k y ≤ Cf * majorant R d k :=
    (block_comp_clm_le_of_norm_le_one directions q (pathLpOperator (E := E) T hT) hn f hf
      k y).trans (hfb k y)
  exact velocityPath_block_gevrey directions hdir q T hT Q Q₁ H c hc hLower hd K hK
      hPotential hsmall
    hQ hQ₁ Q₂ hd₁ hframe Rc C₀ C₁ Cf R hRc hC₀ hC₁ hCf hbQ hbQ₁ hRweak hRstrong hTpos flp hflp
        d hb n x

/-- The continuous Gram acceleration has the third shift; its norm
includes the endpoint needed for gluing the first-order evolution. -/
theorem classicalAcceleration_block_gevrey (hTpos : 0 < T) (hT1 : T ≤ 1)
    (hRuniform : 2 *
      gramBlockCost ι q c Rc C₀ (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf (traceCost T)) *
      (sobolevCoefficientRadius ι Rc + 1) ≤ R)
    (f : X → C(Icc (0 : ℝ) T, E)) (hf : ContDiff ℝ ∞ f) (d : ℕ)
    (hfb : ∀ n x, block directions q f n x ≤ Cf * majorant R d n) (n : ℕ) (x : X) :
    block directions q
      (fun y ↦ classicalAcceleration T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
      K hK (hPotential y) hsmall (f y)) n x ≤ majorant R (d + 3) n := by
  let v := fun y ↦ velocityPath T hT (Q y) (Q₁ y) (H y) c hc (hLower y) (hd y)
    K hK (hPotential y) hsmall (pathLp T hT (f y))
  have hv : ContDiff ℝ ∞ v := continuousVelocity_contDiff T hT Q Q₁ H c hc hLower hd
    K hK hPotential hsmall hQ hQ₁ Q₂ hd₁ hframe f hf
  obtain ⟨hR1, hRcR⟩ := weak_radius_bounds ι q T Rc C₀ C₁ c Cf R hT hRc hC₀ hC₁ hCf hRweak
  have hbv (k y) : block directions q v k y ≤ traceCost T * majorant R (d + 2) k :=
    continuousVelocity_block_gevrey directions hdir q T hT Q Q₁ H c hc hLower hd K hK
        hPotential hsmall
      hQ hQ₁ Q₂ hd₁ hframe Rc C₀ C₁ Cf R hRc hC₀ hC₁ hCf hbQ hbQ₁ hRweak hRstrong hTpos hT1 f hf d
          hfb k y
  have hbf (k y) : block directions q f k y ≤ Cf * majorant R (d + 2) k :=
    (hfb k y).trans
        (mul_le_mul_of_nonneg_left (majorant_mono_shift R hR1 d (d + 2) k (by omega)) hCf)
  exact Euler.ContinuousAccelerationSobolev.acceleration_block_bound directions hdir q T Q Q₁ c hc
      hLower v f
    hQ hQ₁ hv hf Rc R C₀ C₁ Cf (traceCost T) hRc hRcR hC₀ hC₁ hCf (traceCost_nonneg T hT)
    hRuniform hbQ hbQ₁ (d + 2) hbf hbv n x

end Euler.FixedEvolutionSobolev
