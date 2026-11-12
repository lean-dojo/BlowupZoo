/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Continuous.Acceleration.Gevrey
public import Euler.Analysis.Continuous.Gram.Sobolev
public import Euler.Analysis.Parameters.Sobolev.Acceleration

/-!
# The acceleration in fixed Sobolev word blocks

The factorial bounds for the acceleration hold in the fixed-order Sobolev word blocks of §3.1. The
Gram solve shifts the factorial index by one at the original radius. In the mean inverse of §3.3 the
velocity `v = z_t` solves `Q*Q v_t = Q*(f - 2 Q₁ v)` with `Q = F` and `Q₁ = F_t`, and the transverse
inverse of §3.4 has the same form.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1, 3.3 and 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7 and 8.
-/

public section

noncomputable section

namespace Euler.ContinuousAccelerationSobolev

open Set ContinuousLinearMap Euler.ContinuousTimeIntegral Euler.ContinuousPathCalculus
  Euler.ContinuousPathComposition Euler.ContinuousGramAcceleration
  Euler.ContinuousAccelerationForcing Euler.ContinuousAccelerationGevrey Euler.TimeLpGramSobolev
  Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff

variable {P U E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]

/-- Word-block factorial bound for the acceleration forcing `Q*(f - 2 Q₁ v)`. -/
private theorem forcing_block_bound (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (T : ℝ) (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (f : P → C(Icc (0 : ℝ) T, E)) (v : P → C(Icc (0 : ℝ) T, U))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (Rc R C₀ C₁ Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant Rc 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n x, block directions q f n x ≤ Cf * majorant R d n)
    (hbv : ∀ n x, block directions q v n x ≤ Cv * majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (forcing Q Q₁ f v) n x ≤
      accelerationBlockAmplitude ι q Rc C₀ C₁ Cf Cv * majorant R d n := by
  have hAdj := contDiff_adjoint Q hQ
  exact block_acceleration_forcing_of_tensor directions hd q
    (fun y ↦ multiplier (adjointMap (Q y))) (fun y ↦ multiplier (Q₁ y)) f v
    (contDiff_multiplier (fun y ↦ adjointMap (Q y)) hAdj)
    (contDiff_multiplier Q₁ hQ₁) hf hv Rc R C₀ C₁ Cf Cv hRc hRcR hC₀ hC₁ hCf hCv
    (multiplier_bound (fun y ↦ adjointMap (Q y)) hAdj Rc C₀ hRc hC₀ 0
      (Euler.ContinuousPathComposition.adjoint_bound Q hQ Rc C₀ hRc hC₀ 0 hbQ))
    (multiplier_bound Q₁ hQ₁ Rc C₁ hRc hC₁ 0 hbQ₁) d hbf hbv n x

/-- The acceleration path has one more grade in the same fixed
Sobolev order; there is no additional conversion of external words. -/
theorem acceleration_block_bound (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (T : ℝ) (Q Q₁ : P → C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (c : ℝ) (hc : 0 < c) (hLower : ∀ x t w, c * ‖w‖ ^ 2 ≤ ‖Q x t w‖ ^ 2)
    (v : P → C(Icc (0 : ℝ) T, U)) (f : P → C(Icc (0 : ℝ) T, E))
    (hQ : ContDiff ℝ ∞ Q) (hQ₁ : ContDiff ℝ ∞ Q₁)
    (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f)
    (Rc R C₀ C₁ Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hRcR : sobolevCoefficientRadius ι Rc ≤ R)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hR : 2 * gramBlockCost ι q c Rc C₀ (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf Cv) *
      (sobolevCoefficientRadius ι Rc + 1) ≤ R)
    (hbQ : ∀ n x, ‖iteratedFDeriv ℝ n Q x‖ ≤ C₀ * majorant Rc 0 n)
    (hbQ₁ : ∀ n x, ‖iteratedFDeriv ℝ n Q₁ x‖ ≤ C₁ * majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n x, block directions q f n x ≤ Cf * majorant R d n)
    (hbv : ∀ n x, block directions q v n x ≤ Cv * majorant R d n)
    (n : ℕ) (x : P) :
    block directions q
      (fun y ↦ accelerationPath T (Q y) (Q₁ y) c hc (hLower y) (v y) (f y)) n x ≤
      majorant R (d + 1) n := by
  have hs := Euler.ContinuousGramSobolev.solution_block_gevrey directions hd q T Q c hc hLower
    hQ Rc C₀ hRc hC₀ hbQ (forcing Q Q₁ f v) (forcing_contDiff Q Q₁ f v hQ hQ₁ hf hv)
    (accelerationBlockAmplitude ι q Rc C₀ C₁ Cf Cv) R
    (accelerationBlockAmplitude_nonneg q Rc C₀ C₁ Cf Cv hRc hC₀ hC₁ hCf hCv) hR d
    (forcing_block_bound directions hd q T Q Q₁ f v hQ hQ₁ hf hv
      Rc R C₀ C₁ Cf Cv hRc hRcR hC₀ hC₁ hCf hCv hbQ hbQ₁ d hbf hbv) n x
  exact (congrArg (fun g : P → C(Icc (0 : ℝ) T, U) ↦ block directions q g n x)
    (acceleration_eq_solve T Q Q₁ c hc hLower v f)).trans_le hs

end Euler.ContinuousAccelerationSobolev
