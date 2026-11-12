/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.Scales.Frequency

/-!
# Rapid decay of the correction target

The correction target is `Δ_k = exp(-k^{ϑ/2})` (§3.6). It decays faster than every inverse power
of `k`. Every fixed power of the frequency lost to physical differentiation or to restriction on
the graph is therefore absorbed for large `k`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketSourceFrequency

open Real Filter Euler.PacketCorrectionScalar
open scoped Topology

/-- The square root of the expansion `k^ϑ` is `k^{ϑ/2}`. -/
private theorem sqrt_expansion_eq (k : ℝ) (hk : 0 ≤ k) :
    Real.sqrt (expansion k) = k^(theta/2) := by
  rw [expansion, Real.sqrt_eq_rpow, ← Real.rpow_mul hk]
  congr 1
  ring

/-- The target times any power of `k` tends to zero. No rate is assumed separately. -/
private theorem delta_mul_rpow_tendsto_zero (p : ℝ) :
    Tendsto (fun k : ℝ ↦ k^p*delta (expansion k)) atTop (𝓝 0) := by
  have h := (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (p/(theta/2)) 1 (by norm_num)).comp
      (_root_.tendsto_rpow_atTop (by norm_num [theta] : 0 < theta/2))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  dsimp [Function.comp_def, delta]
  rw [sqrt_expansion_eq k hk.le, ← Real.rpow_mul hk.le]
  have hp : theta/2*(p/(theta/2))=p := by field_simp [theta]
  rw [hp]
  simp

/-- Any fixed source multiplier is eventually smaller than an arbitrary
fixed inverse power of the frequency. -/
theorem correction_eventually_lt_inverse_power (C p : ℝ) :
    ∀ᶠ k : ℝ in atTop, C*delta (expansion k) < k^(-p) := by
  have h := (delta_mul_rpow_tendsto_zero p).const_mul C
  have hsmall : ∀ᶠ k : ℝ in atTop, C*(k^p*delta (expansion k)) < 1 :=
    h.eventually (Iio_mem_nhds (by simp : C*0 < (1 : ℝ)))
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℝ)] with k he hk
  rw [Real.rpow_neg hk.le]
  rw [← one_div]
  apply (lt_div_iff₀ (Real.rpow_pos_of_pos hk p)).mpr
  simpa only [mul_assoc, mul_left_comm, mul_comm] using he

end Euler.PacketSourceFrequency
