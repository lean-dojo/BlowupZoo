/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Fields.Tower.Physical.L2
import Euler.Packets.Finite.Bounds.FrequencyBounds

public import Euler.Packets.Initial.Bounds.Basic
public import Euler.Packets.Field.Bounds.PhysicalSobolev

/-!
# Physical bounds for the initial increments

The initial increments are restricted to the graph `θ = k m·x` and rescaled by `ℓ`. The
restriction costs `k^s` for the oscillatory part (§3.9), and physical rescaling costs `ℓ^{-s}`. The
mean part does not depend on the angle, so it keeps the factor `k⁻²` with no graph loss
(`mean_physical_bound`). This explains why the term `mx_{j−1}/j²` of (6.1) is absent from (6.2).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.9.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 12 and 13.2.
-/

public section

noncomputable section


namespace Euler.PacketInitial

open Set Euler.PacketProfileRecursion Euler.PacketCylinderField Euler.PacketTimeProfile
  Euler.PacketCoarseMajorant Euler.PacketFiniteFrequency Euler.PacketTailBound
  Euler.PhysicalL2Scaling Euler.CylinderPhysicalTensor Euler.CylinderCoordinates

/-- The cost constant of the oscillatory increment from its first two grades. -/
@[expose] def highCost (R H : ℝ) : ℝ := fixedVelocityGradeCost R H 1+fixedVelocityGradeCost R H 2+1
/-- The cost constant of the mean increment from its second grade. -/
@[expose] def meanCost (R H : ℝ) : ℝ := fixedVelocityGradeCost R H 2+2

/-- The oscillatory cost is nonnegative. -/
theorem highCost_nonneg (R H : ℝ) (hR : 0 ≤ R) : 0 ≤ highCost R H := by
  have h1 := fixedVelocityGradeCost_nonneg R H hR 1
  have h2 := fixedVelocityGradeCost_nonneg R H hR 2
  unfold highCost
  positivity

/-- The mean cost is nonnegative. -/
theorem meanCost_nonneg (R H : ℝ) (hR : 0 ≤ R) : 0 ≤ meanCost R H := by
  have h2 := fixedVelocityGradeCost_nonneg R H hR 2
  unfold meanCost
  positivity

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {N : ℕ}
  {a : ℕ → Profile} {support : Set ℝ^3}
  (G : ∀ i, i ≤ N → ProfileRegularity P T hT support (a i))
  (S : Scales (Icc (0 : ℝ) T)) (R : ℝ)
  (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
  (hR : 1 ≤ R) (ha : a 0 = 0) (t : Icc (0 : ℝ) T)
  (hN : 1 ≤ N) (C k : ℝ) (hC : 1 ≤ C) (hk : 4 ≤ k)
  (hbase : tailBase R S.H0 C N ≤ k ^ (1 / 100 : ℝ))

include hG hR ha hN hC hk hbase

/-- Word bound for the oscillatory increment at `κ = k⁻¹`, with amplitude `growth · highCost`. -/
private theorem high_frequency_bound :
    (highField G t k⁻¹).WordBound 6 (4*R) (S.growth t*highCost R S.H0) 0 := by
  have hk0 : 0 < k := by linarith
  have hB0 := tailBase_nonneg R S.H0 C (zero_le_one.trans hC) N
  have hsmall : k⁻¹*tailBase R S.H0 C N ≤ 1/2 := by
    simpa only [div_eq_mul_inv, mul_comm] using grade_ratio_le_half k (tailBase R S.H0 C N) hk hbase
  have h := high_bound G S R hG hR ha t hN C k⁻¹ hC (inv_nonneg.mpr hk0.le) hsmall
  have h4 := fourth_power_le_frequency k _ (by linarith) hB0 hbase
  have hc1 := fixedVelocityGradeCost_nonneg R S.H0 (zero_le_one.trans hR) 1
  have hc2 := fixedVelocityGradeCost_nonneg R S.H0 (zero_le_one.trans hR) 2
  have hn := normalized_low_high_le k (tailBase R S.H0 C N)
    (fixedVelocityGradeCost R S.H0 1) (fixedVelocityGradeCost R S.H0 2) (by linarith) hc2 h4
  apply h.mono_amplitude (by linarith)
  apply mul_le_mul_of_nonneg_left _ (S.growth_pos t).le
  apply le_trans _ hn
  apply le_mul_of_one_le_left
  · positivity
  · linarith

/-- Word bound for the mean increment at `κ = k⁻¹`, with amplitude `meanCost/k²`. -/
private theorem mean_frequency_bound (ha1 : (a 1).mean = 0) :
    (meanField G t k⁻¹).WordBound 6 (4*R) (meanCost R S.H0/k^2) 0 := by
  have hk0 : 0 < k := by linarith
  have hB0 := tailBase_nonneg R S.H0 C (zero_le_one.trans hC) N
  have hsmall : k⁻¹*tailBase R S.H0 C N ≤ 1/2 := by
    simpa only [div_eq_mul_inv, mul_comm] using grade_ratio_le_half k (tailBase R S.H0 C N) hk hbase
  have h := mean_bound G S R hG hR ha t hN ha1 C k⁻¹ hC (inv_nonneg.mpr hk0.le) hsmall
  have h4 := fourth_power_le_frequency k _ (by linarith) hB0 hbase
  exact h.mono_amplitude (by linarith)
    (remainder_low_high_le k _ (fixedVelocityGradeCost R S.H0 2) hk0 h4)

/-- `H^s` bound on the physical oscillatory increment: `ℓ^{-s}k^s · growth · highCost` times the
physical derivative cost. -/
theorem high_physical_bound (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (m : ℝ^3) (s : ℕ) :
    derivativeSum s (scale ell (fun x : ℝ^3 ↦ high N k⁻¹ t a (t, (x, k*inner ℝ m x)))) ≤
      (ell⁻¹)^s*k^s*S.growth t*(highCost R S.H0*
        physicalDerivativeCost P (4*R) (‖coordinateEquiv.symm.toContinuousLinearMap‖*(1+‖m‖)) s) :=
            by
  have h := high_frequency_bound G S R hG hR ha t hN C k hC hk hbase
  have hs := h.scaled_graph_derivativeSum_le (by linarith)
    (mul_nonneg (S.growth_pos t).le (highCost_nonneg R S.H0 (zero_le_one.trans hR)))
    t ell hell hell1 k m (‖coordinateEquiv.symm.toContinuousLinearMap‖*(1+‖m‖)) k
    (by positivity) (by linarith) (frequencyFactor_le_linear k (by linarith) m) s
  exact hs.trans_eq (by ring)

/-- `H^s` bound on the physical mean increment: `ℓ^{-s}k^{-2} · meanCost` times the physical
derivative cost. -/
theorem mean_physical_bound (ha1 : (a 1).mean = 0) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (m : ℝ^3) (s : ℕ) :
    derivativeSum s (scale ell (fun x : ℝ^3 ↦ mean N k⁻¹ t a (t, (x, k*inner ℝ m x)))) ≤
      (ell⁻¹)^s/k^2*(meanCost R S.H0*
        physicalDerivativeCost P (4*R) ‖coordinateEquiv.symm.toContinuousLinearMap‖ s) := by
  have h := mean_frequency_bound G S R hG hR ha t hN C k hC hk hbase ha1
  have hs := h.scaled_graph_derivativeSum_le (by linarith)
    (div_nonneg (meanCost_nonneg R S.H0 (zero_le_one.trans hR)) (sq_nonneg k))
    t ell hell hell1 0 m ‖coordinateEquiv.symm.toContinuousLinearMap‖ 1
    (norm_nonneg _) le_rfl (by simp [frequencyFactor]) s
  have he : (fun x : ℝ^3 ↦ mean N k⁻¹ t a (t, (x, k*inner ℝ m x))) =
      (fun x : ℝ^3 ↦ mean N k⁻¹ t a (t, (x, 0*inner ℝ m x))) := by
    funext x
    rw [mean_angle G t k⁻¹ t x (k*inner ℝ m x), zero_mul]
  rw [he]
  exact hs.trans_eq (by rw [one_pow]; ring)

end Euler.PacketInitial
