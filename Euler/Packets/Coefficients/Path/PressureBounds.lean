/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Coefficients.Path.WeightedBounds
public import Euler.Packets.Coefficients.JetPressureBounds

/-!
# Pressure constants of a coefficient path

When the orbit derivatives of a coefficient path satisfy `‖Dⁿ(orbit)‖ ≤ C·majorant Rc 0 n`, every
node of the coefficient jet up to depth `q ≤ b` is bounded by the order-`b` Sobolev amplitude. The
H6 pressure constant of any restriction of the jet to height `q` is then at most
`pressureCost c amp(b, Rc, C) q`, uniformly in the jet height `s` and in `t`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.CoefficientPath

open Set Finset ContinuousLinearMap Euler.MeanCoefficients Euler.SpatialSobolevInverse
  Euler.JetProductBounds Euler.ParameterWordGevrey Euler.Gevrey Euler.CoefficientJetPressureBounds
  Euler.CylinderSobolev
open scoped ContDiff BoundedContinuousFunction

variable (P : ℝ) [Fact (0 < P)]

omit [Fact (0 < P)] in
/-- The level bound at depth `r ≤ q` is at most the H6 coefficient block of order `q` at depth
`0`. -/
private theorem boundLevel_le_block_zero {s : ℕ} {A : SmoothCoefficient P}
    (J : CoefficientJet P standardDirection s A) (q r : ℕ) (hr : r ≤ q) :
    boundLevel P J r ≤ Euler.H6Pressure.coefficientBlock P J q 0 := by
  let S := ∑ k ∈ range (q+1),boundLevel P J k
  have hsum : boundLevel P J r ≤ S := by
    exact single_le_sum (f := fun k ↦ boundLevel P J k)
      (fun k _ ↦ boundLevel_nonneg (n := k) J)
      (show r ∈ range (q+1) from mem_range.mpr (by omega))
  have hnon : 0 ≤ S := sum_nonneg (fun k _ ↦ boundLevel_nonneg J)
  simpa only [Euler.H6Pressure.coefficientBlock, Nat.zero_add, S] using
    hsum.trans (le_mul_of_one_le_left hnon (one_le_pow₀ (by norm_num)))

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (A : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (hA : ContDiff ℝ ∞ (translateCoefficientPath A))
  (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
  (hb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) x‖ ≤ C * majorant Rc 0 n)

include hRc hC hb

/-- Each level `r ≤ q` of the coefficient jet is at most `amp(q, Rc, C)`. -/
theorem coefficientJet_base_bound (s q r : ℕ) (hr : r ≤ q) (t : K) :
    boundLevel P (coefficientJet P A hA s t) r ≤ sobolevCoefficientAmplitude (Fin 4) q Rc C := by
  have hh := (boundLevel_le_block_zero P (coefficientJet P A hA s t) q r hr).trans
    (coefficientJet_block_bound P A hA s q Rc C hRc hC hb 0 t)
  simpa only [majorant, Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one,
        one_pow, mul_one] using hh

/-- The pressure constant of the height-`q` restriction of the coefficient jet is at most
`pressureCost c amp(b, Rc, C) q` for any `b ≥ q`. -/
theorem coefficientJet_restrictedPressure_bound (s q b : ℕ) (hq : q ≤ s) (hqb : q ≤ b)
    (c : ℝ) (hc : 0 < c) (t : K) :
    (Euler.H6Pressure.CoefficientJet.restrict (coefficientJet P A hA s t) q hq).pressureConstant c ≤
      pressureCost c (sobolevCoefficientAmplitude (Fin 4) b Rc C) q := by
  apply TreeBound.pressureConstant_le _ c hc (sobolevCoefficientAmplitude_nonneg b Rc C hRc hC)
  apply treeBound_of_levels
  intro r hr
  rw [Euler.H6Pressure.coefficient_restrict_level P (coefficientJet P A hA s t) hq hr]
  exact coefficientJet_base_bound P A hA Rc C hRc hC hb s b r (hr.trans hqb) t

end Euler.CoefficientPath
