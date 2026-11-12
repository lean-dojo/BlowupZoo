/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Coefficients.Path.Bounds
import PDE.Analysis.Scalar.ElementaryBounds

/-!
# Weighted coefficient bounds independent of the cutoff

Under the analytic-type orbit bound `‖Dⁿ(orbit)‖ ≤ C·majorant Rc 0 n`, the weighted coefficient sums
used by the Gevrey operator calculus are bounded independently of the cutoff `N` and of the jet
height. Two forms are given. Enlarging the radius to `normalizedCoefficientRadius q Rc C` absorbs
the amplitude into the radius for positive orders, so the blocks satisfy `≤ Rⁿ (n!)²` with no
prefactor. For a weight `ρ` with `ρ·4Rc ≤ 1/2`, the geometric series gives the weighted sum bound
`2·amp(q, Rc, C)`.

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

open Set Finset ContinuousLinearMap Euler.MeanCoefficients Euler.ParameterWordGevrey Euler.Gevrey
  Euler.PacketWeights Euler.SobolevGevreyOperators Euler.OperatorGevreyCalculus
open scoped ContDiff BoundedContinuousFunction

/-- The radius `max 1 amp(q, Rc, C) · 4Rc`, which absorbs the coefficient amplitude at positive
orders. -/
@[expose] def normalizedCoefficientRadius (q : ℕ) (Rc C : ℝ) : ℝ :=
  max 1 (sobolevCoefficientAmplitude (Fin 4) q Rc C) * sobolevCoefficientRadius (Fin 4) Rc

/-- The normalized radius is nonnegative. -/
private theorem normalizedCoefficientRadius_nonneg (q : ℕ) (Rc C : ℝ) (hRc : 0 ≤ Rc) :
    0 ≤ normalizedCoefficientRadius q Rc C :=
  mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (sobolevCoefficientRadius_nonneg Rc hRc)

/-- For `n ≥ 1`, `amp · majorant(4Rc, 0, n) ≤ majorant(normalized radius, 0, n)`. -/
private theorem amplitude_majorant_le_normalized (q : ℕ) (Rc C : ℝ) (hRc : 0 ≤ Rc)
    (n : ℕ) (hn : 1 ≤ n) :
    sobolevCoefficientAmplitude (Fin 4) q Rc C *
      majorant (sobolevCoefficientRadius (Fin 4) Rc) 0 n ≤
      majorant (normalizedCoefficientRadius q Rc C) 0 n := by
  have hp : sobolevCoefficientAmplitude (Fin 4) q Rc C ≤
      (max 1 (sobolevCoefficientAmplitude (Fin 4) q Rc C))^n :=
    (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))
  calc
    _ ≤ (max 1 (sobolevCoefficientAmplitude (Fin 4) q Rc C))^n *
        majorant (sobolevCoefficientRadius (Fin 4) Rc) 0 n :=
      mul_le_mul_of_nonneg_right hp (majorant_nonneg _ (sobolevCoefficientRadius_nonneg Rc hRc) 0 n)
    _ = _ := by simp only [majorant,normalizedCoefficientRadius,Nat.add_zero,mul_pow]; ring

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (P : ℝ) [Fact (0 < P)]
  (A : C(K, ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3))
  (hA : ContDiff ℝ ∞ (translateCoefficientPath A))

/-- For `n ≥ 1` and any `R` at least the normalized radius, the H6 coefficient block at depth `n`
is at most `Rⁿ (n!)²`. -/
theorem coefficientJet_block_normalized (s q : ℕ) (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) x‖ ≤ C * majorant Rc 0 n)
    (R : ℝ) (hR : normalizedCoefficientRadius q Rc C ≤ R)
    (n : ℕ) (hn : 1 ≤ n) (t : K) :
    Euler.H6Pressure.coefficientBlock P (coefficientJet P A hA s t) q n ≤
      R^n*(n.factorial : ℝ)^2 := by
  have h := (coefficientJet_block_bound P A hA s q Rc C hRc hC hb n t).trans
    (amplitude_majorant_le_normalized q Rc C hRc n hn)
  exact h.trans (majorant_radius_mono _ R (normalizedCoefficientRadius_nonneg q Rc C hRc) hR 0 n)

/-- If `ρ·4Rc ≤ 1/2`, the weighted coefficient sum of the jet is at most `2·amp(q, Rc, C)` for
every cutoff `N`. -/
theorem coefficientJet_weighted_bound (s q N : ℕ) (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) x‖ ≤ C * majorant Rc 0 n)
    (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ * sobolevCoefficientRadius (Fin 4) Rc ≤ 1 / 2) (t : K) :
    weightedCoefficient P (coefficientJet P A hA s t) q N ρ ≤
      2*sobolevCoefficientAmplitude (Fin 4) q Rc C := by
  have hB := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q Rc C hRc hC
  calc
    _ ≤ ∑ n ∈ range (N+1), weight ρ n *
        (sobolevCoefficientAmplitude (Fin 4) q Rc C *
              majorant (sobolevCoefficientRadius (Fin 4) Rc) 0 n) := by
      apply sum_le_sum
      intro n _
      exact mul_le_mul_of_nonneg_left (coefficientJet_block_bound P A hA s q Rc C hRc hC hb n t)
        (weight_pos hρ n).le
    _ = sobolevCoefficientAmplitude (Fin 4) q Rc C *
        ∑ n ∈ range (N+1), (ρ*sobolevCoefficientRadius (Fin 4) Rc)^n := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      rw [← weight_majorant_zero ρ (sobolevCoefficientRadius (Fin 4) Rc) n]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (PDE.Analysis.geom_sum_range_le_two
        (mul_nonneg hρ.le (sobolevCoefficientRadius_nonneg Rc hRc)) hsmall (N + 1))
      hB).trans_eq (mul_comm _ _)

end Euler.CoefficientPath
