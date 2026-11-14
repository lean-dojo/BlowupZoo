/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.BlendReadings
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The blend slope stays in its recovered band

During the blend the growing-mode slope `u* = sqrt (b / a)` of the new layer moves with the
coefficients `a` and `b`. With `a` and `b` between their blend bounds, the ratio of `u*` to the
planted slope `u*₀` stays between `rLoR` and `rHiR` (`window_lo_of`, `window_hi_of`). `numHiBlend`
and `numLoBlend` bound the numerator of `acoef`, and `ratio_le_sqrt_div`, `sqrt_div_ratio_le` are
the algebra that turns the bounds into the window.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace BlendEigenBand

open Protocol BoxesGeneric RecoverBPampBoxes BlendReadings

/-- Upper bound for the numerator of `acoef` of the new layer in the blend: the gradient of the
previous layer times the sine of the largest relative tilt, plus `|A0|` and the old gradient mass
`oldMassB`. -/
@[expose] def numHiBlend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  (1 + cB.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 *
      Real.sin ((cG.box.vthTopHiR + cB.vthTopDriftA) * tiltScaleAt pd j) +
    |(setupAt pd j).P.A0| + oldMassB cB pd j

/-- Lower bound for the numerator of `acoef` of the new layer in the blend: the gradient of the
previous layer times the sine of the smallest relative tilt, minus `|A0|` and `oldMassB`. -/
@[expose] def numLoBlend (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ) : ℝ :=
  (1 - cB.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 *
      Real.sin ((cG.box.vthTopLoR - cB.vthTopDriftA) * tiltScaleAt pd j) -
    |(setupAt pd j).P.A0| - oldMassB cB pd j

/-- Algebraic lemma behind `window_lo_of`: if `u₀ ≤ c N / σ` and `(r c)² D ≤ (m ℓ σ)² s`, then
`r ≤ m sqrt (N ℓ s / (D / (N ℓ))) / u₀`. -/
private theorem ratio_le_sqrt_div {N ℓ s D u₀ c σ r m : ℝ} (hN : 0 < N) (hℓ : 0 < ℓ)
    (hs : 0 ≤ s) (hD : 0 < D)
    (hu₀ : 0 < u₀) (hc : 0 < c) (hσ : 0 < σ) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hu : u₀ ≤ c * (N / σ)) (hineq : (r * c) ^ 2 * D ≤ (m * ℓ * σ) ^ 2 * s) :
    r ≤ m * Real.sqrt (N * ℓ * s / (D / (N * ℓ))) / u₀ := by
  have hNℓ : 0 < N * ℓ := mul_pos hN hℓ
  have heq : N * ℓ * s / (D / (N * ℓ)) = (N * ℓ) ^ 2 * (s / D) := by field_simp
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNℓ.le, le_div_iff₀ hu₀]
  have h1 : r * u₀ ≤ r * (c * (N / σ)) := mul_le_mul_of_nonneg_left hu hr
  have hsD : 0 ≤ s / D := div_nonneg hs hD.le
  have hkey : r * c ≤ m * ℓ * σ * Real.sqrt (s / D) := by
    have hpos : 0 ≤ m * ℓ * σ * Real.sqrt (s / D) :=
      mul_nonneg (mul_nonneg (mul_nonneg hm hℓ.le) hσ.le) (Real.sqrt_nonneg _)
    have hsq : (r * c) ^ 2 ≤ (m * ℓ * σ * Real.sqrt (s / D)) ^ 2 := by
      rw [mul_pow (m * ℓ * σ), Real.sq_sqrt hsD]
      rw [show (m * ℓ * σ) ^ 2 * (s / D) = (m * ℓ * σ) ^ 2 * s / D by ring, le_div_iff₀ hD]
      exact hineq
    exact (pow_le_pow_iff_left₀ (mul_nonneg hr hc.le) hpos two_ne_zero).1 hsq
  calc r * u₀ ≤ r * (c * (N / σ)) := h1
    _ = (r * c) * (N / σ) := by ring
    _ ≤ (m * ℓ * σ * Real.sqrt (s / D)) * (N / σ) :=
      mul_le_mul_of_nonneg_right hkey (div_nonneg hN.le hσ.le)
    _ = m * ((N * ℓ) * Real.sqrt (s / D)) := by field_simp
    _ = m * (N * ℓ * Real.sqrt (s / D)) := by ring

/-- Algebraic lemma behind `window_hi_of`: if `c N / σ ≤ u₀` and `(m ℓ σ)² s ≤ (r c)² D`, then
`m sqrt (N ℓ s / (D / (N ℓ))) / u₀ ≤ r`. -/
private theorem sqrt_div_ratio_le {N ℓ s D u₀ c σ r m : ℝ} (hN : 0 < N) (hℓ : 0 < ℓ)
    (hs : 0 ≤ s) (hD : 0 < D)
    (hu₀ : 0 < u₀) (hc : 0 < c) (hσ : 0 < σ) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hu : c * (N / σ) ≤ u₀) (hineq : (m * ℓ * σ) ^ 2 * s ≤ (r * c) ^ 2 * D) :
    m * Real.sqrt (N * ℓ * s / (D / (N * ℓ))) / u₀ ≤ r := by
  have hNℓ : 0 < N * ℓ := mul_pos hN hℓ
  have heq : N * ℓ * s / (D / (N * ℓ)) = (N * ℓ) ^ 2 * (s / D) := by field_simp
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNℓ.le, div_le_iff₀ hu₀]
  have hsD : 0 ≤ s / D := div_nonneg hs hD.le
  have hkey : m * ℓ * σ * Real.sqrt (s / D) ≤ r * c := by
    have hpos : 0 ≤ m * ℓ * σ * Real.sqrt (s / D) :=
      mul_nonneg (mul_nonneg (mul_nonneg hm hℓ.le) hσ.le) (Real.sqrt_nonneg _)
    have hsq : (m * ℓ * σ * Real.sqrt (s / D)) ^ 2 ≤ (r * c) ^ 2 := by
      rw [mul_pow (m * ℓ * σ), Real.sq_sqrt hsD,
        show (m * ℓ * σ) ^ 2 * (s / D) = (m * ℓ * σ) ^ 2 * s / D by ring, div_le_iff₀ hD]
      exact hineq
    exact (pow_le_pow_iff_left₀ hpos (mul_nonneg hr hc.le) two_ne_zero).1 hsq
  calc m * (N * ℓ * Real.sqrt (s / D)) = (m * ℓ * σ * Real.sqrt (s / D)) * (N / σ) := by field_simp
    _ ≤ (r * c) * (N / σ) := mul_le_mul_of_nonneg_right hkey (div_nonneg hN.le hσ.le)
    _ = r * (c * (N / σ)) := by ring
    _ ≤ r * u₀ := mul_le_mul_of_nonneg_left hu hr

/-- Lower edge of the blend slope window: `rLoR ≤ (1 - μ) usLoBlend / u₀`, from `u₀ ≤ c N / σ` and
the inequality between `rLoR`, `numHiBlend` and the smallest covector length and tilt. -/
theorem window_lo_of (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ)
    {μ c u₀ : ℝ} (hN : 0 < (setupAt pd j).inp.Nlay)
    (hℓ : 0 < cG.box.chiLoR * Real.exp (-cB.rhoTopDriftA))
    (hφ : 0 ≤ Real.sin (phiTopLoBlend cG cB pd j))
    (hD : 0 < numHiBlend cG cB pd j) (hu₀ : 0 < u₀) (hc : 0 < c) (hσ : 0 < sigAt pd (j - 1))
    (hr : 0 ≤ cB.rLoR) (hμ : 0 ≤ 1 - μ) (hu : u₀ ≤ c * ((setupAt pd j).inp.Nlay / sigAt pd (j - 1)))
    (hineq : (cB.rLoR * c) ^ 2 * numHiBlend cG cB pd j ≤
      ((1 - μ) * (cG.box.chiLoR * Real.exp (-cB.rhoTopDriftA)) * sigAt pd (j - 1)) ^ 2 *
        Real.sin (phiTopLoBlend cG cB pd j)) :
    cB.rLoR ≤ (1 - μ) * usLoBlend cG cB pd j (RecoverBPampBoxes.acoefHiBlend cG cB pd j) / u₀ := by
  unfold usLoBlend bLoBlend RecoverBPampBoxes.acoefHiBlend
  exact ratio_le_sqrt_div hN hℓ hφ hD hu₀ hc hσ hr hμ hu hineq

/-- Upper edge of the blend slope window: `(1 + μ) usHiBlend / u₀ ≤ rHiR`, from `c N / σ ≤ u₀` and
the inequality between `rHiR`, `numLoBlend` and the largest covector length and tilt. -/
theorem window_hi_of (cG : BoxesGrowth.GrowthBoxConsts) (cB : BlendBoxConsts)
    (pd : ProtocolData) (j : ℕ)
    {μ c u₀ : ℝ} (hN : 0 < (setupAt pd j).inp.Nlay)
    (hℓ : 0 < cG.box.chiHiR * Real.exp cB.rhoTopDriftA)
    (hφ : 0 ≤ Real.sin (phiTopHiBlend cG cB pd j))
    (hD : 0 < numLoBlend cG cB pd j) (hu₀ : 0 < u₀) (hc : 0 < c) (hσ : 0 < sigAt pd (j - 1))
    (hr : 0 ≤ cB.rHiR) (hμ : 0 ≤ 1 + μ) (hu : c * ((setupAt pd j).inp.Nlay / sigAt pd (j - 1)) ≤ u₀)
    (hineq : ((1 + μ) * (cG.box.chiHiR * Real.exp cB.rhoTopDriftA) * sigAt pd (j - 1)) ^ 2 *
        Real.sin (phiTopHiBlend cG cB pd j) ≤ (cB.rHiR * c) ^ 2 * numLoBlend cG cB pd j) :
    (1 + μ) * usHiBlend cG cB pd j / u₀ ≤ cB.rHiR := by
  unfold usHiBlend bHiBlend acoefLoBlend
  exact sqrt_div_ratio_le hN hℓ hφ hD hu₀ hc hσ hr hμ hu hineq

end BlendEigenBand
end StageAux
end Skeleton
end AffineCore

end
