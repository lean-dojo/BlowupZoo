/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Finite.MetricEnergy
public import Euler.Analysis.Cylinder.Sobolev.Basic
public import Euler.Analysis.Sobolev.Pressure.SpatialInverse

/-!
# Base Sobolev words and the metric energy

The base Sobolev norm of order `s` on the lifted cylinder is the sum of the L² norms of `D^w f` over
all derivative words `w` of length at most `s` in the four directions. `BaseWord s` indexes these
words as a sigma type with `∑_{n≤s} 4ⁿ` elements. `baseWordMetricNorm K J` is the root-of-sum metric
energy `(∑_w ⟨K D^w f, D^w f⟩)^{1/2}` of the family. If `K` is coercive with constant `c`, the
Sobolev norm is at most `√(#words)/c` times the metric norm, and the metric norm is always at most
`√‖K‖` times the Sobolev norm.

## Main definitions

* `BaseWord`: a base Sobolev word of any length at most s
* `baseWordValues`: the family `w ↦ D^w f` of strong derivatives indexed by base Sobolev words
* `baseWordMetricNorm`: the root-of-sum metric energy of the word family

## Main results

* `sum_baseWordValues_norm`: the sum of the norms of the word family is the Sobolev norm
* `card_baseWord`: the number of base derivative words depends only on the fixed Sobolev index
* `sobolevNorm_le_baseWordMetric`: the Sobolev sum is controlled by its metric root with a fixed
  base-word cardinality constant

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.BaseWordMetric

open Euler.LiftedGradientSpace Euler.SpatialSobolevInverse Euler.CylinderSobolev
  Euler.FiniteMetricEnergy
open InnerProductSpace

/-- A base Sobolev word of any length at most s. -/
abbrev BaseWord (s : ℕ) := Σ n : Fin (s + 1), Fin n.val → Fin 4

variable (period : ℝ) [Fact (0 < period)]

/-- The family `w ↦ D^w f` of strong derivatives indexed by base Sobolev words. -/
@[expose]
def baseWordValues {s : ℕ} {f : LiftL2 period} (J : SpatialJet period standardDirection s f) :
    BaseWord s → LiftL2 period := fun w ↦ J.word w.2

/-- The sum of the norms of the word family is the Sobolev norm. -/
theorem sum_baseWordValues_norm {s : ℕ} {f : LiftL2 period}
    (J : SpatialJet period standardDirection s f) :
    (∑ w : BaseWord s, ‖baseWordValues period J w‖) = J.sobolevNorm := by
  rw [SpatialJet.sobolevNorm_eq_sum_words]
  simp only [baseWordValues, Fintype.sum_sigma]
  exact Fin.sum_univ_eq_sum_range (fun n ↦ ∑ w : Fin n → Fin 4, ‖J.word w‖) (s + 1)

/-- The number of base derivative words depends only on the fixed Sobolev index. -/
theorem card_baseWord (s : ℕ) : Fintype.card (BaseWord s) = ∑ n ∈ Finset.range (s + 1), 4 ^ n := by
  simp only [BaseWord, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun n ↦ 4 ^ n) (s + 1)

/-- The root-of-sum metric energy of the word family. -/
@[expose] def baseWordMetricNorm {s : ℕ} {f : LiftL2 period} (K : LiftL2 period →L[ℝ] LiftL2 period)
    (J : SpatialJet period standardDirection s f) : ℝ :=
  familyMetricNorm K (baseWordValues period J)

/-- The Sobolev sum is controlled by its metric root with a fixed base-word cardinality constant. -/
theorem sobolevNorm_le_baseWordMetric {s : ℕ} {f : LiftL2 period}
    (K : LiftL2 period →L[ℝ] LiftL2 period) (J : SpatialJet period standardDirection s f)
    (c : ℝ) (hc : 0 < c)
    (hK : ∀ u, c ^ 2 * ‖u‖ ^ 2 ≤ ⟪K u, u⟫_ℝ) :
    J.sobolevNorm ≤ (Real.sqrt (Fintype.card (BaseWord s) : ℝ) / c) *
      baseWordMetricNorm period K J := by
  rw [← sum_baseWordValues_norm period J]
  have hsum := sum_norm_le_card_sqrt_familyNorm (baseWordValues period J)
  have hmet := familyMetricNorm_lower K (baseWordValues period J) c hK
  have hn : familyNorm (baseWordValues period J) ≤ baseWordMetricNorm period K J / c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [baseWordMetricNorm, mul_comm] using hmet
  have hh := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (Fintype.card (BaseWord s) : ℝ))
  exact hsum.trans (hh.trans_eq (by ring))

end Euler.BaseWordMetric
