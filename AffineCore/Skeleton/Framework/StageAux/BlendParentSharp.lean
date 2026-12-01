/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.RecoverBLeaves
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.Topology.Sheaves.Init

/-!
# Sharp bound on the vorticity of the previous layer during the blend

When the blend starts, the previous layer has landed: its tilt and its vorticity are zero. The
vorticity grows only through the tilt, and the tilt grows at a rate at most `α |tilt| + f₀`. A
Grönwall argument over a window of length `ℓ` with `α ℓ ≤ 1` bounds the tilt by `f₀ ℓ e`, and then
`omegaPrev_sharp_of_rate` bounds `|Ω_prev|` by `(1 + aPrevTolA) σ² (f₀ ℓ e) ℓ`.
-/

public section

noncomputable section

open Set Filter Topology

namespace AffineCore.Skeleton.StageAux.BlendParentSharp

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux.BoxesGeneric
  AffineCore.Skeleton.StageAux.RecoverBLeaves

/-- Along a solution of the pre-steer field in the assumed blend bands on `[ta, cc]`, if the
previous layer starts with zero tilt and zero vorticity and the rate of its tilt is at most
`α |tilt| + f₀` with `α (cc - ta) ≤ 1`, then `|Ω_prev| ≤ (1 + aPrevTolA) σ_{j-1}² (f₀ ℓ e) ℓ` with
`ℓ = cc - ta`. -/
theorem omegaPrev_sharp_of_rate (c : BlendBoxConsts) (pd : ProtocolData) (j : ℕ) (hj : 1 ≤ j)
    (hth : 0 ≤ pd.th.z2Lo) {ta cc α f₀ : ℝ} {x : ℝ → StageState (j + 1)}
    (hx : ODE.SolvesOn ((setupAt pd j).preField pd.pr pd.th) ((setupAt pd j).U pd.th) ta cc x)
    (hA : ∀ t ∈ Icc ta cc, (blendBoxes c pd j).InAssumed (x t))
    (h0 : tiltIdx (setupAt pd j).P (x ta) (prevIdx j) = 0)
    (hΩ0 : (x ta).Omega (prevIdx j) = 0) (hα : 0 ≤ α) (hf₀ : 0 ≤ f₀)
    (hrate : ∀ t ∈ Ioo ta cc,
      |-(StageField.control pd.pr (setupAt pd j).P (setupAt pd j).clock
          ((setupAt pd j).frozenWith pd.pr pd.th 0 0 0) t (x t)) -
        Readings.SigmaIdx pd.pr.eta (setupAt pd j).P t (x t) (prevIdx j)| ≤
        α * |tiltIdx (setupAt pd j).P (x t) (prevIdx j)| + f₀)
    (hαℓ : α * (cc - ta) ≤ 1) (hσ : 0 < sigAt pd (j - 1))
    (hN : 0 ≤ (setupAt pd j).P.Nlay (prevIdx j)) :
    ∀ t ∈ Icc ta cc, |(x t).Omega (prevIdx j)| ≤
      (1 + c.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 * (f₀ * (cc - ta) * Real.exp 1) *
        (cc - ta) := by
  have hΦ := phiPrev_sharp_of_rate pd j hj hth hx h0 hα hf₀ hrate hαℓ
  have hd := omegaPrev_drift c pd j hx hA hΦ hσ hN
  intro t ht
  have h1 := hd t ht
  rw [hΩ0, sub_zero] at h1
  have hcoef : 0 ≤ (1 + c.carried.aPrevTolA) * sigAt pd (j - 1) ^ 2 *
      (f₀ * (cc - ta) * Real.exp 1) := by
    have hb := abs_Aamp_prev_le (hA t ht) hσ
    exact mul_nonneg ((abs_nonneg _).trans hb)
      (mul_nonneg (mul_nonneg hf₀ (by linarith [ht.1, ht.2])) (Real.exp_pos _).le)
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hcoef)

end AffineCore.Skeleton.StageAux.BlendParentSharp

end
