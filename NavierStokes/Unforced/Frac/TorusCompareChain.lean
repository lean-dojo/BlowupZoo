/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusStepCompare
public import NavierStokes.Unforced.Transfer.StatementsLocal
public import PDE.Analysis.Complex.Definitions

/-!
# Closed formulas for products of shift steps, on the whole space and on the torus

## Motivation

The inverse of `1 - shift` is a Neumann series whose terms are products of consecutive shift
steps. To compare the series on the torus and on `ℝ³` one needs each product in closed form.
This module computes them for the fractional heat flow, the propositions
`FracR3ChainFormula` and `FracTorusChainFormula`. It serves the analogue with fractional
dissipation of the comparison step of the torus chain (question `unforced`).

## The idea

A shift step maps a piece `y` on one step to the free evolution on the next step that starts
from the rescaled end value of `y`, divided by the weight `θ`. On `ℝ³` this is
`s ↦ θ⁻¹ G(s) D(λ) y(L)` with `λ = e^(-P/k)`, `L = 1 - λ`, `G` the heat semigroup and `D` the
dilation. On the torus the step from `n` to `n + 1` is `s ↦ (λ^κ/θ) heat(μₙ₊₁ s) y(L)` with
`μₙ = Tλⁿ` and `κ = 1 - 3/(4α)`. The product of `j + 1` steps is computed by induction with
the semigroup law and, on `ℝ³`, the rule `D(μ) G(μt) = G(t) D(μ)`. It is one dilation and
one heat operator applied to the end value: on `ℝ³`
`θ^(-(j+1)) D(λ^(j+1)) G(λ^(j+1) s + λ - λ^(j+1)) y(L)`, and on the torus
`(λ^κ/θ)^(j+1) heat(μ_m (λ^(j+1) s + λ - λ^(j+1))) y(L)` for the steps from `m`.

## Main results

* **all** `Breakdown.Periodic.fracR3ChainFormula`: for `α > 1` the proposition
  `FracR3ChainFormula α` holds: the formula on `ℝ³` for every scaled framework on `Freq.X`
  with exponent `κ` whose heat flow and dilation are the fractional ones, `P > 0`, `k > 0`.
  Hypothesis: `PieceOperatorStatement`.
* **all** `Breakdown.Periodic.fracTorusChainFormula`: for `α > 1` the proposition
  `FracTorusChainFormula α` holds: the formula on the torus for `0 < T ≤ 1`, `0 < λ < 1`.
  Hypothesis: `PieceOperatorStatement`.
* **all** `Breakdown.Periodic.FracCompareChain.Internal.r3Chain`,
  `Breakdown.Periodic.FracCompareChain.Internal.torusChain`: the two formulas, the first
  for a scaled framework with any exponent, written with its own `G` and `D`.
* **all** `Breakdown.Periodic.FracCompareChain.Internal.r3Step_apply`,
  `Breakdown.Periodic.FracCompareChain.Internal.torusStep_apply`: the form of one step.
* and 3 further lemmas on `shiftChain` and on the end value of a piece.

## Relations

The steps and the two statements are in `NavierStokes.Unforced.Frac.StTorusStepCompare`;
`shiftChain` is in `NavierStokes.Unforced.Torus.CompareStatements`. The proof on the torus
uses `Breakdown.Periodic.fracTorusHeatAlgebra`. The formulas are hypotheses of
`Breakdown.Periodic.fracR3EntryFormula`, `Breakdown.Periodic.fracTorusEntryFormula` and of
`NavierStokes.Unforced.Frac.TorusCompareSeedEntry`.

The module uses the shared lemmas `Breakdown.Periodic.compareChain_apply` of
`NavierStokes.Unforced.Torus.CompareStatements`.

## What stays open

Nothing inside the module. `PieceOperatorStatement`, the description of the free and bilinear
operators on pieces, is a hypothesis proved in the folder `Transfer`.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

namespace FracCompareChain.Internal

theorem r3Step_apply {κ : ℝ} (F : ScaledMildFramework Freq.X κ) (hP : PieceOperatorStatement)
    (P : ℝ) (k : ℕ) (θ : ℝ) (hL : 0 < MildFramework.stepLength P k) (n : ℕ)
    (z : Piece Freq.X (MildFramework.stepLength P k)) (s : Icc (0 : ℝ) (MildFramework.stepLength P k)) :
    fracR3Step F P k θ n z s =
      θ⁻¹ • F.G s (F.D (Real.exp (-(P / k))) (pieceEnd (MildFramework.stepLength P k) z)) := by
  have h := (hP Freq.X F.toHeatBilinear _ hL).2.2.1
  show θ⁻¹ • (F.stepFree P k (F.stepEnd P k z)) s = _
  exact congrArg (θ⁻¹ • ·) (h _ s)

theorem r3Chain {κ : ℝ} (F : ScaledMildFramework Freq.X κ) (hP : PieceOperatorStatement)
    (P : ℝ) (k : ℕ) (θ : ℝ)
    (hPk : 0 < P) (hk : 0 < k) (y : Piece Freq.X (MildFramework.stepLength P k)) (m j : ℕ)
    (s : Icc (0 : ℝ) (MildFramework.stepLength P k)) :
      shiftChain (fracR3Step F P k θ) m (m + j + 1) y s =
        (θ⁻¹) ^ (j + 1) • F.D (Real.exp (-(P / k)) ^ (j + 1))
          (F.G (Real.exp (-(P / k)) ^ (j + 1) * s + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (j + 1))
            (pieceEnd (MildFramework.stepLength P k) y)) := by
  have hl0 : 0 < Real.exp (-(P / k)) := Real.exp_pos _
  have hl1 : Real.exp (-(P / k)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hPk (Nat.cast_pos.mpr hk)))
  have hLe : MildFramework.stepLength P k = 1 - Real.exp (-(P / k)) := rfl
  have hL : 0 < MildFramework.stepLength P k := by
    rw [hLe]
    linarith
  have h0 : ∀ t : Icc (0 : ℝ) (MildFramework.stepLength P k),
      (F.G t).comp (F.D (Real.exp (-(P / k)))) = (F.D (Real.exp (-(P / k)) ^ (0 + 1))).comp (F.G (Real.exp (-(P / k)) ^ (0 + 1) * t + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (0 + 1))) := by
    intro t
    have e : Real.exp (-(P / k)) ^ (0 + 1) * t + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (0 + 1) = Real.exp (-(P / k)) * t := by ring
    rw [e, pow_one]
    exact (F.D_G _ _ hl0 t.2.1).symm
  have hs : ∀ (i : ℕ) (t : Icc (0 : ℝ) (MildFramework.stepLength P k)),
      ((F.G t).comp (F.D (Real.exp (-(P / k))))).comp ((F.D (Real.exp (-(P / k)) ^ (i + 1))).comp
        (F.G (Real.exp (-(P / k)) ^ (i + 1) * MildFramework.stepLength P k + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1)))) =
      (F.D (Real.exp (-(P / k)) ^ (i + 1 + 1))).comp (F.G (Real.exp (-(P / k)) ^ (i + 1 + 1) * t + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1))) := by
    intro i t
    have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have hpos : 0 < Real.exp (-(P / k)) ^ (i + 1) := pow_pos hl0 _
    have hpos2 : 0 < Real.exp (-(P / k)) ^ (i + 1 + 1) := pow_pos hl0 _
    have hle : Real.exp (-(P / k)) ^ (i + 1 + 1) ≤ Real.exp (-(P / k)) := by
      calc Real.exp (-(P / k)) ^ (i + 1 + 1) = Real.exp (-(P / k)) ^ (i + 1) * Real.exp (-(P / k)) := pow_succ _ _
        _ ≤ 1 * Real.exp (-(P / k)) := mul_le_mul_of_nonneg_right (pow_le_one₀ hl0.le hl1.le) hl0.le
        _ = Real.exp (-(P / k)) := one_mul _
    have ea : Real.exp (-(P / k)) ^ (i + 1) * MildFramework.stepLength P k + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1) = Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1) := by
      rw [hLe]
      ring
    have eb : Real.exp (-(P / k)) ^ (i + 1 + 1) * t + (Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1)) = Real.exp (-(P / k)) ^ (i + 1 + 1) * t + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1) := by
      ring
    have ec : Real.exp (-(P / k)) * Real.exp (-(P / k)) ^ (i + 1) = Real.exp (-(P / k)) ^ (i + 1 + 1) := (pow_succ' _ _).symm
    have hc : 0 ≤ Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1) := by linarith
    have hDm : (F.D (Real.exp (-(P / k)))).comp (F.D (Real.exp (-(P / k)) ^ (i + 1))) = F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)) :=
      (F.D_mul _ _ hl0 hpos).symm.trans (congrArg F.D ec)
    apply ContinuousLinearMap.ext
    intro x
    calc F.G t (F.D (Real.exp (-(P / k))) (F.D (Real.exp (-(P / k)) ^ (i + 1)) (F.G (Real.exp (-(P / k)) ^ (i + 1) * MildFramework.stepLength P k + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1)) x)))
        = F.G t (F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)) (F.G (Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1)) x)) :=
          congrArg₂ (fun (M : Freq.X →L[ℝ] Freq.X) (a : ℝ) => F.G t (M (F.G a x))) hDm ea
      _ = F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)) (F.G (Real.exp (-(P / k)) ^ (i + 1 + 1) * t) (F.G (Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1)) x)) :=
          (DFunLike.congr_fun (F.D_G _ _ hpos2 ht) _).symm
      _ = F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)) (F.G (Real.exp (-(P / k)) ^ (i + 1 + 1) * t + (Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1))) x) :=
          congrArg (F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)))
            (DFunLike.congr_fun (F.G_add _ _ (mul_nonneg hpos2.le ht) hc) x).symm
      _ = F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)) (F.G (Real.exp (-(P / k)) ^ (i + 1 + 1) * t + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1)) x) :=
          congrArg (fun a => F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)) (F.G a x)) eb
  exact compareChain_apply hL.le (fracR3Step F P k θ) θ⁻¹
    (fun _ t => (F.G t).comp (F.D (Real.exp (-(P / k)))))
    (fun n z t => r3Step_apply F hP P k θ hL n z t) m
    (fun i t => (F.D (Real.exp (-(P / k)) ^ (i + 1))).comp (F.G (Real.exp (-(P / k)) ^ (i + 1) * t + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1))))
    h0 hs y j s

theorem torusStep_apply (α : ℝ) (hα : 1 < α) (hP : PieceOperatorStatement) (T lam θ : ℝ)
    (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1) (hL : 0 < 1 - lam) (n : ℕ)
    (z : Piece V (1 - lam)) (s : Icc (0 : ℝ) (1 - lam)) :
    fracTorusStep α hα T lam θ hT hT1 hl hl1 n z s =
      (lam ^ dilExponent α / θ) •
        fracTorusHeat α (stepScale T lam (n + 1) * s) (pieceEnd (1 - lam) z) := by
  have h := (hP V (fracStepFrame α hα (stepScale T lam (n + 1)) (stepScale_pos hT hl (n + 1))
    (stepScale_le_one hT1 hl hl1 (n + 1))) _ hL).2.2.1
  show (lam ^ dilExponent α / θ) • ((fracStepFrame α hα (stepScale T lam (n + 1))
    (stepScale_pos hT hl (n + 1)) (stepScale_le_one hT1 hl hl1 (n + 1))).pieceFree (1 - lam)
      (pieceEnd (1 - lam) z)) s = _
  exact congrArg ((lam ^ dilExponent α / θ) • ·) (h _ s)

theorem torusChain (α : ℝ) (hα : 1 < α) (hP : PieceOperatorStatement) (T lam θ : ℝ)
    (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1) (hlt : lam < 1)
    (y : Piece V (1 - lam)) (m j : ℕ) (s : Icc (0 : ℝ) (1 - lam)) :
      shiftChain (fracTorusStep α hα T lam θ hT hT1 hl hl1) m (m + j + 1) y s =
        (lam ^ dilExponent α / θ) ^ (j + 1) •
          fracTorusHeat α (stepScale T lam m * (lam ^ (j + 1) * s + lam - lam ^ (j + 1)))
            (pieceEnd (1 - lam) y) := by
  have hL : 0 < 1 - lam := by linarith
  have hm : 0 < stepScale T lam m := stepScale_pos hT hl m
  exact compareChain_apply hL.le (fracTorusStep α hα T lam θ hT hT1 hl hl1) (lam ^ dilExponent α / θ)
    (fun n t => fracTorusHeat α (stepScale T lam (n + 1) * t))
    (fun n z t => torusStep_apply α hα hP T lam θ hT hT1 hl hl1 hL n z t) m
    (fun i t => fracTorusHeat α (stepScale T lam m * (lam ^ (i + 1) * t + lam - lam ^ (i + 1))))
    (fun t => by
      show fracTorusHeat α (stepScale T lam (m + 1) * t) =
        fracTorusHeat α (stepScale T lam m * (lam ^ (0 + 1) * t + lam - lam ^ (0 + 1)))
      congr 1
      simp only [stepScale]
      ring)
    (fun i t => by
      have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
      have hle : lam ^ (i + 1 + 1) ≤ lam := by
        calc lam ^ (i + 1 + 1) = lam ^ (i + 1) * lam := pow_succ _ _
          _ ≤ 1 * lam := mul_le_mul_of_nonneg_right (pow_le_one₀ hl.le hl1) hl.le
          _ = lam := one_mul _
      have ea : stepScale T lam m * (lam ^ (i + 1) * (1 - lam) + lam - lam ^ (i + 1)) =
          stepScale T lam m * (lam - lam ^ (i + 1 + 1)) := by ring
      have eb : stepScale T lam m * (lam ^ (i + 1 + 1) * t + lam - lam ^ (i + 1 + 1)) =
          stepScale T lam (m + i + 1 + 1) * t + stepScale T lam m * (lam - lam ^ (i + 1 + 1)) := by
        simp only [stepScale]
        ring
      show (fracTorusHeat α (stepScale T lam (m + i + 1 + 1) * t)).comp
          (fracTorusHeat α (stepScale T lam m * (lam ^ (i + 1) * (1 - lam) + lam - lam ^ (i + 1)))) =
        fracTorusHeat α (stepScale T lam m * (lam ^ (i + 1 + 1) * t + lam - lam ^ (i + 1 + 1)))
      rw [ea, eb, (fracTorusHeatAlgebra α).2.2.1 _ _ (mul_nonneg (stepScale_pos hT hl _).le ht)
        (mul_nonneg hm.le (by linarith))])
    y j s

end FracCompareChain.Internal

theorem fracR3ChainFormula (α : ℝ) (_hα : 1 < α) (hP : PieceOperatorStatement) :
    FracR3ChainFormula α := by
  intro F hG hD P k θ hPk hk y m j s
  rw [← hG, ← hD]
  exact FracCompareChain.Internal.r3Chain F hP P k θ hPk hk y m j s

theorem fracTorusChainFormula (α : ℝ) (hα : 1 < α) (hP : PieceOperatorStatement) :
    FracTorusChainFormula α hα := by
  intro T lam θ hT hT1 hl hl1 hlt y m j s
  exact FracCompareChain.Internal.torusChain α hα hP T lam θ hT hT1 hl hl1 hlt y m j s

end Breakdown.Periodic
