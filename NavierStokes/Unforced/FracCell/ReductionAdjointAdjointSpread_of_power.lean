/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ReductionAdjointDefs
public import NavierStokes.Unforced.FracCert.ActiveEnclosure
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# The spread bound of an adjoint field, from the pairing with the fractional power

## Motivation

The fractional certificate splits the dissipation `(-Δ)^α` into `ν_s (-Δ)` and a rest. Its
clause `adjoint_spread` (of `Breakdown.SteadyCert.IsFracCert`) bounds, for every perturbation,
the pairing of the rest with an adjoint field `ζ`, corrected by a second field `ζ^♯`. This
module reduces the clause to a bound of one `L²` norm of fields attached to `ζ`. It serves the
analogue with fractional dissipation, in the adjoint clauses of the fractional certificate
(question `unforced`).

## The idea

Let `P` be the weak fractional power `(-Δ)^α v` of a perturbation `v`, and `-tr H` its weak
`-Δv`. The rest of the dissipation is `P + ν_s tr H` (`splitField`), with `ν_s = d.splitVisc`.
The power pairing statement moves all derivatives but two to the adjoint field:
`⟨P, ζ⟩ = ⟨-tr H, Λζ⟩`. Here `Λζ = lowPowerAt (α - 1) ζ` is a normalized singular integral of
second differences of `ζ` with the kernel `|z|^(-(3 + 2(α - 1)))`; it stands for
`(-Δ)^(α-1) ζ`. Hence `⟨P + ν_s tr H, ζ⟩ - ⟨-tr H, ζ^♯⟩ = ⟨-tr H, Λζ - (ν_s ζ + ζ^♯)⟩`. The
Cauchy-Schwarz inequality and `∫ |tr H|² ≤ energy` finish the proof. The bound is small when
`ζ^♯` is close to `Λζ - ν_s ζ` in `L²`.

## Main results

The module has one theorem and no other declaration.

* **all** `Breakdown.CellCert.Reduction.adjointSpread_of_power`: assume `PowerPairingStatement`,
  `1 < α < 5/4`, and certificate data `d` with a measurable weight and
  `0 < weightMin ≤ weight ≤ weightMax`. Assume that for every active `j` and every `p` in the
  box the adjoint field `ζ = d.adjoint j p` is measurable and adjoint regular with some
  gradient and second derivative (`IsAdjointRegular`), `ζ^♯ = d.adjointSharp j p` is in `L²`,
  and `‖lowPowerAt (α - 1) ζ - (ν_s ζ + ζ^♯)‖_{L²} ≤ d.adjointSpread j p`. Then for every
  second order field `(v, G, H)` of the class `d.order` and every weak fractional power `P` of
  `v`, `|⟨splitField P H, ζ⟩ - ⟨-tr H, ζ^♯⟩| ≤ adjointSpread j p · √(energy G H)`.

## Relations

Uses `Breakdown.CellCert.Reduction.PowerPairingStatement` and
`Breakdown.CellCert.Reduction.IsAdjointRegular` of
`NavierStokes.Unforced.FracCell.ReductionAdjointDefs`, and pairing lemmas of
`NavierStokes.Unforced.FracCert.ActiveEnclosure`. `NavierStokes.Unforced.FracCell.FinalChain`
applies the theorem to `Breakdown.CellCert.Reduction.powerPairing` with `α = 501/500`, to
obtain the clause `adjoint_spread`.

## What stays open

The power pairing statement is a hypothesis here. It is proved in
`NavierStokes.Unforced.FracCell.ReductionAdjointPowerPairing`. The regularity of the adjoint
field and the bound of the `L²` norm are hypotheses of the theorem; it does not construct
`ζ^♯`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace Reduction

open SteadyCert

theorem adjointSpread_of_power (hP : PowerPairingStatement) (α : ℝ) (hα₁ : 1 < α) (hα₂ : α < 5 / 4)
    {k N : ℕ} (d : FracCertData k N) (hw : 0 < d.weightMin) (hlow : ∀ y, d.weightMin ≤ d.weight y)
    (_hmeas : Measurable d.weight) (_hhigh : ∀ y, d.weight y ≤ d.weightMax)
    (Dζ : Fin k → (Fin k → ℝ) → Space → (Space →L[ℝ] Space))
    (Hζ : Fin k → (Fin k → ℝ) → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (hζ : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, IsAdjointRegular (d.adjoint j p) (Dζ j p) (Hζ j p) ∧
      AEStronglyMeasurable (d.adjoint j p) volume)
    (hsharp : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, MemLp (d.adjointSharp j p) 2 volume)
    (hbound : ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius,
      l2Norm (fun y => lowPowerAt (α - 1) (d.adjoint j p) y - (d.splitVisc • d.adjoint j p y + d.adjointSharp j p y))
        ≤ d.adjointSpread j p) :
    ∀ j ∈ d.activeSet, ∀ p ∈ box d.radius, ∀ v G H, IsSecondOrderField d.order v G H → ∀ P,
      IsWeakFractionalPower α v P →
        |l2Pair (d.splitField P H) (d.adjoint j p) - l2Pair (negSecondTrace H) (d.adjointSharp j p)|
          ≤ d.adjointSpread j p * Real.sqrt (d.energy G H) := by
  intro j hj p hp v G H hs P hPw
  obtain ⟨hreg, hζm⟩ := hζ j hj p hp
  obtain ⟨hL, hpair⟩ := hP α hα₁ hα₂ d.order (d.adjoint j p) (Dζ j p) (Hζ j p) hreg hζm v G H P hs hPw
  have hζ2 : MemLp (d.adjoint j p) 2 volume := hreg.1
  have hS2 := hsharp j hj p hp
  have hT : MemLp (fun y => secondTrace (H y)) 2 volume := SteadyCert.trace_two hs
  have hN : MemLp (fun y => -secondTrace (H y)) 2 volume := hT.neg
  have hP2 : MemLp P 2 volume := hPw.1
  have hX : MemLp (fun y => lowPowerAt (α - 1) (d.adjoint j p) y -
      (d.splitVisc • d.adjoint j p y + d.adjointSharp j p y)) 2 volume :=
    hL.sub ((hζ2.const_smul d.splitVisc).add hS2)
  have i1 := MeasureTheory.integrable_inner_of_memLp_two hP2 hζ2
  have i2 := MeasureTheory.integrable_inner_of_memLp_two hT hζ2
  have i3 := MeasureTheory.integrable_inner_of_memLp_two hN hL
  have i4 := MeasureTheory.integrable_inner_of_memLp_two hN hS2
  have eL : l2Pair (d.splitField P H) (d.adjoint j p) =
      l2Pair P (d.adjoint j p) + d.splitVisc * ∫ y, inner ℝ (secondTrace (H y)) (d.adjoint j p y) := by
    rw [← integral_const_mul, l2Pair, l2Pair, ← integral_add i1 (i2.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [FracCertData.splitField, inner_add_left, real_inner_smul_left]
  have eR : ∫ y, inner ℝ (-secondTrace (H y)) (lowPowerAt (α - 1) (d.adjoint j p) y -
      (d.splitVisc • d.adjoint j p y + d.adjointSharp j p y)) =
      (∫ y, inner ℝ (-secondTrace (H y)) (lowPowerAt (α - 1) (d.adjoint j p) y))
        + d.splitVisc * (∫ y, inner ℝ (secondTrace (H y)) (d.adjoint j p y))
        - ∫ y, inner ℝ (-secondTrace (H y)) (d.adjointSharp j p y) := by
    have i5 : Integrable (fun y => inner ℝ (-secondTrace (H y)) (lowPowerAt (α - 1) (d.adjoint j p) y)
        + d.splitVisc * inner ℝ (secondTrace (H y)) (d.adjoint j p y)) volume := i3.add (i2.const_mul _)
    rw [← integral_const_mul, ← integral_add i3 (i2.const_mul _), ← integral_sub i5 i4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, inner_neg_left]
    ring
  have key : l2Pair (d.splitField P H) (d.adjoint j p) - l2Pair (negSecondTrace H) (d.adjointSharp j p) =
      ∫ y, inner ℝ (-secondTrace (H y)) (lowPowerAt (α - 1) (d.adjoint j p) y -
        (d.splitVisc • d.adjoint j p y + d.adjointSharp j p y)) := by
    rw [eR, eL, hpair]
    rfl
  rw [key]
  have hE : Real.sqrt (∫ y, ‖-secondTrace (H y)‖ ^ 2) ≤ Real.sqrt (d.energy G H) := by
    apply Real.sqrt_le_sqrt
    have h0 : 0 ≤ ∫ y, d.weight y * entrySq (G y) := by
      refine integral_nonneg fun y => mul_nonneg (hw.le.trans (hlow y)) ?_
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [FracCertData.energy, weightedEnergy, norm_neg]
    linarith
  have hB := hbound j hj p hp
  calc _ ≤ Real.sqrt (∫ y, ‖-secondTrace (H y)‖ ^ 2) * Real.sqrt (∫ y, ‖lowPowerAt (α - 1) (d.adjoint j p) y -
        (d.splitVisc • d.adjoint j p y + d.adjointSharp j p y)‖ ^ 2) :=
        abs_pair hN hX
    _ ≤ Real.sqrt (d.energy G H) * d.adjointSpread j p :=
        mul_le_mul hE hB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

end Reduction

end CellCert

end Breakdown
