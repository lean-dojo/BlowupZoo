/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatements

/-!
# The Leray kernel is odd in the space variable

The heat kernel depends on `|x|` only, so it is even in `x`, and its third derivative is odd.
`Breakdown.FarField.lerayKernelOdd_holds` deduces the proposition `LerayKernelOdd`:
`lerayKernel i j k τ (-x) = -lerayKernel i j k τ x` for all indices, every real `τ` and every `x`.
`Breakdown.FarField.integralEquationOfOrbit_holds` of
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed` uses it, as a hypothesis of
`Breakdown.FarField.bilinTestKernel_of_kernel`, where the kernel is evaluated at `y - z` and at
`z - y`.

## Motivation

The identity that contracts the Leray kernel with a test field is used with the kernel
evaluated at `y - z` and at `z - y`. The two differ by a sign, because the kernel is odd:
`lerayKernel i j k τ (-x) = -lerayKernel i j k τ x`. This is the proposition `LerayKernelOdd`.
It serves the integral equation of an orbit in the proof that a weak profile gives a profile,
on the way from a cell system to the statement on the torus (question `unforced`).

## The idea

The heat kernel depends on `|x|` only, so it is even. The third derivative is the heat kernel
times a polynomial in `x` whose terms have the degrees one and three, so it is odd. The first
part of the Leray kernel is `x_k` times an even function, and the second part is an integral
of odd functions.

## Main results

* **general lemma** `Breakdown.FarField.lerayKernelOdd_holds`: the proposition `LerayKernelOdd`. For
  all `i`, `j`, `k`, every real `τ` and every `x`,
  `lerayKernel i j k τ (-x) = -lerayKernel i j k τ x`.
* **general lemma** `Breakdown.FarField.Internal.LerayOdd.heatKernel_neg`,
  `Breakdown.FarField.Internal.LerayOdd.heatKernelThird_neg`: the heat kernel is even and its
  third derivative is odd.

## Relations

`Breakdown.FarField.LerayKernelOdd` is defined in
`NavierStokes.Unforced.CertTorus.KernelStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.IntegralEquationClosed`; it is a hypothesis of
`Breakdown.FarField.bilinTestKernel_of_kernel`.

## What stays open

Nothing: the identity is proved for every time, positive or not.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FarField.Internal.LerayOdd

open Breakdown Breakdown.FarField

theorem heatKernel_neg (τ : ℝ) (x : Space) : heatKernel τ (-x) = heatKernel τ x := by
  unfold heatKernel
  rw [norm_neg]

theorem heatKernelThird_neg (i j k : Fin 3) (ρ : ℝ) (x : Space) :
    heatKernelThird i j k ρ (-x) = -heatKernelThird i j k ρ x := by
  unfold heatKernelThird
  rw [heatKernel_neg]
  simp only [PiLp.neg_apply]
  split_ifs <;> ring

end Breakdown.FarField.Internal.LerayOdd

namespace Breakdown.FarField

open Breakdown.FarField.Internal.LerayOdd

/-- The proposition `LerayKernelOdd`. For all `i`, `j`, `k`, every real `τ` and every `x`,
`lerayKernel i j k τ (-x) = -lerayKernel i j k τ x`. -/
theorem lerayKernelOdd_holds : LerayKernelOdd := by
  intro i j k τ x
  unfold lerayKernel
  have hI : (∫ ρ in Ioi τ, heatKernelThird i j k ρ (-x)) = -∫ ρ in Ioi τ, heatKernelThird i j k ρ x := by
    simp_rw [heatKernelThird_neg]
    exact integral_neg _
  rw [hI, heatKernel_neg]
  simp only [PiLp.neg_apply]
  split_ifs <;> ring

end Breakdown.FarField
