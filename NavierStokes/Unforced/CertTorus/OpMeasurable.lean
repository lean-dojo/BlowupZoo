/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.DecayStatements

/-!
# The integral operator of a profile maps measurable tensors to measurable fields

For every `β` and every tensor `F` that is measurable in `(s, z)`, the function
`(s, y) ↦ profileOp β F s y` is measurable, so `profileOp` can be iterated.
`Breakdown.FarField.opMeasurable_of_kernel` proves this proposition, `OpMeasurable`, from
`LerayKernelMeasurable`: the integrand is jointly measurable in `(s, y, τ, z)`, and it is integrated
in `z` and then in `τ`. `Breakdown.FarField.farFieldDecay_holds` of
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed` uses it, and its conclusion is a hypothesis of
`Breakdown.FarField.neumannDecay_of_op`.

## Motivation

The first decay estimate iterates the operator `profileOp`. Each iterate must again be a
measurable function of `(s, y)`, so that the operator can be applied to it and be additive.
This is the proposition `OpMeasurable`. It serves the decay of the far field in the proof
that a weak profile gives a profile, on the way from a cell system to the statement on the
torus (question `unforced`).

## The idea

The integrand of `profileOp β F (s, y)` is a function of `(s, y, τ, z)` built from the kernel,
which is measurable in `(τ, x)`, from `F` evaluated at the measurable point
`(s - log(1 + τ), z/√(1 + τ))`, and from the weight `(1 + τ)^{-β}`. So it is jointly
measurable. An integral over one variable of a jointly measurable function is measurable in
the others; this is applied to `z` and then to `τ`.

## Main results

* **all** `Breakdown.FarField.opMeasurable_of_kernel`: `LerayKernelMeasurable` implies
  `OpMeasurable`: for every `β` and every tensor `F` that is measurable in `(s, z)`,
  `(s, y) ↦ profileOp β F s y` is measurable.

The module has no other declaration.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.KernelStatements` and
`NavierStokes.Unforced.CertTorus.DecayStatements`. The hypothesis is proved in
`NavierStokes.Unforced.CertTorus.LerayKernelContinuity`. The theorem is used in
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`; its conclusion is a hypothesis of
`Breakdown.FarField.neumannDecay_of_op`.

## What stays open

Nothing: the implication is proved as stated.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FarField

/-- If each `lerayKernel i j k` is measurable in `(τ, x)` (`LerayKernelMeasurable`), then
`OpMeasurable` holds. That is, for every `β` and every tensor `F` that is measurable in `(s, z)`,
`(s, y) ↦ profileOp β F s y` is measurable. -/
theorem opMeasurable_of_kernel : LerayKernelMeasurable → OpMeasurable := by
  intro hKm β F hF
  have hτ : Measurable (fun q : ((ℝ × Space) × ℝ) × Space => q.1.2) :=
    measurable_snd.comp measurable_fst
  have hg : Measurable (fun q : ((ℝ × Space) × ℝ) × Space =>
      ((q.1.1.1 - Real.log (1 + q.1.2), (Real.sqrt (1 + q.1.2))⁻¹ • q.2) : ℝ × Space)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_fst.comp (measurable_fst.comp measurable_fst)).sub
        (Real.measurable_log.comp (measurable_const.add hτ))
    · exact ((Real.continuous_sqrt.measurable.comp (measurable_const.add hτ)).inv).smul
        measurable_snd
  have hT : Measurable (fun q : ((ℝ × Space) × ℝ) × Space =>
      tensorShift F q.1.1.1 q.1.2 q.2) := hF.comp hg
  have hin : ∀ i : Fin 3, Measurable (fun x : (ℝ × Space) × ℝ =>
      ∫ z, ∑ j : Fin 3, ∑ k : Fin 3,
        lerayKernel i j k x.2 (x.1.2 - z) * tensorShift F x.1.1 x.2 z j k) := by
    intro i
    refine (StronglyMeasurable.integral_prod_right
      (f := fun (x : (ℝ × Space) × ℝ) (z : Space) => ∑ j : Fin 3, ∑ k : Fin 3,
        lerayKernel i j k x.2 (x.1.2 - z) * tensorShift F x.1.1 x.2 z j k) ?_).measurable
    refine Measurable.stronglyMeasurable ?_
    refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => ?_
    refine Measurable.mul ?_ ?_
    · exact (hKm i j k).comp (hτ.prodMk
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).sub measurable_snd))
    · exact (measurable_pi_apply k).comp ((measurable_pi_apply j).comp hT)
  have hconv : Measurable (fun x : (ℝ × Space) × ℝ =>
      kernelConv x.2 (tensorShift F x.1.1 x.2) x.1.2) := by
    unfold kernelConv
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (continuous_id.smul continuous_const).measurable.comp (hin i)
  have hint : Measurable (fun x : (ℝ × Space) × ℝ =>
      (1 + x.2) ^ (-β) • kernelConv x.2 (tensorShift F x.1.1 x.2) x.1.2) :=
    ((measurable_const.add measurable_snd).pow_const (-β)).smul hconv
  have hout := (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun (p : ℝ × Space) (τ : ℝ) =>
      (1 + τ) ^ (-β) • kernelConv τ (tensorShift F p.1 τ) p.2)
    hint.stronglyMeasurable).measurable
  unfold profileOp
  exact hout.neg

end Breakdown.FarField
