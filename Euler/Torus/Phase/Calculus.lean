/-
Copyright 2026 Anthropic, PBC
SPDX-License-Identifier: Apache-2.0

The phase mean, oscillatory projection and integration-by-parts arguments
adapt `CCPoint/Framework/Cascade3/Periodic.lean` from the preserved September
11 CCPoint archive to a single phase of period one. The primitive uses the
integral from zero and subtraction of its average as in Appendix D.

Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PhaseCalculus.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The phase average, the oscillatory part and the primitive of mean zero

For a function `f` of the phase we define the average `phaseMean f = ∫₀¹ f(s) ds`, the oscillatory
part `phaseOscillation f = f - ⟨f⟩` and the primitive of mean zero `phasePrimitive f`.
`TorusEuler.periodic_phasePrimitive` shows that the primitive has period one if `f` is continuous
with period one and mean zero, and `norm_phasePrimitive_le` then bounds it by `2M` if `‖f s‖ ≤ M` on
`[0, 1]`. More than 50 modules use these operations, among them `Euler.Torus.Phase.WaveProfile` and
`Euler.Torus.Phase.WaveCompletion`.

## Motivation

A wave profile of the paper is a function `f(t, a, s)` of period one in an independent phase `s`.
Three operations in the phase are used throughout Sections 3 and 5: the phase average `⟨f⟩`, the
oscillatory part `f - ⟨f⟩`, and the periodic primitive of mean zero `∂_s⁻¹`, which defines the
potential `Q[V]` of (3.5). This module defines them for a function of the phase alone, at a fixed
time and label, and proves their calculus: the bounds of order zero of (D.5) in Lemma D.1, and the
integration by parts in the phase that is used for (5.42). The expansion of Section 5 splits each
error into its phase average and its oscillatory part with these operations.

## The idea

The average is the integral over one period `[0, 1]`. The primitive is the integral from zero, minus
its own average. If `f` is continuous, of period one and of mean zero, its integral over any
interval of length one vanishes, so the primitive is again periodic; its derivative is `f`, and its
mean is zero. The average of a function bounded by `M` is bounded by `M`, and its oscillatory part
by `2M`. The primitive is bounded by `2M`: on one period the integral from zero is at most `M`, and
so is its average. The derivative of a periodic function has mean zero. Integration by parts over
one period has no boundary terms, so `⟨u ∂ₛv⟩ = -⟨(∂ₛu) v⟩` for periodic `u` and `v`.

## Main results

* **definition** `TorusEuler.phaseMean`: the average `∫₀¹ f(s) ds` of a function of the phase with
  values in a real normed space.
* **definition** `TorusEuler.phaseOscillation`: the oscillatory part `f - ⟨f⟩`.
* **definition** `TorusEuler.phasePrimitive`: the primitive `s ↦ ∫₀ˢ f` minus its phase average.
* **lemma** `TorusEuler.periodic_phasePrimitive`: for a continuous function of period one with mean
  zero, the primitive has period one. Its derivative is `f` (`TorusEuler.hasDerivAt_phasePrimitive`)
  and its mean is zero (`TorusEuler.phaseMean_phasePrimitive`).
* **lemma** `TorusEuler.norm_phaseOscillation_le`: if `|f| ≤ M` at every phase, then
  `|f - ⟨f⟩| ≤ 2M`; and `|⟨f⟩| ≤ M` (`TorusEuler.norm_phaseMean_le`).
* **lemma** `TorusEuler.norm_phasePrimitive_le`: for a continuous function of period one with mean
  zero and `|f| ≤ M` on `[0, 1]`, `|∂_s⁻¹ f| ≤ 2M` at every phase.
* **lemma** `TorusEuler.phasePrimitive_deriv`: for a differentiable function `f` with continuous
  derivative, the primitive of the derivative is the oscillatory part of `f`.
* **lemma** `TorusEuler.phaseMean_smul_deriv`: for a real function `u` and a vector function `v`,
  both differentiable with continuous derivatives and of period one, `⟨u ∂ₛv⟩ = -⟨(∂ₛu) v⟩`.

## Relations

The phase mean, the oscillatory projection and the integration by parts are adapted from the file
`CCPoint/Framework/Cascade3/Periodic.lean` of the Lean development CCPoint, reduced to a single
phase of period one. The primitive uses the integral from zero and the subtraction of its average,
as in Appendix D of the paper. The module imports only Mathlib. `Euler.Torus.Phase.WaveProfile` uses
the primitive for the pressure profile `P_h`, `Euler.Torus.Phase.WaveCompletion` for the potential
`Q[V]`, and `Euler.Torus.Phase.Source` uses `phaseMean_smul_deriv` for the averaged source. The
folder `Hierarchy` splits each error of the expansion into its mean and its oscillation with these
definitions (for example `Euler.Torus.Hierarchy.PhaseProfileEstimates`), and
`Euler.Torus.Paper.AppendixDFields` states Lemma D.1 with them.

## What stays open

The statements are for a function of the phase alone. The dependence on time and label, the
derivatives in the label and the weighted norms of (D.1) are treated in the folder `Hierarchy` and
in `Euler.Torus.Paper.AppendixDFields`. The bounds here are of order zero, with the constants `1`,
`2` and `2`; the paper writes `C` for the last one. The identity (5.42) also needs the relation
`κ·C[V] = -∂_s⁻¹(d·V)` of (3.6), whose phase part is in `Euler.Torus.Phase.WaveCompletion`.
-/

@[expose] public section

open MeasureTheory

namespace TorusEuler

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Phase average over the frozen paper's unit period: `phaseMean f = ∫₀¹ f(s) ds`, for a function
of the phase with values in a real normed space. It is the average `⟨f⟩` of the paper. The expansion
of Section 5 removes the phase average of each error by a mean correction and the rest by an
oscillatory correction. -/
def phaseMean (f : ℝ → E) : E :=
  ∫ s in (0 : ℝ)..1, f s

/-- The oscillatory part of a profile at fixed time and label: `phaseOscillation f s = f s - ⟨f⟩`.
For a continuous `f` it has phase average zero (`phaseMean_phaseOscillation`). It is the source of
the oscillatory correction at each level of the expansion. -/
def phaseOscillation (f : ℝ → E) (s : ℝ) : E :=
  f s - phaseMean f

/-- The phase average of a sum of two continuous functions is the sum of their phase averages. -/
theorem phaseMean_add {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) :
    phaseMean (fun s => f s + g s) = phaseMean f + phaseMean g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

/-- The phase average of a difference of two continuous functions is the difference of their phase
averages. -/
theorem phaseMean_sub {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) :
    phaseMean (fun s => f s - g s) = phaseMean f - phaseMean g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

/-- The phase average commutes with multiplication by a real constant. -/
theorem phaseMean_const_smul (c : ℝ) (f : ℝ → E) :
    phaseMean (fun s => c • f s) = c • phaseMean f :=
  intervalIntegral.integral_smul c f

/-- The oscillatory part of a function of period one has period one. -/
theorem periodic_phaseOscillation {f : ℝ → E} (hf : Function.Periodic f 1) :
    Function.Periodic (phaseOscillation f) 1 := by
  intro s
  simp only [phaseOscillation, hf s]

/-- The primitive based at phase zero, shifted to have zero phase mean:
`phasePrimitive f s = ∫₀ˢ f - ⟨∫₀^· f⟩`. For a continuous function of period one and mean zero it is
the periodic primitive of mean zero, written `∂_s⁻¹ f` in the paper: its derivative is `f`
(`hasDerivAt_phasePrimitive`), it has period one (`periodic_phasePrimitive`) and mean zero
(`phaseMean_phasePrimitive`). The potential `Q[V]` of (3.5) and the primitive `P_h` of the profile
are defined with it. -/
def phasePrimitive (f : ℝ → E) : ℝ → E :=
  phaseOscillation (fun s => ∫ σ in (0 : ℝ)..s, f σ)

/-- The primitive of mean zero is periodic: if `f` is continuous, of period one and of phase average
zero, then `phasePrimitive f` has period one. So `∂_s⁻¹` maps profiles of mean zero to profiles, as
the potential (3.5) of the paper requires. The integral of `f` over any interval of length one
equals its phase average, which is zero. -/
theorem periodic_phasePrimitive {f : ℝ → E} (hf : Continuous f) (hper : Function.Periodic f 1)
    (hmean : phaseMean f = 0) : Function.Periodic (phasePrimitive f) 1 := by
  apply periodic_phaseOscillation
  intro s
  have h := hper.intervalIntegral_add_eq_add 0 s (fun a b => hf.intervalIntegrable a b)
  rw [zero_add, ← phaseMean, hmean, add_zero] at h
  exact h

/-- The phase average of a function that is bounded by `M` on `[0, 1]` is bounded by `M`. This is
the first bound of (D.5) of the paper at the order zero. -/
theorem norm_phaseMean_le {f : ℝ → E} {M : ℝ}
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f s‖ ≤ M) : ‖phaseMean f‖ ≤ M := by
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (f := f) (fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact hM s ⟨hs.1.le, hs.2⟩)
  simpa [phaseMean] using bound

/-- The oscillatory part of a function bounded by `M` is bounded by `2M` at every phase. This is the
second bound of (D.5) of the paper at the order zero; the estimates of the oscillatory sources in
the folder `Hierarchy` use it. The function and its average are each at most `M`. -/
theorem norm_phaseOscillation_le {f : ℝ → E} {M : ℝ} (hM : ∀ s, ‖f s‖ ≤ M) (s : ℝ) :
    ‖phaseOscillation f s‖ ≤ 2 * M := by
  calc
    ‖phaseOscillation f s‖ ≤ ‖f s‖ + ‖phaseMean f‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add (hM s) (norm_phaseMean_le (fun σ _ => hM σ))
    _ = 2 * M := (two_mul M).symm

/-- The order-zero primitive bound of Appendix D, uniform in the phase: if `f` is continuous, of
period one and of mean zero, and `|f| ≤ M` on `[0, 1]`, then `|phasePrimitive f s| ≤ 2M` for every
`s`. This is the third bound of (D.5) of the paper at the order zero, with the constant two. The
bounds of the potential and of the wave pressure use it. On `[0, 1]` the integral from zero is at
most `M`, and so is its average; periodicity extends the bound to all phases. -/
theorem norm_phasePrimitive_le {f : ℝ → E} (hf : Continuous f) (hper : Function.Periodic f 1)
    (hmean : phaseMean f = 0) {M : ℝ} (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f s‖ ≤ M)
    (s : ℝ) : ‖phasePrimitive f s‖ ≤ 2 * M := by
  have hM0 := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hbase : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ‖∫ τ in (0 : ℝ)..σ, f τ‖ ≤ M := by
    intro σ hσ
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := σ) (f := f) (fun τ hτ => by
        rw [Set.uIoc_of_le hσ.1] at hτ
        exact hM τ ⟨hτ.1.le, hτ.2.trans hσ.2⟩)
    rw [sub_zero, abs_of_nonneg hσ.1] at hnorm
    exact hnorm.trans (mul_le_of_le_one_right hM0 hσ.2)
  have hs : Int.fract s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hshift : phasePrimitive f (Int.fract s) = phasePrimitive f s := by
    simpa only [Int.fract, mul_one] using
      (periodic_phasePrimitive hf hper hmean).sub_int_mul_eq (x := s) ⌊s⌋
  rw [← hshift]
  calc
    ‖phasePrimitive f (Int.fract s)‖ ≤
        ‖∫ τ in (0 : ℝ)..Int.fract s, f τ‖ + ‖phaseMean (fun σ => ∫ τ in (0 : ℝ)..σ, f τ)‖ :=
      norm_sub_le _ _
    _ ≤ M + M := add_le_add (hbase _ hs) (norm_phaseMean_le hbase)
    _ = 2 * M := (two_mul M).symm

variable [CompleteSpace E]

/-- The phase average of a constant is the constant. -/
@[simp] theorem phaseMean_const (c : E) : phaseMean (fun _ => c) = c := by
  simp [phaseMean]

/-- The oscillatory part of a continuous function has phase average zero. -/
theorem phaseMean_phaseOscillation {f : ℝ → E} (hf : Continuous f) :
    phaseMean (phaseOscillation f) = 0 := by
  unfold phaseOscillation
  rw [phaseMean_sub hf continuous_const, phaseMean_const, sub_self]

/-- The derivative of the primitive of a continuous function `f` at the phase `s` is `f s`. -/
theorem hasDerivAt_phasePrimitive {f : ℝ → E} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (phasePrimitive f) (f s) s := by
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).sub_const _

/-- The primitive of a continuous function has phase average zero. -/
theorem phaseMean_phasePrimitive {f : ℝ → E} (hf : Continuous f) :
    phaseMean (phasePrimitive f) = 0 :=
  phaseMean_phaseOscillation (intervalIntegral.differentiable_integral_of_continuous hf).continuous

/-- The derivative of a differentiable function of period one has phase average zero, when it is
continuous. -/
theorem phaseMean_deriv {f df : ℝ → E} (hderiv : ∀ s, HasDerivAt f (df s) s)
    (hdf : Continuous df) (hper : Function.Periodic f 1) : phaseMean df = 0 := by
  have hclose : f 1 = f 0 := by simpa only [zero_add] using hper 0
  unfold phaseMean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hdf.intervalIntegrable 0 1), hclose, sub_self]

/-- Integrating a phase derivative recovers its profile up to the phase mean: if `f` is
differentiable with continuous derivative `df`, then `phasePrimitive df = phaseOscillation f`, that
is, `∂_s⁻¹ ∂_s f = f - ⟨f⟩`. It identifies a profile of mean zero from its phase derivative, as in
the proof of the second identity of (3.6) of the paper (`Euler.Torus.Phase.WaveCompletion`). -/
theorem phasePrimitive_deriv {f df : ℝ → E} (hderiv : ∀ s, HasDerivAt f (df s) s)
    (hdf : Continuous df) : phasePrimitive df = phaseOscillation f := by
  have hbase : (fun s => ∫ σ in (0 : ℝ)..s, df σ) = fun s => f s - f 0 := by
    funext s
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hderiv σ)
      (hdf.intervalIntegrable 0 s)
  have hf : Differentiable ℝ f := fun s => (hderiv s).differentiableAt
  unfold phasePrimitive phaseOscillation
  rw [hbase, phaseMean_sub hf.continuous continuous_const, phaseMean_const]
  funext s
  exact sub_sub_sub_cancel_right (f s) (phaseMean f) (f 0)

/-- Periodic integration by parts for the scalar weight and vector profile in §5: for a real
function `u` and a vector function `v` of the phase, both differentiable with continuous derivatives
and of period one, `⟨u ∂ₛv⟩ = -⟨(∂ₛu) v⟩`. This is the integration by parts over a period that
removes the fast derivative from the mean source, as in equation (5.42) of the paper.
`Euler.Torus.Phase.Source` applies it. The boundary terms at `0` and `1` cancel by periodicity. -/
theorem phaseMean_smul_deriv {u du : ℝ → ℝ} {v dv : ℝ → E}
    (hu : ∀ s, HasDerivAt u (du s) s) (hv : ∀ s, HasDerivAt v (dv s) s)
    (hdu : Continuous du) (hdv : Continuous dv)
    (huper : Function.Periodic u 1) (hvper : Function.Periodic v 1) :
    phaseMean (fun s => u s • dv s) = -phaseMean (fun s => du s • v s) := by
  have huclose : u 1 = u 0 := by simpa only [zero_add] using huper 0
  have hvclose : v 1 = v 0 := by simpa only [zero_add] using hvper 0
  unfold phaseMean
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul (fun s _ => hu s) (fun s _ => hv s)
    (hdu.intervalIntegrable 0 1) (hdv.intervalIntegrable 0 1), huclose, hvclose, sub_self, zero_sub]

end

end TorusEuler
