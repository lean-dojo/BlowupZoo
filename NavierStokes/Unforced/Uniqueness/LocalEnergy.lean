/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.LocalEnergyAuxIbp
public import NavierStokes.Unforced.Uniqueness.LocalEnergyAuxTime
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# The time derivative of the local energy of the difference of two smooth solutions

For two solutions `(u, p)` and `(v, q)` on `[0, T]` and `w = v - u`, we compute the time derivative
of the local energy `(1/2) ∫ χ⁴ |w|²` from the equations and two integrations by parts. The main
result is `Breakdown.hasDerivAt_cutoffEnergy`: at `0 < t < T` the derivative is `-∫ χ⁴ |∇w|² + (1/2)
∫ |w|² Δ(χ⁴) + (1/2) ∫ |w|² v·∇(χ⁴) - ∫ χ⁴ w·(w·∇)u - ∫ (∇q - ∇p)·χ⁴ w`.
`Breakdown.eq_of_isSolutionOn` in `NavierStokes.Unforced.Uniqueness.SmoothUniqueness` uses it.

## Motivation

Uniqueness of smooth solutions of bounded energy is a differential inequality for the energy
of the difference in a large ball. What is the derivative of that energy?
(question `unforced`) The module computes it, for the chain `space`.

## The idea

Let `(u, p)` and `(v, q)` be solutions on `[0, T]` and `w = v - u`. The local energy is
`(1/2) ∫ χ⁴ |w|²`. Differentiating under the integral gives `∫ χ⁴ w·∂ₜw`, and the equations
give `∂ₜw = Δw - (v·∇)w - (w·∇)u - ∇(q - p)`. Integration by parts turns the Laplacian term
into the negative dissipation plus `(1/2) ∫ |w|² Δ(χ⁴)`, and the transport term into
`(1/2) ∫ |w|² v·∇(χ⁴)`, because `v` is divergence free. The stretching term and the pressure
term are kept as they are.

## Main results

* **all** `Breakdown.hasDerivAt_cutoffEnergy`: for two solutions on `[0, T]`, `r > 0` and
  `0 < t < T`, the local energy of `v - u` has the
  derivative `-∫ χ⁴ |∇w|² + (1/2) ∫ |w|² Δ(χ⁴) + (1/2) ∫ |w|² v·∇(χ⁴) - ∫ χ⁴ w·(w·∇)u`
  `- ∫ (∇q - ∇p)·χ⁴ w` at `t`.

## Relations

The module combines `Breakdown.Internal.CutoffEnergy.hasDerivAt_cutoffEnergy_inner` of
`NavierStokes.Unforced.Uniqueness.LocalEnergyAuxTime` with the two integrations by parts
`Breakdown.integral_mul_inner_sumSecondPartialsAt` and
`Breakdown.integral_mul_inner_fderiv_transport` of
`NavierStokes.Unforced.Uniqueness.LocalEnergyAuxIbp`. `Breakdown.eq_of_isSolutionOn` of
`NavierStokes.Unforced.Uniqueness.SmoothUniqueness` uses the theorem, together with the
continuity of the local energy on `[0, T]`,
`Breakdown.Internal.CutoffEnergy.continuousOn_cutoffEnergy_sub`.

## What stays open

Nothing: the identity holds for every pair of solutions in the sense of
`Breakdown.IsSolutionOn`. The pressure term is not estimated here.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

open Internal.CutoffEnergy

/-- The local energy of the difference of two solutions has an explicit time derivative. For
solutions `(u, p)` and `(v, q)` on `[0, T]`, `r > 0`, `0 < t < T` and `w = v - u`, the derivative of
`cutoffEnergy r (v τ - u τ)` at `t` is `-∫ χ⁴ |∇w|² + (1/2) ∫ |w|² Δ(χ⁴) + (1/2) ∫ |w|² v·∇(χ⁴) - ∫
χ⁴ w·(w·∇)u - ∫ (∇q - ∇p)·χ⁴ w`, with `χ⁴ = cutoffPow r`. The proof starts from the derivative
`∫ χ⁴ w·∂ₜw` of `Breakdown.Internal.CutoffEnergy.hasDerivAt_cutoffEnergy_inner`, replaces `∂ₜw` by
the equations, and integrates the Laplacian term and the transport term by parts with
`Breakdown.integral_mul_inner_sumSecondPartialsAt` and
`Breakdown.integral_mul_inner_fderiv_transport`. -/
theorem hasDerivAt_cutoffEnergy {T : ℝ} {u v : ℝ → Space → Space} {p q : ℝ → Space → ℝ}
    (hu : IsSolutionOn T u p) (hv : IsSolutionOn T v q) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ => cutoffEnergy r (v τ - u τ))
      (-cutoffDissipation r (v t - u t)
        + (1 / 2) * (∫ x, ‖v t x - u t x‖ ^ 2 * FundSol.scalarSumSecondPartials (cutoffPow r) x)
        + (1 / 2) * (∫ x, ‖v t x - u t x‖ ^ 2 * inner ℝ (v t x) (gradientAt (cutoffPow r) x))
        - (∫ x, cutoffPow r x * inner ℝ (v t x - u t x) (fderiv ℝ (u t) x (v t x - u t x)))
        - (∫ x, inner ℝ (gradientAt (q t) x - gradientAt (p t) x)
            (cutoffPow r x • (v t x - u t x)))) t := by
  have h2le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    first
    | exact WithTop.coe_le_coe.2 le_top
  have key := hasDerivAt_cutoffEnergy_inner hu hv hr ht
  convert key using 1
  have hVs : ContDiff ℝ ∞ (v t) := ContDiffOn.contDiff_prodMk_right hv.smooth_velocity (Ioo_subset_Icc_self ht)
  have hUs : ContDiff ℝ ∞ (u t) := ContDiffOn.contDiff_prodMk_right hu.smooth_velocity (Ioo_subset_Icc_self ht)
  have hQs : ContDiff ℝ ∞ (q t) := ContDiffOn.contDiff_prodMk_right hv.smooth_pressure (Ioo_subset_Icc_self ht)
  have hPs : ContDiff ℝ ∞ (p t) := ContDiffOn.contDiff_prodMk_right hu.smooth_pressure (Ioo_subset_Icc_self ht)
  have hWs : ContDiff ℝ ∞ (v t - u t) := hVs.sub hUs
  have hφ := Breakdown.contDiff_cutoffPow hr
  have hφc := Breakdown.hasCompactSupport_cutoffPow hr
  have hpt : ∀ x, cutoffPow r x * inner ℝ (v t x - u t x)
      (deriv (fun τ => v τ x) t - deriv (fun τ => u τ x) t) =
      cutoffPow r x * inner ℝ (v t x - u t x) (sumSecondPartialsAt (v t - u t) x)
      - cutoffPow r x * inner ℝ (v t x - u t x) (gradientAt (q t) x - gradientAt (p t) x)
      - cutoffPow r x * inner ℝ (v t x - u t x) (fderiv ℝ (v t - u t) x (v t x))
      - cutoffPow r x * inner ℝ (v t x - u t x) (fderiv ℝ (u t) x (v t x - u t x)) := by
    intro x
    have e1 := hv.momentum t ht x
    have e2 := hu.momentum t ht x
    have hl : sumSecondPartialsAt (v t - u t) x = sumSecondPartialsAt (v t) x - sumSecondPartialsAt (u t) x := by
      simp only [sumSecondPartialsAt, ← Finset.sum_sub_distrib]
      congr 1
      funext i
      rw [iteratedFDeriv_sub_apply (hVs.contDiffAt.of_le h2le) (hUs.contDiffAt.of_le h2le)]
      rfl
    have hf : fderiv ℝ (v t - u t) x = fderiv ℝ (v t) x - fderiv ℝ (u t) x :=
      fderiv_sub (hVs.differentiable (by simp) x) (hUs.differentiable (by simp) x)
    simp only [advectionAt] at e1 e2
    rw [hl, hf, eq_sub_of_add_eq e1, eq_sub_of_add_eq e2, sub_apply, map_sub]
    simp only [inner_sub_right]
    ring
  have hcW : Continuous (fun x => v t x - u t x) := hVs.continuous.sub hUs.continuous
  have hcL : Continuous (sumSecondPartialsAt (v t - u t)) := by
    unfold sumSecondPartialsAt
    exact continuous_finsetSum _ fun i _ =>
      (hWs.continuous_iteratedFDeriv h2le).eval_const _
  have hcG : ∀ f : Space → ℝ, ContDiff ℝ ∞ f → Continuous (gradientAt f) := by
    intro f hf
    unfold gradientAt
    exact continuous_finsetSum _ fun i _ =>
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const
  have hcDW : Continuous (fun x => fderiv ℝ (v t - u t) x (v t x)) :=
    (hWs.continuous_fderiv (by simp)).clm_apply hVs.continuous
  have hcDU : Continuous (fun x => fderiv ℝ (u t) x (v t x - u t x)) :=
    (hUs.continuous_fderiv (by simp)).clm_apply hcW
  have iA := integrable_cutoffPow_mul hr (hcW.inner hcL)
  have iB : Integrable (fun x => cutoffPow r x * inner ℝ (v t x - u t x)
      (gradientAt (q t) x - gradientAt (p t) x)) := integrable_cutoffPow_mul hr (hcW.inner ((hcG _ hQs).sub (hcG _ hPs)))
  have iC := integrable_cutoffPow_mul hr (hcW.inner hcDW)
  have iD := integrable_cutoffPow_mul hr (hcW.inner hcDU)
  rw [integral_congr_ae (ae_of_all _ hpt), integral_sub, integral_sub, integral_sub]
  all_goals first | exact iA | exact iB | exact iC | exact iD | exact iA.sub iB | exact (iA.sub iB).sub iC | skip
  have hA := integral_mul_inner_sumSecondPartialsAt hφ hφc hWs
  have hC := integral_mul_inner_fderiv_transport hφ hφc hVs
    (hv.incompressible t (Ioo_subset_Icc_self ht)) hWs
  simp only [Pi.sub_apply] at hA hC
  have hB : (∫ x, inner ℝ (gradientAt (q t) x - gradientAt (p t) x)
      (cutoffPow r x • (v t x - u t x))) =
      ∫ x, cutoffPow r x * inner ℝ (v t x - u t x) (gradientAt (q t) x - gradientAt (p t) x) := by
    congr 1
    funext x
    rw [inner_smul_right, real_inner_comm]
  rw [hA, hC, hB]
  unfold cutoffDissipation
  ring

end Breakdown
