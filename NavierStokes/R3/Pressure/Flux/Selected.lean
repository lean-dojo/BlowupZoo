/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Pressure.Recovery.Theorem
import NavierStokes.R3.Pressure.Flux.Identity

/-!
# The physical pressure flux equals the canonical pressure flux

In the proof of Lemma 10.5 the pressure gradient is identified with that of
`π* = ∑ RᵢRⱼ gᵢⱼ` (10.16), so the boundary pairing `∫ π w · ∇χ_R` may be computed with `π*`.
The identification is supplied by the pressure recovery theorem, and the only compact
support used is that of the cutoff.

## Main results

* `pressure_flux_eq_canonical`: the physical pressure flux has the canonical representation.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: `∫ π w · ∇χ_R = ∫ π* w · ∇χ_R`.
-/


noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff

namespace NavierStokesR3.SelectedPressureFlux

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicUniqueness
open Comparison PressureRecovery PressureFluxIdentity

/-- Each time slice of the velocity difference is smooth. -/
theorem difference_slice_smooth {T t : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) (ht : t ∈ Ioo 0 T) :
    ContDiff ℝ ∞ (fun x : ℝ^3 ↦ (u - v) (t, x)) :=
  (H.smooth_u.sub H.smooth_v).contDiff_prodMk_right (Ioo_subset_Icc_self ht)

/-- The pressure flux of the difference equation has the canonical Riesz-pairing
representation. -/
theorem pressure_flux_eq_canonical {T t : ℝ} {u v : VelocityField} {p q : PressureField}
    (H : Hypotheses T u v p q) (ht : t ∈ Ioo 0 T) {χ : ℝ^3 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    (∫ x : ℝ^3, (p - q) (t, x) * fderiv ℝ χ x ((u - v) (t, x))) =
      (∑ i : Fin 3, ∑ j : Fin 3, pressurePair i j (tensorDiff u v t i j)
        (realTest (fun x : ℝ^3 ↦ fderiv ℝ χ x ((u - v) (t, x)))
          (fluxFunction_smooth hχ (difference_slice_smooth H ht))
          (fluxFunction_hasCompactSupport hcχ (fun x : ℝ^3 ↦ (u - v) (t, x))))).re := by
  obtain ⟨_M, _hM, hg⟩ := H.tensor_bound
  have hdiv : ∀ x : ℝ^3,
      (∑ k : Fin 3, ∂[k] (fun y ↦ (u - v) (t, y)) x k) = 0 := by
    intro x
    change spatialDivergence (u - v) t x = 0
    rw [spatialDivergence_sub (H.smooth_u.contDiff_prodMk_right (Ioo_subset_Icc_self ht))
      (H.smooth_v.contDiff_prodMk_right (Ioo_subset_Icc_self ht)),
      H.div_u t ht, H.div_v t ht, sub_self]
  exact pressure_flux_eq_of_gradient_identification
    ((H.smooth_p.sub H.smooth_q).contDiff_prodMk_right (Ioo_subset_Icc_self ht))
    hχ (difference_slice_smooth H ht) hcχ
    (fun i j ↦ (hg t (Ioo_subset_Icc_self ht) i j).1) hdiv
    (fun k ψ hψ hcψ ↦ gradient_recovery H ht hψ hcψ k)

end NavierStokesR3.SelectedPressureFlux
