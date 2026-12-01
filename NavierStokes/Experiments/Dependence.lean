/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Experiments.Shift
import NavierStokes.Experiments.Superposition
import NavierStokes.Regularity.ForceBound
import NavierStokes.Robustness.ResidualLine
import Questions.NavierStokes

/-!
# How far a change of the force moves the flow before the singular time

## Motivation

Question `perturbation` (Hou's first question), thought experiment `perturb`: if the force of
the blowup is changed a little, how far can the flow of the new force be from the flow of
Theorem 1.1 before the singular time? Theorem 1.1 gives, for every viscosity `ν > 0`, a smooth
force `f` of compact support in positive time and a flow `(u, p)` from rest that is smooth for
`0 ≤ t < 1` and has unbounded speed as `t ↑ 1`. This module proves the classical energy estimate
for the difference of two smooth flows with compact support in space whose forces differ. The
case of equal forces is uniqueness (Lemma 10.5 of the paper,
`NavierStokesR3.Reduction.eq_on_Icc`). The estimate is known mathematics. It holds for all
flows of the stated class and uses none of the structure of the constructed flow.

## The idea

The difference `w = v - u` of two flows solves the Navier-Stokes equations with the pressure
`q - p` and with a force that is the difference of the forces minus two terms that are linear
in `w`. The energy balance of one flow with compact support in space, applied to this flow,
gives the derivative of `‖w‖₂²`: a dissipation term, the work of the difference of the forces
and a term with the gradient of `u`. The transport term integrates to zero because `u` is
divergence free. The Cauchy-Schwarz inequality and a bound for the gradient of `u` give a
differential inequality, and a Gronwall argument for the square root integrates it.

In Lean the force of the difference is `(g - f) - (∇u) w - (∇w) u` (`residual_diff`). The
energy balance `NavierStokesR3.CompactEnergy.hasDerivAt_energy_balance_viscosity`, applied to
this flow, is `d/dt ‖w‖₂² = -2 ν ∑ᵢ ‖∂ᵢw‖₂² + 2 ∫ ⟨w, g - f⟩ - 2 ∫ ⟨w, (∇u) w⟩`
(`hasDerivAt_l2Sq_sub`). The Cauchy-Schwarz inequality and the bound for `∇u` give
`d/dt ‖w‖₂² ≤ 2 G ‖w‖₂² + 2 ‖w‖₂ ‖g - f‖₂`, and the scalar lemma `sqrt_le_of_deriv_le`
integrates this inequality: `E' ≤ 2 γ E + 2 √E q` on `(0, T)` gives
`√(E T) ≤ (√(E 0) + ∫₀ᵀ q) * exp (∫₀ᵀ γ)`. With the dissipation the same lemma is applied to
`‖w(t)‖₂² + 2 ν ∫₀ᵗ ∑ᵢ ‖∂ᵢw(s)‖₂² ds`. For `T > 0` the supremum over space of the operator norm
of `∇u(s, ·)` is a rate that the estimate allows (`gradientSup`,
`norm_spatialDerivative_le_gradientSup`, `continuousOn_gradientSup`).

## Main results

All in the namespace `NavierStokes.Experiments.Dependence`. `‖·‖₂` is the `L²` norm over `ℝ³` of
a space slice, `NavierStokesR3.CompactEnergy.l2Norm`.

* **definition** `NavierStokes.Experiments.Dependence.CompactFlow`: `CompactFlow ν T u p f K`
  says that `(u, p)` is smooth on the slab `[0, T] × ℝ³`, the force `f` is continuous there, the
  space slices of `u` and `f` are supported in the compact set `K`, and at the times of
  `(0, T)` the velocity is divergence free and solves the Navier-Stokes equations at viscosity
  `ν` with the force `f`.
* **definition** `NavierStokes.Experiments.Dependence.gradientSup`: `gradientSup u t` is the
  supremum over space of the operator norm of the space derivative of `u` at the time `t`.

The estimate, for `ν ≥ 0`:

* **all** `NavierStokes.Experiments.Dependence.l2Norm_sub_le`: let `(u, p)` and `(v, q)` be
  smooth on the slab `[0, T] × ℝ³` and divergence free at the times of `(0, T)`, with the space
  slices of `u` and `v` supported in one compact set `K`. Let the forces `f` and `g` be
  continuous on the slab and equal to the Navier-Stokes residuals of `(u, p)` and `(v, q)` at
  viscosity `ν` at the times of `(0, T)`, with the space slices of `g - f` supported in `K`.
  Let `G` bound the operator norm of the space derivative of `u` on the slab. Then for every
  `t` in `[0, T]`,
  `‖(v - u)(t)‖₂ ≤ (‖(v - u)(0)‖₂ + ∫₀ᵗ ‖g(s) - f(s)‖₂ ds) * exp (G t)`. No support condition
  on the pressures is assumed. The hypotheses do restrict them: at a time of `(0, T)` and a
  point outside `K` the velocity terms of the two residuals and the difference of the forces
  vanish, so the gradient of `q - p` vanishes there (a consequence on paper; no Lean lemma
  states it).
* **all** `NavierStokes.Experiments.Dependence.l2Norm_sub_le_of_compression`: the same holds
  with `exp (∫₀ᵗ γ)` in place of `exp (G t)` for every continuous `γ ≥ 0` with
  `-⟨ξ, (∇u)(s, x) ξ⟩ ≤ γ(s) ‖ξ‖²` for all vectors `ξ`: the rate may depend on time, and only a
  lower bound for the quadratic form of `∇u` is used.
* **all** `NavierStokes.Experiments.Dependence.sqrt_energy_sub_le`: in this form the left side
  can be replaced by `√(‖w(t)‖₂² + 2 ν ∫₀ᵗ ∑ᵢ ‖∂ᵢw(s)‖₂² ds)` with `w = v - u`: the estimate
  also bounds the dissipation of the difference.
* **all** `NavierStokes.Experiments.Dependence.CompactFlow.sqrt_energy_sub_le`,
  `CompactFlow.l2Norm_sub_le_gradientSup`: for two `CompactFlow`s on a slab `[0, T]`, `T > 0`,
  the estimate holds with the rate `gradientSup u`, with or without the dissipation:
  `‖(v - u)(t)‖₂ ≤ (‖(v - u)(0)‖₂ + ∫₀ᵗ ‖g(s) - f(s)‖₂ ds) * exp (∫₀ᵗ sup ‖∇u(s)‖ ds)`.
* **all** `NavierStokes.Experiments.Dependence.CompactFlow.l2Norm_sub_le`,
  `CompactFlow.exists_rate`: for two `CompactFlow`s the estimate holds with `exp (G t)`, and
  for `T > 0` one `G` serves all competing flows.

Uniqueness:

* **all** `NavierStokes.Experiments.Dependence.eq_of_residual_eq`,
  `CompactFlow.eq_of_force_eq`: two flows of the class with the same residual at the times of
  `(0, T)` and the same velocity at time `0` have the same velocity on the slab, for `ν ≥ 0`.
  For `ν > 0`, `NavierStokesR3.Reduction.eq_on_Icc` is stronger: its competing flow needs
  bounded energy only.

Flows with blowup:

* **all** `NavierStokes.Experiments.Dependence.compactFlow_of_blowupAt`: a flow with
  `NavierStokesR3.BlowupAt ν T₁` (for `T₁ = 1`: the properties of Theorem 1.1) is a flow of
  this class on every slab `[0, T]` with `T < T₁`.
* **all** `NavierStokes.Experiments.Dependence.l2Norm_sub_le_of_blowupAt`,
  `exists_rate_of_blowupAt`, `exists_rate_of_candidate`: so for `ν ≥ 0` and `0 < T < T₁` every
  `CompactFlow` `(v, q)` on the slab, from rest, with a force `g`, satisfies
  `‖(v - u)(t)‖₂ ≤ (∫₀ᵗ ‖g(s) - f(s)‖₂ ds) * exp (∫₀ᵗ sup ‖∇u(s)‖ ds)` for `t` in `[0, T]`, and
  there is `G ≥ 0` such that the same holds with `exp (G t)`. The number `G` is a bound for the
  gradient of `u` on the slab `[0, T]`. It depends on `u` and `T` only and is not computed.
* **all** `NavierStokes.Experiments.Dependence.gradient_unbounded`: the gradient of `u` is
  unbounded in every left neighbourhood of `T₁`, at every real viscosity. So `G` exceeds every
  bound as `T ↑ T₁`: the estimate is a statement before the singular time.

An instance:

* **family** `NavierStokes.Experiments.Dependence.exists_rate_later`, `exists_later_ne`: let
  `(u, p, f)` have the properties of Theorem 1.1 and `RefinedProperties`. The time shift
  `u (d + t, x)`, with the force `f (d + t, x)`, is a flow with blowup at the time `1 - d` for
  every `d < 1 - 2^(-5 × 10⁶⁹)` (`NavierStokes.Experiments.Shift.later_of_refined`). So the
  estimate holds for `u` and its shift on every slab `[0, T]` with `0 < T < min 1 (1 - d)`.
  There is a time `0 < T < 1` such that for every `0 < d < 1 - T` the two velocities differ on
  the slab and the two forces differ.
* **construction** `NavierStokes.Experiments.Dependence.exists_later_estimate`: one rate `G`
  serves all these shifts, for the fields of `NavierStokesR3.breakdown_refined`. Such a time
  `T` is later than `1 - 2^(-5 × 10⁶⁹)`, because the flow is at rest until then; so these
  shifts are smaller than `2^(-5 × 10⁶⁹)`.

## Relations

Earlier results used: `NavierStokesR3.CompactEnergy.hasDerivAt_energy_balance_viscosity` (the
energy balance of one flow with compact support in space, Lemma 10.4 of the paper),
`NavierStokesR3.ResidualLine.residual_add` (the residual of a sum),
`NavierStokesR3.CompactComparisonBounds.exists_gradient_bound` (the gradient is bounded on a
slab), `NavierStokes.Experiments.Shift.later_of_refined` and
`NavierStokesR3.breakdown_refined` (the instance).

Inside the module: `l2Norm_sub_le_of_compression` is `sqrt_energy_sub_le` without the
dissipation term, `l2Norm_sub_le` is its case of a constant rate, and `eq_of_residual_eq` is
its case of equal residuals and equal data. `CompactFlow.sqrt_energy_sub_le` is
`sqrt_energy_sub_le` with the rate `gradientSup u`, and `CompactFlow.l2Norm_sub_le`,
`CompactFlow.eq_of_force_eq` are `l2Norm_sub_le`, `eq_of_residual_eq` for the fields of two
`CompactFlow`s. `l2Norm_sub_le_of_blowupAt` and `exists_rate_of_blowupAt` are
`CompactFlow.l2Norm_sub_le_gradientSup` and `CompactFlow.exists_rate` for a flow with blowup
and a competing flow from rest, `exists_rate_of_candidate` is `exists_rate_of_blowupAt` with
the singular time `1`, and `exists_later_estimate` follows from `exists_later_ne` and
`exists_rate_of_candidate`.

Earlier statements. With the fluid at rest as the first flow (`u = 0`, `p = 0`, `f = 0`) and
a second flow that starts from rest (`v(0) = 0`), the estimate with the rate zero is the energy
inequality from rest with a source,
`‖v(t)‖₂² + 2 ν ∫₀ᵗ ∑ᵢ ‖∂ᵢv(s)‖₂² ds ≤ (∫₀ᵗ ‖g(s)‖₂ ds)²`; for a datum that is not zero the right
side is `(‖v(0)‖₂ + ∫₀ᵗ ‖g(s)‖₂ ds)²`. For the flows of Theorem 1.1 at `ν > 0` that is
`NavierStokesR3.CompactEnergy.candidate_energy_dissipation_le`. The folder
`NavierStokes/Regularity` states it for its class `RestFlow`
(`NavierStokesR3.Regularity.RestFlow.energy_dissipation_le`). These are relations on paper: no
Lean lemma derives the earlier statements from the estimate of this module. The class
`CompactFlow` of this file is close to `RestFlow`: it has a closed slab `[0, T]` in place of
`[0, 1)`, a continuous force with slices in the compact set in place of a smooth force of
compact support, and no condition at time zero. A `RestFlow` is a `CompactFlow` on every slab
`[0, T]` with `T < 1` (`compactFlow_of_restFlow`), and the class `Superposition.FlowBeforeOne`
of this folder is contained in `RestFlow` (`restFlow_of_flowBeforeOne`). What this file adds to
both is the second flow: a flow that is not at rest, with its own force.

No module of the library imports this one.

## What stays open

* Nothing at the singular time or after it. Every statement is on a closed slab `[0, T]` that
  ends before the singular time. The number `G` is not computed and is not bounded as `T` tends
  to the singular time. It is not proved that `∫₀ᵗ sup ‖∇u(s)‖ ds` is unbounded as `t` tends to
  the singular time. The estimate applies on every fixed slab that ends before the singular
  time, however close its end is; it gives no uniform estimate up to the singular time.
* No existence. Both flows are given. That a smooth flow with compact support in space exists on
  `[0, T]` for a changed force `g` is a hypothesis. For the time shifts of the instance the flow
  exists.
* The competing flow has compact support in space. The comparison class of Lemma 10.5 (a smooth
  flow of uniformly bounded kinetic energy, with no condition on its support or its pressure) is
  not covered. Without compact support this argument does not justify that the pressure term
  integrates to zero. The proof of Lemma 10.5 in `NavierStokes/R3/Comparison` and
  `NavierStokes/R3/Pressure`, for equal forces, controls a localized flux of the pressure by
  recovering the pressure difference from the tensor `uᵢuⱼ - vᵢvⱼ`. Its lemmas assume equal
  residuals: `NavierStokesR3.ConservativeDifference.weak_pressure_poisson`,
  `NavierStokesR3.PressureRecovery.Hypotheses` (the field `equation`),
  `NavierStokesR3.PressureFlux.exists_uniform_pressure_flux_bound`,
  `NavierStokesR3.LocalizedDifferenceEnergy.difference_energy_balance` and
  `NavierStokesR3.WholeSpaceComparisonClosure.eq_of_pressure_flux_bound`. With two forces the
  Poisson equation of the pressure difference has the further term `div (g - f)`.
* The estimate is an upper bound. No lower bound for the distance of two flows is proved here,
  and the estimate does not say whether a flow for a nearby force blows up.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 10.4: the energy balance (10.14) of a flow with compact support in space. Lemma 10.5 and
  the proof of Corollary 10.6: the energy estimate for the difference of two flows and Gronwall,
  for equal forces.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace NavierStokes.Experiments.Dependence

open NavierStokesR3 NavierStokesR3.ProblemStatement NavierStokesR3.CompactEnergy
open NavierStokes.ProblemStatement (spatialDivergence spatialDerivative)
open NavierStokes.PeriodicUniqueness (slab time_differentiable_at_interior spatialDivergence_sub
  fderiv_normsq nonlinear_energy_bound)
open NavierStokesR3.Reduction (later)

/-! ## A scalar bound with a source -/

/-- **A scalar bound with a source.** Let `E ≥ 0` be continuous on `[0, T]` with derivative `E'`
at the times of `(0, T)`, let `q` and `γ` be continuous on `[0, T]` with `q ≥ 0` on `(0, T)` and
`γ ≥ 0` on `[0, T]`, and let `E' ≤ 2 γ E + 2 √E q` on `(0, T)`. Then
`√(E T) ≤ (√(E 0) + ∫₀ᵀ q) * exp (∫₀ᵀ γ)`. The case `E 0 = 0`, `γ = 0` is
`NavierStokesR3.SharpEnergyBound.sqrt_energy_le_integral`. -/
theorem sqrt_le_of_deriv_le {T : ℝ} {E E' q γ : ℝ → ℝ} (hT : 0 ≤ T)
    (hE : ContinuousOn E (Icc 0 T)) (hE0 : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hq : ContinuousOn q (Icc 0 T)) (hq0 : ∀ t ∈ Ioo 0 T, 0 ≤ q t)
    (hγ : ContinuousOn γ (Icc 0 T)) (hγ0 : ∀ t ∈ Icc 0 T, 0 ≤ γ t)
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ 2 * γ t * E t + 2 * Real.sqrt (E t) * q t) :
    Real.sqrt (E T) ≤
      (Real.sqrt (E 0) + ∫ t in (0 : ℝ)..T, q t) * Real.exp (∫ t in (0 : ℝ)..T, γ t) := by
  -- The primitive `Γ` of the rate `γ`.
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ → ℝ, Γ = fun t ↦ ∫ s in (0 : ℝ)..t, γ s := ⟨_, rfl⟩
  have hΓT : (∫ t in (0 : ℝ)..T, γ t) = Γ T := by rw [hΓ]
  have hΓ00 : Γ 0 = 0 := by rw [hΓ]; exact intervalIntegral.integral_same
  have hΓc : ContinuousOn Γ (Icc 0 T) := by
    have hγi : IntegrableOn γ (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact hγ.integrableOn_Icc
    rw [hΓ]
    simpa only [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hγi
  have hΓd (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt Γ (γ t) t := by
    rw [hΓ]
    exact intervalIntegral.integral_hasDerivAt_right
      ((hγ.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hγ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hγ.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hΓ0 (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ Γ t := by
    rw [hΓ]
    exact intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hγ0 s ⟨hs.1, hs.2.trans ht.2⟩
  -- For `δ > 0` the function `exp (-Γ) √(E + δ²)` has a derivative at most `q`. Integrate it.
  have key (δ : ℝ) (hδ : 0 < δ) :
      Real.sqrt (E T) ≤ (Real.sqrt (E 0) + δ + ∫ t in (0 : ℝ)..T, q t) * Real.exp (Γ T) := by
    have hpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < E t + δ ^ 2 :=
      add_pos_of_nonneg_of_pos (hE0 t ht) (sq_pos_of_pos hδ)
    have hzc : ContinuousOn (fun t ↦ Real.exp (-Γ t) * Real.sqrt (E t + δ ^ 2)) (Icc 0 T) :=
      (Real.continuous_exp.comp_continuousOn hΓc.neg).mul
        (Real.continuous_sqrt.comp_continuousOn (hE.add continuousOn_const))
    have hzd (t : ℝ) (ht : t ∈ Ioo 0 T) :
        HasDerivWithinAt (fun t ↦ Real.exp (-Γ t) * Real.sqrt (E t + δ ^ 2))
          (Real.exp (-Γ t) * -γ t * Real.sqrt (E t + δ ^ 2) +
            Real.exp (-Γ t) * (E' t / (2 * Real.sqrt (E t + δ ^ 2)))) (Ioi t) t :=
      ((hΓd t ht).neg.exp.mul (((hderiv t ht).add_const (δ ^ 2)).sqrt
        (hpos t ⟨ht.1.le, ht.2.le⟩).ne')).hasDerivWithinAt
    have hzb (t : ℝ) (ht : t ∈ Ioo 0 T) :
        Real.exp (-Γ t) * -γ t * Real.sqrt (E t + δ ^ 2) +
          Real.exp (-Γ t) * (E' t / (2 * Real.sqrt (E t + δ ^ 2))) ≤ q t := by
      have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      have hy0 : 0 < Real.sqrt (E t + δ ^ 2) := Real.sqrt_pos.2 (hpos t ht')
      have hy2 : Real.sqrt (E t + δ ^ 2) ^ 2 = E t + δ ^ 2 := Real.sq_sqrt (hpos t ht').le
      have hry : Real.sqrt (E t) ≤ Real.sqrt (E t + δ ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
      have h1 : E' t / (2 * Real.sqrt (E t + δ ^ 2)) ≤
          γ t * Real.sqrt (E t + δ ^ 2) + q t := by
        rw [div_le_iff₀ (by positivity)]
        have a1 := mul_nonneg (hγ0 t ht') (sq_nonneg δ)
        have a2 := mul_le_mul_of_nonneg_right hry (hq0 t ht)
        have a3 := hbound t ht
        have a4 : (γ t * Real.sqrt (E t + δ ^ 2) + q t) * (2 * Real.sqrt (E t + δ ^ 2)) =
            2 * (γ t * (E t + δ ^ 2)) + 2 * (Real.sqrt (E t + δ ^ 2) * q t) := by
          have h : γ t * (E t + δ ^ 2) = γ t * Real.sqrt (E t + δ ^ 2) ^ 2 := by rw [hy2]
          rw [h]
          ring
        rw [a4]
        linarith
      have he1 : Real.exp (-Γ t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (hΓ0 t ht'))
      calc
        Real.exp (-Γ t) * -γ t * Real.sqrt (E t + δ ^ 2) +
            Real.exp (-Γ t) * (E' t / (2 * Real.sqrt (E t + δ ^ 2))) =
            Real.exp (-Γ t) * (E' t / (2 * Real.sqrt (E t + δ ^ 2)) -
              γ t * Real.sqrt (E t + δ ^ 2)) := by ring
        _ ≤ Real.exp (-Γ t) * q t :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ ≤ q t := mul_le_of_le_one_left (hq0 t ht) he1
    have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT hzc hzd
      hq.integrableOn_Icc hzb
    rw [hΓ00, neg_zero, Real.exp_zero, one_mul] at h
    have h0 : Real.sqrt (E 0 + δ ^ 2) ≤ Real.sqrt (E 0) + δ :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        nlinarith [Real.sq_sqrt (hE0 0 ⟨le_rfl, hT⟩), Real.sqrt_nonneg (E 0)]⟩
    calc
      Real.sqrt (E T) ≤ Real.sqrt (E T + δ ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
      _ = Real.exp (-Γ T) * Real.sqrt (E T + δ ^ 2) * Real.exp (Γ T) := by
        rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ (Real.sqrt (E 0) + δ + ∫ t in (0 : ℝ)..T, q t) * Real.exp (Γ T) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  -- Let `δ` tend to zero.
  rw [hΓT]
  apply le_of_forall_pos_le_add
  intro ε hε
  have h := key (ε / Real.exp (Γ T)) (div_pos hε (Real.exp_pos _))
  rwa [add_right_comm, add_mul, div_mul_cancel₀ _ (Real.exp_pos _).ne'] at h

/-! ## The equation and the energy balance of the difference of two flows -/

/-- **The equation of the difference.** At a point where the velocities `u`, `v` are `RegularAt`
and the space slices of the pressures `p`, `q` are differentiable, the residual of the difference
`(v - u, q - p)` is the difference of the residuals of `(v, q)` and `(u, p)` minus the two terms
`(∇u) (v - u)` and `(∇(v - u)) u`. For every viscosity. This is
`NavierStokesR3.ResidualLine.residual_add` for the sum `u + (v - u)`. -/
theorem residual_diff {ν : ℝ} {u v : VelocityField} {p q : PressureField} {t : ℝ} {x : Space}
    (hu : ResidualLine.RegularAt u t x) (hv : ResidualLine.RegularAt v t x)
    (hp : DifferentiableAt ℝ (fun y : Space ↦ p (t, y)) x)
    (hq : DifferentiableAt ℝ (fun y : Space ↦ q (t, y)) x) :
    navierStokesResidual ν (v - u) (q - p) t x =
      navierStokesResidual ν v q t x - navierStokesResidual ν u p t x -
        spatialDerivative u t x ((v - u) (t, x)) - spatialDerivative (v - u) t x (u (t, x)) := by
  have h := ResidualLine.residual_add ν hu (hv.sub hu) hp (π := q - p) (hq.sub hp)
  rw [add_sub_cancel, add_sub_cancel] at h
  rw [h]
  unfold navierStokesResidual ResidualLine.linearized
  abel

/-- **The energy balance of the difference of two flows.** Let `(u, p)` and `(v, q)` be smooth on
the slab `[0, T] × ℝ³`, with the space slices of `u` and `v` at the times of `[0, T]` supported in
one compact set `K`. Let `0 < t < T`, let `u` and `v` be divergence free at the time `t`, and let
`d (t, ·)` be continuous and equal to the difference of the residuals of `(v, q)` and `(u, p)` at
the time `t`. Then the squared `L²` norm of `w = v - u` has at `t` the derivative
`-2 ν ∑ᵢ ∫ ‖∂ᵢw‖² + 2 ∫ ⟨w, d⟩ - 2 ∫ ⟨w, (∇u) w⟩`. For every real `ν`; nothing is assumed on the
supports of the pressures. -/
theorem hasDerivAt_l2Sq_sub {ν T t : ℝ} {u v d : VelocityField} {p q : PressureField}
    {K : Set Space} (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab 0 T)) (hp : ContDiffOn ℝ ∞ p (slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (slab 0 T)) (hq : ContDiffOn ℝ ∞ q (slab 0 T))
    (hsu : ∀ r ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ u (r, x)) ⊆ K)
    (hsv : ∀ r ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ v (r, x)) ⊆ K)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hdu : ∀ x : Space, spatialDivergence u t x = 0)
    (hdv : ∀ x : Space, spatialDivergence v t x = 0)
    (hd : Continuous (fun x : Space ↦ d (t, x)))
    (hNS : ∀ x : Space,
      navierStokesResidual ν v q t x - navierStokesResidual ν u p t x = d (t, x)) :
    HasDerivAt (l2Sq (v - u))
      (-2 * ν * dissipation (v - u) t + 2 * (∫ x : Space, ⟪(v - u) (t, x), d (t, x)⟫_ℝ) -
        2 * ∫ x : Space, ⟪(v - u) (t, x), spatialDerivative u t x ((v - u) (t, x))⟫_ℝ) t := by
  have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have hus := hu.contDiff_prodMk_right ht'
  have hvs := hv.contDiff_prodMk_right ht'
  have hws : ContDiff ℝ ∞ (fun x : Space ↦ (v - u) (t, x)) := hvs.sub hus
  have hsw : ∀ r ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ (v - u) (r, x)) ⊆ K := fun r hr ↦
    (tsupport_sub _ _).trans (union_subset (hsv r hr) (hsu r hr))
  have hcw := slice_compact hK (hsw t ht')
  have hS : Continuous (fun x : Space ↦ spatialDerivative u t x ((v - u) (t, x))) :=
    ((hus.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hws).continuous
  have hA : Continuous (fun x : Space ↦ spatialDerivative (v - u) t x (u (t, x))) :=
    ((hws.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hus).continuous
  have hdw : ∀ x : Space, spatialDivergence (v - u) t x = 0 := fun x ↦ by
    rw [spatialDivergence_sub hvs hus, hdv x, hdu x, sub_self]
  -- The equation of the difference: its force is `d - (∇u) w - (∇w) u`.
  have hNSw : ∀ x : Space, navierStokesResidual ν (v - u) (q - p) t x =
      d (t, x) - spatialDerivative u t x ((v - u) (t, x)) -
        spatialDerivative (v - u) t x (u (t, x)) := fun x ↦ by
    rw [residual_diff ⟨time_differentiable_at_interior hu ht x, hus.contDiffAt.of_le (by simp)⟩
      ⟨time_differentiable_at_interior hv ht x, hvs.contDiffAt.of_le (by simp)⟩
      ((hp.contDiff_prodMk_right ht').differentiable (by simp) x)
      ((hq.contDiff_prodMk_right ht').differentiable (by simp) x), hNS x]
  -- The energy balance of one flow, applied to the difference.
  have key := hasDerivAt_energy_balance_viscosity (u := v - u) (p := q - p)
    (f := fun z : SpaceTime ↦ d z - spatialDerivative u z.1 z.2 ((v - u) z) -
      spatialDerivative (v - u) z.1 z.2 (u z)) hK (hv.sub hu) (hq.sub hp)
    ((hd.sub hS).sub hA) hsw ht hdw hNSw
  have hi1 : Integrable (fun x : Space ↦ ⟪(v - u) (t, x), d (t, x)⟫_ℝ) :=
    integrable_inner_left hws.continuous hd hcw
  have hi2 : Integrable (fun x : Space ↦
      ⟪(v - u) (t, x), spatialDerivative u t x ((v - u) (t, x))⟫_ℝ) :=
    integrable_inner_left hws.continuous hS hcw
  have hi3 : Integrable (fun x : Space ↦
      ⟪(v - u) (t, x), spatialDerivative (v - u) t x (u (t, x))⟫_ℝ) :=
    integrable_inner_left hws.continuous hA hcw
  -- The transport term is `½ ∫ D|w|² · u`, which vanishes because `u` is divergence free.
  have htransport :
      (∫ x : Space, ⟪(v - u) (t, x), spatialDerivative (v - u) t x (u (t, x))⟫_ℝ) = 0 := by
    have h1 := integral_fderiv_apply (hws.norm_sq ℝ) hus (slice_compact hK (hsu t ht'))
    have hfun : (fun x : Space ↦ fderiv ℝ (fun y ↦ ‖(v - u) (t, y)‖ ^ 2) x (u (t, x))) =
        (fun x ↦ 2 * ⟪(v - u) (t, x), spatialDerivative (v - u) t x (u (t, x))⟫_ℝ) :=
      funext fun x ↦ fderiv_normsq hws x _
    have hz : ∀ x : Space, (∑ i : Fin 3, ∂[i] (fun y ↦ u (t, y)) x i) = 0 := hdu
    rw [hfun, integral_const_mul] at h1
    simp only [hz, mul_zero, integral_zero, neg_zero] at h1
    linarith
  have hi12 : Integrable (fun x : Space ↦ ⟪(v - u) (t, x), d (t, x)⟫_ℝ -
      ⟪(v - u) (t, x), spatialDerivative u t x ((v - u) (t, x))⟫_ℝ) := hi1.sub hi2
  have hsplit : (∫ x : Space, ⟪(v - u) (t, x),
      d (t, x) - spatialDerivative u t x ((v - u) (t, x)) -
        spatialDerivative (v - u) t x (u (t, x))⟫_ℝ) =
      (∫ x : Space, ⟪(v - u) (t, x), d (t, x)⟫_ℝ) -
        ∫ x : Space, ⟪(v - u) (t, x), spatialDerivative u t x ((v - u) (t, x))⟫_ℝ := by
    simp only [inner_sub_right]
    rw [integral_sub hi12 hi3, integral_sub hi1 hi2, htransport, sub_zero]
  refine key.congr_deriv ?_
  change -2 * ν * dissipation (v - u) t + 2 * (∫ x : Space, ⟪(v - u) (t, x),
      d (t, x) - spatialDerivative u t x ((v - u) (t, x)) -
        spatialDerivative (v - u) t x (u (t, x))⟫_ℝ) = _
  rw [hsplit]
  ring

/-! ## The estimate -/

/-- **The energy estimate for the difference of two flows.** Let `ν ≥ 0`. Let `(u, p)` and
`(v, q)` be smooth on the slab `[0, T] × ℝ³` and divergence free at the times of `(0, T)`, with
the space slices of `u` and `v` at the times of `[0, T]` supported in one compact set `K`. Let `d`
be continuous on the slab, with space slices supported in `K`, and equal to the difference of the
residuals of `(v, q)` and `(u, p)` at the times of `(0, T)`. Let `γ ≥ 0` be continuous on `[0, T]`
with `-⟨ξ, (∇u) ξ⟩ ≤ γ t ‖ξ‖²` for all vectors `ξ`, at all points and all times of `(0, T)`. Then
for every `t` in `[0, T]`, with `w = v - u`,

`√(‖w(t)‖₂² + 2 ν ∫₀ᵗ ∑ᵢ ‖∂ᵢw(s)‖₂² ds) ≤ (‖w(0)‖₂ + ∫₀ᵗ ‖d(s)‖₂ ds) * exp (∫₀ᵗ γ)`.

The sum `∑ᵢ ‖∂ᵢw(s)‖₂²` is `NavierStokesR3.CompactEnergy.dissipation w s`. Nothing is assumed on
the supports of the pressures. With `u = 0`, `p = 0`, `γ = 0` and a flow `v` from rest the
inequality is that of Lemma 10.4 for one flow
(`NavierStokesR3.ProblemStatement.CandidateProperties.sqrt_energy_le_cumulativeForceNorm`).

Why it matters: this is the general form of the estimate. Every other estimate of this module
is a case of it, and it also bounds the dissipation of the difference.
Proof idea: the energy balance of the difference (`hasDerivAt_l2Sq_sub`), the Cauchy-Schwarz
inequality for the work of `d` and the bound for the quadratic form of `∇u` give a differential
inequality for `‖w‖₂² + 2 ν ∫ ∑ᵢ ‖∂ᵢw‖₂²`, which `sqrt_le_of_deriv_le` integrates. -/
theorem sqrt_energy_sub_le {ν T : ℝ} {γ : ℝ → ℝ} {u v d : VelocityField}
    {p q : PressureField} {K : Set Space} (hν : 0 ≤ ν) (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab 0 T)) (hp : ContDiffOn ℝ ∞ p (slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (slab 0 T)) (hq : ContDiffOn ℝ ∞ q (slab 0 T))
    (hsu : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ u (t, x)) ⊆ K)
    (hsv : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ v (t, x)) ⊆ K)
    (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, spatialDivergence v t x = 0)
    (hd : ContinuousOn d (slab 0 T))
    (hsd : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ d (t, x)) ⊆ K)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space,
      navierStokesResidual ν v q t x - navierStokesResidual ν u p t x = d (t, x))
    (hγ : ContinuousOn γ (Icc (0 : ℝ) T)) (hγ0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ γ t)
    (hG : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ξ : Space,
      -⟪ξ, spatialDerivative u t x ξ⟫_ℝ ≤ γ t * ‖ξ‖ ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T,
      Real.sqrt (l2Sq (v - u) t + 2 * ν * ∫ s in (0 : ℝ)..t, dissipation (v - u) s) ≤
        (l2Norm (v - u) 0 + ∫ s in (0 : ℝ)..t, l2Norm d s) *
          Real.exp (∫ s in (0 : ℝ)..t, γ s) := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
  have hsubo : Ioo (0 : ℝ) t ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo_right ht.2
  have hsw : ∀ r ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ (v - u) (r, x)) ⊆ K := fun r hr ↦
    (tsupport_sub _ _).trans (union_subset (hsv r hr) (hsu r hr))
  have hEc : ContinuousOn (l2Sq (v - u)) (Icc (0 : ℝ) T) :=
    l2Sq_continuousOn hK (hv.sub hu) hsw
  have hqc : ContinuousOn (l2Norm d) (Icc (0 : ℝ) T) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    apply CompactTimeIntegral.continuousOn_integral (F := fun z : SpaceTime ↦ ‖d z‖ ^ 2) hK
      (hd.norm.pow 2)
    intro r hr x hx
    rw [zero_outside (hsd r hr) hx]
    simp
  -- The primitive `P` of the dissipation of the difference.
  have hDc : ContinuousOn (dissipation (v - u)) (Icc (0 : ℝ) T) :=
    dissipation_continuousOn hK (hv.sub hu) hsw
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun r ↦ ∫ s in (0 : ℝ)..r, dissipation (v - u) s :=
    ⟨_, rfl⟩
  have hP0 : P 0 = 0 := by rw [hP]; exact intervalIntegral.integral_same
  have hPc : ContinuousOn P (Icc (0 : ℝ) t) := by
    have hi : IntegrableOn (dissipation (v - u)) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact (hDc.mono hsub).integrableOn_Icc
    rw [hP]
    simpa only [uIcc_of_le ht.1] using intervalIntegral.continuousOn_primitive_interval hi
  have hPd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) t) : HasDerivAt P (dissipation (v - u) r) r := by
    rw [hP]
    exact intervalIntegral.integral_hasDerivAt_right
      ((hDc.mono (Icc_subset_Icc_right (hr.2.le.trans ht.2))).intervalIntegrable_of_Icc hr.1.le)
      ((hDc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r (hsubo hr))
      (hDc.continuousAt (Icc_mem_nhds (hsubo hr).1 (hsubo hr).2))
  have hPn (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) : 0 ≤ 2 * ν * P r := by
    rw [hP]
    exact mul_nonneg (mul_nonneg zero_le_two hν)
      (intervalIntegral.integral_nonneg hr.1 fun s _ ↦ dissipation_nonneg _ s)
  -- The differential inequality for `‖w‖₂² + 2 ν P`.
  have hb : ∀ r ∈ Ioo (0 : ℝ) t,
      -2 * ν * dissipation (v - u) r + 2 * (∫ x : Space, ⟪(v - u) (r, x), d (r, x)⟫_ℝ) -
          2 * (∫ x : Space, ⟪(v - u) (r, x), spatialDerivative u r x ((v - u) (r, x))⟫_ℝ) +
          2 * ν * dissipation (v - u) r ≤
        2 * γ r * (l2Sq (v - u) r + 2 * ν * P r) +
          2 * Real.sqrt (l2Sq (v - u) r + 2 * ν * P r) * l2Norm d r := by
    intro r hr
    have hrT := hsubo hr
    have hr' : r ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hrT
    have hus := hu.contDiff_prodMk_right hr'
    have hws : ContDiff ℝ ∞ (fun x : Space ↦ (v - u) (r, x)) :=
      (hv.contDiff_prodMk_right hr').sub hus
    have hds := Core.ParameterIntegral.continuous_slice hd hr'
    have hcw := slice_compact hK (hsw r hr')
    have hwork := work_le_sqrt_l2Sq (u := v - u) (f := d) (t := r) hws.continuous hds hcw
      (integrable_norm_sq hds (slice_compact hK (hsd r hr')))
    have hS : Continuous (fun x : Space ↦ spatialDerivative u r x ((v - u) (r, x))) :=
      ((hus.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply hws).continuous
    have hstretch :
        -(∫ x : Space, ⟪(v - u) (r, x), spatialDerivative u r x ((v - u) (r, x))⟫_ℝ) ≤
          γ r * l2Sq (v - u) r := by
      rw [← integral_neg]
      change _ ≤ γ r * ∫ x : Space, ‖(v - u) (r, x)‖ ^ 2
      rw [← integral_const_mul]
      exact integral_mono (integrable_inner_left hws.continuous hS hcw).neg
        ((integrable_norm_sq hws.continuous hcw).const_mul _) fun x ↦ hG r hrT x _
    have hEF : l2Sq (v - u) r ≤ l2Sq (v - u) r + 2 * ν * P r :=
      le_add_of_nonneg_right (hPn r (Ioo_subset_Icc_self hr))
    have a1 := mul_le_mul_of_nonneg_left hEF (hγ0 r hr')
    have a2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEF)
      (Real.sqrt_nonneg (l2Sq d r))
    change _ ≤ 2 * γ r * (l2Sq (v - u) r + 2 * ν * P r) +
      2 * Real.sqrt (l2Sq (v - u) r + 2 * ν * P r) * Real.sqrt (l2Sq d r)
    linarith
  -- The scalar lemma for `‖w‖₂² + 2 ν P`.
  have key := sqrt_le_of_deriv_le (E := fun r ↦ l2Sq (v - u) r + 2 * ν * P r)
    (q := l2Norm d) (γ := γ)
    (E' := fun r ↦ -2 * ν * dissipation (v - u) r +
      2 * (∫ x : Space, ⟪(v - u) (r, x), d (r, x)⟫_ℝ) -
      2 * (∫ x : Space, ⟪(v - u) (r, x), spatialDerivative u r x ((v - u) (r, x))⟫_ℝ) +
      2 * ν * dissipation (v - u) r)
    ht.1 ((hEc.mono hsub).add (continuousOn_const.mul hPc))
    (fun r hr ↦ add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (hPn r hr)) (hqc.mono hsub)
    (fun r _ ↦ l2Norm_nonneg d r) (hγ.mono hsub) (fun r hr ↦ hγ0 r (hsub hr))
    (fun r hr ↦ (hasDerivAt_l2Sq_sub hK hu hp hv hq hsu hsv (hsubo hr) (hdu r (hsubo hr))
      (hdv r (hsubo hr))
      (Core.ParameterIntegral.continuous_slice hd (Ioo_subset_Icc_self (hsubo hr)))
      (hNS r (hsubo hr))).add ((hPd r hr).const_mul (2 * ν))) hb
  rw [hP0, mul_zero, add_zero, hP] at key
  exact key

/-- **Dependence on the force, with a rate that depends on time.** Let `ν ≥ 0`. Let `(u, p)` and
`(v, q)` be smooth on the slab `[0, T] × ℝ³` and divergence free at the times of `(0, T)`, with
the space slices of `u` and `v` at the times of `[0, T]` supported in one compact set `K`. Let `d`
be continuous on the slab, with space slices supported in `K`, and equal to the difference of the
residuals of `(v, q)` and `(u, p)` at the times of `(0, T)`. Let `γ ≥ 0` be continuous on `[0, T]`
with `-⟨ξ, (∇u) ξ⟩ ≤ γ t ‖ξ‖²` for all vectors `ξ`, at all points and all times of `(0, T)`. Then
for every `t` in `[0, T]`

`‖(v - u)(t)‖₂ ≤ (‖(v - u)(0)‖₂ + ∫₀ᵗ ‖d(s)‖₂ ds) * exp (∫₀ᵗ γ)`.

No support condition on the pressures is assumed; the hypotheses imply that the gradient of
`q - p` vanishes outside `K` at the times of `(0, T)`. This is `sqrt_energy_sub_le` without the
dissipation term.

Why it matters: the rate may depend on time, and only a lower bound for the quadratic form of
`∇u` is needed, not a bound for its norm. -/
theorem l2Norm_sub_le_of_compression {ν T : ℝ} {γ : ℝ → ℝ} {u v d : VelocityField}
    {p q : PressureField} {K : Set Space} (hν : 0 ≤ ν) (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab 0 T)) (hp : ContDiffOn ℝ ∞ p (slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (slab 0 T)) (hq : ContDiffOn ℝ ∞ q (slab 0 T))
    (hsu : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ u (t, x)) ⊆ K)
    (hsv : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ v (t, x)) ⊆ K)
    (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, spatialDivergence v t x = 0)
    (hd : ContinuousOn d (slab 0 T))
    (hsd : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ d (t, x)) ⊆ K)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space,
      navierStokesResidual ν v q t x - navierStokesResidual ν u p t x = d (t, x))
    (hγ : ContinuousOn γ (Icc (0 : ℝ) T)) (hγ0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ γ t)
    (hG : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ξ : Space,
      -⟪ξ, spatialDerivative u t x ξ⟫_ℝ ≤ γ t * ‖ξ‖ ^ 2) :
    ∀ t ∈ Icc (0 : ℝ) T, l2Norm (v - u) t ≤
      (l2Norm (v - u) 0 + ∫ s in (0 : ℝ)..t, l2Norm d s) *
        Real.exp (∫ s in (0 : ℝ)..t, γ s) := by
  intro t ht
  refine le_trans (Real.sqrt_le_sqrt ?_)
    (sqrt_energy_sub_le hν hK hu hp hv hq hsu hsv hdu hdv hd hsd hNS hγ hγ0 hG t ht)
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two hν)
    (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ dissipation_nonneg _ s))

/-- **Dependence of a flow with compact support in space on its force.** Let `ν ≥ 0`. Let
`(u, p)` and `(v, q)` be smooth on the slab `[0, T] × ℝ³` and divergence free at the times of
`(0, T)`, with the space slices of `u` and `v` at the times of `[0, T]` supported in one compact
set `K`. Let the forces `f`, `g` be continuous on the slab and equal to the residuals of `(u, p)`
and `(v, q)` at the times of `(0, T)`, with the space slices of `g - f` supported in `K`. Let `G`
bound the operator norm of the space derivative of `u` on the slab. Then for every `t` in `[0, T]`

`‖(v - u)(t)‖₂ ≤ (‖(v - u)(0)‖₂ + ∫₀ᵗ ‖g(s) - f(s)‖₂ ds) * exp (G t)`.

No support condition on the pressures is assumed; the hypotheses imply that the gradient of
`q - p` vanishes outside `K` at the times of `(0, T)`. This is `l2Norm_sub_le_of_compression`
with the constant rate `G`.

Why it matters: this is the estimate in its classical form. The distance of two flows is at
most the distance of the data plus the accumulated distance of the forces, times `exp (G t)`. -/
theorem l2Norm_sub_le {ν T G : ℝ} {u v f g : VelocityField} {p q : PressureField}
    {K : Set Space} (hν : 0 ≤ ν) (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab 0 T)) (hp : ContDiffOn ℝ ∞ p (slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (slab 0 T)) (hq : ContDiffOn ℝ ∞ q (slab 0 T))
    (hsu : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ u (t, x)) ⊆ K)
    (hsv : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ v (t, x)) ⊆ K)
    (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, spatialDivergence v t x = 0)
    (hf : ContinuousOn f (slab 0 T)) (hg : ContinuousOn g (slab 0 T))
    (hsd : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ g (t, x) - f (t, x)) ⊆ K)
    (hNSu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, navierStokesResidual ν u p t x = f (t, x))
    (hNSv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, navierStokesResidual ν v q t x = g (t, x))
    (hG : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, ‖spatialDerivative u t x‖ ≤ G) :
    ∀ t ∈ Icc (0 : ℝ) T, l2Norm (v - u) t ≤
      (l2Norm (v - u) 0 + ∫ s in (0 : ℝ)..t, l2Norm (g - f) s) * Real.exp (G * t) := by
  intro t ht
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG t ht 0)
  have h := l2Norm_sub_le_of_compression (γ := fun _ ↦ G) (d := g - f) hν hK hu hp hv hq hsu
    hsv hdu hdv (hg.sub hf) hsd (fun r hr x ↦ by rw [hNSv r hr x, hNSu r hr x]; rfl)
    continuousOn_const (fun _ _ ↦ hG0)
    (fun r hr x ξ ↦ nonlinear_energy_bound _ _ (hG r (Ioo_subset_Icc_self hr) x)) t ht
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t G] at h

/-- **Uniqueness in the class of flows with compact support in space, for `ν ≥ 0`.** Let
`(u, p)` and `(v, q)` be smooth on the slab `[0, T] × ℝ³` and divergence free at the times of
`(0, T)`, with the space slices of `u` and `v` at the times of `[0, T]` supported in one compact
set. If the two flows have the same residual at viscosity `ν ≥ 0` at the times of `(0, T)` and
the same velocity at time `0`, then `u = v` on the slab. For `ν > 0`,
`NavierStokesR3.Reduction.eq_on_Icc` is stronger: there `v` needs bounded energy only, not
compact support. The case `ν = 0` is not covered by that lemma.

Why it matters: a flow of this class is determined by its residual and its datum, also at
viscosity zero. So an unchanged force gives an unchanged flow in the class.
Proof idea: `l2Norm_sub_le_of_compression` with equal residuals and equal data gives
`‖(v - u)(t)‖₂ = 0`, and a continuous field with zero `L²` norm vanishes. -/
@[answers perturbation : all]
theorem eq_of_residual_eq {ν T : ℝ} {u v : VelocityField} {p q : PressureField} {K : Set Space}
    (hν : 0 ≤ ν) (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab 0 T)) (hp : ContDiffOn ℝ ∞ p (slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (slab 0 T)) (hq : ContDiffOn ℝ ∞ q (slab 0 T))
    (hsu : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ u (t, x)) ⊆ K)
    (hsv : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ v (t, x)) ⊆ K)
    (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space,
      navierStokesResidual ν u p t x = navierStokesResidual ν v q t x)
    (h0 : ∀ x : Space, u (0, x) = v (0, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, u (t, x) = v (t, x) := by
  intro t ht x
  rcases (ht.1.trans ht.2).eq_or_lt with hT | hT
  · rw [le_antisymm (ht.2.trans hT.symm.le) ht.1]
    exact h0 x
  obtain ⟨G, hG0, hG⟩ := CompactComparisonBounds.exists_gradient_bound hT hu hK hsu
  have h := l2Norm_sub_le_of_compression (γ := fun _ ↦ G) (d := 0) hν hK hu hp hv hq hsu hsv
    hdu hdv continuousOn_const (fun r _ ↦ by simp [tsupport])
    (fun r hr x ↦ by rw [hNS r hr x, sub_self]; rfl) continuousOn_const (fun _ _ ↦ hG0)
    (fun r hr x ξ ↦ nonlinear_energy_bound _ _ (hG r (Ioo_subset_Icc_self hr) x)) t ht
  have hz0 : l2Norm (v - u) 0 = 0 := by simp [l2Norm, l2Sq, h0]
  have hzd : ∀ s : ℝ, l2Norm (0 : VelocityField) s = 0 := fun s ↦ by simp [l2Norm, l2Sq]
  simp only [hz0, hzd, intervalIntegral.integral_zero, add_zero, zero_mul] at h
  have hsq : l2Sq (v - u) t ≤ 0 :=
    Real.sqrt_eq_zero'.1 (le_antisymm h (Real.sqrt_nonneg _))
  by_contra hne
  have hx : (v - u) (t, x) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hws : ContDiff ℝ ∞ (fun y : Space ↦ (v - u) (t, y)) :=
    (hv.contDiff_prodMk_right ht).sub (hu.contDiff_prodMk_right ht)
  have hcw : HasCompactSupport (fun y : Space ↦ (v - u) (t, y)) :=
    slice_compact hK ((tsupport_sub _ _).trans (union_subset (hsv t ht) (hsu t ht)))
  have hpos : 0 < ∫ y : Space, ‖(v - u) (t, y)‖ ^ 2 :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x)
      (hws.continuous.norm.pow 2) (compact_norm_sq hcw) (fun _ ↦ sq_nonneg _)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  exact (not_lt_of_ge hsq) hpos

/-! ## Flows with compact support in space on a time slab -/

variable {ν T G : ℝ} {u v f g : VelocityField} {p q : PressureField} {K K' : Set Space}

/-- A smooth flow with compact support in space on the time slab `[0, T]`: the fields `(u, p)` are
smooth on `[0, T] × ℝ³`, the force `f` is continuous there, the space slices of `u` and `f` at
the times of `[0, T]` are supported in the compact set `K`, and at the times of `(0, T)` the
velocity is divergence free and solves the Navier-Stokes equations at viscosity `ν` with the
force `f`. No support condition on the pressure is assumed; the fields `velocity_support`,
`force_support` and `navier_stokes` imply that the gradient of the pressure vanishes outside `K`
at the times of `(0, T)`. Nothing is assumed on the velocity at time `0`. A flow with
`NavierStokesR3.BlowupAt ν T₁` is an instance on every slab with `T < T₁`
(`compactFlow_of_blowupAt`). -/
structure CompactFlow (ν T : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField)
    (K : Set Space) : Prop where
  /-- The set `K` is compact. -/
  support_compact : IsCompact K
  /-- The velocity is smooth on the slab `[0, T] × ℝ³`. -/
  velocity_smooth : ContDiffOn ℝ ∞ u (slab 0 T)
  /-- The pressure is smooth on the slab `[0, T] × ℝ³`. -/
  pressure_smooth : ContDiffOn ℝ ∞ p (slab 0 T)
  /-- The force is continuous on the slab `[0, T] × ℝ³`. -/
  force_continuous : ContinuousOn f (slab 0 T)
  /-- The space slices of the velocity at the times of `[0, T]` are supported in `K`. -/
  velocity_support : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ u (t, x)) ⊆ K
  /-- The space slices of the force at the times of `[0, T]` are supported in `K`. -/
  force_support : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ f (t, x)) ⊆ K
  /-- The velocity is divergence free at the times of `(0, T)`. -/
  divergence_free : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, spatialDivergence u t x = 0
  /-- At the times of `(0, T)` the Navier-Stokes residual at viscosity `ν` is the force. -/
  navier_stokes : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, navierStokesResidual ν u p t x = f (t, x)

/-- The common part of `compactFlow_of_blowupAt` and `compactFlow_of_restFlow`: fields that are
smooth on a set `D` of space-time that contains the slab `[0, T] × ℝ³`, with the velocity slices
in the compact set `K`, a continuous force of compact support, and the equations at the times of
`(0, T)`, form a `CompactFlow` with the compact set `K ∪ π (tsupport f)`. -/
private theorem compactFlow_of_subset {D : Set SpaceTime} (hsub : slab 0 T ⊆ D)
    (hK : IsCompact K) (hu : ContDiffOn ℝ ∞ u D) (hp : ContDiffOn ℝ ∞ p D)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ u (t, x)) ⊆ K)
    (hdiv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, spatialDivergence u t x = 0)
    (hns : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, navierStokesResidual ν u p t x = f (t, x)) :
    CompactFlow ν T u p f (K ∪ Prod.snd '' tsupport f) := by
  have hKf : IsCompact (Prod.snd '' tsupport f) := hfc.isCompact.image continuous_snd
  have hfs (t : ℝ) : tsupport (fun x : Space ↦ f (t, x)) ⊆ Prod.snd '' tsupport f :=
    closure_minimal (fun x hx ↦ ⟨(t, x), subset_tsupport f hx, rfl⟩) hKf.isClosed
  exact
    { support_compact := hK.union hKf
      velocity_smooth := hu.mono hsub
      pressure_smooth := hp.mono hsub
      force_continuous := hf.continuousOn
      velocity_support := fun t ht ↦ (hsupp t ht).trans subset_union_left
      force_support := fun t _ ↦ (hfs t).trans subset_union_right
      divergence_free := hdiv
      navier_stokes := hns }

/-- A flow with `BlowupAt ν T₁` for the force `f` and the compact set `K` is a `CompactFlow` on
every slab `[0, T]` with `T < T₁`, with the compact set `K ∪ π (tsupport f)`, where `π` is the
projection of space-time to space. For `T₁ = 1` these are the flows with the properties of
Theorem 1.1 (`NavierStokesR3.blowupAt_one_iff`).

Why it matters: the estimates of this module apply to every flow with blowup, on every slab
that ends before the singular time.
Proof idea: the properties of `BlowupAt` on `[0, T₁)` restrict to the slab. The force is
continuous with compact support, so its slices lie in the projection of its support. -/
theorem compactFlow_of_blowupAt {T₁ : ℝ} (h : BlowupAt ν T₁ u p f K) (hT : T < T₁) :
    CompactFlow ν T u p f (K ∪ Prod.snd '' tsupport f) :=
  compactFlow_of_subset (D := Ico (0 : ℝ) T₁ ×ˢ (univ : Set Space))
    (fun _ hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt hT⟩, hz.2⟩) h.support_compact
    h.velocity_smooth h.pressure_smooth h.force_smooth.continuous h.force_support.1
    (fun t ht ↦ h.velocity_support t ⟨ht.1, ht.2.trans_lt hT⟩)
    (fun t ht x ↦ h.divergence_free t ⟨ht.1.le, ht.2.trans hT⟩ x)
    (fun t ht x ↦ h.navier_stokes t ⟨ht.1, ht.2.trans hT⟩ x)

/-- **A flow from rest of the folder `NavierStokes/Regularity` is a `CompactFlow` before time
one.** If `(u, p, f, K)` has `NavierStokesR3.Regularity.RestFlow ν` (a smooth flow from rest on
`[0, 1)` with velocity slices in the compact set `K` and a smooth force of compact support) and
`T < 1`, then `(u, p, f)` is a `CompactFlow` on the slab `[0, T]`, with the compact set
`K ∪ π (tsupport f)`, `π` the projection to space. So for `ν ≥ 0` and `0 < T < 1` the
comparison estimates of this file apply to two flows of that class; with the first flow
identically zero they give the energy inequality from rest
`NavierStokesR3.Regularity.RestFlow.energy_dissipation_le` for the second flow (on paper; this
file has no lemma that derives one from the other). -/
theorem compactFlow_of_restFlow (h : Regularity.RestFlow ν u p f K) (hT : T < 1) :
    CompactFlow ν T u p f (K ∪ Prod.snd '' tsupport f) :=
  compactFlow_of_subset (D := preSingularDomain)
    (fun _ hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt hT⟩, hz.2⟩) h.support_compact
    h.velocity_smooth h.pressure_smooth h.force_smooth.continuous h.force_support
    (fun t ht ↦ h.velocity_support t ⟨ht.1, ht.2.trans_lt hT⟩)
    (fun t ht x ↦ h.divergence_free t ⟨ht.1.le, ht.2.trans hT⟩ x)
    (fun t ht x ↦ h.navier_stokes t ⟨ht.1, ht.2.trans hT⟩ x)

/-- **The class of `Superposition` is contained in the class of the folder
`NavierStokes/Regularity`.** A `Superposition.FlowBeforeOne` (the clauses of Theorem 1.1 without
the unbounded speed) is a `NavierStokesR3.Regularity.RestFlow`: the second class does not ask
for the support of the pressure, for the support of the force in positive time or for the
energy bound. -/
theorem restFlow_of_flowBeforeOne (h : Superposition.FlowBeforeOne ν u p f K) :
    Regularity.RestFlow ν u p f K where
  velocity_smooth := h.velocity_smooth
  pressure_smooth := h.pressure_smooth
  support_compact := h.support_compact
  velocity_support := h.velocity_support
  force_smooth := h.force_smooth
  force_support := h.force_support.1
  zero_initial_velocity := h.zero_initial_velocity
  divergence_free := h.divergence_free
  navier_stokes := h.navier_stokes

/-- **Dependence on the force, for two flows with compact support in space.** Let `ν ≥ 0`, let
`(u, p)` with the force `f` and `(v, q)` with the force `g` be `CompactFlow`s on the slab
`[0, T]`, and let `G` bound the operator norm of the space derivative of `u` on the slab. Then
for every `t` in `[0, T]`

`‖(v - u)(t)‖₂ ≤ (‖(v - u)(0)‖₂ + ∫₀ᵗ ‖g(s) - f(s)‖₂ ds) * exp (G t)`.

Why it matters: it is the estimate for the class `CompactFlow`. The two flows may have
different compact sets.
Proof idea: `l2Norm_sub_le` for the fields of the two flows, with the union of the two compact
sets. -/
theorem CompactFlow.l2Norm_sub_le (hν : 0 ≤ ν) (hu : CompactFlow ν T u p f K)
    (hv : CompactFlow ν T v q g K')
    (hG : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, ‖spatialDerivative u t x‖ ≤ G) :
    ∀ t ∈ Icc (0 : ℝ) T, l2Norm (v - u) t ≤
      (l2Norm (v - u) 0 + ∫ s in (0 : ℝ)..t, l2Norm (g - f) s) * Real.exp (G * t) :=
  Dependence.l2Norm_sub_le hν (hu.support_compact.union hv.support_compact) hu.velocity_smooth
    hu.pressure_smooth hv.velocity_smooth hv.pressure_smooth
    (fun t ht ↦ (hu.velocity_support t ht).trans subset_union_left)
    (fun t ht ↦ (hv.velocity_support t ht).trans subset_union_right)
    hu.divergence_free hv.divergence_free hu.force_continuous hv.force_continuous
    (fun t ht ↦ (tsupport_sub _ _).trans (union_subset
      ((hv.force_support t ht).trans subset_union_right)
      ((hu.force_support t ht).trans subset_union_left)))
    hu.navier_stokes hv.navier_stokes hG

/-- **Uniqueness for two flows with compact support in space.** Let `ν ≥ 0` and let `(u, p)` with
the force `f` and `(v, q)` with the force `g` be `CompactFlow`s on the slab `[0, T]`. If `f = g`
at the times of `(0, T)` and `u = v` at time `0`, then `u = v` on the slab. This is
`eq_of_residual_eq`.

Why it matters: it is uniqueness in terms of the forces. `exists_later_ne` uses it to show that
a flow and its time shift have different forces. -/
theorem CompactFlow.eq_of_force_eq (hν : 0 ≤ ν) (hu : CompactFlow ν T u p f K)
    (hv : CompactFlow ν T v q g K')
    (hfg : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : Space, f (t, x) = g (t, x))
    (h0 : ∀ x : Space, u (0, x) = v (0, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, u (t, x) = v (t, x) :=
  eq_of_residual_eq hν (hu.support_compact.union hv.support_compact) hu.velocity_smooth
    hu.pressure_smooth hv.velocity_smooth hv.pressure_smooth
    (fun t ht ↦ (hu.velocity_support t ht).trans subset_union_left)
    (fun t ht ↦ (hv.velocity_support t ht).trans subset_union_right)
    hu.divergence_free hv.divergence_free
    (fun t ht x ↦ by rw [hu.navier_stokes t ht x, hv.navier_stokes t ht x, hfg t ht x]) h0

/-- **One rate for all competitors.** Let `ν ≥ 0`, `T > 0` and let `(u, p)` with the force `f` be
a `CompactFlow` on the slab `[0, T]`. Then there is `G ≥ 0`, a bound for the operator norm of the
space derivative of `u` on the slab, such that for every `CompactFlow` `(v, q)` with a force `g`
on the same slab and every `t` in `[0, T]`

`‖(v - u)(t)‖₂ ≤ (‖(v - u)(0)‖₂ + ∫₀ᵗ ‖g(s) - f(s)‖₂ ds) * exp (G t)`.

The number `G` depends on `u` and `T` only. It is not computed.

Why it matters: one rate serves all competing flows, so the estimate is uniform in the changed
force and the changed datum.
Proof idea: the gradient of `u` is bounded on the slab
(`NavierStokesR3.CompactComparisonBounds.exists_gradient_bound`); then
`CompactFlow.l2Norm_sub_le`. -/
theorem CompactFlow.exists_rate (hν : 0 ≤ ν) (hT : 0 < T) (hu : CompactFlow ν T u p f K) :
    ∃ G : ℝ, 0 ≤ G ∧ (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, ‖spatialDerivative u t x‖ ≤ G) ∧
      ∀ (v g : VelocityField) (q : PressureField) (K' : Set Space), CompactFlow ν T v q g K' →
        ∀ t ∈ Icc (0 : ℝ) T, l2Norm (v - u) t ≤
          (l2Norm (v - u) 0 + ∫ s in (0 : ℝ)..t, l2Norm (g - f) s) * Real.exp (G * t) := by
  obtain ⟨G, hG0, hG⟩ := CompactComparisonBounds.exists_gradient_bound hT hu.velocity_smooth
    hu.support_compact hu.velocity_support
  exact ⟨G, hG0, hG, fun v g q K' hv ↦ hu.l2Norm_sub_le hν hv hG⟩

/-! ## The rate `sup ‖∇u‖` -/

/-- The supremum over space of the operator norm of the space derivative of the velocity `u` at
the time `t`. It is the supremum of a bounded function for a field that is smooth on a slab
`[0, T] × ℝ³`, `T > 0`, with space slices supported in one compact set, at the times of `[0, T]`
(`norm_spatialDerivative_le_gradientSup`). At a time at which the function is not bounded the
value is `0`, by the convention of the supremum of real numbers; no statement uses such a time. -/
def gradientSup (u : VelocityField) (t : ℝ) : ℝ :=
  ⨆ x : Space, ‖spatialDerivative u t x‖

/-- Let `u` be smooth on the slab `[0, T] × ℝ³`, `T > 0`, with space slices at the times of
`[0, T]` supported in one compact set. Then at every time `t` of `[0, T]` and every point `x` the
operator norm of the space derivative of `u` is at most `gradientSup u t`. -/
theorem norm_spatialDerivative_le_gradientSup (hT : 0 < T) (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab 0 T))
    (hsu : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ u (t, x)) ⊆ K) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (x : Space) : ‖spatialDerivative u t x‖ ≤ gradientSup u t := by
  obtain ⟨G, -, hG⟩ := CompactComparisonBounds.exists_gradient_bound hT hu hK hsu
  exact le_ciSup (f := fun x : Space ↦ ‖spatialDerivative u t x‖)
    ⟨G, by rintro _ ⟨y, rfl⟩; exact hG t ht y⟩ x

/-- Let `u` be smooth on the slab `[0, T] × ℝ³`, `T > 0`, with space slices at the times of
`[0, T]` supported in one compact set. Then `gradientSup u` is continuous on `[0, T]`. -/
theorem continuousOn_gradientSup (hT : 0 < T) (hK : IsCompact K)
    (hu : ContDiffOn ℝ ∞ u (slab 0 T))
    (hsu : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : Space ↦ u (t, x)) ⊆ K) :
    ContinuousOn (gradientSup u) (Icc (0 : ℝ) T) := by
  have hs : UniqueDiffOn ℝ (slab 0 T) := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hD := (hu.fderivWithin hs (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuousOn
  have hF : ContinuousOn (fun z : SpaceTime ↦ ‖spatialDerivative u z.1 z.2‖)
      (Icc (0 : ℝ) T ×ˢ K) := by
    have h1 : ContinuousOn (fun z : SpaceTime ↦
        ‖(fderivWithin ℝ u (slab 0 T) z).comp (ContinuousLinearMap.inr ℝ ℝ Space)‖)
        (slab 0 T) := (hD.clm_comp continuousOn_const).norm
    have hsub : Icc (0 : ℝ) T ×ˢ K ⊆ slab 0 T := fun z hz ↦ ⟨hz.1, mem_univ _⟩
    refine (h1.mono hsub).congr fun z hz ↦ ?_
    rw [NavierStokes.PeriodicUniqueness.spatialDerivative_eq_within_comp hu hz.1 z.2]
  have hUC := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at hUC
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hδε⟩ := hUC (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  have hpt (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (hab : dist a b < δ)
      (x : Space) : ‖spatialDerivative u a x‖ ≤ ‖spatialDerivative u b x‖ + ε / 2 := by
    by_cases hx : x ∈ K
    · have h := hδε (a, x) ⟨ha, hx⟩ (b, x) ⟨hb, hx⟩ (by rwa [dist_prod_same_right])
      rw [Real.dist_eq] at h
      linarith [(abs_lt.1 h).2]
    · have hz (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : spatialDerivative u r x = 0 :=
        fderiv_of_notMem_tsupport (𝕜 := ℝ) fun h ↦ hx (hsu r hr h)
      rw [hz a ha, hz b hb]
      linarith
  have hle (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (hab : dist a b < δ) :
      gradientSup u a ≤ gradientSup u b + ε / 2 :=
    ciSup_le fun x ↦ (hpt a b ha hb hab x).trans
      (by linarith [norm_spatialDerivative_le_gradientSup hT hK hu hsu hb x])
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [hle t s ht hs (by rwa [dist_comm])]
  · linarith [hle s t hs ht hst]

/-- **The energy estimate for two flows with compact support in space, with the rate
`sup ‖∇u‖`.** Let `ν ≥ 0`, `T > 0` and let `(u, p)` with the force `f` and `(v, q)` with the
force `g` be `CompactFlow`s on the slab `[0, T]`. Then for every `t` in `[0, T]`, with
`w = v - u` and `d = g - f`,

`√(‖w(t)‖₂² + 2 ν ∫₀ᵗ ∑ᵢ ‖∂ᵢw(s)‖₂² ds) ≤ (‖w(0)‖₂ + ∫₀ᵗ ‖d(s)‖₂ ds) * exp (∫₀ᵗ sup ‖∇u(s)‖ ds)`,

where `sup ‖∇u(s)‖` is `gradientSup u s`, the supremum over space of the operator norm of the
space derivative of `u` at the time `s`, and `∑ᵢ ‖∂ᵢw(s)‖₂²` is
`NavierStokesR3.CompactEnergy.dissipation w s`. This is `sqrt_energy_sub_le` with the rate
`γ = gradientSup u`.

Why it matters: the rate is read from the reference flow alone. The distance of two flows of
the class, and the dissipation of their difference, are controlled by the distance of the data
and of the forces, with the factor `exp (∫₀ᵗ sup ‖∇u‖)`. -/
@[answers perturbation : all]
theorem CompactFlow.sqrt_energy_sub_le (hν : 0 ≤ ν) (hT : 0 < T)
    (hu : CompactFlow ν T u p f K) (hv : CompactFlow ν T v q g K') :
    ∀ t ∈ Icc (0 : ℝ) T,
      Real.sqrt (l2Sq (v - u) t + 2 * ν * ∫ s in (0 : ℝ)..t, dissipation (v - u) s) ≤
        (l2Norm (v - u) 0 + ∫ s in (0 : ℝ)..t, l2Norm (g - f) s) *
          Real.exp (∫ s in (0 : ℝ)..t, gradientSup u s) := by
  have hle := fun (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) (x : Space) ↦
    norm_spatialDerivative_le_gradientSup hT hu.support_compact hu.velocity_smooth
      hu.velocity_support hr x
  exact Dependence.sqrt_energy_sub_le (γ := gradientSup u) (d := g - f) hν
    (hu.support_compact.union hv.support_compact) hu.velocity_smooth hu.pressure_smooth
    hv.velocity_smooth hv.pressure_smooth
    (fun t ht ↦ (hu.velocity_support t ht).trans subset_union_left)
    (fun t ht ↦ (hv.velocity_support t ht).trans subset_union_right)
    hu.divergence_free hv.divergence_free (hv.force_continuous.sub hu.force_continuous)
    (fun t ht ↦ (tsupport_sub _ _).trans (union_subset
      ((hv.force_support t ht).trans subset_union_right)
      ((hu.force_support t ht).trans subset_union_left)))
    (fun r hr x ↦ by rw [hv.navier_stokes r hr x, hu.navier_stokes r hr x]; rfl)
    (continuousOn_gradientSup hT hu.support_compact hu.velocity_smooth hu.velocity_support)
    (fun r hr ↦ (norm_nonneg _).trans (hle r hr 0))
    (fun r hr x ξ ↦ nonlinear_energy_bound _ _ (hle r (Ioo_subset_Icc_self hr) x))

/-- **Dependence on the force, with the rate `sup ‖∇u‖`.** Let `ν ≥ 0`, `T > 0` and let `(u, p)`
with the force `f` and `(v, q)` with the force `g` be `CompactFlow`s on the slab `[0, T]`. Then
for every `t` in `[0, T]`

`‖(v - u)(t)‖₂ ≤ (‖(v - u)(0)‖₂ + ∫₀ᵗ ‖g(s) - f(s)‖₂ ds) * exp (∫₀ᵗ sup ‖∇u(s)‖ ds)`,

where `sup ‖∇u(s)‖` is `gradientSup u s`. This is `CompactFlow.sqrt_energy_sub_le` without the
dissipation term.

Why it matters: it is the form of the estimate that `l2Norm_sub_le_of_blowupAt` uses for a flow
with blowup. -/
theorem CompactFlow.l2Norm_sub_le_gradientSup (hν : 0 ≤ ν) (hT : 0 < T)
    (hu : CompactFlow ν T u p f K) (hv : CompactFlow ν T v q g K') :
    ∀ t ∈ Icc (0 : ℝ) T, l2Norm (v - u) t ≤
      (l2Norm (v - u) 0 + ∫ s in (0 : ℝ)..t, l2Norm (g - f) s) *
        Real.exp (∫ s in (0 : ℝ)..t, gradientSup u s) := by
  intro t ht
  refine le_trans (Real.sqrt_le_sqrt ?_) (hu.sqrt_energy_sub_le hν hT hv t ht)
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two hν)
    (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ dissipation_nonneg _ s))

/-! ## Flows with blowup, before the singular time -/

/-- **Dependence on the force before the singular time.** Let `(u, p)` be a flow with
`BlowupAt ν T₁` for the force `f`, at a viscosity `ν ≥ 0`, and let `0 < T < T₁`. Then there is
`G ≥ 0`, a bound for the operator norm of the space derivative of `u` on the slab
`[0, T] × ℝ³`, such that for every `CompactFlow` `(v, q)` with a force `g` on the slab `[0, T]`
that starts from rest and every `t` in `[0, T]`

`‖(v - u)(t)‖₂ ≤ (∫₀ᵗ ‖g(s) - f(s)‖₂ ds) * exp (G t)`.

The number `G` depends on `u` and `T` only. It is not computed, and it exceeds every given bound
once `T` is close enough to `T₁` (`gradient_unbounded`). The existence of a flow `(v, q)` for a
given force `g` is a hypothesis.

Why it matters: before the singular time, a flow from rest for a nearby force stays near the
flow with blowup, with one rate for all competing flows.
Proof idea: `compactFlow_of_blowupAt` and `CompactFlow.exists_rate`. Both flows start from
rest, so the distance of the data is zero. -/
theorem exists_rate_of_blowupAt {T₁ : ℝ} (hν : 0 ≤ ν) (h : BlowupAt ν T₁ u p f K) (hT0 : 0 < T)
    (hT : T < T₁) :
    ∃ G : ℝ, 0 ≤ G ∧ (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, ‖spatialDerivative u t x‖ ≤ G) ∧
      ∀ (v g : VelocityField) (q : PressureField) (K' : Set Space), CompactFlow ν T v q g K' →
        (∀ x : Space, v (0, x) = 0) → ∀ t ∈ Icc (0 : ℝ) T, l2Norm (v - u) t ≤
          (∫ s in (0 : ℝ)..t, l2Norm (g - f) s) * Real.exp (G * t) := by
  obtain ⟨G, hG0, hG, hest⟩ := (compactFlow_of_blowupAt h hT).exists_rate hν hT0
  refine ⟨G, hG0, hG, fun v g q K' hv hv0 t ht ↦ ?_⟩
  have h1 := hest v g q K' hv t ht
  have hz : l2Norm (v - u) 0 = 0 := by simp [l2Norm, l2Sq, hv0, h.zero_initial_velocity]
  rwa [hz, zero_add] at h1

/-- **Dependence on the force for a flow of Theorem 1.1, before time one.** Let `(u, p, f)` have
the properties of Theorem 1.1 at a viscosity `ν ≥ 0` and let `0 < T < 1`. Then there is `G ≥ 0`,
a bound for the operator norm of the space derivative of `u` on the slab `[0, T] × ℝ³`, such
that for every `CompactFlow` `(v, q)` with a force `g` on the slab `[0, T]` that starts from rest
and every `t` in `[0, T]`

`‖(v - u)(t)‖₂ ≤ (∫₀ᵗ ‖g(s) - f(s)‖₂ ds) * exp (G t)`.

This is `exists_rate_of_blowupAt` with the singular time `1`.

Why it matters: it is the statement for the flows of Theorem 1.1, and the instance
`exists_later_estimate` uses it. -/
theorem exists_rate_of_candidate (hν : 0 ≤ ν) (hc : CandidateProperties ν u p f K) (hT0 : 0 < T)
    (hT : T < 1) :
    ∃ G : ℝ, 0 ≤ G ∧ (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, ‖spatialDerivative u t x‖ ≤ G) ∧
      ∀ (v g : VelocityField) (q : PressureField) (K' : Set Space), CompactFlow ν T v q g K' →
        (∀ x : Space, v (0, x) = 0) → ∀ t ∈ Icc (0 : ℝ) T, l2Norm (v - u) t ≤
          (∫ s in (0 : ℝ)..t, l2Norm (g - f) s) * Real.exp (G * t) :=
  exists_rate_of_blowupAt hν (blowupAt_one_iff.2 hc) hT0 hT

/-- **Dependence on the force before the singular time, with the rate `sup ‖∇u‖`.** Let `(u, p)`
be a flow with `BlowupAt ν T₁` for the force `f`, at a viscosity `ν ≥ 0`, and let `0 < T < T₁`.
Then for every `CompactFlow` `(v, q)` with a force `g` on the slab `[0, T]` that starts from rest
and every `t` in `[0, T]`

`‖(v - u)(t)‖₂ ≤ (∫₀ᵗ ‖g(s) - f(s)‖₂ ds) * exp (∫₀ᵗ sup ‖∇u(s)‖ ds)`,

where `sup ‖∇u(s)‖` is `gradientSup u s`. For the flows of Theorem 1.1 take `T₁ = 1`
(`NavierStokesR3.blowupAt_one_iff`). The existence of a flow `(v, q)` for a given force `g` is a
hypothesis.

Why it matters: it answers the question on every slab that ends before the singular time. A
flow of the class from rest for a changed force differs from the flow with blowup by at most
the accumulated `L²` distance of the forces times `exp (∫₀ᵗ sup ‖∇u‖)`. The estimate gives no
bound that is uniform up to the singular time: the gradient is unbounded there
(`gradient_unbounded`).
Proof idea: `compactFlow_of_blowupAt` and `CompactFlow.l2Norm_sub_le_gradientSup`. Both flows
start from rest, so the distance of the data is zero. -/
@[answers perturbation : all]
theorem l2Norm_sub_le_of_blowupAt {T₁ : ℝ} (hν : 0 ≤ ν) (h : BlowupAt ν T₁ u p f K)
    (hT0 : 0 < T) (hT : T < T₁) (hv : CompactFlow ν T v q g K')
    (hv0 : ∀ x : Space, v (0, x) = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, l2Norm (v - u) t ≤
      (∫ s in (0 : ℝ)..t, l2Norm (g - f) s) * Real.exp (∫ s in (0 : ℝ)..t, gradientSup u s) := by
  intro t ht
  have h1 := (compactFlow_of_blowupAt h hT).l2Norm_sub_le_gradientSup hν hT0 hv t ht
  have hz : l2Norm (v - u) 0 = 0 := by simp [l2Norm, l2Sq, hv0, h.zero_initial_velocity]
  rwa [hz, zero_add] at h1

/-- **No bound for the gradient up to the singular time.** Let `(u, p)` be a flow with
`BlowupAt ν T₁`, at any real viscosity. For every real `G` and every `δ > 0` there are a time `t`
in `(0, T₁)` with `T₁ - δ < t` and a point `x` at which the operator norm of the space derivative
of `u` exceeds `G`. So a number `G` as in `exists_rate_of_blowupAt` for the slab `[0, T]` exceeds
every given bound once `T` is close enough to `T₁`. The reason: the velocity has unbounded speed
and its space slices vanish outside the bounded set `K`.

Why it matters: a bound for the gradient cannot make the estimate uniform up to the singular
time. The dependence on the force is controlled only on slabs that end before it. -/
@[answers perturbation : all]
theorem gradient_unbounded {T₁ : ℝ} (h : BlowupAt ν T₁ u p f K) (G : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo (0 : ℝ) T₁, T₁ - δ < t ∧ ∃ x : Space, G < ‖spatialDerivative u t x‖ := by
  obtain ⟨R₀, hR₀⟩ := h.support_compact.isBounded.exists_norm_le
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ‖x‖ ≤ R :=
    ⟨max R₀ 0, le_max_right _ _, fun x hx ↦ (hR₀ x hx).trans (le_max_left _ _)⟩
  have hG0 : 0 ≤ max G 0 * (2 * R + 1) := mul_nonneg (le_max_right _ _) (by linarith)
  obtain ⟨t, x, ht, hnear, hlarge⟩ :=
    h.speed_unbounded (max G 0 * (2 * R + 1) + 1) (by linarith) δ hδ
  have ht' : t ∈ Ico (0 : ℝ) T₁ := ⟨ht.1.le, ht.2⟩
  refine ⟨t, ht, hnear, ?_⟩
  by_contra hno
  push Not at hno
  have hxK : x ∈ K := by
    by_contra hx
    rw [zero_outside (h.velocity_support t ht') hx, norm_zero] at hlarge
    linarith
  have hnorm : ‖NavierStokes.ProblemStatement.coordinateVector 0‖ = 1 := by
    simp [NavierStokes.ProblemStatement.coordinateVector]
  have hyK : (R + 1) • NavierStokes.ProblemStatement.coordinateVector 0 ∉ K := fun hy ↦ by
    have h1 := hR _ hy
    rw [norm_smul, hnorm, mul_one, Real.norm_of_nonneg (by linarith)] at h1
    linarith
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := fun z : Space ↦ u (t, z))
    (fun z _ ↦ (h.velocity_smooth.contDiff_prodMk_right ht').differentiable (by simp) z)
    (fun z _ ↦ (hno z).trans (le_max_left G 0))
    (mem_univ ((R + 1) • NavierStokes.ProblemStatement.coordinateVector 0)) (mem_univ x)
  rw [zero_outside (h.velocity_support t ht') hyK, sub_zero] at hmv
  have hdist : ‖x - (R + 1) • NavierStokes.ProblemStatement.coordinateVector 0‖ ≤ 2 * R + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hnorm, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith [hR x hxK]
  have h2 := mul_le_mul_of_nonneg_left hdist (le_max_right G 0)
  linarith

/-! ## An instance: a flow of Theorem 1.1 and its time shift -/

/-- **The estimate for a flow of Theorem 1.1 and its time shift.** Let `(u, p, f)` have the
properties of Theorem 1.1 at a viscosity `ν ≥ 0` and `RefinedProperties`. Let
`d < 1 - 2^(-5 × 10⁶⁹)` and `0 < T < min 1 (1 - d)`. Then there is `G ≥ 0`, a bound for the
operator norm of the space derivative of `u` on the slab `[0, T] × ℝ³`, such that for every `t`
in `[0, T]` the shifted velocity `u (d + t, x)` and the shifted force `f (d + s, x)` satisfy

`‖u(d + t) - u(t)‖₂ ≤ (∫₀ᵗ ‖f(d + s) - f(s)‖₂ ds) * exp (G t)`.

The shifted flow is a flow with blowup at the time `1 - d` (`Shift.later_of_refined`).

Why it matters: the hypotheses of the estimate hold for a flow of Theorem 1.1 and a second flow
that exists, its time shift.
Proof idea: `exists_rate_of_candidate`, with the shifted flow as the competing flow. -/
theorem exists_rate_later (hν : 0 ≤ ν) (hc : CandidateProperties ν u p f K)
    (hr : RefinedProperties u p f) {d : ℝ} (hd : d < 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)))
    (hT0 : 0 < T) (hT : T < 1) (hTd : T < 1 - d) :
    ∃ G : ℝ, 0 ≤ G ∧ (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Space, ‖spatialDerivative u t x‖ ≤ G) ∧
      ∀ t ∈ Icc (0 : ℝ) T, l2Norm (later d u - u) t ≤
        (∫ s in (0 : ℝ)..t, l2Norm (later d f - f) s) * Real.exp (G * t) := by
  have hl := Shift.later_of_refined hc hr hd
  obtain ⟨G, hG0, hG, hest⟩ := exists_rate_of_candidate hν hc hT0 hT
  exact ⟨G, hG0, hG, hest _ _ _ _ (compactFlow_of_blowupAt hl hTd) hl.zero_initial_velocity⟩

/-- Twice the number `2^(-5 × 10⁶⁹)` of `RefinedProperties` is at most `1`. -/
private theorem restGap_le : 2 * (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) ≤ 1 :=
  calc
    2 * (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) ≤ 2 * (2 : ℝ) ^ (-1 : ℤ) :=
      mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (by norm_num)
    _ = 1 := by norm_num

/-- **The flow and its time shift are different flows with different forces.** Let `(u, p, f)`
have the properties of Theorem 1.1 at a viscosity `ν ≥ 0` and `RefinedProperties`. Then there is
a time `0 < T < 1` at which the velocity is not zero such that for every `0 < d < 1 - T`: the
shift `d` is admissible in `exists_rate_later` (`d < 1 - 2^(-5 × 10⁶⁹)`; `T < 1 - d` holds by
the choice of `d`), the shifted velocity `u (d + t, x)` differs from `u (t, x)` at a point of
the slab `[0, T] × ℝ³`, and the shifted force `f (d + t, x)` differs from `f (t, x)` at a point
with `0 < t < T`. So the hypotheses of `CompactFlow.l2Norm_sub_le` are met by two different
flows from rest with different forces, and the reference flow `u` is not at rest on the slab.
The time `T` is later than `1 - 2^(-5 × 10⁶⁹)`, because the flow is at rest until then, so the
shifts `0 < d < 1 - T` are smaller than `2^(-5 × 10⁶⁹)`.

Proof idea: the speed is unbounded, so the velocity is not zero at some time `T`, which is
after the time of rest. If the shifted velocity were the velocity on the slab, the velocity at
`T` would be the velocity at an earlier time of rest, by induction on the number of shifts. If
the forces were equal, the velocities would be equal (`CompactFlow.eq_of_force_eq`). -/
theorem exists_later_ne (hν : 0 ≤ ν) (hc : CandidateProperties ν u p f K)
    (hr : RefinedProperties u p f) :
    ∃ T : ℝ, 0 < T ∧ T < 1 ∧ (∃ x : Space, u (T, x) ≠ 0) ∧ ∀ d : ℝ, 0 < d → d < 1 - T →
      d < 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) ∧
      (∃ t ∈ Icc (0 : ℝ) T, ∃ x : Space, later d u (t, x) ≠ u (t, x)) ∧
      ∃ t ∈ Ioo (0 : ℝ) T, ∃ x : Space, later d f (t, x) ≠ f (t, x) := by
  -- A time `T` and a point at which the velocity is not zero. `T` is after the time of rest.
  obtain ⟨T, x₁, hT, -, hlarge⟩ := hc.speed_unbounded 1 one_pos 1 one_pos
  have hx₁ : u (T, x₁) ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hlarge
    linarith
  have hgap := restGap_le
  have hrestT : 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) < T := by
    by_contra hle
    exact hx₁ (hr.rest T (not_lt.1 hle) x₁).1
  refine ⟨T, hT.1, hT.2, ⟨x₁, hx₁⟩, fun d hd0 hdT ↦ ?_⟩
  have hd : d < 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) := by linarith
  have hl := Shift.later_of_refined hc hr hd
  -- The velocities differ on the slab: otherwise the velocity vanishes at `T`, by induction.
  have hne : ∃ t ∈ Icc (0 : ℝ) T, ∃ x : Space, later d u (t, x) ≠ u (t, x) := by
    by_contra hall
    push Not at hall
    have key : ∀ k : ℕ, ∀ s ∈ Icc (0 : ℝ) T,
        s ≤ 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) + k * d → u (s, x₁) = 0 := by
      intro k
      induction k with
      | zero =>
        intro s _ hs
        exact (hr.rest s (by simpa using hs) x₁).1
      | succ k ih =>
        intro s hs hsk
        rcases le_or_gt s (1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ))) with hst | hst
        · exact (hr.rest s hst x₁).1
        · have hmem : s - d ∈ Icc (0 : ℝ) T := ⟨by linarith, by linarith [hs.2]⟩
          have h1 := hall (s - d) hmem x₁
          rw [Nat.cast_succ] at hsk
          have h2 := ih (s - d) hmem (by linarith)
          have h3 : later d u (s - d, x₁) = u (s, x₁) := by simp only [later, add_sub_cancel]
          rw [← h3, h1, h2]
    obtain ⟨k, hk⟩ := exists_nat_ge ((T - (1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)))) / d)
    rw [div_le_iff₀ hd0] at hk
    exact hx₁ (key k T ⟨hT.1.le, le_rfl⟩ (by linarith))
  -- The forces differ: otherwise the velocities are equal by uniqueness.
  refine ⟨hd, hne, ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨t, ht, x, hx⟩ := hne
  exact hx ((compactFlow_of_blowupAt (blowupAt_one_iff.2 hc) hT.2).eq_of_force_eq hν
    (compactFlow_of_blowupAt hl (by linarith)) (fun s hs y ↦ (hall s hs y).symm)
    (fun y ↦ (hc.zero_initial_velocity y).trans (hl.zero_initial_velocity y).symm) t ht x).symm

/-- **The instance for the fields of Theorem 1.1.** For every viscosity `ν > 0` there are a
velocity `u`, a pressure `p`, a force `f` and a compact set `K` with the properties of
Theorem 1.1, a time `0 < T < 1` and a number `G ≥ 0` such that for every shift `0 < d < 1 - T`:
the shifted fields `u (d + t, x)`, `p (d + t, x)` with the force `f (d + t, x)` have the
properties `BlowupAt ν (1 - d)` with the compact set `K`, the shifted velocity differs from `u`
at a point of the slab `[0, T] × ℝ³`, the shifted force differs from `f` at a point with
`0 < t < T`, and for every `t` in `[0, T]`

`‖u(d + t) - u(t)‖₂ ≤ (∫₀ᵗ ‖f(d + s) - f(s)‖₂ ds) * exp (G t)`.

The number `G` is the same for all these shifts. The fields are those of
`NavierStokesR3.breakdown_refined`; the statement holds for every flow with the properties of
Theorem 1.1 and `RefinedProperties` (`exists_later_ne`, `exists_rate_later`). The conclusion records
only `0 < T < 1`; the proof chooses `T` within `2^(-5 × 10⁶⁹)` of the singular time, so its shifts
are smaller than that number. No numerical bound for `G` or for the force difference is given.

Why it matters: it is an instance of the estimate in which both flows exist and differ: a flow
of Theorem 1.1 and its small time shifts, with one rate for all shifts. It is an existence
statement, for the fields of the construction, not a statement about every flow of Theorem 1.1. -/
@[answers perturbation : construction]
theorem exists_later_estimate (ν : ℝ) (hν : 0 < ν) :
    ∃ (u : VelocityField) (p : PressureField) (f : VelocityField) (K : Set Space) (T G : ℝ),
      CandidateProperties ν u p f K ∧ 0 < T ∧ T < 1 ∧ 0 ≤ G ∧ ∀ d : ℝ, 0 < d → d < 1 - T →
        BlowupAt ν (1 - d) (later d u) (later d p) (later d f) K ∧
        (∃ t ∈ Icc (0 : ℝ) T, ∃ x : Space, later d u (t, x) ≠ u (t, x)) ∧
        (∃ t ∈ Ioo (0 : ℝ) T, ∃ x : Space, later d f (t, x) ≠ f (t, x)) ∧
        ∀ t ∈ Icc (0 : ℝ) T, l2Norm (later d u - u) t ≤
          (∫ s in (0 : ℝ)..t, l2Norm (later d f - f) s) * Real.exp (G * t) := by
  obtain ⟨u, p, f, K, hc, -, hr⟩ := breakdown_refined ν hν
  obtain ⟨T, hT0, hT1, -, hT⟩ := exists_later_ne hν.le hc hr
  obtain ⟨G, hG0, -, hest⟩ := exists_rate_of_candidate hν.le hc hT0 hT1
  refine ⟨u, p, f, K, T, G, hc, hT0, hT1, hG0, fun d hd0 hdT ↦ ?_⟩
  obtain ⟨hd, hne, hnef⟩ := hT d hd0 hdT
  have hl := Shift.later_of_refined hc hr hd
  exact ⟨hl, hne, hnef,
    hest _ _ _ _ (compactFlow_of_blowupAt hl (by linarith)) hl.zero_initial_velocity⟩

end NavierStokes.Experiments.Dependence
