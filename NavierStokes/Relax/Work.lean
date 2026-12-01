/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.R3.Energy.IntegratedDissipation
import NavierStokes.R3.Energy.ViscousBalance
import NavierStokes.Relax.Reduction
import Questions.NavierStokes

/-!
# The work of the force of a flow of Theorem 1.1

## Motivation

Question `force` (Hou's second question; thought experiments `no-force` and `force-size`): what
does the force of every flow of Theorem 1.1 have to do, whatever the construction is? This
module gives three elementary answers. The first and the third are conditions that the force of
every such flow satisfies. They use the blowup only to know that the flow is not zero.

## The idea

The flow starts from rest. The time derivative of `∫ |u|² dx` is twice the power `∫ ⟨u, f⟩ dx`
of the force minus `2ν` times the dissipation `∑ᵢ ∫ |∂ᵢu|² dx`. So for `ν ≥ 0` the energy
cannot leave zero without positive power. Integrated in time, the same balance bounds the
energy and the dissipation by the force. A gradient in the force is absorbed by the pressure,
so both statements hold for the force minus such a gradient.

**For `ν ≥ 0` the force does positive work before every time at which the flow is not at rest.**
The flow starts from rest, and for `ν ≥ 0` the kinetic energy does not increase without a force.
So before every time `0 < t₁ < 1` at which the velocity is not zero there is a time at which the
power `∫ ⟨u, f⟩ dx` of the force is positive (`CandidateProperties.exists_work_pos_before`), and
so there is a point at which `⟨u, f⟩ > 0` (`exists_work_pos`, `exists_inner_pos`). A force that
only removes energy, `⟨u, f⟩ ≤ 0` everywhere, cannot start a flow from rest.

**Only the part of the force that is not a gradient counts.** For a smooth potential `ψ` whose
support is a compact subset of space-time contained in `t > 0`, `(u, p - ψ)` is a flow with the
properties of Theorem 1.1 for the force `f - ∇ψ`, at every real `ν` (`CandidateProperties.gauge`).

**The energy bound of Lemma 10.4, in every gauge.** For `ν > 0` and `0 ≤ T < 1`,
`√(‖u(T)‖₂² + 2ν ∫₀ᵀ ∑ᵢ ‖∂ᵢu‖₂² dt) ≤ ∫₀ᵀ ‖f(t) - ∇ψ(t)‖₂ dt` for every such potential `ψ`
(`CandidateProperties.sqrt_energy_le_cumulativeForceNorm`, `sqrt_energy_le_gauge`).

## Main results

All statements are about every flow with the properties of Theorem 1.1,
`CandidateProperties ν u p f K`, and use none of the structure of the constructed flow.

* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.exists_work_pos_before`: for
  `ν ≥ 0` and every time `0 < t₁ < 1` at which the velocity is not zero there is a time
  `0 < t < t₁` with `∫ ⟨u, f⟩ dx > 0`. Hence
  `NavierStokesR3.ProblemStatement.CandidateProperties.exists_work_pos` (such a time exists in
  `(0, 1)`) and `NavierStokesR3.ProblemStatement.CandidateProperties.exists_inner_pos` (a point
  `(t, x)` with `0 < t < 1` and `⟨u, f⟩ > 0` exists).
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.gauge`: the same flow with
  pressure `p - ψ` and force `f - ∇ψ` (`Reduction.potentialForce ψ` is the field `∇ψ`), for
  every real `ν` and every smooth potential `ψ` of compact support in positive time.
* **all** `NavierStokesR3.ProblemStatement.CandidateProperties.sqrt_energy_le_gauge`: for
  `ν > 0`, every `0 ≤ T < 1` and every such potential `ψ`,
  `√(‖u(T)‖₂² + 2ν ∫₀ᵀ ∑ᵢ ‖∂ᵢu‖₂² dt) ≤ ∫₀ᵀ ‖f(t) - ∇ψ(t)‖₂ dt`. The case `ψ = 0` is
  `NavierStokesR3.ProblemStatement.CandidateProperties.sqrt_energy_le_cumulativeForceNorm`.

## Relations

* Used here: the energy balance at viscosity `ν`,
  `NavierStokesR3.CompactEnergy.hasDerivAt_energy_balance_viscosity`, for the work of the force;
  `NavierStokesR3.CompactEnergy.candidate_energy_dissipation_le` (Lemma 10.4 with the viscosity)
  of the default library, of which `CandidateProperties.sqrt_energy_le_cumulativeForceNorm` is
  the square root; `NavierStokesR3.Reduction.residual_sub_potential` for the gauge.
* Inside the module: `CandidateProperties.exists_work_pos` is
  `CandidateProperties.exists_work_pos_before` at a time at which the speed exceeds one, and
  `CandidateProperties.exists_inner_pos` follows from it. `CandidateProperties.sqrt_energy_le_gauge`
  is `CandidateProperties.sqrt_energy_le_cumulativeForceNorm` for the flow of
  `CandidateProperties.gauge`.
* Used later: `CandidateProperties.exists_inner_pos` gives the positivity of the mixed norms of
  the force before the singular time (`NavierStokesR3.mixedNorm_Ioo_pos` in
  `NavierStokes.Relax.Scaling`) and is used in
  `NavierStokes.Experiments.NotAnalytic.force_not_analyticOnNhd`. `CandidateProperties.gauge` is
  used in `NavierStokesR3.Regularity.candidate_force_product_gt_gauge`
  (`NavierStokes.Regularity.ForceBound`).

## What stays open

No lower bound for the force near the singular time or the singular point. The lower bound
`√(‖u(T)‖₂² + …)` is in terms of the flow that the force produces, not a number: under the
parabolic compression of the flow by a factor `l`, at the corresponding time, the left side and
the right side are both multiplied by `l^(-1/2)`. The infimum over all potentials is not
identified with the norm of the Leray projection of the force.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 10.4.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace

namespace NavierStokesR3

open ProblemStatement CompactEnergy Reduction
open NavierStokes.PeriodicUniqueness (slab)

variable {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}

/-- **The force does positive work before every time at which the flow is not at rest.** For a
flow with the properties of Theorem 1.1 at a viscosity `ν ≥ 0` and a time `0 < t₁ < 1` at which
the velocity is not zero, there is a time `0 < t < t₁` at which the power `∫ ⟨u, f⟩ dx` of the
force is positive.

Why it matters: every flow of Theorem 1.1 moves only after its force has done positive work. A
force that only removes energy cannot start a flow from rest.
Proof idea: if the power were nonpositive on `(0, t₁)`, the kinetic energy would not increase
there, by the energy balance with `ν ≥ 0`. It vanishes at time `0`, so it would vanish at the
time `t₁`, at which the velocity is not zero. -/
@[answers force : all]
theorem ProblemStatement.CandidateProperties.exists_work_pos_before (hν : 0 ≤ ν)
    (hc : CandidateProperties ν u p f K) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1) {x₁ : ℝ^3}
    (hx₁ : u (t₁, x₁) ≠ 0) :
    ∃ t ∈ Ioo (0 : ℝ) t₁, 0 < ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ := by
  by_contra hno
  push Not at hno
  -- the flow on the slab `[0, t₁]`: smooth, with supports in `K`
  have hsub : slab 0 t₁ ⊆ preSingularDomain :=
    fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt ht₁.2⟩, hz.2⟩
  have hu := hc.velocity_smooth.mono hsub
  have hp := hc.pressure_smooth.mono hsub
  have hsupp : ∀ r ∈ Icc (0 : ℝ) t₁, tsupport (fun x ↦ u (r, x)) ⊆ K :=
    fun r hr ↦ hc.velocity_support r ⟨hr.1, hr.2.trans_lt ht₁.2⟩
  -- the energy balance: the derivative of `∫ |u|²` is `-2ν` times the dissipation plus twice
  -- the power of the force
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) t₁) :
      HasDerivAt (l2Sq u)
        (-2 * ν * dissipation u t + 2 * ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ) t :=
    hasDerivAt_energy_balance_viscosity hc.support_compact hu hp
      (hc.force_smooth.continuous.comp (continuous_const.prodMk continuous_id)) hsupp ht
      (hc.divergence_free t ⟨ht.1.le, ht.2.trans ht₁.2⟩)
      (hc.navier_stokes t ⟨ht.1, ht.2.trans ht₁.2⟩)
  -- without positive power the energy does not increase on `[0, t₁]`
  have hanti : AntitoneOn (l2Sq u) (Icc (0 : ℝ) t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
      (l2Sq_continuousOn hc.support_compact hu hsupp) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hderiv t ht).deriv]
      have hd := mul_nonneg hν (dissipation_nonneg u t)
      have hw := hno t ht
      linarith
  -- the energy vanishes at time `0`, so it is nonpositive at `t₁`; but the velocity is not
  -- zero at `t₁`
  have hzero : l2Sq u 0 = 0 := by simp [l2Sq, hc.zero_initial_velocity]
  have hle : l2Sq u t₁ ≤ 0 :=
    hzero ▸ hanti ⟨le_rfl, ht₁.1.le⟩ ⟨ht₁.1.le, le_rfl⟩ ht₁.1.le
  have hslice : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t₁, x)) :=
    hc.velocity_smooth.contDiff_prodMk_right ⟨ht₁.1.le, ht₁.2⟩
  have hpos : 0 < ∫ x, ‖u (t₁, x)‖ ^ 2 :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x₁)
      (hslice.continuous.norm.pow 2)
      (compact_norm_sq
        (slice_compact hc.support_compact (hc.velocity_support t₁ ⟨ht₁.1.le, ht₁.2⟩)))
      (fun x ↦ sq_nonneg _) (by positivity)
  exact (not_lt_of_ge hle) hpos

/-- **The force does positive work at some time.** For every flow with the properties of
Theorem 1.1 at a viscosity `ν ≥ 0` there is a time `0 < t < 1` at which the power
`∫ ⟨u, f⟩ dx` of the force is positive.

Why it matters: it is the statement without a prescribed time. The force of every flow of
Theorem 1.1 does positive work at some time before the singular time.
Proof idea: the speed is unbounded, so the velocity is not zero at some time of `(0, 1)`, and
`exists_work_pos_before` applies to that time. -/
theorem ProblemStatement.CandidateProperties.exists_work_pos (hν : 0 ≤ ν)
    (hc : CandidateProperties ν u p f K) :
    ∃ t ∈ Ioo (0 : ℝ) 1, 0 < ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ := by
  obtain ⟨t₁, x₁, ht₁, -, hlarge⟩ := hc.speed_unbounded 1 one_pos 1 one_pos
  obtain ⟨t, ht, hpos⟩ := hc.exists_work_pos_before hν ht₁ (x₁ := x₁)
    (fun h ↦ by rw [h, norm_zero] at hlarge; linarith)
  exact ⟨t, ⟨ht.1, ht.2.trans ht₁.2⟩, hpos⟩

/-- **The force pushes the flow somewhere.** For every flow with the properties of Theorem 1.1
at a viscosity `ν ≥ 0` there is a point `(t, x)` with `0 < t < 1` and `⟨u (t, x), f (t, x)⟩ > 0`.
A force with `⟨u, f⟩ ≤ 0` everywhere cannot start a flow from rest.

Why it matters: at this point the force is not zero. This makes the mixed norms of the force
before the singular time positive (`NavierStokesR3.mixedNorm_Ioo_pos`).
Proof idea: the integral of `exists_work_pos` is positive, so its integrand is positive at some
point. -/
theorem ProblemStatement.CandidateProperties.exists_inner_pos (hν : 0 ≤ ν)
    (hc : CandidateProperties ν u p f K) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ x : ℝ^3, 0 < ⟪u (t, x), f (t, x)⟫_ℝ := by
  obtain ⟨t, ht, hpos⟩ := hc.exists_work_pos hν
  refine ⟨t, ht, ?_⟩
  by_contra hno
  push Not at hno
  exact (not_lt_of_ge (integral_nonpos hno)) hpos

/-- **Gauge.** If `(u, p, f)` has the properties of Theorem 1.1 with supports in `K` and `ψ` is a
smooth potential of compact support in positive time, then `(u, p - ψ, f - ∇ψ)` has the
properties of Theorem 1.1, with supports in the union of `K` and the spatial projection of the
support of `ψ`. The velocity is the same.

Why it matters: many forces give one velocity the properties of Theorem 1.1, so a statement
about the force of a flow has to hold modulo such gradients.
Proof idea: the pressure `p - ψ` absorbs the gradient (`residual_sub_potential`). The support of
`f - ∇ψ` lies in the union of the supports of `f` and of `ψ`, which is compact and lies in
positive time. -/
theorem ProblemStatement.CandidateProperties.gauge (hc : CandidateProperties ν u p f K)
    {ψ : PressureField} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ positiveTimeDomain) :
    CandidateProperties ν u (fun z ↦ p z - ψ z) (fun z ↦ f z - potentialForce ψ z)
      (K ∪ Prod.snd '' tsupport ψ) := by
  have hS : IsCompact (Prod.snd '' tsupport ψ) := hψc.isCompact.image continuous_snd
  have hK' : IsCompact (K ∪ Prod.snd '' tsupport ψ) := hc.support_compact.union hS
  have hforce : tsupport (fun z ↦ f z - potentialForce ψ z) ⊆ tsupport f ∪ tsupport ψ := by
    refine closure_minimal (fun z hz ↦ ?_)
      ((isClosed_tsupport f).union (isClosed_tsupport ψ))
    by_contra hnot
    rw [mem_union, not_or] at hnot
    exact hz (by
      simp only [image_eq_zero_of_notMem_tsupport hnot.1, potentialForce_eq_zero hnot.2,
        sub_zero])
  refine {
    velocity_smooth := hc.velocity_smooth
    pressure_smooth := hc.pressure_smooth.sub hψ.contDiffOn
    support_compact := hK'
    velocity_support := fun t ht ↦ (hc.velocity_support t ht).trans subset_union_left
    pressure_support := fun t ht ↦ closure_minimal (fun x hx ↦ ?_) hK'.isClosed
    force_smooth := hc.force_smooth.sub (potentialForce_contDiff hψ)
    force_support := ⟨(hc.force_support.1.isCompact.union hψc.isCompact).of_isClosed_subset
      (isClosed_tsupport _) hforce, hforce.trans (union_subset hc.force_support.2 hψt)⟩
    zero_initial_velocity := hc.zero_initial_velocity
    divergence_free := hc.divergence_free
    navier_stokes := fun t ht x ↦ ?_
    energy_bounded := hc.energy_bounded
    speed_unbounded := hc.speed_unbounded }
  · by_cases hpx : p (t, x) = 0
    · refine Or.inr ⟨(t, x), subset_tsupport ψ fun hψx ↦ hx ?_, rfl⟩
      simp [hpx, hψx]
    · exact Or.inl (hc.pressure_support t ht (subset_tsupport _ hpx))
  · rw [residual_sub_potential ν u
      ((hc.pressure_smooth.contDiff_prodMk_right ⟨ht.1.le, ht.2⟩).differentiable (by simp) x)
      ((hψ.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable (by simp) x),
      hc.navier_stokes t ht x]

/-- **The energy bound of Lemma 10.4 as a lower bound for the force.** For a flow with the
properties of Theorem 1.1 at a viscosity `ν > 0` and `0 ≤ T < 1`,
`√(‖u(T)‖₂² + 2ν ∫₀ᵀ ∑ᵢ ‖∂ᵢu(t)‖₂² dt) ≤ ∫₀ᵀ ‖f(t)‖₂ dt`.

Why it matters: the size of the flow at the time `T` and its dissipation up to that time bound
the force from below, in the norm of `L¹` in time and `L²` in space.
Proof idea: the square root of `CompactEnergy.candidate_energy_dissipation_le`, which is
Lemma 10.4 of the paper with the viscosity. -/
theorem ProblemStatement.CandidateProperties.sqrt_energy_le_cumulativeForceNorm (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) :
    Real.sqrt (l2Sq u T + 2 * ν * ∫ t in (0 : ℝ)..T, dissipation u t) ≤
      cumulativeForceNorm f T := by
  have h0 : 0 ≤ cumulativeForceNorm f T :=
    intervalIntegral.integral_nonneg hT.1 fun t _ ↦ l2Norm_nonneg f t
  exact (Real.sqrt_le_sqrt (candidate_energy_dissipation_le hν hc hT)).trans
    (Real.sqrt_sq h0).le

/-- **The energy bound in every gauge.** For a flow with the properties of Theorem 1.1 at a
viscosity `ν > 0`, `0 ≤ T < 1` and every smooth potential `ψ` of compact support in positive
time, `√(‖u(T)‖₂² + 2ν ∫₀ᵀ ∑ᵢ ‖∂ᵢu(t)‖₂² dt) ≤ ∫₀ᵀ ‖f(t) - ∇ψ(t)‖₂ dt`.

Why it matters: it is a lower bound for the force of every flow of Theorem 1.1 that such a
change of the pressure cannot lower: the left side depends on the velocity only.
Proof idea: `sqrt_energy_le_cumulativeForceNorm` for the flow `(u, p - ψ, f - ∇ψ)` of `gauge`. -/
@[answers force : all]
theorem ProblemStatement.CandidateProperties.sqrt_energy_le_gauge (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1)
    {ψ : PressureField} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ positiveTimeDomain) :
    Real.sqrt (l2Sq u T + 2 * ν * ∫ t in (0 : ℝ)..T, dissipation u t) ≤
      cumulativeForceNorm (fun z ↦ f z - potentialForce ψ z) T :=
  (hc.gauge hψ hψc hψt).sqrt_energy_le_cumulativeForceNorm hν hT

end NavierStokesR3
