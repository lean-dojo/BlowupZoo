/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.AxisymmetricCore
import NavierStokes.Robustness.FirstBand
import NavierStokes.Robustness.Truncation
import Questions.NavierStokes

/-!
# Theorem 1.1 with further properties of the flow

## Motivation

Questions `zoom` (Hou's fifth question), `truncation` (the fourth), `analytic` (the third) and
`force` (the second) ask what a computation that zooms into the blowup would meet, what is left
when the flow is stopped early, how regular the force can be and where it is needed. This
module asks what more the proof of Theorem 1.1 gives about the flow that it constructs: when
does the fluid start to move, how flat is the force at the singular point, which symmetry does
the flow have near the axis, and how fast does the velocity grow at the origin? The thought
experiments of the site are `depth`, `zoom`, `truncate` and `analytic-force`.

## The idea

The fields of the proof are sums of stages, each cut off where the similarity scale is above a
threshold. So nothing moves before the time at which the scale first drops below the largest
threshold, and the bound for the first band of waves puts that time within `2^(-5 × 10⁶⁹)` of
the singular time. The force is smooth, and all its derivative limits at time one vanish at
the origin, so it is flat at the singular point. In a ball around the origin whose radius
shrinks like the square root of the time left, all waves and corrections vanish. There the
velocity is the base velocity, which is axisymmetric and at the origin is an explicit power of
the time left. The rescaling to another viscosity keeps all of this.

`NavierStokesR3.breakdown_with_initial_rest` gives, for every viscosity `ν > 0`, a velocity, a
pressure and a force with the properties of Theorem 1.1, at rest for `|t| ≤ 3/8`.
`NavierStokesR3.breakdown_refined` gives, for every viscosity, fields with the properties of
Theorem 1.1 and five more:

* the velocity and the pressure vanish for every time `t ≤ 1 - 2^(-5 × 10⁶⁹)`;
* the force vanishes for every time `t < 1 - 2^(-5 × 10⁶⁹)`;
* all derivatives of the force, of every order in space and time, vanish at the singular point
  `(t, x) = (1, 0)`;
* for `t` close to `1` the velocity commutes with every rotation about the vertical axis on the
  ball `‖x‖ < c √(1 - t)` around the origin: the velocity is exactly axisymmetric on a core;
* for `t` close to `1` the velocity at the origin is exactly `j (1 - t)^(-(1/2 + h)) e_z`, with
  `0 < h ≤ 1/1000` and `j > 0`.

The core and origin properties hold on existential left neighbourhoods of time one, of unspecified
size. By the first property, the origin formula can hold only within `2^(-5 × 10⁶⁹)` of time one.

## Main results

* **definition** `NavierStokesR3.RefinedProperties`: the five properties.
* **construction** `NavierStokesR3.breakdown_refined`: for every viscosity `ν > 0` there are a
  velocity, a pressure, a force and a compact set with the properties of Theorem 1.1, no global
  smooth solution of bounded energy from rest for this force, and `RefinedProperties`. The
  fields are those of the proof of Theorem 1.1; the statement does not name them.
* **construction** `NavierStokesR3.selected_candidate_one_core`: at viscosity one there are
  fields with the properties of Theorem 1.1 and `RefinedProperties` whose velocity, for `t`
  close to `1`, equals the base velocity of the selected construction on a ball
  `‖x‖ < c √(1 - t)`. The proof takes the compact fields of the selected witness.
* **family** `NavierStokesR3.RefinedProperties.at_viscosity`: for all fields with
  `RefinedProperties` and a smooth force, the rescaling (10.22) to a viscosity `ν > 0` keeps
  `RefinedProperties`.
* **family** `NavierStokesR3.RefinedProperties.initial_rest`: fields with `RefinedProperties` are
  at rest for `|t| ≤ 3/8`, so `breakdown_refined` contains the statement of
  `NavierStokesR3.breakdown_with_initial_rest`.
* **family** `NavierStokesR3.RefinedProperties.typeII`: for fields with `RefinedProperties`,
  `√(1 - t) ‖u (t, 0)‖` tends to infinity as `t ↑ 1`, so the velocity at the origin grows faster
  than the self-similar rate `(1 - t)^(-1/2)`.
* **family** `NavierStokesR3.RefinedProperties.temporalDerivative_origin`,
  `NavierStokesR3.RefinedProperties.force_origin_le`: for fields with `RefinedProperties` and
  `t` close to `1`, at the origin the time derivative of the velocity is
  `(1/2 + h) j (1 - t)^(-(3/2 + h)) e_z`; for every `m` the force, if smooth, is at most
  `(1 - t)ᵐ / m!` there for `t` close to `1` (how close depends on `m`). These two statements do
  not use the equation.
* **family** `NavierStokesR3.RefinedProperties.residual_origin_le_temporalDerivative`: for
  fields with the properties of Theorem 1.1 and `RefinedProperties`, and for every `m`, the
  residual `∂ₜu + (u · ∇) u - ν Δu + ∇p` at the origin is at most `(1 - t)ᵐ` times its own first
  term `∂ₜu`, for `t` close to `1` (how close depends on `m`): the four terms cancel to every
  order.
* **family** `NavierStokesR3.RefinedProperties.exists_stopped`: for fields with the properties
  of Theorem 1.1 at viscosity `ν > 0` and `RefinedProperties`, and all times `T₁ < T₂ < 1` close
  to `1`, there is a smooth force of compact support in positive time that equals the force
  until `T₁`, vanishes from `T₂` on and has a global smooth solution of bounded energy; this
  solution is at rest from `T₂` on and has velocity `j (1 - T₁)^(-(1/2 + h)) e_z` at the origin
  at time `T₁`, and every global smooth solution of bounded energy for the new force has the
  same velocity at every time `t ≥ 0` (the pressures are not compared). The new force is built
  from the flow after `T₁`; it is not a cutoff of the force.

The word **family** means here: every flow with `RefinedProperties`. The flows that are known
to have them are those of `breakdown_refined`, the fields that later modules derive from
them, and the fields of every admitted schedule (`NavierStokes.GappedFlow.Flow.refined`).

## Relations

* Uses the selected witness `NavierStokes.SelectedCandidateAssembly.selected_witness` of the
  proof of Theorem 1.1, the bound `NavierStokes.FirstBand.qbig_le` for the first band, the rest
  and flatness lemmas `NavierStokes.LateRest.flatAt_compactForce` and
  `NavierStokes.LateRest.flatAt_rescale`, the core `NavierStokes.AxisymmetricCore.exists_core`
  with `NavierStokes.AxisymmetricCore.annularVelocity_frame`, the velocity of the base flow at
  the origin `NavierStokes.AnnularSlowBase.origin`, and the rescaling
  `NavierStokesR3.ViscosityScaling.candidate_at_viscosity`.
* Inside the module: `breakdown_refined` is `selected_candidate_one_core` rescaled with
  `RefinedProperties.at_viscosity`. `RefinedProperties.residual_origin_le_temporalDerivative`
  follows from `RefinedProperties.temporalDerivative_origin` and
  `RefinedProperties.force_origin_le`. `RefinedProperties.exists_stopped` is a corollary of
  `NavierStokesR3.ProblemStatement.CandidateProperties.exists_stopped` and of the origin formula.
* `breakdown_refined` strengthens `NavierStokesR3.breakdown_with_initial_rest`: the link is
  `RefinedProperties.initial_rest`.
* Used later in this folder: `NavierStokesR3.breakdown_scalar_rigid`,
  `NavierStokesR3.breakdown_not_rigid` and `NavierStokesR3.breakdown_coreIsBase` (through
  `selected_candidate_one_core`). In other folders:
  `NavierStokesR3.QuantitativeProperties.at_viscosity` uses `RefinedProperties.at_viscosity`,
  `NavierStokes.AnalyticForce.breakdown_companion` and
  `NavierStokes.Experiments.Zoom.exists_flow_zoom` use `breakdown_refined`,
  `NavierStokes.Experiments.Orders.residual_origin_le` is a corollary of
  `RefinedProperties.residual_origin_le_temporalDerivative`, and
  `NavierStokes.AnalyticForce.AnalyticCompanion.typeII` and
  `NavierStokes.Precision.Exponent.exists_time_left` use `RefinedProperties.typeII`.
* What the paper already has: three of the five properties are in the paper in qualitative
  form. The fields vanish on an initial time interval `[0, 1 - τ₀]` (Section 3.5;
  Proposition 10.1, (10.2)). The derivative limits of the force at `t = 1` vanish at the origin
  (Lemma 10.2, (10.6)). The corrections vanish between the axis and the active cone, at
  `X < X_a` (Proposition 9.9, Step 5, at a fixed `X_in` in `(0, X_a)`), and the velocity at the
  origin is that of the base flow (`NavierStokes.AnnularSlowBase.origin`, already in the
  library). The core as a ball on which the velocity is the base velocity is Claim A.1 of
  Constantin, Ignatova and Vicol, who derive it from the description of the construction. This
  module adds the number and the Lean proofs of the five statements for the fields of the
  three-dimensional theorem.

## What stays open

The statement is existential and does not name the fields. Its proof supplies the fields of the
proof of `NavierStokesR3.breakdown_with_initial_rest`: the compact fields of the selected
witness `NavierStokes.SelectedCandidateAssembly.selected_witness`, rescaled to viscosity `ν` by
(10.22). The properties are not statements about every flow with the properties of Theorem 1.1.

The number `5 × 10⁶⁹` is a lower bound for the first pulse band that the explicit conditions of
this proof force. It is not the time at which the flow starts, which is later and is not
computed, and it does not say that a construction of this kind could not start earlier. It
depends on choices of this library that the paper leaves open (the `2250` colours and the slot
centres, see `NavierStokes.SlotRadius`; the constant `M` and the polynomials of
`BasePhaseGeometry.LargeBand`) and on the normalization: in the theorem the fields are supported
in a fixed compact set, the cylinder `r ≤ 1/4`, `|z| ≤ 1/4` at viscosity one, and the parabolic
rescaling `u_L (t, x) = L u (1 + L² (t - 1), L x)`, `L ≥ 1`, keeps the viscosity, the singular
time and the zero datum and moves the rest time. The scale-free facts behind the number are in
`NavierStokes.FirstBand`: every pulse band `n` of the construction has `n ≥ 5 × 10⁶⁹`, carrier
frequency at least `n⁴`, and `√ε (n⁴ - 1) ≤ 1` for the small parameter `ε` of the band.

The constants `c`, `T`, `h` and `j` come from existence statements and are not numerically
specified. Only the velocity is shown to be axisymmetric on the core. The anisotropic bounds for
the angular mean, the first of the two features of the construction in the abstract of the paper of
Constantin, Ignatova and Vicol, are not proved; `typeII` is a lower bound at one point, a different
statement. The flatness of the force is at the one point `(1, 0)`. The only bounds for the force
near that point are the upper bounds that flatness and smoothness give
(`RefinedProperties.force_origin_le`): for the fields of this file, which are those that the
proof of Theorem 1.1 selects, no lower bound is proved, and the force is not shown to be nonzero
or non-analytic near that point. `NavierStokesR3.exists_gapped_flow_force_not_gevrey`, in
`NavierStokes.Robustness.StageWindow`, is about the stage fields of the same construction summed
with a schedule that waits: every force that gives them the properties of Theorem 1.1 is in no
Gevrey class near the point and is not real-analytic there. Those fields are not claimed to be
the fields of this file; the two schedules are not compared.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Section 3.5; Proposition 9.9, Step 2: the sum (9.21), and Step 5; Sections 10.1 to
  10.3: Proposition 10.1, (10.2), and Lemma 10.2, (10.6); Section 10.4: the rescaling (10.22).
* P. Constantin, M. Ignatova and V. Vicol, *Regularity of asymptotically axisymmetric solutions
  to the 3D Navier-Stokes equations with analytic forcing*,
  [arXiv:2609.20803v2](https://arxiv.org/abs/2609.20803v2). Exact axisymmetry on a core is the
  second of the two features of the construction that its abstract singles out.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokesR3

open ProblemStatement ViscosityScaling
open NavierStokes
open NavierStokes.CylindricalResidual (frame)

/-- Five properties of a velocity, a pressure and a force beyond those of Theorem 1.1: late rest
of the flow and of the force, a force that is flat at the singular point, an exactly axisymmetric
core, and the exact velocity at the origin. `NavierStokesR3.breakdown_refined` gives fields
that have them. -/
structure RefinedProperties (u : VelocityField) (p : PressureField) (f : VelocityField) :
    Prop where
  /-- The velocity and the pressure vanish at every time `t ≤ 1 - 2^(-5 × 10⁶⁹)`. -/
  rest : ∀ t : ℝ, t ≤ 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) → ∀ x : ℝ^3, u (t, x) = 0 ∧ p (t, x) = 0
  /-- The force vanishes at every time `t < 1 - 2^(-5 × 10⁶⁹)`. -/
  force_rest : ∀ t : ℝ, t < 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) → ∀ x : ℝ^3, f (t, x) = 0
  /-- All derivatives of the force vanish at the singular point `(1, 0)`. -/
  force_flat : FlatAt f ((1 : ℝ), (0 : ℝ^3))
  /-- For `t` close to `1` the velocity commutes with the rotations about the vertical axis on
  the ball `‖x‖ < c √(1 - t)`. -/
  core : ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ x : ℝ^3,
    ‖x‖ < c * Real.sqrt (1 - t) → ∀ θ : ℝ, u (t, frame θ x) = frame θ (u (t, x))
  /-- For `t` close to `1` the velocity at the origin is `j (1 - t)^(-(1/2 + h)) e_z`. -/
  origin : ∃ h j : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < j ∧ ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
    u (t, 0) = (j * (1 - t) ^ (-(1 / 2 + h))) • NavierStokes.ProblemStatement.coordinateVector 2

/-- Fields with `RefinedProperties` are at rest for `|t| ≤ 3/8`: the conclusion of
`NavierStokesR3.breakdown_with_initial_rest`.

Why it matters: so `breakdown_refined` contains the earlier statement with initial rest.
Proof idea: `2^(-5 × 10⁶⁹) ≤ 1/2`, hence `3/8 ≤ 1 - 2^(-5 × 10⁶⁹)`. -/
theorem RefinedProperties.initial_rest {u f : VelocityField} {p : PressureField}
    (r : RefinedProperties u p f) {t : ℝ} (ht : |t| ≤ 3 / 8) (x : ℝ^3) :
    u (t, x) = 0 ∧ p (t, x) = 0 := by
  have h2 : (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) ≤ 1 / 2 :=
    calc
      (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 2 := by norm_num
  exact r.rest t ((abs_le.1 ht).2.trans
    ((by norm_num : (3 / 8 : ℝ) ≤ 1 - 1 / 2).trans (sub_le_sub_left h2 1))) x

/-- **Faster than the self-similar rate at the origin.** For fields with `RefinedProperties`,
`√(1 - t) ‖u (t, 0)‖` tends to infinity as `t ↑ 1`.

Why it matters: the velocity at the origin grows faster than the self-similar rate
`(1 - t)^(-1/2)`, so the blowup is of type II at the origin. This is a lower bound at one
point. It is not the anisotropic bound for the angular mean of Constantin, Ignatova and Vicol.
Proof idea: by the origin formula the product is `j (1 - t)^(-h)` with `j > 0` and `h > 0`. -/
@[answers zoom : family]
theorem RefinedProperties.typeII {u f : VelocityField} {p : PressureField}
    (r : RefinedProperties u p f) :
    Tendsto (fun t : ℝ ↦ Real.sqrt (1 - t) * ‖u (t, 0)‖) (𝓝[<] 1) atTop := by
  obtain ⟨h, j, hh, -, hj, T, hT, ho⟩ := r.origin
  have hlim : Tendsto (fun t : ℝ ↦ j * (1 - t) ^ (-h)) (𝓝[<] 1) atTop := by
    have h0 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.2 (mem_Iio.1 ht)
    exact ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hh)).comp h0).const_mul_atTop hj
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)] with t ht hTt
  have ht : t < 1 := mem_Iio.1 ht
  have hTt : T < t := mem_Ioi.1 hTt
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hnorm : ‖NavierStokes.ProblemStatement.coordinateVector 2‖ = 1 := by
    simp [NavierStokes.ProblemStatement.coordinateVector]
  rw [ho t hTt ht, norm_smul, hnorm, mul_one, Real.norm_eq_abs,
    abs_of_pos (mul_pos hj (Real.rpow_pos_of_pos hτ _)), Real.sqrt_eq_rpow, mul_left_comm,
    ← Real.rpow_add hτ]
  congr 2
  ring

/-- **The time derivative of the velocity at the origin.** For fields with `RefinedProperties`
there are `0 < h ≤ 1/1000`, `j > 0` and `T < 1` such that
`∂ₜu (t, 0) = (1/2 + h) j (1 - t)^(-(3/2 + h)) e_z` for `T < t < 1`.

Why it matters: it is the size of the first term of the residual at the origin.
Proof idea: differentiate the origin formula in time. -/
theorem RefinedProperties.temporalDerivative_origin {u f : VelocityField} {p : PressureField}
    (r : RefinedProperties u p f) :
    ∃ h j : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < j ∧ ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      NavierStokes.ProblemStatement.temporalDerivative u t 0 =
        ((1 / 2 + h) * j * (1 - t) ^ (-(3 / 2 + h))) •
          NavierStokes.ProblemStatement.coordinateVector 2 := by
  obtain ⟨h, j, hh, hh', hj, T, hT, ho⟩ := r.origin
  refine ⟨h, j, hh, hh', hj, T, hT, fun t hTt ht ↦ ?_⟩
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have heq : (fun s : ℝ ↦ u (s, 0)) =ᶠ[𝓝 t] fun s ↦ (j * (1 - s) ^ (-(1 / 2 + h))) •
      NavierStokes.ProblemStatement.coordinateVector 2 := by
    filter_upwards [Ioo_mem_nhds hTt ht] with s hs
    exact ho s hs.1 hs.2
  have hpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (-(1 / 2 + h)))
      ((1 / 2 + h) * (1 - t) ^ (-(3 / 2 + h))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h2 := (Real.hasDerivAt_rpow_const (p := -(1 / 2 + h)) (Or.inl hτ.ne')).comp t h1
    have h3 : -(1 / 2 + h) * (1 - t) ^ (-(1 / 2 + h) - 1) * -1 =
        (1 / 2 + h) * (1 - t) ^ (-(3 / 2 + h)) := by
      rw [show -(1 / 2 + h) - 1 = -(3 / 2 + h) by ring]
      ring
    rw [h3] at h2
    exact h2
  have hder : HasDerivAt (fun s : ℝ ↦ (j * (1 - s) ^ (-(1 / 2 + h))) •
      NavierStokes.ProblemStatement.coordinateVector 2)
      (((1 / 2 + h) * j * (1 - t) ^ (-(3 / 2 + h))) •
        NavierStokes.ProblemStatement.coordinateVector 2) t := by
    convert (hpow.const_mul j).smul_const (NavierStokes.ProblemStatement.coordinateVector 2)
      using 2
    ring
  unfold NavierStokes.ProblemStatement.temporalDerivative
  rw [heq.fderiv_eq, hder.hasFDerivAt.fderiv]
  simp

/-- **The force at the origin is smaller than every power of `1 - t`.** For fields with
`RefinedProperties` and a smooth force, and for every `m`: `‖f (t, 0)‖ ≤ (1 - t)ᵐ / m!` for all
`t < 1` close to `1` (how close depends on `m`). The statement does not use the equation.

Why it matters: this upper bound is all that flatness gives about the force near the singular
point; no lower bound is proved from the five properties.
Proof idea: a smooth function that is flat at a point is at most `dᵐ / m!` at distance `d` from
it, near the point (`FlatAt.exists_norm_le`); the distance of `(t, 0)` to `(1, 0)` is `1 - t`. -/
theorem RefinedProperties.force_origin_le {u f : VelocityField} {p : PressureField}
    (r : RefinedProperties u p f) (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), ‖f (t, 0)‖ ≤ (1 - t) ^ m / m.factorial := by
  obtain ⟨ρ, hρ, -, hball⟩ := r.force_flat.exists_norm_le one_pos hf.contDiffOn m
  have hnear : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 - ρ < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hnear] with t ht hρt
  have ht : t < 1 := mem_Iio.1 ht
  have hdist : ‖((t, 0) : SpaceTime) - ((1 : ℝ), (0 : ℝ^3))‖ = 1 - t := by
    rw [Prod.mk_sub_mk, sub_zero, Prod.norm_def, norm_zero, Real.norm_eq_abs,
      abs_sub_comm, abs_of_pos (sub_pos.2 ht)]
    exact max_eq_left (sub_pos.2 ht).le
  have hmem : ((t, 0) : SpaceTime) ∈ Metric.ball ((1 : ℝ), (0 : ℝ^3)) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, hdist]
    linarith
  simpa only [hdist] using hball _ hmem

/-- **Cancellation at the origin.** For fields with the properties of Theorem 1.1 at viscosity
`ν` and `RefinedProperties`, and for every `m`: for all `t < 1` close to `1` (how close depends on
`m`), the residual `∂ₜu + (u · ∇) u - ν Δu + ∇p` at the origin is at most `(1 - t)ᵐ` times the
norm of its first term `∂ₜu (t, 0)`, which is `(1/2 + h) j (1 - t)^(-(3/2 + h))`. So the four terms
of the residual cancel to every order at the origin.

Why it matters: at the point where the velocity blows up, the force is smaller than every power
of the time left times one single term of the equation. The statement is for flows with
`RefinedProperties`, at the one point `x = 0`.
Proof idea: the residual is the force, which is at most `(1 - t)ᵐ / m!` (`force_origin_le`),
and the time derivative has norm at least one for `t` close to `1`
(`temporalDerivative_origin`). -/
@[answers force : family]
theorem RefinedProperties.residual_origin_le_temporalDerivative {ν : ℝ} {u f : VelocityField}
    {p : PressureField} {K : Set ℝ^3} (hc : CandidateProperties ν u p f K)
    (r : RefinedProperties u p f) (m : ℕ) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), ‖navierStokesResidual ν u p t 0‖ ≤
      (1 - t) ^ m * ‖NavierStokes.ProblemStatement.temporalDerivative u t 0‖ := by
  obtain ⟨h, j, hh, -, hj, T, hT, hd⟩ := r.temporalDerivative_origin
  have hlarge : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 - ((1 / 2 + h) * j) ^ ((3 / 2 + h)⁻¹) < t := by
    refine mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ?_)
    have : 0 < ((1 / 2 + h) * j) ^ ((3 / 2 + h)⁻¹) :=
      Real.rpow_pos_of_pos (mul_pos (by linarith) hj) _
    linarith
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one' ℝ)),
    r.force_origin_le hc.force_smooth m, hlarge] with t ht hTt ht0 hforce hbig
  have ht : t < 1 := mem_Iio.1 ht
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hc0 : 0 < (1 / 2 + h) * j := mul_pos (by linarith) hj
  have he : 0 < 3 / 2 + h := by linarith
  have hnorm : ‖NavierStokes.ProblemStatement.coordinateVector 2‖ = 1 := by
    simp [NavierStokes.ProblemStatement.coordinateVector]
  -- The time derivative has norm at least one: `(1 - t)^(3/2 + h) ≤ (1/2 + h) j`.
  have hsmall : (1 - t) ^ (3 / 2 + h) ≤ (1 / 2 + h) * j := by
    have h1 : 1 - t ≤ ((1 / 2 + h) * j) ^ ((3 / 2 + h)⁻¹) := by linarith
    calc
      (1 - t) ^ (3 / 2 + h) ≤ (((1 / 2 + h) * j) ^ ((3 / 2 + h)⁻¹)) ^ (3 / 2 + h) :=
        Real.rpow_le_rpow hτ.le h1 he.le
      _ = (1 / 2 + h) * j := by
        rw [← Real.rpow_mul hc0.le, inv_mul_cancel₀ he.ne', Real.rpow_one]
  have hone : 1 ≤ ‖NavierStokes.ProblemStatement.temporalDerivative u t 0‖ := by
    rw [hd t (mem_Ioi.1 hTt) ht, norm_smul, hnorm, mul_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos hc0 (Real.rpow_pos_of_pos hτ _)), Real.rpow_neg hτ.le,
      ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hτ _), one_mul]
    exact hsmall
  have hfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast m.factorial_pos
  -- The residual at the origin is the force, which is at most `(1 - t)ᵐ / m!`.
  rw [hc.navier_stokes t ⟨mem_Ioi.1 ht0, ht⟩ 0]
  calc
    ‖f (t, 0)‖ ≤ (1 - t) ^ m / m.factorial := hforce
    _ ≤ (1 - t) ^ m := div_le_self (by positivity) hfac
    _ ≤ (1 - t) ^ m * ‖NavierStokes.ProblemStatement.temporalDerivative u t 0‖ :=
      le_mul_of_one_le_right (by positivity) hone

/-- **Stopped flows reach the speed of the blowup.** For fields with the properties of
Theorem 1.1 at viscosity `ν > 0` and `RefinedProperties` there are `0 < h ≤ 1/1000`, `j > 0` and
`T < 1` such that, for all times `T < T₁ < T₂ < 1` with `T₁ > 0`, there is a smooth force `g` of
compact support in positive time that equals `f` for `t ≤ T₁` and vanishes for `t ≥ T₂`, and a
global smooth solution `s` of uniformly bounded energy for `g`, from rest, with three properties:
it is at rest for `t ≥ T₂`; `s.velocity (T₁, 0) = j (1 - T₁)^(-(1/2 + h)) e_z`; and every global
smooth solution of uniformly bounded energy for `g`, from rest, has the velocity of `s` at every
time `t ≥ 0`. The force `g` is not a cutoff of `f`: it contains terms that brake the flow
(`ProblemStatement.CandidateProperties.exists_stopped`).

Why it matters: a flow that is stopped late has reached the speed `j (1 - T₁)^(-(1/2 + h))` at
the origin, which is as large as one likes, and every global smooth solution of bounded energy
for its force still has this velocity.
Proof idea: `ProblemStatement.CandidateProperties.exists_stopped`. The stopped solution equals
the flow until `T₁`, where the origin formula holds. -/
@[answers truncation : family]
theorem RefinedProperties.exists_stopped {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set ℝ^3} (hc : CandidateProperties ν u p f K) (hν : 0 < ν)
    (r : RefinedProperties u p f) :
    ∃ h j : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < j ∧ ∃ T : ℝ, T < 1 ∧
      ∀ T₁ T₂ : ℝ, 0 < T₁ → T < T₁ → T₁ < T₂ → T₂ < 1 →
        ∃ g : VelocityField, ContDiff ℝ ∞ g ∧ CompactPositiveTimeSupport g ∧
          (∀ t : ℝ, t ≤ T₁ → ∀ x : ℝ^3, g (t, x) = f (t, x)) ∧
          (∀ t : ℝ, T₂ ≤ t → ∀ x : ℝ^3, g (t, x) = 0) ∧
          ∃ s : GlobalFiniteEnergySolution ν g,
            (∀ t : ℝ, T₂ ≤ t → ∀ x : ℝ^3, s.velocity (t, x) = 0) ∧
            s.velocity (T₁, 0) =
              (j * (1 - T₁) ^ (-(1 / 2 + h))) •
                NavierStokes.ProblemStatement.coordinateVector 2 ∧
            ∀ v : GlobalFiniteEnergySolution ν g, ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ^3,
              v.velocity (t, x) = s.velocity (t, x) := by
  obtain ⟨h, j, hh, hh', hj, T, hT, ho⟩ := r.origin
  refine ⟨h, j, hh, hh', hj, T, hT, fun T₁ T₂ h0 hT₁ h12 h2 ↦ ?_⟩
  obtain ⟨g, hg, hgs, hgf, hg0, s, hsu, hs0, -, huniq⟩ := hc.exists_stopped h0 h12 h2
  exact ⟨g, hg, hgs, hgf, hg0, s, fun t ht x ↦ (hs0 t ht x).1,
    (hsu T₁ le_rfl 0).1.trans (ho T₁ hT₁ (h12.trans h2)), huniq hν⟩

/-- The spatial rescaling (10.22) keeps `RefinedProperties`, for every viscosity `ν > 0`, when
the force is smooth.

Why it matters: the properties are proved at viscosity one and hold at every viscosity.
Proof idea: the rescaling keeps the time, multiplies the fields by constants and dilates space
by `√ν`. The radius of the core and the amplitude `j` are multiplied by `√ν`. -/
theorem RefinedProperties.at_viscosity {u f : VelocityField} {p : PressureField}
    (r : RefinedProperties u p f) (hf : ContDiff ℝ ∞ f) {ν : ℝ} (hν : 0 < ν) :
    RefinedProperties (scaledVelocity ν u) (scaledPressure ν p) (scaledVelocity ν f) := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  refine ⟨fun t ht x ↦ ?_, fun t ht x ↦ ?_, LateRest.flatAt_rescale hf r.force_flat _ _, ?_, ?_⟩
  · simp only [scaledVelocity, scaledPressure, ViscosityScaling.rescale, (r.rest t ht _).1,
      (r.rest t ht _).2, smul_zero, and_self]
  · simp only [scaledVelocity, ViscosityScaling.rescale, r.force_rest t ht _, smul_zero]
  · obtain ⟨c, hc, T, hT, hcore⟩ := r.core
    refine ⟨c * Real.sqrt ν, mul_pos hc hs, T, hT, fun t hTt ht x hx θ ↦ ?_⟩
    have hx' : ‖(Real.sqrt ν)⁻¹ • x‖ < c * Real.sqrt (1 - t) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_mul_lt_iff₀ hs]
      calc
        ‖x‖ < c * Real.sqrt ν * Real.sqrt (1 - t) := hx
        _ = Real.sqrt ν * (c * Real.sqrt (1 - t)) := by ring
    simp only [scaledVelocity, ViscosityScaling.rescale]
    rw [← map_smul, hcore t hTt ht _ hx' θ, map_smul]
  · obtain ⟨h, j, hh, hh', hj, T, hT, ho⟩ := r.origin
    refine ⟨h, Real.sqrt ν * j, hh, hh', mul_pos hs hj, T, hT, fun t hTt ht ↦ ?_⟩
    simp only [scaledVelocity, ViscosityScaling.rescale, smul_zero, ho t hTt ht, smul_smul,
      mul_assoc]

/-- **Viscosity one.** There are a velocity, a pressure, a force and a compact set with the
properties of Theorem 1.1 at viscosity one and `RefinedProperties`, such that for `t` close to
`1` the velocity equals the base velocity of the selected construction on a ball
`‖x‖ < c √(1 - t)`. The proof takes the compact fields of the selected witness.

Why it matters: it is the case of viscosity one of `breakdown_refined`, with the velocity on
the core named; `NavierStokesR3.breakdown_coreIsBase` uses that.
Proof idea: rest before the first cutoff scale, with `FirstBand.qbig_le`; flatness from the
vanishing derivative limits of the force; the core from `AxisymmetricCore.exists_core`; the
velocity at the origin from `AnnularSlowBase.origin`. -/
theorem selected_candidate_one_core :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties 1 u p f K ∧ RefinedProperties u p f ∧
      ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ x : ℝ^3,
        ‖x‖ < c * Real.sqrt (1 - t) →
        u (t, x) = AnnularSlowBase.velocity CorrectionInitialization.SelectedPrimary.certificate
          CorrectionInitialization.SelectedPrimary.modulation
          CorrectionInitialization.SelectedPrimary.upper
          SelectedCandidateConstruction.selectedBudget (t, x) := by
  obtain ⟨a, hs, ea, eb, ep, forcing, hc, hf, -, -, hjets⟩ :=
    SelectedCandidateAssembly.selected_witness
  obtain ⟨-, hpos, -, hmono, -, hgap, -, -⟩ := hs
  have hh := CorrectionInitialization.SelectedPrimary.outgoing.data.h_pos
  have hh1 := CorrectionInitialization.SelectedPrimary.outgoing.data.h_lt_half
  have hcand := SelectedCandidate.of_localized_fields hc hf
  have hq : SelectedCandidateConstruction.qbig SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold ≤ (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) :=
    FirstBand.qbig_le _ _
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) := zpow_pos (by norm_num) _
  let ar : ℕ → ℝ := fun j ↦ (a j : ℝ)
  let q := PhysicalWaveSum.physicalQ CorrectionInitialization.SelectedPrimary.h
  let ASum := SolenoidalDiagonal.potentialSum ar q
    (SelectedCandidateAssembly.potentialStages SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold
      SelectedCandidateConstruction.selectedThreshold_geometry)
  let BSum := SolenoidalDiagonal.potentialSum ar q
    (SelectedCandidateAssembly.directStages SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold
      SelectedCandidateConstruction.selectedThreshold_geometry)
  let PSum := SolenoidalDiagonal.potentialSum ar q
    (SelectedCandidateAssembly.pressureStages SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold
      SelectedCandidateConstruction.selectedThreshold_geometry)
  -- late rest: before the first cutoff scale every cut stage vanishes
  have hrest : ∀ t : ℝ, t ≤ 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ)) → ∀ x : ℝ^3,
      R3CompactCandidate.velocity ASum BSum (t, x) = 0 ∧
        R3CompactCandidate.pressure PSum (t, x) = 0 := by
    intro t ht x
    have hw : ((t, x) : SpaceTime).1 < 1 - 1 / (a 0 : ℝ) := by
      have h0 := hgap 0
      change t < 1 - 1 / (a 0 : ℝ)
      linarith
    exact ⟨LateRest.velocity_eq_zero
        (LateRest.potentialSum_eventually_zero hh hh1 hpos hmono.monotone _ hw)
        (LateRest.potentialSum_early hh hh1 hpos hmono.monotone _ hw),
      LateRest.pressure_eq_zero (LateRest.potentialSum_early hh hh1 hpos hmono.monotone _ hw)⟩
  -- the core: near the axis the velocity is the base velocity
  obtain ⟨c, hc0, T, hT, hcore⟩ := AxisymmetricCore.exists_core
    (SelectedCandidateAssembly.exteriorStages SelectedCandidateConstruction.selectedBudget
      SelectedCandidateConstruction.selectedThreshold
      SelectedCandidateConstruction.selectedThreshold_geometry) hmono (hpos 0)
  -- the five properties: rest, rest of the force, flatness, the axisymmetric core, the origin
  refine ⟨_, _, _, _, hcand, ⟨hrest, ?_, ?_, ⟨c, hc0, T, hT, fun t hTt ht x hx θ ↦ ?_⟩, ?_⟩,
    c, hc0, T, hT, hcore⟩
  · exact hcand.force_eq_zero_of_rest (by linarith) fun t ht x ↦ hrest t ht.le x
  · exact LateRest.flatAt_compactForce hf fun n ↦ by rw [hjets n 0, LateRest.boundaryLimits_zero]
  · rw [hcore t hTt ht x hx, hcore t hTt ht _ (by rwa [AxisymmetricCore.norm_frame])]
    exact AxisymmetricCore.annularVelocity_frame _ _ _ _ ht θ x
  · refine ⟨CorrectionInitialization.SelectedPrimary.h,
      CorrectionInitialization.SelectedPrimary.nominal.axis.j, hh,
      CorrectionInitialization.SelectedPrimary.nominal.axis.small.h_le,
      CorrectionInitialization.SelectedPrimary.nominal.axis.small.j_pos, T, hT,
      fun t hTt ht ↦ ?_⟩
    have h0 : ‖(0 : ℝ^3)‖ < c * Real.sqrt (1 - t) := by
      rw [norm_zero]
      exact mul_pos hc0 (Real.sqrt_pos.2 (sub_pos.2 ht))
    rw [hcore t hTt ht 0 h0, AnnularSlowBase.origin _ _ _ _ ht, mul_comm]
    rfl

/-- **Theorem 1.1 with further properties of the flow.** For every viscosity `ν > 0` there are a
velocity, a pressure, a force and a compact set with the properties of Theorem 1.1, no global
smooth solution of bounded energy for this force and zero datum, and `RefinedProperties`: the
velocity and the pressure vanish at every time `t ≤ 1 - 2^(-5 × 10⁶⁹)`, the force at every time
`t < 1 - 2^(-5 × 10⁶⁹)`; all derivatives of the force vanish at the singular point `(1, 0)`; for
`t` close to `1` the velocity commutes with the rotations about the vertical axis on a ball
`‖x‖ < c √(1 - t)` and equals `j (1 - t)^(-(1/2 + h)) e_z` at the origin, with `0 < h ≤ 1/1000`
and `j > 0`.

The proof supplies the fields of the proof of `NavierStokesR3.breakdown_with_initial_rest`. The
number is a lower bound forced by the explicit conditions of that proof, in its normalization; it
is not the time at which the flow starts.

Why it matters: it records for the constructed flow when the motion can start, that the force
is flat at the singular point, that the flow is exactly axisymmetric on a core, and the exact
velocity at the origin. The later results on the constructed flow start from these five
properties. The core and the origin formula hold on left neighbourhoods of time one whose size
is not given.
Proof idea: the fields of `selected_candidate_one_core` at viscosity one, rescaled by (10.22);
the rescaling keeps the five properties (`RefinedProperties.at_viscosity`). -/
@[answers analytic zoom : construction]
theorem breakdown_refined (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      RefinedProperties u p f := by
  obtain ⟨u, p, f, K, hc, hr, -⟩ := selected_candidate_one_core
  exact ⟨_, _, _, _, candidate_at_viscosity hc hν,
    fun ⟨v⟩ ↦ hc.no_global_solution_one ⟨normalizedGlobalSolution hν v⟩,
    hr.at_viscosity hc.force_smooth hν⟩

end NavierStokesR3
