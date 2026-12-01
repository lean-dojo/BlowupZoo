/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.GaussianError
import NavierStokes.Robustness.ReducedPulse
import PDE.Analysis.Evolution.Hilbert.Propagator.Envelope
import Questions.NavierStokes

/-!
# Gaussian bounds in the band index for the growth of a seed of the pulse equation

## Motivation

Question `perturbation` (Hou's first question; thought experiment `perturb`): if a small error
is put into one wave of the construction early in its slot of fast time, how large is it at the
middle of the slot? This module answers for the equation of the wave alone. Each oscillatory
pulse of Section 7 of the paper is a solution of the linear amplitude equation (7.5) on a slot
`[0, L_s]` of fast time. The module bounds the growth of a seed of that equation from below and
from above by Gaussians in the band index `n`. The equation is an ordinary differential equation
for the amplitudes of one harmonic of one wave at one slow point. It is not the linearized
Navier–Stokes equations, and no statement here is about a perturbed flow.

## The idea

In the moving frame the equation of the harmonic `m` is a system for two real amplitudes, a
growing coordinate `z₊` and a decaying coordinate `z₋`. It is the two-mode system (7.17),
`z' = (diag (λ - m² d, -λ - m² d) + R) z`, with error entries `|R_ab| ≤ C / S` and damping
`|d - d_ref| ≤ D / S` on a slot of length at most `L S`. The reference envelope `P` of (7.12)
solves the scalar equation `P' = (λ - d_ref) P` and is `1` at the midpoint of the slot.

The bound from below is for the first harmonic, on a scale `S` with
`2 coneConstant lamMin C ≤ S`, where `λ ≥ lamMin > 0`. The cone `0 < z₊`, `|z₋| ≤ z₊` around the
growing direction is invariant: on its boundary the gap `2 λ` between the rates of the two
coordinates is larger than what the errors can add, so a solution cannot leave. Inside the cone
`z₊` solves the equation of `P` up to a relative error `(D + 2C) / S`. So for every solution
whose seed at a time `a` lies in the cone, the quotient `z₊ (t) / z₊ (a)` lies between
`exp (-(D + 2C) L) · P t / P a` and `exp ((D + 2C) L) · P t / P a` at every later time `t` of
the slot.

The bound from above is for every nonzero harmonic and needs no cone condition. The energy
inequality of the system bounds the growth of `‖z‖ / P`. Every solution with a continuous
source satisfies the Duhamel bound of `norm_le_envelope_integral`, whatever its seed; without a
source the bound says that the norm grows by at most `exp ((D + 4C) L) · P t / P a`. The three
constants do not depend on the scale `S`.

With the Gaussian bounds (7.16) of the envelope this reads, for a pulse of band `n` and a seed
time `v₀` before the midpoint of the slot with `c₁ L_s ≤ L_s / 2 - v₀ ≤ c₂ L_s`: if the band has
the cone condition and the seed lies in the cone, then
`z₊ (L_s / 2) ≥ lowerFactor · exp (4 c₁² slowRate (1/M) u r₀ n²) · z₊ (v₀)` for the first
harmonic; for every band, every nonzero harmonic and every seed,
`‖z (L_s / 2)‖ ≤ upperFactor · exp (4 c₂² fastRate M u r₀ n²) · ‖z v₀‖`.

In this file `u` is the schedule magnitude `u∗` of (7.2), `M` the common bound of the prepared
geometry, `r₀` the slot radius, `T_g = 4 + √2`, `K = 2 r₀ T_g`, `C = modalConstant M u` and
`E = dampingConstant M`; `z₊ = z 0` is the growing and `z₋ = z 1` the decaying coordinate. The
statements for the two-mode system have the constants `C`, `D`, `L`; those for a frame and for
a family have `C`, `E`, `K` in their place.

## Main results

* **definition** `NavierStokes.Amplification.lowerFactor`,
  `NavierStokes.Amplification.upperFactor`: `lowerFactor M u r₀ = exp (-(E + 2C) K)` and
  `upperFactor M u r₀ = exp ((E + 4C) K)`, the two constants. They do not depend on the band.

The two-mode system (general in the coefficients; in `cone_invariant` and `cone_growth` the
coefficient is continuous on `[a, b]`):

* **general lemma** `NavierStokes.Amplification.cone_invariant`: the cone `|z₋| ≤ r z₊`, `z₊ > 0` is
  invariant when the eigenvalue is at least `lamMin`, the error entries are at most `eps` and
  `eps (1 + r)² < 2 lamMin r`.
* **general lemma** `NavierStokes.Amplification.cone_growth`: if the eigenvalue is at least
  `lamMin > 0`, the error entries are at most `C / S`, the damping is within `D / S` of the
  reference damping, `b - a ≤ L S` and `2 coneConstant lamMin C ≤ S`, then every solution on
  `[a, b]` whose seed satisfies `0 < z₊ (a)` and `|z₋ (a)| ≤ z₊ (a)` stays in that cone and
  satisfies `exp (-(D + 2C) L) (z₊ (a) / P a) P t ≤ z₊ (t) ≤ exp ((D + 2C) L) (z₊ (a) / P a) P t`.
* **general lemma** `NavierStokes.Amplification.norm_le_envelope_integral`: if the eigenvalue is
  nonnegative, the error entries are at most `C / S`, the damping is at least the reference
  damping minus `D / S` and `b - a ≤ L S`, then every solution of `z' = A z + f`, for every seed
  and every continuous source `f`, satisfies
  `‖z t‖ ≤ exp ((D + 4C) L) P t (‖z a‖ / P a + ∫ s in a..t, ‖f s‖ / P s)`. For `f = 0` this
  is the bound (7.19) for the propagator with its constant. No cone condition enters.

One frame (`PrimaryODE.FrameData`), with the reference eigenvalue and the reference envelope:

* **family** `NavierStokes.Amplification.frame_cone_growth`: the cone statement for every
  solution of the modal equation of the first harmonic on a subinterval `[v₀, v₁]` of the slot,
  under the cone condition `2 coneConstant (eigenGap λ u) C ≤ S`.
* **family** `NavierStokes.Amplification.frame_norm_le_integral`: the upper bound for every
  nonzero harmonic, with a source.
* **family** `NavierStokes.Amplification.primary_hasDerivAt`,
  `NavierStokes.Amplification.primary_cone`: if the coefficient of the first harmonic is
  continuous on `U ×ˢ [a, b]` and `p ∈ U`, the primary pulse of Lemma 7.4 solves the modal
  equation at `p` on `[a, b]`; under the cone condition it lies in the cone at every slot time,
  so the cone statement applies to it on every subinterval.
* **family** `NavierStokes.Amplification.radialPrimary_le_envelope`: under the cone condition,
  the radial component `x` of the primary pulse is at most `primaryUpper C E K · P`.

A phase family `BasePhaseGeometry.FamilyData D h r₀ u M` on large bands, member `i` of band `n`
with slot length `ell`, a point of its carrier:

* **family** `NavierStokes.Amplification.family_cone_growth`,
  `NavierStokes.Amplification.family_norm_le_integral`: the two statements on
  `[v₀, v₁] ⊆ [0, ell]` with the constants `C = modalConstant M u`, `E = dampingConstant M`,
  `K = 2 r₀ T_g`; the first one at a band with the cone condition
  `2 coneConstant (eigenGap (1/M) u) C ≤ n²`.
* **family** `NavierStokes.Amplification.family_amplification`: for a solution of the first
  harmonic on `[v₀, ell / 2]` with seed in the cone and `c ell ≤ ell / 2 - v₀`, at a band with
  the cone condition:
  `lowerFactor M u r₀ · exp (4 c² slowRate (1/M) u r₀ n²) · z₊ (v₀) ≤ z₊ (ell / 2)`.
* **family** `NavierStokes.Amplification.family_norm_le`: for a solution of any harmonic `m ≠ 0`
  on `[v₀, ell / 2]` with `ell / 2 - v₀ ≤ c ell`, every seed and every member:
  `‖z (ell / 2)‖ ≤ upperFactor M u r₀ · exp (4 c² fastRate M u r₀ n²) · ‖z v₀‖`.
* **family** `NavierStokes.Amplification.family_primary_cone`: at a band with the cone condition
  the primary pulse of the member solves the modal equation of the first harmonic at every slot
  time and lies in the cone there. So the hypotheses of `family_cone_growth`,
  `family_amplification` and `family_seed_ratio` on the solution hold for it, on every
  subinterval of the slot.
* **family** `NavierStokes.Amplification.family_radialPrimary_le_envelope`,
  `NavierStokes.Amplification.family_seed_ratio`: at a band with the cone condition the radial
  component `x` of the primary pulse is at most `primaryUpper C E K · P`; a second solution `w`
  with seed in the cone at `v₀` satisfies
  `(2/3) lowerFactor² exp (4 c² slowRate (1/M) u r₀ n²) w₊ (v₀) ≤ w₊ (ell / 2) / x (ell / 2)`:
  the growing coordinate of a perturbation of absolute size `w₊ (v₀)` at slot time `v₀` is, at
  the midpoint of the slot, at least this multiple of the radial component of the pulse. The
  quotient `w₊ / x` at equal times is not shown to grow: the pulse and the perturbation are
  amplified by the same envelope.

The selected construction of Theorem 1.1:

* **construction** `NavierStokes.Amplification.selected_amplification`,
  `NavierStokes.Amplification.selected_norm_le`: the two Gaussian statements for every label,
  both columns and every point of the chart carrier; the lower bound for labels with
  `GaussianError.LargeLabel`, which is the cone condition of the band.
* **construction** `NavierStokes.Amplification.exists_band_amplification`: there is a band `N`
  such that the lower bound holds for every label of band at least `N`. The band is not
  computed.
* **construction** `NavierStokes.Amplification.selected_seed_ratio`: the statement of
  `family_seed_ratio` for the pulses of the selected construction, with the pulse at the
  midpoint of its slot written as `PrimaryPulseBounds.normalizedPulse` at the normalized slot
  time `1/2`.

With `c = 1/2` the seed time is the start of the slot; the switch-on window of the time cutoff,
`ell / 6 < v₀ < 3 ell / 10`, has `1/5 < 1/2 - v₀ / ell < 1/3`.

## Relations

* The lower bounds form a chain in which each statement is a corollary of the one before it:
  `cone_invariant`, `cone_growth`, `frame_cone_growth`, `family_cone_growth`,
  `family_amplification` (with the upper Gaussian bound `NavierStokes.PulseSeed.envelope_le` of
  the envelope), `selected_amplification`, `exists_band_amplification` (with
  `NavierStokes.GaussianError.exists_largeLabel`).
* The upper bounds form a second chain of the same kind: `norm_le_envelope_integral`,
  `frame_norm_le_integral`, `family_norm_le_integral`, `family_norm_le` (with the lower Gaussian
  bound `NavierStokes.PulseSeed.le_envelope`), `selected_norm_le`.
* `family_seed_ratio` follows from `family_amplification`, `family_radialPrimary_le_envelope`
  and `NavierStokes.SeedLowerBound.family_radialPrimary_ge`; `selected_seed_ratio` is its case
  for the selected construction.
* `cone_growth` extends `NavierStokes.GrowingMode.scaled_growing_mode_bounds` of the default
  library from seeds with `z₋ (a) = 0` to every seed of the cone: for `z₋ (a) = 0` its two
  bounds are the envelope bounds of that theorem. That theorem also gives the narrower cone
  `|z₋| ≤ (coneConstant lamMin C / S) z₊`, which `cone_growth` does not.
* `radialPrimary_le_envelope` is the upper half of (7.21), from
  `NavierStokes.PrimaryODE.primary_bounds`;
  `NavierStokes.SeedLowerBound.radialPrimary_ge_envelope` is the lower half.
* The upper bound uses `NavierStokes.MovingFrameODE.modal_energy_le` and
  `PDE.Analysis.Evolution.norm_le_envelope_mul_integral`.
* No module of the libraries imports this one.

## What stays open

* These are statements about the amplitude equation (7.5), in the form (7.13) and (7.17), at one
  slow point, in the amplitude norm (the Euclidean norm of the two frame coordinates). They are
  not statements about the solution operator of the linearized Navier–Stokes equations in a
  norm on space. The amplitude equation is the principal part (9.1) of the linearization at the
  background `(u_B, p_B)` of Proposition 5.5, with the chart velocity `(b, V, G)`, for one
  harmonic of one label; the terms it leaves out are (9.2), estimated in Proposition 9.1 of the
  paper and not used here. It is not the linearization at the solution of Theorem 1.1, which
  also contains the waves (Lemma 9.2).
* The slot time is fast time along one path on the auxiliary torus with the slow point fixed
  (6.21). Two slot times are not shown to be two times of one perturbation of the flow. That
  needs a two-sided comparison of the propagator of the linearized equations over a whole slot
  with the ratio of the envelope, which is proved neither here nor in the paper.
* Nothing is proved about the nonlinear flow with a fixed force.
* The pressure is not fixed. The two frame coordinates describe an amplitude that is orthogonal
  to the phase normal, and the pressure coefficient of (7.5) is eliminated: it is determined by
  the amplitude. A perturbation with a prescribed pressure, or with a component along the phase
  normal, is not covered.
* The solutions are real: `z` has two real coordinates. The amplitudes of (7.5) are complex
  vectors; nothing is stated for a complex amplitude.
* There is no lower bound for a seed outside the cone `|z₋| ≤ z₊`, `z₊ > 0`, and none for a
  harmonic other than the first.
* The cone condition (`2 coneConstant lamMin C ≤ S` for the two-mode system, with
  `eigenGap λ u` for a frame, `2 coneConstant (eigenGap (1/M) u) C ≤ n²` for a family) is a
  hypothesis of the lower bounds and of the statements on the primary pulse (`cone_growth`,
  `frame_cone_growth`, `primary_cone`, `radialPrimary_le_envelope`, `family_cone_growth`,
  `family_amplification`, `family_primary_cone`, `family_radialPrimary_le_envelope`,
  `family_seed_ratio`, `selected_amplification`, `selected_seed_ratio`). It is sufficient, not
  necessary: the proof of `cone_growth` uses `2 C < lamMin S` only. For the selected
  construction it holds from some band on, which is not computed. The proof of
  `PrimaryTargetBounds.exists_constructed_bounds`, from which the selected construction is
  chosen, takes its band threshold above a threshold for a condition of this kind, with a
  compactness constant in the place of `eigenGap (1/M) u`; but the records
  `PrimaryGeometryAssembly.Prepared` and `SelectedPrimary.Choice` keep no such field. This is
  why the selected statements have the hypothesis `GaussianError.LargeLabel` or a band
  threshold.
* The constants `M`, `u`, `r₀` come from existence statements; `lowerFactor` and `upperFactor`
  are formulas, not computed values, and they are far from one. The exponent `(E + 2 C) K`
  contains
  `E K` with `E = dampingConstant M = 4 M (6 M + 5) phaseConstant M`, where
  `phaseConstant M ≥ 256 M²⁰`, and `K = 2 r₀ T_g ≥ T_g / M` when `1 / (2 r₀) ≤ M`; and
  `M ≥ 4,557,000` for the selected construction (`FirstBand.M_lower_of_slots`). So the lower
  bound exceeds one only for bands with `4 c² slowRate (1/M) u r₀ n² > (E + 2 C) K`. Such a
  band is not computed, and it lies above the threshold of the cone condition (these two
  remarks are computations by hand, not theorems of this file). On the bands below it the
  proved lower factor is less than one.
* The two exponents do not match: the lower bound has the rate `slowRate (1/M) u r₀` and the
  upper bound the rate `fastRate M u r₀`, and
  `fastRate M u r₀ = T_g (3 (1 + u²)^(3/2) / 2 + 3) M² · slowRate (1/M) u r₀`, a factor of at
  least `(9 T_g / 2) M²` (a computation by hand from `PulseSeed.fastRate_eq` and
  `PulseSeed.slowRate_eq`; this identity is not a theorem).
* No statement says that the quotient of a perturbation and the pulse grows along the slot.
  `family_seed_ratio` compares the perturbation at the midpoint with its own seed, in units of
  the pulse at the midpoint. The midpoint is the maximum of the reference envelope
  (`PrimaryPulseBounds.referenceP_le_one`, `ReducedPulse.referenceP_mid`); it is not shown to
  be the maximum of the pulse.
* The wave of the construction is not a solution of the modal equation alone: it is the
  amplitude of Proposition 7.5 times the time cutoff (6.16) times the pulse, plus the curl
  correction of Lemma 7.7. The statements here are for solutions without the cutoff. At the
  start of the slot the time cutoff vanishes, so the seed `P(0)` of the primary pulse is not a
  value that the wave takes.
* The statements are for every function `z` that solves the modal equation. That a solution
  with a prescribed seed exists is not stated here; `PrimaryODE.solution` is the solution of
  the library for a given seed and source. The primary pulse is a solution with seed in the
  cone (`primary_cone`, `family_primary_cone`).

## Implementation notes

`cone_invariant` repeats the barrier argument of the private `positive_invariant_cone` of
`NavierStokes.Profiles.Axis.Natural.GrowingMode` (about seventy lines) for a seed inside the
cone; that lemma is the case `z₋ (a) = 0`. The second half of the proof of `cone_growth`
repeats the second half of the proof of `GrowingMode.scaled_growing_mode_bounds` with the cone
of width one. One theorem in `GrowingMode` for a cone of width `r ≤ 1` would have both as
cases; this file may not change the default library. It uses these lemmas of that library:
`linear_solution_ne_zero`, `cone_boundary_derivative_negative`, `scalar_envelope_comparison`,
`relative_error_of_cone` of `NavierStokes.Profiles.Axis.Natural.GrowingMode`;
`solution_hasDerivAt` of `NavierStokes.Waves.Primary.Dynamics.ODE`. The upper bound is LeanPDE's
`PDE.Analysis.Evolution.norm_le_envelope_mul_integral` with the energy inequality
`MovingFrameODE.modal_energy_le`. The statements are about the two frame coordinates `z` of an
amplitude; `PrimaryODE.ambientSolution_hasDerivAt` writes the modal equation as (7.13) for the
amplitude in ambient coordinates.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.1: the amplitude equation (7.5) and Lemma 7.1, (7.10), (7.11). Section 7.2: the
  envelope (7.12); Proposition 7.2 with the equation (7.13), the frame form (7.17), the
  propagator bound (7.19) and the Gaussian bounds (7.16); Lemma 7.4 with the bounds (7.21).
  Section 7.3: Proposition 7.5. Section 7.4: Lemma 7.7. Section 6.2: the time cutoff (6.16).
  Section 6.3: the path (6.21). Section 9.1: the principal operator (9.1), the remainder (9.2),
  Proposition 9.1 and Lemma 9.2. Proposition 5.5: the background.
-/

open NavierStokes.PhaseCalculus (Slow)

noncomputable section

namespace NavierStokes.Amplification

open Set
open scoped InnerProductSpace
open GrowingMode (State modalOperator coneConstant)
open PrimaryPulseBounds (referenceP)
open ViscousPropagator (referenceEigenvalue referenceViscosity)
open SeedLowerBound (eigenGap coneConstant_anti)

open NavierStokes.GrowingMode (linear_solution_ne_zero cone_boundary_derivative_negative
  scalar_envelope_comparison relative_error_of_cone)

open NavierStokes.PrimaryODE (solution_hasDerivAt)

/-! ## The two-mode system -/

section TwoMode

variable {a b : ℝ} (lam damping e11 e12 e21 e22 : ℝ → ℝ) {z : ℝ → State}

/-- **The growing cone is invariant.** Let `z` solve the two-mode system on `[a, b]`, with a
coefficient that is continuous on `[a, b]`, eigenvalue `lam ≥ lamMin` and error entries of
absolute value at most `eps`, and let `r > 0` satisfy `eps (1 + r)² < 2 lamMin r`. If `z a`
lies in the cone `|z₋| ≤ r z₊`, `z₊ > 0`, then so does `z t` for every `t ∈ [a, b]`. No bound
for the damping is used.

Why it matters: a seed in a cone around the growing direction stays in the cone, so its growing
coordinate can be compared with a scalar equation (`cone_growth`).
Proof idea: a barrier argument for `z₋² - r² z₊²`. At a point of the boundary of the cone its
derivative is negative, because the gap `2 λ` between the rates of the two coordinates is larger
than what the errors add when `eps (1 + r)² < 2 lamMin r`. The coordinate `z₊` cannot vanish in
the cone, because a solution of a linear equation that starts nonzero stays nonzero. -/
theorem cone_invariant {r eps lamMin : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (hgap : eps * (1 + r) ^ 2 < 2 * lamMin * r)
    (hA : ContinuousOn (fun t ↦
      modalOperator (lam t) (damping t) (e11 t) (e12 t) (e21 t) (e22 t)) (Icc a b))
    (hode : ∀ t ∈ Icc a b, HasDerivAt z
      (modalOperator (lam t) (damping t) (e11 t) (e12 t) (e21 t) (e22 t) (z t)) t)
    (hlam : ∀ t ∈ Icc a b, lamMin ≤ lam t)
    (herr : ∀ t ∈ Icc a b,
      |e11 t| ≤ eps ∧ |e12 t| ≤ eps ∧ |e21 t| ≤ eps ∧ |e22 t| ≤ eps)
    (hplus : 0 < z a 0) (hcone : |z a 1| ≤ r * z a 0) :
    ∀ t ∈ Icc a b, 0 < z t 0 ∧ |z t 1| ≤ r * z t 0 := by
  -- The solution starts nonzero, so it vanishes at no time of `[a, b]`.
  have hinit : z a ≠ 0 := by
    intro h
    have : z a 0 = 0 := by simp only [h, PiLp.zero_apply]
    linarith
  have hnonzero := linear_solution_ne_zero hab _ hA hode hinit
  -- The equations of the two coordinates.
  have hp (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun s ↦ z s 0)
      ((lam t - damping t + e11 t) * z t 0 + e12 t * z t 1) t :=
    GrowingMode.hasDerivAt_coordinate (hode t ht) 0
  have hq (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun s ↦ z s 1)
      (e21 t * z t 0 + (-lam t - damping t + e22 t) * z t 1) t :=
    GrowingMode.hasDerivAt_coordinate (hode t ht) 1
  -- The barrier `z₋² - r² z₊²` is nonpositive exactly in the double cone `|z₋| ≤ r |z₊|`.
  let barrier : ℝ → ℝ := fun t ↦ (z t 1) ^ 2 - r ^ 2 * (z t 0) ^ 2
  let barrier' : ℝ → ℝ := fun t ↦
    2 * z t 1 * (e21 t * z t 0 + (-lam t - damping t + e22 t) * z t 1) -
      r ^ 2 * (2 * z t 0 * ((lam t - damping t + e11 t) * z t 0 + e12 t * z t 1))
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt barrier (barrier' t) t := by
    convert! ((hq t ht).pow 2).sub (((hp t ht).pow 2).const_mul (r ^ 2)) using 1
    simp [barrier']
  -- The barrier stays nonpositive: where it vanishes its derivative is negative.
  have hbarrier : ∀ t ∈ Icc a b, barrier t ≤ 0 := by
    apply image_le_of_deriv_right_lt_deriv_boundary'
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (B := fun _ ↦ (0 : ℝ)) (B' := fun _ ↦ (0 : ℝ))
    · dsimp [barrier]
      have h := pow_le_pow_left₀ (abs_nonneg _) hcone 2
      rw [sq_abs] at h
      nlinarith
    · exact continuousOn_const
    · exact fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
    · intro t ht heq
      have htc := Ico_subset_Icc_self ht
      have hsq : (z t 1) ^ 2 = r ^ 2 * (z t 0) ^ 2 := by linarith
      have hpn : z t 0 ≠ 0 := by
        intro hpzero
        have hqzero : z t 1 = 0 := by
          rw [hpzero] at hsq
          simpa using hsq
        apply hnonzero t htc
        ext i
        fin_cases i <;> simp [hpzero, hqzero]
      rcases herr t htc with ⟨h11, h12, h21, h22⟩
      exact cone_boundary_derivative_negative hr hpn hsq (hlam t htc)
        h11 h12 h21 h22 hgap
  -- The growing coordinate has no zero: at a zero the barrier would force `z = 0`.
  have hpne : ∀ t ∈ Icc a b, z t 0 ≠ 0 := by
    intro t ht hpzero
    have hqsq : (z t 1) ^ 2 ≤ 0 := by simpa [barrier, hpzero] using hbarrier t ht
    have hqzero : z t 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hqsq (sq_nonneg _))
    apply hnonzero t ht
    ext i
    fin_cases i <;> simp [hpzero, hqzero]
  have hpcont : ContinuousOn (fun t ↦ z t 0) (Icc a b) :=
    fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt
  intro t ht
  -- So it keeps its sign, by the intermediate value theorem, and the barrier gives the cone.
  have hppos : 0 < z t 0 := by
    by_contra! hnpos
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    obtain ⟨s, hs, hszero⟩ :=
      intermediate_value_Icc' ht.1 (hpcont.mono hsub) ⟨hnpos, hplus.le⟩
    exact hpne s (hsub hs) hszero
  refine ⟨hppos, abs_le_of_sq_le_sq ?_ (mul_nonneg hr.le hppos.le)⟩
  have hb := hbarrier t ht
  dsimp [barrier] at hb
  nlinarith

/-- **Every seed in the cone `|z₋| ≤ z₊` follows the envelope.** Let `z` solve the two-mode
system on `[a, b]`, with a coefficient that is continuous on `[a, b]`, eigenvalue
`lam ≥ lamMin > 0`, error entries at most `C / S` and damping within `D / S` of a reference
damping, on a slot `b - a ≤ L S` with `2 coneConstant lamMin C ≤ S`, and let `P > 0` solve
`P' = (lam - referenceDamping) P`. If `0 < z₊ (a)` and `|z₋ (a)| ≤ z₊ (a)`, then for every
`t ∈ [a, b]` the solution stays in that cone and
`exp (-(D + 2 C) L) (z₊ (a) / P a) P t ≤ z₊ (t) ≤ exp ((D + 2 C) L) (z₊ (a) / P a) P t`.
For `z₋ (a) = 0` these two bounds are those of `GrowingMode.scaled_growing_mode_bounds`, which
also gives the narrower cone `|z₋| ≤ (coneConstant lamMin C / S) z₊`.

Why it matters: the growing coordinate of every seed in the cone grows like the reference
envelope, up to the constants `exp (±(D + 2 C) L)`, which do not depend on the scale `S`. Every
lower bound of this file is a case of this statement.
Proof idea: `cone_invariant` with `r = 1` keeps the solution in the cone. There `z₊` solves
`z₊' = (lam - referenceDamping) z₊` up to a relative error `(D + 2 C) / S`, and the comparison
of the two scalar equations over a slot of length at most `L S` gives the two bounds. -/
theorem cone_growth {S C D L lamMin : ℝ} (hab : a ≤ b)
    (hlamMin : 0 < lamMin) (hC : 0 ≤ C) (hD : 0 ≤ D) (hS : 0 < S)
    (hlarge : 2 * coneConstant lamMin C ≤ S) (hslot : b - a ≤ L * S)
    (referenceDamping P : ℝ → ℝ)
    (hA : ContinuousOn (fun t ↦
      modalOperator (lam t) (damping t) (e11 t) (e12 t) (e21 t) (e22 t)) (Icc a b))
    (hode : ∀ t ∈ Icc a b, HasDerivAt z
      (modalOperator (lam t) (damping t) (e11 t) (e12 t) (e21 t) (e22 t) (z t)) t)
    (hlam : ∀ t ∈ Icc a b, lamMin ≤ lam t)
    (herr : ∀ t ∈ Icc a b,
      |e11 t| ≤ C / S ∧ |e12 t| ≤ C / S ∧ |e21 t| ≤ C / S ∧ |e22 t| ≤ C / S)
    (hdamping : ∀ t ∈ Icc a b, |damping t - referenceDamping t| ≤ D / S)
    (hPpos : ∀ t ∈ Icc a b, 0 < P t)
    (hP : ∀ t ∈ Icc a b, HasDerivAt P ((lam t - referenceDamping t) * P t) t)
    (hplus : 0 < z a 0) (hcone : |z a 1| ≤ z a 0) :
    ∀ t ∈ Icc a b,
      0 < z t 0 ∧ |z t 1| ≤ z t 0 ∧
      Real.exp (-(D + 2 * C) * L) * (z a 0 / P a) * P t ≤ z t 0 ∧
      z t 0 ≤ Real.exp ((D + 2 * C) * L) * (z a 0 / P a) * P t := by
  -- The cone condition gives the gap condition of `cone_invariant` for the cone of width one.
  have hgap : (C / S) * (1 + 1) ^ 2 < 2 * lamMin * 1 := by
    have hK : 2 * (4 * (C + 1) / lamMin) ≤ S := by
      simpa only [GrowingMode.coneConstant] using hlarge
    have h8 : 8 * (C + 1) ≤ lamMin * S := by
      have h := mul_le_mul_of_nonneg_left hK hlamMin.le
      have he : lamMin * (2 * (4 * (C + 1) / lamMin)) = 8 * (C + 1) := by
        field_simp
        ring
      linarith
    have hCS : C / S * 4 < 2 * lamMin := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hS]
      nlinarith
    linarith
  -- The solution stays in the cone `|z₋| ≤ z₊`, `z₊ > 0`.
  have hcone1 := cone_invariant lam damping e11 e12 e21 e22 hab one_pos hgap hA hode hlam herr
    hplus (by simpa only [one_mul] using hcone)
  have hcone' (t : ℝ) (ht : t ∈ Icc a b) : 0 < z t 0 ∧ |z t 1| ≤ z t 0 := by
    simpa only [one_mul] using hcone1 t ht
  -- In the cone `z₊` solves the equation of `P` up to the relative error `(D + 2 C) / S`.
  let p' : ℝ → ℝ := fun t ↦ (lam t - damping t + e11 t) * z t 0 + e12 t * z t 1
  have hp (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun s ↦ z s 0) (p' t) t :=
    GrowingMode.hasDerivAt_coordinate (hode t ht) 0
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      |p' t - (lam t - referenceDamping t) * z t 0| ≤ ((D + 2 * C) / S) * z t 0 := by
    rcases herr t ht with ⟨h11, h12, _, _⟩
    have h := relative_error_of_cone (lam := lam t) (r := 1) (hcone' t ht).1
      (div_nonneg hC hS.le) (by simpa only [one_mul] using (hcone' t ht).2) h11 h12
      (hdamping t ht)
    have hmu : D / S + C / S * (1 + 1) = (D + 2 * C) / S := by ring
    rw [hmu] at h
    exact h
  -- The comparison of the two scalar equations, and the exponent over a slot of length `≤ L S`.
  have hcomparison := scalar_envelope_comparison hab hPpos hP hp he
  have hmu0 : 0 ≤ (D + 2 * C) / S := div_nonneg (by linarith) hS.le
  intro t ht
  have hexponent : ((D + 2 * C) / S) * (t - a) ≤ (D + 2 * C) * L := by
    calc
      ((D + 2 * C) / S) * (t - a) ≤ ((D + 2 * C) / S) * (L * S) :=
        mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 a).trans hslot) hmu0
      _ = (D + 2 * C) * L := by
        field_simp
  have hlo : Real.exp (-(D + 2 * C) * L) ≤
      Real.exp (-((D + 2 * C) / S) * (t - a)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hhi : Real.exp (((D + 2 * C) / S) * (t - a)) ≤
      Real.exp ((D + 2 * C) * L) := Real.exp_le_exp.mpr hexponent
  have hratio : 0 ≤ z a 0 / P a := div_nonneg hplus.le (hPpos a ⟨le_rfl, hab⟩).le
  refine ⟨(hcone' t ht).1, (hcone' t ht).2, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo hratio)
      (hPpos t ht).le).trans (hcomparison t ht).1
  · exact (hcomparison t ht).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hratio) (hPpos t ht).le)

/-- **No solution outgrows the envelope, even with a source.** Let `z` solve
`z' = A z + f` on `[a, b]`, with `A` the two-mode operator with eigenvalue `lam ≥ 0`, error
entries at most `C / S` and damping at least `referenceDamping - D / S`, with `f` continuous, on
a slot `b - a ≤ L S`, and let `P > 0` solve `P' = (lam - referenceDamping) P`. Then, whatever
`z a` is, for every `t ∈ [a, b]`
`‖z t‖ ≤ exp ((D + 4 C) L) P t (‖z a‖ / P a + ∫ s in a..t, ‖f s‖ / P s)`.

Why it matters: this is an upper bound for every solution and every seed, with the envelope of
the lower bound. For `f = 0` it is the bound (7.19) for the propagator with its constant. Every
upper bound of this file is a case of this statement.
Proof idea: the two-mode operator satisfies the energy inequality
`⟪x, A x⟫ ≤ (lam - referenceDamping + (D + 4 C) / S) ‖x‖²` (`MovingFrameODE.modal_energy_le`),
and `PDE.Analysis.Evolution.norm_le_envelope_mul_integral` turns such an inequality into the
Duhamel bound with the envelope `P`. -/
theorem norm_le_envelope_integral {S C D L : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hS : 0 < S)
    (hslot : b - a ≤ L * S) (referenceDamping P : ℝ → ℝ) {f : ℝ → State}
    (hf : ContinuousOn f (Icc a b))
    (hode : ∀ t ∈ Icc a b, HasDerivAt z
      (modalOperator (lam t) (damping t) (e11 t) (e12 t) (e21 t) (e22 t) (z t) + f t) t)
    (hlam : ∀ t ∈ Icc a b, 0 ≤ lam t)
    (herr : ∀ t ∈ Icc a b,
      |e11 t| ≤ C / S ∧ |e12 t| ≤ C / S ∧ |e21 t| ≤ C / S ∧ |e22 t| ≤ C / S)
    (hdamping : ∀ t ∈ Icc a b, referenceDamping t - D / S ≤ damping t)
    (hPpos : ∀ t ∈ Icc a b, 0 < P t)
    (hP : ∀ t ∈ Icc a b, HasDerivAt P ((lam t - referenceDamping t) * P t) t) :
    ∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp ((D + 4 * C) * L) * P t *
      (‖z a‖ / P a + ∫ s in a..t, ‖f s‖ / P s) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hμ : 0 ≤ (D + 4 * C) / S := div_nonneg (by linarith) hS.le
  have hA : ∀ s ∈ Ico a b, ∀ x : State,
      ⟪x, modalOperator (lam s) (damping s) (e11 s) (e12 s) (e21 s) (e22 s) x⟫_ℝ ≤
        (lam s - referenceDamping s + (D + 4 * C) / S) * ‖x‖ ^ 2 := by
    intro s hs x
    have hsc := Ico_subset_Icc_self hs
    rcases herr s hsc with ⟨h11, h12, h21, h22⟩
    refine (MovingFrameODE.modal_energy_le (hlam s hsc) (damping s) h11 h12 h21 h22 x).trans
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hdm := hdamping s hsc
    have hk : (D + 4 * C) / S = D / S + 4 * (C / S) := by ring
    rw [hk]
    linarith
  have h := PDE.Analysis.Evolution.norm_le_envelope_mul_integral
    (fun s ↦ modalOperator (lam s) (damping s) (e11 s) (e12 s) (e21 s) (e22 s))
    (fun s ↦ lam s - referenceDamping s) P hμ hPpos
    (fun s hs ↦ (hP s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hP s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs ↦ (hode s hs).continuousAt.continuousWithinAt) hf
    (fun s hs ↦ (hode s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hA t ht
  have hint : 0 ≤ ∫ s in a..t, ‖f s‖ / P s :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      div_nonneg (norm_nonneg _) (hPpos s ⟨hs.1, hs.2.trans ht.2⟩).le
  have hbr : 0 ≤ ‖z a‖ / P a + ∫ s in a..t, ‖f s‖ / P s :=
    add_nonneg (div_nonneg (norm_nonneg _) (hPpos a ⟨le_rfl, hab⟩).le) hint
  have hexp : Real.exp ((D + 4 * C) / S * (t - a)) ≤ Real.exp ((D + 4 * C) * L) := by
    apply Real.exp_le_exp.mpr
    calc
      (D + 4 * C) / S * (t - a) ≤ (D + 4 * C) / S * (L * S) :=
        mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 a).trans hslot) hμ
      _ = (D + 4 * C) * L := by
        field_simp
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hexp (hPpos t ht).le) hbr)

end TwoMode

/-! ## Two elementary inequalities -/

/-- If `P ≤ exp (-X)`, `0 < P`, `0 ≤ w`, `0 ≤ y` and `w (y / P) ≤ t`, then `w exp X y ≤ t`. -/
private theorem mul_exp_le_of_le_exp_neg {w X P y t : ℝ} (hw : 0 ≤ w) (hP : 0 < P)
    (hPX : P ≤ Real.exp (-X)) (hy : 0 ≤ y) (h : w * (y / P) ≤ t) :
    w * Real.exp X * y ≤ t := by
  have h1 : Real.exp X * P ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_left hPX (Real.exp_pos X).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have h3 : Real.exp X * y ≤ y / P := by
    rw [le_div_iff₀ hP]
    nlinarith [mul_nonneg hy (sub_nonneg.2 h1)]
  calc
    w * Real.exp X * y = w * (Real.exp X * y) := mul_assoc _ _ _
    _ ≤ w * (y / P) := mul_le_mul_of_nonneg_left h3 hw
    _ ≤ t := h

/-- If `exp (-X) ≤ P`, `0 ≤ W`, `0 ≤ y` and `t ≤ W (y / P)`, then `t ≤ W exp X y`. -/
private theorem le_mul_exp_of_exp_neg_le {W X P y t : ℝ} (hW : 0 ≤ W)
    (hPX : Real.exp (-X) ≤ P) (hy : 0 ≤ y) (h : t ≤ W * (y / P)) :
    t ≤ W * Real.exp X * y := by
  have hP : 0 < P := (Real.exp_pos _).trans_le hPX
  have h1 : 1 ≤ Real.exp X * P := by
    have h2 := mul_le_mul_of_nonneg_left hPX (Real.exp_pos X).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have h3 : y / P ≤ Real.exp X * y := by
    rw [div_le_iff₀ hP]
    nlinarith [mul_nonneg hy (sub_nonneg.2 h1)]
  calc
    t ≤ W * (y / P) := h
    _ ≤ W * (Real.exp X * y) := mul_le_mul_of_nonneg_left h3 hW
    _ = W * Real.exp X * y := (mul_assoc _ _ _).symm

/-! ## One frame -/

section Frame

variable {Q : Type} {ell lam u : ℝ} (d : PrimaryODE.FrameData Q) {p : Q} {S C E K v₀ v₁ : ℝ}
  {z : ℝ → State}

/-- **Every seed in the cone follows the reference envelope.** Let the frame `d` have, at the
point `p` and on a subinterval `[v₀, v₁]` of the slot `[0, ell]`, a continuous coefficient, the
reference eigenvalue of `λ > 0`, `u ≥ 0`, modal errors at most `C / S` and damping within `E / S`
of the reference damping, with `v₁ - v₀ ≤ K S` and `2 coneConstant (eigenGap λ u) C ≤ S`. Let
`z` solve the modal equation of the first harmonic on `[v₀, v₁]` with `0 < z₊ (v₀)` and
`|z₋ (v₀)| ≤ z₊ (v₀)`. Then for every `v ∈ [v₀, v₁]`: `0 < z₊ (v)`, `|z₋ (v)| ≤ z₊ (v)` and
`exp (-(E + 2C) K) (z₊ (v₀) / P v₀) P v ≤ z₊ (v) ≤ exp ((E + 2C) K) (z₊ (v₀) / P v₀) P v`, with
`P` the reference envelope.

Why it matters: this is `cone_growth` for one frame of the construction, with the reference
eigenvalue and the reference envelope of (7.12) in the place of abstract coefficients.
Proof idea: on the slot the reference eigenvalue is at least `eigenGap λ u`, and the reference
envelope solves `P' = (eigenvalue - reference damping) P`; then `cone_growth`. -/
theorem frame_cone_growth (hell : 0 < ell) (hlam : 0 < lam) (hu : 0 ≤ u) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (hS : 0 < S) (hlarge : 2 * coneConstant (eigenGap lam u) C ≤ S)
    (h0 : 0 ≤ v₀) (h01 : v₀ ≤ v₁) (h1 : v₁ ≤ ell) (hslot : v₁ - v₀ ≤ K * S)
    (hA : ContinuousOn (fun v ↦ d.coefficient 1 (p, v)) (Icc v₀ v₁))
    (heigen : ∀ v ∈ Icc v₀ v₁, d.eigenvalue (p, v) = referenceEigenvalue lam u ell v)
    (herr : ∀ v ∈ Icc v₀ v₁,
      |d.error11 (p, v)| ≤ C / S ∧ |d.error12 (p, v)| ≤ C / S ∧
      |d.error21 (p, v)| ≤ C / S ∧ |d.error22 (p, v)| ≤ C / S)
    (hvisc : ∀ v ∈ Icc v₀ v₁,
      |d.viscosity (p, v) - referenceViscosity lam u ell v| ≤ E / S)
    (hode : ∀ v ∈ Icc v₀ v₁, HasDerivAt z (d.coefficient 1 (p, v) (z v)) v)
    (hplus : 0 < z v₀ 0) (hcone : |z v₀ 1| ≤ z v₀ 0) :
    ∀ v ∈ Icc v₀ v₁,
      0 < z v 0 ∧ |z v 1| ≤ z v 0 ∧
      Real.exp (-(E + 2 * C) * K) * (z v₀ 0 / referenceP lam u ell v₀) *
          referenceP lam u ell v ≤ z v 0 ∧
      z v 0 ≤ Real.exp ((E + 2 * C) * K) * (z v₀ 0 / referenceP lam u ell v₀) *
          referenceP lam u ell v := by
  have hsub : Icc v₀ v₁ ⊆ Icc 0 ell := Icc_subset_Icc h0 h1
  have hAi : ContinuousOn (fun v ↦ modalOperator (d.eigenvalue (p, v)) (d.viscosity (p, v))
      (d.error11 (p, v)) (d.error12 (p, v)) (d.error21 (p, v)) (d.error22 (p, v)))
      (Icc v₀ v₁) := by
    simpa only [PrimaryODE.FrameData.coefficient, PrimaryODE.FrameData.damping_one] using hA
  have hode' : ∀ v ∈ Icc v₀ v₁, HasDerivAt z
      (modalOperator (d.eigenvalue (p, v)) (d.viscosity (p, v)) (d.error11 (p, v))
        (d.error12 (p, v)) (d.error21 (p, v)) (d.error22 (p, v)) (z v)) v := by
    simpa only [PrimaryODE.FrameData.coefficient, PrimaryODE.FrameData.damping_one] using hode
  have hlam' : ∀ v ∈ Icc v₀ v₁, eigenGap lam u ≤ d.eigenvalue (p, v) := fun v hv ↦ by
    rw [heigen v hv]
    exact SeedLowerBound.eigenGap_le_referenceEigenvalue hlam.le hu hell (hsub hv)
  have hdP : ∀ v ∈ Icc v₀ v₁, HasDerivAt (referenceP lam u ell)
      ((d.eigenvalue (p, v) - referenceViscosity lam u ell v) * referenceP lam u ell v) v :=
    fun v hv ↦ by
      rw [heigen v hv]
      exact PrimaryPulseBounds.referenceP_hasDerivAt lam u ell v
  exact cone_growth (fun v ↦ d.eigenvalue (p, v)) (fun v ↦ d.viscosity (p, v))
    (fun v ↦ d.error11 (p, v)) (fun v ↦ d.error12 (p, v)) (fun v ↦ d.error21 (p, v))
    (fun v ↦ d.error22 (p, v)) h01 (SeedLowerBound.eigenGap_pos hlam u) hC hE hS hlarge hslot
    (referenceViscosity lam u ell) (referenceP lam u ell) hAi hode' hlam' herr hvisc
    (fun v _ ↦ PrimaryPulseBounds.referenceP_pos lam u ell v) hdP hplus hcone

/-- **No solution of a nonzero harmonic outgrows the reference envelope.** Let the frame `d`
have, at the point `p` and on `[v₀, v₁]`, the reference eigenvalue of `λ ≥ 0`, modal errors at
most `C / S`, nonnegative viscosity at least the reference damping minus `E / S`, with
`v₁ - v₀ ≤ K S`. Let `z` solve the modal equation of a harmonic `j ≠ 0` with a continuous source
`f` on `[v₀, v₁]`. Then, whatever `z v₀` is, for every `v ∈ [v₀, v₁]`
`‖z v‖ ≤ exp ((E + 4C) K) P v (‖z v₀‖ / P v₀ + ∫ s in v₀..v, ‖f s‖ / P s)`, with `P` the
reference envelope. No cone condition is needed.

Why it matters: this is `norm_le_envelope_integral` for one frame of the construction and a
harmonic `j ≠ 0`.
Proof idea: the damping of the harmonic `j` is `j²` times the viscosity, so for `j ≠ 0` it is at
least the viscosity and hence at least the reference damping minus `E / S`
(`ViscousPropagator.high_harmonic_damping`); then `norm_le_envelope_integral`. -/
theorem frame_norm_le_integral (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hE : 0 ≤ E) (hS : 0 < S)
    (hslot : v₁ - v₀ ≤ K * S) {j : ℤ} (hj : j ≠ 0)
    (heigen : ∀ v ∈ Icc v₀ v₁, d.eigenvalue (p, v) = referenceEigenvalue lam u ell v)
    (herr : ∀ v ∈ Icc v₀ v₁,
      |d.error11 (p, v)| ≤ C / S ∧ |d.error12 (p, v)| ≤ C / S ∧
      |d.error21 (p, v)| ≤ C / S ∧ |d.error22 (p, v)| ≤ C / S)
    (hν : ∀ v ∈ Icc v₀ v₁, 0 ≤ d.viscosity (p, v))
    (hvisc : ∀ v ∈ Icc v₀ v₁, referenceViscosity lam u ell v - E / S ≤ d.viscosity (p, v))
    {f : ℝ → State} (hf : ContinuousOn f (Icc v₀ v₁))
    (hode : ∀ v ∈ Icc v₀ v₁, HasDerivAt z (d.coefficient j (p, v) (z v) + f v) v) :
    ∀ v ∈ Icc v₀ v₁, ‖z v‖ ≤ Real.exp ((E + 4 * C) * K) * referenceP lam u ell v *
      (‖z v₀‖ / referenceP lam u ell v₀ + ∫ s in v₀..v, ‖f s‖ / referenceP lam u ell s) := by
  have hode' : ∀ v ∈ Icc v₀ v₁, HasDerivAt z
      (modalOperator (d.eigenvalue (p, v)) (d.damping j (p, v)) (d.error11 (p, v))
        (d.error12 (p, v)) (d.error21 (p, v)) (d.error22 (p, v)) (z v) + f v) v := hode
  have hlam' : ∀ v ∈ Icc v₀ v₁, 0 ≤ d.eigenvalue (p, v) := fun v hv ↦ by
    rw [heigen v hv]
    exact ViscousPropagator.referenceEigenvalue_nonneg hlam u ell v
  have hdamp : ∀ v ∈ Icc v₀ v₁, referenceViscosity lam u ell v - E / S ≤ d.damping j (p, v) :=
    fun v hv ↦ ViscousPropagator.high_harmonic_damping hj (hν v hv) (hvisc v hv)
  have hdP : ∀ v ∈ Icc v₀ v₁, HasDerivAt (referenceP lam u ell)
      ((d.eigenvalue (p, v) - referenceViscosity lam u ell v) * referenceP lam u ell v) v :=
    fun v hv ↦ by
      rw [heigen v hv]
      exact PrimaryPulseBounds.referenceP_hasDerivAt lam u ell v
  exact norm_le_envelope_integral (fun v ↦ d.eigenvalue (p, v)) (fun v ↦ d.damping j (p, v))
    (fun v ↦ d.error11 (p, v)) (fun v ↦ d.error12 (p, v)) (fun v ↦ d.error21 (p, v))
    (fun v ↦ d.error22 (p, v)) hC hE hS hslot (referenceViscosity lam u ell)
    (referenceP lam u ell) hf hode' hlam' herr hdamp
    (fun v _ ↦ PrimaryPulseBounds.referenceP_pos lam u ell v) hdP

end Frame

/-! ## The primary pulse as an instance -/

section Primary

variable {Q : Type} [NormedAddCommGroup Q] {ell lam u : ℝ} (d : PrimaryODE.FrameData Q)
  {U : Set Q} {p : Q} {S C E K : ℝ}

/-- The primary pulse solves the modal equation of the first harmonic on its interval `[a, b]`,
at every point `p` of a set `U` such that the coefficient of the first harmonic is continuous on
`U ×ˢ [a, b]`.

Why it matters: the statements of this file are for every function that solves the modal
equation; this shows that the primary pulse of Lemma 7.4 is such a function.
Proof idea: the primary pulse is the solution of the library with source zero, and its
derivative is given by the lemma `solution_hasDerivAt` of
`NavierStokes.Waves.Primary.Dynamics.ODE`. -/
theorem primary_hasDerivAt {a b : ℝ} (hab : a ≤ b) (P : Q × ℝ → ℝ)
    (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc a b)) (hp : p ∈ U) {v : ℝ}
    (hv : v ∈ Icc a b) :
    HasDerivAt (PrimaryODE.primary hab d P p)
      (d.coefficient 1 (p, v) (PrimaryODE.primary hab d P p v)) v := by
  have hf : ContinuousOn (d.forcing (fun _ ↦ 0)) (U ×ˢ Icc a b) := by
    simpa only [PrimaryODE.FrameData.forcing_zero_function] using
      (continuousOn_const : ContinuousOn (fun _ : Q × ℝ ↦ (0 : State)) (U ×ˢ Icc a b))
  have h := solution_hasDerivAt hab d 1 (PrimaryODE.primarySeed a P) (fun _ ↦ 0) hA hf hp hv
  simp only [PrimaryODE.FrameData.forcing_zero_function, add_zero] at h
  exact h

variable (hell : 0 < ell) (hlam : 0 < lam) (hu : 0 ≤ u)
  (hA : ContinuousOn (d.coefficient 1) (U ×ˢ Icc 0 ell)) (hp : p ∈ U)
  (hC : 0 ≤ C) (hE : 0 ≤ E) (hS : 0 < S)
  (hlarge : 2 * coneConstant (eigenGap lam u) C ≤ S) (hslot : ell ≤ K * S)
  (heigen : ∀ v ∈ Icc 0 ell, d.eigenvalue (p, v) = referenceEigenvalue lam u ell v)
  (herr : ∀ v ∈ Icc 0 ell,
    |d.error11 (p, v)| ≤ C / S ∧ |d.error12 (p, v)| ≤ C / S ∧
    |d.error21 (p, v)| ≤ C / S ∧ |d.error22 (p, v)| ≤ C / S)
  (hvisc : ∀ v ∈ Icc 0 ell, |d.viscosity (p, v) - referenceViscosity lam u ell v| ≤ E / S)

include hlam hu hA hp hC hE hS hlarge hslot heigen herr hvisc

/-- **The primary pulse lies in the cone at every slot time.** Under the hypotheses of
`SeedLowerBound.radialPrimary_ge_envelope`, which include the cone condition
`2 coneConstant (eigenGap λ u) C ≤ S`, the primary pulse started from the reference envelope
satisfies `0 < z₊ (v)` and `|z₋ (v)| ≤ z₊ (v)` for every `v ∈ [0, ell]`. So it is a solution to
which `frame_cone_growth` applies on every subinterval of the slot.

Why it matters: the hypothesis "seed in the cone" of the lower bounds has an instance at every
slot time, the primary pulse itself.
Proof idea: the primary pulse starts at `(P 0, 0)`, which lies in the cone, and
`frame_cone_growth` on the whole slot keeps it there. -/
theorem primary_cone {v : ℝ} (hv : v ∈ Icc 0 ell) :
    0 < PrimaryODE.primary hell.le d (fun z ↦ referenceP lam u ell z.2) p v 0 ∧
      |PrimaryODE.primary hell.le d (fun z ↦ referenceP lam u ell z.2) p v 1| ≤
        PrimaryODE.primary hell.le d (fun z ↦ referenceP lam u ell z.2) p v 0 := by
  have hinit : PrimaryODE.primary hell.le d (fun z ↦ referenceP lam u ell z.2) p 0 =
      !₂[referenceP lam u ell 0, 0] := PrimaryODE.solution_initial _ _ _ _ _ _
  have h00 : PrimaryODE.primary hell.le d (fun z ↦ referenceP lam u ell z.2) p 0 0 =
      referenceP lam u ell 0 := by
    rw [hinit]
    rfl
  have h01 : PrimaryODE.primary hell.le d (fun z ↦ referenceP lam u ell z.2) p 0 1 = 0 := by
    rw [hinit]
    rfl
  have hAs : ContinuousOn (fun t ↦ d.coefficient 1 (p, t)) (Icc 0 ell) :=
    hA.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht ↦ ⟨hp, ht⟩)
  have h := frame_cone_growth d hell hlam hu hC hE hS hlarge le_rfl hell.le le_rfl
    (by simpa only [sub_zero] using hslot) hAs heigen herr hvisc
    (fun t ht ↦ primary_hasDerivAt d hell.le (fun z ↦ referenceP lam u ell z.2) hA hp ht)
    (by rw [h00]; exact PrimaryPulseBounds.referenceP_pos lam u ell 0)
    (by rw [h01, h00, abs_zero]; exact (PrimaryPulseBounds.referenceP_pos lam u ell 0).le) v hv
  exact ⟨h.1, h.2.1⟩

/-- **The primary pulse is at most a fixed multiple of its envelope.** Under the hypotheses of
`SeedLowerBound.radialPrimary_ge_envelope`, which include the cone condition
`2 coneConstant (eigenGap λ u) C ≤ S`, the radial component `x` of the primary pulse satisfies
`x v ≤ primaryUpper C E K · P v` for every `v ∈ [0, ell]`, with
`primaryUpper C E K = 3 exp ((E + 2C) K) / 2`. This is the upper half of (7.21) with its
constant.

Why it matters: with the lower half `SeedLowerBound.radialPrimary_ge_envelope` the pulse lies
between two fixed multiples of its envelope. `family_seed_ratio` uses the upper half at the
midpoint of the slot.
Proof idea: the third clause of `PrimaryODE.primary_bounds` (Lemma 7.4), with the eigenvalue gap
`eigenGap λ u` and the reference envelope. -/
theorem radialPrimary_le_envelope {v : ℝ} (hv : v ∈ Icc 0 ell) :
    PrimaryODE.radialPrimary hell.le d (fun z ↦ referenceP lam u ell z.2) p v ≤
      PrimaryCovarianceBounds.primaryUpper C E K * referenceP lam u ell v := by
  have hdP (t : ℝ) (ht : t ∈ Icc 0 ell) : HasDerivAt (referenceP lam u ell)
      ((d.eigenvalue (p, t) - referenceViscosity lam u ell t) * referenceP lam u ell t) t := by
    rw [heigen t ht]
    exact PrimaryPulseBounds.referenceP_hasDerivAt lam u ell t
  exact (PrimaryODE.primary_bounds hell.le d (fun z ↦ referenceP lam u ell z.2) hA hp
    (SeedLowerBound.eigenGap_pos hlam u) hC hE hS hlarge (by simpa only [sub_zero] using hslot)
    (referenceViscosity lam u ell)
    (fun t ht ↦ by
      rw [heigen t ht]
      exact SeedLowerBound.eigenGap_le_referenceEigenvalue hlam.le hu hell ht) herr hvisc
    (fun t _ ↦ PrimaryPulseBounds.referenceP_pos lam u ell t) hdP v hv).2.2.1

end Primary

/-! ## The pulses of a phase family -/

/-- The constant `exp (-(E + 2C) K)` of the lower bounds, with `C = modalConstant M u`,
`E = dampingConstant M` and `K = 2 r₀ T_g`. It is twice
`primaryLower (modalConstant M u) (dampingConstant M) (2 r₀ T_g)` and does not depend on the
band. -/
def lowerFactor (M u r0 : ℝ) : ℝ :=
  Real.exp (-(BasePhaseGeometry.dampingConstant M + 2 * BasePhaseGeometry.modalConstant M u) *
    (2 * r0 * ChartScales.Tg))

/-- The constant `exp ((E + 4C) K)` of the upper bounds, with `C = modalConstant M u`,
`E = dampingConstant M` and `K = 2 r₀ T_g`. It does not depend on the band. -/
def upperFactor (M u r0 : ℝ) : ℝ :=
  Real.exp ((BasePhaseGeometry.dampingConstant M + 4 * BasePhaseGeometry.modalConstant M u) *
    (2 * r0 * ChartScales.Tg))

/-- The lower constant is positive. -/
theorem lowerFactor_pos (M u r0 : ℝ) : 0 < lowerFactor M u r0 := Real.exp_pos _

/-- The upper constant is positive. -/
theorem upperFactor_pos (M u r0 : ℝ) : 0 < upperFactor M u r0 := Real.exp_pos _

section Family

open BasePhaseGeometry

variable {ι : Type*} {D : PhaseJetBounds.Domain ι Slow} {h r0 u M : ℝ}
  (a : FamilyData D h r0 u M)

/-- The cone condition at the eigenvalue `1 / M` gives the cone condition at the eigenvalue of
the member. -/
private theorem family_cone (hM : 1 ≤ M) (i : ι)
    (hband : 2 * coneConstant (eigenGap (1 / M) u) (modalConstant M u) ≤
      ChartScales.S (a.band i)) :
    2 * coneConstant (eigenGap (a.lam i) u) (modalConstant M u) ≤ ChartScales.S (a.band i) :=
  (mul_le_mul_of_nonneg_left (coneConstant_anti
    (SeedLowerBound.eigenGap_pos (one_div_pos.2 (zero_lt_one.trans_le hM)) u)
    (SeedLowerBound.eigenGap_mono (a.lambda_bound i).1 u)
    (error_constants_nonneg (u := u) hM).2.1) (by norm_num)).trans hband

variable (hh : 0 ≤ h) (hr : 0 < r0) (hM : 1 ≤ M) (hu : 0 < u) (huM : u ≤ M)
  (hL : 1 / (2 * r0) ≤ M) (hslot : 4 * r0 * ChartScales.Tg ≤ M)
  (hlarge : ∀ i, LargeBand h M u (a.band i))

include hh hr hM hu huM hL hslot hlarge

omit hM in
/-- The scale, the slot length and the two error bounds of a member, in the form of the
statements for one frame. -/
private theorem family_data (i : ι) {p : Slow} (hp : p ∈ D.carrier i) :
    0 < ChartScales.S (a.band i) ∧
      a.length i ≤ 2 * r0 * ChartScales.Tg * ChartScales.S (a.band i) ∧
      (∀ v ∈ Icc 0 (a.length i),
        |(a.frame i).error11 (p, v)| ≤ modalConstant M u / ChartScales.S (a.band i) ∧
        |(a.frame i).error12 (p, v)| ≤ modalConstant M u / ChartScales.S (a.band i) ∧
        |(a.frame i).error21 (p, v)| ≤ modalConstant M u / ChartScales.S (a.band i) ∧
        |(a.frame i).error22 (p, v)| ≤ modalConstant M u / ChartScales.S (a.band i)) ∧
      ∀ v ∈ Icc 0 (a.length i),
        |(a.frame i).viscosity (p, v) - referenceViscosity (a.lam i) u (a.length i) v| ≤
          dampingConstant M / ChartScales.S (a.band i) := by
  refine ⟨?_, (ChartScales.slotLength_bounds r0 h hr.le hh (hlarge i).four_le).2,
    fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [← a.scale_eq i]
    exact zero_lt_one.trans_le (D.one_le_scale i)
  · simpa only [a.scale_eq i] using a.modal_errors hh hr hu huM hL hslot i (hlarge i) hp
      (a.interval_subset_slot hr i hv)
  · simpa only [a.scale_eq i] using a.damping_error hh hr hu huM hL hslot i (hlarge i) hp
      (a.interval_subset_slot hr i hv)

/-- **Every seed in the cone, for a member of a family.** Let `a` be a phase family
`FamilyData D h r0 u M` on large bands, with `h ≥ 0`, `r0 > 0`, `M ≥ 1`, `0 < u ≤ M`,
`1 / (2 r0) ≤ M` and `4 r0 T_g ≤ M`. For a member `i` of band `n = a.band i` with
`2 coneConstant (eigenGap (1/M) u) (modalConstant M u) ≤ n²`, a point `p` of its carrier, a
subinterval `[v₀, v₁]` of the slot `[0, a.length i]` and a solution `z` of the modal equation of
the first harmonic on `[v₀, v₁]` with `0 < z₊ (v₀)` and `|z₋ (v₀)| ≤ z₊ (v₀)`: for every
`v ∈ [v₀, v₁]`, `0 < z₊ (v)`, `|z₋ (v)| ≤ z₊ (v)` and
`exp (-(E + 2C) K) (z₊ (v₀) / P v₀) P v ≤ z₊ (v) ≤ exp ((E + 2C) K) (z₊ (v₀) / P v₀) P v`,
with `C = modalConstant M u`, `E = dampingConstant M`, `K = 2 r0 T_g` and `P` the reference
envelope of the member.

Why it matters: the constants are now formulas in `M`, `u` and `r0` alone, the same for every
member and every band of the family.
Proof idea: the family gives the error bounds `C / n²` and `E / n²` and the slot length at most
`K n²` for each member, and the cone condition at the eigenvalue `1 / M` implies the cone
condition at the eigenvalue of the member, which is at least `1 / M`; then
`frame_cone_growth`. -/
theorem family_cone_growth (i : ι) {p : Slow} (hp : p ∈ D.carrier i)
    (hband : 2 * coneConstant (eigenGap (1 / M) u) (modalConstant M u) ≤
      ChartScales.S (a.band i))
    {v₀ v₁ : ℝ} (h0 : 0 ≤ v₀) (h01 : v₀ ≤ v₁) (h1 : v₁ ≤ a.length i) {z : ℝ → State}
    (hode : ∀ v ∈ Icc v₀ v₁, HasDerivAt z ((a.frame i).coefficient 1 (p, v) (z v)) v)
    (hplus : 0 < z v₀ 0) (hcone : |z v₀ 1| ≤ z v₀ 0) :
    ∀ v ∈ Icc v₀ v₁,
      0 < z v 0 ∧ |z v 1| ≤ z v 0 ∧
      Real.exp (-(dampingConstant M + 2 * modalConstant M u) * (2 * r0 * ChartScales.Tg)) *
          (z v₀ 0 / referenceP (a.lam i) u (a.length i) v₀) *
          referenceP (a.lam i) u (a.length i) v ≤ z v 0 ∧
      z v 0 ≤
        Real.exp ((dampingConstant M + 2 * modalConstant M u) * (2 * r0 * ChartScales.Tg)) *
          (z v₀ 0 / referenceP (a.lam i) u (a.length i) v₀) *
          referenceP (a.lam i) u (a.length i) v := by
  obtain ⟨hS, hslotL, herr, hvisc⟩ := family_data a hh hr hu huM hL hslot hlarge i hp
  have hcst := error_constants_nonneg (u := u) hM
  have hsub : Icc v₀ v₁ ⊆ Icc 0 (a.length i) := Icc_subset_Icc h0 h1
  have hA : ContinuousOn (fun v ↦ (a.frame i).coefficient 1 (p, v)) (Icc v₀ v₁) :=
    (PrimaryTargetBounds.coefficient_continuous a hh hr hM hu huM hL hslot hlarge i).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun v hv ↦ ⟨hp, hsub hv⟩)
  exact frame_cone_growth (a.frame i) (a.length_pos hr i) (a.lambda_pos hM i) hu.le hcst.2.1
    hcst.2.2 hS (family_cone a hM i hband) h0 h01 h1 (by linarith) hA (fun _ _ ↦ rfl)
    (fun v hv ↦ herr v (hsub hv)) (fun v hv ↦ hvisc v (hsub hv)) hode hplus hcone

/-- **No solution of a nonzero harmonic outgrows the envelope, for a member of a family.** Let
`a` be a phase family on large bands as in `family_cone_growth`. For every member `i`, every
point `p` of its carrier, every harmonic `m ≠ 0`, a subinterval `[v₀, v₁]` of the slot and a
solution `z`
of the modal equation of harmonic `m` with a continuous source `f` on `[v₀, v₁]`: whatever
`z v₀` is, for every `v ∈ [v₀, v₁]`
`‖z v‖ ≤ exp ((E + 4C) K) P v (‖z v₀‖ / P v₀ + ∫ s in v₀..v, ‖f s‖ / P s)`,
with `C = modalConstant M u`, `E = dampingConstant M`, `K = 2 r0 T_g`. No cone condition is
needed.

Why it matters: the upper bound holds for every member of the family, at every band, with one
constant.
Proof idea: the error bounds of the family and the nonnegative viscosity of each member give
the hypotheses of `frame_norm_le_integral`. -/
theorem family_norm_le_integral (i : ι) {p : Slow} (hp : p ∈ D.carrier i) {m : ℤ}
    (hm : m ≠ 0) {v₀ v₁ : ℝ} (h0 : 0 ≤ v₀) (h1 : v₁ ≤ a.length i) {z f : ℝ → State}
    (hf : ContinuousOn f (Icc v₀ v₁))
    (hode : ∀ v ∈ Icc v₀ v₁,
      HasDerivAt z ((a.frame i).coefficient m (p, v) (z v) + f v) v) :
    ∀ v ∈ Icc v₀ v₁, ‖z v‖ ≤
      Real.exp ((dampingConstant M + 4 * modalConstant M u) * (2 * r0 * ChartScales.Tg)) *
        referenceP (a.lam i) u (a.length i) v *
        (‖z v₀‖ / referenceP (a.lam i) u (a.length i) v₀ +
          ∫ s in v₀..v, ‖f s‖ / referenceP (a.lam i) u (a.length i) s) := by
  obtain ⟨hS, hslotL, herr, hvisc⟩ := family_data a hh hr hu huM hL hslot hlarge i hp
  have hcst := error_constants_nonneg (u := u) hM
  have hsub : Icc v₀ v₁ ⊆ Icc 0 (a.length i) := Icc_subset_Icc h0 h1
  have hvis : 0 ≤ a.viscosity i := by
    unfold FamilyData.viscosity
    exact mul_nonneg (ChartScales.epsilon_pos h (a.band i)).le (sq_nonneg _)
  have hν : ∀ v ∈ Icc v₀ v₁, 0 ≤ (a.frame i).viscosity (p, v) := by
    intro v _
    change 0 ≤ a.viscosity i * ‖a.phase.normal i (p, v)‖ ^ 2
    exact mul_nonneg hvis (sq_nonneg _)
  exact frame_norm_le_integral (a.frame i) (a.lambda_pos hM i).le hcst.2.1 hcst.2.2 hS
    (by linarith) hm (fun _ _ ↦ rfl) (fun v hv ↦ herr v (hsub hv)) hν
    (fun v hv ↦ by linarith [(abs_le.mp (hvisc v (hsub hv))).1]) hf hode

/-- **Amplification of a seed, with the Gaussian rate.** Let `a` be a phase family on large
bands as in `family_cone_growth`, `i` a member of band `n` with slot length `ell` and
`2 coneConstant (eigenGap (1/M) u) (modalConstant M u) ≤ n²`, and `p` a point of its carrier.
Let `z` solve the modal equation of the first harmonic on `[v₀, ell / 2]`, where `0 ≤ v₀` and
`c ell ≤ ell / 2 - v₀` with `c ≥ 0`, and let `0 < z₊ (v₀)` and `|z₋ (v₀)| ≤ z₊ (v₀)`. Then
`lowerFactor M u r0 · exp (4 c² slowRate (1/M) u r0 · n²) · z₊ (v₀) ≤ z₊ (ell / 2)`.

Why it matters: from a seed time at relative distance at least `c` before the midpoint to the
midpoint of the slot, the growing coordinate of a seed in the cone is multiplied by at least a
Gaussian in the band index. The constant `lowerFactor` is below one, so the factor exceeds one
only at bands with `4 c² slowRate (1/M) u r0 n² > (E + 2C) K`.
Proof idea: `family_cone_growth` at the midpoint, where the envelope is `1`, gives
`lowerFactor · z₊ (v₀) / P v₀ ≤ z₊ (ell / 2)`, and the envelope at the seed time is at most
`exp (-4 c² slowRate λ u r0 n²)` (`PulseSeed.envelope_le`), with `λ ≥ 1 / M`. -/
theorem family_amplification (i : ι) {p : Slow} (hp : p ∈ D.carrier i)
    (hband : 2 * coneConstant (eigenGap (1 / M) u) (modalConstant M u) ≤
      ChartScales.S (a.band i))
    {c v₀ : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ v₀) (hv₀ : c * a.length i ≤ a.length i / 2 - v₀)
    {z : ℝ → State}
    (hode : ∀ v ∈ Icc v₀ (a.length i / 2),
      HasDerivAt z ((a.frame i).coefficient 1 (p, v) (z v)) v)
    (hplus : 0 < z v₀ 0) (hcone : |z v₀ 1| ≤ z v₀ 0) :
    lowerFactor M u r0 *
        Real.exp (4 * c ^ 2 * PulseSeed.slowRate (1 / M) u r0 * (a.band i : ℝ) ^ 2) *
        z v₀ 0 ≤ z (a.length i / 2) 0 := by
  have hlen := a.length_pos hr i
  have h01 : v₀ ≤ a.length i / 2 := by nlinarith [mul_nonneg hc hlen.le]
  have hg := (family_cone_growth a hh hr hM hu huM hL hslot hlarge i hp hband h0 h01
    (by linarith) hode hplus hcone (a.length i / 2) ⟨h01, le_rfl⟩).2.2.1
  rw [ReducedPulse.referenceP_mid, mul_one] at hg
  have hg' : lowerFactor M u r0 * (z v₀ 0 / referenceP (a.lam i) u (a.length i) v₀) ≤
      z (a.length i / 2) 0 := hg
  have hav : c * a.length i ≤ |v₀ - a.length i / 2| := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hv₀
  have hv : v₀ ∈ Icc 0 (a.length i) := ⟨h0, by linarith⟩
  have hP : referenceP (a.lam i) u (a.length i) v₀ ≤
      Real.exp (-(4 * c ^ 2 * PulseSeed.slowRate (a.lam i) u r0 * (a.band i : ℝ) ^ 2)) :=
    PulseSeed.envelope_le (u := u) (a.lambda_pos hM i) hr hh (hlarge i).four_le hc hv hav
  have hX : 4 * c ^ 2 * PulseSeed.slowRate (1 / M) u r0 * (a.band i : ℝ) ^ 2 ≤
      4 * c ^ 2 * PulseSeed.slowRate (a.lam i) u r0 * (a.band i : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (PulseSeed.slowRate_mono (u := u) hr.le (a.lambda_bound i).1) (by positivity))
      (sq_nonneg _)
  exact mul_exp_le_of_le_exp_neg (lowerFactor_pos M u r0).le
    (PrimaryPulseBounds.referenceP_pos _ _ _ _)
    (hP.trans (Real.exp_le_exp.2 (neg_le_neg hX))) hplus.le hg'

/-- **No solution is amplified by more than the Gaussian rate.** Let `a` be a phase family on
large bands as in `family_cone_growth`, `i` a member of band `n` with slot length `ell`, `p` a
point of its carrier and `m ≠ 0` a harmonic. Let `z` solve the modal equation of harmonic `m`
on `[v₀, ell / 2]`, where `0 ≤ v₀ ≤ ell / 2` and `ell / 2 - v₀ ≤ c ell`. Then, whatever `z v₀`
is, `‖z (ell / 2)‖ ≤ upperFactor M u r0 · exp (4 c² fastRate M u r0 · n²) · ‖z v₀‖`. No cone
condition is needed.

Why it matters: over a slot time of relative length at most `c` before the midpoint no solution
grows by more than a Gaussian in the band index. The rate here is `fastRate M u r0` and the rate
of the lower bound `family_amplification` is `slowRate (1/M) u r0`: the two exponents do not
match.
Proof idea: `family_norm_le_integral` with source zero at the midpoint, where the envelope is
`1`, gives `‖z (ell / 2)‖ ≤ upperFactor · ‖z v₀‖ / P v₀`, and the envelope at the seed time is at
least `exp (-4 c² fastRate λ u r0 n²)` (`PulseSeed.le_envelope`), with `λ ≤ M`. -/
theorem family_norm_le (i : ι) {p : Slow} (hp : p ∈ D.carrier i) {m : ℤ} (hm : m ≠ 0)
    {c v₀ : ℝ} (h0 : 0 ≤ v₀) (h01 : v₀ ≤ a.length i / 2)
    (hv₀ : a.length i / 2 - v₀ ≤ c * a.length i) {z : ℝ → State}
    (hode : ∀ v ∈ Icc v₀ (a.length i / 2),
      HasDerivAt z ((a.frame i).coefficient m (p, v) (z v)) v) :
    ‖z (a.length i / 2)‖ ≤ upperFactor M u r0 *
      Real.exp (4 * c ^ 2 * PulseSeed.fastRate M u r0 * (a.band i : ℝ) ^ 2) * ‖z v₀‖ := by
  have hlen := a.length_pos hr i
  have hg := family_norm_le_integral a hh hr hM hu huM hL hslot hlarge i hp hm h0
    (by linarith) (f := fun _ ↦ 0) continuousOn_const
    (fun v hv ↦ by simpa only [add_zero] using hode v hv) (a.length i / 2) ⟨h01, le_rfl⟩
  simp only [norm_zero, zero_div, intervalIntegral.integral_zero, add_zero] at hg
  rw [ReducedPulse.referenceP_mid, mul_one] at hg
  have hg' : ‖z (a.length i / 2)‖ ≤
      upperFactor M u r0 * (‖z v₀‖ / referenceP (a.lam i) u (a.length i) v₀) := hg
  have hvb : |v₀ - a.length i / 2| ≤ c * a.length i := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hv₀
  have hv : v₀ ∈ Icc 0 (a.length i) := ⟨h0, by linarith⟩
  have hP : Real.exp (-(4 * c ^ 2 * PulseSeed.fastRate (a.lam i) u r0 * (a.band i : ℝ) ^ 2)) ≤
      referenceP (a.lam i) u (a.length i) v₀ :=
    PulseSeed.le_envelope (u := u) (a.lambda_pos hM i) hr hh (hlarge i).four_le hv hvb
  have hX : 4 * c ^ 2 * PulseSeed.fastRate (a.lam i) u r0 * (a.band i : ℝ) ^ 2 ≤
      4 * c ^ 2 * PulseSeed.fastRate M u r0 * (a.band i : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (PulseSeed.fastRate_mono (u := u) hr.le (a.lambda_bound i).2) (by positivity))
      (sq_nonneg _)
  exact le_mul_exp_of_exp_neg_le (upperFactor_pos M u r0).le
    ((Real.exp_le_exp.2 (neg_le_neg hX)).trans hP) (norm_nonneg _) hg'

/-- **The primary pulse of a member is a solution with seed in the cone.** Let `a` be a phase
family on large bands as in `family_cone_growth`, `i` a member of band `n` with
`2 coneConstant (eigenGap (1/M) u) (modalConstant M u) ≤ n²` and `p` a point of its carrier.
The primary pulse of the member at `p`, started from the reference envelope, solves the modal
equation of the first harmonic at every slot time `v ∈ [0, a.length i]`, and its coordinates
satisfy `0 < z₊ (v)` and `|z₋ (v)| ≤ z₊ (v)` there. So the hypotheses of `family_cone_growth`,
`family_amplification` and `family_seed_ratio` on the solution hold for the primary pulse on
every subinterval of the slot: these statements are not empty.

Why it matters: it is the instance of the premises of the lower bounds: a solution of the modal
equation with seed in the cone exists at every slot time.
Proof idea: `primary_hasDerivAt` and `primary_cone` for the frame of the member, with the
bounds of the family. -/
theorem family_primary_cone (i : ι) {p : Slow} (hp : p ∈ D.carrier i)
    (hband : 2 * coneConstant (eigenGap (1 / M) u) (modalConstant M u) ≤
      ChartScales.S (a.band i))
    {v : ℝ} (hv : v ∈ Icc 0 (a.length i)) :
    HasDerivAt
        (PrimaryODE.primary (a.length_pos hr i).le (a.frame i)
          (fun z ↦ referenceP (a.lam i) u (a.length i) z.2) p)
        ((a.frame i).coefficient 1 (p, v)
          (PrimaryODE.primary (a.length_pos hr i).le (a.frame i)
            (fun z ↦ referenceP (a.lam i) u (a.length i) z.2) p v)) v ∧
      0 < PrimaryODE.primary (a.length_pos hr i).le (a.frame i)
        (fun z ↦ referenceP (a.lam i) u (a.length i) z.2) p v 0 ∧
      |PrimaryODE.primary (a.length_pos hr i).le (a.frame i)
          (fun z ↦ referenceP (a.lam i) u (a.length i) z.2) p v 1| ≤
        PrimaryODE.primary (a.length_pos hr i).le (a.frame i)
          (fun z ↦ referenceP (a.lam i) u (a.length i) z.2) p v 0 := by
  obtain ⟨hS, hslotL, herr, hvisc⟩ := family_data a hh hr hu huM hL hslot hlarge i hp
  have hcst := error_constants_nonneg (u := u) hM
  have hA := PrimaryTargetBounds.coefficient_continuous a hh hr hM hu huM hL hslot hlarge i
  exact ⟨primary_hasDerivAt (a.frame i) (a.length_pos hr i).le
      (fun z ↦ referenceP (a.lam i) u (a.length i) z.2) hA hp hv,
    primary_cone (a.frame i) (a.length_pos hr i) (a.lambda_pos hM i) hu.le hA hp hcst.2.1
      hcst.2.2 hS (family_cone a hM i hband) hslotL (fun _ _ ↦ rfl) herr hvisc hv⟩

/-- **The pulses of a family from above.** Under the hypotheses of
`SeedLowerBound.family_radialPrimary_ge_envelope`, which include the cone condition of the
band, the radial component `x` of the primary pulse of member `i` satisfies, at every point `p`
of the carrier and every slot time `v ∈ [0, a.length i]`,
`x v ≤ primaryUpper (modalConstant M u) (dampingConstant M) (2 r0 T_g) · P v`.

Why it matters: with `SeedLowerBound.family_radialPrimary_ge_envelope` the pulse of every member
of a large band lies between two fixed multiples of its envelope.
Proof idea: `radialPrimary_le_envelope` for the frame of the member, with the bounds of the
family. -/
theorem family_radialPrimary_le_envelope (i : ι) {p : Slow} (hp : p ∈ D.carrier i)
    (hband : 2 * coneConstant (eigenGap (1 / M) u) (modalConstant M u) ≤
      ChartScales.S (a.band i))
    {v : ℝ} (hv : v ∈ Icc 0 (a.length i)) :
    PrimaryODE.radialPrimary (a.length_pos hr i).le (a.frame i)
        (fun z ↦ referenceP (a.lam i) u (a.length i) z.2) p v ≤
      PrimaryCovarianceBounds.primaryUpper (modalConstant M u) (dampingConstant M)
        (2 * r0 * ChartScales.Tg) * referenceP (a.lam i) u (a.length i) v := by
  obtain ⟨hS, hslotL, herr, hvisc⟩ := family_data a hh hr hu huM hL hslot hlarge i hp
  have hcst := error_constants_nonneg (u := u) hM
  exact radialPrimary_le_envelope (a.frame i) (a.length_pos hr i) (a.lambda_pos hM i) hu.le
    (PrimaryTargetBounds.coefficient_continuous a hh hr hM hu huM hL hslot hlarge i) hp
    hcst.2.1 hcst.2.2 hS (family_cone a hM i hband) hslotL (fun _ _ ↦ rfl) herr hvisc hv

/-- **A seed error relative to the pulse at the midpoint of its slot.** Let `a` be a phase
family on large bands as in `family_cone_growth`, `i` a member of band `n` with slot length
`ell` and `2 coneConstant (eigenGap (1/M) u) (modalConstant M u) ≤ n²`, `p` a point of its
carrier, and `x` the radial component of the primary pulse. Let `w` solve the modal equation of
the first harmonic on `[v₀, ell / 2]`, where `0 ≤ v₀` and `c ell ≤ ell / 2 - v₀` with `c ≥ 0`,
with `0 < w₊ (v₀)` and `|w₋ (v₀)| ≤ w₊ (v₀)`. Then
`(2/3) lowerFactor M u r0 ² · exp (4 c² slowRate (1/M) u r0 · n²) · w₊ (v₀) ≤
w₊ (ell / 2) / x (ell / 2)`: the growing coordinate of a perturbation of absolute size
`w₊ (v₀)` at slot time `v₀` is, at the midpoint of the slot, at least this multiple of the
radial component of the pulse there. The quotient `w₊ / x` at equal times is not shown to grow:
the pulse and the perturbation are amplified by the same envelope. The midpoint is the maximum
of the reference envelope; it is not shown to be the maximum of the pulse.

Why it matters: it measures the amplified seed error in units of the pulse at the midpoint of
its slot.
Proof idea: `family_amplification` bounds `w₊ (ell / 2)` from below. At the midpoint, where the
envelope is `1`, `family_radialPrimary_le_envelope` bounds `x` from above by
`3 / (2 lowerFactor)`, and `x` is positive there (`SeedLowerBound.family_radialPrimary_ge`). -/
theorem family_seed_ratio (i : ι) {p : Slow} (hp : p ∈ D.carrier i)
    (hband : 2 * coneConstant (eigenGap (1 / M) u) (modalConstant M u) ≤
      ChartScales.S (a.band i))
    {c v₀ : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ v₀) (hv₀ : c * a.length i ≤ a.length i / 2 - v₀)
    {w : ℝ → State}
    (hode : ∀ v ∈ Icc v₀ (a.length i / 2),
      HasDerivAt w ((a.frame i).coefficient 1 (p, v) (w v)) v)
    (hplus : 0 < w v₀ 0) (hcone : |w v₀ 1| ≤ w v₀ 0) :
    2 / 3 * lowerFactor M u r0 ^ 2 *
        Real.exp (4 * c ^ 2 * PulseSeed.slowRate (1 / M) u r0 * (a.band i : ℝ) ^ 2) *
        w v₀ 0 ≤
      w (a.length i / 2) 0 /
        PrimaryODE.radialPrimary (a.length_pos hr i).le (a.frame i)
          (fun z ↦ referenceP (a.lam i) u (a.length i) z.2) p (a.length i / 2) := by
  have hlen := a.length_pos hr i
  have hmid : a.length i / 2 ∈ Icc 0 (a.length i) := ⟨by linarith, by linarith⟩
  have hx := family_radialPrimary_le_envelope a hh hr hM hu huM hL hslot hlarge i hp hband hmid
  rw [ReducedPulse.referenceP_mid, mul_one] at hx
  have hx' : PrimaryODE.radialPrimary (a.length_pos hr i).le (a.frame i)
      (fun z ↦ referenceP (a.lam i) u (a.length i) z.2) p (a.length i / 2) ≤
      3 * Real.exp ((dampingConstant M + 2 * modalConstant M u) * (2 * r0 * ChartScales.Tg)) /
        2 := hx
  have hxpos := (SeedLowerBound.pulseFloor_pos M u r0 (a.band i)).trans_le
    (SeedLowerBound.family_radialPrimary_ge a hh hr hM hu huM hL hslot hlarge i hp hband hmid)
  have hw := family_amplification a hh hr hM hu huM hL hslot hlarge i hp hband hc h0 hv₀ hode
    hplus hcone
  have hlfe : lowerFactor M u r0 *
      Real.exp ((dampingConstant M + 2 * modalConstant M u) * (2 * r0 * ChartScales.Tg)) =
        1 := by
    unfold lowerFactor
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hcoef : 0 ≤ 2 / 3 * lowerFactor M u r0 ^ 2 *
      Real.exp (4 * c ^ 2 * PulseSeed.slowRate (1 / M) u r0 * (a.band i : ℝ) ^ 2) * w v₀ 0 :=
    mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hplus.le
  rw [le_div_iff₀ hxpos]
  calc
    _ ≤ 2 / 3 * lowerFactor M u r0 ^ 2 *
        Real.exp (4 * c ^ 2 * PulseSeed.slowRate (1 / M) u r0 * (a.band i : ℝ) ^ 2) *
        w v₀ 0 * (3 * Real.exp ((dampingConstant M + 2 * modalConstant M u) *
          (2 * r0 * ChartScales.Tg)) / 2) := mul_le_mul_of_nonneg_left hx' hcoef
    _ = lowerFactor M u r0 * Real.exp ((dampingConstant M + 2 * modalConstant M u) *
          (2 * r0 * ChartScales.Tg)) *
        (lowerFactor M u r0 *
          Real.exp (4 * c ^ 2 * PulseSeed.slowRate (1 / M) u r0 * (a.band i : ℝ) ^ 2) *
          w v₀ 0) := by ring
    _ = lowerFactor M u r0 *
          Real.exp (4 * c ^ 2 * PulseSeed.slowRate (1 / M) u r0 * (a.band i : ℝ) ^ 2) *
          w v₀ 0 := by rw [hlfe, one_mul]
    _ ≤ w (a.length i / 2) 0 := hw

end Family

/-! ## The pulses of the selected construction -/

section Selected

open CorrectionInitialization

variable {B N0 : ℕ}

/-- **Amplification of a seed by the pulse equation of the selected construction.** Let `M`
and `u` be the constants of the prepared geometry, `r₀` the slot radius, `L` a label of band `n`
with `GaussianError.LargeLabel` and slot length `ell`, `j` a column and `p` a point of the chart
carrier of `L`. Let `z` solve the modal equation of the first harmonic of the frame of `(j, L)`
on `[v₀, ell / 2]`, where `0 ≤ v₀` and `c ell ≤ ell / 2 - v₀` with `c ≥ 0`, and let
`0 < z₊ (v₀)` and `|z₋ (v₀)| ≤ z₊ (v₀)`. Then
`lowerFactor M u r₀ · exp (4 c² slowRate (1/M) u r₀ · n²) · z₊ (v₀) ≤ z₊ (ell / 2)`.

Why it matters: in the equation of one wave of a large band of the constructed flow, an early
error in the growing direction is multiplied, up to the middle of the slot, by at least a
constant times a Gaussian in the band index. The equation is an ordinary differential equation
for two amplitudes of one wave. This is not a statement about the linearized Navier–Stokes
equations or about a perturbed flow.
Proof idea: `family_amplification` for the family of frames of the selected construction. The
hypothesis `GaussianError.LargeLabel` is the cone condition of the band. -/
@[answers perturbation : construction]
theorem selected_amplification (j : Fin 2) (L : SelectedPrimary.Label B N0) {p : Slow}
    (hp : p ∈ (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).carrier L)
    (hlarge : GaussianError.LargeLabel B N0 L) {c v₀ : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ v₀)
    (hv₀ : c * (SelectedPrimary.phases B N0 j).L L ≤
      (SelectedPrimary.phases B N0 j).L L / 2 - v₀)
    {z : ℝ → State}
    (hode : ∀ v ∈ Icc v₀ ((SelectedPrimary.phases B N0 j).L L / 2), HasDerivAt z
      (((SelectedPrimary.phases B N0 j).frame L).coefficient 1 (p, v) (z v)) v)
    (hplus : 0 < z v₀ 0) (hcone : |z v₀ 1| ≤ z v₀ 0) :
    lowerFactor (SelectedPrimary.choice B N0).prepared.M
        (SelectedPrimary.choice B N0).prepared.u SelectedPrimary.slots.radius *
        Real.exp (4 * c ^ 2 *
          PulseSeed.slowRate (1 / (SelectedPrimary.choice B N0).prepared.M)
            (SelectedPrimary.choice B N0).prepared.u SelectedPrimary.slots.radius *
          (BaseChartJets.cellBand L : ℝ) ^ 2) *
        z v₀ 0 ≤ z ((SelectedPrimary.phases B N0 j).L L / 2) 0 := by
  let a := (SelectedPrimary.choice B N0).prepared
  let fam := PrimaryGeometryAssembly.family SelectedPrimary.certificate
    SelectedPrimary.modulation a j
  have hh : 0 ≤ SelectedPrimary.h := SelectedPrimary.outgoing.data.h_pos.le
  have hlargeBand : ∀ L', BasePhaseGeometry.LargeBand SelectedPrimary.h a.M a.u (fam.band L') :=
    fun L' ↦ a.large _ L'.property
  exact family_amplification fam hh SelectedPrimary.slots.radius_pos a.one_le_M a.u_pos a.u_le
    a.length_bound a.slot_bound hlargeBand L hp hlarge hc h0 hv₀ hode hplus hcone

/-- **No solution of the pulse equations of the selected construction is amplified by more than
the Gaussian rate.** Let `M` and `u` be the constants of the prepared geometry, `r₀` the slot
radius, `L` a label of band `n` with slot length `ell`, `j` a column, `p` a point of the chart
carrier of `L` and `m ≠ 0` a harmonic. Let `z` solve the modal equation of harmonic `m` of the
frame of `(j, L)` on `[v₀, ell / 2]`, where `0 ≤ v₀ ≤ ell / 2` and `ell / 2 - v₀ ≤ c ell`.
Then, whatever `z v₀` is,
`‖z (ell / 2)‖ ≤ upperFactor M u r₀ · exp (4 c² fastRate M u r₀ · n²) · ‖z v₀‖`. This holds for
every label of the construction.

Why it matters: no solution of the pulse equation of a nonzero harmonic of the constructed flow
grows, over a slot time of relative length at most `c` before the middle of the slot, by more
than a bound of the same Gaussian form as the lower bound `selected_amplification`, with the
rate `fastRate M u r₀` in the place of `slowRate (1/M) u r₀`. It is a statement about the same
ordinary differential equation, not about a perturbed flow.
Proof idea: `family_norm_le` for the family of frames of the selected construction. -/
@[answers perturbation : construction]
theorem selected_norm_le (j : Fin 2) (L : SelectedPrimary.Label B N0) {p : Slow}
    (hp : p ∈ (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).carrier L)
    {m : ℤ} (hm : m ≠ 0) {c v₀ : ℝ} (h0 : 0 ≤ v₀)
    (h01 : v₀ ≤ (SelectedPrimary.phases B N0 j).L L / 2)
    (hv₀ : (SelectedPrimary.phases B N0 j).L L / 2 - v₀ ≤
      c * (SelectedPrimary.phases B N0 j).L L)
    {z : ℝ → State}
    (hode : ∀ v ∈ Icc v₀ ((SelectedPrimary.phases B N0 j).L L / 2), HasDerivAt z
      (((SelectedPrimary.phases B N0 j).frame L).coefficient m (p, v) (z v)) v) :
    ‖z ((SelectedPrimary.phases B N0 j).L L / 2)‖ ≤
      upperFactor (SelectedPrimary.choice B N0).prepared.M
        (SelectedPrimary.choice B N0).prepared.u SelectedPrimary.slots.radius *
        Real.exp (4 * c ^ 2 *
          PulseSeed.fastRate (SelectedPrimary.choice B N0).prepared.M
            (SelectedPrimary.choice B N0).prepared.u SelectedPrimary.slots.radius *
          (BaseChartJets.cellBand L : ℝ) ^ 2) *
        ‖z v₀‖ := by
  let a := (SelectedPrimary.choice B N0).prepared
  let fam := PrimaryGeometryAssembly.family SelectedPrimary.certificate
    SelectedPrimary.modulation a j
  have hh : 0 ≤ SelectedPrimary.h := SelectedPrimary.outgoing.data.h_pos.le
  have hlargeBand : ∀ L', BasePhaseGeometry.LargeBand SelectedPrimary.h a.M a.u (fam.band L') :=
    fun L' ↦ a.large _ L'.property
  exact family_norm_le fam hh SelectedPrimary.slots.radius_pos a.one_le_M a.u_pos a.u_le
    a.length_bound a.slot_bound hlargeBand L hp hm h0 h01 hv₀ hode

/-- **Every large band of the selected construction.** For every budget `B` and threshold `N0`
there is a band `N` such that, for every label `L` of band `n ≥ N`, both columns `j`, every
point `p` of the chart carrier of `L`, every `c ≥ 0` and `v₀ ≥ 0` with
`c ell ≤ ell / 2 - v₀` and every solution `z` of the modal equation of the first harmonic of the
frame of `(j, L)` on `[v₀, ell / 2]` with `0 < z₊ (v₀)` and `|z₋ (v₀)| ≤ z₊ (v₀)`:
`lowerFactor M u r₀ · exp (4 c² slowRate (1/M) u r₀ · n²) · z₊ (v₀) ≤ z₊ (ell / 2)`. The band
`N` is not computed.

Why it matters: the lower bound holds for every label from some band on, with no hypothesis on
the label.
Proof idea: `GaussianError.exists_largeLabel` gives a band from which every label has
`GaussianError.LargeLabel`; then `selected_amplification`. -/
@[answers perturbation : construction]
theorem exists_band_amplification (B N0 : ℕ) :
    ∃ N : ℕ, ∀ (j : Fin 2) (L : SelectedPrimary.Label B N0), N ≤ BaseChartJets.cellBand L →
      ∀ p ∈ (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier L,
      ∀ (c v₀ : ℝ) (z : ℝ → State), 0 ≤ c → 0 ≤ v₀ →
        c * (SelectedPrimary.phases B N0 j).L L ≤
          (SelectedPrimary.phases B N0 j).L L / 2 - v₀ →
        (∀ v ∈ Icc v₀ ((SelectedPrimary.phases B N0 j).L L / 2), HasDerivAt z
          (((SelectedPrimary.phases B N0 j).frame L).coefficient 1 (p, v) (z v)) v) →
        0 < z v₀ 0 → |z v₀ 1| ≤ z v₀ 0 →
        lowerFactor (SelectedPrimary.choice B N0).prepared.M
            (SelectedPrimary.choice B N0).prepared.u SelectedPrimary.slots.radius *
            Real.exp (4 * c ^ 2 *
              PulseSeed.slowRate (1 / (SelectedPrimary.choice B N0).prepared.M)
                (SelectedPrimary.choice B N0).prepared.u SelectedPrimary.slots.radius *
              (BaseChartJets.cellBand L : ℝ) ^ 2) *
            z v₀ 0 ≤ z ((SelectedPrimary.phases B N0 j).L L / 2) 0 := by
  obtain ⟨N, hN⟩ := GaussianError.exists_largeLabel B N0
  exact ⟨N, fun j L hL p hp c v₀ z hc h0 hv₀ hode hplus hcone ↦
    selected_amplification j L hp (hN L hL) hc h0 hv₀ hode hplus hcone⟩

/-- **A seed error relative to a pulse of the selected construction at the midpoint of its
slot.** Let `M` and `u` be the constants of the prepared geometry, `r₀` the slot radius, `L` a
label of band `n` with `GaussianError.LargeLabel` and slot length `ell`, `j` a column and `p` a
point of the chart carrier of `L`. Let `w` solve the modal equation of the first harmonic of the
frame of `(j, L)` on `[v₀, ell / 2]`, where `0 ≤ v₀` and `c ell ≤ ell / 2 - v₀` with `c ≥ 0`,
with `0 < w₊ (v₀)` and `|w₋ (v₀)| ≤ w₊ (v₀)`. Then
`(2/3) lowerFactor M u r₀ ² · exp (4 c² slowRate (1/M) u r₀ · n²) · w₊ (v₀) ≤
w₊ (ell / 2) / x`, where `x` is the first component of the normalized pulse of `(j, L)` at the
normalized slot time `1/2`, the radial component of the primary pulse at the midpoint of its
slot. The quotient `w₊ / x` at equal times is not shown to grow, and the midpoint is not shown
to be the maximum of the pulse.

Why it matters: for a wave of a large band of the constructed flow, the error that grows from a
seed in the cone is compared with the pulse itself at the middle of its slot.
Proof idea: `family_seed_ratio` for the family of frames of the selected construction. The first
component of the normalized pulse at the normalized slot time `1/2` is the radial component of
the primary pulse at the midpoint (`SeedLowerBound.normalizedPulse_apply_zero`). -/
@[answers perturbation : construction]
theorem selected_seed_ratio (j : Fin 2) (L : SelectedPrimary.Label B N0) {p : Slow}
    (hp : p ∈ (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
      (SelectedPrimary.choice B N0).prepared.N).carrier L)
    (hlarge : GaussianError.LargeLabel B N0 L) {c v₀ : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ v₀)
    (hv₀ : c * (SelectedPrimary.phases B N0 j).L L ≤
      (SelectedPrimary.phases B N0 j).L L / 2 - v₀)
    {w : ℝ → State}
    (hode : ∀ v ∈ Icc v₀ ((SelectedPrimary.phases B N0 j).L L / 2), HasDerivAt w
      (((SelectedPrimary.phases B N0 j).frame L).coefficient 1 (p, v) (w v)) v)
    (hplus : 0 < w v₀ 0) (hcone : |w v₀ 1| ≤ w v₀ 0) :
    2 / 3 * lowerFactor (SelectedPrimary.choice B N0).prepared.M
        (SelectedPrimary.choice B N0).prepared.u SelectedPrimary.slots.radius ^ 2 *
        Real.exp (4 * c ^ 2 *
          PulseSeed.slowRate (1 / (SelectedPrimary.choice B N0).prepared.M)
            (SelectedPrimary.choice B N0).prepared.u SelectedPrimary.slots.radius *
          (BaseChartJets.cellBand L : ℝ) ^ 2) *
        w v₀ 0 ≤
      w ((SelectedPrimary.phases B N0 j).L L / 2) 0 /
        PrimaryPulseBounds.normalizedPulse ((SelectedPrimary.phases B N0 j).frame L)
          ((SelectedPrimary.phases B N0 j).lam L) ((SelectedPrimary.phases B N0 j).u L)
          ((SelectedPrimary.phases B N0 j).L L) (p, 1 / 2) 0 := by
  let a := (SelectedPrimary.choice B N0).prepared
  let fam := PrimaryGeometryAssembly.family SelectedPrimary.certificate
    SelectedPrimary.modulation a j
  have hh : 0 ≤ SelectedPrimary.h := SelectedPrimary.outgoing.data.h_pos.le
  have hr := SelectedPrimary.slots.radius_pos
  have hlargeBand : ∀ L', BasePhaseGeometry.LargeBand SelectedPrimary.h a.M a.u (fam.band L') :=
    fun L' ↦ a.large _ L'.property
  have hlen := fam.length_pos hr L
  have hA := PrimaryTargetBounds.coefficient_continuous fam hh hr a.one_le_M a.u_pos a.u_le
    a.length_bound a.slot_bound hlargeBand L
  have he := SeedLowerBound.normalizedPulse_apply_zero (d := fam.frame L) (lam := fam.lam L)
    (u := a.u) hlen _ hA hp (θ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hhalf : fam.length L * (1 / 2) = fam.length L / 2 := by ring
  rw [hhalf] at he
  have hb := family_seed_ratio fam hh hr a.one_le_M a.u_pos a.u_le a.length_bound a.slot_bound
    hlargeBand L hp hlarge hc h0 hv₀ hode hplus hcone
  change _ ≤ w (fam.length L / 2) 0 /
    PrimaryPulseBounds.normalizedPulse (fam.frame L) (fam.lam L) a.u (fam.length L) (p, 1 / 2) 0
  rw [he]
  exact hb

end Selected

end NavierStokes.Amplification
