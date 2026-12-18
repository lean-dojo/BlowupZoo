/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Hypo.ScaleBudget
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Questions.NavierStokes

/-!
# The amplitude equation of a packet with a damping

## Motivation

Question `unforced` (from Hou's second question), thought experiment `hypo`: what does a
dissipation of lower order, `-ν (-Δ)^s u`, do to the amplitude of one wave packet of the unforced
Euler blowup of level 6? This module answers for the leading model of a packet, an ordinary
differential equation with a damping rate. It does not answer for a solution of a dissipative
equation.

## The idea

Along a particle path of the parent flow, with velocity gradient `M(t)`, the normal `m` and the
amplitude `v` of a packet of the unforced Euler blowup obey the linear system (2.4) of the paper,

`m' = -Mᵀ m`, `v' = -M v + 2 (m · M v / |m|²) m`, `m · v = 0`.

A dissipation term `-ν (-Δ)^s u` acts on a wave `v f(K m · y)` of wavenumber `K |m|`, to leading
order in `1/K`, as the multiplication of its first harmonic by `-ν (K |m|)^{2s}`. This is exact
for a plane wave on a linear flow (the waves of Craik and Criminale, which they wrote for the
Navier–Stokes equations). The leading amplitude equation of the first harmonic is then

`v' = -M v + 2 (m · M v / |m|²) m - d v`, with the damping rate `d(t) = ν (K |m(t)|)^{2s}`.

The module studies this equation for any rate `d`, in three steps. A scalar damping is an
integrating factor: the damped amplitude is the undamped one times `e^{-D}` with `D' = d`, so
the damping changes the size of the amplitude and not its direction. The length of `v` grows at
most at the rate `‖M‖ - d`, because the term along `m` does not change the length of an
amplitude that is transverse to `m`. At the scales (5.3) of the paper the damping exponent of a
late packet over a fixed time, even after the loss of a fixed power of the frequency of its
parent, exceeds every fixed multiple of the shear of the parent plus every fixed multiple of the
scale parameter of the stage. So the damping wins against every growth that a parent with a
gradient of the size of its shear can give.

## Main results

* **definition** `NavierStokes.Hypo.IsDampedAmplitude`: `v` solves
  `v' = -M v + 2 (m · M v / |m|²) m - d v` at every time of a set `I` and is transverse to `m`
  there. The space is any real inner product space, and `M`, `m` and the real rate `d` are any
  functions of time. For `d = 0` it is the amplitude equation (2.4) of the paper.
* **general lemma** `NavierStokes.Hypo.IsDampedAmplitude.smul_exp`: the damping is an integrating
  factor. If `v` solves the damped equation on `I` and `D' = d` on `I`, then `e^{D} v` solves the
  equation without damping on `I`. Conversely
  (`NavierStokes.Hypo.IsDampedAmplitude.of_undamped`): if `w` solves the equation without
  damping, `e^{-D} w` solves the damped one. So `v` solves the damped equation exactly when
  `e^{D} v` solves the undamped one. All solutions, for any `M`, `m`, `d` and `I`.
* **general lemma** `NavierStokes.Hypo.IsDampedAmplitude.norm_le`: the gradient of the parent gives
  a growth exponent at most `G t`, and a lower bound for the rate is subtracted from it. If
  `‖M(t)‖ ≤ G` and `d(t) ≥ δ` on `[0, T]`, every solution on `[0, T]`, transverse to `m` as the
  definition asks, satisfies `‖v(t)‖ ≤ ‖v(0)‖ e^{(G - δ) t}` there. (The rate `d` may be any real
  function; it is a damping where it is nonnegative.)
* **family** `NavierStokes.Hypo.eventually_amplitude_le`: at the scales (5.3) of the paper the
  damping exceeds every growth that such a parent can give. Fix a first stage `J ≥ 1`, a base
  scale `X ≥ 1`, `ν, s, t₀ > 0` and constants `C`, `G ≥ 0`, `B`. From some stage on, for every
  solution of the damped amplitude equation on `[0, T]`, `t₀ ≤ T ≤ 1`, with a gradient
  `‖M‖ ≤ G h_j` and a rate `d ≥ ν (K_{j+1} / k_j^C)^{2s}`: `‖v(t)‖ ≤ e^{-B x_j} ‖v(0)‖` for all
  `t ∈ [t₀, T]`. The two bounds are hypotheses. A family: the scales (5.3) with every `J ≥ 1`
  and `X ≥ 1`, and the solutions of the model equation that satisfy the two bounds. In the
  construction the gradient of the parent of the packet `j + 1` is at most a constant times
  `h_j`, the packet waits from time zero to its activation at a time `≥ S_base/12`, and the
  amplification estimate needs it larger at its target time than at time zero by `e^{x_j/8}` up
  to powers of the other scales. The hypothesis on the rate is the lower bound `|m| ≥ k_j^{-C}`
  for the normal; it is an assumption here.

## Relations

* `NavierStokes.Hypo.eventually_amplitude_le` is a corollary of
  `NavierStokes.Hypo.IsDampedAmplitude.norm_le` and of the limit of the scales
  `NavierStokes.Hypo.tendsto_dampingExponent_sub_growth` of `NavierStokes/Hypo/ScaleBudget.lean`:
  `ν t (K_{j+1} / k_j^C)^{2s} - G h_j - B x_j → ∞`. It uses `NavierStokes.Hypo.dampingExponent`
  and `NavierStokes.Hypo.wavenumber` of that module.
* `NavierStokes.Hypo.IsDampedAmplitude.smul_exp` and
  `NavierStokes.Hypo.IsDampedAmplitude.of_undamped` are converse to each other. The bound
  `NavierStokes.Hypo.IsDampedAmplitude.norm_le` does not use them.
* The scales are those of level 6: `Euler.PacketSourceScaleChoice.scaleSequence`,
  `Euler.PacketSourceScaleSequence.frequency` and `Euler.PacketSourceScaleSequence.shear`.
* From Mathlib: `antitoneOn_of_deriv_nonpos`, for the monotone quantity behind the bound.
* No later module imports this one.

## What stays open

The module is about one ordinary differential equation, a model. It is not proved that this
equation describes a packet of a solution of a dissipative equation, and the higher harmonics
of the profile of a packet, which are damped more, are not considered. The two bounds of
`NavierStokes.Hypo.eventually_amplitude_le` are hypotheses: no theorem bounds the gradient of
the parent by `G h_j` in a dissipative flow, or the transported normal from below by `k_j^{-C}`. The
stage from which its conclusion holds depends on `J`, `X`, `ν`, `s`, `t₀`, `C`, `G` and `B` and
is not computed. No statement here says that a solution of a dissipative equation exists, is
damped or stays regular.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  The system (2.4); (4.12), (4.22) and (5.4) for the amplification and the gradient bound.
* A. D. D. Craik and W. O. Criminale, *Evolution of wavelike disturbances in shear flows: a class
  of exact solutions of the Navier–Stokes equations*, Proc. R. Soc. Lond. A 406 (1986), 13–26:
  plane waves on linear flows, with the viscous factor `exp (-ν ∫ |m|²)`.
* F. Santibáñez-Leal, *How much dissipation can a multiscale layer cascade carry?*, Zenodo,
  [doi:10.5281/zenodo.24231927](https://doi.org/10.5281/zenodo.24231927) (14 November 2026, not
  refereed), equations (4) and (5): the amplitude system of a layer with one damping term per
  amplitude, exact for a single mode, and growth only while the damping rate is below the
  growth rate.
* Z. Lei and X. Ren, *Finite-time blowup for Navier–Stokes with smooth forcing, Part II*,
  [arXiv:2611.06869](https://arxiv.org/abs/2611.06869): in the forced construction the amplitude
  equation of a pulse has a shear term and a viscous term of the same order.
-/

noncomputable section

open Filter Real Set
open scoped Topology InnerProductSpace
open Euler.PacketSourceScaleSequence Euler.PacketSourceScaleChoice Euler.Scale

namespace NavierStokes.Hypo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `v` solves the amplitude equation `v' = -M v + 2 (m · M v / |m|²) m - d v` of a packet with
normal `m` in the parent gradient `M`, with the damping rate `d`, on the set `I` of times, and
is transverse to `m` there. For `d = 0` this is the amplitude equation (2.4) of the paper. -/
structure IsDampedAmplitude (M : ℝ → E →L[ℝ] E) (m : ℝ → E) (d : ℝ → ℝ) (v : ℝ → E)
    (I : Set ℝ) : Prop where
  /-- The equation at every time of `I`. -/
  deriv : ∀ t ∈ I, HasDerivAt v
    (-(M t (v t)) + (2 * (⟪m t, M t (v t)⟫_ℝ / ‖m t‖ ^ 2)) • m t - d t • v t) t
  /-- The amplitude is transverse to the normal. -/
  transverse : ∀ t ∈ I, ⟪m t, v t⟫_ℝ = 0

namespace IsDampedAmplitude

variable {M : ℝ → E →L[ℝ] E} {m : ℝ → E} {d : ℝ → ℝ} {v : ℝ → E} {I : Set ℝ}

/-- **The damping is an integrating factor.** In every real inner product space, for every
gradient `M`, normal `m`, rate `d` and set `I` of times: if `v` solves the damped equation and
`D' = d` on `I`, then `e^{D} v` solves the equation without damping on `I`.

Why it matters: a scalar damping changes the size of the amplitude of a packet and not its
direction, so the damped packet is the undamped one times `e^{-D}`
(`IsDampedAmplitude.of_undamped` is the converse).
Proof idea: the product rule. The derivative of the factor `e^{D}` gives the term `d e^{D} v`,
which cancels the damping term; the rest of the equation is linear in `v`. -/
@[answers unforced : lemma]
theorem smul_exp (hv : IsDampedAmplitude M m d v I) {D : ℝ → ℝ}
    (hD : ∀ t ∈ I, HasDerivAt D (d t) t) :
    IsDampedAmplitude M m (fun _ ↦ 0) (fun t ↦ exp (D t) • v t) I where
  deriv t ht := by
    have h := (hD t ht).exp.smul (hv.deriv t ht)
    convert h using 1
    simp only [map_smul, inner_smul_right, smul_sub, smul_add, smul_neg, smul_smul]
    module
  transverse t ht := by
    rw [inner_smul_right, hv.transverse t ht, mul_zero]

/-- Conversely, if `w` solves the equation without damping and `D' = d` on `I`, then `e^{-D} w`
solves the damped equation: the amplitude of the damped packet is the amplitude of the
undamped one times `e^{-D}`. It holds in every real inner product space, for every gradient `M`,
normal `m`, rate `d` and set `I` of times.

Why it matters: with `IsDampedAmplitude.smul_exp` it shows that `v` solves the damped equation
exactly when `e^{D} v` solves the undamped one.
Proof idea: the product rule. The derivative of the factor `e^{-D}` gives the damping term. -/
theorem of_undamped {w : ℝ → E} (hw : IsDampedAmplitude M m (fun _ ↦ 0) w I) {D : ℝ → ℝ}
    (hD : ∀ t ∈ I, HasDerivAt D (d t) t) :
    IsDampedAmplitude M m d (fun t ↦ exp (-D t) • w t) I where
  deriv t ht := by
    have h := (hD t ht).neg.exp.smul (hw.deriv t ht)
    convert h using 1
    simp only [map_smul, inner_smul_right, zero_smul, sub_zero, smul_add, smul_neg, smul_smul]
    module
  transverse t ht := by
    rw [inner_smul_right, hw.transverse t ht, mul_zero]

/-- **The growth bound: the bound for the gradient minus the lower bound for the rate.** If
`‖M(t)‖ ≤ G` and `d(t) ≥ δ` on `[0, T]`, a solution of the damped amplitude equation on `[0, T]`
satisfies `‖v(t)‖ ≤ ‖v(0)‖ e^{(G - δ) t}` there. The numbers `G` and `δ` are any reals, and the
solution is transverse to `m`, as `IsDampedAmplitude` asks.

Why it matters: the gradient of the parent gives the amplitude a growth exponent at most `G t`,
and a lower bound for the damping rate is subtracted from it; the amplitude decays when the
rate exceeds the bound for the gradient.
Proof idea: `‖v‖² e^{-2 (G - δ) t}` does not increase. In the derivative of `‖v‖²` the term along
`m` drops because `v` is transverse to `m`, the term of `M` is at most `2 G ‖v‖²`, and the
damping gives at most `-2 δ ‖v‖²`. -/
@[answers unforced : lemma]
theorem norm_le {T G δ : ℝ} (hv : IsDampedAmplitude M m d v (Icc 0 T))
    (hM : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ G) (hd : ∀ t ∈ Icc 0 T, δ ≤ d t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖v t‖ ≤ ‖v 0‖ * exp ((G - δ) * t) := by
  -- `φ(t) = ‖v(t)‖² e^{-2 (G - δ) t}` does not increase
  let φ : ℝ → ℝ := fun r ↦ ‖v r‖ ^ 2 * exp (-(2 * (G - δ)) * r)
  -- the derivative of `φ`, from the equation and the product rule
  have hφ : ∀ r ∈ Icc 0 T, HasDerivAt φ
      ((2 * ⟪v r, -(M r (v r)) + (2 * (⟪m r, M r (v r)⟫_ℝ / ‖m r‖ ^ 2)) • m r - d r • v r⟫_ℝ) *
          exp (-(2 * (G - δ)) * r) +
        ‖v r‖ ^ 2 * (exp (-(2 * (G - δ)) * r) * (-(2 * (G - δ))))) r := by
    intro r hr
    have h1 := (hv.deriv r hr).norm_sq
    have h2 : HasDerivAt (fun r : ℝ ↦ exp (-(2 * (G - δ)) * r))
        (exp (-(2 * (G - δ)) * r) * (-(2 * (G - δ)))) r := by
      have h := ((hasDerivAt_id r).const_mul (-(2 * (G - δ)))).exp
      simpa only [id_eq, mul_one] using h
    exact h1.mul h2
  -- this derivative is at most zero
  have hneg : ∀ r ∈ Icc 0 T,
      (2 * ⟪v r, -(M r (v r)) + (2 * (⟪m r, M r (v r)⟫_ℝ / ‖m r‖ ^ 2)) • m r - d r • v r⟫_ℝ) *
          exp (-(2 * (G - δ)) * r) +
        ‖v r‖ ^ 2 * (exp (-(2 * (G - δ)) * r) * (-(2 * (G - δ)))) ≤ 0 := by
    intro r hr
    have htr : ⟪v r, m r⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv.transverse r hr
    -- the term along `m` drops: `v` is transverse to `m`
    have hin : ⟪v r, -(M r (v r)) + (2 * (⟪m r, M r (v r)⟫_ℝ / ‖m r‖ ^ 2)) • m r - d r • v r⟫_ℝ =
        -⟪v r, M r (v r)⟫_ℝ - d r * ‖v r‖ ^ 2 := by
      rw [inner_sub_right, inner_add_right, inner_neg_right, inner_smul_right, htr, mul_zero,
        add_zero, inner_smul_right, real_inner_self_eq_norm_sq]
    -- the term of the gradient is at most `G ‖v‖²`
    have hMv : -⟪v r, M r (v r)⟫_ℝ ≤ G * ‖v r‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (v r) (M r (v r))
      have h2 := (M r).le_opNorm (v r)
      have h3 := neg_abs_le ⟪v r, M r (v r)⟫_ℝ
      have h4 : ‖v r‖ * ‖M r (v r)‖ ≤ ‖v r‖ * (G * ‖v r‖) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (hM r hr)
          (norm_nonneg _))) (norm_nonneg _)
      nlinarith
    have hdr := mul_le_mul_of_nonneg_right (hd r hr) (sq_nonneg ‖v r‖)
    have hexp := exp_pos (-(2 * (G - δ)) * r)
    rw [hin]
    have hkey : 2 * (-⟪v r, M r (v r)⟫_ℝ - d r * ‖v r‖ ^ 2) - ‖v r‖ ^ 2 * (2 * (G - δ)) ≤ 0 := by
      nlinarith
    have hmul := mul_nonpos_of_nonpos_of_nonneg hkey hexp.le
    nlinarith
  -- so `φ` does not increase on `[0, T]`
  have hanti : AntitoneOn φ (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun r hr ↦ (hφ r hr).continuousAt.continuousWithinAt
    · exact fun r hr ↦ (hφ r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hφ r (interior_subset hr)).deriv]
      exact hneg r (interior_subset hr)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle := hanti h0 ht ht.1
  have hφ0 : φ 0 = ‖v 0‖ ^ 2 := by simp only [φ, mul_zero, exp_zero, mul_one]
  rw [hφ0] at hle
  -- `φ(t) ≤ φ(0)` is the bound for the squares of the norms
  have hsq : ‖v t‖ ^ 2 ≤ (‖v 0‖ * exp ((G - δ) * t)) ^ 2 := by
    have he : exp (-(2 * (G - δ)) * t) * exp ((G - δ) * t) ^ 2 = 1 := by
      rw [← exp_natCast_mul, ← exp_add]
      have : -(2 * (G - δ)) * t + ((2 : ℕ) : ℝ) * ((G - δ) * t) = 0 := by push_cast; ring
      rw [this, exp_zero]
    have hpos := sq_nonneg (exp ((G - δ) * t))
    calc ‖v t‖ ^ 2 = φ t * exp ((G - δ) * t) ^ 2 := by
          simp only [φ]
          rw [mul_assoc, he, mul_one]
      _ ≤ ‖v 0‖ ^ 2 * exp ((G - δ) * t) ^ 2 := mul_le_mul_of_nonneg_right hle hpos
      _ = (‖v 0‖ * exp ((G - δ) * t)) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (exp_pos _).le)

end IsDampedAmplitude

/-! ### At the scales of the construction the damping wins against every growth -/

variable {J : ℕ} {X : ℝ}

/-- **At the scales (5.3) the damping exceeds every growth such a parent can give.** Fix
`J ≥ 1`, `X ≥ 1`, `ν, s, t₀ > 0` and constants `C`, `G ≥ 0`, `B`. From some stage on: for every
`T` with `t₀ ≤ T ≤ 1`, every gradient `M` with `‖M‖ ≤ G h_j` on `[0, T]`, every normal `m` and
every rate `d` with `d ≥ ν (K_{j+1} / k_j^C)^{2s}` on `[0, T]`, every solution `v` of the damped
amplitude equation on `[0, T]` satisfies `‖v(t)‖ ≤ e^{-B x_j} ‖v(0)‖` for all `t ∈ [t₀, T]`. Here
`h_j` and `k_j` are the shear and the frequency of the parent packet, `K_{j+1}` the wavenumber
of the packet at time zero and `x_j` the scale parameter of its stage. The two bounds are
hypotheses, and the statement is about this ordinary differential equation: that a packet of a
solution of a dissipative equation satisfies them is not proved.

Why it matters: the amplification estimate of the construction needs a late packet to be larger
at its target time than at time zero by `e^{x_j/8}`, up to powers of the other scales. In the
leading model with the two bounds, from some stage on the amplitude at every time after a fixed
waiting time `t₀` is at most `e^{-B x_j}` times its size at time zero, for every `B`.
Proof idea: `IsDampedAmplitude.norm_le` gives the exponent `G h_j t - δ t` with `δ` the lower
bound for the rate, and `tendsto_dampingExponent_sub_growth` says that
`δ t₀ - G h_j - B x_j → ∞` along the stages. -/
@[answers unforced : family]
theorem eventually_amplitude_le (hJ : 1 ≤ J) (hX : 1 ≤ X) {ν s t₀ : ℝ} (hν : 0 < ν) (hs : 0 < s)
    (ht₀ : 0 < t₀) (C G B : ℝ) (hG : 0 ≤ G) :
    ∀ᶠ n in atTop, ∀ (T : ℝ), t₀ ≤ T → T ≤ 1 → ∀ (M : ℝ → E →L[ℝ] E) (m : ℝ → E)
      (d : ℝ → ℝ) (v : ℝ → E), IsDampedAmplitude M m d v (Icc 0 T) →
        (∀ t ∈ Icc 0 T, ‖M t‖ ≤ G * shear J X n) →
        (∀ t ∈ Icc 0 T,
          ν * (wavenumber J X (n + 1) / frequency J X n ^ C) ^ (2 * s) ≤ d t) →
        ∀ t ∈ Icc t₀ T, ‖v t‖ ≤ exp (-(B * scaleSequence J X (n + 1))) * ‖v 0‖ := by
  have h := tendsto_dampingExponent_sub_growth (J := J) hJ hX hν hs ht₀ C G B
  filter_upwards [h.eventually_ge_atTop 0] with n hn T ht₀T hT1 M m d v hv hM hd t ht
  have htI : t ∈ Icc 0 T := ⟨ht₀.le.trans ht.1, ht.2⟩
  have hbound := hv.norm_le hM hd htI
  rw [mul_comm]
  refine hbound.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _))
  set δ := ν * (wavenumber J X (n + 1) / frequency J X n ^ C) ^ (2 * s) with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg hν.le (rpow_nonneg (div_pos (wavenumber_pos J X (n + 1))
    (rpow_pos_of_pos (exp_pos _) C)).le _)
  have hsh : 0 ≤ shear J X n := (exp_pos _).le
  have hdamp : dampingExponent ν s t₀
      (wavenumber J X (n + 1) / frequency J X n ^ C) = δ * t₀ := by
    rw [dampingExponent, hδ]
    ring
  rw [hdamp] at hn
  have h1 : G * shear J X n * t ≤ G * shear J X n :=
    mul_le_of_le_one_right (mul_nonneg hG hsh) (ht.2.trans hT1)
  have h2 : δ * t₀ ≤ δ * t := mul_le_mul_of_nonneg_left ht.1 hδ0
  nlinarith

end NavierStokes.Hypo
