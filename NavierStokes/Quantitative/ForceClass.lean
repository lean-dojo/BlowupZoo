/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.BaseForce
import NavierStokes.Quantitative.CriticalNorms
import Questions.NavierStokes

/-!
# The residual of the base flow alone: infinite `p`-th moment for `p ≥ (5/2 - h) / (3/2 + h)`

## Motivation

Questions `force` (Hou's second question; thought experiment `no-force`) and `truncation`
(Hou's fourth question; thought experiment `truncate`): if the waves and the correction cycles
are left out and only the base flow is kept, how large is the force that it needs near the
singular point? This module answers from below. The residual of the base flow, with its own
pressure and at viscosity one, is at least `c q ^ (-(3/2 + h))` on a region of space-time that
reaches every small scale `q`, and its `p`-th moment is infinite for
`p ≥ (5/2 - h) / (3/2 + h)`.

The paper says that the background alone needs an unbounded force (Sections 2 and 2.2) and
names `q ^ (-3/2 - h)` as the scale of the radial stress divergence (Section 3.3).
`NavierStokes.BaseForce` proves this rate, at viscosity one, for the residual of the base flow
`(u_B, p_B)` of Proposition 5.5 on circles of the plane `z = 0`. This module proves the lower
bound on a region of space-time and reads off the divergence of the moments; the paper states
neither.

## The idea

The residual of the base flow is the force of its stress plus an error that stays bounded. Off
the axis the stress force is at least as large as the two weighted radial divergences of the
stress. In the similarity variables the stress is a negative power of the similarity scale `q`
times a normalized stress, and as `q` tends to zero the normalized stress and its radial
derivative tend to those of the leading stress of the profile, uniformly on the active annulus.
The weighted divergences of the leading stress are continuous, and on a full true cone
(Theorem 4.6) they are not zero at one point of the annulus. So they stay away from zero on a
small box around this point. Over that box the
residual is therefore at least a constant times `q ^ (-(3/2 + h))`. For `t` close to `1` this
region contains a box of physical space whose volume is a constant times `(1 - t) ^ (3/2 - h)`.
A field that is this large on sets of this volume has infinite moments from an explicit
exponent on.

In formulas: the residual of `(u_B, p_B)` is at least `c q ^ (-(3/2 + h))` on a region whose
slice at the time `t` contains a box of volume `V (1 - t) ^ (3/2 - h)`, so the iterated lower
integral of its `p`-th power, over space and then over the times before the singular time, is
infinite for every `p ≥ (5/2 - h) / (3/2 + h)`. For `h > 0` this threshold is below `5/3`, the
exponent for which the `L^p` norm of a force over space-time is invariant under the scaling of
the equations. The same holds for every force that equals this residual at the points with
`t < 1` of a neighbourhood of the singular point.

In Lean the steps are the following.
At a point off the axis the stress force of the base flow has at least the norm of the two
weighted radial divergences of the physical stress. At fixed time and height the similarity
scale `q` and the axial similarity variable `η` do not depend on the radius, so as a function
of `s = r² / 2` the physical stress is `q ^ (-A - 1/2)` times the normalized stress `T̂ (q, ·)` at
`(s / q, η)`, and the weighted divergences are `q ^ (-(3/2 + h))` times those of `T̂ (q, ·)` in
the radial similarity variable `X`; no derivative in `η` enters (`stressForce_ge`). By the
comparison (5.43) the stress `T̂ (q, ·)` and its derivative in `X` differ from those of the
leading stress `T₀` by `O(q ^ h)`, uniformly for `X_a ≤ X ≤ X_b` and `|η| ≤ 1`
(`NavierStokes.StressComparison.exists_stress_sub_le`). So the weighted divergences differ from
those of `T₀` at `(X, η)` by `O(q ^ h)`
(`NavierStokes.BaseForce.exists_leadingDivergenceAt_sub_le`). The
weighted divergences of `T₀` are continuous in `(X, η)` and not zero at a point `(X₀, 0)`
(`BaseForce.exists_leadingDivergence_ne_zero`), so they stay away from zero on a box around it.
The error of the residual identity (5.41) is bounded on the region (`exists_error_le`). This
gives `exists_region_residual_ge`. For `t` close to `1` the region contains the box with
half-widths `c₁ √(1 - t)`, `c₁ √(1 - t)`, `c₂ (1 - t) ^ (1/2 - h)` around the point
`(√(2 X₀ (1 - t)), 0, 0)`, of volume `8 c₁² c₂ (1 - t) ^ (3/2 - h)` (`exists_box_residual_ge`),
and the general statements about fields that concentrate
(`NavierStokes.CriticalNorms.Concentrates`) give the integrals. These boxes shrink to the
singular point (`exists_boxAt_subset`), which gives the statements for a force that equals the
residual near it.

## Main results

The statements are for a cone certificate `H`, a finite modulation `v`, every `upper` and every
`B`, as in `NavierStokes.AnnularSlowBase`: this is the family of the base flows. `hcone` is a
full true cone (Theorem 4.6). It is a premise of the statements about the residual and the
forces, from `exists_region_residual_ge` on, and not of `stressForce_ge` and the error bound.
`R` is the Navier–Stokes residual of `(u_B, p_B)` at viscosity one, `q` is the similarity scale
of a space-time point, `X = r² / (2 q)` its radial similarity variable and
`η = z q ^ (-(1/2 - h))` its axial similarity variable.

* **family** `NavierStokes.ForceClass.stressForce_ge`: for every base flow, at a point with
  `t < 1` off the axis the stress force of the base flow is at least `q ^ (-(3/2 + h))` times
  the norm of the weighted radial divergences of `T̂ (q, ·)` at `(X, η)`.
* **family** `NavierStokes.ForceClass.exists_error_le`: for every base flow, the error of (5.41)
  is bounded at the points `(t, x)` with `0 ≤ t < 1`, `‖x‖ ≤ ρ` for a given radius `ρ`, radial
  similarity variable in `[0, X_max]`, where `X_max` is at most the radius of the profile box,
  and small similarity scale.
* **family** `NavierStokes.ForceClass.exists_region_residual_ge`: for every base flow on a full
  true cone there are a radius `X₀` and `δ, η₀, q₀, c > 0`, with `[X₀ - δ, X₀ + δ]` inside the
  active annulus, such that `‖R‖ ≥ c q ^ (-(3/2 + h))` at every point with `t < 1`, `q ≤ q₀`,
  `|X - X₀| ≤ δ` and `|η| ≤ η₀`.
* **family** `NavierStokes.ForceClass.exists_box_residual_ge`: for every base flow on a full
  true cone there are `c₁, c₂, c > 0` such that for `t < 1` close to `1`,
  `‖R‖ ≥ c (1 - t) ^ (-(3/2 + h))` on the box with half-widths `c₁ √(1 - t)`, `c₁ √(1 - t)`,
  `c₂ (1 - t) ^ (1/2 - h)` around `(√(2 X₀ (1 - t)), 0, 0)`.
* **general lemma** `NavierStokes.ForceClass.exists_boxAt_subset`: boxes with such half-widths
  around points `(a √(1 - t), 0, 0)`, `a ≥ 0`, lie in every neighbourhood of the singular point
  `(1, 0)` for `t` close to `1`.
* **family** `NavierStokes.ForceClass.exists_residual_concentrates`: so, for every base flow on
  a full true cone, `R` concentrates with speed exponent `3/2 + h` and volume exponent
  `3/2 - h` (`CriticalNorms.concentrates_of_boxAt`).
* **family** `NavierStokes.ForceClass.lintegral_residual_eq_top`: for every base flow on a full
  true cone, `p ≥ (5/2 - h) / (3/2 + h)` and `T₀ < 1` the iterated lower integral of `‖R‖^p`,
  over `ℝ³` and then over `(T₀, 1)`, is infinite.
* **family** `NavierStokes.ForceClass.exists_force_concentrates`, `lintegral_force_eq_top`: for
  every base flow on a full true cone, if a force `f` equals `R` at the points with `t < 1` of a
  neighbourhood `U` of `(1, 0)`, the field that is `f` on `U` and zero outside concentrates in
  the same way, and for `p ≥ (5/2 - h) / (3/2 + h)` the iterated lower integral of `‖f‖^p` over
  the points of `U` with `T₀ < t < 1` is infinite.
* **construction** `NavierStokes.ForceClass.selected_lintegral_residual_eq_top`:
  `lintegral_residual_eq_top` for the profile `SelectedPrimary` of the construction of
  Theorem 1.1, whose cone is a full true cone (`SelectedPrimary.profile.fullTrueCone`); the other
  statements apply to it in the same way.

## Relations

* Strengthens `NavierStokes.BaseForce`, which has the rate `q ^ (-(3/2 + h))` on circles of the
  plane `z = 0` (`NavierStokes.BaseForce.exists_planePoint_residual_bounds`): here the lower
  bound holds on a region of positive measure, at every height with `|η| ≤ η₀`.
* Uses `NavierStokes.BaseForce.exists_leadingDivergence_ne_zero` (on a full true cone the
  weighted divergences of the leading stress are not zero at a point `(X₀, 0)`),
  `NavierStokes.BaseForce.exists_leadingDivergenceAt_sub_le` (the comparison of the weighted
  divergences, from `NavierStokes.StressComparison.exists_stress_sub_le`),
  `NavierStokes.BaseForce.residual_norm_bounds`, `NavierStokes.AnnularSlowBase.error_jetRate`
  (the error of (5.41)) and, from `NavierStokes.CriticalNorms`, `Concentrates`,
  `concentrates_of_boxAt`, `box_similarity`, `Concentrates.lintegral_lintegral_eq_top` and
  `Concentrates.lintegral_lintegral_slice_eq_top`.
* Inside the module, `exists_box_residual_ge` follows from `exists_region_residual_ge`, and
  `exists_force_concentrates` from `exists_box_residual_ge` and `exists_boxAt_subset`.
  `exists_residual_concentrates` is the case `U = univ` of `exists_force_concentrates`.
  `lintegral_residual_eq_top` and `lintegral_force_eq_top` follow from the two statements on
  concentration. `selected_lintegral_residual_eq_top` is `lintegral_residual_eq_top` for the
  profile of the construction.
* Used later: `NavierStokes.ForceThreshold` adds the bound from above and the equivalences
  (`NavierStokes.ForceThreshold.exists_region_residual_bounds`,
  `NavierStokes.ForceThreshold.lintegral_residual_closedBall_eq_top`).
  `NavierStokes.Experiments.Circulation` extends the divergence of the moments to every
  pressure with `C¹` space slices; it uses `divergence_line` and `exists_error_le`, and
  `NavierStokes.Experiments.CircleMean` uses `exists_boxAt_subset`.
  `NavierStokes.SelfSimilar.ProfileZoom` uses `norm_le_abs_add`.
* The tag `answers` names the questions of `Questions.NavierStokes`.

## What stays open

* These are lower bounds. The bound from above near the singular point, the finiteness of the
  integrals for `p` below the threshold, and the equivalence are in
  `NavierStokes.ForceThreshold`.
* These are statements about the base flow alone, with its own pressure `p_B`, at viscosity one,
  without waves and corrections. They are not statements about the flow of Theorem 1.1 or about
  its force, all of whose derivatives vanish at the singular point
  (`NavierStokesR3.breakdown_refined`).
* For another pressure nothing is proved in this module.
  `NavierStokes.BaseForce.exists_residual_ge_of_pressure` has the pointwise statement on
  circles, and `NavierStokes.Experiments.Circulation` proves the divergence of the moments, on a
  full true cone, for every pressure whose space slices are `C¹` near the singular point.
* Nothing is proved in this module for a flow that keeps finitely many scales of waves.
* The integrals over space-time are iterated integrals, first over space and then over time. No
  measurability is needed for them, and none is proved.
* The constants `X₀`, `δ`, `η₀`, `q₀`, `c`, `c₁`, `c₂`, `V`, `T` come from existence statements
  and are not computed.

## Implementation notes

`stress_line`, `partialS_stress_line` and `divergence_line` are the lemmas `stress_plane`,
`partialS_stress_plane` and `divergence_plane` of `NavierStokes.BaseForce` at an arbitrary
height instead of `z = 0`; no term appears that the plane `z = 0` does not have. The weighted
divergences of the leading stress at a point `(X, η)` and their comparison with those of the
normalized stress, with one constant on the closed annulus, are
`NavierStokes.BaseForce.leadingDivergenceAt` and
`NavierStokes.BaseForce.exists_leadingDivergenceAt_sub_le`. The lemmas `weighted_scale`,
`norm_near` and `residual_norm_bounds` of `NavierStokes.BaseForce` are used as well. The error
bound is `NavierStokes.AnnularSlowBase.error_jetRate` at order zero
along the filter of the points of the region as their similarity scale tends to zero.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Sections 2 and 2.2: the residual of the background alone becomes unbounded as `t ↑ 1`;
  Section 3.3: the scale `q^(-3/2-h)` of the radial stress divergence; Proposition 5.5: the
  residual identity (5.41) and the comparison (5.43); Theorem 4.6: the leading profile and its
  stress cone.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NavierStokes.ForceClass

open ProblemStatement SlowBorelBase AnnularSlowBase CorrectionInitialization AxisymmetricFields
open BaseForce (divergencePair leadingDivergenceAt physTheta physAxial
  continuousAt_leadingDivergenceAt exists_leadingDivergenceAt_sub_le weighted_scale norm_near
  residual_norm_bounds)
open CriticalNorms (Concentrates box widths boxAt abs_sub_le_of_mem_boxAt concentrates_of_boxAt)

/-! ### The stress force off the axis -/

/-- Off the axis the two weighted radial divergences of the stresses are bounded by the stress
force: its horizontal part has the length of the angular divergence and its vertical component
is minus the axial one. -/
private theorem norm_divergence_le (theta axial : Chart → ℝ) {z : SpaceTime}
    (hs : 0 < radialEnergy z.2) :
    ‖(LeadingStress.radialDivergence 2 theta (profilePoint z.1 z.2),
        LeadingStress.radialDivergence 1 axial (profilePoint z.1 z.2))‖ ≤
      ‖BaseResidual.stressForce theta axial z‖ := by
  have hρ : 0 < Real.sqrt (2 * radialEnergy z.2) := Real.sqrt_pos.2 (mul_pos two_pos hs)
  have hρ2 : Real.sqrt (2 * radialEnergy z.2) ^ 2 = z.2 0 ^ 2 + z.2 1 ^ 2 := by
    rw [Real.sq_sqrt (mul_pos two_pos hs).le]
    unfold radialEnergy
    ring
  have he : BaseResidual.stressForce theta axial z =
      AxisymmetricResidual.pack
        (z.2 1 / Real.sqrt (2 * radialEnergy z.2) *
          LeadingStress.radialDivergence 2 theta (profilePoint z.1 z.2))
        (-z.2 0 / Real.sqrt (2 * radialEnergy z.2) *
          LeadingStress.radialDivergence 2 theta (profilePoint z.1 z.2))
        (-LeadingStress.radialDivergence 1 axial (profilePoint z.1 z.2)) := rfl
  generalize LeadingStress.radialDivergence 2 theta (profilePoint z.1 z.2) = a at he ⊢
  generalize LeadingStress.radialDivergence 1 axial (profilePoint z.1 z.2) = b at he ⊢
  generalize Real.sqrt (2 * radialEnergy z.2) = ρ at hρ hρ2 he
  have hsq : (z.2 1 / ρ * a) ^ 2 + (-z.2 0 / ρ * a) ^ 2 = a ^ 2 := by
    have h1 : (z.2 1 / ρ * a) ^ 2 + (-z.2 0 / ρ * a) ^ 2 =
        (z.2 0 ^ 2 + z.2 1 ^ 2) / ρ ^ 2 * a ^ 2 := by
      field_simp
      ring
    rw [h1, ← hρ2, div_self (pow_ne_zero 2 hρ.ne'), one_mul]
  have hnorm : ‖BaseResidual.stressForce theta axial z‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [he, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one,
      AxisymmetricResidual.pack_two, Real.norm_eq_abs, sq_abs]
    rw [hsq, neg_sq]
  rw [Prod.norm_mk, hnorm, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Real.abs_le_sqrt (by nlinarith [sq_nonneg b]))
    (Real.abs_le_sqrt (by nlinarith [sq_nonneg a]))

/-! ### Arithmetic -/

/-- If `|x - a σ| ≤ c σ` with `a, σ ≥ 0`, then `|x| ≤ (a + c) σ`. -/
private theorem abs_le_add_mul {x a c σ : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (h : |x - a * σ| ≤ c * σ) : |x| ≤ (a + c) * σ := by
  have h0 : 0 ≤ a * σ := mul_nonneg ha hσ
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [abs_le]
  constructor <;> linarith

/-- The radial variable on a box. If `|x₀ - a σ| ≤ c₁ σ` and `|x₁| ≤ c₁ σ`, with `a² = 2 X₀`,
`0 ≤ c₁ ≤ min a 1`, `c₁ (a + 1) ≤ δ / 2` and `σ ≥ 0`, then `(x₀² + x₁²) / 2` is within
`(δ / 2) σ²` of `X₀ σ²`. -/
theorem radial_window {a c₁ δ X₀ σ x₀ x₁ : ℝ} (ha2 : a ^ 2 = 2 * X₀) (hc₁ : 0 ≤ c₁)
    (hc₁a : c₁ ≤ a) (hc₁1 : c₁ ≤ 1) (hc₁δ : c₁ * (a + 1) ≤ δ / 2) (hσ : 0 ≤ σ)
    (hx₀ : |x₀ - a * σ| ≤ c₁ * σ) (hx₁ : |x₁| ≤ c₁ * σ) :
    (X₀ - δ / 2) * σ ^ 2 ≤ (x₀ ^ 2 + x₁ ^ 2) / 2 ∧
      (x₀ ^ 2 + x₁ ^ 2) / 2 ≤ (X₀ + δ / 2) * σ ^ 2 := by
  obtain ⟨h0lo, h0hi⟩ := abs_le.1 hx₀
  obtain ⟨h1lo, h1hi⟩ := abs_le.1 hx₁
  have hlo0 : 0 ≤ (a - c₁) * σ := mul_nonneg (sub_nonneg.2 hc₁a) hσ
  have hlo : (a - c₁) * σ ≤ x₀ := by linarith
  have hhi : x₀ ≤ (a + c₁) * σ := by linarith
  have h0sq_hi : x₀ ^ 2 ≤ ((a + c₁) * σ) ^ 2 := pow_le_pow_left₀ (hlo0.trans hlo) hhi 2
  have h0sq_lo : ((a - c₁) * σ) ^ 2 ≤ x₀ ^ 2 := pow_le_pow_left₀ hlo0 hlo 2
  have h1sq : x₁ ^ 2 ≤ (c₁ * σ) ^ 2 := sq_le_sq' h1lo h1hi
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have e1 : ((a - c₁) * σ) ^ 2 / 2 = (X₀ - a * c₁ + c₁ ^ 2 / 2) * σ ^ 2 := by
    linear_combination (σ ^ 2 / 2) * ha2
  have e2 : (((a + c₁) * σ) ^ 2 + (c₁ * σ) ^ 2) / 2 = (X₀ + a * c₁ + c₁ ^ 2) * σ ^ 2 := by
    linear_combination (σ ^ 2 / 2) * ha2
  have i1 : (X₀ - δ / 2) * σ ^ 2 ≤ (X₀ - a * c₁ + c₁ ^ 2 / 2) * σ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [sq_nonneg c₁]) hσ2
  have i2 : (X₀ + a * c₁ + c₁ ^ 2) * σ ^ 2 ≤ (X₀ + δ / 2) * σ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hc₁1 hc₁]) hσ2
  constructor
  · linarith [sq_nonneg x₁]
  · linarith

/-- From the time to the scale. If `τ = q (1 - η²)` with `q ≥ 0`, `|η| ≤ c₂ ≤ 1`,
`c₂ X₀ ≤ δ / 2` and `0 ≤ δ ≤ X₀`, a number `s` within `(δ / 2) τ` of `X₀ τ` is within `δ q` of
`X₀ q`. -/
theorem scale_window {δ X₀ c₂ q η τ s : ℝ} (hδ : 0 ≤ δ) (hδX : δ ≤ X₀) (hc₂ : 0 ≤ c₂)
    (hc₂1 : c₂ ≤ 1) (hc₂δ : c₂ * X₀ ≤ δ / 2) (hq : 0 ≤ q) (hη : |η| ≤ c₂)
    (hid : τ = q * (1 - η ^ 2)) (hlo : (X₀ - δ / 2) * τ ≤ s) (hhi : s ≤ (X₀ + δ / 2) * τ) :
    (X₀ - δ) * q ≤ s ∧ s ≤ (X₀ + δ) * q := by
  have hη2 : η ^ 2 ≤ c₂ := by
    have h1 : |η| ^ 2 ≤ c₂ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hη 2
    rw [sq_abs] at h1
    linarith [mul_le_mul_of_nonneg_left hc₂1 hc₂]
  have hτq : τ ≤ q := by
    rw [hid]
    linarith [mul_nonneg hq (sq_nonneg η)]
  have hτ : q * (1 - c₂) ≤ τ := by
    rw [hid]
    exact mul_le_mul_of_nonneg_left (by linarith) hq
  constructor
  · have h1 : (X₀ - δ / 2) * (q * (1 - c₂)) ≤ (X₀ - δ / 2) * τ :=
      mul_le_mul_of_nonneg_left hτ (by linarith)
    have h3 : 0 ≤ q * (δ / 2 - c₂ * X₀ + c₂ * δ / 2) :=
      mul_nonneg hq (by linarith [mul_nonneg hc₂ hδ])
    have e : (X₀ - δ / 2) * (q * (1 - c₂)) - (X₀ - δ) * q =
        q * (δ / 2 - c₂ * X₀ + c₂ * δ / 2) := by ring
    linarith
  · have h1 : (X₀ + δ / 2) * τ ≤ (X₀ + δ / 2) * q :=
      mul_le_mul_of_nonneg_left hτq (by linarith)
    have h2 : (X₀ + δ / 2) * q ≤ (X₀ + δ) * q := mul_le_mul_of_nonneg_right (by linarith) hq
    linarith

/-- From the scale to the time. If `0 < q ≤ 2 τ` and `0 ≤ r ≤ 2`, then
`τ ^ (-r) / 4 ≤ q ^ (-r)`. -/
theorem rpow_neg_scale_ge {q τ r : ℝ} (hq : 0 < q) (hτ : 0 < τ) (hq2 : q ≤ 2 * τ)
    (hr : 0 ≤ r) (hr2 : r ≤ 2) : τ ^ (-r) / 4 ≤ q ^ (-r) := by
  have h1 : (2 * τ) ^ (-r) ≤ q ^ (-r) := Real.rpow_le_rpow_of_nonpos hq hq2 (by linarith)
  have h2 : (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2' : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  rw [Real.mul_rpow (by norm_num) hτ.le] at h1
  have h3 : 0 ≤ τ ^ (-r) := Real.rpow_nonneg hτ.le _
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  rw [h2'] at h4
  linarith

/-! ### Boxes with a centre -/

/-- The Euclidean norm is at most the sum of the absolute values of the coordinates. -/
theorem norm_le_abs_add (x : ℝ^3) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs (x 0), sq_abs (x 1), sq_abs (x 2),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
    mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]

/-- **The boxes shrink to the singular point.** For `a ≥ 0`, `D > 0` and every neighbourhood
`U` of the point `(1, 0)` of space-time, the boxes with half-widths `c₁ √(1 - t)`,
`c₁ √(1 - t)`, `c₂ (1 - t) ^ D` around the points `(a √(1 - t), 0, 0)` lie in `U` for `t < 1`
close to `1`.

Why it matters: a statement on the boxes of `exists_box_residual_ge` becomes a statement inside
any neighbourhood of the singular point. `exists_force_concentrates` uses it for a force that is
known only near that point.
Proof idea: a point `(t, x)` of such a box has `|t - 1| = 1 - t` and
`‖x‖ ≤ (a + 2 c₁) √(1 - t) + c₂ (1 - t) ^ D`, and both tend to zero as `t ↑ 1`. -/
theorem exists_boxAt_subset {a : ℝ} (ha : 0 ≤ a) (c₁ c₂ : ℝ) {D : ℝ} (hD : 0 < D)
    {U : Set SpaceTime} (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3))) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      ∀ x ∈ boxAt (AxisymmetricResidual.pack (a * Real.sqrt (1 - t)) 0 0)
        (widths c₁ c₂ D (1 - t)), (t, x) ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  -- the bound `(a + 2 c₁) √τ + c₂ τ ^ D` for the norm of a point of the box tends to zero
  have hg : Tendsto (fun τ : ℝ ↦ (a + 2 * c₁) * Real.sqrt τ + c₂ * τ ^ D) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ ↦ Real.sqrt τ) (𝓝 0) (𝓝 0) := by
      have h := Real.continuous_sqrt.tendsto 0
      rwa [Real.sqrt_zero] at h
    have h2 : Tendsto (fun τ : ℝ ↦ τ ^ D) (𝓝 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 D (Or.inr hD.le)).tendsto
      rwa [Real.zero_rpow hD.ne'] at h
    have h := (h1.const_mul (a + 2 * c₁)).add (h2.const_mul c₂)
    rwa [mul_zero, mul_zero, add_zero] at h
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 (hg.eventually_lt_const hε)
  -- for `1 - t < min δ ε` the box lies in the ball of radius `ε` around `(1, 0)`
  refine ⟨1 - min δ ε, by linarith [lt_min hδ hε], fun t hT ht x hx ↦ hball ?_⟩
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hτδ : dist (1 - t) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ]
    linarith [min_le_left δ ε]
  have hgt : (a + 2 * c₁) * Real.sqrt (1 - t) + c₂ * (1 - t) ^ D < ε := hsmall hτδ
  -- the coordinates of a point of the box, and its norm
  have hx0 : |x 0 - a * Real.sqrt (1 - t)| ≤ c₁ * Real.sqrt (1 - t) := by
    have h := abs_sub_le_of_mem_boxAt hx 0
    rwa [AxisymmetricResidual.pack_zero] at h
  have hx1 : |x 1| ≤ c₁ * Real.sqrt (1 - t) := by
    have h := abs_sub_le_of_mem_boxAt hx 1
    rwa [AxisymmetricResidual.pack_one, sub_zero] at h
  have hx2 : |x 2| ≤ c₂ * (1 - t) ^ D := by
    have h := abs_sub_le_of_mem_boxAt hx 2
    rwa [AxisymmetricResidual.pack_two, sub_zero] at h
  have hx0' : |x 0| ≤ (a + c₁) * Real.sqrt (1 - t) :=
    abs_le_add_mul ha (Real.sqrt_nonneg _) hx0
  have hnorm : ‖x‖ < ε := by
    have h := norm_le_abs_add x
    linarith
  rw [Metric.mem_ball, Prod.dist_eq]
  refine max_lt ?_ ?_
  · change dist t 1 < ε
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos hτ]
    linarith [min_le_right δ ε]
  · change dist x 0 < ε
    rw [dist_zero_right]
    exact hnorm

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- The similarity scale at the time `t` and the height `z`; it does not depend on the radius. -/
abbrev lineQ (h t z : ℝ) : ℝ := SimilarityCoordinates.coordinateQ (2 * h) (1 - t, z)

/-- The axial similarity variable `η` at the time `t` and the height `z`; it does not depend
on the radius. -/
abbrev lineEta (h t z : ℝ) : ℝ := SimilarityCoordinates.coordinateEta (2 * h) (1 - t, z)

/-- The similarity scale is positive before time one. -/
theorem lineQ_pos {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {t : ℝ} (ht : t < 1) (z : ℝ) :
    0 < lineQ h t z :=
  physicalChart_positive hh hh1 (p := (t, (0, z))) ht

/-! ### The stress at a fixed time and height -/

/-- At the time `t < 1` and the height `z` the physical stress is `q ^ (-A - 1/2)` times the
normalized stress at `(q, s / q, η)`, with `q` and `η` the similarity scale and the axial
similarity variable of `(t, z)`. -/
private theorem stress_line (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (z s : ℝ) :
    (physTheta H v upper B (t, (s, z)), physAxial H v upper B (t, (s, z))) =
      lineQ F.data.h t z ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) •
        normalizedStress H v upper B
          (lineQ F.data.h t z, (s / lineQ F.data.h t z, lineEta F.data.h t z)) :=
  physical_stress_eq_normalized H v upper B (p := (t, (s, z))) ht

/-- At the time `t < 1` and the height `z` the derivative of the physical stress in `s = r² / 2`
is `q ^ (-A - 1/2) / q` times the derivative of the normalized stress in `X`. -/
private theorem partialS_stress_line (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (z s : ℝ) :
    (SimilarityProfile.partialS (physTheta H v upper B) (t, (s, z)),
        SimilarityProfile.partialS (physAxial H v upper B) (t, (s, z))) =
      (lineQ F.data.h t z ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) *
          (1 / lineQ F.data.h t z)) •
        fderiv ℝ (normalizedStress H v upper B)
          (lineQ F.data.h t z, (s / lineQ F.data.h t z, lineEta F.data.h t z)) (0, (1, 0)) := by
  have hq := lineQ_pos F.data.h_pos F.data.h_lt_half ht z
  generalize hqdef : lineQ F.data.h t z = q at hq
  generalize hedef : lineEta F.data.h t z = e
  have hp : ((t, (s, z)) : Chart).1 < 1 := ht
  -- the two physical stresses are differentiable before time one
  have hθ : DifferentiableAt ℝ (physTheta H v upper B) (t, (s, z)) :=
    (physicalProfile_smoothAt (scales_strictMono H v upper B) F.data.h_pos F.data.h_lt_half
      (bundleComponent_smooth (coefficients_smooth H v) W.axis.normalization 3)
      (-CoordinateAlgebra.A F.data.h - 1 / 2) hp).differentiableAt (by simp)
  have hα : DifferentiableAt ℝ (physAxial H v upper B) (t, (s, z)) :=
    (physicalProfile_smoothAt (scales_strictMono H v upper B) F.data.h_pos F.data.h_lt_half
      (bundleComponent_smooth (coefficients_smooth H v) W.axis.normalization 4)
      (-CoordinateAlgebra.A F.data.h - 1 / 2) hp).differentiableAt (by simp)
  -- the derivative in `s` along the line of constant time and height, computed directly
  have hline : HasDerivAt (fun x : ℝ ↦ ((t, (x, z)) : Chart)) (0, (1, 0)) s :=
    (hasDerivAt_const s t).prodMk ((hasDerivAt_id' s).prodMk (hasDerivAt_const s z))
  have h1 := (hθ.hasFDerivAt.comp_hasDerivAt s hline).prodMk
    (hα.hasFDerivAt.comp_hasDerivAt s hline)
  -- the same derivative through the normalized stress at `(q, s / q, η)`
  have hN : DifferentiableAt ℝ (normalizedStress H v upper B) (q, (s / q, e)) :=
    (normalizedStress_smoothAt H v upper B (y := (q, (s / q, e))) hq).differentiableAt (by simp)
  have hchart : HasDerivAt (fun x : ℝ ↦ ((q, (x / q, e)) : Chart)) (0, (1 / q, 0)) s :=
    (hasDerivAt_const s q).prodMk
      (((hasDerivAt_id' s).div_const q).prodMk (hasDerivAt_const s e))
  have h2 : HasDerivAt (fun x : ℝ ↦ (physTheta H v upper B (t, (x, z)),
      physAxial H v upper B (t, (x, z))))
      (q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) •
        fderiv ℝ (normalizedStress H v upper B) (q, (s / q, e)) (0, (1 / q, 0))) s := by
    have hfun : (fun x : ℝ ↦ (physTheta H v upper B (t, (x, z)),
        physAxial H v upper B (t, (x, z)))) =
        fun x : ℝ ↦ q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) •
          normalizedStress H v upper B (q, (x / q, e)) := by
      funext x
      rw [← hqdef, ← hedef]
      exact stress_line H v upper B ht z x
    rw [hfun]
    exact (hN.hasFDerivAt.comp_hasDerivAt s hchart).const_smul
      (q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2))
  -- the two derivatives agree; the direction `(0, 1 / q, 0)` gives the factor `1 / q`
  have hu : (SimilarityProfile.partialS (physTheta H v upper B) (t, (s, z)),
      SimilarityProfile.partialS (physAxial H v upper B) (t, (s, z))) =
      q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) •
        fderiv ℝ (normalizedStress H v upper B) (q, (s / q, e)) (0, (1 / q, 0)) :=
    HasDerivAt.unique h1 h2
  have hv : ((0, (1 / q, 0)) : Chart) = (1 / q) • ((0, (1, 0)) : Chart) := by simp
  rw [hv, map_smul, smul_smul] at hu
  exact hu

/-- At the profile point with time `t < 1`, height `z` and radial variable `s = q X` the two
weighted radial divergences of the physical stress are `q ^ (-(3/2 + h))` times those of the
normalized stress at `(q, X, η)`. -/
theorem divergence_line (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (z X : ℝ) :
    (LeadingStress.radialDivergence 2 (physTheta H v upper B)
          (t, (lineQ F.data.h t z * X, z)),
        LeadingStress.radialDivergence 1 (physAxial H v upper B)
          (t, (lineQ F.data.h t z * X, z))) =
      lineQ F.data.h t z ^ (-(3 / 2 + F.data.h)) •
        divergencePair X
          (normalizedStress H v upper B (lineQ F.data.h t z, (X, lineEta F.data.h t z)))
          (fderiv ℝ (normalizedStress H v upper B)
            (lineQ F.data.h t z, (X, lineEta F.data.h t z)) (0, (1, 0))) := by
  have hq := lineQ_pos F.data.h_pos F.data.h_lt_half ht z
  -- the stress and its derivative in `s` at `s = q X`, through the normalized stress
  have hval := stress_line H v upper B ht z (lineQ F.data.h t z * X)
  have hder := partialS_stress_line H v upper B ht z (lineQ F.data.h t z * X)
  rw [mul_div_cancel_left₀ X hq.ne'] at hval hder
  generalize lineQ F.data.h t z = q at hq hval hder ⊢
  generalize lineEta F.data.h t z = e at hval hder ⊢
  have hA : CoordinateAlgebra.A F.data.h = 1 / 2 + F.data.h := rfl
  -- the powers of `q`: `q ^ (-A - 1/2) · q⁻¹ · √q` and `q ^ (-A - 1/2) / √q` are
  -- `q ^ (-(3/2 + h))`
  have hE1 : q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) * (1 / q) * Real.sqrt q =
      q ^ (-(3 / 2 + F.data.h)) := by
    rw [Real.sqrt_eq_rpow, one_div q, ← Real.rpow_neg_one q, ← Real.rpow_add hq,
      ← Real.rpow_add hq, hA]
    congr 1
    ring
  have hE2 : q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) / Real.sqrt q =
      q ^ (-(3 / 2 + F.data.h)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hq, hA]
    congr 1
    ring
  have hsq : Real.sqrt (2 * (q * X)) = Real.sqrt q * Real.sqrt (2 * X) := by
    rw [← Real.sqrt_mul hq.le]
    congr 1
    ring
  have hθ : physTheta H v upper B (t, (q * X, z)) =
      q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) *
        (normalizedStress H v upper B (q, (X, e))).1 := congrArg Prod.fst hval
  have hα : physAxial H v upper B (t, (q * X, z)) =
      q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) *
        (normalizedStress H v upper B (q, (X, e))).2 := congrArg Prod.snd hval
  have hθ' : SimilarityProfile.partialS (physTheta H v upper B) (t, (q * X, z)) =
      q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) * (1 / q) *
        (fderiv ℝ (normalizedStress H v upper B) (q, (X, e)) (0, (1, 0))).1 :=
    congrArg Prod.fst hder
  have hα' : SimilarityProfile.partialS (physAxial H v upper B) (t, (q * X, z)) =
      q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) * (1 / q) *
        (fderiv ℝ (normalizedStress H v upper B) (q, (X, e)) (0, (1, 0))).2 :=
    congrArg Prod.snd hder
  -- the angular divergence (weight `2`) and the axial divergence (weight `1`)
  refine Prod.ext ?_ ?_
  · change Real.sqrt (2 * (q * X)) *
        SimilarityProfile.partialS (physTheta H v upper B) (t, (q * X, z)) +
        2 * physTheta H v upper B (t, (q * X, z)) / Real.sqrt (2 * (q * X)) =
      q ^ (-(3 / 2 + F.data.h)) *
        (Real.sqrt (2 * X) *
            (fderiv ℝ (normalizedStress H v upper B) (q, (X, e)) (0, (1, 0))).1 +
          2 * (normalizedStress H v upper B (q, (X, e))).1 / Real.sqrt (2 * X))
    rw [hθ', hθ, hsq]
    exact weighted_scale hE1 hE2
  · change Real.sqrt (2 * (q * X)) *
        SimilarityProfile.partialS (physAxial H v upper B) (t, (q * X, z)) +
        1 * physAxial H v upper B (t, (q * X, z)) / Real.sqrt (2 * (q * X)) =
      q ^ (-(3 / 2 + F.data.h)) *
        (Real.sqrt (2 * X) *
            (fderiv ℝ (normalizedStress H v upper B) (q, (X, e)) (0, (1, 0))).2 +
          1 * (normalizedStress H v upper B (q, (X, e))).2 / Real.sqrt (2 * X))
    rw [hα', hα, hsq]
    exact weighted_scale hE1 hE2

/-- **The stress force off the axis, from below.** At a point `(t, x)` with `t < 1` off the
axis the stress force of the base flow is at least `q ^ (-(3/2 + h))` times the norm of the
weighted radial divergences of the normalized stress `T̂ (q, ·)` at `(X, η)`, where `q`,
`X = r² / (2 q)` and `η` are the similarity scale and the radial and axial similarity variables
of the point. The norm of a pair is the larger of the two absolute values.

Why it matters: it reduces a lower bound for the stress force to a lower bound for the weighted
divergences of the normalized stress, with the power `q ^ (-(3/2 + h))` in front.
`NavierStokes.ForceThreshold.stressForce_le` is the matching bound from above.
Proof idea: off the axis the horizontal part of the stress force has the length of the angular
divergence, and its vertical component is minus the axial one. `divergence_line` writes both
divergences in the similarity variables. -/
theorem stressForce_ge (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) {x : ℝ^3}
    (hs : 0 < radialEnergy x) :
    PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) *
        ‖divergencePair (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x))
          (normalizedStress H v upper B (PhysicalWaveSum.physicalQ F.data.h (t, x),
            (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x),
              SimilarityProfile.eta F.data.h (profilePoint t x))))
          (fderiv ℝ (normalizedStress H v upper B) (PhysicalWaveSum.physicalQ F.data.h (t, x),
            (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x),
              SimilarityProfile.eta F.data.h (profilePoint t x))) (0, (1, 0)))‖ ≤
      ‖AnnularSlowBase.stressForce H v upper B (t, x)‖ := by
  have hq : 0 < lineQ F.data.h t (x 2) := lineQ_pos F.data.h_pos F.data.h_lt_half ht (x 2)
  have hle : ‖(LeadingStress.radialDivergence 2 (physTheta H v upper B) (profilePoint t x),
      LeadingStress.radialDivergence 1 (physAxial H v upper B) (profilePoint t x))‖ ≤
      ‖BaseResidual.stressForce (physTheta H v upper B) (physAxial H v upper B) (t, x)‖ :=
    norm_divergence_le (physTheta H v upper B) (physAxial H v upper B) (z := (t, x)) hs
  have hmul : lineQ F.data.h t (x 2) * (radialEnergy x / lineQ F.data.h t (x 2)) =
      radialEnergy x := by
    field_simp
  have hpt : profilePoint t x =
      (t, (lineQ F.data.h t (x 2) * (radialEnergy x / lineQ F.data.h t (x 2)), x 2)) := by
    rw [hmul]
    rfl
  rw [hpt, divergence_line H v upper B ht, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)] at hle
  exact hle

/-! ### The error of the residual identity on a region -/

/-- The points before time one of the product of `[0, 1]` and a closed ball, whose radial
similarity variable lies in `[0, X_max]`, as their similarity scale tends to zero, are a
physical approach to the singular point. -/
private def regionApproach (h R Xmax : ℝ) :
    BaseResidual.PhysicalApproach
      (comap (fun z : SpaceTime ↦ (cartesianChart h z).1) (𝓝 0) ⊓
        𝓟 {z : SpaceTime | z ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ^3) R ∧ z.1 < 1 ∧
          (cartesianChart h z).2.1 ∈ Icc 0 Xmax}) h 0 Xmax where
  carrier := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ^3) R
  compact := isCompact_Icc.prod (isCompact_closedBall 0 R)
  in_carrier := eventually_inf_principal.2 (Eventually.of_forall fun _ hz ↦ hz.1)
  past := eventually_inf_principal.2 (Eventually.of_forall fun _ hz ↦ hz.2.1)
  radial := eventually_inf_principal.2 (Eventually.of_forall fun _ hz ↦ hz.2.2)
  scale := tendsto_comap.mono_left inf_le_left

/-- **The error on a region.** For every radius `R` and every `X_max` at most the radius of the
profile box there are `C ≥ 0` and `q₁ > 0` such that the error `E_B` of the residual identity
(5.41) is at most `C` at every point `(t, x)` with `0 ≤ t < 1`, `‖x‖ ≤ R`, radial similarity
variable in `[0, X_max]` and similarity scale below `q₁`.

Why it matters: on such a region the residual differs from the stress force by a bounded term,
so the rate `q ^ (-(3/2 + h))` of the stress force is the rate of the residual.
`exists_region_residual_ge`, `NavierStokes.ForceThreshold.exists_residual_le_cone` and
`NavierStokes.Experiments.Circulation` use it.
Proof idea: `AnnularSlowBase.error_jetRate` at order zero, along the filter of the points of the
region as their similarity scale tends to zero. -/
theorem exists_error_le (upper : ℝ) (B : ℕ) (R : ℝ) {Xmax : ℝ}
    (hX : Xmax ≤ boxRadius W upper) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ q₁ : ℝ, 0 < q₁ ∧ ∀ (t : ℝ) (x : ℝ^3), t < 1 → 0 ≤ t → ‖x‖ ≤ R →
      radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) ∈ Icc 0 Xmax →
      PhysicalWaveSum.physicalQ F.data.h (t, x) < q₁ →
      ‖AnnularSlowBase.error H v upper B (t, x)‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := error_jetRate H v upper B (regionApproach F.data.h R Xmax) hX 0 0 le_rfl
  rw [eventually_inf_principal, eventually_comap] at hb
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hb
  refine ⟨C, hC, ε, hε, fun t x ht ht0 hx hXI hq ↦ ?_⟩
  have hqpos : 0 < PhysicalWaveSum.physicalQ F.data.h (t, x) :=
    PhysicalWaveSum.physicalQ_pos F.data.h_pos F.data.h_lt_half (w := (t, x)) ht
  have hdist : dist (PhysicalWaveSum.physicalQ F.data.h (t, x)) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hqpos]
    exact hq
  have h := hball hdist (t, x) rfl
    ⟨⟨⟨ht0, ht.le⟩, mem_closedBall_zero_iff.2 hx⟩, ht, hXI⟩
  simpa only [norm_iteratedFDeriv_zero, Real.rpow_zero, mul_one] using h

/-! ### The residual on a region -/

/-- **The residual of the base flow on a region.** On a full true cone there are a radius `X₀`
and `δ, η₀, q₀, c > 0`, with `[X₀ - δ, X₀ + δ]` inside the active annulus, such that at every
point `(t, x)` with `t < 1`, similarity scale `q ≤ q₀`, radial similarity variable
`X = r² / (2 q)` within `δ` of `X₀` and axial similarity variable `|η| ≤ η₀` the Navier–Stokes
residual of the base flow `(u_B, p_B)` is at least `c q ^ (-(3/2 + h))`. This is a statement
about the base flow alone, with its pressure `p_B` and at viscosity one. The constants are not
computed.

The statement is for a family: every cone certificate and every finite modulation with a full
true cone, every `upper` and every `B`. The profile of the construction is one member. The
region reaches every scale `q ≤ q₀`, and for `t < 1` close to `1` the bound holds on a box of
physical space of volume `8 c₁² c₂ (1 - t) ^ (3/2 - h)` (`exists_box_residual_ge`).

Why it matters: the base flow alone, that is the flow of the construction without its waves and
corrections, needs with its own pressure a force of size at least `c q ^ (-(3/2 + h))` on a set
of positive measure at every small scale, not only at single points. The divergence of the
moments (`lintegral_residual_eq_top`) follows, and with the bound from above the threshold
`(5/2 - h) / (3/2 + h)` of `NavierStokes.ForceThreshold`.
Proof idea: on a full true cone the weighted divergences of the leading stress are not zero at
a point `(X₀, 0)` (`BaseForce.exists_leadingDivergence_ne_zero`) and are continuous there, so
their norm is at least half of its value `c₀` on a box around the point. The divergences of the
normalized stress differ from them by at most `K q ^ h`
(`BaseForce.exists_leadingDivergenceAt_sub_le`), so their norm is at least `c₀ / 4` for small
`q`. `stressForce_ge` gives the stress force, and the error of the residual identity is bounded
on the region (`exists_error_le`), hence at most half of that bound for small `q`. -/
@[answers force truncation : family]
theorem exists_region_residual_ge (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) :
    ∃ X₀ ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ δ η₀ q₀ c : ℝ, 0 < δ ∧ NominalConeAssembly.activeLeft W < X₀ - δ ∧
        X₀ + δ < NominalConeAssembly.activeRight W ∧ 0 < η₀ ∧ 0 < q₀ ∧ 0 < c ∧ ∀ t : ℝ, t < 1 →
        ∀ x : ℝ^3, PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ q₀ →
        |radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) - X₀| ≤ δ →
        |SimilarityProfile.eta F.data.h (profilePoint t x)| ≤ η₀ →
        c * PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) ≤
          ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
            (AnnularSlowBase.pressure H v upper B) t x‖ := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  obtain ⟨X₀, hX₀, hL⟩ := BaseForce.exists_leadingDivergence_ne_zero H v hcone
  have hXa := NominalConeAssembly.activeLeft_pos W
  have hX₀pos : 0 < X₀ := hXa.trans hX₀.1
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℝ, c₀ = ‖leadingDivergenceAt H v (X₀, 0)‖ := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by
    rw [hc₀def]
    exact norm_pos_iff.2 hL
  -- the leading divergence is continuous at `(X₀, 0)`
  obtain ⟨ε, hε, hcont⟩ := Metric.continuousAt_iff.1
    (continuousAt_leadingDivergenceAt H v (w := (X₀, 0)) hX₀pos) (c₀ / 2) (half_pos hc₀)
  -- the box of the profile plane
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ε / 2)
      (min ((X₀ - NominalConeAssembly.activeLeft W) / 2)
        ((NominalConeAssembly.activeRight W - X₀) / 2)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min (half_pos hε) (lt_min (half_pos (sub_pos.2 hX₀.1)) (half_pos (sub_pos.2 hX₀.2)))
  have hδε : δ ≤ ε / 2 := hδdef.le.trans (min_le_left _ _)
  have hδa : δ ≤ (X₀ - NominalConeAssembly.activeLeft W) / 2 :=
    hδdef.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδb : δ ≤ (NominalConeAssembly.activeRight W - X₀) / 2 :=
    hδdef.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1 : NominalConeAssembly.activeLeft W < X₀ - δ := by linarith [hX₀.1]
  have h2 : X₀ + δ < NominalConeAssembly.activeRight W := by linarith [hX₀.2]
  have hX₁pos : 0 < X₀ - δ := hXa.trans h1
  have hη₀ : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
  -- the comparison and the error
  obtain ⟨K, hK, hcomp⟩ := exists_leadingDivergenceAt_sub_le H v upper B
  obtain ⟨CE, -, q₁, hq₁, herr⟩ := exists_error_le H v upper B
    (Real.sqrt (2 * (X₀ + δ) + 1)) (Xmax := X₀ + δ) (h2.le.trans (le_max_right _ _))
  -- the smallness of the scale
  have hr : -(3 / 2 + F.data.h) < 0 := by linarith
  have e1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), K * q ^ F.data.h ≤ c₀ / 4 := by
    have hz : Tendsto (fun q : ℝ ↦ q ^ F.data.h) (𝓝 0) (𝓝 (0 ^ F.data.h)) :=
      (Real.continuousAt_rpow_const 0 F.data.h (Or.inr hh.le)).tendsto
    rw [Real.zero_rpow hh.ne'] at hz
    have ht := (hz.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul K
    rw [mul_zero] at ht
    exact ht.eventually_le_const (div_pos hc₀ (by norm_num))
  have e2 : ∀ᶠ q in 𝓝[>] (0 : ℝ), CE ≤ c₀ / 8 * q ^ (-(3 / 2 + F.data.h)) :=
    ((tendsto_rpow_neg_nhdsGT_zero hr).const_mul_atTop
      (div_pos hc₀ (by norm_num))).eventually_ge_atTop CE
  have e3 : ∀ᶠ q in 𝓝[>] (0 : ℝ), q < q₁ ∧ q ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT hq₁, Ioc_mem_nhdsGT zero_lt_one] with q hq hq'
    exact ⟨hq.2, hq'.2⟩
  obtain ⟨q₀, hq₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (e1.and (e2.and e3))
  refine ⟨X₀, hX₀, δ, min (ε / 2) (1 / 2), q₀, c₀ / 8, hδ, h1, h2, hη₀, hq₀,
    div_pos hc₀ (by norm_num), fun t ht x hq hX hη ↦ ?_⟩
  have hqpos : 0 < PhysicalWaveSum.physicalQ F.data.h (t, x) :=
    PhysicalWaveSum.physicalQ_pos hh hh1 (w := (t, x)) ht
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hsub ⟨hqpos, hq⟩
  have hforce := stressForce_ge H v upper B ht (x := x)
  generalize hqdef : PhysicalWaveSum.physicalQ F.data.h (t, x) = q at *
  generalize hηdef : SimilarityProfile.eta F.data.h (profilePoint t x) = η at *
  obtain ⟨hXlo, hXhi⟩ := abs_le.1 hX
  have hXI : radialEnergy x / q ∈ Icc (X₀ - δ) (X₀ + δ) := ⟨by linarith, by linarith⟩
  have hXpos : 0 < radialEnergy x / q := hX₁pos.trans_le hXI.1
  have hηabs : |η| ≤ 1 / 2 := hη.trans (min_le_right _ _)
  have hηI : η ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hηabs.trans (by norm_num))
  have hs : 0 < radialEnergy x := by
    have h := mul_pos hXpos hqpos
    rwa [div_mul_cancel₀ _ hqpos.ne'] at h
  -- the leading divergence at `(X, η)`
  have hdist : dist ((radialEnergy x / q, η) : Inner) (X₀, 0) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (by linarith [half_lt_self hε])
      (by linarith [hη.trans (min_le_left _ _), half_lt_self hε])
  have hlead : c₀ / 2 ≤ ‖leadingDivergenceAt H v (radialEnergy x / q, η)‖ := by
    have h := hcont hdist
    rw [dist_eq_norm] at h
    have h' := (norm_near h.le).1
    rw [← hc₀def] at h'
    linarith
  -- the weighted divergences of the normalized stress
  have hdiv : c₀ / 4 ≤ ‖divergencePair (radialEnergy x / q)
      (normalizedStress H v upper B (q, (radialEnergy x / q, η)))
      (fderiv ℝ (normalizedStress H v upper B) (q, (radialEnergy x / q, η)) (0, (1, 0)))‖ := by
    have h' := (norm_near (hcomp q hqpos hq4 (radialEnergy x / q, η)
      ⟨h1.le.trans hXI.1, hXI.2.trans h2.le⟩ hηI)).1
    linarith
  -- the error is bounded: the point lies in a ball
  have ht0 : 0 ≤ t := by
    have h := LocalScaleGeometry.time_dist_le hh hh1 (w := (t, x)) ht
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 ht), hqdef] at h
    linarith
  have hx2 : x 2 ^ 2 ≤ 1 := by
    have hD : 0 ≤ (1 - 2 * F.data.h) / 2 := by linarith
    have hqD : 0 < q ^ ((1 - 2 * F.data.h) / 2) := Real.rpow_pos_of_pos hqpos _
    have hqD1 : q ^ ((1 - 2 * F.data.h) / 2) ≤ 1 := Real.rpow_le_one hqpos.le hq4 hD
    have he : η = x 2 / q ^ ((1 - 2 * F.data.h) / 2) := by
      rw [← hηdef, ← hqdef]
      rfl
    have hx : x 2 = η * q ^ ((1 - 2 * F.data.h) / 2) := by
      rw [he, div_mul_cancel₀ _ hqD.ne']
    have habs : |x 2| ≤ 1 := by
      rw [hx, abs_mul, abs_of_pos hqD]
      calc |η| * q ^ ((1 - 2 * F.data.h) / 2) ≤ 1 / 2 * 1 :=
            mul_le_mul hηabs hqD1 hqD.le (by norm_num)
        _ ≤ 1 := by norm_num
    have h := pow_le_pow_left₀ (abs_nonneg (x 2)) habs 2
    rwa [sq_abs, one_pow] at h
  have hnorm : ‖x‖ ≤ Real.sqrt (2 * (X₀ + δ) + 1) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    refine Real.sqrt_le_sqrt ?_
    have hrad : radialEnergy x ≤ X₀ + δ := by
      have h := (div_le_iff₀ hqpos).1 hXI.2
      linarith [mul_le_mul_of_nonneg_left hq4 (show 0 ≤ X₀ + δ by linarith)]
    have he : x 0 ^ 2 + x 1 ^ 2 = 2 * radialEnergy x := by
      unfold radialEnergy
      ring
    linarith
  have hE : ‖AnnularSlowBase.error H v upper B (t, x)‖ ≤ CE := by
    refine herr t x ht ht0 hnorm ?_ ?_
    · rw [hqdef]
      exact ⟨hXpos.le, hXI.2⟩
    · rw [hqdef]
      exact hq3
  have hres := (residual_norm_bounds H v upper B (t, x)).1
  have hpow : 0 < q ^ (-(3 / 2 + F.data.h)) := Real.rpow_pos_of_pos hqpos _
  have hmul := mul_le_mul_of_nonneg_left hdiv hpow.le
  have hf := hforce hs
  linarith

/-! ### The residual on boxes, and its Lebesgue class -/

/-- **The residual of the base flow on boxes.** On a full true cone there are a radius `X₀` of
the active annulus and `c₁, c₂, c > 0`, `T < 1` such that for `T < t < 1` the Navier–Stokes
residual of the base flow `(u_B, p_B)` is at least `c (1 - t) ^ (-(3/2 + h))` at every point of
the box with half-widths `c₁ √(1 - t)`, `c₁ √(1 - t)`, `c₂ (1 - t) ^ D` around the point
`(√(2 X₀ (1 - t)), 0, 0)`, with `D = 1/2 - h`.

Why it matters: it is the lower bound in the physical variables, on boxes of known volume whose
position and size are given by the time alone. The concentration and the divergence of the
moments follow from it.
Proof idea: the box lies in the region of `exists_region_residual_ge`. On it
`1 - t ≤ q ≤ 2 (1 - t)` and `|η| ≤ c₂` (`CriticalNorms.box_similarity`), and `r² / 2` is within
`δ q` of `X₀ q`. Then `q ^ (-(3/2 + h)) ≥ (1 - t) ^ (-(3/2 + h)) / 4`. -/
theorem exists_box_residual_ge (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) :
    ∃ X₀ ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ c₁ c₂ c T : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c ∧ T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
        ∀ x ∈ boxAt (AxisymmetricResidual.pack (Real.sqrt (2 * X₀) * Real.sqrt (1 - t)) 0 0)
          (widths c₁ c₂ (CoordinateAlgebra.D F.data.h) (1 - t)),
        c * (1 - t) ^ (-(3 / 2 + F.data.h)) ≤
          ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
            (AnnularSlowBase.pressure H v upper B) t x‖ := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  obtain ⟨X₀, hX₀, δ, η₀, q₀, c, hδ, hδa, -, hη₀, hq₀, hc, hreg⟩ :=
    exists_region_residual_ge H v hcone upper B
  have hδX : δ < X₀ := by linarith [NominalConeAssembly.activeLeft_pos W]
  have hX₀pos : 0 < X₀ := hδ.trans hδX
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = Real.sqrt (2 * X₀) := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [hadef]
    exact Real.sqrt_pos.2 (mul_pos two_pos hX₀pos)
  have ha2 : a ^ 2 = 2 * X₀ := by
    rw [hadef, Real.sq_sqrt (mul_pos two_pos hX₀pos).le]
  -- the half-widths
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = min (min a 1) (δ / (2 * (a + 1))) := ⟨_, rfl⟩
  have ha1 : 0 < 2 * (a + 1) := by linarith
  have hc₁ : 0 < c₁ := by
    rw [hc₁def]
    exact lt_min (lt_min ha one_pos) (div_pos hδ ha1)
  have hc₁a : c₁ ≤ a := hc₁def.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc₁1 : c₁ ≤ 1 := hc₁def.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc₁δ : c₁ * (a + 1) ≤ δ / 2 := by
    have h := hc₁def.le.trans (min_le_right _ _)
    rw [le_div_iff₀ ha1] at h
    linarith
  obtain ⟨c₂, hc₂def⟩ : ∃ c₂ : ℝ, c₂ = min (min η₀ (1 / 2)) (δ / (2 * X₀)) := ⟨_, rfl⟩
  have hX2 : 0 < 2 * X₀ := by linarith
  have hc₂ : 0 < c₂ := by
    rw [hc₂def]
    exact lt_min (lt_min hη₀ (by norm_num)) (div_pos hδ hX2)
  have hc₂η : c₂ ≤ η₀ := hc₂def.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc₂h : c₂ ≤ 1 / 2 := hc₂def.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc₂δ : c₂ * X₀ ≤ δ / 2 := by
    have h := hc₂def.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hX2] at h
    linarith
  refine ⟨X₀, hX₀, c₁, c₂, c / 4, 1 - q₀ / 2, hc₁, hc₂, div_pos hc (by norm_num),
    by linarith, fun t hT ht x hx ↦ ?_⟩
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hsτ : 0 ≤ Real.sqrt (1 - t) := Real.sqrt_nonneg _
  have hsτ2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt hτ.le
  -- the coordinates of the point
  have hx0 : |x 0 - a * Real.sqrt (1 - t)| ≤ c₁ * Real.sqrt (1 - t) := by
    have h := abs_sub_le_of_mem_boxAt hx 0
    rwa [AxisymmetricResidual.pack_zero, ← hadef] at h
  have hx1 : |x 1| ≤ c₁ * Real.sqrt (1 - t) := by
    have h := abs_sub_le_of_mem_boxAt hx 1
    rwa [AxisymmetricResidual.pack_one, sub_zero] at h
  have hx2 : |x 2| ≤ c₂ * (1 - t) ^ CoordinateAlgebra.D F.data.h := by
    have h := abs_sub_le_of_mem_boxAt hx 2
    rwa [AxisymmetricResidual.pack_two, sub_zero] at h
  -- the point lies in a box around the origin, so its scale and its variable `η` are controlled
  have hbox : x ∈ box (widths (Real.sqrt ((a + c₁) ^ 2)) c₂ (CoordinateAlgebra.D F.data.h)
      (1 - t)) := by
    rw [Real.sqrt_sq (add_pos ha hc₁).le]
    intro i
    fin_cases i
    · exact abs_le_add_mul ha.le hsτ hx0
    · exact hx1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) hsτ)
    · exact hx2
  obtain ⟨hqτ, hqle, -, hη⟩ := CriticalNorms.box_similarity hh hh1 (sq_nonneg (a + c₁))
    (hc₂h.trans_lt (by norm_num)) ht hbox
  have hq2 : PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ 2 * (1 - t) :=
    hqle.trans (CriticalNorms.div_one_sub_sq_le hτ.le (by nlinarith))
  have hqpos : 0 < PhysicalWaveSum.physicalQ F.data.h (t, x) := hτ.trans_le hqτ
  have hid : 1 - t = PhysicalWaveSum.physicalQ F.data.h (t, x) *
      (1 - SimilarityProfile.eta F.data.h (profilePoint t x) ^ 2) :=
    SimilarityCoordinates.tau_coordinate_identity (a := 2 * F.data.h) (by linarith)
      (by linarith) (p := (1 - t, x 2)) hτ
  -- the radial variable
  have hrad := radial_window ha2 hc₁.le hc₁a hc₁1 hc₁δ hsτ hx0 hx1
  rw [hsτ2] at hrad
  obtain ⟨hlower, hupper⟩ := scale_window hδ.le hδX.le hc₂.le (hc₂h.trans (by norm_num)) hc₂δ
    hqpos.le hη hid hrad.1 hrad.2
  have hX : |radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) - X₀| ≤ δ := by
    have h1 : X₀ - δ ≤ radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) :=
      (le_div_iff₀ hqpos).2 hlower
    have h2 : radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ X₀ + δ :=
      (div_le_iff₀ hqpos).2 hupper
    rw [abs_le]
    constructor <;> linarith
  have hres := hreg t ht x (by linarith) hX (hη.trans hc₂η)
  -- from the scale to the time
  have hpow := rpow_neg_scale_ge hqpos hτ hq2 (r := 3 / 2 + F.data.h) (by linarith)
    (by linarith)
  have h5 := mul_le_mul_of_nonneg_left hpow hc.le
  linarith

/-- **A force that sustains the base flow concentrates.** Let a force `f` equal the
Navier–Stokes residual of the base flow `(u_B, p_B)` at the points with `t < 1` of a
neighbourhood `U` of the singular point `(1, 0)`. On a full true cone the field that is `f` on
`U` and zero outside concentrates with speed exponent `3/2 + h` and volume exponent `3/2 - h`:
the boxes of `exists_box_residual_ge` lie in `U` for `t` close to `1`. A force with this
property is unbounded near the singular point (`BaseForce.force_unbounded`), so the smooth force
of Theorem 1.1 is not one.

Why it matters: only the values of the force near the singular point, before time one, enter.
So the divergence of the moments holds for every force that sustains the base flow there
(`lintegral_force_eq_top`).
Proof idea: `CriticalNorms.concentrates_of_boxAt` with the boxes of `exists_box_residual_ge`,
which lie in `U` for `t` close to `1` (`exists_boxAt_subset`). -/
theorem exists_force_concentrates (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) {f : VelocityField} {U : Set SpaceTime} (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3)))
    (hf : ∀ z ∈ U, z.1 < 1 → navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) z.1 z.2 = f z) :
    ∃ c V T : ℝ, Concentrates (U.indicator f) volume (3 / 2 + F.data.h) (3 / 2 - F.data.h)
      c V T := by
  obtain ⟨X₀, -, c₁, c₂, c, T, hc₁, hc₂, hc, hT, hbox⟩ := exists_box_residual_ge H v hcone upper B
  have hD : 0 < CoordinateAlgebra.D F.data.h := by
    unfold CoordinateAlgebra.D
    linarith [F.data.h_lt_half]
  obtain ⟨T', hT', hsub⟩ := exists_boxAt_subset (Real.sqrt_nonneg (2 * X₀)) c₁ c₂ hD hU
  have hβ : 1 + CoordinateAlgebra.D F.data.h = 3 / 2 - F.data.h := by
    unfold CoordinateAlgebra.D
    ring
  have hC := concentrates_of_boxAt (u := U.indicator f) (α := 3 / 2 + F.data.h)
    (fun t ↦ AxisymmetricResidual.pack (Real.sqrt (2 * X₀) * Real.sqrt (1 - t)) 0 0)
    hc hc₁ hc₂ (max_lt hT hT') fun t hTt ht x hx ↦ by
      have hmem : (t, x) ∈ U := hsub t ((le_max_right T T').trans_lt hTt) ht x hx
      rw [Set.indicator_of_mem hmem]
      exact (hbox t ((le_max_left T T').trans_lt hTt) ht x hx).trans_eq
        (congrArg norm (hf (t, x) hmem ht))
  rw [hβ] at hC
  exact ⟨c, _, _, hC⟩

/-- **The residual of the base flow concentrates.** On a full true cone the Navier–Stokes
residual of the base flow `(u_B, p_B)`, at viscosity one, concentrates with speed exponent
`3/2 + h` and volume exponent `3/2 - h`: for `t` close to `1` its norm is at least
`c (1 - t) ^ (-(3/2 + h))` on a measurable set of volume at least `V (1 - t) ^ (3/2 - h)`.

Why it matters: with the general statements on fields that concentrate
(`NavierStokes.CriticalNorms.Concentrates`) it gives lower bounds for the moments and the norms
of the residual.
Proof idea: `exists_force_concentrates` with the residual itself as the force and the whole
space-time as `U`. -/
theorem exists_residual_concentrates (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) :
    ∃ c V T : ℝ, Concentrates (fun z : SpaceTime ↦ navierStokesResidual
        (AnnularSlowBase.velocity H v upper B) (AnnularSlowBase.pressure H v upper B) z.1 z.2)
      volume (3 / 2 + F.data.h) (3 / 2 - F.data.h) c V T := by
  obtain ⟨c, V, T, hC⟩ := exists_force_concentrates H v hcone upper B
    (f := fun z : SpaceTime ↦ navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) z.1 z.2) (U := univ) univ_mem fun _ _ _ ↦ rfl
  rw [Set.indicator_univ] at hC
  exact ⟨c, V, T, hC⟩

/-- **The Lebesgue class of the residual of the base flow.** On a full true cone, for every
`p ≥ (5/2 - h) / (3/2 + h)` and every `T₀ < 1` the iterated lower integral, over `ℝ³` and then
over `(T₀, 1)`, of the `p`-th power of the Navier–Stokes residual of the base flow `(u_B, p_B)`,
at viscosity one, is infinite. This is a lower bound: nothing is proved here for smaller `p`.

Why it matters: the `p`-th moment of the residual of the base flow alone is infinite from the
exponent `(5/2 - h) / (3/2 + h)` on. For `h > 0` this exponent is below `5/3`, the exponent of
the Lebesgue norm of a force over space-time that is invariant under the scaling of the
equations.
Proof idea: `CriticalNorms.Concentrates.lintegral_lintegral_eq_top` for the concentration of
`exists_residual_concentrates`. Its condition `p (3/2 + h) - (3/2 - h) ≥ 1` is
`p ≥ (5/2 - h) / (3/2 + h)`. -/
theorem lintegral_residual_eq_top (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) {p : ℝ} (hp : (5 / 2 - F.data.h) / (3 / 2 + F.data.h) ≤ p) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x : ℝ^3, ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) t x‖ₑ ^ p = ∞ := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  obtain ⟨c, V, T, hC⟩ := exists_residual_concentrates H v hcone upper B
  have hden : 0 < 3 / 2 + F.data.h := by linarith
  have hp0 : 0 ≤ p := le_trans (div_nonneg (by linarith) hden.le) hp
  have hcrit : 1 ≤ p * (3 / 2 + F.data.h) - (3 / 2 - F.data.h) := by
    have h := (div_le_iff₀ hden).1 hp
    linarith
  exact hC.lintegral_lintegral_eq_top hp0 hcrit hT₀

/-! ### A force that sustains the base flow near the singular point -/

/-- **The Lebesgue class of a force that sustains the base flow.** Let a force `f` equal the
Navier–Stokes residual of the base flow `(u_B, p_B)`, at viscosity one, at the points with
`t < 1` of a neighbourhood `U` of the singular point `(1, 0)`. On a full true cone, for every
`p ≥ (5/2 - h) / (3/2 + h)` and every `T₀ < 1` the integral of `‖f‖^p` over the points of `U`
with `T₀ < t < 1`, taken first over the slice of `U` at the time `t` and then over `t`, is
infinite. No measurability of `f` or of `U` is assumed. The pressure is that of the base flow.
This is a lower bound: nothing is proved for smaller `p`. A force with this property is
unbounded near the singular point, so the statement says nothing about the force of
Theorem 1.1.

Why it matters: only the values of the force near the singular point enter.
`NavierStokes.ForceThreshold.lintegral_residual_closedBall_eq_top` is the case of the residual
on a cylinder around the singular point.
Proof idea: `CriticalNorms.Concentrates.lintegral_lintegral_slice_eq_top` for the concentration
of `exists_force_concentrates`. -/
theorem lintegral_force_eq_top (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) {f : VelocityField} {U : Set SpaceTime} (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3)))
    (hf : ∀ z ∈ U, z.1 < 1 → navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) z.1 z.2 = f z) {p : ℝ}
    (hp : (5 / 2 - F.data.h) / (3 / 2 + F.data.h) ≤ p) {T₀ : ℝ} (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x in {x : ℝ^3 | (t, x) ∈ U}, ‖f (t, x)‖ₑ ^ p = ∞ := by
  have hh := F.data.h_pos
  have hh1 := F.data.h_lt_half
  obtain ⟨c, V, T, hC⟩ := exists_force_concentrates H v hcone upper B hU hf
  have hden : 0 < 3 / 2 + F.data.h := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (div_pos (by linarith) hden) hp
  have hcrit : 1 ≤ p * (3 / 2 + F.data.h) - (3 / 2 - F.data.h) := by
    have h := (div_le_iff₀ hden).1 hp
    linarith
  exact hC.lintegral_lintegral_slice_eq_top hp0 hcrit hT₀

end Base

/-! ### The profile of the construction -/

/-- **The Lebesgue class of the residual of the base flow of the construction.**
`lintegral_residual_eq_top` for the profile `SelectedPrimary` of the construction of
Theorem 1.1, with `upper = SelectedPrimary.upper` and every `B`: for every
`p ≥ (5/2 - h) / (3/2 + h)` and every `T₀ < 1` the iterated lower integral, over `ℝ³` and then
over `(T₀, 1)`, of the `p`-th power of the Navier–Stokes residual of the base flow alone, with
its pressure and at viscosity one, is infinite. This is a lower bound, and it is not a
statement about the flow of Theorem 1.1 or about its force.

Why it matters: the profile of the construction has a full true cone, so the statement holds
for its base flow with no premise.
Proof idea: `lintegral_residual_eq_top` with `SelectedPrimary.profile.fullTrueCone`. -/
theorem selected_lintegral_residual_eq_top (B : ℕ) {p : ℝ}
    (hp : (5 / 2 - SelectedPrimary.h) / (3 / 2 + SelectedPrimary.h) ≤ p) {T₀ : ℝ}
    (hT₀ : T₀ < 1) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x : ℝ^3, ‖navierStokesResidual
      (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B)
      (AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B) t x‖ₑ ^ p = ∞ :=
  lintegral_residual_eq_top SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B hp hT₀

end NavierStokes.ForceClass
