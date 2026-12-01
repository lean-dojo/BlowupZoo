/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.StressComparison

/-!
# The stress force of the base flow alone on shrinking circles

## Motivation

Questions `force` (Hou's second question; thought experiment `no-force`) and `truncation` (Hou's
fourth question; thought experiment `truncate`): does the vortex alone, the base flow of the
construction without its waves, need a force near the singular point, and how large is that
force? By the residual identity (5.41) the momentum residual of the base flow `(u_B, p_B)` of
Proposition 5.5 is the force of the physical stress `T_phys`, called the stress force here, plus
an error. The paper names `q ^ (-3/2 - h)` as the scale of the averaged radial stress divergence
(Section 3.3). This file answers the part of the question that is about the stress force: how
large is it near the singular point? It proves in Lean, at viscosity one, a lower and an upper
bound of the size `q ^ (-(3/2 + h))` for the stress force on circles about the axis that shrink
to the singular point. `NavierStokes.Robustness.BaseForce` adds the error and the pressure and
proves the statements about the residual.

## The idea

The stress force is studied on the circles `t = 1 - q`, `r = √(2 q X)`, `z = 0` about the axis.
Their points are `planePoint X θ q`, with `θ` the angle. The result has two halves, each for
every base flow of the family (a cone certificate and a finite modulation, see below). First,
if `X` is a radius of the active annulus where the weighted radial divergences of the leading
stress `T₀` at `(X, 0)` are not both zero, then for all small `q > 0` and every angle the stress
force at `planePoint X θ q` is at least a positive multiple of `q ^ (-(3/2 + h))`. On a full
true cone such a radius exists. Second, for every radius `X` of the active annulus the stress
force at `planePoint X θ q` is at most a multiple of `q ^ (-(3/2 + h))` for `0 < q ≤ 1` and
every angle. On these circles `q = 1 - t`, so the rate is `(1 - t) ^ (-(3/2 + h))`. The circles
shrink to the singular point `(1, 0)` as `q → 0` (`NavierStokes.BaseForce.tendsto_planePoint`,
in `NavierStokes.Robustness.BaseForce`).

How it works. On the plane `z = 0` the similarity scale is `q = 1 - t`, and the radial
similarity variable is `X = r² / (2 q)`. At the point with scale `q`, radial variable `X > 0` and
angle `θ` the stress force is `-a e_θ - b e_z`, where `e_θ = (-sin θ, cos θ, 0)` and `a`, `b` are
`q ^ (-(3/2 + h))` times the weighted radial divergences `√(2X) ∂_X T + k T / √(2X)` (`k = 2`
and `k = 1`) of the angular and the axial component of the normalized stress `T̂ (q, ·)`. By the
comparison (5.43) these differ by `O(q ^ h)` from the weighted divergences of the leading stress
`T₀`. The leading stress vanishes at the entrance radius `X_a`, and on a full true cone its
angular component is positive just inside the active annulus: this is the positive angular
coefficient of the inner edge factor
(`NavierStokes.LeadingStressWeights.inner_direction_positive`). The identity
`d/dX (X T_θ) = (√(2X) / 2) (√(2X) ∂_X T_θ + 2 T_θ / √(2X))` and the mean value theorem then give
a radius where the angular weighted divergence of `T₀` is not zero.

The vector `-a e_θ - b e_z` has norm at least the larger of `|a|` and `|b|`, and at most
`|a| + |b|`. So the stress force is at least `q ^ (-(3/2 + h))` times the norm of the pair of
weighted divergences of `T̂ (q, ·)`, and at most twice that. The comparison turns bounds for the
weighted divergences of `T₀` into bounds for those of `T̂ (q, ·)`.

## Main results

* **definition** `NavierStokes.BaseForce.planePoint`: the space-time point
  `(1 - q, (√(2 q X) cos θ, √(2 q X) sin θ, 0))`.
* **definition** `NavierStokes.BaseForce.divergencePair`,
  `NavierStokes.BaseForce.leadingDivergence`, `NavierStokes.BaseForce.leadingDivergenceAt`: the
  two weighted radial divergences of a stress pair, those of the leading stress `T₀` at `(X, 0)`,
  and those of the leading stress at a point `(X, η)` of the profile plane.
* **definition** `NavierStokes.BaseForce.angularComponent`: the component along `e_θ`.
* **general lemma** `NavierStokes.BaseForce.cartesianChart_planePoint`: for `0 < h < 1/2`,
  `0 ≤ X`, `0 < q` and every angle `θ` the similarity chart of `planePoint X θ q` is `(q, X, 0)`.
* **general lemma** `NavierStokes.BaseForce.abs_angularComponent_le`: the component of a vector
  of space along `e_θ` is at most the norm of the vector in absolute value.

The statements with the scope word `family` are for a cone certificate `H` and a finite
modulation `v`, and for every `upper` and every `B` where these occur, as in
`NavierStokes.AnnularSlowBase`. The theorems with the hypothesis `hcone` need a full true cone
(Theorem 4.6); `X_a < X < X_b` is the active annulus. The norm of a pair of real numbers is the
larger of the two absolute values. All are at viscosity one.

* **family** `NavierStokes.BaseForce.exists_angularStress_pos`,
  `NavierStokes.BaseForce.exists_angularDivergence_ne_zero`,
  `NavierStokes.BaseForce.exists_leadingDivergence_ne_zero`: on a full true cone the angular
  component of the leading stress is positive at some radius of the active annulus, and there is
  a radius `X` in the active annulus where the first component of `leadingDivergence H v X` is
  not zero.
* **family** `NavierStokes.BaseForce.stressForce_planePoint_ge`,
  `NavierStokes.BaseForce.stressForce_planePoint_le`,
  `NavierStokes.BaseForce.angularComponent_stressForce_planePoint`: at `planePoint X θ q` the
  stress force is at least `q ^ (-(3/2 + h))` times the norm of the weighted divergences of
  `T̂ (q, ·)` at `(X, 0)`, and at most twice that; its angular component is minus
  `q ^ (-(3/2 + h))` times the angular one.
* **family** `NavierStokes.BaseForce.exists_leadingDivergenceAt_sub_le`: there is `K` such that
  for `0 < q ≤ 1`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the weighted divergences of `T̂ (q, ·)` at
  `(X, η)` differ from `leadingDivergenceAt H v (X, η)` by at most `K q ^ h`.
  `NavierStokes.BaseForce.exists_divergencePair_sub_le`: the case of a point `(X, 0)` of the open
  annulus, with `leadingDivergence H v X`.
* **family** `NavierStokes.BaseForce.continuousAt_leadingDivergenceAt`: `leadingDivergenceAt H v`
  is continuous at every point `(X, η)` of the profile plane with `X > 0`.
* **general lemma** `NavierStokes.BaseForce.norm_divergencePair_le_of_mem`: the weighted divergences
  of a value and a derivative of norm at most `K` have norm at most `(√(2 X_b) + 2 / √(2 X_a)) K`
  for `0 < X_a ≤ X ≤ X_b`.
* **family** `NavierStokes.BaseForce.eventually_stressForce_ge`,
  `NavierStokes.BaseForce.exists_stressForce_le`: for `X` in the active annulus and every angle
  the stress force at `planePoint X θ q` is at most `C q ^ (-(3/2 + h))`, and at least
  `‖leadingDivergence H v X‖ / 2` times `q ^ (-(3/2 + h))` for small `q` if the leading
  divergence is not zero.

## Relations

* Used from the default library: the positive angular coefficient
  `NavierStokes.LeadingStressWeights.inner_direction_positive` of the inner edge factor, the
  leading stress of Theorem 4.6 as the coefficient stress of order zero
  (`NavierStokes.AnnularSlowBase.leading_stress_eq`), and the physical stress as a power of the
  similarity scale times the normalized stress
  (`NavierStokes.AnnularSlowBase.physical_stress_eq_normalized`). The comparison (5.43) is
  `NavierStokes.StressComparison.exists_stress_sub_le`.
* Inside the module: `exists_angularStress_pos` gives `exists_angularDivergence_ne_zero` and
  `exists_leadingDivergence_ne_zero`. `exists_leadingDivergenceAt_sub_le` gives
  `exists_divergencePair_sub_le`; with `stressForce_planePoint_ge` and
  `stressForce_planePoint_le` this gives `eventually_stressForce_ge` and `exists_stressForce_le`.
* Used later by `NavierStokes.Robustness.BaseForce`, the second part of the split: it uses
  `eventually_stressForce_ge`, `exists_stressForce_le` and `exists_leadingDivergence_ne_zero` of
  this module for the two-sided rate of the residual
  (`NavierStokes.BaseForce.exists_planePoint_residual_bounds`); it uses
  `exists_angularDivergence_ne_zero`, `exists_divergencePair_sub_le` and
  `angularComponent_stressForce_planePoint` for the lower bound for every pressure
  (`NavierStokes.BaseForce.exists_residual_ge_of_pressure`); and it uses
  `cartesianChart_planePoint` for the error on the circles
  (`NavierStokes.BaseForce.eventually_error_le`).
* Used later by other modules: `NavierStokes.ForceClass.exists_region_residual_ge` uses
  `exists_leadingDivergence_ne_zero`, `continuousAt_leadingDivergenceAt` and
  `exists_leadingDivergenceAt_sub_le` (the lower bound on a region of space-time).
  `NavierStokes.Experiments.Circulation.exists_region_angular_ge` uses
  `exists_angularDivergence_ne_zero` with the same two statements.
  `NavierStokes.ForceThreshold.exists_stressForce_le` uses `norm_divergencePair_le_of_mem`, and
  `NavierStokes.LeiRen.TruncatedBase.exists_stressForce_ge` uses
  `exists_leadingDivergence_ne_zero`.

## What stays open

* These are statements about the stress force of the base flow alone. Nothing here is about the
  Navier–Stokes residual: the error of (5.41) and the pressure are in
  `NavierStokes.Robustness.BaseForce`. Nothing here is about the flow of Theorem 1.1.
* The bounds for the stress force are at points of the plane `z = 0`; for them nothing is proved
  here at other points (the comparison of the weighted divergences,
  `exists_leadingDivergenceAt_sub_le`, holds for all `|η| ≤ 1`).
* The lower bound needs a radius where the weighted divergences of `T₀` are not both zero. On a
  full true cone one such radius exists, and the file does not say which radii have this
  property. Without the cone condition the file gives no such radius.
* The constants `C` and `K`, the radius `X` and the number `‖leadingDivergence H v X‖` are not
  computed. They come from existence statements.

## Implementation notes

`leadingDivergence` is defined with the coefficient stress `BaseResidual.stressPair
(coefficients H v) 0`, which is smooth on the whole plane and equals the leading stress of
Theorem 4.6 for `X ≥ 0`, `|η| ≤ 1` (`NavierStokes.AnnularSlowBase.leading_stress_eq`). The
derivative of the physical stress in `s = r² / 2` is computed on the line `s ↦ (1 - q, s, 0)`,
on which the chart is `(q, s / q, 0)` (`NavierStokes.NaturalCore.physicalQ_at_zero_z`,
`physicalEta_at_zero_z`). The comparison with the leading stress is
`NavierStokes.StressComparison.exists_stress_sub_le`, which rests on
`NavierStokes.AnnularSlowBase.weighted_jets` for the jets of order zero and one. No private lemma
of the default library is used. The declarations are in the namespace `NavierStokes.BaseForce`,
which this file shares with `NavierStokes.Robustness.BaseForce`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 3.3: the scale `q^(-3/2-h)` of the radial stress divergence; Proposition 5.5: the
  residual identity (5.41) and the comparison (5.43); Theorem 4.6: the leading profile and its
  stress cone.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.BaseForce

open ProblemStatement SlowBorelBase AnnularSlowBase

/-! ### Real identities -/

/-- `|σ a + k b / σ| ≤ σ A + (2 / σ) B` for `0 ≤ σ`, `0 ≤ k ≤ 2`, `|a| ≤ A` and `|b| ≤ B`. -/
private theorem abs_weighted_le {σ k a b A B : ℝ} (hσ : 0 ≤ σ) (hk : 0 ≤ k) (hk2 : k ≤ 2)
    (ha : |a| ≤ A) (hb : |b| ≤ B) : |σ * a + k * b / σ| ≤ σ * A + 2 / σ * B := by
  have h1 : |σ * a| ≤ σ * A := by
    rw [abs_mul, abs_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_left ha hσ
  have h2 : |k * b / σ| ≤ 2 / σ * B := by
    rw [abs_div, abs_mul, abs_of_nonneg hk, abs_of_nonneg hσ]
    calc k * |b| / σ ≤ 2 * B / σ :=
          div_le_div_of_nonneg_right (mul_le_mul hk2 hb (abs_nonneg b) zero_le_two) hσ
      _ = 2 / σ * B := by ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The weighted divergence at radius `ρ σ` of a stress `c n` with derivative `c q' d`, when
`c q' ρ` and `c / ρ` are the same power `E`. -/
theorem weighted_scale {ρ σ c q' E d n k : ℝ} (h1 : c * q' * ρ = E) (h2 : c / ρ = E) :
    ρ * σ * (c * q' * d) + k * (c * n) / (ρ * σ) = E * (σ * d + k * n / σ) := by
  have h : ρ * σ * (c * q' * d) + k * (c * n) / (ρ * σ) =
      c * q' * ρ * (σ * d) + c / ρ * (k * n / σ) := by ring
  rw [h, h1, h2]
  ring

/-- The derivative of `X g` is `√(2X) / 2` times the weighted divergence with `k = 2`. -/
private theorem angular_identity {σ c g d : ℝ} (hσ : σ ≠ 0) (hσ2 : σ * σ = 2 * c) :
    1 * g + c * d = σ / 2 * (σ * d + 2 * g / σ) := by
  have h : σ / 2 * (σ * d + 2 * g / σ) = σ * σ / 2 * d + g * (σ / σ) := by ring
  rw [h, hσ2, div_self hσ]
  ring

/-! ### The weighted radial divergences of a stress pair -/

/-- The weighted radial divergences `(√(2X) d_θ + 2 t_θ / √(2X), √(2X) d_z + t_z / √(2X))` of a
stress pair with value `t` and radial derivative `d` at the radius `X`. These are the operators
`∂_R + 2 / R` and `∂_R + 1 / R` written in the variable `X = R² / 2`. -/
def divergencePair (X : ℝ) (t d : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (2 * X) * d.1 + 2 * t.1 / Real.sqrt (2 * X),
    Real.sqrt (2 * X) * d.2 + 1 * t.2 / Real.sqrt (2 * X))

/-- The weighted divergences are linear in the value and the derivative. -/
private theorem divergencePair_sub (X : ℝ) (t t' d d' : ℝ × ℝ) :
    divergencePair X t d - divergencePair X t' d' = divergencePair X (t - t') (d - d') := by
  refine Prod.ext ?_ ?_ <;> simp only [divergencePair, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- The weighted divergences are bounded by the value and the derivative. -/
private theorem norm_divergencePair_le (X : ℝ) (t d : ℝ × ℝ) :
    ‖divergencePair X t d‖ ≤ Real.sqrt (2 * X) * ‖d‖ + 2 / Real.sqrt (2 * X) * ‖t‖ := by
  rw [divergencePair, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le
    (abs_weighted_le (Real.sqrt_nonneg _) zero_le_two le_rfl (norm_fst_le d) (norm_fst_le t))
    (abs_weighted_le (Real.sqrt_nonneg _) zero_le_one one_le_two (norm_snd_le d) (norm_snd_le t))

/-! ### Points of the plane `z = 0` -/

/-- The space-time point of the plane `z = 0` at time `1 - q`, at distance `√(2 q X)` from the
axis and with angle `θ`. For `0 < q` and `0 ≤ X` its similarity scale is `q` and its radial
similarity variable is `X` (`cartesianChart_planePoint`). The angle `θ` is needed for the
statements about every pressure. -/
def planePoint (X θ : ℝ) : ℝ → SpaceTime := fun q ↦
  (1 - q, AxisymmetricResidual.pack (Real.sqrt (2 * (q * X)) * Real.cos θ)
    (Real.sqrt (2 * (q * X)) * Real.sin θ) 0)

/-- The radial variable `s = r² / 2` of a plane point is `q X`. -/
private theorem radialEnergy_planePoint {X q : ℝ} (hX : 0 ≤ X) (hq : 0 ≤ q) (θ : ℝ) :
    AxisymmetricFields.radialEnergy (planePoint X θ q).2 = q * X := by
  have hs : Real.sqrt (2 * (q * X)) ^ 2 = 2 * (q * X) :=
    Real.sq_sqrt (mul_nonneg zero_le_two (mul_nonneg hq hX))
  simp only [planePoint, AxisymmetricFields.radialEnergy, AxisymmetricResidual.pack_zero,
    AxisymmetricResidual.pack_one, mul_pow, hs]
  linear_combination (q * X) * Real.cos_sq_add_sin_sq θ

/-- The profile point of a plane point is `(1 - q, q X, 0)`. -/
private theorem profilePoint_planePoint {X q : ℝ} (hX : 0 ≤ X) (hq : 0 ≤ q) (θ : ℝ) :
    AxisymmetricFields.profilePoint (planePoint X θ q).1 (planePoint X θ q).2 =
      (1 - q, (q * X, 0)) := by
  have h2 : (planePoint X θ q).2 2 = 0 := by
    simp only [planePoint, AxisymmetricResidual.pack_two]
  rw [AxisymmetricFields.profilePoint, radialEnergy_planePoint hX hq, h2]
  rfl

/-- On the plane `z = 0` at time `1 - q` the similarity chart is `(q, s / q, 0)`: the scale is
`NaturalCore.physicalQ_at_zero_z` and the angle is `NaturalCore.physicalEta_at_zero_z`. -/
theorem physicalChart_plane {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {q : ℝ} (hq : 0 < q)
    (s : ℝ) : physicalChart h (1 - q, (s, 0)) = (q, (s / q, 0)) := by
  change (NaturalCore.physicalQ h (1 - q, (s, 0)),
    (s / NaturalCore.physicalQ h (1 - q, (s, 0)), NaturalCore.physicalEta h (1 - q, (s, 0)))) = _
  rw [NaturalCore.physicalQ_at_zero_z hh hh1 (sub_lt_self 1 hq),
    NaturalCore.physicalEta_at_zero_z, sub_sub_cancel]

/-- **The chart of a plane point.** For `0 < h < 1/2`, `0 ≤ X`, `0 < q` and every angle `θ` the
similarity chart of `planePoint X θ q` is `(q, X, 0)`.
`NavierStokes.BaseAngularGrowth.cartesianChart_ray` is the same statement for the points
`(1 - τ, ray X τ)` of the default library. -/
theorem cartesianChart_planePoint {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {X q : ℝ} (hX : 0 ≤ X)
    (hq : 0 < q) (θ : ℝ) : cartesianChart h (planePoint X θ q) = (q, (X, 0)) := by
  rw [cartesianChart, profilePoint_planePoint hX hq.le, physicalChart_plane hh hh1 hq,
    mul_div_cancel_left₀ X hq.ne']

/-! ### The stress force at a plane point -/

/-- The tangential stress force as a Cartesian vector. -/
private theorem stressForce_eq_pack (theta axial : Chart → ℝ) (z : SpaceTime) :
    BaseResidual.stressForce theta axial z =
      AxisymmetricResidual.pack
        (z.2 1 / Real.sqrt (2 * AxisymmetricFields.radialEnergy z.2) *
          LeadingStress.radialDivergence 2 theta (AxisymmetricFields.profilePoint z.1 z.2))
        (-z.2 0 / Real.sqrt (2 * AxisymmetricFields.radialEnergy z.2) *
          LeadingStress.radialDivergence 2 theta (AxisymmetricFields.profilePoint z.1 z.2))
        (-LeadingStress.radialDivergence 1 axial (AxisymmetricFields.profilePoint z.1 z.2)) :=
  rfl

/-- A pair within `ε` of `b` has norm between `‖b‖ - ε` and `‖b‖ + ε`. -/
theorem norm_near {a b : ℝ × ℝ} {ε : ℝ} (h : ‖a - b‖ ≤ ε) :
    ‖b‖ - ε ≤ ‖a‖ ∧ ‖a‖ ≤ ‖b‖ + ε := by
  have h1 := norm_add_le a (b - a)
  have h2 := norm_add_le b (a - b)
  rw [add_sub_cancel] at h1 h2
  rw [norm_sub_rev] at h1
  constructor <;> linarith

/-- The component `-V₀ sin θ + V₁ cos θ` of a vector `V` of space along the angular unit vector
`e_θ = (-sin θ, cos θ, 0)` at the angle `θ`. -/
def angularComponent (θ : ℝ) (V : Space) : ℝ := -Real.sin θ * V 0 + Real.cos θ * V 1

/-- The angular component of a vector is at most its norm in absolute value. -/
theorem abs_angularComponent_le (θ : ℝ) (V : Space) : |angularComponent θ V| ≤ ‖V‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  refine Real.abs_le_sqrt ?_
  have hid : angularComponent θ V ^ 2 =
      V 0 ^ 2 + V 1 ^ 2 - (Real.sin θ * V 1 + Real.cos θ * V 0) ^ 2 := by
    rw [angularComponent]
    linear_combination (V 0 ^ 2 + V 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  rw [hid]
  linarith [sq_nonneg (Real.sin θ * V 1 + Real.cos θ * V 0), sq_nonneg (V 2)]

/-- The norm of the vector `(a sin θ, -a cos θ, -b)` is at most `|a| + |b|`. -/
private theorem norm_pack_le (θ a b : ℝ) :
    ‖AxisymmetricResidual.pack (Real.sin θ * a) (-Real.cos θ * a) (-b)‖ ≤ |a| + |b| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one,
    AxisymmetricResidual.pack_two, Real.norm_eq_abs, sq_abs]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hsc : a ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = a ^ 2 := by
    rw [Real.sin_sq_add_cos_sq, mul_one]
  nlinarith [hsc, sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

/-- The stress force at a plane point is `-a e_θ - b e_z`, with `a` and `b` the weighted radial
divergences of the angular and the axial stress and `e_θ = (-sin θ, cos θ, 0)`. -/
private theorem stressForce_planePoint (theta axial : Chart → ℝ) {X q : ℝ} (hX : 0 < X)
    (hq : 0 < q) (θ : ℝ) :
    BaseResidual.stressForce theta axial (planePoint X θ q) =
      AxisymmetricResidual.pack
        (Real.sin θ * LeadingStress.radialDivergence 2 theta (1 - q, (q * X, 0)))
        (-Real.cos θ * LeadingStress.radialDivergence 2 theta (1 - q, (q * X, 0)))
        (-LeadingStress.radialDivergence 1 axial (1 - q, (q * X, 0))) := by
  have hr : Real.sqrt (2 * (q * X)) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos two_pos (mul_pos hq hX))).ne'
  have h0 : (planePoint X θ q).2 0 = Real.sqrt (2 * (q * X)) * Real.cos θ := by
    simp only [planePoint, AxisymmetricResidual.pack_zero]
  have h1 : (planePoint X θ q).2 1 = Real.sqrt (2 * (q * X)) * Real.sin θ := by
    simp only [planePoint, AxisymmetricResidual.pack_one]
  rw [stressForce_eq_pack, radialEnergy_planePoint hX.le hq.le,
    profilePoint_planePoint hX.le hq.le, h0, h1, mul_div_cancel_left₀ _ hr, neg_div,
    mul_div_cancel_left₀ _ hr]

/-- The angular component of the stress force at a plane point is minus the weighted radial
divergence of the angular stress. -/
private theorem angularComponent_stressForce (theta axial : Chart → ℝ) {X q : ℝ} (hX : 0 < X)
    (hq : 0 < q) (θ : ℝ) :
    angularComponent θ (BaseResidual.stressForce theta axial (planePoint X θ q)) =
      -LeadingStress.radialDivergence 2 theta (1 - q, (q * X, 0)) := by
  rw [stressForce_planePoint theta axial hX hq, angularComponent,
    AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one]
  linear_combination (-LeadingStress.radialDivergence 2 theta (1 - q, (q * X, 0))) *
    Real.sin_sq_add_cos_sq θ

/-- At a plane point the two weighted radial divergences of the stresses are bounded by the
stress force. -/
theorem norm_divergence_le (theta axial : Chart → ℝ) {X q : ℝ} (hX : 0 < X)
    (hq : 0 < q) (θ : ℝ) :
    ‖(LeadingStress.radialDivergence 2 theta (1 - q, (q * X, 0)),
        LeadingStress.radialDivergence 1 axial (1 - q, (q * X, 0)))‖ ≤
      ‖BaseResidual.stressForce theta axial (planePoint X θ q)‖ := by
  have h1 : |LeadingStress.radialDivergence 2 theta (1 - q, (q * X, 0))| ≤
      ‖BaseResidual.stressForce theta axial (planePoint X θ q)‖ := by
    have h := abs_angularComponent_le θ (BaseResidual.stressForce theta axial (planePoint X θ q))
    rwa [angularComponent_stressForce theta axial hX hq, abs_neg] at h
  have h2 : ‖LeadingStress.radialDivergence 1 axial (1 - q, (q * X, 0))‖ ≤
      ‖BaseResidual.stressForce theta axial (planePoint X θ q)‖ := by
    have h := PiLp.norm_apply_le (BaseResidual.stressForce theta axial (planePoint X θ q)) 2
    have he : BaseResidual.stressForce theta axial (planePoint X θ q) 2 =
        -LeadingStress.radialDivergence 1 axial (1 - q, (q * X, 0)) := by
      rw [stressForce_planePoint theta axial hX hq, AxisymmetricResidual.pack_two]
    rwa [he, norm_neg] at h
  rw [Prod.norm_mk]
  exact max_le ((Real.norm_eq_abs _).le.trans h1) h2

/-- At a plane point the stress force is at most twice the two weighted radial divergences of
the stresses. -/
theorem norm_stressForce_le (theta axial : Chart → ℝ) {X q : ℝ} (hX : 0 < X)
    (hq : 0 < q) (θ : ℝ) :
    ‖BaseResidual.stressForce theta axial (planePoint X θ q)‖ ≤
      2 * ‖(LeadingStress.radialDivergence 2 theta (1 - q, (q * X, 0)),
        LeadingStress.radialDivergence 1 axial (1 - q, (q * X, 0)))‖ := by
  rw [stressForce_planePoint theta axial hX hq, Prod.norm_mk, Real.norm_eq_abs,
    Real.norm_eq_abs, two_mul]
  exact (norm_pack_le θ _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))

/-! ### The weighted divergences on an interval -/

/-- **The weighted divergences on an interval.** For `0 < X_a ≤ X ≤ X_b`, a value `t` and a
radial derivative `d` of norm at most `K` have weighted radial divergences
`BaseForce.divergencePair X t d` of norm at most `(√(2 X_b) + 2 / √(2 X_a)) K`.

Why it matters: the bound is uniform on an interval of radii away from zero.
Proof idea: on the interval `√(2X) ≤ √(2 X_b)` and `2 / √(2X) ≤ 2 / √(2 X_a)`. -/
theorem norm_divergencePair_le_of_mem {Xa Xb X : ℝ} (hXa : 0 < Xa) (hX : X ∈ Icc Xa Xb)
    {t d : ℝ × ℝ} {K : ℝ} (ht : ‖t‖ ≤ K) (hd : ‖d‖ ≤ K) :
    ‖divergencePair X t d‖ ≤ (Real.sqrt (2 * Xb) + 2 / Real.sqrt (2 * Xa)) * K := by
  have hσa : 0 < Real.sqrt (2 * Xa) := Real.sqrt_pos.2 (mul_pos two_pos hXa)
  have hσ : Real.sqrt (2 * X) ≤ Real.sqrt (2 * Xb) := Real.sqrt_le_sqrt (by linarith [hX.2])
  have hσ' : 2 / Real.sqrt (2 * X) ≤ 2 / Real.sqrt (2 * Xa) :=
    div_le_div_of_nonneg_left zero_le_two hσa (Real.sqrt_le_sqrt (by linarith [hX.1]))
  calc ‖divergencePair X t d‖
      ≤ Real.sqrt (2 * X) * ‖d‖ + 2 / Real.sqrt (2 * X) * ‖t‖ := norm_divergencePair_le X t d
    _ ≤ Real.sqrt (2 * Xb) * K + 2 / Real.sqrt (2 * Xa) * K :=
      add_le_add (mul_le_mul hσ hd (norm_nonneg _) (Real.sqrt_nonneg _))
        (mul_le_mul hσ' ht (norm_nonneg _) (div_nonneg zero_le_two hσa.le))
    _ = (Real.sqrt (2 * Xb) + 2 / Real.sqrt (2 * Xa)) * K := by ring

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- The angular physical stress of the base flow. -/
abbrev physTheta (upper : ℝ) (B : ℕ) : Chart → ℝ :=
  baseStressTheta (scales H v upper B) F.data.h W.axis.normalization (coefficients H v)

/-- The axial physical stress of the base flow. -/
abbrev physAxial (upper : ℝ) (B : ℕ) : Chart → ℝ :=
  baseStressAxial (scales H v upper B) F.data.h W.axis.normalization (coefficients H v)

/-- On the plane `z = 0` at time `1 - q` the physical stress is `q ^ (-A - 1/2)` times the
normalized stress at `(q, s / q, 0)`. -/
private theorem stress_plane (upper : ℝ) (B : ℕ) {q : ℝ} (hq : 0 < q) (s : ℝ) :
    (physTheta H v upper B (1 - q, (s, 0)), physAxial H v upper B (1 - q, (s, 0))) =
      q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) •
        normalizedStress H v upper B (q, (s / q, 0)) := by
  have he := physical_stress_eq_normalized H v upper B (p := (1 - q, (s, 0)))
    (sub_lt_self 1 hq)
  simpa only [physicalChart_plane F.data.h_pos F.data.h_lt_half hq] using he

/-- On the plane `z = 0` at time `1 - q` the derivative of the physical stress in `s = r² / 2`
is `q ^ (-A - 1/2) / q` times the derivative of the normalized stress in `X`. -/
private theorem partialS_stress_plane (upper : ℝ) (B : ℕ) {q : ℝ} (hq : 0 < q) (s : ℝ) :
    (SimilarityProfile.partialS (physTheta H v upper B) (1 - q, (s, 0)),
        SimilarityProfile.partialS (physAxial H v upper B) (1 - q, (s, 0))) =
      (q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) * (1 / q)) •
        fderiv ℝ (normalizedStress H v upper B) (q, (s / q, 0)) (0, (1, 0)) := by
  have hp : ((1 - q, (s, (0 : ℝ))) : Chart).1 < 1 := sub_lt_self 1 hq
  have hθ : DifferentiableAt ℝ (physTheta H v upper B) (1 - q, (s, 0)) :=
    (physicalProfile_smoothAt (scales_strictMono H v upper B) F.data.h_pos F.data.h_lt_half
      (bundleComponent_smooth (coefficients_smooth H v) W.axis.normalization 3)
      (-CoordinateAlgebra.A F.data.h - 1 / 2) hp).differentiableAt (by simp)
  have hα : DifferentiableAt ℝ (physAxial H v upper B) (1 - q, (s, 0)) :=
    (physicalProfile_smoothAt (scales_strictMono H v upper B) F.data.h_pos F.data.h_lt_half
      (bundleComponent_smooth (coefficients_smooth H v) W.axis.normalization 4)
      (-CoordinateAlgebra.A F.data.h - 1 / 2) hp).differentiableAt (by simp)
  have hline : HasDerivAt (fun x : ℝ ↦ ((1 - q, (x, (0 : ℝ))) : Chart)) (0, (1, 0)) s :=
    (hasDerivAt_const s (1 - q)).prodMk ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (0 : ℝ)))
  have h1 := (hθ.hasFDerivAt.comp_hasDerivAt s hline).prodMk
    (hα.hasFDerivAt.comp_hasDerivAt s hline)
  have hN : DifferentiableAt ℝ (normalizedStress H v upper B) (q, (s / q, 0)) :=
    (normalizedStress_smoothAt H v upper B (y := (q, (s / q, 0))) hq).differentiableAt (by simp)
  have hchart : HasDerivAt (fun x : ℝ ↦ ((q, (x / q, (0 : ℝ))) : Chart)) (0, (1 / q, 0)) s :=
    (hasDerivAt_const s q).prodMk
      (((hasDerivAt_id' s).div_const q).prodMk (hasDerivAt_const s (0 : ℝ)))
  have h2 : HasDerivAt (fun x : ℝ ↦ (physTheta H v upper B (1 - q, (x, 0)),
      physAxial H v upper B (1 - q, (x, 0))))
      (q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) •
        fderiv ℝ (normalizedStress H v upper B) (q, (s / q, 0)) (0, (1 / q, 0))) s := by
    have hfun : (fun x : ℝ ↦ (physTheta H v upper B (1 - q, (x, 0)),
        physAxial H v upper B (1 - q, (x, 0)))) =
        fun x : ℝ ↦ q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) •
          normalizedStress H v upper B (q, (x / q, 0)) :=
      funext fun x ↦ stress_plane H v upper B hq x
    rw [hfun]
    exact (hN.hasFDerivAt.comp_hasDerivAt s hchart).const_smul
      (q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2))
  have hu : (SimilarityProfile.partialS (physTheta H v upper B) (1 - q, (s, 0)),
      SimilarityProfile.partialS (physAxial H v upper B) (1 - q, (s, 0))) =
      q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) •
        fderiv ℝ (normalizedStress H v upper B) (q, (s / q, 0)) (0, (1 / q, 0)) :=
    HasDerivAt.unique h1 h2
  have hv : ((0, (1 / q, 0)) : Chart) = (1 / q) • ((0, (1, 0)) : Chart) := by simp
  rw [hv, map_smul, smul_smul] at hu
  exact hu

/-- At the profile point of a plane point the two weighted radial divergences of the physical
stress are `q ^ (-(3/2 + h))` times those of the normalized stress at `(q, X, 0)`. -/
private theorem divergence_plane (upper : ℝ) (B : ℕ) (X : ℝ) {q : ℝ} (hq : 0 < q) :
    (LeadingStress.radialDivergence 2 (physTheta H v upper B) (1 - q, (q * X, 0)),
        LeadingStress.radialDivergence 1 (physAxial H v upper B) (1 - q, (q * X, 0))) =
      q ^ (-(3 / 2 + F.data.h)) •
        divergencePair X (normalizedStress H v upper B (q, (X, 0)))
          (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0))) := by
  have hval := stress_plane H v upper B hq (q * X)
  have hder := partialS_stress_plane H v upper B hq (q * X)
  rw [mul_div_cancel_left₀ X hq.ne'] at hval hder
  have hA : CoordinateAlgebra.A F.data.h = 1 / 2 + F.data.h := rfl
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
  have hθ : physTheta H v upper B (1 - q, (q * X, 0)) =
      q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) *
        (normalizedStress H v upper B (q, (X, 0))).1 := congrArg Prod.fst hval
  have hα : physAxial H v upper B (1 - q, (q * X, 0)) =
      q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) *
        (normalizedStress H v upper B (q, (X, 0))).2 := congrArg Prod.snd hval
  have hθ' : SimilarityProfile.partialS (physTheta H v upper B) (1 - q, (q * X, 0)) =
      q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) * (1 / q) *
        (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0))).1 :=
    congrArg Prod.fst hder
  have hα' : SimilarityProfile.partialS (physAxial H v upper B) (1 - q, (q * X, 0)) =
      q ^ (-CoordinateAlgebra.A F.data.h - 1 / 2) * (1 / q) *
        (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0))).2 :=
    congrArg Prod.snd hder
  refine Prod.ext ?_ ?_
  · change Real.sqrt (2 * (q * X)) *
        SimilarityProfile.partialS (physTheta H v upper B) (1 - q, (q * X, 0)) +
        2 * physTheta H v upper B (1 - q, (q * X, 0)) / Real.sqrt (2 * (q * X)) =
      q ^ (-(3 / 2 + F.data.h)) *
        (Real.sqrt (2 * X) *
            (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0))).1 +
          2 * (normalizedStress H v upper B (q, (X, 0))).1 / Real.sqrt (2 * X))
    rw [hθ', hθ, hsq]
    exact weighted_scale hE1 hE2
  · change Real.sqrt (2 * (q * X)) *
        SimilarityProfile.partialS (physAxial H v upper B) (1 - q, (q * X, 0)) +
        1 * physAxial H v upper B (1 - q, (q * X, 0)) / Real.sqrt (2 * (q * X)) =
      q ^ (-(3 / 2 + F.data.h)) *
        (Real.sqrt (2 * X) *
            (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0))).2 +
          1 * (normalizedStress H v upper B (q, (X, 0))).2 / Real.sqrt (2 * X))
    rw [hα', hα, hsq]
    exact weighted_scale hE1 hE2

/-- **The stress force at a plane point, from below.** For `0 < X`, `0 < q` and every angle `θ`
the stress force of the base flow at `planePoint X θ q` is at least `q ^ (-(3/2 + h))` times the
norm of the weighted radial divergences of the normalized stress `T̂ (q, ·)` at `(X, 0)`. The
norm of a pair is the larger of the two absolute values.

Why it matters: a lower bound for the stress force on a circle becomes a lower bound for two
numbers that depend on `q` and `X` only.
Proof idea: the stress force at a plane point is `-a e_θ - b e_z`, so `|a|`, `|b|` are at most
its norm, and `a`, `b` are `q ^ (-(3/2 + h))` times the weighted divergences of `T̂ (q, ·)`. -/
theorem stressForce_planePoint_ge (upper : ℝ) (B : ℕ) {X q : ℝ} (hX : 0 < X) (hq : 0 < q)
    (θ : ℝ) :
    q ^ (-(3 / 2 + F.data.h)) *
        ‖divergencePair X (normalizedStress H v upper B (q, (X, 0)))
          (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0)))‖ ≤
      ‖AnnularSlowBase.stressForce H v upper B (planePoint X θ q)‖ := by
  have hle := norm_divergence_le (physTheta H v upper B) (physAxial H v upper B) hX hq θ
  rw [divergence_plane H v upper B X hq, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)] at hle
  exact hle

/-- **The stress force at a plane point, from above.** For `0 < X`, `0 < q` and every angle `θ`
the stress force of the base flow at `planePoint X θ q` is at most twice `q ^ (-(3/2 + h))` times
the norm of the weighted radial divergences of the normalized stress `T̂ (q, ·)` at `(X, 0)`.

Why it matters: with `stressForce_planePoint_ge` it gives the size of the stress force on the
circles up to the factor two. Proof idea: `‖-a e_θ - b e_z‖ ≤ |a| + |b|`. -/
theorem stressForce_planePoint_le (upper : ℝ) (B : ℕ) {X q : ℝ} (hX : 0 < X) (hq : 0 < q)
    (θ : ℝ) :
    ‖AnnularSlowBase.stressForce H v upper B (planePoint X θ q)‖ ≤
      2 * (q ^ (-(3 / 2 + F.data.h)) *
        ‖divergencePair X (normalizedStress H v upper B (q, (X, 0)))
          (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0)))‖) := by
  have hle := norm_stressForce_le (physTheta H v upper B) (physAxial H v upper B) hX hq θ
  rw [divergence_plane H v upper B X hq, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)] at hle
  exact hle

/-- **The angular component of the stress force at a plane point.** For `0 < X`, `0 < q` and
every angle `θ` the component along `e_θ` of the stress force of the base flow at
`planePoint X θ q` is minus `q ^ (-(3/2 + h))` times the angular weighted radial divergence of
the normalized stress `T̂ (q, ·)` at `(X, 0)`. It does not depend on the angle.

Why it matters: a change of the pressure cannot remove the angular component at every point of
a circle; the statements for every pressure use it.
Proof idea: the stress force is `-a e_θ - b e_z`, with `e_θ` a unit vector orthogonal to `e_z`. -/
theorem angularComponent_stressForce_planePoint (upper : ℝ) (B : ℕ) {X q : ℝ} (hX : 0 < X)
    (hq : 0 < q) (θ : ℝ) :
    angularComponent θ (AnnularSlowBase.stressForce H v upper B (planePoint X θ q)) =
      -(q ^ (-(3 / 2 + F.data.h)) *
        (divergencePair X (normalizedStress H v upper B (q, (X, 0)))
          (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0)))).1) := by
  have h := angularComponent_stressForce (physTheta H v upper B) (physAxial H v upper B) hX hq θ
  have hd := congrArg Prod.fst (divergence_plane H v upper B X hq)
  simp only [Prod.smul_fst, smul_eq_mul] at hd
  rw [hd] at h
  exact h

/-- The weighted radial divergences of the leading stress `T₀` at the point `(X, 0)` of the
profile plane, for `X > 0`: `divergencePair` of the value and the `X`-derivative of the
order-zero coefficient stress, which is the leading stress of Theorem 4.6 for `X ≥ 0` and
`|η| ≤ 1`. The first component belongs to the angular stress, the second to the axial stress. -/
def leadingDivergence (X : ℝ) : ℝ × ℝ :=
  divergencePair X (BaseResidual.stressPair (coefficients H v) 0 (X, 0))
    (fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) (X, 0) (1, 0))

/-- **The angular leading stress is positive at some radius of the active annulus.** On a full
true cone there is a radius `X₁` in the active annulus at which the angular component of the
leading stress on the plane `η = 0` is positive. This is the positive angular coefficient of
the inner edge factor (`NavierStokes.LeadingStressWeights.inner_direction_positive`), read at a
point of the collar. The radius is not computed.

Why it matters: the leading stress vanishes at the entrance radius, so a positive value inside
the annulus makes its weighted divergence nonzero somewhere (`exists_angularDivergence_ne_zero`). -/
theorem exists_angularStress_pos (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ X₁ ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      0 < (BaseResidual.stressPair (coefficients H v) 0 (X₁, 0)).1 := by
  -- The inner edge factor `G`: its coefficient has a positive angular component at the entrance.
  obtain ⟨G, hpos, -⟩ := LeadingStressWeights.inner_direction_positive v hcone
  have ha := NominalConeAssembly.activeLeft_pos W
  have h0K : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ G.domain := G.boundary_mem ⟨h0K, Set.mem_singleton _⟩
  have h1 : ContinuousAt G.coefficient ((0 : ℝ), (0 : ℝ)) :=
    G.smooth.continuousOn.continuousAt (G.domain_open.mem_nhds hmem)
  have h2 : ContinuousAt (fun x : ℝ ↦ G.coefficient ((0 : ℝ), x)) 0 :=
    ContinuousAt.comp (f := fun x : ℝ ↦ ((0 : ℝ), x)) (x := (0 : ℝ)) h1
      (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (h2.fst.eventually (lt_mem_nhds (hpos 0 h0K)))
  have hd := sub_pos.2 (LeadingStressWeights.edges_ordered W)
  have hw := lt_min (lt_min hε G.width_pos) hd
  -- A small distance `x > 0` from the entrance at which the coefficient is still positive.
  obtain ⟨x, hx0, hxw⟩ : ∃ x : ℝ, 0 < x ∧ x < min (min ε G.width)
      (LeadingStressWeights.rightEdge W - LeadingStressWeights.leftEdge W) :=
    ⟨_, half_pos hw, half_lt_self hw⟩
  have hxε : x < ε := hxw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hxG : x < G.width := hxw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hxd : x < LeadingStressWeights.rightEdge W - LeadingStressWeights.leftEdge W :=
    hxw.trans_le (min_le_right _ _)
  have hcoef : 0 < (G.coefficient ((0 : ℝ), x)).1 :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; exact hxε)
  -- The radius `exp (leftEdge + x)` lies in the open active annulus.
  have hL : Real.exp (LeadingStressWeights.leftEdge W) = NominalConeAssembly.activeLeft W :=
    Real.exp_log ha
  have hR : Real.exp (LeadingStressWeights.rightEdge W) = NominalConeAssembly.activeRight W :=
    Real.exp_log (LeadingStressWeights.activeRight_pos W)
  have hXl : NominalConeAssembly.activeLeft W <
      Real.exp (LeadingStressWeights.leftEdge W + x) := by
    rw [← hL]
    exact Real.exp_lt_exp.2 (lt_add_of_pos_right _ hx0)
  have hXr : Real.exp (LeadingStressWeights.leftEdge W + x) <
      NominalConeAssembly.activeRight W := by
    rw [← hR]
    exact Real.exp_lt_exp.2 (by linarith)
  -- There the leading stress is a positive factor times the coefficient.
  have hstress : LeadingStressWeights.stress v.profiles F.data.h
      (Real.exp (LeadingStressWeights.leftEdge W + x), 0) =
      (FlatCutoff.edge (W.controls.activationTime ^ 2) x / x ^ G.order) •
        G.coefficient ((0 : ℝ), x) := G.identity 0 h0K x hx0 hxG
  refine ⟨Real.exp (LeadingStressWeights.leftEdge W + x), ⟨hXl, hXr⟩, ?_⟩
  rw [leading_stress_eq H v (p := (Real.exp (LeadingStressWeights.leftEdge W + x), 0))
    (Real.exp_pos _).le (by simp)]
  change 0 < (LeadingStressWeights.stress v.profiles F.data.h
    (Real.exp (LeadingStressWeights.leftEdge W + x), 0)).1
  rw [hstress, Prod.smul_fst, smul_eq_mul]
  exact mul_pos (div_pos (FlatCutoff.edge_pos _ hx0) (pow_pos hx0 _)) hcoef

/-- **The angular leading stress force is not identically zero.** On a full true cone there is
a radius `X` in the active annulus where the angular weighted radial divergence of the leading
stress on the plane `η = 0` is not zero. The leading stress vanishes at the entrance radius, its
angular component is positive at some radius of the annulus (`exists_angularStress_pos`), and
`d/dX (X T_θ)` is `√(2X) / 2` times the angular weighted divergence. The radius is not
computed.

Why it matters: at this radius the stress force of the base flow has an angular component of
the size `q ^ (-(3/2 + h))`. Every lower bound of this file starts from it.
Proof idea: the mean value theorem for `X ↦ X T_θ (X, 0)` between these two radii. -/
theorem exists_angularDivergence_ne_zero (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      (leadingDivergence H v X).1 ≠ 0 := by
  have ha := NominalConeAssembly.activeLeft_pos W
  obtain ⟨X₁, ⟨hX₁a, hX₁b⟩, hpos⟩ := exists_angularStress_pos H v hcone
  have hT : Differentiable ℝ (BaseResidual.stressPair (coefficients H v) 0) :=
    (BaseResidual.stressPair_smooth (coefficients_smooth H v) 0).differentiable (by simp)
  -- The leading stress vanishes at the entrance radius.
  have hzero : BaseResidual.stressPair (coefficients H v) 0
      (NominalConeAssembly.activeLeft W, 0) = 0 :=
    (leading_stress_eq H v (p := (NominalConeAssembly.activeLeft W, 0)) ha.le (by simp)).trans
      (LeadingStressWeights.stress_zero_before v (p := (NominalConeAssembly.activeLeft W, 0))
        ha.le le_rfl (by simp))
  have hline (X : ℝ) : HasDerivAt (fun x : ℝ ↦ ((x, (0 : ℝ)) : Inner)) (1, 0) X :=
    (hasDerivAt_id' X).prodMk (hasDerivAt_const X (0 : ℝ))
  have hg (X : ℝ) : HasDerivAt
      (fun x : ℝ ↦ (BaseResidual.stressPair (coefficients H v) 0 (x, 0)).1)
      (fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) (X, 0) (1, 0)).1 X := by
    have h := (hT (X, 0)).hasFDerivAt.fst
    exact h.comp_hasDerivAt X (hline X)
  -- The mean value theorem for `X ↦ X T_θ (X, 0)` between the entrance radius and `X₁`.
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun X : ℝ ↦ X * (BaseResidual.stressPair (coefficients H v) 0 (X, 0)).1)
    (fun X : ℝ ↦ 1 * (BaseResidual.stressPair (coefficients H v) 0 (X, 0)).1 +
      X * (fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) (X, 0) (1, 0)).1) hX₁a
    (fun X _ ↦ ((hasDerivAt_id' X).mul (hg X)).continuousAt.continuousWithinAt)
    (fun X _ ↦ (hasDerivAt_id' X).mul (hg X))
  have hc0 : 0 < c := ha.trans hc.1
  have hσ : 0 < Real.sqrt (2 * c) := Real.sqrt_pos.2 (mul_pos two_pos hc0)
  have hσ2 : Real.sqrt (2 * c) * Real.sqrt (2 * c) = 2 * c :=
    Real.mul_self_sqrt (mul_pos two_pos hc0).le
  -- There a vanishing angular divergence would make the slope `X₁ T_θ (X₁, 0) / (X₁ - X_a)` zero.
  refine ⟨c, ⟨hc.1, hc.2.trans hX₁b⟩, fun hD ↦ ?_⟩
  have hD1 : Real.sqrt (2 * c) *
      (fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) (c, 0) (1, 0)).1 +
      2 * (BaseResidual.stressPair (coefficients H v) 0 (c, 0)).1 / Real.sqrt (2 * c) = 0 := hD
  have hz1 : (BaseResidual.stressPair (coefficients H v) 0
      (NominalConeAssembly.activeLeft W, 0)).1 = 0 := congrArg Prod.fst hzero
  rw [angular_identity hσ.ne' hσ2, hD1, mul_zero, hz1, mul_zero, sub_zero] at hslope
  have h3 := (div_eq_zero_iff.1 hslope.symm).resolve_right (sub_pos.2 hX₁a).ne'
  exact hpos.ne' ((mul_eq_zero.1 h3).resolve_left (ha.trans hX₁a).ne')

/-- **The leading stress force is not identically zero.** On a full true cone there is a radius
`X` in the active annulus where the weighted radial divergences of the leading stress on the
plane `η = 0` are not both zero: the angular one is not zero there
(`exists_angularDivergence_ne_zero`). The radius is not computed.

Why it matters: the lower bounds `eventually_stressForce_ge` and `eventually_residual_ge` for
the norms use this form. Proof idea: a pair with a nonzero first component is not zero. -/
theorem exists_leadingDivergence_ne_zero (hcone : LeadingStressWeights.FullTrueCone v) :
    ∃ X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      leadingDivergence H v X ≠ 0 := by
  obtain ⟨X, hX, h⟩ := exists_angularDivergence_ne_zero H v hcone
  exact ⟨X, hX, fun h0 ↦ h (congrArg Prod.fst h0)⟩

/-- The two weighted radial divergences of the leading stress `T₀` at the point `w = (X, η)` of
the profile plane, for `X > 0`: `divergencePair` of the value and the `X`-derivative
of the order-zero coefficient stress, which is the leading stress of Theorem 4.6 for `X ≥ 0`
and `|η| ≤ 1`. At `η = 0` this is `leadingDivergence`, by definition. -/
def leadingDivergenceAt (w : Inner) : ℝ × ℝ :=
  divergencePair w.1 (BaseResidual.stressPair (coefficients H v) 0 w)
    (fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) w (1, 0))

/-- The weighted divergences of the leading stress are continuous off the axis. -/
theorem continuousAt_leadingDivergenceAt {w : Inner} (hw : 0 < w.1) :
    ContinuousAt (leadingDivergenceAt H v) w := by
  have hT := BaseResidual.stressPair_smooth (coefficients_smooth H v) 0
  have hc : Continuous (BaseResidual.stressPair (coefficients H v) 0) := hT.continuous
  have hd : Continuous fun y : Inner ↦
      fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) y (1, 0) :=
    (hT.continuous_fderiv (by simp)).clm_apply continuous_const
  have hσ : ContinuousAt (fun y : Inner ↦ Real.sqrt (2 * y.1)) w :=
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).continuousAt
  have hσ0 : Real.sqrt (2 * w.1) ≠ 0 := (Real.sqrt_pos.2 (mul_pos two_pos hw)).ne'
  unfold leadingDivergenceAt divergencePair
  exact ((hσ.mul hd.fst.continuousAt).add
      ((continuousAt_const.mul hc.fst.continuousAt).div hσ hσ0)).prodMk
    ((hσ.mul hd.snd.continuousAt).add ((continuousAt_const.mul hc.snd.continuousAt).div hσ hσ0))

/-- **The comparison (5.43) for the weighted divergences, on the closed annulus.** There is
`K ≥ 0` such that for `0 < q ≤ 1`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the weighted radial divergences
of the normalized stress `T̂ (q, ·)` at `(X, η)` differ from `leadingDivergenceAt H v (X, η)` by
at most `K q ^ h`.

Why it matters: the comparison is uniform on the closed annulus and for `|η| ≤ 1`
(`NavierStokes.ForceClass.exists_region_residual_ge` uses this).
Proof idea: `StressComparison.exists_stress_sub_le` and `norm_divergencePair_le_of_mem`. -/
theorem exists_leadingDivergenceAt_sub_le (upper : ℝ) (B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      ‖divergencePair w.1 (normalizedStress H v upper B (q, w))
          (fderiv ℝ (normalizedStress H v upper B) (q, w) (0, (1, 0))) -
        leadingDivergenceAt H v w‖ ≤ K * q ^ F.data.h := by
  obtain ⟨K, hK, hjet⟩ := StressComparison.exists_stress_sub_le H v upper B
  refine ⟨(Real.sqrt (2 * NominalConeAssembly.activeRight W) +
      2 / Real.sqrt (2 * NominalConeAssembly.activeLeft W)) * K,
    mul_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (div_nonneg zero_le_two (Real.sqrt_nonneg _))) hK, fun q hq hq1 w hw hη ↦ ?_⟩
  obtain ⟨hj0, hj1⟩ := hjet q hq hq1 w hw hη
  rw [leadingDivergenceAt, divergencePair_sub]
  exact (norm_divergencePair_le_of_mem (NominalConeAssembly.activeLeft_pos W) hw hj0
    hj1).trans_eq (mul_assoc _ _ _).symm

/-- **The comparison (5.43) for the weighted divergences.** For `X` in the active annulus there
is `K ≥ 0` such that for `0 < q ≤ 1` the weighted radial divergences of the normalized stress
`T̂ (q, ·)` at `(X, 0)` differ from `leadingDivergence H v X` by at most `K q ^ h`. This is
`exists_leadingDivergenceAt_sub_le` at the point `(X, 0)`.

Why it matters: it is the comparison on the circles of the plane `z = 0`. -/
theorem exists_divergencePair_sub_le (upper : ℝ) (B : ℕ) {X : ℝ}
    (hX : X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 0 < q → q ≤ 1 →
      ‖divergencePair X (normalizedStress H v upper B (q, (X, 0)))
          (fderiv ℝ (normalizedStress H v upper B) (q, (X, 0)) (0, (1, 0))) -
        leadingDivergence H v X‖ ≤ K * q ^ F.data.h := by
  obtain ⟨K, hK, h⟩ := exists_leadingDivergenceAt_sub_le H v upper B
  exact ⟨K, hK, fun q hq hq1 ↦
    h q hq hq1 (X, 0) ⟨hX.1.le, hX.2.le⟩ ⟨by norm_num, by norm_num⟩⟩

/-- **The stress force on the circles, from below.** For `X` in the active annulus with
`leadingDivergence H v X ≠ 0` the stress force of the base flow at `planePoint X θ q` is at least
`‖leadingDivergence H v X‖ / 2` times `q ^ (-(3/2 + h))` for all small `q > 0` and all angles
`θ`.

Why it matters: the stress force has the lower rate `q ^ (-(3/2 + h))` at every angle.
Proof idea: `stressForce_planePoint_ge`; by `exists_divergencePair_sub_le` the weighted
divergences of `T̂ (q, ·)` have at least half the norm of the leading ones for small `q`. -/
theorem eventually_stressForce_ge (upper : ℝ) (B : ℕ) {X : ℝ}
    (hX : X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W))
    (hL : leadingDivergence H v X ≠ 0) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      ‖leadingDivergence H v X‖ / 2 * q ^ (-(3 / 2 + F.data.h)) ≤
        ‖AnnularSlowBase.stressForce H v upper B (planePoint X θ q)‖ := by
  have hX0 : 0 < X := (NominalConeAssembly.activeLeft_pos W).trans hX.1
  obtain ⟨K, -, hK⟩ := exists_divergencePair_sub_le H v upper B hX
  have hLpos : 0 < ‖leadingDivergence H v X‖ := norm_pos_iff.2 hL
  have h1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), K * q ^ F.data.h ≤ ‖leadingDivergence H v X‖ / 2 := by
    have hz : Tendsto (fun q : ℝ ↦ q ^ F.data.h) (𝓝 0) (𝓝 (0 ^ F.data.h)) :=
      (Real.continuousAt_rpow_const 0 F.data.h (Or.inr F.data.h_pos.le)).tendsto
    rw [Real.zero_rpow F.data.h_pos.ne'] at hz
    have ht := (hz.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul K
    rw [mul_zero] at ht
    exact ht.eventually_le_const (half_pos hLpos)
  filter_upwards [h1, Ioc_mem_nhdsGT zero_lt_one] with q hq1 hq2 θ
  have hE : 0 < q ^ (-(3 / 2 + F.data.h)) := Real.rpow_pos_of_pos hq2.1 _
  have hn := (norm_near (hK q hq2.1 hq2.2)).1
  have hforce := stressForce_planePoint_ge H v upper B hX0 hq2.1 θ
  have hmul := mul_le_mul_of_nonneg_left hn hE.le
  have hmul' := mul_le_mul_of_nonneg_left hq1 hE.le
  linarith

/-- **The stress force on the circles, from above.** For `X` in the active annulus there is
`C ≥ 0` such that the stress force of the base flow at `planePoint X θ q` is at most
`C q ^ (-(3/2 + h))` for `0 < q ≤ 1` and all angles `θ`.

Why it matters: it is the upper half of the rate of the stress force on the circles.
Proof idea: `stressForce_planePoint_le` and `exists_divergencePair_sub_le`. -/
theorem exists_stressForce_le (upper : ℝ) (B : ℕ) {X : ℝ}
    (hX : X ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ θ : ℝ,
      ‖AnnularSlowBase.stressForce H v upper B (planePoint X θ q)‖ ≤
        C * q ^ (-(3 / 2 + F.data.h)) := by
  have hX0 : 0 < X := (NominalConeAssembly.activeLeft_pos W).trans hX.1
  obtain ⟨K, hK0, hK⟩ := exists_divergencePair_sub_le H v upper B hX
  refine ⟨2 * (‖leadingDivergence H v X‖ + K),
    mul_nonneg zero_le_two (add_nonneg (norm_nonneg _) hK0), fun q hq hq1 θ ↦ ?_⟩
  have hE : 0 < q ^ (-(3 / 2 + F.data.h)) := Real.rpow_pos_of_pos hq _
  have hn := (norm_near (hK q hq hq1)).2
  have hKq : K * q ^ F.data.h ≤ K :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_one hq.le hq1 F.data.h_pos.le) hK0).trans_eq
      (mul_one K)
  have hforce := stressForce_planePoint_le H v upper B hX0 hq θ
  have hmul := mul_le_mul_of_nonneg_left (hn.trans (add_le_add le_rfl hKq)) hE.le
  linarith

end Base

end NavierStokes.BaseForce
