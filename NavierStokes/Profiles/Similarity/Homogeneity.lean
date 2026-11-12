/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Similarity.Profile

/-!
# Homogeneity of the similarity coordinates

The equation `q - z²q^a = τ` is invariant under `(τ, z, q) ↦ (Qτ, Q^{(1-a)/2}z, Qq)`. By
uniqueness of the positive root, `q(Qτ, Q^D z) = Q q(τ, z)` for `a = 2h`, while `η` and
`X = s/q` (with `s ↦ Qs`) are unchanged. In the band chart `(R, (Z, T))` of (6.1), where
`T = τ/Q`, the profile coordinate is `X = R²/(2q(T, Z))`. Passing from the band of scale `Q`
to the band of scale `Q'` rescales `(R, Z, T)` by `((Q/Q')^{1/2}, (Q/Q')^D, Q/Q')` and leaves
`(X, η)` unchanged, so profile weights transfer exactly between bands.

## Main definitions

* `physicalScale`: the scaling `(τ, s, z) ↦ (Qτ, Qs, Q^D z)`.
* `chartQ`, `chartEta`, `chartX`, `chartInner`: the similarity variables on a band chart.
* `chartTransition`: the transition between bands.

## Main results

* `coordinateQ_scale`, `coordinateQ_scale_h`: the scaling law of `q`.
* `q_physicalScale`, `inner_physicalScale`: behavior under `physicalScale`.
* `chartQ_transition`, `chartInner_transition`: changing band.
-/

public section

open NavierStokes.CoordinateAlgebra (D)

noncomputable section

namespace NavierStokes.SimilarityHomogeneity

open SimilarityCoordinates
open scoped ContDiff

/-- `q - z²q^a` is homogeneous: scaling `(z, q)` by `(Q^{(1-a)/2}, Q)` multiplies it by `Q`. -/
theorem forwardScalar_scale {Q q : ℝ} (hQ : 0 < Q) (hq : 0 < q) (a z : ℝ) :
    forwardScalar a (Q ^ ((1 - a) / 2) * z) (Q * q) =
      Q * forwardScalar a z q := by
  have hp : (Q ^ ((1 - a) / 2)) ^ 2 * Q ^ a = Q := by cas
  unfold forwardScalar
  rw [Real.mul_rpow hQ.le hq.le, mul_pow]
  calc
    Q * q - (Q ^ ((1 - a) / 2)) ^ 2 * z ^ 2 * (Q ^ a * q ^ a) =
        Q * q - ((Q ^ ((1 - a) / 2)) ^ 2 * Q ^ a) * (z ^ 2 * q ^ a) := by ring
    _ = Q * (q - z ^ 2 * q ^ a) := by rw [hp]; ring

/-- `q(Qτ, Q^{(1-a)/2}z) = Q q(τ, z)`, by uniqueness of the positive root. -/
private theorem coordinateQ_scale {a Q τ z : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hQ : 0 < Q) (hτ : 0 < τ) :
    coordinateQ a (Q * τ, Q ^ ((1 - a) / 2) * z) =
      Q * coordinateQ a (τ, z) := by
  have hs := coordinateQ_spec ha ha1 (p := (τ, z)) hτ
  apply (eq_coordinateQ ha ha1 (mul_pos hQ hτ) (mul_pos hQ hs.1) ?_).symm
  rw [forwardScalar_scale hQ hs.1, hs.2]

/-- The scaling law of `q` with `a = 2h`, so that `(1 - a)/2 = D`. -/
theorem coordinateQ_scale_h {h Q τ z : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) (hτ : 0 < τ) :
    coordinateQ (2 * h) (Q * τ, Q ^ D h * z) =
      Q * coordinateQ (2 * h) (τ, z) := by
  simpa only [SimilarityProfile.D_eq] using
    coordinateQ_scale (a := 2 * h) (by linarith) (by linarith) hQ hτ

/-- `η` is invariant under the scaling with `a = 2h`. -/
theorem coordinateEta_scale_h {h Q τ z : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) (hτ : 0 < τ) :
    coordinateEta (2 * h) (Q * τ, Q ^ D h * z) =
      coordinateEta (2 * h) (τ, z) := by
  have hq := (coordinateQ_spec (a := 2 * h) (by linarith) (by linarith) (p := (τ, z)) hτ).1
  unfold coordinateEta
  rw [coordinateQ_scale_h hh hh1 hQ hτ, Real.mul_rpow hQ.le hq.le, SimilarityProfile.D_eq]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hQ _).ne'

/-- The scaling `(τ, s, z) ↦ (Qτ, Qs, Q^D z)` on physical points `(t, (s, z))`, `t = 1 - τ`. -/
noncomputable def physicalScale (h Q : ℝ) (p : SimilarityProfile.PhysicalPoint) :
    SimilarityProfile.PhysicalPoint :=
  (1 - Q * (1 - p.1), (Q * p.2.1, Q ^ D h * p.2.2))

/-- `q` scales by `Q` under `physicalScale`. -/
theorem q_physicalScale {h Q : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) {p : SimilarityProfile.PhysicalPoint} (hp : p.1 < 1) :
    SimilarityProfile.q h (physicalScale h Q p) = Q * SimilarityProfile.q h p := by
  change coordinateQ (2 * h) (1 - (1 - Q * (1 - p.1)), Q ^ D h * p.2.2) = _
  rw [show 1 - (1 - Q * (1 - p.1)) = Q * (1 - p.1) by ring]
  exact coordinateQ_scale_h hh hh1 hQ (sub_pos.mpr hp)

/-- `(X, η)` is invariant under `physicalScale`. -/
theorem inner_physicalScale {h Q : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) {p : SimilarityProfile.PhysicalPoint} (hp : p.1 < 1) :
    SimilarityProfile.inner h (physicalScale h Q p) = SimilarityProfile.inner h p := by
  refine Prod.ext ?_ ?_
  · change Q * p.2.1 / SimilarityProfile.q h (physicalScale h Q p) = SimilarityProfile.X h p
    rw [q_physicalScale hh hh1 hQ hp]
    exact mul_div_mul_left _ _ hQ.ne'
  · change coordinateEta (2 * h) (1 - (1 - Q * (1 - p.1)), Q ^ D h * p.2.2) = _
    rw [show 1 - (1 - Q * (1 - p.1)) = Q * (1 - p.1) by ring]
    exact coordinateEta_scale_h hh hh1 hQ (sub_pos.mpr hp)

/-- Band chart points `(R, (Z, T))`. -/
abbrev ChartPoint := ℝ × (ℝ × ℝ)

/-- `q` on a band chart point `(R, (Z, T))`. -/
@[expose] noncomputable def chartQ (h : ℝ) (p : ChartPoint) : ℝ :=
  coordinateQ (2 * h) (p.2.2, p.2.1)

/-- `η` on a band chart point. -/
@[expose] noncomputable def chartEta (h : ℝ) (p : ChartPoint) : ℝ :=
  coordinateEta (2 * h) (p.2.2, p.2.1)

/-- `X = (R²/2)/q` on a band chart point. -/
@[expose] noncomputable def chartX (h : ℝ) (p : ChartPoint) : ℝ :=
  coordinateX (2 * h) (p.1 ^ 2 / 2) (p.2.2, p.2.1)

/-- The profile coordinates `(X, η)` on a band chart point. -/
@[expose] noncomputable def chartInner (h : ℝ) (p : ChartPoint) : ℝ × ℝ :=
  (chartX h p, chartEta h p)

/-- Transition from the band of scale `Q` to the band of scale `Q'`. -/
noncomputable def chartTransition (h Q Q' : ℝ) (p : ChartPoint) : ChartPoint :=
  ((Q / Q') ^ (1 / 2 : ℝ) * p.1,
    ((Q / Q') ^ D h * p.2.1, (Q / Q') * p.2.2))

/-- Changing band multiplies `q` by `Q/Q'`. -/
theorem chartQ_transition {h Q Q' : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) (hQ' : 0 < Q') {p : ChartPoint} (hp : 0 < p.2.2) :
    chartQ h (chartTransition h Q Q' p) = (Q / Q') * chartQ h p :=
  coordinateQ_scale_h hh hh1 (div_pos hQ hQ') hp

/-- Changing band preserves `η`. -/
theorem chartEta_transition {h Q Q' : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) (hQ' : 0 < Q') {p : ChartPoint} (hp : 0 < p.2.2) :
    chartEta h (chartTransition h Q Q' p) = chartEta h p :=
  coordinateEta_scale_h hh hh1 (div_pos hQ hQ') hp

/-- Changing band preserves `X`. -/
theorem chartX_transition {h Q Q' : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) (hQ' : 0 < Q') {p : ChartPoint} (hp : 0 < p.2.2) :
    chartX h (chartTransition h Q Q' p) = chartX h p := by
  have hr : 0 < Q / Q' := div_pos hQ hQ'
  have hs : ((Q / Q') ^ (1 / 2 : ℝ) * p.1) ^ 2 / 2 =
      (Q / Q') * (p.1 ^ 2 / 2) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hr.le]
    norm_num
    ring
  change ((Q / Q') ^ (1 / 2 : ℝ) * p.1) ^ 2 / 2 /
    coordinateQ (2 * h) ((Q / Q') * p.2.2, (Q / Q') ^ D h * p.2.1) = _
  rw [hs, coordinateQ_scale_h hh hh1 hr hp]
  exact mul_div_mul_left _ _ hr.ne'

/-- Changing band preserves `(X, η)`. -/
theorem chartInner_transition {h Q Q' : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) (hQ' : 0 < Q') {p : ChartPoint} (hp : 0 < p.2.2) :
    chartInner h (chartTransition h Q Q' p) = chartInner h p :=
  Prod.ext (chartX_transition hh hh1 hQ hQ' hp) (chartEta_transition hh hh1 hQ hQ' hp)

end NavierStokes.SimilarityHomogeneity
