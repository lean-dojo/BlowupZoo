/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.LeiRen.LinearModel
import Questions.NavierStokes

/-!
# The cone speed above two and the sign condition of Leibovich and Stewartson

## Motivation

Question `perturbation` (Hou's first question) asks whether the fluid still blows up when the
force or the starting velocity is changed a little. A classical test for what a small change
does to a vortex is the sufficient condition of Leibovich and Stewartson for the instability of
a columnar vortex in the inviscid equations, the sign condition

`V Ω' (Ω' Γ' + W'²) < 0`.

At a fixed similarity scale and a fixed parameter `η` the leading profile of the construction is
a columnar vortex. Is the condition of the construction that the cone speed is above two the
same as this sign condition? Lei and Ren state that the two are equivalent for the columnar
model obtained by fixing the scale and `η`. This module proves the equivalence. Thought
experiment `perturb`.

## The idea

Fix a scale `q > 0`, an amplitude `c > 0` and `η`, and read the profile `(f, U)` as a columnar
vortex in the physical radius `r`, with `X = r²/(2q)`:

* azimuthal velocity `V(r) = c (r/√q) f(X, η)` (this is `c √(2X) f` for `r ≥ 0`),
* axial velocity `W(r) = c U(X, η)`,
* rotation rate (angular velocity) `Ω = (c/√q) f(X, η)`, which is `V/r` for `r ≠ 0`, and
  circulation `Γ = r V = (c/√q) r² f(X, η)`.

In the construction `c = q^(-(1/2+h))`; this is prose, not a statement of this file. The chain
rule gives the three radial derivatives, and the quantity of Leibovich and Stewartson becomes

`V Ω' (Ω' Γ' + W'²) = (c² r²/q²)² f ∂_X f (∂_X f (2f + 2X ∂_X f) + (∂_X U)²)`.

At a radius `r > 0` where `f > 0` and `∂_X f < 0` the product in front of the last bracket is
negative, so the quantity is negative exactly when the bracket is positive. The bracket divided
by `-f ∂_X f > 0` is the cone size minus two. The cone size `coneSize f U` of the default
library is the cone speed `κ` of Lei and Ren at such a point.

## Main results

* **definition** `NavierStokes.LeiRen.ColumnarVortex.criterion`: the quantity
  `V Ω' (Ω' Γ' + W'²)` of Leibovich and Stewartson, as a function of four real numbers. The four
  functions of `r` above are `azimuthal`, `axialVelocity`, `rotationRate` and `circulation`.
* **general lemma** `NavierStokes.LeiRen.ColumnarVortex.azimuthal_eq`,
  `NavierStokes.LeiRen.ColumnarVortex.rotationRate_eq`,
  `NavierStokes.LeiRen.ColumnarVortex.circulation_eq`: what the three definitions are in
  classical terms. For `q > 0` and `r ≥ 0` the azimuthal velocity is `c √(2X) f(X, η)` at
  `X = r²/(2q)`. For `r ≠ 0` the rotation rate is the azimuthal velocity over the radius. The
  circulation is the radius times the azimuthal velocity.
* **general lemma** `NavierStokes.LeiRen.ColumnarVortex.criterion_neg_iff`: let `q > 0`, `c > 0`,
  `r > 0`, let the slices `X ↦ f(X, η)` and `X ↦ U(X, η)` be differentiable at `X = r²/(2q)`, and
  let `f > 0` and `∂_X f < 0` there. Then `V Ω' (Ω' Γ' + W'²) < 0` at the radius `r` if and only if
  `coneSize f U (X, η) > 2`. This holds for every such pair of functions.
* **general lemma** `NavierStokes.LeiRen.ColumnarVortex.criterion_eq`: the identity displayed above,
  for `q > 0` and two slices that are differentiable at `X = r²/(2q)`.
* **family** `NavierStokes.LeiRen.ColumnarVortex.model_criterion_neg`: the linear model of the
  inner core satisfies the sign condition at its exit radius `r = √(8q/Λ)`, which is
  `X = 4/Λ`, for all `q > 0` and `c > 0`, at each `η` in `[-1, 1]` at which the hypotheses of
  the exit bound for the linear model hold: `0 < h ≤ 1/100`, `0 < j ≤ 1/20`, `Λ ≥ 500`,
  `j² Λ ≥ 1`, `0 < F₀(η)`, `F₀(η) Λ² ≤ 1`, and `P(η) ≤ -1`, `P'(η) ≤ 0` if `η` lies in
  `(-j/4, -j/5)`.

## Relations

* The cone size is `NavierStokes.NaturalEntrance.coneSize` of the default library.
  `NavierStokes.LeiRen.LinearModel.sq_p2_div_p1` writes its axial term as
  `(∂_X U)² / (-f ∂_X f)`.
* `criterion_neg_iff` follows from `criterion_eq`.
* `model_criterion_neg` is a corollary of the exit bound
  `NavierStokes.LeiRen.LinearModel.three_lt_coneSize_of_amplitude` through `criterion_neg_iff`.
  The signs `f > 0` and `∂_X f < 0` of the model are
  `NavierStokes.LeiRen.LinearModel.swirl_mem` and
  `NavierStokes.LeiRen.LinearModel.neg_partialY_swirl_mem`.
* No later module uses this one.

## What stays open

The statement is an equivalence between two sign conditions on a pair of functions at one
point, for every pair with the stated hypotheses: the frozen columnar model, with the
scale and `η` fixed. Only the sign condition of Leibovich and Stewartson is formalized. Their
instability theorem is not, and nothing is proved here about the stability or instability of the
constructed flow or of a perturbed flow.

## References

* S. Leibovich and K. Stewartson, *A sufficient condition for the instability of columnar
  vortices*, J. Fluid Mech. 126 (1983), 335–356.
* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*,
  arXiv:2609.35406v3, Section 3.4 (the cone conditions; the shear-strength condition is
  motivated there by the centrifugal instability of columnar vortices), and *Part II*,
  arXiv:2611.06869, Section 1.4 (the equivalence for the columnar model at a fixed scale and
  `η`).
-/

noncomputable section

namespace NavierStokes.LeiRen.ColumnarVortex

open NavierStokes.NaturalAxisBridge NavierStokes.NaturalEntrance

/-- The quantity `V Ω' (Ω' Γ' + W'²)` of Leibovich and Stewartson, whose negativity is their
criterion (this is not the Rayleigh discriminant), in terms of the azimuthal velocity `V` and
the radial derivatives of the rotation rate `Ω`, the circulation `Γ` and the axial velocity
`W` of a columnar vortex. -/
def criterion (V dΩ dΓ dW : ℝ) : ℝ := V * dΩ * (dΩ * dΓ + dW ^ 2)

/-- The azimuthal velocity `V(r) = c (r/√q) f(r²/(2q), η)` of the profile at scale `q`. -/
def azimuthal (c q : ℝ) (f : ℝ × ℝ → ℝ) (η r : ℝ) : ℝ :=
  c * (r / Real.sqrt q) * f (r ^ 2 / (2 * q), η)

/-- The axial velocity `W(r) = c U(r²/(2q), η)` of the profile at scale `q`. -/
def axialVelocity (c q : ℝ) (U : ℝ × ℝ → ℝ) (η r : ℝ) : ℝ := c * U (r ^ 2 / (2 * q), η)

/-- The rotation rate (angular velocity) `Ω(r) = (c/√q) f(r²/(2q), η)`. It is not
`NaturalEntrance.angularVelocity`, which is the azimuthal speed `√(2X) f` of the default
library. -/
def rotationRate (c q : ℝ) (f : ℝ × ℝ → ℝ) (η r : ℝ) : ℝ :=
  c / Real.sqrt q * f (r ^ 2 / (2 * q), η)

/-- The circulation `Γ(r) = (c/√q) r² f(r²/(2q), η)`. -/
def circulation (c q : ℝ) (f : ℝ × ℝ → ℝ) (η r : ℝ) : ℝ :=
  c / Real.sqrt q * r ^ 2 * f (r ^ 2 / (2 * q), η)

/-- For `r ≠ 0` the rotation rate is the azimuthal velocity over the radius. (The definition of
`rotationRate` also gives a value at `r = 0`.) No sign of `q` is assumed; for `q ≤ 0` both sides
are `0` by the conventions `√q = 0` and `x / 0 = 0`. -/
theorem rotationRate_eq (c q : ℝ) (f : ℝ × ℝ → ℝ) (η : ℝ) {r : ℝ} (hr : r ≠ 0) :
    rotationRate c q f η r = azimuthal c q f η r / r := by
  unfold rotationRate azimuthal
  field_simp

/-- The circulation is the radius times the azimuthal velocity. -/
theorem circulation_eq (c q : ℝ) (f : ℝ × ℝ → ℝ) (η r : ℝ) :
    circulation c q f η r = r * azimuthal c q f η r := by
  unfold circulation azimuthal
  ring

/-- The azimuthal velocity is `c √(2X) f(X, η)` at `X = r²/(2q)`, for `q > 0` and `r ≥ 0`. -/
theorem azimuthal_eq (c : ℝ) {q : ℝ} (hq : 0 < q) (f : ℝ × ℝ → ℝ) (η : ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    azimuthal c q f η r =
      c * Real.sqrt (2 * (r ^ 2 / (2 * q))) * f (r ^ 2 / (2 * q), η) := by
  have h1 : 2 * (r ^ 2 / (2 * q)) = (r / Real.sqrt q) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hq.le]
    field_simp
  have h2 : Real.sqrt (2 * (r ^ 2 / (2 * q))) = r / Real.sqrt q := by
    rw [h1]
    exact Real.sqrt_sq (div_nonneg hr (Real.sqrt_nonneg q))
  rw [h2]
  rfl

/-- The derivative of `r ↦ r²/(2q)` is `r/q`. -/
private theorem hasDerivAt_radius (q r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * q)) (r / q) r := by
  convert (hasDerivAt_pow 2 r).div_const (2 * q) using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

section Derivatives

variable {f U : ℝ × ℝ → ℝ} {c q η r : ℝ}

/-- The radial derivative of the rotation rate, if the slice `X ↦ f(X, η)` is differentiable at
`r²/(2q)`: `Ω' = (c/√q) ∂_X f · r/q`. -/
theorem hasDerivAt_rotationRate
    (hf : DifferentiableAt ℝ (fun Y : ℝ ↦ f (Y, η)) (r ^ 2 / (2 * q))) :
    HasDerivAt (rotationRate c q f η)
      (c / Real.sqrt q * (partialY f (r ^ 2 / (2 * q), η) * (r / q))) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ f (s ^ 2 / (2 * q), η))
      (partialY f (r ^ 2 / (2 * q), η) * (r / q)) r :=
    HasDerivAt.comp (h₂ := fun Y : ℝ ↦ f (Y, η)) (h := fun s : ℝ ↦ s ^ 2 / (2 * q)) r
      hf.hasDerivAt (hasDerivAt_radius q r)
  exact h1.const_mul (c / Real.sqrt q)

/-- The radial derivative of the circulation, if the slice `X ↦ f(X, η)` is differentiable at
`r²/(2q)`: `Γ' = (c/√q) (2 r f + r² ∂_X f · r/q)`. -/
theorem hasDerivAt_circulation
    (hf : DifferentiableAt ℝ (fun Y : ℝ ↦ f (Y, η)) (r ^ 2 / (2 * q))) :
    HasDerivAt (circulation c q f η)
      (c / Real.sqrt q * (2 * r * f (r ^ 2 / (2 * q), η) +
        r ^ 2 * (partialY f (r ^ 2 / (2 * q), η) * (r / q)))) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ f (s ^ 2 / (2 * q), η))
      (partialY f (r ^ 2 / (2 * q), η) * (r / q)) r :=
    HasDerivAt.comp (h₂ := fun Y : ℝ ↦ f (Y, η)) (h := fun s : ℝ ↦ s ^ 2 / (2 * q)) r
      hf.hasDerivAt (hasDerivAt_radius q r)
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h3 := (h2.mul h1).const_mul (c / Real.sqrt q)
  convert h3 using 1
  funext s
  simp only [circulation, Pi.mul_apply]
  ring

/-- The radial derivative of the axial velocity, if the slice `X ↦ U(X, η)` is differentiable at
`r²/(2q)`: `W' = c ∂_X U · r/q`. -/
theorem hasDerivAt_axialVelocity
    (hU : DifferentiableAt ℝ (fun Y : ℝ ↦ U (Y, η)) (r ^ 2 / (2 * q))) :
    HasDerivAt (axialVelocity c q U η) (c * (partialY U (r ^ 2 / (2 * q), η) * (r / q))) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ U (s ^ 2 / (2 * q), η))
      (partialY U (r ^ 2 / (2 * q), η) * (r / q)) r :=
    HasDerivAt.comp (h₂ := fun Y : ℝ ↦ U (Y, η)) (h := fun s : ℝ ↦ s ^ 2 / (2 * q)) r
      hU.hasDerivAt (hasDerivAt_radius q r)
  exact h1.const_mul c

/-- The Leibovich–Stewartson quantity of the profile's vortex at the radius `r`, in profile
variables: for `q > 0`, if the slices `X ↦ f(X, η)` and `X ↦ U(X, η)` are differentiable at
`X = r²/(2q)`, then
`V Ω' (Ω' Γ' + W'²) = (c² r²/q²)² f ∂_X f (∂_X f (2f + 2X ∂_X f) + (∂_X U)²)`.

Why it matters: the quantity of the vortex becomes a quantity of the profile at one point, with
a factor in front that is a square.
Proof idea: the chain rule gives `Ω'`, `Γ'` and `W'` (`hasDerivAt_rotationRate`,
`hasDerivAt_circulation`, `hasDerivAt_axialVelocity`); the rest is algebra with `(√q)² = q`. -/
theorem criterion_eq (hq : 0 < q)
    (hf : DifferentiableAt ℝ (fun Y : ℝ ↦ f (Y, η)) (r ^ 2 / (2 * q)))
    (hU : DifferentiableAt ℝ (fun Y : ℝ ↦ U (Y, η)) (r ^ 2 / (2 * q))) :
    criterion (azimuthal c q f η r) (deriv (rotationRate c q f η) r)
        (deriv (circulation c q f η) r) (deriv (axialVelocity c q U η) r) =
      (c ^ 2 * r ^ 2 / q ^ 2) ^ 2 * (f (r ^ 2 / (2 * q), η) * partialY f (r ^ 2 / (2 * q), η) *
        (partialY f (r ^ 2 / (2 * q), η) *
            (2 * f (r ^ 2 / (2 * q), η) +
              2 * (r ^ 2 / (2 * q)) * partialY f (r ^ 2 / (2 * q), η)) +
          partialY U (r ^ 2 / (2 * q), η) ^ 2)) := by
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hs0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  rw [(hasDerivAt_rotationRate hf).deriv, (hasDerivAt_circulation hf).deriv,
    (hasDerivAt_axialVelocity hU).deriv]
  unfold criterion azimuthal
  field_simp
  rw [show Real.sqrt q ^ 4 = (Real.sqrt q ^ 2) ^ 2 by ring, hs]

/-- **The cone speed above two and the sign condition of Leibovich and Stewartson.** Let `q > 0`,
`c > 0`, `r > 0`, let the slices `X ↦ f(X, η)` and `X ↦ U(X, η)` be differentiable at
`X = r²/(2q)`, and let `f > 0` and `∂_X f < 0` there. Then the vortex of the profile at scale `q`
and amplitude `c` satisfies `V Ω' (Ω' Γ' + W'²) < 0` at the radius `r` if and only if the cone
size of the profile at `X` exceeds `2`. The statement holds for every such pair of functions
`(f, U)`.

Why it matters: at such a point the cone condition of the construction is the sign condition
under which Leibovich and Stewartson prove the instability of a columnar vortex in the inviscid
equations. Their theorem is not formalized, so this is no statement about the stability of a
flow.
Proof idea: by `criterion_eq` the quantity is a positive factor times `f ∂_X f` times a
bracket. Here `f ∂_X f < 0`, and the bracket divided by `-f ∂_X f` is the cone size minus
two. -/
@[answers perturbation : lemma]
theorem criterion_neg_iff (hq : 0 < q) (hc : 0 < c) (hr : 0 < r)
    (hf : DifferentiableAt ℝ (fun Y : ℝ ↦ f (Y, η)) (r ^ 2 / (2 * q)))
    (hU : DifferentiableAt ℝ (fun Y : ℝ ↦ U (Y, η)) (r ^ 2 / (2 * q)))
    (hpos : 0 < f (r ^ 2 / (2 * q), η)) (hneg : partialY f (r ^ 2 / (2 * q), η) < 0) :
    criterion (azimuthal c q f η r) (deriv (rotationRate c q f η) r)
        (deriv (circulation c q f η) r) (deriv (axialVelocity c q U η) r) < 0 ↔
      2 < coneSize f U (r ^ 2 / (2 * q), η) := by
  have hX : 0 < r ^ 2 / (2 * q) := by positivity
  have hfac : 0 < (c ^ 2 * r ^ 2 / q ^ 2) ^ 2 := by positivity
  have hff : f (r ^ 2 / (2 * q), η) * partialY f (r ^ 2 / (2 * q), η) < 0 :=
    mul_neg_of_pos_of_neg hpos hneg
  have hden : 0 < -(f (r ^ 2 / (2 * q), η) * partialY f (r ^ 2 / (2 * q), η)) := by linarith
  -- the quantity of the vortex in profile variables
  rw [criterion_eq hq hf hU]
  -- the cone size is `-2X ∂_X f / f + (∂_X U)² / (-f ∂_X f)`
  have hcone : coneSize f U (r ^ 2 / (2 * q), η) =
      -2 * (r ^ 2 / (2 * q)) * partialY f (r ^ 2 / (2 * q), η) / f (r ^ 2 / (2 * q), η) +
        partialY U (r ^ 2 / (2 * q), η) ^ 2 /
          -(f (r ^ 2 / (2 * q), η) * partialY f (r ^ 2 / (2 * q), η)) := by
    unfold coneSize
    rw [LinearModel.sq_p2_div_p1 hX hpos.ne' hneg.ne]
    rfl
  rw [hcone]
  set F := f (r ^ 2 / (2 * q), η) with hF
  set F' := partialY f (r ^ 2 / (2 * q), η) with hF'
  set U' := partialY U (r ^ 2 / (2 * q), η) with hU'
  set X := r ^ 2 / (2 * q) with hXdef
  have hFne : F ≠ 0 := hpos.ne'
  have hF'ne : F' ≠ 0 := hneg.ne
  -- the cone size minus two is the bracket of the quantity divided by `-f ∂_X f`
  have hkey : -2 * X * F' / F + U' ^ 2 / -(F * F') - 2 =
      (F' * (2 * F + 2 * X * F') + U' ^ 2) / -(F * F') := by
    field_simp
    ring
  constructor
  -- if the quantity is negative, the bracket is positive, since `f ∂_X f < 0`
  · intro h
    have h1 : 0 < F' * (2 * F + 2 * X * F') + U' ^ 2 := by
      by_contra hc'
      have h2 : 0 ≤ F * F' * (F' * (2 * F + 2 * X * F') + U' ^ 2) :=
        mul_nonneg_of_nonpos_of_nonpos hff.le (le_of_not_gt hc')
      nlinarith [mul_nonneg hfac.le h2]
    have h3 : 0 < (F' * (2 * F + 2 * X * F') + U' ^ 2) / -(F * F') := div_pos h1 hden
    linarith
  -- if the cone size exceeds two, the bracket is positive and the quantity is negative
  · intro h
    have h1 : 0 < (F' * (2 * F + 2 * X * F') + U' ^ 2) / -(F * F') := by linarith
    have h2 : 0 < F' * (2 * F + 2 * X * F') + U' ^ 2 := by
      rwa [div_pos_iff_of_pos_right hden] at h1
    exact mul_neg_of_pos_of_neg hfac (mul_neg_of_neg_of_pos hff h2)

end Derivatives

/-- The linear model of the inner core satisfies the sign condition of Leibovich and Stewartson
at its exit radius. Let `η ∈ [-1, 1]` satisfy the hypotheses of the exit bound
`LinearModel.three_lt_coneSize_of_amplitude`: `NaturalAxisRange.Parameters h j`, `Λ ≥ 500`,
`j² Λ ≥ 1`, `F0 η > 0`, `F0 η Λ² ≤ 1`, and `P η ≤ -1`, `deriv P η ≤ 0` if `η` lies in
`(-j/4, -j/5)`. Then for every scale `q > 0` and amplitude `c > 0` the vortex of the model at the
physical radius `r = √(8q/Λ)`, which is `X = 4/Λ`, has `V Ω' (Ω' Γ' + W'²) < 0`. This is a
specialization of that exit bound through `criterion_neg_iff`.

Why it matters: the hypotheses of `criterion_neg_iff` hold for an explicit family of profiles,
and the linear model of the inner core is in the regime of the sign condition at its exit. It
is a statement about the linear model, not about the core of the construction.
Proof idea: at `r = √(8q/Λ)` one has `X = 4/Λ`. There the model is differentiable in `X` with
`f > 0` and `∂_X f < 0`, and its cone size exceeds `3`, so it exceeds `2`. -/
@[answers perturbation : family]
theorem model_criterion_neg {F0 : ℝ → ℝ} {h j Λ η c q : ℝ} {P : ℝ → ℝ}
    (p : NaturalAxisRange.Parameters h j) (hΛ : 500 ≤ Λ) (hΛj : 1 ≤ j ^ 2 * Λ)
    (hη : η ∈ Set.Icc (-1 : ℝ) 1) (hF0 : 0 < F0 η) (hF1 : F0 η * Λ ^ 2 ≤ 1)
    (hP : η ∈ Set.Ioo (-j / 4) (-j / 5) → P η ≤ -1 ∧ deriv P η ≤ 0)
    (hq : 0 < q) (hc : 0 < c) :
    criterion (azimuthal c q (LinearModel.swirl F0 h j Λ) η (Real.sqrt (8 * q / Λ)))
        (deriv (rotationRate c q (LinearModel.swirl F0 h j Λ) η) (Real.sqrt (8 * q / Λ)))
        (deriv (circulation c q (LinearModel.swirl F0 h j Λ) η) (Real.sqrt (8 * q / Λ)))
        (deriv (axialVelocity c q (LinearModel.axial h j P) η) (Real.sqrt (8 * q / Λ))) < 0 := by
  have hΛpos : 0 < Λ := by linarith
  have hr : 0 < Real.sqrt (8 * q / Λ) := Real.sqrt_pos.mpr (by positivity)
  -- the physical radius `r = √(8q/Λ)` is the exit point `X = 4/Λ`
  have hX : Real.sqrt (8 * q / Λ) ^ 2 / (2 * q) = 4 / Λ := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hX0 : 0 < 4 / Λ := by positivity
  have hXΛ : Λ * (4 / Λ) ≤ 41 / 10 := by
    rw [mul_div_cancel₀ _ hΛpos.ne']
    norm_num
  -- at the exit the model has `f > 0`, `∂_X f < 0` and cone size above `3`
  obtain ⟨hf0, -⟩ := LinearModel.swirl_mem p hΛ hX0.le hXΛ hη hF0
  obtain ⟨hd0, -⟩ := LinearModel.neg_partialY_swirl_mem p hΛ hX0.le hXΛ hη hF0
  obtain ⟨hr0, -⟩ := LinearModel.rate_mem p (show (0 : ℝ) ≤ Λ by linarith) hη
  have hcone := LinearModel.three_lt_coneSize_of_amplitude p hΛ hΛj hη hF0 hF1 hP
  -- the two slices of the model are differentiable in `X`
  have hfd : DifferentiableAt ℝ (fun Y : ℝ ↦ LinearModel.swirl F0 h j Λ (Y, η))
      (Real.sqrt (8 * q / Λ) ^ 2 / (2 * q)) :=
    (LinearModel.hasDerivAt_swirl F0 h j Λ _ η).differentiableAt
  have hUd : DifferentiableAt ℝ (fun Y : ℝ ↦ LinearModel.axial h j P (Y, η))
      (Real.sqrt (8 * q / Λ) ^ 2 / (2 * q)) :=
    (LinearModel.hasDerivAt_axial h j P _ η).differentiableAt
  -- the equivalence turns the sign condition into `coneSize > 2` at `X = 4/Λ`
  rw [criterion_neg_iff hq hc hr hfd hUd, hX]
  · linarith
  · rw [hX]
    linarith [div_pos hF0 (show (0 : ℝ) < 4 by norm_num)]
  · rw [hX]
    have h1 : 0 < F0 η * LinearModel.rate h j Λ η / 16 :=
      div_pos (mul_pos hF0 (by linarith)) (by norm_num)
    linarith

end NavierStokes.LeiRen.ColumnarVortex

end
