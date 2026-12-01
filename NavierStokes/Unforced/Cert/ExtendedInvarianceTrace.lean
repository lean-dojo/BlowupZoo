/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Invariance
public import NavierStokes.Unforced.Cert.ProductPairing
public import NavierStokes.Unforced.Cert.CoerciveModeDerivative

/-!
# The trace of a weak second derivative under a rotation

The defect holds the Laplacian of the profile as the trace of a weak second derivative, and we need
this trace under a rotation.
`Breakdown.Cert.Internal.ExtendedInvarianceTrace.secondDerivTrace_pushForward` gives
`tr H₁(y) = R tr H₀(R⁻¹ y)` for almost every `y`, when `H₀` and `H₁` are weak second derivatives of
a differentiable `W₀` and of `y ↦ R W₀(R⁻¹ y)`. It rests on
`Breakdown.Cert.Internal.ExtendedInvarianceTrace.bilin_trace_rot`: `Σⱼ H(R eⱼ, R eⱼ) = Σⱼ H(eⱼ, eⱼ)`
for a bilinear map `H` on `ℝ³` and a linear isometry `R`.
`NavierStokes.Unforced.Cert.ExtendedInvariance` applies the first to the profile.

## Motivation

The defect of an extended certificate contains the Laplacian of the approximate profile in the
form of the trace of a weak second derivative. To show that the defect has the symmetries of
the profile one has to know how this trace changes when the profile is rotated. This module
answers that. It serves the fixed point argument that leads from an extended certificate to a
weak profile (question `unforced`); the chains certificate and cell reach it.

## The idea

For a bilinear map `H` on `ℝ³` and a linear isometry `R`, the sum `Σⱼ H(R eⱼ, R eⱼ)` equals
`Σⱼ H(eⱼ, eⱼ)`: expand in coordinates and use `Σⱼ (R eⱼ)ₖ (R eⱼ)ₗ = δₖₗ`. Now let `W₀` be
differentiable with a weak second derivative `H₀`, and let `H₁` be a weak second derivative of
the rotated field `y ↦ R W₀(R⁻¹ y)`. Rotating the weak gradient of each column of `∇W₀` gives a
second weak gradient of the same function, and weak gradients are unique almost everywhere.
Taking the trace gives `tr H₁(y) = R tr H₀(R⁻¹ y)` for almost every `y`.

## Main results

* **general lemma** `Breakdown.Cert.Internal.ExtendedInvarianceTrace.secondDerivTrace_pushForward`:
  if `W₀` is differentiable, `H₀` is a weak derivative of the columns of `∇W₀`, and `H₁` is a weak
  derivative of the columns of `∇(pushForward R W₀)`, then
  `secondDerivTrace (H₁ y) = R (secondDerivTrace (H₀ (R⁻¹ y)))` for almost every `y`.
* **general lemma** `Breakdown.Cert.Internal.ExtendedInvarianceTrace.bilin_trace_rot`: for a
  continuous bilinear map `H` on `ℝ³` with values in a normed space and a linear isometry `R`,
  `Σⱼ H(R eⱼ, R eⱼ) = Σⱼ H(eⱼ, eⱼ)`.
* **general lemma** `Breakdown.Cert.Internal.ExtendedInvarianceTrace.trace_rot`: the same with
  values in `ℝ³`, where the right side is `secondDerivTrace H`.
* **general lemma** `Breakdown.Cert.Internal.ExtendedInvarianceTrace.sum_coord_rot_mul`:
  `Σⱼ (R eⱼ)ₖ (R eⱼ)ₗ` is `1` if `k = l` and `0` otherwise.

The other two public declarations are the coordinate identity `(R eⱼ)ₖ = (R⁻¹ eₖ)ⱼ` and the
expansion of a bilinear map in coordinates.

## Relations

The module uses the rotation of a weak gradient from
`NavierStokes.Unforced.Cert.CoerciveModeDerivative`, the uniqueness of weak gradients from
`NavierStokes.Unforced.Cert.ProductPairing` and coordinate lemmas of
`NavierStokes.Unforced.Cert.Invariance`. `NavierStokes.Unforced.Cert.ExtendedInvariance` applies
the main lemma to the profile of an extended certificate, and
`NavierStokes.Unforced.Cert.ExtendedInvarianceTest` uses `bilin_trace_rot`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

namespace Internal.ExtendedInvarianceTrace

open Internal.Invariance

theorem coord_rot_eq (R : Space ≃ₗᵢ[ℝ] Space) (j k : Fin 3) :
    (R (unitVector j)) k = (R.symm (unitVector k)) j := by
  have e1 : (R (unitVector j)) k = inner ℝ (unitVector k) (R (unitVector j)) := by
    simp [unitVector, EuclideanSpace.inner_single_left]
  have e2 : (R.symm (unitVector k)) j = inner ℝ (unitVector j) (R.symm (unitVector k)) := by
    simp [unitVector, EuclideanSpace.inner_single_left]
  rw [e1, e2, ← R.symm.inner_map_map (unitVector k) (R (unitVector j)),
    LinearIsometryEquiv.symm_apply_apply, real_inner_comm]

/-- For a linear isometry `R` of `ℝ³`, `Σⱼ (R eⱼ)ₖ (R eⱼ)ₗ` is `1` if `k = l` and `0` otherwise. -/
theorem sum_coord_rot_mul (R : Space ≃ₗᵢ[ℝ] Space) (k l : Fin 3) :
    ∑ j : Fin 3, (R (unitVector j)) k * (R (unitVector j)) l = if k = l then 1 else 0 := by
  simp only [coord_rot_eq R]
  rw [Breakdown.Freq.Internal.BilinRotate.inner_unit_sum R.symm (unitVector k) l]
  by_cases h : k = l
  · subst h; simp [unitVector]
  · simp [unitVector, h, Ne.symm h]

theorem bilin_expand {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : Space →L[ℝ] Space →L[ℝ] F) (x x' : Space) :
    H x x' = ∑ k : Fin 3, ∑ l : Fin 3, (x k * x' l) • H (unitVector k) (unitVector l) := by
  conv_lhs => rw [vec_expand x, vec_expand x']
  simp only [map_sum, map_smul, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

/-- For a continuous bilinear map `H` on `ℝ³` with values in a normed space and a linear isometry
`R`, `Σⱼ H(R eⱼ, R eⱼ) = Σⱼ H(eⱼ, eⱼ)`. -/
theorem bilin_trace_rot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : Space →L[ℝ] Space →L[ℝ] F) (R : Space ≃ₗᵢ[ℝ] Space) :
    ∑ j : Fin 3, H (R (unitVector j)) (R (unitVector j)) =
      ∑ j : Fin 3, H (unitVector j) (unitVector j) := by
  simp only [bilin_expand H (R _) (R _)]
  rw [Finset.sum_comm]
  have e : ∀ k : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
      ((R (unitVector j)) k * (R (unitVector j)) l) • H (unitVector k) (unitVector l) =
      H (unitVector k) (unitVector k) := by
    intro k
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_coord_rot_mul R k, ite_smul, one_smul, zero_smul]
    simp
  simp only [e]

/-- For a continuous bilinear map `H` on `ℝ³` with values in `ℝ³` and a linear isometry `R`,
`Σⱼ H(R eⱼ, R eⱼ) = secondDerivTrace H`. -/
theorem trace_rot (H : Space →L[ℝ] Space →L[ℝ] Space) (R : Space ≃ₗᵢ[ℝ] Space) :
    ∑ j : Fin 3, H (R (unitVector j)) (R (unitVector j)) = secondDerivTrace H :=
  bilin_trace_rot H R

/-- For almost every `y`, `secondDerivTrace (H₁ y) = R (secondDerivTrace (H₀ (R⁻¹ y)))`, for weak
second derivatives `H₀`, `H₁` of `W₀` and `pushForward R W₀`. Precisely, `R` is a linear isometry of
`ℝ³`, `W₀` is differentiable, `H₀` is a weak derivative of the columns of `∇W₀`, and `H₁` is a weak
derivative of the columns of `∇(pushForward R W₀)`. -/
theorem secondDerivTrace_pushForward {W0 : Space → Space}
    {H0 H1 : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (R : Space ≃ₗᵢ[ℝ] Space)
    (hW : Differentiable ℝ W0)
    (h0 : ∀ j : Fin 3, IsWeakGradient (fun y => fderiv ℝ W0 y (unitVector j))
      (fun y => (H0 y).flip (unitVector j)))
    (h1 : ∀ j : Fin 3, IsWeakGradient (fun y => fderiv ℝ (pushForward R W0) y (unitVector j))
      (fun y => (H1 y).flip (unitVector j))) :
    ∀ᵐ y, secondDerivTrace (H1 y) = R (secondDerivTrace (H0 (R.symm y))) := by
  let Rc : Space →L[ℝ] Space := R.toContinuousLinearEquiv.toContinuousLinearMap
  let Rs : Space →L[ℝ] Space := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hj : ∀ j : Fin 3, ∀ᵐ y, H1 y (unitVector j) (unitVector j) =
      R (H0 (R.symm y) (R.symm (unitVector j)) (R.symm (unitVector j))) := by
    intro j
    have hc := Coercive.ModeDerivative.Internal.weakGradient_column_apply h0 (R.symm (unitVector j))
    have hr := Coercive.ModeDerivative.Internal.weakGradient_rotate hc R.symm
      (f' := fun y => fderiv ℝ (pushForward R W0) y (unitVector j))
      (g' := fun y => Rc.comp (((H0 (R.symm y)).flip (R.symm (unitVector j))).comp Rs))
      (fun y => by rw [fderiv_pushForward_apply R hW]; simp)
      (fun y u => by simp [Rc, Rs])
    filter_upwards [weakGradient_unique (h1 j) hr] with y hy
    have := congrArg (fun L : Space →L[ℝ] Space => L (unitVector j)) hy
    simpa [Rc, Rs] using this
  filter_upwards [ae_all_iff.2 hj] with y hy
  rw [← trace_rot (H0 (R.symm y)) R.symm]
  simp only [secondDerivTrace, hy, map_sum]

end Internal.ExtendedInvarianceTrace

end Breakdown.Cert
