/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.SelfSimilar.Liouville
import NavierStokes.SelfSimilar.Residual
import Mathlib.Tactic.Module
import PDE.Elliptic.Classical.Harmonic.BoundaryUniquenessAtInfinity
import Questions.NavierStokes

/-!
# Exact self-similar solutions with exponents other than Leray's

## Motivation

Which exact self-similar blowups does the Navier–Stokes momentum equation without force allow?
This is a part of question `zoom` (Hou's fifth question) and of the thought experiment `zoom`
of the site (zoom into the singular point). For a pair `u = field α β U`,
`p = field (2 * α) β P` with a speed exponent `α > 0`, a viscosity `ν > 0`, zero residual and a
`C²` velocity profile that tends to zero at infinity: only `U = 0`, unless `α = β = 1/2`, the
exponents of Leray. For `β > 0` the same holds when the pair has this form and zero residual on
a cylinder around the singular point only and the velocity is bounded on one sphere in the
cylinder, uniformly in time. In particular, in this class, a speed exponent `1/2 + h` with
`h ≠ 0`, `h > -1/2`, and the length exponent `1/2` are not possible without a force. The
hypothesis at infinity cannot be dropped: `zoomSolution_strainField` of `Strain.lean` is an
exact solution with the exponents `1/2 + h`, `1/2 - h` and an affine profile.

## The idea

Put `τ = 1 - t` and `y = τ^(-β) • x`. The residual of the pair is a sum of three powers of `τ`
with vectors that depend on `y` only:

`τ^(-(α + 1)) • A + τ^(-(2α + β)) • B + τ^(-(α + 2β)) • C`, with
`A = α • U y + β • DU(y) y` (time derivative), `B = DU(y) (U y) + ∇P(y)` (Euler), and
`C = -ν • ΔU(y)` (viscosity).

At the zoom points `(1 - τ, τ^β • y)` the variable `y` is fixed and `τ` runs through an
interval, and different powers of `τ` are independent. So the residual vanishes there if and
only if, for each value of the exponent, the vectors with that exponent add up to zero:

* `β = 1/2`, `α ≠ 1/2`: `A + C = 0` and `B = 0`;
* `α + β = 1`, `β ≠ 1/2` (the scaling of the Euler equations): `A + B = 0` and `C = 0`;
* `α = β ≠ 1/2`: `A = 0` and `B + C = 0`;
* the three exponents different: `A = 0`, `B = 0` and `C = 0`;
* `α = β = 1/2`: `A + B + C = 0`, the momentum equation of Leray's profile system, the only
  case with one equation.

In each case but the last, one of the equations is linear and has only the zero solution in
the class of the statement. `A + C = 0` is the drift-diffusion eigen-equation; for `α > 0` and
`ν ≥ 0` a solution that tends to zero at infinity, or is bounded, is zero by the maximum
principle. `A = 0` says that `σ ↦ exp (α σ) • U (exp (β σ) • y)` is constant; for `α > 0`,
`β > 0` it tends to zero as `σ → -∞`, so `U = 0`, and for `α = β ≠ 0` the map
`s ↦ s • U (s • y)` is constant and zero at `s = 0`. `C = 0` with `ν ≠ 0` says that `U` is
harmonic, and a harmonic map that tends to zero at infinity is zero.

The hypothesis that all these statements use is a zero residual at the zoom points
`(1 - τ, τ^β • y)` for small `τ > 0`, for every `y` (`ZoomSolution`). A pair with zero residual
for `T < t < 1` and all `x`, with `T < 1`, has it, and for `β > 0` so has a pair that is
self-similar and has zero residual on a cylinder `T < t < 1`, `‖x‖ < ρ` only (`T < 1`,
`ρ > 0`).

## Main results

The velocity profile is a map `U` of `ℝ³`, the pressure profile a function `P` on `ℝ³`, and
the pressure is self-similar with the exponents `2 * α`, `β`. The statements are about the
momentum equation; no condition on the divergence is used.

* **definition** `NavierStokes.SelfSimilar.ZoomSolution`: the pair `field α β U`,
  `field (2 * α) β P` has zero residual at the zoom points `(1 - τ, τ^β • y)` of every `y`,
  for all small `τ > 0`.
* **all** `NavierStokes.SelfSimilar.eq_zero_of_residual_eq_zero`: for every pair that is
  self-similar on a cylinder (`T < 1`, `ρ > 0`) with length exponent `1/2` and speed exponent
  `α > 0`, `α ≠ 1/2`, and every `ν ≥ 0`: if the residual vanishes on the cylinder, the profile
  is `C²` and the speed is at most `M (1 - t)^(-α)` on the cylinder, the profile is zero.
* **all** `NavierStokes.SelfSimilar.eq_zero_of_residual_eq_zero_of_tendsto`: the same for a
  profile that tends to zero at infinity, in place of the rate.
* **all** `NavierStokes.SelfSimilar.eq_zero_of_residual_eq_zero_of_bounded`: the same for a
  bounded profile, in place of the rate.
* **all** `NavierStokes.SelfSimilar.residual_eq_zero_iff_of_distinct`: for `β ≠ 1/2`,
  `α + β ≠ 1`, `α ≠ β`, every `ν`, every `C²` velocity profile and every pressure profile, the
  residual vanishes for `T < t < 1` (`T < 1`) and all `x` if and only if
  `α • U y + β • DU(y) y = 0`, `eulerDefect U P y = 0` and `ν • ΔU(y) = 0` at every `y`.
* **all** `NavierStokes.SelfSimilar.residual_eq_zero_iff_of_add_eq_one`: for `α + β = 1`,
  `β ≠ 1/2`, the same with the equations `α • U y + β • DU(y) y + eulerDefect U P y = 0` and
  `ν • ΔU(y) = 0`.
* **all** `NavierStokes.SelfSimilar.residual_eq_zero_iff_of_eq`: for `α = β ≠ 1/2`, the same
  with the equations `α • (U y + DU(y) y) = 0` and `eulerDefect U P y - ν • ΔU(y) = 0`.
* **general lemma** `NavierStokes.SelfSimilar.eq_zero_of_smul_add_smul_fderiv_eq_zero`: a
  differentiable map between real normed spaces with `α • U y + β • DU(y) y = 0` at every point,
  `α > 0` and `β > 0`, is zero.
* **general lemma** `NavierStokes.SelfSimilar.eq_zero_of_laplacian_eq_zero`: a `C²` map on a
  Euclidean space of positive dimension that is harmonic and tends to zero at infinity is zero.
* **all** `NavierStokes.SelfSimilar.ZoomSolution.eq_zero`: for `ν > 0`, `α > 0`, exponents
  other than `α = β = 1/2` and a `C²` velocity profile that tends to zero at infinity: a
  `ZoomSolution` has `U = 0`.
* **all** `NavierStokes.SelfSimilar.profile_eq_zero`: for `ν > 0`, `α > 0`, exponents other
  than `α = β = 1/2`, `T < 1`, every `C²` velocity profile `U` that tends to zero at infinity
  and every pressure profile `P`: if the pair `field α β U`, `field (2 * α) β P` has zero
  residual for `T < t < 1` and all `x`, then `U = 0`.
* **all** `NavierStokes.SelfSimilar.SelfSimilarOn.profile_eq_zero`: the same, with `β > 0`,
  for a pair that is self-similar and has zero residual on a cylinder `T < t < 1`, `‖x‖ < ρ`
  (`T < 1`, `ρ > 0`).
* **all** `NavierStokes.SelfSimilar.SelfSimilarOn.profile_eq_zero_of_bounded_on_sphere`: for
  `ν > 0`, `α > 0`, `β > 0`, exponents other than `α = β = 1/2`, and every pair that is
  self-similar on a cylinder with a `C²` velocity profile: if the residual vanishes on the
  cylinder and `‖u (t, x)‖ ≤ M` on one sphere `‖x‖ = r₀`, `0 < r₀ < ρ`, for `T < t < 1`, the
  profile is zero. No decay of the profile is assumed.
* **one example** `NavierStokes.SelfSimilar.zoomSolution_zero`: the zero profiles are an
  instance of `ZoomSolution`. A nonzero instance, with an affine velocity profile, is
  `zoomSolution_strainField` of `NavierStokes/SelfSimilar/Strain.lean`.

## Relations

* Uses `residual_field`, `defects_eq_zero_of_residual_eq_zero`,
  `SelfSimilarOn.residual_eq_zero_iff` and `SelfSimilarOn.residual_eq` of
  `NavierStokes/SelfSimilar/Residual.lean`; `Liouville.eq_zero_of_drift_eigen_vector`,
  `Liouville.eq_zero_of_drift_eigen_vector_of_bounded`,
  `Liouville.eq_zero_of_drift_eigen_of_rate` and `Liouville.tendsto_profile_cocompact` of
  `NavierStokes/SelfSimilar/Liouville.lean`; `field`, `cylinder`, `SelfSimilarOn`,
  `exists_forall_mem_cylinder`, `isOpen_cylinder` and `eq_zero_of_rpow_smul_add_eq_zero` of
  `NavierStokes/SelfSimilar/Basic.lean`; and
  `LaplacianEquation.IsHarmonicPDE.eq_zero_on_closure_of_boundary_zero_of_tendsto_zero` of
  LeanPDE.
* Inside the file: `profile_eq_zero` and `SelfSimilarOn.profile_eq_zero` are corollaries of
  `ZoomSolution.eq_zero` (through `zoomSolution_of_forall` and `SelfSimilarOn.zoomSolution`),
  and `SelfSimilarOn.profile_eq_zero_of_bounded_on_sphere` is a corollary of
  `SelfSimilarOn.profile_eq_zero`. `ZoomSolution.eq_zero` joins the four cases
  `ZoomSolution.eq_zero_of_half`, `ZoomSolution.eq_zero_of_add_eq_one`,
  `ZoomSolution.eq_zero_of_eq` and `ZoomSolution.eq_zero_of_distinct`; each of them uses the
  equations of its case (`ZoomSolution.equations_of_half`,
  `ZoomSolution.equations_of_add_eq_one`, `ZoomSolution.equations_of_eq`,
  `ZoomSolution.equations_of_distinct`) and one linear lemma. For `α = β` with `α ≠ 0` and
  `α ≠ 1/2`, and for three different exponents with `α > 0` and `β ≥ 0`
  (`ZoomSolution.eq_zero_of_distinct_of_nonneg`), no decay of the profile is assumed.
* Supporting lemmas: `eq_zero_of_rpow_smul_add_add_eq_zero` (in every real normed space three
  different powers are independent near zero), `forall_zoom_iff` (every point before the
  singular time is a zoom point), `residual_field_zoom` (the residual at the time `1 - τ` and
  the point `τ^β • y`, for all exponents and every profile that is `C²` at the point),
  `eq_zero_of_add_fderiv_eq_zero` (the case `α = β = 1` of
  `eq_zero_of_smul_add_smul_fderiv_eq_zero`), `eqOn_zero_of_residual_eq_zero` and
  `SelfSimilarOn.eq_zero_of_profile_eq_zero` (a zero profile gives a zero velocity on the
  set).
* `profile_eq_zero`, `SelfSimilarOn.profile_eq_zero` and
  `SelfSimilarOn.profile_eq_zero_of_bounded_on_sphere` imply that a nonzero exact self-similar
  solution of the momentum equation without force in their classes has the exponents of Leray.
  They say nothing about the forced blowup of `NavierStokes`: its named velocity has no exact
  self-similar form on any cylinder, and they do not show that its force cannot be removed.
* `NavierStokes/SelfSimilar/Strain.lean` uses `ZoomSolution` for its instance
  `zoomSolution_strainField`, which shows that `profile_eq_zero` needs its hypothesis at
  infinity.

## What stays open

* The exponents of Leray, `α = β = 1/2`. There one nonlinear momentum equation remains. Nečas,
  Růžička and Šverák and Tsai exclude nonzero divergence-free solutions of the full Leray system
  in their classes. Their theorems are not formalized, and they do not cover this equation alone.
* Profiles that do not tend to zero at infinity, in the cases where the file assumes decay:
  `β = 1/2` (bounded profiles are covered on a cylinder), the scaling of the Euler equations
  (nonzero ones exist: `zoomSolution_strainField`), and three different exponents with `β < 0`.
* Pairs that are self-similar on a cylinder with `β ≤ 0`.
* Weak solutions: the profile is `C²` and the equations hold at every point.
* The form of the pressure: it is self-similar with the exponents `2 * α` and `β`.
* Forms with different length exponents in different directions.
-/

noncomputable section

open Filter
open NavierStokes.ProblemStatement (Space VelocityField PressureField)
open NavierStokesR3.ProblemStatement (navierStokesResidual)
open scoped Laplacian Topology

namespace NavierStokes.SelfSimilar

/-! ## A zero profile -/

/-- A field that is self-similar on a set with a profile that is zero vanishes on the set. The
spaces are real normed spaces. -/
theorem SelfSimilarOn.eq_zero_of_profile_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ × E → F} {α β : ℝ}
    {U : E → F} {S : Set (ℝ × E)} (hu : SelfSimilarOn u α β U S) (hU : U = 0) {z : ℝ × E}
    (hz : z ∈ S) : u z = 0 := by
  rw [hu hz, hU, field, Pi.zero_apply, smul_zero]

/-! ## Length exponent `1/2`, speed exponent other than `1/2`, on a cylinder -/

/-- **No nonzero self-similar solution with length exponent `1/2` and speed exponent `α > 0`
other than `1/2`, at the self-similar rate.** Let the velocity `u` and the pressure `p` be
self-similar on the cylinder `T < t < 1`, `‖x‖ < ρ` (`T < 1`, `ρ > 0`): `u` with exponents `α`,
`1/2` and a `C²` profile `U`, and `p` with exponents `2 * α`, `1/2` and a profile `P`. Let
`α > 0`, `α ≠ 1/2` and `ν ≥ 0`. If the Navier–Stokes residual of `(u, p)` at viscosity `ν`
vanishes on the cylinder and `‖u (t, x)‖ ≤ M * (1 - t)^(-α)` there, then `U = 0`.

This is the case of a speed exponent `1/2 + h`, `h ≠ 0`, `h > -1/2`, with the parabolic length:
under these hypotheses, without a force only the zero profile has this form and this rate.
Proof: the residual is a sum of two different powers of `1 - t`, so
both coefficients vanish (`SelfSimilarOn.residual_eq_zero_iff`); one of them is the
drift-diffusion eigen-equation, whose bounded solutions are zero by the maximum principle
(`Liouville.eq_zero_of_drift_eigen_of_rate`). -/
theorem eq_zero_of_residual_eq_zero {u : VelocityField} {p : PressureField} {α T ρ ν M : ℝ}
    {U : Space → Space} {P : Space → ℝ} (hu : SelfSimilarOn u α (1 / 2) U (cylinder T ρ))
    (hp : SelfSimilarOn p (2 * α) (1 / 2) P (cylinder T ρ)) (hα : α ≠ 1 / 2) (hα0 : 0 < α)
    (hν : 0 ≤ ν) (hT : T < 1) (hρ : 0 < ρ) (hU : ContDiff ℝ 2 U)
    (hres : ∀ t : ℝ, T < t → t < 1 → ∀ x : Space, ‖x‖ < ρ → navierStokesResidual ν u p t x = 0)
    (hM : ∀ (t : ℝ) (x : Space), T < t → t < 1 → ‖x‖ < ρ → ‖u (t, x)‖ ≤ M * (1 - t) ^ (-α)) :
    U = 0 := by
  have h := (hu.residual_eq_zero_iff hp ν hα hT hρ hU).1 hres
  exact Liouville.eq_zero_of_drift_eigen_of_rate hU hν hα0 (by norm_num) hρ hT (fun y ↦ (h y).1)
    (fun t x h1 h2 h3 ↦ hu (mem_cylinder.2 ⟨h1, h2, h3⟩)) hM

/-- Under the hypotheses of `eq_zero_of_residual_eq_zero` the velocity vanishes on the
cylinder: `u (t, x) = 0` for `T < t < 1` and `‖x‖ < ρ`. -/
theorem eqOn_zero_of_residual_eq_zero {u : VelocityField} {p : PressureField} {α T ρ ν M : ℝ}
    {U : Space → Space} {P : Space → ℝ} (hu : SelfSimilarOn u α (1 / 2) U (cylinder T ρ))
    (hp : SelfSimilarOn p (2 * α) (1 / 2) P (cylinder T ρ)) (hα : α ≠ 1 / 2) (hα0 : 0 < α)
    (hν : 0 ≤ ν) (hT : T < 1) (hρ : 0 < ρ) (hU : ContDiff ℝ 2 U)
    (hres : ∀ t : ℝ, T < t → t < 1 → ∀ x : Space, ‖x‖ < ρ → navierStokesResidual ν u p t x = 0)
    (hM : ∀ (t : ℝ) (x : Space), T < t → t < 1 → ‖x‖ < ρ → ‖u (t, x)‖ ≤ M * (1 - t) ^ (-α)) :
    ∀ t : ℝ, T < t → t < 1 → ∀ x : Space, ‖x‖ < ρ → u (t, x) = 0 :=
  fun _ hTt ht _ hx ↦ hu.eq_zero_of_profile_eq_zero
    (eq_zero_of_residual_eq_zero hu hp hα hα0 hν hT hρ hU hres hM) (mem_cylinder.2 ⟨hTt, ht, hx⟩)

/-- **The same for a profile that tends to zero at infinity.** Let `u`, `p` be self-similar on
the cylinder `T < t < 1`, `‖x‖ < ρ` (`T < 1`, `ρ > 0`) with exponents `α`, `1/2` and `2 * α`,
`1/2` and profiles `U` (of class `C²`) and `P`, with `α > 0`, `α ≠ 1/2`, `ν ≥ 0`. If the residual
of `(u, p)` vanishes on the cylinder and `U` tends to zero at infinity, then `U = 0`.

Why it matters: it asks for the decay of the profile and for no rate of the field.
Proof: as for `eq_zero_of_residual_eq_zero`, with `Liouville.eq_zero_of_drift_eigen_vector`. -/
theorem eq_zero_of_residual_eq_zero_of_tendsto {u : VelocityField} {p : PressureField}
    {α T ρ ν : ℝ} {U : Space → Space} {P : Space → ℝ}
    (hu : SelfSimilarOn u α (1 / 2) U (cylinder T ρ))
    (hp : SelfSimilarOn p (2 * α) (1 / 2) P (cylinder T ρ)) (hα : α ≠ 1 / 2) (hα0 : 0 < α)
    (hν : 0 ≤ ν) (hT : T < 1) (hρ : 0 < ρ) (hU : ContDiff ℝ 2 U)
    (hres : ∀ t : ℝ, T < t → t < 1 → ∀ x : Space, ‖x‖ < ρ → navierStokesResidual ν u p t x = 0)
    (hlim : Tendsto U (cocompact Space) (𝓝 0)) : U = 0 :=
  Liouville.eq_zero_of_drift_eigen_vector hU hν hα0 hlim
    fun y ↦ ((hu.residual_eq_zero_iff hp ν hα hT hρ hU).1 hres y).1

/-- **The same for a bounded profile.** Let `u`, `p` be self-similar on the cylinder
`T < t < 1`, `‖x‖ < ρ` (`T < 1`, `ρ > 0`) with exponents `α`, `1/2` and `2 * α`, `1/2` and
profiles `U` (of class `C²`) and `P`, with `α > 0`, `α ≠ 1/2`, `ν ≥ 0`. If the residual of
`(u, p)` vanishes on the cylinder and `U` is bounded, then `U = 0`.

Why it matters: a bounded profile is enough, because the drift `y / 2` of the equation does
not point inward.
Proof: as for `eq_zero_of_residual_eq_zero`, with
`Liouville.eq_zero_of_drift_eigen_vector_of_bounded`. -/
theorem eq_zero_of_residual_eq_zero_of_bounded {u : VelocityField} {p : PressureField}
    {α T ρ ν : ℝ} {U : Space → Space} {P : Space → ℝ}
    (hu : SelfSimilarOn u α (1 / 2) U (cylinder T ρ))
    (hp : SelfSimilarOn p (2 * α) (1 / 2) P (cylinder T ρ)) (hα : α ≠ 1 / 2) (hα0 : 0 < α)
    (hν : 0 ≤ ν) (hT : T < 1) (hρ : 0 < ρ) (hU : ContDiff ℝ 2 U)
    (hres : ∀ t : ℝ, T < t → t < 1 → ∀ x : Space, ‖x‖ < ρ → navierStokesResidual ν u p t x = 0)
    (hbdd : ∃ C, ∀ y, ‖U y‖ ≤ C) : U = 0 :=
  Liouville.eq_zero_of_drift_eigen_vector_of_bounded hU hν hα0 (by norm_num) hbdd
    fun y ↦ ((hu.residual_eq_zero_iff hp ν hα hT hρ hU).1 hres y).1

/-! ## Three powers of the remaining time -/

/-- **Three different powers are independent near zero.** If
`τ^p • a + τ^q • b + τ^r • c = 0` for every `0 < τ < δ`, with `p`, `q`, `r` pairwise different
and `δ > 0`, then `a = 0`, `b = 0` and `c = 0`. Proof: the relation at `τ / 2` minus `(1/2)^r`
times the relation at `τ` is a relation between the two powers `p` and `q`. -/
theorem eq_zero_of_rpow_smul_add_add_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {p q r δ : ℝ} {a b c : F} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hδ : 0 < δ) (h : ∀ τ : ℝ, 0 < τ → τ < δ → τ ^ p • a + τ ^ q • b + τ ^ r • c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hk : ∀ s t : ℝ, s ≠ t → (1 / 2 : ℝ) ^ s - (1 / 2 : ℝ) ^ t ≠ 0 := fun s t hst ↦
    sub_ne_zero.2 fun he ↦ hst ((Real.rpow_right_inj (by norm_num) (by norm_num)).1 he)
  have hab : ((1 / 2 : ℝ) ^ p - (1 / 2 : ℝ) ^ r) • a = 0 ∧
      ((1 / 2 : ℝ) ^ q - (1 / 2 : ℝ) ^ r) • b = 0 := by
    refine eq_zero_of_rpow_smul_add_eq_zero hpq hδ fun τ hτ hτδ ↦ ?_
    have h1 := h τ hτ hτδ
    have h2 := h (τ * (1 / 2)) (by positivity) (by linarith)
    have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    rw [Real.mul_rpow hτ.le h0, Real.mul_rpow hτ.le h0, Real.mul_rpow hτ.le h0] at h2
    have key : τ ^ p • (((1 / 2 : ℝ) ^ p - (1 / 2 : ℝ) ^ r) • a) +
        τ ^ q • (((1 / 2 : ℝ) ^ q - (1 / 2 : ℝ) ^ r) • b) =
        ((τ ^ p * (1 / 2 : ℝ) ^ p) • a + (τ ^ q * (1 / 2 : ℝ) ^ q) • b +
          (τ ^ r * (1 / 2 : ℝ) ^ r) • c) -
          (1 / 2 : ℝ) ^ r • (τ ^ p • a + τ ^ q • b + τ ^ r • c) := by
      module
    rw [key, h1, h2, smul_zero, sub_zero]
  have ha : a = 0 := (smul_eq_zero.1 hab.1).resolve_left (hk p r hpr)
  have hb : b = 0 := (smul_eq_zero.1 hab.2).resolve_left (hk q r hqr)
  have h1 := h (δ / 2) (by positivity) (by linarith)
  rw [ha, hb, smul_zero, smul_zero, zero_add, zero_add] at h1
  exact ⟨ha, hb, (smul_eq_zero.1 h1).resolve_left (Real.rpow_pos_of_pos (by positivity) r).ne'⟩

/-! ## The residual at the zoom points, for all exponents -/

/-- **Every point before the singular time is a zoom point.** For every real `β`, a statement
holds at every `(t, x)` with `T < t < 1` if and only if it holds at every `(1 - τ, τ^β • y)`
with `0 < τ < 1 - T`. -/
theorem forall_zoom_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (β : ℝ) {T : ℝ}
    {p : ℝ → E → Prop} :
    (∀ t : ℝ, T < t → t < 1 → ∀ x : E, p t x) ↔
      ∀ y : E, ∀ τ : ℝ, 0 < τ → τ < 1 - T → p (1 - τ) (τ ^ β • y) := by
  constructor
  · exact fun h y τ hτ hτT ↦ h (1 - τ) (by linarith) (by linarith) _
  · intro h t hTt ht x
    have hτ : 0 < 1 - t := sub_pos.2 ht
    have h1 := h ((1 - t) ^ (-β) • x) (1 - t) hτ (by linarith)
    rwa [sub_sub_cancel, smul_smul, ← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero,
      one_smul] at h1

/-- **The residual at a zoom point, for all exponents.** Let `ν`, `α`, `β` be real, `τ > 0`,
`y` a point, and let the velocity profile `U` be `C²` at `y`. For every pressure profile `P`,
the residual of `field α β U` and `field (2 * α) β P` at the time `1 - τ` and the point
`τ^β • y` is

`τ^(-(α + 1)) • (α • U y + β • DU(y) y) + τ^(-(2α + β)) • eulerDefect U P y`
`+ τ^(-(α + 2β)) • -(ν • ΔU(y))`.

This is `residual_field` in the variables `(τ, y)` of the profile: three powers of `τ` with
vectors that do not depend on `τ`. -/
theorem residual_field_zoom (ν α β : ℝ) {U : Space → Space} (P : Space → ℝ) {τ : ℝ}
    (hτ : 0 < τ) {y : Space} (hU : ContDiffAt ℝ 2 U y) :
    navierStokesResidual ν (field α β U) (field (2 * α) β P) (1 - τ) (τ ^ β • y) =
      τ ^ (-(α + 1)) • (α • U y + β • fderiv ℝ U y y) +
        τ ^ (-(2 * α + β)) • eulerDefect U P y + τ ^ (-(α + 2 * β)) • -(ν • Δ U y) := by
  have hy : (1 - (1 - τ)) ^ (-β) • τ ^ β • y = y := by
    rw [sub_sub_cancel, smul_smul, ← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero, one_smul]
  rw [residual_field ν α β P (sub_lt_self 1 hτ) (τ ^ β • y) (by rwa [hy]), hy, sub_sub_cancel,
    eulerDefect]
  module

/-! ## Pairs that solve the equations at the zoom points -/

/-- The pair `field α β U`, `field (2 * α) β P` *solves the equations at the zoom points*, at
the viscosity `ν`: for every point `y` there is `δ > 0` such that the Navier–Stokes residual of
the pair vanishes at the time `1 - τ` and the point `τ^β • y` for every `0 < τ < δ`. A pair with
zero residual for `T < t < 1` and all `x`, where `T < 1`, has this property
(`zoomSolution_of_forall`), and so has, for `β > 0`, the pair of profiles of a pair that is
self-similar and has zero residual on a cylinder `T < t < 1`, `‖x‖ < ρ` with `T < 1` and
`ρ > 0` (`SelfSimilarOn.zoomSolution`). No uniform `δ`, no regularity and no condition on the
divergence are part of the definition. -/
def ZoomSolution (ν α β : ℝ) (U : Space → Space) (P : Space → ℝ) : Prop :=
  ∀ y : Space, ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ → τ < δ →
    navierStokesResidual ν (field α β U) (field (2 * α) β P) (1 - τ) (τ ^ β • y) = 0

/-- A pair `field α β U`, `field (2 * α) β P` with zero Navier–Stokes residual at every
`(t, x)` with `T < t < 1`, where `T < 1`, solves the equations at the zoom points. -/
theorem zoomSolution_of_forall {ν α β : ℝ} {U : Space → Space} {P : Space → ℝ} {T : ℝ}
    (hT : T < 1)
    (hres : ∀ t : ℝ, T < t → t < 1 → ∀ x : Space,
      navierStokesResidual ν (field α β U) (field (2 * α) β P) t x = 0) :
    ZoomSolution ν α β U P :=
  fun _ ↦ ⟨1 - T, sub_pos.2 hT, fun τ _ _ ↦ hres (1 - τ) (by linarith) (by linarith) _⟩

/-- **A solution that is self-similar on a cylinder gives a solution at the zoom points.** Let
the velocity `u` and the pressure `p` be self-similar on the cylinder `T < t < 1`, `‖x‖ < ρ`
(`T < 1`, `ρ > 0`), with exponents `α`, `β` and `2 * α`, `β`, where `β > 0`, and profiles `U`,
`P`. If the Navier–Stokes residual of `(u, p)` at viscosity `ν` vanishes on the cylinder, the
pair `field α β U`, `field (2 * α) β P` solves the equations at the zoom points. Proof: for
`β > 0` the points `(1 - τ, τ^β • y)` lie in the cylinder for small `τ`, and the residual
depends on the pair near the point only. -/
theorem SelfSimilarOn.zoomSolution {u : VelocityField} {p : PressureField} {α β T ρ ν : ℝ}
    {U : Space → Space} {P : Space → ℝ} (hu : SelfSimilarOn u α β U (cylinder T ρ))
    (hp : SelfSimilarOn p (2 * α) β P (cylinder T ρ)) (hβ : 0 < β) (hT : T < 1) (hρ : 0 < ρ)
    (hres : ∀ t : ℝ, T < t → t < 1 → ∀ x : Space, ‖x‖ < ρ → navierStokesResidual ν u p t x = 0) :
    ZoomSolution ν α β U P := by
  intro y
  obtain ⟨δ, hδ, hmem⟩ := exists_forall_mem_cylinder hβ hT hρ y
  refine ⟨δ, hδ, fun τ hτ hτδ ↦ ?_⟩
  have hz := hmem τ hτ hτδ
  obtain ⟨hTt, ht, hx⟩ := mem_cylinder.1 hz
  rw [← hu.residual_eq hp ν ((isOpen_cylinder T ρ).mem_nhds hz)]
  exact hres _ hTt ht _ hx

/-! ## The equations of the profile, case by case -/

/-- **Length exponent `1/2`, speed exponent other than `1/2`: two equations.** If the pair
`field α (1/2) U`, `field (2 * α) (1/2) P` solves the equations at the zoom points, `α ≠ 1/2`
and `U` is `C²`, then `driftDefect ν α (1/2) U y = 0` and `eulerDefect U P y = 0` at every
`y`. -/
theorem ZoomSolution.equations_of_half {ν α : ℝ} {U : Space → Space} {P : Space → ℝ}
    (h : ZoomSolution ν α (1 / 2) U P) (hα : α ≠ 1 / 2) (hU : ContDiff ℝ 2 U) (y : Space) :
    driftDefect ν α (1 / 2) U y = 0 ∧ eulerDefect U P y = 0 := by
  obtain ⟨δ, hδ, hz⟩ := h y
  exact defects_eq_zero_of_residual_eq_zero ν hα P hU.contDiffAt hδ hz

/-- **Three different exponents: three equations.** If the pair `field α β U`,
`field (2 * α) β P` solves the equations at the zoom points, `β ≠ 1/2`, `α + β ≠ 1`, `α ≠ β`
(the powers `α + 1`, `2α + β`, `α + 2β` are pairwise different) and `U` is `C²`, then
`α • U y + β • DU(y) y = 0`, `eulerDefect U P y = 0` and `ν • ΔU(y) = 0` at every `y`. Proof:
`residual_field_zoom` and the independence of three powers. -/
theorem ZoomSolution.equations_of_distinct {ν α β : ℝ} {U : Space → Space} {P : Space → ℝ}
    (h : ZoomSolution ν α β U P) (hβ : β ≠ 1 / 2) (hαβ : α + β ≠ 1) (hne : α ≠ β)
    (hU : ContDiff ℝ 2 U) (y : Space) :
    α • U y + β • fderiv ℝ U y y = 0 ∧ eulerDefect U P y = 0 ∧ ν • Δ U y = 0 := by
  obtain ⟨δ, hδ, hz⟩ := h y
  have h3 := eq_zero_of_rpow_smul_add_add_eq_zero (p := -(α + 1)) (q := -(2 * α + β))
    (r := -(α + 2 * β)) (fun he ↦ hαβ (by linarith)) (fun he ↦ hβ (by linarith))
    (fun he ↦ hne (by linarith)) hδ fun τ hτ hτδ ↦ by
      rw [← residual_field_zoom ν α β P hτ hU.contDiffAt]
      exact hz τ hτ hτδ
  exact ⟨h3.1, h3.2.1, neg_eq_zero.1 h3.2.2⟩

/-- **The scaling of the Euler equations: two equations.** If the pair `field α β U`,
`field (2 * α) β P` solves the equations at the zoom points, `α + β = 1`, `β ≠ 1/2` and `U` is
`C²`, then `α • U y + β • DU(y) y + eulerDefect U P y = 0` and `ν • ΔU(y) = 0` at every `y`.
Proof: for `α + β = 1` the powers `α + 1` and `2α + β` agree and differ from `α + 2β`. -/
theorem ZoomSolution.equations_of_add_eq_one {ν α β : ℝ} {U : Space → Space} {P : Space → ℝ}
    (h : ZoomSolution ν α β U P) (hαβ : α + β = 1) (hβ : β ≠ 1 / 2) (hU : ContDiff ℝ 2 U)
    (y : Space) :
    α • U y + β • fderiv ℝ U y y + eulerDefect U P y = 0 ∧ ν • Δ U y = 0 := by
  obtain ⟨δ, hδ, hz⟩ := h y
  have hq : -(2 * α + β) = -(α + 1) := by linarith
  have h2 := eq_zero_of_rpow_smul_add_eq_zero (p := -(α + 1)) (q := -(α + 2 * β))
    (a := α • U y + β • fderiv ℝ U y y + eulerDefect U P y) (b := -(ν • Δ U y))
    (fun he ↦ hβ (by linarith)) hδ fun τ hτ hτδ ↦ by
      have e := residual_field_zoom ν α β P hτ (y := y) hU.contDiffAt
      rw [hq, ← smul_add] at e
      rw [← e]
      exact hz τ hτ hτδ
  exact ⟨h2.1, neg_eq_zero.1 h2.2⟩

/-- **Equal exponents other than `1/2`: two equations.** If the pair `field α α U`,
`field (2 * α) α P` solves the equations at the zoom points, `α ≠ 1/2` and `U` is `C²`, then
`α • (U y + DU(y) y) = 0` and `eulerDefect U P y - ν • ΔU(y) = 0` at every `y`. Proof: for
`α = β` the powers `2α + β` and `α + 2β` agree and differ from `α + 1`. -/
theorem ZoomSolution.equations_of_eq {ν α : ℝ} {U : Space → Space} {P : Space → ℝ}
    (h : ZoomSolution ν α α U P) (hα : α ≠ 1 / 2) (hU : ContDiff ℝ 2 U) (y : Space) :
    α • (U y + fderiv ℝ U y y) = 0 ∧ eulerDefect U P y - ν • Δ U y = 0 := by
  obtain ⟨δ, hδ, hz⟩ := h y
  have hq : -(α + 2 * α) = -(2 * α + α) := by ring
  refine eq_zero_of_rpow_smul_add_eq_zero (p := -(α + 1)) (q := -(2 * α + α))
    (fun he ↦ hα (by linarith)) hδ fun τ hτ hτδ ↦ ?_
  have e := residual_field_zoom ν α α P hτ (y := y) hU.contDiffAt
  rw [hq, add_assoc, ← smul_add, ← smul_add, ← sub_eq_add_neg] at e
  rw [← e]
  exact hz τ hτ hτδ

/-- **Three different exponents: the equivalence.** Let `β ≠ 1/2`, `α + β ≠ 1`, `α ≠ β`,
`T < 1`, and let the velocity profile `U` be `C²`. For every pressure profile `P` and every
`ν`, the pair `field α β U`, `field (2 * α) β P` has zero Navier–Stokes residual at every
`(t, x)` with `T < t < 1` if and only if, at every `y`, `α • U y + β • DU(y) y = 0`,
`eulerDefect U P y = 0` and `ν • ΔU(y) = 0`.

So for generic exponents the profile is homogeneous of degree `-α/β` along rays when `β ≠ 0`
(for `β = 0` the first equation is `α • U y = 0` with `α ≠ 0`, so `U = 0`), a stationary
solution of the Euler momentum equation, and harmonic if `ν ≠ 0`. Proof:
`ZoomSolution.equations_of_distinct` in one direction, `residual_field_zoom` at every point in
the other. -/
theorem residual_eq_zero_iff_of_distinct (ν : ℝ) {α β : ℝ} (hβ : β ≠ 1 / 2) (hαβ : α + β ≠ 1)
    (hne : α ≠ β) {U : Space → Space} (P : Space → ℝ) {T : ℝ} (hT : T < 1)
    (hU : ContDiff ℝ 2 U) :
    (∀ t : ℝ, T < t → t < 1 → ∀ x : Space,
      navierStokesResidual ν (field α β U) (field (2 * α) β P) t x = 0) ↔
      ∀ y : Space, α • U y + β • fderiv ℝ U y y = 0 ∧ eulerDefect U P y = 0 ∧
        ν • Δ U y = 0 := by
  refine ⟨fun h ↦ (zoomSolution_of_forall hT h).equations_of_distinct hβ hαβ hne hU,
    fun h ↦ (forall_zoom_iff β).2 fun y τ hτ _ ↦ ?_⟩
  rw [residual_field_zoom ν α β P hτ hU.contDiffAt, (h y).1, (h y).2.1, (h y).2.2, neg_zero,
    smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- **The scaling of the Euler equations: the equivalence.** Let `α + β = 1`, `β ≠ 1/2`,
`T < 1`, and let the velocity profile `U` be `C²`. For every pressure profile `P` and every
`ν`, the pair `field α β U`, `field (2 * α) β P` has zero Navier–Stokes residual at every
`(t, x)` with `T < t < 1` if and only if, at every `y`,
`α • U y + β • DU(y) y + eulerDefect U P y = 0` and `ν • ΔU(y) = 0`.

The first equation is the profile equation of a self-similar solution of the Euler momentum
equation. So such a solution solves the Navier–Stokes momentum equation with `ν ≠ 0` only if
its profile is harmonic. Proof: `ZoomSolution.equations_of_add_eq_one` in one direction,
`residual_field_zoom` at every point in the other. -/
theorem residual_eq_zero_iff_of_add_eq_one (ν : ℝ) {α β : ℝ} (hαβ : α + β = 1)
    (hβ : β ≠ 1 / 2) {U : Space → Space} (P : Space → ℝ) {T : ℝ} (hT : T < 1)
    (hU : ContDiff ℝ 2 U) :
    (∀ t : ℝ, T < t → t < 1 → ∀ x : Space,
      navierStokesResidual ν (field α β U) (field (2 * α) β P) t x = 0) ↔
      ∀ y : Space, α • U y + β • fderiv ℝ U y y + eulerDefect U P y = 0 ∧
        ν • Δ U y = 0 := by
  have hq : -(2 * α + β) = -(α + 1) := by linarith
  refine ⟨fun h ↦ (zoomSolution_of_forall hT h).equations_of_add_eq_one hαβ hβ hU,
    fun h ↦ (forall_zoom_iff β).2 fun y τ hτ _ ↦ ?_⟩
  rw [residual_field_zoom ν α β P hτ hU.contDiffAt, hq, ← smul_add, (h y).1, (h y).2, neg_zero,
    smul_zero, smul_zero, add_zero]

/-- **Equal exponents other than `1/2`: the equivalence.** Let `α ≠ 1/2`, `T < 1`, and let
the velocity profile `U` be `C²`. For every pressure profile `P` and every `ν`, the pair
`field α α U`, `field (2 * α) α P` has zero Navier–Stokes residual at every `(t, x)` with
`T < t < 1` if and only if, at every `y`, `α • (U y + DU(y) y) = 0` and
`eulerDefect U P y - ν • ΔU(y) = 0`.

The second equation says that the profile is a stationary solution of the Navier–Stokes
momentum equation; the first one, for `α ≠ 0`, that it is homogeneous of degree `-1`. Proof:
`ZoomSolution.equations_of_eq` in one direction, `residual_field_zoom` at every point in the
other. -/
theorem residual_eq_zero_iff_of_eq (ν : ℝ) {α : ℝ} (hα : α ≠ 1 / 2) {U : Space → Space}
    (P : Space → ℝ) {T : ℝ} (hT : T < 1) (hU : ContDiff ℝ 2 U) :
    (∀ t : ℝ, T < t → t < 1 → ∀ x : Space,
      navierStokesResidual ν (field α α U) (field (2 * α) α P) t x = 0) ↔
      ∀ y : Space, α • (U y + fderiv ℝ U y y) = 0 ∧ eulerDefect U P y - ν • Δ U y = 0 := by
  have hq : -(α + 2 * α) = -(2 * α + α) := by ring
  refine ⟨fun h ↦ (zoomSolution_of_forall hT h).equations_of_eq hα hU,
    fun h ↦ (forall_zoom_iff α).2 fun y τ hτ _ ↦ ?_⟩
  rw [residual_field_zoom ν α α P hτ hU.contDiffAt, hq, add_assoc, ← smul_add, ← smul_add,
    ← sub_eq_add_neg, (h y).1, (h y).2, smul_zero, smul_zero, add_zero]

/-! ## Two linear equations with the zero solution only -/

/-- **A map with `α • U y + β • DU(y) y = 0` everywhere, `α > 0` and `β > 0`, is zero.** Let
`U` be a differentiable map between real normed spaces and let `α > 0`, `β > 0`. If
`α • U y + β • DU(y) y = 0` at every point `y`, then `U = 0`. No decay of `U` is assumed.

Why it matters: this is the equation of the profile that separates when the power of the time
derivative differs from the other two; for `α > 0` and `β > 0` it has the zero solution only.
Proof: the derivative of `σ ↦ exp (α σ) • U (exp (β σ) • y)` is zero, so the map is constant,
equal to `U y`; and it tends to `0 • U 0 = 0` as `σ → -∞`. -/
theorem eq_zero_of_smul_add_smul_fderiv_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : E → F}
    (hU : Differentiable ℝ U) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : ∀ y, α • U y + β • fderiv ℝ U y y = 0) : U = 0 := by
  funext y
  have hd : ∀ σ : ℝ,
      HasDerivAt (fun σ : ℝ ↦ Real.exp (α * σ) • U (Real.exp (β * σ) • y)) 0 σ := fun σ ↦ by
    have h1 : HasDerivAt (fun σ : ℝ ↦ Real.exp (α * σ)) (Real.exp (α * σ) * (α * 1)) σ :=
      ((hasDerivAt_id' σ).const_mul α).exp
    have h2 : HasDerivAt (fun σ : ℝ ↦ Real.exp (β * σ) • y)
        ((Real.exp (β * σ) * (β * 1)) • y) σ :=
      (((hasDerivAt_id' σ).const_mul β).exp).smul_const y
    have h3 : HasDerivAt (fun σ : ℝ ↦ U (Real.exp (β * σ) • y))
        (fderiv ℝ U (Real.exp (β * σ) • y) ((Real.exp (β * σ) * (β * 1)) • y)) σ :=
      (hU _).hasFDerivAt.comp_hasDerivAt σ h2
    have h4 : HasDerivAt (fun σ : ℝ ↦ Real.exp (α * σ) • U (Real.exp (β * σ) • y))
        (Real.exp (α * σ) •
            fderiv ℝ U (Real.exp (β * σ) • y) ((Real.exp (β * σ) * (β * 1)) • y) +
          (Real.exp (α * σ) * (α * 1)) • U (Real.exp (β * σ) • y)) σ := h1.smul h3
    have e : Real.exp (α * σ) •
          fderiv ℝ U (Real.exp (β * σ) • y) ((Real.exp (β * σ) * (β * 1)) • y) +
        (Real.exp (α * σ) * (α * 1)) • U (Real.exp (β * σ) • y) = 0 := by
      rw [mul_one, mul_one, mul_comm (Real.exp (β * σ)) β, mul_smul, map_smul, mul_smul,
        ← smul_add, add_comm, h (Real.exp (β * σ) • y), smul_zero]
    rwa [e] at h4
  have hconst : ∀ σ : ℝ, Real.exp (α * σ) • U (Real.exp (β * σ) • y) = U y := fun σ ↦ by
    have hc := is_const_of_deriv_eq_zero
      (f := fun σ : ℝ ↦ Real.exp (α * σ) • U (Real.exp (β * σ) • y))
      (fun σ ↦ (hd σ).differentiableAt) (fun σ ↦ (hd σ).deriv) σ 0
    simpa using hc
  have hlim : Tendsto (fun σ : ℝ ↦ Real.exp (α * σ) • U (Real.exp (β * σ) • y)) atBot
      (𝓝 ((0 : ℝ) • U ((0 : ℝ) • y))) := by
    have ha : Tendsto (fun σ : ℝ ↦ Real.exp (α * σ)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hα)
    have hb : Tendsto (fun σ : ℝ ↦ Real.exp (β * σ)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hβ)
    exact ha.smul ((hU.continuous.tendsto _).comp (hb.smul_const y))
  have h0 : Tendsto (fun _ : ℝ ↦ U y) atBot (𝓝 ((0 : ℝ) • U ((0 : ℝ) • y))) :=
    hlim.congr hconst
  rw [zero_smul] at h0
  exact tendsto_nhds_unique tendsto_const_nhds h0

/-- **A map with `U y + DU(y) y = 0` everywhere is zero.** Let `U` be a differentiable map
between real normed spaces. If `U y + DU(y) y = 0` at every point `y`, then `U = 0`. It is the
case `α = β = 1` of `eq_zero_of_smul_add_smul_fderiv_eq_zero`. -/
theorem eq_zero_of_add_fderiv_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : E → F} (hU : Differentiable ℝ U)
    (h : ∀ y, U y + fderiv ℝ U y y = 0) : U = 0 :=
  eq_zero_of_smul_add_smul_fderiv_eq_zero hU one_pos one_pos fun y ↦ by
    rw [one_smul, one_smul]
    exact h y

/-- **A harmonic map that tends to zero at infinity is zero.** Let `U` be a `C²` map from a
Euclidean space of positive dimension to a real normed space. If `ΔU(y) = 0` at every `y` and
`U` tends to zero at infinity (along the complements of compact sets), then `U = 0`.

Why it matters: this is the equation of the profile that separates when the power of the
viscous term differs from the other two and `ν ≠ 0`.
Proof: every continuous linear functional of `U` is a harmonic function that tends to zero at
infinity, which is zero by the maximum principle on large balls (LeanPDE). -/
theorem eq_zero_of_laplacian_eq_zero {n : ℕ} [Fact (0 < n)] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : EuclideanSpace ℝ (Fin n) → F} (hU : ContDiff ℝ 2 U)
    (hΔ : ∀ y, Δ U y = 0) (hlim : Tendsto U (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)) :
    U = 0 := by
  funext y
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l ↦ ?_
  have hφ : ContDiff ℝ 2 (l ∘ U) := l.contDiff.comp hU
  have hharm : LaplacianEquation.IsHarmonicPDE n (l ∘ U) Set.univ :=
    ⟨hφ.contDiffOn, fun x _ ↦ by
      rw [hφ.contDiffAt.coordinate_laplacian_eq_laplacian,
        hU.contDiffAt.laplacian_CLM_comp_left, Function.comp_apply, hΔ x, map_zero]⟩
  have hlim' : Tendsto (l ∘ U) (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
    simpa using (l.continuous.tendsto 0).comp hlim
  exact hharm.eq_zero_on_closure_of_boundary_zero_of_tendsto_zero isOpen_univ
    hφ.continuous.continuousOn (by simp) hlim' y (by simp)

/-! ## The profile is zero, case by case -/

/-- **Length exponent `1/2`, speed exponent `α > 0` other than `1/2`.** Let `α > 0`,
`α ≠ 1/2`, `ν ≥ 0`, and let `U` be a `C²` velocity profile that tends to zero at infinity. If
the pair `field α (1/2) U`, `field (2 * α) (1/2) P` solves the equations at the zoom points,
then `U = 0`. Proof: `ZoomSolution.equations_of_half` and
`Liouville.eq_zero_of_drift_eigen_vector`. -/
theorem ZoomSolution.eq_zero_of_half {ν α : ℝ} {U : Space → Space} {P : Space → ℝ}
    (h : ZoomSolution ν α (1 / 2) U P) (hν : 0 ≤ ν) (hα0 : 0 < α) (hα : α ≠ 1 / 2)
    (hU : ContDiff ℝ 2 U) (hlim : Tendsto U (cocompact Space) (𝓝 0)) : U = 0 :=
  Liouville.eq_zero_of_drift_eigen_vector hU hν hα0 hlim fun y ↦ (h.equations_of_half hα hU y).1

/-- **The scaling of the Euler equations with a viscosity.** Let `α + β = 1`, `β ≠ 1/2`,
`ν ≠ 0`, and let `U` be a `C²` velocity profile that tends to zero at infinity. If the pair
`field α β U`, `field (2 * α) β P` solves the equations at the zoom points, then `U = 0`.
Proof: the profile is harmonic by `ZoomSolution.equations_of_add_eq_one`. -/
theorem ZoomSolution.eq_zero_of_add_eq_one {ν α β : ℝ} {U : Space → Space} {P : Space → ℝ}
    (h : ZoomSolution ν α β U P) (hν : ν ≠ 0) (hαβ : α + β = 1) (hβ : β ≠ 1 / 2)
    (hU : ContDiff ℝ 2 U) (hlim : Tendsto U (cocompact Space) (𝓝 0)) : U = 0 :=
  eq_zero_of_laplacian_eq_zero hU
    (fun y ↦ (smul_eq_zero.1 (h.equations_of_add_eq_one hαβ hβ hU y).2).resolve_left hν) hlim

/-- **Equal exponents other than `1/2` and `0`.** Let `α ≠ 1/2`, `α ≠ 0`, and let `U` be a
`C²` velocity profile. If the pair `field α α U`, `field (2 * α) α P` solves the equations at
the zoom points, for some real `ν`, then `U = 0`. No decay of the profile is assumed. Proof:
`ZoomSolution.equations_of_eq` and `eq_zero_of_add_fderiv_eq_zero`. -/
theorem ZoomSolution.eq_zero_of_eq {ν α : ℝ} {U : Space → Space} {P : Space → ℝ}
    (h : ZoomSolution ν α α U P) (hα : α ≠ 1 / 2) (hα0 : α ≠ 0) (hU : ContDiff ℝ 2 U) :
    U = 0 :=
  eq_zero_of_add_fderiv_eq_zero (hU.differentiable (by norm_num)) fun y ↦
    (smul_eq_zero.1 (h.equations_of_eq hα hU y).1).resolve_left hα0

/-- **Three different exponents, speed exponent `α > 0`.** Let `β ≠ 1/2`, `α + β ≠ 1`,
`α ≠ β`, `α > 0`, and let `U` be a `C²` velocity profile that tends to zero at infinity. If the
pair `field α β U`, `field (2 * α) β P` solves the equations at the zoom points, for some real
`ν`, then `U = 0`. Proof: by `ZoomSolution.equations_of_distinct` the profile solves
`α • U y + β • DU(y) y = 0`, the drift-diffusion eigen-equation without diffusion, and
`Liouville.eq_zero_of_drift_eigen_vector` applies with the viscosity `0`. -/
theorem ZoomSolution.eq_zero_of_distinct {ν α β : ℝ} {U : Space → Space} {P : Space → ℝ}
    (h : ZoomSolution ν α β U P) (hβ : β ≠ 1 / 2) (hαβ : α + β ≠ 1) (hne : α ≠ β)
    (hα0 : 0 < α) (hU : ContDiff ℝ 2 U) (hlim : Tendsto U (cocompact Space) (𝓝 0)) : U = 0 :=
  Liouville.eq_zero_of_drift_eigen_vector (ν := 0) (β := β) hU le_rfl hα0 hlim fun y ↦ by
    rw [zero_smul, sub_zero]
    exact (h.equations_of_distinct hβ hαβ hne hU y).1

/-- **Three different exponents, `α > 0` and `β ≥ 0`: no decay is needed.** Let `β ≠ 1/2`,
`α + β ≠ 1`, `α ≠ β`, `α > 0`, `β ≥ 0`, and let `U` be a `C²` velocity profile. If the pair
`field α β U`, `field (2 * α) β P` solves the equations at the zoom points, for some real `ν`,
then `U = 0`. Proof: the profile solves `α • U y + β • DU(y) y = 0`; for `β = 0` this is
`α • U y = 0`, and for `β > 0` it is `eq_zero_of_smul_add_smul_fderiv_eq_zero`. -/
theorem ZoomSolution.eq_zero_of_distinct_of_nonneg {ν α β : ℝ} {U : Space → Space}
    {P : Space → ℝ} (h : ZoomSolution ν α β U P) (hβ : β ≠ 1 / 2) (hαβ : α + β ≠ 1)
    (hne : α ≠ β) (hα0 : 0 < α) (hβ0 : 0 ≤ β) (hU : ContDiff ℝ 2 U) : U = 0 := by
  rcases hβ0.eq_or_lt with hβ0 | hβ0
  · funext y
    have hy := (h.equations_of_distinct hβ hαβ hne hU y).1
    rw [← hβ0, zero_smul, add_zero] at hy
    exact (smul_eq_zero.1 hy).resolve_left hα0.ne'
  · exact eq_zero_of_smul_add_smul_fderiv_eq_zero (hU.differentiable (by norm_num)) hα0 hβ0
      fun y ↦ (h.equations_of_distinct hβ hαβ hne hU y).1

/-! ## All exponents but Leray's -/

/-- **All exponents but Leray's, at the zoom points.** Let `ν > 0`, `α > 0`, let `α`, `β` be
real exponents other than `α = β = 1/2`, and let `U` be a `C²` velocity profile that tends to
zero at infinity. If the pair `field α β U`, `field (2 * α) β P` solves the equations at the
zoom points, then `U = 0`. This is the common core of `profile_eq_zero` (zero residual at all
points) and `SelfSimilarOn.profile_eq_zero` (on a cylinder). Proof: the four cases `β = 1/2`,
`α + β = 1`, `α = β` and three different powers. -/
theorem ZoomSolution.eq_zero {ν α β : ℝ} {U : Space → Space} {P : Space → ℝ}
    (h : ZoomSolution ν α β U P) (hν : 0 < ν) (hα0 : 0 < α) (hne : α ≠ 1 / 2 ∨ β ≠ 1 / 2)
    (hU : ContDiff ℝ 2 U) (hlim : Tendsto U (cocompact Space) (𝓝 0)) : U = 0 := by
  by_cases hβ : β = 1 / 2
  · subst hβ
    exact h.eq_zero_of_half hν.le hα0 (hne.resolve_right (by simp)) hU hlim
  by_cases hαβ : α + β = 1
  · exact h.eq_zero_of_add_eq_one hν.ne' hαβ hβ hU hlim
  by_cases hab : α = β
  · subst hab
    exact h.eq_zero_of_eq hβ hα0.ne' hU
  · exact h.eq_zero_of_distinct hβ hαβ hab hα0 hU hlim

/-- **Off Leray's exponents, a decaying `C²` profile with zero momentum residual is zero, for
positive viscosity and positive speed exponent.** Let
`ν > 0`, `α > 0`, and let `α`, `β` be real exponents other than `α = β = 1/2`. Let `T < 1` and
let `U` be a `C²` velocity profile that tends to zero at infinity. If, for some pressure
profile `P`, the pair `field α β U`, `field (2 * α) β P` has zero Navier–Stokes residual at
every `(t, x)` with `T < t < 1`, then `U = 0`. The residual is that of the momentum equation;
no condition on the divergence of the velocity is used.

Why it matters: in this class (`ν > 0`, `α > 0`, a decaying `C²` velocity profile, the pressure
self-similar with the exponents `2 * α`, `β`) the momentum equation without force allows a
nonzero exact self-similar solution only with the exponents `α = β = 1/2`. The
hypotheses are not minimal in every case: for `α = β` neither the decay nor `ν > 0` is used.
Idea of the proof: the residual is a sum of three powers of `1 - t` with coefficients that
depend on the self-similar variable only; whenever two of the powers differ, one linear
equation separates, and its solutions in this class are zero (`ZoomSolution.eq_zero`). -/
@[answers zoom : all]
theorem profile_eq_zero {ν α β : ℝ} (hν : 0 < ν) (hα0 : 0 < α) (hne : α ≠ 1 / 2 ∨ β ≠ 1 / 2)
    {U : Space → Space} (P : Space → ℝ) {T : ℝ} (hT : T < 1) (hU : ContDiff ℝ 2 U)
    (hlim : Tendsto U (cocompact Space) (𝓝 0))
    (hres : ∀ t : ℝ, T < t → t < 1 → ∀ x : Space,
      navierStokesResidual ν (field α β U) (field (2 * α) β P) t x = 0) : U = 0 :=
  (zoomSolution_of_forall hT hres).eq_zero hν hα0 hne hU hlim

/-- **The same on a cylinder.** Let `ν > 0`, `α > 0`, `β > 0`, with exponents other than
`α = β = 1/2`, and let the velocity `u` and the pressure `p` be self-similar on the cylinder
`T < t < 1`, `‖x‖ < ρ` (`T < 1`, `ρ > 0`): `u` with exponents `α`, `β` and a `C²` profile `U`
that tends to zero at infinity, and `p` with exponents `2 * α`, `β` and a profile `P`. If the
Navier–Stokes residual of `(u, p)` at viscosity `ν` vanishes on the cylinder, then `U = 0`, and
so `u = 0` on the cylinder (`SelfSimilarOn.eq_zero_of_profile_eq_zero`).

This is the form for a blowup that is self-similar near the singular point only. Proof:
`SelfSimilarOn.zoomSolution` and `ZoomSolution.eq_zero`. -/
theorem SelfSimilarOn.profile_eq_zero {u : VelocityField} {p : PressureField}
    {α β T ρ ν : ℝ} {U : Space → Space} {P : Space → ℝ}
    (hu : SelfSimilarOn u α β U (cylinder T ρ)) (hp : SelfSimilarOn p (2 * α) β P (cylinder T ρ))
    (hν : 0 < ν) (hα0 : 0 < α) (hβ0 : 0 < β) (hne : α ≠ 1 / 2 ∨ β ≠ 1 / 2) (hT : T < 1)
    (hρ : 0 < ρ) (hU : ContDiff ℝ 2 U) (hlim : Tendsto U (cocompact Space) (𝓝 0))
    (hres : ∀ t : ℝ, T < t → t < 1 → ∀ x : Space, ‖x‖ < ρ → navierStokesResidual ν u p t x = 0) :
    U = 0 :=
  (hu.zoomSolution hp hβ0 hT hρ hres).eq_zero hν hα0 hne hU hlim

/-- **On a cylinder, off Leray's exponents: bounded on one sphere gives the zero profile.** Let
`ν > 0`, `α > 0`, `β > 0`, with exponents other than `α = β = 1/2`, and let the velocity `u`
and the pressure `p` be self-similar on the cylinder `T < t < 1`, `‖x‖ < ρ` (`T < 1`, `ρ > 0`):
`u` with exponents `α`, `β` and a `C²` profile `U`, and `p` with exponents `2 * α`, `β` and a
profile `P`. If the Navier–Stokes residual of `(u, p)` at viscosity `ν` vanishes on the
cylinder and `‖u (t, x)‖ ≤ M` on one sphere `‖x‖ = r₀`, `0 < r₀ < ρ`, for all `T < t < 1`,
then `U = 0`, and so `u = 0` on the cylinder (`SelfSimilarOn.eq_zero_of_profile_eq_zero`).

Why it matters: all hypotheses but the regularity of the profile are hypotheses on the pair
`(u, p)` in the cylinder. In this class (`ν > 0`, `α > 0`, `β > 0`, a `C²` profile, the pressure
with the exponents `2 * α`, `β`, zero residual) a velocity that is bounded on one sphere,
uniformly in time, has an exact self-similar form with exponents other than Leray's only if it
vanishes. Idea of the proof: a field that is bounded on a sphere has a profile that tends to
zero at infinity (`Liouville.tendsto_profile_cocompact`), and `SelfSimilarOn.profile_eq_zero`. -/
@[answers zoom : all]
theorem SelfSimilarOn.profile_eq_zero_of_bounded_on_sphere {u : VelocityField}
    {p : PressureField} {α β T ρ ν r₀ M : ℝ} {U : Space → Space} {P : Space → ℝ}
    (hu : SelfSimilarOn u α β U (cylinder T ρ)) (hp : SelfSimilarOn p (2 * α) β P (cylinder T ρ))
    (hν : 0 < ν) (hα0 : 0 < α) (hβ0 : 0 < β) (hne : α ≠ 1 / 2 ∨ β ≠ 1 / 2) (hT : T < 1)
    (hρ : 0 < ρ) (hU : ContDiff ℝ 2 U) (hr₀ : 0 < r₀) (hr₀ρ : r₀ < ρ)
    (hM : ∀ (t : ℝ) (x : Space), T < t → t < 1 → ‖x‖ = r₀ → ‖u (t, x)‖ ≤ M)
    (hres : ∀ t : ℝ, T < t → t < 1 → ∀ x : Space, ‖x‖ < ρ → navierStokesResidual ν u p t x = 0) :
    U = 0 :=
  hu.profile_eq_zero hp hν hα0 hβ0 hne hT hρ hU
    (Liouville.tendsto_profile_cocompact hα0 hβ0 hr₀ hT
      (fun _ _ h1 h2 h3 ↦ hu (mem_cylinder.2 ⟨h1, h2, h3.trans_lt hr₀ρ⟩)) hM) hres

/-! ## An instance -/

/-- **The zero profiles are a solution at the zoom points.** The zero profiles solve the
equations at the zoom points, for all exponents and all viscosities.

Why it matters: the definition `ZoomSolution` has an instance. A nonzero instance is
`zoomSolution_strainField` of `Strain.lean`.
Proof: every term of the residual of the zero pair is zero. -/
theorem zoomSolution_zero (ν α β : ℝ) :
    ZoomSolution ν α β (0 : Space → Space) (0 : Space → ℝ) :=
  fun _ ↦ ⟨1, one_pos, fun _ _ _ ↦ by
    simp [navierStokesResidual, field, NavierStokes.ProblemStatement.temporalDerivative,
      NavierStokes.ProblemStatement.advection, NavierStokes.ProblemStatement.spatialLaplacian,
      NavierStokes.ProblemStatement.spatialDerivative,
      NavierStokes.ProblemStatement.pressureGradient]⟩

end NavierStokes.SelfSimilar
