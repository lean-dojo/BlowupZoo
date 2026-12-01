/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Compact
import PDE.Analysis.Calculus.Laplacian.Extrema
import PDE.Analysis.Calculus.SecondDirectionalDerivative
import Questions.NavierStokes

/-!
# Liouville theorems for the drift-diffusion eigen-equation

## Motivation

Which solutions has the linear equation that the velocity profile of an exactly self-similar
solution without force must solve? The results that use this file answer a part of
question `zoom` (Hou's fifth question; thought experiment `zoom` of the site), in the form:
which exactly self-similar blowups does the unforced momentum equation allow? For a
self-similar pair with the diffusive length `(1 - t)^(1/2)`, a speed exponent `α ≠ 1/2` and
zero residual, the velocity profile must solve a linear equation
(`NavierStokes/SelfSimilar/Residual.lean`). This file proves that for `α > 0` and `ν ≥ 0` the
only `C²` solution of it that decays, or is bounded, is zero.

## The idea

Let `E` be a finite-dimensional real inner product space and `Δ` the Laplacian of Mathlib. The
equation

`α • U y + β • D U (y) y = ν • Δ U (y)` for every `y : E`

is the part of the equation for the profile `U` of a self-similar field
`u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` that comes from the time derivative and the
viscosity. At a point where a real solution has a positive maximum the drift term vanishes and
the Laplacian is nonpositive, so `α` times the maximum is nonpositive: impossible for `α > 0`.
A function that tends to zero at infinity and is positive somewhere has a maximum. A bounded
function need not have one, and the proof compares it with the barriers
`ε * (‖y‖ ^ 2 + 2 * dim E * ν / α)`, which are supersolutions when `β ≥ 0`. Maps with values in
a normed space are reduced to real functions by the continuous linear functionals.

For the profile of a self-similar field with `β > 0` the two hypotheses follow from bounds for
the field. If the field is bounded on one sphere `‖x‖ = r₀` at the times close to `1` and
`α > 0`, the profile tends to zero at infinity: far from the origin it is bounded by a
multiple of `‖y‖^(-α/β)`. If the field is bounded by a multiple of `(1 - t)^(-α)` on a
cylinder `T < t < 1`, `‖x‖ < ρ`, the profile is bounded.

## Main results

The statements are for all `C²` maps on a finite-dimensional real inner product space `E` with
values in a real normed space, all `α > 0`, `ν ≥ 0`, and all drift fields `b : E → E` (no
regularity of `b` is used); the decay lemmas are for all real normed spaces. The file defines
nothing.

* **general lemma** `NavierStokes.SelfSimilar.Liouville.nonpos_of_subsolution`: a `C²` function
  `φ : E → ℝ` with `α * φ y + D φ (y) (b y) ≤ ν * Δ φ (y)` for every `y`, that is at most `ε`
  outside a compact set, for every `ε > 0`, is nonpositive.
* **general lemma** `NavierStokes.SelfSimilar.Liouville.nonpos_of_subsolution_of_barrier`: the same
  when `φ ≤ ε * ψ` outside a compact set, for every `ε > 0`, where `ψ` is a `C²` function with
  `ν * Δ ψ (y) ≤ α * ψ y + D ψ (y) (b y)` for every `y`.
* **general lemma** `NavierStokes.SelfSimilar.Liouville.nonpos_of_subsolution_of_bddAbove`: the same
  when `φ` is bounded above and `⟪y, b y⟫ ≥ 0` for every `y`.
* **general lemma** `NavierStokes.SelfSimilar.Liouville.eq_zero_of_drift`: a `C²` map `U` with
  `α • U y + D U (y) (b y) - ν • Δ U (y) = 0` for every `y` that tends to zero at infinity is
  zero.
* **general lemma** `NavierStokes.SelfSimilar.Liouville.eq_zero_of_drift_of_bounded`: a bounded `C²`
  map `U` that solves the same equation is zero when `⟪y, b y⟫ ≥ 0` for every `y`.
* **general lemma** `NavierStokes.SelfSimilar.Liouville.eq_zero_of_drift_eigen_vector`: the
  statement of `eq_zero_of_drift` for the field `b y = β • y`, `β` real, in the form
  `α • U y + β • D U (y) y - ν • Δ U (y) = 0`.
* **general lemma** `NavierStokes.SelfSimilar.Liouville.eq_zero_of_drift_eigen_vector_of_bounded`:
  the statement of `eq_zero_of_drift_of_bounded` for the field `b y = β • y`, `β ≥ 0`, in the same
  form.
* **general lemma** `NavierStokes.SelfSimilar.Liouville.norm_profile_le`: if
  `u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` and `‖u (t, x)‖ ≤ M` for `T < t < 1` and
  `‖x‖ = r₀`, with `β > 0`, `r₀ > 0` and `T < 1`, then `‖U y‖ ≤ M * (‖y‖ / r₀)^(-α/β)` for
  `‖y‖ > r₀ * (1 - T)^(-β)`.
* **general lemma** `NavierStokes.SelfSimilar.Liouville.tendsto_profile_cocompact`: if moreover
  `α > 0` and the space is proper, the profile `U` tends to zero along the complements of compact
  sets.
* **general lemma** `NavierStokes.SelfSimilar.Liouville.norm_profile_le_of_rate`: if
  `u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` and `‖u (t, x)‖ ≤ M * (1 - t)^(-α)` for
  `T < t < 1` and `‖x‖ < ρ`, with `β > 0`, `ρ > 0` and `T < 1`, then `‖U y‖ ≤ M` for every `y`.
* **general lemma**
  `NavierStokes.SelfSimilar.Liouville.eq_zero_of_drift_eigen_of_bounded_on_sphere`: if the profile
  is `C²` and solves the eigen-equation with `α > 0`, `β > 0` and `ν ≥ 0`, and the field is bounded
  on one sphere at the times `T < t < 1` (`T < 1`), the profile is zero.
* **general lemma** `NavierStokes.SelfSimilar.Liouville.eq_zero_of_drift_eigen_of_rate`: the same
  when the field is bounded by a multiple of `(1 - t)^(-α)` on a cylinder `T < t < 1`, `‖x‖ < ρ`
  (`T < 1`, `ρ > 0`).
* **one example** `NavierStokes.SelfSimilar.Liouville.gaussian_drift_eigen`: on the real line,
  `y ↦ exp (a * y ^ 2)` solves the eigen-equation with `α = β = 2 * a * ν`. The examples after
  it show that the hypotheses at infinity are needed (for `a > 0` the function is an unbounded
  solution) and that `α > 0` is needed (for `a < 0` it is a nonzero solution that tends to
  zero).

## Relations

* Uses `IsLocalMax.laplacian_nonpos` and `PDE.Analysis.secondDirectionalDerivative_eq_fderiv`
  of LeanPDE (the Laplacian at a local maximum), and `Continuous.exists_forall_ge'`,
  `IsLocalMax.fderiv_eq_zero`, `ContDiffAt.laplacian_CLM_comp_left`,
  `SeparatingDual.eq_zero_of_forall_dual_eq_zero` of Mathlib.
* The statements for `b y = β • y` are the statements for a general drift field at that
  field; the vector-valued statements are the scalar ones applied to the functionals; the
  bounded version is the barrier version with `ψ y = ‖y‖ ^ 2 + 2 * dim E * ν / α`; the
  statements for fields are the statements for profiles and the decay lemmas.
* Supporting lemmas: `laplacian_norm_sq` (the Laplacian of `y ↦ ‖y‖ ^ 2` is `2 * dim E`),
  `dual_comp_drift` (a continuous linear functional of a solution of the equation for maps to
  a normed space solves the equation for real functions), `eq_zero_of_drift_eigen` and
  `eq_zero_of_drift_eigen_of_bounded` (the two statements for `b y = β • y` for real functions,
  in the form `α * φ y + β * D φ (y) y = ν * Δ φ (y)`) and `tendsto_profile_cobounded` (the
  profile tends to zero along the complements of bounded sets, in every real normed space).
* The left side of the vector equation is `driftDefect ν α β U y` of
  `NavierStokes/SelfSimilar/Residual.lean`, which on `ℝⁿ` is the similarity generator of
  LeanPDE minus the viscous term (`driftDefect_eq_similarityGenerator`).
  `NavierStokes/SelfSimilar/OffCritical.lean` combines the two files
  (`eq_zero_of_residual_eq_zero`): a pair that is self-similar on a cylinder (exponents
  `α > 0`, `α ≠ 1/2`, and `1/2`; a `C²` velocity profile; the pressure at `2α`, `1/2`), with
  zero residual at `ν ≥ 0` and speed at most `M (1 - t)^(-α)`, has `U = 0`. Its theorem
  `profile_eq_zero` uses `eq_zero_of_drift_eigen_vector` in two of its four cases: the length
  exponent `1/2`, and three different powers (there with the viscosity `0`).
* LeanPDE has the weak and strong maximum principles on domains with compact closure
  (`PDE/Elliptic/Classical/MaximumPrinciple/`) and Liouville theorems for harmonic functions;
  it has no whole-space statement with a drift of this kind, and `laplacian_norm_sq` only for
  its coordinate Laplacian on `ℝⁿ`.
* Apart from the module of the questions, the module imports Mathlib and two modules of
  LeanPDE and no module of `NavierStokes`: it is a candidate for PDEAtlas. The decay lemmas
  repeat the formula of `NavierStokes.SelfSimilar.field` for that reason.

## What stays open

* Nothing about the momentum equation of Leray's profile system, at the exponents
  `α = β = 1/2`, which has in addition the nonlinear term `D U (y) (U y)` and the gradient of
  the pressure. The theorems of this file do not apply to it.
* Nothing about unbounded solutions when `β ≥ 0`, and nothing about solutions that do not tend
  to zero at infinity when `β < 0`. (On paper the barrier `(1 + ‖y‖²)^p` with a small `p > 0`
  gives the bounded case for every real `β`; this is not formalized.)
* Nothing about weak solutions: the solutions are `C²` on the whole space and the equation
  holds at every point.
* Nothing for `α ≤ 0`: the last example of the file is a nonzero decaying solution with
  `α = β < 0`. The case `α ≤ 0 ≤ β` is not addressed.
-/

noncomputable section

open Filter Bornology
open scoped Topology Laplacian InnerProductSpace

namespace NavierStokes.SelfSimilar.Liouville

section MaximumPrinciple

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The Laplacian of the squared norm -/

/-- The Laplacian of the squared norm of a finite-dimensional real inner product space `E` is
twice the dimension: `Δ (fun y ↦ ‖y‖ ^ 2) x = 2 * finrank ℝ E` at every point `x`. -/
theorem laplacian_norm_sq (x : E) :
    Δ (fun y : E ↦ ‖y‖ ^ 2) x = 2 * (Module.finrank ℝ E : ℝ) := by
  have hf : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hdir : ∀ v : E, fderiv ℝ (fderiv ℝ fun y : E ↦ ‖y‖ ^ 2) x v v = 2 * ‖v‖ ^ 2 := fun v ↦ by
    have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v s := fun s ↦ by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    have h₁ : deriv (fun s : ℝ ↦ ‖x + s • v‖ ^ 2) = fun s ↦ 2 * ⟪x + s • v, v⟫_ℝ :=
      funext fun s ↦ (hline s).norm_sq.deriv
    have h₂ : HasDerivAt (fun s : ℝ ↦ 2 * ⟪x + s • v, v⟫_ℝ) (2 * ⟪v, v⟫_ℝ) 0 := by
      simpa using ((hline 0).inner ℝ (hasDerivAt_const (0 : ℝ) v)).const_mul 2
    rw [← PDE.Analysis.secondDirectionalDerivative_eq_fderiv hf,
      PDE.Analysis.secondDirectionalDerivative, h₁, h₂.deriv, real_inner_self_eq_norm_sq]
  have hterm : ∀ i, iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ 2) x
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] = 2 := fun i ↦ by
    rw [iteratedFDeriv_two_apply]
    simpa [(stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one i] using
      hdir (stdOrthonormalBasis ℝ E i)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## The maximum principle on the whole space -/

/-- **Maximum principle for subsolutions that are small at infinity.** Let `E` be a
finite-dimensional real inner product space, `φ : E → ℝ` a `C²` function, `b : E → E` any
field, `ν ≥ 0` and `α > 0`. If `α * φ y + D φ (y) (b y) ≤ ν * Δ φ (y)` for every `y`, and for
every `ε > 0` the bound `φ ≤ ε` holds outside a compact set, then `φ y ≤ 0` for every `y`.

Why it matters: the Liouville theorems of this file follow from this maximum principle on the
whole space.
Idea of the proof: a function that is positive somewhere and small outside a compact set has a
positive maximum. There its gradient vanishes and its Laplacian is not positive
(`IsLocalMax.laplacian_nonpos` of LeanPDE), against `α > 0`. -/
theorem nonpos_of_subsolution {φ : E → ℝ} {b : E → E} {ν α : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hν : 0 ≤ ν) (hα : 0 < α) (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in cocompact E, φ y ≤ ε)
    (h : ∀ y, α * φ y + fderiv ℝ φ y (b y) ≤ ν * Δ φ y) (y : E) : φ y ≤ 0 := by
  by_contra hy
  have hpos : 0 < φ y := lt_of_not_ge hy
  obtain ⟨y₀, hmax⟩ := hφ.continuous.exists_forall_ge' y (hlim (φ y) hpos)
  have hloc : IsLocalMax φ y₀ := Eventually.of_forall hmax
  have h₀ := h y₀
  rw [hloc.fderiv_eq_zero, zero_apply, add_zero] at h₀
  have h₁ : 0 < α * φ y₀ := mul_pos hα (hpos.trans_le (hmax y))
  have h₂ : ν * Δ φ y₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hν (hloc.laplacian_nonpos hφ.contDiffAt)
  linarith

/-- **Comparison with a barrier.** Let `E` be a finite-dimensional real inner product space,
`φ ψ : E → ℝ` two `C²` functions, `b : E → E` any field, `ν ≥ 0` and `α > 0`. If
`α * φ y + D φ (y) (b y) ≤ ν * Δ φ (y)` and `ν * Δ ψ (y) ≤ α * ψ y + D ψ (y) (b y)` for every
`y`, and for every `ε > 0` the bound `φ ≤ ε * ψ` holds outside a compact set, then `φ y ≤ 0`
for every `y`. For `ψ = 1` the hypotheses are those of `nonpos_of_subsolution`.

Why it matters: a comparison with a supersolution that grows at infinity replaces the decay
of `φ`; this gives the statement for functions that are only bounded above.
Idea of the proof: `nonpos_of_subsolution` applies to `φ - ε • ψ`, so `φ ≤ ε * ψ` everywhere,
for every `ε > 0`. -/
theorem nonpos_of_subsolution_of_barrier {φ ψ : E → ℝ} {b : E → E} {ν α : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (hν : 0 ≤ ν) (hα : 0 < α)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in cocompact E, φ y ≤ ε * ψ y)
    (h : ∀ y, α * φ y + fderiv ℝ φ y (b y) ≤ ν * Δ φ y)
    (hψb : ∀ y, ν * Δ ψ y ≤ α * ψ y + fderiv ℝ ψ y (b y)) (y : E) : φ y ≤ 0 := by
  have key : ∀ ε : ℝ, 0 < ε → φ y ≤ ε * ψ y := fun ε hε ↦ by
    have h₀ : (φ - ε • ψ) y ≤ 0 := by
      refine nonpos_of_subsolution (φ := φ - ε • ψ) (b := b) (hφ.sub (hψ.const_smul ε)) hν hα
        (fun δ hδ ↦ ?_) (fun z ↦ ?_) y
      · filter_upwards [hlim ε hε] with z hz
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · have hdφ : DifferentiableAt ℝ φ z := hφ.differentiable (by norm_num) z
        have hdψ : DifferentiableAt ℝ ψ z := hψ.differentiable (by norm_num) z
        have hcψ : ContDiffAt ℝ 2 (ε • ψ) z := hψ.contDiffAt.const_smul ε
        have hdεψ : DifferentiableAt ℝ (ε • ψ) z := hdψ.const_smul ε
        rw [hφ.contDiffAt.laplacian_sub hcψ, InnerProductSpace.laplacian_smul ε hψ.contDiffAt,
          fderiv_sub hdφ hdεψ, fderiv_const_smul hdψ]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_apply, smul_apply]
        linarith [h z, mul_le_mul_of_nonneg_left (hψb z) hε.le]
    simpa [sub_nonpos] using h₀
  by_contra hy
  have hpos : 0 < φ y := lt_of_not_ge hy
  have hψpos : 0 < ψ y := hpos.trans_le (by simpa using key 1 one_pos)
  have h₁ := key (φ y / (2 * ψ y)) (by positivity)
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hψpos.ne'] at h₁
  linarith

/-- **Maximum principle for subsolutions that are bounded above, when the drift does not point
inward.** Let `E` be a finite-dimensional real inner product space, `φ : E → ℝ` a `C²` function
that is bounded above, `b : E → E` a field with `⟪y, b y⟫ ≥ 0` for every `y`, `ν ≥ 0` and
`α > 0`. If `α * φ y + D φ (y) (b y) ≤ ν * Δ φ (y)` for every `y`, then `φ y ≤ 0` for every
`y`.

Why it matters: for a drift that does not point inward, such as `b y = β • y` with `β ≥ 0`, a
bound from above is enough; no decay is asked.
Idea of the proof: `nonpos_of_subsolution_of_barrier` with the barrier
`ψ y = ‖y‖ ^ 2 + 2 * finrank ℝ E * ν / α`, which is a supersolution because `⟪y, b y⟫ ≥ 0`. -/
theorem nonpos_of_subsolution_of_bddAbove {φ : E → ℝ} {b : E → E} {ν α : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hν : 0 ≤ ν) (hα : 0 < α) (hb : ∀ y, 0 ≤ ⟪y, b y⟫_ℝ)
    (hbdd : BddAbove (Set.range φ)) (h : ∀ y, α * φ y + fderiv ℝ φ y (b y) ≤ ν * Δ φ y)
    (y : E) : φ y ≤ 0 := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * Module.finrank ℝ E * ν / α := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hαc : α * c = 2 * Module.finrank ℝ E * ν := by rw [hc]; field_simp
  have hsq : ContDiff ℝ 2 fun z : E ↦ ‖z‖ ^ 2 := contDiff_norm_sq ℝ
  refine nonpos_of_subsolution_of_barrier (ψ := fun z ↦ ‖z‖ ^ 2 + c) hφ
    (hsq.add contDiff_const) hν hα (fun ε hε ↦ ?_) h (fun z ↦ ?_) y
  · have hlim : Tendsto (fun z : E ↦ ε * ‖z‖ ^ 2) (cocompact E) atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).const_mul_atTop hε
    filter_upwards [hlim.eventually_ge_atTop C] with z hz
    linarith [hC (Set.mem_range_self z), mul_nonneg hε.le hc0]
  · have hΔ : Δ (fun z : E ↦ ‖z‖ ^ 2 + c) z =
        Δ (fun z : E ↦ ‖z‖ ^ 2) z + Δ (fun _ : E ↦ c) z :=
      hsq.contDiffAt.laplacian_add contDiffAt_const
    rw [hΔ, InnerProductSpace.laplacian_const, laplacian_norm_sq, fderiv_add_const,
      fderiv_norm_sq_apply]
    simp only [Pi.zero_apply, add_zero, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
    linarith [hb z, mul_nonneg hα.le (sq_nonneg ‖z‖)]

/-! ## Liouville theorems -/

/-- A vector of a real normed space on which every continuous linear functional is nonpositive
is zero. -/
private theorem eq_zero_of_forall_dual_nonpos {x : F} (h : ∀ l : StrongDual ℝ F, l x ≤ 0) :
    x = 0 :=
  SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l ↦
    le_antisymm (h l) (by simpa using h (-l))

/-- **A continuous linear functional of a solution solves the scalar equation.** Let `E` be a
finite-dimensional real inner product space, `F` a real normed space, `U : E → F` a map that is
`C²` at `y`, and `v : E`. If `α • U y + D U (y) v - ν • Δ U (y) = 0`, then
`α * (l ∘ U) y + D (l ∘ U) (y) v = ν * Δ (l ∘ U) (y)` for every continuous linear functional
`l` on `F`. -/
theorem dual_comp_drift {U : E → F} {ν α : ℝ} {y v : E} (hU : ContDiffAt ℝ 2 U y)
    (h : α • U y + fderiv ℝ U y v - ν • Δ U y = 0) (l : StrongDual ℝ F) :
    α * (l ∘ U) y + fderiv ℝ (l ∘ U) y v = ν * Δ (l ∘ U) y := by
  have hl := congrArg l h
  rw [hU.laplacian_CLM_comp_left,
    fderiv_comp y l.differentiableAt (hU.differentiableAt (by norm_num)), l.fderiv]
  simp only [map_sub, map_add, map_smul, map_zero, smul_eq_mul] at hl
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  linarith

/-- **Liouville theorem for the drift-diffusion equation with a positive zeroth-order term,
solutions that tend to zero at infinity.** Let `E` be a finite-dimensional real inner product
space, `F` a real normed space, `U : E → F` a `C²` map, `b : E → E` any field, `ν ≥ 0` and
`α > 0`. If `α • U y + D U (y) (b y) - ν • Δ U (y) = 0` for every `y` and `U` tends to zero at
infinity (along the complements of compact sets), then `U = 0`.

Why it matters: at the length exponent `1/2` and a speed exponent other than `1/2` this linear
equation separates from the residual of a self-similar pair (`driftDefect`). Under the stated
hypotheses its only decaying solution is zero. Idea of the proof: for a continuous linear
functional `φ`, `φ ∘ U` solves the same equation; at a positive maximum its gradient vanishes
and its Laplacian is not positive (`IsLocalMax.laplacian_nonpos` of LeanPDE), against `α > 0`. -/
@[answers zoom : lemma]
theorem eq_zero_of_drift {U : E → F} {b : E → E} {ν α : ℝ} (hU : ContDiff ℝ 2 U) (hν : 0 ≤ ν)
    (hα : 0 < α) (hlim : Tendsto U (cocompact E) (𝓝 0))
    (h : ∀ y, α • U y + fderiv ℝ U y (b y) - ν • Δ U y = 0) : U = 0 := by
  funext y
  refine eq_zero_of_forall_dual_nonpos fun l ↦ ?_
  refine nonpos_of_subsolution (b := b) (l.contDiff.comp hU) hν hα (fun ε hε ↦ ?_)
    (fun z ↦ (dual_comp_drift hU.contDiffAt (h z) l).le) y
  have hl : Tendsto (l ∘ U) (cocompact E) (𝓝 0) := by
    simpa only [map_zero] using (l.continuous.tendsto 0).comp hlim
  exact hl.eventually (ge_mem_nhds hε)

/-- **Liouville theorem for the drift-diffusion equation with a positive zeroth-order term,
bounded solutions, when the drift does not point inward.** Let `E` be a finite-dimensional real
inner product space, `F` a real normed space, `U : E → F` a bounded `C²` map, `b : E → E` a
field with `⟪y, b y⟫ ≥ 0` for every `y`, `ν ≥ 0` and `α > 0`. If
`α • U y + D U (y) (b y) - ν • Δ U (y) = 0` for every `y`, then `U = 0`.

Why it matters: the profile of a self-similar field that grows at most at the self-similar
rate is bounded and need not decay (`norm_profile_le_of_rate`); this statement covers it.
Idea of the proof: as for `eq_zero_of_drift`, with `nonpos_of_subsolution_of_bddAbove` for the
continuous linear functionals of `U`. -/
theorem eq_zero_of_drift_of_bounded {U : E → F} {b : E → E} {ν α : ℝ} (hU : ContDiff ℝ 2 U)
    (hν : 0 ≤ ν) (hα : 0 < α) (hb : ∀ y, 0 ≤ ⟪y, b y⟫_ℝ) (hbdd : ∃ C, ∀ y, ‖U y‖ ≤ C)
    (h : ∀ y, α • U y + fderiv ℝ U y (b y) - ν • Δ U y = 0) : U = 0 := by
  obtain ⟨C, hC⟩ := hbdd
  funext y
  refine eq_zero_of_forall_dual_nonpos fun l ↦ ?_
  refine nonpos_of_subsolution_of_bddAbove (b := b) (l.contDiff.comp hU) hν hα hb
    ⟨‖l‖ * C, ?_⟩ (fun z ↦ (dual_comp_drift hU.contDiffAt (h z) l).le) y
  rintro _ ⟨z, rfl⟩
  exact (Real.le_norm_self _).trans
    ((l.le_opNorm (U z)).trans (mul_le_mul_of_nonneg_left (hC z) (norm_nonneg l)))

/-- **Liouville theorem for the drift-diffusion eigen-equation, vector-valued maps that tend to
zero at infinity.** Let `E` be a finite-dimensional real inner product space, `F` a real normed
space, `U : E → F` a `C²` map, `ν ≥ 0`, `α > 0` and `β` real. If
`α • U y + β • D U (y) y - ν • Δ U (y) = 0` for every `y` and `U` tends to zero at infinity
(along the complements of compact sets), then `U = 0`.

Why it matters: this is the form in which the equation appears for the profile of a
self-similar field; the left side is `driftDefect ν α β U y` of `Residual.lean`.
Idea of the proof: `eq_zero_of_drift` for the drift field `b y = β • y`. -/
theorem eq_zero_of_drift_eigen_vector {U : E → F} {ν α β : ℝ} (hU : ContDiff ℝ 2 U)
    (hν : 0 ≤ ν) (hα : 0 < α) (hlim : Tendsto U (cocompact E) (𝓝 0))
    (h : ∀ y, α • U y + β • fderiv ℝ U y y - ν • Δ U y = 0) : U = 0 :=
  eq_zero_of_drift (b := fun y ↦ β • y) hU hν hα hlim fun y ↦ by
    rw [map_smul]
    exact h y

/-- **Liouville theorem for the drift-diffusion eigen-equation, real functions that tend to
zero at infinity.** Let `E` be a finite-dimensional real inner product space, `φ : E → ℝ` a
`C²` function, `ν ≥ 0`, `α > 0` and `β` real. If `α * φ y + β * D φ (y) y = ν * Δ φ (y)` for
every `y` and `φ` tends to zero at infinity (along the complements of compact sets), then
`φ = 0`. -/
theorem eq_zero_of_drift_eigen {φ : E → ℝ} {ν α β : ℝ} (hφ : ContDiff ℝ 2 φ) (hν : 0 ≤ ν)
    (hα : 0 < α) (hlim : Tendsto φ (cocompact E) (𝓝 0))
    (h : ∀ y, α * φ y + β * fderiv ℝ φ y y = ν * Δ φ y) : φ = 0 :=
  eq_zero_of_drift_eigen_vector hφ hν hα hlim fun y ↦ by
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, h y, sub_self]

/-- **Liouville theorem for the drift-diffusion eigen-equation, bounded vector-valued maps.**
Let `E` be a finite-dimensional real inner product space, `F` a real normed space, `U : E → F`
a bounded `C²` map, `ν ≥ 0`, `α > 0` and `β ≥ 0`. If
`α • U y + β • D U (y) y - ν • Δ U (y) = 0` for every `y`, then `U = 0`.

Why it matters: for `β ≥ 0` a bounded profile is enough; no decay is asked.
Idea of the proof: `eq_zero_of_drift_of_bounded` for the drift field `b y = β • y`, for which
`⟪y, b y⟫ = β ‖y‖² ≥ 0`. -/
theorem eq_zero_of_drift_eigen_vector_of_bounded {U : E → F} {ν α β : ℝ}
    (hU : ContDiff ℝ 2 U) (hν : 0 ≤ ν) (hα : 0 < α) (hβ : 0 ≤ β)
    (hbdd : ∃ C, ∀ y, ‖U y‖ ≤ C) (h : ∀ y, α • U y + β • fderiv ℝ U y y - ν • Δ U y = 0) :
    U = 0 := by
  refine eq_zero_of_drift_of_bounded (b := fun y ↦ β • y) hU hν hα (fun y ↦ ?_) hbdd
    fun y ↦ ?_
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  · rw [map_smul]
    exact h y

/-- **Liouville theorem for the drift-diffusion eigen-equation, bounded real functions.** Let
`E` be a finite-dimensional real inner product space, `φ : E → ℝ` a bounded `C²` function,
`ν ≥ 0`, `α > 0` and `β ≥ 0`. If `α * φ y + β * D φ (y) y = ν * Δ φ (y)` for every `y`, then
`φ = 0`. -/
theorem eq_zero_of_drift_eigen_of_bounded {φ : E → ℝ} {ν α β : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hν : 0 ≤ ν) (hα : 0 < α) (hβ : 0 ≤ β) (hbdd : ∃ C, ∀ y, |φ y| ≤ C)
    (h : ∀ y, α * φ y + β * fderiv ℝ φ y y = ν * Δ φ y) : φ = 0 :=
  eq_zero_of_drift_eigen_vector_of_bounded hφ hν hα hβ hbdd fun y ↦ by
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, h y, sub_self]

end MaximumPrinciple

/-! ## Decay and boundedness of the profile of a self-similar field -/

section Decay

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The profile of a self-similar field that is bounded on a sphere decays.** Let `E`, `F` be
real normed spaces, `β > 0`, `r₀ > 0`, `T < 1`, and `α`, `M` real. If
`u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` and `‖u (t, x)‖ ≤ M` for every `T < t < 1` and
every `x` with `‖x‖ = r₀`, then `‖U y‖ ≤ M * (‖y‖ / r₀)^(-α/β)` for every `y` with
`‖y‖ > r₀ * (1 - T)^(-β)`.

Why it matters: a bound for the field on one sphere, uniform in time, is a decay rate for the
profile. The example after `tendsto_profile_cocompact` shows that the bound is attained.
Idea of the proof: a point `y` far from the origin is the profile variable of the point
`(r₀ / ‖y‖) • y` of the sphere at the time `1 - τ` with `τ^β = r₀ / ‖y‖`, and there the field
is `τ^(-α) • U y`. -/
theorem norm_profile_le {u : ℝ × E → F} {U : E → F} {α β T r₀ M : ℝ} (hβ : 0 < β)
    (hr₀ : 0 < r₀) (hT : T < 1)
    (hu : ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ = r₀ →
      u (t, x) = (1 - t) ^ (-α) • U ((1 - t) ^ (-β) • x))
    (hM : ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ = r₀ → ‖u (t, x)‖ ≤ M) {y : E}
    (hy : r₀ * (1 - T) ^ (-β) < ‖y‖) : ‖U y‖ ≤ M * (‖y‖ / r₀) ^ (-α / β) := by
  have hT' : 0 < 1 - T := sub_pos.2 hT
  have hTβ : 0 < (1 - T) ^ β := Real.rpow_pos_of_pos hT' β
  have hy0 : 0 < ‖y‖ := (mul_pos hr₀ (Real.rpow_pos_of_pos hT' (-β))).trans hy
  -- the point `x = s • y` of the sphere and the time `t = 1 - τ` with `τ ^ β = s`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = r₀ / ‖y‖ := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ div_pos hr₀ hy0
  have hsT : s < (1 - T) ^ β := by
    rw [Real.rpow_neg hT'.le, ← div_eq_mul_inv, div_lt_iff₀ hTβ] at hy
    rw [hs, div_lt_iff₀ hy0]
    linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = s ^ β⁻¹ := ⟨_, rfl⟩
  have hτ0 : 0 < τ := hτ ▸ Real.rpow_pos_of_pos hs0 _
  have hτβ : τ ^ β = s := by rw [hτ, Real.rpow_inv_rpow hs0.le hβ.ne']
  have hτT : τ < 1 - T := (Real.rpow_lt_rpow_iff hτ0.le hT'.le hβ).1 (by rwa [hτβ])
  have hx : ‖s • y‖ = r₀ := by
    rw [norm_smul, Real.norm_of_nonneg hs0.le, hs, div_mul_cancel₀ _ hy0.ne']
  have hback : (1 - (1 - τ)) ^ (-β) • s • y = y := by
    rw [sub_sub_cancel, Real.rpow_neg hτ0.le, hτβ, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  have hb := hM (1 - τ) (s • y) (by linarith) (by linarith) hx
  rw [hu (1 - τ) (s • y) (by linarith) (by linarith) hx, hback, sub_sub_cancel, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hτ0.le _), Real.rpow_neg hτ0.le] at hb
  have hτα : 0 < τ ^ α := Real.rpow_pos_of_pos hτ0 α
  have hrate : (‖y‖ / r₀) ^ (-α / β) = τ ^ α := by
    rw [hτ, ← Real.rpow_mul hs0.le, ← inv_div r₀ ‖y‖, ← hs, Real.inv_rpow hs0.le,
      ← Real.rpow_neg hs0.le, neg_div, neg_neg, div_eq_inv_mul]
  calc
    ‖U y‖ = τ ^ α * ((τ ^ α)⁻¹ * ‖U y‖) := by rw [mul_inv_cancel_left₀ hτα.ne']
    _ ≤ τ ^ α * M := mul_le_mul_of_nonneg_left hb hτα.le
    _ = M * (‖y‖ / r₀) ^ (-α / β) := by rw [hrate, mul_comm]

/-- **The profile of a self-similar field that is bounded on a sphere tends to zero at
infinity.** Let `E`, `F` be real normed spaces, `α > 0`, `β > 0`, `r₀ > 0`, `T < 1` and `M`
real. If `u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` and `‖u (t, x)‖ ≤ M` for every
`T < t < 1` and every `x` with `‖x‖ = r₀`, then `U` tends to zero along the complements of
bounded sets. -/
theorem tendsto_profile_cobounded {u : ℝ × E → F} {U : E → F} {α β T r₀ M : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hr₀ : 0 < r₀) (hT : T < 1)
    (hu : ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ = r₀ →
      u (t, x) = (1 - t) ^ (-α) • U ((1 - t) ^ (-β) • x))
    (hM : ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ = r₀ → ‖u (t, x)‖ ≤ M) :
    Tendsto U (cobounded E) (𝓝 0) := by
  have h₁ : Tendsto (fun y : E ↦ ‖y‖ / r₀) (cobounded E) atTop :=
    tendsto_norm_cobounded_atTop.atTop_div_const hr₀
  have h₂ : Tendsto (fun y : E ↦ M * (‖y‖ / r₀) ^ (-α / β)) (cobounded E) (𝓝 0) := by
    have h₃ := ((tendsto_rpow_neg_atTop (div_pos hα hβ)).comp h₁).const_mul M
    simpa only [mul_zero, neg_div, Function.comp_def] using h₃
  refine squeeze_zero_norm' ?_ h₂
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (r₀ * (1 - T) ^ (-β))]
    with y hy
  exact norm_profile_le hβ hr₀ hT hu hM hy

/-- **The profile of a self-similar field that is bounded on a sphere tends to zero at
infinity, in a proper space.** Let `E` be a proper real normed space (for example a
finite-dimensional one), `F` a real normed space, `α > 0`, `β > 0`, `r₀ > 0`, `T < 1` and `M`
real. If `u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` and `‖u (t, x)‖ ≤ M` for every
`T < t < 1` and every `x` with `‖x‖ = r₀`, then `U` tends to zero along the complements of
compact sets.

Why it matters: this is the hypothesis at infinity of the Liouville theorems, obtained from a
bound on the field.
Idea of the proof: `tendsto_profile_cobounded`; in a proper space the complements of bounded
sets and the complements of compact sets give the same filter. -/
theorem tendsto_profile_cocompact [ProperSpace E] {u : ℝ × E → F} {U : E → F}
    {α β T r₀ M : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr₀ : 0 < r₀) (hT : T < 1)
    (hu : ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ = r₀ →
      u (t, x) = (1 - t) ^ (-α) • U ((1 - t) ^ (-β) • x))
    (hM : ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ = r₀ → ‖u (t, x)‖ ≤ M) :
    Tendsto U (cocompact E) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_profile_cobounded hα hβ hr₀ hT hu hM

-- The hypotheses of `norm_profile_le` hold for profiles that are not zero, and its bound is
-- attained. For `v : F` the field of the profile `U y = ‖y‖ ^ (-α / β) • v` equals
-- `r₀ ^ (-α / β) • v` on the sphere `‖x‖ = r₀` at every time `t < 1`. So the hypotheses hold
-- with `M = r₀ ^ (-α / β) * ‖v‖`, and `‖U y‖ = M * (‖y‖ / r₀) ^ (-α / β)` for every `y ≠ 0`.
example {α β T r₀ : ℝ} (hβ : 0 < β) (hr₀ : 0 < r₀) (v : F) :
    ∃ (u : ℝ × E → F) (U : E → F) (M : ℝ),
      (∀ y : E, y ≠ 0 → ‖U y‖ = M * (‖y‖ / r₀) ^ (-α / β)) ∧
      (∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ = r₀ →
        u (t, x) = (1 - t) ^ (-α) • U ((1 - t) ^ (-β) • x)) ∧
      ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ = r₀ → ‖u (t, x)‖ ≤ M := by
  refine ⟨fun z ↦ (1 - z.1) ^ (-α) • (‖(1 - z.1) ^ (-β) • z.2‖ ^ (-α / β) • v),
    fun y ↦ ‖y‖ ^ (-α / β) • v, r₀ ^ (-α / β) * ‖v‖, fun y hy ↦ ?_, fun _ _ _ _ _ ↦ rfl,
    fun t x _ ht hx ↦ ?_⟩
  · have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hr : r₀ ^ (-α / β) ≠ 0 := (Real.rpow_pos_of_pos hr₀ _).ne'
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _), Real.div_rpow hy0.le hr₀.le]
    field_simp
  · have hτ : 0 < 1 - t := sub_pos.2 ht
    have hexp : -α + -β * (-α / β) = 0 := by field_simp; ring
    have key : (1 - t) ^ (-α) • (‖(1 - t) ^ (-β) • x‖ ^ (-α / β) • v) = r₀ ^ (-α / β) • v := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ.le _), hx,
        Real.mul_rpow (Real.rpow_nonneg hτ.le _) hr₀.le, ← Real.rpow_mul hτ.le, smul_smul,
        ← mul_assoc, ← Real.rpow_add hτ, hexp, Real.rpow_zero, one_mul]
    change ‖(1 - t) ^ (-α) • (‖(1 - t) ^ (-β) • x‖ ^ (-α / β) • v)‖ ≤ _
    rw [key, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr₀.le _)]

/-- **The profile of a self-similar field that grows at most at the self-similar rate is
bounded.** Let `E`, `F` be real normed spaces, `β > 0`, `ρ > 0`, `T < 1`, and `α`, `M` real. If
`u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` and `‖u (t, x)‖ ≤ M * (1 - t)^(-α)` for every
`T < t < 1` and every `x` with `‖x‖ < ρ`, then `‖U y‖ ≤ M` for every `y`.

Why it matters: a field that grows at most at the rate `(1 - t)^(-α)` on a cylinder has a
bounded profile, the hypothesis of the Liouville theorem for bounded maps.
Idea of the proof: every `y` is the profile variable of the point `τ^β • y` of the ball at a
time `1 - τ` close to `1`, and there the field is `τ^(-α) • U y`. -/
theorem norm_profile_le_of_rate {u : ℝ × E → F} {U : E → F} {α β T ρ M : ℝ} (hβ : 0 < β)
    (hρ : 0 < ρ) (hT : T < 1)
    (hu : ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ < ρ →
      u (t, x) = (1 - t) ^ (-α) • U ((1 - t) ^ (-β) • x))
    (hM : ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ < ρ → ‖u (t, x)‖ ≤ M * (1 - t) ^ (-α))
    (y : E) : ‖U y‖ ≤ M := by
  -- a time `t = 1 - τ` so close to `1` that the point `x = τ ^ β • y` lies in the ball
  obtain ⟨τ, hτ0, hτT, hτy⟩ : ∃ τ : ℝ, 0 < τ ∧ τ < 1 - T ∧ τ ^ β * ‖y‖ < ρ := by
    have hT' : 0 < 1 - T := sub_pos.2 hT
    have hq : 0 < ρ / (‖y‖ + 1) := by positivity
    have hq' : 0 < (ρ / (‖y‖ + 1)) ^ β⁻¹ := Real.rpow_pos_of_pos hq _
    refine ⟨min ((1 - T) / 2) ((ρ / (‖y‖ + 1)) ^ β⁻¹), lt_min (by linarith) hq',
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    calc
      min ((1 - T) / 2) ((ρ / (‖y‖ + 1)) ^ β⁻¹) ^ β * ‖y‖
          ≤ ((ρ / (‖y‖ + 1)) ^ β⁻¹) ^ β * ‖y‖ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (le_min (by linarith) hq'.le)
          (min_le_right _ _) hβ.le) (norm_nonneg y)
      _ = ρ / (‖y‖ + 1) * ‖y‖ := by rw [Real.rpow_inv_rpow hq.le hβ.ne']
      _ < ρ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), mul_add, mul_one]
        linarith
  have hτβ : 0 < τ ^ β := Real.rpow_pos_of_pos hτ0 β
  have hx : ‖τ ^ β • y‖ < ρ := by rwa [norm_smul, Real.norm_of_nonneg hτβ.le]
  have hback : (1 - (1 - τ)) ^ (-β) • τ ^ β • y = y := by
    rw [sub_sub_cancel, smul_smul, ← Real.rpow_add hτ0, neg_add_cancel, Real.rpow_zero,
      one_smul]
  have hb := hM (1 - τ) (τ ^ β • y) (by linarith) (by linarith) hx
  rw [hu (1 - τ) (τ ^ β • y) (by linarith) (by linarith) hx, hback, sub_sub_cancel, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hτ0.le _), mul_comm M] at hb
  exact le_of_mul_le_mul_left hb (Real.rpow_pos_of_pos hτ0 _)

end Decay

/-! ## Self-similar fields whose profile solves the eigen-equation -/

section Field

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A self-similar field that is bounded on a sphere, with a profile that solves the
eigen-equation, is zero.** Let `E` be a finite-dimensional real inner product space, `F` a real
normed space, `U : E → F` a `C²` map, `ν ≥ 0`, `α > 0`, `β > 0`, `r₀ > 0`, `T < 1` and `M` real.
If `α • U y + β • D U (y) y - ν • Δ U (y) = 0` for every `y`, and
`u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` and `‖u (t, x)‖ ≤ M` for every `T < t < 1` and
every `x` with `‖x‖ = r₀`, then `U = 0`.

Why it matters: the hypothesis at infinity of the Liouville theorem is replaced by a bound for
the field on one sphere.
Idea of the proof: `tendsto_profile_cocompact` and `eq_zero_of_drift_eigen_vector`. -/
theorem eq_zero_of_drift_eigen_of_bounded_on_sphere {u : ℝ × E → F} {U : E → F}
    {ν α β T r₀ M : ℝ} (hU : ContDiff ℝ 2 U) (hν : 0 ≤ ν) (hα : 0 < α) (hβ : 0 < β)
    (hr₀ : 0 < r₀) (hT : T < 1) (h : ∀ y, α • U y + β • fderiv ℝ U y y - ν • Δ U y = 0)
    (hu : ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ = r₀ →
      u (t, x) = (1 - t) ^ (-α) • U ((1 - t) ^ (-β) • x))
    (hM : ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ = r₀ → ‖u (t, x)‖ ≤ M) : U = 0 :=
  eq_zero_of_drift_eigen_vector hU hν hα (tendsto_profile_cocompact hα hβ hr₀ hT hu hM) h

/-- **A self-similar field that grows at most at the self-similar rate, with a profile that
solves the eigen-equation, is zero.** Let `E` be a finite-dimensional real inner product space,
`F` a real normed space, `U : E → F` a `C²` map, `ν ≥ 0`, `α > 0`, `β > 0`, `ρ > 0`, `T < 1` and
`M` real. If `α • U y + β • D U (y) y - ν • Δ U (y) = 0` for every `y`, and
`u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` and `‖u (t, x)‖ ≤ M * (1 - t)^(-α)` for every
`T < t < 1` and every `x` with `‖x‖ < ρ`, then `U = 0`.

Why it matters: the hypothesis at infinity is replaced by the self-similar rate of the field
on a cylinder; `eq_zero_of_residual_eq_zero` of `OffCritical.lean` uses this form.
Idea of the proof: `norm_profile_le_of_rate` and `eq_zero_of_drift_eigen_vector_of_bounded`. -/
theorem eq_zero_of_drift_eigen_of_rate {u : ℝ × E → F} {U : E → F} {ν α β T ρ M : ℝ}
    (hU : ContDiff ℝ 2 U) (hν : 0 ≤ ν) (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ) (hT : T < 1)
    (h : ∀ y, α • U y + β • fderiv ℝ U y y - ν • Δ U y = 0)
    (hu : ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ < ρ →
      u (t, x) = (1 - t) ^ (-α) • U ((1 - t) ^ (-β) • x))
    (hM : ∀ (t : ℝ) (x : E), T < t → t < 1 → ‖x‖ < ρ → ‖u (t, x)‖ ≤ M * (1 - t) ^ (-α)) :
    U = 0 :=
  eq_zero_of_drift_eigen_vector_of_bounded hU hν hα hβ.le
    ⟨M, norm_profile_le_of_rate hβ hρ hT hu hM⟩ h

end Field

/-! ## A solution that is not zero -/

/-- **A solution that is not zero.** On the real line, for all real `a` and `ν`, the function
`φ y = exp (a * y ^ 2)` solves the eigen-equation with `α = β = 2 * a * ν`, in the form of
`eq_zero_of_drift_eigen`: `(2 * a * ν) * φ y + (2 * a * ν) * D φ (y) y = ν * Δ φ (y)` for
every `y`.

Why it matters: with it the examples below show that neither the hypotheses at infinity nor
`α > 0` can be dropped from the Liouville theorems.
Idea of the proof: compute the first and the second derivative of the Gaussian. -/
theorem gaussian_drift_eigen (a ν y : ℝ) :
    2 * a * ν * Real.exp (a * y ^ 2) +
        2 * a * ν * fderiv ℝ (fun z : ℝ ↦ Real.exp (a * z ^ 2)) y y =
      ν * Δ (fun z : ℝ ↦ Real.exp (a * z ^ 2)) y := by
  have h₁ : ∀ z : ℝ, HasDerivAt (fun z : ℝ ↦ Real.exp (a * z ^ 2))
      (Real.exp (a * z ^ 2) * (a * (2 * z))) z := fun z ↦ by
    simpa using HasDerivAt.exp ((hasDerivAt_pow 2 z).const_mul a)
  have hd : deriv (fun z : ℝ ↦ Real.exp (a * z ^ 2)) =
      fun z ↦ Real.exp (a * z ^ 2) * (a * (2 * z)) := funext fun z ↦ (h₁ z).deriv
  have h₂ : HasDerivAt (fun z : ℝ ↦ Real.exp (a * z ^ 2) * (a * (2 * z)))
      (Real.exp (a * y ^ 2) * (a * (2 * y)) * (a * (2 * y)) +
        Real.exp (a * y ^ 2) * (a * (2 * 1))) y :=
    (h₁ y).fun_mul (((hasDerivAt_id' y).const_mul 2).const_mul a)
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
    hd, h₂.deriv, fderiv_eq_smul_deriv, hd, smul_eq_mul]
  ring

-- Two uses of the Liouville theorems, which show that their hypotheses at infinity cannot be
-- dropped. For `a > 0` the function `y ↦ exp (a * y ^ 2)` is a nonzero `C²` solution of the
-- eigen-equation with `ν = 1` and `α = β = 2 * a > 0` (`gaussian_drift_eigen`). So it is not
-- bounded, by `eq_zero_of_drift_eigen_of_bounded`, and it does not tend to zero at infinity,
-- by `eq_zero_of_drift_eigen`.
example {a : ℝ} (ha : 0 < a) : ¬ ∃ C, ∀ y : ℝ, |Real.exp (a * y ^ 2)| ≤ C := fun h ↦
  (Real.exp_pos (a * 0 ^ 2)).ne' <| congrFun (eq_zero_of_drift_eigen_of_bounded (by fun_prop)
    zero_le_one (by positivity) (by positivity) h fun y ↦ gaussian_drift_eigen a 1 y) 0

example {a : ℝ} (ha : 0 < a) :
    ¬ Tendsto (fun y : ℝ ↦ Real.exp (a * y ^ 2)) (cocompact ℝ) (𝓝 0) := fun h ↦
  (Real.exp_pos (a * 0 ^ 2)).ne' <| congrFun (eq_zero_of_drift_eigen (by fun_prop)
    zero_le_one (by positivity) h fun y ↦ gaussian_drift_eigen a 1 y) 0

-- The hypothesis `α > 0` cannot be dropped. For `a < 0` the function `y ↦ exp (a * y ^ 2)` is
-- `C²`, tends to zero at infinity, solves the eigen-equation with `ν = 1` and
-- `α = β = 2 * a < 0`, and is not zero.
example {a : ℝ} (ha : a < 0) :
    ContDiff ℝ 2 (fun y : ℝ ↦ Real.exp (a * y ^ 2)) ∧
      Tendsto (fun y : ℝ ↦ Real.exp (a * y ^ 2)) (cocompact ℝ) (𝓝 0) ∧
      (∀ y : ℝ, 2 * a * 1 * Real.exp (a * y ^ 2) +
        2 * a * 1 * fderiv ℝ (fun z : ℝ ↦ Real.exp (a * z ^ 2)) y y =
          1 * Δ (fun z : ℝ ↦ Real.exp (a * z ^ 2)) y) ∧
      (fun y : ℝ ↦ Real.exp (a * y ^ 2)) ≠ 0 := by
  refine ⟨by fun_prop, ?_, fun y ↦ gaussian_drift_eigen a 1 y, fun h ↦
    (Real.exp_pos (a * 0 ^ 2)).ne' (congrFun h 0)⟩
  have h₁ : Tendsto (fun y : ℝ ↦ a * ‖y‖ ^ 2) (cocompact ℝ) atBot :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).const_mul_atTop_of_neg ha
  simpa only [Real.norm_eq_abs, sq_abs, Function.comp_def] using Real.tendsto_exp_atBot.comp h₁

end NavierStokes.SelfSimilar.Liouville
