/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/LocalizedAmplitudeComparison.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.PhysicalGrowthPropagator
public import Euler.Torus.Flow.ParentCoframeEstimates
public import Euler.Torus.Hierarchy.OscillatoryHierarchySolve
public import Euler.Torus.Hierarchy.OscillatoryLabelRegularity
public import Euler.Torus.Hierarchy.WavePressureCenter
public import Euler.Torus.Launch.ActivationProfiles
public import Euler.Torus.Launch.FirstWaveInitialization
public import Euler.Torus.Limit.EulerLimitClosure
public import Euler.Torus.Schedule.InductionScales
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# From the origin to nearby labels: the comparison behind Lemma 5.3

The amplification controls the seed of a wave only at the origin, and these tools carry the two
conditions there to nearby labels. `TorusEuler.weighted_near_label_difference_norm_le` bounds the
difference of solutions of two linear equations with nearby coefficients, relative to a weight `g`,
when the solutions of one grow by at most a factor `K` relative to `g`.
`TorusEuler.localized_coupling_positive`: if `‖M‖ ≤ D`, `k₀·M₀a₀ ≥ D⁻¹|k₀||a₀|` and `k`, `a`, `M`
are within `δ ≤ 1/(8D²)` of `k₀`, `a₀`, `M₀`, relatively for `k` and `a`, then
`k·Ma ≥ (2D)⁻¹|k₀||a₀|`. `Euler.Torus.Amplification.LocalizedSeed` puts them together.

## Motivation

A step of the construction adds a localized wave over a truncated parent (Section 5 of the
paper). The seed `𝐚(t, a)` of the wave is needed at every label `a` of the envelope, but the
amplification of Section 2 controls it only at the origin. Lemma 5.3 (Section 5.4) closes this
gap. It asserts (5.19): for `|a| ≤ 2ℓ_*` the seed is at most twice its size at the origin, and
`κ·M𝐚` stays positive. Its hypotheses are the two conditions (5.5) at the origin.

How are the two conditions carried from the origin to the nearby labels, and why do they hold
for the waves of the construction? This module proves the tools for the relative propagation
of the localized seed: a weighted comparison of the solutions of two nearby linear equations,
the perturbation of the coupling `κ·M𝐚`, the seed equation in the coordinates of a fixed plane
(5.18), the two conditions (5.5) for the first wave (Lemma 6.1) and for a later wave ((6.7) in
Section 6.2), the Lipschitz dependence of the coefficients on the label, and the factor
`h = λ^(-1/2)` that the profile contributes to the size (5.22) of the leading oscillation.

In the proof of Theorem 1.1 every step of the induction (Theorem 7.1) uses (5.19) in two ways.
The size of the seed gives the size (5.22) of the leading oscillation, on which the bounds for
all levels of the expansion rest. The sign of `κ·M𝐚` bounds the Hessian of the leading pressure
from above (5.51), which keeps the coercivity (5.2) for the mean equation of the next step.

## The idea

At a label `a` the seed solves the seed equation (3.2), `𝐚' = -M𝐚 + 2(κ·M𝐚/|κ|²)κ`, with
`κ = (D_aX)⁻ᵀk_*` and `M = ∇U∘X` built from the flow of the parent. These coefficients differ
from their values at the origin by at most a power of `D` times `|a|`, where `D` bounds the
deformation and the derivatives of the parent. The plane `κ^⊥` in which the seed lies depends
on the label, so the equation is written in coordinates of the fixed plane `k_*^⊥`. Let `J` be
the deformation `D_aX(t, a)` restricted to that plane and `R` the map that projects onto `κ^⊥`
and reads the coordinates, so `R J = Id` and `J R = Id - P_κ`. Since `J' = M J`, the seed is
`J v` with `v' = -2 R M J v`. This is (5.18) without source.

The first condition (5.5) says that at the origin no transverse solution of the seed equation
grows faster than the seed by more than the factor `D`: `|b(t)|/γ(t) ≤ D |b(t')|/γ(t')` for
`t' ≤ t`. In the fixed coordinates the factor becomes `D³`. A solution at the label `a` solves
the equation of the origin with a small source. By the variation of constants and Gronwall's
inequality on a time interval of length at most one, the difference of the two solutions,
divided by `γ`, is at most `K` times its initial value plus `e K² d` times the initial size.
Here `K` is the factor at the origin and `d` bounds the difference of the coefficients. No bound
on `γ` itself enters, since the hypothesis at the origin only compares two values of `γ`.

The coupling `κ·M𝐚` is linear in each of `κ`, `M`, `𝐚`. Relative errors `δ` of `κ` and of `𝐚`
and an error `δ` of `M` change it by at most `4Dδ|κ₀||𝐚₀|`, where the index `0` marks the values
at the origin. The second condition (5.5) is `κ₀·M₀𝐚₀ ≥ D⁻¹|κ₀||𝐚₀|`. So for `δ ≤ 1/(8D²)` the
coupling stays at least `(2D)⁻¹|κ₀||𝐚₀|`.

For the first wave over the shear the growth factor is at most `2` and the first coupling is
at least `π`, because the time is short: `T ‖B_s‖ ≤ 1/8`. For a later wave the two conditions
are the propagator bound and the lower bound for the first coupling of Lemma 2.5, read on the
physical time interval of the wave.

## Main results

* **lemma** `TorusEuler.weighted_near_label_difference_norm_le`: in a Banach space, on `[a, b]`
  with `b - a ≤ 1`, let `A` and `A₁` be continuous families of bounded operators with
  `‖A₁ - A‖ ≤ d`, and `g` a positive weight with a continuous derivative. If every solution of
  `z' = A z` satisfies `|z(v)|/g(v) ≤ K |z(u)|/g(u)` for `u ≤ v`, and `K d ≤ 1`, then solutions
  of `x' = A₁ x` and `y' = A y` satisfy
  `|x(t) - y(t)|/g(t) ≤ K |x(a) - y(a)|/g(a) + e K² (|x(a)|/g(a)) d`.
* **lemma** `TorusEuler.localized_coupling_positive`: in a real inner product space let
  `‖M‖ ≤ D`, `D ≥ 1`, `0 ≤ δ ≤ 1/(8D²)`, `|k - k₀| ≤ δ|k₀|`, `|a - a₀| ≤ δ|a₀|`, `‖M - M₀‖ ≤ δ`
  and `k₀·M₀a₀ ≥ D⁻¹|k₀||a₀|` with `k₀, a₀ ≠ 0`. Then `|a₀|/2 ≤ |a| ≤ 2|a₀|`, the same for `k`,
  `k·Ma ≥ (2D)⁻¹|k₀||a₀| > 0` and `k·Ma ≥ (8D)⁻¹|k||a|`.
* **definition** `TorusEuler.fixedTransverseGenerator`: the operator `-2 R M J` of the seed
  equation in fixed coordinates.
* **lemma** `TorusEuler.hasDerivWithinAt_fixedTransverse_lift` and
  `TorusEuler.weighted_fixedTransverse_forward`: let `J' = M J`, `R J = Id` and let `J R` be the
  projection onto `k^⊥`. A solution `x` of `x' = -2 R M J x` gives the solution `J x` of the seed
  equation. If all solutions `b` of the seed equation with `k·b = 0` satisfy
  `|b(v)|/g(v) ≤ K |b(u)|/g(u)` for `u ≤ v`, and `‖J‖ ≤ D_J`, `‖R‖ ≤ D_R`, then
  `|x(v)|/g(v) ≤ D_R K D_J |x(u)|/g(u)`.
* **family** `TorusEuler.FirstWaveOrigin.localized_center_estimates`: for every first wave at
  the origin over the stationary shear (6.1) on `[0, T]`, with `|s| ≤ 1`, `T ‖B_s‖ ≤ 1/8` and
  frequency `> 0`, and for every `D ≥ 2`, the two conditions (5.5) hold on `[0, T]`. This is
  Lemma 6.1 of the paper without the bounds for the strength.
* **family** (a wave after the first)
  `TorusEuler.MovingWaveVector.PhysicalAmplification.exists_localized_center_estimates_threshold`:
  there is `N ≥ 240` such that, for every growing wave with its crossing on a normalized
  interval of length `T ≥ 2`, under the smallness (2.5) with a natural number `C₀ ≥ N`, and for
  every `D` with `D ≥ 252 e S` and `D ≥ 2/(νε)`, the two conditions (5.5) hold on the physical
  time interval of the wave. This is (6.7) with the constant `252 e`.
* **all** `TorusEuler.IsLabelFlowOn.center_coframe_covector_eq`: for every velocity of class
  `C²` on `[0, T] × ℝ³` that is periodic and odd, with label flow `X`: a solution `κ` of
  `κ' = -(∇U(t, 0))ᵀκ` on `[t₀, T]` is the transport `(D_aX(t, 0))⁻ᵀ k_*` of
  `k_* = (D_aX(t₀, 0))ᵀ κ(t₀)`, and `k_* ≠ 0` if `κ(t₀) ≠ 0`.
* **all** `TorusEuler.exists_parent_coefficient_label_lipschitz`: for every sequence `R_n ≥ 0`
  there is `C` such that every smooth periodic velocity `U` on `[0, T]`, `T ≤ 1`, with label
  flow `X`, `‖(D_aX)^(±1)‖ ≤ D`, `D ≥ 1`, and `‖∇ᵏU‖ ≤ R_n Dᵏ` for `1 ≤ k ≤ n`, satisfies at
  every time and for any two labels `a`, `b`: the deformation `D_aX(t, ·)`, its inverse and
  `M = ∇U∘X` are Lipschitz in the label with the constants `C D⁶`, `C D⁸`, `C D⁷`; a
  transported wave vector `κ = (D_aX)⁻ᵀk` that is not zero has
  `|κ(a) - κ(b)| ≤ C D¹¹ |a - b| |κ(b)|`; and the projection onto `κ^⊥` is Lipschitz with the
  constant `C D²⁴`.
* **family** `TorusEuler.exists_switchedLeadingProfile_scaledJetBounds`: for each order `n`
  there is `C` such that, at a fixed time, for every frequency `λ ≥ 1` and the width
  `h = λ^(-1/2)`: if the slow factor `χ g 𝐚` of the leading oscillation and the slow factor of
  `λ` times its pressure have derivatives up to the order `n` in the label scaled by `ℓ` of
  size at most `U γ λ^(-3/4)` and `Q γ λ^(-3/4)`, then the leading oscillation `χ g 𝐚 F_h` and
  `λ` times its pressure have derivatives up to the order `n` in the scaled label and the
  scaled phase of size at most `C U γ λ^(-5/4)` and `C Q γ λ^(-5/4)`.

## Relations

The weighted Duhamel estimate is `TorusEuler.weighted_linearODE_perturbation_bounds`
(`Euler.Torus.Hierarchy.OscillatoryLabelRegularity`), and the projection onto `κ^⊥` is
`TorusEuler.oscillatoryTransverseProjection` (`Euler.Torus.Hierarchy.OscillatoryHierarchySolve`).
The seed equation is written with `TorusEuler.affineWaveAmplitudeOperator`
(`Euler.Torus.Affine.Propagation`). The first wave is `TorusEuler.FirstWaveOrigin`, with
`TorusEuler.FirstWaveOrigin.weighted_forward` and
`TorusEuler.FirstWaveOrigin.first_coupling_lower` (`Euler.Torus.Launch.FirstWaveInitialization`).
For a later wave the first condition is
`TorusEuler.MovingWaveVector.PhysicalAmplification.exists_physical_growth_bound_threshold`
(`Euler.Torus.Amplification.PhysicalGrowthPropagator`), which is the propagator bound of
Lemma 2.5, and the second is the lower bound `ν₊ ≥ νε/2` of the same lemma, a field of the
record `TorusEuler.MovingWaveVector.PhysicalAmplification.GrowingCrossing`
(`Euler.Torus.Amplification.PhysicalAmplificationCrossing`). The derivatives of the
coefficients of a parent are `TorusEuler.exists_parent_coefficientJetBounds`
(`Euler.Torus.Flow.ParentCoframeEstimates`), and the profile of Lemma 3.1 is
`TorusEuler.waveProfile` (`Euler.Torus.Phase.WaveProfile`).

`Euler.Torus.Amplification.LocalizedSeed` puts the tools together and constructs the seed with
(5.19). `Euler.Torus.Amplification.LaterPhysicalAmplification` uses
`IsLabelFlowOn.center_coframe_covector_eq` to write the wave vector of a later wave as the
transport of a constant vector `k_*`, as in Subsection 6.2. The fixed coordinates are used
again for the derivatives of the seed in `Euler.Torus.Hierarchy.SeedDerivativeBudgets` and
`Euler.Torus.Hierarchy.TransverseBudgets`. The bound for the product with the profile is used
in `Euler.Torus.Hierarchy.SeedDerivativeBudgets` and
`Euler.Torus.Launch.FirstWaveDerivativeBudgets`.

## What stays open

The module does not construct the seed and does not state (5.19); both are in
`Euler.Torus.Amplification.LocalizedSeed`. The bounds on the parent, for the deformation of its
flow and for the derivatives of its velocity, are hypotheses here; the induction supplies them.
The estimates (5.20) to (5.22) of Lemma 5.3 are not in this module. They are the subject of
modules of the folder `Hierarchy`. For (5.22) this module only has the step from the slow factor
to the product with the profile, at a fixed time and without derivatives in time.
-/

@[expose] public section

open ContinuousLinearMap Set MeasureTheory
open scoped ContDiff InnerProductSpace
open NormedSpace (normalize)

namespace TorusEuler

section LocalizedDuhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The weighted difference between solutions at a nearby label and at the
center is controlled by the initial difference and the coefficient change.

Let `A` and `A₁` be continuous families of bounded operators of a Banach space on `[a, b]`,
`b - a ≤ 1`, with `‖A₁ u - A u‖ ≤ d`, and let `g` be positive on `[a, b]` with a continuous
derivative. Suppose every solution `z` of `z' = A z` on `[a, b]` satisfies
`‖z v‖ / g v ≤ K * (‖z u‖ / g u)` for `a ≤ u ≤ v ≤ b`, with `K ≥ 0` and `K * d ≤ 1`. If
`x' = A₁ x` and `y' = A y` on `[a, b]`, then for every `t ∈ [a, b]`
`‖x t - y t‖ / g t ≤ K * (‖x a - y a‖ / g a) + e * K ^ 2 * (‖x a‖ / g a) * d`.

In the proof of (5.19) of the paper, `A` is the operator of the seed equation at the origin in
fixed coordinates, `A₁` the one at a nearby label, `g` the size of the seed at the origin and
`d` a bound for the difference of the two operators. The construction of the localized seed,
`TorusEuler.LocalizedAmplitude.exists_seedOn_of_coframe_bounds`, uses this bound. The proof
applies `weighted_linearODE_perturbation_bounds` to `x`, which solves `z' = A z` with the source
`(A₁ - A) x`, and bounds the Gronwall factor `exp(K (t - a) d)` by `e`. -/
theorem weighted_near_label_difference_norm_le
    {A A₁ : ℝ → E →L[ℝ] E} {g dg : ℝ → ℝ} {x y : ℝ → E}
    {a b t K d : ℝ}
    (hK : 0 ≤ K) (hd : 0 ≤ d) (hT : b - a ≤ 1) (hsmall : K * d ≤ 1)
    (hA : ContinuousOn A (Icc a b)) (hA₁ : ContinuousOn A₁ (Icc a b))
    (hchange : ∀ u ∈ Icc a b, ‖A₁ u - A u‖ ≤ d)
    (hg₀ : ∀ u ∈ Icc a b, 0 < g u)
    (hg : ∀ u ∈ Icc a b, HasDerivWithinAt g (dg u) (Icc a b) u)
    (hdg : ContinuousOn dg (Icc a b))
    (hCenter : ∀ z : ℝ → E,
      (∀ u ∈ Icc a b, HasDerivWithinAt z (A u (z u)) (Icc a b) u) →
      ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, ‖z v‖ / g v ≤ K * (‖z u‖ / g u))
    (hx : ∀ u ∈ Icc a b, HasDerivWithinAt x (A₁ u (x u)) (Icc a b) u)
    (hy : ∀ u ∈ Icc a b, HasDerivWithinAt y (A u (y u)) (Icc a b) u)
    (ht : t ∈ Icc a b) :
    ‖x t - y t‖ / g t ≤ K * (‖x a - y a‖ / g a) +
      Real.exp 1 * K ^ 2 * (‖x a‖ / g a) * d := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hx' (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt x (A u (x u) + (A₁ u - A u) (x u)) (Icc a b) u := by
    simpa only [sub_apply, add_sub_cancel] using hx u hu
  let D := ∫ u in a..t, (fun _ : ℝ => d) u
  have hDeq : D = (t - a) * d := by
    simp only [D, intervalIntegral.integral_const, smul_eq_mul]
  have hD₀ : 0 ≤ D := by
    rw [hDeq]
    exact mul_nonneg (sub_nonneg.mpr ht.1) hd
  have hD : D ≤ d := by
    rw [hDeq]
    exact mul_le_of_le_one_left hd ((sub_le_sub_right ht.2 a).trans hT)
  have hExp : Real.exp (K * D) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hD hK).trans hsmall)
  have h := (weighted_linearODE_perturbation_bounds hK hA (hA₁.sub hA)
    continuousOn_const hchange hg₀ hg hdg hCenter hx' hy ht).2
  have hbase : 0 ≤ K ^ 2 * (‖x a‖ / g a) :=
    mul_nonneg (sq_nonneg K) (div_nonneg (norm_nonneg _) (hg₀ a ha).le)
  refine h.trans (add_le_add_right ?_ _)
  calc
    K ^ 2 * (‖x a‖ / g a) * Real.exp (K * D) * D ≤
        K ^ 2 * (‖x a‖ / g a) * Real.exp 1 * d :=
      mul_le_mul (mul_le_mul_of_nonneg_left hExp hbase) hD hD₀
        (mul_nonneg hbase (Real.exp_nonneg _))
    _ = Real.exp 1 * K ^ 2 * (‖x a‖ / g a) * d := by ring

end LocalizedDuhamel

section NearLabelContraction

variable {E : Type*} [NormedAddCommGroup E]

/-- A relative perturbation of a vector controls both its lower and upper norm. -/
theorem localized_norm_bounds {x x₀ : E} {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hx : ‖x - x₀‖ ≤ δ * ‖x₀‖) :
    ‖x₀‖ / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * ‖x₀‖ := by
  have hdiff : ‖x - x₀‖ ≤ ‖x₀‖ / 2 := hx.trans (by
    simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hδ (norm_nonneg x₀))
  have hlow : ‖x₀‖ ≤ ‖x‖ + ‖x - x₀‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le x (x - x₀)
  have hupp : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - x₀) x₀
  constructor <;> linarith [norm_nonneg x₀]

variable [InnerProductSpace ℝ E]

/-- The physical first-coupling contraction changes at most linearly under
relative changes of wave vector and amplitude and an absolute change of gradient. -/
theorem localized_couplingDifference_le {k k₀ a a₀ : E} {M M₀ : E →L[ℝ] E} {δ D : ℝ}
    (hD : 1 ≤ D) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1) (hM : ‖M‖ ≤ D)
    (hk : ‖k - k₀‖ ≤ δ * ‖k₀‖) (ha : ‖a - a₀‖ ≤ δ * ‖a₀‖)
    (hMdiff : ‖M - M₀‖ ≤ δ) :
    |⟪k, M a⟫_ℝ - ⟪k₀, M₀ a₀⟫_ℝ| ≤ (4 * D * δ) * (‖k₀‖ * ‖a₀‖) := by
  have hDa : ‖a‖ ≤ 2 * ‖a₀‖ := by
    calc
      ‖a‖ ≤ ‖a - a₀‖ + ‖a₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (a - a₀) a₀
      _ ≤ δ * ‖a₀‖ + ‖a₀‖ := add_le_add ha le_rfl
      _ ≤ 2 * ‖a₀‖ := by
        linarith [mul_le_mul_of_nonneg_right hδ (norm_nonneg a₀)]
  have hMD (x : E) : ‖M x‖ ≤ D * ‖x‖ :=
    (M.le_opNorm x).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg x))
  have h₁ : |⟪k - k₀, M a⟫_ℝ| ≤ (δ * ‖k₀‖) * (D * (2 * ‖a₀‖)) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    apply mul_le_mul hk ((hMD a).trans (mul_le_mul_of_nonneg_left hDa (by linarith)))
      (norm_nonneg _) (by positivity)
  have h₂ : |⟪k₀, M (a - a₀)⟫_ℝ| ≤ ‖k₀‖ * (D * (δ * ‖a₀‖)) :=
    (abs_real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
      ((hMD (a - a₀)).trans (mul_le_mul_of_nonneg_left ha (by linarith))) (norm_nonneg _)
  have h₃ : |⟪k₀, (M - M₀) a₀⟫_ℝ| ≤ ‖k₀‖ * (δ * ‖a₀‖) :=
    (abs_real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
      (((M - M₀).le_opNorm a₀).trans (mul_le_mul_of_nonneg_right hMdiff (norm_nonneg _)))
      (norm_nonneg _)
  have hsplit : ⟪k, M a⟫_ℝ - ⟪k₀, M₀ a₀⟫_ℝ =
      ⟪k - k₀, M a⟫_ℝ + ⟪k₀, M (a - a₀)⟫_ℝ + ⟪k₀, (M - M₀) a₀⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, map_sub, sub_apply]
    ring
  calc
    _ ≤ |⟪k - k₀, M a⟫_ℝ| + |⟪k₀, M (a - a₀)⟫_ℝ| + |⟪k₀, (M - M₀) a₀⟫_ℝ| := by
      rw [hsplit]
      exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ (δ * ‖k₀‖) * (D * (2 * ‖a₀‖)) + ‖k₀‖ * (D * (δ * ‖a₀‖)) +
        ‖k₀‖ * (δ * ‖a₀‖) := add_le_add (add_le_add h₁ h₂) h₃
    _ = ((3 * D + 1) * δ) * (‖k₀‖ * ‖a₀‖) := by ring
    _ ≤ _ := by gcongr; linarith

/-- The central coupling lower bound survives nearby label perturbations.
Besides the strict sign in (5.19), this gives the comparison of the wave-vector
and seed norms and a quantitative normalized coupling lower bound.

In a real inner product space let `D ≥ 1`, `0 ≤ δ ≤ (8 D²)⁻¹`, `‖M‖ ≤ D`, `k₀ ≠ 0`, `a₀ ≠ 0`,
`‖k - k₀‖ ≤ δ ‖k₀‖`, `‖a - a₀‖ ≤ δ ‖a₀‖`, `‖M - M₀‖ ≤ δ` and `D⁻¹ ‖k₀‖ ‖a₀‖ ≤ ⟪k₀, M₀ a₀⟫`.
Then `‖a₀‖ / 2 ≤ ‖a‖ ≤ 2 ‖a₀‖`, `‖k₀‖ / 2 ≤ ‖k‖ ≤ 2 ‖k₀‖`, `(2 D)⁻¹ ‖k₀‖ ‖a₀‖ ≤ ⟪k, M a⟫`,
`0 < ⟪k, M a⟫` and `(8 D)⁻¹ ≤ ⟪k, M a⟫ / (‖k‖ ‖a‖)`.

Here the index `0` stands for the origin, where the hypothesis is the second condition (5.5) of
the paper, and `k`, `a`, `M` are the wave vector, the seed and the gradient at a nearby label.
The construction of the localized seed uses this bound for the second half of (5.19). The
proof: by `localized_couplingDifference_le` the coupling changes by at most
`4 D δ ‖k₀‖ ‖a₀‖ ≤ (2 D)⁻¹ ‖k₀‖ ‖a₀‖`, and each norm changes by at most the factor two. -/
theorem localized_coupling_positive {k k₀ a a₀ : E} {M M₀ : E →L[ℝ] E} {δ D : ℝ}
    (hD : 1 ≤ D) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ (8 * D ^ 2)⁻¹) (hM : ‖M‖ ≤ D)
    (hk₀ : 0 < ‖k₀‖) (ha₀ : 0 < ‖a₀‖)
    (hk : ‖k - k₀‖ ≤ δ * ‖k₀‖) (ha : ‖a - a₀‖ ≤ δ * ‖a₀‖)
    (hMdiff : ‖M - M₀‖ ≤ δ)
    (hcenter : D⁻¹ * (‖k₀‖ * ‖a₀‖) ≤ ⟪k₀, M₀ a₀⟫_ℝ) :
    (‖a₀‖ / 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 2 * ‖a₀‖) ∧
    (‖k₀‖ / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * ‖k₀‖) ∧
    (2 * D)⁻¹ * (‖k₀‖ * ‖a₀‖) ≤ ⟪k, M a⟫_ℝ ∧
    0 < ⟪k, M a⟫_ℝ ∧
    (8 * D)⁻¹ ≤ ⟪k, M a⟫_ℝ / (‖k‖ * ‖a‖) := by
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hDsq : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hδ' : δ ≤ 1 / 2 :=
    hδ.trans (by
      rw [one_div]
      exact inv_anti₀ (show (0 : ℝ) < 2 by norm_num)
        (show (2 : ℝ) ≤ 8 * D ^ 2 by linarith))
  have haNorm := localized_norm_bounds hδ' ha
  have hkNorm := localized_norm_bounds hδ' hk
  have hcoeff : (4 * D * δ) ≤ (2 * D)⁻¹ := by
    calc
      _ ≤ 4 * D * (8 * D ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hδ (by positivity)
      _ = _ := by field_simp; ring
  have herr := (localized_couplingDifference_le hD hδ₀
    (hδ'.trans (by norm_num)) hM hk ha hMdiff).trans
      (mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ ‖k₀‖ * ‖a₀‖))
  have hhalf : (2 * D)⁻¹ + (2 * D)⁻¹ = D⁻¹ := by field_simp; ring
  have hraw : (2 * D)⁻¹ * (‖k₀‖ * ‖a₀‖) ≤ ⟪k, M a⟫_ℝ := by
    have heq : (2 * D)⁻¹ * (‖k₀‖ * ‖a₀‖) + (2 * D)⁻¹ * (‖k₀‖ * ‖a₀‖) =
        D⁻¹ * (‖k₀‖ * ‖a₀‖) := by rw [← add_mul, hhalf]
    linarith only [neg_abs_le (⟪k, M a⟫_ℝ - ⟪k₀, M₀ a₀⟫_ℝ), herr, heq, hcenter]
  have hkpos : 0 < ‖k‖ := (half_pos hk₀).trans_le hkNorm.1
  have hapos : 0 < ‖a‖ := (half_pos ha₀).trans_le haNorm.1
  refine ⟨haNorm, hkNorm, hraw, (by positivity : 0 < (2 * D)⁻¹ * (‖k₀‖ * ‖a₀‖)).trans_le hraw,
    (le_div_iff₀ (mul_pos hkpos hapos)).2 ?_⟩
  calc
    _ ≤ (8 * D)⁻¹ * ((2 * ‖k₀‖) * (2 * ‖a₀‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hkNorm.2 haNorm.2 hapos.le (by positivity)) (by positivity)
    _ = (2 * D)⁻¹ * (‖k₀‖ * ‖a₀‖) := by field_simp; ring
    _ ≤ _ := hraw

end NearLabelContraction

section FixedTransverse

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The homogeneous operator of the seed equation in fixed transverse
coordinates. The map `R` projects onto the moving transverse plane and
then reads its coordinates.

It is the operator `-2 R M J`, so the equation in fixed coordinates is `x' = -2 R M J x`. This
is (5.18) of the paper without source: there `J` is the deformation of the flow restricted to
the fixed plane, `R` is its pseudo-inverse, and `2 R M J` stands on the left side. The seed is
recovered as `J x` (`hasDerivWithinAt_fixedTransverse_lift`). -/
noncomputable def fixedTransverseGenerator (M : E →L[ℝ] E) (J : S →L[ℝ] E)
    (R : E →L[ℝ] S) : S →L[ℝ] S :=
  (-2 : ℝ) • R.comp (M.comp J)

/-- If `M`, `J` and `R` depend continuously on the time in a set `I`, then so does the operator
`fixedTransverseGenerator (M t) (J t) (R t)` of the seed equation in fixed coordinates. -/
theorem continuousOn_fixedTransverseGenerator
    {M : ℝ → E →L[ℝ] E} {J : ℝ → S →L[ℝ] E} {R : ℝ → E →L[ℝ] S}
    {I : Set ℝ} (hM : ContinuousOn M I) (hJ : ContinuousOn J I) (hR : ContinuousOn R I) :
    ContinuousOn (fun t => fixedTransverseGenerator (M t) (J t) (R t)) I :=
  (continuousOn_const (c := (-2 : ℝ))).smul (hR.clm_comp (hM.clm_comp hJ))

/-- The two coordinate identities identify the image of the lift as a
subspace of the moving transverse plane. -/
theorem inner_fixedTransverse_lift_eq_zero {k : E} (hk : k ≠ 0)
    {J : S →L[ℝ] E} {R : E →L[ℝ] S}
    (hRJ : R.comp J = ContinuousLinearMap.id ℝ S)
    (hJR : J.comp R = oscillatoryTransverseProjection k) (z : S) :
    ⟪k, J z⟫_ℝ = 0 := by
  have hLeft : R (J z) = z := DFunLike.congr_fun hRJ z
  have hRight : J (R (J z)) = oscillatoryTransverseProjection k (J z) :=
    DFunLike.congr_fun hJR (J z)
  rw [hLeft] at hRight
  rw [hRight]
  exact inner_oscillatoryTransverseProjection k (J z) hk

/-- Reading the projected initial seed is the same as reading the original
vector, because the reader already includes transverse projection. -/
theorem fixedTransverse_read_projection {k : E} {J : S →L[ℝ] E} {R : E →L[ℝ] S}
    (hRJ : R.comp J = ContinuousLinearMap.id ℝ S)
    (hJR : J.comp R = oscillatoryTransverseProjection k) (z : E) :
    R (oscillatoryTransverseProjection k z) = R z := by
  rw [← hJR]
  exact DFunLike.congr_fun hRJ (R z)

/-- A solution of the fixed-coordinate seed equation lifts to an actual
physical amplitude solution. Only the forward lift is differentiated.

At a time `t` let `J R` be the projection onto `k^⊥`, let `J` have the derivative `M J` within
`I`, and let `x` have the derivative `-2 R M J x`. Then `q ↦ J q (x q)` has the derivative
`-M b + 2 (k·M b / |k|²) k` at `t`, where `b = J t (x t)`. So `J x` solves the seed equation
(3.2) of the paper. The map `R` is taken at the time `t` only.

This is the way back from (5.18) to the seed equation. The construction of the localized seed
and `weighted_fixedTransverse_forward` use it. The proof is the product rule:
`(J x)' = M J x - 2 J R M J x`, and `J R = Id - P_k`. -/
theorem hasDerivWithinAt_fixedTransverse_lift
    {M : E →L[ℝ] E} {k : E} {J : ℝ → S →L[ℝ] E} {R : E →L[ℝ] S}
    {x : ℝ → S} {I : Set ℝ} {t : ℝ}
    (hJR : (J t).comp R = oscillatoryTransverseProjection k)
    (hJ : HasDerivWithinAt J (M.comp (J t)) I t)
    (hx : HasDerivWithinAt x (fixedTransverseGenerator M (J t) R (x t)) I t) :
    HasDerivWithinAt (fun q => J q (x q))
      (affineWaveAmplitudeOperator M k (J t (x t))) I t := by
  refine (hJ.clm_apply hx).congr_deriv ?_
  let z := M (J t (x t))
  have hRight : J t (R z) = oscillatoryTransverseProjection k z :=
    DFunLike.congr_fun hJR z
  change z + J t ((-2 : ℝ) • R z) = affineWaveAmplitudeOperator M k (J t (x t))
  rw [map_smul, hRight, affineWaveAmplitudeOperator_apply,
    oscillatoryTransverseProjection_apply]
  change z + (-2 : ℝ) • (z - (⟪k, z⟫_ℝ / ‖k‖ ^ 2) • k) =
    -z + (2 * ⟪k, z⟫_ℝ / ‖k‖ ^ 2) • k
  module

/-- The physical center growth estimate gives the fixed-coordinate estimate
on the same slab. Reading and lifting coordinates cost the two deformation
bounds, so a physical constant `D` becomes `D^3` when both are at most `D`.

On a set `I` of times let `k t ≠ 0`, `g t > 0`, `R J = Id`, let `J R` be the projection onto
`(k t)^⊥`, and let `J' = M J`, `‖J t‖ ≤ DJ` and `‖R t‖ ≤ DR`. Suppose every solution `b` of the
seed equation on `I` with `k·b = 0` satisfies `‖b v‖ / g v ≤ K * (‖b u‖ / g u)` for `u ≤ v` in
`I`. Then every solution `x` of `x' = -2 R M J x` on `I` satisfies
`‖x v‖ / g v ≤ (DR * K * DJ) * (‖x u‖ / g u)` for `u ≤ v` in `I`.

With `K = D` this turns the first condition (5.5) of the paper into the bound with the factor
`D³` for the equation (5.18) at the origin, the first step of the proof of Lemma 5.3. The
construction of the localized seed and the estimates of the transverse equation in the folder
`Hierarchy` use it. The proof applies the hypothesis to `b = J x`, a transverse solution by
`hasDerivWithinAt_fixedTransverse_lift`, and uses `x = R b`. -/
theorem weighted_fixedTransverse_forward
    {M : ℝ → E →L[ℝ] E} {k : ℝ → E}
    {J : ℝ → S →L[ℝ] E} {R : ℝ → E →L[ℝ] S} {g : ℝ → ℝ}
    {I : Set ℝ} {K DJ DR : ℝ}
    (hK : 0 ≤ K) (hDR : 0 ≤ DR)
    (hk : ∀ t ∈ I, k t ≠ 0) (hg : ∀ t ∈ I, 0 < g t)
    (hRJ : ∀ t ∈ I, (R t).comp (J t) = ContinuousLinearMap.id ℝ S)
    (hJR : ∀ t ∈ I, (J t).comp (R t) = oscillatoryTransverseProjection (k t))
    (hJ : ∀ t ∈ I, HasDerivWithinAt J ((M t).comp (J t)) I t)
    (hJnorm : ∀ t ∈ I, ‖J t‖ ≤ DJ) (hRnorm : ∀ t ∈ I, ‖R t‖ ≤ DR)
    (hCenter : ∀ b : ℝ → E,
      (∀ t ∈ I, HasDerivWithinAt b
        (affineWaveAmplitudeOperator (M t) (k t) (b t)) I t) →
      (∀ t ∈ I, ⟪k t, b t⟫_ℝ = 0) →
      ∀ {u v : ℝ}, u ∈ I → v ∈ I → u ≤ v →
        ‖b v‖ / g v ≤ K * (‖b u‖ / g u))
    (x : ℝ → S)
    (hx : ∀ t ∈ I, HasDerivWithinAt x
      (fixedTransverseGenerator (M t) (J t) (R t) (x t)) I t)
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v) :
    ‖x v‖ / g v ≤ (DR * K * DJ) * (‖x u‖ / g u) := by
  let b (t : ℝ) := J t (x t)
  have hLift (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt b (affineWaveAmplitudeOperator (M t) (k t) (b t)) I t :=
    hasDerivWithinAt_fixedTransverse_lift (hJR t ht) (hJ t ht) (hx t ht)
  have hPerp (t : ℝ) (ht : t ∈ I) : ⟪k t, b t⟫_ℝ = 0 :=
    inner_fixedTransverse_lift_eq_zero (hk t ht) (hRJ t ht) (hJR t ht) (x t)
  have hNormU : ‖b u‖ ≤ DJ * ‖x u‖ := (J u).le_of_opNorm_le (hJnorm u hu) (x u)
  have hEqV : R v (b v) = x v := DFunLike.congr_fun (hRJ v hv) (x v)
  have hNormV : ‖x v‖ ≤ DR * ‖b v‖ := by
    rw [← hEqV]
    exact (R v).le_of_opNorm_le (hRnorm v hv) (b v)
  have hU : ‖b u‖ / g u ≤ DJ * (‖x u‖ / g u) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hNormU (hg u hu).le
  calc
    _ ≤ DR * (‖b v‖ / g v) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hNormV (hg v hv).le
    _ ≤ DR * (K * (‖b u‖ / g u)) :=
      mul_le_mul_of_nonneg_left (hCenter b hLift hPerp hu hv huv) hDR
    _ ≤ DR * (K * (DJ * (‖x u‖ / g u))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hK) hDR
    _ = _ := by ring

end FixedTransverse

open NormedSpace (normalize)
open MovingWaveVector

private theorem raw_center_coupling_lower
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : E →L[ℝ] E) {k a : E} {D : ℝ} (hk : k ≠ 0) (ha : a ≠ 0)
    (h : D⁻¹ ≤ ⟪normalize k, M (normalize a)⟫_ℝ) :
    D⁻¹ * (‖k‖ * ‖a‖) ≤ ⟪k, M a⟫_ℝ := by
  have hmul : ⟪normalize k, M (normalize a)⟫_ℝ * (‖k‖ * ‖a‖) = ⟪k, M a⟫_ℝ := by
    rw [NormedSpace.normalize, NormedSpace.normalize, map_smul, real_inner_smul_left,
      real_inner_smul_right]
    field_simp [norm_ne_zero_iff.mpr hk, norm_ne_zero_iff.mpr ha]
  exact (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq hmul

/-- The first central wave supplies homogeneous growth and the raw first
coupling margin used to prove (5.19).

Let `w` be a first wave at the origin over the shear, on `[0, T]`, with `freq > 0`, `|s| ≤ 1`
and `T * ‖B_s‖ ≤ 1 / 8`, and let `D ≥ 2`. Write `κ` and `𝐚` for the wave vector and the seed of
`w`. Then every solution `b` of the seed equation along `κ` on `[0, T]` satisfies
`‖b v‖ / ‖𝐚 v‖ ≤ D * (‖b u‖ / ‖𝐚 u‖)` for `0 ≤ u ≤ v ≤ T`, and
`D⁻¹ ‖κ t‖ ‖𝐚 t‖ ≤ ⟪κ t, B_s (𝐚 t)⟫` for `t ∈ [0, T]`.

These are the two conditions (5.5) of the paper for the first wave. So this is Lemma 6.1
without the bounds for the strength. The weight is the size of the seed, which is `γ` up to
the constant factor `freq ^ (3/4)`, and `b` need not be perpendicular to `κ`. The first stage
of the construction uses it through `TorusEuler.LocalizedAmplitude.firstWave_centerWaveOn`. The
proof rescales the weight in `FirstWaveOrigin.weighted_forward` and uses
`FirstWaveOrigin.first_coupling_lower`, which gives a first coupling of at least `π ≥ D⁻¹`. -/
theorem FirstWaveOrigin.localized_center_estimates {s T freq D : ℝ} (w : FirstWaveOrigin s T freq)
    (hf : 0 < freq) (hs : |s| ≤ 1)
    (hsmall : T * ‖stationaryShearGradient s‖ ≤ 1 / 8) (hD : 2 ≤ D) :
    (∀ (b : ℝ → Vec3),
      (∀ t ∈ Icc 0 T, HasDerivWithinAt b
        (affineWaveAmplitudeOperator (stationaryShearGradient s) (w.covector t) (b t)) (Icc 0 T) t) →
      ∀ {u v : ℝ}, u ∈ Icc 0 T → v ∈ Icc 0 T → u ≤ v →
        ‖b v‖ / ‖w.amplitude v‖ ≤ D * (‖b u‖ / ‖w.amplitude u‖)) ∧
      ∀ t ∈ Icc 0 T,
        D⁻¹ * (‖w.covector t‖ * ‖w.amplitude t‖) ≤
          ⟪w.covector t, stationaryShearGradient s (w.amplitude t)⟫_ℝ := by
  constructor
  · intro b hb u v hu hv huv
    let L := freq ^ (3 / 4 : ℝ)
    have hL : 0 < L := Real.rpow_pos_of_pos hf _
    have h := w.weighted_forward hf hsmall hD hu hv huv hb
    change ‖b v‖ / (L * ‖w.amplitude v‖) ≤ D * (‖b u‖ / (L * ‖w.amplitude u‖)) at h
    have hcancel (t : ℝ) : L * (‖b t‖ / (L * ‖w.amplitude t‖)) =
        ‖b t‖ / ‖w.amplitude t‖ := by
      rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hL.ne']
    have hscaled := mul_le_mul_of_nonneg_left h hL.le
    rw [hcancel v, mul_left_comm L D, hcancel u] at hscaled
    exact hscaled
  · intro t ht
    have hπ : Real.pi ≤
        ⟪normalize (w.covector t), stationaryShearGradient s (normalize (w.amplitude t))⟫_ℝ := by
      simpa only [entry, frame, Matrix.cons_val_zero, Matrix.cons_val_one]
        using w.first_coupling_lower hf hs hsmall ht
    have hDπ : D⁻¹ ≤ Real.pi := by
      calc
        _ ≤ 1 := (inv_le_one₀ (by linarith : 0 < D)).mpr (by linarith)
        _ ≤ _ := by linarith only [Real.pi_gt_three]
    exact raw_center_coupling_lower _ (w.transverse t ht).1 (w.transverse t ht).2.1
      (hDπ.trans hπ)

namespace MovingWaveVector.PhysicalAmplification

/-- The later central wave supplies the corresponding growth and raw coupling
on the very same physical trajectory as its crossing.

There is a natural number `N ≥ 240` with the following property. Let `w` be a physical
amplification datum and `d` a growing wave over it with its crossing, on the normalized
interval `[0, T]` with `T ≥ 2`, and with `scale ≠ 0`. Suppose the smallness (2.5) of the paper
holds with a natural number `C₀ ≥ N`: `C₀ ε ≤ 1` and `C₀ T ^ C₀ δ ≤ ε`, where `ε` is the
coupling ratio and `δ` the error size of `w`. Let `D ≥ 252 e S` and `D ≥ 2 / (ν ε)`, with `S`
the shear and `ν` the first coupling of `w`. Write `κ` and `𝐚` for the wave vector and the
amplitude of `d`, and `M` for the gradient of `w`. Then on the physical time interval
`w.activeSlab T` every solution `b` of the seed equation with `κ·b = 0` satisfies
`‖b v‖ / ‖𝐚 v‖ ≤ D * (‖b u‖ / ‖𝐚 u‖)` for `u ≤ v`, and `D⁻¹ ‖κ t‖ ‖𝐚 t‖ ≤ ⟪κ t, M t (𝐚 t)⟫`.

These are the two conditions (5.5) of the paper for a wave after the first. In the paper this
is (6.7) and the sentence after it, with `252 e` in the place of the constant `C`. The later
stages of the induction use it through
`TorusEuler.LocalizedAmplitude.exists_laterWave_centerWaveOn_threshold`. The proof: the growth
bound is `exists_physical_growth_bound_threshold`, the propagator bound of Lemma 2.5, and the
lower bound is the field `first_coupling_lower` of the crossing, `ν₊ ≥ ν ε / 2`. -/
theorem exists_localized_center_estimates_threshold :
    ∃ N : ℕ, 240 ≤ N ∧
      ∀ {I : Set ℝ} {t₀ T scale Ustar next : ℝ} {C₀ : ℕ}, N ≤ C₀ →
        ∀ (w : PhysicalAmplification I t₀) (d : w.GrowingCrossing T scale Ustar next),
          2 ≤ T → scale ≠ 0 → (C₀ : ℝ) * w.ratio ≤ 1 →
          (C₀ : ℝ) * T ^ C₀ * w.errorSize ≤ w.ratio →
          ∀ D : ℝ, 252 * Real.exp 1 * w.shear ≤ D → 2 / (w.firstCoupling * w.ratio) ≤ D →
            (∀ (b : ℝ → Space),
              (∀ t ∈ w.activeSlab T, HasDerivWithinAt b
                (affineWaveAmplitudeOperator (w.gradient t) (d.waveVector t) (b t))
                (w.activeSlab T) t) →
              (∀ t ∈ w.activeSlab T, ⟪d.waveVector t, b t⟫_ℝ = 0) →
              ∀ {u v : ℝ}, u ∈ w.activeSlab T → v ∈ w.activeSlab T → u ≤ v →
                ‖b v‖ / ‖d.amplitude v‖ ≤ D * (‖b u‖ / ‖d.amplitude u‖)) ∧
              ∀ t ∈ w.activeSlab T,
                D⁻¹ * (‖d.waveVector t‖ * ‖d.amplitude t‖) ≤
                  ⟪d.waveVector t, w.gradient t (d.amplitude t)⟫_ℝ := by
  obtain ⟨N, hN, hgrowth⟩ := exists_physical_growth_bound_threshold
  refine ⟨N, hN, ?_⟩
  intro I t₀ T scale Ustar next C₀ hNC w d hT hscale hε hδ D hDgrowth hDν
  constructor
  · intro b hb hp u v hu hv huv
    exact (hgrowth hNC w d hT hscale hε hδ b hb hp hu hv huv).trans
      (mul_le_mul_of_nonneg_right hDgrowth (div_nonneg (norm_nonneg _) (norm_nonneg _)))
  · intro t ht
    have hbase : 0 < w.firstCoupling * w.ratio / 2 :=
      half_pos (mul_pos w.first_coupling_positive w.ratio_pos)
    have hInv : (w.firstCoupling * w.ratio / 2)⁻¹ = 2 / (w.firstCoupling * w.ratio) :=
      inv_div _ _
    have h := inv_anti₀ (inv_pos.mpr hbase) (hInv.trans_le hDν)
    have hν : D⁻¹ ≤ w.physicalNu d.waveVector d.amplitude t :=
      (h.trans_eq (inv_inv _)).trans (d.first_coupling_lower t ht)
    exact raw_center_coupling_lower _ (d.transverse t ht).1 (d.transverse t ht).2.1 hν

end MovingWaveVector.PhysicalAmplification


private theorem exists_scaled_deriv_waveProfile_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, 0 < h → h ≤ 1 → ∀ s,
      h ^ j * ‖iteratedDeriv j (waveProfile h) s‖ ≤ C * h := by
  cases j with
  | zero =>
      refine ⟨1, by norm_num, fun h hh h₁ s => ?_⟩
      simpa only [pow_zero, one_mul, iteratedDeriv_zero] using
        (norm_waveProfile_le hh h₁ s).trans (show h / 2 ≤ h by linarith)
  | succ j =>
      cases j with
      | zero =>
          refine ⟨1, zero_lt_one, fun h hh h₁ s => ?_⟩
          have ho := deriv_waveProfile_bounds hh h₁ s
          have hnorm : ‖deriv (waveProfile h) s‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [ho.1], ho.2⟩
          simpa only [Nat.zero_add, pow_one, iteratedDeriv_one, mul_one, one_mul]
            using mul_le_mul_of_nonneg_left hnorm hh.le
      | succ j =>
          obtain ⟨C, hC, h⟩ := exists_iteratedDeriv_waveProfile_bound (j + 1 + 1) (by omega)
          refine ⟨C, hC, fun h₀ hh h₁ s => ?_⟩
          calc
            _ ≤ h₀ ^ (j + 1 + 1) * (C * h₀ ^ (1 - ((j + 1 + 1 : ℕ) : ℤ))) :=
              mul_le_mul_of_nonneg_left (h h₀ hh h₁ s) (by positivity)
            _ = _ := by
              rw [mul_left_comm, ← zpow_natCast h₀ (j + 1 + 1), ← zpow_add₀ hh.ne']
              congr 1
              have he : (((j + 1 + 1 : ℕ) : ℤ) + (1 - ((j + 1 + 1 : ℕ) : ℤ))) = 1 := by omega
              rw [he, zpow_one]

private theorem phaseJetBound_scaledPhaseOnly {f : ℝ → ℝ} {n : ℕ} {h C : ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : 0 < h)
    (hderiv : ∀ j ≤ n, ∀ s, h ^ j * ‖iteratedDeriv j f s‖ ≤ C) :
    PhaseJetBound n C (fun p : Vec3 × ℝ => f (h * p.2)) := by
  let L : (Vec3 × ℝ) →L[ℝ] ℝ := h • ContinuousLinearMap.snd ℝ Vec3 ℝ
  have hL : ‖L‖ ≤ h := by
    rw [show L = h • ContinuousLinearMap.snd ℝ Vec3 ℝ from rfl, norm_smul,
      Real.norm_of_nonneg hh.le]
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ Vec3 ℝ) hh.le)
  intro j hj p
  change ‖iteratedFDeriv ℝ j (f ∘ L) p‖ ≤ C
  rw [L.iteratedFDeriv_comp_right hf p (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j f (L p)‖ * ‖L‖ ^ j := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ j f (L p))
          (fun _ => L)
    _ ≤ ‖iteratedFDeriv ℝ j f (L p)‖ * h ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL j) (norm_nonneg _)
    _ ≤ C := by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, mul_comm]; exact hderiv j hj _

/-- Scaling the phase variable by the profile width gives uniform finite
derivative bounds for the wave and its pressure primitive.

For each order `n` there is `C ≥ 1` such that, for `0 < h ≤ 1`, the profile `σ ↦ F_h(h σ)` and
its primitive of zero mean `σ ↦ P_h(h σ)` have all derivatives up to the order `n` bounded by
`C h`. In the norms of the paper this is `‖F_h‖_[n] ≤ C_n h`, a consequence of Lemma 3.1. -/
theorem exists_scaled_wavePhaseJetBounds (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h, 0 < h → h ≤ 1 →
      PhaseJetBound n (C * h) (fun p : Vec3 × ℝ => waveProfile h (h * p.2)) ∧
      PhaseJetBound n (C * h) (fun p : Vec3 × ℝ => wavePressurePrimitive h (h * p.2)) := by
  classical
  choose B hB hBD using exists_scaled_deriv_waveProfile_bound
  let C := 1 + ∑ j ∈ Finset.range (n + 1), B j
  have hC : 1 ≤ C := by
    dsimp only [C]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hB j).le)
  have hLe (j : ℕ) (hj : j ≤ n) : B j ≤ C := by
    have hmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hsum := Finset.single_le_sum (f := B) (fun k _ => (hB k).le) hmem
    have htotal : (∑ k ∈ Finset.range (n + 1), B k) ≤ C := by
      dsimp only [C]
      linarith
    exact hsum.trans htotal
  refine ⟨C, hC, fun h hh h₁ => ?_⟩
  have hw (j : ℕ) (hj : j ≤ n) (s : ℝ) :
      h ^ j * ‖iteratedDeriv j (waveProfile h) s‖ ≤ C * h :=
    (hBD j h hh h₁ s).trans (mul_le_mul_of_nonneg_right (hLe j hj) hh.le)
  refine ⟨phaseJetBound_scaledPhaseOnly (contDiff_waveProfile hh h₁) hh hw,
    phaseJetBound_scaledPhaseOnly (contDiff_wavePressurePrimitive hh h₁) hh ?_⟩
  intro j hj s
  cases j with
  | zero =>
      rw [pow_zero, one_mul, iteratedDeriv_zero]
      unfold wavePressurePrimitive
      have hp := norm_phasePrimitive_le (contDiff_waveProfile hh h₁).continuous
        (periodic_waveProfile hh h₁) (phaseMean_waveProfile hh h₁)
        (fun σ _ => norm_waveProfile_le hh h₁ σ) s
      exact (show ‖phasePrimitive (waveProfile h) s‖ ≤ h by linarith only [hp]).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hh.le)
  | succ j =>
      have heq : deriv (wavePressurePrimitive h) = waveProfile h :=
        funext fun x => (hasDerivAt_wavePressurePrimitive hh h₁ x).deriv
      rw [iteratedDeriv_succ', heq, pow_succ, mul_comm (h ^ j), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hw j (by omega) s) hh.le).trans
        (mul_le_of_le_one_left (by positivity) h₁)


private theorem phaseJetBound_smul_localized {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} {g : E → F} {n : ℕ} {A B : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hfB : PhaseJetBound n A f) (hgB : PhaseJetBound n B g) :
    PhaseJetBound n ((2 : ℝ) ^ n * A * B) (fun x => f x • g x) := by
  intro j hj x
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖ :=
      norm_iteratedFDeriv_smul_le hf hg x (by simp)
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * B := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfB i (hij.trans hj) x) (Nat.cast_nonneg _))
        (hgB (j - i) ((Nat.sub_le j i).trans hj) x) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hA)
    _ = (2 : ℝ) ^ j * A * B := by
      have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ)^j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hA) hB

/-- The finite-order leading profile and pressure bounds follow from the
corresponding slow-factor bounds. The pressure slow factor includes the
frequency normalization in (5.22).

For each order `n` there is `C ≥ 1` with the following property. Let `freq ≥ 1`,
`h = freq ^ (-1/2)` and `γ, U, Q ≥ 0`. At a fixed time let `a`, `κ`, `M` be the seed, the wave
vector and the gradient as functions of the label, `χ` the value of the cutoff in time and `g`
the envelope of radius `ell`. Let `F(α) = χ g(ell α) a(ell α)` be the slow factor of the leading
oscillation and `P(α)` the slow factor of `freq` times its pressure, both smooth. If all
derivatives of `F` up to the order `n` are at most `U γ freq ^ (-3/4)` and those of `P` at most
`Q γ freq ^ (-3/4)`, then the leading oscillation `χ g a F_h` and `freq` times its pressure,
with the label scaled by `ell` and the phase scaled by `h`, have all derivatives up to the order
`n` at most `γ C U freq ^ (-5/4)` and `γ C Q freq ^ (-5/4)`.

This is the last step of the proof of (5.22) of the paper: the profile contributes the factor
`h`, and `freq ^ (-3/4) h = freq ^ (-5/4)`. The bounds (5.22) for the first wave and for the
later waves start from it. The proof writes each of the two functions as the product of a
function of the phase alone, bounded by `exists_scaled_wavePhaseJetBounds`, with its slow
factor, and applies the Leibniz rule. -/
theorem exists_switchedLeadingProfile_scaledJetBounds (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {freq ell χ γ U Q : ℝ} {a κ : Vec3 → Vec3}
      {M : Vec3 → (Vec3 →L[ℝ] Vec3)},
      1 ≤ freq → 0 ≤ γ → 0 ≤ U → 0 ≤ Q →
      let h := freq ^ (-1 / 2 : ℝ)
      let F (p : Vec3 × ℝ) := (χ * radialEnvelope ell (ell • p.1)) • a (ell • p.1)
      let P (p : Vec3 × ℝ) := freq * -wavePressureCoefficient
        (χ * radialEnvelope ell (ell • p.1)) (κ (ell • p.1)) (a (ell • p.1)) (M (ell • p.1))
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ P →
      PhaseJetBound n (U * γ * freq ^ (-3 / 4 : ℝ)) F →
      PhaseJetBound n (Q * γ * freq ^ (-3 / 4 : ℝ)) P →
      PhaseJetBound n (γ * (C * U * freq ^ (-5 / 4 : ℝ)))
        (scaledPhaseProfile ell h
          (fun x s => ((χ * radialEnvelope ell x) * waveProfile h s) • a x)) ∧
      PhaseJetBound n (γ * (C * Q * freq ^ (-5 / 4 : ℝ)))
        (scaledPhaseProfile ell h (fun x s =>
          freq * oscillatoryPhasePressure (M x) (κ x) (fun _ => 0)
            (fun σ => ((χ * radialEnvelope ell x) * waveProfile h σ) • a x) s)) := by
  obtain ⟨C, hC, hBase⟩ := exists_scaled_wavePhaseJetBounds n
  let B := (2 : ℝ) ^ n * C
  have hB : 1 ≤ B := by
    dsimp only [B]
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n)]
  refine ⟨B, hB, ?_⟩
  intro freq ell χ γ U Q a κ M hf hγ hU hQ h F P hF hP hFU hPQ
  -- the width satisfies `0 < h ≤ 1`, and it turns the scale `freq ^ (-3/4)` into `freq ^ (-5/4)`
  have hwidth : (0 < h ∧ h ≤ 1) ∧ freq ^ (-3 / 4 : ℝ) * h = freq ^ (-5 / 4 : ℝ) :=
    profileWidth_and_seedScale hf
  obtain ⟨hWave, hPrim⟩ := hBase h hwidth.1.1 hwidth.1.2
  let L : (Vec3 × ℝ) →L[ℝ] ℝ := h • ContinuousLinearMap.snd ℝ Vec3 ℝ
  have hw : ContDiff ℝ ∞ (fun p : Vec3 × ℝ => waveProfile h (h * p.2)) :=
    (contDiff_waveProfile hwidth.1.1 hwidth.1.2).comp L.contDiff
  have hp : ContDiff ℝ ∞ (fun p : Vec3 × ℝ => wavePressurePrimitive h (h * p.2)) :=
    (contDiff_wavePressurePrimitive hwidth.1.1 hwidth.1.2).comp L.contDiff
  -- the Leibniz rule for the products of the two profiles with the slow factors
  have hV' := phaseJetBound_smul_localized hw hF (by positivity) (by positivity) hWave hFU
  have hP' := phaseJetBound_smul_localized hp hP (by positivity) (by positivity) hPrim hPQ
  -- the leading oscillation and its pressure, in the scaled variables, are these products
  have hvEq :
      scaledPhaseProfile ell h (fun x s => ((χ * radialEnvelope ell x) * waveProfile h s) • a x) =
        fun p => waveProfile h (h * p.2) • F p := by
    funext p
    simp only [scaledPhaseProfile, Function.comp_def, labelPhaseScale_apply, Function.uncurry,
      F, smul_smul]
    rw [mul_comm (waveProfile h (h * p.2))]
  have hpEq :
      scaledPhaseProfile ell h (fun x s => freq * oscillatoryPhasePressure (M x) (κ x)
        (fun _ => 0) (fun σ => ((χ * radialEnvelope ell x) * waveProfile h σ) • a x) s) =
      fun p => wavePressurePrimitive h (h * p.2) • P p := by
    funext p
    simp only [scaledPhaseProfile, Function.comp_def, labelPhaseScale_apply, Function.uncurry,
      P, oscillatoryPhasePressure_primary_eq, smul_eq_mul]
    ring
  have hs (A : ℝ) : (2 : ℝ) ^ n * (C * h) * (A * γ * freq ^ (-3 / 4 : ℝ)) =
      γ * (B * A * freq ^ (-5 / 4 : ℝ)) := by
    rw [← hwidth.2]
    dsimp only [B]
    ring
  exact ⟨by rw [hvEq, ← hs]; exact hV', by rw [hpEq, ← hs]; exact hP'⟩

/-- The odd parent fixes the zero label. A central covector prescribed at
activation is the inverse-transpose image of its time-zero label covector
throughout the physical slab.

Let `U` be of class `C²` on `[0, T] × ℝ³`, `T > 0`, periodic and odd at each time, with label
flow `X`. Let `0 ≤ t₀ ≤ T` and let `κ` solve `κ' = -(∇U(t, 0))ᵀ κ` on `[t₀, T]`. Put
`k = (D_aX(t₀, 0))ᵀ κ(t₀)`. Then `(D_aX(t, 0))⁻ᵀ k = κ(t)` for every `t ∈ [t₀, T]`, and `k ≠ 0`
if `κ(t₀) ≠ 0`.

So a wave vector prescribed at the origin is the transported field `κ = (D_aX)⁻ᵀ k_*` of
Subsection 5.1 of the paper, taken at the origin. The construction of the localized seed
(`TorusEuler.LocalizedAmplitude.exists_seedOn_of_parent_bounds`) and the choice of a later wave
(`GrowingCrossing.transport_launch_covector`) use it. The proof: the odd flow fixes the origin,
so the transported vector solves the same linear equation as `κ`, with the same value at `t₀`,
and the solution of this equation is unique. -/
theorem IsLabelFlowOn.center_coframe_covector_eq
    {U : Velocity} {X : ℝ → Velocity} {T t₀ : ℝ} {κ : ℝ → Vec3}
    (hX : IsLabelFlowOn U X (Icc 0 T)) (hT : 0 < T)
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t))
    (hodd : ∀ t ∈ Icc 0 T, Function.Odd (U t))
    (h₀ : t₀ ∈ Icc 0 T)
    (hκ : ∀ t ∈ Icc t₀ T, HasDerivWithinAt κ
      (-((fderiv ℝ (U t) (0 : Vec3)).adjoint (κ t))) (Icc t₀ T) t) :
    let k := (fderiv ℝ (X 0 t₀) (0 : Vec3)).adjoint (κ t₀)
    (κ t₀ ≠ 0 → k ≠ 0) ∧
      ∀ t ∈ Icc t₀ T, (fderiv ℝ (X t 0) (0 : Vec3)).adjoint k = κ t := by
  let k := (fderiv ℝ (X 0 t₀) (0 : Vec3)).adjoint (κ t₀)
  let b := labelWaveVector X 0 (0 : Vec3) k
  let A (t : ℝ) := -(fderiv ℝ (U t) (0 : Vec3)).adjoint
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left h₀.1
  have ht₀ : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr h₀.2
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by norm_num)) hper
  -- the flow of the odd velocity fixes the origin
  have hfix (t : ℝ) (ht : t ∈ Icc 0 T) : X 0 t (0 : Vec3) = 0 := by
    have heq := hX.odd hL hodd h0T ht (0 : Vec3)
    rw [neg_zero] at heq
    ext i
    have hi := congrArg (fun y : Vec3 => y i) heq
    simp only [PiLp.neg_apply] at hi
    simpa only [PiLp.zero_apply] using (show (X 0 t 0) i = 0 by linarith)
  -- the transported vector `b` solves the equation of the wave vector at the origin
  have hb (t : ℝ) (ht : t ∈ Icc t₀ T) :
      HasDerivWithinAt b (A t (b t)) (Icc t₀ T) t := by
    simpa only [b, A, neg_apply, hfix t (hsub ht)] using
      (hX.hasDerivWithinAt_labelWaveVector hT hU hper h0T (hsub ht) 0 k).mono hsub
  -- the coefficient `-(∇U(t, 0))ᵀ` of this equation is continuous in time
  have hgrad : ContDiffOn ℝ 1 (fun p : ℝ × Vec3 => fderiv ℝ (U p.1) p.2)
      (Icc 0 T ×ˢ univ) :=
    contDiffOn_spatialDerivative_of_joint_contDiff (n := 1) (uniqueDiffOn_Icc hT)
      (by
        convert hU using 1
        norm_num)
  have hM : ContinuousOn (fun t => fderiv ℝ (U t) (0 : Vec3)) (Icc 0 T) :=
    hgrad.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, mem_univ _⟩)
  have hAc : ContinuousOn A (Icc t₀ T) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn (hM.mono hsub)).neg
  -- at `t₀` the deformation and its inverse cancel, so `b t₀ = κ t₀`
  have hI := (hX.labelDerivative_inverse hT hU hper h0T h₀ (0 : Vec3)).2
  rw [hfix t₀ h₀] at hI
  have hAdj := congrArg (ContinuousLinearMap.adjoint (𝕜 := ℝ)) hI
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at hAdj
  have hStart : b t₀ = κ t₀ := by
    simpa only [b, labelWaveVector, hfix t₀ h₀, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, k] using DFunLike.congr_fun hAdj (κ t₀)
  -- uniqueness for the linear equation on `[t₀, T]`
  have hEqual := linearODE_unique_of_mem ordConnected_Icc ht₀ hAc hb
    (fun t ht => by simpa only [A, neg_apply] using hκ t ht) hStart
  have htransport (t : ℝ) (ht : t ∈ Icc t₀ T) :
      (fderiv ℝ (X t 0) (0 : Vec3)).adjoint k = κ t := by
    simpa only [b, labelWaveVector, hfix t (hsub ht)] using hEqual ht
  refine ⟨fun hκ₀ hk => hκ₀ ?_, htransport⟩
  change k = 0 at hk
  rw [← htransport t₀ ht₀, hk, map_zero]

private theorem norm_label_difference_le_of_first_jet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Vec3 → V} {C : ℝ}
    (hf : Differentiable ℝ f) (hC : ∀ a, ‖iteratedFDeriv ℝ 1 f a‖ ≤ C) (a b : Vec3) :
    ‖f a - f b‖ ≤ C * ‖a - b‖ :=
  (convex_univ : Convex ℝ (univ : Set Vec3)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf x) (fun x _ => by simpa only [norm_iteratedFDeriv_one] using hC x)
    (mem_univ b) (mem_univ a)

/-- The actual first parent coframe jets supply the label Lipschitz estimates
for the flow Jacobians, material gradient and transverse projection. The
transported wave-vector comparison is relative to the reference label.

For every sequence `R n ≥ 0` there is `C ≥ 0` with the following property. Let `0 < T ≤ 1` and
`D ≥ 1`, and let `U` be smooth on `[0, T] × ℝ³` and periodic, with label flow `X`. Suppose
`‖D_aX(t, a)‖ ≤ D`, `‖(D_aX(t, a))⁻¹‖ ≤ D` and `‖∇ᵏU(t, x)‖ ≤ R n * D ^ k` for `1 ≤ k ≤ n`. Let
`κ(t, a) = (D_aX(t, a))⁻ᵀ k` with `κ(t₀, 0) ≠ 0` at one time `t₀`. Then at every time
`t ∈ [0, T]` and for all labels `a`, `b`, with `F = D_aX(t, ·)`, `G = F⁻¹` and
`M = ∇U(t, X(t, ·))`: `‖F a - F b‖ ≤ C D⁶ ‖a - b‖`, `‖G a - G b‖ ≤ C D⁸ ‖a - b‖`,
`‖M a - M b‖ ≤ C D⁷ ‖a - b‖`, `‖κ a - κ b‖ ≤ C D¹¹ ‖a - b‖ ‖κ b‖`, and the projections onto
the planes `(κ a)^⊥` and `(κ b)^⊥` differ by at most `C D²⁴ ‖a - b‖`.

These are the differences of the coefficients between a label and the origin in the proof of
Lemma 5.3 of the paper, which takes them from the first label derivatives of Proposition 5.1.
In the paper the bound for the derivatives of `U` comes from Bernstein's inequality for the
truncated parent; here it is a hypothesis. The construction of the localized seed
(`TorusEuler.LocalizedAmplitude.exists_seedOn_of_parent_bounds`) and the transverse estimates
of the folder `Hierarchy` use the result. The proof: each coefficient is of class `C¹` in the
label, its first derivative is bounded by `exists_parent_coefficientJetBounds` at the order
one, and the mean value inequality gives the Lipschitz bound. For `κ` the bound is first
relative to `|κ(t₀, 0)|`, which is at most `D² |κ(t, b)|`. -/
theorem exists_parent_coefficient_label_lipschitz (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {T D : ℝ}, 0 < T → T ≤ 1 → 1 ≤ D →
        IsLabelFlowOn U X (Icc 0 T) →
        ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
        (∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
          ‖iteratedFDeriv ℝ k (U t) x‖ ≤ R n * D ^ k) →
        ∀ (k : Vec3) {Λ t₀ : ℝ}, 0 < Λ → t₀ ∈ Icc 0 T →
          ‖labelWaveVector X 0 0 k t₀‖ = Λ → ∀ t ∈ Icc 0 T, ∀ a b : Vec3,
          let F := fderiv ℝ (X 0 t)
          let G (x : Vec3) := fderiv ℝ (X t 0) (X 0 t x)
          let M (x : Vec3) := fderiv ℝ (U t) (X 0 t x)
          let κ (x : Vec3) := labelWaveVector X 0 x k t
          ‖F a - F b‖ ≤ C * D ^ 6 * ‖a - b‖ ∧
          ‖G a - G b‖ ≤ C * D ^ 8 * ‖a - b‖ ∧
          ‖M a - M b‖ ≤ C * D ^ 7 * ‖a - b‖ ∧
          ‖κ a - κ b‖ ≤ C * D ^ 11 * ‖a - b‖ * ‖κ b‖ ∧
          ‖oscillatoryTransverseProjection (κ a) - oscillatoryTransverseProjection (κ b)‖ ≤
            C * D ^ 24 * ‖a - b‖ := by
  obtain ⟨C, hC, hJets⟩ := exists_parent_coefficientJetBounds R hR
  refine ⟨C 1, hC 1, ?_⟩
  intro U X T D hT hT₁ hD hX hU hper hF hG hUjet k Λ t₀ hΛ ht₀ hcenter t ht a b
  dsimp only
  let F := fderiv ℝ (X 0 t)
  let G (x : Vec3) := fderiv ℝ (X t 0) (X 0 t x)
  let M (x : Vec3) := fderiv ℝ (U t) (X 0 t x)
  let κ (x : Vec3) := labelWaveVector X 0 x k t
  let κN (x : Vec3) := Λ⁻¹ • κ x
  let P (x : Vec3) := (‖κ x‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ (κ x) (κ x)
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hU₂ : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    hU.of_le (by simp)
  -- each coefficient is of class `C¹` in the label
  have hFlow : ContDiff ℝ 2 (X 0 t) := (hX.labelJets_evolve 2 hT hU hper).1 t ht
  have hFd : ContDiff ℝ 1 F := hFlow.fderiv_right (by norm_num)
  have hGd : ContDiff ℝ 1 G :=
    hX.contDiff_inverseLabelDerivative hT hU₂ hper h₀ ht (n := 1) hFlow
  have hU' : ContDiff ℝ ∞ (U t) :=
    contDiffOn_univ.mp (hU.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hGrad : ContDiff ℝ 1 (fderiv ℝ (U t)) :=
    ((contDiff_infty_iff_fderiv.mp hU').2).of_le (by simp)
  have hMd : ContDiff ℝ 1 M := hGrad.comp (hFlow.of_le (by norm_num))
  let J := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vec3) (F := Vec3)
  have hκd : ContDiff ℝ 1 κ := (J.toContinuousLinearEquiv.contDiff.comp hGd).clm_apply contDiff_const
  have hκNd : ContDiff ℝ 1 κN := by
    change ContDiff ℝ 1 (fun x => Λ⁻¹ • κ x)
    exact (contDiff_const (c := Λ⁻¹)).smul hκd
  -- the normalized wave vector has norm at least `D⁻²`, so `κ` does not vanish
  have hLower (x : Vec3) : (D ^ 2)⁻¹ ≤ ‖κN x‖ :=
    (hX.norm_normalizedLabelWaveVector_bounds hT hU₂ hper ht₀ ht x k hD hΛ hcenter
      (hF t₀ ht₀ 0) (hG t₀ ht₀ 0) (hF t ht x) (hG t ht x)).2.1
  have hκnz (x : Vec3) : κ x ≠ 0 := by
    intro hzero
    have h := hLower x
    simp only [κN, hzero, smul_zero, norm_zero] at h
    exact (not_le_of_gt (show 0 < (D ^ 2)⁻¹ by positivity)) h
  -- the projection `P` onto the line of `κ` is of class `C¹` as well
  have hQ : ContDiff ℝ 1 (fun x => ‖κ x‖ ^ 2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact ((innerSL ℝ (E := Vec3)).contDiff.comp hκd).clm_apply hκd
  let A : Vec3 →L[ℝ] (Vec3 →L[ℝ] (Vec3 →L[ℝ] Vec3)) := InnerProductSpace.rankOne ℝ
  have hPRank : ContDiff ℝ 1 (fun x => InnerProductSpace.rankOne ℝ (κ x) (κ x)) := by
    change ContDiff ℝ 1 (fun x => A (κ x) (κ x))
    have h := (A.contDiff.comp hκd).clm_apply hκd
    exact h
  have hPd : ContDiff ℝ 1 P :=
    (hQ.inv fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hκnz x))).smul hPRank
  -- the bounds for the first label derivatives of the coefficients
  have hJet (x : Vec3) := hJets hT hT₁ hD hX hU hper hF hG hUjet k hΛ ht₀ hcenter 1 t ht x
  -- the mean value inequality for each coefficient
  have hFdiff := norm_label_difference_le_of_first_jet (hFd.differentiable (by norm_num))
    (fun x => (hJet x).1) a b
  have hGdiff := norm_label_difference_le_of_first_jet (hGd.differentiable (by norm_num))
    (fun x => (hJet x).2.1) a b
  have hMdiff := norm_label_difference_le_of_first_jet (hMd.differentiable (by norm_num))
    (fun x => (hJet x).2.2.2.1) a b
  have hκNdiff := norm_label_difference_le_of_first_jet (hκNd.differentiable (by norm_num))
    (fun x => (hJet x).2.2.2.2.1) a b
  have hPdiff := norm_label_difference_le_of_first_jet (hPd.differentiable (by norm_num))
    (fun x => (hJet x).2.2.2.2.2.2) a b
  -- for `κ`, pass from the normalization by `Λ` to the size at the label `b`
  have hNorm (v : Vec3) : ‖Λ⁻¹ • v‖ = ‖v‖ / Λ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΛ), div_eq_mul_inv, mul_comm]
  have hκAbs : ‖κ a - κ b‖ ≤ C 1 * D ^ 9 * ‖a - b‖ * Λ := by
    change ‖Λ⁻¹ • κ a - Λ⁻¹ • κ b‖ ≤ C 1 * D ^ 9 * ‖a - b‖ at hκNdiff
    rw [← smul_sub, hNorm] at hκNdiff
    exact (div_le_iff₀ hΛ).mp hκNdiff
  have hΛbound : Λ ≤ D ^ 2 * ‖κ b‖ := by
    have hx := hLower b
    change (D ^ 2)⁻¹ ≤ ‖Λ⁻¹ • κ b‖ at hx
    rw [hNorm, ← one_div (D ^ 2)] at hx
    have hl := (div_le_div_iff₀ (by positivity : 0 < D ^ 2) hΛ).mp hx
    simpa only [one_mul, mul_one, mul_comm] using hl
  have hκdiff : ‖κ a - κ b‖ ≤ C 1 * D ^ 11 * ‖a - b‖ * ‖κ b‖ := by
    calc
      _ ≤ C 1 * D ^ 9 * ‖a - b‖ * Λ := hκAbs
      _ ≤ C 1 * D ^ 9 * ‖a - b‖ * (D ^ 2 * ‖κ b‖) :=
        mul_le_mul_of_nonneg_left hΛbound
          (mul_nonneg (mul_nonneg (hC 1) (by positivity)) (norm_nonneg _))
      _ = _ := by ring
  -- the transverse projections are `Id - P`, so they differ as the projections `P` do
  have hQdiff :
      ‖oscillatoryTransverseProjection (κ a) - oscillatoryTransverseProjection (κ b)‖ =
        ‖P a - P b‖ := by
    change ‖(.id ℝ Vec3 - P a) - (.id ℝ Vec3 - P b)‖ = _
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
  exact ⟨hFdiff, hGdiff, hMdiff, hκdiff, hQdiff.trans_le hPdiff⟩

/-- An envelope radius chosen as a sufficiently negative power of the parent
parameter absorbs a fixed polynomial label Lipschitz bound.

For `C ≥ 0`, `c > 0` and exponents `p`, `q` there is a natural number `A ≥ 3` such that
`C D^p (2 ell) ≤ c D^(-q)` whenever `D ≥ 2` and `ell ≤ D^(-A)`. This is the choice of the
radius `ℓ_* ≤ D^(-A)` of the envelope in Subsection 5.1 of the paper, for one estimate. -/
theorem exists_envelopeExponent_for_label_error (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (p q : ℕ) :
    ∃ A : ℕ, 3 ≤ A ∧ ∀ {D ell : ℝ}, 2 ≤ D → ell ≤ (D ^ A)⁻¹ →
      C * D ^ p * (2 * ell) ≤ c * (D ^ q)⁻¹ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * C / c) (by norm_num : (1 : ℝ) < 2)
  refine ⟨p + q + (n + 3), by omega, ?_⟩
  intro D ell hD hell
  have hDpos : 0 < D := by linarith
  have hpow : 2 * C / c ≤ D ^ (n + 3) :=
    hn.le.trans ((pow_le_pow_left₀ (by norm_num) hD n).trans
      (pow_le_pow_right₀ (by linarith) (by omega)))
  have hratio : 2 * C / D ^ (n + 3) ≤ c := by
    apply (div_le_iff₀ (pow_pos hDpos _)).2
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hpow
  calc
    _ ≤ C * D ^ p * (2 * (D ^ (p + q + (n + 3)))⁻¹) := by gcongr
    _ = (2 * C / D ^ (n + 3)) * (D ^ q)⁻¹ := by
      rw [pow_add D (p + q) (n + 3), pow_add D p q]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio (by positivity)

end TorusEuler
