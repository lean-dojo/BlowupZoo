/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.AnalyticForce.Analytic
import NavierStokes.AnalyticForce.CauchyBounds
import NavierStokes.Robustness.Gevrey
import Questions.NavierStokes

/-!
# Analytic bounds for the companion fields, uniform on compact sets of times inside `(0, 1)`

## Motivation

Do the derivatives in space of the companion fields have the bounds of a real-analytic function
with constants that are uniform in the time, on compact sets of times inside `(0, 1)`
(question `analytic`, Hou's third question, "Could this blowup be built with a real-analytic
force?", thought experiment `analytic-force`)? Let `(u, p, f, K)` be a flow with the properties
of Theorem 1.1 at a viscosity `ν` and let `ρ` be admissible widths. The companion fields
`velocity u ρ`, `pressure p ρ`, `force ν u p f ρ` of `NavierStokes.AnalyticForce.Companion` are
real-analytic in space at every time `0 < t < 1` (`NavierStokes.AnalyticForce.Analytic`). This
file adds bounds for the derivatives in space of the same companion fields that are uniform on
compact sets of times: for every compact set `J` of times inside `(0, 1)` and every compact set
`B` of space there are constants `M` and `r > 0` with

`‖iteratedFDeriv ℝ k (fun y ↦ g (t, y)) x‖ ≤ M * k! * r⁻¹ ^ k`

for all `t ∈ J`, all `x ∈ B` and all orders `k`, where `g` is the companion velocity, the
companion pressure or the companion force.

## The idea

The norm is the norm of the full Fréchet derivative of order `k` in space. These are the Gevrey
bounds of order one, in space, with constants that are uniform in the time.

A Gaussian average in space is a Gaussian convolution, and the Gaussian convolution of a
continuous function that vanishes outside a compact set `K` is `I (exp (P x))`, where `P x` is
the exponent of the kernel in the Banach algebra `C(K, ℝ)` and `I` is integration against the
function. For the slices of one continuous field with compact support the compact set `K` and
the map `x ↦ exp (P x)` are the same at all times, so that only the norm of `I` depends on the
time, and this norm is bounded. The Cauchy bounds of the one analytic map `x ↦ exp (P x)` on a
compact set then give bounds for the averages with constants that do not depend on the time
(`cauchyBounds_integral_exp_sub`, `cauchyBounds_mollify`). In Lean the Gevrey bounds are
`NavierStokes.GevreyBound`.

Near a time of `(0, 1)` the companion velocity, the companion pressure and the time derivative
of the companion velocity are finite sums of Gaussian averages with coefficients that are
bounded functions of the time (`NavierStokes.AnalyticForce.Analytic`). So the bounds hold near
every time of `(0, 1)`, and the compactness of the set of times gives one pair of constants
(`CauchyBounds.of_isCompact`). The force is the residual of the companion velocity and pressure,
and the bounds pass to derivatives in space, sums and bilinear expressions.

## Main results

* **definition** `NavierStokes.AnalyticForce.AnalyticBounds g J B`: the bounds above for a field
  `g` on space-time, a set `J` of times and a set `B` of space, with one pair of constants `M`
  and `r > 0` for all times of `J`. It is stated with `NavierStokes.GevreyBound 1 M r⁻¹`.
* **general lemma** `NavierStokes.AnalyticForce.gevreyAt_one_of_analyticAt`: a map from a real
  normed space into a real Banach space that is real-analytic at a point is of Gevrey class one near
  the point (`NavierStokes.GevreyAt 1`).
* **general lemma** `NavierStokes.AnalyticForce.cauchyBounds_integral_exp_sub`: Gaussian
  convolutions `x ↦ ∫ v, exp (-(c * ‖x - v‖ ^ 2)) • h t v` of a family of continuous functions `h t`
  that are bounded by one constant and vanish outside one compact set have uniform Cauchy bounds on
  every compact set (`CauchyBounds`), for all parameters `t`.
* **general lemma** `NavierStokes.AnalyticForce.cauchyBounds_mollify`: the Gaussian average of width
  `ρ ≠ 0` of a continuous field with compact support has uniform Cauchy bounds in space on every
  compact set, for all times.
* **general lemma** `NavierStokes.AnalyticForce.cauchyBounds_velocity`, `cauchyBounds_pressure`,
  `SlabField.cauchyBounds_temporalDerivative`: for every slab field and widths that are not
  zero, the companion velocity, the companion pressure and the time derivative of the companion
  velocity have uniform Cauchy bounds in space on every compact set, for the times of a compact
  subset of `(0, 1)`.
* **construction** `NavierStokes.AnalyticForce.cauchyBounds_force`: the same for the companion
  force, for every flow with the properties of Theorem 1.1 and all admissible widths.
* **general lemma** `NavierStokes.AnalyticForce.analyticBounds_velocity`, `analyticBounds_pressure`:
  for every slab field and widths that are not zero, the bounds of the companion velocity and of
  the companion pressure for the times of `[a, b]` with `0 < a` and `b < 1` and the points of a
  closed ball, in the form `AnalyticBounds`.
* **construction** `NavierStokes.AnalyticForce.analyticBounds_force`: the same bounds for the
  companion force, for every flow with the properties of Theorem 1.1 and all admissible widths:
  for `0 < a`, `b < 1` and every `R` there are `M` and `r > 0` that bound the derivatives in
  space of every order `k` by `M k! r^(-k)` for `a ≤ t ≤ b` and `‖x‖ ≤ R`.

## Relations

* Uses, of this folder: `CauchyBounds`, its rules `CauchyBounds.of_isCompact`,
  `CauchyBounds.sum`, `CauchyBounds.smul`, `CauchyBounds.fderiv`, `CauchyBounds.bilin`,
  `CauchyBounds.clm_comp`, `CauchyBounds.clm_apply`, and `cauchyBounds_of_analyticOnNhd`,
  `eventually_norm_iteratedFDeriv_le` of `NavierStokes.AnalyticForce.CauchyBounds`;
  `kernelExponent`, `analyticOnNhd_kernelExponent`, `smulIntegral`, `integral_exp_sub_eq`,
  `integral_gaussian_translate` of `NavierStokes.AnalyticForce.GaussianAnalytic`;
  `eventually_add_tsum_piece`, `SlabField.eventually_temporalDerivative`,
  `SlabField.timeDeriv_cut` of `NavierStokes.AnalyticForce.Analytic`; `residual_companion` of
  `NavierStokes.AnalyticForce.Companion`.
* Uses, of the older library: the definitions `NavierStokes.GevreyBound` and
  `NavierStokes.GevreyAt` of `NavierStokes.Robustness.Gevrey`.
* Relation to `NavierStokes.AnalyticForce.Analytic`: `analyticOnNhd_velocity`,
  `analyticOnNhd_pressure`, `analyticOnNhd_force` give analyticity in space at each time of
  `(0, 1)`. This file adds bounds for the derivatives that are uniform on compact sets of times
  inside `(0, 1)` and of space. At one time the bounds follow from the analyticity
  (`NavierStokes.AnalyticForce.analyticBounds_singleton_of_analyticOnNhd` in
  `NavierStokes.AnalyticForce.Relations`); the uniformity in the time is not derived from the
  analyticity at each time, and no theorem of this folder derives the analyticity from the
  bounds.
* Relation to `NavierStokes.Robustness.Gevrey`: the docstring of that module says that
  `GevreyAt 1` for a real-analytic map is not proved there. `gevreyAt_one_of_analyticAt` proves
  it, for maps into a Banach space. `NavierStokes.AnalyticForce.Relations` states its
  contrapositive (`not_analyticAt_of_not_gevreyAt_one`).
* Used by `NavierStokes.AnalyticForce.Theorem`: the property `bounds` of `AnalyticBlowup` is
  stated with `AnalyticBounds`, and `analyticCompanion` uses `analyticBounds_velocity`,
  `analyticBounds_pressure`, `analyticBounds_force`.

## What stays open

The constants depend on `J`, on `B`, on the flow and on the widths. They come from an existence
statement and are not evaluated. Nothing is proved about them as `J` approaches the time `0` or
the singular time `1`, and they may degenerate there: no bound that is uniform up to the
singular time is proved. The bounds are for the derivatives in the space variable at the times
of `(0, 1)`: nothing is proved here about derivatives in time, about analyticity jointly in
time and space, or at the times `t ≥ 1`.

The bounds of hypothesis (1.6) of Constantin, Ignatova and Vicol (arXiv:2609.20803,
Theorem 1.1) are stated for the partial derivatives `∂ₓ^α` in place of the Fréchet derivative,
on balls and compact time intervals; the passage between the two forms is not proved here. From
the form above to the form of that hypothesis it is the inequality `|∂ₓ^α g| ≤ ‖D^k g‖` for
`k = |α|` (a partial derivative is the value of the derivative of order `k` on coordinate unit
vectors), with the same constants.

The definition `AnalyticBounds` does not ask that the slices of `g` are smooth; `CauchyBounds`
does, and so do the theorems that use it.

## Implementation notes

The Gaussian convolution is `I (exp (P x))`, where `P x` is the exponent of the kernel in the
Banach algebra `C(K, ℝ)` and `I` is integration against the function
(`kernelExponent`, `smulIntegral`, `integral_exp_sub_eq` of
`NavierStokes.AnalyticForce.GaussianAnalytic`). The compact set `K` and the map `x ↦ exp (P x)`
are the same for all members of the family, so that only the norm of `I` depends on the
parameter.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace NavierStokes.AnalyticForce

open NavierStokes.ProblemStatement (Space SpaceTime VelocityField PressureField
  temporalDerivative spatialDerivative advection pressureGradient spatialLaplacian
  coordinateVector)
open NavierStokesR3.ProblemStatement (CandidateProperties navierStokesResidual)
open NavierStokesR3.TimeCut (cut)

/-! ## Uniform analytic bounds of a field on space-time -/

section Bounds

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Uniform analytic bounds in space of a field on space-time.** There are constants `M` and
`r > 0` such that the derivative in space of every order `k` of the field `g` has norm at most
`M * r⁻¹ ^ k * k!` at every time `t ∈ J` and every point `x ∈ B`: the slices `g (t, ·)` with
`t ∈ J` have the Gevrey bounds of order one `NavierStokes.GevreyBound 1 M r⁻¹` on `B`, with one
pair of constants. The constants do not depend on `t`, on `x` or on `k`. The definition does not
ask that the slices of `g` are smooth; `CauchyBounds` does, and so do the theorems that use
it. -/
def AnalyticBounds (g : SpaceTime → F) (J : Set ℝ) (B : Set Space) : Prop :=
  ∃ M r : ℝ, 0 < r ∧ ∀ t ∈ J, GevreyBound 1 M r⁻¹ (fun y : Space ↦ g (t, y)) B

/-- Uniform Cauchy bounds for the slices in space of a field on space-time are uniform analytic
bounds of the field. -/
theorem CauchyBounds.analyticBounds {g : SpaceTime → F} {J : Set ℝ} {B : Set Space}
    (h : CauchyBounds (fun (t : ℝ) (y : Space) ↦ g (t, y)) J B) : AnalyticBounds g J B := by
  obtain ⟨M, r, hr, hb⟩ := h.bound
  refine ⟨M, r, hr, fun t ht m y hy ↦ ?_⟩
  rw [Real.rpow_one, mul_right_comm]
  exact hb t ht y hy m

/-- **A real-analytic map is of Gevrey class one.** A map from a real normed space into a real
Banach space that is real-analytic at a point `x₀` is of Gevrey class `1` near `x₀`
(`NavierStokes.GevreyAt`): it is smooth on a ball around `x₀` and has bounds `C R ^ m m!` for its
derivatives of every order `m` there.

Why it matters: it places the real-analytic maps in the Gevrey scale of
`NavierStokes.Robustness.Gevrey`, where this implication is stated as not proved.

Proof idea: the Cauchy bounds near a point of analyticity (`eventually_norm_iteratedFDeriv_le`)
are the Gevrey bounds of order one, and an analytic map is smooth near the point. -/
@[answers analytic : lemma]
theorem gevreyAt_one_of_analyticAt {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {Φ : E → G} {x₀ : E}
    (h : AnalyticAt ℝ Φ x₀) : GevreyAt 1 Φ x₀ := by
  obtain ⟨M, r, -, -, hev⟩ := eventually_norm_iteratedFDeriv_le h
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and h.eventually_analyticAt)
  refine ⟨ρ, hρ, fun x hx ↦ ((hball x hx).2.contDiffAt (n := ∞)).contDiffWithinAt, M, r⁻¹,
    fun m y hy ↦ ?_⟩
  rw [Real.rpow_one, mul_right_comm]
  exact (hball y hy).1 m

end Bounds

/-! ## Gaussian convolutions of a bounded family -/

section Gaussian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integration against a continuous function `h` with `‖h v‖ ≤ C`, as a continuous linear
map on `C(K, ℝ)` for a compact set `K`, has norm at most `C` times the volume of `K`. -/
private theorem norm_smulIntegral_le {K : Set V} [CompactSpace K] {h : V → F}
    (hc : Continuous h) {C : ℝ} (hC : ∀ v, ‖h v‖ ≤ C) :
    ‖smulIntegral K hc‖ ≤ C * (Measure.comap (Subtype.val : K → V) volume).real univ := by
  have hi : Integrable (fun v : K ↦ ‖h v‖) (Measure.comap Subtype.val volume) :=
    integrable_comap_subtype (by fun_prop)
  have hconst : Integrable (fun _ : K ↦ C) (Measure.comap Subtype.val volume) :=
    integrable_comap_subtype continuous_const
  have h1 : ‖smulIntegral K hc‖ ≤ ∫ v : K, ‖h v‖ ∂(Measure.comap Subtype.val volume) :=
    LinearMap.mkContinuous_norm_le _ (integral_nonneg fun v ↦ norm_nonneg _) _
  refine h1.trans ((integral_mono hi hconst fun v ↦ hC v).trans_eq ?_)
  rw [integral_const, smul_eq_mul, mul_comm]

/-- **Gaussian convolutions of a bounded family have uniform Cauchy bounds.** Let `V` be a
finite-dimensional real inner product space with its volume and `h t : V → F` a family of
continuous functions that vanish outside one compact set `K` and satisfy `‖h t v‖ ≤ C` with one
constant `C`. For every real `c` and every compact set `s`, the functions
`x ↦ ∫ v, exp (-(c * ‖x - v‖ ^ 2)) • h t v` are smooth and their derivatives of every order `k`
are at most `M * k! * r⁻¹ ^ k` on `s`, with constants `M` and `r > 0` that do not depend on the
parameter `t`.

Why it matters: the constants do not depend on the member of the family, and this is what makes
the bounds for the Gaussian averages uniform in the time.

Proof idea: the convolution is `I (exp (P x))` with one analytic map `x ↦ exp (P x)` into
`C(K, ℝ)` and the integration `I` against `h t`, a continuous linear map of norm at most `C`
times the volume of `K`; the Cauchy bounds of the analytic map on `s` pass to the family. -/
theorem cauchyBounds_integral_exp_sub {h : ι → V → F} {K : Set V} (hK : IsCompact K)
    (hc : ∀ t, Continuous (h t)) (h0 : ∀ t, ∀ v ∉ K, h t v = 0) {C : ℝ}
    (hC : ∀ t v, ‖h t v‖ ≤ C) (c : ℝ) {s : Set V} (hs : IsCompact s) :
    CauchyBounds (fun t x ↦ ∫ v, Real.exp (-(c * ‖x - v‖ ^ 2)) • h t v) univ s := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hΦ : AnalyticOnNhd ℝ (fun x : V ↦ NormedSpace.exp (kernelExponent K c x)) univ :=
    fun x _ ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
      (analyticOnNhd_kernelExponent K c x (mem_univ x))
  have hbase := (cauchyBounds_of_analyticOnNhd hΦ (univ : Set ι) hs).clm_apply
    (L := fun t ↦ smulIntegral K (hc t)) fun t _ ↦ norm_smulIntegral_le (hc t) (hC t)
  exact hbase.congr fun t _ ↦ funext fun x ↦ integral_exp_sub_eq (hc t) (h0 t) c x

end Gaussian

/-! ## Bounds for the bumps -/

/-- A bump is at most one in absolute value. -/
private theorem abs_bump_le_one (n : ℤ) (t : ℝ) : |bump n t| ≤ 1 := by
  rw [abs_of_nonneg (bump_nonneg n t)]
  exact bump_le_one n t

/-- The derivative of a bump is bounded on the whole line. -/
private theorem exists_abs_deriv_bump_le (n : ℤ) : ∃ C : ℝ, ∀ t, |deriv (bump n) t| ≤ C := by
  obtain ⟨C, hC⟩ :=
    (BoundedSmooth.of_hasCompactSupport (contDiff_bump n) (hasCompactSupport_bump n)).bound 1
  refine ⟨C, fun t ↦ ?_⟩
  rw [← Real.norm_eq_abs, norm_deriv_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
  exact hC t

/-! ## Gaussian averages of a field on space-time -/

section Fields

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Gaussian average has Cauchy bounds in space that are uniform in all times.** For a
continuous field `w` on space-time with compact support, a width `ρ ≠ 0` and a compact set `B` of
space, the functions `x ↦ mollify ρ w (t, x)` are smooth and their derivatives of every order `k`
are at most `M * k! * r⁻¹ ^ k` on `B`, with constants `M` and `r > 0` that do not depend on the
time `t`.

Why it matters: near each time of `(0, 1)` the companion fields are finite sums of such
averages, so their uniform bounds come from this statement.

Proof idea: the average at the time `t` is a constant times the Gaussian convolution of the
slice `w (t, ·)`; the slices are bounded by one constant and vanish outside one compact set, so
`cauchyBounds_integral_exp_sub` applies. -/
@[answers analytic : lemma]
theorem cauchyBounds_mollify {w : SpaceTime → F} (hc : Continuous w) (hs : HasCompactSupport w)
    {ρ : ℝ} (hρ : ρ ≠ 0) {B : Set Space} (hB : IsCompact B) :
    CauchyBounds (fun (t : ℝ) (x : Space) ↦ mollify ρ w (t, x)) univ B := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  have hK : IsCompact (Prod.snd '' tsupport w) := hs.isCompact.image continuous_snd
  have h0 : ∀ t : ℝ, ∀ v ∉ Prod.snd '' tsupport w, w (t, v) = 0 := fun t v hv ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hv ⟨(t, v), hmem, rfl⟩
  have hker := cauchyBounds_integral_exp_sub (h := fun (t : ℝ) (y : Space) ↦ w (t, y)) hK
    (fun t ↦ hc.comp (Continuous.prodMk_right t)) h0 (fun t v ↦ hC (t, v)) (ρ⁻¹ ^ 2) hB
  refine (hker.const_smul
    ((gaussMass.real univ)⁻¹ * |(ρ ^ Module.finrank ℝ Space)⁻¹|)).congr
      fun t _ ↦ funext fun x ↦ ?_
  rw [mollify_eq_integral, integral_gaussian_translate (fun y : Space ↦ w (t, y)) hρ x, mul_smul]

/-! ## The companion of a slab field -/

variable {g : SpaceTime → F} {K : Set Space}

/-- **The companion of a slab field has uniform Cauchy bounds in space on compact sets of times
of `(0, 1)`.** For a slab field `g`, widths that are not zero, a compact set `J ⊆ (0, 1)` of
times and a compact set `B` of space, the functions `x ↦ g (t, x) + ∑' n, piece g n (ρ n) (t, x)`
with `t ∈ J` are smooth and their derivatives of every order `k` are at most `M * k! * r⁻¹ ^ k`
on `B`, with constants that do not depend on `t ∈ J`. The constants depend on `J`. -/
theorem SlabField.cauchyBounds_add_tsum_piece (hg : SlabField g K) {ρ : ℤ → ℝ}
    (hρ : ∀ n, ρ n ≠ 0) {J : Set ℝ} (hJ : IsCompact J) (hJ' : J ⊆ Ioo (0 : ℝ) 1) {B : Set Space}
    (hB : IsCompact B) :
    CauchyBounds (fun (t : ℝ) (x : Space) ↦ g (t, x) + ∑' n, piece g n (ρ n) (t, x)) J B := by
  refine CauchyBounds.of_isCompact hJ fun t ht ↦ ?_
  obtain ⟨S, hS⟩ := eventually_add_tsum_piece g ρ (hJ' ht)
  have hsum : CauchyBounds (fun (t' : ℝ) (x : Space) ↦
      ∑ n ∈ S, bump n t' • mollify (ρ n) (cut (wide n) g) (t', x)) univ B :=
    CauchyBounds.sum fun n _ ↦
      (cauchyBounds_mollify (hg.contDiff_cut_wide n).continuous
        (hg.hasCompactSupport_cut_wide n) (hρ n) hB).smul fun t' _ ↦ abs_bump_le_one n t'
  exact ⟨_, mem_nhdsWithin_of_mem_nhds hS,
    (hsum.mono (subset_univ _) subset_rfl).congr fun t' ht' ↦ funext fun x ↦ ht' x⟩

end Fields

/-! ## The companion fields -/

variable {u : VelocityField} {p : PressureField} {K : Set Space} {ρ : ℤ → ℝ}

/-- **The time derivative of the companion velocity has uniform Cauchy bounds in space on
compact sets of times of `(0, 1)`.** For a slab field `u`, widths that are not zero, a compact
set `J ⊆ (0, 1)` of times and a compact set `B` of space, the functions
`x ↦ temporalDerivative (velocity u ρ) t x` with `t ∈ J` are smooth and their derivatives of
every order `k` are at most `M * k! * r⁻¹ ^ k` on `B`, with constants that do not depend on
`t ∈ J`.

Why it matters: the time derivative of the companion velocity is one of the four terms of the
companion force.

Proof idea: near each time of `J` it is a finite sum of Gaussian averages with bounded
coefficients (`SlabField.eventually_temporalDerivative`); `cauchyBounds_mollify` bounds each
term, and the compactness of `J` gives one pair of constants (`CauchyBounds.of_isCompact`). -/
theorem SlabField.cauchyBounds_temporalDerivative (hu : SlabField u K) (hρ : ∀ n, ρ n ≠ 0)
    {J : Set ℝ} (hJ : IsCompact J) (hJ' : J ⊆ Ioo (0 : ℝ) 1) {B : Set Space}
    (hB : IsCompact B) :
    CauchyBounds (fun (t : ℝ) (x : Space) ↦ temporalDerivative (velocity u ρ) t x) J B := by
  refine CauchyBounds.of_isCompact hJ fun t ht ↦ ?_
  obtain ⟨S, hS⟩ := hu.eventually_temporalDerivative ρ (hJ' ht)
  have hsum : CauchyBounds (fun (t' : ℝ) (x : Space) ↦
      ∑ n ∈ S, (bump n t' • mollifyTimeDeriv u n (ρ n) (t', x) +
        deriv (bump n) t' • mollify (ρ n) (cut (wide n) u) (t', x))) univ B :=
    CauchyBounds.sum fun n _ ↦ by
      obtain ⟨C, hC⟩ := exists_abs_deriv_bump_le n
      have hd := SlabField.timeDeriv_cut hu n
      exact ((cauchyBounds_mollify hd.1 hd.2 (hρ n) hB).smul fun t' _ ↦
          abs_bump_le_one n t').add
        ((cauchyBounds_mollify (hu.contDiff_cut_wide n).continuous (hu.hasCompactSupport_cut_wide n)
          (hρ n) hB).smul fun t' _ ↦ hC t')
  exact ⟨_, mem_nhdsWithin_of_mem_nhds hS,
    (hsum.mono (subset_univ _) subset_rfl).congr fun t' ht' ↦ funext fun x ↦ (ht' x).2⟩

/-- **The companion velocity has uniform Cauchy bounds in space on compact sets of times of
`(0, 1)`.** For a slab field `u`, widths that are not zero, a compact set `J ⊆ (0, 1)` of times
and a compact set `B` of space, the functions `x ↦ velocity u ρ (t, x)` with `t ∈ J` are smooth
and their derivatives of every order `k` are at most `M * k! * r⁻¹ ^ k` on `B`, with constants
that do not depend on `t ∈ J`.

Why it matters: it gives the bounds for the velocity in `analyticBounds_velocity`, and the
bounds for the advection term and the Laplacian in the companion force.

Proof idea: the case of the velocity of `SlabField.cauchyBounds_add_tsum_piece`: near each time
of `J` a finite sum of Gaussian averages, then the compactness of `J`. -/
theorem cauchyBounds_velocity (hu : SlabField u K) (hρ : ∀ n, ρ n ≠ 0) {J : Set ℝ}
    (hJ : IsCompact J) (hJ' : J ⊆ Ioo (0 : ℝ) 1) {B : Set Space} (hB : IsCompact B) :
    CauchyBounds (fun (t : ℝ) (x : Space) ↦ velocity u ρ (t, x)) J B :=
  hu.cauchyBounds_add_tsum_piece hρ hJ hJ' hB

/-- **The companion pressure has uniform Cauchy bounds in space on compact sets of times of
`(0, 1)`.** For a slab field `p`, widths that are not zero, a compact set `J ⊆ (0, 1)` of times
and a compact set `B` of space, the functions `x ↦ pressure p ρ (t, x)` with `t ∈ J` are smooth
and their derivatives of every order `k` are at most `M * k! * r⁻¹ ^ k` on `B`, with constants
that do not depend on `t ∈ J`.

Why it matters: it gives the bounds for the pressure in `analyticBounds_pressure`, and the
bounds for the pressure gradient in the companion force.

Proof idea: the case of the pressure of `SlabField.cauchyBounds_add_tsum_piece`. -/
theorem cauchyBounds_pressure (hp : SlabField p K) (hρ : ∀ n, ρ n ≠ 0) {J : Set ℝ}
    (hJ : IsCompact J) (hJ' : J ⊆ Ioo (0 : ℝ) 1) {B : Set Space} (hB : IsCompact B) :
    CauchyBounds (fun (t : ℝ) (x : Space) ↦ pressure p ρ (t, x)) J B :=
  hp.cauchyBounds_add_tsum_piece hρ hJ hJ' hB

/-! ## Operators in space keep the bounds -/

variable {v : VelocityField} {q : PressureField} {J : Set ℝ} {B : Set Space}

/-- The advection term of a velocity whose slices have uniform Cauchy bounds has uniform Cauchy
bounds. -/
private theorem cauchyBounds_advection
    (hv : CauchyBounds (fun (t : ℝ) (x : Space) ↦ v (t, x)) J B) :
    CauchyBounds (fun (t : ℝ) (x : Space) ↦ advection v t x) J B :=
  hv.fderiv.bilin (ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)) hv

/-- The Laplacian of a velocity whose slices have uniform Cauchy bounds has uniform Cauchy
bounds. -/
private theorem cauchyBounds_spatialLaplacian
    (hv : CauchyBounds (fun (t : ℝ) (x : Space) ↦ v (t, x)) J B) :
    CauchyBounds (fun (t : ℝ) (x : Space) ↦ spatialLaplacian v t x) J B :=
  CauchyBounds.sum fun i _ ↦
    (hv.fderiv.clm_comp (ContinuousLinearMap.apply ℝ Space (coordinateVector i))).fderiv.clm_comp
      (ContinuousLinearMap.apply ℝ Space (coordinateVector i))

/-- The gradient of a pressure whose slices have uniform Cauchy bounds has uniform Cauchy
bounds. -/
private theorem cauchyBounds_pressureGradient
    (hq : CauchyBounds (fun (t : ℝ) (x : Space) ↦ q (t, x)) J B) :
    CauchyBounds (fun (t : ℝ) (x : Space) ↦ pressureGradient q t x) J B :=
  CauchyBounds.sum fun i _ ↦ hq.fderiv.clm_comp
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (coordinateVector i)).comp
      (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)))

/-! ## The companion force -/

variable {ν : ℝ} {f : VelocityField}

/-- **The companion force has uniform Cauchy bounds in space on compact sets of times of
`(0, 1)`.** For a flow `(u, p, f, K)` with the properties of Theorem 1.1 at viscosity `ν`,
admissible widths `ρ`, a compact set `J ⊆ (0, 1)` of times and a compact set `B` of space, the
functions `x ↦ force ν u p f ρ (t, x)` with `t ∈ J` are smooth and their derivatives of every
order `k` are at most `M * k! * r⁻¹ ^ k` on `B`, with constants that do not depend on `t ∈ J`.
The constants depend on `J` and nothing is proved about them as `J` approaches the times `0`
and `1`.

Why it matters: besides the analyticity in space of the companion force, this gives bounds for its
derivatives in space that are uniform in the time on compact subsets of `(0, 1)`.

Proof idea: the force is the residual of the companion velocity and pressure
(`residual_companion`), and uniform Cauchy bounds pass to derivatives in space, sums and
bilinear expressions (`CauchyBounds.fderiv`, `CauchyBounds.sum`, `CauchyBounds.bilin`). -/
theorem cauchyBounds_force (h : CandidateProperties ν u p f K) (hρ : Admissible u p ρ)
    (hJ : IsCompact J) (hJ' : J ⊆ Ioo (0 : ℝ) 1) (hB : IsCompact B) :
    CauchyBounds (fun (t : ℝ) (x : Space) ↦ force ν u p f ρ (t, x)) J B := by
  have hu := slabField_velocity h
  have hne : ∀ n, ρ n ≠ 0 := fun n ↦ (hρ.pos n).ne'
  have hv := cauchyBounds_velocity hu hne hJ hJ' hB
  have hq := cauchyBounds_pressure (slabField_pressure h) hne hJ hJ' hB
  have hres := (((hu.cauchyBounds_temporalDerivative hne hJ hJ' hB).add
    (cauchyBounds_advection hv)).add ((cauchyBounds_spatialLaplacian hv).const_smul (-ν))).add
      (cauchyBounds_pressureGradient hq)
  refine hres.congr fun t ht ↦ funext fun x ↦ ?_
  rw [← residual_companion h hρ (hJ' ht) x]
  simp only [navierStokesResidual, sub_eq_add_neg, neg_smul]

/-! ## Bounds on compact time intervals and closed balls -/

/-- **Uniform analytic bounds for the companion velocity.** For a slab field `u`, widths that are
not zero, `0 < a`, `b < 1` and a radius `R`, there are `M` and `r > 0` such that the derivative
in space of every order `k` of `velocity u ρ` has norm at most `M * k! * r⁻¹ ^ k` at every time
`t ∈ [a, b]` and every point `x` with `‖x‖ ≤ R`. The constants depend on `a`, `b` and `R`;
nothing is proved about them as `a` tends to `0` or `b` tends to `1`.

Why it matters: this is the velocity part of the property `bounds` of `AnalyticBlowup` in
`NavierStokes.AnalyticForce.Theorem`.

Proof idea: `cauchyBounds_velocity` for the compact sets `[a, b] ⊆ (0, 1)` and the closed ball,
read as `AnalyticBounds` (`CauchyBounds.analyticBounds`). -/
theorem analyticBounds_velocity (hu : SlabField u K) (hρ : ∀ n, ρ n ≠ 0) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) (R : ℝ) :
    AnalyticBounds (velocity u ρ) (Icc a b) (Metric.closedBall 0 R) :=
  (cauchyBounds_velocity hu hρ isCompact_Icc (Icc_subset_Ioo ha hb)
    (isCompact_closedBall 0 R)).analyticBounds

/-- **Uniform analytic bounds for the companion pressure.** For a slab field `p`, widths that are
not zero, `0 < a`, `b < 1` and a radius `R`, there are `M` and `r > 0` such that the derivative
in space of every order `k` of `pressure p ρ` has norm at most `M * k! * r⁻¹ ^ k` at every time
`t ∈ [a, b]` and every point `x` with `‖x‖ ≤ R`. The constants depend on `a`, `b` and `R`;
nothing is proved about them as `a` tends to `0` or `b` tends to `1`.

Why it matters: this is the pressure part of the property `bounds` of `AnalyticBlowup` in
`NavierStokes.AnalyticForce.Theorem`.

Proof idea: `cauchyBounds_pressure` for the compact sets `[a, b] ⊆ (0, 1)` and the closed ball,
read as `AnalyticBounds` (`CauchyBounds.analyticBounds`). -/
theorem analyticBounds_pressure (hp : SlabField p K) (hρ : ∀ n, ρ n ≠ 0) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) (R : ℝ) :
    AnalyticBounds (pressure p ρ) (Icc a b) (Metric.closedBall 0 R) :=
  (cauchyBounds_pressure hp hρ isCompact_Icc (Icc_subset_Ioo ha hb)
    (isCompact_closedBall 0 R)).analyticBounds

/-- **Uniform analytic bounds for the companion force.** For a flow `(u, p, f, K)` with the
properties of Theorem 1.1 at viscosity `ν`, admissible widths `ρ`, `0 < a`, `b < 1` and a radius
`R`, there are `M` and `r > 0` such that the derivative in space of every order `k` of the
companion force `force ν u p f ρ` has norm at most `M * k! * r⁻¹ ^ k` at every time `t ∈ [a, b]`
and every point `x` with `‖x‖ ≤ R`. The constants depend on `a`, `b` and `R`; nothing is proved
about them as `a` tends to `0` or `b` tends to the singular time `1`, and no bound that is
uniform up to the singular time is proved.

Why it matters: this is the force part of the property `bounds` of `AnalyticBlowup` in
`NavierStokes.AnalyticForce.Theorem`: the answer to question `analytic` in the space variable
with bounds, on compact sets of times inside `(0, 1)`.

Proof idea: `cauchyBounds_force` for the compact sets `[a, b] ⊆ (0, 1)` and the closed ball,
read as `AnalyticBounds` (`CauchyBounds.analyticBounds`). -/
@[answers analytic : construction]
theorem analyticBounds_force (h : CandidateProperties ν u p f K) (hρ : Admissible u p ρ) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) (R : ℝ) :
    AnalyticBounds (force ν u p f ρ) (Icc a b) (Metric.closedBall 0 R) :=
  (cauchyBounds_force h hρ isCompact_Icc (Icc_subset_Ioo ha hb)
    (isCompact_closedBall 0 R)).analyticBounds

end NavierStokes.AnalyticForce
