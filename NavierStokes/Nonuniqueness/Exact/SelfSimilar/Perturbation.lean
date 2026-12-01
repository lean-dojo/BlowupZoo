/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PDE.Analysis.Calculus.Homogeneous
public import PDE.Analysis.MeasureTheory.Lp.RadialPower
public import NavierStokes.Nonuniqueness.Exact.SelfSimilar.Setting
public import NavierStokes.Nonuniqueness.Exact.Statement.UnstableProfile
public import PDE.Analysis.Calculus.SymbolDecay.Global
public import PDE.Analysis.MeasureTheory.Lp.Composition.DilationHomogeneous

/-!
# The self-similar setting, continued: (1.7), (1.10), (1.11) and Remark 2

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Sections 1.2 and 1.3, pp. 3-4:

> The initial data, as per (1.4), translates into the following boundary condition for (1.6),
> `Ũ(ξ) = |ξ|⁻¹ A(ξ/|ξ|) + o(1/|ξ|)`, `|ξ| → +∞`. (1.7)
>
> To establish nonuniqueness, a second solution is sought in the form
> `ũ(t, x) = t^{-1/2} Ũ(x/√t) + t^{-1/2} φ(t, x/√t)`. Plugging this ansatz into (1.6) and
> introducing the rescaled time `τ = log t`, `φ` satisfies
> `∂_τ φ - L_Ũ φ + Π(φ·∇φ) = 0`, `div φ = 0`. (1.10)
>
> Remark 2. Note that due to the slow decay of `u_in = O(1/|x|)`, the solution is not in `L²`
> and thus not a Leray–Hopf solution.
>
> Here, `Ũ_lin` solves the linearized equation `∂_τ Ũ_lin = L_Ũ Ũ_lin` (1.11) and decays at the
> rate `O(e^{aτ})`.

## Motivation

In which sense does a profile with the boundary condition (1.7) have the datum (1.4) as
initial value, and why is the equation (1.10) for a perturbation of the profile the right one?
And why can the self-similar solution itself not be the Leray–Hopf solution of Theorem 1?

## The idea

* **(1.7).** At a point `x ≠ 0` the similarity variable `ξ = x/√t` goes to infinity as
  `t ↓ 0`, and `t^{-1/2} u_in(x/√t) = u_in(x)` because the datum is homogeneous of degree `-1`.
  So `u(t, x) - u_in(x) = t^{-1/2} (Ũ - u_in)(ξ)`, and `o(1/|ξ|) = o(√t)` cancels the factor.
* **(1.10).** For a profile `W(τ)` that depends on `τ = log t`, the time derivative of
  `t^{-1/2} W(log t)(x/√t)` has the extra term `t^{-3/2} ∂_τ W`. So the residual of the momentum
  equation is `t^{-3/2}` times `∂_τ W` plus the residual of (1.6) for `W(τ)`. With `W = Ũ + φ`
  the residual of (1.6) is that of `Ũ`, plus the linearization at `Ũ` applied to `φ`, which is
  `-L_Ũ φ`, plus `(φ·∇)φ` (PDEAtlas's `stationaryVelocityOperator_add_smul`).
* **(1.11).** `L_Ũ` is linear, so `e^{aτ} v` solves the linearized equation when `L_Ũ v = a v`.
* **Remark 2.** A function on `ℝ³` that is homogeneous of degree `-1` is unchanged by the
  rescaling `f ↦ R⁻¹ f(·/R)`, which multiplies the `L²` norm by `R^{1/2}`. So its `L²` norm is
  `0` or `∞`. And `‖t^{-1/2} Ũ(·/√t)‖₂ = t^{1/4} ‖Ũ‖₂`: the energy of a self-similar field is
  infinite or grows with `t`, so it does not satisfy the energy inequality unless `Ũ = 0`.

## Main results

* `HasFarField`, `HasFarField.of_isBigO`, `HasFarField.of_farFieldRate`: the boundary condition, and
  that the rate `O(|ξ|⁻²)` of (1.13) implies it.
* `HasFarField.tendsto_integral_norm_sub` (**all** continuous `Ũ` with (1.7), `A` bounded,
  measurable and homogeneous of degree zero, all compact `K`): `u(t) → u_in` in `L¹(K)` as
  `t ↓ 0`. `UnstableProfile.tendsto_integral_norm_sub` is the case of a profile of Section 2.2
  with the rate (1.13). `hasFarField_inv_sqrt`, `tendsto_integral_norm_sub_inv_sqrt` (**one
  example** for each constant `A = a`): the premises can hold with `A ≠ 0`.
* `HasFarField.tendsto_selfSimilarVelocity` (**all** `Ũ` with (1.7), `A` homogeneous of degree zero,
  `x ≠ 0`): `u(t, x) → u_in(x)` as `t ↓ 0`.
* `hasDerivAt_selfSimilarVelocity_log`, `selfSimilar_momentum_log` (**all** profiles that are
  jointly differentiable in `(τ, ξ)` and smooth in `ξ`): the residual identity with `∂_τ`.
* `perturbationResidual`, `perturbed_momentum`, `navierStokes_perturbed_iff` (**all** such `φ`, `q`,
  and all solutions `(Ũ, P̃)` of (1.6)): the ansatz solves the momentum equation of (1.1) exactly
  when `φ` solves (1.10) in its pressure form.
* `linearizedOperator_const_smul`, `deriv_exp_smul_eq_linearizedOperator` (**all** differentiable
  `v`): (1.11).
* `not_memLp_scaleInvariantDatum`, `eLpNorm_selfSimilarVelocity` (**all**): Remark 2.

## Readings

* (1.7) is a little-o along the filter of complements of compact sets.
* (1.10) is in pressure form: `∂_τ φ - L_Ũ φ + (φ·∇)φ + ∇q = 0`, with `L_Ũ` of (1.9) without the
  Leray projection. "Plugging this ansatz into (1.6)" is read as plugging it into (1.1).
* Remark 2 is proved here for the datum, with the scaling of the norm of the solution. That
  the profile `Ũ` of an unstable self-similar solution is not square integrable is
  `Exact.not_memLp_profile` (in `Exact.Leray.ProdiSerrin`, which needs the energy equality).

## Relations

`selfSimilar_momentum_log` extends `selfSimilar_momentum` to profiles that depend on `τ`; for a
constant profile the term `∂_τ W` vanishes. Uses PDEAtlas's
`stationaryVelocityOperator_add_smul`, `nonlinearField_dilateField`,
`PDE.gradient_add_of_differentiableAt` and the staged
`MeasureTheory.eLpNorm_eq_zero_or_top_of_homogeneous` and
`PDE.Analysis.isLittleO_inv_norm_sq_inv_norm`.
Proposition 4 of the paper (`Exact.isLittleO_isBigO_smoothProfile_sub`) proves (1.7) and (1.13) for
the exact profile; its first clause is `HasFarField` written out.

## What stays open

(1.10) with the Leray projection.
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory Asymptotics
open scoped RealInnerProductSpace ENNReal

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable {U : ℝ^3 → ℝ^3} {P : ℝ^3 → ℝ} {A : ℝ^3 → ℝ^3}

/-! ### (1.7): the boundary condition and the initial value -/

/-- **(1.7)**: `Ũ(ξ) = |ξ|⁻¹ A(ξ/|ξ|) + o(1/|ξ|)` as `|ξ| → +∞`. -/
def HasFarField (U A : ℝ^3 → ℝ^3) : Prop :=
  (fun ξ ↦ U ξ - scaleInvariantDatum A ξ) =o[cocompact (ℝ^3)] fun ξ ↦ ‖ξ‖⁻¹

/-- A remainder of size `O(|ξ|⁻²)` satisfies (1.7). -/
theorem HasFarField.of_isBigO
    (h : (fun ξ ↦ U ξ - scaleInvariantDatum A ξ) =O[cocompact (ℝ^3)] fun ξ ↦ ‖ξ‖⁻¹ ^ 2) :
    HasFarField U A :=
  h.trans_isLittleO PDE.Analysis.isLittleO_inv_norm_sq_inv_norm

/-- **(1.13) implies (1.7)**: the far-field rate of the exact profile is sharper than the
boundary condition asks. -/
theorem HasFarField.of_farFieldRate {E : UnstableProfile} (h : E.FarFieldRate) :
    HasFarField E.U E.A :=
  HasFarField.of_isBigO h

/-- **"The initial data, as per (1.4), translates into the following boundary condition"**
(p. 3). If `Ũ` satisfies (1.7) and `A` is homogeneous of degree zero, then at every `x ≠ 0`
the self-similar field `u(t, x) = t^{-1/2} Ũ(x/√t)` tends to the datum `u_in(x)` as `t ↓ 0`. -/
theorem HasFarField.tendsto_selfSimilarVelocity (hA : ∀ x (c : ℝ), 0 < c → A (c • x) = A x)
    (h : HasFarField U A) {x : ℝ^3} (hx : x ≠ 0) :
    Tendsto (fun t ↦ selfSimilarVelocity U t x) (𝓝[>] 0) (𝓝 (scaleInvariantDatum A x)) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt : Tendsto (fun t : ℝ ↦ (√t)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · exact (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using Real.sqrt_pos.mpr ht
  have hξ : Tendsto (fun t : ℝ ↦ (√t)⁻¹ • x) (𝓝[>] 0) (cocompact (ℝ^3)) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine (hsqrt.atTop_mul_const hx0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t))]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < ε * ‖x‖ / 2 := by positivity
  filter_upwards [isLittleO_iff.mp (h.comp_tendsto hξ) hc, self_mem_nhdsWithin] with t hb ht
  have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hs : 0 < (√t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hsplit : selfSimilarVelocity U t x - scaleInvariantDatum A x =
      (√t)⁻¹ • (U ((√t)⁻¹ • x) - scaleInvariantDatum A ((√t)⁻¹ • x)) := by
    rw [smul_sub, ← selfSimilarVelocity_apply, ← selfSimilarVelocity_apply (scaleInvariantDatum A),
      selfSimilarVelocity_scaleInvariantDatum hA ht]
  have hb' : ‖U ((√t)⁻¹ • x) - scaleInvariantDatum A ((√t)⁻¹ • x)‖ ≤
      ε * ‖x‖ / 2 * ((√t)⁻¹ * ‖x‖)⁻¹ := by
    simpa only [Function.comp_apply, norm_inv, norm_norm, norm_smul, norm_mul,
      Real.norm_of_nonneg hs.le] using hb
  rw [dist_eq_norm, hsplit, norm_smul, Real.norm_of_nonneg hs.le]
  calc (√t)⁻¹ * ‖U ((√t)⁻¹ • x) - scaleInvariantDatum A ((√t)⁻¹ • x)‖
      ≤ (√t)⁻¹ * (ε * ‖x‖ / 2 * ((√t)⁻¹ * ‖x‖)⁻¹) := by gcongr
    _ = ε / 2 := by
      field_simp
    _ < ε := half_lt_self hε

/-- Under (1.7), `|ξ| |Ũ(ξ) - u_in(ξ)|` is bounded, for a continuous `Ũ` and a bounded `A`:
at infinity by (1.7), and on a ball because `Ũ` is bounded there and `|ξ| |u_in(ξ)| = |A(ξ)|`. -/
theorem HasFarField.exists_norm_mul_le (h : HasFarField U A) (hU : Continuous U) {M : ℝ}
    (hM : ∀ x, ‖A x‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖ξ‖ * ‖U ξ - scaleInvariantDatum A ξ‖ ≤ C := by
  have h1 : ∀ᶠ ξ in Bornology.cobounded (ℝ^3),
      ‖U ξ - scaleInvariantDatum A ξ‖ ≤ 1 * ‖‖ξ‖⁻¹‖ := by
    rw [Metric.cobounded_eq_cocompact]
    exact isLittleO_iff.mp h one_pos
  obtain ⟨r, -, hr⟩ := (Filter.hasBasis_cobounded_norm (E := ℝ^3)).eventually_iff.mp h1
  obtain ⟨CU, hCU⟩ := (isCompact_closedBall (0 : ℝ^3) (max r 0)).exists_bound_of_continuousOn
    hU.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hCU0 : 0 ≤ CU := (norm_nonneg _).trans (hCU 0 (by simp))
  refine ⟨max 1 (max r 0 * CU + M), by positivity, fun ξ ↦ ?_⟩
  rcases lt_or_ge (max r 0) ‖ξ‖ with hξ | hξ
  · have hξ0 : 0 < ‖ξ‖ := (le_max_right r 0).trans_lt hξ
    have hg := hr ((le_max_left r 0).trans hξ.le)
    rw [one_mul, norm_inv, norm_norm] at hg
    calc ‖ξ‖ * ‖U ξ - scaleInvariantDatum A ξ‖ ≤ ‖ξ‖ * ‖ξ‖⁻¹ :=
          mul_le_mul_of_nonneg_left hg hξ0.le
      _ = 1 := mul_inv_cancel₀ hξ0.ne'
      _ ≤ _ := le_max_left _ _
  · have hUξ : ‖U ξ‖ ≤ CU := hCU ξ (by simpa using hξ)
    have hAξ : ‖ξ‖ * ‖scaleInvariantDatum A ξ‖ ≤ M := by
      rw [scaleInvariantDatum, norm_smul, norm_inv, norm_norm, ← mul_assoc]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mul_inv_le_one (a := ‖ξ‖))).trans (hM ξ)
    calc ‖ξ‖ * ‖U ξ - scaleInvariantDatum A ξ‖
        ≤ ‖ξ‖ * (‖U ξ‖ + ‖scaleInvariantDatum A ξ‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ = ‖ξ‖ * ‖U ξ‖ + ‖ξ‖ * ‖scaleInvariantDatum A ξ‖ := mul_add _ _ _
      _ ≤ max r 0 * CU + M :=
          add_le_add (mul_le_mul hξ hUξ (norm_nonneg _) (le_max_right r 0)) hAξ
      _ ≤ _ := le_max_right _ _

/-- **(1.7) gives the datum in `L¹_loc`** (p. 3, "The initial data, as per (1.4), translates
into the following boundary condition"). Let `Ũ` be continuous with (1.7), and let `A` be
bounded, measurable and homogeneous of degree zero. Then for every compact `K ⊂ ℝ³`

`∫_K |u(t, x) - u_in(x)| dx → 0` as `t ↓ 0`,

where `u(t, x) = t^{-1/2} Ũ(x/√t)`. The integrand tends to zero at every `x ≠ 0`, and it is
at most `C/|x|` for all `t > 0`, which is integrable on `K`. -/
theorem HasFarField.tendsto_integral_norm_sub (hA : ∀ x (c : ℝ), 0 < c → A (c • x) = A x)
    (hAm : AEStronglyMeasurable A volume) {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) (hU : Continuous U)
    (h : HasFarField U A) {K : Set (ℝ^3)} (hK : IsCompact K) :
    Tendsto (fun t ↦ ∫ x in K, ‖selfSimilarVelocity U t x - scaleInvariantDatum A x‖)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := h.exists_norm_mul_le hU hM
  have hint : Integrable (fun x : ℝ^3 ↦ C * ‖x - 0‖ ^ (-1 : ℝ)) (volume.restrict K) :=
    (memLp_one_iff_integrable.mp (memLp_norm_sub_rpow_of_isBounded (by simp) one_ne_zero
      ENNReal.one_ne_top (by simp) 0 hK.isBounded)).const_mul C
  have hne : ∀ᵐ x ∂(volume.restrict K), x ≠ (0 : ℝ^3) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ^3)))
  have hdatum : AEStronglyMeasurable (scaleInvariantDatum A) volume :=
    (measurable_norm.inv.aestronglyMeasurable (μ := volume)).smul hAm
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict K)
    (l := 𝓝[>] (0 : ℝ))
    (F := fun t x ↦ ‖selfSimilarVelocity U t x - scaleInvariantDatum A x‖)
    (f := fun _ ↦ (0 : ℝ)) (fun x ↦ C * ‖x - 0‖ ^ (-1 : ℝ)) ?_ ?_ hint ?_
  · simpa using hlim
  · refine Eventually.of_forall fun t ↦ ?_
    have hc : Continuous (selfSimilarVelocity U t) := by
      have he : selfSimilarVelocity U t = fun x ↦ (√t)⁻¹ • U ((√t)⁻¹ • x) :=
        funext (selfSimilarVelocity_apply U t)
      rw [he]
      fun_prop
    exact ((hc.aestronglyMeasurable.sub hdatum).norm).mono_measure Measure.restrict_le_self
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hne] with x hx
    have hs : 0 < (√t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsplit : selfSimilarVelocity U t x - scaleInvariantDatum A x =
        (√t)⁻¹ • (U ((√t)⁻¹ • x) - scaleInvariantDatum A ((√t)⁻¹ • x)) := by
      rw [smul_sub, ← selfSimilarVelocity_apply,
        ← selfSimilarVelocity_apply (scaleInvariantDatum A),
        selfSimilarVelocity_scaleInvariantDatum hA ht]
    have hb := hbound ((√t)⁻¹ • x)
    rw [norm_smul, Real.norm_of_nonneg hs.le] at hb
    rw [norm_norm, hsplit, norm_smul, Real.norm_of_nonneg hs.le, sub_zero, Real.rpow_neg_one,
      ← div_eq_mul_inv, le_div_iff₀ hx0]
    calc (√t)⁻¹ * ‖U ((√t)⁻¹ • x) - scaleInvariantDatum A ((√t)⁻¹ • x)‖ * ‖x‖
        = (√t)⁻¹ * ‖x‖ * ‖U ((√t)⁻¹ • x) - scaleInvariantDatum A ((√t)⁻¹ • x)‖ := by ring
      _ ≤ C := hb
  · filter_upwards [hne] with x hx
    exact tendsto_iff_norm_sub_tendsto_zero.mp (h.tendsto_selfSimilarVelocity hA hx)

/-- **The self-similar solution of a profile with the rate (1.13) takes the datum in `L¹_loc`.**
For a profile of Section 2.2 whose remainder is `O(|ξ|⁻²)`, the field `t^{-1/2} Ũ(x/√t)` tends to
`|x|⁻¹ A(x/|x|)` in `L¹` on every compact set as `t ↓ 0`. The angular datum is bounded and
measurable because it is homogeneous of degree zero and smooth away from the origin.

The rate (1.13) is a hypothesis. It is a theorem for the profile that Propositions 3 and 4
build (`farFieldRate_unstableProfileOfWeak`, `Regularity/ProfileEigenpair.lean`) and for the profile
of level 8 (`farFieldRate_levelProfile`, `Regularity/LevelProfile.lean`). -/
theorem UnstableProfile.tendsto_integral_norm_sub {E : UnstableProfile} (h : E.FarFieldRate)
    {K : Set (ℝ^3)} (hK : IsCompact K) :
    Tendsto (fun t ↦ ∫ x in K, ‖selfSimilarVelocity E.U t x - scaleInvariantDatum E.A x‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousOn E.A (Metric.sphere 0 1) := fun x hx ↦
    (E.A_contDiffAt x (by rintro rfl; simp at hx)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℝ^3) 1).exists_bound_of_continuousOn hcont
  have hM : ∀ x, ‖E.A x‖ ≤ max C ‖E.A 0‖ := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · exact le_max_right _ _
    · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hb := hC (‖x‖⁻¹ • x) (by simp [norm_smul, hx0.ne'])
      rw [E.A_homogeneous x ‖x‖⁻¹ (inv_pos.mpr hx0)] at hb
      exact hb.trans (le_max_left _ _)
  exact (HasFarField.of_farFieldRate h).tendsto_integral_norm_sub E.A_homogeneous
    (PDE.aestronglyMeasurable_of_continuousAt_of_ne (x₀ := 0)
      fun x hx ↦ (E.A_contDiffAt x hx).continuousAt) hM E.contDiff_U.continuous hK

/-- **(1.7) can hold with `A ≠ 0`.** For a constant angular datum `A = a`, the continuous field
`Ũ(ξ) = (1 + |ξ|²)^{-1/2} a` satisfies (1.7), with a remainder `O(|ξ|⁻²)`. The field does not
solve (1.6); it shows that the premises of the two convergence theorems are consistent. -/
theorem hasFarField_inv_sqrt (a : ℝ^3) :
    HasFarField (fun ξ ↦ (√(1 + ‖ξ‖ ^ 2))⁻¹ • a) (fun _ ↦ a) := by
  refine HasFarField.of_isBigO (IsBigO.of_bound ‖a‖ ?_)
  rw [← Metric.cobounded_eq_cocompact]
  refine (Filter.hasBasis_cobounded_norm (E := ℝ^3)).eventually_iff.mpr
    ⟨1, trivial, fun ξ hξ ↦ ?_⟩
  have hr : (1 : ℝ) ≤ ‖ξ‖ := hξ
  have hr0 : 0 < ‖ξ‖ := by linarith
  have hs : 0 < √(1 + ‖ξ‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrs : ‖ξ‖ ≤ √(1 + ‖ξ‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hs1 : √(1 + ‖ξ‖ ^ 2) ≤ ‖ξ‖ + 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h1 : (‖ξ‖ + 1)⁻¹ ≤ (√(1 + ‖ξ‖ ^ 2))⁻¹ := inv_anti₀ hs hs1
  have h2 : (√(1 + ‖ξ‖ ^ 2))⁻¹ ≤ ‖ξ‖⁻¹ := inv_anti₀ hr0 hrs
  have h3 : ‖ξ‖⁻¹ - (‖ξ‖ + 1)⁻¹ ≤ ‖ξ‖⁻¹ ^ 2 := by
    rw [inv_sub_inv hr0.ne' (by linarith), add_sub_cancel_left, inv_pow, one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hkey : |(√(1 + ‖ξ‖ ^ 2))⁻¹ - ‖ξ‖⁻¹| ≤ ‖ξ‖⁻¹ ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  calc ‖(√(1 + ‖ξ‖ ^ 2))⁻¹ • a - scaleInvariantDatum (fun _ ↦ a) ξ‖
      = |(√(1 + ‖ξ‖ ^ 2))⁻¹ - ‖ξ‖⁻¹| * ‖a‖ := by
        rw [scaleInvariantDatum, ← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ‖ξ‖⁻¹ ^ 2 * ‖a‖ := mul_le_mul_of_nonneg_right hkey (norm_nonneg _)
    _ = ‖a‖ * ‖‖ξ‖⁻¹ ^ 2‖ := by
        rw [Real.norm_of_nonneg (by positivity), mul_comm]

/-- **The premises of the convergence in `L¹_loc` can hold with `A ≠ 0`**: the field of
`hasFarField_inv_sqrt` is an instance, for every vector `a` and every compact set. -/
theorem tendsto_integral_norm_sub_inv_sqrt (a : ℝ^3) {K : Set (ℝ^3)} (hK : IsCompact K) :
    Tendsto (fun t ↦ ∫ x in K, ‖selfSimilarVelocity (fun ξ ↦ (√(1 + ‖ξ‖ ^ 2))⁻¹ • a) t x -
      scaleInvariantDatum (fun _ ↦ a) x‖) (𝓝[>] 0) (𝓝 0) :=
  (hasFarField_inv_sqrt a).tendsto_integral_norm_sub (fun _ _ _ ↦ rfl) aestronglyMeasurable_const
    (M := ‖a‖) (fun _ ↦ le_rfl)
    (((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
      fun ξ ↦ (Real.sqrt_pos.mpr (show (0 : ℝ) < 1 + ‖ξ‖ ^ 2 by positivity)).ne').smul
        continuous_const) hK

/-! ### (1.10): the equation of a perturbation of the profile -/

/-- **The time derivative of a self-similar field with a profile that depends on `τ = log t`**:
`∂ₜ (a W(log t)(a x)) = a³ (∂_τ W - ½ (W + ξ·∇W))(log t, a x)` with `a = t^{-1/2}`. The
profile is differentiable in `(τ, ξ)` at the point. -/
theorem hasDerivAt_selfSimilarVelocity_log {W : ℝ → ℝ^3 → ℝ^3} {t : ℝ} (ht : 0 < t) (x : ℝ^3)
    (hW : DifferentiableAt ℝ (Function.uncurry W) (Real.log t, (√t)⁻¹ • x)) :
    HasDerivAt (fun s ↦ selfSimilarVelocity (W (Real.log s)) s x)
      ((√t)⁻¹ ^ 3 • (deriv (fun σ ↦ W σ ((√t)⁻¹ • x)) (Real.log t) -
        (1 / 2 : ℝ) • SpectralProfile.velocityDrift (W (Real.log t)) ((√t)⁻¹ • x))) t := by
  have hat : t⁻¹ = (√t)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt ht.le]
  have ha : HasDerivAt (fun s : ℝ ↦ (√s)⁻¹) (-(1 / 2) * (√t)⁻¹ ^ 3) t := hasDerivAt_inv_sqrt ht
  have hG : HasFDerivAt (Function.uncurry W)
      (fderiv ℝ (Function.uncurry W) (Real.log t, (√t)⁻¹ • x)) (Real.log t, (√t)⁻¹ • x) :=
    hW.hasFDerivAt
  -- the curve `s ↦ (log s, x/√s)` in the variables of the profile
  have hγ : HasDerivAt (fun s : ℝ ↦ (Real.log s, (√s)⁻¹ • x))
      (t⁻¹, (-(1 / 2) * (√t)⁻¹ ^ 3) • x) t :=
    HasDerivAt.prodMk (Real.hasDerivAt_log ht.ne') (ha.smul_const x)
  have hcomp : HasDerivAt (Function.uncurry W ∘ fun s : ℝ ↦ (Real.log s, (√s)⁻¹ • x))
      (fderiv ℝ (Function.uncurry W) (Real.log t, (√t)⁻¹ • x)
        (t⁻¹, (-(1 / 2) * (√t)⁻¹ ^ 3) • x)) t :=
    hG.comp_hasDerivAt t hγ
  -- the two partial derivatives of the profile
  have hτ : HasDerivAt (Function.uncurry W ∘ fun σ : ℝ ↦ (σ, (√t)⁻¹ • x))
      (fderiv ℝ (Function.uncurry W) (Real.log t, (√t)⁻¹ • x) (1, 0)) (Real.log t) :=
    hG.comp_hasDerivAt (Real.log t)
      (HasDerivAt.prodMk (hasDerivAt_id (Real.log t)) (hasDerivAt_const (Real.log t) _))
  have hτ' : deriv (fun σ ↦ W σ ((√t)⁻¹ • x)) (Real.log t) =
      fderiv ℝ (Function.uncurry W) (Real.log t, (√t)⁻¹ • x) (1, 0) := hτ.deriv
  have hy : HasFDerivAt (Function.uncurry W ∘ fun y : ℝ^3 ↦ (Real.log t, y))
      ((fderiv ℝ (Function.uncurry W) (Real.log t, (√t)⁻¹ • x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ^3))) ((√t)⁻¹ • x) :=
    hG.comp ((√t)⁻¹ • x) (hasFDerivAt_prodMk_right (Real.log t) ((√t)⁻¹ • x))
  have hy' : fderiv ℝ (W (Real.log t)) ((√t)⁻¹ • x) =
      (fderiv ℝ (Function.uncurry W) (Real.log t, (√t)⁻¹ • x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ^3)) := hy.fderiv
  have hsplit : fderiv ℝ (Function.uncurry W) (Real.log t, (√t)⁻¹ • x)
        (t⁻¹, (-(1 / 2) * (√t)⁻¹ ^ 3) • x) =
      (√t)⁻¹ ^ 2 • deriv (fun σ ↦ W σ ((√t)⁻¹ • x)) (Real.log t) +
        (-(1 / 2) * (√t)⁻¹ ^ 2) • fderiv ℝ (W (Real.log t)) ((√t)⁻¹ • x) ((√t)⁻¹ • x) := by
    have hpair : ((t⁻¹, (-(1 / 2) * (√t)⁻¹ ^ 3) • x) : ℝ × ℝ^3) =
        (√t)⁻¹ ^ 2 • ((1 : ℝ), (0 : ℝ^3)) +
          (-(1 / 2) * (√t)⁻¹ ^ 2) • ((0 : ℝ), (√t)⁻¹ • x) := by
      refine Prod.ext (by simp [hat]) ?_
      simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, smul_smul]
      congr 1
      ring
    rw [hpair, map_add, map_smul, map_smul, hτ', hy']
    rfl
  have hprod := ha.smul hcomp
  rw [hsplit] at hprod
  convert hprod using 1
  · rfl
  · simp only [SpectralProfile.velocityDrift, Function.comp_apply, Function.uncurry_apply_pair]
    module

/-- **The momentum residual of a self-similar pair whose profile depends on `τ = log t`.** At
every `t > 0` and `x`, the residual `∂ₜu + (u·∇)u - Δu + ∇p` for
`u = t^{-1/2} W(log t)(x/√t)`, `p = t⁻¹ Q(log t)(x/√t)` is `t^{-3/2}` times
`∂_τ W + (-½ W - ½ ξ·∇W + (W·∇)W - ΔW) + ∇Q` at `(log t, x/√t)`. -/
theorem selfSimilar_momentum_log {W : ℝ → ℝ^3 → ℝ^3} {Q : ℝ → ℝ^3 → ℝ}
    (hW : Differentiable ℝ (Function.uncurry W)) (hWτ : ∀ τ, ContDiff ℝ (⊤ : ℕ∞) (W τ))
    (hQ : ∀ τ, Differentiable ℝ (Q τ)) {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    deriv (fun s ↦ selfSimilarVelocity (W (Real.log s)) s x) t +
        nonlinearField (selfSimilarVelocity (W (Real.log t)) t) x +
        gradient (selfSimilarPressure (Q (Real.log t)) t) x =
      (√t)⁻¹ ^ 3 • (deriv (fun σ ↦ W σ ((√t)⁻¹ • x)) (Real.log t) +
        stationaryVelocityOperator (W (Real.log t)) ((√t)⁻¹ • x) +
        gradient (Q (Real.log t)) ((√t)⁻¹ • x)) := by
  rw [(hasDerivAt_selfSimilarVelocity_log ht x (hW _)).deriv, selfSimilarVelocity,
    nonlinearField_dilateField (hWτ _), (hasGradientAt_selfSimilarPressure (hQ _) ht x).gradient]
  unfold stationaryVelocityOperator PDE.advectiveDerivative SpectralProfile.velocityDrift
    nonlinearField
  module

/-- **The residual of (1.10)** in pressure form:
`∂_τ φ - L_Ũ φ + (φ·∇)φ + ∇q` at `(τ, ξ)`. -/
def perturbationResidual (U : ℝ^3 → ℝ^3) (φ : ℝ → ℝ^3 → ℝ^3) (q : ℝ → ℝ^3 → ℝ) (τ : ℝ)
    (ξ : ℝ^3) : ℝ^3 :=
  deriv (fun σ ↦ φ σ ξ) τ - linearizedOperator U (φ τ) ξ +
    PDE.advectiveDerivative (φ τ) (φ τ) ξ + gradient (q τ) ξ

variable {φ : ℝ → ℝ^3 → ℝ^3} {q : ℝ → ℝ^3 → ℝ}

/-- **"A second solution is sought in the form `ũ = t^{-1/2} Ũ(x/√t) + t^{-1/2} φ(t, x/√t)`"**
(p. 3), as an identity. For the ansatz with the pressure `t⁻¹ (P̃ + q(log t))(x/√t)`, the
residual of the momentum equation of (1.1) at `(t, x)` is `t^{-3/2}` times the residual of
(1.6) for `(Ũ, P̃)` plus the residual of (1.10) for `(φ, q)`, at `(log t, x/√t)`. -/
theorem perturbed_momentum (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hP : Differentiable ℝ P)
    (hφ : Differentiable ℝ (Function.uncurry φ)) (hφτ : ∀ τ, ContDiff ℝ (⊤ : ℕ∞) (φ τ))
    (hq : ∀ τ, Differentiable ℝ (q τ)) {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    deriv (fun s ↦ selfSimilarVelocity (U + φ (Real.log s)) s x) t +
        nonlinearField (selfSimilarVelocity (U + φ (Real.log t)) t) x +
        gradient (selfSimilarPressure (P + q (Real.log t)) t) x =
      (√t)⁻¹ ^ 3 • (stationaryVelocityOperator U ((√t)⁻¹ • x) + gradient P ((√t)⁻¹ • x) +
        perturbationResidual U φ q (Real.log t) ((√t)⁻¹ • x)) := by
  have hW : Differentiable ℝ (Function.uncurry fun τ ↦ U + φ τ) :=
    ((hU.differentiable (by simp)).comp differentiable_snd).add hφ
  rw [selfSimilar_momentum_log (W := fun τ ↦ U + φ τ) (Q := fun τ ↦ P + q τ) hW
    (fun τ ↦ hU.add (hφτ τ)) (fun τ ↦ hP.add (hq τ)) ht x]
  have hexp := stationaryVelocityOperator_add_smul (U := U) (v := φ (Real.log t))
    (x := (√t)⁻¹ • x) (hU.contDiffAt.of_le (by simp)) ((hφτ _).contDiffAt.of_le (by simp)) 1
  simp only [one_smul, one_pow] at hexp
  have hderiv : deriv (fun σ ↦ (U + φ σ) ((√t)⁻¹ • x)) (Real.log t) =
      deriv (fun σ ↦ φ σ ((√t)⁻¹ • x)) (Real.log t) :=
    deriv_const_add (U ((√t)⁻¹ • x))
  rw [hderiv, show (U + φ (Real.log t)) = fun y ↦ U y + φ (Real.log t) y from rfl, hexp,
    show (P + q (Real.log t)) = P + q (Real.log t) from rfl,
    PDE.gradient_add_of_differentiableAt P (q (Real.log t)) _ (hP _) (hq _ _),
    perturbationResidual, linearizedOperator_eq_neg]
  module

/-- **(1.10).** Let `(Ũ, P̃)` solve (1.6) in pressure form. The ansatz
`ũ = t^{-1/2} (Ũ + φ(log t))(x/√t)` with the pressure `t⁻¹ (P̃ + q(log t))(x/√t)` satisfies the
momentum equation of (1.1) at every point of `(0, ∞) × ℝ³` if and only if
`∂_τ φ - L_Ũ φ + (φ·∇)φ + ∇q = 0` at every `(τ, ξ)`. -/
theorem navierStokes_perturbed_iff (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hP : Differentiable ℝ P)
    (hprofile : ∀ ξ, stationaryVelocityOperator U ξ + gradient P ξ = 0)
    (hφ : Differentiable ℝ (Function.uncurry φ)) (hφτ : ∀ τ, ContDiff ℝ (⊤ : ℕ∞) (φ τ))
    (hq : ∀ τ, Differentiable ℝ (q τ)) :
    (∀ t, 0 < t → ∀ x, deriv (fun s ↦ selfSimilarVelocity (U + φ (Real.log s)) s x) t +
        nonlinearField (selfSimilarVelocity (U + φ (Real.log t)) t) x +
        gradient (selfSimilarPressure (P + q (Real.log t)) t) x = 0) ↔
      ∀ τ ξ, perturbationResidual U φ q τ ξ = 0 := by
  refine ⟨fun h τ ξ ↦ ?_, fun h t ht x ↦ ?_⟩
  · have hs : √(Real.exp τ) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos τ)).ne'
    have h1 := h (Real.exp τ) (Real.exp_pos τ) (√(Real.exp τ) • ξ)
    rw [perturbed_momentum hU hP hφ hφτ hq (Real.exp_pos τ), hprofile, zero_add, Real.log_exp,
      inv_smul_smul₀ hs] at h1
    exact (smul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 (inv_ne_zero hs))
  · rw [perturbed_momentum hU hP hφ hφτ hq ht, hprofile, zero_add, h, smul_zero]

/-! ### (1.11): the linearized equation -/

/-- `L_Ũ` is linear in its argument: `L_Ũ (c v) = c L_Ũ v` at a point where `v` is
differentiable. -/
theorem linearizedOperator_const_smul (U : ℝ^3 → ℝ^3) {v : ℝ^3 → ℝ^3} (c : ℝ) {ξ : ℝ^3}
    (hv : ContDiffAt ℝ 2 v ξ) :
    linearizedOperator U (fun η ↦ c • v η) ξ = c • linearizedOperator U v ξ := by
  have hvd : DifferentiableAt ℝ v ξ := hv.differentiableAt (by norm_num)
  have hD : fderiv ℝ (fun η ↦ c • v η) ξ = c • fderiv ℝ v ξ := (hvd.hasFDerivAt.const_smul c).fderiv
  have hΔ : PDE.laplacian (fun η ↦ c • v η) ξ = c • PDE.laplacian v ξ := by
    rw [(hv.const_smul c).coordinate_laplacian_eq_laplacian, hv.coordinate_laplacian_eq_laplacian]
    simpa only [Pi.smul_def] using InnerProductSpace.laplacian_smul c hv
  unfold linearizedOperator PDE.advectiveDerivative
  rw [hΔ, hD]
  simp only [smul_apply, map_smul]
  module

/-- **(1.11).** If `L_Ũ v = a v`, then `Ũ_lin(τ) = e^{aτ} v` solves the linearized equation
`∂_τ Ũ_lin = L_Ũ Ũ_lin`, and it decays like `e^{aτ}` as `τ → -∞` when `a > 0`. Here `L_Ũ` is
`linearizedOperator`, the operator of (1.9) without the Leray projection, so the hypothesis is
an eigenfunction equation with no pressure gradient. -/
theorem deriv_exp_smul_eq_linearizedOperator {v : ℝ^3 → ℝ^3} {a : ℝ} (hv : ContDiff ℝ 2 v)
    (h : ∀ ξ, linearizedOperator U v ξ = a • v ξ) (τ : ℝ) (ξ : ℝ^3) :
    deriv (fun σ ↦ Real.exp (a * σ) • v ξ) τ =
      linearizedOperator U (fun η ↦ Real.exp (a * τ) • v η) ξ := by
  have hd : HasDerivAt (fun σ : ℝ ↦ Real.exp (a * σ) • v ξ)
      ((Real.exp (a * τ) * (a * 1)) • v ξ) τ :=
    ((Real.hasDerivAt_exp _).comp τ ((hasDerivAt_id τ).const_mul a)).smul_const _
  rw [hd.deriv, linearizedOperator_const_smul U _ hv.contDiffAt, h, smul_smul, mul_one]

/-! ### Remark 2 -/

/-- **Remark 2, the datum**: "due to the slow decay of `u_in = O(1/|x|)`" the scale-invariant
datum is not square integrable, unless it vanishes almost everywhere. -/
theorem not_memLp_scaleInvariantDatum (hA : ∀ x (c : ℝ), 0 < c → A (c • x) = A x)
    (hne : ¬scaleInvariantDatum A =ᵐ[volume] 0) : ¬MemLp (scaleInvariantDatum A) 2 volume := by
  intro h
  have hhom : ∀ x (c : ℝ), 0 < c →
      scaleInvariantDatum A (c • x) = c⁻¹ ^ 1 • scaleInvariantDatum A x := fun x c hc ↦ by
    rw [pow_one]
    exact scaleInvariantDatum_smul hA x hc
  rcases eLpNorm_eq_zero_or_top_of_homogeneous h.aestronglyMeasurable hhom (p := 2)
    (by norm_num) with h0 | htop
  · exact hne ((eLpNorm_eq_zero_iff two_ne_zero).mp h0)
  · exact h.eLpNorm_ne_top htop

/-- **Remark 2, the solution**: `‖t^{-1/2} Ũ(·/√t)‖₂ = t^{1/4} ‖Ũ‖₂`. So the energy of a
self-similar field is infinite, or it grows with `t`; in neither case does the field satisfy
the energy inequality of a Leray–Hopf solution, unless `Ũ = 0`. -/
theorem eLpNorm_selfSimilarVelocity (hU : AEStronglyMeasurable U volume) {t : ℝ} (ht : 0 < t) :
    eLpNorm (selfSimilarVelocity U t) 2 volume =
      ENNReal.ofReal (t ^ (1 / 4 : ℝ)) * eLpNorm U 2 volume := by
  have hs : 0 < √t := Real.sqrt_pos.mpr ht
  have h := eLpNorm_inv_pow_smul_comp_inv_smul hU hs 1 2
  rw [pow_one] at h
  have he : (√t) ^ (((3 : ℕ) : ℝ) / (2 : ℝ≥0∞).toReal - ((1 : ℕ) : ℝ)) = t ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    norm_num
  rw [he] at h
  exact h

end NavierStokes.Nonuniqueness.Exact
