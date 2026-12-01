/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.FixedPointAllModes
public import NavierStokes.Nonuniqueness.Exact.Leray.ProdiSerrin
public import NavierStokes.Nonuniqueness.Exact.Leray.Solution
public import Upstream.PDEAtlas.Analysis.Evolution.Semigroup.Duhamel.AncientWeightedDecay

/-!
# Theorem 1 along the route of the paper: the fixed points of all unstable modes

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, pp. 16-20:

> As in [32], via the Bogovskii operator, one can construct a decomposition of the initial
> condition `u_in = u_loc + w` […]. Each fixed point solves (2.27), and varying `U_j⁰` yields
> infinitely many distinct solutions, distinguished by their projections at `τ = 0`, i.e.,
> `t = 1`. […] Thus, we obtain infinitely many distinct suitable Leray–Hopf solutions with the
> same initial data `u_loc`.

## Motivation

`Exact.Leray.FixedPointAllModes` has the fixed point of the map `T` of (2.30) for every small datum
in the sum of all unstable subspaces `X_j` and for every decomposition `u_in = u_loc + w` with the
printed properties, the one with a Bogovskii operator included. Is Theorem 1 true for the datum
`u_loc` of the paper and the solutions of these fixed points?

## The idea

A fixed point `u = b_x + G(f + L u - B(u, u))` of any dichotomy, with the paths of `L_far` and
`F` of any localization, is a correction in the sense of PDEAtlas's staged chain
(`isCorrection_of_fixedPoint`): its decoded path `U_cor` is continuous and bounded, it is
divergence free because both kernels of the dichotomy carry the Leray projection, and it solves
(2.27) in free forward mild form because the evolution continues the stable kernel, the
unstable kernel and the free path of the datum. A localization at a radius `R > 0` is a
localization in the sense of that chain (`IsLocalization.toLocalization`). So
`Exact.lerayHopfFamily_of_isCorrection` applies. Two data in the unstable subspace give corrections
with different values at `τ = 0`, since the projection of the dichotomy returns the datum
there.

## Main results

All for **all** unstable profiles `D` of PDEAtlas and **all** localizations `h` of the far field
`u_in(x) = ‖x‖⁻¹ A(x)` of `D`.

* `IsLocalization.toLocalization` (all `R > 0`): the localization at the radius `R`. For the
  explicit decomposition of PDEAtlas it is `UnstableProfile.explicitLocalization`
  (`IsLocalization.toLocalization_explicit`).
* `IsLocalization.isCorrection_of_fixedPoint` (**all** dichotomies, all `R ≥ 1`, all data, all
  fixed points): "Each fixed point solves (2.27)", with the other properties of a correction.
* `IsLocalization.exists_correctionLift_of_fixedPoint` (**all** dichotomies, all `R ≥ 1`, all
  data, all fixed points, all orders `m ≥ 2`): the bootstrap of p. 20, a continuous path in
  vector `Hᵐ⁺¹` on `τ ≤ 0`.
* `IsLocalization.fixedPoint`, `correction`, `velocity` (definitions): the fixed point of a
  datum, its decoded path `U_cor`, and the velocity `u = ũ + u_cut + u_cor`.
* `IsLocalization.projection_correction_zero` (**family**: all dichotomies, all large `R`, all
  small data in the unstable subspace): "`U_j⁰ = P_j U(·, 0)`".
* `IsLocalization.lerayHopfFamily_velocity` (**family**: all dichotomies, all large `R`, all
  injective sequences of small data in the unstable subspace): level 8's `LerayHopfFamily` for the
  datum `u_loc` at the radius `R` and the velocities of the fixed points.
* `IsLocalization.not_isProdiSerrin_velocity` (**family**: all dichotomies, all `R ≥ 1`, all
  data, all `T > 0`; the field is a solution for large `R` and small data): the velocity of a
  datum does not satisfy the condition (1.3) of Prodi and Serrin.
* `IsLocalization.exists_lerayHopfFamily_of_field` (**family**: all large `R`, all injective
  sequences of small real fields of `⊕_j X_j`): the same for the dichotomy of all unstable modes
  with the weight `δ` of the paper.
* `exists_lerayHopfFamily_of_field_bogovskii` (**family**: all Bogovskii operators `B` of the
  shells, all `R ≥ R₀`, all injective sequences of small real fields of `⊕_j X_j`): Theorem 1 for
  the datum `u_loc = χ u_in - B(∇χ·u_in)` of the paper and the fixed points of all unstable modes.
* `exists_injective_unstableSum_eq` (**all** `ε > 0`): an injective sequence of real fields of
  `⊕_j X_j` with norms at most `ε` exists, so the family of
  `exists_lerayHopfFamily_of_field_bogovskii` is infinite.
* `exists_lerayHopfFamily_bogovskii` (**construction**, for all unstable profiles): a Bogovskii
  operator, a radius and a sequence of solutions with `LerayHopfFamily` and without (1.3) exist. The
  premises of `exists_lerayHopfFamily_of_field_bogovskii` hold together.

## Readings

* "Infinitely many" is a sequence indexed by `ℕ`, as in level 8's `LerayHopfFamily`. The theorem
  holds for every injective sequence of admissible data.
* The data are the real fields `y` of `⊕_j X_j`, with `U_j⁰ = P_{λ_j} y`, as in
  `Exact.Leray.FixedPointAllModes`. Their smallness is `‖y‖_{L²} ≤ ε`, with `ε` depending on `R`.
* The fixed point of a datum is the one in the unit ball of `X`, which is unique for large `R`
  and small data. Outside this range `IsLocalization.fixedPoint` is a chosen fixed point in the
  unit ball when there is one, and zero otherwise. `IsLocalization.lerayHopfFamily_velocity` and
  `projection_correction_zero` are stated inside the range. `not_isProdiSerrin_velocity` and
  `correction_zero` hold for every datum.

## Relations

Uses `Exact.lerayHopfFamily_of_isCorrection`, the staged
`ProfileDichotomy.forwardFreeMild_of_fixedPoint` and
`UnstableProfile.Localization.correctionForcing_sub_transport`,
`leraySobolev_ancientLift_of_datum`, `terminal_fixedPoint_of_datum`,
`IsLocalization.existsUnique_fixedPoint_of_datum`, `IsLocalization.exists_radius`,
`exists_pos_forall_field_small`, `IsBogovskiiShell.isLocalization`, `rieszDichotomy` and
`unstableLift`. The cutoff objects of a localization in `Exact.Localization.CutoffEstimate` are
those of `IsLocalization.toLocalization`, by `rfl` (`cutoffCoefficient_toLocalization`,
`cutoffForcing_toLocalization`). The existing route (`Exact.Leray.ExistingRoute`) is a case of
`Exact.lerayHopfFamily_of_isCorrection`, not of `IsLocalization.lerayHopfFamily_velocity`. Its
localization is the one of the explicit decomposition (`IsLocalization.toLocalization_explicit`, by
`rfl`). For the explicit localization, PDEAtlas's chosen dichotomy and a datum on its eigenvector,
the fixed point in the unit ball is `ancientCorrection D R s` when `R` is large and the amplitude is
small (`eq_ancientCorrection`, `xNorm_ancientCorrection_le`, with `coefficientPath_explicit`,
`forcingPath_explicit` and `unstablePath_smul_eigenvector`). That `IsLocalization.velocity` is
then `physicalVelocity D R s` is not stated.

## What stays open

The half "they miss (1.3)" of the last sentence of Theorem 1 is proved here by a lower bound of
the mixed norms, for every member of the family and every `T > 0`. The uniqueness theorem of
Prodi and Serrin, which the paper cites for it, is not used here. It is
`Exact.prodiSerrinUniqueness` (`Exact/Uniqueness/ProdiSerrin.lean`), and with it the same holds
on `[0, 1)` for every sequence with `LerayHopfFamily`
(`Exact.not_isProdiSerrin_of_lerayHopfFamily`), so for the sequences of
`exists_lerayHopfFamily_of_field_bogovskii`. The constants `R₀` and `ε` are
not computed. The clause of `LerayHopfFamily` on the mixed norms has real exponents; the end points
`q = ∞` and `s = ∞` hold for these solutions by the staged
`UnstableProfile.Localization.eLpNorm_eLpNorm_velocitySlice_lt_top` and are not part of the
statements here. That the velocity of this file for PDEAtlas's dichotomy and explicit cutoff is
`physicalVelocity D R s` is not stated.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function SobolevSpace SobolevSpace.GraphSpace HeatEquation.WholeSpace
open PDE.Analysis.Evolution PDE.Analysis.Complexification PDE.Common
open NavierStokes.SobolevConvection NavierStokes.Selfsimilar
open scoped Sobolev BoundedContinuousFunction ENNReal

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable {D : Nonuniqueness.UnstableProfile}

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

namespace IsLocalization

variable {uloc w : ℝ → ℝ^3 → ℝ^3} (h : IsLocalization (fun x ↦ ‖x‖⁻¹ • D.A x) uloc w)

/-- **A localization at one radius**: the decomposition `u_in = u_loc + w` at the radius
`R > 0`, as a localization of the far field in the sense of PDEAtlas's staged chain. -/
def toLocalization {R : ℝ} (hR : 0 < R) : D.Localization where
  datum := uloc R
  remainder := w R
  add_eq := h.add_eq R hR
  hasCompactSupport_datum := h.hasCompactSupport R hR
  divergenceFree_datum := h.divergenceFree R hR
  contDiff_remainder := h.contDiff R hR

/-- The coefficient `L_far` of a localization (`Exact.Localization.CutoffEstimate`, with `p = 4`)
is the one of the staged chain. -/
theorem cutoffCoefficient_toLocalization {R : ℝ} (hR : 0 < R) (k : ℕ) (τ : ℝ) :
    (h.toLocalization hR).cutoffCoefficient k τ =
      h.cutoffCoefficient (p := 4) (by norm_num) (by simp) hR k τ :=
  rfl

/-- The forcing `F` of a localization (`Exact.Localization.CutoffEstimate`, with `p = 4`) is the
one of the staged chain. -/
theorem cutoffForcing_toLocalization {R : ℝ} (hR : 0 < R) (k : ℕ) (τ : ℝ) :
    (h.toLocalization hR).cutoffForcing k τ =
      h.cutoffForcing D (p := 4) (by norm_num) le_rfl hR k τ :=
  rfl

/-- The localization at a radius `R > 0` of the explicit decomposition of PDEAtlas
(`isLocalization_explicit`) is `UnstableProfile.explicitLocalization`, by definition. So the
staged chain at this localization is the chain of the existing route. -/
theorem toLocalization_explicit {R : ℝ} (hR : 0 < R) :
    (isLocalization_explicit (fun x _ hc ↦ D.farField_smul x hc)
      (fun _ hx ↦ D.contDiffAt_farField hx) D.datum_divergenceFree).toLocalization hR =
        D.explicitLocalization R hR :=
  rfl

variable (d : D.Dichotomy)

/-- The path of `L_far` in the weight of `X`, decoded: `L_far(σ)` for `σ ≤ 0`. -/
theorem ancientLift_coefficientPath {R : ℝ} (hR : 0 < R) {σ : ℝ} (hσ : σ ≤ 0) :
    ancientLift d.η (h.coefficientPath d hR) σ = (h.toLocalization hR).cutoffCoefficient 2 σ :=
  ancientLift_ofAncientBound _ _ _ _ hσ

/-- The path of `F` in the weight of `X`, decoded: `F(σ)` for `σ ≤ 0`. -/
theorem ancientLift_forcingPath {R : ℝ} (hR : 1 ≤ R) {σ : ℝ} (hσ : σ ≤ 0) :
    ancientLift (2 * d.η) (h.forcingPath d hR) σ =
      (h.toLocalization (zero_lt_one.trans_le hR)).cutoffForcing 2 σ :=
  ancientLift_ofAncientBound _ _ _ _ hσ

/-- **The decoded forcing of the fixed-point equation**: at a time `σ ≤ 0` it is
`F(σ) + L_far(σ) U(σ) - (U(σ)·∇)U(σ)` along the decoded path `U`, the right side of (2.27)
before the Leray projection and without the linearization at the profile. -/
theorem ancientLift_fullPathForcing {R : ℝ} (hR : 1 ≤ R) (u : Iic (0 : ℝ) →ᵇ VectorH 3 3)
    {σ : ℝ} (hσ : σ ≤ 0) :
    ancientLift (2 * d.η) (fullPathForcing (h.coefficientPath d (zero_lt_one.trans_le hR))
        (-convection) (h.forcingPath d hR) u) σ =
      (h.toLocalization (zero_lt_one.trans_le hR)).correctionForcing (ancientLift d.η u) σ := by
  rw [PDE.Analysis.Evolution.ancientLift_fullPathForcing, h.ancientLift_forcingPath d hR hσ,
    h.ancientLift_coefficientPath d _ hσ, UnstableProfile.Localization.correctionForcing,
    neg_apply, neg_apply, sub_eq_add_neg]

/-- **"Each fixed point solves (2.27)"** (p. 19), with the other properties of a correction, for
every dichotomy `d`, every localization at a radius `R ≥ 1` and every datum `x`. The decoded
path `U_cor` of a fixed point `u = b_x + G(f + L u - B(u, u))` is a correction of the localized
problem: it is continuous and bounded, it is divergence free, and for `σ ≤ τ ≤ 0`

`U_cor(τ) = S₀(τ - σ) U_cor(σ) + ∫_σ^τ Π S₀(τ - r) g(r) dr`,
`g = F + L_far U_cor - (U_cor·∇)U_cor - B U_cor`,

the Duhamel form of (2.27) with the free evolution `S₀`, started at any time `σ`. So the
bootstrap and the conclusion of the proof of Theorem 1 apply to it. -/
theorem isCorrection_of_fixedPoint {R : ℝ} (hR : 1 ≤ R) {x : VectorH 3 3}
    {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath d x + d.green (fullPathForcing
      (h.coefficientPath d (zero_lt_one.trans_le hR)) (-convection) (h.forcingPath d hR) u)) :
    (h.toLocalization (zero_lt_one.trans_le hR)).IsCorrection (ancientLift d.η u) where
  continuous := (ancientLift d.η u).continuous
  eq_forward σ τ hστ hτ := by
    -- the free forward mild form of a fixed point of any dichotomy
    have hfree := d.forwardFreeMild_of_fixedPoint hu
      (h := fun t ↦ d.Ku (-t) (vectorLower 3 2 x))
      (fun _ ht ↦ ancientLift_unstablePath (d := d) x ht)
      (fun t s ↦ (d.semigroup_Ku t (-s) _).trans
        (congrArg (fun r ↦ d.Ku r (vectorLower 3 2 x)) (by ring))) hστ hτ
    refine hfree.trans (congrArg₂ (· + ·) rfl (intervalIntegral.integral_congr fun r hr ↦ ?_))
    rw [uIcc_of_le hστ] at hr
    -- the integrand is the cutoff forcing plus the operator frozen at the path
    beta_reduce
    rw [h.ancientLift_fullPathForcing d hR u (hr.2.trans hτ)]
    exact congrArg _ ((h.toLocalization (zero_lt_one.trans_le hR)).correctionForcing_sub_transport
      (by norm_num) _ r)
  leraySobolev_eq τ hτ := leraySobolev_ancientLift_of_datum hu hτ
  bounded := ⟨‖u‖, fun τ hτ ↦ (norm_ancientLift_le _ _ τ).trans
    (mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos d.η_pos.le hτ)))⟩

/-- **"The smoothing estimates and (2.30) bootstrap the correction to all spatial Sobolev orders
on each positive-time interval"** (p. 20), for every fixed point: every dichotomy `d`, every
localization at a radius `R ≥ 1` and every datum `x`. For every order `m ≥ 2` the decoded path
`U_cor` of a fixed point is the lowering of a continuous path `W` in vector `Hᵐ⁺¹` on `τ ≤ 0`
that solves the forward mild equation there. The similarity times `τ ≤ 0` are the physical
times `0 < t ≤ 1`, and the forward equation starts at any `σ ≤ 0`: no weighted bound from `-∞`
is used. -/
theorem exists_correctionLift_of_fixedPoint {R : ℝ} (hR : 1 ≤ R) {x : VectorH 3 3}
    {u : Iic (0 : ℝ) →ᵇ VectorH 3 3}
    (hu : u = unstablePath d x + d.green (fullPathForcing
      (h.coefficientPath d (zero_lt_one.trans_le hR)) (-convection) (h.forcingPath d hR) u))
    (m : ℕ) (hm : (3 : ℝ) < 2 * m) :
    ∃ W : ℝ → VectorH 3 (m + 1),
      (h.toLocalization (zero_lt_one.trans_le hR)).IsCorrectionLift (ancientLift d.η u) m hm W :=
  UnstableProfile.Localization.exists_correctionLift (h.isCorrection_of_fixedPoint d hR hu) m hm

/-- **The fixed point of `T` of a datum** `x`, for a dichotomy `d` and the localization at a
radius `R ≥ 1`: the solution of `u = b_x + G(f + L u - B(u, u))` in the unit ball of `X` when
there is one, and zero otherwise. For large `R` and small `x` there is exactly one
(`IsLocalization.existsUnique_fixedPoint_of_datum`). -/
def fixedPoint {R : ℝ} (hR : 1 ≤ R) (x : VectorH 3 3) : Iic (0 : ℝ) →ᵇ VectorH 3 3 := by
  classical
  exact if hex : ∃ u : Iic (0 : ℝ) →ᵇ VectorH 3 3, Contraction.xNorm (cutoffWeight R) u ≤ 1 ∧
      u = unstablePath d x + d.green (fullPathForcing
        (h.coefficientPath d (zero_lt_one.trans_le hR)) (-convection) (h.forcingPath d hR) u)
    then hex.choose else 0

/-- For large `R` and a small datum the chosen fixed point lies in the unit ball of `X` and
solves the fixed-point equation. -/
theorem fixedPoint_spec {R : ℝ} (hR : 1 ≤ R)
    (hRlarge : d.greenConstant * h.coefficientBound D * (cutoffWeight R)⁻¹ ≤ 1 / 6)
    {x : VectorH 3 3} (hsmall : cutoffWeight R * (d.Mu * ‖vectorLower 3 2 x‖) ≤ 1 / 4) :
    Contraction.xNorm (cutoffWeight R) (h.fixedPoint d hR x) ≤ 1 ∧
      h.fixedPoint d hR x = unstablePath d x + d.green (fullPathForcing
        (h.coefficientPath d (zero_lt_one.trans_le hR)) (-convection) (h.forcingPath d hR)
        (h.fixedPoint d hR x)) := by
  have hex := (h.existsUnique_fixedPoint_of_datum d hR hRlarge hsmall).exists
  have hfp : h.fixedPoint d hR x = hex.choose := by
    unfold fixedPoint
    exact dite_eq_left hex
  rw [hfp]
  exact hex.choose_spec

/-- **The correction `U_cor` of a datum**: the decoded path of its fixed point. -/
def correction {R : ℝ} (hR : 1 ≤ R) (x : VectorH 3 3) : ℝ → VectorH 3 3 :=
  ancientLift d.η (h.fixedPoint d hR x)

/-- **The velocity `u = ũ + u_cut + u_cor` of a datum** (p. 16), in the variables `(t, x)` as a
point of `ℝ⁴`: `t^{-1/2} (Ũ + U_cut + U_cor)(log t, x/√t)` for `t > 0` and `u_loc(x)` for
`t ≤ 0`, with the cutoff of the localization at the radius `R` and the correction of the
datum. -/
def velocity {R : ℝ} (hR : 1 ≤ R) (x : VectorH 3 3) : ℝ^(3 + 1) → ℝ^3 :=
  (h.toLocalization (zero_lt_one.trans_le hR)).physicalVelocity (h.correction d hR x)

/-- For large `R` and a small datum the correction of the datum is a correction of the
localized problem. -/
theorem isCorrection_correction {R : ℝ} (hR : 1 ≤ R)
    (hRlarge : d.greenConstant * h.coefficientBound D * (cutoffWeight R)⁻¹ ≤ 1 / 6)
    {x : VectorH 3 3} (hsmall : cutoffWeight R * (d.Mu * ‖vectorLower 3 2 x‖) ≤ 1 / 4) :
    (h.toLocalization (zero_lt_one.trans_le hR)).IsCorrection (h.correction d hR x) :=
  h.isCorrection_of_fixedPoint d hR (h.fixedPoint_spec d hR hRlarge hsmall).2

/-- At `τ = 0` the correction is the value of the fixed point. -/
theorem correction_zero {R : ℝ} (hR : 1 ≤ R) (x : VectorH 3 3) :
    h.correction d hR x 0 = h.fixedPoint d hR x ⟨0, self_mem_Iic⟩ := by
  simp [correction, ancientLift]

/-- **"`U_j⁰ = P_j U(·, 0)`"** (p. 18), for the correction of a datum `x` in the unstable
subspace of the dichotomy, when `R ≥ 1` is so large that `Γ K R^{-1/8} ≤ 1/6` and
`R^{1/8} M_u ‖x‖_{H²} ≤ 1/4`: `P U_cor(0) = x`. -/
theorem projection_correction_zero {R : ℝ} (hR : 1 ≤ R)
    (hRlarge : d.greenConstant * h.coefficientBound D * (cutoffWeight R)⁻¹ ≤ 1 / 6)
    {x : VectorH 3 3} (hx : d.P x = x)
    (hsmall : cutoffWeight R * (d.Mu * ‖vectorLower 3 2 x‖) ≤ 1 / 4) :
    d.P (h.correction d hR x 0) = x := by
  rw [h.correction_zero d hR x]
  exact terminal_fixedPoint_of_datum hx (h.fixedPoint_spec d hR hRlarge hsmall).2

/-- **Theorem 1 for the fixed points of a dichotomy and a localization** (arXiv:2509.25116v3,
p. 1, with the proof of pp. 16-20), in level 8's reading. Let `d` be a dichotomy of the
linearized evolution, `R ≥ 1` so large that `Γ K R^{-1/8} ≤ 1/6`, and `x 0, x 1, …` pairwise
different data in the unstable subspace of `d` with `R^{1/8} M_u ‖x n‖_{H²} ≤ 1/4`. Then the
datum `u_loc` of the localization at the radius `R` and the velocities
`u n = ũ + u_cut + u_cor` of the fixed points of the `x n` satisfy every clause of level 8's
`LerayHopfFamily`: they are pairwise distinct suitable Leray–Hopf solutions with the datum `u_loc`,
in `L^s([0, 1]; L^q)` for finite `q ≥ 2`, `s ≥ 1` with `3/q + 2/s > 1`, and smooth on
`(0, 1] × ℝ³`. -/
theorem lerayHopfFamily_velocity {R : ℝ} (hR : 1 ≤ R)
    (hRlarge : d.greenConstant * h.coefficientBound D * (cutoffWeight R)⁻¹ ≤ 1 / 6)
    {x : ℕ → VectorH 3 3} (hx : ∀ n, d.P (x n) = x n)
    (hsmall : ∀ n, cutoffWeight R * (d.Mu * ‖vectorLower 3 2 (x n)‖) ≤ 1 / 4)
    (hinj : Injective x) :
    LerayHopfFamily (uloc R) (fun n t ξ ↦ h.velocity d hR (x n) (timeSpaceCons t ξ)) :=
  lerayHopfFamily_of_isCorrection (h.toLocalization (zero_lt_one.trans_le hR))
    (fun n ↦ h.isCorrection_correction d hR hRlarge (hsmall n)) fun m n hmn ↦ hinj (by
      have hP := congrArg d.P hmn
      simp only at hP
      rwa [h.projection_correction_zero d hR hRlarge (hx m) (hsmall m),
        h.projection_correction_zero d hR hRlarge (hx n) (hsmall n)] at hP)

/-- **"They just miss the Prodi–Serrin condition"** (Theorem 1, last sentence, the half "they
miss (1.3)"), for the velocity of every datum, every dichotomy and every localization at a
radius `R ≥ 1`. The velocity `u = ũ + u_cut + u_cor` does not satisfy (1.3) on `[0, T)`, for any
`T > 0`: the correction tends to zero in `H³` as `τ → -∞`, so near `t = 0` the `L^q` norm of
`u(t)` is at least `½ ‖Ũ‖_{L^q} t^{-(1 - 3/q)/2}`, and the mixed norms of (1.3) are infinite. No
uniqueness theorem is used.

The field is a suitable Leray–Hopf solution when the datum has a fixed point in the unit ball
of `X`, in particular for large `R` and small data (`isCorrection_correction`). When there is
none, `IsLocalization.fixedPoint` is zero and the field is `ũ + u_cut`, which is not shown to
solve the equations. The statement holds for it too. -/
theorem not_isProdiSerrin_velocity {R : ℝ} (hR : 1 ≤ R) (x : VectorH 3 3) {T : ℝ}
    (hT : 0 < T) : ¬IsProdiSerrin T fun t ξ ↦ h.velocity d hR x (timeSpaceCons t ξ) :=
  not_isProdiSerrin_of_tendsto (h.toLocalization (zero_lt_one.trans_le hR))
    (tendsto_norm_ancientLift_atBot d.η_pos (h.fixedPoint d hR x)) hT

/-- **Theorem 1 for the fixed points of all unstable modes and a localization**, with the
weight `δ` of the paper. There is `R₀ ≥ 1` such that for every `R ≥ R₀` there is `ε > 0` with:
for every injective sequence `y 0, y 1, …` of real fields of `⊕_j X_j` with `‖y n‖_{L²} ≤ ε`, the
datum `u_loc` at the radius `R` and the velocities of the fixed points of the `y n` satisfy
level 8's `LerayHopfFamily`. The components `U_j⁰ = P_{λ_j} y n` are the data of the paper. -/
theorem exists_lerayHopfFamily_of_field :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (R : ℝ) (hR : 1 ≤ R), R₀ ≤ R → ∃ ε : ℝ, 0 < ε ∧
      ∀ y : ℕ → L2, Injective y → (∀ n, unstableSum D (ofReal (y n)) = ofReal (y n)) →
        (∀ n, ‖y n‖ ≤ ε) →
        LerayHopfFamily (uloc R)
            (fun n t ξ ↦ h.velocity (rieszDichotomy D) hR (unstableLift D (y n))
          (timeSpaceCons t ξ)) := by
  obtain ⟨R₀, h1, hR₀⟩ := h.exists_radius (rieszDichotomy D)
  refine ⟨R₀, h1, fun R hR hRR ↦ ?_⟩
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_forall_field_small D hR
  refine ⟨ε, hε, fun y hinj hy hyε ↦ h.lerayHopfFamily_velocity (rieszDichotomy D) hR (hR₀ R hRR)
    (fun n ↦ rieszDichotomy_P_unstableLift (hy n)) (fun n ↦ ?_) fun m n hmn ↦ hinj ?_⟩
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (norm_vectorLower_unstableLift_le (y n)) (rieszDichotomy D).Mu_nonneg)
      (zero_le_one.trans (one_le_cutoffWeight hR))).trans (hsmall (y n) (hyε n))
  · refine ofReal_injective ?_
    rw [← complexField_unstableLift (hy m), ← complexField_unstableLift (hy n), hmn]

end IsLocalization

/-- **There are infinitely many admissible data**: for every `ε > 0` an injective sequence of
real fields of `⊕_j X_j` with `L²` norms at most `ε` exists, the multiples `(n + 1)⁻¹ y` of one
nonzero field. So the families of `IsLocalization.exists_lerayHopfFamily_of_field` and
`exists_lerayHopfFamily_of_field_bogovskii` are infinite. -/
theorem exists_injective_unstableSum_eq (D : Nonuniqueness.UnstableProfile) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y : ℕ → L2, Injective y ∧ (∀ n, unstableSum D (ofReal (y n)) = ofReal (y n)) ∧
      ∀ n, ‖y n‖ ≤ ε := by
  obtain ⟨y₀, hy0, hyε, hy⟩ := exists_ne_zero_unstableSum_eq (D := D) hε
  refine ⟨fun n ↦ ((n : ℝ) + 1)⁻¹ • y₀, fun m n hmn ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hinv := smul_left_injective ℝ hy0 hmn
    have hmn' : (m : ℝ) + 1 = n + 1 := inv_injective hinv
    exact_mod_cast add_right_cancel hmn'
  · rw [ofReal_smul, ← Complex.coe_smul, map_smul, hy]
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))).trans hyε

/-- **Theorem 1 of Hou, Wang and Yang along the route of the paper** (arXiv:2509.25116v3, p. 1,
with the proof of Section 2.2, pp. 16-20), in level 8's reading. Let `D` be an unstable profile
with far field `u_in(x) = ‖x‖⁻¹ A(x)`, and let `B` be a Bogovskii operator of the shells. There
is `R₀ ≥ 1` such that for every `R ≥ R₀` there is `ε > 0` with: for every injective sequence
`y 0, y 1, …` of real fields of the sum `⊕_j X_j` of all unstable subspaces with
`‖y n‖_{L²} ≤ ε`,

* the datum is `u_loc = χ u_in - B(∇χ·u_in)` at the radius `R` (p. 16, "via the Bogovskii
  operator"),
* the solutions are `u n = ũ + u_cut + u_cor`, with `u_cut = -e^{tΔ} w` and `u_cor` the fixed
  point of the map `T` of (2.30) with the data `U_j⁰ = P_{λ_j} y n`, in the weight `δ` of the
  paper,

and they satisfy every clause of level 8's `LerayHopfFamily`: pairwise distinct suitable Leray–Hopf
solutions on `ℝ³ × [0, 1]` with the datum `u_loc`, which is divergence free, of compact support,
smooth away from the origin and in `L^q` for `q < 3`; each solution is in `L^s([0, 1]; L^q)` for
finite `q ≥ 2`, `s ≥ 1` with `3/q + 2/s > 1`, and smooth on `(0, 1] × ℝ³`. Such sequences exist
(`exists_injective_unstableSum_eq`), and no solution of the family satisfies the condition
(1.3) of Prodi and Serrin: by computation on every interval `[0, T)`
(`IsLocalization.not_isProdiSerrin_velocity`), and on `[0, 1)` also by the uniqueness theorem
(`Exact.not_isProdiSerrin_of_lerayHopfFamily`, with `Exact.prodiSerrinUniqueness`).

This is the case of `IsLocalization.exists_lerayHopfFamily_of_field` for the localization
`IsBogovskiiShell.isLocalization`. -/
theorem exists_lerayHopfFamily_of_field_bogovskii (D : Nonuniqueness.UnstableProfile)
    {B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3} (hB : IsBogovskiiShell B) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (R : ℝ) (hR : 1 ≤ R), R₀ ≤ R → ∃ ε : ℝ, 0 < ε ∧
      ∀ y : ℕ → L2, Injective y → (∀ n, unstableSum D (ofReal (y n)) = ofReal (y n)) →
        (∀ n, ‖y n‖ ≤ ε) →
        LerayHopfFamily (bogovskiiDatum B (fun x ↦ ‖x‖⁻¹ • D.A x) R)
          (fun n t ξ ↦ (hB.isLocalization (fun x _ hc ↦ D.farField_smul x hc)
            (fun _ hx ↦ D.contDiffAt_farField hx) D.datum_divergenceFree).velocity
              (rieszDichotomy D) hR (unstableLift D (y n)) (timeSpaceCons t ξ)) :=
  (hB.isLocalization (fun x _ hc ↦ D.farField_smul x hc)
    (fun _ hx ↦ D.contDiffAt_farField hx) D.datum_divergenceFree).exists_lerayHopfFamily_of_field

/-- **Theorem 1 along the route of the paper, with its last sentence: the premises of
`exists_lerayHopfFamily_of_field_bogovskii` can be met.** For every unstable profile there are a
Bogovskii operator `B` of the shells, a radius `R ≥ 1` and a sequence of velocities `u 0, u 1, …`
such that the datum `u_loc = χ u_in - B(∇χ·u_in)` at the radius `R` and the sequence satisfy level
8's `LerayHopfFamily`, and no `u n` satisfies the condition (1.3) of Prodi and Serrin on any
interval `[0, T)`.

Why it matters: the premises of `exists_lerayHopfFamily_of_field_bogovskii` hold together, so that
theorem is not vacuous. Level 8 has an unstable profile (`Nonuniqueness.unstableProfile`).
Proof idea: `exists_isBogovskiiShell` gives `B`, `exists_lerayHopfFamily_of_field_bogovskii` gives
`R₀` and `ε`, `exists_injective_unstableSum_eq` gives an admissible sequence of data, and
`IsLocalization.not_isProdiSerrin_velocity` gives the last clause. The sequence `u` is the
family of `exists_lerayHopfFamily_of_field_bogovskii` for these data. It is not a second
construction. -/
theorem exists_lerayHopfFamily_bogovskii (D : Nonuniqueness.UnstableProfile) :
    ∃ (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3) (R : ℝ) (u : ℕ → ℝ → ℝ^3 → ℝ^3),
      IsBogovskiiShell B ∧ 1 ≤ R ∧
      LerayHopfFamily (bogovskiiDatum B (fun x ↦ ‖x‖⁻¹ • D.A x) R) u ∧
      ∀ (n : ℕ) (T : ℝ), 0 < T → ¬IsProdiSerrin T (u n) := by
  obtain ⟨B, hB⟩ := exists_isBogovskiiShell
  obtain ⟨R₀, hR₀, h⟩ := exists_lerayHopfFamily_of_field_bogovskii D hB
  obtain ⟨ε, hε, hT1⟩ := h R₀ hR₀ le_rfl
  obtain ⟨y, hinj, hy, hyε⟩ := exists_injective_unstableSum_eq D hε
  refine ⟨B, R₀, _, hB, hR₀, hT1 y hinj hy hyε, fun n T hT ↦ ?_⟩
  exact (hB.isLocalization (fun x _ hc ↦ D.farField_smul x hc)
    (fun _ hx ↦ D.contDiffAt_farField hx) D.datum_divergenceFree).not_isProdiSerrin_velocity
      (rieszDichotomy D) hR₀ (unstableLift D (y n)) hT

end NavierStokes.Nonuniqueness.Exact
