/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Localization.Bogovskii
public import PDE.Analysis.Calculus.Divergence
public import PDE.Fluid.NavierStokes.Nonuniqueness.Localization
public import PDE.Analysis.MeasureTheory.Lp.Composition.DilationHomogeneous

/-!
# The construction of the cutoff: `u_in = u_loc + w`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 2.2, "Construction of
cutoff", p. 16:

> As in [32], via the Bogovskii operator, one can construct a decomposition of the initial
> condition `u_in = u_loc + w` such that `u_loc` is compactly supported, divergence free,
> `w(x) = 0` for `|x| < R` and `‖w‖_{Lᵖ} ≲ R^{-(p-3)/p}` based on the decay of `u_in`, for any
> `p > 3`.

## Motivation

The scale-invariant datum `u_in(x) = |x|⁻¹ A(x/|x|)` has infinite energy. Which finite-energy
datum do the solutions of Theorem 1 start from, and how far is it from `u_in`? Everything that
Section 2.2 does afterwards uses the remainder `w` only through the four printed properties, so
we state them once and prove them for the construction of the paper.

## The idea

Cut `u_in` with a radial cutoff `χ` that equals one for `|x| ≤ S` and zero for `|x| ≥ 2S`. The
field `χ u_in` is no longer divergence-free: its divergence is `g = ∇χ·u_in`, a smooth function
that lives in the shell `S ≤ |x| ≤ 2S`. It has mean zero, because `u_in` is divergence-free in
distributions and `χ` is a test function. So the Bogovskii operator of the shell returns a
smooth field `B g`, supported in a slightly larger open shell, with `div (B g) = g`, and

`u_loc = χ u_in - B g`, `w = (1 - χ) u_in + B g`

have the properties. We take `S = (13/12) R` and the shell `R < |x| < (7/3) R`, so that `w`
vanishes for `|x| < R`.

For the norm of `w` we rescale to radius one. Since `u_in` is homogeneous of degree `-1`,
`(1 - χ_S) u_in` is `S⁻¹` times a dilate of `(1 - χ₁) u_in`, and `g_S` is `S⁻²` times a dilate
of `g₁`. A dilation by `S` multiplies an `Lᵖ` norm on `ℝ³` by `S^{3/p}`, and the Bogovskii
operator costs a factor `C S` with `C` independent of `S`. Both terms are therefore a constant
times `S^{3/p - 1} = S^{-(p-3)/p}`.

## Main results

* `IsLocalization` (**all** data and families): the printed properties of a decomposition, for
  every radius, with the smoothness of `w`.
* `IsBogovskiiShell.isLocalization` (**all** data homogeneous of degree `-1`, smooth away from
  the origin and divergence-free in distributions, **all** Bogovskii operators `B` of the
  shells): the construction of the paper, `bogovskiiDatum B u` and `bogovskiiRemainder B u`,
  is a localization. `exists_isBogovskiiShell`: such an operator exists.
  `isLocalization_bogovskii` puts the two together.
* `isLocalization_explicit` (**all** such data): the explicit construction of PDEAtlas, which
  the existing proof of this level uses, has the same properties.
* `IsLocalization.contDiffAt_uloc` (**all**): `u_loc ∈ C^∞(ℝ³ ∖ {0})`, a clause of Theorem 1.

## Readings

* "Divergence free" is in the sense of distributions on `ℝ³`; `u_loc` is singular at the
  origin.
* "`≲`" is a constant that does not depend on `R`. The exponent is written `3/p - 1`, which is
  `-(p-3)/p`.
* The smoothness of `w` is not printed. It holds for both constructions, and `u_cut = -e^{tΔ} w`
  is smooth for `t > 0` in any case.
* The paper does not say on which shell the Bogovskii operator acts. We use
  `R < |x| < (7/3) R`.

## Relations

`isLocalization_bogovskii` uses the Bogovskii operator of the shell
(`BoussinesqBlowup.Lit.CalderonZygmund.exists_bogovskii_shell`), the cutoff
`localizationCutoff` of PDEAtlas with its remainder and correction, and
`MeasureTheory.eLpNorm_inv_pow_smul_comp_inv_smul`. `isLocalization_explicit` collects
PDEAtlas's `exists_localization` for every radius. The two constructions differ by a smooth
compactly supported divergence-free field.

## What stays open

The existing proof of this level uses the explicit remainder. For an arbitrary
`IsLocalization`, (2.26) and (2.28) are in `Exact.Localization.CutoffEstimate`, the fixed point
is in `Exact.Leray.FixedPointLocalization`, and the solutions of the Navier–Stokes equations
with Theorem 1 are in `Exact.Leray.Family`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter BoussinesqBlowup.Lit.CalderonZygmund
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- **"Construction of cutoff"** (p. 16): the properties of a decomposition
`u_in = u_loc + w` at every radius `R > 0`. `u_loc` is compactly supported and divergence-free
in distributions, `w` vanishes for `|x| < R`, and for every `3 < p < ∞` the `Lᵖ` norm of `w` is
at most a constant, independent of `R`, times `R^{3/p - 1} = R^{-(p-3)/p}`. The smoothness of
`w` is added; it is not printed. -/
structure IsLocalization (uin : ℝ^3 → ℝ^3) (uloc w : ℝ → ℝ^3 → ℝ^3) : Prop where
  /-- "`u_in = u_loc + w`". -/
  add_eq : ∀ R, 0 < R → ∀ x, uin x = uloc R x + w R x
  /-- "`u_loc` is compactly supported". -/
  hasCompactSupport : ∀ R, 0 < R → HasCompactSupport (uloc R)
  /-- "divergence free", in the sense of distributions. -/
  divergenceFree : ∀ R, 0 < R → IncompressibleFlow.DistributionallyDivergenceFree (uloc R)
  /-- "`w(x) = 0` for `|x| < R`". -/
  eq_zero : ∀ R, 0 < R → ∀ x, ‖x‖ < R → w R x = 0
  /-- `w` is smooth. Not printed. -/
  contDiff : ∀ R, 0 < R → ContDiff ℝ ∞ (w R)
  /-- "`‖w‖_{Lᵖ} ≲ R^{-(p-3)/p}` […] for any `p > 3`", with a constant independent of `R`. -/
  norm_le : ∀ p : ℝ≥0∞, 3 < p → p ≠ ⊤ → ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ R, 0 < R →
    eLpNorm (w R) p volume ≤ K * ENNReal.ofReal (R ^ (3 / p.toReal - 1))

/-- "`u_loc ∈ C^∞(ℝ³ ∖ {0})`" (Theorem 1): the localized datum is smooth wherever the datum
is. -/
theorem IsLocalization.contDiffAt_uloc {uin : ℝ^3 → ℝ^3} {uloc w : ℝ → ℝ^3 → ℝ^3}
    (h : IsLocalization uin uloc w) {R : ℝ} (hR : 0 < R) {x : ℝ^3}
    (hu : ContDiffAt ℝ ∞ uin x) : ContDiffAt ℝ ∞ (uloc R) x := by
  have heq : uloc R = fun y ↦ uin y - w R y :=
    funext fun y ↦ eq_sub_of_add_eq (h.add_eq R hR y).symm
  rw [heq]
  exact hu.sub (h.contDiff R hR).contDiffAt

variable {u : ℝ^3 → ℝ^3}

/-- **The explicit construction of PDEAtlas has the printed properties.** For a datum
homogeneous of degree `-1`, smooth away from the origin and divergence-free in distributions,
`u_loc = χ_R u + k_R (|x|² u - ⟨u, x⟩ x)` and its remainder are a localization at every radius.
This is the decomposition that the existing proof of this level uses. -/
theorem isLocalization_explicit (hhom : ∀ x (c : ℝ), 0 < c → u (c • x) = c⁻¹ • u x)
    (hu : ∀ x, x ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) u x)
    (hdiv : IncompressibleFlow.DistributionallyDivergenceFree u) :
    IsLocalization u (localizedDatum u) (localizationRemainder u) where
  add_eq R _ x := (localizedDatum_add_localizationRemainder u R x).symm
  hasCompactSupport _ hR := hasCompactSupport_localizedDatum hR
  divergenceFree _ hR := distributionallyDivergenceFree_localizedDatum hR hhom hu hdiv
  eq_zero _ hR _ hx := localizationRemainder_of_norm_lt hR hx
  contDiff _ hR := contDiff_localizationRemainder hR hu
  norm_le p hp hp' := ⟨eLpNorm (localizationRemainder u 1) p volume,
    (memLp_localizationRemainder hhom hu hp hp').eLpNorm_ne_top, fun _ hR ↦
      (eLpNorm_localizationRemainder hR hhom hu).le.trans_eq (mul_comm _ _)⟩

/-! ### The divergence of the cut-off datum -/

/-- The divergence `g = ∇χ_S·u` of the cut-off datum `χ_S u`, for the cutoff
`localizationCutoff S` of PDEAtlas: `g(x) = k_S(x) ⟨x, u(x)⟩`. -/
def cutoffDivergence (u : ℝ^3 → ℝ^3) (S : ℝ) (x : ℝ^3) : ℝ :=
  localizationCutoffSlope S x * ⟪x, u x⟫

/-- `g = ∇χ_S·u`. -/
theorem cutoffDivergence_eq_fderiv (u : ℝ^3 → ℝ^3) (S : ℝ) (x : ℝ^3) :
    cutoffDivergence u S x = fderiv ℝ (localizationCutoff S) x (u x) :=
  (fderiv_localizationCutoff_apply S x (u x)).symm

/-- `g` vanishes inside the ball of radius `S`. -/
theorem cutoffDivergence_of_norm_lt {S : ℝ} (hS : 0 < S) {x : ℝ^3} (hx : ‖x‖ < S) :
    cutoffDivergence u S x = 0 := by
  rw [cutoffDivergence, localizationCutoffSlope_of_norm_lt hS hx, zero_mul]

/-- `g` vanishes outside the ball of radius `2S`. -/
theorem cutoffDivergence_of_two_mul_lt {S : ℝ} (hS : 0 < S) {x : ℝ^3} (hx : 2 * S < ‖x‖) :
    cutoffDivergence u S x = 0 := by
  rw [cutoffDivergence, localizationCutoffSlope_of_two_mul_lt hS hx, zero_mul]

/-- `g` is smooth, for a datum that is smooth away from the origin. -/
theorem contDiff_cutoffDivergence {S : ℝ} (hS : 0 < S)
    (hu : ∀ x, x ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) u x) :
    ContDiff ℝ ∞ (cutoffDivergence u S) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ^3) hS] with y hy
    exact cutoffDivergence_of_norm_lt hS (by simpa using hy)
  · exact (contDiff_localizationCutoffSlope S).contDiffAt.mul (contDiffAt_id.inner ℝ (hu x hx))

/-- `g` lives in the closed shell `S ≤ |x| ≤ 2S`, which lies in the open shell
`(12/13) S < |x| < (28/13) S`. -/
theorem tsupport_cutoffDivergence_subset {S : ℝ} (hS : 0 < S) :
    tsupport (cutoffDivergence u S) ⊆ shell (S * (12 / 13)) (S * (28 / 13)) := by
  have hclosed : IsClosed {x : ℝ^3 | S ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * S} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hsub : Function.support (cutoffDivergence u S) ⊆ {x : ℝ^3 | S ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * S} :=
    fun x hx ↦ ⟨not_lt.mp fun h ↦ hx (cutoffDivergence_of_norm_lt hS h),
      not_lt.mp fun h ↦ hx (cutoffDivergence_of_two_mul_lt hS h)⟩
  refine (closure_minimal hsub hclosed).trans fun x hx ↦ ⟨?_, ?_⟩
  · have := hx.1
    linarith
  · have := hx.2
    linarith

/-- The cutoff of PDEAtlas has compact support. -/
theorem hasCompactSupport_localizationCutoff {S : ℝ} (hS : 0 < S) :
    HasCompactSupport (localizationCutoff S) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^3) (2 * S)) fun x hx ↦
    localizationCutoff_of_two_mul_le hS (by
      have : 2 * S < ‖x‖ := by simpa using hx
      exact this.le)

/-- **`g` has mean zero**: `∫ ∇χ_S·u = 0`, because `u` is divergence-free in distributions and
`χ_S` is a test function. This is what the Bogovskii operator needs. -/
theorem integral_cutoffDivergence {S : ℝ} (hS : 0 < S)
    (hdiv : IncompressibleFlow.DistributionallyDivergenceFree u) :
    ∫ x, cutoffDivergence u S x = 0 := by
  have h := hdiv.weakDivergencePairing_eq_zero (localizationCutoff S)
    (contDiff_localizationCutoff S) (hasCompactSupport_localizationCutoff hS)
  rw [IncompressibleFlow.weakDivergencePairing] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  rw [cutoffDivergence_eq_fderiv, IncompressibleFlow.weakDivergencePairingDensity_eq_sum,
    PDE.fderiv_apply_eq_sum_partialDeriv_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The cut-off part `(1 - χ_S) u` of the datum is the remainder plus the correction of
PDEAtlas. -/
theorem one_sub_cutoff_smul (u : ℝ^3 → ℝ^3) (S : ℝ) (x : ℝ^3) :
    (1 - localizationCutoff S x) • u x =
      localizationRemainder u S x + localizationCorrection u S x := by
  rw [localizationRemainder, sub_add_cancel]

/-- The cut-off part of a datum homogeneous of degree `-1` rescales:
`(1 - χ_S(x)) u(x) = S⁻¹ (1 - χ₁(x/S)) u(x/S)`. -/
theorem one_sub_cutoff_smul_eq {S : ℝ} (hS : 0 < S)
    (hhom : ∀ x (c : ℝ), 0 < c → u (c • x) = c⁻¹ • u x) (x : ℝ^3) :
    (1 - localizationCutoff S x) • u x =
      S⁻¹ ^ 1 • ((1 - localizationCutoff 1 (S⁻¹ • x)) • u (S⁻¹ • x)) := by
  have hnorm : ‖S⁻¹ • x‖ = S⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
  have harg : ‖S⁻¹ • x‖ ^ 2 / 1 ^ 2 = ‖x‖ ^ 2 / S ^ 2 := by
    rw [hnorm]
    field_simp
  have hχ : localizationCutoff 1 (S⁻¹ • x) = localizationCutoff S x := by
    simp only [localizationCutoff, harg]
  rw [hχ, hhom x S⁻¹ (inv_pos.mpr hS), inv_inv, pow_one, smul_smul, smul_smul]
  congr 1
  field_simp

/-- The divergence of the cut-off datum rescales: `g_S(x) = S⁻² g₁(x/S)`. -/
theorem cutoffDivergence_eq {S : ℝ} (hS : 0 < S)
    (hhom : ∀ x (c : ℝ), 0 < c → u (c • x) = c⁻¹ • u x) (x : ℝ^3) :
    cutoffDivergence u S x = S⁻¹ ^ 2 • cutoffDivergence u 1 (S⁻¹ • x) := by
  have hnorm : ‖S⁻¹ • x‖ = S⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
  have harg : ‖S⁻¹ • x‖ ^ 2 / 1 ^ 2 = ‖x‖ ^ 2 / S ^ 2 := by
    rw [hnorm]
    field_simp
  have hk : localizationCutoffSlope 1 (S⁻¹ • x) = S ^ 2 * localizationCutoffSlope S x := by
    simp only [localizationCutoffSlope, harg]
    field_simp
  rw [cutoffDivergence, cutoffDivergence, hk, hhom x S⁻¹ (inv_pos.mpr hS), inv_inv,
    real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  field_simp

/-! ### The construction with the Bogovskii operator -/

/-- The radius `S = (13/12) R` of the cutoff, between `R` and `(7/6) R`, so that the shell
`S ≤ |x| ≤ 2S` of the cutoff lies inside the open shell `R < |x| < (7/3) R`. -/
def cutoffRadius (R : ℝ) : ℝ :=
  13 / 12 * R

/-- The cutoff radius is positive. -/
theorem cutoffRadius_pos {R : ℝ} (hR : 0 < R) : 0 < cutoffRadius R :=
  mul_pos (by norm_num) hR

/-- The inner radius of the shell of the Bogovskii operator is `R`. -/
theorem cutoffRadius_mul (R : ℝ) : cutoffRadius R * (12 / 13) = R := by
  rw [cutoffRadius]
  ring

/-- The remainder `w = (1 - χ) u + B(∇χ·u)` of the construction with a Bogovskii operator `B`,
at the cutoff radius `S = (13/12) R`. -/
def bogovskiiRemainder (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3) (u : ℝ^3 → ℝ^3) (R : ℝ) (x : ℝ^3) :
    ℝ^3 :=
  (1 - localizationCutoff (cutoffRadius R) x) • u x +
    B (cutoffRadius R) (cutoffDivergence u (cutoffRadius R)) x

/-- The localized datum `u_loc = χ u - B(∇χ·u)` of the construction with a Bogovskii operator
`B`, at the cutoff radius `S = (13/12) R`. -/
def bogovskiiDatum (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3) (u : ℝ^3 → ℝ^3) (R : ℝ) (x : ℝ^3) : ℝ^3 :=
  localizationCutoff (cutoffRadius R) x • u x -
    B (cutoffRadius R) (cutoffDivergence u (cutoffRadius R)) x

/-- `u = u_loc + w`. -/
theorem bogovskiiDatum_add_bogovskiiRemainder (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3) (u : ℝ^3 → ℝ^3)
    (R : ℝ) (x : ℝ^3) : u x = bogovskiiDatum B u R x + bogovskiiRemainder B u R x := by
  simp only [bogovskiiDatum, bogovskiiRemainder, sub_smul, one_smul]
  abel

/-- **A Bogovskii operator of the shells `(12/13) S < |x| < (28/13) S`**, for every scale
`S > 0`: for a smooth `g` that lives in the shell, `B S g` is smooth with compact support in the
shell, `div (B S g) = g` if `g` has mean zero, and `‖B S g‖_q ≤ C S ‖g‖_q` for every
`1 ≤ q ≤ ∞` with `C` independent of `S`. These are the two clauses of `exists_bogovskii_shell`
in dimension three. -/
def IsBogovskiiShell (B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3) : Prop :=
  (∀ S : ℝ, 0 < S → ∀ g : ℝ^3 → ℝ, ContDiff ℝ ∞ g →
      tsupport g ⊆ shell (S * (12 / 13)) (S * (28 / 13)) →
        ContDiff ℝ ∞ (B S g) ∧ HasCompactSupport (B S g) ∧
          tsupport (B S g) ⊆ shell (S * (12 / 13)) (S * (28 / 13)) ∧
          ((∫ x, g x = 0) → ∀ x, PDE.divergence (B S g) x = g x)) ∧
    ∀ q : ℝ≥0∞, 1 ≤ q → ∃ C : ℝ≥0, ∀ S : ℝ, 0 < S → ∀ g : ℝ^3 → ℝ, ContDiff ℝ ∞ g →
      tsupport g ⊆ shell (S * (12 / 13)) (S * (28 / 13)) →
        eLpNorm (B S g) q volume ≤ C * ENNReal.ofReal S * eLpNorm g q volume

/-- **"Via the Bogovskii operator, one can construct a decomposition […]"** (p. 16). For a
datum `u` that is homogeneous of degree `-1`, smooth away from the origin and divergence-free
in distributions, such as `u_in(x) = |x|⁻¹ A(x/|x|)` under (1.8), and for every Bogovskii
operator `B` of the shells, `u_loc = χ u - B(∇χ·u)` and `w = (1 - χ) u + B(∇χ·u)`
(`bogovskiiDatum`, `bogovskiiRemainder`) are a localization: `u = u_loc + w` at every radius
`R > 0`, `u_loc` is compactly supported and divergence-free in distributions, `w` is smooth and
vanishes for `|x| < R`, and `‖w‖_{Lᵖ} ≤ K R^{-(p-3)/p}` for every `3 < p < ∞`, with `K`
independent of `R`.

Here `χ` is the cutoff at radius `S = (13/12) R` and `B` acts on the shell
`R < |x| < (7/3) R`. The function `∇χ·u` has mean zero because `u` is divergence-free, so
`div B(∇χ·u) = ∇χ·u` and `w` is divergence-free at every point. The norm bound comes from
rescaling to radius one. -/
theorem IsBogovskiiShell.isLocalization {B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3}
    (hBshell : IsBogovskiiShell B) (hhom : ∀ x (c : ℝ), 0 < c → u (c • x) = c⁻¹ • u x)
    (hu : ∀ x, x ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) u x)
    (hdiv : IncompressibleFlow.DistributionallyDivergenceFree u) :
    IsLocalization u (bogovskiiDatum B u) (bogovskiiRemainder B u) := by
  obtain ⟨hB, hBq⟩ := hBshell
  -- The facts at one radius.
  have hgsmooth (R : ℝ) (hR : 0 < R) : ContDiff ℝ ∞ (cutoffDivergence u (cutoffRadius R)) :=
    contDiff_cutoffDivergence (cutoffRadius_pos hR) hu
  have hgsupp (R : ℝ) (hR : 0 < R) : tsupport (cutoffDivergence u (cutoffRadius R)) ⊆
      shell (cutoffRadius R * (12 / 13)) (cutoffRadius R * (28 / 13)) :=
    tsupport_cutoffDivergence_subset (cutoffRadius_pos hR)
  have hBg (R : ℝ) (hR : 0 < R) := hB (cutoffRadius R) (cutoffRadius_pos hR)
    (cutoffDivergence u (cutoffRadius R)) (hgsmooth R hR) (hgsupp R hR)
  -- `w` vanishes inside the ball of radius `R`.
  have hzero (R : ℝ) (hR : 0 < R) (x : ℝ^3) (hx : ‖x‖ < R) : bogovskiiRemainder B u R x = 0 := by
    have hχ : localizationCutoff (cutoffRadius R) x = 1 :=
      localizationCutoff_of_norm_le (cutoffRadius_pos hR) (by
        rw [cutoffRadius]
        linarith)
    have hBx : B (cutoffRadius R) (cutoffDivergence u (cutoffRadius R)) x = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have h1 := ((hBg R hR).2.2.1 hmem).1
      rw [cutoffRadius_mul] at h1
      exact absurd hx (not_lt.mpr h1.le)
    rw [bogovskiiRemainder, hχ, sub_self, zero_smul, hBx, add_zero]
  -- `w` is smooth.
  have hvsmooth (S : ℝ) (hS : 0 < S) :
      ContDiff ℝ ∞ fun x ↦ (1 - localizationCutoff S x) • u x := by
    have heq : (fun x ↦ (1 - localizationCutoff S x) • u x) =
        fun x ↦ localizationRemainder u S x + localizationCorrection u S x :=
      funext fun x ↦ one_sub_cutoff_smul u S x
    rw [heq]
    exact (contDiff_localizationRemainder hS hu).add (contDiff_localizationCorrection hS hu)
  have hwsmooth (R : ℝ) (hR : 0 < R) : ContDiff ℝ ∞ (bogovskiiRemainder B u R) :=
    (hvsmooth _ (cutoffRadius_pos hR)).add (hBg R hR).1
  -- `w` is divergence-free at every point.
  have hwdiv (R : ℝ) (hR : 0 < R) (x : ℝ^3) : PDE.divergence (bogovskiiRemainder B u R) x = 0 := by
    rcases eq_or_ne x 0 with rfl | hx
    · unfold PDE.divergence PDE.partialDeriv
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : (fun y ↦ bogovskiiRemainder B u R y i) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ^3) hR] with y hy
        rw [hzero R hR y (by simpa using hy), PiLp.zero_apply]
      rw [hi.fderiv_eq, fderiv_fun_const]
      rfl
    · have hud : DifferentiableAt ℝ u x := (hu x hx).differentiableAt (by simp)
      have hχd : DifferentiableAt ℝ (fun y ↦ 1 - localizationCutoff (cutoffRadius R) y) x :=
        ((contDiff_localizationCutoff (cutoffRadius R)).differentiable (by simp) x).const_sub 1
      have hdivu : PDE.divergence u x = 0 :=
        hdiv.divergence_eq_zero_of_contDiffOn isOpen_compl_singleton
          (fun y hy ↦ ((hu y hy).of_le (by simp)).contDiffWithinAt) hx
      have hBd : DifferentiableAt ℝ
          (B (cutoffRadius R) (cutoffDivergence u (cutoffRadius R))) x :=
        (hBg R hR).1.differentiable (by simp) x
      have h1 : PDE.divergence (bogovskiiRemainder B u R) x =
          PDE.divergence (fun y ↦ (1 - localizationCutoff (cutoffRadius R) y) • u y) x +
            PDE.divergence (B (cutoffRadius R) (cutoffDivergence u (cutoffRadius R))) x :=
        PDE.divergence_add_of_differentiableAt (hχd.fun_smul hud) hBd
      rw [h1, PDE.Analysis.divergence_smul hχd hud, hdivu, mul_zero, add_zero,
        (hBg R hR).2.2.2 (integral_cutoffDivergence (cutoffRadius_pos hR) hdiv) x,
        fderiv_const_sub, neg_apply, ← cutoffDivergence_eq_fderiv, neg_add_cancel]
  refine ⟨fun R _ x ↦ bogovskiiDatum_add_bogovskiiRemainder B u R x, fun R hR ↦ ?_,
    fun R hR ↦ ?_, hzero, hwsmooth, fun p hp hp' ↦ ?_⟩
  · -- `u_loc` has compact support.
    exact (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^3) (2 * cutoffRadius R))
      fun x hx ↦ by
        have h2 : 2 * cutoffRadius R < ‖x‖ := by simpa using hx
        rw [localizationCutoff_of_two_mul_le (cutoffRadius_pos hR) h2.le, zero_smul]).sub
      (hBg R hR).2.1
  · -- `u_loc = u - w` is divergence-free in distributions.
    have heq : bogovskiiDatum B u R = u - bogovskiiRemainder B u R :=
      funext fun x ↦ eq_sub_of_add_eq (bogovskiiDatum_add_bogovskiiRemainder B u R x).symm
    rw [heq]
    exact hdiv.sub (IncompressibleFlow.SpatialFieldDivergenceFree.distributionallyDivergenceFree
      (hwdiv R hR) ((hwsmooth R hR).of_le (by simp)))
  · -- The norm of `w`, by rescaling to radius one.
    have hp1 : 1 ≤ p := le_trans (by norm_num) hp.le
    obtain ⟨C, hC⟩ := hBq p hp1
    have hv₁c := hvsmooth 1 one_pos
    have hv₁p : MemLp (fun x ↦ (1 - localizationCutoff 1 x) • u x) p volume := by
      have heq : (fun x ↦ (1 - localizationCutoff 1 x) • u x) =
          localizationRemainder u 1 + localizationCorrection u 1 :=
        funext fun x ↦ one_sub_cutoff_smul u 1 x
      rw [heq]
      exact (memLp_localizationRemainder hhom hu hp hp').add
        ((contDiff_localizationCorrection one_pos hu).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_localizationCorrection one_pos))
    have hg₁c : ContDiff ℝ ∞ (cutoffDivergence u 1) := contDiff_cutoffDivergence one_pos hu
    have hg₁p : MemLp (cutoffDivergence u 1) p volume :=
      hg₁c.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^3) 2) fun x hx ↦
          cutoffDivergence_of_two_mul_lt one_pos (by simpa using hx))
    refine ⟨ENNReal.ofReal ((13 / 12 : ℝ) ^ (3 / p.toReal - 1)) *
      (eLpNorm (fun x ↦ (1 - localizationCutoff 1 x) • u x) p volume +
        C * eLpNorm (cutoffDivergence u 1) p volume),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
        ⟨hv₁p.eLpNorm_ne_top, ENNReal.mul_ne_top ENNReal.coe_ne_top hg₁p.eLpNorm_ne_top⟩),
      fun R hR ↦ ?_⟩
    have hSR := cutoffRadius_pos hR
    -- The two rescaled norms.
    have hv : eLpNorm (fun x ↦ (1 - localizationCutoff (cutoffRadius R) x) • u x) p volume =
        ENNReal.ofReal (cutoffRadius R ^ (3 / p.toReal - 1)) *
          eLpNorm (fun x ↦ (1 - localizationCutoff 1 x) • u x) p volume := by
      have heq : (fun x ↦ (1 - localizationCutoff (cutoffRadius R) x) • u x) =
          fun x ↦ (cutoffRadius R)⁻¹ ^ 1 • ((1 - localizationCutoff 1 ((cutoffRadius R)⁻¹ • x)) •
            u ((cutoffRadius R)⁻¹ • x)) :=
        funext fun x ↦ one_sub_cutoff_smul_eq hSR hhom x
      rw [heq, eLpNorm_inv_pow_smul_comp_inv_smul hv₁c.continuous.aestronglyMeasurable hSR]
      norm_num
    have hgn : eLpNorm (cutoffDivergence u (cutoffRadius R)) p volume =
        ENNReal.ofReal (cutoffRadius R ^ (3 / p.toReal - 2)) *
          eLpNorm (cutoffDivergence u 1) p volume := by
      have heq : cutoffDivergence u (cutoffRadius R) =
          fun x ↦ (cutoffRadius R)⁻¹ ^ 2 • cutoffDivergence u 1 ((cutoffRadius R)⁻¹ • x) :=
        funext fun x ↦ cutoffDivergence_eq hSR hhom x
      rw [heq, eLpNorm_inv_pow_smul_comp_inv_smul hg₁c.continuous.aestronglyMeasurable hSR]
      norm_num
    have hpow : ENNReal.ofReal (cutoffRadius R) *
        ENNReal.ofReal (cutoffRadius R ^ (3 / p.toReal - 2)) =
          ENNReal.ofReal (cutoffRadius R ^ (3 / p.toReal - 1)) := by
      rw [← ENNReal.ofReal_mul hSR.le]
      congr 1
      rw [show 3 / p.toReal - 1 = 1 + (3 / p.toReal - 2) by ring, Real.rpow_add hSR,
        Real.rpow_one]
    have hsplit : ENNReal.ofReal (cutoffRadius R ^ (3 / p.toReal - 1)) =
        ENNReal.ofReal ((13 / 12 : ℝ) ^ (3 / p.toReal - 1)) *
          ENNReal.ofReal (R ^ (3 / p.toReal - 1)) := by
      rw [cutoffRadius, Real.mul_rpow (by norm_num) hR.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    calc eLpNorm (bogovskiiRemainder B u R) p volume
        ≤ eLpNorm (fun x ↦ (1 - localizationCutoff (cutoffRadius R) x) • u x) p volume +
            eLpNorm (B (cutoffRadius R) (cutoffDivergence u (cutoffRadius R))) p volume :=
          eLpNorm_add_le (f := fun x ↦ (1 - localizationCutoff (cutoffRadius R) x) • u x)
            (g := B (cutoffRadius R) (cutoffDivergence u (cutoffRadius R))) hp1
      _ ≤ ENNReal.ofReal (cutoffRadius R ^ (3 / p.toReal - 1)) *
              eLpNorm (fun x ↦ (1 - localizationCutoff 1 x) • u x) p volume +
            C * ENNReal.ofReal (cutoffRadius R) *
              (ENNReal.ofReal (cutoffRadius R ^ (3 / p.toReal - 2)) *
                eLpNorm (cutoffDivergence u 1) p volume) :=
          add_le_add hv.le ((hC (cutoffRadius R) hSR _ (hgsmooth R hR) (hgsupp R hR)).trans_eq
            (by rw [hgn]))
      _ = ENNReal.ofReal (cutoffRadius R ^ (3 / p.toReal - 1)) *
            (eLpNorm (fun x ↦ (1 - localizationCutoff 1 x) • u x) p volume +
              C * eLpNorm (cutoffDivergence u 1) p volume) := by
          rw [← hpow]
          ring
      _ = ENNReal.ofReal ((13 / 12 : ℝ) ^ (3 / p.toReal - 1)) *
            (eLpNorm (fun x ↦ (1 - localizationCutoff 1 x) • u x) p volume +
              C * eLpNorm (cutoffDivergence u 1) p volume) *
              ENNReal.ofReal (R ^ (3 / p.toReal - 1)) := by
          rw [hsplit]
          ring

/-- **A Bogovskii operator of the shells exists** (`exists_bogovskii_shell`, staged in
`Upstream/PDEAtlas/Analysis/Calculus/Bogovskii/Shell.lean`, in dimension three with the radii
`12/13` and `28/13`). -/
theorem exists_isBogovskiiShell : ∃ B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3, IsBogovskiiShell B := by
  have h3 : √((3 : ℕ) : ℝ) * (12 / 13) < 28 / 13 := by
    have : √((3 : ℕ) : ℝ) < 7 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  obtain ⟨B, hB, hBq⟩ := exists_bogovskii_shell (n := 3) (by norm_num) (r₁ := 12 / 13)
    (r₂ := 28 / 13) (by norm_num) h3
  exact ⟨B, hB, hBq⟩

/-- **The construction of the paper gives a localization** (p. 16): there is a Bogovskii
operator `B` of the shells, and for it `bogovskiiDatum B u`, `bogovskiiRemainder B u` is a
localization of `u`. The second part holds for every such operator
(`IsBogovskiiShell.isLocalization`). -/
theorem isLocalization_bogovskii (hhom : ∀ x (c : ℝ), 0 < c → u (c • x) = c⁻¹ • u x)
    (hu : ∀ x, x ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) u x)
    (hdiv : IncompressibleFlow.DistributionallyDivergenceFree u) :
    ∃ B : ℝ → (ℝ^3 → ℝ) → ℝ^3 → ℝ^3, IsBogovskiiShell B ∧
      IsLocalization u (bogovskiiDatum B u) (bogovskiiRemainder B u) :=
  let ⟨B, hB⟩ := exists_isBogovskiiShell
  ⟨B, hB, hB.isLocalization hhom hu hdiv⟩

end NavierStokes.Nonuniqueness.Exact
