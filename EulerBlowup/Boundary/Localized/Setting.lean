/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.IntegratingFactor
public import EulerBlowup.Boundary.Interfaces.Statements
public import EulerBlowup.Boundary.Interfaces.WellPosedness
public import EulerBlowup.Boundary.StreamBounds
public import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoffBounds
public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.GreenRepresentation
public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.FirstDerivative
public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.Linearity
import PDE.FDeriv.Reflection.Coordinate
import PDE.Fluid.Incompressible.HalfPlane.WeightedStreamBounds
import PDE.FDeriv.Laplacian.Product
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Regularity
import PDE.FDeriv.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PDE.Spaces.Sobolev.Boundary.Geometry.HalfSpace

/-!
# The localized elliptic equation (Part I, Section 6.2)

## Motivation

The stream function of the cylinder solves an elliptic equation that is not the Poisson
equation, on a cell that is not the half-plane. How is it reduced to the Green potential of the
half-plane, so that the kernel estimates of the planar problem apply? (step 2 of the Euler
outline, the elliptic estimates; question `bb-euler`)

## The idea

Chen and Hou, Part I, Section 6.2, estimate the rescaled stream function `φ` of (6.13) by
multiplying the weighted equation (6.16), `-Δφ† = Ω† - (a C_l²/r²) φ†` with `φ† = φ r^{1/2}`,
`Ω† = ω r^{3/2}`, `a = 3/4`, by the cutoffs `χᵢ(x) = χ(x/Rᵢ)`, `Rᵢ = 4^{-i} C_l⁻¹` of (6.18):

```text
-Δ(φ† χᵢ) = Ω† χᵢ - Z₁,ᵢ - Z₂,ᵢ,   Z₁,ᵢ = 2 ∇φ†·∇χᵢ + φ† Δχᵢ,   Z₂,ᵢ = (a C_l²/r²) φ† χᵢ
```

((6.19), `neg_laplacian_localizedStream`). For `i ≥ 1` the cutoff is supported in the disc of
radius `2Rᵢ ≤ 1/(2 C_l)`, inside the rescaled cell, where `r ≥ 1/2`. The localized stream
`φ† χᵢ` is `C²`, compactly supported and zero on the wall, so it is the half-plane Green potential
of its source on the closed upper half-plane (`localizedStream_eqOn_greenPotential`): this is the
representation (6.20) used for every estimate of Section 6.2. The cutoff `χ` is the radial
cutoff `SobolevSpace.Approximation.radialCutoff 1` of the Sobolev approximation library: smooth,
radial (so even in both coordinates), equal to `1` on `|x| ≤ 1` and to `0` on `|x| ≥ 2`, with
`χᵢ = radialCutoff Rᵢ` satisfying (6.17).

`IsSupportedRescaledStream c S ω φ` collects the hypotheses of Section 6.2: `φ` is a rescaled
stream function of `ω` at the scale `c > 0` (`IsRescaledStream`), and `ω` is continuous, odd in
`x` and vanishes on the closed upper half-plane outside the disc of radius `S ≥ 1` (the support
size of Part I, Definition 6.2, which is at least `1`).

## Main results

* `cutoffRadius c i = Rᵢ`, `localCutoff c i = χᵢ`, `weightedStream c φ = φ†`,
  `weightedVorticity c ω = Ω†`, `commutatorSource c i φ = Z₁,ᵢ`, `potentialSource c i φ = Z₂,ᵢ`
  (definitions).
* `IsSupportedRescaledStream c S ω φ` (definition): the hypotheses of Section 6.2.
* `neg_laplacian_localizedStream` ((6.19)): `-Δ(φ† χᵢ) = χᵢ Ω† - Z₁,ᵢ - Z₂,ᵢ` on the open upper
  half-plane, for **all** `C_l > 0`, `i ≥ 1` and rescaled streams.
* `localizedStream_eqOn_greenPotential` ((6.20)): on the closed upper half-plane `φ† χᵢ` is the
  half-plane Green potential of `χᵢ Ω† - Z₁,ᵢ - Z₂,ᵢ` (the same scope).
  `localizedStream_eqOn_sub` splits the potential into three, and `fderiv_weightedStream_eq` is
  the gradient form for `|x| < Rᵢ`.
* Regularity and supports: `contDiff_localizedStream`, `contDiff_commutatorSource`,
  `contDiff_potentialSource`, `commutatorSource_eq_zero` (off the annulus `Rᵢ ≤ |x| ≤ 2Rᵢ`),
  `potentialSource_eq_zero`, and the compact supports.
* Parity: `weightedStream_coordinateReflection`, `weightedVorticity_coordinateReflection`,
  `potentialSource_coordinateReflection`, `commutatorSource_coordinateReflection`: the
  localized quantities are odd in `x`.
* `abs_weightedStream_le_far` (Lemma 6.4 in weighted form): for `2S < |x| ≤ 1/(2C_l)`,
  `|φ†(x)| ≤ 48π M (1 + |log(C_l |x|)|) S^{2-β}` (all supported rescaled streams with
  `C_l S < 1/4` and the weighted bound `M` of `Ω†`).
* `abs_weightedStream_le_of_norm_fderiv_le`: a gradient bound `B min(|z|, |z|^{1-β})` of `φ†`
  on a half-disc gives `|φ†(x)| ≤ B min(|x|², |x|^{2-β})`.
* `forall_le_two_mul_of_absorb`, `abs_le_of_norm_fderiv_le_halfDisc`: the absorption argument
  and the mean value bound on the closed half-disc, in general form.
* The radii and the cutoffs: `cutoffRadius_pos`, `mul_cutoffRadius` (`C_l Rᵢ = 4^{-i}`),
  `cutoffRadius_succ`, `localCutoff_eq_one`, `localCutoff_eq_zero`.

## Relations

The classes `IsRescaledStream` and `rescaledDomain` are in `Interfaces/Statements.lean`, the
factor `r^{1/2}` (`integratingFactor`) with the identity for `Δ(φ r^{1/2})` in
`IntegratingFactor.lean`, and the bound of the stream function of the cell
(`abs_rescaledStream_le`, Lemma 6.4) in `StreamBounds.lean`. The Green representation of a
compactly supported `C²` function that vanishes on the wall
(`eqOn_halfSpaceGreenPotential_neg_laplacian`) is in PDEAtlas.

Every module of `Localized/` and of `Velocity/` builds on these definitions:
`Localized/Gradient.lean`, `Localized/Hessian.lean`, `Localized/Expansion.lean` and
`Localized/Correction.lean` are Propositions 6.6 to 6.9, and `Velocity/MainTerms.lean` takes the
case `i = 4` for the main stream. `cutoffRadius` and `IsSupportedRescaledStream` are each used by
more than a hundred and eighty declarations of other modules.

## What stays open

Nothing in this module. It has no estimate of `φ†` near the support; those are
Propositions 6.6 to 6.9 in the other modules of the folder.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.2, (6.16)-(6.21).
-/

@[expose] public noncomputable section

open PDE (laplacian)
open Set Filter Metric GreenFunction SobolevSpace
open scoped Topology

open PDE (laplacian_const laplacian_mul partialDeriv_congr_nhds)

open PDE (partialDeriv_neg)

open SobolevSpace.HalfSpace (closure_upper_two)
namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-! ### Definitions -/

/-- The localization radius `Rᵢ = 4^{-i} C_l⁻¹` of Part I (6.18). -/
def cutoffRadius (c : ℝ) (i : ℕ) : ℝ :=
  (4 ^ i * c)⁻¹

/-- The cutoff `χᵢ(x) = χ(x/Rᵢ)` of Part I (6.18), with the radial cutoff `χ = radialCutoff 1`. -/
def localCutoff (c : ℝ) (i : ℕ) : ℝ^2 → ℝ :=
  SobolevSpace.Approximation.radialCutoff (cutoffRadius c i)

/-- The weighted stream function `φ† = φ r^{1/2}` of Part I (6.16). -/
def weightedStream (c : ℝ) (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  φ x * integratingFactor c x

/-- The weighted vorticity `Ω† = ω r^{3/2}` of Part I (6.16). -/
def weightedVorticity (c : ℝ) (ω : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  ω x * (radius c x * integratingFactor c x)

/-- The commutator source `Z₁,ᵢ = 2 ∇φ†·∇χᵢ + φ† Δχᵢ` of Part I (6.19). -/
def commutatorSource (c : ℝ) (i : ℕ) (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  2 * ∑ j : Fin 2, (∂[j] (weightedStream c φ)) x * (∂[j] (localCutoff c i)) x +
    weightedStream c φ x * laplacian (localCutoff c i) x

/-- The potential source `Z₂,ᵢ = (a C_l²/r²) φ† χᵢ`, `a = 3/4`, of Part I (6.19). -/
def potentialSource (c : ℝ) (i : ℕ) (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  3 / 4 * c ^ 2 / radius c x ^ 2 * weightedStream c φ x * localCutoff c i x

/-- The hypotheses of Part I, Section 6.2: `φ` is a rescaled stream function of `ω` at the scale
`c > 0`, and `ω` is continuous, odd in `x` and zero on the closed upper half-plane outside the
disc of radius `S`, with `S ≥ 1` as in Part I, Definition 6.2. -/
structure IsSupportedRescaledStream (c S : ℝ) (ω φ : ℝ^2 → ℝ) : Prop where
  /-- The scale is positive. -/
  scale_pos : 0 < c
  /-- The support size is at least `1`. -/
  one_le : 1 ≤ S
  /-- `φ` is the rescaled stream function of `ω`. -/
  stream : IsRescaledStream c ω φ
  /-- The vorticity is continuous. -/
  continuous : Continuous ω
  /-- The vorticity is odd in `x` on the closed upper half-plane. -/
  odd : Boussinesq.BoundaryBlowup.IsTangentiallyOdd ω
  /-- The vorticity vanishes on the closed upper half-plane outside the disc of radius `S`. -/
  support : ∀ x : ℝ^2, 0 ≤ x 1 → S ≤ ‖x‖ → ω x = 0

/-! ### The radii and the cutoffs -/

variable {c : ℝ} {i : ℕ}

/-- The localization radius `Rᵢ` is positive when the scale `c` is positive. -/
theorem cutoffRadius_pos (hc : 0 < c) (i : ℕ) : 0 < cutoffRadius c i := by
  unfold cutoffRadius; positivity

/-- `R_{i+1} = Rᵢ / 4`. -/
theorem cutoffRadius_succ (c : ℝ) (i : ℕ) : cutoffRadius c (i + 1) = cutoffRadius c i / 4 := by
  unfold cutoffRadius
  rw [pow_succ]
  field_simp

/-- `C_l Rᵢ = 4^{-i}`. -/
theorem mul_cutoffRadius (hc : c ≠ 0) (i : ℕ) : c * cutoffRadius c i = (4 ^ i)⁻¹ := by
  unfold cutoffRadius
  field_simp

/-- Points with `|y| < 1/2` lie in `B(0, R₄)` when `c < 1/512`. -/
theorem norm_lt_cutoffRadius_four (hc : 0 < c) (hc512 : c < 1 / 512) {y : ℝ^2}
    (hy : ‖y‖ < 1 / 2) : ‖y‖ < cutoffRadius c 4 := by
  have h := mul_cutoffRadius hc.ne' 4
  have : 2 ≤ cutoffRadius c 4 := by
    by_contra hlt
    push Not at hlt
    have : c * cutoffRadius c 4 < 1 / 512 * 2 :=
      mul_lt_mul'' hc512 hlt hc.le (cutoffRadius_pos hc 4).le
    rw [h] at this
    norm_num at this
  linarith

/-- For `i ≥ 1`, `2 C_l Rᵢ ≤ 1/2`. -/
theorem two_mul_cutoffRadius_le (hc : 0 < c) (hi : 1 ≤ i) :
    2 * cutoffRadius c i ≤ 1 / (2 * c) := by
  have h4 : (4 : ℝ) ≤ 4 ^ i := by
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ i := pow_le_pow_right₀ (by norm_num) hi
  unfold cutoffRadius
  rw [div_eq_mul_inv, mul_inv, mul_inv]
  have hc' : 0 < c⁻¹ := inv_pos.mpr hc
  have : (4 ^ i : ℝ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) h4
  nlinarith

/-- For `c > 0` the localization radii decrease with the index: `R_j ≤ Rᵢ` for `i ≤ j`. -/
theorem cutoffRadius_anti (hc : 0 < c) {i j : ℕ} (hij : i ≤ j) :
    cutoffRadius c j ≤ cutoffRadius c i := by
  unfold cutoffRadius
  apply inv_anti₀ (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) hc.le

/-- The cutoff `χᵢ` is `C^k` for every `k`. -/
theorem contDiff_localCutoff (c : ℝ) (i k : ℕ) : ContDiff ℝ k (localCutoff c i) := by
  exact SobolevSpace.Approximation.contDiff_radialCutoff (n := 2) (cutoffRadius c i) (k := (k : ℕ∞))

/-- The cutoff `χᵢ` is nonnegative. -/
theorem localCutoff_nonneg (c : ℝ) (i : ℕ) (x : ℝ^2) : 0 ≤ localCutoff c i x :=
  SobolevSpace.Approximation.radialCutoff_nonneg _ _

/-- The cutoff `χᵢ` is at most one. -/
theorem localCutoff_le_one (c : ℝ) (i : ℕ) (x : ℝ^2) : localCutoff c i x ≤ 1 :=
  SobolevSpace.Approximation.radialCutoff_le_one _ _

/-- `χᵢ = 1` on the disc of radius `Rᵢ`. -/
theorem localCutoff_eq_one (hc : 0 < c) {x : ℝ^2} (hx : ‖x‖ ≤ cutoffRadius c i) :
    localCutoff c i x = 1 :=
  SobolevSpace.Approximation.radialCutoff_eq_one (cutoffRadius_pos hc i) hx

/-- `χᵢ = 0` outside the open disc of radius `2Rᵢ`. -/
theorem localCutoff_eq_zero (hc : 0 < c) {x : ℝ^2} (hx : 2 * cutoffRadius c i ≤ ‖x‖) :
    localCutoff c i x = 0 :=
  SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm (cutoffRadius_pos hc i) hx

/-- `χᵢ` is radial. -/
theorem localCutoff_eq_of_norm_eq (c : ℝ) (i : ℕ) {x y : ℝ^2} (h : ‖x‖ = ‖y‖) :
    localCutoff c i x = localCutoff c i y :=
  SobolevSpace.Approximation.radialCutoff_eq_of_norm_eq _ h

/-- `χᵢ = 0` on a neighbourhood of every point outside the closed disc of radius `2Rᵢ`. -/
theorem localCutoff_eventuallyEq_zero (hc : 0 < c) {x : ℝ^2}
    (hx : 2 * cutoffRadius c i < ‖x‖) : localCutoff c i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hopen : IsOpen {y : ℝ^2 | 2 * cutoffRadius c i < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact localCutoff_eq_zero hc hy.le

/-! ### Regularity away from the axis

All the localized quantities vanish outside the closed disc of radius `2Rᵢ ≤ 1/(2 C_l)` and are
built from `φ`, `r^{1/2}` and `r⁻²`, which are smooth enough on the disc of radius `1/C_l`, where
`r > 0`. -/

/-- On the disc of radius `1/C_l` the radius `r = 1 - C_l y` is positive. -/
theorem radius_pos_of_norm_lt (hc : 0 < c) {x : ℝ^2} (hx : ‖x‖ < 1 / c) : 0 < radius c x := by
  have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
  have : c * x 1 < 1 := by
    calc c * x 1 ≤ c * |x 1| := mul_le_mul_of_nonneg_left (le_abs_self _) hc.le
      _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_left h1 hc.le
      _ < c * (1 / c) := mul_lt_mul_of_pos_left hx hc
      _ = 1 := by field_simp
  unfold radius; linarith

/-- A function that is `Cᵏ` on an open set `U` and zero on an open set `V` with `U ∪ V = ℝ²` is
`Cᵏ`. -/
theorem contDiff_of_contDiffOn_of_eqOn_zero {k : WithTop ℕ∞} {f : ℝ^2 → ℝ} {U V : Set (ℝ^2)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hf : ContDiffOn ℝ k f U)
    (h0 : EqOn f 0 V) : ContDiff ℝ k f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hx : x ∈ U ∪ V := hUV ▸ mem_univ x
  rcases hx with hx | hx
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · have heq : f =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy ↦ h0 hy
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq heq

/-- The complement of the closed disc of radius `2Rᵢ`. -/
theorem isOpen_compl_closedBall_cutoff (c : ℝ) (i : ℕ) :
    IsOpen (closedBall (0 : ℝ^2) (2 * cutoffRadius c i))ᶜ :=
  isClosed_closedBall.isOpen_compl

/-- For `c > 0` and `i ≥ 1` the open disc of radius `1/c` and the complement of the closed disc of
radius `2Rᵢ` cover the plane, because `2Rᵢ ≤ 1/(2c)`. -/
theorem ball_union_compl_closedBall (hc : 0 < c) (hi : 1 ≤ i) :
    ball (0 : ℝ^2) (1 / c) ∪ (closedBall (0 : ℝ^2) (2 * cutoffRadius c i))ᶜ = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  by_cases hx : ‖x‖ < 1 / c
  · exact Or.inl (by simpa using hx)
  · refine Or.inr ?_
    have h2 := two_mul_cutoffRadius_le hc hi
    have hlt : 1 / (2 * c) < 1 / c := by
      rw [div_lt_div_iff₀ (by positivity) hc]; linarith
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    linarith [not_lt.mp hx]

/-- The integrating factor is smooth where `r > 0`. -/
theorem contDiffOn_integratingFactor (hc : 0 < c) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (integratingFactor c) (ball (0 : ℝ^2) (1 / c)) := by
  intro x hx
  have hr : 0 < radius c x := radius_pos_of_norm_lt hc (by simpa using hx)
  have hlin : ContDiffAt ℝ k (fun y : ℝ^2 ↦ 1 - c * y 1) x :=
    (contDiff_const.sub (contDiff_const.mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff)).contDiffAt
  exact (hlin.sqrt hr.ne').contDiffWithinAt

/-- `r⁻²` is smooth where `r > 0`. -/
theorem contDiffOn_inv_radius_sq (hc : 0 < c) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun x : ℝ^2 ↦ c ^ 2 / radius c x ^ 2) (ball (0 : ℝ^2) (1 / c)) := by
  intro x hx
  have hr : 0 < radius c x := radius_pos_of_norm_lt hc (by simpa using hx)
  have hlin : ContDiffAt ℝ k (fun y : ℝ^2 ↦ radius c y) x := by
    unfold radius
    exact (contDiff_const.sub (contDiff_const.mul
      (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff)).contDiffAt
  exact (contDiffAt_const.div (hlin.pow 2) (pow_ne_zero 2 hr.ne')).contDiffWithinAt

/-- `φ† = φ r^{1/2}` is `C²` where `r > 0`. -/
theorem contDiffOn_weightedStream (hc : 0 < c) {φ : ℝ^2 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiffOn ℝ 2 (weightedStream c φ) (ball (0 : ℝ^2) (1 / c)) :=
  hφ.contDiffOn.mul (contDiffOn_integratingFactor hc)

/-- The localized stream `φ† χᵢ` is `C²` on the plane for `i ≥ 1`. -/
theorem contDiff_localizedStream (hc : 0 < c) (hi : 1 ≤ i) {φ : ℝ^2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (fun x ↦ weightedStream c φ x * localCutoff c i x) := by
  refine contDiff_of_contDiffOn_of_eqOn_zero isOpen_ball (isOpen_compl_closedBall_cutoff c i)
    (ball_union_compl_closedBall hc hi)
    ((contDiffOn_weightedStream hc hφ).mul (contDiff_localCutoff c i 2).contDiffOn) ?_
  intro x hx
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
  simp [localCutoff_eq_zero hc hx.le]

/-- A `C²` function on the open disc of radius `1/C_l` has `C¹` partial derivatives there. -/
theorem contDiffOn_partialDeriv_of_contDiffOn {f : ℝ^2 → ℝ} {U : Set (ℝ^2)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (j : Fin 2) : ContDiffOn ℝ 1 (∂[j] f) U := by
  intro x hx
  exact ((hf.contDiffAt (hU.mem_nhds hx)).partialDeriv j (by norm_num)).contDiffWithinAt

/-- The weighted vorticity `Ω† = ω r^{3/2}` is continuous when `ω` is. -/
theorem continuous_weightedVorticity {ω : ℝ^2 → ℝ} (hω : Continuous ω) :
    Continuous (weightedVorticity c ω) := by
  unfold weightedVorticity integratingFactor radius
  fun_prop

/-- The localized vorticity `χᵢ Ω†` is continuous. -/
theorem continuous_localizedVorticity {ω : ℝ^2 → ℝ} (hω : Continuous ω) :
    Continuous (fun x ↦ localCutoff c i x * weightedVorticity c ω x) :=
  (contDiff_localCutoff c i 0).continuous.mul (continuous_weightedVorticity hω)

/-- The localized vorticity `χᵢ Ω†` has compact support. -/
theorem hasCompactSupport_localizedVorticity (hc : 0 < c) (ω : ℝ^2 → ℝ) :
    HasCompactSupport (fun x ↦ localCutoff c i x * weightedVorticity c ω x) :=
  (SobolevSpace.Approximation.radialCutoff_hasCompactSupport (cutoffRadius_pos hc i)).mul_right

/-- The commutator source `Z₁,ᵢ` vanishes off the annulus `Rᵢ ≤ |x| ≤ 2Rᵢ`. -/
theorem commutatorSource_eq_zero (hc : 0 < c) (φ : ℝ^2 → ℝ) {x : ℝ^2}
    (hx : ‖x‖ < cutoffRadius c i ∨ 2 * cutoffRadius c i < ‖x‖) :
    commutatorSource c i φ x = 0 := by
  have hR := cutoffRadius_pos hc i
  unfold commutatorSource localCutoff
  simp [SobolevSpace.Approximation.partialDeriv_radialCutoff_eq_zero _ hR hx,
    SobolevSpace.Approximation.laplacian_radialCutoff_eq_zero hR hx]

/-- The potential source `Z₂,ᵢ` vanishes outside the open disc of radius `2Rᵢ`. -/
theorem potentialSource_eq_zero (hc : 0 < c) (φ : ℝ^2 → ℝ) {x : ℝ^2}
    (hx : 2 * cutoffRadius c i ≤ ‖x‖) : potentialSource c i φ x = 0 := by
  unfold potentialSource
  simp [localCutoff_eq_zero hc hx]

/-- The commutator source `Z₁,ᵢ` is `C¹` for `i ≥ 1`. -/
theorem contDiff_commutatorSource (hc : 0 < c) (hi : 1 ≤ i) {φ : ℝ^2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (commutatorSource c i φ) := by
  refine contDiff_of_contDiffOn_of_eqOn_zero isOpen_ball (isOpen_compl_closedBall_cutoff c i)
    (ball_union_compl_closedBall hc hi) ?_ ?_
  · have hw := contDiffOn_weightedStream hc hφ
    have hχ : ContDiff ℝ 3 (localCutoff c i) := contDiff_localCutoff c i 3
    unfold commutatorSource
    refine (contDiffOn_const.mul (ContDiffOn.sum fun j _ ↦
      (contDiffOn_partialDeriv_of_contDiffOn isOpen_ball hw j).mul
        (hχ.partialDeriv j (by norm_num)).contDiffOn)).add
      ((hw.of_le (by norm_num)).mul ?_)
    exact (hχ.coordinate_laplacian (k := 1) (by norm_num)).contDiffOn
  · intro x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    exact commutatorSource_eq_zero hc φ (Or.inr hx)

/-- The commutator source has compact support. -/
theorem hasCompactSupport_commutatorSource (hc : 0 < c) (φ : ℝ^2 → ℝ) :
    HasCompactSupport (commutatorSource c i φ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) (2 * cutoffRadius c i)) ?_
  intro x hx
  simp only [mem_closedBall, dist_zero_right, not_le] at hx
  exact commutatorSource_eq_zero hc φ (Or.inr hx)

/-- The potential source `Z₂,ᵢ` is `C²` for `i ≥ 1`. -/
theorem contDiff_potentialSource (hc : 0 < c) (hi : 1 ≤ i) {φ : ℝ^2 → ℝ}
    (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 2 (potentialSource c i φ) := by
  refine contDiff_of_contDiffOn_of_eqOn_zero isOpen_ball (isOpen_compl_closedBall_cutoff c i)
    (ball_union_compl_closedBall hc hi) ?_ ?_
  · have hr := contDiffOn_inv_radius_sq (c := c) hc (k := 2)
    have : EqOn (potentialSource c i φ)
        (fun x ↦ 3 / 4 * (c ^ 2 / radius c x ^ 2) * weightedStream c φ x * localCutoff c i x)
        (ball (0 : ℝ^2) (1 / c)) := by
      intro x _
      unfold potentialSource
      ring
    refine ContDiffOn.congr ?_ this
    exact ((contDiffOn_const.mul hr).mul (contDiffOn_weightedStream hc hφ)).mul
      (contDiff_localCutoff c i 2).contDiffOn
  · intro x hx
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
    exact potentialSource_eq_zero hc φ hx.le

/-- The potential source has compact support. -/
theorem hasCompactSupport_potentialSource (hc : 0 < c) (φ : ℝ^2 → ℝ) :
    HasCompactSupport (potentialSource c i φ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) (2 * cutoffRadius c i)) ?_
  intro x hx
  simp only [mem_closedBall, dist_zero_right, not_le] at hx
  exact potentialSource_eq_zero hc φ hx.le

/-- The localized stream `φ† χᵢ` has compact support. -/
theorem hasCompactSupport_localizedStream (hc : 0 < c) (φ : ℝ^2 → ℝ) :
    HasCompactSupport (fun x ↦ weightedStream c φ x * localCutoff c i x) :=
  (SobolevSpace.Approximation.radialCutoff_hasCompactSupport (cutoffRadius_pos hc i)).mul_left

/-- The localized stream vanishes on the wall. -/
theorem localizedStream_boundary {ω φ : ℝ^2 → ℝ} (hφ : IsRescaledStream c ω φ) {x : ℝ^2}
    (hx : x 1 = 0) : weightedStream c φ x * localCutoff c i x = 0 := by
  simp [weightedStream, hφ.boundary x (Or.inl hx)]

/-! ### The localized equation -/

/-- The points of the open upper half-plane outside the rescaled cell lie outside the disc of
radius `1/C_l`. -/
private theorem le_norm_of_notMem_rescaledDomain {x : ℝ^2} (hx1 : 0 < x 1)
    (hx : x ∉ rescaledDomain c) : 1 / c ≤ ‖x‖ := by
  have h0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
  simp only [rescaledDomain, mem_ofPred_eq, not_and_or, not_lt] at hx
  rcases hx with hx | hx | hx
  · linarith
  · linarith
  · rw [abs_of_pos hx1] at h1; linarith

/-- **Part I (6.19).** On the open upper half-plane, for `i ≥ 1`,
`-Δ(φ† χᵢ) = χᵢ Ω† - Z₁,ᵢ - Z₂,ᵢ`. This is the localized equation: a Poisson equation for
`φ† χᵢ` whose source is the localized vorticity minus two error terms. Proof: inside the cell
the weighted equation (6.16) and the product rule for the Laplacian; outside the cell the point
is beyond the support of `χᵢ` and both sides vanish. -/
theorem neg_laplacian_localizedStream (hc : 0 < c) (hi : 1 ≤ i) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) {x : ℝ^2} (hx : 0 < x 1) :
    -laplacian (fun y ↦ weightedStream c φ y * localCutoff c i y) x =
      localCutoff c i x * weightedVorticity c ω x - commutatorSource c i φ x -
        potentialSource c i φ x := by
  have hR := cutoffRadius_pos hc i
  by_cases hD : x ∈ rescaledDomain c
  -- inside the cell: `-Δφ† = Ω† - (3/4)(C_l²/r²) φ†` by the elliptic equation of `φ`, and the
  -- product rule gives the two terms of the commutator source
  · have hr : 0 < radius c x := by
      have := hD.2.2
      unfold radius
      have : c * x 1 < c * (1 / c) := mul_lt_mul_of_pos_left this hc
      rw [mul_one_div_cancel hc.ne'] at this
      linarith
    have hwx : ContDiffAt ℝ 2 (weightedStream c φ) x :=
      hφ.contDiff.contDiffAt.mul (contDiffAt_integratingFactor hr)
    have hχ : ContDiffAt ℝ 2 (localCutoff c i) x := (contDiff_localCutoff c i 2).contDiffAt
    rw [laplacian_mul hwx hχ]
    have hdag := laplacian_mul_integratingFactor hφ.contDiff.contDiffAt hr
    have heq := hφ.equation x hD
    have hw : laplacian (weightedStream c φ) x =
        laplacian (fun y ↦ φ y * integratingFactor c y) x := rfl
    have hL : -laplacian (weightedStream c φ) x =
        weightedVorticity c ω x - 3 / 4 * (c ^ 2 / radius c x ^ 2) * weightedStream c φ x := by
      rw [hw, hdag, heq]
      unfold weightedVorticity weightedStream
      ring
    unfold commutatorSource potentialSource
    have : laplacian (weightedStream c φ) x =
        -(weightedVorticity c ω x - 3 / 4 * (c ^ 2 / radius c x ^ 2) * weightedStream c φ x) := by
      linarith
    rw [this]
    ring
  -- outside the cell `|x| ≥ 1/C_l > 2Rᵢ`, so the cutoff vanishes near `x` and both sides are zero
  · have hnorm := le_norm_of_notMem_rescaledDomain hx hD
    have h2 := two_mul_cutoffRadius_le hc hi
    have hlt : 2 * cutoffRadius c i < ‖x‖ := by
      have : 1 / (2 * c) < 1 / c := by
        rw [div_lt_div_iff₀ (by positivity) hc]; linarith
      linarith
    have hzero : (fun y ↦ weightedStream c φ y * localCutoff c i y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [localCutoff_eventuallyEq_zero hc hlt] with y hy
      simp [hy]
    rw [EuclideanLaplacian.laplacian_congr_nhds hzero, laplacian_const,
      commutatorSource_eq_zero hc φ (Or.inr hlt),
      potentialSource_eq_zero hc φ hlt.le, localCutoff_eq_zero hc hlt.le]
    ring

/-- **The representation (6.20).** For `i ≥ 1`, on the closed upper half-plane the localized
stream `φ† χᵢ` is the half-plane Green potential of `χᵢ Ω† - Z₁,ᵢ - Z₂,ᵢ`. Every estimate of
Section 6.2 starts from this formula. Proof: `φ† χᵢ` is `C²`, compactly supported and zero on the
wall, so it is the Green potential of minus its Laplacian, which (6.19) computes. -/
theorem localizedStream_eqOn_greenPotential (hc : 0 < c) (hi : 1 ≤ i) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) :
    EqOn (fun x ↦ weightedStream c φ x * localCutoff c i x)
      (halfSpaceGreenPotential fun y ↦
        localCutoff c i y * weightedVorticity c ω y - commutatorSource c i φ y -
          potentialSource c i φ y)
      (closure (HalfSpace.upper 2)) := by
  have hrep := eqOn_halfSpaceGreenPotential_neg_laplacian (contDiff_localizedStream hc hi
    hφ.contDiff) (hasCompactSupport_localizedStream hc φ)
    (fun x hx ↦ localizedStream_boundary hφ hx)
  have hcongr : (halfSpaceGreenPotential fun y ↦
      -laplacian (fun z ↦ weightedStream c φ z * localCutoff c i z) y) =
      halfSpaceGreenPotential fun y ↦
        localCutoff c i y * weightedVorticity c ω y - commutatorSource c i φ y -
          potentialSource c i φ y :=
    halfSpaceGreenPotential_congr fun y hy ↦ neg_laplacian_localizedStream hc hi hφ hy
  intro x hx
  rw [← hcongr]
  exact (hrep hx).symm

/-- The Green potential of a continuous compact source is differentiable. -/
theorem differentiable_halfSpaceGreenPotential {f : ℝ^2 → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : Differentiable ℝ (halfSpaceGreenPotential f) :=
  (contDiff_one_halfSpaceGreenPotential hf hfc).differentiable one_ne_zero

/-- Linearity: on the closed upper half-plane, `φ† χᵢ = G[χᵢ Ω†] - G[Z₁,ᵢ] - G[Z₂,ᵢ]`. -/
theorem localizedStream_eqOn_sub (hc : 0 < c) (hi : 1 ≤ i) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) (hω : Continuous ω) :
    EqOn (fun x ↦ weightedStream c φ x * localCutoff c i x)
      (fun x ↦ halfSpaceGreenPotential (fun y ↦ localCutoff c i y * weightedVorticity c ω y) x -
        halfSpaceGreenPotential (commutatorSource c i φ) x -
        halfSpaceGreenPotential (potentialSource c i φ) x)
      (closure (HalfSpace.upper 2)) := by
  intro x hx
  rw [localizedStream_eqOn_greenPotential hc hi hφ hx]
  have h1 := hasIntegrableHalfSpaceGreenPotential_of_continuous
    (continuous_localizedVorticity (c := c) (i := i) hω) (hasCompactSupport_localizedVorticity hc ω)
  have h2 := hasIntegrableHalfSpaceGreenPotential_of_continuous
    (contDiff_commutatorSource hc hi hφ.contDiff).continuous
    (hasCompactSupport_commutatorSource (i := i) hc φ)
  have h3 := hasIntegrableHalfSpaceGreenPotential_of_continuous
    (contDiff_potentialSource hc hi hφ.contDiff).continuous
    (hasCompactSupport_potentialSource (i := i) hc φ)
  rw [halfSpaceGreenPotential_sub (h1.sub h2) h3, halfSpaceGreenPotential_sub h1 h2]

/-- Two functions differentiable at a point of the closed upper half-plane that agree on the
closed half-plane have the same derivative there. -/
theorem fderiv_eq_of_eqOn_closure_upper {f g : ℝ^2 → ℝ} {x : ℝ^2}
    (hfg : EqOn f g (closure (HalfSpace.upper 2))) (hx : 0 ≤ x 1) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : fderiv ℝ f x = fderiv ℝ g x := by
  rw [closure_upper_two] at hfg
  have hconv : Convex ℝ {y : ℝ^2 | 0 ≤ y 1} :=
    convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).isLinear 0
  have hint : (interior {y : ℝ^2 | 0 ≤ y 1}).Nonempty := by
    refine ⟨EuclideanSpace.single 1 1, ?_⟩
    have hopen : IsOpen {y : ℝ^2 | 0 < y 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
    have hpos : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : ℝ^2) ∈ {y : ℝ^2 | 0 < y 1} := by
      simp
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (hopen.mem_nhds hpos) fun y (hy : 0 < y 1) ↦ hy.le)
  have hU := uniqueDiffOn_convex hconv hint x hx
  have h1 : HasFDerivWithinAt g (fderiv ℝ f x) {y : ℝ^2 | 0 ≤ y 1} x :=
    hf.hasFDerivAt.hasFDerivWithinAt.congr (fun y hy ↦ (hfg hy).symm) (hfg hx).symm
  exact hU.eq h1 hg.hasFDerivAt.hasFDerivWithinAt

/-- **The gradient representation.** For `i ≥ 1` and `x` in the closed upper half-plane with
`|x| < Rᵢ`, `∇φ†(x) = ∇G[χᵢ Ω†](x) - ∇G[Z₁,ᵢ](x) - ∇G[Z₂,ᵢ](x)`. -/
theorem fderiv_weightedStream_eq (hc : 0 < c) (hi : 1 ≤ i) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) (hω : Continuous ω) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hxR : ‖x‖ < cutoffRadius c i) :
    fderiv ℝ (weightedStream c φ) x =
      fderiv ℝ (halfSpaceGreenPotential fun y ↦ localCutoff c i y * weightedVorticity c ω y) x -
        fderiv ℝ (halfSpaceGreenPotential (commutatorSource c i φ)) x -
        fderiv ℝ (halfSpaceGreenPotential (potentialSource c i φ)) x := by
  have hR := cutoffRadius_pos hc i
  have hloc : weightedStream c φ =ᶠ[𝓝 x] fun y ↦ weightedStream c φ y * localCutoff c i y := by
    have hopen : IsOpen (ball (0 : ℝ^2) (cutoffRadius c i)) := isOpen_ball
    filter_upwards [hopen.mem_nhds (by simpa using hxR)] with y hy
    rw [localCutoff_eq_one hc (by simpa using (le_of_lt (mem_ball_zero_iff.mp hy)))]
    ring
  rw [hloc.fderiv_eq]
  have hG1 := differentiable_halfSpaceGreenPotential
    (continuous_localizedVorticity (c := c) (i := i) hω) (hasCompactSupport_localizedVorticity hc ω)
  have hG2 := differentiable_halfSpaceGreenPotential
    (contDiff_commutatorSource hc hi hφ.contDiff).continuous
    (hasCompactSupport_commutatorSource (i := i) hc φ)
  have hG3 := differentiable_halfSpaceGreenPotential
    (contDiff_potentialSource hc hi hφ.contDiff).continuous
    (hasCompactSupport_potentialSource (i := i) hc φ)
  rw [fderiv_eq_of_eqOn_closure_upper (localizedStream_eqOn_sub hc hi hφ hω) hx
    ((contDiff_localizedStream hc hi hφ.contDiff).differentiable (by norm_num) x)
    (((hG1 x).sub (hG2 x)).sub (hG3 x))]
  exact (((hG1 x).hasFDerivAt.sub (hG2 x).hasFDerivAt).sub (hG3 x).hasFDerivAt).fderiv

/-! ### Parity -/

local notation "𝐑" => PDE.Common.coordinateReflection

/-- The integrating factor `r^{1/2}` is even in `x`: the reflection of the first coordinate does not
change it. -/
theorem integratingFactor_coordinateReflection_zero (c : ℝ) (x : ℝ^2) :
    integratingFactor c (𝐑 0 x) = integratingFactor c x := by
  unfold integratingFactor
  rw [radius_coordinateReflection]

/-- The cutoff `χᵢ` does not change under the reflection of either coordinate, because it depends on
`|x|` only. -/
theorem localCutoff_coordinateReflection (c : ℝ) (i : ℕ) (k : Fin 2) (x : ℝ^2) :
    localCutoff c i (𝐑 k x) = localCutoff c i x :=
  localCutoff_eq_of_norm_eq c i (PDE.Common.norm_coordinateReflection k x)

/-- `φ†` is odd in `x` on the closed upper half-plane. -/
theorem weightedStream_coordinateReflection {ω φ : ℝ^2 → ℝ} (hφ : IsRescaledStream c ω φ)
    {x : ℝ^2} (hx : 0 ≤ x 1) : weightedStream c φ (𝐑 0 x) = -weightedStream c φ x := by
  unfold weightedStream
  rw [hφ.odd x hx, integratingFactor_coordinateReflection_zero]
  ring

/-- `Ω†` is odd in `x` on the closed upper half-plane. -/
theorem weightedVorticity_coordinateReflection {ω : ℝ^2 → ℝ}
    (hω : Boussinesq.BoundaryBlowup.IsTangentiallyOdd ω) {x : ℝ^2} (hx : 0 ≤ x 1) :
    weightedVorticity c ω (𝐑 0 x) = -weightedVorticity c ω x := by
  unfold weightedVorticity
  rw [hω x hx, integratingFactor_coordinateReflection_zero, radius_coordinateReflection]
  ring

/-- The localized vorticity `χᵢ Ω†` is odd in `x` on the closed upper half-plane. -/
theorem localizedVorticity_coordinateReflection {ω : ℝ^2 → ℝ}
    (hω : Boussinesq.BoundaryBlowup.IsTangentiallyOdd ω) {x : ℝ^2} (hx : 0 ≤ x 1) :
    localCutoff c i (𝐑 0 x) * weightedVorticity c ω (𝐑 0 x) =
      -(localCutoff c i x * weightedVorticity c ω x) := by
  rw [localCutoff_coordinateReflection, weightedVorticity_coordinateReflection hω hx]
  ring

/-- The potential source `Z₂,ᵢ` is odd in `x` on the closed upper half-plane. -/
theorem potentialSource_coordinateReflection {ω φ : ℝ^2 → ℝ} (hφ : IsRescaledStream c ω φ)
    {x : ℝ^2} (hx : 0 ≤ x 1) : potentialSource c i φ (𝐑 0 x) = -potentialSource c i φ x := by
  unfold potentialSource
  rw [radius_coordinateReflection, weightedStream_coordinateReflection hφ hx,
    localCutoff_coordinateReflection]
  ring

/-- The tangential and normal derivatives of `φ†` are even and odd in `x` on the open upper
half-plane within the disc of radius `1/C_l`. -/
theorem partialDeriv_weightedStream_coordinateReflection (hc : 0 < c) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) {x : ℝ^2} (hx : 0 < x 1) (hxc : ‖x‖ < 1 / c) (j : Fin 2) :
    (∂[j] (weightedStream c φ)) (𝐑 0 x) =
      (if j = 0 then 1 else -1) * (∂[j] (weightedStream c φ)) x := by
  have hRx : ‖𝐑 0 x‖ < 1 / c := by rwa [PDE.Common.norm_coordinateReflection]
  have hdiff : DifferentiableAt ℝ (weightedStream c φ) (𝐑 0 x) :=
    ((contDiffOn_weightedStream hc hφ.contDiff).contDiffAt
      (isOpen_ball.mem_nhds (by simpa using hRx))).differentiableAt (by norm_num)
  have hloc : (fun y ↦ weightedStream c φ (𝐑 0 y)) =ᶠ[𝓝 x] -weightedStream c φ := by
    have hopen : IsOpen {y : ℝ^2 | 0 < y 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).continuous
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [Pi.neg_apply]
    exact weightedStream_coordinateReflection hφ (le_of_lt hy)
  have hneg : ∀ j : Fin 2, (∂[j] (fun y ↦ weightedStream c φ (𝐑 0 y))) x =
      -(∂[j] (weightedStream c φ)) x := fun j ↦ by
    rw [partialDeriv_congr_nhds j hloc, partialDeriv_neg]
  by_cases hj : j = 0
  · subst hj
    have h := PDE.Common.partialDeriv_comp_coordinateReflection_same 0 (weightedStream c φ) x hdiff
    rw [hneg 0] at h
    simp only [↓reduceIte, one_mul]
    linarith
  · have hj1 : j = 1 := by omega
    subst hj1
    have h := PDE.Common.partialDeriv_comp_coordinateReflection_of_ne 0 1 (by decide)
      (weightedStream c φ) x hdiff
    rw [hneg 1] at h
    simp only [one_ne_zero, ↓reduceIte, neg_mul, one_mul]
    linarith

/-- The commutator source `Z₁,ᵢ` is odd in `x` on the open upper half-plane. -/
theorem commutatorSource_coordinateReflection (hc : 0 < c) (hi : 1 ≤ i) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) {x : ℝ^2} (hx : 0 < x 1) :
    commutatorSource c i φ (𝐑 0 x) = -commutatorSource c i φ x := by
  by_cases hxc : ‖x‖ < 1 / c
  · have heven : PDE.Common.IsEvenUnderCoordinateReflection (0 : Fin 2) (localCutoff c i) :=
      fun y ↦ localCutoff_coordinateReflection c i 0 y
    have hχ1 : ContDiff ℝ 1 (localCutoff c i) := contDiff_localCutoff c i 1
    have hd0 : (∂[(0 : Fin 2)] (localCutoff c i)) (𝐑 0 x) = -(∂[(0 : Fin 2)] (localCutoff c i)) x :=
      heven.partialDeriv_same hχ1 x
    have hd1 : (∂[(1 : Fin 2)] (localCutoff c i)) (𝐑 0 x) = (∂[(1 : Fin 2)] (localCutoff c i)) x :=
      heven.partialDeriv_of_ne (j := 1) (by decide) hχ1 x
    have hlap : laplacian (localCutoff c i) (𝐑 0 x) = laplacian (localCutoff c i) x := by
      have h := PDE.Common.laplacian_comp_coordinateReflection 0 (localCutoff c i) x
        (contDiff_localCutoff c i 2)
      have hfun : (fun y ↦ localCutoff c i (𝐑 0 y)) = localCutoff c i :=
        funext fun y ↦ localCutoff_coordinateReflection c i 0 y
      rw [hfun] at h
      exact h.symm
    unfold commutatorSource
    simp only [Fin.sum_univ_two]
    rw [partialDeriv_weightedStream_coordinateReflection hc hφ hx hxc 0,
      partialDeriv_weightedStream_coordinateReflection hc hφ hx hxc 1, hd0, hd1, hlap,
      weightedStream_coordinateReflection hφ hx.le]
    simp only [↓reduceIte, one_ne_zero]
    ring
  · have h2 := two_mul_cutoffRadius_le hc hi
    have hlt : 2 * cutoffRadius c i < ‖x‖ := by
      have : 1 / (2 * c) < 1 / c := by
        rw [div_lt_div_iff₀ (by positivity) hc]; linarith
      linarith [not_lt.mp hxc]
    rw [commutatorSource_eq_zero hc φ (Or.inr hlt), commutatorSource_eq_zero hc φ
      (Or.inr (by rwa [PDE.Common.norm_coordinateReflection])), neg_zero]

/-- Where `C_l S < 4^{-i}`, the support radius is below `Rᵢ`. -/
theorem lt_cutoffRadius_of_mul_lt (hc : 0 < c) {S : ℝ} (h : c * S < (4 ^ i)⁻¹) :
    S < cutoffRadius c i := by
  unfold cutoffRadius
  rw [mul_inv, lt_mul_inv_iff₀' hc]
  linarith [mul_comm c S]

/-- If `S ≤ Rᵢ`, the localized vorticity `χᵢ Ω†` and `Ω†` agree on the closed upper half-plane,
so they have the same Green potential. -/
theorem localizedVorticity_eq {S : ℝ} {ω φ : ℝ^2 → ℝ} (hS : IsSupportedRescaledStream c S ω φ)
    (hSR : S ≤ cutoffRadius c i) {x : ℝ^2} (hx : 0 ≤ x 1) :
    localCutoff c i x * weightedVorticity c ω x = weightedVorticity c ω x := by
  by_cases hxR : ‖x‖ ≤ cutoffRadius c i
  · rw [localCutoff_eq_one hS.scale_pos hxR, one_mul]
  · have : ω x = 0 := hS.support x hx (by linarith [not_le.mp hxR])
    simp [weightedVorticity, this]

/-- If `S ≤ Rᵢ`, `G[Ω†] = G[χᵢ Ω†]`. -/
theorem halfSpaceGreenPotential_weightedVorticity_eq {S : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hSR : S ≤ cutoffRadius c i) :
    halfSpaceGreenPotential (weightedVorticity c ω) =
      halfSpaceGreenPotential (fun y ↦ localCutoff c i y * weightedVorticity c ω y) :=
  halfSpaceGreenPotential_congr fun _ hy ↦ (localizedVorticity_eq hS hSR (le_of_lt hy)).symm

/-! ### Bounds away from the support (Lemma 6.4 in weighted form) -/

/-- On the closed upper half-plane `0 ≤ r^{1/2} ≤ 1`, so `|φ†| ≤ |φ|`. -/
theorem abs_weightedStream_le_abs (φ : ℝ^2 → ℝ) {x : ℝ^2} (hc : 0 ≤ c) (hx : 0 ≤ x 1) :
    |weightedStream c φ x| ≤ |φ x| := by
  unfold weightedStream integratingFactor
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : Real.sqrt (radius c x) ≤ 1 := by
    rw [Real.sqrt_le_one]
    unfold radius
    nlinarith
  nlinarith [abs_nonneg (φ x)]

/-- The weighted vorticity bound controls `|ω| (1 + |y|^β)` on the closed rescaled cell, as
needed by Lemma 6.4: `|ω(y)| (1 + |y|^β) ≤ 4M`. -/
theorem abs_mul_one_add_rpow_le {S α β M : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hcS : c * S < 1 / 4) (hα : 0 ≤ α) (hβ : 0 < β)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M) :
    ∀ ⦃y : ℝ^2⦄, y ∈ closedRescaledCell c → |ω y| * (1 + ‖y‖ ^ β) ≤ 4 * M := by
  have hc := hS.scale_pos
  have hM0 : 0 ≤ M := IncompressibleFlow.nonneg_of_weighted_le hM
  have hopen : ∀ y : ℝ^2, 0 < y 1 → |ω y| * (1 + ‖y‖ ^ β) ≤ 4 * M := by
    intro y hy
    by_cases hyS : S ≤ ‖y‖
    · rw [hS.support y hy.le hyS, abs_zero, zero_mul]; linarith
    · have hyS' : ‖y‖ < S := not_le.mp hyS
      have hpos : 0 < ‖y‖ := by
        have : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
        rw [abs_of_pos hy] at this; linarith
      have hr : 3 / 4 ≤ radius c y := by
        have h1 : y 1 ≤ ‖y‖ := by
          have : |y 1| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y 1
          linarith [le_abs_self (y 1)]
        unfold radius
        nlinarith
      have hq : 1 / 2 ≤ radius c y * integratingFactor c y := by
        unfold integratingFactor
        have hs : Real.sqrt (3 / 4) ≤ Real.sqrt (radius c y) := Real.sqrt_le_sqrt hr
        have h34 : (2 / 3 : ℝ) ≤ Real.sqrt (3 / 4) := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        nlinarith
      have hω : |ω y| ≤ 2 * |weightedVorticity c ω y| := by
        unfold weightedVorticity
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < radius c y * integratingFactor c y)]
        nlinarith [abs_nonneg (ω y)]
      have hw : 1 + ‖y‖ ^ β ≤ 2 * (‖y‖ ^ (-α) + ‖y‖ ^ β) := by
        rcases le_total ‖y‖ 1 with h1 | h1
        · have : 1 ≤ ‖y‖ ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos h1
            (by linarith)
          nlinarith [Real.rpow_nonneg (norm_nonneg y) β]
        · have : 1 ≤ ‖y‖ ^ β := Real.one_le_rpow h1 hβ.le
          nlinarith [Real.rpow_nonneg (norm_nonneg y) (-α)]
      calc |ω y| * (1 + ‖y‖ ^ β) ≤ (2 * |weightedVorticity c ω y|) *
            (2 * (‖y‖ ^ (-α) + ‖y‖ ^ β)) := by
            apply mul_le_mul hω hw (by positivity) (by positivity)
        _ = 4 * (|weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β)) := by ring
        _ ≤ 4 * M := by linarith [hM y hy]
  have hclosed : IsClosed {y : ℝ^2 | |ω y| * (1 + ‖y‖ ^ β) ≤ 4 * M} := by
    apply isClosed_le _ continuous_const
    exact (hS.continuous.abs).mul (continuous_const.add
      (continuous_norm.rpow_const fun _ ↦ Or.inr hβ.le))
  intro y hy
  have hsub : closure (HalfSpace.upper 2) ⊆ {y : ℝ^2 | |ω y| * (1 + ‖y‖ ^ β) ≤ 4 * M} :=
    closure_minimal (fun y hy ↦ hopen y hy) hclosed
  rw [closure_upper_two] at hsub
  exact hsub hy.2.1

/-- **Part I, Lemma 6.4 in weighted form.** If `|Ω†(y)| (|y|^{-α} + |y|^β) ≤ M` on the open upper
half-plane, `0 < β < 1` and `C_l S < 1/4`, then for `x` in the closed upper half-plane with
`2S < |x| ≤ 1/(2C_l)`, `|φ†(x)| ≤ 48π M (1 + |log(C_l |x|)|) S^{2-β}`. -/
theorem abs_weightedStream_le_far {S α β M : ℝ} {ω φ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hcS : c * S < 1 / 4) (hα : 0 ≤ α) (hβ : 0 < β)
    (hβ1 : β < 1)
    (hM : ∀ y : ℝ^2, 0 < y 1 → |weightedVorticity c ω y| * (‖y‖ ^ (-α) + ‖y‖ ^ β) ≤ M)
    {x : ℝ^2} (hx : 0 ≤ x 1) (hxS : 2 * S < ‖x‖) (hxc : ‖x‖ ≤ 1 / (2 * c)) :
    |weightedStream c φ x| ≤ 48 * Real.pi * M * (1 + |Real.log (c * ‖x‖)|) * S ^ (2 - β) := by
  have hc := hS.scale_pos
  have h0 : |x 0| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 1
  have hhalf : 1 / (2 * c) ≤ 1 / c := by
    rw [div_le_div_iff₀ (by positivity) hc]; linarith
  have hcell : x ∈ closedRescaledCell c :=
    ⟨by linarith, hx, by linarith [le_abs_self (x 1)]⟩
  have hr : 1 / 4 < 1 - c * x 1 := by
    have : c * x 1 ≤ c * (1 / (2 * c)) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (x 1)]) hc.le
    have h2 : c * (1 / (2 * c)) = 1 / 2 := by field_simp
    linarith
  have hlemma := abs_rescaledStream_le hc hS.stream hS.continuous.continuousOn
    (by linarith [hS.one_le] : 0 < S) hcS hβ1
    (fun y hy hyS ↦ hS.support y hy.2.1 hyS.le) (abs_mul_one_add_rpow_le hS hcS hα hβ hM)
    hcell hxS hr
  calc |weightedStream c φ x| ≤ |φ x| := abs_weightedStream_le_abs φ hc.le hx
    _ ≤ 12 * Real.pi * (4 * M) * (1 + |Real.log (c * ‖x‖)|) * S ^ (2 - β) := hlemma
    _ = 48 * Real.pi * M * (1 + |Real.log (c * ‖x‖)|) * S ^ (2 - β) := by ring

/-! ### Two elementary tools -/

/-- **Absorption.** If a bound `v ≤ B w` on `K` with any `B ≥ 0` improves to `v ≤ (a + b B) w`
with `b ≤ 1/2`, and some `B₀` works, then `v ≤ 2a w` on `K`. -/
theorem forall_le_two_mul_of_absorb {X : Type*} {K : Set X} {v w : X → ℝ} {a b B₀ : ℝ}
    (ha : 0 ≤ a) (hb1 : b ≤ 1 / 2) (hw : ∀ y ∈ K, 0 ≤ w y) (hB₀ : 0 ≤ B₀)
    (h₀ : ∀ y ∈ K, v y ≤ B₀ * w y)
    (hstep : ∀ B, 0 ≤ B → (∀ y ∈ K, v y ≤ B * w y) → ∀ y ∈ K, v y ≤ (a + b * B) * w y) :
    ∀ y ∈ K, v y ≤ 2 * a * w y := by
  have hn : ∀ n : ℕ, ∀ y ∈ K, v y ≤ (2 * a + B₀ / 2 ^ n) * w y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      calc v y ≤ B₀ * w y := h₀ y hy
        _ ≤ (2 * a + B₀ / 2 ^ 0) * w y := by
          apply mul_le_mul_of_nonneg_right _ (hw y hy); simp; linarith
    | succ n ih =>
      intro y hy
      have hB : 0 ≤ 2 * a + B₀ / 2 ^ n := by positivity
      calc v y ≤ (a + b * (2 * a + B₀ / 2 ^ n)) * w y := hstep _ hB ih y hy
        _ ≤ (2 * a + B₀ / 2 ^ (n + 1)) * w y := by
          apply mul_le_mul_of_nonneg_right _ (hw y hy)
          have : b * (2 * a + B₀ / 2 ^ n) ≤ 1 / 2 * (2 * a + B₀ / 2 ^ n) :=
            mul_le_mul_of_nonneg_right hb1 hB
          rw [pow_succ]
          have h2 : B₀ / (2 ^ n * 2) = 1 / 2 * (B₀ / 2 ^ n) := by field_simp
          linarith
  intro y hy
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (2 * a + B₀ / 2 ^ n) * w y) Filter.atTop
      (𝓝 ((2 * a + 0) * w y)) := by
    apply Filter.Tendsto.mul_const
    apply tendsto_const_nhds.add
    have := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    exact tendsto_const_nhds.div_atTop this
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun n ↦ hn n y hy

/-- **Mean value on the closed half-disc.** If `ψ(0) = 0`, `ψ` is differentiable on the closed
upper half-disc of radius `ρ` and `‖Dψ‖ ≤ B` there, then `|ψ(x)| ≤ B |x|` there. -/
theorem abs_le_of_norm_fderiv_le_halfDisc {ψ : ℝ^2 → ℝ} {ρ B : ℝ}
    (hψ : ∀ z ∈ closedBall (0 : ℝ^2) ρ ∩ {z | 0 ≤ z 1}, DifferentiableAt ℝ ψ z) (h0 : ψ 0 = 0)
    (hB : ∀ z ∈ closedBall (0 : ℝ^2) ρ ∩ {z | 0 ≤ z 1}, ‖fderiv ℝ ψ z‖ ≤ B) {x : ℝ^2}
    (hx : x ∈ closedBall (0 : ℝ^2) ρ ∩ {z | 0 ≤ z 1}) : |ψ x| ≤ B * ‖x‖ := by
  have hconv : Convex ℝ (closedBall (0 : ℝ^2) ρ ∩ {z | 0 ≤ z 1}) :=
    (convex_closedBall _ _).inter
      (convex_halfSpace_ge (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).isLinear 0)
  have h0mem : (0 : ℝ^2) ∈ closedBall (0 : ℝ^2) ρ ∩ {z | 0 ≤ z 1} := by
    refine ⟨?_, by simp⟩
    have := hx.1
    simp only [mem_closedBall, dist_zero_right] at this ⊢
    exact (norm_nonneg x).trans this |>.trans' (by simp)
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le hψ hB h0mem hx
  rwa [h0, sub_zero, sub_zero, Real.norm_eq_abs] at h

/-! ### The weighted stream near the origin -/

/-- `φ†` is `C²` near every point of the disc of radius `1/C_l`. -/
theorem contDiffAt_weightedStream (hc : 0 < c) {φ : ℝ^2 → ℝ} (hφ : ContDiff ℝ 2 φ) {x : ℝ^2}
    (hx : ‖x‖ < 1 / c) : ContDiffAt ℝ 2 (weightedStream c φ) x :=
  (contDiffOn_weightedStream hc hφ).contDiffAt (isOpen_ball.mem_nhds (by simpa using hx))

/-- `φ†(0) = 0`. -/
theorem weightedStream_zero {ω φ : ℝ^2 → ℝ} (hφ : IsRescaledStream c ω φ) :
    weightedStream c φ 0 = 0 := by
  simp [weightedStream, hφ.boundary 0 (Or.inl (by simp))]

/-- `t ↦ min(t, t^{1-β})` is monotone on `t ≥ 0` for `β ≤ 1`. -/
theorem min_rpow_le_min_rpow {s t β : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hβ1 : β ≤ 1) :
    min s (s ^ (1 - β)) ≤ min t (t ^ (1 - β)) :=
  min_le_min hst (Real.rpow_le_rpow hs hst (by linarith))

/-- **The integrated bound.** If `‖∇φ†(z)‖ ≤ B min(|z|, |z|^{1-β})` on the closed upper half-disc
of radius `ρ < 1/C_l`, then `|φ†(x)| ≤ B min(|x|², |x|^{2-β})` there. -/
theorem abs_weightedStream_le_of_norm_fderiv_le (hc : 0 < c) {ω φ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) {β B ρ : ℝ} (hβ1 : β ≤ 1) (hB : 0 ≤ B) (hρ : ρ < 1 / c)
    (hgrad : ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ ρ →
      ‖fderiv ℝ (weightedStream c φ) x‖ ≤ B * min ‖x‖ (‖x‖ ^ (1 - β)))
    {x : ℝ^2} (hx : 0 ≤ x 1) (hxρ : ‖x‖ ≤ ρ) :
    |weightedStream c φ x| ≤ B * min (‖x‖ ^ 2) (‖x‖ ^ (2 - β)) := by
  have hmem : x ∈ closedBall (0 : ℝ^2) ‖x‖ ∩ {z | 0 ≤ z 1} := ⟨by simp, hx⟩
  have h := abs_le_of_norm_fderiv_le_halfDisc (ψ := weightedStream c φ) (ρ := ‖x‖)
    (B := B * min ‖x‖ (‖x‖ ^ (1 - β)))
    (fun z hz ↦ (contDiffAt_weightedStream hc hφ.contDiff (by
      have := hz.1; simp only [mem_closedBall, dist_zero_right] at this; linarith)).differentiableAt
        (by norm_num))
    (weightedStream_zero hφ)
    (fun z hz ↦ by
      have hz1 : ‖z‖ ≤ ‖x‖ := by simpa using hz.1
      refine (hgrad z hz.2 (hz1.trans hxρ)).trans ?_
      exact mul_le_mul_of_nonneg_left (min_rpow_le_min_rpow (norm_nonneg _) hz1 hβ1) hB) hmem
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc, min_mul_of_nonneg _ _ (norm_nonneg x)]
  congr 2
  · ring
  · rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [show (2 : ℝ) - β = (1 - β) + 1 by ring, Real.rpow_add_one hpos.ne']

end Euler.BoundaryBlowup
