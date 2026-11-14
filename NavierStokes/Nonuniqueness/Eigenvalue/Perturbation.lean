/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.ExactProfile
public import NavierStokes.Nonuniqueness.Eigenvalue.OddFields
public import PDE.Fluid.NavierStokes.Nonuniqueness.EigenPerturbation

/-!
# The perturbation of the linearization by the exact correction

The exact profile is `Ũ = Ū + U₁ + U₂`, with the `H¹` part `U₁` in the ball of radii `r₀`, `r₁`
and the finite-rank part `U₂` bounded pointwise by `G^U_∞ r₀` (Proposition 1, conditional on a
split of the correction). The weak linearization at `Ũ` differs from the one at `Ū` by the
perturbation form `C(v, w) = b(U₁ + U₂, v, w) - b(v, w, U₁ + U₂)` of the convection trilinear form
(`eigenPerturbation`), read on the odd energy space (`exactPerturbation`).

In the energy norm `‖h‖² = ‖∇h‖² + c ‖h‖²`, `c = 493/1000`, Ladyzhenskaya's inequality bounds the
share of `U₁` by `(3/5) (c r₀² + r₁²)^{1/2}` (with `s = √c`, `t = 6/5`, `t² s ≥ 1`), and the
pointwise bound bounds the share of `U₂` by `c^{-1/2} G^U_∞ r₀`. Together they are at most the
frozen `ε = 93/2500000` (`abs_exactPerturbation_le`), which is the perturbation hypothesis of the
finite-rank determinant criterion.

## Implementation notes

The paper bounds `⟨v · ∇U₁, v⟩` with the Sobolev constant `K₄` of Lemma 6 and `⟨v · ∇U₂, v⟩` with
`‖∇U₂‖_{L∞}`, before equation (4.31). The determinant criterion needs the norm of the whole form
`C`, both trilinear terms and off the diagonal, so we bound the share of `U₁` with Ladyzhenskaya's
inequality and that of `U₂` with its pointwise bound.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v2](https://arxiv.org/abs/2509.25116v2).
  The bound (4.7) for `U = U₁ + U₂`, as sharpened before equation (4.31).
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open scoped ENNReal Sobolev RealInnerProductSpace ContDiff

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar NavierStokes.Stationary NavierStokes.Nonuniqueness

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable (T : DilationTestSpace 3)

/-- The inclusion of the energy space `‖∇h‖² + c ‖h‖²`, `c = 493/1000`, of a dilation test space
into the whole-space velocity space. -/
def oddInclusion : T.weighted Frozen.energyWeight →L[ℝ] H :=
  T.space.subtypeL.comp (T.weightedEquiv energyWeight_pos).symm.toContinuousLinearMap

/-- The inclusion is the coercion of the inverse of the weighted identification. -/
theorem oddInclusion_apply (h : T.weighted Frozen.energyWeight) :
    oddInclusion T h = (((T.weightedEquiv energyWeight_pos).symm h : T.space) : H) :=
  rfl

/-- The energy norm of the inclusion: `c ‖h‖²_{L²} + ‖∇h‖² = ‖h‖²`. -/
theorem norm_oddInclusion_sq (h : T.weighted Frozen.energyWeight) :
    (Frozen.energyWeight : ℝ) * ‖massCLM (oddInclusion T h)‖ ^ 2 +
        ‖gradientCLM (oddInclusion T h)‖ ^ 2 = ‖h‖ ^ 2 := by
  have hn := T.norm_weightedEquiv_sq energyWeight_pos
    ((T.weightedEquiv energyWeight_pos).symm h)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hn
  rw [oddInclusion_apply, hn]
  ring

/-- The perturbation form of the exact correction on the energy space. -/
def exactPerturbation :
    T.weighted Frozen.energyWeight →L[ℝ] StrongDual ℝ (T.weighted Frozen.energyWeight) :=
  (eigenPerturbation exactCorrection).bilinearComp (oddInclusion T) (oddInclusion T)

/-- The perturbation form on the energy space is that of the included fields. -/
theorem exactPerturbation_apply (h w : T.weighted Frozen.energyWeight) :
    exactPerturbation T h w =
      eigenPerturbation exactCorrection (oddInclusion T h) (oddInclusion T w) :=
  rfl

/-- The pointwise Cauchy-Schwarz step `a β + α b ≤ c^{-1/2} (a² + c α²)^{1/2} (c β² + b²)^{1/2}`. -/
theorem mul_add_mul_le_of_weight {c a α b β : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hα : 0 ≤ α)
    (hb : 0 ≤ b) (hβ : 0 ≤ β) :
    a * β + α * b ≤ (√c)⁻¹ * (√(c * α ^ 2 + a ^ 2) * √(c * β ^ 2 + b ^ 2)) := by
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc
  have hX : 0 ≤ a * β + α * b := by positivity
  rw [← Real.sqrt_mul (by positivity), le_inv_mul_iff₀ hsc,
    show √c * (a * β + α * b) = √(c * (a * β + α * b) ^ 2) by
      rw [Real.sqrt_mul hc.le, Real.sqrt_sq hX]]
  refine Real.sqrt_le_sqrt ?_
  have h := sq_nonneg (a * b - c * α * β)
  nlinarith [h, mul_nonneg ha hβ, mul_nonneg hα hb]

/-- The energy-norm weight of the `H¹` part: `(c r₀² + r₁²)^{1/2} ≤ 26/10⁶`. -/
theorem sqrt_core_le :
    √((Frozen.energyWeight : ℝ) * (Frozen.r0 : ℝ) ^ 2 + (Frozen.r1 : ℝ) ^ 2) ≤ 26 / 1000000 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num [Frozen.energyWeight, Frozen.r0, Frozen.r1]

/-- `√c ≥ 25/36`, so that `t = 6/5` satisfies `t² √c ≥ 1`. -/
theorem le_sqrt_energyWeight : (25 / 36 : ℝ) ≤ √(Frozen.energyWeight : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num [Frozen.energyWeight])]
  norm_num [Frozen.energyWeight]

/-- `c^{-1/2} ≤ 143/100`. -/
theorem inv_sqrt_energyWeight_le : (√(Frozen.energyWeight : ℝ))⁻¹ ≤ 143 / 100 := by
  have hs : 0 < √(Frozen.energyWeight : ℝ) := Real.sqrt_pos.mpr energyWeight_pos
  rw [inv_le_comm₀ hs (by norm_num), Real.le_sqrt (by norm_num) (by norm_num [Frozen.energyWeight])]
  norm_num [Frozen.energyWeight]

/-- The perturbation bound with the frozen constants. -/
theorem perturbation_budget :
    (3 / 5 : ℝ) * (26 / 1000000) + (143 / 100) * ((Frozen.pointwiseMapNorm : ℝ) * Frozen.r0) ≤
      Frozen.epsDet := by
  norm_num [Frozen.pointwiseMapNorm, Frozen.r0, Frozen.epsDet]

/-- The tighter perturbation constant `ε' = 463/20000000 = 2.315 · 10⁻⁵`: the budget of
`perturbation_budget`, `(3/5) · 26 · 10⁻⁶ + (143/100) G^U_∞ r₀ = 2.3148684 · 10⁻⁵`, rounded up at
the fourth significant digit instead of to the frozen `ε = 3.72 · 10⁻⁵`. It is a certified bound,
not the best possible constant. -/
def epsSharp : ℚ := 463 / 20000000

/-- The perturbation bound with the tighter constant. -/
theorem perturbation_budget_sharp :
    (3 / 5 : ℝ) * (26 / 1000000) + (143 / 100) * ((Frozen.pointwiseMapNorm : ℝ) * Frozen.r0) ≤
      epsSharp := by
  norm_num [Frozen.pointwiseMapNorm, Frozen.r0, epsSharp]

/-- **The perturbation by the exact correction is small**, for any constant `ε` above the budget
`(3/5) · 26 · 10⁻⁶ + (143/100) G^U_∞ r₀`: given a split of the exact correction,
`|C(h, w)| ≤ ε ‖h‖ ‖w‖` on the odd energy space. -/
theorem abs_exactPerturbation_le_of_budget (hsplit : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂)
    {ε : ℝ} (hε : (3 / 5 : ℝ) * (26 / 1000000) +
      (143 / 100) * ((Frozen.pointwiseMapNorm : ℝ) * Frozen.r0) ≤ ε)
    (h w : T.weighted Frozen.energyWeight) :
    |exactPerturbation T h w| ≤ ε * ‖h‖ * ‖w‖ := by
  obtain ⟨-, hm1, hg1, -, -⟩ := exactProfile_spec_of_exists hsplit
  obtain ⟨-, hsup, -⟩ := exactProfile_sub_bounds_of_exists hsplit
  have hc := energyWeight_pos
  have hs : 0 < √(Frozen.energyWeight : ℝ) := Real.sqrt_pos.mpr hc
  have hs2 : √(Frozen.energyWeight : ℝ) ^ 2 = Frozen.energyWeight := Real.sq_sqrt hc.le
  have hst : 1 ≤ (6 / 5 : ℝ) ^ 2 * √(Frozen.energyWeight : ℝ) := by
    nlinarith [le_sqrt_energyWeight]
  have hS0 : (0 : ℝ) ≤ Frozen.pointwiseMapNorm * Frozen.r0 := by
    norm_num [Frozen.pointwiseMapNorm, Frozen.r0]
  rw [exactPerturbation_apply, exactCorrection, eigenPerturbation_add]
  have hN (k : T.weighted Frozen.energyWeight) : √(√(Frozen.energyWeight : ℝ) ^ 2 *
      ‖massCLM (oddInclusion T k)‖ ^ 2 + ‖gradientCLM (oddInclusion T k)‖ ^ 2) = ‖k‖ := by
    rw [hs2, norm_oddInclusion_sq, Real.sqrt_sq (norm_nonneg _)]
  have h1 := abs_eigenPerturbation_le_weighted exactCorrectionCore (oddInclusion T h)
    (oddInclusion T w) hs (by norm_num) hst
  rw [hN, hN] at h1
  have hcore : √(√(Frozen.energyWeight : ℝ) ^ 2 * ‖massCLM exactCorrectionCore‖ ^ 2 +
      ‖gradientCLM exactCorrectionCore‖ ^ 2) ≤ 26 / 1000000 := by
    refine (Real.sqrt_le_sqrt ?_).trans sqrt_core_le
    rw [hs2]
    gcongr
  have h2 := abs_eigenPerturbation_le_of_norm_le exactCorrectionFiniteRank (oddInclusion T h)
    (oddInclusion T w) hsup
  have hcs := mul_add_mul_le_of_weight hc (norm_nonneg (gradientCLM (oddInclusion T h)))
    (norm_nonneg (massCLM (oddInclusion T h))) (norm_nonneg (gradientCLM (oddInclusion T w)))
    (norm_nonneg (massCLM (oddInclusion T w)))
  rw [norm_oddInclusion_sq, norm_oddInclusion_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hcs
  have hhw : 0 ≤ ‖h‖ * ‖w‖ := by positivity
  have hcoreT : 6 / 5 / 2 * √(√(Frozen.energyWeight : ℝ) ^ 2 *
      ‖massCLM exactCorrectionCore‖ ^ 2 + ‖gradientCLM exactCorrectionCore‖ ^ 2) * ‖h‖ * ‖w‖ ≤
      3 / 5 * (26 / 1000000) * (‖h‖ * ‖w‖) := by
    have := mul_le_mul_of_nonneg_right hcore hhw
    nlinarith
  have hfrT : (Frozen.pointwiseMapNorm : ℝ) * Frozen.r0 *
      (‖gradientCLM (oddInclusion T h)‖ * ‖massCLM (oddInclusion T w)‖ +
        ‖massCLM (oddInclusion T h)‖ * ‖gradientCLM (oddInclusion T w)‖) ≤
      143 / 100 * (Frozen.pointwiseMapNorm * Frozen.r0) * (‖h‖ * ‖w‖) := by
    have h3 := mul_le_mul_of_nonneg_left hcs hS0
    have h4 := mul_le_mul_of_nonneg_right inv_sqrt_energyWeight_le (mul_nonneg hS0 hhw)
    nlinarith
  have hbudget := mul_le_mul_of_nonneg_right hε hhw
  calc |eigenPerturbation exactCorrectionCore (oddInclusion T h) (oddInclusion T w) +
        eigenPerturbation exactCorrectionFiniteRank (oddInclusion T h) (oddInclusion T w)|
      ≤ |eigenPerturbation exactCorrectionCore (oddInclusion T h) (oddInclusion T w)| +
          |eigenPerturbation exactCorrectionFiniteRank (oddInclusion T h) (oddInclusion T w)| :=
        abs_add_le _ _
    _ ≤ ε * ‖h‖ * ‖w‖ := by linarith [h1, h2, hcoreT, hfrT, hbudget]

/-- **The perturbation by the exact correction is small.** Given a split of the exact
correction, `|C(h, w)| ≤ ε ‖h‖ ‖w‖` with `ε = 93/2500000` on the odd energy space, so the operator
norm of `C` is at most `ε`. -/
theorem abs_exactPerturbation_le (hsplit : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂)
    (h w : T.weighted Frozen.energyWeight) :
    |exactPerturbation T h w| ≤ Frozen.epsDet * ‖h‖ * ‖w‖ :=
  abs_exactPerturbation_le_of_budget T hsplit perturbation_budget h w

/-- **The perturbation by the exact correction, with the tighter constant**
`ε' = 463/20000000 = 2.315 · 10⁻⁵`. -/
theorem abs_exactPerturbation_le_sharp (hsplit : ∃ w₁ w₂, IsExactCorrectionSplit w₁ w₂)
    (h w : T.weighted Frozen.energyWeight) :
    |exactPerturbation T h w| ≤ epsSharp * ‖h‖ * ‖w‖ :=
  abs_exactPerturbation_le_of_budget T hsplit perturbation_budget_sharp h w

end NavierStokes.Nonuniqueness.Eigenvalue
