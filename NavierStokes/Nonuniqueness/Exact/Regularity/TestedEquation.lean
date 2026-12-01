/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.Mollified
public import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.Pointwise
public import Upstream.PDEAtlas.Spaces.Sobolev.Calculus.SelfSimilar.TestedEnergy
import PDE.Analysis.MeasureTheory.Lp.EuclideanFields
import PDE.Analysis.MeasureTheory.Lp.SymbolDecay
import PDE.FDeriv.PartialDeriv.Smooth
import PDE.Spaces.Sobolev.Approximation.Density.SmoothFields
import PDE.Spaces.Sobolev.Inequalities.Sobolev.FirstOrder.ThreeDimensionalProduct
import PDE.Spaces.Sobolev.Inequalities.Sobolev.Sharp.ThreeDimensional
import Upstream.PDEAtlas.Analysis.MeasureTheory.LpNorm
import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.ConvectionParts

/-!
# The equation of the near field, tested with compactly supported `H¹` fields

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, p. 11:

> The nonlinear term belongs to `L^{3/2} + L²`: `u·∇u ∈ L^{3/2}`, while the three terms
> involving `b` belong to `L²`. Consequently, the weak equation may be tested against compactly
> supported `H¹` fields, without imposing zero divergence on the test function.

Here `u = U_near`, `b = U_far`, `W = Ũ = u + b`, and the weak equation is the
velocity–pressure form `-½ u - ½ ξ·∇u - Δu + W·∇W + ∇P = F` in `D'(ℝ³)`.

## Motivation

The proof that `U_near ∈ H²` tests the equation with `-D_{-h}(χ_R D_h u)`, which is in `H¹`
with compact support and is not smooth. Why is that allowed?

## The idea

Write the equation with one derivative on `u` and the nonlinear term in flux form:
`∫ ((u - F)·ψ + Σᵢⱼ (½ ξⱼ uᵢ + ∂ⱼuᵢ - WᵢWⱼ - δᵢⱼ P) ∂ⱼψᵢ) = 0` for every test field `ψ`. On a
compact set every coefficient is square integrable, because `u ∈ H¹`, `W ∈ L⁴`, `P ∈ L²` and
`F ∈ L²`. So both sides are continuous in `ψ` for the `H¹` norm on fields supported in a fixed
compact set, and the smooth fields are dense. The nonlinear term goes back to the printed form
`∫ (W·∇W)·ψ` by `∫ W·∇(Wᵢ ψᵢ) = 0`, which holds for every `ψ ∈ H¹` because `W` is divergence
free, and the integrals converge. The paper's reason for the convergence is
`W·∇W ∈ L^{3/2} + L²`, which is proved separately.

## Main results

All for `Ū` with the profile clauses of Assumption 1 and a divergence-free `u ∈ H¹(ℝ³)³` such
that `U_far + u` is a weak solution of the profile equation.

* `memLp_two_forcing_farField` (scope: all such `Ū`): `F ∈ L²`.
* `exists_abs_farField_le`, `memLp_two_partialDeriv_farField` (all such `Ū`): the bounds of
  `b`, `∇b` and `B_h = D_h b` that do not depend on `h`, and `∇b ∈ L²`.
* `nearField_weak_pressure_flux` (all such `u`, all components, all test functions): the equation in
  distributions with the nonlinear term written as a sum.
* `nearField_tested_component` (all such `u`, all components `i`, all smooth compactly
  supported `χ`, all `a ∈ H¹(ℝ³)`): the `i`th equation tested with the compactly supported
  `H¹` function `χ a`.
* `nearField_tested_cutoff_mul` (all such `u`, all smooth compactly supported `χ`, all
  `φ ∈ H¹(ℝ³)³`): the equation tested with the field `χ φ`, divergence free or not.
* `nearField_tested` (all such `u`, all `φ ∈ H¹(ℝ³)³` that vanish almost everywhere outside a
  ball): the equation tested with a compactly supported `H¹` field, divergence free or not.
* `memLp_convection_terms` (all `u ∈ H¹(ℝ³)³`, all pairs of components):
  `uⱼ ∂ⱼuᵢ ∈ L^{3/2}`, and `bⱼ ∂ⱼuᵢ`, `uⱼ ∂ⱼbᵢ`, `bⱼ ∂ⱼbᵢ ∈ L²`.
* `sum_integral_convection_add_flux_eq_zero` (all divergence-free `u ∈ H¹(ℝ³)³`, all
  `φ ∈ H¹(ℝ³)³`, all components): `∫ (W·∇Wᵢ) φᵢ = -Σⱼ ∫ WᵢWⱼ ∂ⱼφᵢ`.
* `nearField_tested_convective` (the scope of `nearField_tested`): the tested equation with the
  nonlinear term `W·∇W` as printed.

## Readings

"Compactly supported `H¹` field" is: a field `φ ∈ H¹(ℝ³)³` whose representative vanishes almost
everywhere outside a ball. The paper's reason is the integrability of `W·∇W`, and
`memLp_convection_terms` proves it, with `W·∇W` written as the sum of its four kinds of terms
and `∂ⱼWᵢ = ∂ⱼbᵢ + ∂ⱼuᵢ`. The density argument runs with the nonlinear term in flux form,
`-∫ WᵢWⱼ ∂ⱼψᵢ`, where the reason is `W ⊗ W ∈ L²` (`nearField_tested`). The printed form with
`W·∇W` follows (`nearField_tested_convective`). The equation is written with one derivative on
`u`: `-½ u - ½ ξ·∇u` becomes `u ψ + ½ ξⱼ u ∂ⱼψ` and `-Δu` becomes `∂ⱼu ∂ⱼψ`.

## Relations

Uses `nearField_weak_pressure_component` (the equation in `D'`), and
`SobolevSpace.GraphSpace.integral_tested_similarity_cutoff_mul` and
`SobolevSpace.GraphSpace.integral_tested_similarity_of_ae_eq_zero`, the general statements for
a tested self-similar equation; `NavierStokes.Stationary.sum_integral_convection_product_eq_zero`
for the convective form; `SobolevSpace.Inequalities.memLp_six_H1` and
`PDE.Analysis.holderTriple_six_two_three_halves` for `u·∇u ∈ L^{3/2}`. The difference quotient
of the equation is tested with `χ_R V` in the same way, inside
`SobolevSpace.GraphSpace.integral_energy_eq_of_tested_similarity`, in the proof of
`energy_differenceQuotient_eq`, which also uses the bounds of the far field stated here. No other
declaration uses `memLp_convection_terms`, `nearField_tested` and `nearField_tested_convective`;
they are statements of the paper.

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ContDiff Topology InnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {Ubar A : ℝ^3 → ℝ^3} (hP : ApproximateSolution.Profile Ubar A) {u : H}
  (hu : Stationary.divergenceCLM u = 0)
  (hweak : WeakProfileEquation (farField Ubar + Stationary.representative u))

/-! ### The forcing -/

include hP in
/-- "`F ∈ H^∞(ℝ³)`" (p. 10), at order zero: every component of the forcing is square
integrable. -/
theorem memLp_two_forcing_farField (i : Fin 3) :
    MemLp (fun y ↦ forcing (farField Ubar) y i) 2 volume :=
  ((hasSymbolDecay_forcing_farField hP.contDiffOn hP.divergenceFree hP.A_homogeneous
    hP.A_contDiffAt hP.farField).memLp (contDiff_forcing (contDiff_farField hP.contDiffOn)) (by
      simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
      norm_num)).eval_piLp i

/-! ### The far field and its difference quotients -/

include hP in
/-- "`b ∈ L⁴ ∩ W^{2,∞}`" (p. 11), the bounds at orders zero and one, and
"`‖B_h‖_{L^∞} + ‖∇B_h‖_{L² ∩ L³} ≤ C_b`, where `C_b` is independent of `h`" (p. 11), the part
with `‖B_h‖_{L^∞}`: one constant bounds `b = U_far`, its first partial derivatives and the
difference quotients `B_h = D_h b`, at every point, for every direction and every `h ≠ 0`. The
bound of `B_h` is the mean value inequality. The part with `∇B_h` is
`exists_lpNorm_partialDeriv_forwardDifference_farField_le`. -/
theorem exists_abs_farField_le :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ (j : Fin 3) (y : ℝ^3), |farField Ubar y j| ≤ M) ∧
      (∀ (i j : Fin 3) (y : ℝ^3), |∂[j] (fun z ↦ farField Ubar z i) y| ≤ M) ∧
      ∀ (l : Fin 3) (h : ℝ), h ≠ 0 → ∀ (j : Fin 3) (y : ℝ^3),
        |forwardDifference l h (fun z ↦ farField Ubar z j) y| ≤ M := by
  have hb := contDiff_farField hP.contDiffOn
  obtain ⟨C₀, hC₀⟩ := exists_bound_iteratedFDeriv_farField hP.contDiffOn hP.divergenceFree
    hP.A_homogeneous hP.A_contDiffAt hP.farField 0
  obtain ⟨C₁, hC₁⟩ := exists_bound_iteratedFDeriv_farField hP.contDiffOn hP.divergenceFree
    hP.A_homogeneous hP.A_contDiffAt hP.farField 1
  have h0 : ∀ (j : Fin 3) (y : ℝ^3), |farField Ubar y j| ≤ C₀ := fun j y ↦ by
    have h1 : ‖farField Ubar y j‖ ≤ ‖farField Ubar y‖ := PiLp.norm_apply_le (farField Ubar y) j
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (norm_iteratedFDeriv_zero.symm.le.trans (hC₀ y))
  have hd : ∀ (j : Fin 3) (y : ℝ^3), ‖fderiv ℝ (fun z ↦ farField Ubar z j) y‖ ≤ C₁ :=
    fun j y ↦ by
      rw [← norm_iteratedFDeriv_one]
      exact (PDE.norm_iteratedFDeriv_component_le hb j 1 y).trans (hC₁ y)
  have hC₀0 : 0 ≤ C₀ := (abs_nonneg _).trans (h0 0 0)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hd 0 0)
  have h1 : ∀ (i j : Fin 3) (y : ℝ^3), |∂[j] (fun z ↦ farField Ubar z i) y| ≤ C₁ :=
    fun i j y ↦ by
      rw [← Real.norm_eq_abs]
      exact (PDE.norm_partialDeriv_le_norm_fderiv j _ y).trans (hd i y)
  have h2 : ∀ (l : Fin 3) (h : ℝ), h ≠ 0 → ∀ (j : Fin 3) (y : ℝ^3),
      |forwardDifference l h (fun z ↦ farField Ubar z j) y| ≤ C₁ := fun l h hh j y ↦ by
    have hdiff : Differentiable ℝ (fun z ↦ farField Ubar z j) :=
      (Stationary.contDiff_component hb j).differentiable (by simp)
    have hL : LipschitzWith ⟨C₁, hC₁0⟩ (fun z ↦ farField Ubar z j) :=
      lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ NNReal.coe_le_coe.mp (hd j x)
    have h3 := norm_forwardDifference_le_of_lipschitz l (fun z ↦ farField Ubar z j) hL hh y
    rw [Real.norm_eq_abs] at h3
    exact h3
  exact ⟨C₀ + C₁, add_nonneg hC₀0 hC₁0, fun j y ↦ (h0 j y).trans (by linarith),
    fun i j y ↦ (h1 i j y).trans (by linarith),
    fun l h hh j y ↦ (h2 l h hh j y).trans (by linarith)⟩

include hP in
/-- "`∇b ∈ H²`" (p. 11), at order zero: every first partial derivative of every component of
`b = U_far` is square integrable. -/
theorem memLp_two_partialDeriv_farField (i j : Fin 3) :
    MemLp (fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y) 2 volume := by
  have hb := contDiff_farField hP.contDiffOn
  have mDb : MemLp (fderiv ℝ (farField Ubar)) 2 volume :=
    (hasSymbolDecay_farField hP.contDiffOn hP.divergenceFree hP.A_homogeneous hP.A_contDiffAt
      hP.farField).fderiv.memLp (hb.fderiv_right (by simp)) (by
        simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
        norm_num)
  have hc : ContDiff ℝ 1 fun z ↦ farField Ubar z i :=
    (Stationary.contDiff_component hb i).of_le (by simp)
  exact mDb.of_le (hc.continuous_partialDeriv j).aestronglyMeasurable
    (.of_forall fun x ↦ PDE.norm_partialDeriv_component_le (hb.differentiable (by simp) x) j i)

/-! ### The equation tested with compactly supported `H¹` fields -/

include hP hu hweak in
/-- **The velocity–pressure form of (2.6) with the nonlinear term in flux form** (p. 11): for
every smooth compactly supported scalar function `ψ` and every component `i`,

`∫ (uᵢ ψ + ½ uᵢ (ξ·∇ψ) - uᵢ Δψ - Σⱼ WᵢWⱼ ∂ⱼψ) = ∫ Fᵢ ψ + ∫ P ∂ᵢψ`.

It is `nearField_weak_pressure_component` with `W·∇ψ` written as a sum, the form in which the
general statements about a tested self-similar equation take it. -/
theorem nearField_weak_pressure_flux (i : Fin 3) {ψ : ℝ^3 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ y, (Stationary.representative u y i * ψ y +
        (1 / 2 : ℝ) * (Stationary.representative u y i * fderiv ℝ ψ y y) -
        Stationary.representative u y i * PDE.laplacian ψ y -
        ∑ j, (farField Ubar + Stationary.representative u) y i *
          (farField Ubar + Stationary.representative u) y j * ∂[j] ψ y) =
      (∫ y, forcing (farField Ubar) y i * ψ y) +
        ∫ y, rieszPressure (farField Ubar + Stationary.representative u) y * ∂[i] ψ y := by
  rw [← nearField_weak_pressure_component hP hu hweak i hψ hψc]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  beta_reduce
  rw [PDE.fderiv_apply_eq_sum_partialDeriv_mul ψ y
    ((farField Ubar + Stationary.representative u) y), Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

include hP hu hweak in
/-- **The equation of the near field, tested with a compactly supported `H¹` function**
(p. 11), by components. For a smooth compactly supported `χ` and `a ∈ H¹(ℝ³)`, with the test
function `φ = χ a` and its weak derivatives `∂ⱼφ = ∂ⱼχ a + χ ∂ⱼa`,

`∫ ((uᵢ - Fᵢ) φ + Σⱼ (½ ξⱼ uᵢ + ∂ⱼuᵢ - WᵢWⱼ - δᵢⱼ P) ∂ⱼφ) = 0`.

This is the `i`th component of `-½ u - ½ ξ·∇u - Δu + W·∇W + ∇P = F`, tested with `φ`: the drift
and the Laplacian are integrated by parts once, the nonlinear term is in flux form. For smooth
`φ` it is `nearField_weak_pressure_flux`; the extension is
`SobolevSpace.GraphSpace.integral_tested_similarity_cutoff_mul`. The integrand is integrable,
which is part of the statement. -/
theorem nearField_tested_component (i : Fin 3) {χ : ℝ^3 → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (a : H¹(ℝ^3)) :
    Integrable (fun y ↦ (Stationary.representative u y i - forcing (farField Ubar) y i) *
        (χ y * (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) y) +
      ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
          Stationary.gradientRepresentative u y i j -
          (farField Ubar + Stationary.representative u) y i *
            (farField Ubar + Stationary.representative u) y j -
          if j = i then rieszPressure (farField Ubar + Stationary.representative u) y else 0) *
        (∂[j] χ y * (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) y +
          χ y * (wkpCoordinateCLM (singleDerivIndex 3 j) a : ℝ^3 → ℝ) y)) ∧
    ∫ y, ((Stationary.representative u y i - forcing (farField Ubar) y i) *
        (χ y * (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) y) +
      ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
          Stationary.gradientRepresentative u y i j -
          (farField Ubar + Stationary.representative u) y i *
            (farField Ubar + Stationary.representative u) y j -
          if j = i then rieszPressure (farField Ubar + Stationary.representative u) y else 0) *
        (∂[j] χ y * (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) y +
          χ y * (wkpCoordinateCLM (singleDerivIndex 3 j) a : ℝ^3 → ℝ) y)) = 0 :=
  integral_tested_similarity_cutoff_mul (u i) i
    (fun j ↦ memLp_two_mul_of_memLp_four (memLp_four_farField_add hP u) i j)
    (memLp_two_forcing_farField hP i) (memLp_two_rieszPressure _)
    (fun _ hψ hψc ↦ nearField_weak_pressure_flux hP hu hweak i hψ hψc) hχ hχc a

include hP hu hweak in
/-- **The equation of the near field tested with a cutoff times an `H¹` field** (p. 11). For
a smooth compactly supported `χ` and any `φ ∈ H¹(ℝ³)³`, with the test field `ψ = χ φ` and its
weak derivatives `∂ⱼψᵢ = ∂ⱼχ φᵢ + χ ∂ⱼφᵢ`, every integrand below is integrable and

`Σᵢ ∫ ((uᵢ - Fᵢ) ψᵢ + Σⱼ (½ ξⱼ uᵢ + ∂ⱼuᵢ - WᵢWⱼ - δᵢⱼ P) ∂ⱼψᵢ) = 0`.

Each component vanishes separately (`nearField_tested_component`). This is the form in which a
test field such as `χ_R V` enters; `nearField_tested` is the statement for a field with compact
support. -/
theorem nearField_tested_cutoff_mul {χ : ℝ^3 → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (φ : H) :
    (∀ i, Integrable fun y ↦ (Stationary.representative u y i - forcing (farField Ubar) y i) *
        (χ y * Stationary.representative φ y i) +
      ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
          Stationary.gradientRepresentative u y i j -
          (farField Ubar + Stationary.representative u) y i *
            (farField Ubar + Stationary.representative u) y j -
          if j = i then rieszPressure (farField Ubar + Stationary.representative u) y else 0) *
        (∂[j] χ y * Stationary.representative φ y i +
          χ y * Stationary.gradientRepresentative φ y i j)) ∧
    ∑ i, ∫ y, ((Stationary.representative u y i - forcing (farField Ubar) y i) *
        (χ y * Stationary.representative φ y i) +
      ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
          Stationary.gradientRepresentative u y i j -
          (farField Ubar + Stationary.representative u) y i *
            (farField Ubar + Stationary.representative u) y j -
          if j = i then rieszPressure (farField Ubar + Stationary.representative u) y else 0) *
        (∂[j] χ y * Stationary.representative φ y i +
          χ y * Stationary.gradientRepresentative φ y i j)) = 0 :=
  ⟨fun i ↦ (nearField_tested_component hP hu hweak i hχ hχc (φ i)).1,
    Finset.sum_eq_zero fun i _ ↦ (nearField_tested_component hP hu hweak i hχ hχc (φ i)).2⟩

include hP hu hweak in
/-- The `i`th equation of the near field, tested with the `i`th component of an `H¹` field
that vanishes almost everywhere outside a ball: integrability and the value zero. -/
private theorem nearField_tested_component_of_bounded_support (φ : H) {R : ℝ}
    (hφ : ∀ᵐ y, R < ‖y‖ → Stationary.representative φ y = 0) (i : Fin 3) :
    Integrable (fun y ↦ (Stationary.representative u y i - forcing (farField Ubar) y i) *
        Stationary.representative φ y i +
      ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
          Stationary.gradientRepresentative u y i j -
          (farField Ubar + Stationary.representative u) y i *
            (farField Ubar + Stationary.representative u) y j -
          if j = i then rieszPressure (farField Ubar + Stationary.representative u) y else 0) *
        Stationary.gradientRepresentative φ y i j) ∧
    ∫ y, ((Stationary.representative u y i - forcing (farField Ubar) y i) *
        Stationary.representative φ y i +
      ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
          Stationary.gradientRepresentative u y i j -
          (farField Ubar + Stationary.representative u) y i *
            (farField Ubar + Stationary.representative u) y j -
          if j = i then rieszPressure (farField Ubar + Stationary.representative u) y else 0) *
        Stationary.gradientRepresentative φ y i j) = 0 :=
  integral_tested_similarity_of_ae_eq_zero (u i) i
    (fun j ↦ memLp_two_mul_of_memLp_four (memLp_four_farField_add hP u) i j)
    (memLp_two_forcing_farField hP i) (memLp_two_rieszPressure _)
    (fun _ hψ hψc ↦ nearField_weak_pressure_flux hP hu hweak i hψ hψc) (φ i)
    (hφ.mono fun y hy hR ↦ by
      have h := congrArg (fun v : ℝ^3 ↦ v i) (hy hR)
      exact h)

include hP hu hweak in
/-- **"The weak equation may be tested against compactly supported `H¹` fields, without
imposing zero divergence on the test function"** (p. 11). Let `φ ∈ H¹(ℝ³)³` vanish almost
everywhere outside a ball; no condition on its divergence. Then, with the weak derivatives of
`u` and of `φ`, every integrand below is integrable and

`Σᵢ ∫ ((uᵢ - Fᵢ) φᵢ + Σⱼ (½ ξⱼ uᵢ + ∂ⱼuᵢ - WᵢWⱼ - δᵢⱼ P) ∂ⱼφᵢ) = 0`,

which is `⟨-½ u - ½ ξ·∇u - Δu + W·∇W + ∇P - F, φ⟩ = 0`: the drift and the Laplacian are
integrated by parts once (`½ ∫ ξⱼ uᵢ ∂ⱼφᵢ = -∫ (3/2 uᵢ + ½ ξ·∇uᵢ) φᵢ` in dimension three), and
the nonlinear term and the pressure are in flux form, `-∫ WᵢWⱼ ∂ⱼφᵢ - ∫ P div φ`. The proof is
the density of smooth functions in `H¹`, for coefficients that are square integrable on
compact sets (`SobolevSpace.GraphSpace.integral_tested_similarity_of_ae_eq_zero`). -/
theorem nearField_tested (φ : H) {R : ℝ}
    (hφ : ∀ᵐ y, R < ‖y‖ → Stationary.representative φ y = 0) :
    (∀ i, Integrable fun y ↦ (Stationary.representative u y i - forcing (farField Ubar) y i) *
        Stationary.representative φ y i +
      ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
          Stationary.gradientRepresentative u y i j -
          (farField Ubar + Stationary.representative u) y i *
            (farField Ubar + Stationary.representative u) y j -
          if j = i then rieszPressure (farField Ubar + Stationary.representative u) y else 0) *
        Stationary.gradientRepresentative φ y i j) ∧
    ∑ i, ∫ y, ((Stationary.representative u y i - forcing (farField Ubar) y i) *
        Stationary.representative φ y i +
      ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
          Stationary.gradientRepresentative u y i j -
          (farField Ubar + Stationary.representative u) y i *
            (farField Ubar + Stationary.representative u) y j -
          if j = i then rieszPressure (farField Ubar + Stationary.representative u) y else 0) *
        Stationary.gradientRepresentative φ y i j) = 0 :=
  ⟨fun i ↦ (nearField_tested_component_of_bounded_support hP hu hweak φ hφ i).1,
    Finset.sum_eq_zero fun i _ ↦
        (nearField_tested_component_of_bounded_support hP hu hweak φ hφ i).2⟩

/-! ### The nonlinear term: `L^{3/2} + L²`, and the equation in convective form -/

include hP in
/-- **"The nonlinear term belongs to `L^{3/2} + L²`: `u·∇u ∈ L^{3/2}`, while the three terms
involving `b` belong to `L²`"** (p. 11), term by term. For every `u ∈ H¹(ℝ³)³` and all
components `i`, `j`: `uⱼ ∂ⱼuᵢ ∈ L^{3/2}`, by Hölder's inequality with `u ∈ L⁶` and `∇u ∈ L²`;
and `bⱼ ∂ⱼuᵢ`, `uⱼ ∂ⱼbᵢ`, `bⱼ ∂ⱼbᵢ ∈ L²`, because `b` and `∇b` are bounded and `∇b ∈ L²`. The
`i`th component of `W·∇W` is the sum of these four terms over `j`. -/
theorem memLp_convection_terms (u : H) (i j : Fin 3) :
    MemLp (fun y ↦ Stationary.representative u y j *
        Stationary.gradientRepresentative u y i j) (3 / 2) volume ∧
      MemLp (fun y ↦ farField Ubar y j * Stationary.gradientRepresentative u y i j) 2
        volume ∧
      MemLp (fun y ↦ Stationary.representative u y j * ∂[j] (fun z ↦ farField Ubar z i) y) 2
        volume ∧
      MemLp (fun y ↦ farField Ubar y j * ∂[j] (fun z ↦ farField Ubar z i) y) 2 volume := by
  obtain ⟨M, -, hMb, hMd, -⟩ := exists_abs_farField_le hP
  have hb := contDiff_farField hP.contDiffOn
  have hbj : Continuous fun y ↦ farField Ubar y j :=
    (Stationary.contDiff_component hb j).continuous
  have hdb : Continuous fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y :=
    ((Stationary.contDiff_component hb i).of_le (by simp)).continuous_partialDeriv j
  have mu2 : MemLp (fun y ↦ Stationary.representative u y j) 2 volume :=
    (Stationary.memLp_representative u).eval_piLp j
  have mu6 : MemLp (fun y ↦ Stationary.representative u y j) 6 volume := by
    have hm := SobolevSpace.Inequalities.memLp_six_H1 (u j)
    simp only [domainMeasure, Measure.restrict_univ, ENNReal.ofReal_ofNat] at hm
    exact hm
  have mg : MemLp (fun y ↦ Stationary.gradientRepresentative u y i j) 2 volume :=
    Stationary.memLp_gradientRepresentative u i j
  have := PDE.Analysis.holderTriple_six_two_three_halves
  exact ⟨mu6.fun_mul (r := 3 / 2) mg, mg.bounded_mul hbj.aestronglyMeasurable (hMb j),
    mu2.mul_bounded hdb.aestronglyMeasurable (hMd i j),
    (memLp_two_partialDeriv_farField hP i j).bounded_mul hbj.aestronglyMeasurable (hMb j)⟩

include hP hu in
/-- **The nonlinear term in convective form and in flux form** (p. 11). For every
divergence-free `u ∈ H¹(ℝ³)³`, every `φ ∈ H¹(ℝ³)³` and every component `i`, with `W = b + u`
and `∂ⱼWᵢ = ∂ⱼbᵢ + ∂ⱼuᵢ` (the weak derivative for `u`), the functions `Wⱼ ∂ⱼWᵢ φᵢ` and
`Wⱼ Wᵢ ∂ⱼφᵢ` are integrable and

`Σⱼ (∫ Wⱼ ∂ⱼWᵢ φᵢ + ∫ Wⱼ Wᵢ ∂ⱼφᵢ) = 0`,

that is, `∫ (W·∇Wᵢ) φᵢ = -Σⱼ ∫ WᵢWⱼ ∂ⱼφᵢ`, because `W` is divergence free. No compact support
is needed. It is `NavierStokes.Stationary.sum_integral_convection_product_eq_zero` for the
field `A = W` and the function `f = Wᵢ`. -/
theorem sum_integral_convection_add_flux_eq_zero (φ : H) (i : Fin 3) :
    (∀ j : Fin 3, Integrable fun y ↦ (farField Ubar + Stationary.representative u) y j *
        (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
        Stationary.representative φ y i) ∧
      (∀ j : Fin 3, Integrable fun y ↦ (farField Ubar + Stationary.representative u) y j *
        (farField Ubar + Stationary.representative u) y i *
        Stationary.gradientRepresentative φ y i j) ∧
      ∑ j, ((∫ y, (farField Ubar + Stationary.representative u) y j *
          (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
          Stationary.representative φ y i) +
        ∫ y, (farField Ubar + Stationary.representative u) y j *
          (farField Ubar + Stationary.representative u) y i *
          Stationary.gradientRepresentative φ y i j) = 0 := by
  obtain ⟨M, -, hMb, hMd, -⟩ := exists_abs_farField_le hP
  have hb := contDiff_farField hP.contDiffOn
  have hb4 : MemLp (farField Ubar) 4 volume :=
    (farField_integrability hP.contDiffOn hP.divergenceFree hP.A_homogeneous hP.A_contDiffAt
      hP.farField).2.2.2.2
  obtain ⟨C₀, hC₀⟩ := exists_bound_iteratedFDeriv_farField hP.contDiffOn hP.divergenceFree
    hP.A_homogeneous hP.A_contDiffAt hP.farField 0
  exact Stationary.sum_integral_convection_product_eq_zero (hb.of_le (by simp))
    (divergence_farField hP.contDiffOn hP.divergenceFree)
    (fun y ↦ norm_iteratedFDeriv_zero.symm.le.trans (hC₀ y)) hb4 hu
    (Stationary.contDiff_component hb i) (hMb i) (hb4.eval_piLp i) (hMd i)
    (fun j ↦ memLp_two_partialDeriv_farField hP i j) (u i) (φ i)

/-- The integrand of the convective form is the integrand of the flux form plus the two
families of the product rule: with `w' wⱼ` the flux and `wⱼ dⱼ` the convection,
`(a + Σⱼ wⱼ dⱼ) p + Σⱼ (cⱼ - πⱼ) qⱼ =
(a p + Σⱼ (cⱼ - w' wⱼ - πⱼ) qⱼ) + Σⱼ (wⱼ dⱼ p + wⱼ w' qⱼ)`. -/
private theorem convective_algebra {a p w' : ℝ} {w d c π q : Fin 3 → ℝ} :
    (a + ∑ j, w j * d j) * p + ∑ j, (c j - π j) * q j =
      (a * p + ∑ j, (c j - w' * w j - π j) * q j) +
        ∑ j, (w j * d j * p + w j * w' * q j) := by
  have h : ∀ j : Fin 3, (c j - π j) * q j + w j * d j * p =
      (c j - w' * w j - π j) * q j + (w j * d j * p + w j * w' * q j) := fun j ↦ by ring
  have h1 : (a + ∑ j, w j * d j) * p + ∑ j, (c j - π j) * q j =
      a * p + ∑ j, ((c j - π j) * q j + w j * d j * p) := by
    rw [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    ring
  rw [h1, Finset.sum_congr rfl fun j _ ↦ h j, Finset.sum_add_distrib]
  ring

include hP hu hweak in
/-- **The weak equation tested with a compactly supported `H¹` field, with the nonlinear term
as printed** (p. 11). Let `φ ∈ H¹(ℝ³)³` vanish almost everywhere outside a ball; no condition
on its divergence. Then every integrand below is integrable and

`Σᵢ ∫ ((uᵢ - Fᵢ + (W·∇W)ᵢ) φᵢ + Σⱼ (½ ξⱼ uᵢ + ∂ⱼuᵢ - δᵢⱼ P) ∂ⱼφᵢ) = 0`,

with `(W·∇W)ᵢ = Σⱼ Wⱼ (∂ⱼbᵢ + ∂ⱼuᵢ)`. This is
`⟨-½ u - ½ ξ·∇u - Δu + W·∇W + ∇P - F, φ⟩ = 0` with the nonlinear term in the convective form
of the paper. The paper's reason for its integrability against `φ` is
`W·∇W ∈ L^{3/2} + L²` (`memLp_convection_terms`); the integrability used in the proof is part
of `sum_integral_convection_add_flux_eq_zero`. The identity is `nearField_tested`, where the
nonlinear term is in flux form, with `sum_integral_convection_add_flux_eq_zero`. -/
theorem nearField_tested_convective (φ : H) {R : ℝ}
    (hφ : ∀ᵐ y, R < ‖y‖ → Stationary.representative φ y = 0) :
    (∀ i, Integrable fun y ↦
        (Stationary.representative u y i - forcing (farField Ubar) y i +
          ∑ j, (farField Ubar + Stationary.representative u) y j *
            (∂[j] (fun z ↦ farField Ubar z i) y +
              Stationary.gradientRepresentative u y i j)) *
          Stationary.representative φ y i +
        ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
            Stationary.gradientRepresentative u y i j -
            if j = i then rieszPressure (farField Ubar + Stationary.representative u) y
              else 0) *
          Stationary.gradientRepresentative φ y i j) ∧
      ∑ i, ∫ y,
        ((Stationary.representative u y i - forcing (farField Ubar) y i +
          ∑ j, (farField Ubar + Stationary.representative u) y j *
            (∂[j] (fun z ↦ farField Ubar z i) y +
              Stationary.gradientRepresentative u y i j)) *
          Stationary.representative φ y i +
        ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
            Stationary.gradientRepresentative u y i j -
            if j = i then rieszPressure (farField Ubar + Stationary.representative u) y
              else 0) *
          Stationary.gradientRepresentative φ y i j) = 0 := by
  have key : ∀ i : Fin 3,
      Integrable (fun y ↦
        (Stationary.representative u y i - forcing (farField Ubar) y i +
          ∑ j, (farField Ubar + Stationary.representative u) y j *
            (∂[j] (fun z ↦ farField Ubar z i) y +
              Stationary.gradientRepresentative u y i j)) *
          Stationary.representative φ y i +
        ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
            Stationary.gradientRepresentative u y i j -
            if j = i then rieszPressure (farField Ubar + Stationary.representative u) y
              else 0) *
          Stationary.gradientRepresentative φ y i j) ∧
      ∫ y,
        ((Stationary.representative u y i - forcing (farField Ubar) y i +
          ∑ j, (farField Ubar + Stationary.representative u) y j *
            (∂[j] (fun z ↦ farField Ubar z i) y +
              Stationary.gradientRepresentative u y i j)) *
          Stationary.representative φ y i +
        ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
            Stationary.gradientRepresentative u y i j -
            if j = i then rieszPressure (farField Ubar + Stationary.representative u) y
              else 0) *
          Stationary.gradientRepresentative φ y i j) = 0 := fun i ↦ by
    obtain ⟨hI, h0⟩ := nearField_tested_component_of_bounded_support hP hu hweak φ hφ i
    obtain ⟨I1, I2, S⟩ := sum_integral_convection_add_flux_eq_zero hP hu φ i
    have hlr : ∀ j : Fin 3, Integrable fun y ↦
        (farField Ubar + Stationary.representative u) y j *
            (∂[j] (fun z ↦ farField Ubar z i) y +
              Stationary.gradientRepresentative u y i j) *
            Stationary.representative φ y i +
          (farField Ubar + Stationary.representative u) y j *
            (farField Ubar + Stationary.representative u) y i *
            Stationary.gradientRepresentative φ y i j := fun j ↦ (I1 j).add (I2 j)
    have hsum : Integrable fun y ↦
        ∑ j, ((farField Ubar + Stationary.representative u) y j *
            (∂[j] (fun z ↦ farField Ubar z i) y +
              Stationary.gradientRepresentative u y i j) *
            Stationary.representative φ y i +
          (farField Ubar + Stationary.representative u) y j *
            (farField Ubar + Stationary.representative u) y i *
            Stationary.gradientRepresentative φ y i j) :=
      integrable_finsetSum _ fun j _ ↦ hlr j
    have hpt : ∀ y : ℝ^3,
        (Stationary.representative u y i - forcing (farField Ubar) y i +
          ∑ j, (farField Ubar + Stationary.representative u) y j *
            (∂[j] (fun z ↦ farField Ubar z i) y +
              Stationary.gradientRepresentative u y i j)) *
          Stationary.representative φ y i +
        ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
            Stationary.gradientRepresentative u y i j -
            if j = i then rieszPressure (farField Ubar + Stationary.representative u) y
              else 0) *
          Stationary.gradientRepresentative φ y i j =
        ((Stationary.representative u y i - forcing (farField Ubar) y i) *
            Stationary.representative φ y i +
          ∑ j, ((1 / 2 : ℝ) * (y j * Stationary.representative u y i) +
              Stationary.gradientRepresentative u y i j -
              (farField Ubar + Stationary.representative u) y i *
                (farField Ubar + Stationary.representative u) y j -
              if j = i then rieszPressure (farField Ubar + Stationary.representative u) y
                else 0) *
            Stationary.gradientRepresentative φ y i j) +
        ∑ j, ((farField Ubar + Stationary.representative u) y j *
            (∂[j] (fun z ↦ farField Ubar z i) y +
              Stationary.gradientRepresentative u y i j) *
            Stationary.representative φ y i +
          (farField Ubar + Stationary.representative u) y j *
            (farField Ubar + Stationary.representative u) y i *
            Stationary.gradientRepresentative φ y i j) := fun y ↦ convective_algebra
    refine ⟨(hI.add hsum).congr (.of_forall fun y ↦ (hpt y).symm), ?_⟩
    rw [integral_congr_ae (.of_forall hpt), integral_add hI hsum, h0, zero_add,
      integral_finsetSum _ fun j _ ↦ hlr j]
    exact (Finset.sum_congr rfl fun j _ ↦ integral_add (I1 j) (I2 j)).trans S
  exact ⟨fun i ↦ (key i).1, Finset.sum_eq_zero fun i _ ↦ (key i).2⟩

end NavierStokes.Nonuniqueness.Exact
