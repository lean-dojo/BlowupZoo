/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.Mollified
public import PDE.Spaces.Sobolev.Calculus.Product.Algebra
public import PDE.Spaces.Sobolev.Calculus.Slicing.HigherOrder
public import PDE.Spaces.Sobolev.Calculus.Product.WholeSpaceMultiplier
public import PDE.Analysis.Integration.EnergyDivergenceForm
public import PDE.Spaces.Sobolev.Approximation.Mollification.DriftCommutator
public import PDE.Spaces.Sobolev.Approximation.Mollification.TopOrderRecovery
import PDE.Analysis.MeasureTheory.Lp.EuclideanFields
import PDE.FDeriv.PartialDeriv.Regularity
import PDE.FDeriv.PartialDeriv.Support
import PDE.FDeriv.PartialDeriv.Support.Iterated
import PDE.Fluid.NavierStokes.RieszPressure.Smooth
import PDE.Fluid.NavierStokes.Stationary.SolenoidalDensity
import PDE.Spaces.Sobolev.Approximation.Density.SmoothFields
import PDE.Spaces.Sobolev.Inequalities.Ladyzhenskaya.WholeSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The induction on `k`: `U_near ∈ Hᵏ` gives `U_near ∈ H^{k+1}`, for `k ⩾ 2`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, pp. 11-13, from (2.10) to "We
conclude by induction that `U_near ∈ H^∞`".

## Motivation

The near field `U_near` is in `H¹`. Why is it in every `Hᵏ`? The paper proves `H²` by difference
quotients and then goes from `Hᵏ` to `H^{k+1}` for `k ⩾ 2` with the mollified equation (2.9).
This module is the step from `Hᵏ` to `H^{k+1}`.

## The idea

Mollify with `ρ_ε` and differentiate `k` times, which gives (2.15). All derivatives go to the
kernel, so (2.15) is (2.9) for the kernel `∂^α ρ_ε`. The commutator and the nonlinear term are
one derivative of functions that are bounded in `L²` uniformly in `ε`, by (2.10) and (2.13).
The energy estimate (pair with `χ_R ∇ᵏu^ε`, let `R → ∞`) then bounds `∇^{k+1}u^ε` in `L²`
uniformly in `ε`, and a weak limit gives `∇^{k+1}U_near ∈ L²`.

## Main results

* `exists_wkpSpace_mul_farField_add` (scope: all `U_near` with components in `Hᵏ`, `k ⩾ 2`):
  the products `ŨᵢŨⱼ` are in `Hᵏ`, with norm at most `C (1 + ‖U_near‖_{Hᵏ})²`. This is what
  (2.12) and (2.13) give.
* `mollified_derivativeWord_mul_le` (all `V`, `W ∈ Hᵏ(ℝ³)`, all words `α`, `β` of at most `k - 1`
  derivatives, all mollifiers and all `ε > 0`): (2.12),
  `‖ρ_ε ∗ (∂^αV ∂^βW)‖_{L²} ≤ ‖∂^αV‖_{L⁴} ‖∂^βW‖_{L⁴} ≤ ¼ ‖V‖_{Hᵏ} ‖W‖_{Hᵏ}`.
* `exists_mollified_flux_le` (the same scope as the first result, all mollifiers and all `ε > 0`):
  (2.13) for each term `∂^γ(ρ_ε ∗ (ŨᵢŨⱼ))`, uniformly in `ε`.
* `sum_partialDeriv_convolution_representative_eq_zero` (all smooth compactly supported
  kernels): "`u^ε` is divergence-free".
* `nearField_mollified_derivative` (all smooth compactly supported kernels `ρ`, all words `l :: β`):
  equation (2.15) for one component, with the commutator and the nonlinear term written as one
  derivative `∂ₗ`.
* `exists_integral_sq_partialDeriv_convolution_le` (all `U_near` with components in `Hᵏ`,
  `k ⩾ 2`, all mollifiers): the derivatives of order `k + 1` of `u^ε` are bounded in `L²`
  uniformly in `ε ∈ (0, 1)`.
* `exists_wkpSpace_succ_nearField` (the same scope): the components of `U_near` are in
  `H^{k+1}`.
* `exists_wkpSpace_nearField` (all `U_near` with components in `H²`): the components of
  `U_near` are in every `Hᵐ`.

## Readings

"`ρ_ε ∗ Π(Ũ·∇Ũ)`" is `ρ_ε ∗ (Ũ·∇Ũ) + ∇(ρ_ε ∗ P)` with the Riesz pressure `P` of p. 11
(`nearField_mollified_component`). The gradient is orthogonal to the divergence-free `∇ᵏu^ε`, so the
energy estimate needs the bound (2.13) for `∇^{k-1}(ρ_ε ∗ (Ũ·∇Ũ))` only, without the projection, and
this bound is `ŨᵢŨⱼ ∈ Hᵏ` with (2.11) (`exists_mollified_flux_le`). The norm `‖U_near‖_{Hᵏ}` is the
sum of the norms of the three components. The weak limit is taken for each derivative of order
`k + 1` (`SobolevSpace.Approximation.exists_wkpSpace_succ_of_bounded_convolution`).

## Relations

Uses `nearField_mollified_component`, `PDE.Analysis.driftCommutator_iteratedPartialDeriv`,
`SobolevSpace.Approximation.integral_sq_convolution_iteratedPartialDeriv_driftKernel_le`
((2.10)), `SobolevSpace.Approximation.integral_sq_convolution_iteratedPartialDeriv_scaled_le`
((2.11)), `PDE.Analysis.integral_energy_le_of_divergence_form_components` and the products
`SobolevSpace.GraphSpace.multiplication`, `wkMultiplication` of PDEAtlas.
`mollified_derivativeWord_mul_le` uses
`SobolevSpace.Approximation.integral_sq_convolution_mul_scaled_le`,
`SobolevSpace.Inequalities.norm_l4EmbeddingThree_apply_le` and
`SobolevSpace.GraphSpace.derivativeWordCLM`; the proof of `exists_mollified_flux_le` does not use
`mollified_derivativeWord_mul_le`, because the product estimate in `Hᵏ` contains both of the paper's
cases.

## What stays open

Nothing in this module. The base case `U_near ∈ H²` is in the module `BaseCase`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open ContinuousLinearMap (mul)
open PDE (iteratedPartialDeriv)
open PDE.Analysis
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open scoped ContDiff Topology InnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert
  Convolution ENNReal

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {Ubar A : ℝ^3 → ℝ^3} (hP : ApproximateSolution.Profile Ubar A) {u : H}
  (hu : Stationary.divergenceCLM u = 0)
  (hweak : WeakProfileEquation (farField Ubar + Stationary.representative u))

include hP in
/-- **The products `ŨᵢŨⱼ` are in `Hᵏ` when `U_near` is, for `k ⩾ 2`, with a bound** (p. 11,
(2.12) and (2.13)). With `Ũ = U_far + U_near` and `k = m + 2`: if `Vᵢ ∈ Hᵏ(ℝ³)` are the
components of `U_near`, then every product `ŨᵢŨⱼ` is in the class of a member `G` of `Hᵏ(ℝ³)`
with `‖G‖ ≤ C (1 + Σₖ ‖Vₖ‖)²`, and `C` depends on `U_far` and `k` only. The product of two
components of `U_far` is smooth with all derivatives in `L²`; the mixed products are in `Hᵏ`
because the derivatives of `U_far` are bounded ("all of the terms where at least one of `s`,
`t` is `far` have `L²`-norm bounded by `1 + ‖U_near‖_{Hᵏ}`"); and `Hᵏ(ℝ³)` is an algebra for
`k ⩾ 2` (the terms with `s = t = near`, bounded by `‖U_near‖²_{Hᵏ}`). -/
theorem exists_wkpSpace_mul_farField_add (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H) (V : Fin 3 → W^{m + 2,2}(ℝ^3)),
      (∀ i, baseRepresentative (V i) =ᵐ[volume] baseRepresentative (u i)) → ∀ i j : Fin 3,
      ∃ G : W^{m + 2,2}(ℝ^3), baseRepresentative G =ᵐ[volume] (fun y ↦
          (farField Ubar + Stationary.representative u) y i *
            (farField Ubar + Stationary.representative u) y j) ∧
        ‖G‖ ≤ C * (1 + ∑ k, ‖V k‖) ^ 2 := by
  have hW := contDiff_farField hP.contDiffOn
  have hWbd := exists_bound_iteratedFDeriv_farField hP.contDiffOn hP.divergenceFree
    hP.A_homogeneous hP.A_contDiffAt hP.farField
  obtain ⟨-, -, hDk, -, h4⟩ := farField_integrability hP.contDiffOn hP.divergenceFree
    hP.A_homogeneous hP.A_contDiffAt hP.farField
  have hWj (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ farField Ubar x j) :=
    Stationary.contDiff_component hW j
  have hWtop (j : Fin 3) (l : ℕ) :
      MemLp (iteratedFDeriv ℝ l (fun x ↦ farField Ubar x j)) ⊤ volume := by
    obtain ⟨C, hC⟩ := hWbd l
    exact PDE.memLp_top_iteratedFDeriv_of_bound (hWj j) l fun x ↦
      (PDE.norm_iteratedFDeriv_component_le hW j l x).trans (hC x)
  have hBB (i j : Fin 3) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ farField Ubar x i * farField Ubar x j) :=
    (hWj i).mul (hWj j)
  have hBBmem (i j : Fin 3) (l : ℕ) :
      MemLp (iteratedFDeriv ℝ l (fun x ↦ farField Ubar x i * farField Ubar x j)) 2 volume :=
    memLp_iteratedFDeriv_mul_component hW h4 hWbd hDk i j l
  have hk : ((3 : ℕ) : ℝ) < 2 * ((m + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set Aj : Fin 3 → W^{m + 2,⊤}(ℝ^3) := fun j ↦
    wkpOfContDiff (fun x ↦ farField Ubar x j) (hWj j) fun l _ ↦ hWtop j l with hAj
  set BB : Fin 3 → Fin 3 → W^{m + 2,2}(ℝ^3) := fun i j ↦
    wkpOfContDiff (fun x ↦ farField Ubar x i * farField Ubar x j) (hBB i j)
      fun l _ ↦ hBBmem i j l with hBBdef
  -- The constants.
  set c₀ : ℝ := ∑ i, ∑ j, ‖BB i j‖ with hc₀
  set c₁ : ℝ := wkTopMultiplierNormBound 3 (m + 2) * ∑ i, ‖Aj i‖ with hc₁
  obtain ⟨Cm, hCm⟩ := exists_product_bound (n := 3) (k := m + 2) hk
  set c₂ : ℝ := max Cm 0 with hc₂
  have hw0 := wkTopMultiplierNormBound_nonneg 3 (m + 2)
  have hc₀0 : 0 ≤ c₀ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  have hc₁0 : 0 ≤ c₁ := mul_nonneg hw0 (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
  have hc₂0 : 0 ≤ c₂ := le_max_right _ _
  refine ⟨c₀ + 2 * c₁ + c₂, by positivity, fun u V hV i j ↦ ?_⟩
  set M1 : W^{m + 2,2}(ℝ^3) := wkMultiplication (m + 2) (Aj i) (V j) with hM1
  set M2 : W^{m + 2,2}(ℝ^3) := wkMultiplication (m + 2) (Aj j) (V i) with hM2
  set M3 : W^{m + 2,2}(ℝ^3) := multiplication hk (V i) (V j) with hM3
  refine ⟨BB i j + M1 + M2 + M3, ?_, ?_⟩
  · have e1 := baseRepresentative_wkpOfContDiff (p := 2) (k := m + 2)
      (fun x ↦ farField Ubar x i * farField Ubar x j) (hBB i j) fun l _ ↦ hBBmem i j l
    have eA (j : Fin 3) := baseRepresentative_wkpOfContDiff (p := ⊤) (k := m + 2)
      (fun x ↦ farField Ubar x j) (hWj j) fun l _ ↦ hWtop j l
    have e2 := wkMultiplication_base_ae (m + 2) (Aj i) (V j)
    have e3 := wkMultiplication_base_ae (m + 2) (Aj j) (V i)
    have e4 := multiplication_ae hk (V i) (V j)
    have a1 := baseRepresentative_add_ae (BB i j + M1 + M2) M3
    have a2 := baseRepresentative_add_ae (BB i j + M1) M2
    have a3 := baseRepresentative_add_ae (BB i j) M1
    simp only [domainMeasure, Measure.restrict_univ] at a1 a2 a3
    filter_upwards [a1, a2, a3, e1, e2, e3, e4, eA i, eA j, hV i, hV j]
      with x x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    rw [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11]
    simp only [Pi.add_apply, PiLp.add_apply, Stationary.representative_apply,
      Stationary.massCLM_apply]
    change _ = (farField Ubar x i + baseRepresentative (u i) x) *
      (farField Ubar x j + baseRepresentative (u j) x)
    ring
  · -- The norms of the four terms.
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k, ‖V k‖ := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun k _ ↦ norm_nonneg _
    have hVS : ∀ k, ‖V k‖ ≤ S := fun k ↦ hS ▸
      Finset.single_le_sum (f := fun k ↦ ‖V k‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
    have hAS : ∀ k, ‖Aj k‖ ≤ ∑ i, ‖Aj i‖ := fun k ↦
      Finset.single_le_sum (f := fun k ↦ ‖Aj k‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
    have n0 : ‖BB i j‖ ≤ c₀ :=
      (Finset.single_le_sum (f := fun j' ↦ ‖BB i j'‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' ↦ ∑ j', ‖BB i' j'‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
    have n1 : ∀ a b : Fin 3, ‖wkMultiplication (m + 2) (Aj a) (V b)‖ ≤ c₁ * S := fun a b ↦
      (norm_mul_wk_le (m + 2) (Aj a) (V b)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hAS a) hw0) (hVS b) (norm_nonneg _) hc₁0)
    have n3 : ‖M3‖ ≤ c₂ * S ^ 2 := by
      have h1 : ‖M3‖ ≤ Cm * ‖V i‖ * ‖V j‖ := hCm (V i) (V j)
      have h2 : ‖V i‖ * ‖V j‖ ≤ S ^ 2 := by
        rw [sq]
        exact mul_le_mul (hVS i) (hVS j) (norm_nonneg _) hS0
      calc ‖M3‖ ≤ Cm * (‖V i‖ * ‖V j‖) := by rw [← mul_assoc]; exact h1
        _ ≤ c₂ * (‖V i‖ * ‖V j‖) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ c₂ * S ^ 2 := mul_le_mul_of_nonneg_left h2 hc₂0
    rw [← hS]
    calc ‖BB i j + M1 + M2 + M3‖ ≤ ‖BB i j‖ + ‖M1‖ + ‖M2‖ + ‖M3‖ :=
          (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
            (add_le_add_left (norm_add_le _ _) _)) _)
      _ ≤ c₀ + c₁ * S + c₁ * S + c₂ * S ^ 2 :=
          add_le_add (add_le_add (add_le_add n0 (n1 i j)) (n1 j i)) n3
      _ ≤ (c₀ + 2 * c₁ + c₂) * (1 + S) ^ 2 := by
          nlinarith [mul_nonneg hc₀0 hS0, mul_nonneg hc₁0 hS0, mul_nonneg hc₂0 hS0,
            mul_nonneg hc₀0 (sq_nonneg S), mul_nonneg hc₁0 (sq_nonneg S)]

/-- **Equation (2.12)** (p. 11): for `s = t = near` and `0 < i < k`,

`‖ρ_ε ∗ (∇ⁱU_near ⊗ ∇^{k-i}U_near)‖_{L²} ≤ ‖∇ⁱU_near‖_{L⁴} ‖∇^{k-i}U_near‖_{L⁴} ≲ ‖U_near‖²_{Hᵏ}`,

"by Young's inequality, Hölder's inequality, and the Sobolev embedding". Here `V`, `W ∈ Hᵏ(ℝ³)`
stand for two components of `U_near`, `α` and `β` are words of at most `k - 1` coordinate
derivatives, and `∂^αV`, `∂^βW ∈ H¹(ℝ³)` are `derivativeWordCLM α _ V` and
`derivativeWordCLM β _ W`; the first two clauses say that their representatives are the weak
derivatives of the representatives of `V` and `W`. The constant of "`≲`" is `1/4`:
`‖f‖_{L⁴} ≤ ½ ‖f‖_{H¹}` on `ℝ³` and `‖∂^αV‖_{H¹} ≤ ‖V‖_{Hᵏ}`. The projection `Π` is not in the
statement, as in `exists_mollified_flux_le`. -/
theorem mollified_derivativeWord_mul_le {k : ℕ} (V W : W^{k,2}(ℝ^3)) (α β : List (Fin 3))
    (hα : α.length + 1 ≤ k) (hβ : β.length + 1 ≤ k) (μ : Mollifier 3) {ε : ℝ} (hε : 0 < ε) :
    HasWeakDerivativeOn univ α (baseRepresentative V)
        (baseRepresentative (derivativeWordCLM α hα V)) ∧
      HasWeakDerivativeOn univ β (baseRepresentative W)
        (baseRepresentative (derivativeWordCLM β hβ W)) ∧
      ∫ x, ((fun y ↦ baseRepresentative (derivativeWordCLM α hα V) y *
          baseRepresentative (derivativeWordCLM β hβ W) y) ⋆[mul ℝ ℝ, volume]
            scaled μ ε) x ^ 2 ≤
        (lpNorm (baseRepresentative (derivativeWordCLM α hα V)) 4 volume *
          lpNorm (baseRepresentative (derivativeWordCLM β hβ W)) 4 volume) ^ 2 ∧
      lpNorm (baseRepresentative (derivativeWordCLM α hα V)) 4 volume *
          lpNorm (baseRepresentative (derivativeWordCLM β hβ W)) 4 volume ≤
        ‖V‖ * ‖W‖ / 4 := by
  have h4 : ∀ Z : H¹(ℝ^3), lpNorm (baseRepresentative Z) 4 volume ≤ ‖Z‖ / 2 := fun Z ↦ by
    rw [← toReal_eLpNorm, ← Inequalities.norm_l4EmbeddingThree_apply]
    exact Inequalities.norm_l4EmbeddingThree_apply_le Z
  have hV := (h4 (derivativeWordCLM α hα V)).trans
    (div_le_div_of_nonneg_right (norm_derivativeWordCLM_apply_le α hα V) (by norm_num))
  have hW := (h4 (derivativeWordCLM β hβ W)).trans
    (div_le_div_of_nonneg_right (norm_derivativeWordCLM_apply_le β hβ W) (by norm_num))
  refine ⟨?_, ?_, integral_sq_convolution_mul_scaled_le μ hε (Inequalities.memLp_four_H1 _)
    (Inequalities.memLp_four_H1 _), ?_⟩
  · rw [baseRepresentative_derivativeWordCLM]
    exact V.property.hasWeakDerivativeOn_list α (by omega)
  · rw [baseRepresentative_derivativeWordCLM]
    exact W.property.hasWeakDerivativeOn_list β (by omega)
  · calc lpNorm (baseRepresentative (derivativeWordCLM α hα V)) 4 volume *
          lpNorm (baseRepresentative (derivativeWordCLM β hβ W)) 4 volume
        ≤ ‖V‖ / 2 * (‖W‖ / 2) := mul_le_mul hV hW lpNorm_nonneg (by positivity)
      _ = ‖V‖ * ‖W‖ / 4 := by ring

include hP in
/-- **Equation (2.13)** (p. 11), for `k = m + 2 ⩾ 2`, term by term and in squares: if
`Vᵢ ∈ Hᵏ(ℝ³)` are the components of `U_near`, then for every word `γ` of at most `k` coordinate
derivatives

`‖∂^γ(ρ_ε ∗ (ŨᵢŨⱼ))‖_{L²} ≤ C (1 + Σₖ ‖Vₖ‖_{Hᵏ})²`,

with `C` independent of `ε` and of `U_near`. The components of `∇^{k-1}(ρ_ε ∗ (Ũ·∇Ũ))` are the
sums over `j` of these terms with `γ = β ++ [j]`, `|β| = k - 1`. It is
`exists_wkpSpace_mul_farField_add` with (2.11). The projection `Π` is not in the statement: in
the energy estimate the gradient part of `Π(Ũ·∇Ũ)` is orthogonal to `∇ᵏu^ε`. -/
theorem exists_mollified_flux_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H) (V : Fin 3 → W^{m + 2,2}(ℝ^3)),
      (∀ i, baseRepresentative (V i) =ᵐ[volume] baseRepresentative (u i)) →
      ∀ (μ : Mollifier 3) (ε : ℝ), 0 < ε → ∀ γ : List (Fin 3), γ.length ≤ m + 2 →
      ∀ i j : Fin 3,
        ∫ x, ((fun y ↦ (farField Ubar + Stationary.representative u) y i *
            (farField Ubar + Stationary.representative u) y j) ⋆[mul ℝ ℝ, volume]
              iteratedPartialDeriv γ (scaled μ ε)) x ^ 2 ≤
          (C * (1 + ∑ k, ‖V k‖) ^ 2) ^ 2 := by
  obtain ⟨C, hC0, hN⟩ := exists_wkpSpace_mul_farField_add hP m
  refine ⟨C, hC0, fun u V hV μ ε hε γ hγ i j ↦ ?_⟩
  obtain ⟨G, hG, hGn⟩ := hN u V hV i j
  exact (integral_sq_convolution_iteratedPartialDeriv_scaled_le G hG γ hγ μ hε).2.trans
    (pow_le_pow_left₀ (norm_nonneg _) hGn 2)

include hP in
/-- "`F ∈ H^∞(ℝ³)`" (p. 10), as members of the Sobolev spaces: every component of the forcing
is in the class of a member of `Hᵏ(ℝ³)`. -/
theorem exists_wkpSpace_forcing_farField (k : ℕ) (i : Fin 3) :
    ∃ G : W^{k,2}(ℝ^3), baseRepresentative G =ᵐ[volume] fun y ↦ forcing (farField Ubar) y i := by
  have hSc : ContDiff ℝ (⊤ : ℕ∞) (forcing (farField Ubar)) :=
    contDiff_forcing (contDiff_farField hP.contDiffOn)
  have hS : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ forcing (farField Ubar) x i) :=
    Stationary.contDiff_component hSc i
  have hSmem (l : ℕ) :
      MemLp (iteratedFDeriv ℝ l (fun x ↦ forcing (farField Ubar) x i)) 2 volume :=
    (memLp_iteratedFDeriv_forcing_farField hP.contDiffOn hP.divergenceFree hP.A_homogeneous
      hP.A_contDiffAt hP.farField l).of_le
      ((hS.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable)
      (.of_forall fun x ↦ PDE.norm_iteratedFDeriv_component_le hSc i l x)
  exact ⟨wkpOfContDiff (fun x ↦ forcing (farField Ubar) x i) hS fun l _ ↦ hSmem l,
    baseRepresentative_wkpOfContDiff _ _ _⟩

include hu in
/-- "`u^ε` is divergence-free" (p. 10, after (2.8)), for every smooth compactly supported
kernel `κ` in the place of `ρ_ε`: `Σᵢ ∂ᵢ(U_near,ᵢ ∗ κ) = 0` at every point. -/
theorem sum_partialDeriv_convolution_representative_eq_zero {κ : ℝ^3 → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (x : ℝ^3) :
    ∑ i, ∂[i] ((fun y ↦ Stationary.representative u y i) ⋆[mul ℝ ℝ, volume] κ) x = 0 := by
  have hψ : ContDiff ℝ ∞ (fun y ↦ κ (x - y)) := hκ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport (fun y ↦ κ (x - y)) :=
    hκc.comp_homeomorph (Homeomorph.subLeft x)
  have h := Stationary.sum_integral_base_mul_partialDeriv_eq_zero u hu hψ hψc
  have hpd : ∀ (i : Fin 3) (y : ℝ^3), ∂[i] (fun z ↦ κ (x - z)) y = -∂[i] κ (x - y) :=
    fun i y ↦ by
      have h1 := iteratedPartialDeriv_comp_const_sub [i] hκ x y
      simpa [iteratedPartialDeriv] using h1
  have hloc : ∀ i : Fin 3, LocallyIntegrable (fun y ↦ Stationary.representative u y i) volume :=
    fun i ↦ ((Stationary.memLp_representative u).eval_piLp i).locallyIntegrable one_le_two
  have hi : ∀ i : Fin 3,
      ∂[i] ((fun y ↦ Stationary.representative u y i) ⋆[mul ℝ ℝ, volume] κ) x =
        -∫ y, (wkpBaseCoordinateCLM (u i) : ℝ^3 → ℝ) y * ∂[i] (fun z ↦ κ (x - z)) y :=
    fun i ↦ by
      have h1 := convolution_partialDeriv_right (fun y ↦ Stationary.representative u y i) κ
        (hloc i) hκc (hκ.of_le (by simp)) i x
      rw [← integral_neg]
      refine h1.trans (integral_congr_ae (.of_forall fun y ↦ ?_))
      beta_reduce
      rw [hpd, mul_neg, neg_neg]
      rfl
  simp only [hi, Finset.sum_neg_distrib, h, neg_zero]

include hP hu hweak in
/-- **Equation (2.15)** (p. 12), for one component, a smooth compactly supported kernel `ρ` in
the place of `ρ_ε` and a word `l :: β` of `k` coordinate derivatives. Every derivative is on the
kernel: `∂^α u^ε = U_near ∗ ∂^α ρ`. With `v = U_near,ᵢ ∗ ∂ₗ∂^β ρ`,

`-(1 + k)/2 v - ½ ξ·∇v - Δv = Fᵢ ∗ ∂ₗ∂^β ρ + ∂ₗ(-½ U_near,ᵢ ∗ ∂^β K - Σⱼ (ŨᵢŨⱼ) ∗ ∂ⱼ∂^β ρ)
  - ∂ᵢ(P ∗ ∂ₗ∂^β ρ)`,

where `K = div (z ρ(z))` is the kernel of the commutator, so that `-U_near,ᵢ ∗ ∂^β K` is
`∂^β [ρ∗, ξ·∇]U_near,ᵢ`. It is (2.9) for the kernel `∂ₗ∂^β ρ`: the commutator for this kernel
is `k v - U_near,ᵢ ∗ ∂ₗ∂^β K` (`PDE.Analysis.driftCommutator_iteratedPartialDeriv`), which
changes the coefficient `-½` into `-(1 + k)/2`. -/
theorem nearField_mollified_derivative (i l : Fin 3) (β : List (Fin 3)) {ρ : ℝ^3 → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) (x : ℝ^3) :
    -((1 + ((β.length + 1 : ℕ) : ℝ)) / 2) *
          ((fun y ↦ Stationary.representative u y i) ⋆[mul ℝ ℝ, volume]
            iteratedPartialDeriv (l :: β) ρ) x -
        (1 / 2 : ℝ) * fderiv ℝ ((fun y ↦ Stationary.representative u y i) ⋆[mul ℝ ℝ, volume]
          iteratedPartialDeriv (l :: β) ρ) x x -
        PDE.laplacian ((fun y ↦ Stationary.representative u y i) ⋆[mul ℝ ℝ, volume]
          iteratedPartialDeriv (l :: β) ρ) x =
      ((fun y ↦ forcing (farField Ubar) y i) ⋆[mul ℝ ℝ, volume]
          iteratedPartialDeriv (l :: β) ρ) x +
        (-(1 / 2 : ℝ) * ∂[l] ((fun y ↦ Stationary.representative u y i) ⋆[mul ℝ ℝ, volume]
            iteratedPartialDeriv β (driftKernel ρ)) x -
          ∑ j, ∂[l] ((fun y ↦ (farField Ubar + Stationary.representative u) y i *
            (farField Ubar + Stationary.representative u) y j) ⋆[mul ℝ ℝ, volume]
              iteratedPartialDeriv (j :: β) ρ) x) -
        ∂[i] (rieszPressure (farField Ubar + Stationary.representative u) ⋆[mul ℝ ℝ, volume]
          iteratedPartialDeriv (l :: β) ρ) x := by
  have hκ : ContDiff ℝ ∞ (iteratedPartialDeriv (l :: β) ρ) :=
    PDE.contDiff_top_iteratedPartialDeriv hρ (l :: β)
  have hκc : HasCompactSupport (iteratedPartialDeriv (l :: β) ρ) :=
    hρc.iteratedPartialDeriv (l :: β)
  have hβρ : ContDiff ℝ ∞ (iteratedPartialDeriv β ρ) :=
    PDE.contDiff_top_iteratedPartialDeriv hρ β
  have hK : ContDiff ℝ ∞ (iteratedPartialDeriv β (driftKernel ρ)) :=
    PDE.contDiff_top_iteratedPartialDeriv (contDiff_driftKernel hρ) β
  have hui : LocallyIntegrable (fun y ↦ Stationary.representative u y i) volume :=
    ((Stationary.memLp_representative u).eval_piLp i).locallyIntegrable one_le_two
  have hN : ∀ j : Fin 3, LocallyIntegrable (fun y ↦
      (farField Ubar + Stationary.representative u) y i *
        (farField Ubar + Stationary.representative u) y j) volume := fun j ↦
    (memLp_two_mul_of_memLp_four (memLp_four_farField_add hP u) i j).locallyIntegrable one_le_two
  have h := nearField_mollified_component hP hu hweak i hκ hκc x
  have hc := driftCommutator_iteratedPartialDeriv hui hρ hρc (l :: β) x
  have hK1 : ((fun y ↦ Stationary.representative u y i) ⋆[mul ℝ ℝ, volume]
      iteratedPartialDeriv (l :: β) (driftKernel ρ)) x =
      ∂[l] ((fun y ↦ Stationary.representative u y i) ⋆[mul ℝ ℝ, volume]
        iteratedPartialDeriv β (driftKernel ρ)) x :=
    (convolution_partialDeriv_right _ _ hui
      ((hasCompactSupport_driftKernel hρc).iteratedPartialDeriv β) (hK.of_le (by simp)) l x).symm
  have hN1 : ∀ j : Fin 3, ∂[j] ((fun y ↦ (farField Ubar + Stationary.representative u) y i *
      (farField Ubar + Stationary.representative u) y j) ⋆[mul ℝ ℝ, volume]
        iteratedPartialDeriv (l :: β) ρ) x =
      ∂[l] ((fun y ↦ (farField Ubar + Stationary.representative u) y i *
        (farField Ubar + Stationary.representative u) y j) ⋆[mul ℝ ℝ, volume]
          iteratedPartialDeriv (j :: β) ρ) x := fun j ↦ by
    have hcomm : (fun y ↦ ∂[j] (iteratedPartialDeriv (l :: β) ρ) y) =
        fun y ↦ ∂[l] (iteratedPartialDeriv (j :: β) ρ) y :=
      PDE.partialDeriv_partialDeriv_comm_of_contDiff j l (hβρ.of_le (by simp))
    have h1 := convolution_partialDeriv_right _ _ (hN j) hκc (hκ.of_le (by simp)) j x
    have h2 := convolution_partialDeriv_right _ _ (hN j) (hρc.iteratedPartialDeriv (j :: β))
      ((PDE.contDiff_top_iteratedPartialDeriv hρ (j :: β)).of_le (by simp)) l x
    rw [hcomm] at h1
    exact h1.trans h2.symm
  simp only [hN1] at h
  rw [hc, hK1] at h
  simp only [List.length_cons] at h
  push_cast at h ⊢
  linear_combination h

/-- If `E ≤ B + S √E` with `E ≥ 0`, then `E ≤ 2 B + S²`: "`‖∇^{k+1}u^ε‖² ≲ 1 +
‖∇^{k+1}u^ε‖`" gives a bound (p. 13). -/
theorem le_of_le_add_mul_sqrt {E B S : ℝ} (hE : 0 ≤ E) (h : E ≤ B + S * √E) :
    E ≤ 2 * B + S ^ 2 := by
  have hs := Real.sq_sqrt hE
  nlinarith [sq_nonneg (√E - S), Real.sqrt_nonneg E]

include hP hu hweak in
/-- **The uniform bound of the induction step** (pp. 12-13): "we conclude a uniform bound on
`‖u^ε‖_{H^{k+1}}` independent of `ε`". If every component of `U_near` is in `Hᵏ(ℝ³)` with
`k = m + 2`, then for a mollifier `ρ` there is a constant `C` with

`∫ (∂ⱼ∂^α u^ε_i)² ≤ C²` for all words `α` of length `k`, all `i`, `j` and all `ε ∈ (0, 1)`,

where `∂^α u^ε_i = U_near,ᵢ ∗ ∂^α ρ_ε`. It is the energy estimate
`PDE.Analysis.integral_energy_le_of_divergence_form_components` for (2.15), with the bounds
(2.10) for the commutator, (2.11) for `∇ᵏu^ε` and `∇ᵏF^ε`, and `ŨᵢŨⱼ ∈ Hᵏ` for the nonlinear
term. The coefficient `¼ - k/2` of `‖∇ᵏu^ε‖²` is negative and goes to the right side. -/
theorem exists_integral_sq_partialDeriv_convolution_le {m : ℕ}
    (hreg : ∀ i, ∃ V : W^{m + 2,2}(ℝ^3),
      baseRepresentative V =ᵐ[volume] baseRepresentative (u i)) (μ : Mollifier 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : List (Fin 3), α.length = m + 2 → ∀ (i j : Fin 3) (ε : ℝ),
      0 < ε → ε < 1 →
      ∫ x, (∂[j] ((fun y ↦ Stationary.representative u y i) ⋆[mul ℝ ℝ, volume]
        iteratedPartialDeriv α (scaled μ ε)) x) ^ 2 ≤ C ^ 2 := by
  obtain ⟨CN, -, hN⟩ := exists_wkpSpace_mul_farField_add hP m
  choose FV hFV using fun i ↦ exists_wkpSpace_forcing_farField hP (m + 2) i
  choose V hV using hreg
  choose G hG using fun i j ↦ (hN u V hV i j).imp fun _ h ↦ h.1
  obtain ⟨R, hR⟩ := μ.compactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ^3)
  -- The constants, which do not depend on `ε` or on the word.
  set Av : ℝ := ∑ i, ‖V i‖ ^ 2 with hAv
  set AF : ℝ := ∑ i, ‖FV i‖ ^ 2 with hAF
  set S : ℝ := √(9 / 4 * R ^ 2 * Av) + ∑ j, √(∑ i, ‖G i j‖ ^ 2) with hS
  set B : ℝ := ((m + 2 : ℕ) : ℝ) / 2 * Av + √AF * √Av with hB
  have hAv0 : 0 ≤ Av := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hS0 : 0 ≤ S :=
    add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ ↦ Real.sqrt_nonneg _)
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (by positivity) hAv0)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨√(2 * B + S ^ 2), Real.sqrt_nonneg _, fun α hα i₀ j₀ ε hε hε1 ↦ ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  obtain ⟨l, β, rfl⟩ : ∃ l β, α = l :: β := by
    cases α with
    | nil => simp at hα
    | cons l β => exact ⟨l, β, rfl⟩
  have hβ : β.length + 1 = m + 2 := by simpa using hα
  -- The kernels.
  set ρ : ℝ^3 → ℝ := scaled μ ε with hρdef
  have hρ : ContDiff ℝ ∞ ρ := scaled_contDiff μ
  have hρc : HasCompactSupport ρ := scaled_hasCompactSupport μ hε
  set κ : ℝ^3 → ℝ := iteratedPartialDeriv (l :: β) ρ with hκdef
  have hκ : ContDiff ℝ ∞ κ := PDE.contDiff_top_iteratedPartialDeriv hρ (l :: β)
  have hκc : HasCompactSupport κ := hρc.iteratedPartialDeriv (l :: β)
  have hK : ContDiff ℝ ∞ (iteratedPartialDeriv β (driftKernel ρ)) :=
    PDE.contDiff_top_iteratedPartialDeriv (contDiff_driftKernel hρ) β
  have hKc : HasCompactSupport (iteratedPartialDeriv β (driftKernel ρ)) :=
    (hasCompactSupport_driftKernel hρc).iteratedPartialDeriv β
  have hρj : ∀ j : Fin 3, ContDiff ℝ ∞ (iteratedPartialDeriv (j :: β) ρ) := fun j ↦
    PDE.contDiff_top_iteratedPartialDeriv hρ (j :: β)
  have hρjc : ∀ j : Fin 3, HasCompactSupport (iteratedPartialDeriv (j :: β) ρ) := fun j ↦
    hρc.iteratedPartialDeriv (j :: β)
  -- The functions that are mollified.
  set uc : Fin 3 → ℝ^3 → ℝ := fun i y ↦ Stationary.representative u y i with hucdef
  set Nf : Fin 3 → Fin 3 → ℝ^3 → ℝ := fun i j y ↦
    (farField Ubar + Stationary.representative u) y i *
      (farField Ubar + Stationary.representative u) y j with hNdef
  set Ff : Fin 3 → ℝ^3 → ℝ := fun i y ↦ forcing (farField Ubar) y i with hFdef
  set Pr : ℝ^3 → ℝ := rieszPressure (farField Ubar + Stationary.representative u) with hPrdef
  have hV' : ∀ i, baseRepresentative (V i) =ᵐ[volume] uc i := fun i ↦ hV i
  have huc2 : ∀ i, MemLp (uc i) 2 volume := fun i ↦
    (Stationary.memLp_representative u).eval_piLp i
  have hucl : ∀ i, LocallyIntegrable (uc i) volume := fun i ↦
    (huc2 i).locallyIntegrable one_le_two
  have hN2 : ∀ i j, MemLp (Nf i j) 2 volume := fun i j ↦
    memLp_two_mul_of_memLp_four (memLp_four_farField_add hP u) i j
  have hNl : ∀ i j, LocallyIntegrable (Nf i j) volume := fun i j ↦
    (hN2 i j).locallyIntegrable one_le_two
  have hPr2 : MemLp Pr 2 volume := memLp_two_rieszPressure _
  have hPrl : LocallyIntegrable Pr volume := hPr2.locallyIntegrable one_le_two
  have hF2 : ∀ i, MemLp (Ff i) 2 volume := fun i ↦
    memLp_two_of_baseRepresentative_ae_eq (FV i) (hFV i)
  have hFl : ∀ i, LocallyIntegrable (Ff i) volume := fun i ↦
    (hF2 i).locallyIntegrable one_le_two
  -- Convolutions with smooth compactly supported kernels are smooth and square integrable.
  have hsm : ∀ {f k : ℝ^3 → ℝ}, LocallyIntegrable f volume → ContDiff ℝ ∞ k →
      HasCompactSupport k → ContDiff ℝ ∞ (f ⋆[mul ℝ ℝ, volume] k) := fun hf hk hkc ↦
    hkc.contDiff_convolution_right (mul ℝ ℝ) hf hk
  have hY : ∀ {f k : ℝ^3 → ℝ}, MemLp f 2 volume → ContDiff ℝ ∞ k → HasCompactSupport k →
      MemLp (f ⋆[mul ℝ ℝ, volume] k) 2 volume := fun hf hk hkc ↦
    (integral_sq_convolution_le hf (hk.continuous.integrable_of_hasCompactSupport hkc)).1
  -- The data of the energy estimate.
  set wf : Fin 3 → ℝ^3 → ℝ := fun i ↦ uc i ⋆[mul ℝ ℝ, volume] κ with hwf
  set g₀ : Fin 3 → ℝ^3 → ℝ := fun i ↦ Ff i ⋆[mul ℝ ℝ, volume] κ with hg₀def
  set q : ℝ^3 → ℝ := Pr ⋆[mul ℝ ℝ, volume] κ with hqdef
  set g : Option (Fin 3) → Fin 3 → ℝ^3 → ℝ := fun o i ↦
    match o with
    | none => fun y ↦
        -(1 / 2 : ℝ) • (uc i ⋆[mul ℝ ℝ, volume] iteratedPartialDeriv β (driftKernel ρ)) y
    | some j => fun y ↦ -(Nf i j ⋆[mul ℝ ℝ, volume] iteratedPartialDeriv (j :: β) ρ) y
    with hgdef
  have hw : ∀ i, ContDiff ℝ 2 (wf i) := fun i ↦ (hsm (hucl i) hκ hκc).of_le (by simp)
  have hdiv : ∀ x, ∑ i, ∂[i] (wf i) x = 0 := fun x ↦
    sum_partialDeriv_convolution_representative_eq_zero hu hκ hκc x
  have hg₀ : ∀ i, Continuous (g₀ i) := fun i ↦ (hsm (hFl i) hκ hκc).continuous
  have hg : ∀ o i, ContDiff ℝ 1 (g o i) := fun o i ↦ by
    cases o with
    | none => exact ((hsm (hucl i) hK hKc).of_le (by simp)).const_smul _
    | some j => exact ((hsm (hNl i j) (hρj j) (hρjc j)).of_le (by simp)).neg
  have hq : ContDiff ℝ 1 q := (hsm hPrl hκ hκc).of_le (by simp)
  have heq : ∀ i x, -((1 + ((β.length + 1 : ℕ) : ℝ)) / 2) * wf i x -
      (1 / 2 : ℝ) * fderiv ℝ (wf i) x x - PDE.laplacian (wf i) x =
      g₀ i x + (∑ o, ∂[l] (g o i) x) - ∂[i] q x := fun i x ↦ by
    have h := nearField_mollified_derivative hP hu hweak i l β hρ hρc x
    have e1 : ∂[l] (g none i) x = -(1 / 2 : ℝ) *
        ∂[l] (uc i ⋆[mul ℝ ℝ, volume] iteratedPartialDeriv β (driftKernel ρ)) x := by
      change ∂[l] (fun y ↦ -(1 / 2 : ℝ) •
        (uc i ⋆[mul ℝ ℝ, volume] iteratedPartialDeriv β (driftKernel ρ)) y) x = _
      rw [PDE.partialDeriv_const_smul, smul_eq_mul]
    have e2 : ∀ j, ∂[l] (g (some j) i) x =
        -∂[l] (Nf i j ⋆[mul ℝ ℝ, volume] iteratedPartialDeriv (j :: β) ρ) x := fun j ↦
      PDE.partialDeriv_fun_neg
    rw [Fintype.sum_option, e1]
    simp only [e2, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg]
    exact h
  have hw2 : ∀ i, Integrable fun x ↦ wf i x ^ 2 := fun i ↦
    (hY (huc2 i) hκ hκc).integrable_sq
  have hDw : ∀ i l', Integrable fun x ↦ ∂[l'] (wf i) x ^ 2 := fun i l' ↦ by
    have hfun : (fun x ↦ ∂[l'] (wf i) x) = (uc i ⋆[mul ℝ ℝ, volume] fun y ↦ ∂[l'] κ y) :=
      funext fun x ↦ convolution_partialDeriv_right (uc i) κ (hucl i) hκc (hκ.of_le (by simp))
        l' x
    have hm : MemLp (fun x ↦ ∂[l'] (wf i) x) 2 volume := by
      rw [hfun]
      exact hY (huc2 i) (PDE.contDiff_top_partialDeriv hκ) (hκc.partialDeriv l')
    exact hm.integrable_sq
  have hg₀2 : ∀ i, Integrable fun x ↦ g₀ i x ^ 2 := fun i ↦
    (hY (hF2 i) hκ hκc).integrable_sq
  have hg2 : ∀ o i, Integrable fun x ↦ g o i x ^ 2 := fun o i ↦ by
    cases o with
    | none => exact ((hY (huc2 i) hK hKc).const_smul (-(1 / 2 : ℝ))).integrable_sq
    | some j => exact (hY (hN2 i j) (hρj j) (hρjc j)).neg.integrable_sq
  have hq2 : Integrable fun x ↦ q x ^ 2 := (hY hPr2 hκ hκc).integrable_sq
  have key := integral_energy_le_of_divergence_form_components (w := wf) (g₀ := g₀) (g := g)
    (q := q) (c := -((1 + ((β.length + 1 : ℕ) : ℝ)) / 2)) (fun _ ↦ l) hw hdiv hg₀ hg hq heq
    hw2 hDw hg₀2 hg2 hq2
  -- The bounds (2.11), (2.10) and (2.13), uniform in `ε`.
  have hα' : (l :: β).length ≤ m + 2 := hα.le
  have bX : ∀ i, ∫ x, wf i x ^ 2 ≤ ‖V i‖ ^ 2 := fun i ↦
    (integral_sq_convolution_iteratedPartialDeriv_scaled_le (V i) (hV' i) (l :: β) hα' μ hε).2
  have bF : ∀ i, ∫ x, g₀ i x ^ 2 ≤ ‖FV i‖ ^ 2 := fun i ↦
    (integral_sq_convolution_iteratedPartialDeriv_scaled_le (FV i) (hFV i) (l :: β) hα' μ hε).2
  have bN : ∀ i j, ∫ x, g (some j) i x ^ 2 ≤ ‖G i j‖ ^ 2 := fun i j ↦ by
    have h := (integral_sq_convolution_iteratedPartialDeriv_scaled_le (G i j) (hG i j)
      (j :: β) (by simpa using hβ.le) μ hε).2
    have e : (fun x ↦ g (some j) i x ^ 2) = fun x ↦
        (Nf i j ⋆[mul ℝ ℝ, volume] iteratedPartialDeriv (j :: β) ρ) x ^ 2 :=
      funext fun x ↦ neg_sq _
    rw [e]
    exact h
  have bC : ∀ i, ∫ x, g none i x ^ 2 ≤ 9 / 4 * R ^ 2 * ‖V i‖ ^ 2 := fun i ↦ by
    obtain ⟨gβ, h, hgβ, hh, hh2, hhV⟩ :=
      exists_hasWeakDerivativeOn_pair_of_ae_eq (V i) (hV' i) β hβ.le
    have hc := (integral_sq_convolution_iteratedPartialDeriv_driftKernel_le μ hε hR hgβ hh
      hh2).2
    have e : (fun x ↦ g none i x ^ 2) = fun x ↦ (1 / 4 : ℝ) *
        (uc i ⋆[mul ℝ ℝ, volume] iteratedPartialDeriv β (driftKernel ρ)) x ^ 2 :=
      funext fun x ↦ by
        change (-(1 / 2 : ℝ) •
          (uc i ⋆[mul ℝ ℝ, volume] iteratedPartialDeriv β (driftKernel ρ)) x) ^ 2 = _
        rw [smul_eq_mul]
        ring
    have hsum : ∑ j, ∫ x, h j x ^ 2 ≤ 3 * ‖V i‖ ^ 2 := by
      calc ∑ j, ∫ x, h j x ^ 2 ≤ ∑ _j : Fin 3, ‖V i‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hhV j
        _ = 3 * ‖V i‖ ^ 2 := by simp
    have hεR : (ε * R) ^ 2 ≤ R ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg R) (pow_le_one₀ hε.le hε1.le)
    have h0 : 0 ≤ ∑ j, ∫ x, h j x ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun x ↦ sq_nonneg _
    have hn : ((3 : ℕ) : ℝ) * (ε * R) ^ 2 * ∑ j, ∫ x, h j x ^ 2 ≤
        3 * R ^ 2 * (3 * ‖V i‖ ^ 2) := by
      push_cast
      exact mul_le_mul (mul_le_mul_of_nonneg_left hεR (by norm_num)) hsum h0 (by positivity)
    rw [e, integral_const_mul]
    linarith [hc.trans hn]
  -- Collect the estimates.
  have hX0 : ∀ i, 0 ≤ ∫ x, wf i x ^ 2 := fun i ↦ integral_nonneg fun x ↦ sq_nonneg _
  have hD0 : ∀ i l', 0 ≤ ∫ x, ∂[l'] (wf i) x ^ 2 := fun i l' ↦
    integral_nonneg fun x ↦ sq_nonneg _
  have hE0 : 0 ≤ ∑ i, ∑ l', ∫ x, ∂[l'] (wf i) x ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l' _ ↦ hD0 i l'
  have hXn : 0 ≤ ∑ i, ∫ x, wf i x ^ 2 := Finset.sum_nonneg fun i _ ↦ hX0 i
  have hXA : (∑ i, ∫ x, wf i x ^ 2) ≤ Av := Finset.sum_le_sum fun i _ ↦ bX i
  have hFA : (∑ i, ∫ x, g₀ i x ^ 2) ≤ AF := Finset.sum_le_sum fun i _ ↦ bF i
  have hCA : (∑ i, ∫ x, g none i x ^ 2) ≤ 9 / 4 * R ^ 2 * Av := by
    rw [hAv, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ bC i
  have hNA : ∀ j, (∑ i, ∫ x, g (some j) i x ^ 2) ≤ ∑ i, ‖G i j‖ ^ 2 := fun j ↦
    Finset.sum_le_sum fun i _ ↦ bN i j
  have hDE : (∑ i, ∫ x, ∂[l] (wf i) x ^ 2) ≤ ∑ i, ∑ l', ∫ x, ∂[l'] (wf i) x ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (f := fun l' ↦ ∫ x, ∂[l'] (wf i) x ^ 2) (fun l' _ ↦ hD0 i l')
        (Finset.mem_univ l)
  have r1 : √(∑ i, ∫ x, g₀ i x ^ 2) * √(∑ i, ∫ x, wf i x ^ 2) ≤ √AF * √Av :=
    mul_le_mul (Real.sqrt_le_sqrt hFA) (Real.sqrt_le_sqrt hXA) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have r2 : (∑ o, √(∑ i, ∫ x, g o i x ^ 2) * √(∑ i, ∫ x, ∂[l] (wf i) x ^ 2)) ≤
      S * √(∑ i, ∑ l', ∫ x, ∂[l'] (wf i) x ^ 2) := by
    rw [Fintype.sum_option, hS, add_mul, Finset.sum_mul]
    exact add_le_add
      (mul_le_mul (Real.sqrt_le_sqrt hCA) (Real.sqrt_le_sqrt hDE) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul (Real.sqrt_le_sqrt (hNA j))
        (Real.sqrt_le_sqrt hDE) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hcoef : -((1 + ((β.length + 1 : ℕ) : ℝ)) / 2) + ((3 : ℕ) : ℝ) / 4 =
      1 / 4 - ((m + 2 : ℕ) : ℝ) / 2 := by
    rw [hβ]
    push_cast
    ring
  have hmain : (∑ i, ∑ l', ∫ x, ∂[l'] (wf i) x ^ 2) ≤
      B + S * √(∑ i, ∑ l', ∫ x, ∂[l'] (wf i) x ^ 2) := by
    have h1 := key.trans (add_le_add r1 r2)
    rw [hcoef] at h1
    have h2 : ((m + 2 : ℕ) : ℝ) / 2 * (∑ i, ∫ x, wf i x ^ 2) ≤ ((m + 2 : ℕ) : ℝ) / 2 * Av :=
      mul_le_mul_of_nonneg_left hXA (by positivity)
    rw [hB]
    linarith
  have hfin := le_of_le_add_mul_sqrt hE0 hmain
  refine le_trans ?_ hfin
  exact (Finset.single_le_sum (f := fun l' ↦ ∫ x, ∂[l'] (wf i₀) x ^ 2)
    (fun l' _ ↦ hD0 i₀ l') (Finset.mem_univ j₀)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ l', ∫ x, ∂[l'] (wf i) x ^ 2)
      (fun i _ ↦ Finset.sum_nonneg fun l' _ ↦ hD0 i l') (Finset.mem_univ i₀))

include hP hu hweak in
/-- **The induction step** (pp. 12-13): "supposing it holds for any index no greater than
`k ⩾ 2` ... we conclude `U_near ∈ H^{k+1}`". If every component of `U_near` is in `Hᵏ(ℝ³)` with
`k = m + 2`, then every component is in `H^{k+1}(ℝ³)`. The derivatives of order `k + 1` of the
mollifications are bounded in `L²` uniformly in `ε`
(`exists_integral_sq_partialDeriv_convolution_le`), and a weak limit gives the derivatives of
order `k + 1` of `U_near`
(`SobolevSpace.Approximation.exists_wkpSpace_succ_of_bounded_convolution`). -/
theorem exists_wkpSpace_succ_nearField {m : ℕ}
    (hreg : ∀ i, ∃ V : W^{m + 2,2}(ℝ^3),
      baseRepresentative V =ᵐ[volume] baseRepresentative (u i)) (i : Fin 3) :
    ∃ V : W^{m + 3,2}(ℝ^3), baseRepresentative V =ᵐ[volume] baseRepresentative (u i) := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_sq_partialDeriv_convolution_le hP hu hweak hreg
    (standardMollifier 3)
  obtain ⟨V, hV⟩ := hreg i
  exact exists_wkpSpace_succ_of_bounded_convolution V hV (standardMollifier 3) hC
    fun α hα j ε hε hε1 ↦ hbound α hα i j ε hε hε1

include hP hu hweak in
/-- **"We conclude by induction that `U_near ∈ H^∞`"** (p. 13). If every component of `U_near`
is in `H²(ℝ³)`, the base case, then every component is in `Hᵐ(ℝ³)` for every `m`, by the
induction step `exists_wkpSpace_succ_nearField`. -/
theorem exists_wkpSpace_nearField
    (hbase : ∀ i, ∃ V : W^{2,2}(ℝ^3),
      baseRepresentative V =ᵐ[volume] baseRepresentative (u i)) (m : ℕ) (i : Fin 3) :
    ∃ V : W^{m,2}(ℝ^3), baseRepresentative V =ᵐ[volume] baseRepresentative (u i) := by
  suffices h : ∀ m i, ∃ V : W^{m + 2,2}(ℝ^3),
      baseRepresentative V =ᵐ[volume] baseRepresentative (u i) by
    obtain ⟨V, hV⟩ := h m i
    exact ⟨lowerOrderCLM (by omega : m ≤ m + 2) V,
      by rw [baseRepresentative_lowerOrderCLM]; exact hV⟩
  intro m
  induction m with
  | zero => exact hbase
  | succ m ih => exact fun i ↦ exists_wkpSpace_succ_nearField hP hu hweak ih i

end NavierStokes.Nonuniqueness.Exact
