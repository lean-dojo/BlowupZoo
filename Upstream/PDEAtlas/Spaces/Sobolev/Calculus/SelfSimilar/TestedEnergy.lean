/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Spaces.Sobolev.Approximation.Density.SobolevTests
import PDE.Analysis.Calculus.Divergence
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.PartialDeriv.Regularity
import PDE.FDeriv.PartialDeriv.Smooth
import PDE.FDeriv.PartialDeriv.Support
import PDE.Spaces.Sobolev.GraphSpace.Operators.PartialDerivativeCoordinates
import PDE.Spaces.Sobolev.GraphSpace.Representatives.WholeSpaceRegularity
import PDE.Analysis.Integration.ConvolutionDrift
import Upstream.PDEAtlas.Analysis.Integration.WeightedEnergyLimit

/-!
# The energy identity of the tested self-similar equation in `H¹(ℝⁿ)`

## Motivation

A function `g ∈ H¹(ℝⁿ)` solves `(1 - n/2) g - ½ x·∇g - Δg + Σⱼ ∂ⱼNⱼ + ∂ᵢP = F` in the weak sense,
with `Nⱼ`, `P`, `F` in `L²`. Which energy identity does it satisfy, when `g` is not known to be
smooth? Hou, Wang and Yang need it for the difference quotient of the near field
(arXiv:2509.25116v3, pp. 11-12): "the weak equation may be tested against compactly supported
`H¹` fields", "we test … against `χ_R V`", "we can therefore send `R → ∞`".

## The idea

Move one derivative of the Laplacian onto `g`. The equation then reads
`∫ ((g - F) ψ + Σⱼ kⱼ ∂ⱼψ) = 0` with `kⱼ = ½ xⱼ g + ∂ⱼg - Nⱼ - δᵢⱼ P`, and all coefficients are
square integrable on compact sets. By density it may be tested with `χ A` for a cutoff `χ` and
any `A ∈ H¹(ℝⁿ)`. Take `A = g` and `χ = χ_R`. The drift term `½ ∫ χ_R g x·∇g` is
`-¼ ∫ (n χ_R + x·∇χ_R) g²` by integration by parts in `H¹`. The terms with a derivative of
`χ_R` vanish as `R → ∞` and the others converge by dominated convergence.

## Main results

* `SobolevSpace.GraphSpace.integral_tested_similarity_weak_form` (scope: all dimensions, all
  locally integrable data with the tested equation and weak derivatives `∂ⱼg`): the tested
  equation with one derivative on `g`.
* `SobolevSpace.GraphSpace.integral_tested_similarity_cutoff_mul` (all dimensions, all
  `g ∈ H¹(ℝⁿ)` and data in `L²` with the tested equation, all cutoffs `χ`, all `A ∈ H¹(ℝⁿ)`): the
  equation tested with the compactly supported `H¹` function `χ A`.
* `SobolevSpace.GraphSpace.integral_tested_similarity_of_ae_eq_zero` (the same data, all
  `A ∈ H¹(ℝⁿ)` that vanish almost everywhere outside a ball): the equation tested with `A`.
* `SobolevSpace.GraphSpace.integral_energy_eq_of_tested_similarity` (the same data): the
  energy identity `(1 - n/4) ∫ g² + Σⱼ ∫ (∂ⱼg)² = Σⱼ ∫ Nⱼ ∂ⱼg + ∫ F g + ∫ P ∂ᵢg`.

## Relations

The tested equation is the hypothesis of
`SobolevSpace.GraphSpace.DifferenceQuotient.integral_tested_similarity_forwardDifference` and
of `PDE.Analysis.mollified_similarity_eq`. Uses
`SobolevSpace.GraphSpace.integral_cutoff_mul_eq_zero_of_smooth`,
`SobolevSpace.GraphSpace.integral_mul_add_sum_mul_eq_zero_of_ae_eq_zero`,
`SobolevSpace.GraphSpace.integral_divergence_mul_mul_add_sum_eq_zero`,
`PDE.Analysis.tendsto_integral_radialCutoff_mul_add` and
`SobolevSpace.GraphSpace.integral_baseRepresentative_mul_partialDeriv`.
`PDE.Analysis.integral_energy_eq_of_similarityPairing` is the identity for a smooth solution of
the equation with a bounded drift; here the solution is in `H¹` only and the nonlinear terms
are data in `L²`.

## What stays open

A drift field in the equation. For the Navier–Stokes profile the transport term is part of the
flux `N`, and its cancellation is proved separately
(`NavierStokes.Stationary.sum_integral_convection_product_eq_zero`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open PDE (laplacian)
open PDE.Analysis SobolevSpace.Approximation
open scoped Sobolev SobolevSpace.WholeSpaceHilbert

namespace SobolevSpace.GraphSpace

variable {n : ℕ}

/-- The sum of `δᵢⱼ P cⱼ` over `j` is `P cᵢ`. -/
private theorem sum_ite_mul (i : Fin n) (P : ℝ) (c : Fin n → ℝ) :
    ∑ j, (if j = i then P else 0) * c j = P * c i := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The algebra of moving one derivative of the Laplacian onto `g`. -/
private theorem weak_form_algebra (i : Fin n) (g F P ψ L : ℝ) (y G N dψ : Fin n → ℝ) :
    (g - F) * ψ + ∑ j, ((1 / 2 : ℝ) * (y j * g) + G j - N j - if j = i then P else 0) * dψ j =
      (g * ψ + (1 / 2 : ℝ) * (g * ∑ j, dψ j * y j) - g * L - ∑ j, N j * dψ j) - F * ψ -
        P * dψ i + (g * L + ∑ j, G j * dψ j) := by
  have h1 : ∑ j, ((1 / 2 : ℝ) * (y j * g) + G j - N j - if j = i then P else 0) * dψ j =
      (1 / 2 : ℝ) * (g * ∑ j, dψ j * y j) + (∑ j, G j * dψ j) - (∑ j, N j * dψ j) -
        ∑ j, (if j = i then P else 0) * dψ j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, sum_ite_mul]
  ring

/-- **The tested self-similar equation with one derivative on the solution.** Let `g`, `F`,
`P`, `N₁, …, Nₙ` be locally integrable with

`∫ (g ψ + ½ g (y·∇ψ) - g Δψ - Σⱼ Nⱼ ∂ⱼψ) = ∫ F ψ + ∫ P ∂ᵢψ` for every test function `ψ`,

and let `G₁, …, Gₙ` be locally integrable weak derivatives `∂ⱼg`. Then for every test function

`∫ ((g - F) ψ + Σⱼ (½ yⱼ g + Gⱼ - Nⱼ - δᵢⱼ P) ∂ⱼψ) = 0`.

This is the same equation, with `-∫ g Δψ = Σⱼ ∫ Gⱼ ∂ⱼψ` and `y·∇ψ = Σⱼ yⱼ ∂ⱼψ`. -/
theorem integral_tested_similarity_weak_form {g F P : ℝ^n → ℝ} {G N : Fin n → ℝ^n → ℝ}
    (i : Fin n) (hg : LocallyIntegrable g volume) (hG : ∀ j, LocallyIntegrable (G j) volume)
    (hN : ∀ j, LocallyIntegrable (N j) volume) (hF : LocallyIntegrable F volume)
    (hP : LocallyIntegrable P volume)
    (hweak : ∀ (j : Fin n) (ψ : ℝ^n → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ y, g y * ∂[j] ψ y = -∫ y, G j y * ψ y)
    (htest : ∀ ψ : ℝ^n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ y, (g y * ψ y + (1 / 2 : ℝ) * (g y * fderiv ℝ ψ y y) - g y * laplacian ψ y -
        ∑ j, N j y * ∂[j] ψ y) = (∫ y, F y * ψ y) + ∫ y, P y * ∂[i] ψ y)
    {ψ : ℝ^n → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∫ y, ((g y - F y) * ψ y + ∑ j, ((1 / 2 : ℝ) * (y j * g y) + G j y - N j y -
      if j = i then P y else 0) * ∂[j] ψ y) = 0 := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have c0 : Continuous ψ := hψ.continuous
  have cE : Continuous fun y ↦ fderiv ℝ ψ y y := continuous_fderiv_apply_self hψ1
  have sE : HasCompactSupport fun y ↦ fderiv ℝ ψ y y := hasCompactSupport_fderiv_apply_self hψc
  have cL : Continuous (laplacian ψ) := (PDE.contDiff_laplacian_coord hψ).continuous
  have sL : HasCompactSupport (laplacian ψ) := hψc.coordinate_laplacian
  have cD : ∀ j : Fin n, Continuous (∂[j] ψ) := fun j ↦ hψ1.continuous_partialDeriv j
  have sD : ∀ j : Fin n, HasCompactSupport (∂[j] ψ) := fun j ↦ hψc.partialDeriv j
  have I : ∀ {f φ : ℝ^n → ℝ}, LocallyIntegrable f volume → Continuous φ →
      HasCompactSupport φ → Integrable fun y ↦ f y * φ y := fun hf hφ hφc ↦
    hf.integrable_smul_right_of_hasCompactSupport hφ hφc
  -- The four groups of terms are integrable.
  have iA : Integrable fun y ↦ g y * ψ y + (1 / 2 : ℝ) * (g y * fderiv ℝ ψ y y) -
      g y * laplacian ψ y - ∑ j, N j y * ∂[j] ψ y :=
    (((I hg c0 hψc).add ((I hg cE sE).const_mul _)).sub (I hg cL sL)).sub
      (integrable_finsetSum _ fun j _ ↦ I (hN j) (cD j) (sD j))
  have iF : Integrable fun y ↦ F y * ψ y := I hF c0 hψc
  have iP : Integrable fun y ↦ P y * ∂[i] ψ y := I hP (cD i) (sD i)
  have iGs : Integrable fun y ↦ ∑ j, G j y * ∂[j] ψ y :=
    integrable_finsetSum _ fun j _ ↦ I (hG j) (cD j) (sD j)
  have iB : Integrable fun y ↦ g y * laplacian ψ y + ∑ j, G j y * ∂[j] ψ y :=
    (I hg cL sL).add iGs
  have iAF : Integrable fun y ↦ g y * ψ y + (1 / 2 : ℝ) * (g y * fderiv ℝ ψ y y) -
      g y * laplacian ψ y - (∑ j, N j y * ∂[j] ψ y) - F y * ψ y := iA.sub iF
  have iAFP : Integrable fun y ↦ g y * ψ y + (1 / 2 : ℝ) * (g y * fderiv ℝ ψ y y) -
      g y * laplacian ψ y - (∑ j, N j y * ∂[j] ψ y) - F y * ψ y - P y * ∂[i] ψ y := iAF.sub iP
  -- The Laplacian term, by the weak derivatives of `g`.
  have hlap : (∫ y, g y * laplacian ψ y) = -∑ j, ∫ y, G j y * ∂[j] ψ y := by
    have e : (fun y ↦ g y * laplacian ψ y) =
        fun y ↦ ∑ j, g y * ∂[j] (fun z ↦ ∂[j] ψ z) y := funext fun y ↦ by
      rw [PDE.laplacian, Finset.mul_sum]
    rw [e, integral_finsetSum _ fun j _ ↦ I hg
      (PDE.contDiff_top_partialDeriv (PDE.contDiff_top_partialDeriv hψ)).continuous
      ((sD j).partialDeriv j), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦
      hweak j _ (PDE.contDiff_top_partialDeriv hψ) (sD j)
  have hpt : ∀ y, (g y - F y) * ψ y + ∑ j, ((1 / 2 : ℝ) * (y j * g y) + G j y - N j y -
      if j = i then P y else 0) * ∂[j] ψ y =
      (g y * ψ y + (1 / 2 : ℝ) * (g y * fderiv ℝ ψ y y) - g y * laplacian ψ y -
        ∑ j, N j y * ∂[j] ψ y) - F y * ψ y - P y * ∂[i] ψ y +
        (g y * laplacian ψ y + ∑ j, G j y * ∂[j] ψ y) := fun y ↦ by
    rw [PDE.fderiv_apply_eq_sum_partialDeriv_mul ψ y y]
    exact weak_form_algebra i _ _ _ _ _ _ _ _ _
  rw [integral_congr_ae (.of_forall hpt), integral_add iAFP iB, integral_sub iAF iP,
    integral_sub iA iF, htest ψ hψ hψc, integral_add (I hg cL sL) iGs, hlap,
    integral_finsetSum _ fun j _ ↦ I (hG j) (cD j) (sD j)]
  ring

/-- The coefficients of the weak form of the tested self-similar equation, `g - F` and
`½ yⱼ g + ∂ⱼg - Nⱼ - δᵢⱼ P`, are square integrable on compact sets when `g ∈ H¹(ℝⁿ)` and `F`,
`P`, `N₁, …, Nₙ` are square integrable. -/
private theorem memLp_tested_coefficients (U : H¹(ℝ^n)) {F P : ℝ^n → ℝ} {N : Fin n → ℝ^n → ℝ}
    (i : Fin n) (hN : ∀ j, MemLp (N j) 2 volume) (hF : MemLp F 2 volume)
    (hP : MemLp P 2 volume) :
    (∀ φ : ℝ^n → ℝ, Continuous φ → HasCompactSupport φ →
      MemLp (fun y ↦ ((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y - F y) * φ y) 2 volume) ∧
    ∀ (j : Fin n) (φ : ℝ^n → ℝ), Continuous φ → HasCompactSupport φ →
      MemLp (fun y ↦ ((1 / 2 : ℝ) * (y j * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y) +
        (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) y - N j y -
        if j = i then P y else 0) * φ y) 2 volume := by
  have hg2 : MemLp (wkpBaseCoordinateCLM U : ℝ^n → ℝ) 2 volume := memLp_two_coeFn _
  refine ⟨fun φ hφ hφc ↦ memLp_mul_of_hasCompactSupport (hg2.sub hF) hφ hφc,
    fun j φ hφ hφc ↦ ?_⟩
  have h1 : MemLp (fun y ↦ (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * (y j * φ y)) 2 volume :=
    memLp_mul_of_hasCompactSupport hg2
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul hφ) hφc.mul_left
  have h2 := memLp_mul_of_hasCompactSupport
    (memLp_two_coeFn (wkpCoordinateCLM (singleDerivIndex n j) U)) hφ hφc
  have h3 := memLp_mul_of_hasCompactSupport (hN j) hφ hφc
  have h4 : MemLp (fun y ↦ (if j = i then P y else 0) * φ y) 2 volume := by
    by_cases hji : j = i
    · simpa only [hji, ↓reduceIte] using memLp_mul_of_hasCompactSupport hP hφ hφc
    · simpa only [hji, ↓reduceIte, zero_mul] using
        (MemLp.zero' : MemLp (fun _ : ℝ^n ↦ (0 : ℝ)) 2 volume)
  exact ((((h1.const_mul (1 / 2 : ℝ)).add h2).sub h3).sub h4).ae_eq
    (.of_forall fun y ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]
      ring)

/-- The weak form of the tested self-similar equation of a function `g ∈ H¹(ℝⁿ)` with data in
`L²`, for every test function: `integral_tested_similarity_weak_form` with the weak
derivatives of `g`. -/
private theorem integral_tested_weak_form_of_H1 (U : H¹(ℝ^n)) {F P : ℝ^n → ℝ}
    {N : Fin n → ℝ^n → ℝ} (i : Fin n) (hN : ∀ j, MemLp (N j) 2 volume)
    (hF : MemLp F 2 volume) (hP : MemLp P 2 volume)
    (htest : ∀ ψ : ℝ^n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ y, ((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * ψ y +
          (1 / 2 : ℝ) * ((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * fderiv ℝ ψ y y) -
          (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * laplacian ψ y - ∑ j, N j y * ∂[j] ψ y) =
        (∫ y, F y * ψ y) + ∫ y, P y * ∂[i] ψ y)
    {ψ : ℝ^n → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∫ y, (((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y - F y) * ψ y +
      ∑ j, ((1 / 2 : ℝ) * (y j * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y) +
        (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) y - N j y -
        if j = i then P y else 0) * ∂[j] ψ y) = 0 :=
  integral_tested_similarity_weak_form i ((memLp_two_coeFn _).locallyIntegrable one_le_two)
    (fun _ ↦ (memLp_two_coeFn _).locallyIntegrable one_le_two)
    (fun j ↦ (hN j).locallyIntegrable one_le_two) (hF.locallyIntegrable one_le_two)
    (hP.locallyIntegrable one_le_two)
    (fun j _ hφ hφc ↦ by
      have h := integral_baseRepresentative_mul_partialDeriv (k := 0) (p := 2) U j hφ hφc
      rw [baseRepresentative_partialDerivCLM] at h
      exact h) htest hψ hψc

/-- **The self-similar equation tested with a cutoff times an `H¹` function.** Let
`g ∈ H¹(ℝⁿ)` and let `F`, `P`, `N₁, …, Nₙ` be square integrable with

`∫ (g ψ + ½ g (y·∇ψ) - g Δψ - Σⱼ Nⱼ ∂ⱼψ) = ∫ F ψ + ∫ P ∂ᵢψ` for every test function `ψ`.

Then for every smooth compactly supported `χ` and every `A ∈ H¹(ℝⁿ)`, with `φ = χ A` and
`∂ⱼφ = ∂ⱼχ A + χ ∂ⱼA`,

`∫ ((g - F) φ + Σⱼ (½ yⱼ g + ∂ⱼg - Nⱼ - δᵢⱼ P) ∂ⱼφ) = 0`,

and the integrand is integrable. No smoothness of `φ` is needed: this is the equation, tested
with a compactly supported function of `H¹(ℝⁿ)`. -/
theorem integral_tested_similarity_cutoff_mul (U : H¹(ℝ^n)) {F P : ℝ^n → ℝ}
    {N : Fin n → ℝ^n → ℝ} (i : Fin n) (hN : ∀ j, MemLp (N j) 2 volume)
    (hF : MemLp F 2 volume) (hP : MemLp P 2 volume)
    (htest : ∀ ψ : ℝ^n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ y, ((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * ψ y +
          (1 / 2 : ℝ) * ((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * fderiv ℝ ψ y y) -
          (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * laplacian ψ y - ∑ j, N j y * ∂[j] ψ y) =
        (∫ y, F y * ψ y) + ∫ y, P y * ∂[i] ψ y)
    {χ : ℝ^n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (A : H¹(ℝ^n)) :
    Integrable (fun y ↦ ((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y - F y) *
        (χ y * (wkpBaseCoordinateCLM A : ℝ^n → ℝ) y) +
      ∑ j, ((1 / 2 : ℝ) * (y j * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y) +
          (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) y - N j y -
          if j = i then P y else 0) *
        (∂[j] χ y * (wkpBaseCoordinateCLM A : ℝ^n → ℝ) y +
          χ y * (wkpCoordinateCLM (singleDerivIndex n j) A : ℝ^n → ℝ) y)) ∧
    ∫ y, (((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y - F y) *
        (χ y * (wkpBaseCoordinateCLM A : ℝ^n → ℝ) y) +
      ∑ j, ((1 / 2 : ℝ) * (y j * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y) +
          (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) y - N j y -
          if j = i then P y else 0) *
        (∂[j] χ y * (wkpBaseCoordinateCLM A : ℝ^n → ℝ) y +
          χ y * (wkpCoordinateCLM (singleDerivIndex n j) A : ℝ^n → ℝ) y)) = 0 :=
  integral_cutoff_mul_eq_zero_of_smooth (memLp_tested_coefficients U i hN hF hP).1
    (memLp_tested_coefficients U i hN hF hP).2
    (fun _ hψ hψc ↦ integral_tested_weak_form_of_H1 U i hN hF hP htest hψ hψc) hχ hχc A

/-- **The self-similar equation tested with a compactly supported `H¹` function.** Let
`g ∈ H¹(ℝⁿ)` and let `F`, `P`, `N₁, …, Nₙ` be square integrable with

`∫ (g ψ + ½ g (y·∇ψ) - g Δψ - Σⱼ Nⱼ ∂ⱼψ) = ∫ F ψ + ∫ P ∂ᵢψ` for every test function `ψ`.

Then for every `A ∈ H¹(ℝⁿ)` that vanishes almost everywhere outside a ball,

`∫ ((g - F) A + Σⱼ (½ yⱼ g + ∂ⱼg - Nⱼ - δᵢⱼ P) ∂ⱼA) = 0`,

with the weak derivatives of `g` and of `A`, and the integrand is integrable. -/
theorem integral_tested_similarity_of_ae_eq_zero (U : H¹(ℝ^n)) {F P : ℝ^n → ℝ}
    {N : Fin n → ℝ^n → ℝ} (i : Fin n) (hN : ∀ j, MemLp (N j) 2 volume)
    (hF : MemLp F 2 volume) (hP : MemLp P 2 volume)
    (htest : ∀ ψ : ℝ^n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ y, ((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * ψ y +
          (1 / 2 : ℝ) * ((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * fderiv ℝ ψ y y) -
          (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * laplacian ψ y - ∑ j, N j y * ∂[j] ψ y) =
        (∫ y, F y * ψ y) + ∫ y, P y * ∂[i] ψ y)
    (A : H¹(ℝ^n)) {R : ℝ}
    (hA : ∀ᵐ y, R < ‖y‖ → (wkpBaseCoordinateCLM A : ℝ^n → ℝ) y = 0) :
    Integrable (fun y ↦ ((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y - F y) *
        (wkpBaseCoordinateCLM A : ℝ^n → ℝ) y +
      ∑ j, ((1 / 2 : ℝ) * (y j * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y) +
          (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) y - N j y -
          if j = i then P y else 0) *
        (wkpCoordinateCLM (singleDerivIndex n j) A : ℝ^n → ℝ) y) ∧
    ∫ y, (((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y - F y) *
        (wkpBaseCoordinateCLM A : ℝ^n → ℝ) y +
      ∑ j, ((1 / 2 : ℝ) * (y j * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y) +
          (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) y - N j y -
          if j = i then P y else 0) *
        (wkpCoordinateCLM (singleDerivIndex n j) A : ℝ^n → ℝ) y) = 0 :=
  integral_mul_add_sum_mul_eq_zero_of_ae_eq_zero (memLp_tested_coefficients U i hN hF hP).1
    (memLp_tested_coefficients U i hN hF hP).2
    (fun _ hψ hψc ↦ integral_tested_weak_form_of_H1 U i hN hF hP htest hψ hψc) A hA

/-- The algebra of the energy identity: the equation tested with `χ g`, minus a quarter of the
integration by parts of the drift, is the cutoff of the energy density plus terms with a
derivative of the cutoff. Here `D = Σⱼ ∂ⱼχ yⱼ` and `Q` stands for `δᵢⱼ P`. -/
private theorem energy_algebra (g F χ D : ℝ) (y dχ G N Q : Fin n → ℝ)
    (hD : D = ∑ j, dχ j * y j) :
    ((g - F) * (χ * g) + ∑ j, ((1 / 2 : ℝ) * (y j * g) + G j - N j - Q j) *
        (dχ j * g + χ * G j)) -
      (1 / 4 : ℝ) * ((((n : ℝ) * χ + D) * g + ∑ j, χ * y j * G j) * g +
        ∑ j, χ * y j * g * G j) =
    χ * ((1 - (n : ℝ) / 4) * g ^ 2 - F * g + ∑ j, (G j - N j - Q j) * G j) +
      D * ((1 / 4 : ℝ) * g ^ 2) + ∑ j, dχ j * ((G j - N j - Q j) * g) := by
  have hsum : (∑ j, ((1 / 2 : ℝ) * (y j * g) + G j - N j - Q j) * (dχ j * g + χ * G j)) -
      (1 / 4 : ℝ) * ((∑ j, χ * y j * G j) * g + ∑ j, χ * y j * g * G j) -
      χ * (∑ j, (G j - N j - Q j) * G j) - (∑ j, dχ j * ((G j - N j - Q j) * g)) =
      (1 / 2 : ℝ) * g ^ 2 * D := by
    rw [hD]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linear_combination hsum

/-- **The energy identity of the tested self-similar equation.** Let `g ∈ H¹(ℝⁿ)` and let
`F`, `P`, `N₁, …, Nₙ` be square integrable with

`∫ (g ψ + ½ g (y·∇ψ) - g Δψ - Σⱼ Nⱼ ∂ⱼψ) = ∫ F ψ + ∫ P ∂ᵢψ` for every test function `ψ`,

which is `(1 - n/2) g - ½ y·∇g - Δg + Σⱼ ∂ⱼNⱼ + ∂ᵢP = F` in distributions. Then

`(1 - n/4) ∫ g² + Σⱼ ∫ (∂ⱼg)² = Σⱼ ∫ Nⱼ ∂ⱼg + ∫ F g + ∫ P ∂ᵢg`.

The equation is tested with `χ_R g` (`integral_tested_similarity_cutoff_mul`), the drift term
is integrated by parts in `H¹` (`integral_divergence_mul_mul_add_sum_eq_zero` for the field
`χ_R y`), and `R → ∞` (`PDE.Analysis.tendsto_integral_radialCutoff_mul_add`). -/
theorem integral_energy_eq_of_tested_similarity (U : H¹(ℝ^n)) {F P : ℝ^n → ℝ}
    {N : Fin n → ℝ^n → ℝ} (i : Fin n) (hN : ∀ j, MemLp (N j) 2 volume)
    (hF : MemLp F 2 volume) (hP : MemLp P 2 volume)
    (htest : ∀ ψ : ℝ^n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ y, ((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * ψ y +
          (1 / 2 : ℝ) * ((wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * fderiv ℝ ψ y y) -
          (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y * laplacian ψ y - ∑ j, N j y * ∂[j] ψ y) =
        (∫ y, F y * ψ y) + ∫ y, P y * ∂[i] ψ y) :
    (1 - (n : ℝ) / 4) * (∫ y, (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y ^ 2) +
        ∑ j, ∫ y, (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) y ^ 2 =
      (∑ j, ∫ y, N j y * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) y) +
        (∫ y, F y * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) y) +
        ∫ y, P y * (wkpCoordinateCLM (singleDerivIndex n i) U : ℝ^n → ℝ) y := by
  -- Names for the representatives.
  obtain ⟨g, hg⟩ : ∃ g : ℝ^n → ℝ, g = (wkpBaseCoordinateCLM U : ℝ^n → ℝ) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin n → ℝ^n → ℝ,
      G = fun j ↦ (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) := ⟨_, rfl⟩
  have hGj : ∀ j, (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) = G j := fun j ↦ by
    rw [hG]
  simp only [← hg, hGj] at htest ⊢
  have hg2 : MemLp g 2 volume := hg ▸ memLp_two_coeFn _
  have hG2 : ∀ j, MemLp (G j) 2 volume := fun j ↦ hGj j ▸ memLp_two_coeFn _
  have hQ2 : ∀ j, MemLp (fun y ↦ if j = i then P y else 0) 2 volume := fun j ↦ by
    by_cases hji : j = i
    · simpa only [hji, ↓reduceIte] using hP
    · simpa only [hji, ↓reduceIte] using (MemLp.zero' : MemLp (fun _ : ℝ^n ↦ (0 : ℝ)) 2 volume)
  -- The energy density and the coefficients of the derivatives of the cutoff.
  have hM2 : ∀ j, MemLp (fun y ↦ G j y - N j y - if j = i then P y else 0) 2 volume :=
    fun j ↦ ((hG2 j).sub (hN j)).sub (hQ2 j)
  have iMG : ∀ j, Integrable fun y ↦ (G j y - N j y - if j = i then P y else 0) * G j y :=
    fun j ↦ (hM2 j).integrable_mul (q := 2) (hG2 j)
  have iFg : Integrable fun y ↦ F y * g y := hF.integrable_mul (q := 2) hg2
  have ig2 : Integrable fun y ↦ (1 - (n : ℝ) / 4) * g y ^ 2 := hg2.integrable_sq.const_mul _
  have iS : Integrable fun y ↦ ∑ j, (G j y - N j y - if j = i then P y else 0) * G j y :=
    integrable_finsetSum _ fun j _ ↦ iMG j
  have i12 : Integrable fun y ↦ (1 - (n : ℝ) / 4) * g y ^ 2 - F y * g y := ig2.sub iFg
  have ie : Integrable fun y ↦ (1 - (n : ℝ) / 4) * g y ^ 2 - F y * g y +
      ∑ j, (G j y - N j y - if j = i then P y else 0) * G j y := i12.add iS
  have i₁ : Integrable fun y ↦ (1 / 4 : ℝ) * g y ^ 2 := hg2.integrable_sq.const_mul _
  have ir : ∀ j, Integrable fun y ↦ (G j y - N j y - if j = i then P y else 0) * g y :=
    fun j ↦ (hM2 j).integrable_mul (q := 2) hg2
  have hlim := tendsto_integral_radialCutoff_mul_add ie i₁ ir
  -- For each cutoff the integral vanishes.
  have hzero : ∀ k : ℕ, ∫ y, (radialCutoff ((k : ℝ) + 1) y *
      ((1 - (n : ℝ) / 4) * g y ^ 2 - F y * g y +
        ∑ j, (G j y - N j y - if j = i then P y else 0) * G j y) +
      fderiv ℝ (radialCutoff ((k : ℝ) + 1)) y y * ((1 / 4 : ℝ) * g y ^ 2) +
      ∑ j, ∂[j] (radialCutoff ((k : ℝ) + 1)) y *
        ((G j y - N j y - if j = i then P y else 0) * g y)) = 0 := by
    intro k
    have hRpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ^n → ℝ, χ = radialCutoff ((k : ℝ) + 1) := ⟨_, rfl⟩
    have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := hχdef ▸ radialCutoff_contDiff _
    have hχc : HasCompactSupport χ := hχdef ▸ radialCutoff_hasCompactSupport hRpos
    have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
    rw [← hχdef]
    -- The equation tested with `χ g`.
    obtain ⟨hT1i, hT1⟩ := integral_tested_similarity_cutoff_mul U i hN hF hP
      (by simpa only [← hg] using htest) hχ hχc U
    simp only [← hg, hGj] at hT1i hT1
    -- The integration by parts of the drift, for the field `χ y`.
    have hβ : ContDiff ℝ 1 fun y : ℝ^n ↦ χ y • y := hχ1.smul contDiff_id
    have hdiv : ∀ y, PDE.divergence (fun z : ℝ^n ↦ χ z • z) y =
        (n : ℝ) * χ y + fderiv ℝ χ y y := fun y ↦ by
      have h := PDE.Analysis.divergence_smul (a := χ) (F := fun z : ℝ^n ↦ z)
        (hχ1.differentiable one_ne_zero y) differentiableAt_id
      have hid : PDE.divergence (fun z : ℝ^n ↦ z) y = (n : ℝ) := by
        simp [PDE.divergence, PDE.partialDeriv_coord]
      rw [hid] at h
      rw [h]
      ring
    obtain ⟨Mβ, hMβ⟩ := (hχ.continuous.smul continuous_id).bounded_above_of_compact_support
      (f := fun y : ℝ^n ↦ χ y • y) hχc.smul_right
    have hEc : Continuous fun y : ℝ^n ↦ (n : ℝ) * χ y + fderiv ℝ χ y y :=
      (continuous_const.mul hχ.continuous).add (continuous_fderiv_apply_self hχ1)
    obtain ⟨Md, hMd⟩ := hEc.bounded_above_of_compact_support
      (hχc.mul_left.add (hasCompactSupport_fderiv_apply_self hχc))
    obtain ⟨hT2i, hT2⟩ := integral_divergence_mul_mul_add_sum_eq_zero hβ hMβ
      (fun y ↦ by rw [hdiv y]; exact (Real.norm_eq_abs _).ge.trans (hMd y)) U U
    simp only [← hg, hGj, hdiv, PiLp.smul_apply, smul_eq_mul] at hT2i hT2
    -- Combine.
    have hcomb := integral_sub hT1i (hT2i.const_mul (1 / 4 : ℝ))
    rw [hT1, integral_const_mul, hT2, mul_zero, sub_zero] at hcomb
    refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans hcomb
    exact (energy_algebra (g y) (F y) (χ y) (fderiv ℝ χ y y) (fun j ↦ y j)
      (fun j ↦ ∂[j] χ y) (fun j ↦ G j y) (fun j ↦ N j y) (fun j ↦ if j = i then P y else 0)
      (PDE.fderiv_apply_eq_sum_partialDeriv_mul χ y y)).symm
  -- The limit.
  have hint0 : ∫ y, ((1 - (n : ℝ) / 4) * g y ^ 2 - F y * g y +
      ∑ j, (G j y - N j y - if j = i then P y else 0) * G j y) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hzero k).symm)
  -- Split the integral of the energy density.
  have iGG : ∀ j, Integrable fun y ↦ G j y ^ 2 := fun j ↦ (hG2 j).integrable_sq
  have iNG : ∀ j, Integrable fun y ↦ N j y * G j y := fun j ↦
    (hN j).integrable_mul (q := 2) (hG2 j)
  have iQG : ∀ j, Integrable fun y ↦ (if j = i then P y else 0) * G j y := fun j ↦
    (hQ2 j).integrable_mul (q := 2) (hG2 j)
  have hj : ∀ j, ∫ y, (G j y - N j y - if j = i then P y else 0) * G j y =
      (∫ y, G j y ^ 2) - (∫ y, N j y * G j y) -
        if j = i then ∫ y, P y * G i y else 0 := fun j ↦ by
    have e : (fun y ↦ (G j y - N j y - if j = i then P y else 0) * G j y) =
        fun y ↦ G j y ^ 2 - N j y * G j y - (if j = i then P y else 0) * G j y :=
      funext fun y ↦ by ring
    have iGN : Integrable fun y ↦ G j y ^ 2 - N j y * G j y := (iGG j).sub (iNG j)
    rw [e, integral_sub iGN (iQG j), integral_sub (iGG j) (iNG j)]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
    · simp only [hji, ↓reduceIte, zero_mul, integral_zero]
  rw [integral_add i12 iS, integral_sub ig2 iFg, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ iMG j] at hint0
  simp only [hj, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    at hint0
  linarith

end SobolevSpace.GraphSpace
