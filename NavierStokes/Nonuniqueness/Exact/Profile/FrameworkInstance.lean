/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Framework.ExactSolution
public import PDE.Fluid.NavierStokes.CompensatedCapture
public import PDE.Fluid.Incompressible.Convection
public import PDE.Spaces.Sobolev.Compactness.RellichKondrachov.Subcritical.ZeroTraceL4
public import PDE.Analysis.MeasureTheory.Lp.RestrictedCoordinates
public import PDE.Analysis.Evolution.Galerkin.Restriction

/-!
# Remark 7 of Hou, Wang and Yang: Assumptions 2 and 4 in the setting of Proposition 1

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Remark 7 (p. 28):

> In order to obtain sharper constants, we choose to verify Assumptions 2 and 4, while
> replacing Assumptions 3 and 5 by obtaining the key estimates (3.20), (3.24), and (3.25) from
> the proof of Theorem 3 directly.

with the decomposition (4.3), (4.4) of p. 29:
`L₁^U U = (-η₁ - ½) U - ½ x·∇U - ΔU + Π(Ū·∇U + U·(Q_a + Q₊))`, `L₂^U U = -Π(U·Q)`.

## Motivation

Do the truncated spaces of Remark 6, the operators `L₁^U`, `L₂^U` and the residual `E_U` form
an instance of Assumptions 2 and 4 of the abstract framework of Section 3?

## The idea

On a bounded open set `D` take `H₁` a subspace of `H¹₀(D)³` with the `H¹` norm, `B = L⁴(D)³`
and `H₀ = L²(D)³`. The inclusion `H₁ → B` is injective and compact (Rellich), and
`‖f‖_{L²} ≤ ‖f‖_{H¹}`, so (3.7) holds with every `K₀ ≥ 1`. The form of `L₁^U` is the similarity
form at the background `Ū` with the compensation `Q`. If `∇Ū + Q ⪰ -η₁` pointwise, with
`η₁ < ¼`, it is bounded below by `(¼ - η₁) ‖f‖₂² + ‖∇f‖₂²` ((4.5)), which is (3.8) with every
`K₁ ≤ min(¼ - η₁, 1)`. The operator `L₂^U f = -f·Q` is multiplication by a bounded matrix on
`L²(D)³`, so (3.10) holds with every `K₂` at least its norm. The Leray projection in `L₂^U`
does not appear: the framework pairs `L₂ f` with fields of `H₁`. Assumption 4 is the bound
(4.65) of the residual, restricted to `D`.

## Main results

* `truncatedEmbedding`, `exponentInclusion`, `compensationOperator`: the maps `ι`, `j` and
  `L₂` of the instance. `exponentInclusion_truncatedEmbedding` (all fields): `j ι f` is `f` in
  `L²(D)³`.
* `principalForm_add_compensation` (all fields): `⟨L₁ U, V⟩ + ⟨L₂ U, V⟩` is the similarity
  form without compensation, the weak form of `L^U` of (4.1).
* `aprioriBounds` (all bounded open sets, all backgrounds and compensations with the pointwise
  bound, all subspaces, all admissible constants): Assumption 2.
* `residualEstimate` (all square integrable residuals with the bound (4.65)): Assumption 4.

## Readings

* The space `H₁` is any subspace of `H¹₀(D)³`, for example the divergence-free fields of a
  symmetry class on a ball. Assumption 2 does not ask `H₁` to be closed.
* `(U·Q)ₖ = ∑ⱼ Q k j Uⱼ` in the convention of `similarityPrincipalForm`, where `Q k j`
  multiplies the `j`-th component of the field and the `k`-th component of the test field.
* The constants are any `K₀ ≥ 1`, `0 < K₁ ≤ min(¼ - η₁, 1)` and `K₂ > 0` at least the operator
  norm of `L₂`.

## Relations

`Framework.AprioriBounds` and `Framework.ResidualEstimate` are the structures of
`Framework/ExactSolution.lean`. Uses `similarityPrincipalForm_lower_bound`,
`similarityPrincipalForm_apply_eq_add`, `IncompressibleFlow.vectorL4Embedding_isCompactOperator`,
`h10L4Inclusion_isCompactOperator`, `Lp.piLpExponentInclusion` and
`Lp.norm_restrictCoordinates_le`. The proofs of Propositions 1 and 2 in this folder do not go
through `Framework.exists_splitSystem_norm_le`: they use the key estimates directly, as the remark
says. `Eigenpair.aprioriBounds` is the same instance in the setting of Proposition 2, where `L₁^v`
has the additional terms with `U`, `λ̄` and `λ_con`.

## What stays open

Assumptions 3 and 5 are not instantiated: the remark replaces them by the key estimates.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Evolution (restrictForm restrictForm_apply)
open scoped ENNReal RealInnerProductSpace Sobolev

namespace NavierStokes.Nonuniqueness.Exact.Profile

set_option linter.missingDocs true

variable {D : Set (ℝ^3)}

local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 D)
local notation "L4" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 D)

/-- **The inclusion `H₁ → B` of Remark 6**: a subspace `K` of `H¹₀(D)³` in `L⁴(D)³`. -/
def truncatedEmbedding (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (K : Submodule ℝ (H¹₀(D; ℝ^3))) : K →L[ℝ] L4 :=
  (IncompressibleFlow.vectorL4Embedding
    (h10L4Inclusion (by norm_num) (by norm_num) hD hDb)).comp K.subtypeL

/-- **The inclusion `B → H₀` of Remark 6**: `L⁴(D)³` in `L²(D)³` on a bounded set. -/
def exponentInclusion (hDb : Bornology.IsBounded D) : L4 →L[ℝ] L2 :=
  haveI := isFiniteMeasure_domainMeasure_of_isBounded hDb
  Lp.piLpExponentInclusion (by norm_num : (2 : ℝ≥0∞) ≤ 4) (Fin 3)

/-- The `L²` class of a field of the truncated space is its base coordinate: `j ι f = f`. -/
theorem exponentInclusion_truncatedEmbedding (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (K : Submodule ℝ (H¹₀(D; ℝ^3))) (U : K) (k : Fin 3) :
    exponentInclusion hDb (truncatedEmbedding hD hDb K U) k =
      baseCoordCLM ((U : H¹₀(D; ℝ^3)) k) := by
  have := isFiniteMeasure_domainMeasure_of_isBounded hDb
  exact Lp.ext ((Lp.piLpExponentInclusion_apply_ae (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    (truncatedEmbedding hD hDb K U) k).trans
      (h10L4Inclusion_ae (by norm_num) (by norm_num) hD hDb ((U : H¹₀(D; ℝ^3)) k)))

/-- The `L²` norm of a field of the truncated space is at most its `H¹` norm. -/
theorem norm_exponentInclusion_truncatedEmbedding_le (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (K : Submodule ℝ (H¹₀(D; ℝ^3))) (U : K) :
    ‖exponentInclusion hDb (truncatedEmbedding hD hDb K U)‖ ≤ ‖U‖ := by
  have h : ‖exponentInclusion hDb (truncatedEmbedding hD hDb K U)‖ =
      ‖ZeroBoundaryVectorSpace.toLp (U : H¹₀(D; ℝ^3))‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, ZeroBoundaryVectorSpace.norm_toLp_sq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [exponentInclusion_truncatedEmbedding]
  rw [h]
  exact ZeroBoundaryVectorSpace.norm_toLp_le (U : H¹₀(D; ℝ^3))

/-- **The operator `L₂^U` of (4.4)**, `f ↦ -f·Q`, on `L²(D)³`: its `k`-th component is
`-∑ⱼ Q k j fⱼ`. The Leray projection of (4.4) is left out: it does not change the pairing
with a divergence-free field. -/
def compensationOperator (Q : Fin 3 → Fin 3 → DerivLp 3 ∞ D) : L2 →L[ℝ] L2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ DerivLp 3 2 D)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k ↦ -∑ j, (mulLpLeft (Q k j)).comp
      (PiLp.proj 2 (fun _ : Fin 3 ↦ DerivLp 3 2 D) j))

/-- The components of `L₂^U f`. -/
theorem compensationOperator_apply (Q : Fin 3 → Fin 3 → DerivLp 3 ∞ D) (f : L2) (k : Fin 3) :
    compensationOperator Q f k = -∑ j, Q k j • f j := by
  change (-∑ j, (mulLpLeft (Q k j)).comp (PiLp.proj 2 (fun _ : Fin 3 ↦ DerivLp 3 2 D) j)) f = _
  simp only [neg_apply, sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    mulLpLeft_apply]

/-- **`L^U = L₁^U + L₂^U`**, (4.3) and (4.4) in weak form: for fields `U`, `V` of the truncated
space, the similarity form with the compensation `Q` plus `⟨L₂^U U, V⟩` is the similarity form
without compensation, which is the weak form of `L^U` of (4.1). -/
theorem principalForm_add_compensation (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b : Fin 3 → W^{1,∞}(D)) (Q : Fin 3 → Fin 3 → DerivLp 3 ∞ D)
    (K : Submodule ℝ (H¹₀(D; ℝ^3))) (U V : K) :
    similarityPrincipalForm hD hDb b Q (U : H¹₀(D; ℝ^3)) (V : H¹₀(D; ℝ^3)) +
        ⟪compensationOperator Q (exponentInclusion hDb (truncatedEmbedding hD hDb K U)),
          exponentInclusion hDb (truncatedEmbedding hD hDb K V)⟫ =
      similarityPrincipalForm hD hDb b 0 (U : H¹₀(D; ℝ^3)) (V : H¹₀(D; ℝ^3)) := by
  have h (k : Fin 3) :
      ⟪compensationOperator Q (exponentInclusion hDb (truncatedEmbedding hD hDb K U)) k,
        exponentInclusion hDb (truncatedEmbedding hD hDb K V) k⟫ =
      -∑ j, ⟪Q k j • baseCoordCLM ((U : H¹₀(D; ℝ^3)) j),
        baseCoordCLM ((V : H¹₀(D; ℝ^3)) k)⟫ := by
    rw [compensationOperator_apply, inner_neg_left, sum_inner,
      exponentInclusion_truncatedEmbedding]
    simp only [exponentInclusion_truncatedEmbedding]
  rw [similarityPrincipalForm_apply_eq_add hD hDb b Q, PiLp.inner_apply]
  simp only [h, Finset.sum_neg_distrib]
  ring

/-- The Hilbert structure that a subspace of `H¹₀(D)³` inherits, as an instance local to this
file. -/
local instance innerProductSpaceTruncated (K : Submodule ℝ (H¹₀(D; ℝ^3))) :
    InnerProductSpace ℝ K :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := H¹₀(D; ℝ^3)) K

/-- **Remark 7: Assumption 2 in the setting of Proposition 1.** Let `D` be a bounded open set,
`Ū` a divergence-free background in `W^{1,∞}(D)` and `Q` a bounded matrix with
`⟨(∇Ū + Q) v, v⟩ ≥ -η₁ |v|²` almost everywhere, `η₁ < ¼` (the compensation (4.71)). For every
subspace `K` of `H¹₀(D)³`, the inclusions `K → L⁴(D)³ → L²(D)³`, the similarity form with the
compensation `Q` on `K` (the operator `L₁^U` of (4.3)) and the operator `L₂^U` of (4.4)
satisfy Assumption 2, with every `K₀ ≥ 1`, every `0 < K₁ ≤ min(¼ - η₁, 1)` and every `K₂ > 0`
that is at least the operator norm of `L₂^U`. -/
theorem aprioriBounds (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b : Fin 3 → W^{1,∞}(D))
    (Q : Fin 3 → Fin 3 → DerivLp 3 ∞ D) {η₁ : ℝ}
    (hdiv : ∑ i, (b i : WkpAmbientOn 3 1 ∞ D) (singleDerivIndex 3 i) = 0)
    (h471 : ∀ᵐ x ∂domainMeasure 3 D, ∀ v : Fin 3 → ℝ,
      -η₁ * (∑ k, (v k) ^ 2) ≤
        ∑ k, ∑ j, ((b k : WkpAmbientOn 3 1 ∞ D) (singleDerivIndex 3 j) + Q k j) x * v j * v k)
    (K : Submodule ℝ (H¹₀(D; ℝ^3))) {c : Framework.Constants} (hK₀ : 1 ≤ c.K₀)
    (hK₁ : 0 < c.K₁) (hK₁' : c.K₁ ≤ min (1 / 4 - η₁) 1) (hK₂ : 0 < c.K₂)
    (hK₂' : ‖compensationOperator Q‖ ≤ c.K₂) :
    Framework.AprioriBounds (H₁ := K) (B := L4) (H₀ := L2) (truncatedEmbedding hD hDb K)
      (exponentInclusion hDb)
      (restrictForm (V := H¹₀(D; ℝ^3)) K (similarityPrincipalForm hD hDb b Q))
      (compensationOperator Q) c where
  injective := (IncompressibleFlow.vectorL4Embedding_injective _
    (h10L4Inclusion_injective (by norm_num) (by norm_num) hD hDb)).comp
      Subtype.val_injective
  compact := (IncompressibleFlow.vectorL4Embedding_isCompactOperator _
    (h10L4Inclusion_isCompactOperator (by norm_num) (by norm_num) hD hDb)).comp_clm K.subtypeL
  K₀_pos := zero_lt_one.trans_le hK₀
  norm_embedding_le f := (norm_exponentInclusion_truncatedEmbedding_le hD hDb K f).trans
    (le_mul_of_one_le_left (norm_nonneg f) hK₀)
  K₁_pos := hK₁
  K₁_mul_norm_sq_le f := by
    have h := similarityPrincipalForm_lower_bound hD hDb b Q η₁ hdiv h471 (f : H¹₀(D; ℝ^3))
    have h3 : (((3 : ℕ) : ℝ) - 2) / 4 = 1 / 4 := by norm_num
    rw [h3] at h
    have hn := ZeroBoundaryVectorSpace.norm_sq (f : H¹₀(D; ℝ^3))
    have hm1 := mul_le_mul_of_nonneg_right (hK₁'.trans (min_le_left _ _))
      (sq_nonneg ‖ZeroBoundaryVectorSpace.toLp (f : H¹₀(D; ℝ^3))‖)
    have hm2 := mul_le_mul_of_nonneg_right (hK₁'.trans (min_le_right _ _))
      (sq_nonneg ‖ZeroBoundaryVectorSpace.gradient (f : H¹₀(D; ℝ^3))‖)
    rw [restrictForm_apply, ← Submodule.norm_coe, hn]
    linarith
  K₂_pos := hK₂
  norm_L₂_le f := ((compensationOperator Q).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right hK₂' (norm_nonneg f))

/-- **Remark 7: Assumption 4 in the setting of Proposition 1.** If the residual `E_U` is
square integrable with `‖E_U‖₂ ≤ ε_U` ((4.65)), then its restriction to `D`, as an element of
`L²(D)³`, satisfies Assumption 4 with every `ε₂ ≥ ε_U`. -/
theorem residualEstimate {EU : ℝ^3 → ℝ^3} (hEU : MemLp EU 2 volume) {εU : ℝ} (hεU : 0 ≤ εU)
    (h465 : eLpNorm EU 2 volume ≤ ENNReal.ofReal εU) {c : Framework.Constants}
    (hε₂ : εU ≤ c.ε₂) :
    Framework.ResidualEstimate (Lp.restrictCoordinates D (hEU.toLp EU) : L2) c := by
  refine ((Lp.norm_restrictCoordinates_le D (hEU.toLp EU)).trans ?_).trans hε₂
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hεU h465

end NavierStokes.Nonuniqueness.Exact.Profile
