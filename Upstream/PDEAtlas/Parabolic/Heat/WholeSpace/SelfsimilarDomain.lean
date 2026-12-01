/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Selfsimilar.GraphDomain
public import PDE.Fluid.NavierStokes.Stationary.SolenoidalDensity
public import PDE.Parabolic.Heat.WholeSpace.SelfsimilarGenerator
public import PDE.Spaces.Sobolev.Approximation.Density.Global
public import PDE.Parabolic.Heat.WholeSpace.SelfsimilarResolventAdjoint
public import PDE.Parabolic.Heat.WholeSpace.SelfsimilarResolventVector
public import PDE.Fluid.NavierStokes.Selfsimilar.ProfileGenerator
public import PDE.Spaces.Sobolev.Evolution.WholeSpaceL2Triple
public import Upstream.PDEAtlas.Spaces.Sobolev.GraphSpace.Operators.PartialDerivativeLower
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PDE.Spaces.Sobolev.Variational.Spaces.WholeSpaceL2Pairing

/-!
# The domain of `L₀ = Δ + ½(1 + ξ·∇)` is `{f ∈ H² : ξ·∇f ∈ L²}`

## Motivation

The free self-similar evolution `e^{tL₀}` on `L²(ℝⁿ)` is defined by a formula, the heat flow
followed by a dilation. Does its generator act as the differential operator
`L₀ f = Δf + ½ f + ½ ξ·∇f`, and is `ξ·∇f` square integrable on its domain? Hou, Wang and Yang
(arXiv:2509.25116v3, p. 17) use the realization "with domain
`D = {f ∈ H² ∩ L²_σ : ξ·∇f ∈ L²}`" and cite "the `L²` maximal-domain characterization of `L₀`".

## The idea

An element `x` of the domain with `L₀ x = y` is the resolvent `R₁(x - y)`, an `H²` function `W`.
PDEAtlas proves that the resolvent solves `(μ - L₀) W = G` in distributions, with all
derivatives on the test function:
`∫ W ((μ + (n-1)/2) ψ + ½ ξ·∇ψ - Δψ) = ∫ G ψ`. For `W ∈ H²` both terms move back by integration
by parts, `∫ W Δψ = ∫ (ΔW) ψ` and `∫ W ξ·∇ψ = -∫ (ξ·∇W) ψ - n ∫ W ψ`. So
`∫ (μ W - ΔW - ½ W - ½ ξ·∇W) ψ = ∫ G ψ` for every test function `ψ`, and the two locally
integrable functions agree almost everywhere. Since `G`, `W` and `ΔW` are square integrable, so
is `ξ·∇W`.

Conversely, let `w ∈ H²` with `ξ·∇w ∈ L²`, and put `y = Δw + ½ w + ½ ξ·∇w ∈ L²`. The resolvent
`v = R₁(w - y)` is in the domain and is an `H²` function, and `d = w - v` satisfies
`(1 - L₀) d = 0` almost everywhere. Pair this equation with `d`: `∫ (Δd) d = -‖∇d‖₂²`, and
`∫ (ξ·∇d) d = -(n/2) ‖d‖₂²` since `(ξ·∇d) d = ½ ξ·∇(d²)`. So
`(1 + n/2) ‖d‖₂² + 2 ‖∇d‖₂² = 0`, and `w = v` is in the domain. The identity for the drift is
PDEAtlas's `drift_eq_neg_half_mul_massPairing` (a dilation argument for limits of test
fields), and every `H¹` field is a limit of test fields.

## Main results

* `NavierStokes.Stationary.integral_base_mul_fderiv_apply_self` (**all** dimensions, all `H¹`
  functions): `∫ u ξ·∇ψ = -∫ (ξ·∇u) ψ - n ∫ u ψ`.
* `laplacianL2`, `driftFun`, `integral_base_mul_laplacian` (**all** `H²` functions): `ΔW` in
  `L²`, the function `ξ·∇W`, and `∫ W Δψ = ∫ (ΔW) ψ`.
* `ae_eq_selfsimilarResolventH2` (**all** dimensions `n ≥ 2`, `μ > 1/2`, `G ∈ L²`): the
  resolvent `W` satisfies `μ W - (ΔW + ½ W + ½ ξ·∇W) = G` almost everywhere.
* `exists_h2_ae_eq_of_hasGeneratorAt` (**all** `n ≥ 2`, vector fields): if `L₀ x = y`, then `x`
  is an `H²` field `w` and `y = Δw + ½ w + ½ ξ·∇w` almost everywhere, component by component.
* `memLp_driftFun_of_hasGeneratorAt` (**all**): `ξ·∇w` is square integrable.
* `NavierStokes.Stationary.mem_topologicalClosure_span_testFieldsOf_true`,
  `sum_inner_drift_eq_neg_half_mul_massPairing` (**all** dimensions, all fields of `H¹(ℝⁿ)ⁿ`):
  test fields are dense, and `Σᵢ ∫ (ξ·∇dᵢ) dᵢ = -(n/2) Σᵢ ∫ dᵢ²` when the drift is in `L²`.
* `inner_laplacianL2_base` (**all** `H²` functions): `∫ (ΔW) W = -‖∇W‖₂²`.
* `eq_zero_of_ae_eq_zero` (**all** dimensions, `H²` vector fields): `(1 - L₀) d = 0` almost
  everywhere implies `d = 0`.
* `exists_hasGeneratorAt_of_memLp_driftFun` (**all** `n ≥ 2`, vector fields): the converse. An
  `H²` field with square-integrable drift is in the domain of `L₀`, with
  `L₀ w = Δw + ½ w + ½ ξ·∇w`.

## Relations

Uses PDEAtlas's `integral_selfsimilarResolvent_mul_adjoint`,
`NavierStokes.Stationary.integral_base_mul_partialDeriv` and Mathlib's
`ae_eq_of_integral_contDiff_smul_eq`, and the staged
`vectorLower_vectorSelfsimilarResolventH2_of_hasGeneratorAt`. PDEAtlas's
`sum_integral_base_mul_fderiv_apply_self` (vector fields, the sum over the components) is the
sum of `integral_base_mul_fderiv_apply_self` over the components. The converse uses PDEAtlas's
`drift_eq_neg_half_mul_massPairing`, `globalApproximation_WkpSpace`,
`weakDerivative_integrationByParts_H10` and `hasGeneratorAt_vectorSelfsimilarResolvent`.
PDEAtlas's `mem_topologicalClosure_span_solenoidalTestFields` is the density of the
divergence-free test fields in the divergence-free part of `H¹`;
`mem_topologicalClosure_span_testFieldsOf_true` is the density of all test fields in all of
`H¹`.

## What stays open

Nothing in this file. The domain of the generator of the free self-similar evolution on vector
`L²(ℝⁿ)`, `n ≥ 2`, is the set of `L²` fields of `H²` fields with square-integrable drift.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Evolution
open scoped ENNReal NNReal Sobolev ContDiff SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Stationary

variable {n : ℕ}

/-- **Integration by parts in the drift, for one `H¹` function**:
`∫ u (ξ·∇ψ) = -Σⱼ ∫ ξⱼ (∂ⱼu) ψ - n ∫ u ψ` for a smooth compactly supported `ψ`. Each term
`∫ u ξⱼ ∂ⱼψ` is `∫ u ∂ⱼ(ξⱼ ψ) - ∫ u ψ`, and the weak derivative moves across. -/
theorem integral_base_mul_fderiv_apply_self (U : H¹(ℝ^n)) {ψ : ℝ^n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∫ x, (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x * fderiv ℝ ψ x x =
      -(∑ j, ∫ x, x j * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x * ψ x) -
        n * ∫ x, (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x * ψ x := by
  set b : ℝ^n → ℝ := (wkpBaseCoordinateCLM U : ℝ^n → ℝ)
  have hproj : ∀ j : Fin n, ContDiff ℝ ∞ (fun x : ℝ^n ↦ x j) := fun j ↦
    (EuclideanSpace.proj j : ℝ^n →L[ℝ] ℝ).contDiff
  have hψj : ∀ j : Fin n, ContDiff ℝ ∞ (fun x : ℝ^n ↦ x j * ψ x) := fun j ↦ (hproj j).mul hψ
  have hψjc : ∀ j : Fin n, HasCompactSupport (fun x : ℝ^n ↦ x j * ψ x) := fun j ↦
    hc.mul_left (f := fun x : ℝ^n ↦ x j)
  have hderiv : ∀ (j : Fin n) (x : ℝ^n),
      PDE.partialDeriv j (fun y : ℝ^n ↦ y j * ψ y) x = ψ x + x j * PDE.partialDeriv j ψ x := by
    intro j x
    rw [PDE.partialDeriv_mul ((hproj j).differentiable (by simp) x)
      (hψ.differentiable (by simp) x), PDE.partialDeriv_coord]
    simp
  have hfd : ∀ x, fderiv ℝ ψ x x = ∑ j, x j * PDE.partialDeriv j ψ x := by
    intro x
    rw [PDE.fderiv_apply_eq_sum_partialDeriv_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hdcont : ∀ j : Fin n, Continuous (fun x : ℝ^n ↦ x j * PDE.partialDeriv j ψ x) :=
    fun j ↦ (hproj j).continuous.mul (PDE.contDiff_top_partialDeriv (i := j) hψ).continuous
  have hint1 : ∀ j : Fin n, Integrable (fun x ↦ b x * (x j * PDE.partialDeriv j ψ x)) :=
    fun j ↦ integrable_base_mul U (hdcont j) ((hc.partialDeriv j).mul_left)
  have hint2 : Integrable (fun x ↦ b x * ψ x) := integrable_base_mul U hψ.continuous hc
  have hstep : ∀ j : Fin n, ∫ x, b x * (x j * PDE.partialDeriv j ψ x) =
      -(∫ x, x j * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x * ψ x) -
        ∫ x, b x * ψ x := by
    intro j
    have hibp := integral_base_mul_partialDeriv U j (hψj j) (hψjc j)
    have hsplit : ∫ x, b x * PDE.partialDeriv j (fun y : ℝ^n ↦ y j * ψ y) x =
        (∫ x, b x * ψ x) + ∫ x, b x * (x j * PDE.partialDeriv j ψ x) := by
      have hfun : (fun x ↦ b x * PDE.partialDeriv j (fun y : ℝ^n ↦ y j * ψ y) x) =
          fun x ↦ b x * ψ x + b x * (x j * PDE.partialDeriv j ψ x) := by
        funext x
        rw [hderiv, mul_add]
      rw [hfun]
      exact integral_add hint2 (hint1 j)
    have hswap : ∫ x, (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x *
        (x j * ψ x) = ∫ x, x j * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x *
          ψ x := by
      congr 1
      funext x
      ring
    rw [hsplit, hswap] at hibp
    linarith
  calc ∫ x, b x * fderiv ℝ ψ x x = ∫ x, ∑ j, b x * (x j * PDE.partialDeriv j ψ x) := by
        congr 1
        funext x
        rw [hfd, Finset.mul_sum]
    _ = ∑ j, ∫ x, b x * (x j * PDE.partialDeriv j ψ x) :=
        integral_finsetSum _ fun j _ ↦ hint1 j
    _ = ∑ j, (-(∫ x, x j * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x * ψ x) -
          ∫ x, b x * ψ x) := Finset.sum_congr rfl fun j _ ↦ hstep j
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]

end NavierStokes.Stationary

namespace HeatEquation.WholeSpace

open NavierStokes.Stationary

variable {n : ℕ}

/-- **The Laplacian of an `H²` function**, as an `L²` function: the sum of its unmixed second
weak derivatives. -/
def laplacianL2 (W : W^{2,2}(ℝ^n)) : DerivLp n 2 Set.univ :=
  ∑ j, wkpBaseCoordinateCLM (partialDerivCLM j (partialDerivCLM j W))

/-- **The drift `ξ·∇W` of an `H²` function**: the function `ξ ↦ Σⱼ ξⱼ ∂ⱼW(ξ)`, with the weak
first derivatives of `W`. It is locally square integrable; on the domain of `L₀` it is square
integrable (`memLp_driftFun_of_hasGeneratorAt`). -/
def driftFun (W : W^{2,2}(ℝ^n)) (x : ℝ^n) : ℝ :=
  ∑ j, x j * (wkpBaseCoordinateCLM (partialDerivCLM j W) : ℝ^n → ℝ) x

/-- An `L²` function times a continuous compactly supported function is integrable. -/
theorem integrable_lp_mul (f : DerivLp n 2 Set.univ) {ψ : ℝ^n → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) : Integrable (fun x ↦ (f : ℝ^n → ℝ) x * ψ x) volume := by
  have h1 : MemLp (f : ℝ^n → ℝ) 2 volume := by simpa [domainMeasure] using Lp.memLp f
  exact h1.integrable_mul (q := 2) (hψ.memLp_of_hasCompactSupport hc)

/-- An `L²` function times a second derivative of a smooth compactly supported function is
integrable. -/
theorem integrable_base_mul_partialDeriv_partialDeriv (W : W^{2,2}(ℝ^n)) (j : Fin n)
    {ψ : ℝ^n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x ↦ (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x *
      PDE.partialDeriv j (fun y ↦ PDE.partialDeriv j ψ y) x) volume :=
  integrable_lp_mul _ (PDE.contDiff_top_partialDeriv (i := j)
    (PDE.contDiff_top_partialDeriv (i := j) hψ)).continuous ((hc.partialDeriv j).partialDeriv j)

/-- An `L²` function times the Laplacian of a smooth compactly supported function is
integrable. -/
theorem integrable_base_mul_laplacian (W : W^{2,2}(ℝ^n)) {ψ : ℝ^n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    Integrable (fun x ↦ (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * PDE.laplacian ψ x) volume := by
  have h := integrable_finsetSum Finset.univ fun j _ ↦
    integrable_base_mul_partialDeriv_partialDeriv W j hψ hc
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [PDE.laplacian, Finset.mul_sum]

/-- **`∫ W Δψ = ∫ (ΔW) ψ`** for an `H²` function `W` and a smooth compactly supported `ψ`: each
second derivative moves across in two steps. -/
theorem integral_base_mul_laplacian (W : W^{2,2}(ℝ^n)) {ψ : ℝ^n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∫ x, (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * PDE.laplacian ψ x =
      ∫ x, (laplacianL2 W : ℝ^n → ℝ) x * ψ x := by
  have hm : MemLp ψ 2 (domainMeasure n univ) := by
    simpa [domainMeasure] using hψ.continuous.memLp_of_hasCompactSupport (μ := volume) hc
  have hΨ : ⇑(hm.toLp ψ) =ᵐ[volume] ψ := by simpa [domainMeasure] using hm.coeFn_toLp
  -- the right side, term by term
  have hR : ∫ x, (laplacianL2 W : ℝ^n → ℝ) x * ψ x = ∑ j, ∫ x, (wkpBaseCoordinateCLM
      (partialDerivCLM j (partialDerivCLM j W)) : ℝ^n → ℝ) x * ψ x := by
    rw [← inner_eq_integral_mul_of_ae (Filter.EventuallyEq.refl _ _) hΨ, laplacianL2, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦
      inner_eq_integral_mul_of_ae (Filter.EventuallyEq.refl _ _) hΨ
  -- one direction: the two derivatives move across one after the other
  have hstep (j : Fin n) : ∫ x, (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x *
      PDE.partialDeriv j (fun y ↦ PDE.partialDeriv j ψ y) x =
      ∫ x, (wkpBaseCoordinateCLM (partialDerivCLM j (partialDerivCLM j W)) : ℝ^n → ℝ) x *
        ψ x := by
    have h1 := integral_base_mul_partialDeriv (lowerOrderCLM (Nat.le_succ 1) W) j
      (PDE.contDiff_top_partialDeriv (i := j) hψ) (hc.partialDeriv j)
    rw [wkpBaseCoordinateCLM_lowerOrderCLM, wkpCoordinateCLM_singleDerivIndex_lowerOrderCLM] at h1
    have h2 := integral_base_mul_partialDeriv (partialDerivCLM j W) j hψ hc
    rw [← wkpBaseCoordinateCLM_partialDeriv] at h2
    rw [h1, h2, neg_neg]
  rw [hR, ← Finset.sum_congr rfl fun j _ ↦ hstep j,
    ← integral_finsetSum _ fun j _ ↦ integrable_base_mul_partialDeriv_partialDeriv W j hψ hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [PDE.laplacian, Finset.mul_sum]

/-- **The resolvent equation at almost every point.** For `n ≥ 2`, `μ > 1/2` and `G ∈ L²`, the
`H²` resolvent `W = (μ - L₀)⁻¹ G` of the free self-similar evolution satisfies
`μ W - (ΔW + ½ W + ½ ξ·∇W) = G` almost everywhere. So the generator acts on `W` as the
differential operator `L₀ = Δ + ½(1 + ξ·∇)`. -/
theorem ae_eq_selfsimilarResolventH2 (hn : 2 ≤ n) {μ : ℝ} (hμ : 1 / 2 < μ)
    (G : W^{0,2}(ℝ^n)) :
    (wkpBaseCoordinateCLM G : ℝ^n → ℝ) =ᵐ[volume] fun x ↦
      μ * (wkpBaseCoordinateCLM (selfsimilarResolventH2 n hn hμ.le G) : ℝ^n → ℝ) x -
        ((laplacianL2 (selfsimilarResolventH2 n hn hμ.le G) : ℝ^n → ℝ) x +
          1 / 2 * (wkpBaseCoordinateCLM (selfsimilarResolventH2 n hn hμ.le G) : ℝ^n → ℝ) x +
          1 / 2 * driftFun (selfsimilarResolventH2 n hn hμ.le G) x) := by
  set W := selfsimilarResolventH2 n hn hμ.le G with hW
  -- the functions involved, and their local integrability
  have hloc (f : DerivLp n 2 Set.univ) : LocallyIntegrable (f : ℝ^n → ℝ) volume := by
    have h1 : MemLp (f : ℝ^n → ℝ) 2 volume := by simpa [domainMeasure] using Lp.memLp f
    exact h1.locallyIntegrable one_le_two
  have hproj : ∀ j : Fin n, Continuous (fun x : ℝ^n ↦ x j) := fun j ↦
    (EuclideanSpace.proj j : ℝ^n →L[ℝ] ℝ).continuous
  have hdloc : LocallyIntegrable (driftFun W) volume := by
    unfold driftFun
    exact locallyIntegrable_finsetSum _ fun j _ ↦ (hloc _).continuous_mul (hproj j)
  refine ae_eq_of_integral_contDiff_smul_eq (hloc _)
    ((((hloc _).smul μ).sub (((hloc _).add ((hloc _).smul (1 / 2 : ℝ))).add
      (hdloc.smul (1 / 2 : ℝ))))) fun ψ hψ hc ↦ ?_
  -- the three integrals of `W` against `ψ`
  have hbase : wkpBaseCoordinateCLM W =
      wkpBaseCoordinateCLM (selfsimilarResolvent n hn (by linarith : 0 < μ) G) :=
    wkpBaseCoordinateCLM_eq_of_baseL2_eq (baseL2_selfsimilarResolventH2 hn hμ.le G)
  have hadj := integral_selfsimilarResolvent_mul_adjoint hn hμ G hψ hc
  rw [← hbase] at hadj
  have hdrift := integral_base_mul_fderiv_apply_self (lowerOrderCLM (Nat.le_succ 1) W) hψ hc
  simp only [wkpBaseCoordinateCLM_lowerOrderCLM,
    wkpCoordinateCLM_singleDerivIndex_lowerOrderCLM] at hdrift
  have hlap := integral_base_mul_laplacian W hψ hc
  -- integrability of the pieces
  have iW : Integrable (fun x ↦ (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * ψ x) volume :=
    integrable_lp_mul _ hψ.continuous hc
  have iL : Integrable (fun x ↦ (laplacianL2 W : ℝ^n → ℝ) x * ψ x) volume :=
    integrable_lp_mul _ hψ.continuous hc
  have iD (j : Fin n) : Integrable (fun x ↦ x j *
      (wkpBaseCoordinateCLM (partialDerivCLM j W) : ℝ^n → ℝ) x * ψ x) volume := by
    have h := integrable_lp_mul (wkpBaseCoordinateCLM (partialDerivCLM j W))
      ((hproj j).mul hψ.continuous) (hc.mul_left (f := fun x : ℝ^n ↦ x j))
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change _ * (x j * ψ x) = x j * _ * ψ x
    ring
  have iF : Integrable (fun x ↦ (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x *
      fderiv ℝ ψ x x) volume := by
    have hcont : Continuous fun x ↦ fderiv ℝ ψ x x :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_id
    have hsupp : HasCompactSupport fun x ↦ fderiv ℝ ψ x x :=
      HasCompactSupport.intro (hc.fderiv (𝕜 := ℝ)).isCompact fun x hx ↦ by
        have h0 : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [h0]
        rfl
    exact integrable_lp_mul _ hcont hsupp
  have iLψ := integrable_base_mul_laplacian W hψ hc
  -- the left side, from the adjoint identity and the two integrations by parts
  have hΔ : ∀ x, Laplacian.laplacian ψ x = PDE.laplacian ψ x := fun x ↦
    ((hψ.contDiffAt (x := x)).of_le (by simp)).coordinate_laplacian_eq_laplacian.symm
  have hG : ∫ x, (wkpBaseCoordinateCLM G : ℝ^n → ℝ) x * ψ x =
      (μ + ((n : ℝ) - 1) / 2) * (∫ x, (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * ψ x) +
        1 / 2 * (∫ x, (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * fderiv ℝ ψ x x) -
        ∫ x, (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * PDE.laplacian ψ x := by
    rw [← hadj]
    calc ∫ x, (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x *
          ((μ + ((n : ℝ) - 1) / 2) * ψ x + 1 / 2 * fderiv ℝ ψ x x - Laplacian.laplacian ψ x)
        = ∫ x, ((μ + ((n : ℝ) - 1) / 2) * ((wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * ψ x) +
            1 / 2 * ((wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * fderiv ℝ ψ x x) -
            (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * PDE.laplacian ψ x) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            change _ * (_ + _ - Laplacian.laplacian ψ x) = _
            rw [hΔ]
            ring)
      _ = _ := by
          have iS : Integrable (fun x ↦ (μ + ((n : ℝ) - 1) / 2) *
              ((wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * ψ x) +
              1 / 2 * ((wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * fderiv ℝ ψ x x)) volume :=
            (iW.const_mul _).add (iF.const_mul _)
          rw [integral_sub iS iLψ, integral_add (iW.const_mul _) (iF.const_mul _),
            integral_const_mul, integral_const_mul]
  -- the right side, by linearity
  have iDs : Integrable (fun x ↦ ∑ j, x j *
      (wkpBaseCoordinateCLM (partialDerivCLM j W) : ℝ^n → ℝ) x * ψ x) volume :=
    integrable_finsetSum _ fun j _ ↦ iD j
  have hRHS : ∫ x, ψ x • (μ * (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x -
      ((laplacianL2 W : ℝ^n → ℝ) x + 1 / 2 * (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x +
        1 / 2 * driftFun W x)) =
      (μ - 1 / 2) * (∫ x, (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * ψ x) -
        (∫ x, (laplacianL2 W : ℝ^n → ℝ) x * ψ x) -
        1 / 2 * ∑ j, ∫ x, x j * (wkpBaseCoordinateCLM (partialDerivCLM j W) : ℝ^n → ℝ) x *
          ψ x := by
    calc ∫ x, ψ x • (μ * (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x -
          ((laplacianL2 W : ℝ^n → ℝ) x + 1 / 2 * (wkpBaseCoordinateCLM W : ℝ^n → ℝ) x +
            1 / 2 * driftFun W x))
        = ∫ x, ((μ - 1 / 2) * ((wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * ψ x) -
            (laplacianL2 W : ℝ^n → ℝ) x * ψ x -
            1 / 2 * ∑ j, x j * (wkpBaseCoordinateCLM (partialDerivCLM j W) : ℝ^n → ℝ) x *
              ψ x) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            simp only [driftFun, smul_eq_mul, Finset.mul_sum]
            have e : ∀ j : Fin n, ψ x * (1 / 2 *
                (x j * (wkpBaseCoordinateCLM (partialDerivCLM j W) : ℝ^n → ℝ) x)) =
                1 / 2 * (x j * (wkpBaseCoordinateCLM (partialDerivCLM j W) : ℝ^n → ℝ) x *
                  ψ x) := fun j ↦ by ring
            simp only [mul_sub, mul_add, Finset.mul_sum, e]
            ring)
      _ = _ := by
          have iS : Integrable (fun x ↦ (μ - 1 / 2) *
              ((wkpBaseCoordinateCLM W : ℝ^n → ℝ) x * ψ x) -
              (laplacianL2 W : ℝ^n → ℝ) x * ψ x) volume := (iW.const_mul _).sub iL
          rw [integral_sub iS (iDs.const_mul _), integral_sub (iW.const_mul _) iL,
            integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦ iD j]
  have hLHS : ∫ x, ψ x • (wkpBaseCoordinateCLM G : ℝ^n → ℝ) x =
      ∫ x, (wkpBaseCoordinateCLM G : ℝ^n → ℝ) x * ψ x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      change ψ x • _ = _
      rw [smul_eq_mul, mul_comm])
  rw [hLHS, hRHS, hG, hdrift, hlap]
  ring

/-- **The generator of the free self-similar evolution is `L₀ = Δ + ½(1 + ξ·∇)` on a subset of
`H²`.** For `n ≥ 2`: if `x` is in the domain of the generator of the free self-similar
evolution on vector `L²(ℝⁿ)`, with value `y`, then `x` is the `L²` field of an `H²` field `w`,
and for every component `i`, almost everywhere,

`yᵢ = Δwᵢ + ½ wᵢ + ½ ξ·∇wᵢ`. -/
theorem exists_h2_ae_eq_of_hasGeneratorAt (hn : 2 ≤ n) {x y : VectorH n 0}
    (h : (vectorSelfsimilarHeatSemigroup n 0).HasGeneratorAt x y) :
    ∃ w : VectorH n 2, vectorLower n 0 (vectorLower n 1 w) = x ∧ ∀ i,
      (wkpBaseCoordinateCLM (y i) : ℝ^n → ℝ) =ᵐ[volume] fun ξ ↦
        (laplacianL2 (w i) : ℝ^n → ℝ) ξ + 1 / 2 * (wkpBaseCoordinateCLM (w i) : ℝ^n → ℝ) ξ +
          1 / 2 * driftFun (w i) ξ := by
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hx := vectorLower_vectorSelfsimilarResolventH2_of_hasGeneratorAt hn h
  refine ⟨vectorSelfsimilarResolventH2 n hn h1.le (x - y), hx, fun i ↦ ?_⟩
  have hae := ae_eq_selfsimilarResolventH2 hn h1 ((x - y) i)
  rw [← vectorSelfsimilarResolventH2_apply] at hae
  -- the base coordinates of `x`, of `w` and of `x - y`
  have hxi : wkpBaseCoordinateCLM (x i) =
      wkpBaseCoordinateCLM (vectorSelfsimilarResolventH2 n hn h1.le (x - y) i) := by
    conv_lhs => rw [← hx]
    rw [vectorLower_apply, wkpBaseCoordinateCLM_lowerOrderCLM, vectorLower_apply,
      wkpBaseCoordinateCLM_lowerOrderCLM]
  have hsub := Lp.coeFn_sub (wkpBaseCoordinateCLM (x i)) (wkpBaseCoordinateCLM (y i))
  simp only [domainMeasure, Measure.restrict_univ] at hsub
  rw [PiLp.sub_apply, map_sub] at hae
  filter_upwards [hae, hsub] with ξ h2 h3
  rw [h3, Pi.sub_apply, hxi] at h2
  linarith

/-- **`ξ·∇f ∈ L²` on the domain of `L₀`** (the clause of
`D = {f ∈ H² : ξ·∇f ∈ L²}`): if `x` is in the domain of the generator of the free self-similar
evolution on vector `L²(ℝⁿ)`, `n ≥ 2`, then `x` is the `L²` field of an `H²` field `w` whose
drift `ξ·∇wᵢ` is square integrable for every component. -/
theorem memLp_driftFun_of_hasGeneratorAt (hn : 2 ≤ n) {x y : VectorH n 0}
    (h : (vectorSelfsimilarHeatSemigroup n 0).HasGeneratorAt x y) :
    ∃ w : VectorH n 2, vectorLower n 0 (vectorLower n 1 w) = x ∧
      ∀ i, MemLp (driftFun (w i)) 2 volume := by
  obtain ⟨w, hw, hae⟩ := exists_h2_ae_eq_of_hasGeneratorAt hn h
  refine ⟨w, hw, fun i ↦ ?_⟩
  have hm (f : DerivLp n 2 Set.univ) : MemLp (f : ℝ^n → ℝ) 2 volume := by
    simpa [domainMeasure] using Lp.memLp f
  have h2 : MemLp (fun ξ ↦ (2 : ℝ) • ((wkpBaseCoordinateCLM (y i) : ℝ^n → ℝ) ξ -
      (laplacianL2 (w i) : ℝ^n → ℝ) ξ -
      (1 / 2 : ℝ) • (wkpBaseCoordinateCLM (w i) : ℝ^n → ℝ) ξ)) 2 volume :=
    (((hm _).sub (hm _)).sub ((hm _).const_smul (1 / 2 : ℝ))).const_smul (2 : ℝ)
  refine h2.ae_eq ((hae i).mono fun ξ hξ ↦ ?_)
  rw [hξ]
  simp only [smul_eq_mul]
  ring

end HeatEquation.WholeSpace

namespace NavierStokes.Stationary

open NavierStokes.Selfsimilar

variable {n : ℕ}

/-- **Test fields are dense in vector `H¹(ℝⁿ)`**: every field of `H¹(ℝⁿ)ⁿ` is in the closed span
of the smooth compactly supported vector fields. Each component is a limit of test functions. -/
theorem mem_topologicalClosure_span_testFieldsOf_true (d : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))) :
    d ∈ (Submodule.span ℝ (testFieldsOf fun _ : ℝ^n → ℝ^n ↦ True)).topologicalClosure := by
  choose f hf hc hlim using fun i ↦
    globalApproximation_WkpSpace (Approximation.standardMollifier n) (p := 2) (by norm_num) 1 (d i)
  set φ : ℕ → ℝ^n → ℝ^n := fun m x ↦ WithLp.toLp 2 fun i ↦ f i m x with hφdef
  have hφ : ∀ m, ContDiff ℝ ∞ (φ m) := fun m ↦ contDiff_piLp' 2 fun i ↦ hf i m
  have hφc : ∀ m, HasCompactSupport (φ m) := fun m ↦
    HasCompactSupport.intro (isCompact_iUnion fun i ↦ hc i m) fun x hx ↦ by
      refine PiLp.ext fun i ↦ ?_
      change f i m x = 0
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (mem_iUnion.mpr ⟨i, h⟩)
  have htend : Tendsto (fun m ↦ testFieldH1 (φ m) (hφ m) (hφc m)) atTop (𝓝 d) := by
    have hcomp : ∀ i, Tendsto (fun m ↦ testFieldH1 (φ m) (hφ m) (hφc m) i) atTop (𝓝 (d i)) :=
      fun i ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (hlim i)
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))).tendsto fun i ↦ d i).comp
      (tendsto_pi_nhds.mpr hcomp)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun m ↦
    Submodule.subset_span ⟨φ m, hφ m, hφc m, trivial, rfl⟩)

/-- **The drift identity for a field with square-integrable drift.** Let `d` be a vector field
in `H¹(ℝⁿ)ⁿ` whose drift `ξ·∇dᵢ` is square integrable for every component: there are `L²`
functions `Eᵢ` equal to `Σⱼ ξⱼ ∂ⱼdᵢ` almost everywhere. Then

`Σᵢ ∫ (ξ·∇dᵢ) dᵢ = -(n/2) Σᵢ ∫ dᵢ²`.

This is integration by parts, `(ξ·∇d) d = ½ ξ·∇(d²)`. PDEAtlas proves it for limits of test
fields by a dilation argument (`drift_eq_neg_half_mul_massPairing`), and every `H¹` field is
such a limit. -/
theorem sum_inner_drift_eq_neg_half_mul_massPairing (d : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n)))
    (E : Fin n → DerivLp n 2 Set.univ)
    (hE : ∀ i, (E i : ℝ^n → ℝ) =ᵐ[volume] fun x ↦
      ∑ j, x j * (wkpCoordinateCLM (singleDerivIndex n j) (d i) : ℝ^n → ℝ) x) :
    ∑ i, inner ℝ (E i) (wkpBaseCoordinateCLM (d i)) = -((n : ℝ) / 2) * massPairing d d := by
  set Ψ : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n)) →L[ℝ] ℝ :=
    -∑ i, (innerSL ℝ (E i) + (n : ℝ) • innerSL ℝ (wkpBaseCoordinateCLM (d i))).comp
      (wkpBaseCoordinateCLM.comp (PiLp.proj 2 (fun _ : Fin n ↦ H¹(ℝ^n)) i)) with hΨ
  have hΨapply : ∀ v, Ψ v = -(∑ i, inner ℝ (E i) (wkpBaseCoordinateCLM (v i))) -
      n * massPairing d v := fun v ↦ by
    simp only [hΨ, neg_apply, sum_apply, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, innerSL_apply_apply, PiLp.proj_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, massPairing]
    ring
  have hΛ : ∀ (φ : ℝ^n → ℝ^n) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), True →
      ∑ i, ∫ x, (wkpBaseCoordinateCLM (d i) : ℝ^n → ℝ) x * fderiv ℝ φ x x i =
        Ψ (testFieldH1 φ hφ hc) := fun φ hφ hc _ ↦ by
    rw [sum_integral_base_mul_fderiv_apply_self d hφ hc, hΨapply, testedDrift_apply]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint : ∀ j : Fin n, Integrable (fun x ↦ x j *
        (wkpCoordinateCLM (singleDerivIndex n j) (d i) : ℝ^n → ℝ) x * φ x i) volume := fun j ↦
      (integrable_and_integral_eq_inner (u := wkpCoordinateCLM (singleDerivIndex n j) (d i))
        (Filter.EventuallyEq.refl _ _) (driftWeight_ae hφ.continuous hc i j)
        (Eventually.of_forall fun x ↦ by ring)).1
    rw [inner_eq_integral_mul_of_ae (hE i) (testFieldH1_base_ae hφ hc i),
      ← integral_finsetSum _ fun j _ ↦ hint j]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Finset.sum_mul]
  have h := drift_eq_neg_half_mul_massPairing (fun _ ↦ True) (fun _ _ _ _ _ ↦ trivial) d Ψ hΛ
    (mem_topologicalClosure_span_testFieldsOf_true d)
  rw [hΨapply] at h
  linarith

end NavierStokes.Stationary

namespace HeatEquation.WholeSpace

open NavierStokes.Stationary

variable {n : ℕ}

/-- **`⟨ΔW, W⟩ = -‖∇W‖₂²` for `W ∈ H²(ℝⁿ)`**: the `L²` inner product of the Laplacian with the
function is minus the sum of the squares of the `L²` norms of the first derivatives. -/
theorem inner_laplacianL2_base (W : W^{2,2}(ℝ^n)) :
    inner ℝ (laplacianL2 W) (wkpBaseCoordinateCLM W) =
      -∑ j, ‖wkpBaseCoordinateCLM (partialDerivCLM j W)‖ ^ 2 := by
  rw [laplacianL2, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hV : lowerOrderCLM (Nat.le_succ 1) W ∈
      (h10SubmoduleOn (n := n) (Ω := Set.univ)).toSubmodule := by
    simpa [h10SubmoduleOn] using
      wkpSpace_mem_Wkp0_univ (by norm_num) (lowerOrderCLM (Nat.le_succ 1) W)
  have hw := (partialDerivCLM j W).property (singleDerivIndex n j)
  rw [singleDerivIndex_toList] at hw
  have h := weakDerivative_integrationByParts_H10 j _ _ hw ⟨lowerOrderCLM (Nat.le_succ 1) W, hV⟩
  change inner ℝ (wkpBaseCoordinateCLM (partialDerivCLM j W))
      (wkpCoordinateCLM (singleDerivIndex n j) (lowerOrderCLM (Nat.le_succ 1) W)) =
    -inner ℝ (wkpCoordinateCLM (singleDerivIndex n j) (partialDerivCLM j W))
      (wkpBaseCoordinateCLM (lowerOrderCLM (Nat.le_succ 1) W)) at h
  rw [wkpCoordinateCLM_singleDerivIndex_lowerOrderCLM, wkpBaseCoordinateCLM_lowerOrderCLM,
    ← wkpBaseCoordinateCLM_partialDeriv, real_inner_self_eq_norm_sq] at h
  rw [h, neg_neg]

/-- The Laplacian in `L²` is additive in the function. -/
theorem laplacianL2_sub (W V : W^{2,2}(ℝ^n)) :
    laplacianL2 (W - V) = laplacianL2 W - laplacianL2 V := by
  simp only [laplacianL2, map_sub, Finset.sum_sub_distrib]

/-- The drift `ξ·∇W` is additive in the function, almost everywhere. -/
theorem driftFun_sub_ae (W V : W^{2,2}(ℝ^n)) :
    driftFun (W - V) =ᵐ[volume] fun x ↦ driftFun W x - driftFun V x := by
  have h : ∀ j : Fin n, (wkpBaseCoordinateCLM (partialDerivCLM j (W - V)) : ℝ^n → ℝ) =ᵐ[volume]
      fun x ↦ (wkpBaseCoordinateCLM (partialDerivCLM j W) : ℝ^n → ℝ) x -
        (wkpBaseCoordinateCLM (partialDerivCLM j V) : ℝ^n → ℝ) x := fun j ↦ by
    rw [map_sub, map_sub]
    have h := Lp.coeFn_sub (wkpBaseCoordinateCLM (partialDerivCLM j W))
      (wkpBaseCoordinateCLM (partialDerivCLM j V))
    simp only [domainMeasure, Measure.restrict_univ] at h
    exact h
  filter_upwards [ae_all_iff.mpr h] with x hx
  simp only [driftFun, hx, mul_sub, Finset.sum_sub_distrib]

/-- **Uniqueness for `(1 - L₀) d = 0` in `H²`.** If an `H²` vector field `d` on `ℝⁿ` satisfies
`d - (Δd + ½ d + ½ ξ·∇d) = 0` almost everywhere, component by component, then `d = 0`.

The drift `ξ·∇d = d - 2Δd` is square integrable, so `∫ (ξ·∇d) d = -(n/2) ∫ d²`. The pairing of
the equation with `d` gives `(1 + n/2) ‖d‖₂² + 2 ‖∇d‖₂² = 0`. -/
theorem eq_zero_of_ae_eq_zero (d : VectorH n 2)
    (h : ∀ i, ∀ᵐ ξ ∂(volume : Measure (ℝ^n)), (wkpBaseCoordinateCLM (d i) : ℝ^n → ℝ) ξ -
      ((laplacianL2 (d i) : ℝ^n → ℝ) ξ + 1 / 2 * (wkpBaseCoordinateCLM (d i) : ℝ^n → ℝ) ξ +
        1 / 2 * driftFun (d i) ξ) = 0) : d = 0 := by
  set E : Fin n → DerivLp n 2 Set.univ := fun i ↦
    wkpBaseCoordinateCLM (d i) - (2 : ℝ) • laplacianL2 (d i) with hEdef
  have hE : ∀ i, (E i : ℝ^n → ℝ) =ᵐ[volume] fun x ↦ ∑ j, x j *
      (wkpCoordinateCLM (singleDerivIndex n j) (vectorLower n 1 d i) : ℝ^n → ℝ) x := fun i ↦ by
    have h₁ := Lp.coeFn_sub (wkpBaseCoordinateCLM (d i)) ((2 : ℝ) • laplacianL2 (d i))
    have h₂ := Lp.coeFn_smul (2 : ℝ) (laplacianL2 (d i))
    simp only [domainMeasure, Measure.restrict_univ] at h₁ h₂
    filter_upwards [h₁, h₂, h i] with x hx₁ hx₂ hx
    simp only [hEdef, hx₁, Pi.sub_apply, hx₂, Pi.smul_apply, smul_eq_mul, vectorLower_apply,
      wkpCoordinateCLM_singleDerivIndex_lowerOrderCLM]
    change _ = driftFun (d i) x
    linarith
  have hB := sum_inner_drift_eq_neg_half_mul_massPairing (vectorLower n 1 d) E hE
  have hexp : ∀ i, inner ℝ (E i) (wkpBaseCoordinateCLM (vectorLower n 1 d i)) =
      ‖wkpBaseCoordinateCLM (d i)‖ ^ 2 +
        2 * ∑ j, ‖wkpBaseCoordinateCLM (partialDerivCLM j (d i))‖ ^ 2 := fun i ↦ by
    rw [vectorLower_apply, wkpBaseCoordinateCLM_lowerOrderCLM, inner_sub_left,
      real_inner_smul_left, inner_laplacianL2_base, real_inner_self_eq_norm_sq]
    ring
  have hmass : massPairing (vectorLower n 1 d) (vectorLower n 1 d) =
      ∑ i, ‖wkpBaseCoordinateCLM (d i)‖ ^ 2 := by
    simp only [massPairing, vectorLower_apply, wkpBaseCoordinateCLM_lowerOrderCLM,
      real_inner_self_eq_norm_sq]
  rw [hmass, Finset.sum_congr rfl fun i _ ↦ hexp i, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hB
  have hG : 0 ≤ ∑ i, ∑ j, ‖wkpBaseCoordinateCLM (partialDerivCLM j (d i))‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hM : 0 ≤ ∑ i, ‖wkpBaseCoordinateCLM (d i)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM0 : ∑ i, ‖wkpBaseCoordinateCLM (d i)‖ ^ 2 = 0 := by nlinarith
  refine PiLp.ext fun i ↦ wkpBaseCoordinateCLM_injective isOpen_univ ?_
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hM0 i (Finset.mem_univ i)
  rw [PiLp.zero_apply, map_zero, ← norm_eq_zero]
  exact pow_eq_zero_iff (two_ne_zero) |>.mp hi

/-- **The converse: an `H²` field with square-integrable drift is in the domain of `L₀`.** For
`n ≥ 2`, let `w` be an `H²` vector field on `ℝⁿ` whose drift `ξ·∇wᵢ` is square integrable for
every component. Then the `L²` field of `w` is in the domain of the generator of the free
self-similar evolution, and the generator has there the value `y` with

`yᵢ = Δwᵢ + ½ wᵢ + ½ ξ·∇wᵢ` almost everywhere.

With `exists_h2_ae_eq_of_hasGeneratorAt` and `memLp_driftFun_of_hasGeneratorAt` this is the
domain `{f ∈ H² : ξ·∇f ∈ L²}` of `L₀ = Δ + ½(1 + ξ·∇)`.

Proof: `y` is in `L²`. The resolvent `v = (1 - L₀)⁻¹ (w - y)` is in the domain, it is an `H²`
field, and `(1 - L₀)(w - v) = 0` almost everywhere. By uniqueness `w = v`. -/
theorem exists_hasGeneratorAt_of_memLp_driftFun (hn : 2 ≤ n) (w : VectorH n 2)
    (hw : ∀ i, MemLp (driftFun (w i)) 2 volume) :
    ∃ y : VectorH n 0, (vectorSelfsimilarHeatSemigroup n 0).HasGeneratorAt
        (vectorLower n 0 (vectorLower n 1 w)) y ∧
      ∀ i, (wkpBaseCoordinateCLM (y i) : ℝ^n → ℝ) =ᵐ[volume] fun ξ ↦
        (laplacianL2 (w i) : ℝ^n → ℝ) ξ + 1 / 2 * (wkpBaseCoordinateCLM (w i) : ℝ^n → ℝ) ξ +
          1 / 2 * driftFun (w i) ξ := by
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hm : ∀ i, MemLp (driftFun (w i)) 2 (domainMeasure n univ) := fun i ↦ by
    simpa [domainMeasure] using hw i
  -- the value of the generator
  set y : VectorH n 0 := WithLp.toLp 2 fun i ↦ lpToZeroOrder (laplacianL2 (w i) +
    (1 / 2 : ℝ) • wkpBaseCoordinateCLM (w i) + (1 / 2 : ℝ) • (hm i).toLp _) with hydef
  have hy : ∀ i, (wkpBaseCoordinateCLM (y i) : ℝ^n → ℝ) =ᵐ[volume] fun ξ ↦
      (laplacianL2 (w i) : ℝ^n → ℝ) ξ + 1 / 2 * (wkpBaseCoordinateCLM (w i) : ℝ^n → ℝ) ξ +
        1 / 2 * driftFun (w i) ξ := fun i ↦ by
    have hyi : wkpBaseCoordinateCLM (y i) = laplacianL2 (w i) +
        (1 / 2 : ℝ) • wkpBaseCoordinateCLM (w i) + (1 / 2 : ℝ) • (hm i).toLp _ :=
      wkpBaseCoordinateCLM_lpToZeroOrder _
    have h₁ := Lp.coeFn_add (laplacianL2 (w i) + (1 / 2 : ℝ) • wkpBaseCoordinateCLM (w i))
      ((1 / 2 : ℝ) • (hm i).toLp _)
    have h₂ := Lp.coeFn_add (laplacianL2 (w i)) ((1 / 2 : ℝ) • wkpBaseCoordinateCLM (w i))
    have h₃ := Lp.coeFn_smul (1 / 2 : ℝ) (wkpBaseCoordinateCLM (w i))
    have h₄ := Lp.coeFn_smul (1 / 2 : ℝ) ((hm i).toLp _)
    have h₅ := (hm i).coeFn_toLp
    simp only [domainMeasure, Measure.restrict_univ] at h₁ h₂ h₃ h₄ h₅
    rw [hyi]
    filter_upwards [h₁, h₂, h₃, h₄, h₅] with ξ e₁ e₂ e₃ e₄ e₅
    simp only [e₁, Pi.add_apply, e₂, e₃, e₄, Pi.smul_apply, e₅, smul_eq_mul]
  set x := vectorLower n 0 (vectorLower n 1 w) with hxdef
  set v := vectorSelfsimilarResolventH2 n hn h1.le (x - y) with hvdef
  have hlow : vectorLower n 0 (vectorLower n 1 v) =
      vectorSelfsimilarResolvent n hn one_pos (x - y) :=
    vectorLower_vectorLower_vectorSelfsimilarResolventH2 hn h1.le (x - y)
  -- `(1 - L₀)(w - v) = 0` almost everywhere
  have hwv : w - v = 0 := eq_zero_of_ae_eq_zero (w - v) fun i ↦ by
    have hres := ae_eq_selfsimilarResolventH2 hn h1 ((x - y) i)
    have hxy := Lp.coeFn_sub (wkpBaseCoordinateCLM (x i)) (wkpBaseCoordinateCLM (y i))
    have hb := Lp.coeFn_sub (wkpBaseCoordinateCLM (w i)) (wkpBaseCoordinateCLM (v i))
    have hL := Lp.coeFn_sub (laplacianL2 (w i)) (laplacianL2 (v i))
    simp only [domainMeasure, Measure.restrict_univ] at hxy hb hL
    have hxi : wkpBaseCoordinateCLM (x i) = wkpBaseCoordinateCLM (w i) := by
      rw [hxdef, vectorLower_apply, wkpBaseCoordinateCLM_lowerOrderCLM, vectorLower_apply,
        wkpBaseCoordinateCLM_lowerOrderCLM]
    have hsub : wkpBaseCoordinateCLM (x i - y i) =
        wkpBaseCoordinateCLM (w i) - wkpBaseCoordinateCLM (y i) := by rw [map_sub, hxi]
    rw [PiLp.sub_apply, hsub] at hres
    rw [hxi] at hxy
    rw [PiLp.sub_apply, map_sub, laplacianL2_sub]
    filter_upwards [hres, hxy, hb, hL, hy i, driftFun_sub_ae (w i) (v i)] with ξ e₁ e₂ e₃ e₄ e₅ e₆
    rw [e₂, Pi.sub_apply, e₅] at e₁
    rw [e₃, e₄, e₆, Pi.sub_apply, Pi.sub_apply]
    have e₇ : (wkpBaseCoordinateCLM (selfsimilarResolventH2 n hn h1.le (x i - y i)) : ℝ^n → ℝ) ξ =
        (wkpBaseCoordinateCLM (v i) : ℝ^n → ℝ) ξ := rfl
    have e₈ : (laplacianL2 (selfsimilarResolventH2 n hn h1.le (x i - y i)) : ℝ^n → ℝ) ξ =
        (laplacianL2 (v i) : ℝ^n → ℝ) ξ := rfl
    have e₉ : driftFun (selfsimilarResolventH2 n hn h1.le (x i - y i)) ξ = driftFun (v i) ξ := rfl
    rw [e₇, e₈, e₉] at e₁
    linarith
  have hgen := hasGeneratorAt_vectorSelfsimilarResolvent hn one_pos (x - y)
  rw [← hlow, ← sub_eq_zero.mp hwv, ← hxdef, one_smul, sub_sub_cancel] at hgen
  exact ⟨y, hgen, hy⟩

end HeatEquation.WholeSpace

