/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Spaces.Sobolev.Calculus.LocalLipschitz
public import PDE.Spaces.Sobolev.Calculus.Product.MatrixPairing
public import PDE.FDeriv.Operators

/-!
# A locally Lipschitz field as a `W^{1,∞}` coefficient on a bounded open set

## Motivation

A weak form with a drift, such as the similarity form of the Navier–Stokes profile equation,
takes its background field as coefficients in `W^{1,∞}(Ω)`. A candidate profile is a function
that is locally Lipschitz and differentiable away from one point. Which coefficients does it
give on a bounded open set, and what do they inherit from the function?

## The idea

A locally Lipschitz function on `ℝⁿ` is in `W^{1,∞}` of every bounded open set, with its
classical partial derivatives as weak derivatives. Take the components of the field one by
one. Then the rows of the coefficients are the components and their classical partial
derivatives, almost everywhere. So a field that is divergence free almost everywhere has
coefficients with zero weak divergence, and a pointwise lower bound of the quadratic form of
`∇v + T`, for a bounded matrix field `T`, is a lower bound of the matrix of the first-order
rows plus the `L^∞` entries of `T`.

## Main results

All of them hold for every locally Lipschitz field on `ℝⁿ` and every bounded open set (scope:
all).

* `lipschitzCoefficient`: the components of the field as elements of `W^{1,∞}(Ω)`.
* `lipschitzCoefficient_base_ae`, `lipschitzCoefficient_deriv_ae`: the rows are the components
  and their classical partial derivatives.
* `sum_lipschitzCoefficient_deriv`: zero weak divergence, for a field that is divergence free
  almost everywhere.
* `operatorEntry`, `operatorEntry_ae` (all essentially bounded matrix fields, all measurable
  sets): the entries of a matrix field as elements of `L^∞(Ω)`.
* `ae_firstOrderRows_add_ge` (all coefficients whose first-order rows are the classical
  partial derivatives of a field): the matrix inequality that the coercivity of a compensated
  form asks for, from the pointwise inequality `-η |w|² ≤ ⟨(∇v + T) w, w⟩`.

## Relations

The coefficients are chosen by `exists_sobolev_rows_of_locallyLipschitz`. The hypothesis of
`ae_firstOrderRows_add_ge` on the entries is the one of
`sum_inner_smul_baseCoordCLM_eq_integral`, and its conclusion is the hypothesis of
`NavierStokes.similarityPrincipalForm_lower_bound`. The module belongs next to
`PDE/Spaces/Sobolev/Calculus/LocalLipschitz.lean`.

BlowupZoo's level 8 has these declarations for one field, its frozen candidate, with the same
proofs: `frozenVelocityCoefficient`, its three lemmas on the rows,
`sum_frozenVelocityCoefficient_deriv` and `ae_frozenVelocityCoefficient_compensation`
(`NavierStokes/Nonuniqueness/Correction/FrozenCoefficients.lean`), and `cartesianMultiplier`
(`Profile/CompensationMultiplier.lean`) for `operatorEntry`. They are the case of that field:
BlowupZoo proves `frozenVelocityCoefficient_eq_lipschitzCoefficient` and
`CompensationCoefficients.cartesianMultiplier_eq_operatorEntry`
(`NavierStokes/Nonuniqueness/Exact/Profile/Level8Links.lean`). Level 8 is not edited, so its
lemmas keep their own proofs.

## What stays open

Coefficients in `W^{1,p}` for `p < ∞` (the same choice works), and unbounded open sets.
-/

@[expose] public noncomputable section

namespace SobolevSpace

open MeasureTheory GraphSpace
open scoped ENNReal Sobolev RealInnerProductSpace

variable {n : ℕ} {v : ℝ^n → ℝ^n} {Ω : Set (ℝ^n)}

/-- The components of a locally Lipschitz field are locally Lipschitz. -/
theorem locallyLipschitz_component (hv : LocallyLipschitz v) (i : Fin n) :
    LocallyLipschitz fun x ↦ v x i :=
  (EuclideanSpace.proj i : ℝ^n →L[ℝ] ℝ).lipschitzWith.locallyLipschitz.comp hv

/-- **A locally Lipschitz field as coefficients in `W^{1,∞}(Ω)`**, on a bounded open set: the
component `i` of the field, with its classical partial derivatives as first-order rows. -/
def lipschitzCoefficient (hv : LocallyLipschitz v) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (i : Fin n) : W^{1,∞}(Ω) :=
  Classical.choose (exists_sobolev_rows_of_locallyLipschitz (p := ∞)
    (locallyLipschitz_component hv i) hΩ hb)

/-- The rows of the coefficient are the component and its classical partial derivatives. -/
theorem lipschitzCoefficient_rows (hv : LocallyLipschitz v) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (i : Fin n) (a : DerivIndex n 1) :
    ((lipschitzCoefficient hv hΩ hb i).val a : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
      firstOrderRows (fun x ↦ v x i) (fun j ↦ PDE.partialDeriv j fun x ↦ v x i) a :=
  Classical.choose_spec (exists_sobolev_rows_of_locallyLipschitz (p := ∞)
    (locallyLipschitz_component hv i) hΩ hb) a

/-- The base row of the coefficient is the component of the field. -/
theorem lipschitzCoefficient_base_ae (hv : LocallyLipschitz v) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (i : Fin n) :
    ((lipschitzCoefficient hv hΩ hb i : WkpAmbientOn n 1 ∞ Ω) (baseIndex n 1) :
      ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] fun x ↦ v x i := by
  simpa only [firstOrderRows_baseIndex] using lipschitzCoefficient_rows hv hΩ hb i (baseIndex n 1)

/-- The first-order rows of the coefficient are the classical partial derivatives. -/
theorem lipschitzCoefficient_deriv_ae (hv : LocallyLipschitz v) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (i j : Fin n) :
    ((lipschitzCoefficient hv hΩ hb i : WkpAmbientOn n 1 ∞ Ω) (singleDerivIndex n j) :
      ℝ^n → ℝ) =ᵐ[domainMeasure n Ω] PDE.partialDeriv j fun x ↦ v x i := by
  simpa only [firstOrderRows_singleDerivIndex] using
    lipschitzCoefficient_rows hv hΩ hb i (singleDerivIndex n j)

/-- **The coefficients of a field that is divergence free almost everywhere have zero weak
divergence.** -/
theorem sum_lipschitzCoefficient_deriv (hv : LocallyLipschitz v) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (hdiv : ∀ᵐ x ∂(volume : Measure (ℝ^n)), PDE.divergence v x = 0) :
    ∑ i, (lipschitzCoefficient hv hΩ hb i : WkpAmbientOn n 1 ∞ Ω) (singleDerivIndex n i) = 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦
      (lipschitzCoefficient hv hΩ hb i : WkpAmbientOn n 1 ∞ Ω) (singleDerivIndex n i)),
    ae_all_iff.mpr fun i ↦ lipschitzCoefficient_deriv_ae hv hΩ hb i i,
    ae_restrict_of_ae hdiv, Lp.coeFn_zero ℝ ∞ (domainMeasure n Ω)] with x hsum hd hx hz
  rw [hsum, hz]
  simp only [hd]
  exact hx

/-- **The entries of an essentially bounded matrix field as elements of `L^∞(Ω)`**: the entry
`(k, j)` is `x ↦ (T(x) e_j)_k`. -/
def operatorEntry (T : ℝ^n → ℝ^n →L[ℝ] ℝ^n) (hT : MemLp T ∞ (domainMeasure n Ω))
    (k j : Fin n) : DerivLp n ∞ Ω :=
  (((EuclideanSpace.proj k : ℝ^n →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ (ℝ^n) (EuclideanSpace.single j (1 : ℝ)))).comp_memLp' hT).toLp _

/-- The entry `(k, j)` of the class is `x ↦ (T(x) e_j)_k` almost everywhere. -/
theorem operatorEntry_ae (T : ℝ^n → ℝ^n →L[ℝ] ℝ^n) (hT : MemLp T ∞ (domainMeasure n Ω))
    (k j : Fin n) :
    (operatorEntry T hT k j : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
      fun x ↦ T x (EuclideanSpace.single j 1) k :=
  MemLp.coeFn_toLp _

/-- **The matrix inequality of a compensated form from a pointwise inequality.** Let `b` be
coefficients in `W^{1,∞}(Ω)` whose first-order rows are the classical partial derivatives of a
field `v`, and let `Q` be `L^∞` entries of a matrix field `T`. If, at almost every `x`, the
field is differentiable and `-η |w|² ≤ ⟨(∇v(x) + T(x)) w, w⟩` for every `w`, then
`-η ∑ₖ wₖ² ≤ ∑ₖⱼ (∂ⱼbₖ + Qₖⱼ) wⱼ wₖ` almost everywhere on `Ω`. For the coefficients of a locally
Lipschitz field the hypothesis on the rows is `lipschitzCoefficient_deriv_ae`. -/
theorem ae_firstOrderRows_add_ge (b : Fin n → W^{1,∞}(Ω))
    (hb : ∀ k j, ((b k : WkpAmbientOn n 1 ∞ Ω) (singleDerivIndex n j) : ℝ^n → ℝ)
      =ᵐ[domainMeasure n Ω] PDE.partialDeriv j fun x ↦ v x k)
    (Q : Fin n → Fin n → DerivLp n ∞ Ω) (T : ℝ^n → ℝ^n →L[ℝ] ℝ^n)
    (hQ : ∀ k j, (Q k j : ℝ^n → ℝ) =ᵐ[domainMeasure n Ω]
      fun x ↦ T x (EuclideanSpace.single j 1) k) {η : ℝ}
    (hcomp : ∀ᵐ x ∂(volume : Measure (ℝ^n)), DifferentiableAt ℝ v x ∧
      ∀ w : ℝ^n, -η * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ v x w + T x w, w⟫) :
    ∀ᵐ x ∂domainMeasure n Ω, ∀ w : Fin n → ℝ,
      -η * ∑ k, w k ^ 2 ≤ ∑ k, ∑ j,
        ((b k : WkpAmbientOn n 1 ∞ Ω) (singleDerivIndex n j) + Q k j) x * w j * w k := by
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ hb k j,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ hQ k j,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ Lp.coeFn_add
      ((b k : WkpAmbientOn n 1 ∞ Ω) (singleDerivIndex n j)) (Q k j),
    ae_restrict_of_ae hcomp] with x hd hq hadd hx
  intro w
  let u : ℝ^n := WithLp.toLp 2 w
  let A : ℝ^n →L[ℝ] ℝ^n := fderiv ℝ v x + T x
  -- The entries of the sum are those of `∇v(x) + T(x)`.
  have hentry (k j : Fin n) :
      ((b k : WkpAmbientOn n 1 ∞ Ω) (singleDerivIndex n j) + Q k j) x =
        A (EuclideanSpace.single j 1) k := by
    rw [hadd k j, Pi.add_apply, hd k j, hq k j, ← PDE.partialDeriv_apply j k hx.1]
    rfl
  have hquad : ∑ k, ∑ j,
      ((b k : WkpAmbientOn n 1 ∞ Ω) (singleDerivIndex n j) + Q k j) x * w j * w k =
        ⟪A u, u⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [continuousLinearMap_apply_coordinate, Real.inner_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hentry]
  have hnorm : ∑ k, w k ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hquad, hnorm]
  exact hx.2 u

end SobolevSpace
