/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointKinetic.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Abel

/-!
# The coefficients `K` and `Ω` of the endpoint problem at one label

At each label the endpoint problem has two coefficients: `K = F* F` and `Ω = F* (M* - M) F`, for the
deformation gradient `F` and the velocity gradient `M`. They are `TorusEuler.kineticForm` and
`TorusEuler.vorticityForm`, and `TorusEuler.kineticForm_elliptic` shows `D⁻² |v|² ≤ ⟨K v, v⟩` when
`F` has a left inverse of norm at most `D`, `D > 0`. `TorusEuler.hasDerivWithinAt_kineticForm` gives
the derivative `Ω + 2 F* M F` of `K` when `F' = M F`. Eleven other modules use each of the two
definitions, among them `Euler.Torus.Endpoint.PhysicalMeanSolve`.

## Motivation

Section 4 of the paper writes the endpoint problem for the mean correction with two coefficients
in the label variable, defined in (4.1): `K = (DₐX)ᵀ DₐX` and `Ω = (DₐX)ᵀ (Mᵀ − M) DₐX`, where `X`
is the flow of the parent and `M = (∇u) ∘ X`. What are these as operators, how elliptic is `K`,
and what is the time derivative of `K`? The ellipticity is hypothesis (A.1) of Theorem A.1 with
the constant `D₋⁻²`. The derivative is the identity (4.2), which turns the integrated equation
(4.9) into the momentum equation (4.11) in the proof of Theorem 4.2.

## The idea

Fix a label and write `F` for the deformation gradient `DₐX` and `M` for the velocity gradient
along the path, both bounded operators on a real Hilbert space (`ℝ³` in the application). Then
`K = F* F`, so `⟨K v, v⟩ = |F v|²`. If `G` is a left inverse of `F` with `‖G‖ ≤ D`, then
`|v| = |G F v| ≤ D |F v|`, which gives `⟨K v, v⟩ ≥ D⁻² |v|²`. If `F` moves by the flow equation
`∂ₜF = M F`, the product rule gives `∂ₜK = F* M* F + F* M F = Ω + 2 F* M F`.

## Main results

* **definition** `TorusEuler.kineticForm`: the operator `K = F* F` of a bounded operator `F`.
* **definition** `TorusEuler.vorticityForm`: the operator `Ω = F* (M* − M) F` of two bounded
  operators `F` and `M`.
* **lemma** `TorusEuler.inner_kineticForm_self`: `⟨K v, v⟩ = |F v|²` for every vector `v`.
* **lemma** `TorusEuler.kineticForm_elliptic`: for bounded operators `F`, `G` on a real Hilbert
  space with `G F = 1` and `‖G‖ ≤ D`, `D > 0`, one has `D⁻² |v|² ≤ ⟨K v, v⟩` for every `v`.
* **lemma** `TorusEuler.hasDerivWithinAt_kineticForm`: if a curve `F` of operators has at `t`,
  within a set `s`, the derivative `M F(t)`, then `K` has there the derivative
  `Ω + 2 F(t)* M F(t)`. This is (4.2).

## Relations

The module uses only Mathlib. `TorusEuler.inner_kineticForm_self` is used by
`TorusEuler.endpointMixedPathCoefficient_inner_eq_energy`. `TorusEuler.kineticForm_elliptic`
gives the coercivity of the fixed-time coefficient in `Euler.Torus.Endpoint.PhysicalMeanSolve`
and in `Euler.Torus.Paper.PhysicalMeanStatements`. `TorusEuler.hasDerivWithinAt_kineticForm` is
used in `Euler.Torus.Endpoint.PhysicalTimeSolve` to differentiate the integrated equation. The
two definitions are used wherever the coefficients of a parent appear, for instance in
`Euler.Torus.Endpoint.PhysicalJetData` and `Euler.Torus.Endpoint.MeanCoefficientBudgets`, and
`vorticityForm` enters the quadratic form `TorusEuler.endpointL2Energy` of
`Euler.Torus.Endpoint.L2Coercivity`.

## What stays open

The statements are operator algebra at one label and one time. The flow equation `∂ₜF = M F` and
the left inverse with its bound are hypotheses. For a parent velocity with its flow,
`TorusEuler.exists_paperMeanParent_of_flow` derives the flow equation and the left inverse; the
bound for the inverse stays a hypothesis there too. The module does not state that `Ω` is
skew-symmetric.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Cauchy–Green operator (K=F^*F) of (4.1). Here `F` stands for the deformation gradient
`DₐX` of the parent flow at one label and one time, as a bounded operator on a real Hilbert
space. It is the first coefficient of the endpoint problem (4.9). Its quadratic form
`⟨K v, v⟩ = |F v|²` is the squared size of the Eulerian velocity `F v` of a label velocity `v`. -/
noncomputable def kineticForm (F : E →L[ℝ] E) : E →L[ℝ] E :=
  F.adjoint.comp F

/-- The pulled-back skew coefficient (Omega=F^*(M^*-M)F) of (4.1). Here `F` stands for the
deformation gradient `DₐX` and `M` for the velocity gradient `(∇u) ∘ X` at one label and one
time. In three dimensions `M* − M` acts as the vector product with minus the vorticity, so `Ω` is
the vorticity of the parent pulled back to labels. It is the second coefficient of the endpoint
problem (4.9). -/
noncomputable def vorticityForm (F M : E →L[ℝ] E) : E →L[ℝ] E :=
  F.adjoint.comp ((M.adjoint - M).comp F)

/-- The quadratic form of `K = F* F` is `⟨K v, v⟩ = |F v|²`. -/
theorem inner_kineticForm_self (F : E →L[ℝ] E) (v : E) :
    ⟪kineticForm F v, v⟫_ℝ = ‖F v‖ ^ 2 := by
  rw [kineticForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]

/-- The pointwise ellipticity (D_-^{-2}), from the bound on the inverse deformation.

Let `F` and `G` be bounded operators on a real Hilbert space with `G F = 1` and `‖G‖ ≤ D` for
some `D > 0`. Then `D⁻² |v|² ≤ ⟨K v, v⟩` for every `v`, where `K = F* F`. This is hypothesis (A.1)
of Theorem A.1 of the paper with `κ = D₋⁻²`; the fixed-time inverse of `v ↦ ℙ(K v)` rests on it.
The proof is `|v| = |G F v| ≤ D |F v|` and `⟨K v, v⟩ = |F v|²`. -/
theorem kineticForm_elliptic {F G : E →L[ℝ] E} {D : ℝ} (hD : 0 < D)
    (hGF : G.comp F = ContinuousLinearMap.id ℝ E) (hG : ‖G‖ ≤ D) (v : E) :
    (D ^ 2)⁻¹ * ‖v‖ ^ 2 ≤ ⟪kineticForm F v, v⟫_ℝ := by
  have hv : G (F v) = v := DFunLike.congr_fun hGF v
  have hnorm : ‖v‖ ≤ D * ‖F v‖ := calc
    ‖v‖ = ‖G (F v)‖ := congrArg norm hv.symm
    _ ≤ ‖G‖ * ‖F v‖ := G.le_opNorm (F v)
    _ ≤ D * ‖F v‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg _)
  rw [inner_kineticForm_self, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hD 2), mul_comm,
    ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- The time derivative of (K) with the vorticity term as in (4.2).

Let `F` be a curve of bounded operators that has at `t`, within a set `s` of times, the
derivative `M F(t)` for a bounded operator `M`. Then `r ↦ K(F(r))` has at `t` within `s` the
derivative `Ω + 2 F(t)* M F(t)`, with `Ω = F(t)* (M* − M) F(t)`. This is the second identity of
(4.2), `∂ₜK − Ω = 2 (DₐX)ᵀ ∂ₜDₐX`. `Euler.Torus.Endpoint.PhysicalTimeSolve` uses it to pass from
the integrated equation (4.9) to the momentum equation in labels. The proof is the product rule
for `F* F`, with the adjoint as a bounded linear map. -/
theorem hasDerivWithinAt_kineticForm {F : ℝ → E →L[ℝ] E} {M : E →L[ℝ] E}
    {s : Set ℝ} {t : ℝ} (hF : HasDerivWithinAt F (M.comp (F t)) s t) :
    HasDerivWithinAt (fun r => kineticForm (F r))
      (vorticityForm (F t) M + (2 : ℝ) • (F t).adjoint.comp (M.comp (F t))) s t := by
  let A : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
  have hA : HasDerivWithinAt (fun r => (F r).adjoint) (M.comp (F t)).adjoint s t :=
    A.hasFDerivAt.comp_hasDerivWithinAt t hF
  refine (hA.clm_comp hF).congr_deriv ?_
  simp only [vorticityForm, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, two_smul]
  abel

end TorusEuler
