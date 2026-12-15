/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.FiniteRank
public import PDE.Analysis.Evolution.FiniteRankResponse.Volterra

/-!
# The finite-rank split `W = W₁ + Ŵ₂` as a linear Volterra equation

## Motivation

Given the perturbation `W` of the profile, is there a part `W₁` with `W = W₁ + Ŵ₂`, when the
finite-rank part `Ŵ₂` is defined through functionals of `W₁` itself? This module proves that it
exists, for all times and on every finite horizon, and that it is unique for all times (step 2 of
the outline, the finite-rank split; question `bb-steps`).

## The idea

Chen and Hou split the perturbation `W` of the profile as `W = W₁ + Ŵ₂` with
`Ŵ₂(t) = ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds` (Part I (4.19)), where the coefficients of the linear
modes are linear functionals of `W₁` and those of the nonlinear modes are functionals of `W`.
Part I, Remark 4.3 notes that (4.19) does not determine `Ŵ₂` by itself, and Lemma 4.7 sketches
well-posedness of the `W₁` equation. Here `W` is given (it comes from the solution of the
rescaled equations by the change of variables (2.20)), so the split is a linear problem: the
coefficients `c_l(t) = ℓ_l(ω₁(t))` of the linear modes solve the finite linear Volterra system

`c_l(t) = ℓ_l(ω(t)) - ∑_{l'} ∫₀ᵗ c_{l'}(s) K_{l l'}(t - s) ds`
`         - ∑_k ∫₀ᵗ a_{nl,k}(W(s)) K_{l k}(t - s) ds`

with the scalar kernels `K_{l m}(τ) = ℓ_l(ω̂_m(τ))` (`FiniteRankData.kernel`), and
`W₁ = W - Ŵ₂` follows. No well-posedness of the `W₁` equation is used.

The system comes from applying `ℓ_l` to the vorticity component of `W₁ = W - Ŵ₂`. It is a linear
Volterra equation of the second kind, `c(t) = f(t) + ∫₀ᵗ K(t - s) c(s) ds`, for finitely many
scalar functions of time. For a kernel that is measurable and bounded on every `[0, T]` and a
continuous forcing `f` it has a continuous solution. The kernel may jump in time, as
the approximate solutions do at their stopping times. Conversely, a continuous solution `c`
defines `W₁ = W - ∑_m ∫₀ᵗ a_m(s) F̂_m(t - s) ds`, with `a_l = c_l` for the linear modes and
`a_k = a_{nl,k}(W)` for the nonlinear modes. Then `ℓ_l(ω₁) = c_l`, so the Duhamel sum is the
finite-rank part of this `W₁`. In the other direction the linear coefficients of every split solve
the system, and a linear Volterra equation has only one continuous solution (Gronwall), so the
split is unique. This needs the split as an equation of states, on the whole plane: the
functionals `ℓ_l` read the whole vorticity field.

The interface allows any linear map as a functional of the velocity approximation and defines
`c_ω` as a Bochner integral, so two hypotheses are explicit:

* `FiniteRankData.HasVolterraKernel`: the kernels are measurable and bounded on every `[0, T]`,
  and every functional commutes with the Duhamel integral of every mode. Both hold for
  approximate solutions with a finite separated representation `F̂_m(τ) = ∑_k φ_{mk}(τ) G_{mk}`
  with locally bounded `φ_{mk}`, such as the spline snapshots interpolated in time and the
  analytic corrections of Part II, Section 3.
* `FiniteRankData.AdmitsSplitOn P W S`: on the time set `S` the functionals of `W` are
  continuous and additive on `W` minus Duhamel integrals of the modes (automatic for the linear
  maps of the velocity approximation; for `c_ω` it is the integrability of the integrands).

## Main results

* `FiniteRankData.kernel`, `FiniteRankData.coefficientKernel`, `FiniteRankData.coefficientForcing`
  and `FiniteRankData.modeCoefficient`: the scalar kernels `K_{l m}`, the operator kernel and the
  forcing of the Volterra system, and the coefficients of all modes made of a solution `c` and
  the nonlinear functionals of `W` (construction).
* `FiniteRankData.HasVolterraKernel` and `FiniteRankData.AdmitsSplitOn`: the two hypotheses, as
  structures (definitions; other modules prove them, see Relations).
* `FiniteRankData.exists_split_of_volterra`: a continuous solution of the Volterra system on a
  time set `S` gives the split on `S`. It is the general form of the two existence theorems (all
  sets `S` of nonnegative times that contain `[0, t]` with each of their points `t`).
* `exists_finiteRank_split`: a split `IsFiniteRankSplit P D W W₁` exists, with
  `W₁(t) = W(t) - Ŵ₂(t)` as states for all `t ≥ 0`; `exists_finiteRank_split_Icc` is the same on a
  finite horizon `[0, T₀]`, for the continuation argument (all data and perturbations with the
  two hypotheses; existence statements).
* `FiniteRankData.linearCoefficients_eq_add_responseIntegral`: the linear coefficients of a split
  solve the Volterra system (all splits at all times `t ≥ 0` of the time set).
* `IsFiniteRankSplit.unique`: two splits of the same perturbation agree at all times `t ≥ 0`
  (all data and perturbations with the two hypotheses).

## Relations

The Duhamel term `duhamel`, the finite-rank part `finiteRankPart`, the coefficients
`FiniteRankData.coefficient` and the predicate `IsFiniteRankSplit` are defined in
`Interfaces/FiniteRank.lean`. Existence for the Volterra system is
`PDE.Analysis.Evolution.exists_eq_add_responseIntegral` and `exists_eq_add_responseIntegral_Icc`
of PDEAtlas, by Picard iteration. `exists_finiteRank_split` and `exists_finiteRank_split_Icc` are
corollaries of `FiniteRankData.exists_split_of_volterra`.

`Stability/FiniteRankStability.lean` uses `exists_finiteRank_split_Icc` for the split on every
horizon of the life span (`IsAdmissibleHistory.exists_isSplit`) and `exists_finiteRank_split` and
`IsFiniteRankSplit.unique` for the global split and its uniqueness
(`IsAdmissibleHistory.exists_globalSplit`). `FiniteRank/Representation.lean`
proves the first hypothesis from a separated representation of the vorticity of the modes
(`FiniteRankData.SeparatedVorticity.hasVolterraKernel`) and reduces the second one to the
continuity of the functionals of `W` and the integrability of the integrand of `c_ω`
(`FiniteRankData.SeparatedVorticity.admitsSplitOn`). `FiniteRank/NearField.lean` proves
`FiniteRankData.AdmitsSplitOn` for the perturbation of a solution
(`admitsSplitOn_perturbation_of_jets`). The lemmas on the components of a state
(`PerturbationState.add_component`, `PerturbationState.sum_component` and the others),
`duhamel_component` and `FiniteRankData.intervalIntegrable_mul_kernel` are used in many modules
of `FiniteRank/` and `Stability/` and of `EulerBlowup/Boundary/Stability/`.
`EulerBlowup/Boundary/Stability/SplitConstruction.lean` builds the split of the Euler
perturbation from its own Volterra equation and uses `duhamel_congr` and
`FiniteRankData.continuousOn_integral_mul_kernel`.

## What stays open

The two hypotheses are not proved in this module. `FiniteRankData.HasVolterraKernel` follows
from the separated representation of the modes, which is the field
`FiniteRankData.Spec.separated` of the bundle; `FiniteRankData.AdmitsSplitOn` is proved for the
perturbation of a solution in `FiniteRank/NearField.lean`. The split gives no bound of `W₁` or
of `Ŵ₂`: the bounds are proved in `FiniteRank/Bounds.lean` and in the bootstrap. Uniqueness is
proved for all times only; on a finite horizon the bootstrap uses the split that the construction
gives.

## References

Chen and Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with
smooth data I: Analysis*, arXiv:2210.07191, (4.14)-(4.21), Remark 4.3 and Lemma 4.7.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter PDE.Analysis.Evolution
open scoped Interval Topology

set_option linter.missingDocs true

namespace PerturbationState

/-- The components of a sum of two states are the sums of the components. -/
theorem add_component (W V : PerturbationState) (j : Fin 3) :
    (W + V).component j = W.component j + V.component j := by
  fin_cases j <;> rfl

/-- The components of a difference of two states are the differences of the components. -/
theorem sub_component (W V : PerturbationState) (j : Fin 3) :
    (W - V).component j = W.component j - V.component j := by
  fin_cases j <;> rfl

/-- The components of the multiple `c W` are `c` times the components of `W`. -/
theorem smul_component (c : ℝ) (W : PerturbationState) (j : Fin 3) :
    (c • W).component j = c • W.component j := by
  fin_cases j <;> rfl

/-- The components of the zero state are zero. -/
theorem zero_component (j : Fin 3) : (0 : PerturbationState).component j = 0 := by
  fin_cases j <;> rfl

/-- The component `j` of a state as an additive map. -/
def componentHom (j : Fin 3) : PerturbationState →+ (ℝ^2 → ℝ) where
  toFun W := W.component j
  map_zero' := zero_component j
  map_add' W V := add_component W V j

/-- The components of a finite sum of states are the sums of the components. -/
theorem sum_component {ι : Type*} (s : Finset ι) (W : ι → PerturbationState) (j : Fin 3) :
    (∑ i ∈ s, W i).component j = ∑ i ∈ s, (W i).component j :=
  map_sum (componentHom j) W s

/-- The vorticity component of a finite sum of states is the sum of the vorticity components. -/
theorem sum_omega {ι : Type*} (s : Finset ι) (W : ι → PerturbationState) :
    (∑ i ∈ s, W i).omega = ∑ i ∈ s, (W i).omega :=
  sum_component s W 0

end PerturbationState

/-- A component of a Duhamel term is the scalar Duhamel integral of that component. -/
theorem duhamel_component (a : ℝ → ℝ) (F : ℝ → PerturbationState) (t : ℝ) (j : Fin 3)
    (x : ℝ^2) :
    (duhamel a F t).component j x = ∫ s in 0..t, a s * (F (t - s)).component j x := by
  fin_cases j <;> rfl

/-- Only the coefficients on `[0, t]` enter the Duhamel term at time `t`. -/
theorem duhamel_congr {a b : ℝ → ℝ} (F : ℝ → PerturbationState) {t : ℝ} (ht : 0 ≤ t)
    (h : EqOn a b (Icc 0 t)) : duhamel a F t = duhamel b F t := by
  have key : ∀ g : ℝ → ℝ, (∫ s in 0..t, a s * g s) = ∫ s in 0..t, b s * g s := fun g ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs
      simp only [h hs]
  ext x
  · exact key _
  · exact key _
  · exact key _

namespace FiniteRankData

variable (D : FiniteRankData)

/-- The scalar kernel `K_{l m}(τ) = ℓ_l(ω̂_m(τ))` of the linear functional `ℓ_l` of a linear mode
`l` on the vorticity component of the approximate solution of the mode `m`. -/
def kernel (l : Option (Fin D.approx.rank)) (m : D.Mode) (τ : ℝ) : ℝ :=
  D.linearFunctional l (D.solution m τ).omega

/-- The kernels of the Volterra system (4.19): they are a.e. strongly measurable and bounded on
every `[0, T]`, and every linear functional commutes with the Duhamel integral of every mode. -/
structure HasVolterraKernel : Prop where
  /-- The kernels are a.e. strongly measurable on every `[0, T]`. -/
  aestronglyMeasurable_kernel : ∀ l m T,
    AEStronglyMeasurable (D.kernel l m) (volume.restrict (Icc 0 T))
  /-- The kernels are bounded on every `[0, T]`. -/
  bounded_kernel : ∀ l m T, ∃ M, ∀ s ∈ Icc 0 T, |D.kernel l m s| ≤ M
  /-- The functionals commute with the Duhamel integrals of the modes. -/
  linearFunctional_duhamel : ∀ l m (a : ℝ → ℝ) (t : ℝ), 0 ≤ t → ContinuousOn a (Icc 0 t) →
    D.linearFunctional l (duhamel a (D.solution m) t).omega =
      ∫ s in 0..t, a s * D.kernel l m (t - s)

/-- The conditions on the perturbation `W` on a time set `S` under which the split exists: the
linear functionals and the nonlinear functionals of `W` are continuous on `S`, and the linear
functionals are additive on `W(t)` minus Duhamel integrals of the modes. -/
structure AdmitsSplitOn (P : FrozenProfile) (W : ℝ → PerturbationState) (S : Set ℝ) : Prop where
  /-- The linear functionals of `W` are continuous on `S`. -/
  continuousOn_linearFunctional : ∀ l,
    ContinuousOn (fun t ↦ D.linearFunctional l (W t).omega) S
  /-- The nonlinear functionals `a_nl,k(W)` of the two nonlinear modes are continuous on `S`. -/
  continuousOn_nonlinearFunctional : ∀ k : Fin 2,
    ContinuousOn (fun t ↦ P.nonlinearFunctional (W t) k.castSucc) S
  /-- The linear functionals are additive on `W(t)` minus Duhamel integrals of the modes. -/
  linearFunctional_sub_sum : ∀ l, ∀ t ∈ S, ∀ a : D.Mode → ℝ → ℝ,
    (∀ m, ContinuousOn (a m) (Icc 0 t)) →
    D.linearFunctional l ((W t).omega - ∑ m, (duhamel (a m) (D.solution m) t).omega) =
      D.linearFunctional l (W t).omega -
        ∑ m, D.linearFunctional l (duhamel (a m) (D.solution m) t).omega

variable {D}

variable (D)

/-- The operator kernel of the Volterra system for the coefficients of the linear modes:
`(K(τ) c)_l = -∑_{l'} K_{l l'}(τ) c_{l'}`. -/
def coefficientKernel (τ : ℝ) :
    (Option (Fin D.approx.rank) → ℝ) →L[ℝ] (Option (Fin D.approx.rank) → ℝ) :=
  ∑ l, ∑ l', (-D.kernel l (.inl l') τ) •
    (ContinuousLinearMap.single ℝ (fun _ : Option (Fin D.approx.rank) ↦ ℝ) l).comp
      (ContinuousLinearMap.proj l')

/-- The operator kernel in coordinates: `(K(τ) c)_l = -∑_{l'} K_{l l'}(τ) c_{l'}`. -/
theorem coefficientKernel_apply (τ : ℝ) (c : Option (Fin D.approx.rank) → ℝ)
    (l : Option (Fin D.approx.rank)) :
    D.coefficientKernel τ c l = -∑ l', D.kernel l (.inl l') τ * c l' := by
  simp only [coefficientKernel, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The forcing of the Volterra system:
`f_l(t) = ℓ_l(ω(t)) - ∑_k ∫₀ᵗ a_{nl,k}(W(s)) K_{l k}(t - s) ds`. -/
def coefficientForcing (P : FrozenProfile) (W : ℝ → PerturbationState) (t : ℝ)
    (l : Option (Fin D.approx.rank)) : ℝ :=
  D.linearFunctional l (W t).omega -
    ∑ k : Fin 2, ∫ s in 0..t,
      P.nonlinearFunctional (W s) k.castSucc * D.kernel l (.inr k) (t - s)

variable {D}

/-- The operator kernel of the Volterra system is a.e. strongly measurable on every `[0, T]`,
because the scalar kernels are. -/
theorem HasVolterraKernel.aestronglyMeasurable_coefficientKernel (hD : D.HasVolterraKernel)
    (T : ℝ) : AEStronglyMeasurable D.coefficientKernel (volume.restrict (Icc 0 T)) := by
  unfold coefficientKernel
  refine Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦
    Finset.aestronglyMeasurable_fun_sum _ fun l' _ ↦ ?_
  exact (hD.aestronglyMeasurable_kernel l (.inl l') T).neg.smul_const _

/-- The operator kernel of the Volterra system is bounded in norm on every `[0, T]`, because the
scalar kernels are bounded there. -/
theorem HasVolterraKernel.bounded_coefficientKernel (hD : D.HasVolterraKernel) (T : ℝ) :
    ∃ M, ∀ s ∈ Icc 0 T, ‖D.coefficientKernel s‖ ≤ M := by
  choose M hM using fun l l' ↦ hD.bounded_kernel l (.inl l') T
  refine ⟨∑ l, ∑ l', M l l' *
    ‖(ContinuousLinearMap.single ℝ (fun _ : Option (Fin D.approx.rank) ↦ ℝ) l).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Fin D.approx.rank) ↦ ℝ) l')‖,
    fun s hs ↦ ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun l' _ ↦ ?_))
  rw [norm_smul, norm_neg, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM l l' s hs) (norm_nonneg _)

/-- The scalar Duhamel integral of a bounded measurable kernel against a continuous coefficient
is integrable. -/
theorem intervalIntegrable_mul_kernel {κ : ℝ → ℝ} {a : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hκ : AEStronglyMeasurable κ (volume.restrict (Icc 0 t)))
    (hκb : ∃ M, ∀ s ∈ Icc 0 t, |κ s| ≤ M)
    (ha : ContinuousOn a (Icc 0 t)) :
    IntervalIntegrable (fun s ↦ a s * κ (t - s)) volume 0 t := by
  obtain ⟨M, hM⟩ := hκb
  have := intervalIntegrable_response ht (aestronglyMeasurable_toSpanSingleton hκ)
    (M := M) (fun s hs ↦ by simpa using hM s hs) ha
  simpa using this

/-- The scalar Duhamel integral of a bounded measurable kernel against a continuous coefficient
is continuous. -/
theorem continuousOn_integral_mul_kernel {κ : ℝ → ℝ} {a : ℝ → ℝ} {T : ℝ}
    (hκ : AEStronglyMeasurable κ (volume.restrict (Icc 0 T)))
    (hκb : ∃ M, ∀ s ∈ Icc 0 T, |κ s| ≤ M)
    (ha : ContinuousOn a (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in 0..t, a s * κ (t - s)) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := hκb
  have hi : IntegrableOn (fun τ ↦ ContinuousLinearMap.toSpanSingleton ℝ (κ τ)) (Icc 0 T) :=
    Integrable.of_bound (aestronglyMeasurable_toSpanSingleton hκ) M
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by simpa using hM s hs)
  have hfun : (fun t ↦ ∫ s in 0..t, a s * κ (t - s)) =
      responseIntegral (fun τ ↦ ContinuousLinearMap.toSpanSingleton ℝ (κ τ)) a :=
    funext fun t ↦ by simp [responseIntegral_toSpanSingleton]
  rw [hfun]
  exact continuousOn_responseIntegral_Icc hi ha

variable (D) in
/-- The coefficients of all modes built from coefficients `c` of the linear modes and the
nonlinear functionals of `W`. -/
def modeCoefficient (P : FrozenProfile) (W : ℝ → PerturbationState)
    (c : ℝ → Option (Fin D.approx.rank) → ℝ) : D.Mode → ℝ → ℝ :=
  Sum.elim (fun l s ↦ c s l) (fun k s ↦ P.nonlinearFunctional (W s) k.castSucc)

/-- The Volterra system in components: `f_l(t) + (∫₀ᵗ K(t - s) c(s) ds)_l` is
`ℓ_l(ω(t)) - ∑_m ∫₀ᵗ a_m(s) K_{l m}(t - s) ds` with the coefficients `a_m` of `modeCoefficient`. -/
theorem coefficientForcing_add_responseIntegral {P : FrozenProfile} {W : ℝ → PerturbationState}
    (hD : D.HasVolterraKernel) {c : ℝ → Option (Fin D.approx.rank) → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn c (Icc 0 t)) (l : Option (Fin D.approx.rank)) :
    (D.coefficientForcing P W t + responseIntegral D.coefficientKernel c t) l =
      D.linearFunctional l (W t).omega -
        ∑ m, ∫ s in 0..t, D.modeCoefficient P W c m s * D.kernel l m (t - s) := by
  obtain ⟨M, hM⟩ := hD.bounded_coefficientKernel t
  have hint := intervalIntegrable_response ht (hD.aestronglyMeasurable_coefficientKernel t) hM hc
  have hproj : (responseIntegral D.coefficientKernel c t) l =
      ∫ s in 0..t, D.coefficientKernel (t - s) (c s) l :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Fin D.approx.rank) ↦ ℝ) l)
      |>.intervalIntegral_comp_comm hint).symm
  have hterm : ∀ l', IntervalIntegrable (fun s ↦ c s l' * D.kernel l (.inl l') (t - s))
      volume 0 t := fun l' ↦
    intervalIntegrable_mul_kernel ht (hD.aestronglyMeasurable_kernel l _ t)
      (hD.bounded_kernel l _ t) ((continuous_apply l').comp_continuousOn hc)
  have hsum : (∫ s in 0..t, ∑ l', D.kernel l (.inl l') (t - s) * c s l') =
      ∑ l', ∫ s in 0..t, c s l' * D.kernel l (.inl l') (t - s) := by
    simp_rw [mul_comm (D.kernel _ _ _)]
    exact intervalIntegral.integral_finsetSum fun l' _ ↦ hterm l'
  rw [Pi.add_apply, hproj, Fintype.sum_sum_type]
  simp only [coefficientKernel_apply]
  rw [intervalIntegral.integral_neg, hsum]
  simp only [coefficientForcing, modeCoefficient, Sum.elim_inl, Sum.elim_inr]
  ring

/-- A continuous solution `c` of the Volterra system on a time set `S` gives the split on `S`:
`W₁ = W - ∑_m ∫ a_m F̂_m` with the coefficients `modeCoefficient P W c`, whose linear
coefficients are `c`. The set `S` consists of nonnegative times and contains `[0, t]` with each
of its points `t`, so the statement covers `[0, ∞)` and `[0, T₀]`: the two existence theorems are
its corollaries. Proof: by the Volterra system the linear functionals of this `W₁` are `c`, so
the coefficients of `W₁` are the `a_m`, and the Duhamel sum with the `a_m` is the finite-rank
part of `W₁`. -/
theorem exists_split_of_volterra {P : FrozenProfile} {W : ℝ → PerturbationState} {S : Set ℝ}
    (hD : D.HasVolterraKernel) (hW : D.AdmitsSplitOn P W S)
    (hS : ∀ t ∈ S, 0 ≤ t ∧ Icc 0 t ⊆ S) {c : ℝ → Option (Fin D.approx.rank) → ℝ}
    (hc : ContinuousOn c S)
    (hceq : ∀ t ∈ S, c t = D.coefficientForcing P W t + responseIntegral D.coefficientKernel c t) :
    ∃ W₁ : ℝ → PerturbationState,
      (∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (W s) m) S) ∧
      (∀ t ∈ S, ∀ l, D.linearFunctional l (W₁ t).omega = c t l) ∧
      ∀ t ∈ S, W₁ t = W t - finiteRankPart P D W₁ W t := by
  set a := D.modeCoefficient P W c with ha_def
  have ha : ∀ m, ContinuousOn (a m) S := by
    rintro (l | k)
    · exact (continuous_apply l).comp_continuousOn hc
    · exact hW.continuousOn_nonlinearFunctional k
  set W₁ : ℝ → PerturbationState := fun t ↦ W t - ∑ m, duhamel (a m) (D.solution m) t
  have hlin : ∀ t ∈ S, ∀ l, D.linearFunctional l (W₁ t).omega = c t l := by
    intro t ht l
    have haI : ∀ m, ContinuousOn (a m) (Icc 0 t) := fun m ↦ (ha m).mono (hS t ht).2
    simp only [W₁, PerturbationState.sub_omega, PerturbationState.sum_omega]
    rw [hW.linearFunctional_sub_sum l t ht a haI, hceq t ht,
      coefficientForcing_add_responseIntegral hD (hS t ht).1 (hc.mono (hS t ht).2) l]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ hD.linearFunctional_duhamel l m _ t (hS t ht).1 (haI m)
  have hcoef : ∀ t ∈ S, ∀ m, D.coefficient P (W₁ t) (W t) m = a m t := by
    rintro t ht (l | k)
    · exact hlin t ht l
    · rfl
  have hpart : ∀ t ∈ S, finiteRankPart P D W₁ W t = ∑ m, duhamel (a m) (D.solution m) t := by
    intro t ht
    rw [finiteRankPart, FiniteRankData.duhamelSum]
    refine Finset.sum_congr rfl fun m _ ↦ duhamel_congr _ (hS t ht).1 fun s hs ↦ ?_
    exact hcoef s ((hS t ht).2 hs) m
  refine ⟨W₁, fun m ↦ (ha m).congr fun s hs ↦ hcoef s hs m, hlin, fun t ht ↦ ?_⟩
  rw [hpart t ht]

/-- Conversely, the linear coefficients `c_l(s) = ℓ_l(ω₁(s))` of a split solve the Volterra
system: if `W(t) = W₁(t) + Ŵ₂(t)` as states at a time `t ≥ 0` of `S` and the coefficients of the
modes are continuous on `[0, t]`, then `c(t) = f(t) + ∫₀ᵗ K(t - s) c(s) ds`. Proof: apply `ℓ_l` to
the vorticity of `W₁(t) = W(t) - Ŵ₂(t)`; `ℓ_l` is additive there (`AdmitsSplitOn`) and commutes
with the Duhamel integrals of the modes, and `coefficientForcing_add_responseIntegral` is the
result. -/
theorem linearCoefficients_eq_add_responseIntegral {P : FrozenProfile}
    {W W₁ : ℝ → PerturbationState} {S : Set ℝ} (hD : D.HasVolterraKernel)
    (hW : D.AdmitsSplitOn P W S) {t : ℝ} (htS : t ∈ S) (ht : 0 ≤ t)
    (hcont : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (W s) m) (Icc 0 t))
    (heq : W t = W₁ t + finiteRankPart P D W₁ W t) :
    (fun l ↦ D.linearFunctional l (W₁ t).omega) = D.coefficientForcing P W t +
      responseIntegral D.coefficientKernel (fun s l ↦ D.linearFunctional l (W₁ s).omega) t := by
  funext l
  have hc : ContinuousOn (fun s l ↦ D.linearFunctional l (W₁ s).omega) (Icc 0 t) :=
    continuousOn_pi.2 fun l ↦ hcont (.inl l)
  rw [coefficientForcing_add_responseIntegral hD ht hc l]
  conv_lhs => rw [eq_sub_of_add_eq heq.symm]
  simp only [finiteRankPart, FiniteRankData.duhamelSum, PerturbationState.sub_omega,
    PerturbationState.sum_omega]
  rw [hW.linearFunctional_sub_sum l t htS _ hcont]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hD.linearFunctional_duhamel l m _ t ht (hcont m)]
  rcases m with l' | k <;> rfl

end FiniteRankData

open FiniteRankData in
/-- **The finite-rank split, Part I (4.19)-(4.21).** For the perturbation `W` and the finite-rank
data `D`, under the kernel and admissibility hypotheses, there is `W₁` with
`IsFiniteRankSplit P D W W₁`, and `W₁(t) = W(t) - Ŵ₂(t)` as states for all `t ≥ 0`, where
`Ŵ₂ = finiteRankPart P D W₁ W` is (4.19). The coefficients of the linear modes solve the linear
Volterra system with the kernel `FiniteRankData.coefficientKernel` and the forcing
`FiniteRankData.coefficientForcing`; no well-posedness of the `W₁` equation is used. The global
split of a global solution (`IsAdmissibleHistory.exists_globalSplit`) is this theorem for the
perturbation of that solution. Proof: the forcing of the Volterra system is continuous on `[0, ∞)`,
so the system has a continuous solution (`exists_eq_add_responseIntegral` of PDEAtlas, by Picard
iteration), and `FiniteRankData.exists_split_of_volterra` turns the solution into `W₁`. -/
theorem exists_finiteRank_split {P : FrozenProfile} {D : FiniteRankData}
    {W : ℝ → PerturbationState} (hD : D.HasVolterraKernel) (hW : D.AdmitsSplitOn P W (Ici 0)) :
    ∃ W₁ : ℝ → PerturbationState, IsFiniteRankSplit P D W W₁ ∧
      ∀ t, 0 ≤ t → W₁ t = W t - finiteRankPart P D W₁ W t := by
  have hf : ContinuousOn (D.coefficientForcing P W) (Ici 0) := by
    refine continuousOn_pi.2 fun l ↦ (hW.continuousOn_linearFunctional l).sub ?_
    refine continuousOn_finsetSum _ fun k _ ↦ continuousOn_Ici_of_forall_Icc fun T ↦ ?_
    exact continuousOn_integral_mul_kernel (hD.aestronglyMeasurable_kernel l _ T)
      (hD.bounded_kernel l _ T) ((hW.continuousOn_nonlinearFunctional k).mono Icc_subset_Ici_self)
  obtain ⟨c, hc, hceq⟩ := exists_eq_add_responseIntegral
    hD.aestronglyMeasurable_coefficientKernel hD.bounded_coefficientKernel hf
  obtain ⟨W₁, hcont, -, heq⟩ := exists_split_of_volterra hD hW
    (fun t ht ↦ ⟨ht, Icc_subset_Ici_self⟩) hc hceq
  exact ⟨W₁, ⟨hcont, fun t ht ↦ by rw [heq t ht, sub_add_cancel]⟩, heq⟩

open FiniteRankData in
/-- **Uniqueness of the finite-rank split.** Under the hypotheses of `exists_finiteRank_split`,
two splits `W₁` and `W₁'` of the same perturbation `W` agree at all times `t ≥ 0`: the solution
`W₁, Ŵ₂` of (4.21) in Part I, Theorem 4 is unique. Proof: the linear coefficients of both splits
are continuous solutions of the same linear Volterra system
(`FiniteRankData.linearCoefficients_eq_add_responseIntegral`), so they agree by Gronwall's
inequality (`eqOn_of_eq_add_responseIntegral` of PDEAtlas); the coefficients of the nonlinear
modes are functionals of `W`. So the two finite-rank parts agree, and so do `W₁ = W - Ŵ₂` and
`W₁' = W - Ŵ₂'`. -/
theorem IsFiniteRankSplit.unique {P : FrozenProfile} {D : FiniteRankData}
    {W W₁ W₁' : ℝ → PerturbationState} (hD : D.HasVolterraKernel)
    (hW : D.AdmitsSplitOn P W (Ici 0)) (h : IsFiniteRankSplit P D W W₁)
    (h' : IsFiniteRankSplit P D W W₁') : EqOn W₁ W₁' (Ici 0) := by
  have hvolterra : ∀ {V : ℝ → PerturbationState}, IsFiniteRankSplit P D W V → ∀ t, 0 ≤ t →
      (fun l ↦ D.linearFunctional l (V t).omega) = D.coefficientForcing P W t +
        responseIntegral D.coefficientKernel (fun s l ↦ D.linearFunctional l (V s).omega) t :=
    fun hV t ht ↦ linearCoefficients_eq_add_responseIntegral hD hW ht ht
      (fun m ↦ (hV.continuousOn_coefficient m).mono Icc_subset_Ici_self) (hV.eq_add t ht)
  have hc := eqOn_of_eq_add_responseIntegral hD.aestronglyMeasurable_coefficientKernel
    hD.bounded_coefficientKernel
    (continuousOn_pi.2 fun l ↦ h.continuousOn_coefficient (.inl l))
    (continuousOn_pi.2 fun l ↦ h'.continuousOn_coefficient (.inl l)) (hvolterra h) (hvolterra h')
  have hcoef : ∀ s, 0 ≤ s → ∀ m,
      D.coefficient P (W₁ s) (W s) m = D.coefficient P (W₁' s) (W s) m := by
    rintro s hs (l | k)
    · exact congrFun (hc hs) l
    · rfl
  intro t ht
  have hpart : finiteRankPart P D W₁ W t = finiteRankPart P D W₁' W t := by
    rw [finiteRankPart, finiteRankPart, FiniteRankData.duhamelSum, FiniteRankData.duhamelSum]
    exact Finset.sum_congr rfl fun m _ ↦ duhamel_congr _ ht fun s hs ↦ hcoef s hs.1 m
  have e := h.eq_add t ht
  rw [hpart, h'.eq_add t ht] at e
  exact (add_right_cancel e).symm

open FiniteRankData in
/-- **The finite-rank split on a finite horizon `[0, T₀]`**, for the continuation argument: the
same construction from the data of `W` on `[0, T₀]` only. There is `W₁` with coefficients
continuous on `[0, T₀]` and `W₁(t) = W(t) - Ŵ₂(t)` as states for `t ∈ [0, T₀]`. The bootstrap
uses it on every horizon in the life span of the solution
(`IsAdmissibleHistory.exists_isSplit`), before the solution is known to be global. Proof: as for
`exists_finiteRank_split`, with `exists_eq_add_responseIntegral_Icc` of PDEAtlas. -/
theorem exists_finiteRank_split_Icc {P : FrozenProfile} {D : FiniteRankData}
    {W : ℝ → PerturbationState} {T₀ : ℝ} (hD : D.HasVolterraKernel)
    (hW : D.AdmitsSplitOn P W (Icc 0 T₀)) :
    ∃ W₁ : ℝ → PerturbationState,
      (∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (W s) m) (Icc 0 T₀)) ∧
      ∀ t ∈ Icc 0 T₀, W₁ t = W t - finiteRankPart P D W₁ W t := by
  have hf : ContinuousOn (D.coefficientForcing P W) (Icc 0 T₀) := by
    refine continuousOn_pi.2 fun l ↦ (hW.continuousOn_linearFunctional l).sub ?_
    exact continuousOn_finsetSum _ fun k _ ↦ continuousOn_integral_mul_kernel
      (hD.aestronglyMeasurable_kernel l _ T₀) (hD.bounded_kernel l _ T₀)
      (hW.continuousOn_nonlinearFunctional k)
  obtain ⟨c, hc, hceq⟩ := exists_eq_add_responseIntegral_Icc
    hD.aestronglyMeasurable_coefficientKernel hD.bounded_coefficientKernel hf
  obtain ⟨W₁, hcont, -, heq⟩ := exists_split_of_volterra hD hW
    (fun t ht ↦ ⟨ht.1, Icc_subset_Icc_right ht.2⟩) hc hceq
  exact ⟨W₁, hcont, heq⟩

end Boussinesq.BoundaryBlowup
