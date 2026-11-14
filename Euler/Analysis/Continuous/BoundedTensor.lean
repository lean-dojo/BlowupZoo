/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Finite.Path.Tensor

/-!
# Continuous paths of bounded tensor fields

A multilinear map `A` whose values are continuous paths of bounded fields transposes into a
continuous path of bounded tensor fields `t ↦ (x ↦ (v ↦ A v t x))`. Continuity is proved through
finite coordinates in a basis of `E`. The norm estimate `‖tensorPath A‖ ≤ ‖A‖` uses the multilinear
map directly and has constant one. Applied to iterated derivatives, this identifies the spatial jets
of a smooth family of paths with paths of jets.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace Euler.ContinuousBoundedTensor

open Euler.FinitePathTensor (coordinates reassembly reassembly_coordinates)

variable {K X E V : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (X →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (X →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

/-- A finite tuple of bounded continuous functions viewed as one bounded continuous tuple-valued
function. -/
@[expose] def tupleBounded {ι : Type*} [Fintype ι] :
    (ι → (X →ᵇ V)) →L[ℝ] (X →ᵇ (ι → V)) := by
  classical
  exact ∑ i : ι,
    ((ContinuousLinearMap.single ℝ (fun _ : ι ↦ V) i).compLeftContinuousBounded X).comp
      (ContinuousLinearMap.proj i)

omit [FiniteDimensional ℝ V] in
/-- The `i`-th component of `tupleBounded u` at `x` is `u i x`. -/
theorem tupleBounded_apply {ι : Type*} [Fintype ι]
    (u : ι → (X →ᵇ V)) (x : X) (i : ι) :
    tupleBounded u x i = u i x := by
  classical
  simp [tupleBounded]

/-- The transposed path `t ↦ (x ↦ (v ↦ A v t x))` of bounded tensor fields. -/
@[expose] def tensorPath (n : ℕ) (A : E [×n]→L[ℝ] C(K, X →ᵇ V)) :
    C(K, X →ᵇ (E [×n]→L[ℝ] V)) where
  toFun t := (reassembly (E := E) (V := V) n).compLeftContinuousBounded X
    (tupleBounded (fun w ↦ A (fun i ↦ Module.finBasis ℝ E (w i)) t))
  continuous_toFun :=
    ((reassembly (E := E) (V := V) n).compLeftContinuousBounded X).continuous.comp
      ((tupleBounded (X := X) (V := V)).continuous.comp
        (continuous_pi (fun w ↦ (A (fun i ↦ Module.finBasis ℝ E (w i))).continuous)))

omit [CompactSpace K] in
/-- Pointwise description of the transposed path through evaluation maps. -/
private theorem tensorPath_eq (n : ℕ) (A : E [×n]→L[ℝ] C(K, X →ᵇ V)) (t : K) (x : X) :
    tensorPath n A t x = (BoundedContinuousFunction.evalCLM ℝ x).compContinuousMultilinearMap
      ((ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap A) := by
  change reassembly n (tupleBounded _ x) = _
  have he : tupleBounded (fun w ↦ A (fun i ↦ Module.finBasis ℝ E (w i)) t) x =
      coordinates n ((BoundedContinuousFunction.evalCLM ℝ x).compContinuousMultilinearMap
        ((ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap A)) := by
    funext w
    rw [tupleBounded_apply]
    rfl
  rw [he, reassembly_coordinates]

omit [CompactSpace K] in
@[simp] private theorem tensorPath_apply (n : ℕ) (A : E [×n]→L[ℝ] C(K, X →ᵇ V))
    (t : K) (x : X) (v : Fin n → E) : tensorPath n A t x v = A v t x := by
  rw [tensorPath_eq]
  rfl

private local instance (n : ℕ) : NormedAddCommGroup (C(K, X →ᵇ (E [×n]→L[ℝ] V))) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (C(K, X →ᵇ (E [×n]→L[ℝ] V))) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] C(K, X →ᵇ V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] C(K, X →ᵇ V)) := inferInstance

/-- Transposition does not increase norms. -/
private theorem tensorPath_norm_le (n : ℕ) (A : E [×n]→L[ℝ] C(K, X →ᵇ V)) :
    ‖tensorPath n A‖ ≤ ‖A‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg A)).2
  intro x
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg A)
  intro v
  rw [tensorPath_apply]
  exact (((A v t).norm_coe_le_norm x).trans ((A v).norm_coe_le_norm t)).trans (A.le_opNorm v)

/-- Transposition as a linear map. -/
@[expose] def tensorPathLinear (n : ℕ) :
    (E [×n]→L[ℝ] C(K, X →ᵇ V)) →ₗ[ℝ] C(K, X →ᵇ (E [×n]→L[ℝ] V)) where
  toFun := tensorPath n
  map_add' A B := by
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [tensorPath_apply, add_apply, ContinuousMap.add_apply,
      BoundedContinuousFunction.add_apply]
  map_smul' c A := by
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [tensorPath_apply, smul_apply, ContinuousMap.smul_apply,
      BoundedContinuousFunction.smul_apply, RingHom.id_apply]

/-- Transposition as a continuous linear map of norm at most one. -/
@[expose] def tensorPathMap (n : ℕ) :
    (E [×n]→L[ℝ] C(K, X →ᵇ V)) →L[ℝ] C(K, X →ᵇ (E [×n]→L[ℝ] V)) where
  toLinearMap := tensorPathLinear n
  cont := by
    exact AddMonoidHomClass.continuous_of_bound
      (tensorPathLinear (K := K) (X := X) (E := E) (V := V) n) 1
      (fun A ↦ by
        change ‖tensorPath n A‖ ≤ 1 * ‖A‖
        simpa only [one_mul] using tensorPath_norm_le n A)

/-- The transposed `n`-th derivative of a smooth family of paths is the pointwise `n`-th
derivative. -/
theorem tensorPath_iteratedFDeriv (f : E → C(K, X →ᵇ V)) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (a : E) (t : K) (x : X) :
    tensorPathMap n (iteratedFDeriv ℝ n f a) t x =
      iteratedFDeriv ℝ n (fun b ↦ f b t x) a := by
  change tensorPath n (iteratedFDeriv ℝ n f a) t x = _
  rw [tensorPath_eq]
  have ht := (ContinuousMap.evalCLM ℝ t).iteratedFDeriv_comp_left (x := a) hf.contDiffAt
    (show (n : ℕ∞) ≤ ∞ by simp)
  rw [← ht]
  exact ((BoundedContinuousFunction.evalCLM ℝ x).iteratedFDeriv_comp_left
    ((ContinuousMap.evalCLM ℝ t).contDiff.comp hf).contDiffAt
    (show (n : ℕ∞) ≤ ∞ by simp)).symm

end Euler.ContinuousBoundedTensor
