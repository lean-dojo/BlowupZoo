/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.FiniteTensorReconstruction

/-!
# Paths of tensors from tensors of paths

On a finite-dimensional space `E`, a continuous multilinear map `A` with values in continuous paths
`C(K,V)` defines a continuous path `t ↦ (v ↦ A v t)` of multilinear maps. Continuity is proved
through the coordinates of a tensor on tuples of basis vectors, which determine it. The operator
norm of the path is at most `‖A‖`, with no dependence on the dimension, so `tensorPathMap` is a
continuous linear map of norm at most `1`. Applied to iterated derivatives, it identifies the `n`th
derivative of a path-valued map at time `t` with the `n`th derivative of its value at `t`.

## Main definitions

* `coordinates`: evaluate a tensor on tuples of the fixed finite basis
* `reassembly`: reconstruct a tensor from its finite basis coordinates
* `tensorPath`: the path `t ↦ (v ↦ A v t)` of tensors defined by a tensor of paths
* `tensorPathLinear`: the tensor path as a linear map
* `tensorPathMap`: the tensor path as a continuous linear map of norm at most `1`

## Main results

* `coordinates_injective`: a tensor is determined by its values on tuples of basis vectors
* `reassembly_coordinates`: reassembly inverts the coordinate map
* `tensorPath_eq`: at time `t`, the tensor path is `A` followed by evaluation at `t`
* `tensorPathMap_iteratedFDeriv`: for a smooth path-valued map `f`, the tensor path of `Dⁿf(x)` at
  time `t` is `Dⁿ(f(·) t)(x)`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section


open scoped ContDiff

namespace Euler.FinitePathTensor

variable {K E V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Evaluate a tensor on tuples of the fixed finite basis. -/
@[expose] def coordinates (n : ℕ) :
    (E [×n]→L[ℝ] V) →L[ℝ] ((Fin n → Fin (Module.finrank ℝ E)) → V) :=
  ContinuousLinearMap.pi (fun w ↦
    (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] V)).flipMultilinear
      (fun i ↦ Module.finBasis ℝ E (w i)))

omit [FiniteDimensional ℝ V] in
/-- A tensor is determined by its values on tuples of basis vectors. -/
theorem coordinates_injective (n : ℕ) :
    Function.Injective (coordinates (E := E) (V := V) n) := by
  intro A B h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin n ↦ Module.finBasis ℝ E)
  intro w
  exact congrFun h w

/-- Reconstruct a tensor from its finite basis coordinates. -/
@[expose] def reassembly (n : ℕ) :
    ((Fin n → Fin (Module.finrank ℝ E)) → V) →L[ℝ] (E [×n]→L[ℝ] V) :=
  ((coordinates (E := E) (V := V) n).toLinearMap.leftInverse).toContinuousLinearMap

/-- Reassembly inverts the coordinate map. -/
theorem reassembly_coordinates (n : ℕ) (A : E [×n]→L[ℝ] V) :
    reassembly n (coordinates n A) = A :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (coordinates_injective n)) A

/-- The path `t ↦ (v ↦ A v t)` of tensors defined by a tensor of paths. -/
@[expose] def tensorPath (n : ℕ) (A : E [×n]→L[ℝ] C(K, V)) : C(K, E [×n]→L[ℝ] V) where
  toFun t := reassembly n (fun w ↦ A (fun i ↦ Module.finBasis ℝ E (w i)) t)
  continuous_toFun := (reassembly (E := E) (V := V) n).continuous.comp
    (continuous_pi (fun w ↦ (A (fun i ↦ Module.finBasis ℝ E (w i))).continuous))

omit [CompactSpace K] in
/-- At time `t`, the tensor path is `A` followed by evaluation at `t`. -/
theorem tensorPath_eq (n : ℕ) (A : E [×n]→L[ℝ] C(K, V)) (t : K) :
    tensorPath n A t = (ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap A := by
  change reassembly n
    (coordinates n ((ContinuousMap.evalCLM ℝ t).compContinuousMultilinearMap A)) = _
  exact reassembly_coordinates n _

omit [CompactSpace K] in
/-- The tensor path at `t` sends `v` to `A v t`. -/
@[simp] theorem tensorPath_apply (n : ℕ) (A : E [×n]→L[ℝ] C(K, V))
    (t : K) (v : Fin n → E) : tensorPath n A t v = A v t := by
  rw [tensorPath_eq]
  rfl

/-- The tensor path has norm at most `‖A‖`. -/
theorem tensorPath_norm_le (n : ℕ) (A : E [×n]→L[ℝ] C(K, V)) :
    ‖tensorPath n A‖ ≤ ‖A‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg A)
  intro v
  rw [tensorPath_apply]
  exact ((A v).norm_coe_le_norm t).trans (A.le_opNorm v)

/-- The tensor path as a linear map. -/
@[expose] def tensorPathLinear (n : ℕ) :
    (E [×n]→L[ℝ] C(K,V)) →ₗ[ℝ] C(K, E [×n]→L[ℝ] V) where
  toFun := tensorPath n
  map_add' A B := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [tensorPath_apply, add_apply, ContinuousMap.add_apply]
  map_smul' c A := by
    apply ContinuousMap.ext
    intro t
    apply ContinuousMultilinearMap.ext
    intro v
    simp only [tensorPath_apply, smul_apply,
      ContinuousMap.smul_apply, RingHom.id_apply]

/-- The tensor path as a continuous linear map of norm at most `1`. -/
@[expose] def tensorPathMap (n : ℕ) :
    (E [×n]→L[ℝ] C(K,V)) →L[ℝ] C(K, E [×n]→L[ℝ] V) where
  toLinearMap := tensorPathLinear n
  cont := AddMonoidHomClass.continuous_of_bound (tensorPathLinear (K := K) (E := E) (V := V) n)
    1 (fun A ↦ by
      change ‖tensorPath n A‖ ≤ 1 * ‖A‖
      simpa only [one_mul] using tensorPath_norm_le n A)

/-- The tensor path map at `t` sends `v` to `A v t`. -/
@[simp] theorem tensorPathMap_apply (n : ℕ) (A : E [×n]→L[ℝ] C(K, V))
    (t : K) (v : Fin n → E) : tensorPathMap n A t v = A v t := tensorPath_apply n A t v

/-- For a smooth path-valued map `f`, the tensor path of `Dⁿf(x)` at time `t` is `Dⁿ(f(·) t)(x)`. -/
theorem tensorPathMap_iteratedFDeriv (f : E → C(K, V)) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : E) (t : K) :
    tensorPathMap n (iteratedFDeriv ℝ n f x) t =
      iteratedFDeriv ℝ n (fun y ↦ f y t) x := by
  change tensorPath n (iteratedFDeriv ℝ n f x) t = _
  rw [tensorPath_eq]
  exact ((ContinuousMap.evalCLM ℝ t).iteratedFDeriv_comp_left hf.contDiffAt
    (show (n : ℕ∞) ≤ ∞ by simp)).symm

end Euler.FinitePathTensor
