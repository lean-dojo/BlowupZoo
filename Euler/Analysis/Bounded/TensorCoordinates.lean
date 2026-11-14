/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Continuous.BoundedTensor
public import Euler.Analysis.Smooth.TimeField.Basic

/-!
# Coordinates of bounded tensor fields

A basis `b` of the finite-dimensional space `E` identifies a multilinear map `A : E [×n]→L[ℝ] V`
with its coordinates `A (b w₁, ..., b wₙ)` indexed by words `w : Fin n → ι`. This map is injective
with a continuous left inverse, so a family of continuous bounded coordinate fields that agrees with
the coordinates of the iterated derivatives of `f` assembles into a smooth time field. The
construction is qualitative and adds no norm constant; later estimates only use the tensor equality.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace Euler.BoundedTensorCoordinates

open Euler.ContinuousBoundedTensor (tupleBounded tupleBounded_apply)

variable {K X E V ι : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace X] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (X →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (X →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

/-- The coordinates of an `n`-linear map in the basis `b`, indexed by words of length `n`. -/
def coordinates (b : Module.Basis ι ℝ E) (n : ℕ) :
    (E [×n]→L[ℝ] V) →L[ℝ] ((Fin n → ι) → V) :=
  ContinuousLinearMap.pi (fun w ↦
    (ContinuousLinearMap.id ℝ (E [×n]→L[ℝ] V)).flipMultilinear (fun i ↦ b (w i)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Fintype ι] in
/-- A multilinear map is determined by its coordinates. -/
private theorem coordinates_injective (b : Module.Basis ι ℝ E) (n : ℕ) :
    Function.Injective (coordinates (V := V) b n) := by
  intro A B h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin n ↦ b)
  intro w
  exact congrFun h w

/-- The continuous linear left inverse of `coordinates`. -/
@[expose] def reassembly (b : Module.Basis ι ℝ E) (n : ℕ) :
    ((Fin n → ι) → V) →L[ℝ] (E [×n]→L[ℝ] V) :=
  ((coordinates (V := V) b n).toLinearMap.leftInverse).toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
/-- Reassembly inverts the coordinate map. -/
private theorem reassembly_coordinates (b : Module.Basis ι ℝ E) (n : ℕ) (A : E [×n]→L[ℝ] V) :
    reassembly b n (coordinates b n A) = A :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (coordinates_injective b n)) A

/-- Reassembles a continuous path of bounded coordinate fields into a path of bounded tensor
fields. -/
@[expose] def coordinatePath (b : Module.Basis ι ℝ E) (n : ℕ)
    (u : (Fin n → ι) → C(K, X →ᵇ V)) : C(K, X →ᵇ (E [×n]→L[ℝ] V)) where
  toFun t := (reassembly (V := V) b n).compLeftContinuousBounded X
    (tupleBounded (fun w ↦ u w t))
  continuous_toFun :=
    ((reassembly (V := V) b n).compLeftContinuousBounded X).continuous.comp
      ((tupleBounded (X := X) (V := V)).continuous.comp
        (continuous_pi (fun w ↦ (u w).continuous)))

omit [CompactSpace K] [FiniteDimensional ℝ E] in
/-- If the coordinates agree with those of `A` at `(t, x)`, the reassembled path equals `A`
there. -/
private theorem coordinatePath_eq (b : Module.Basis ι ℝ E) (n : ℕ)
    (u : (Fin n → ι) → C(K, X →ᵇ V)) (t : K) (x : X)
    (A : E [×n]→L[ℝ] V) (hu : ∀ w, u w t x = A (fun i ↦ b (w i))) :
    coordinatePath b n u t x = A := by
  change reassembly b n (tupleBounded _ x) = A
  have he : tupleBounded (fun w ↦ u w t) x = coordinates b n A := by
    funext w
    rw [tupleBounded_apply]
    exact hu w
  rw [he, reassembly_coordinates]

end Euler.BoundedTensorCoordinates

universe u

namespace SmoothTimeField

open Euler.BoundedTensorCoordinates

variable {K E V ι : Type u} [TopologicalSpace K] [CompactSpace K] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A smooth time field built from a continuous path of smooth bounded fields `f` and continuous
bounded coordinate fields `u` that agree with the coordinates of every iterated derivative
of `f`. -/
@[expose] def ofCoordinateJets (b : Module.Basis ι ℝ E) (f : C(K, E →ᵇ V))
    (hf : ∀ t, ContDiff ℝ ∞ (f t : E → V))
    (u : (n : ℕ) → (Fin n → ι) → C(K, E →ᵇ V))
    (hu : ∀ n w t x, u n w t x = iteratedFDeriv ℝ n (f t : E → V) x (fun i ↦ b (w i))) :
    SmoothTimeField K E V where
  field := f
  smooth := hf
  jet n := coordinatePath b n (u n)
  jet_eq n t x := by
    exact coordinatePath_eq b n (u n) t x _ (fun w ↦ hu n w t x)

end SmoothTimeField
