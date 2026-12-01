/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Coefficients.PathJets

/-!
# The translation orbit of a coefficient path

A coefficient path is a continuous map `A : K → (ℝ^3 →ᵇ V)` from a compact time set. Its
translation orbit `translateCoefficientPath A` sends a shift `a` to the path `t ↦ A t (· + a)`, and
smoothness of the orbit as a map into the Banach space `C(K, ℝ^3 →ᵇ V)` is the standing
hypothesis. From it each `A t` is smooth, its spatial derivatives are the orbit derivatives
evaluated at `(t, x)`, and a single operator norm at `a = 0` bounds them uniformly in `t` and `x`.
The directional derivative `orbitDerivativePath A v` is again a coefficient path with smooth orbit,
so the construction iterates to all orders.

## Implementation notes

The `private local instance` declarations speed up instance search for the bounded-function
spaces.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.MeanCoefficients

open ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : NormedAddCommGroup (ℝ^3 →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ (ℝ^3 →ᵇ V) := inferInstance
private local instance : NormedAddCommGroup C(K, ℝ^3 →ᵇ V) := inferInstance
private local instance : NormedSpace ℝ C(K, ℝ^3 →ᵇ V) := inferInstance

/-- If the translation orbit is smooth, each coefficient `A t` is a smooth function on `ℝ^3`. -/
theorem coefficientOrbit_smooth (A : C(K, ℝ^3 →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (t : K) :
    ContDiff ℝ ∞ (A t : ℝ^3 → V) := by
  let ev : C(K, ℝ^3 →ᵇ V) →L[ℝ] V :=
    (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ^3)).comp (ContinuousMap.evalCLM ℝ t)
  have h := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K, ℝ^3 →ᵇ V)) (F := V) ev).comp hA
  change ContDiff ℝ ∞ (fun a : ℝ^3 ↦ A t (0+a)) at h
  simpa only [zero_add] using h

/-- The `n`-th orbit derivative at the shift `a`, evaluated at `(t, x)`, is the `n`-th spatial
derivative of `A t` at `x + a`. -/
private theorem coefficientOrbit_iteratedFDeriv_apply (A : C(K, ℝ^3 →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A))
    (n : ℕ) (a : ℝ^3) (t : K) (x : ℝ^3) (v : Fin n → ℝ^3) :
    (iteratedFDeriv ℝ n (translateCoefficientPath A) a v) t x =
      iteratedFDeriv ℝ n (A t : ℝ^3 → V) (x+a) v := by
  let ev : C(K, ℝ^3 →ᵇ V) →L[ℝ] V :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp (ContinuousMap.evalCLM ℝ t)
  have he := ContinuousLinearMap.iteratedFDeriv_comp_left (𝕜 := ℝ)
    (E := ℝ^3) (F := C(K, ℝ^3 →ᵇ V)) (G := V) ev
    (hA.contDiffAt (x := a)) (i := n) (by simp)
  have hv := congrArg (fun L : ℝ^3 [×n]→L[ℝ] V ↦ L v) he
  change iteratedFDeriv ℝ n (fun b ↦ A t (x+b)) a v =
    (iteratedFDeriv ℝ n (translateCoefficientPath A) a v) t x at hv
  rw [iteratedFDeriv_comp_add_left] at hv
  exact hv.symm

/-- First-order case of `coefficientOrbit_iteratedFDeriv_apply`. -/
private theorem coefficientOrbit_fderiv_apply (A : C(K, ℝ^3 →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A))
    (a v : ℝ^3) (t : K) (x : ℝ^3) :
    (fderiv ℝ (translateCoefficientPath A) a v) t x =
      fderiv ℝ (A t : ℝ^3 → V) (x+a) v := by
  simpa only [iteratedFDeriv_one_apply] using
    coefficientOrbit_iteratedFDeriv_apply A hA 1 a t x (fun _ ↦ v)

/-- The directional derivative of the orbit at zero in direction `v`: a coefficient path whose
value at `t` is the bounded field `x ↦ D(A t)(x) v`. -/
@[expose] def orbitDerivativePath (A : C(K, ℝ^3 →ᵇ V)) (v : ℝ^3) : C(K, ℝ^3 →ᵇ V) :=
  fderiv ℝ (translateCoefficientPath A) 0 v

/-- Pointwise, `orbitDerivativePath A v t x = D(A t)(x) v`. -/
theorem orbitDerivativePath_apply (A : C(K, ℝ^3 →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (v : ℝ^3) (t : K) (x : ℝ^3) :
    orbitDerivativePath A v t x = fderiv ℝ (A t : ℝ^3 → V) x v := by
  unfold orbitDerivativePath
  simpa only [add_zero] using coefficientOrbit_fderiv_apply A hA 0 v t x

/-- The orbit of the derivative path is the directional derivative of the orbit. -/
theorem orbitDerivativePath_translation (A : C(K, ℝ^3 →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (v a : ℝ^3) :
    translateCoefficientPath (orbitDerivativePath A v) a =
      fderiv ℝ (translateCoefficientPath A) a v := by
  apply ContinuousMap.ext
  intro t
  apply BoundedContinuousFunction.ext
  intro x
  change orbitDerivativePath A v t (x+a) = _
  rw [orbitDerivativePath_apply A hA,coefficientOrbit_fderiv_apply A hA]

/-- The derivative path again has a smooth translation orbit. -/
theorem orbitDerivativePath_orbit (A : C(K, ℝ^3 →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (v : ℝ^3) :
    ContDiff ℝ ∞ (translateCoefficientPath (orbitDerivativePath A v)) := by
  have he : translateCoefficientPath (orbitDerivativePath A v) =
      fun a ↦ fderiv ℝ (translateCoefficientPath A) a v :=
    funext (orbitDerivativePath_translation A hA v)
  rw [he]
  exact (hA.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The `n`-th orbit derivative at zero bounds the `n`-th spatial derivative of every `A t` at
every point. -/
theorem coefficientOrbit_norm_iteratedFDeriv_le (A : C(K, ℝ^3 →ᵇ V))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A)) (n : ℕ) (t : K) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (A t : ℝ^3 → V) x‖ ≤
      ‖iteratedFDeriv ℝ n (translateCoefficientPath A) 0‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  have he := coefficientOrbit_iteratedFDeriv_apply A hA n 0 t x v
  simp only [add_zero] at he
  rw [← he]
  exact (((iteratedFDeriv ℝ n (translateCoefficientPath A) 0 v t).norm_coe_le_norm x).trans
    ((iteratedFDeriv ℝ n (translateCoefficientPath A) 0 v).norm_coe_le_norm t)).trans
      ((iteratedFDeriv ℝ n (translateCoefficientPath A) 0).le_opNorm v)

end Euler.MeanCoefficients
