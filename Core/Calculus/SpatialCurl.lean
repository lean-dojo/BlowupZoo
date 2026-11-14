/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PDE.Analysis.Scalar.ElementaryBounds
public import Core.Calculus.Spatial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Curl on Euclidean three-space

Curl is a fixed continuous linear map applied to the Jacobian. This gives its
regularity and locality, and Schwarz's theorem gives zero divergence for `C²`
potentials. Compact support is preserved without a differentiability assumption.

## Main definitions

* `Core.SpatialCurl.curlLinear`: the antisymmetric part of a `3 × 3` Jacobian, as a vector.
* `Core.SpatialCurl.curl`: `curl A x = curlLinear (DA(x))`.

## Main results

* `Core.SpatialCurl.curl_apply`: the componentwise formula at differentiability points.
* `Core.SpatialCurl.divergence_curl`: `div (curl A) = 0` for `C²` potentials.
* `Core.SpatialCurl.contDiff_curl`: curl costs one derivative.
* `Core.SpatialCurl.tsupport_curl_subset`: curl does not enlarge the closed support.
* `Core.SpatialCurl.curl_eq_of_eventuallyEq`: locally equal potentials have the same curl.
* `Core.SpatialCurl.tsupport_curl_cutoff_subset`: the curl of a cutoff potential is supported
  in the closed support of the cutoff.
-/

public section

noncomputable section

namespace Core.SpatialCurl

open Set Filter
open scoped ContDiff Topology


/-- The `(j, i)` entry `(L eᵢ) j` of a linear map `L`; for a Jacobian this is `∂ᵢ A_j`. -/
@[expose] def derivativeEntry (i j : Fin 3) : (ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp
    (ContinuousLinearMap.apply ℝ (ℝ^3) (EuclideanSpace.single i 1))

/-- `derivativeEntry i j L` is `(L eᵢ) j`, with `eᵢ = EuclideanSpace.single i 1`. -/
@[simp] theorem derivativeEntry_apply (i j : Fin 3) (L : ℝ^3 →L[ℝ] ℝ^3) :
    derivativeEntry i j L = (L (EuclideanSpace.single i 1)) j := by rfl

/-- The antisymmetric part of a Jacobian, identified with a vector. -/
@[expose] def curlLinear : (ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] ℝ^3 :=
  (derivativeEntry 1 2 - derivativeEntry 2 1).smulRight (EuclideanSpace.single 0 1) +
  (derivativeEntry 2 0 - derivativeEntry 0 2).smulRight (EuclideanSpace.single 1 1) +
  (derivativeEntry 0 1 - derivativeEntry 1 0).smulRight (EuclideanSpace.single 2 1)

/-- Component `0` of `curlLinear L` is `(L e₁) 2 - (L e₂) 1`. -/
@[simp] theorem curlLinear_apply_zero (L : ℝ^3 →L[ℝ] ℝ^3) :
    (curlLinear L) 0 =
      (L (EuclideanSpace.single 1 1)) 2 - (L (EuclideanSpace.single 2 1)) 1 := by
  simp [curlLinear]

/-- Component `1` of `curlLinear L` is `(L e₂) 0 - (L e₀) 2`. -/
@[simp] theorem curlLinear_apply_one (L : ℝ^3 →L[ℝ] ℝ^3) :
    (curlLinear L) 1 =
      (L (EuclideanSpace.single 2 1)) 0 - (L (EuclideanSpace.single 0 1)) 2 := by
  simp [curlLinear]

/-- Component `2` of `curlLinear L` is `(L e₀) 1 - (L e₁) 0`. -/
@[simp] theorem curlLinear_apply_two (L : ℝ^3 →L[ℝ] ℝ^3) :
    (curlLinear L) 2 =
      (L (EuclideanSpace.single 0 1)) 1 - (L (EuclideanSpace.single 1 1)) 0 := by
  simp [curlLinear]

/-- The `i`-th component of `curlLinear L`, with indices taken mod `3`. -/
theorem curlLinear_apply (L : ℝ^3 →L[ℝ] ℝ^3) (i : Fin 3) :
    (curlLinear L) i =
      (L (EuclideanSpace.single (i + 1) 1)) (i + 2) -
        (L (EuclideanSpace.single (i + 2) 1)) (i + 1) := by
  fin_cases i <;> simp [curlLinear]

/-- Curl computed from the total Fréchet derivative of the potential. -/
def curl (A : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ^3 := curlLinear (fderiv ℝ A x)

/-- The componentwise formula agrees with the Jacobian curl at differentiability points. -/
theorem curl_apply {A : ℝ^3 → ℝ^3} {x : ℝ^3} (hA : DifferentiableAt ℝ A x) (i : Fin 3) :
    curl A x i = fderiv ℝ (fun y ↦ A y (i + 2)) x (EuclideanSpace.single (i + 1) 1) -
      fderiv ℝ (fun y ↦ A y (i + 1)) x (EuclideanSpace.single (i + 2) 1) := by
  simp only [PDE.Analysis.fderiv_coordinate hA]
  fin_cases i <;> simp [curl]

/-- Schwarz symmetry of the second derivative of a `C²` potential at a point. -/
theorem mixed_partial_symmetry {A : ℝ^3 → ℝ^3} {x : ℝ^3}
    (hA : ContDiffAt ℝ 2 A x) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ A) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ A) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) :=
  (hA.isSymmSndFDerivAt (by simp)).eq _ _

/-- Differentiating curl applies the same linear map to the second derivative. -/
theorem fderiv_curl {A : ℝ^3 → ℝ^3} {x : ℝ^3} (hA : ContDiffAt ℝ 2 A x) :
    fderiv ℝ (curl A) x = curlLinear.comp (fderiv ℝ (fderiv ℝ A) x) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ A) x :=
    (hA.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (curlLinear.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

/-- Divergence of curl is zero for every `C²` potential at the point in question. -/
theorem divergence_curl {A : ℝ^3 → ℝ^3} {x : ℝ^3} (hA : ContDiffAt ℝ 2 A x) :
    (∑ i : Fin 3, (fderiv ℝ (curl A) x (EuclideanSpace.single i 1)) i) = 0 := by
  rw [fderiv_curl hA, Fin.sum_univ_three]
  simp only [ContinuousLinearMap.comp_apply, curlLinear_apply_zero,
    curlLinear_apply_one, curlLinear_apply_two]
  have h01 := congrArg (fun v : ℝ^3 ↦ v 2) (mixed_partial_symmetry hA 0 1)
  have h02 := congrArg (fun v : ℝ^3 ↦ v 1) (mixed_partial_symmetry hA 0 2)
  have h12 := congrArg (fun v : ℝ^3 ↦ v 0) (mixed_partial_symmetry hA 1 2)
  dsimp at h01 h02 h12
  rw [h01, h02, h12]
  abel

/-- Curl costs one derivative: a `Cⁿ` potential has a `Cᵐ` curl when `m + 1 ≤ n`. -/
theorem contDiff_curl {A : ℝ^3 → ℝ^3} {m n : WithTop ℕ∞}
    (hA : ContDiff ℝ n A) (hmn : m + 1 ≤ n) : ContDiff ℝ m (curl A) :=
  curlLinear.contDiff.comp (hA.fderiv_right hmn)

/-- Equality of potentials on a neighborhood gives equality of their curls. -/
theorem curl_eq_of_eventuallyEq {A B : ℝ^3 → ℝ^3} {x : ℝ^3}
    (h : A =ᶠ[𝓝 x] B) : curl A x = curl B x := by
  unfold curl
  rw [h.fderiv_eq]

/-- A potential invariant under translation by `a` has a curl invariant under the same
translation. No differentiability is needed, since `fderiv` is translation invariant. -/
theorem curl_periodic {A : ℝ^3 → ℝ^3} {a : ℝ^3}
    (h : ∀ x, A (x + a) = A x) : ∀ x, curl A (x + a) = curl A x := by
  intro x
  unfold curl
  congr 1
  rw [← fderiv_comp_add_right a]
  exact congrArg (fun f : ℝ^3 → ℝ^3 ↦ fderiv ℝ f x) (funext h)

/-- The curl of the zero field is zero. -/
@[simp] theorem curl_zero (x : ℝ^3) : curl (fun _ ↦ (0 : ℝ^3)) x = 0 := by
  simp [curl]

/-- Curl cannot enlarge closed spatial support. -/
theorem tsupport_curl_subset (A : ℝ^3 → ℝ^3) : tsupport (curl A) ⊆ tsupport A :=
  (tsupport_comp_subset (map_zero curlLinear) (fderiv ℝ A)).trans
    (tsupport_fderiv_subset ℝ)

/-- The curl of `χ A` is supported inside the support of the cutoff `χ`. -/
theorem tsupport_curl_cutoff_subset (χ : ℝ^3 → ℝ) (A : ℝ^3 → ℝ^3) :
    tsupport (curl (fun y ↦ χ y • A y)) ⊆ tsupport χ :=
  (tsupport_curl_subset _).trans (tsupport_smul_subset_left χ A)

end Core.SpatialCurl
