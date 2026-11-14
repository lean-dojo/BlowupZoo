/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Boundary.Operator

/-!
# Curl-free matrices

The curl of a linear map vanishes exactly when the map is symmetric. For the gradient of a velocity
this says that the vorticity vanishes when the gradient is symmetric.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section


open scoped RealInnerProductSpace

namespace EulerMeanBoundary

/-- The curl vanishes precisely when the real derivative matrix is symmetric. -/
theorem curlLinear_eq_zero_iff_isSymmetric (A : ℝ^3 →L[ℝ] ℝ^3) :
    Core.SpatialCurl.curlLinear A = 0 ↔ A.IsSymmetric := by
  constructor
  · intro h
    have hc (i : Fin 3) :
        (A (EuclideanSpace.single (i + 1) 1)) (i + 2) -
          (A (EuclideanSpace.single (i + 2) 1)) (i + 1) = 0 := by
      rw [← Core.SpatialCurl.curlLinear_apply, h, PiLp.zero_apply]
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    change (A (EuclideanSpace.single 1 1)) 2 - (A (EuclideanSpace.single 2 1)) 1 = 0 at h0
    change (A (EuclideanSpace.single 2 1)) 0 - (A (EuclideanSpace.single 0 1)) 2 = 0 at h1
    change (A (EuclideanSpace.single 0 1)) 1 - (A (EuclideanSpace.single 1 1)) 0 = 0 at h2
    have heq (i j : Fin 3) :
        (A (EuclideanSpace.single i 1)) j = (A (EuclideanSpace.single j 1)) i := by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact sub_eq_zero.mp h0 | exact sub_eq_zero.mp h1 |
          exact sub_eq_zero.mp h2 | exact (sub_eq_zero.mp h0).symm |
          exact (sub_eq_zero.mp h1).symm | exact (sub_eq_zero.mp h2).symm
    intro x y
    have hx := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
    have hy := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
    rw [← hx, ← hy]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      inner_smul_right, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, map_one, one_mul, PiLp.smul_apply, smul_eq_mul,
          starRingEnd_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact heq j i
  · intro h
    ext i
    have hi := h (EuclideanSpace.single (i + 1) 1) (EuclideanSpace.single (i + 2) 1)
    simpa [Core.SpatialCurl.curlLinear_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, sub_eq_zero] using hi

end EulerMeanBoundary
