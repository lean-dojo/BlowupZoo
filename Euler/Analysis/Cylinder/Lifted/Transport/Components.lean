/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Algebra.Vector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Coefficient functionals of the lifted transport vector

The lifted Euler transport vector is `(m · z, κ z)` in the coordinate order of the cylinder, with
the angle first. Its four coordinate functionals are bounded for `|κ| ≤ 1` and `‖m‖ ≤ 1`.

## Main definitions

* `velocityComponents`: coordinate functionals of the lifted transport vector, with the angle
  coordinate first

## Main results

* `velocityComponents_norm`: the scale-normalized lifted velocity coefficients have norm at most one
* `velocityComponents_direction`: these functionals recover exactly the four-dimensional transport
  direction

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.SobolevTransport

open InnerProductSpace Euler.MetricTransport Euler.VectorCylinder Euler.CylinderSobolev

/-- Coordinate functionals of the lifted transport vector, with the angle coordinate first. -/
@[expose] def velocityComponents (κ : ℝ) (m : ℝ^3) : Fin 4 → ℝ^3 →L[ℝ] ℝ :=
  Fin.cons (innerSL ℝ m) (fun i : Fin 3 ↦ κ • coordinate 3 i)

/-- The scale-normalized lifted velocity coefficients have norm at most one. -/
theorem velocityComponents_norm (κ : ℝ) (m : ℝ^3) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1) :
    ∀ i, ‖velocityComponents κ m i‖ ≤ 1 := by
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [velocityComponents, Fin.cons_zero, innerSL_apply_norm] using hm
  · simp only [velocityComponents, Fin.cons_succ, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hκ (coordinate_norm_le 3 j) (norm_nonneg _) (by norm_num)).trans_eq
        (one_mul 1)

/-- These functionals recover exactly the four-dimensional transport direction. -/
theorem velocityComponents_direction (κ : ℝ) (m z : ℝ^3) :
    ∑ i : Fin 4, velocityComponents κ m i z • standardDirection i = transportDirection κ m z := by
  rw [Fin.sum_univ_succ]
  simp only [velocityComponents, Fin.cons_zero, Fin.cons_succ, innerSL_apply_apply,
    smul_apply, smul_eq_mul]
  have hz : ∑ i : Fin 3, z i • EuclideanSpace.single i 1 = z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z
  apply Prod.ext
  · change (⟪m,z⟫_ℝ • standardDirection 0 + ∑ i : Fin 3, (κ * z i) • standardDirection i.succ).1 =
        κ • z
    simp only [standardDirection_zero, standardDirection_succ, Prod.fst_add, Prod.fst_sum]
    change ⟪m,z⟫_ℝ • (0 : ℝ^3) + (∑ i : Fin 3, (κ*z i) • EuclideanSpace.single i 1) = κ • z
    rw [smul_zero, zero_add]
    calc
      (∑ i : Fin 3, (κ*z i) • EuclideanSpace.single i 1) =
          κ • ∑ i : Fin 3, z i • EuclideanSpace.single i 1 := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_smul κ (z i) _
      _ = κ • z := by rw [hz]
  · change (⟪m,z⟫_ℝ • standardDirection 0 + ∑ i : Fin 3, (κ * z i) • standardDirection i.succ).2 =
        ⟪m,z⟫_ℝ
    rw [Prod.snd_add, Prod.snd_sum]
    simp only [standardDirection_zero, standardDirection_succ, Prod.smul_snd, smul_eq_mul, mul_one,
        mul_zero, Finset.sum_const_zero, add_zero]

end Euler.SobolevTransport
