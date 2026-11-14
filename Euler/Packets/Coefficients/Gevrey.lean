/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Coefficients.Algebra

/-!
# Gevrey bounds for the coefficient algebra

Packet coefficients take values in a real normed space and carry Gevrey
bounds on their jets. The composition, the scalar multiple and the spatial
derivative of such coefficients have Gevrey bounds in terms of the bounds of
their inputs (`comp_bound`, `smul_bound`, `spatialDerivative_bound`). The
derivative needs a larger radius, and that enlargement happens only inside
this fixed coefficient budget.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Coefficient

open Set ContinuousLinearMap Euler.MeanCoefficients Euler.BoundedFieldCalculus Euler.PacketPointJets
  Euler.Gevrey Euler.OperatorGevreyCalculus
open scoped ContDiff BoundedContinuousFunction


variable {T : ℝ} {a b : Domain → ℝ^3 →L[ℝ] ℝ^3}

/-- Gevrey bounds `C` and `D` at a common radius give the bound `3CD` for
the composition. -/
theorem comp_bound (A : Coefficient T a) (B : Coefficient T b)
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbA : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A.path) x‖ ≤ C * majorant R 0 n)
    (hbB : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath B.path) x‖ ≤ D * majorant R 0 n)
    (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (A.comp B).path) x‖ ≤
      (3*C*D)*majorant R 0 n := by
  have he : translateCoefficientPath (A.comp B).path =
      fun v ↦ pathCompositionMap (translateCoefficientPath A.path v)
          (translateCoefficientPath B.path v) := by rfl
  rw [he]
  exact pathComposition_bound (α := ℝ^3) (K := Icc (0 : ℝ) T)
    (U := ℝ^3) (E := ℝ^3) (F := ℝ^3)
    (translateCoefficientPath A.path) (translateCoefficientPath B.path)
    A.orbit B.orbit R C D hR hC hD 0 0 hbA hbB n x

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Domain → E}

/-- A scalar multiple by `c` scales the Gevrey constant by `|c|`. -/
theorem smul_bound (A : Coefficient T a) (c R C : ℝ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A.path) x‖ ≤ C * majorant R 0 n)
    (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (A.smul c).path) x‖ ≤
      (|c| * C)*majorant R 0 n := by
  have he : translateCoefficientPath (A.smul c).path = c • translateCoefficientPath A.path := by rfl
  rw [he, iteratedFDeriv_const_smul_apply (A.orbit.of_le (by simp)).contDiffAt, norm_smul,
      Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hb n x) (abs_nonneg c)).trans_eq (by ring)

/-- The `n`-th jet of the spatial derivative in direction `v` is at most
`‖v‖` times the `(n+1)`-th jet of the coefficient. -/
private theorem spatialDerivative_norm_le (A : Coefficient T a) (v : ℝ^3)
    (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (A.spatialDerivative v).path) x‖ ≤
      ‖v‖*‖iteratedFDeriv ℝ (n+1) (translateCoefficientPath A.path) x‖ := by
  have he : translateCoefficientPath (A.spatialDerivative v).path =
      fun y ↦ fderiv ℝ (translateCoefficientPath A.path) y v :=
    funext (orbitDerivativePath_translation A.path A.orbit v)
  rw [he]
  have h := norm_iteratedFDeriv_clm_apply_const
    (f := fderiv ℝ (translateCoefficientPath A.path)) (c := v) (n := n) (x := x)
    (A.orbit.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)
  simpa only [norm_iteratedFDeriv_fderiv] using h

/-- One spatial derivative costs a factor `R` in amplitude and enlarges the
Gevrey radius to `4 * R`; this estimate is independent of the value space. -/
theorem spatialDerivative_bound (A : Coefficient T a) (v : ℝ^3) (hv : ‖v‖ ≤ 1)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A.path) x‖ ≤ C * majorant R 0 n)
    (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath (A.spatialDerivative v).path) x‖ ≤
      (C*R)*majorant (4*R) 0 n := by
  have h1 := (spatialDerivative_norm_le A v n x).trans
    (mul_le_mul_of_nonneg_left (hb (n+1) x) (norm_nonneg v))
  have h2 : ‖v‖*(C*majorant R 0 (n+1)) ≤ C*majorant R 1 n := by
    simpa only [one_mul, majorant, Nat.add_zero, Nat.zero_add] using
      mul_le_mul_of_nonneg_right hv (mul_nonneg hC (majorant_nonneg R hR 0 (n+1)))
  exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left
    (majorant_one_le_radius_four R hR n) hC).trans_eq (by ring))

/-- A Gevrey bound at radius `R` persists at every larger radius. -/
theorem bound_mono_radius (A : Coefficient T a) (R S C : ℝ)
    (hR : 0 ≤ R) (hRS : R ≤ S) (hC : 0 ≤ C)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n (translateCoefficientPath A.path) x‖ ≤ C * majorant R 0 n)
    (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath A.path) x‖ ≤ C*majorant S 0 n :=
  (hb n x).trans (mul_le_mul_of_nonneg_left (majorant_radius_mono R S hR hRS 0 n) hC)

end General

end Euler.PacketCylinderField.Coefficient
