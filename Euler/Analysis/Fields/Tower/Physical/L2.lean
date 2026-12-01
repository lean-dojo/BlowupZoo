/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Fields.Tower.CanonicalGraph
public import Euler.Analysis.Cylinder.Jets.PhysicalTensor.Lp

/-!
# Physical fields of a field tower

The physical field of a tower at frequency `k` and phase normal `m` is the graph restriction
`x ↦ A.pointField(t, x, k m·x)`, the field seen in `ℝ³` after setting the fast angle to the phase
(paper §3.2). It is smooth, all its derivative tensors are in `L²(ℝ³)`, and
`‖∇ⁿ‖_{L²} ≤ λⁿ 4ⁿ √(2/P + 2P) ‖A(t)‖_{H^{n+1}}` with the frequency factor
`λ = ‖Φ⁻¹‖ (1 + |k| ‖m‖)`, so the frequency loss is polynomial and explicit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.CylinderPhysicalTensor

open InnerProductSpace Euler.CylinderCoordinates

/-- The phase `x ↦ k m·x` taken modulo `P`. -/
@[expose] def physicalPhase (P k : ℝ) (m : ℝ^3) (x : ℝ^3) : AddCircle P :=
  (k*inner ℝ m x : ℝ)

/-- The phase map is continuous. -/
theorem physicalPhase_continuous (P k : ℝ) (m : ℝ^3) :
    Continuous (physicalPhase P k m) :=
  (AddCircle.continuous_mk' P).comp (continuous_const.mul (continuous_const.inner continuous_id))

/-- For `k ≥ 1`, the frequency factor is at most linear in `k`: `λ ≤ ‖Φ⁻¹‖ (1 + ‖m‖) k`. -/
theorem frequencyFactor_le_linear (k : ℝ) (hk : 1 ≤ k) (m : ℝ^3) :
    frequencyFactor k m ≤
      (‖coordinateEquiv.symm.toContinuousLinearMap‖*(1+‖m‖))*k := by
  unfold frequencyFactor
  rw [abs_of_nonneg (by linarith)]
  have h := mul_le_mul_of_nonneg_left (by nlinarith : 1+k*‖m‖ ≤ (1+‖m‖)*k)
    (norm_nonneg coordinateEquiv.symm.toContinuousLinearMap)
  exact h.trans_eq (mul_assoc _ _ _).symm

end Euler.CylinderPhysicalTensor

namespace Euler.AllOrderCorrectionData.FieldTower

open Set MeasureTheory Euler.CylinderPhysicalTensor
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : Euler.AllOrderCorrectionData.FieldTower P T)
  (k : ℝ) (m : ℝ^3)

/-- The physical field `x ↦ A.pointField(t, x, k m·x)`. -/
@[expose] def physicalPointField (t : Icc (0 : ℝ) T) : ℝ^3 → ℝ^3 :=
  physicalField P k m (A.pointField t)

/-- The physical field is smooth. -/
theorem physicalPointField_smooth (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (A.physicalPointField k m t) :=
  physicalField_contDiff P k m (A.pointField t) (A.pointField_smooth t)

/-- Every derivative tensor of the physical field is in `L²(ℝ³)`. -/
theorem physicalTensor_memLp (n : ℕ) (t : Icc (0 : ℝ) T) :
    MemLp (iteratedFDeriv ℝ n (A.physicalPointField k m t)) 2 volume :=
  Euler.CylinderPhysicalTensor.physicalTensor_memLp P k m (A.pointField t) (A.pointField_smooth t) n
    (fun w ↦ A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w t)
    (fun w ↦
          A.canonicalGraphWordPath_ae (physicalPhase P k m) (physicalPhase_continuous P k m) n w t)

/-- The `L²` class of the `n`-th derivative tensor of the physical field. -/
@[expose] def physicalTensorValue (n : ℕ) (t : Icc (0 : ℝ) T) :
    Lp (ℝ^3 [×n]→L[ℝ] ℝ^3) 2 (volume : Measure (ℝ^3)) :=
  physicalTensorLp P k m (A.pointField t) (A.pointField_smooth t) n
    (fun w ↦ A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w t)
    (fun w ↦
          A.canonicalGraphWordPath_ae (physicalPhase P k m) (physicalPhase_continuous P k m) n w t)

/-- The `L²` class agrees a.e. with the `n`-th derivative tensor. -/
theorem physicalTensorValue_ae (n : ℕ) (t : Icc (0 : ℝ) T) :
    (A.physicalTensorValue k m n t : ℝ^3 → (ℝ^3 [×n]→L[ℝ] ℝ^3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (A.physicalPointField k m t) :=
  physicalTensorLp_ae P k m (A.pointField t) (A.pointField_smooth t) n _ _

/-- `‖∇ⁿ physicalPointField(t)‖_{L²} ≤ λⁿ 4ⁿ √(2/P + 2P) ‖A(t)‖_{H^{n+1}}`. -/
theorem physicalTensorValue_norm_le (n : ℕ) (t : Icc (0 : ℝ) T) :
    ‖A.physicalTensorValue k m n t‖ ≤ frequencyFactor k m^n * (4 : ℝ)^n *
      Real.sqrt (2/P+2*P)*‖A.realization (n+1) t‖ := by
  let θ := physicalPhase P k m
  have hθ := physicalPhase_continuous P k m
  have hP : 0 < P := Fact.out
  have hC : 0 ≤ 2/P+2*P := by positivity
  have hw (w : Fin n → Fin 4) :
      ‖A.canonicalGraphWordPath θ hθ n w t‖ ≤
        Real.sqrt (2/P+2*P)*‖A.realization (n+1) t‖ := by
    have h := Real.le_sqrt_of_sq_le
      (A.graphWordPath_norm_sq_le A.pointField A.pointField_smooth A.pointField_ae
        θ hθ n w (n+1) le_rfl t)
    simpa only [canonicalGraphWordPath,Real.sqrt_mul hC,Real.sqrt_sq_eq_abs,abs_norm] using h
  have hs := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (Fin n → Fin 4))) ↦ hw w)
  have hsum : (∑ w : Fin n → Fin 4, ‖A.canonicalGraphWordPath θ hθ n w t‖) ≤
      (4 : ℝ)^n*(Real.sqrt (2/P+2*P)*‖A.realization (n+1) t‖) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hs
  have h := physicalTensorLp_norm_le P k m (A.pointField t) (A.pointField_smooth t) n
    (fun w ↦ A.canonicalGraphWordPath θ hθ n w t)
    (fun w ↦ A.canonicalGraphWordPath_ae θ hθ n w t)
  exact (h.trans (mul_le_mul_of_nonneg_left hsum
    (pow_nonneg (frequencyFactor_nonneg k m) n))).trans_eq (by ring)

end Euler.AllOrderCorrectionData.FieldTower
