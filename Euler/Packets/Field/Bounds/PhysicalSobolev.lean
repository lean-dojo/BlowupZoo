/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import Euler.Packets.Field.Bounds.GraphBounds
import Euler.Analysis.Fields.Tower.Physical.L2
public import Euler.Analysis.Physical.L2Scaling
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Physical Sobolev bounds for packet fields

The cylinder word bounds of a packet field give bounds on the `L²` norms of all derivatives of
its physical graph `x ↦ raw (t, x, k ⟨m, x⟩)`. At each fixed order the constant is the finite
polynomial `physicalDerivativeCost`, and the phase costs one factor of its frequency per
derivative. After the rescaling `x ↦ x / ℓ` the order `s` sum gains the factor `ℓ^{-s}`.

## Main definitions

* `Euler.PhysicalL2Scaling.derivativeSum`: the Sobolev sum `∑_{n ≤ m} ‖Dⁿ f‖_{L²}`.
* `Euler.PhysicalL2Scaling.jetPolynomial`, `Euler.PhysicalL2Scaling.physicalDerivativeCost`: the
  constants of the bounds.

## Main results

* `Euler.PacketCylinderField.Field.raw_graph_tensor_memLp`: every derivative of the physical graph
  is in `L²`.
* `Euler.PacketCylinderField.Field.WordBound.raw_graph_tensor_lpNorm_le`: the `L²` bound on each
  derivative.
* `Euler.PacketCylinderField.Field.WordBound.scaled_graph_derivativeSum_le`: the Sobolev bound
  for the rescaled graph.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

open scoped ContDiff

namespace Euler.PhysicalL2Scaling

open Finset MeasureTheory

/-- The Sobolev sum `∑_{n ≤ m} ‖Dⁿ f‖_{L²}`.

`MeasureTheory.lpNorm` is zero on functions outside `L²`, so this sum measures `f` only when
every `Dⁿ f` with `n ≤ m` is `MemLp 2`. Every bound on `derivativeSum` must be paired with that
membership, for example through `SmoothL2Field` or `raw_graph_tensor_memLp`; a bound alone says
nothing about a field that is not in `L²`. -/
@[expose] def derivativeSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (f : ℝ^3 → V) : ℝ :=
  ∑ n ∈ range (m+1), lpNorm (iteratedFDeriv ℝ n f) 2 volume

/-- The polynomial `∑_{n ≤ m} Rⁿ (n!)²` that bounds the Sobolev norm of order `m` of a path with
word bound `R`. -/
@[expose] def jetPolynomial (R : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ range (m+1), R^n*(n.factorial : ℝ)^2

/-- The jet polynomial is nonnegative for `R ≥ 0`. -/
theorem jetPolynomial_nonneg (R : ℝ) (hR : 0 ≤ R) (m : ℕ) :
    0 ≤ jetPolynomial R m := by cas

/-- The constant `∑_{n ≤ m} (4C)ⁿ √(2/P + 2P) jetPolynomial R (n+1)` of the physical Sobolev
bound. -/
@[expose] def physicalDerivativeCost (P R C : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ range (m+1), (4*C)^n*Real.sqrt (2/P+2*P)*jetPolynomial R (n+1)

/-- The physical derivative cost is nonnegative. -/
theorem physicalDerivativeCost_nonneg (P R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (m : ℕ) :
    0 ≤ physicalDerivativeCost P R C m := by cas

end Euler.PhysicalL2Scaling

namespace Euler.PacketCylinderField.Field

open Set Finset MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.CylinderSobolev Euler.PacketProfileRecursion Euler.LpCylinderTranslation
  Euler.ParameterWordGevrey Euler.CylinderPhysicalTensor Euler.PhysicalL2Scaling Euler.Gevrey

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d : ℕ} {R A : ℝ}

/-- The word sum of the path at a fixed time is bounded by the word budget. -/
private theorem WordBound.slice_word_le (hG : G.WordBound q R A d)
    (t : Icc (0 : ℝ) T) (n : ℕ) :
    wordSum standardDirection (fun a : LiftTangent ↦ translate P a (G.path t)) n 0 ≤
      A*majorant R d n := by
  have he : wordSum standardDirection (fun a : LiftTangent ↦ translate P a (G.path t)) n 0 ≤
      wordSum standardDirection (fun a : LiftTangent ↦ pathTranslate P a G.path) n 0 := by
    apply sum_le_sum
    intro w _
    rw [path_word_evaluation P G.path G.orbit w t]
    exact ContinuousMap.norm_coe_le_norm _ t
  have hb : wordSum standardDirection (fun a : LiftTangent ↦ pathTranslate P a G.path) n 0 ≤
      block standardDirection q (fun a : LiftTangent ↦ pathTranslate P a G.path) n 0 := by
    rw [block_eq_sum_levels standardDirection q _ G.orbit]
    have h := single_le_sum (s := range (q+1))
      (f :=
        fun j ↦ wordSum standardDirection (fun a : LiftTangent ↦ pathTranslate P a G.path)
            (n+j) 0)
      (fun j _ ↦ wordSum_nonneg _ _ _ _) (show 0 ∈ range (q+1) by simp)
    simpa only [Nat.add_zero] using h
  exact he.trans (hb.trans (hG n))

/-- The order `s` Sobolev norm of the path is at most `A · jetPolynomial R s`. -/
private theorem WordBound.tower_norm_le_polynomial (hG : G.WordBound q R A 0)
    (t : Icc (0 : ℝ) T) (s : ℕ) :
    ‖G.toFieldTower.realization s t‖ ≤ A*jetPolynomial R s := by
  apply (sobolev_norm_le_baseSize P s (G.path t) (path_evaluation_smooth P G.path G.orbit t)).trans
  change (∑ n ∈ range (s+1), wordSum standardDirection
    (fun a : LiftTangent ↦ translate P a (G.path t)) n 0) ≤ _
  rw [jetPolynomial, mul_sum]
  apply sum_le_sum
  intro n _
  simpa only [majorant, Nat.add_zero, mul_assoc] using hG.slice_word_le t n

/-- Every derivative of the physical graph is in `L²`. -/
theorem raw_graph_tensor_memLp (G : Field P T raw) (t : Icc (0 : ℝ) T)
    (k : ℝ) (m : ℝ^3) (n : ℕ) :
    MemLp (iteratedFDeriv ℝ n (fun x : ℝ^3 ↦ raw (t, (x, k*inner ℝ m x)))) 2 volume := by
  rw [G.raw_graph_eq_pointField]
  exact G.toFieldTower.physicalTensor_memLp k m n t

/-- `L²` bound on the `n`-th derivative of the physical graph. -/
private theorem WordBound.raw_graph_tensor_lpNorm_le (hG : G.WordBound q R A 0)
    (t : Icc (0 : ℝ) T) (k : ℝ) (m : ℝ^3) (n : ℕ) :
    lpNorm (iteratedFDeriv ℝ n (fun x : ℝ^3 ↦ raw (t, (x, k*inner ℝ m x)))) 2 volume ≤
      frequencyFactor k m^n*4^n*Real.sqrt (2/P+2*P)*(A*jetPolynomial R (n+1)) := by
  rw [G.raw_graph_eq_pointField]
  have he : lpNorm (iteratedFDeriv ℝ n (G.toFieldTower.physicalPointField k m t)) 2 volume =
      ‖G.toFieldTower.physicalTensorValue k m n t‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (G.toFieldTower.physicalTensorValue_ae k m n t),
      toReal_eLpNorm]
  change lpNorm (iteratedFDeriv ℝ n (G.toFieldTower.physicalPointField k m t)) 2 volume ≤ _
  rw [he]
  exact (G.toFieldTower.physicalTensorValue_norm_le k m n t).trans
    (mul_le_mul_of_nonneg_left (hG.tower_norm_le_polynomial t (n+1))
      (mul_nonneg (mul_nonneg (pow_nonneg (frequencyFactor_nonneg k m) n)
        (by positivity)) (Real.sqrt_nonneg _)))

/-- Order `s` Sobolev bound for the physical graph rescaled by `ℓ ≤ 1`, when the frequency factor is
at most `C K` with `K ≥ 1`. -/
theorem WordBound.scaled_graph_derivativeSum_le (hG : G.WordBound q R A 0)
    (hR : 0 ≤ R) (hA : 0 ≤ A) (t : Icc (0 : ℝ) T)
    (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (k : ℝ) (m : ℝ^3) (C K : ℝ) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hfrequency : frequencyFactor k m ≤ C * K) (s : ℕ) :
    derivativeSum s (scale ell (fun x : ℝ^3 ↦ raw (t, (x, k*inner ℝ m x)))) ≤
      (ell⁻¹)^s*K^s*A*physicalDerivativeCost P R C s := by
  have hellinv : 1 ≤ ell⁻¹ := (one_le_inv₀ hell).mpr hell1
  unfold derivativeSum physicalDerivativeCost
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hns : n ≤ s := by have := mem_range.mp hn; omega
  have hJ := jetPolynomial_nonneg R hR (n+1)
  have hp := hG.raw_graph_tensor_lpNorm_le t k m n
  have hs := lpNorm_scale_jet_le ell hell hell1 _ (G.raw_graph_contDiff t k m) n
    (G.raw_graph_tensor_memLp t k m n)
  have hf0 := frequencyFactor_nonneg k m
  have hePow := pow_le_pow_right₀ hellinv hns
  have hfPow := pow_le_pow_left₀ hf0 hfrequency n
  have hkPow := pow_le_pow_right₀ hK hns
  have htail : 0 ≤ (4 : ℝ)^n*Real.sqrt (2/P+2*P)*(A*jetPolynomial R (n+1)) := by positivity
  apply (hs.trans (mul_le_mul_of_nonneg_left hp (pow_nonneg (inv_nonneg.mpr hell.le) n))).trans
  calc
    _ = ((ell⁻¹)^n*frequencyFactor k m^n)*
        (4^n*Real.sqrt (2/P+2*P)*(A*jetPolynomial R (n+1))) := by ring
    _ ≤ ((ell⁻¹)^s*(C*K)^n)*
        (4^n*Real.sqrt (2/P+2*P)*(A*jetPolynomial R (n+1))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hePow hfPow (pow_nonneg hf0 n) (pow_nonneg (inv_nonneg.mpr hell.le) s)) htail
    _ = ((ell⁻¹)^s*C^n*K^n)*
        (4^n*Real.sqrt (2/P+2*P)*(A*jetPolynomial R (n+1))) := by rw [mul_pow]; ring
    _ ≤ ((ell⁻¹)^s*C^n*K^s)*
        (4^n*Real.sqrt (2/P+2*P)*(A*jetPolynomial R (n+1))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkPow
          (mul_nonneg (pow_nonneg (inv_nonneg.mpr hell.le) s) (pow_nonneg hC n))) htail
    _ = _ := by rw [mul_pow]; ring

end Euler.PacketCylinderField.Field
