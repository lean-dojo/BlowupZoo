/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.Composition.CompactProduct

public import Euler.Construction.Base.Euler.Data.Datum
public import Euler.Compactness.Smooth.L2Bounds

/-!
# Factorial bounds of the base datum

The base datum `curl(χ_B · (−x × L x)/3)` has sup bounds
`‖Dⁿ u‖ ≤ velocityAmplitude L · 1024ⁿ (n!)²` and matching `L²` jet bounds. The cutoff potential is a
product of the fixed Gevrey cutoff with a quadratic polynomial, bounded on its support `‖x‖ ≤ 2` by
`24‖L‖ · 256ⁿ (n!)²`. The curl costs one derivative, which moves the radius from 256 to 1024. The
`L²` bound multiplies by the square root of the volume of the support ball. All constants depend on
`L` only through `‖L‖`.

## Main definitions

* `cutoffAmplitude`: the Gevrey amplitude `(9(1 + 3/m)²)³` of the outer cutoff, with `m` the bump
  mass
* `potentialAmplitude`: the amplitude `3 · cutoffAmplitude · 24‖L‖` of a cutoff potential component
* `vectorPotential`: the cutoff potential assembled as a vector field
* `coordinateEmbedding`: the embedding `t ↦ t eᵢ` of the `i`-th coordinate axis
* `velocityAmplitude`: the sup amplitude `‖curl‖ · 3 · potentialAmplitude L · 256` of the base datum
* `volumeFactor`: the square root of the volume of the closed ball of radius two

## Main results

* `linearPotential_bound`: on `‖x‖ ≤ 2`, each component of the uncut potential `−x × L x / 3`
  satisfies `‖Dⁿ‖ ≤ 24‖L‖ · 256ⁿ (n!)²`
* `potential_bound`: each cutoff potential component satisfies
  `‖Dⁿ‖ ≤ potentialAmplitude L · 256ⁿ (n!)²` everywhere
* `vectorPotential_smooth`: the vector potential is smooth
* `coordinateEmbedding_norm`: a coordinate embedding has norm at most one
* `vectorPotential_bound`: the vector potential satisfies
  `‖Dⁿ‖ ≤ 3 · potentialAmplitude L · 256ⁿ (n!)²`
* `velocity_eq_curlLinear`: the base datum is the curl operator applied to the derivative of the
  vector potential
* `velocity_sup_bound`: the base datum satisfies `‖Dⁿ u‖ ≤ velocityAmplitude L · 1024ⁿ (n!)²`
* `field_jet_bound`: `L²` jet bound of the base datum with amplitude
  `velocityAmplitude L · volumeFactor` and radius 1024

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.BaseDatum

open Set Filter ContinuousLinearMap MeasureTheory EulerSmoothLimit EulerVectorCalculus
  Euler.SpatialCutoffs Euler.Gevrey Euler.GevreyFunctions EulerLpTranslation
  Euler.OperatorGevreyCalculus EulerMeanBoundary
open Core.SpatialCurl (curlLinear curlLinear_apply)
open scoped ContDiff Topology

/-- On `‖x‖ ≤ 2`, a coordinate function satisfies `‖Dⁿ xᵢ‖ ≤ 2 · 256ⁿ (n!)²`. -/
private theorem coordinate_bound_on_ball (i : Fin 3) (x : ℝ^3) (hx : ‖x‖ ≤ 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y : ℝ^3 ↦ y i) x‖ ≤ 2*majorant 256 0 n := by
  apply (linear_bound_on_ball (EuclideanSpace.proj i) 2 256 (by norm_num)
      (by norm_num) x hx n).trans
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_proj_le i])
    (majorant_nonneg 256 (by norm_num) 0 n)

/-- On `‖x‖ ≤ 2`, a coordinate of `L x` satisfies `‖Dⁿ (L x)ᵢ‖ ≤ 2‖L‖ · 256ⁿ (n!)²`. -/
private theorem linear_coordinate_bound_on_ball (L : ℝ^3 →L[ℝ] ℝ^3) (i : Fin 3)
    (x : ℝ^3) (hx : ‖x‖ ≤ 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ L y i) x‖ ≤ (2*‖L‖)*majorant 256 0 n := by
  have hL : ‖(EuclideanSpace.proj i).comp L‖ ≤ ‖L‖ := by
    apply (opNorm_comp_le _ _).trans
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right (norm_proj_le i) (norm_nonneg L))
  apply (linear_bound_on_ball ((EuclideanSpace.proj i).comp L) 2 256
    (by norm_num) (by norm_num) x hx n).trans
  exact mul_le_mul_of_nonneg_right (by linarith) (majorant_nonneg 256 (by norm_num) 0 n)

/-- On `‖x‖ ≤ 2`, each component of the uncut potential `−x × L x / 3` satisfies
`‖Dⁿ‖ ≤ 24‖L‖ · 256ⁿ (n!)²`. -/
private theorem linearPotential_bound (L : ℝ^3 →L[ℝ] ℝ^3) (i : Fin 3)
    (x : ℝ^3) (hx : ‖x‖ ≤ 2) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (linearPotential L i) x‖ ≤ (24*‖L‖)*majorant 256 0 n := by
  let f : ℝ^3 → ℝ := fun y ↦ y (i+1)*L y (i+2)
  let g : ℝ^3 → ℝ := fun y ↦ y (i+2)*L y (i+1)
  have hs (a b : Fin 3) : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ y a*L y b) :=
    (EuclideanSpace.proj a : ℝ^3 →L[ℝ] ℝ).contDiff.mul
      ((EuclideanSpace.proj b : ℝ^3 →L[ℝ] ℝ).contDiff.comp L.contDiff)
  have hp (a b : Fin 3) :
      ‖iteratedFDeriv ℝ n (fun y : ℝ^3 ↦ y a*L y b) x‖ ≤ (12*‖L‖)*majorant 256 0 n := by
    have h := product_bound_at (fun y : ℝ^3 ↦ y a) (fun y ↦ L y b)
      (EuclideanSpace.proj a : ℝ^3 →L[ℝ] ℝ).contDiff
      ((EuclideanSpace.proj b : ℝ^3 →L[ℝ] ℝ).contDiff.comp L.contDiff)
      256 2 (2*‖L‖) (by norm_num) (by norm_num) (by positivity) x
      (coordinate_bound_on_ball a x hx) (linear_coordinate_bound_on_ball L b x hx) n
    convert h using 1
    ring
  have hfg : ‖iteratedFDeriv ℝ n (f-g) x‖ ≤ (24*‖L‖)*majorant 256 0 n := by
    rw [iteratedFDeriv_sub_apply ((hs (i+1) (i+2)).contDiffAt.of_le (by simp))
      ((hs (i+2) (i+1)).contDiffAt.of_le (by simp))]
    exact (norm_sub_le _ _).trans
        ((add_le_add (hp (i+1) (i+2)) (hp (i+2) (i+1))).trans_eq (by ring))
  change ‖iteratedFDeriv ℝ n ((-1/3 : ℝ) • (f-g)) x‖ ≤ _
  have hfgsm : ContDiff ℝ ∞ (f-g) := (hs (i+1) (i+2)).sub (hs (i+2) (i+1))
  rw [iteratedFDeriv_const_smul_apply (a := (-1/3 : ℝ)) (f := f-g)
    (hfgsm.contDiffAt.of_le (by simp)),norm_smul]
  exact (mul_le_mul_of_nonneg_right (by norm_num : ‖(-1/3 : ℝ)‖ ≤ 1)
    (norm_nonneg _)).trans (by simpa only [one_mul] using hfg)

/-- The Gevrey amplitude `(9(1 + 3/m)²)³` of the outer cutoff, with `m` the bump mass. -/
def cutoffAmplitude : ℝ := (9*(1+3/Euler.GevreyCutoff.bumpMass)^2)^3

/-- The cutoff amplitude is nonnegative. -/
theorem cutoffAmplitude_nonneg : 0 ≤ cutoffAmplitude := by unfold cutoffAmplitude; positivity

/-- The amplitude `3 · cutoffAmplitude · 24‖L‖` of a cutoff potential component. -/
@[expose] def potentialAmplitude (L : ℝ^3 →L[ℝ] ℝ^3) : ℝ := 3*cutoffAmplitude*(24*‖L‖)

/-- The potential amplitude is nonnegative. -/
private theorem potentialAmplitude_nonneg (L : ℝ^3 →L[ℝ] ℝ^3) : 0 ≤ potentialAmplitude L := by cas

/-- Each cutoff potential component satisfies `‖Dⁿ‖ ≤ potentialAmplitude L · 256ⁿ (n!)²`
everywhere. -/
private theorem potential_bound (L : ℝ^3 →L[ℝ] ℝ^3) (i : Fin 3) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (potential L i) x‖ ≤ potentialAmplitude L*majorant 256 0 n := by
  exact compact_product_bound outerCutoff (linearPotential L i) outerCutoff_contDiff
    (contDiff_linearPotential L i) (Metric.closedBall 0 2) outerCutoff_support
    256 cutoffAmplitude (24*‖L‖) (by norm_num) cutoffAmplitude_nonneg (by positivity)
    outerCutoff_gevrey (fun y hy ↦ linearPotential_bound L i y
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy)) n x

/-- The cutoff potential assembled as a vector field. -/
def vectorPotential (L : ℝ^3 →L[ℝ] ℝ^3) (x : ℝ^3) : ℝ^3 :=
  ∑ i : Fin 3, potential L i x • EuclideanSpace.single i 1

/-- Components of the vector potential. -/
@[simp] private theorem vectorPotential_apply (L : ℝ^3 →L[ℝ] ℝ^3) (x : ℝ^3) (i : Fin 3) :
    vectorPotential L x i=potential L i x := by
  fin_cases i <;> simp [vectorPotential,Fin.sum_univ_three]

/-- The vector potential is smooth. -/
private theorem vectorPotential_smooth (L : ℝ^3 →L[ℝ] ℝ^3) : ContDiff ℝ ∞ (vectorPotential L) :=
  ContDiff.sum (fun i _ ↦ (potential_smooth L i).smul contDiff_const)

/-- The embedding `t ↦ t eᵢ` of the `i`-th coordinate axis. -/
def coordinateEmbedding (i : Fin 3) : ℝ →L[ℝ] ℝ^3 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)

/-- A coordinate embedding has norm at most one. -/
private theorem coordinateEmbedding_norm (i : Fin 3) : ‖coordinateEmbedding i‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  change ‖x • (EuclideanSpace.single i 1 : ℝ^3)‖ ≤ 1*‖x‖
  simp [norm_smul]

/-- The vector potential satisfies `‖Dⁿ‖ ≤ 3 · potentialAmplitude L · 256ⁿ (n!)²`. -/
private theorem vectorPotential_bound (L : ℝ^3 →L[ℝ] ℝ^3) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (vectorPotential L) x‖ ≤ (3*potentialAmplitude L)*majorant 256 0 n := by
  unfold vectorPotential
  have hs (i : Fin 3) : ContDiff ℝ ∞
      (fun y ↦ potential L i y • (EuclideanSpace.single i 1 : ℝ^3)) :=
    (potential_smooth L i).smul contDiff_const
  rw [iteratedFDeriv_fun_sum_apply
    (f := fun i y ↦ potential L i y • (EuclideanSpace.single i 1 : ℝ^3))
    (u := Finset.univ) (fun i _ ↦ (hs i).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 3, potentialAmplitude L*majorant 256 0 n := by
      apply Finset.sum_le_sum
      intro i _
      exact contraction_bound (coordinateEmbedding i) (coordinateEmbedding_norm i)
        (potential L i) (potential_smooth L i) 256 (potentialAmplitude L)
        (by norm_num) (potentialAmplitude_nonneg L) 0 (potential_bound L i) n x
    _ = _ := by simp; ring

/-- The base datum is the curl operator applied to the derivative of the vector potential. -/
private theorem velocity_eq_curlLinear (L : ℝ^3 →L[ℝ] ℝ^3) :
    velocity L = fun x ↦ curlLinear (fderiv ℝ (vectorPotential L) x) := by
  funext x
  rw [← vectorCurl_eq_matrix _ x
    ((vectorPotential_smooth L).differentiable (by simp) x)]
  have he : (fun i x ↦ vectorPotential L x i)=potential L := by norm_num
  exact congrArg (fun f ↦ curl f x) he.symm

/-- The sup amplitude `‖curl‖ · 3 · potentialAmplitude L · 256` of the base datum. -/
@[expose] def velocityAmplitude (L : ℝ^3 →L[ℝ] ℝ^3) : ℝ :=
  ‖curlLinear‖*(3*potentialAmplitude L*256)

/-- The velocity amplitude is nonnegative. -/
theorem velocityAmplitude_nonneg (L : ℝ^3 →L[ℝ] ℝ^3) : 0 ≤ velocityAmplitude L := by cas

/-- The base datum satisfies `‖Dⁿ u‖ ≤ velocityAmplitude L · 1024ⁿ (n!)²`. -/
private theorem velocity_sup_bound (L : ℝ^3 →L[ℝ] ℝ^3) :
    HasSupBound (velocity L) (velocityAmplitude L) 1024 := by
  have hp : HasSupBound (vectorPotential L) (3*potentialAmplitude L) 256 := by
    intro n x
    simpa only [majorant,Nat.add_zero,mul_assoc] using vectorPotential_bound L n x
  have hd := hp.derivative (mul_nonneg (by norm_num) (potentialAmplitude_nonneg L))
    (by norm_num : (0 : ℝ) ≤ 256)
  rw [velocity_eq_curlLinear]
  intro n x
  have h := linear_bound curlLinear (fderiv ℝ (vectorPotential L))
    ((vectorPotential_smooth L).fderiv_right (m := ∞) (by simp))
    1024 (3*potentialAmplitude L*256) 0 (fun j y ↦ by
      simpa only [majorant,Nat.add_zero,mul_assoc,show 4*(256 : ℝ)=1024 by norm_num] using hd j y) n
          x
  simpa only [velocityAmplitude,majorant,Nat.add_zero,mul_assoc] using h

/-- The square root of the volume of the closed ball of radius two. -/
def volumeFactor : ℝ := (volume (Metric.closedBall (0 : ℝ^3) 2)).toReal^(1/2 : ℝ)

/-- The volume factor is nonnegative. -/
theorem volumeFactor_nonneg : 0 ≤ volumeFactor := Real.rpow_nonneg (ENNReal.toReal_nonneg) _

/-- `L²` jet bound of the base datum with amplitude `velocityAmplitude L · volumeFactor` and
radius 1024. -/
theorem field_jet_bound (L : ℝ^3 →L[ℝ] ℝ^3) :
    (field L).HasJetBound (velocityAmplitude L*volumeFactor) 1024 :=
  SmoothL2Field.hasJetBound_of_support_sup (field L) (Metric.closedBall 0 2)
    (isCompact_closedBall (0 : ℝ^3) 2).measure_lt_top.ne (velocity_support L)
    (velocityAmplitude L) 1024 (velocityAmplitude_nonneg L) (by norm_num) (velocity_sup_bound L)

end Euler.BaseDatum
