module

public import Upstream.SymLean.Continuum.Quadrature.PeanoRemainder
public import PDE.Analysis.Integration.Rectangle.MixedPrimitive
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# A rectangular Taylor formula at a vanishing axis

## Motivation
How can one retain a horizontal factor in every third-order remainder?

## The idea
Expand vertically to first order, then horizontally on the two boundary jets and the
remaining second derivative. The left trace vanishes identically, including its derivatives.

## Main results
* `rectangular_cubic_jet` (all): three signed iterated moments give the exact value.
* `anchoredMoment_commute` (all): continuous integrands allow the two integrations to commute.

## Relations
Uses `CAS.Continuum.integral_pow_mul_iteratedDerivWithin_succ` and
`intervalIntegral_intervalIntegral_swap`. The cell estimates are in `abs_moment_le_cell_sum`.

## What stays open
The identity supplies no derivative enclosures for a particular function.
-/

@[expose] public section

open Set MeasureTheory

namespace PDE.Analysis

/-- One Taylor moment with its factorial and its weight measured from the endpoint. -/
noncomputable def anchoredMoment (order : ℕ) (edge : ℝ) (field : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..edge, (edge - t) ^ order / order.factorial * field t

private theorem anchoredMoment_taylor {order : ℕ} {edge : ℝ} (he : 0 < edge)
    {field : ℝ → ℝ} (hs : ContDiffOn ℝ (order + 1 : ℕ) field (Icc 0 edge)) :
    anchoredMoment order edge (iteratedDerivWithin (order + 1) field (Icc 0 edge)) =
      field edge - ∑ j ∈ Finset.range (order + 1),
        iteratedDerivWithin j field (Icc 0 edge) 0 * edge ^ j / j.factorial := by
  simpa only [anchoredMoment, sub_zero] using
    CAS.Continuum.integral_pow_mul_iteratedDerivWithin_succ he.le (Subset.rfl)
      (uniqueDiffOn_Icc he) order hs

/-- The three mixed and pure cubic moments reconstruct the field from its vanishing axis and
origin jets. -/
theorem rectangular_cubic_jet {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (field : ℝ → ℝ → ℝ)
    (left : ∀ t ∈ Icc 0 y, field 0 t = 0)
    (right : ContDiffOn ℝ 2 (field x) (Icc 0 y))
    (bottom : ContDiffOn ℝ 3 (fun s ↦ field s 0) (Icc 0 x))
    (bottomSlope : ContDiffOn ℝ 2 (fun s ↦ iteratedDerivWithin 1 (field s) (Icc 0 y) 0) (Icc 0 x))
    (layers : ∀ t ∈ Icc 0 y,
      ContDiffOn ℝ 1 (fun s ↦ iteratedDerivWithin 2 (field s) (Icc 0 y) t) (Icc 0 x))
    (zeroX : iteratedDerivWithin 1 (fun s ↦ field s 0) (Icc 0 x) 0 = 0)
    (zeroXX : iteratedDerivWithin 2 (fun s ↦ field s 0) (Icc 0 x) 0 = 0)
    (zeroXY : iteratedDerivWithin 1 (fun s ↦ iteratedDerivWithin 1 (field s) (Icc 0 y) 0)
      (Icc 0 x) 0 = 0) :
    let horizontal := fun n (f : ℝ → ℝ) ↦ iteratedDerivWithin n f (Icc 0 x)
    let vertical := fun n s ↦ iteratedDerivWithin n (field s) (Icc 0 y)
    field x y = anchoredMoment 1 y (fun t ↦
      anchoredMoment 0 x (horizontal 1 (fun s ↦ vertical 2 s t))) +
      y * anchoredMoment 1 x (horizontal 2 (fun s ↦ vertical 1 s 0)) +
      anchoredMoment 2 x (horizontal 3 (fun s ↦ field s 0)) := by
  dsimp only
  have leftEq : EqOn (field 0) (fun _ ↦ (0 : ℝ)) (Icc 0 y) := left
  have wall (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 y) :
      iteratedDerivWithin n (field 0) (Icc 0 y) t = 0 := by
    rw [iteratedDerivWithin_congr (n := n) leftEq ht, iteratedDerivWithin_fun_const_zero]
  have vert := anchoredMoment_taylor (order := 1) hy right
  have base := anchoredMoment_taylor (order := 2) hx bottom
  have slope := anchoredMoment_taylor (order := 1) hx bottomSlope
  have hzero : (0 : ℝ) ∈ Icc 0 y := ⟨le_rfl, hy.le⟩
  norm_num [Finset.sum_range_succ, zeroX, zeroXX, left 0 hzero] at base
  have wy := wall 1 hzero
  simp only [iteratedDerivWithin_one] at wy zeroXY
  norm_num [Finset.sum_range_succ, zeroXY, wy] at slope
  norm_num [Finset.sum_range_succ] at vert
  have layerEq : anchoredMoment 1 y (fun t ↦ anchoredMoment 0 x
      (iteratedDerivWithin 1 (fun s ↦ iteratedDerivWithin 2 (field s) (Icc 0 y) t) (Icc 0 x))) =
      anchoredMoment 1 y (iteratedDerivWithin 2 (field x) (Icc 0 y)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hy.le] at ht
    have eqn := anchoredMoment_taylor (order := 0) hx (layers t ht)
    apply congrArg (fun value : ℝ ↦ (y - t) ^ 1 / (1 : ℕ).factorial * value)
    simpa only [Nat.zero_add, Finset.sum_range_one, iteratedDerivWithin_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one, wall 2 ht, sub_zero] using eqn
  rw [layerEq, base, vert]
  simp only [iteratedDerivWithin_one]
  rw [slope]
  ring

/-- Joint continuity on the closed rectangle allows the two Taylor moments to commute, including
their endpoint weights. -/
theorem anchoredMoment_commute (first second : ℕ) (x y : ℝ) {field : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry field) (uIcc 0 x ×ˢ uIcc 0 y)) :
    anchoredMoment first x (fun s ↦ anchoredMoment second y (field s)) =
      anchoredMoment second y (fun t ↦ anchoredMoment first x (fun s ↦ field s t)) := by
  let kernel := fun (n : ℕ) (edge t : ℝ) ↦ (edge - t) ^ n / n.factorial
  have hk (n : ℕ) (edge : ℝ) : Continuous (kernel n edge) := by dsimp [kernel]; fun_prop
  have joint : ContinuousOn (Function.uncurry (fun s t ↦
      kernel first x s * kernel second y t * field s t)) (uIcc 0 x ×ˢ uIcc 0 y) :=
    (((hk first x).comp continuous_fst).mul ((hk second y).comp continuous_snd)).continuousOn.mul hc
  unfold anchoredMoment
  simp_rw [← intervalIntegral.integral_const_mul]
  simp_rw [← mul_assoc]
  simpa only [kernel, mul_comm ((y - _) ^ second / _) ((x - _) ^ first / _)] using
    intervalIntegral_intervalIntegral_swap joint

end PDE.Analysis
