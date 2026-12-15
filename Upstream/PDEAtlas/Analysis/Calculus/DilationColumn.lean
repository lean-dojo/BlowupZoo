module

public import PDE.Fluid.NavierStokes.Stationary.HigherRegularity

/-!
# The dilation part of a homogeneous column

## Motivation
Which part of a differentiated transport estimate pays for the subtracted homogeneous rate?

## The idea
Each coordinate derivative of the Euler operator contributes one copy of the derivative of
the input. Subtract the homogeneous rate before taking absolute values: the coefficient
of a derivative of order `n` is now the degree minus `n`, not the sum of their magnitudes.

## Main results
* `PDE.iteratedPartialDeriv_dilation` (all): the commutator for any coordinate word.
* `PDE.abs_iteratedPartialDeriv_dilationColumn_le` (all): the transport price alone suffices
  when the degree lies between zero and twice the derivative order.

## Relations
Iterates `NavierStokes.Stationary.partialDeriv_sum_coord_mul_partialDeriv` for the signed
vorticity column of the stopped time integral.

## What stays open
The input derivative bounds and the other terms in a numerical residual are separate.
-/

public noncomputable section

open PDE.Common
open scoped ContDiff

namespace PDE

variable {dim : ℕ}

private theorem smooth_dilation {f : ℝ^dim → ℝ} (smooth : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : ℝ^dim ↦ ∑ j, x j * partialDeriv j f x) :=
  ContDiff.sum fun j _ ↦ (EuclideanSpace.proj j : ℝ^dim →L[ℝ] ℝ).contDiff.mul
    (contDiff_top_partialDeriv smooth)

/-- Differentiating the Euler field in an ordered coordinate word adds one copy of the
differentiated input per letter, independently of its direction. -/
theorem iteratedPartialDeriv_dilation {f : ℝ^dim → ℝ} (smooth : ContDiff ℝ ∞ f)
    (word : List (Fin dim)) (x : ℝ^dim) :
    iteratedPartialDeriv word (fun y : ℝ^dim ↦ ∑ j, y j * partialDeriv j f y) x =
      ∑ j, x j * partialDeriv j (iteratedPartialDeriv word f) x +
        (word.length : ℝ) * iteratedPartialDeriv word f x := by
  induction word generalizing x with
  | nil => simp [iteratedPartialDeriv]
  | cons dir rest ih =>
    let deriv := iteratedPartialDeriv rest f
    have regular : ContDiff ℝ ∞ deriv := contDiff_top_iteratedPartialDeriv smooth rest
    have split := funext ih
    simp only [iteratedPartialDeriv, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [split, partialDeriv_add ((smooth_dilation regular).differentiable (by simp)
      |>.differentiableAt) (((contDiff_const.mul regular).differentiable (by simp))
      |>.differentiableAt), NavierStokes.Stationary.partialDeriv_sum_coord_mul_partialDeriv regular]
    change _ + partialDeriv dir (fun y ↦ (rest.length : ℝ) • deriv y) x = _
    rw [partialDeriv_const_smul, smul_eq_mul]
    dsimp [deriv]
    ring

/-- The signed local rate and its matrix subtraction cancel before estimating the derivative.
If the residual degree is at most twice the order, the unshifted transport price suffices;
no comparison between the frozen and spatial rates is required. -/
theorem abs_iteratedPartialDeriv_dilationColumn_le {f : ℝ^dim → ℝ} (smooth : ContDiff ℝ ∞ f)
    (word : List (Fin dim)) (x : ℝ^dim) (rate frozen degree height transport : ℝ)
    (positive : 0 ≤ degree) (upper : degree ≤ 2 * word.length)
    (hHeight : |iteratedPartialDeriv word f x| ≤ height)
    (hTransport : |∑ j, x j * partialDeriv j (iteratedPartialDeriv word f) x| ≤ transport) :
    |iteratedPartialDeriv word (fun y : ℝ^dim ↦ -rate * (∑ j, y j * partialDeriv j f y) +
        frozen * f y - (frozen - degree * rate) * f y) x| ≤
      |rate| * (transport + word.length * height) := by
  let euler := fun y : ℝ^dim ↦ ∑ j, y j * partialDeriv j f y
  have eqn : (fun y : ℝ^dim ↦ -rate * (∑ j, y j * partialDeriv j f y) + frozen * f y -
      (frozen - degree * rate) * f y) = (-rate) • euler + (degree * rate) • f := by
    funext y; simp [euler]; ring
  have first : ContDiff ℝ ∞ ((-rate) • euler) := (smooth_dilation smooth).const_smul (-rate)
  have second : ContDiff ℝ ∞ ((degree * rate) • f) := smooth.const_smul (degree * rate)
  rw [eqn, congrFun (iteratedPartialDeriv_add_of_contDiff word (first.of_le (by simp))
    (second.of_le (by simp))) x, congrFun (iteratedPartialDeriv_const_smul _ word euler) x,
    congrFun (iteratedPartialDeriv_const_smul _ word f) x]
  simp only [smul_eq_mul, euler, iteratedPartialDeriv_dilation smooth]
  let velocity := ∑ j, x j * partialDeriv j (iteratedPartialDeriv word f) x
  let value := iteratedPartialDeriv word f x
  have shift : |degree - word.length| ≤ word.length := abs_le.mpr ⟨by linarith, by linarith⟩
  change |(-rate) * (velocity + word.length * value) + degree * rate * value| ≤ _
  rw [show -rate * (velocity + word.length * value) + degree * rate * value =
    rate * ((degree - word.length) * value - velocity) by ring, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, add_comm transport]
  exact add_le_add (mul_le_mul shift hHeight (abs_nonneg _) (by positivity)) hTransport

end PDE
