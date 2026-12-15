module

public import BoussinesqBlowup.Boundary.Interfaces.Velocity
public import Upstream.PDEAtlas.Analysis.Calculus.Taylor.PlanarCoefficients
import PDE.FDeriv.PartialDeriv.WithinOperators
import PDE.Analysis.Calculus.HalfSpaceGluing

/-!
# A mixed-velocity height for the stretching term

## Motivation
Does centering a stream's mixed derivative at the origin remove its vertical-axis contribution?

## The idea
On the closed upper half-plane the strain-free horizontal derivative is a signed increment of
the mixed stream derivative. Bound it by the full planar Taylor formula. A stream linear in
the horizontal coordinate shows why the pure vertical term cannot be discarded.

## Main results
* `abs_weighted_strainFree_ux_le_min` (all): independent raw and five-term Taylor prices.
* `vertical_mixed_stretch_witness` (example): zero horizontal Hessian channels need not bound it.

## Relations
Uses `PDE.Analysis.abs_sub_le_planar_taylor` and `streamStrain_eq_neg_partialDerivWithin`.
The weighted velocity is one factor in `abs_duhamelSum_stretch_le`.

## What stays open
The response, other velocity contributions and the signed margin at the same observation.
-/

public noncomputable section

open Set PDE PDE.Common

namespace Boussinesq.BoundaryBlowup

/-- Centering the horizontal derivative of the horizontal velocity subtracts the origin
value of the same mixed stream derivative, also on the wall. -/
theorem strainFree_ux_eq_neg_increment {ψ : ℝ^2 → ℝ} (reg : ContDiff ℝ 2 ψ)
    {point : ℝ^2} (hp : 0 ≤ point 1) : strainFreeVelocity ψ .ux point =
      -((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) point - (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) 0) := by
  have unique := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  simp only [strainFreeVelocity, streamStrain_eq_neg_partialDerivWithin reg.contDiffOn,
    partialDerivWithin_partialDerivWithin_of_contDiff 1 0 reg unique hp,
    partialDerivWithin_partialDerivWithin_of_contDiff (x := 0) 1 0 reg unique (by simp)]
  ring

/-- Price the weighted mixed velocity by either its raw enclosure or a Taylor bound along
the segment to the observation. The two origin slopes and all three Hessian entries belong
to the same mixed derivative, so cancellation of the origin value is used only once. -/
theorem abs_weighted_strainFree_ux_le_min {ψ : ℝ^2 → ℝ} (reg : ContDiff ℝ 2 ψ)
    {point : ℝ^2} (hp : 0 ≤ point 1) (slope : Fin 2 → ℝ) (curv : Fin 2 → Fin 2 → ℝ)
    {raw weight upper : ℝ} (hw : 0 ≤ weight) (hu : weight ≤ upper)
    (direct : |strainFreeVelocity ψ .ux point| ≤ raw) :
    let mixed := ∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)
    (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 mixed (t • point)) →
    (∀ i, |(∂[i] mixed) 0| ≤ slope i) →
    (∀ i j, i ≤ j → ∀ t ∈ Icc (0 : ℝ) 1, |(∂[i] (∂[j] mixed)) (t • point)| ≤ curv i j) →
    |strainFreeVelocity ψ .ux point| * weight ≤ min (raw * upper)
      ((slope 0 * |point 0| + slope 1 * |point 1| + (point 0 ^ 2 * (curv 0 0 / 2) +
        |point 0| * |point 1| * curv 0 1 + point 1 ^ 2 * (curv 1 1 / 2))) * upper) := by
  intro mixed regular grad hess
  have inc := PDE.Analysis.abs_sub_le_planar_taylor (f := mixed) (x := 0) (s := point)
    slope curv (by simpa only [zero_add] using regular) grad (by simpa only [zero_add] using hess)
  rw [zero_add] at inc
  have physical : |strainFreeVelocity ψ .ux point| = |mixed point - mixed 0| := by
    rw [strainFree_ux_eq_neg_increment reg hp, abs_neg]
  exact le_min (mul_le_mul direct hu hw ((abs_nonneg _).trans direct))
    (mul_le_mul (physical.le.trans inc) hu hw ((abs_nonneg _).trans inc))

/-- For `ψ(x,y)=x y⁵`, the centered mixed derivative has zero first jet and neither
horizontal Hessian channel sees it. Yet its physical strain-free height is positive on
every positive-height strip. This is a counterexample to the local two-channel rule only. -/
theorem vertical_mixed_stretch_witness {point : ℝ^2} (height : 0 < point 1) :
    let ψ := fun p : ℝ^2 ↦ p 0 * p 1 ^ 5
    let mixed := ∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)
    mixed 0 = 0 ∧ (∀ i, (∂[i] mixed) 0 = 0) ∧
      (∀ i p, (∂[(0 : Fin 2)] (∂[i] mixed)) p = 0) ∧
      |strainFreeVelocity ψ .ux point| = 5 * point 1 ^ 4 ∧
      0 < |strainFreeVelocity ψ .ux point| := by
  intro ψ mixed
  have proj (i : Fin 2) (p : ℝ^2) := (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).hasFDerivAt (x := p)
  have reg (i : Fin 2) := (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).contDiff (n := 2)
  have dy : ∂[(1 : Fin 2)] ψ = fun p ↦ (p 0 * p 1 ^ 4) * 5 := by
    funext p; change fderiv ℝ ψ p _ = _
    erw [((proj 0 p).mul ((proj 1 p).pow 5)).fderiv]; simp; ring
  have value : mixed = fun p ↦ p 1 ^ 4 * 5 := by
    dsimp only [mixed]; rw [dy]; funext p; change fderiv ℝ _ p _ = _
    erw [(((proj 0 p).mul ((proj 1 p).pow 4)).mul_const 5).fderiv]; simp [mul_comm]
  have gradient (i : Fin 2) : ∂[i] mixed = fun p ↦ if i = 1 then p 1 ^ 3 * 20 else 0 := by
    rw [value]; funext p; change fderiv ℝ _ p _ = _
    erw [(((proj 1 p).pow 4).mul_const 5).fderiv]
    fin_cases i <;> simp; ring
  have actual : |strainFreeVelocity ψ .ux point| = 5 * point 1 ^ 4 := by
    rw [strainFree_ux_eq_neg_increment (ψ := ψ) ((reg 0).mul ((reg 1).pow 5)) height.le, abs_neg]
    change |mixed point - mixed 0| = _
    simp [value, abs_of_nonneg (by positivity : 0 ≤ point 1 ^ 4), mul_comm]
  refine ⟨by simp [value], fun i ↦ by simp [gradient], ?_, actual, actual.symm ▸ by positivity⟩
  intro i p
  rw [gradient]; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    zero_ne_one, ↓reduceIte]
  · exact partialDeriv_const _
  · change fderiv ℝ _ p _ = _
    erw [(((proj 1 p).pow 3).mul_const 20).fderiv]; simp

end Boussinesq.BoundaryBlowup
