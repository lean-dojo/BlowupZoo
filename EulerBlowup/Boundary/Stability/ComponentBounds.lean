/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.InnerComparisons
public import BoussinesqBlowup.Boundary.Stability.HolderLargeDistance
public import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
public import BoussinesqBlowup.Boundary.Analysis.StrainBound
public import PDE.Spaces.Holder.Homogeneous
public import PDE.Analysis.Calculus.Radial.PowerSum
public import PDE.Analysis.Calculus.Radial.PowerSumFar

/-!
# The norms `Xᵢ` of the inner comparisons: algebra and criteria

## Motivation

The differences between the Euler terms and their Boussinesq counterparts are measured in the
norms `Xᵢ` of Part I (6.76). How does one check that a function is small in `Xᵢ` from pointwise
bounds of the function and of its gradient? This module gives the algebra of the bound and the
criteria for its Hölder part and for its sup parts (step 4 of the Euler outline, the comparisons
of Part I, Sections 6.4.4-6.4.9; questions `bb-steps` and `bb-euler`).

## The idea

`IsComponentBounded ν i f K` says that `f` is bounded by `K` in the space `Xᵢ` of Part I (6.76):
each of the three parts of the norm is at most `K` on the open quadrant, the sup norms with the
weights `φᵢ`, `φ_{g,i}` (with `φ_{3,m}`, `φ_{g,3,m}` of (6.74) for `i = 2`) and the seminorm
`[f ψᵢ]_{C^{1/2}_{gᵢ}}`. The weights are those of Part I, Appendix C.1. The comparisons of
Part I, Sections 6.4.4-6.4.9 are checked term by term, with three tools.

* Algebra. The bound passes to sums, differences, scalar multiples and finite sums, is monotone
  in `K` and depends only on the values on the quadrant.
* The Hölder part. A two-point bound `|f ψᵢ (x) - f ψᵢ (z)| ≤ L |x - z|^{1/2}` bounds the seminorm
  with the gap weight `gᵢ` by `Gᵢ L`, `Gᵢ = gᵢ(0, 1)`, because `gᵢ(h) |h|^{1/2} ≤ Gᵢ`
  (`holder_of_abs_sub_le`). The two-point bound follows from homogeneous value and gradient
  bounds `|f| ≤ A min(|x|³, |x|^{1/3})`, `|Df| ≤ A min(|x|², |x|^{-2/3})`
  (`abs_mul_holderWeight_sub_le_of_rpow_bounds`). Since `ψᵢ ≤ 3 (|x|^{-5/2} + |x|^{1/6})` and
  `|Dψᵢ| ≤ 3 (|x|^{-7/2} + |x|^{-5/6})` (`holderWeight_bounds`), the product `f ψᵢ` is at most
  `6 A |x|^{1/2}` with gradient at most `12 A |x|^{-1/2}`, and a function with such bounds is
  `1/2`-Hölder. The footnote of Part I, Section 6.4.5 proves this with the gradient bound for
  close points and the value bound for distant points; here it is
  `HolderSpace.norm_sub_le_of_rpow_bounds`.
* The sup parts. With `x₀` the first coordinate, the distance to the axis, the envelope
  `componentEnvelope ν i` is the minimum of `x₀^{1/2} min(|x|^{5/2}, 1)`, against the part of the
  weights that is singular at the axis, and of `min(|x|^{1/4}, |x|^{-eᵢ})` with
  `e = (1/7, α_{g,n}, α_{g,n})`, against the radial part. For `ξ` beyond `|x| = ν/2`, where the
  modified weights are not singular at the axis, the envelope is `|x|^{-α_{g,n}}`. For `ν ≥ 2` the
  envelope times each of the two weights of the component is at most `6`
  (`componentEnvelope_mul_le`), so `|f| ≤ A · componentEnvelope ν i` gives the two sup bounds
  with the constant `6 A`.

`isComponentBounded_of_envelope` puts the last two tools together.

## Main results

* `IsComponentBounded.add`, `IsComponentBounded.sub`, `IsComponentBounded.neg`,
  `IsComponentBounded.const_mul`, `IsComponentBounded.sum`, `IsComponentBounded.zero`,
  `IsComponentBounded.mono`, `IsComponentBounded.congr`, `IsComponentBounded.nonneg`: the algebra
  of the bound (all functions, all `ν`, `i` and bounds).
* `holder_of_abs_sub_le`: the Hölder seminorm from a two-point bound, with the constant `Gᵢ L`
  (all functions on the quadrant).
* `holderWeight_bounds`: the bounds of `ψᵢ` and of its gradient off the origin (the three
  weights).
* `abs_mul_holderWeight_sub_le_of_rpow_bounds`: the homogeneous `C¹` criterion, with the constant
  `36 A` (all functions differentiable on the quadrant with the two bounds).
* `envelopeExponent`, `componentEnvelope` (definitions): the exponents `eᵢ` and the envelope.
* `componentEnvelope_mul_le`: the envelope times the decaying weight and times the growing weight
  of the component is at most `6` on the quadrant (all `ν ≥ 2`).
* `isComponentBounded_of_envelope`: `|f| ≤ A · componentEnvelope ν i` and the two-point bound
  with the constant `L` make `f` bounded by `6 A + Gᵢ L` in `Xᵢ` (all functions, all `ν ≥ 2`).
* `growWeight_nonneg`, `componentDecayWeight_nonneg`, `componentGrowWeight_nonneg`,
  `holderGapBound_nonneg`: the signs of the weights and of `Gᵢ`.

## Relations

`IsComponentBounded`, `componentDecayWeight` and `componentGrowWeight` are defined in
`InnerComparisons.lean`. The weights are those of
`BoussinesqBlowup/Boundary/Interfaces/Weights.lean`, and the modified weights of `ξ` those of
`Interfaces/Statements.lean`. The bound `gᵢ(h) |h|^{1/2} ≤ Gᵢ` is `holderGap_mul_sqrt_norm_le`
(`BoussinesqBlowup/Boundary/Stability/HolderLargeDistance.lean`). The bounds of the sums of
powers of `|x|` are `PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le`,
`PDE.Analysis.Radial.norm_fderiv_sum_mul_norm_rpow_le` and their forms for `|x| ≥ 1`, of
PDEAtlas, as is `HolderSpace.norm_sub_le_of_rpow_bounds`.

The criteria of the later modules are proved from `isComponentBounded_of_envelope`:
`IsNearBound.isComponentBounded` (`NearBounds.lean`), `isComponentBounded_far_of_pointBounds` and
`isComponentBounded_far_of_holder` (`ResidualFarCriteria.lean`),
`isComponentBounded_of_pointBounds` and `isComponentBounded_two_of_pointBounds`
(`ResidualTail.lean`). `CouplingTailHessian.lean`, `ResidualFarCriteria.lean` and
`ResidualTail.lean` use `abs_mul_holderWeight_sub_le_of_rpow_bounds`. The algebra is used where
a comparison is put together from its parts, for example in `ResidualEstimate.lean`,
`CouplingEstimate.lean`, `FiniteRankEstimate.lean` and `StrainForcingComparison.lean`.
`holderWeight_bounds` and `envelopeExponent` are used in `NearBounds.lean` and in several of the
modules `Residual*`, `Coupling*` and `FiniteRank*`; `componentEnvelope` in `NearBounds.lean`,
`ResidualFarCriteria.lean` and `ResidualTail.lean`. `ComponentEnvelope.lean` and `AxisBounds.lean`
draw further consequences of a bound in `Xᵢ`. No other module uses `holder_of_abs_sub_le` or
`componentEnvelope_mul_le`.

`Boussinesq.BoundaryBlowup.holderWeight_bounds`
(`BoussinesqBlowup/Boundary/Analysis/WeightPowerBounds.lean`) is a different statement with the
same last name: two-sided bounds of the values of `ψ₁` and `ψ₂`, without the gradient.

## What stays open

Nothing in this module. The criteria are sufficient conditions: the pointwise bounds of a term
and of its gradient are proved in the modules that use them.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.74)-(6.76), Section 6.4.5 and
  Appendix C.1.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-! ### The weights -/

/-- The growing weights are nonnegative. -/
theorem growWeight_nonneg (i : Fin 3) (x : ℝ^2) : 0 ≤ growWeight i x :=
  (decayWeight_nonneg i x).trans (decayWeight_le_growWeight i x)

/-- The decaying weights of the components of `E_{4,m}` are nonnegative. -/
theorem componentDecayWeight_nonneg (ν : ℝ) (i : Fin 3) (x : ℝ^2) :
    0 ≤ componentDecayWeight ν i x := by
  fin_cases i
  · exact decayWeight_nonneg 0 x
  · exact decayWeight_nonneg 1 x
  · simp only [componentDecayWeight, Fin.reduceFinMk, Matrix.cons_val, modifiedDecayWeight]
    split_ifs
    · exact decayWeight_nonneg 2 x
    · exact mul_nonneg (by norm_num [decayCoeff]) (Real.rpow_nonneg (norm_nonneg _) _)

/-- The growing weights of the components of `E_{4,m}` are nonnegative. -/
theorem componentGrowWeight_nonneg (ν : ℝ) (i : Fin 3) (x : ℝ^2) :
    0 ≤ componentGrowWeight ν i x := by
  fin_cases i
  · exact growWeight_nonneg 0 x
  · exact growWeight_nonneg 1 x
  · simp only [componentGrowWeight, Fin.reduceFinMk, Matrix.cons_val, modifiedGrowWeight]
    split_ifs
    · exact growWeight_nonneg 2 x
    · exact mul_nonneg (by norm_num [growCoeff]) (Real.rpow_nonneg (norm_nonneg _) _)

/-! ### Algebra -/

namespace IsComponentBounded

variable {ν : ℝ} {i : Fin 3} {f g : ℝ^2 → ℝ} {K L : ℝ}

/-- A bound in `Xᵢ` is nonnegative. -/
theorem nonneg (h : IsComponentBounded ν i f K) : 0 ≤ K := by
  have hx : (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 : ℝ^2) ∈ quadrant := by
    constructor <;> simp
  exact (mul_nonneg (abs_nonneg _) (componentDecayWeight_nonneg ν i _)).trans (h.decay _ hx)

/-- The bound depends only on the values on the open quadrant. -/
theorem congr (h : IsComponentBounded ν i f K) (hfg : EqOn f g quadrant) :
    IsComponentBounded ν i g K where
  decay x hx := by rw [← hfg hx]; exact h.decay x hx
  grow x hx := by rw [← hfg hx]; exact h.grow x hx
  holder x hx z hz hxz := by rw [← hfg hx, ← hfg hz]; exact h.holder x hx z hz hxz

/-- Monotonicity in the bound. -/
theorem mono (h : IsComponentBounded ν i f K) (hKL : K ≤ L) : IsComponentBounded ν i f L where
  decay x hx := (h.decay x hx).trans hKL
  grow x hx := (h.grow x hx).trans hKL
  holder x hx z hz hxz := (h.holder x hx z hz hxz).trans hKL

/-- The zero function is bounded by every `K ≥ 0`. -/
theorem zero (hK : 0 ≤ K) : IsComponentBounded ν i (fun _ ↦ 0) K where
  decay x _ := by simpa using hK
  grow x _ := by simpa using hK
  holder x _ z _ _ := by simpa using hK

/-- The triangle inequality: if `f` is bounded by `K` and `g` by `L` in `Xᵢ`, then `f + g` is
bounded by `K + L`. -/
theorem add (hf : IsComponentBounded ν i f K) (hg : IsComponentBounded ν i g L) :
    IsComponentBounded ν i (fun x ↦ f x + g x) (K + L) where
  decay x hx := by
    have hw := componentDecayWeight_nonneg ν i x
    calc |f x + g x| * componentDecayWeight ν i x ≤
          (|f x| + |g x|) * componentDecayWeight ν i x :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
      _ = |f x| * componentDecayWeight ν i x + |g x| * componentDecayWeight ν i x := by ring
      _ ≤ K + L := add_le_add (hf.decay x hx) (hg.decay x hx)
  grow x hx := by
    have hw := componentGrowWeight_nonneg ν i x
    calc |f x + g x| * componentGrowWeight ν i x ≤
          (|f x| + |g x|) * componentGrowWeight ν i x :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
      _ = |f x| * componentGrowWeight ν i x + |g x| * componentGrowWeight ν i x := by ring
      _ ≤ K + L := add_le_add (hf.grow x hx) (hg.grow x hx)
  holder x hx z hz hxz := by
    have hw := holderGap_nonneg i (x - z)
    have e : (f x + g x) * holderWeight i x - (f z + g z) * holderWeight i z =
        (f x * holderWeight i x - f z * holderWeight i z) +
          (g x * holderWeight i x - g z * holderWeight i z) := by ring
    rw [e]
    calc _ ≤ (|f x * holderWeight i x - f z * holderWeight i z| +
          |g x * holderWeight i x - g z * holderWeight i z|) * holderGap i (x - z) :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
      _ = _ := by ring
      _ ≤ K + L := add_le_add (hf.holder x hx z hz hxz) (hg.holder x hx z hz hxz)

/-- Scalar multiples: `a f` is bounded by `|a| K`. -/
theorem const_mul (hf : IsComponentBounded ν i f K) (a : ℝ) :
    IsComponentBounded ν i (fun x ↦ a * f x) (|a| * K) where
  decay x hx := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.decay x hx) (abs_nonneg a)
  grow x hx := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.grow x hx) (abs_nonneg a)
  holder x hx z hz hxz := by
    have e : a * f x * holderWeight i x - a * f z * holderWeight i z =
        a * (f x * holderWeight i x - f z * holderWeight i z) := by ring
    rw [e, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.holder x hx z hz hxz) (abs_nonneg a)

/-- Negation: `-f` has the bound of `f`. -/
theorem neg (hf : IsComponentBounded ν i f K) : IsComponentBounded ν i (fun x ↦ -f x) K := by
  have h := hf.const_mul (-1)
  simp only [abs_neg, abs_one, one_mul, neg_mul] at h
  exact h

/-- Differences: `f - g` is bounded by `K + L`. -/
theorem sub (hf : IsComponentBounded ν i f K) (hg : IsComponentBounded ν i g L) :
    IsComponentBounded ν i (fun x ↦ f x - g x) (K + L) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Finite sums: a sum of functions with nonnegative bounds `B j` is bounded by the sum of the
`B j`. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ^2 → ℝ} {B : ι → ℝ}
    (h : ∀ j ∈ s, IsComponentBounded ν i (F j) (B j)) (hB : ∀ j ∈ s, 0 ≤ B j) :
    IsComponentBounded ν i (fun x ↦ ∑ j ∈ s, F j x) (∑ j ∈ s, B j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (ν := ν) (i := i) le_rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hB j (Finset.mem_insert_of_mem hj)))

end IsComponentBounded

/-! ### The Hölder seminorm -/

/-- **The Hölder seminorm from a two-point bound**: if `|f ψᵢ (x) - f ψᵢ (z)| ≤ L |x - z|^{1/2}`
on the quadrant, the seminorm with the gap weight `gᵢ` is at most `Gᵢ L`, `Gᵢ = gᵢ(0, 1)`
(`holderGap_mul_sqrt_norm_le`). It turns the two-point bounds of the comparisons into the Hölder
part of the norm `Xᵢ`. -/
theorem holder_of_abs_sub_le {i : Fin 3} {f : ℝ^2 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ quadrant, ∀ z ∈ quadrant,
      |f x * holderWeight i x - f z * holderWeight i z| ≤ L * ‖x - z‖ ^ (1 / 2 : ℝ))
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) :
    |f x * holderWeight i x - f z * holderWeight i z| * holderGap i (x - z) ≤
      holderGapBound i * L := by
  have hg := holderGap_mul_sqrt_norm_le i (x - z)
  have hg0 := holderGap_nonneg i (x - z)
  have h' := h x hx z hz
  rw [← Real.sqrt_eq_rpow] at h'
  calc _ ≤ L * √‖x - z‖ * holderGap i (x - z) := mul_le_mul_of_nonneg_right h' hg0
    _ = L * (holderGap i (x - z) * √‖x - z‖) := by ring
    _ ≤ L * holderGapBound i := mul_le_mul_of_nonneg_left hg hL
    _ = holderGapBound i * L := mul_comm _ _

/-- The constant `Gᵢ = gᵢ(0, 1)` of the gap weights is nonnegative. -/
theorem holderGapBound_nonneg (i : Fin 3) : 0 ≤ holderGapBound i :=
  holderGap_nonneg i _

/-- The Hölder weights as radial power sums. -/
private theorem holderWeight_eq_sum (i : Fin 3) :
    holderWeight i = fun y : ℝ^2 ↦ ∑ k ∈ Finset.univ,
      (holderWeightCoeff i k : ℝ) * ‖y‖ ^ (holderWeightExponent i k : ℝ) := rfl

/-- **The Hölder weights near and far**: `ψᵢ` is differentiable off the origin with
`ψᵢ ≤ 3 (|x|^{-5/2} + |x|^{1/6})` and `|Dψᵢ| ≤ 3 (|x|^{-7/2} + |x|^{-5/6})`. The criteria for the
Hölder part of `Xᵢ` use these bounds. Proof: `ψᵢ = ∑ₖ cₖ |x|^{eₖ}` is a sum of four powers with
exponents in `[-5/2, 1/6]`, `∑ₖ |cₖ| ≤ 3` and `∑ₖ |cₖ| |eₖ| ≤ 3`; the cases `|x| ≤ 1` and
`|x| ≥ 1` are treated separately. -/
theorem holderWeight_bounds (i : Fin 3) {x : ℝ^2} (hx : x ≠ 0) :
    DifferentiableAt ℝ (holderWeight i) x ∧
      holderWeight i x ≤ 3 * (‖x‖ ^ (-(5 / 2) : ℝ) + ‖x‖ ^ (1 / 6 : ℝ)) ∧
      ‖fderiv ℝ (holderWeight i) x‖ ≤ 3 * (‖x‖ ^ (-(7 / 2) : ℝ) + ‖x‖ ^ (-(5 / 6) : ℝ)) := by
  set c : Fin 4 → ℝ := fun k ↦ (holderWeightCoeff i k : ℝ)
  set e : Fin 4 → ℝ := fun k ↦ (holderWeightExponent i k : ℝ)
  have hψ : holderWeight i = fun y : ℝ^2 ↦ ∑ k ∈ Finset.univ, c k * ‖y‖ ^ e k :=
    holderWeight_eq_sum i
  -- the exponents lie in `[-5/2, 1/6]`; the sums of `|cₖ|` and of `|cₖ| |eₖ|` are at most `3`
  have hlow : ∀ k ∈ (Finset.univ : Finset (Fin 4)), -(5 / 2 : ℝ) ≤ e k := by
    intro k _; fin_cases i <;> fin_cases k <;> norm_num [e, holderWeightExponent]
  have hup : ∀ k ∈ (Finset.univ : Finset (Fin 4)), e k ≤ 1 / 6 := by
    intro k _; fin_cases i <;> fin_cases k <;> norm_num [e, holderWeightExponent]
  have hc : ∑ k ∈ (Finset.univ : Finset (Fin 4)), |c k| ≤ 3 := by
    fin_cases i <;>
      norm_num [c, holderWeightCoeff, Fin.sum_univ_four, abs_of_nonneg]
  have hce : ∑ k ∈ (Finset.univ : Finset (Fin 4)), |c k| * |e k| ≤ 3 := by
    fin_cases i <;>
      norm_num [c, e, holderWeightCoeff, holderWeightExponent, Fin.sum_univ_four, abs_of_nonneg,
        abs_of_nonpos]
  have hc' : ∑ k ∈ (Finset.univ : Finset (Fin 4)), |c k| * (1 : ℝ) ^ (e k + 5 / 2) ≤ 3 := by
    simpa only [Real.one_rpow, mul_one] using hc
  have hce' : ∑ k ∈ (Finset.univ : Finset (Fin 4)), |c k| * |e k| * (1 : ℝ) ^ (e k + 5 / 2) ≤
      3 := by
    simpa only [Real.one_rpow, mul_one] using hce
  have hp1 : 0 ≤ ‖x‖ ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hp2 : 0 ≤ ‖x‖ ^ (1 / 6 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hp3 : 0 ≤ ‖x‖ ^ (-(7 / 2) : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hp4 : 0 ≤ ‖x‖ ^ (-(5 / 6) : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨by rw [hψ]; exact (PDE.Analysis.Radial.hasFDerivAt_sum_mul_norm_rpow _ c e
    hx).differentiableAt, ?_, ?_⟩
  -- the value: for `|x| ≤ 1` the power `|x|^{-5/2}` dominates, for `|x| ≥ 1` the power `|x|^{1/6}`
  · rw [hψ]
    refine (le_abs_self _).trans ?_
    rcases le_total ‖x‖ 1 with h1 | h1
    · have h := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le Finset.univ c e hlow hx h1
      calc _ ≤ _ := h
        _ ≤ 3 * ‖x‖ ^ (-(5 / 2) : ℝ) := mul_le_mul_of_nonneg_right hc' hp1
        _ ≤ _ := by nlinarith
    · have h := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le_of_one_le Finset.univ c e hup h1
      calc _ ≤ _ := h
        _ ≤ 3 * ‖x‖ ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_right hc hp2
        _ ≤ _ := by nlinarith
  -- the gradient, in the same two cases, with the exponents lowered by one
  · rw [hψ]
    rcases le_total ‖x‖ 1 with h1 | h1
    · have h := PDE.Analysis.Radial.norm_fderiv_sum_mul_norm_rpow_le Finset.univ c e hlow hx h1
      have e1 : (-(5 / 2 : ℝ) - 1) = -(7 / 2) := by norm_num
      rw [e1] at h
      calc _ ≤ _ := h
        _ ≤ 3 * ‖x‖ ^ (-(7 / 2) : ℝ) := mul_le_mul_of_nonneg_right hce' hp3
        _ ≤ _ := by nlinarith
    · have h := PDE.Analysis.Radial.norm_fderiv_sum_mul_norm_rpow_le_of_one_le Finset.univ c e hup
        h1
      have e1 : (1 / 6 - 1 : ℝ) = -(5 / 6) := by norm_num
      rw [e1] at h
      calc _ ≤ _ := h
        _ ≤ 3 * ‖x‖ ^ (-(5 / 6) : ℝ) := mul_le_mul_of_nonneg_right hce hp4
        _ ≤ _ := by nlinarith

/-- The powers in the homogeneous criterion: for `r > 0`,
`min(r³, r^{1/3}) (r^{-5/2} + r^{1/6}) ≤ 2 r^{1/2}`,
`min(r³, r^{1/3}) (r^{-7/2} + r^{-5/6}) ≤ 2 r^{-1/2}` and
`(r^{-5/2} + r^{1/6}) min(r², r^{-2/3}) ≤ 2 r^{-1/2}`. -/
private theorem homogeneous_powers {r : ℝ} (hr : 0 < r) :
    min (r ^ (3 : ℝ)) (r ^ (1 / 3 : ℝ)) * (r ^ (-(5 / 2) : ℝ) + r ^ (1 / 6 : ℝ)) ≤
        2 * r ^ (1 / 2 : ℝ) ∧
      min (r ^ (3 : ℝ)) (r ^ (1 / 3 : ℝ)) * (r ^ (-(7 / 2) : ℝ) + r ^ (-(5 / 6) : ℝ)) ≤
        2 * r ^ (-(1 / 2) : ℝ) ∧
      (r ^ (-(5 / 2) : ℝ) + r ^ (1 / 6 : ℝ)) * min (r ^ (2 : ℝ)) (r ^ (-(2 / 3) : ℝ)) ≤
        2 * r ^ (-(1 / 2) : ℝ) := by
  have hm3 : 0 ≤ min (r ^ (3 : ℝ)) (r ^ (1 / 3 : ℝ)) :=
    le_min (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _)
  have hm2 : 0 ≤ min (r ^ (2 : ℝ)) (r ^ (-(2 / 3) : ℝ)) :=
    le_min (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _)
  have hs1 : 0 ≤ r ^ (-(5 / 2) : ℝ) + r ^ (1 / 6 : ℝ) := by positivity
  have hs2 : 0 ≤ r ^ (-(7 / 2) : ℝ) + r ^ (-(5 / 6) : ℝ) := by positivity
  have pw : ∀ a b : ℝ, r ^ a * r ^ b = r ^ (a + b) := fun a b ↦ (Real.rpow_add hr a b).symm
  -- for `r ≤ 1` use the first entry of each minimum, for `r ≥ 1` the second one
  rcases le_total r 1 with h1 | h1
  · have lo : ∀ a b : ℝ, a ≤ b → r ^ b ≤ r ^ a := fun a b hab ↦
      Real.rpow_le_rpow_of_exponent_ge hr h1 hab
    refine ⟨?_, ?_, ?_⟩
    · calc _ ≤ r ^ (3 : ℝ) * (r ^ (-(5 / 2) : ℝ) + r ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hs1
        _ = r ^ (1 / 2 : ℝ) + r ^ (19 / 6 : ℝ) := by
            rw [mul_add, pw, pw]; norm_num
        _ ≤ _ := by linarith [lo (1 / 2) (19 / 6) (by norm_num)]
    · calc _ ≤ r ^ (3 : ℝ) * (r ^ (-(7 / 2) : ℝ) + r ^ (-(5 / 6) : ℝ)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hs2
        _ = r ^ (-(1 / 2) : ℝ) + r ^ (13 / 6 : ℝ) := by
            rw [mul_add, pw, pw]; norm_num
        _ ≤ _ := by linarith [lo (-(1 / 2)) (13 / 6) (by norm_num)]
    · calc _ ≤ (r ^ (-(5 / 2) : ℝ) + r ^ (1 / 6 : ℝ)) * r ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hs1
        _ = r ^ (-(1 / 2) : ℝ) + r ^ (13 / 6 : ℝ) := by
            rw [add_mul, pw, pw]; norm_num
        _ ≤ _ := by linarith [lo (-(1 / 2)) (13 / 6) (by norm_num)]
  · have hi : ∀ a b : ℝ, a ≤ b → r ^ a ≤ r ^ b := fun a b hab ↦
      Real.rpow_le_rpow_of_exponent_le h1 hab
    refine ⟨?_, ?_, ?_⟩
    · calc _ ≤ r ^ (1 / 3 : ℝ) * (r ^ (-(5 / 2) : ℝ) + r ^ (1 / 6 : ℝ)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hs1
        _ = r ^ (-(13 / 6) : ℝ) + r ^ (1 / 2 : ℝ) := by
            rw [mul_add, pw, pw]; norm_num
        _ ≤ _ := by linarith [hi (-(13 / 6)) (1 / 2) (by norm_num)]
    · calc _ ≤ r ^ (1 / 3 : ℝ) * (r ^ (-(7 / 2) : ℝ) + r ^ (-(5 / 6) : ℝ)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hs2
        _ = r ^ (-(19 / 6) : ℝ) + r ^ (-(1 / 2) : ℝ) := by
            rw [mul_add, pw, pw]; norm_num
        _ ≤ _ := by linarith [hi (-(19 / 6)) (-(1 / 2)) (by norm_num)]
    · calc _ ≤ (r ^ (-(5 / 2) : ℝ) + r ^ (1 / 6 : ℝ)) * r ^ (-(2 / 3) : ℝ) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hs1
        _ = r ^ (-(19 / 6) : ℝ) + r ^ (-(1 / 2) : ℝ) := by
            rw [add_mul, pw, pw]; norm_num
        _ ≤ _ := by linarith [hi (-(19 / 6)) (-(1 / 2)) (by norm_num)]

/-- **The homogeneous `C¹` criterion for the Hölder seminorm** (Part I, the footnote of
Section 6.4.5): if `f` is differentiable on the quadrant with `|f| ≤ A min(|x|³, |x|^{1/3})` and
`|Df| ≤ A min(|x|², |x|^{-2/3})`, then `|f ψᵢ (x) - f ψᵢ (z)| ≤ 36 A |x - z|^{1/2}` on the
quadrant: near the origin `f ψᵢ` vanishes like `|x|^{1/2}` with gradient `O(|x|^{-1/2})`, far from
it `f ψᵢ` grows at most like `|x|^{1/2}` with gradient `O(|x|^{-1/2})`. The later modules use it
for the terms of the comparisons that have these bounds. Proof: `|f ψᵢ| ≤ 6 A |x|^{1/2}` and
`|D(f ψᵢ)| ≤ 12 A |x|^{-1/2}` by `holderWeight_bounds`, then
`HolderSpace.norm_sub_le_of_rpow_bounds` on the convex quadrant. -/
theorem abs_mul_holderWeight_sub_le_of_rpow_bounds (i : Fin 3) {f : ℝ^2 → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hd : ∀ y ∈ quadrant, DifferentiableAt ℝ f y)
    (hf : ∀ y ∈ quadrant, |f y| ≤ A * min (‖y‖ ^ (3 : ℝ)) (‖y‖ ^ (1 / 3 : ℝ)))
    (hf' : ∀ y ∈ quadrant, ‖fderiv ℝ f y‖ ≤ A * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (-(2 / 3) : ℝ)))
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) :
    |f x * holderWeight i x - f z * holderWeight i z| ≤ 36 * A * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  set H : ℝ^2 → ℝ := fun y ↦ f y * holderWeight i y with hH
  have hne : ∀ y ∈ quadrant, y ≠ 0 := fun y hy h0 ↦ by
    have := hy.1; rw [h0] at this; simp at this
  have hHd : ∀ y ∈ quadrant, HasFDerivAt H
      (f y • fderiv ℝ (holderWeight i) y + holderWeight i y • fderiv ℝ f y) y := fun y hy ↦
    (hd y hy).hasFDerivAt.mul (holderWeight_bounds i (hne y hy)).1.hasFDerivAt
  -- the value bound `|f ψᵢ| ≤ 6 A |y|^{1/2}`
  have hval : ∀ y ∈ quadrant, ‖H y‖ ≤ 6 * A * ‖y‖ ^ (1 / 2 : ℝ) := by
    intro y hy
    obtain ⟨-, hψ, -⟩ := holderWeight_bounds i (hne y hy)
    have hr : 0 < ‖y‖ := norm_pos_iff.2 (hne y hy)
    have hp := (homogeneous_powers hr).1
    have hψ0 : 0 ≤ holderWeight i y := (holderWeight_pos i (hne y hy)).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hψ0]
    calc |f y| * holderWeight i y ≤
          (A * min (‖y‖ ^ (3 : ℝ)) (‖y‖ ^ (1 / 3 : ℝ))) *
            (3 * (‖y‖ ^ (-(5 / 2) : ℝ) + ‖y‖ ^ (1 / 6 : ℝ))) :=
          mul_le_mul (hf y hy) hψ hψ0 (by positivity)
      _ = 3 * A * (min (‖y‖ ^ (3 : ℝ)) (‖y‖ ^ (1 / 3 : ℝ)) *
            (‖y‖ ^ (-(5 / 2) : ℝ) + ‖y‖ ^ (1 / 6 : ℝ))) := by ring
      _ ≤ 3 * A * (2 * ‖y‖ ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 6 * A * ‖y‖ ^ (1 / 2 : ℝ) := by ring
  -- the gradient bound `|D(f ψᵢ)| ≤ 12 A |y|^{-1/2}`, by the product rule
  have hder : ∀ y ∈ quadrant, y ≠ 0 → ‖fderiv ℝ H y‖ ≤ 12 * A * ‖y‖ ^ ((1 / 2 : ℝ) - 1) := by
    intro y hy _
    obtain ⟨-, hψ, hψ'⟩ := holderWeight_bounds i (hne y hy)
    have hr : 0 < ‖y‖ := norm_pos_iff.2 (hne y hy)
    obtain ⟨-, hp2, hp3⟩ := homogeneous_powers hr
    have hψ0 : 0 ≤ holderWeight i y := (holderWeight_pos i (hne y hy)).le
    have hm3 : 0 ≤ min (‖y‖ ^ (3 : ℝ)) (‖y‖ ^ (1 / 3 : ℝ)) :=
      le_min (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _)
    rw [(hHd y hy).fderiv, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
    calc ‖f y • fderiv ℝ (holderWeight i) y + holderWeight i y • fderiv ℝ f y‖ ≤
          |f y| * ‖fderiv ℝ (holderWeight i) y‖ + holderWeight i y * ‖fderiv ℝ f y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hψ0]
      _ ≤ (A * min (‖y‖ ^ (3 : ℝ)) (‖y‖ ^ (1 / 3 : ℝ))) *
            (3 * (‖y‖ ^ (-(7 / 2) : ℝ) + ‖y‖ ^ (-(5 / 6) : ℝ))) +
          (3 * (‖y‖ ^ (-(5 / 2) : ℝ) + ‖y‖ ^ (1 / 6 : ℝ))) *
            (A * min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (-(2 / 3) : ℝ))) := by
          gcongr
          · exact hf y hy
          · exact hf' y hy
      _ = 3 * A * (min (‖y‖ ^ (3 : ℝ)) (‖y‖ ^ (1 / 3 : ℝ)) *
            (‖y‖ ^ (-(7 / 2) : ℝ) + ‖y‖ ^ (-(5 / 6) : ℝ))) +
          3 * A * ((‖y‖ ^ (-(5 / 2) : ℝ) + ‖y‖ ^ (1 / 6 : ℝ)) *
            min (‖y‖ ^ (2 : ℝ)) (‖y‖ ^ (-(2 / 3) : ℝ))) := by ring
      _ ≤ 3 * A * (2 * ‖y‖ ^ (-(1 / 2) : ℝ)) + 3 * A * (2 * ‖y‖ ^ (-(1 / 2) : ℝ)) := by
          gcongr
      _ = 12 * A * ‖y‖ ^ (-(1 / 2) : ℝ) := by ring
  -- a function with these two bounds on the convex quadrant is `1/2`-Hölder
  have h := HolderSpace.norm_sub_le_of_rpow_bounds convex_quadrant (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (fun y hy ↦ (hHd y hy).differentiableAt) hval hder hx hz
  have h3 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  have hpow : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_eq_abs] at h
  calc _ ≤ _ := h
    _ ≤ (2 * 2 * (6 * A) + 12 * A) * ‖x - z‖ ^ (1 / 2 : ℝ) := by gcongr
    _ = 36 * A * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring

/-! ### The sup norms -/

/-- The far decay exponents `eᵢ = (1/7, α_{g,n}, α_{g,n})` of the envelope: the growing weight
`φ_{g,i}` grows like `|x|^{1/7}` (`i = 0`, with `|x|^{1/16}`) and `|x|^{α_{g,n}}`. -/
def envelopeExponent : Fin 3 → ℝ :=
  ![1 / 7, growExponent, growExponent]

/-- **The envelope of the sup norms of `Xᵢ`**: the minimum of `x₀^{1/2} min(|x|^{5/2}, 1)`,
against the part `|x₀|^{-1/2} (…)` of the weights singular at the axis, and
`min(|x|^{1/4}, |x|^{-eᵢ})`, against the remaining radial part; for `ξ` beyond `|x| = ν/2`, where
the modified weights `φ_{3,m}`, `φ_{g,3,m}` of (6.74) are not singular at the axis,
`|x|^{-α_{g,n}}`. -/
def componentEnvelope (ν : ℝ) (i : Fin 3) (x : ℝ^2) : ℝ :=
  if i = 2 ∧ ν / 2 ≤ ‖x‖ then ‖x‖ ^ (-(growExponent : ℝ))
  else min (x 0 ^ (1 / 2 : ℝ) * min (‖x‖ ^ (5 / 2 : ℝ)) 1)
    (min (‖x‖ ^ (1 / 4 : ℝ)) (‖x‖ ^ (-envelopeExponent i)))

/-- The three power sums of the growing weight `φ_{g,i} = |x₀|^{-1/2} S₁ + S₂ + S₃` near the
origin, `S₁ ≤ 2 |x|^{-5/2}`, `S₂, S₃ ≤ 2 |x|^{-1/4}`, and far from it, `S₁ ≤ 2`,
`S₂ ≤ 2 |x|^{1/7}`, `S₃ ≤ 2 |x|^{bᵢ}` with `b = (1/16, α_{g,n}, α_{g,n})`. -/
private theorem growWeight_le (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    (‖x‖ ≤ 1 → growWeight i x ≤ x 0 ^ (-(1 / 2) : ℝ) * (2 * ‖x‖ ^ (-(5 / 2) : ℝ)) +
        4 * ‖x‖ ^ (-(1 / 4) : ℝ)) ∧
      (1 ≤ ‖x‖ → growWeight i x ≤ x 0 ^ (-(1 / 2) : ℝ) * 2 + 2 * ‖x‖ ^ (1 / 7 : ℝ) +
        2 * ‖x‖ ^ ((![1 / 16, (growExponent : ℝ), (growExponent : ℝ)] : Fin 3 → ℝ) i)) := by
  have hx0 : 0 < x 0 := hx.1
  have hne : x ≠ 0 := fun h ↦ by rw [h] at hx0; simp at hx0
  set c₁ : Fin 3 → ℝ := fun k ↦ (decayCoeff i (Fin.castLE (by norm_num) k) : ℝ)
  set e₁ : Fin 3 → ℝ := fun k ↦ (decayExponent i (Fin.castLE (by norm_num) k) : ℝ)
  set c₂ : Fin 2 → ℝ := fun k ↦ (decayCoeff i (Fin.natAdd 3 k) : ℝ)
  set e₂ : Fin 2 → ℝ := fun k ↦ (decayExponent i (Fin.natAdd 3 k) : ℝ)
  set c₃ : Fin 2 → ℝ := fun k ↦ (growCoeff i k : ℝ)
  set e₃ : Fin 2 → ℝ := fun k ↦ (growWeightExponent i k : ℝ)
  -- the weight is `|x₀|^{-1/2} S₁ + S₂ + S₃` with three sums of powers of `|x|`
  have hw : growWeight i x = |x 0| ^ (-(1 / 2) : ℝ) * ∑ k ∈ Finset.univ, c₁ k * ‖x‖ ^ e₁ k +
      ∑ k ∈ Finset.univ, c₂ k * ‖x‖ ^ e₂ k + ∑ k ∈ Finset.univ, c₃ k * ‖x‖ ^ e₃ k := rfl
  rw [hw, abs_of_pos hx0]
  have hq : 0 ≤ x 0 ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
  have hs₁ : ∑ k ∈ (Finset.univ : Finset (Fin 3)), |c₁ k| ≤ 2 := by
    fin_cases i <;> norm_num [c₁, decayCoeff, Fin.sum_univ_three, abs_of_nonneg]
  have hs₂ : ∑ k ∈ (Finset.univ : Finset (Fin 2)), |c₂ k| ≤ 2 := by
    fin_cases i <;> norm_num [c₂, decayCoeff, Fin.sum_univ_two, abs_of_nonneg]
  have hs₃ : ∑ k ∈ (Finset.univ : Finset (Fin 2)), |c₃ k| ≤ 2 := by
    fin_cases i <;> norm_num [c₃, growCoeff, Fin.sum_univ_two, abs_of_nonneg]
  have one_rpow_sum : ∀ {n : ℕ} (c e : Fin n → ℝ) (a : ℝ),
      ∑ k ∈ (Finset.univ : Finset (Fin n)), |c k| * (1 : ℝ) ^ (e k + a) =
        ∑ k ∈ (Finset.univ : Finset (Fin n)), |c k| := fun c e a ↦ by
    simp only [Real.one_rpow, mul_one]
  constructor
  -- near the origin each sum is at most its total coefficient times its most singular power
  · intro h1
    have h₁ := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le Finset.univ c₁ e₁ (a := 5 / 2)
      (fun k _ ↦ by fin_cases i <;> fin_cases k <;> norm_num [e₁, decayExponent]) hne h1
    have h₂ := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le Finset.univ c₂ e₂ (a := 1 / 4)
      (fun k _ ↦ by fin_cases i <;> fin_cases k <;> norm_num [e₂, decayExponent]) hne h1
    have h₃ := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le Finset.univ c₃ e₃ (a := 1 / 4)
      (fun k _ ↦ by
        fin_cases i <;> fin_cases k <;> norm_num [e₃, growWeightExponent, growExponent]) hne h1
    rw [one_rpow_sum] at h₁ h₂ h₃
    have p1 : 0 ≤ ‖x‖ ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have p2 : 0 ≤ ‖x‖ ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have k₁ := (le_abs_self _).trans (h₁.trans (mul_le_mul_of_nonneg_right hs₁ p1))
    have k₂ := (le_abs_self _).trans (h₂.trans (mul_le_mul_of_nonneg_right hs₂ p2))
    have k₃ := (le_abs_self _).trans (h₃.trans (mul_le_mul_of_nonneg_right hs₃ p2))
    have := mul_le_mul_of_nonneg_left k₁ hq
    linarith
  -- far from the origin each sum is at most its total coefficient times its largest power
  · intro h1
    have h₁ := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le_of_one_le Finset.univ c₁ e₁ (b := 0)
      (fun k _ ↦ by fin_cases i <;> fin_cases k <;> norm_num [e₁, decayExponent]) h1
    have h₂ := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le_of_one_le Finset.univ c₂ e₂
      (b := 1 / 7) (fun k _ ↦ by fin_cases i <;> fin_cases k <;> norm_num [e₂, decayExponent]) h1
    have h₃ := PDE.Analysis.Radial.abs_sum_mul_norm_rpow_le_of_one_le Finset.univ c₃ e₃
      (b := (![1 / 16, (growExponent : ℝ), (growExponent : ℝ)] : Fin 3 → ℝ) i)
      (fun k _ ↦ by
        fin_cases i <;> fin_cases k <;> norm_num [e₃, growWeightExponent, growExponent]) h1
    rw [Real.rpow_zero, mul_one] at h₁
    have p2 : 0 ≤ ‖x‖ ^ (1 / 7 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have p3 : 0 ≤ ‖x‖ ^ ((![1 / 16, (growExponent : ℝ), (growExponent : ℝ)] : Fin 3 → ℝ) i) :=
      Real.rpow_nonneg (norm_nonneg _) _
    have k₁ := (le_abs_self _).trans (h₁.trans hs₁)
    have k₂ := (le_abs_self _).trans (h₂.trans (mul_le_mul_of_nonneg_right hs₂ p2))
    have k₃ := (le_abs_self _).trans (h₃.trans (mul_le_mul_of_nonneg_right hs₃ p3))
    have := mul_le_mul_of_nonneg_left k₁ hq
    linarith

/-- The standard weights against the envelope: on the quadrant,
`min(x₀^{1/2} min(|x|^{5/2}, 1), min(|x|^{1/4}, |x|^{-eᵢ})) φ_{g,i} ≤ 6`. -/
private theorem envelope_mul_growWeight_le (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    min (x 0 ^ (1 / 2 : ℝ) * min (‖x‖ ^ (5 / 2 : ℝ)) 1)
        (min (‖x‖ ^ (1 / 4 : ℝ)) (‖x‖ ^ (-envelopeExponent i))) * growWeight i x ≤ 6 := by
  have hx0 : 0 < x 0 := hx.1
  have hne : x ≠ 0 := fun h ↦ by rw [h] at hx0; simp at hx0
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hne
  set a := x 0 ^ (1 / 2 : ℝ) * min (‖x‖ ^ (5 / 2 : ℝ)) 1 with ha
  set b := min (‖x‖ ^ (1 / 4 : ℝ)) (‖x‖ ^ (-envelopeExponent i)) with hb
  have ha0 : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hx0.le _)
    (le_min (Real.rpow_nonneg hr.le _) zero_le_one)
  have hb0 : 0 ≤ b := le_min (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _)
  have hma : min a b ≤ a := min_le_left _ _
  have hmb : min a b ≤ b := min_le_right _ _
  have hm0 : 0 ≤ min a b := le_min ha0 hb0
  have hq : 0 ≤ x 0 ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
  have hsq : x 0 ^ (1 / 2 : ℝ) * x 0 ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hx0]; norm_num
  have pw : ∀ p q : ℝ, ‖x‖ ^ p * ‖x‖ ^ q = ‖x‖ ^ (p + q) := fun p q ↦ (Real.rpow_add hr p q).symm
  obtain ⟨hn, hf⟩ := growWeight_le i hx
  rcases le_total ‖x‖ 1 with h1 | h1
  -- near the origin: `x₀^{1/2} |x|^{5/2}` against the singular part, `|x|^{1/4}` against the rest
  · have hgw := hn h1
    have ha' : a ≤ x 0 ^ (1 / 2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg hx0.le _)
    have hb' : b ≤ ‖x‖ ^ (1 / 4 : ℝ) := min_le_left _ _
    have p1 : 0 ≤ ‖x‖ ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hr.le _
    have p2 : 0 ≤ ‖x‖ ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hr.le _
    have e1 : ‖x‖ ^ (5 / 2 : ℝ) * ‖x‖ ^ (-(5 / 2) : ℝ) = 1 := by rw [pw]; norm_num
    have e2 : ‖x‖ ^ (1 / 4 : ℝ) * ‖x‖ ^ (-(1 / 4) : ℝ) = 1 := by rw [pw]; norm_num
    calc min a b * growWeight i x ≤ min a b * (x 0 ^ (-(1 / 2) : ℝ) *
          (2 * ‖x‖ ^ (-(5 / 2) : ℝ)) + 4 * ‖x‖ ^ (-(1 / 4) : ℝ)) :=
          mul_le_mul_of_nonneg_left hgw hm0
      _ = 2 * (min a b * (x 0 ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(5 / 2) : ℝ))) +
          4 * (min a b * ‖x‖ ^ (-(1 / 4) : ℝ)) := by ring
      _ ≤ 2 * (x 0 ^ (1 / 2 : ℝ) * ‖x‖ ^ (5 / 2 : ℝ) *
            (x 0 ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(5 / 2) : ℝ))) +
          4 * (‖x‖ ^ (1 / 4 : ℝ) * ‖x‖ ^ (-(1 / 4) : ℝ)) := by
          gcongr
          · exact hma.trans ha'
          · exact hmb.trans hb'
      _ = 2 * ((x 0 ^ (1 / 2 : ℝ) * x 0 ^ (-(1 / 2) : ℝ)) *
            (‖x‖ ^ (5 / 2 : ℝ) * ‖x‖ ^ (-(5 / 2) : ℝ))) +
          4 * (‖x‖ ^ (1 / 4 : ℝ) * ‖x‖ ^ (-(1 / 4) : ℝ)) := by ring
      _ = 6 := by rw [hsq, e1, e2]; norm_num
  -- far from the origin: `x₀^{1/2}` against the singular part, `|x|^{-eᵢ}` against the rest
  · have hgw := hf h1
    set c := (![1 / 16, (growExponent : ℝ), (growExponent : ℝ)] : Fin 3 → ℝ) i with hc
    have ha' : a ≤ x 0 ^ (1 / 2 : ℝ) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hx0.le _)).trans_eq
        (mul_one _)
    have hb' : b ≤ ‖x‖ ^ (-envelopeExponent i) := min_le_right _ _
    have p7 : 0 ≤ ‖x‖ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hr.le _
    have pc : 0 ≤ ‖x‖ ^ c := Real.rpow_nonneg hr.le _
    have e7 : ‖x‖ ^ (-envelopeExponent i) * ‖x‖ ^ (1 / 7 : ℝ) ≤ 1 := by
      rw [pw]; refine Real.rpow_le_one_of_one_le_of_nonpos h1 ?_
      fin_cases i <;> norm_num [envelopeExponent, growExponent]
    have ec : ‖x‖ ^ (-envelopeExponent i) * ‖x‖ ^ c ≤ 1 := by
      rw [pw]; refine Real.rpow_le_one_of_one_le_of_nonpos h1 ?_
      fin_cases i <;> norm_num [hc, envelopeExponent, growExponent]
    calc min a b * growWeight i x ≤ min a b * (x 0 ^ (-(1 / 2) : ℝ) * 2 +
          2 * ‖x‖ ^ (1 / 7 : ℝ) + 2 * ‖x‖ ^ c) := mul_le_mul_of_nonneg_left hgw hm0
      _ = 2 * (min a b * x 0 ^ (-(1 / 2) : ℝ)) + 2 * (min a b * ‖x‖ ^ (1 / 7 : ℝ)) +
          2 * (min a b * ‖x‖ ^ c) := by ring
      _ ≤ 2 * (x 0 ^ (1 / 2 : ℝ) * x 0 ^ (-(1 / 2) : ℝ)) +
          2 * (‖x‖ ^ (-envelopeExponent i) * ‖x‖ ^ (1 / 7 : ℝ)) +
          2 * (‖x‖ ^ (-envelopeExponent i) * ‖x‖ ^ c) := by
          gcongr
          · exact hma.trans ha'
          · exact hmb.trans hb'
          · exact hmb.trans hb'
      _ ≤ 2 * 1 + 2 * 1 + 2 * 1 := by rw [hsq]; gcongr
      _ = 6 := by norm_num

/-- **The envelope against the weights of `E_{4,m}`**: for `ν ≥ 2`, on the quadrant,
`componentEnvelope ν i · φ ≤ 6` for the decaying and the growing weight of the component `i`. It
is the sup part of the criterion `isComponentBounded_of_envelope`. Proof: for `ξ` beyond
`|x| = ν/2 ≥ 1` the weights are the far weights `p₆₅ |x|^{1/7}`, `p₉₂ |x|^{α_{g,n}}` and the
envelope is `|x|^{-α_{g,n}}`; in the other cases the weights are `φᵢ ≤ φ_{g,i}` and the bound is
that of the growing weight, by its three sums of powers of `|x|` near and far from the origin. -/
theorem componentEnvelope_mul_le {ν : ℝ} (hν : 2 ≤ ν) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ quadrant) :
    componentEnvelope ν i x * componentDecayWeight ν i x ≤ 6 ∧
      componentEnvelope ν i x * componentGrowWeight ν i x ≤ 6 := by
  have hx0 : 0 < x 0 := hx.1
  have hne : x ≠ 0 := fun h ↦ by rw [h] at hx0; simp at hx0
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hne
  have hstd := envelope_mul_growWeight_le i hx
  have hdg := decayWeight_le_growWeight i x
  have henv0 : 0 ≤ min (x 0 ^ (1 / 2 : ℝ) * min (‖x‖ ^ (5 / 2 : ℝ)) 1)
      (min (‖x‖ ^ (1 / 4 : ℝ)) (‖x‖ ^ (-envelopeExponent i))) :=
    le_min (mul_nonneg (Real.rpow_nonneg hx0.le _) (le_min (Real.rpow_nonneg hr.le _) zero_le_one))
      (le_min (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _))
  have hstd' := (mul_le_mul_of_nonneg_left hdg henv0).trans hstd
  by_cases hc : i = 2 ∧ ν / 2 ≤ ‖x‖
  -- `ξ` beyond `|x| = ν/2`: the far weights against `|x|^{-α_{g,n}}`
  · obtain ⟨rfl, hxν⟩ := hc
    have h1 : 1 ≤ ‖x‖ := by linarith
    have hnot : ¬ ‖x‖ < ν / 2 := not_lt.2 hxν
    simp only [componentEnvelope, componentDecayWeight, componentGrowWeight, modifiedDecayWeight,
      modifiedGrowWeight, Matrix.cons_val, hxν, and_self, ite_true, hnot, ite_false]
    have pw : ∀ a b : ℝ, ‖x‖ ^ a * ‖x‖ ^ b = ‖x‖ ^ (a + b) := fun a b ↦
      (Real.rpow_add hr a b).symm
    constructor
    · have e : ‖x‖ ^ (-(growExponent : ℝ)) * ‖x‖ ^ (1 / 7 : ℝ) ≤ 1 := by
        rw [pw]; exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num [growExponent])
      calc ‖x‖ ^ (-(growExponent : ℝ)) * ((decayCoeff 2 4 : ℝ) * ‖x‖ ^ (1 / 7 : ℝ)) =
            (decayCoeff 2 4 : ℝ) * (‖x‖ ^ (-(growExponent : ℝ)) * ‖x‖ ^ (1 / 7 : ℝ)) := by ring
        _ ≤ (decayCoeff 2 4 : ℝ) * 1 := by
            gcongr; norm_num [decayCoeff]
        _ ≤ 6 := by norm_num [decayCoeff]
    · have e : ‖x‖ ^ (-(growExponent : ℝ)) * ‖x‖ ^ (growExponent : ℝ) = 1 := by
        rw [pw]; norm_num
      calc ‖x‖ ^ (-(growExponent : ℝ)) * ((growCoeff 2 1 : ℝ) * ‖x‖ ^ (growExponent : ℝ)) =
            (growCoeff 2 1 : ℝ) * (‖x‖ ^ (-(growExponent : ℝ)) * ‖x‖ ^ (growExponent : ℝ)) := by
            ring
        _ ≤ 6 := by rw [e]; norm_num [growCoeff]
  -- the other cases: the weights are `φᵢ ≤ φ_{g,i}`, bounded through the growing weight
  · have henv : componentEnvelope ν i x =
        min (x 0 ^ (1 / 2 : ℝ) * min (‖x‖ ^ (5 / 2 : ℝ)) 1)
          (min (‖x‖ ^ (1 / 4 : ℝ)) (‖x‖ ^ (-envelopeExponent i))) := by
      simp only [componentEnvelope, hc, ite_false]
    rw [henv]
    fin_cases i
    · exact ⟨hstd', hstd⟩
    · exact ⟨hstd', hstd⟩
    · have hlt : ‖x‖ < ν / 2 := by
        by_contra h; exact hc ⟨rfl, not_lt.1 h⟩
      simp only [componentDecayWeight, componentGrowWeight, modifiedDecayWeight,
        modifiedGrowWeight, Matrix.cons_val, Fin.reduceFinMk, hlt, ite_true]
      exact ⟨hstd', hstd⟩

/-- **A bound of `Xᵢ` from the envelope and a two-point bound**: for `ν ≥ 2`, if
`|f| ≤ A · componentEnvelope ν i` on the quadrant and
`|f ψᵢ (x) - f ψᵢ (z)| ≤ L |x - z|^{1/2}` there, then `f` is `(6 A + Gᵢ L)`-bounded in `Xᵢ`. The
later modules check the terms of the comparisons with this criterion. Proof: the two sup parts
by `componentEnvelope_mul_le`, the Hölder part by `holder_of_abs_sub_le`. -/
theorem isComponentBounded_of_envelope {ν : ℝ} (hν : 2 ≤ ν) {i : Fin 3} {f : ℝ^2 → ℝ}
    {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hf : ∀ x ∈ quadrant, |f x| ≤ A * componentEnvelope ν i x)
    (hH : ∀ x ∈ quadrant, ∀ z ∈ quadrant,
      |f x * holderWeight i x - f z * holderWeight i z| ≤ L * ‖x - z‖ ^ (1 / 2 : ℝ)) :
    IsComponentBounded ν i f (6 * A + holderGapBound i * L) := by
  have hG := holderGapBound_nonneg i
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx z hz _ ↦ ?_⟩
  · have hw := componentDecayWeight_nonneg ν i x
    calc |f x| * componentDecayWeight ν i x ≤ A * componentEnvelope ν i x *
          componentDecayWeight ν i x := mul_le_mul_of_nonneg_right (hf x hx) hw
      _ = A * (componentEnvelope ν i x * componentDecayWeight ν i x) := by ring
      _ ≤ A * 6 := mul_le_mul_of_nonneg_left (componentEnvelope_mul_le hν i hx).1 hA
      _ ≤ _ := by nlinarith [mul_nonneg hG hL]
  · have hw := componentGrowWeight_nonneg ν i x
    calc |f x| * componentGrowWeight ν i x ≤ A * componentEnvelope ν i x *
          componentGrowWeight ν i x := mul_le_mul_of_nonneg_right (hf x hx) hw
      _ = A * (componentEnvelope ν i x * componentGrowWeight ν i x) := by ring
      _ ≤ A * 6 := mul_le_mul_of_nonneg_left (componentEnvelope_mul_le hν i hx).2 hA
      _ ≤ _ := by nlinarith [mul_nonneg hG hL]
  · calc _ ≤ holderGapBound i * L := holder_of_abs_sub_le hL hH hx hz
      _ ≤ _ := by linarith

end Euler.BoundaryBlowup
