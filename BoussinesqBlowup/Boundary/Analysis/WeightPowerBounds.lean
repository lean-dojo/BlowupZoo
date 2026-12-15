/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Calculus.PowerBounds
public import PDE.Analysis.Calculus.Radial.PowerSum
public import BoussinesqBlowup.Boundary.Interfaces.Weights
public import BoussinesqBlowup.Boundary.Interfaces.Norms
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Two-scale power bounds of the weights

## Motivation

How large are the weights of the energy and their derivatives, as powers of `|x|` near the origin
and far from it, and how do the weights compare with each other? The comparison of the 3D Euler
estimates with the Boussinesq ones needs these bounds (steps 2 and 4 of the outline of 3D Euler,
the elliptic estimates and the bootstrap; question `bb-euler`).

## The idea

The Hölder weights `ψ₁ = |x|⁻² + 0.5 |x|^{-1/2} + 0.2 |x|^{-1/6}` and
`ψ₂ = 0.46 |x|^{-5/2} + 0.245 |x|⁻¹ + 0.3 |x|^{-1/2} + 0.112 |x|^{1/6}` of Part I (C.1a) are radial
sums of powers with nonnegative coefficients and exponents of absolute value at most `5/2`, so
`‖Dψᵢ(x)‖ ≤ (5/2) ψᵢ(x)/|x|` and `‖D(ψᵢ⁻¹)(x)‖ ≤ (5/2) ψᵢ(x)⁻¹/|x|`. With `m = min(|x|, 1)` and
`M = max(|x|, 1)` a bound of the values by a power near the origin and by another power far from
it gives a two-scale bound of the function and of its derivative
(`PDE.Analysis.IsPowerBoundOn`).

Near the origin the most singular power dominates, and far from it the least singular one; on the
quadrant `|x₀| ≤ |x|`, so `|x₀|^{-1/2} |x|^{-5/2} ≥ |x|⁻³` dominates the outer terms near the
origin. The same remark gives the bounds of the decaying and growing weights of Part I (C.3),
(C.4) and the comparisons between the weights.

## Main results

* `hasFDerivAt_holderWeight`, `norm_fderiv_holderWeight_le`: the weights `ψᵢ` are differentiable
  off the origin with `‖Dψᵢ(x)‖ ≤ (5/2) ψᵢ(x)/|x|` (all `i`, all `x ≠ 0`).
* `holderWeight_zero_eq`, `growWeight_zero_eq`: the formulas of `ψ₁` and of
  `φ_{g,1} = φ₁ + |x|^{1/16}`.
* `holderWeight_bounds`: the lower and upper bounds of `ψ₁` and `ψ₂` by single powers of `|x|`
  (all `x ≠ 0`).
* `exists_isPowerBoundOn_holderWeight`: the two-scale bounds of `ψ₁` with the exponents
  `(-2, -1/6)`, `ψ₂` with `(-5/2, 1/6)`, `ψ₁⁻¹` with `(2, 1/6)` and `ψ₂⁻¹` with `(5/2, -1/6)`, with
  one constant (all sets that avoid the origin).
* `exists_le_holderWeight`: the lower bounds `m⁻² M^{-1/6} ≲ ψ₁` and `m^{-5/2} M^{1/6} ≲ ψ₂` (all
  `x ≠ 0`).
* `exists_growWeight_le_min_max`: `φ_{g,1} ≲ |x₀|^{-1/2} m^{-12/5} M^{-1/2} + m^{-1/6} M^{1/16}` and
  `φ_{g,i} ≲ |x₀|^{-1/2} m^{-5/2} M^{-1/6} + m^{-1/4} M^{α_{g,n}}` for `i = 2, 3` (all points of
  the quadrant).
* `exists_weight_comparisons`: `φ₁ ≲ φ₂`, `φ_{g,1} ≲ φ_{g,2}`, `ψ₂ ≲ φ_{g,2}` and
  `|x₀|^{-1/2} ψ₁ ≲ φ₂` (all points of the quadrant).

## Relations

The weights are defined in `Interfaces/Weights.lean` and their coefficients and exponents in
`Interfaces/Parameters.lean`. The two-scale bounds `PDE.Analysis.IsPowerBoundOn` and the
derivative of a radial sum of powers are of PDEAtlas.

No module of the Boussinesq theorem uses these results. For 3D Euler they are used by about
twenty modules, among them `EulerBlowup/Boundary/Stability/LowerComparison.lean`,
`EulerBlowup/Boundary/Stability/LowerOperatorHolder.lean`,
`EulerBlowup/Boundary/Stability/VelocityTermIncrement.lean`,
`EulerBlowup/Boundary/Stability/CouplingCross.lean` and
`EulerBlowup/Boundary/Localized/SourceNorm.lean`.

## What stays open

The constants `K` are not computed: the theorems state that they exist.
-/

@[expose] public section

noncomputable section

open PDE.Analysis

open Real (rpow_le_rpow_of_exponent_le rpow_le_rpow_of_exponent_ge)
namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-! ### The log-derivative of the Hölder weights -/

private theorem holderWeightCoeff_nonneg (i : Fin 3) (k : Fin 4) :
    (0 : ℝ) ≤ holderWeightCoeff i k := by
  fin_cases i <;> fin_cases k <;> norm_num [holderWeightCoeff]

private theorem abs_holderWeightExponent_le (i : Fin 3) (k : Fin 4) :
    |(holderWeightExponent i k : ℝ)| ≤ 5 / 2 := by
  fin_cases i <;> fin_cases k <;> norm_num [holderWeightExponent, abs_le]

/-- The Hölder weights are differentiable away from the origin. -/
theorem hasFDerivAt_holderWeight (i : Fin 3) {x : ℝ^2} (hx : x ≠ 0) :
    HasFDerivAt (holderWeight i) (∑ k ∈ Finset.univ, ((holderWeightCoeff i k : ℝ) *
      ((holderWeightExponent i k : ℝ) * ‖x‖ ^ ((holderWeightExponent i k : ℝ) - 2))) •
        innerSL ℝ x) x :=
  Radial.hasFDerivAt_sum_mul_norm_rpow Finset.univ (fun k ↦ (holderWeightCoeff i k : ℝ))
    (fun k ↦ (holderWeightExponent i k : ℝ)) hx

/-- **The log-derivative of `ψᵢ`**: `‖Dψᵢ(x)‖ ≤ (5/2) ψᵢ(x)/|x|` for `x ≠ 0`. It turns a bound
of `ψᵢ` into a bound of its derivative. Proof: the derivative of `c |x|^e` has norm
`c |e| |x|^{e - 1}`, the coefficients are nonnegative and `|e| ≤ 5/2`. -/
theorem norm_fderiv_holderWeight_le (i : Fin 3) {x : ℝ^2} (hx : x ≠ 0) :
    ‖fderiv ℝ (holderWeight i) x‖ ≤ 5 / 2 * holderWeight i x / ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [(hasFDerivAt_holderWeight i hx).fderiv, le_div_iff₀ hr]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hr.le).trans ?_
  rw [Finset.sum_mul, holderWeight, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hc := holderWeightCoeff_nonneg i k
  have he := abs_holderWeightExponent_le i k
  set c : ℝ := (holderWeightCoeff i k : ℝ)
  set e : ℝ := (holderWeightExponent i k : ℝ)
  have hpow : ‖x‖ ^ (e - 2) * ‖x‖ * ‖x‖ = ‖x‖ ^ e := by
    rw [mul_assoc, ← sq, ← Real.rpow_natCast, ← Real.rpow_add hr]; norm_num
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg hc, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  calc c * (|e| * ‖x‖ ^ (e - 2)) * ‖x‖ * ‖x‖ = |e| * (c * (‖x‖ ^ (e - 2) * ‖x‖ * ‖x‖)) := by
        ring
    _ = |e| * (c * ‖x‖ ^ e) := by rw [hpow]
    _ ≤ 5 / 2 * (c * ‖x‖ ^ e) :=
        mul_le_mul_of_nonneg_right he (mul_nonneg hc (Real.rpow_nonneg hr.le _))

/-! ### The values of the Hölder weights -/

/-- `ψ₁ = |x|⁻² + 0.5 |x|^{-1/2} + 0.2 |x|^{-1/6}`. -/
theorem holderWeight_zero_eq (x : ℝ^2) :
    holderWeight 0 x = ‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-(1 / 2) : ℝ) +
      1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ) := by
  simp [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
  norm_num

private theorem holderWeight_one_expand (x : ℝ^2) :
    holderWeight 1 x = 46 / 100 * ‖x‖ ^ (-(5 / 2) : ℝ) + 245 / 1000 * ‖x‖ ^ (-1 : ℝ) +
      3 / 10 * ‖x‖ ^ (-(1 / 2) : ℝ) + 112 / 1000 * ‖x‖ ^ (1 / 6 : ℝ) := by
  simp [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
  norm_num

/-- **The values of `ψ₁` and `ψ₂`** at `x ≠ 0`, `r = |x|`: `r⁻² ≤ ψ₁`, `r^{-1/6}/5 ≤ ψ₁`,
`0.46 r^{-5/2} ≤ ψ₂`, `0.112 r^{1/6} ≤ ψ₂`; for `r ≤ 1`, `ψ₁ ≤ 2 r⁻²` and `ψ₂ ≤ 2 r^{-5/2}`; for
`r ≥ 1`, `ψ₁ ≤ 2 r^{-1/6}` and `ψ₂ ≤ 2 r^{1/6}`. Proof: each lower bound keeps one term of the
sum; each upper bound compares the powers on the side of `r = 1` where the stated one is the
largest. -/
theorem holderWeight_bounds {x : ℝ^2} (hx : x ≠ 0) :
    ‖x‖ ^ (-2 : ℝ) ≤ holderWeight 0 x ∧ 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ) ≤ holderWeight 0 x ∧
      46 / 100 * ‖x‖ ^ (-(5 / 2) : ℝ) ≤ holderWeight 1 x ∧
      112 / 1000 * ‖x‖ ^ (1 / 6 : ℝ) ≤ holderWeight 1 x ∧
      (‖x‖ ≤ 1 → holderWeight 0 x ≤ 2 * ‖x‖ ^ (-2 : ℝ) ∧
        holderWeight 1 x ≤ 2 * ‖x‖ ^ (-(5 / 2) : ℝ)) ∧
      (1 ≤ ‖x‖ → holderWeight 0 x ≤ 2 * ‖x‖ ^ (-(1 / 6) : ℝ) ∧
        holderWeight 1 x ≤ 2 * ‖x‖ ^ (1 / 6 : ℝ)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [holderWeight_zero_eq, holderWeight_one_expand]
  have p1 := Real.rpow_nonneg hr.le (-2 : ℝ)
  have p2 := Real.rpow_nonneg hr.le (-1 : ℝ)
  have p3 := Real.rpow_nonneg hr.le (-(1 / 6) : ℝ)
  have p4 := Real.rpow_nonneg hr.le (-(5 / 2) : ℝ)
  have p5 := Real.rpow_nonneg hr.le (-(1 / 2) : ℝ)
  have p6 := Real.rpow_nonneg hr.le (1 / 6 : ℝ)
  refine ⟨by linarith, by linarith, by linarith, by linarith, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have a1 := rpow_le_rpow_of_exponent_ge hr h1 (show (-2 : ℝ) ≤ -(1 / 2) by norm_num)
    have a2 := rpow_le_rpow_of_exponent_ge hr h1 (show (-2 : ℝ) ≤ -(1 / 6) by norm_num)
    have b1 := rpow_le_rpow_of_exponent_ge hr h1 (show (-(5 / 2) : ℝ) ≤ -1 by norm_num)
    have b2 := rpow_le_rpow_of_exponent_ge hr h1 (show (-(5 / 2) : ℝ) ≤ -(1 / 2) by norm_num)
    have b3 := rpow_le_rpow_of_exponent_ge hr h1 (show (-(5 / 2) : ℝ) ≤ 1 / 6 by norm_num)
    constructor <;> linarith
  · have a1 := rpow_le_rpow_of_exponent_le h1 (show (-2 : ℝ) ≤ -(1 / 6) by norm_num)
    have a2 := rpow_le_rpow_of_exponent_le h1 (show (-(1 / 2) : ℝ) ≤ -(1 / 6) by norm_num)
    have b1 := rpow_le_rpow_of_exponent_le h1 (show (-(5 / 2) : ℝ) ≤ 1 / 6 by norm_num)
    have b2 := rpow_le_rpow_of_exponent_le h1 (show (-1 : ℝ) ≤ 1 / 6 by norm_num)
    have b3 := rpow_le_rpow_of_exponent_le h1 (show (-(1 / 2) : ℝ) ≤ 1 / 6 by norm_num)
    constructor <;> linarith

/-- The Hölder weights `ψ₁`, `ψ₂` are positive away from the origin. -/
private theorem holderWeight_pos_of_ne {x : ℝ^2} (hx : x ≠ 0) :
    0 < holderWeight 0 x ∧ 0 < holderWeight 1 x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨h1, -, h3, -⟩ := holderWeight_bounds hx
  exact ⟨(Real.rpow_pos_of_pos hr _).trans_le h1,
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr _)).trans_le h3⟩

/-- **The log-derivative of `ψᵢ⁻¹`**: where `ψᵢ(x) > 0`, `x ≠ 0`, the inverse is differentiable
with `‖D(ψᵢ⁻¹)(x)‖ ≤ (5/2) |ψᵢ(x)⁻¹|/|x|`. -/
private theorem inv_holderWeight_fderiv (i : Fin 3) {x : ℝ^2} (hx : x ≠ 0)
    (hpos : 0 < holderWeight i x) :
    DifferentiableAt ℝ (fun y ↦ (holderWeight i y)⁻¹) x ∧
      ‖fderiv ℝ (fun y ↦ (holderWeight i y)⁻¹) x‖ ≤
        5 / 2 * |(holderWeight i x)⁻¹| / ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hD := hasFDerivAt_holderWeight i hx
  have h : HasFDerivAt (fun y ↦ (holderWeight i y)⁻¹)
      ((-(holderWeight i x ^ 2)⁻¹) • fderiv ℝ (holderWeight i) x) x := by
    rw [hD.fderiv]
    exact (hasDerivAt_inv hpos.ne').comp_hasFDerivAt (h₂ := fun u : ℝ ↦ u⁻¹) x hD
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (pow_pos hpos 2)), abs_of_pos (inv_pos.2 hpos)]
  have hb := norm_fderiv_holderWeight_le i hx
  calc (holderWeight i x ^ 2)⁻¹ * ‖fderiv ℝ (holderWeight i) x‖ ≤
        (holderWeight i x ^ 2)⁻¹ * (5 / 2 * holderWeight i x / ‖x‖) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 5 / 2 * (holderWeight i x)⁻¹ / ‖x‖ := by field_simp

/-- **Two-scale bounds from the log-derivative**: if `‖Df(x)‖ ≤ L |f(x)|/|x|`, `|f| ≤ C |x|^p`
for `|x| ≤ 1` and `|f| ≤ C |x|^q` for `|x| ≥ 1`, then `f` has the exponents `(p, q)` with the
constant `(1 + L) C`. -/
private theorem isPowerBoundOn_of_logDeriv {s : Set (ℝ^2)} {f : ℝ^2 → ℝ} {p q C L : ℝ}
    (hs : ∀ x ∈ s, x ≠ 0) (hC : 0 ≤ C) (hL : 0 ≤ L) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hD : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ L * |f x| / ‖x‖)
    (hnear : ∀ x ∈ s, ‖x‖ ≤ 1 → |f x| ≤ C * ‖x‖ ^ p)
    (hfar : ∀ x ∈ s, 1 ≤ ‖x‖ → |f x| ≤ C * ‖x‖ ^ q) :
    IsPowerBoundOn s f p q ((1 + L) * C) := by
  refine IsPowerBoundOn.of_near_far hd (fun x hx h1 ↦ ?_) (fun x hx h1 ↦ ?_)
  · have hr : 0 < ‖x‖ := norm_pos_iff.2 (hs x hx)
    have hv := hnear x hx h1
    have hp := Real.rpow_nonneg hr.le p
    have hp' := Real.rpow_nonneg hr.le (p - 1)
    refine ⟨hv.trans (by nlinarith [mul_nonneg hC hp]), (hD x hx).trans ?_⟩
    rw [div_le_iff₀ hr]
    have e : ‖x‖ ^ (p - 1) * ‖x‖ = ‖x‖ ^ p := by
      rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    calc L * |f x| ≤ L * (C * ‖x‖ ^ p) := mul_le_mul_of_nonneg_left hv hL
      _ = L * C * (‖x‖ ^ (p - 1) * ‖x‖) := by rw [e]; ring
      _ ≤ (1 + L) * C * ‖x‖ ^ (p - 1) * ‖x‖ := by
          nlinarith [mul_nonneg (mul_nonneg hC hp') hr.le]
  · have hr : 0 < ‖x‖ := zero_lt_one.trans_le h1
    have hv := hfar x hx h1
    have hq := Real.rpow_nonneg hr.le q
    refine ⟨hv.trans (by nlinarith [mul_nonneg hC hq]), (hD x hx).trans ?_⟩
    rw [div_le_iff₀ hr]
    calc L * |f x| ≤ L * (C * ‖x‖ ^ q) := mul_le_mul_of_nonneg_left hv hL
      _ ≤ (1 + L) * C * ‖x‖ ^ q * 1 := by nlinarith [mul_nonneg hC hq]
      _ ≤ (1 + L) * C * ‖x‖ ^ q * ‖x‖ := by gcongr

/-- `ψ⁻¹ ≤ a⁻¹ r^{-e}` from `a r^e ≤ ψ`, `a > 0`, `r > 0`. -/
private theorem inv_le_of_mul_rpow_le {a r e w : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h : a * r ^ e ≤ w) : w⁻¹ ≤ a⁻¹ * r ^ (-e) := by
  have hp : 0 < a * r ^ e := mul_pos ha (Real.rpow_pos_of_pos hr e)
  calc w⁻¹ ≤ (a * r ^ e)⁻¹ := inv_anti₀ hp h
    _ = a⁻¹ * r ^ (-e) := by rw [mul_inv, Real.rpow_neg hr.le]

/-- **The two-scale bounds of the Hölder weights and their inverses**, with `m = min(|x|, 1)`,
`M = max(|x|, 1)`: `ψ₁ ≲ m⁻² M^{-1/6}`, `ψ₂ ≲ m^{-5/2} M^{1/6}`, `ψ₁⁻¹ ≲ m² M^{1/6}`,
`ψ₂⁻¹ ≲ m^{5/2} M^{-1/6}`, with the derivatives one power of `m` worse, on every set avoiding the
origin. The estimates of 3D Euler multiply and divide by these weights. Proof: the bounds of the
values (`holderWeight_bounds`) and the log-derivative bounds of `ψᵢ` and `ψᵢ⁻¹`. -/
theorem exists_isPowerBoundOn_holderWeight : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : Set (ℝ^2),
    (∀ x ∈ s, x ≠ 0) →
    IsPowerBoundOn s (holderWeight 0) (-2) (-(1 / 6)) K ∧
    IsPowerBoundOn s (holderWeight 1) (-(5 / 2)) (1 / 6) K ∧
    IsPowerBoundOn s (fun x ↦ (holderWeight 0 x)⁻¹) 2 (1 / 6) K ∧
    IsPowerBoundOn s (fun x ↦ (holderWeight 1 x)⁻¹) (5 / 2) (-(1 / 6)) K := by
  refine ⟨32, by norm_num, fun s hs ↦ ?_⟩
  have hL : (0 : ℝ) ≤ 5 / 2 := by norm_num
  have hpos : ∀ x ∈ s, 0 < holderWeight 0 x ∧ 0 < holderWeight 1 x := fun x hx ↦
    holderWeight_pos_of_ne (hs x hx)
  -- the log-derivative bounds of `ψᵢ` and of `ψᵢ⁻¹`
  have hlog : ∀ i : Fin 3, i = 0 ∨ i = 1 → ∀ x ∈ s,
      ‖fderiv ℝ (holderWeight i) x‖ ≤ 5 / 2 * |holderWeight i x| / ‖x‖ := by
    intro i hi x hx
    have hp : 0 < holderWeight i x := by
      rcases hi with rfl | rfl
      · exact (hpos x hx).1
      · exact (hpos x hx).2
    rw [abs_of_pos hp]
    exact norm_fderiv_holderWeight_le i (hs x hx)
  have hdiff : ∀ i : Fin 3, ∀ x ∈ s, DifferentiableAt ℝ (holderWeight i) x := fun i x hx ↦
    (hasFDerivAt_holderWeight i (hs x hx)).differentiableAt
  have hinv : ∀ i : Fin 3, i = 0 ∨ i = 1 → ∀ x ∈ s,
      DifferentiableAt ℝ (fun y ↦ (holderWeight i y)⁻¹) x ∧
        ‖fderiv ℝ (fun y ↦ (holderWeight i y)⁻¹) x‖ ≤
          5 / 2 * |(holderWeight i x)⁻¹| / ‖x‖ := by
    intro i hi x hx
    have hp : 0 < holderWeight i x := by
      rcases hi with rfl | rfl
      · exact (hpos x hx).1
      · exact (hpos x hx).2
    exact inv_holderWeight_fderiv i (hs x hx) hp
  -- each two-scale bound: the log-derivative with the values near and far from the origin
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (isPowerBoundOn_of_logDeriv (C := 2) hs (by norm_num) hL (hdiff 0)
      (hlog 0 (Or.inl rfl)) (fun x hx h1 ↦ ?_) (fun x hx h1 ↦ ?_)).mono hs le_rfl le_rfl
      (by norm_num)
    · rw [abs_of_pos (hpos x hx).1]; exact ((holderWeight_bounds (hs x hx)).2.2.2.2.1 h1).1
    · rw [abs_of_pos (hpos x hx).1]; exact ((holderWeight_bounds (hs x hx)).2.2.2.2.2 h1).1
  · refine (isPowerBoundOn_of_logDeriv (C := 2) hs (by norm_num) hL (hdiff 1)
      (hlog 1 (Or.inr rfl)) (fun x hx h1 ↦ ?_) (fun x hx h1 ↦ ?_)).mono hs le_rfl le_rfl
      (by norm_num)
    · rw [abs_of_pos (hpos x hx).2]; exact ((holderWeight_bounds (hs x hx)).2.2.2.2.1 h1).2
    · rw [abs_of_pos (hpos x hx).2]; exact ((holderWeight_bounds (hs x hx)).2.2.2.2.2 h1).2
  · refine (isPowerBoundOn_of_logDeriv (C := 5) hs (by norm_num) hL
      (fun x hx ↦ (hinv 0 (Or.inl rfl) x hx).1) (fun x hx ↦ (hinv 0 (Or.inl rfl) x hx).2)
      (fun x hx h1 ↦ ?_) (fun x hx h1 ↦ ?_)).mono hs le_rfl le_rfl (by norm_num)
    all_goals
      have hr : 0 < ‖x‖ := norm_pos_iff.2 (hs x hx)
      rw [abs_of_pos (inv_pos.2 (hpos x hx).1)]
    · have h0 : (1 : ℝ) * ‖x‖ ^ (-2 : ℝ) ≤ holderWeight 0 x := by
        rw [one_mul]; exact (holderWeight_bounds (hs x hx)).1
      have h := inv_le_of_mul_rpow_le one_pos hr h0
      rw [inv_one, one_mul, neg_neg] at h
      have := Real.rpow_nonneg hr.le (2 : ℝ)
      linarith
    · have h := inv_le_of_mul_rpow_le (by norm_num) hr (holderWeight_bounds (hs x hx)).2.1
      rw [neg_neg] at h
      norm_num at h ⊢
      linarith
  · refine (isPowerBoundOn_of_logDeriv (C := 9) hs (by norm_num) hL
      (fun x hx ↦ (hinv 1 (Or.inr rfl) x hx).1) (fun x hx ↦ (hinv 1 (Or.inr rfl) x hx).2)
      (fun x hx h1 ↦ ?_) (fun x hx h1 ↦ ?_)).mono hs le_rfl le_rfl (by norm_num)
    all_goals
      have hr : 0 < ‖x‖ := norm_pos_iff.2 (hs x hx)
      rw [abs_of_pos (inv_pos.2 (hpos x hx).2)]
    · have h := inv_le_of_mul_rpow_le (by norm_num) hr (holderWeight_bounds (hs x hx)).2.2.1
      rw [neg_neg] at h
      have := Real.rpow_nonneg hr.le (5 / 2 : ℝ)
      calc _ ≤ (46 / 100 : ℝ)⁻¹ * ‖x‖ ^ (5 / 2 : ℝ) := h
        _ ≤ 9 * ‖x‖ ^ (5 / 2 : ℝ) := by nlinarith
    · have h := inv_le_of_mul_rpow_le (by norm_num) hr (holderWeight_bounds (hs x hx)).2.2.2.1
      have := Real.rpow_nonneg hr.le (-(1 / 6) : ℝ)
      calc _ ≤ (112 / 1000 : ℝ)⁻¹ * ‖x‖ ^ (-(1 / 6) : ℝ) := h
        _ ≤ 9 * ‖x‖ ^ (-(1 / 6) : ℝ) := by nlinarith

/-- **The lower bounds of the Hölder weights**: `m⁻² M^{-1/6} ≤ K ψ₁` and
`m^{-5/2} M^{1/6} ≤ K ψ₂` away from the origin, `m = min(|x|, 1)`, `M = max(|x|, 1)`. -/
theorem exists_le_holderWeight : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ^2, x ≠ 0 →
    min ‖x‖ 1 ^ (-2 : ℝ) * max ‖x‖ 1 ^ (-(1 / 6) : ℝ) ≤ K * holderWeight 0 x ∧
    min ‖x‖ 1 ^ (-(5 / 2) : ℝ) * max ‖x‖ 1 ^ (1 / 6 : ℝ) ≤ K * holderWeight 1 x := by
  refine ⟨9, by norm_num, fun x hx ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, -, -⟩ := holderWeight_bounds hx
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have p1 := Real.rpow_nonneg hr.le (-2 : ℝ)
  have p2 := Real.rpow_nonneg hr.le (-(1 / 6) : ℝ)
  have p3 := Real.rpow_nonneg hr.le (-(5 / 2) : ℝ)
  have p4 := Real.rpow_nonneg hr.le (1 / 6 : ℝ)
  rcases le_total ‖x‖ 1 with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, Real.one_rpow, Real.one_rpow, mul_one, mul_one]
    constructor <;> linarith
  · rw [min_eq_right hle, max_eq_left hle, Real.one_rpow, Real.one_rpow, one_mul, one_mul]
    constructor <;> linarith

/-! ### The decaying and growing weights -/

/-- The vorticity weight in (C.3), with the angular singularity factored out. -/
theorem decayWeight_zero_expand (x : ℝ^2) :
    decayWeight 0 x = |x 0| ^ (-(1 / 2) : ℝ) * (‖x‖ ^ (-(12 / 5) : ℝ) +
      3 / 5 * ‖x‖ ^ (-(1 / 2) : ℝ)) + 3 / 10 * ‖x‖ ^ (-(1 / 6) : ℝ) := by
  simp [decayWeight, Fin.sum_univ_three, Fin.sum_univ_two, decayCoeff, decayExponent]
  norm_num

/-- `φ_{g,1} = φ₁ + |x|^{1/16}`. -/
theorem growWeight_zero_eq (x : ℝ^2) :
    growWeight 0 x = decayWeight 0 x + ‖x‖ ^ (1 / 16 : ℝ) := by
  simp [growWeight, Fin.sum_univ_two, growCoeff, growWeightExponent]

private theorem decayWeight_expand {i : Fin 3} (hi : i ≠ 0) (x : ℝ^2) :
    decayWeight i x = |x 0| ^ (-(1 / 2) : ℝ) * ((decayCoeff i 0 : ℝ) * ‖x‖ ^ (-(5 / 2) : ℝ) +
      (decayCoeff i 1 : ℝ) * ‖x‖ ^ (-(3 / 2) : ℝ) + (decayCoeff i 2 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ)) +
      ((decayCoeff i 3 : ℝ) * ‖x‖ ^ (-(1 / 4) : ℝ) + (decayCoeff i 4 : ℝ) * ‖x‖ ^ (1 / 7 : ℝ)) := by
  fin_cases i
  · exact absurd rfl hi
  all_goals
    simp [decayWeight, Fin.sum_univ_three, Fin.sum_univ_two, decayExponent]
    norm_num

private theorem growWeight_expand {i : Fin 3} (hi : i ≠ 0) (x : ℝ^2) :
    growWeight i x = decayWeight i x + ((growCoeff i 0 : ℝ) * ‖x‖ ^ (1 / 4 : ℝ) +
      (growCoeff i 1 : ℝ) * ‖x‖ ^ (growExponent : ℝ)) := by
  fin_cases i
  · exact absurd rfl hi
  all_goals simp [growWeight, Fin.sum_univ_two, growWeightExponent]

private theorem coeff_bounds {i : Fin 3} (hi : i ≠ 0) :
    (∀ k, 0 ≤ (decayCoeff i k : ℝ) ∧ (decayCoeff i k : ℝ) ≤ 1) ∧
      ∀ k, 0 ≤ (growCoeff i k : ℝ) ∧ (growCoeff i k : ℝ) ≤ 1 := by
  fin_cases i
  · exact absurd rfl hi
  · exact ⟨fun k ↦ by fin_cases k <;> norm_num [decayCoeff],
      fun k ↦ by fin_cases k <;> norm_num [growCoeff]⟩
  · exact ⟨fun k ↦ by fin_cases k <;> norm_num [decayCoeff],
      fun k ↦ by fin_cases k <;> norm_num [growCoeff]⟩

/-- **The growing weights against two-scale powers**, with `m = min(|x|, 1)`, `M = max(|x|, 1)`:
on the quadrant `φ_{g,1} ≤ K (|x₀|^{-1/2} m^{-12/5} M^{-1/2} + m^{-1/6} M^{1/16})` and, for
`i = 2, 3`, `φ_{g,i} ≤ K (|x₀|^{-1/2} m^{-5/2} M^{-1/6} + m^{-1/4} M^{α_{g,n}})`. -/
theorem exists_growWeight_le_min_max : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ quadrant,
    growWeight 0 x ≤ K * (|x 0| ^ (-(1 / 2) : ℝ) * min ‖x‖ 1 ^ (-(12 / 5) : ℝ) *
        max ‖x‖ 1 ^ (-(1 / 2) : ℝ) + min ‖x‖ 1 ^ (-(1 / 6) : ℝ) * max ‖x‖ 1 ^ (1 / 16 : ℝ)) ∧
    ∀ i : Fin 3, i ≠ 0 →
      growWeight i x ≤ K * (|x 0| ^ (-(1 / 2) : ℝ) * min ‖x‖ 1 ^ (-(5 / 2) : ℝ) *
        max ‖x‖ 1 ^ (-(1 / 6) : ℝ) + min ‖x‖ 1 ^ (-(1 / 4) : ℝ) *
          max ‖x‖ 1 ^ (growExponent : ℝ)) := by
  refine ⟨10, by norm_num, fun x hx ↦ ⟨?_, fun i hi ↦ ?_⟩⟩
  all_goals
    have hx0 : x ≠ 0 := fun h ↦ by simp [h, quadrant] at hx
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
    set A := |x 0| ^ (-(1 / 2) : ℝ) with hA
    have hA0 : 0 ≤ A := Real.rpow_nonneg (abs_nonneg _) _
  · rw [growWeight_zero_eq, decayWeight_zero_expand]
    have t1 := Real.rpow_nonneg hr.le (-(12 / 5) : ℝ)
    have t2 := Real.rpow_nonneg hr.le (-(1 / 2) : ℝ)
    have t3 := Real.rpow_nonneg hr.le (-(1 / 6) : ℝ)
    have t4 := Real.rpow_nonneg hr.le (1 / 16 : ℝ)
    rcases le_total ‖x‖ 1 with h1 | h1
    · rw [min_eq_left h1, max_eq_right h1, Real.one_rpow, Real.one_rpow, mul_one, mul_one]
      have a1 := rpow_le_rpow_of_exponent_ge hr h1 (show (-(12 / 5) : ℝ) ≤ -(1 / 2) by norm_num)
      have a2 := rpow_le_rpow_of_exponent_ge hr h1 (show (-(1 / 6) : ℝ) ≤ 1 / 16 by norm_num)
      have b1 := mul_le_mul_of_nonneg_left a1 hA0
      nlinarith [mul_nonneg hA0 t1, mul_nonneg hA0 t2]
    · rw [min_eq_right h1, max_eq_left h1, Real.one_rpow, Real.one_rpow, mul_one, one_mul]
      have a1 := rpow_le_rpow_of_exponent_le h1 (show (-(12 / 5) : ℝ) ≤ -(1 / 2) by norm_num)
      have a2 := rpow_le_rpow_of_exponent_le h1 (show (-(1 / 6) : ℝ) ≤ 1 / 16 by norm_num)
      have b1 := mul_le_mul_of_nonneg_left a1 hA0
      nlinarith [mul_nonneg hA0 t1, mul_nonneg hA0 t2]
  · rw [growWeight_expand hi, decayWeight_expand hi]
    obtain ⟨hd, hg⟩ := coeff_bounds hi
    have p1 := Real.rpow_nonneg hr.le (-(5 / 2) : ℝ)
    have p2 := Real.rpow_nonneg hr.le (-(3 / 2) : ℝ)
    have p3 := Real.rpow_nonneg hr.le (-(1 / 6) : ℝ)
    have p4 := Real.rpow_nonneg hr.le (-(1 / 4) : ℝ)
    have p5 := Real.rpow_nonneg hr.le (1 / 7 : ℝ)
    have p6 := Real.rpow_nonneg hr.le (1 / 4 : ℝ)
    have p7 := Real.rpow_nonneg hr.le (growExponent : ℝ)
    have hα : (1 / 4 : ℝ) ≤ growExponent := by norm_num [growExponent]
    have e1 := mul_le_of_le_one_left p1 (hd 0).2
    have e2 := mul_le_of_le_one_left p2 (hd 1).2
    have e3 := mul_le_of_le_one_left p3 (hd 2).2
    have e4 := mul_le_of_le_one_left p4 (hd 3).2
    have e5 := mul_le_of_le_one_left p5 (hd 4).2
    have e6 := mul_le_of_le_one_left p6 (hg 0).2
    have e7 := mul_le_of_le_one_left p7 (hg 1).2
    rcases le_total ‖x‖ 1 with h1 | h1
    · rw [min_eq_left h1, max_eq_right h1, Real.one_rpow, Real.one_rpow, mul_one, mul_one]
      have a2 : ‖x‖ ^ (-(3 / 2) : ℝ) ≤ ‖x‖ ^ (-(5 / 2) : ℝ) :=
        rpow_le_rpow_of_exponent_ge hr h1 (by norm_num)
      have a3 : ‖x‖ ^ (-(1 / 6) : ℝ) ≤ ‖x‖ ^ (-(5 / 2) : ℝ) :=
        rpow_le_rpow_of_exponent_ge hr h1 (by norm_num)
      have a5 : ‖x‖ ^ (1 / 7 : ℝ) ≤ ‖x‖ ^ (-(1 / 4) : ℝ) :=
        rpow_le_rpow_of_exponent_ge hr h1 (by norm_num)
      have a6 : ‖x‖ ^ (1 / 4 : ℝ) ≤ ‖x‖ ^ (-(1 / 4) : ℝ) :=
        rpow_le_rpow_of_exponent_ge hr h1 (by norm_num)
      have a7 : ‖x‖ ^ (growExponent : ℝ) ≤ ‖x‖ ^ (-(1 / 4) : ℝ) :=
        rpow_le_rpow_of_exponent_ge hr h1 (by norm_num [growExponent])
      have hin : (decayCoeff i 0 : ℝ) * ‖x‖ ^ (-(5 / 2) : ℝ) +
          (decayCoeff i 1 : ℝ) * ‖x‖ ^ (-(3 / 2) : ℝ) +
          (decayCoeff i 2 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ) ≤ 3 * ‖x‖ ^ (-(5 / 2) : ℝ) := by linarith
      have b := mul_le_mul_of_nonneg_left hin hA0
      nlinarith [mul_nonneg hA0 p1]
    · rw [min_eq_right h1, max_eq_left h1, Real.one_rpow, Real.one_rpow, mul_one, one_mul]
      have a1 : ‖x‖ ^ (-(5 / 2) : ℝ) ≤ ‖x‖ ^ (-(1 / 6) : ℝ) :=
        rpow_le_rpow_of_exponent_le h1 (by norm_num)
      have a2 : ‖x‖ ^ (-(3 / 2) : ℝ) ≤ ‖x‖ ^ (-(1 / 6) : ℝ) :=
        rpow_le_rpow_of_exponent_le h1 (by norm_num)
      have a4 : ‖x‖ ^ (-(1 / 4) : ℝ) ≤ ‖x‖ ^ (growExponent : ℝ) :=
        rpow_le_rpow_of_exponent_le h1 (by norm_num [growExponent])
      have a5 : ‖x‖ ^ (1 / 7 : ℝ) ≤ ‖x‖ ^ (growExponent : ℝ) :=
        rpow_le_rpow_of_exponent_le h1 (by norm_num [growExponent])
      have a6 : ‖x‖ ^ (1 / 4 : ℝ) ≤ ‖x‖ ^ (growExponent : ℝ) := rpow_le_rpow_of_exponent_le h1 hα
      have hin : (decayCoeff i 0 : ℝ) * ‖x‖ ^ (-(5 / 2) : ℝ) +
          (decayCoeff i 1 : ℝ) * ‖x‖ ^ (-(3 / 2) : ℝ) +
          (decayCoeff i 2 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ) ≤ 3 * ‖x‖ ^ (-(1 / 6) : ℝ) := by linarith
      have b := mul_le_mul_of_nonneg_left hin hA0
      nlinarith [mul_nonneg hA0 p3]

/-- **Comparisons of the weights on the quadrant**: `φ₁ ≤ K φ₂`, `φ_{g,1} ≤ K φ_{g,2}`,
`ψ₂ ≤ K φ_{g,2}` and `|x₀|^{-1/2} ψ₁ ≤ K φ₂`. -/
theorem exists_weight_comparisons : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ quadrant,
    decayWeight 0 x ≤ K * decayWeight 1 x ∧ growWeight 0 x ≤ K * growWeight 1 x ∧
    holderWeight 1 x ≤ K * growWeight 1 x ∧
    |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x ≤ K * decayWeight 1 x := by
  refine ⟨100, by norm_num, fun x hx ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ by simp [h, quadrant] at hx
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set A := |x 0| ^ (-(1 / 2) : ℝ) with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg (abs_nonneg _) _
  have hxr : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hAr : ‖x‖ ^ (-(1 / 2) : ℝ) ≤ A :=
    Real.rpow_le_rpow_of_nonpos (abs_pos.2 hx.1.ne') hxr (by norm_num)
  have h1 : (1 : Fin 3) ≠ 0 := by decide
  have hφ₁ : decayWeight 0 x = A * ‖x‖ ^ (-(12 / 5) : ℝ) + 3 / 5 * (A * ‖x‖ ^ (-(1 / 2) : ℝ)) +
      3 / 10 * ‖x‖ ^ (-(1 / 6) : ℝ) := by rw [decayWeight_zero_expand]; ring
  have hφ₂ : decayWeight 1 x = 42 / 100 * (917 / 1000) * (A * ‖x‖ ^ (-(5 / 2) : ℝ)) +
      144 / 1000 * (917 / 1000) * (A * ‖x‖ ^ (-(3 / 2) : ℝ)) +
      198 / 1000 * (917 / 1000) * (A * ‖x‖ ^ (-(1 / 6) : ℝ)) +
      172 / 1000 * (917 / 1000) * ‖x‖ ^ (-(1 / 4) : ℝ) +
      383 / 10000 * (917 / 1000) * ‖x‖ ^ (1 / 7 : ℝ) := by
    rw [decayWeight_expand h1]; norm_num [decayCoeff]; ring
  have hg₁ : growWeight 0 x = decayWeight 0 x + ‖x‖ ^ (1 / 16 : ℝ) := growWeight_zero_eq x
  have hg₂ : growWeight 1 x = decayWeight 1 x + (7 / 100 * ‖x‖ ^ (1 / 4 : ℝ) +
      2 / 1000 * ‖x‖ ^ (growExponent : ℝ)) := by
    rw [growWeight_expand h1]; norm_num [growCoeff]
  obtain ⟨-, -, -, -, hnear, hfar⟩ := holderWeight_bounds hx0
  have q1 := mul_nonneg hA0 (Real.rpow_nonneg hr.le (-(5 / 2) : ℝ))
  have q2 := mul_nonneg hA0 (Real.rpow_nonneg hr.le (-(3 / 2) : ℝ))
  have q3 := mul_nonneg hA0 (Real.rpow_nonneg hr.le (-(1 / 6) : ℝ))
  have q4 := Real.rpow_nonneg hr.le (-(1 / 4) : ℝ)
  have q5 := Real.rpow_nonneg hr.le (1 / 7 : ℝ)
  have q6 := Real.rpow_nonneg hr.le (1 / 4 : ℝ)
  have q7 := Real.rpow_nonneg hr.le (growExponent : ℝ)
  have q8 := Real.rpow_nonneg hr.le (-(1 / 6) : ℝ)
  rw [hg₁, hg₂, hφ₁, hφ₂]
  rcases le_total ‖x‖ 1 with hle | hle
  · -- near the origin `A |x|^{-5/2} ≥ |x|⁻³` dominates
    have hw : ‖x‖ ^ (-3 : ℝ) ≤ A * ‖x‖ ^ (-(5 / 2) : ℝ) := by
      have e : ‖x‖ ^ (-(1 / 2) : ℝ) * ‖x‖ ^ (-(5 / 2) : ℝ) = ‖x‖ ^ (-3 : ℝ) := by
        rw [← Real.rpow_add hr]; norm_num
      rw [← e]
      exact mul_le_mul_of_nonneg_right hAr (Real.rpow_nonneg hr.le _)
    have a1 := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hr hle (show (-(5 / 2) : ℝ) ≤ -(12 / 5) by norm_num)) hA0
    have a2 := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hr hle (show (-(5 / 2) : ℝ) ≤ -(1 / 2) by norm_num)) hA0
    have a3 := rpow_le_rpow_of_exponent_ge hr hle (show (-3 : ℝ) ≤ -(1 / 6) by norm_num)
    have a4 := rpow_le_rpow_of_exponent_ge hr hle (show (-3 : ℝ) ≤ 1 / 16 by norm_num)
    have hA1 : 1 ≤ A :=
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hle (by norm_num)).trans hAr
    have a5 : ‖x‖ ^ (-(5 / 2) : ℝ) ≤ A * ‖x‖ ^ (-(5 / 2) : ℝ) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hr.le _) hA1
    have a6 := mul_le_mul_of_nonneg_left
      ((hnear hle).1.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_ge hr hle (show (-(5 / 2) : ℝ) ≤ -2 by norm_num))
        (by norm_num))) hA0
    have a7 := (hnear hle).2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- far from the origin `A |x|^{-1/6}` and `|x|^{1/7}`, `|x|^{1/4}` dominate
    have a1 := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hle (show (-(12 / 5) : ℝ) ≤ -(1 / 6) by norm_num)) hA0
    have a2 := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hle (show (-(1 / 2) : ℝ) ≤ -(1 / 6) by norm_num)) hA0
    have a3 := rpow_le_rpow_of_exponent_le hle (show (-(1 / 6) : ℝ) ≤ 1 / 7 by norm_num)
    have a4 := rpow_le_rpow_of_exponent_le hle (show (1 / 16 : ℝ) ≤ 1 / 4 by norm_num)
    have a5 := rpow_le_rpow_of_exponent_le hle (show (1 / 6 : ℝ) ≤ 1 / 4 by norm_num)
    have a6 := mul_le_mul_of_nonneg_left (hfar hle).1 hA0
    have a7 := (hfar hle).2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Boussinesq.BoundaryBlowup
