/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Upstream.PDEAtlas.Fluid.Incompressible.HalfPlane.SharpHolder.ShearVerticalWindows

/-!
# `C_{mid,1}` of `u_y` on windows of `m`, by columns

## Motivation

The constant `C₄(τ)` of Part I, Lemma 3.5 of Chen and Hou (the estimate of `u_y` in `y`) is bounded
on windows `m₀ ≤ m ≤ m₁` and on a last window `m ≥ m₀` by `C_out(m₀)`, `C_in` and the window
costs `shearVerticalWindowCost m₀ m₁` and `shearVerticalTailCost m₀` of `C_{mid,1}`
(`shearVerticalConstant_le_of_windows`). This file bounds these two costs in closed form, by
integrating the rows by columns `p` (Tonelli): the column integrals of `|Δ(p, ·)|` have the
primitive `shearColumnTail p`, and what remains are integrals in `p` with elementary primitives.

## Main definitions

* `shearColumnTail p x`: `∫_x^∞ Δ(p, q) dq`, minus PDEAtlas's `shearPotential p x`.
* `shearTransportPrimitive`, `shearRemainderPrimitive`: the primitives in `p` of the column bounds
  of the transported part and of the remainder.
* `shearColumnWindowBound κ m₁`, `shearColumnTailBound κ`: the closed bounds.

## Main results

* `shearVerticalWindowCost_le_columns`:
  `shearVerticalWindowCost m₀ m₁ ≤ shearColumnWindowBound κ m₁` for `κ > 0` with
  `(m₀² + 3) κ ≤ 2 (m₀² - 1)` and `2κ³ + κ² + 2κ ≤ m₀² - 1`.
* `shearVerticalTailCost_le_columns`: `shearVerticalTailCost m₀ ≤ shearColumnTailBound κ` under the
  same conditions on `κ`.
* `shearVerticalTerm_div_pi_le_of_bounds`: a term of `C₄(τ)/π` from bounds of its three parts.

## Proof idea

Write `s = p - 1`. On the transported part (`h_c^+(q) < p`) `Q(p, q) > 0`, so `q ≤ s_c(p)`, where
`Δ ≤ 0`, and `|p - T_y(p, q)| ≤ s`; the column integral is at most
`√s ∫_0^{s_c(p)} |Δ| = √s shearColumnTail p (s_c(p)) ≤ p/(√s (p + 1)²)`. On the remainder
(`1 < p < e(q) ≤ h_c^+(q)`) `Q < 0`, so `Δ > 0` and `q > s_c(p)`; near `p = 1` the edge forces
`q² > κ s` (`lt_sq_of_lt_horizontalShearMap`), and the column integral
`√(2p) shearColumnTail p ℓ` with `ℓ = max(s_c(p), √(κ s))` is at most
`√(2(1 + κ)) √κ √s/(2 s (s + κ))`, whose integral over `0 < s ≤ κ` is `√(2(1 + κ)) π/4`; for
`p > 1 + κ` it is at most `√(2p) p/(s (p + 1)²)`.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace IncompressibleFlow.SharpHolder

/-! ### The sign of `Δ` off the threshold `h_c^+` -/

/-- `h_c^+` is measurable. -/
theorem measurable_upperShearThreshold : Measurable upperShearThreshold := by
  have : Measurable fun q : ℝ ↦ q ^ 2 + 1 + 2 * q * Real.sqrt (q ^ 2 + 1) := by fun_prop
  exact this.sqrt

/-- `Q(p, q) > 0` for `p > h_c^+(q)`, `q > 0`. -/
theorem shearQuartic_pos_of_upperShearThreshold_lt {p q : ℝ} (hq : 0 < q)
    (h : upperShearThreshold q < p) : 0 < shearQuartic p q := by
  have hs := Real.sqrt_nonneg (q ^ 2 + 1)
  have h0 : 0 ≤ upperShearThreshold q := Real.sqrt_nonneg _
  have hp2 := mul_self_lt_mul_self h0 h
  have hu := upperShearThreshold_sq hq.le
  rw [shearQuartic_eq_upper_lower]
  exact mul_pos (by nlinarith) (by nlinarith [mul_nonneg hq.le hs])

/-- `Q(p, q) < 0` for `1 ≤ p < h_c^+(q)`, `q > 0`. -/
theorem shearQuartic_neg_of_lt_upperShearThreshold {p q : ℝ} (hq : 0 < q) (hp : 1 ≤ p)
    (h : p < upperShearThreshold q) : shearQuartic p q < 0 := by
  have hq1 : q < Real.sqrt (q ^ 2 + 1) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hp0 : 0 ≤ p := by linarith
  have hp2 := mul_self_lt_mul_self hp0 h
  have hu := upperShearThreshold_sq hq.le
  rw [shearQuartic_eq_upper_lower]
  refine mul_neg_of_neg_of_pos (by nlinarith) ?_
  nlinarith [mul_lt_mul_of_pos_left hq1 hq, mul_le_mul hp hp zero_le_one hp0]

/-- `q ≤ s_c(p)` for `p > h_c^+(q)`, `q > 0`. -/
theorem le_shearThreshold_of_upperShearThreshold_lt {p q : ℝ} (hq : 0 < q)
    (h : upperShearThreshold q < p) : q ≤ shearThreshold p :=
  le_shearThreshold_of_shearQuartic_nonneg hq.le
    (shearQuartic_pos_of_upperShearThreshold_lt hq h).le

/-- `s_c(p) < q` for `1 ≤ p < h_c^+(q)`, `q > 0`: there `Q < 0`, so `Δ > 0`. -/
theorem shearThreshold_lt_of_lt_upperShearThreshold {p q : ℝ} (hq : 0 < q) (hp : 1 ≤ p)
    (h : p < upperShearThreshold q) : shearThreshold p < q := by
  have h₂ : (p - 1) ^ 2 + q ^ 2 ≠ 0 := by positivity
  have h₃ : (p + 1) ^ 2 + q ^ 2 ≠ 0 := by positivity
  have hQ := shearQuartic_neg_of_lt_upperShearThreshold hq hp h
  have hΔ : 0 < shearDifference p q := by
    rw [shearDifference_eq h₃ h₂]
    exact div_pos (by nlinarith [mul_pos (by linarith : (0 : ℝ) < p) (neg_pos.2 hQ)])
      (by positivity)
  have := (shearDifference_pos_iff (by linarith) h₂).1 hΔ
  rwa [abs_of_pos hq] at this

/-- `Δ(p, q) ≤ 0` for `0 < q ≤ s_c(p)`, `p > 0`. -/
theorem shearDifference_nonpos_of_le_shearThreshold {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : q ≤ shearThreshold p) : shearDifference p q ≤ 0 := by
  refine not_lt.1 fun hΔ ↦ ?_
  have := (shearDifference_pos_iff hp (by positivity)).1 hΔ
  rw [abs_of_pos hq] at this
  exact absurd h (not_le.2 this)

/-! ### The columns of `|Δ|` -/

/-- `∫_x^∞ Δ(p, q) dq`, the column tail of `Δ(p, ·)` from `x`: minus PDEAtlas's primitive
`shearPotential p x` of `Δ(p, ·)`, which tends to `0` at infinity. -/
noncomputable def shearColumnTail (p x : ℝ) : ℝ :=
  -shearPotential p x

/-- `shearColumnTail p x = x/(2((p - 1)² + x²)) - x/(2((p + 1)² + x²))`. -/
theorem shearColumnTail_eq_sub (p x : ℝ) :
    shearColumnTail p x = x / (2 * ((p - 1) ^ 2 + x ^ 2)) - x / (2 * ((p + 1) ^ 2 + x ^ 2)) := by
  rw [shearColumnTail, shearPotential, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
  ring

/-- `d/dx shearColumnTail p x = -Δ(p, x)` for `p > 1`. -/
theorem hasDerivAt_shearColumnTail {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (shearColumnTail p) (-shearDifference p x) x :=
  (hasDerivAt_shearPotential (add_pos_of_pos_of_nonneg (pow_pos (by linarith) 2) (sq_nonneg x)).ne'
    (add_pos_of_pos_of_nonneg (pow_pos (by linarith : 0 < p - 1) 2) (sq_nonneg x)).ne').neg

/-- `(p - 1)² + x² > 0` for `p > 1`. -/
theorem shearColumnTail_left_pos {p : ℝ} (hp : 1 < p) (x : ℝ) : 0 < (p - 1) ^ 2 + x ^ 2 :=
  add_pos_of_pos_of_nonneg (pow_pos (by linarith) 2) (sq_nonneg x)

/-- `shearColumnTail p x = 2 p x/(((p - 1)² + x²)((p + 1)² + x²))` for `p > 1`. -/
theorem shearColumnTail_eq {p : ℝ} (hp : 1 < p) (x : ℝ) :
    shearColumnTail p x = 2 * p * x / (((p - 1) ^ 2 + x ^ 2) * ((p + 1) ^ 2 + x ^ 2)) := by
  have hA := shearColumnTail_left_pos hp x
  have hB : 0 < (p + 1) ^ 2 + x ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (by linarith) 2) (sq_nonneg x)
  rw [shearColumnTail_eq_sub, div_sub_div _ _ (mul_pos two_pos hA).ne' (mul_pos two_pos hB).ne',
    div_eq_div_iff (mul_pos (mul_pos two_pos hA) (mul_pos two_pos hB)).ne' (mul_pos hA hB).ne']
  ring

/-- `shearColumnTail p x ≥ 0` for `p > 1`, `x ≥ 0`. -/
theorem shearColumnTail_nonneg {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) : 0 ≤ shearColumnTail p x := by
  have hA := shearColumnTail_left_pos hp x
  have hB : 0 < (p + 1) ^ 2 + x ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (by linarith) 2) (sq_nonneg x)
  rw [shearColumnTail_eq hp]
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) hx) (mul_pos hA hB).le

/-- `shearColumnTail p x ≤ p/((p - 1)(p + 1)²)` for `p > 1`. -/
theorem shearColumnTail_le {p : ℝ} (hp : 1 < p) (x : ℝ) :
    shearColumnTail p x ≤ p / ((p - 1) * (p + 1) ^ 2) := by
  have hs : 0 < p - 1 := by linarith
  have hA := shearColumnTail_left_pos hp x
  have hB : 0 < (p + 1) ^ 2 + x ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (by linarith) 2) (sq_nonneg x)
  rw [shearColumnTail_eq hp, div_le_div_iff₀ (mul_pos hA hB) (mul_pos hs (pow_pos (by linarith) 2))]
  have h1 : 2 * (p - 1) * x ≤ (p - 1) ^ 2 + x ^ 2 := by nlinarith [sq_nonneg (p - 1 - x)]
  have h2 : (p + 1) ^ 2 ≤ (p + 1) ^ 2 + x ^ 2 := by nlinarith
  have h3 := mul_le_mul h1 h2 (by positivity) hA.le
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ p)]

/-- Near `p = 1`: `shearColumnTail p ℓ ≤ √κ √(p - 1)/(2(p - 1)(p - 1 + κ))` for
`1 < p ≤ 1 + κ` and `ℓ ≥ √κ √(p - 1)`, as `x ↦ x/((p - 1)² + x²)` decreases for `x ≥ p - 1`. -/
theorem shearColumnTail_le_of_near {p κ ℓ : ℝ} (hp : 1 < p) (hpκ : p ≤ 1 + κ)
    (hℓ : Real.sqrt κ * Real.sqrt (p - 1) ≤ ℓ) :
    shearColumnTail p ℓ ≤ Real.sqrt κ * Real.sqrt (p - 1) / (2 * (p - 1) * (p - 1 + κ)) := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s + 1 := ⟨p - 1, by ring⟩
  have hs0 : 0 < s := by linarith
  have hκ : 0 < κ := by linarith
  have hsκ : s ≤ κ := by linarith
  rw [add_sub_cancel_right] at hℓ ⊢
  obtain ⟨y, hy⟩ : ∃ y, y = Real.sqrt κ * Real.sqrt s := ⟨_, rfl⟩
  rw [← hy] at hℓ ⊢
  have hy2 : y ^ 2 = κ * s := by rw [hy, mul_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt hs0.le]
  have hy0 : 0 < y := hy ▸ mul_pos (Real.sqrt_pos.2 hκ) (Real.sqrt_pos.2 hs0)
  have hsy : s ≤ y := by nlinarith [mul_le_mul_of_nonneg_right hsκ hs0.le]
  have hℓ0 : 0 ≤ ℓ := hy0.le.trans hℓ
  have h3 : s * s ≤ ℓ * y := mul_le_mul (hsy.trans hℓ) hsy hs0.le hℓ0
  have h4 : ℓ * y ^ 2 = ℓ * (κ * s) := by rw [hy2]
  rw [shearColumnTail_eq_sub]
  refine (sub_le_self _ (div_nonneg hℓ0 (by positivity))).trans ?_
  rw [add_sub_cancel_right, div_le_div_iff₀
    (mul_pos two_pos (add_pos_of_pos_of_nonneg (pow_pos hs0 2) (sq_nonneg ℓ)))
    (mul_pos (mul_pos two_pos hs0) (by linarith))]
  nlinarith [mul_nonneg (sub_nonneg.2 hℓ) (sub_nonneg.2 h3)]

/-- `∫_0^{s_c(p)} |Δ(p, q)| dq = shearColumnTail p (s_c(p))` for `p > 1`: there `Δ ≤ 0`. -/
theorem lintegral_Ioc_shearDifference {p : ℝ} (hp : 1 < p) :
    ∫⁻ q in Ioc 0 (shearThreshold p), ‖shearDifference p q‖ₑ =
      ENNReal.ofReal (shearColumnTail p (shearThreshold p)) := by
  have hle : ∀ q ∈ Ioc 0 (shearThreshold p), shearDifference p q ≤ 0 :=
    fun q hq ↦ shearDifference_nonpos_of_le_shearThreshold (by linarith) hq.1 hq.2
  have e : ∀ q ∈ Ioc 0 (shearThreshold p), ‖shearDifference p q‖ₑ =
      ENNReal.ofReal (-shearDifference p q) := by
    intro q hq
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonpos (hle q hq)]
  have hs0 : 0 ≤ shearThreshold p := Real.sqrt_nonneg _
  rw [setLIntegral_congr_fun measurableSet_Ioc e, lintegral_Ioc_ofReal_deriv hs0
    (g := shearColumnTail p)
    (fun x _ ↦ (hasDerivAt_shearColumnTail hp x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_shearColumnTail hp x) (fun q hq ↦ neg_nonneg.2 (hle q hq))]
  rw [show shearColumnTail p 0 = 0 by simp [shearColumnTail_eq_sub], sub_zero]

/-- `∫_ℓ^∞ |Δ(p, q)| dq = shearColumnTail p ℓ` for `p > 1`, `ℓ ≥ s_c(p)`: there `Δ > 0`. -/
theorem lintegral_Ioi_shearDifference {p ℓ : ℝ} (hp : 1 < p) (hℓ : shearThreshold p ≤ ℓ) :
    ∫⁻ q in Ioi ℓ, ‖shearDifference p q‖ₑ = ENNReal.ofReal (shearColumnTail p ℓ) := by
  have hpos : ∀ q ∈ Ioi ℓ, 0 < shearDifference p q := by
    intro q hq
    have hq0 : 0 < q := lt_of_le_of_lt ((Real.sqrt_nonneg _).trans hℓ) hq
    refine (shearDifference_pos_iff (by linarith) (by positivity)).2 ?_
    rw [abs_of_pos hq0]
    exact hℓ.trans_lt hq
  have e : ∀ q ∈ Ioi ℓ, ‖shearDifference p q‖ₑ = ENNReal.ofReal (shearDifference p q) := by
    intro q hq
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (hpos q hq)]
  have hlim : Tendsto (fun x ↦ -shearColumnTail p x) atTop (𝓝 0) :=
    (tendsto_shearPotential p).congr fun x ↦ by simp [shearColumnTail]
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_Ioi_ofReal_deriv (l := 0)
    (g := fun x ↦ -shearColumnTail p x)
    (fun x _ ↦ (hasDerivAt_shearColumnTail hp x).neg.congr_deriv (neg_neg _))
    (fun q hq ↦ (hpos q hq).le) hlim, zero_sub, neg_neg]

/-! ### Primitives in `p` -/

/-- The lower integral of a nonnegative derivative over `(a, ∞)` is at most `L - g(a)` when
`g ≤ L`. -/
theorem lintegral_Ioi_ofReal_deriv_le {g g' : ℝ → ℝ} {a L : ℝ} (hcont : ContinuousOn g (Ici a))
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x) (hpos : ∀ x ∈ Ioi a, 0 ≤ g' x)
    (hL : ∀ x ∈ Ici a, g x ≤ L) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (g' x) ≤ ENNReal.ofReal (L - g a) := by
  have hU : ⋃ n : ℕ, Ioc a (a + n) = Ioi a :=
    iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ ↦ (exists_nat_ge (x - a)).imp fun n hn ↦ by linarith
  have hd : Directed (· ⊆ ·) fun n : ℕ ↦ Ioc a (a + n) :=
    Monotone.directed_le fun i j hij ↦ Ioc_subset_Ioc_right
      (by have := (Nat.cast_le (α := ℝ)).2 hij; linarith)
  rw [← hU, setLIntegral_iUnion_of_directed _ hd]
  refine iSup_le fun n ↦ ?_
  have hn : a ≤ a + n := le_add_of_nonneg_right n.cast_nonneg
  rw [lintegral_Ioc_ofReal_deriv hn (hcont.mono Icc_subset_Ici_self)
    (fun x hx ↦ hderiv x hx.1) (fun x hx ↦ hpos x hx.1)]
  exact ENNReal.ofReal_le_ofReal (by linarith [hL (a + n) hn])

/-- `g a ≤ g b` for `g` continuous on `[a, b]` with a nonnegative derivative inside. -/
private theorem le_of_hasDerivAt_nonneg_Icc {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ g' x) : g a ≤ g b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hcont
    (by rw [interior_Icc]; exact fun x hx ↦ (hderiv x hx).hasDerivWithinAt)
    (by rw [interior_Icc]; exact hpos) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- The primitive `(3√2/4) arctan(√(p - 1)/√2) - √(p - 1)/(2(p + 1))` of the column bound
`p/(√(p - 1)(p + 1)²)` of the transported part. -/
noncomputable def shearTransportPrimitive (p : ℝ) : ℝ :=
  3 * Real.sqrt 2 / 4 * Real.arctan (Real.sqrt (p - 1) / Real.sqrt 2) -
    Real.sqrt (p - 1) / (2 * (p + 1))

/-- `d/dp shearTransportPrimitive p = p/(√(p - 1)(p + 1)²)` for `p > 1`. -/
theorem hasDerivAt_shearTransportPrimitive {p : ℝ} (hp : 1 < p) :
    HasDerivAt shearTransportPrimitive (p / (Real.sqrt (p - 1) * (p + 1) ^ 2)) p := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ p = r ^ 2 + 1 :=
    ⟨Real.sqrt (p - 1), Real.sqrt_pos.2 (by linarith), by rw [Real.sq_sqrt (by linarith)]; ring⟩
  have hs := ((hasDerivAt_id' (r ^ 2 + 1)).sub_const 1).sqrt
    (by rw [add_sub_cancel_right]; exact (pow_pos hr 2).ne')
  have h1 := ((hs.div_const (Real.sqrt 2)).arctan).const_mul (3 * Real.sqrt 2 / 4)
  have h2 := hs.div (((hasDerivAt_id' (r ^ 2 + 1)).add_const 1).const_mul 2)
    (by positivity : 2 * (r ^ 2 + 1 + 1) ≠ 0)
  refine (h1.sub h2).congr_deriv ?_
  have hw : 0 < Real.sqrt 2 := by positivity
  rw [add_sub_cancel_right, Real.sqrt_sq hr.le, div_pow, Real.sq_sqrt zero_le_two]
  field_simp
  ring

/-- `shearTransportPrimitive 1 = 0`. -/
theorem shearTransportPrimitive_one : shearTransportPrimitive 1 = 0 := by
  simp [shearTransportPrimitive]

/-- `shearTransportPrimitive` is continuous on `p ≥ 1`. -/
theorem continuousOn_shearTransportPrimitive : ContinuousOn shearTransportPrimitive (Ici 1) := by
  refine ContinuousOn.sub (Continuous.continuousOn ?_) (ContinuousOn.div (by fun_prop)
    (by fun_prop) fun x (hx : 1 ≤ x) ↦ (by linarith : (0 : ℝ) < 2 * (x + 1)).ne')
  exact continuous_const.mul (Real.continuous_arctan.comp (by fun_prop))

/-- `shearTransportPrimitive p ≤ (3√2/4)(π/2)` for `p ≥ 1`. -/
theorem shearTransportPrimitive_le {p : ℝ} (hp : 1 ≤ p) :
    shearTransportPrimitive p ≤ 3 * Real.sqrt 2 / 4 * (Real.pi / 2) := by
  have h := Real.arctan_lt_pi_div_two (Real.sqrt (p - 1) / Real.sqrt 2)
  have h0 : 0 ≤ Real.sqrt (p - 1) / (2 * (p + 1)) := div_nonneg (Real.sqrt_nonneg _) (by linarith)
  unfold shearTransportPrimitive
  nlinarith [mul_le_mul_of_nonneg_left h.le (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 2 / 4)]

/-- `shearTransportPrimitive p ≥ 0` for `p ≥ 1`. -/
theorem shearTransportPrimitive_nonneg {p : ℝ} (hp : 1 ≤ p) : 0 ≤ shearTransportPrimitive p := by
  rw [← shearTransportPrimitive_one]
  exact le_of_hasDerivAt_nonneg_Icc (g' := fun x ↦ x / (Real.sqrt (x - 1) * (x + 1) ^ 2)) hp
    (continuousOn_shearTransportPrimitive.mono Icc_subset_Ici_self)
    (fun x hx ↦ hasDerivAt_shearTransportPrimitive hx.1)
    (fun x hx ↦ div_nonneg (by linarith [hx.1]) (by positivity))

/-- The primitive `2√2 (log((√p - 1)/(√p + 1))/8 + arctan(√p)/2 - √p/(4(p + 1)))` of the column
bound `√(2p) p/((p - 1)(p + 1)²)` of the remainder, for `p > 1`. -/
noncomputable def shearRemainderPrimitive (p : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (Real.log ((Real.sqrt p - 1) / (Real.sqrt p + 1)) / 8 +
    Real.arctan (Real.sqrt p) / 2 - Real.sqrt p / (4 * (p + 1)))

/-- `d/dp shearRemainderPrimitive p = √(2p) p/((p - 1)(p + 1)²)` for `p > 1`. -/
theorem hasDerivAt_shearRemainderPrimitive {p : ℝ} (hp : 1 < p) :
    HasDerivAt shearRemainderPrimitive (Real.sqrt (2 * p) * p / ((p - 1) * (p + 1) ^ 2)) p := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 1 < u ∧ p = u ^ 2 :=
    ⟨Real.sqrt p, by rw [Real.lt_sqrt zero_le_one, one_pow]; exact hp,
      (Real.sq_sqrt (by linarith)).symm⟩
  have hu0 : 0 < u := by linarith
  have hs := (hasDerivAt_id' (u ^ 2)).sqrt (by positivity)
  simp only [Real.sqrt_sq hu0.le] at hs
  have hl := ((hs.sub_const 1).div (hs.add_const 1)
    (by rw [Real.sqrt_sq hu0.le]; exact (by linarith : (0 : ℝ) < u + 1).ne')).log
    (by
      simp only [Pi.div_apply, Real.sqrt_sq hu0.le]
      exact (div_pos (by linarith) (by linarith)).ne')
  have h2 := hs.div (((hasDerivAt_id' (u ^ 2)).add_const 1).const_mul 4)
    (by positivity : 4 * (u ^ 2 + 1) ≠ 0)
  refine ((((hl.div_const 8).add (hs.arctan.div_const 2)).sub h2).const_mul
    (2 * Real.sqrt 2)).congr_deriv ?_
  have h1 : u - 1 ≠ 0 := by linarith
  have h1' : u + 1 ≠ 0 := by linarith
  have h1'' : u ^ 2 - 1 ≠ 0 := by nlinarith
  rw [Real.sqrt_mul zero_le_two]
  simp only [Pi.div_apply, Real.sqrt_sq hu0.le]
  field_simp
  ring

/-- `shearRemainderPrimitive p ≤ √2 π/2` for `p > 1`. -/
theorem shearRemainderPrimitive_le {p : ℝ} (hp : 1 < p) :
    shearRemainderPrimitive p ≤ Real.sqrt 2 * Real.pi / 2 := by
  have hu : 1 < Real.sqrt p := by rw [Real.lt_sqrt zero_le_one, one_pow]; exact hp
  have hlog : Real.log ((Real.sqrt p - 1) / (Real.sqrt p + 1)) ≤ 0 :=
    Real.log_nonpos (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).2 (by linarith))
  have ha := Real.arctan_lt_pi_div_two (Real.sqrt p)
  have h0 : 0 ≤ Real.sqrt p / (4 * (p + 1)) := div_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hw : 0 < 2 * Real.sqrt 2 := by positivity
  unfold shearRemainderPrimitive
  have : Real.log ((Real.sqrt p - 1) / (Real.sqrt p + 1)) / 8 + Real.arctan (Real.sqrt p) / 2 -
      Real.sqrt p / (4 * (p + 1)) ≤ Real.pi / 4 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left this hw.le]

/-- `shearRemainderPrimitive` grows on `p > 1`. -/
theorem shearRemainderPrimitive_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    shearRemainderPrimitive x ≤ shearRemainderPrimitive y :=
  le_of_hasDerivAt_nonneg_Icc (g' := fun z ↦ Real.sqrt (2 * z) * z / ((z - 1) * (z + 1) ^ 2)) hxy
    (fun z hz ↦
      (hasDerivAt_shearRemainderPrimitive (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hasDerivAt_shearRemainderPrimitive (hx.trans hz.1))
    (fun z hz ↦ div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith [hz.1]))
      (mul_nonneg (by linarith [hz.1]) (sq_nonneg _)))

/-- `d/dp arctan(√(p - 1)/√κ) = √κ √(p - 1)/(2(p - 1)(p - 1 + κ))` for `p > 1`, `κ > 0`. -/
theorem hasDerivAt_arctan_sqrt_sub_one_div {κ p : ℝ} (hκ : 0 < κ) (hp : 1 < p) :
    HasDerivAt (fun p ↦ Real.arctan (Real.sqrt (p - 1) / Real.sqrt κ))
      (Real.sqrt κ * Real.sqrt (p - 1) / (2 * (p - 1) * (p - 1 + κ))) p := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ p = r ^ 2 + 1 :=
    ⟨Real.sqrt (p - 1), Real.sqrt_pos.2 (by linarith), by rw [Real.sq_sqrt (by linarith)]; ring⟩
  obtain ⟨k, hk, rfl⟩ : ∃ k, 0 < k ∧ κ = k ^ 2 :=
    ⟨Real.sqrt κ, Real.sqrt_pos.2 hκ, (Real.sq_sqrt hκ.le).symm⟩
  have h := ((((hasDerivAt_id' (r ^ 2 + 1)).sub_const 1).sqrt
    (by rw [add_sub_cancel_right]; exact (pow_pos hr 2).ne')).div_const (Real.sqrt (k ^ 2))).arctan
  refine h.congr_deriv ?_
  rw [add_sub_cancel_right, Real.sqrt_sq hr.le, Real.sqrt_sq hk.le]
  field_simp
  ring

/-- `∫_1^{1 + κ} √κ √(p - 1)/(2(p - 1)(p - 1 + κ)) dp = π/4` for `κ > 0`. -/
theorem lintegral_Ioc_sqrt_div_near {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ p in Ioc 1 (1 + κ), ENNReal.ofReal
      (Real.sqrt κ * Real.sqrt (p - 1) / (2 * (p - 1) * (p - 1 + κ))) =
        ENNReal.ofReal (Real.pi / 4) := by
  rw [lintegral_Ioc_ofReal_deriv (by linarith)
    (g := fun p ↦ Real.arctan (Real.sqrt (p - 1) / Real.sqrt κ))
    (Real.continuous_arctan.comp (by fun_prop)).continuousOn
    (fun x hx ↦ hasDerivAt_arctan_sqrt_sub_one_div hκ hx.1)
    (fun x hx ↦ div_nonneg (by positivity)
      (mul_nonneg (mul_nonneg zero_le_two (by linarith [hx.1])) (by linarith [hx.1])))]
  have hk : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  rw [add_sub_cancel_left, div_self hk, Real.arctan_one, sub_self, Real.sqrt_zero, zero_div,
    Real.arctan_zero, sub_zero]

/-! ### The rows by columns -/

/-- The section at `p` of an indicator lies below the integral over a set `T` containing the
section. -/
theorem lintegral_indicator_section_le {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ≥0∞} {T : Set ℝ}
    (hT : MeasurableSet T) {p : ℝ} (h : ∀ q, (q, p) ∈ S → q ∈ T) :
    ∫⁻ q, S.indicator f (q, p) ≤ ∫⁻ q in T, f (q, p) := by
  rw [← lintegral_indicator hT]
  refine lintegral_mono fun q ↦ ?_
  by_cases hq : (q, p) ∈ S
  · rw [indicator_of_mem hq, indicator_of_mem (h q hq)]
  · rw [indicator_of_notMem hq]
    exact zero_le

/-- **The transported part by columns**: for a measurable set `P` of `p`,
`∫_{q > 0} ∫_{(h_c^+(q), ∞) ∩ P} |Δ| |p - T_y(p, q)|^{1/2} dp dq ≤
∫_{(1, ∞) ∩ P} p/(√(p - 1)(p + 1)²) dp`. -/
theorem lintegral_shearTransport_le_columns {P : Set ℝ} (hP : MeasurableSet P) :
    ∫⁻ q in Ioi 0, ∫⁻ p in Ioi (upperShearThreshold q) ∩ P,
        ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ)) ≤
      ∫⁻ p in Ioi 1 ∩ P, ENNReal.ofReal (p / (Real.sqrt (p - 1) * (p + 1) ^ 2)) := by
  set S : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ upperShearThreshold x.1 < x.2 ∧ x.2 ∈ P} with hS
  set f : ℝ × ℝ → ℝ≥0∞ :=
    fun x ↦ ‖shearDifference x.2 x.1‖ₑ * ENNReal.ofReal (Real.sqrt (x.2 - 1)) with hf
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt (measurable_upperShearThreshold.comp measurable_fst) measurable_snd).inter
        (hP.preimage measurable_snd))
  have hfm : Measurable f :=
    (measurable_shearDifference.comp (measurable_snd.prodMk measurable_fst)).eNorm.mul
      (measurable_snd.sub_const 1).sqrt.ennreal_ofReal
  -- the rows: `h_c^+(q) < p` gives `|p - T_y(p, q)| ≤ p - 1`
  have hrow : ∀ q ∈ Ioi (0 : ℝ), ∫⁻ p in Ioi (upperShearThreshold q) ∩ P,
      ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ)) ≤
        ∫⁻ p, S.indicator f (q, p) := by
    intro q hq
    rw [← lintegral_indicator (measurableSet_Ioi.inter hP)]
    refine lintegral_mono fun p ↦ ?_
    by_cases hp : p ∈ Ioi (upperShearThreshold q) ∩ P
    · have hD : (p, q) ∈ upperShearDomain := ⟨hq, hp.1⟩
      have hT1 := one_lt_horizontalShearMap hD
      have hTh := horizontalShearMap_lt_upperShearThreshold hD
      have hp1 : upperShearThreshold q < p := hp.1
      rw [indicator_of_mem hp, indicator_of_mem (show (q, p) ∈ S from ⟨hq, hp.1, hp.2⟩)]
      simp only [hf]
      gcongr ‖_‖ₑ * ENNReal.ofReal ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)
    · rw [indicator_of_notMem hp]
      positivity
  -- the columns: `q ∈ (0, s_c(p)]`
  have hcol : ∀ p, ∫⁻ q, S.indicator f (q, p) ≤ (Ioi 1 ∩ P).indicator
      (fun p ↦ ENNReal.ofReal (p / (Real.sqrt (p - 1) * (p + 1) ^ 2))) p := by
    intro p
    by_cases hp : p ∈ Ioi 1 ∩ P
    · rw [indicator_of_mem hp]
      have hp1 : 1 < p := hp.1
      have hr0 : 0 < Real.sqrt (p - 1) := Real.sqrt_pos.2 (by linarith)
      refine (lintegral_indicator_section_le (S := S) (f := f) (T := Ioc 0 (shearThreshold p))
        measurableSet_Ioc fun q (hq : (q, p) ∈ S) ↦
          ⟨hq.1, le_shearThreshold_of_upperShearThreshold_lt hq.1 hq.2.1⟩).trans ?_
      simp only [hf]
      have hs0 : 0 ≤ shearThreshold p := Real.sqrt_nonneg _
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_shearDifference hp1,
        ← ENNReal.ofReal_mul (shearColumnTail_nonneg hp1 hs0)]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
        (shearColumnTail_le hp1 _) hr0.le).trans (le_of_eq ?_))
      have hsq : Real.sqrt (p - 1) * Real.sqrt (p - 1) = p - 1 := Real.mul_self_sqrt (by linarith)
      have hp2 : (0 : ℝ) < (p + 1) ^ 2 := pow_pos (by linarith) 2
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_pos (by linarith) hp2).ne'
        (mul_pos hr0 hp2).ne']
      linear_combination (p * (p + 1) ^ 2) * hsq
    · rw [indicator_of_notMem hp]
      have h0 : ∀ q, S.indicator f (q, p) = 0 := fun q ↦ indicator_of_notMem
        (fun h : (q, p) ∈ S ↦ hp ⟨(one_le_upperShearThreshold h.1.le).trans_lt h.2.1, h.2.2⟩) _
      simp only [h0, lintegral_zero, le_refl]
  calc ∫⁻ q in Ioi 0, ∫⁻ p in Ioi (upperShearThreshold q) ∩ P,
        ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ))
      ≤ ∫⁻ q in Ioi 0, ∫⁻ p, S.indicator f (q, p) := setLIntegral_mono' measurableSet_Ioi hrow
    _ ≤ ∫⁻ q, ∫⁻ p, S.indicator f (q, p) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ p, ∫⁻ q, S.indicator f (q, p) :=
        lintegral_lintegral_swap ((hfm.indicator hSm).comp_aemeasurable aemeasurable_id)
    _ ≤ ∫⁻ p, (Ioi 1 ∩ P).indicator
          (fun p ↦ ENNReal.ofReal (p / (Real.sqrt (p - 1) * (p + 1) ^ 2))) p := lintegral_mono hcol
    _ = _ := lintegral_indicator (measurableSet_Ioi.inter hP) _

/-- **The cut near `p = 1`**: for `q > 0` and `1 < p ≤ 1 + κ` with `p < T_y(m₀, q)` whenever
`h_c^+(q) < m₀`, `κ (p - 1) < q²`, when `κ > 0`, `(m₀² + 3) κ ≤ 2 (m₀² - 1)` and
`2κ³ + κ² + 2κ ≤ m₀² - 1`. With `X = q²` and `s = p - 1`, `p < T_y(m₀, q)` is
`f(X) = 3X² + (m₀² + 2 + p²) X - (m₀² - 1)(p² - 1) > 0`, while `f(κ s) = s g(s)` with `g` convex,
`g(0) ≤ 0` and `g(κ) ≤ 0`; and `h_c^+(q) ≥ m₀` forces `q > κ`. -/
theorem lt_sq_of_lt_horizontalShearMap {m₀ κ p q : ℝ} (hm₀ : 1 < m₀) (hκ : 0 < κ)
    (h₀ : (m₀ ^ 2 + 3) * κ ≤ 2 * (m₀ ^ 2 - 1)) (h₁ : 2 * κ ^ 3 + κ ^ 2 + 2 * κ ≤ m₀ ^ 2 - 1)
    (hq : 0 < q) (hp : 1 < p) (hpκ : p ≤ 1 + κ)
    (h : upperShearThreshold q < m₀ → p < horizontalShearMap m₀ q) : κ * (p - 1) < q ^ 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s + 1 := ⟨p - 1, by ring⟩
  rw [add_sub_cancel_right]
  have hs0 : 0 < s := by linarith
  have hsκ : s ≤ κ := by linarith
  by_contra hX
  push Not at hX
  have hu := upperShearThreshold_sq hq.le
  have hu0 : 0 ≤ upperShearThreshold q := Real.sqrt_nonneg _
  have hsq : 0 ≤ q * Real.sqrt (q ^ 2 + 1) := mul_nonneg hq.le (Real.sqrt_nonneg _)
  rcases lt_or_ge (upperShearThreshold q) m₀ with hup | hup
  · have hT := h hup
    have hden : 0 < m₀ ^ 2 - q ^ 2 - 1 := by nlinarith [mul_self_lt_mul_self hu0 hup]
    rw [horizontalShearMap, horizontalShearMap_radicand, Real.lt_sqrt (by linarith),
      lt_div_iff₀ hden] at hT
    -- `g(s) = κ s² + (3κ² + 2κ - (m₀² - 1)) s + (m₀² + 3) κ - 2 (m₀² - 1) ≤ 0` by convexity
    have key : κ * (κ * s ^ 2 + (3 * κ ^ 2 + 2 * κ - (m₀ ^ 2 - 1)) * s + (m₀ ^ 2 + 3) * κ -
        2 * (m₀ ^ 2 - 1)) = (κ - s) * ((m₀ ^ 2 + 3) * κ - 2 * (m₀ ^ 2 - 1)) +
        s * (4 * κ ^ 3 + 2 * κ ^ 2 + 4 * κ - 2 * (m₀ ^ 2 - 1)) + κ ^ 2 * s * (s - κ) := by ring
    have t1 : (κ - s) * ((m₀ ^ 2 + 3) * κ - 2 * (m₀ ^ 2 - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have t2 : s * (4 * κ ^ 3 + 2 * κ ^ 2 + 4 * κ - 2 * (m₀ ^ 2 - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs0.le (by linarith)
    have t3 : κ ^ 2 * s * (s - κ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hg : κ * s ^ 2 + (3 * κ ^ 2 + 2 * κ - (m₀ ^ 2 - 1)) * s + (m₀ ^ 2 + 3) * κ -
        2 * (m₀ ^ 2 - 1) ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hκ hc
      linarith
    -- `f(X) ≤ f(κ s) = s g(s) ≤ 0`
    have hf1 := mul_nonneg (sub_nonneg.2 hX)
      (by nlinarith [mul_pos hκ hs0, sq_nonneg q, sq_nonneg (s + 1)] :
        (0 : ℝ) ≤ 3 * (κ * s + q ^ 2) + (m₀ ^ 2 - 1) + 3 + (s + 1) ^ 2)
    have hf2 := mul_nonpos_of_nonneg_of_nonpos hs0.le hg
    nlinarith [hf1, hf2]
  · have hr : Real.sqrt (q ^ 2 + 1) ≤ 1 + q ^ 2 / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg q]⟩
    have hm := mul_self_le_mul_self (by linarith) hup
    have hqκ : q ≤ κ := by nlinarith
    have h3 : q ^ 3 ≤ κ ^ 3 := pow_le_pow_left₀ hq.le hqκ 3
    nlinarith [mul_le_mul_of_nonneg_left hr hq.le, pow_pos hκ 3, mul_le_mul hqκ hqκ hq.le hκ.le]

/-- **The remainder by columns**: for a measurable edge `e` and a measurable set `P` of `p` such
that every point `(q, p)` with `q > 0` and `1 < p < e(q)` has `p < h_c^+(q)`, `p ∈ P` and
`κ (p - 1) < q²` if `p ≤ 1 + κ`,
`∫_{q > 0} ∫_1^{e(q)} |Δ| (2p)^{1/2} dp dq ≤ √(2(1 + κ)) π/4 +
∫_{(1 + κ, ∞) ∩ P} √(2p) p/((p - 1)(p + 1)²) dp`. -/
theorem lintegral_shearRemainder_le_columns {e : ℝ → ℝ} (he : Measurable e) {P : Set ℝ}
    (hP : MeasurableSet P) {κ : ℝ} (hκ : 0 < κ)
    (hreg : ∀ q p, 0 < q → 1 < p → p < e q →
      p < upperShearThreshold q ∧ p ∈ P ∧ (p ≤ 1 + κ → κ * (p - 1) < q ^ 2)) :
    ∫⁻ q in Ioi 0, ∫⁻ p in Ioo 1 (e q),
        ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal (Real.sqrt (2 * (1 + κ)) * (Real.pi / 4)) +
        ∫⁻ p in Ioi (1 + κ) ∩ P,
          ENNReal.ofReal (Real.sqrt (2 * p) * p / ((p - 1) * (p + 1) ^ 2)) := by
  set c := Real.sqrt (2 * (1 + κ))
  set S : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ 1 < x.2 ∧ x.2 < e x.1} with hS
  set f : ℝ × ℝ → ℝ≥0∞ :=
    fun x ↦ ‖shearDifference x.2 x.1‖ₑ * ENNReal.ofReal ((2 * x.2) ^ (1 / 2 : ℝ)) with hf
  set g₁ : ℝ → ℝ := fun p ↦ c * (Real.sqrt κ * Real.sqrt (p - 1) / (2 * (p - 1) * (p - 1 + κ)))
  set g₂ : ℝ → ℝ := fun p ↦ Real.sqrt (2 * p) * p / ((p - 1) * (p + 1) ^ 2)
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (he.comp measurable_fst)))
  have hfm : Measurable f :=
    (measurable_shearDifference.comp (measurable_snd.prodMk measurable_fst)).eNorm.mul
      ((measurable_snd.const_mul 2).pow_const _).ennreal_ofReal
  have hrow : ∀ q ∈ Ioi (0 : ℝ), ∫⁻ p in Ioo 1 (e q),
      ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ)) ≤
        ∫⁻ p, S.indicator f (q, p) := by
    intro q hq
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun p ↦ ?_
    by_cases hp : p ∈ Ioo 1 (e q)
    · rw [indicator_of_mem hp, indicator_of_mem (show (q, p) ∈ S from ⟨hq, hp.1, hp.2⟩)]
    · rw [indicator_of_notMem hp]
      exact zero_le
  -- the columns
  have hcol : ∀ p, ∫⁻ q, S.indicator f (q, p) ≤
      (Ioc 1 (1 + κ)).indicator (fun p ↦ ENNReal.ofReal (g₁ p)) p +
        (Ioi (1 + κ) ∩ P).indicator (fun p ↦ ENNReal.ofReal (g₂ p)) p := by
    intro p
    by_cases hp1 : 1 < p
    swap
    · have h0 : ∀ q, S.indicator f (q, p) = 0 := fun q ↦
        indicator_of_notMem (fun h : (q, p) ∈ S ↦ hp1 h.2.1) _
      simp only [h0, lintegral_zero, zero_le]
    have hp0 : 0 ≤ 2 * p := by linarith
    have hsq : ((2 * p) ^ (1 / 2 : ℝ)) = Real.sqrt (2 * p) := (Real.sqrt_eq_rpow _).symm
    -- the column integral from `ℓ ≥ s_c(p)` containing the section
    have hcolℓ : ∀ ℓ, shearThreshold p ≤ ℓ → (∀ q, (q, p) ∈ S → ℓ < q) →
        ∫⁻ q, S.indicator f (q, p) ≤
          ENNReal.ofReal (shearColumnTail p ℓ * Real.sqrt (2 * p)) := by
      intro ℓ hℓ hsec
      refine (lintegral_indicator_section_le (S := S) (f := f) (T := Ioi ℓ) measurableSet_Ioi
        hsec).trans
        (le_of_eq ?_)
      simp only [hf, hsq]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_shearDifference hp1 hℓ,
        ← ENNReal.ofReal_mul (shearColumnTail_nonneg hp1 ((Real.sqrt_nonneg _).trans hℓ))]
    have hsc : ∀ q, (q, p) ∈ S → shearThreshold p < q := fun q h ↦
      shearThreshold_lt_of_lt_upperShearThreshold h.1 hp1.le (hreg q p h.1 h.2.1 h.2.2).1
    by_cases hpκ : p ≤ 1 + κ
    · have hp' : p ∈ Ioc 1 (1 + κ) := ⟨hp1, hpκ⟩
      rw [indicator_of_mem hp',
        indicator_of_notMem (fun h : p ∈ Ioi (1 + κ) ∩ P ↦ not_lt.2 hpκ h.1), add_zero]
      have hy : ∀ q, (q, p) ∈ S → Real.sqrt κ * Real.sqrt (p - 1) < q := by
        intro q h
        have hq0 : 0 < q := h.1
        have hX := (hreg q p h.1 h.2.1 h.2.2).2.2 hpκ
        rw [← Real.sqrt_mul hκ.le, ← Real.sqrt_sq hq0.le]
        exact Real.sqrt_lt_sqrt (mul_pos hκ (by linarith)).le hX
      refine (hcolℓ (max (shearThreshold p) (Real.sqrt κ * Real.sqrt (p - 1))) (le_max_left _ _)
        fun q h ↦ max_lt (hsc q h) (hy q h)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hb := shearColumnTail_le_of_near hp1 hpκ
        (le_max_right (shearThreshold p) (Real.sqrt κ * Real.sqrt (p - 1)))
      have hc : Real.sqrt (2 * p) ≤ c := Real.sqrt_le_sqrt (by linarith)
      have h0 := shearColumnTail_nonneg hp1 ((Real.sqrt_nonneg _).trans
        (le_max_left (shearThreshold p) (Real.sqrt κ * Real.sqrt (p - 1))))
      calc shearColumnTail p (max (shearThreshold p) (Real.sqrt κ * Real.sqrt (p - 1))) *
            Real.sqrt (2 * p)
          ≤ Real.sqrt κ * Real.sqrt (p - 1) / (2 * (p - 1) * (p - 1 + κ)) * c :=
            mul_le_mul hb hc (Real.sqrt_nonneg _) (h0.trans hb)
        _ = g₁ p := mul_comm _ _
    · have hp' : p ∉ Ioc 1 (1 + κ) := fun h ↦ hpκ h.2
      rw [indicator_of_notMem hp', zero_add]
      by_cases hP' : p ∈ P
      · rw [indicator_of_mem (show p ∈ Ioi (1 + κ) ∩ P from ⟨not_le.1 hpκ, hP'⟩)]
        refine (hcolℓ (shearThreshold p) le_rfl hsc).trans (ENNReal.ofReal_le_ofReal ?_)
        calc shearColumnTail p (shearThreshold p) * Real.sqrt (2 * p)
            ≤ p / ((p - 1) * (p + 1) ^ 2) * Real.sqrt (2 * p) :=
              mul_le_mul_of_nonneg_right (shearColumnTail_le hp1 _)
                (Real.sqrt_nonneg _)
          _ = g₂ p := by simp only [g₂]; ring
      · rw [indicator_of_notMem (fun h : p ∈ Ioi (1 + κ) ∩ P ↦ hP' h.2)]
        have h0 : ∀ q, S.indicator f (q, p) = 0 := fun q ↦
          indicator_of_notMem (fun h : (q, p) ∈ S ↦ hP' (hreg q p h.1 h.2.1 h.2.2).2.1) _
        simp only [h0, lintegral_zero, le_refl]
  have hg₁ : Measurable fun p ↦ ENNReal.ofReal (g₁ p) := by
    simp only [g₁]
    exact Measurable.ennreal_ofReal (by fun_prop)
  have hint₁ : ∫⁻ p in Ioc 1 (1 + κ), ENNReal.ofReal (g₁ p) =
      ENNReal.ofReal (c * (Real.pi / 4)) := by
    simp only [g₁]
    rw [setLIntegral_congr_fun measurableSet_Ioc
        (fun p _ ↦ ENNReal.ofReal_mul (Real.sqrt_nonneg _)),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_sqrt_div_near hκ,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  calc ∫⁻ q in Ioi 0, ∫⁻ p in Ioo 1 (e q),
        ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ))
      ≤ ∫⁻ q in Ioi 0, ∫⁻ p, S.indicator f (q, p) := setLIntegral_mono' measurableSet_Ioi hrow
    _ ≤ ∫⁻ q, ∫⁻ p, S.indicator f (q, p) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ p, ∫⁻ q, S.indicator f (q, p) :=
        lintegral_lintegral_swap ((hfm.indicator hSm).comp_aemeasurable aemeasurable_id)
    _ ≤ ∫⁻ p, ((Ioc 1 (1 + κ)).indicator (fun p ↦ ENNReal.ofReal (g₁ p)) p +
          (Ioi (1 + κ) ∩ P).indicator (fun p ↦ ENNReal.ofReal (g₂ p)) p) := lintegral_mono hcol
    _ = _ := by
        rw [lintegral_add_left (hg₁.indicator measurableSet_Ioc),
          lintegral_indicator measurableSet_Ioc, lintegral_indicator (measurableSet_Ioi.inter hP),
          hint₁]

/-! ### The windows -/

/-- The facts on a point `(q, p)` of the remainder of a window `[m₀, m₁]`: `p < h_c^+(q)`,
`p < m₁`, and `p < T_y(m₀, q)` when `h_c^+(q) < m₀`. -/
theorem lt_of_lt_shearMidEdgeBound {m₀ m₁ p q : ℝ} (hm : m₀ ≤ m₁) (hq : 0 < q)
    (he : p < shearMidEdgeBound m₀ m₁ q) :
    p < upperShearThreshold q ∧ p < m₁ ∧
      (upperShearThreshold q < m₀ → p < horizontalShearMap m₀ q) := by
  unfold shearMidEdgeBound at he
  split_ifs at he with h
  · have hT := horizontalShearMap_lt_upperShearThreshold (show (m₀, q) ∈ upperShearDomain from
      ⟨hq, h⟩)
    exact ⟨he.trans hT, by linarith, fun _ ↦ he⟩
  · exact ⟨he.trans_le (min_le_left _ _), he.trans_le (min_le_right _ _), fun h' ↦ absurd h' h⟩

/-- The facts on a point `(q, p)` of the remainder of the last window `m ≥ m₀`: `p < h_c^+(q)`,
and `p < T_y(m₀, q)` when `h_c^+(q) < m₀`. -/
theorem lt_of_lt_shearMidTailEdge {m₀ p q : ℝ} (hq : 0 < q)
    (he : p < if upperShearThreshold q < m₀ then horizontalShearMap m₀ q
      else upperShearThreshold q) :
    p < upperShearThreshold q ∧ (upperShearThreshold q < m₀ → p < horizontalShearMap m₀ q) := by
  split_ifs at he with h
  · exact ⟨he.trans (horizontalShearMap_lt_upperShearThreshold
      (show (m₀, q) ∈ upperShearDomain from ⟨hq, h⟩)), fun _ ↦ he⟩
  · exact ⟨he, fun h' ↦ absurd h' h⟩

/-- The closed bound of the cost of a window `[m₀, m₁]`: `2(2 G_T(m₁) + √(2(1 + κ)) π/4 +
G_R(m₁) - G_R(1 + κ))`, with `G_T = shearTransportPrimitive`, `G_R = shearRemainderPrimitive`. -/
noncomputable def shearColumnWindowBound (κ m₁ : ℝ) : ℝ :=
  2 * (2 * shearTransportPrimitive m₁ + Real.sqrt (2 * (1 + κ)) * (Real.pi / 4) +
    (shearRemainderPrimitive m₁ - shearRemainderPrimitive (1 + κ)))

/-- The closed bound of the cost of the last window: `2(2 (3√2/4)(π/2) + √(2(1 + κ)) π/4 +
√2 π/2 - G_R(1 + κ))`. -/
noncomputable def shearColumnTailBound (κ : ℝ) : ℝ :=
  2 * (2 * (3 * Real.sqrt 2 / 4 * (Real.pi / 2)) + Real.sqrt (2 * (1 + κ)) * (Real.pi / 4) +
    (Real.sqrt 2 * Real.pi / 2 - shearRemainderPrimitive (1 + κ)))

/-- The measurable parts of the window costs. -/
theorem measurable_shearMidTransport (b : ℝ → ℝ) (hb : Measurable b) :
    Measurable fun q ↦ ∫⁻ p in Ioo (upperShearThreshold q) (b q),
      ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ)) :=
  measurable_setLIntegral_Ioo measurable_upperShearThreshold hb
    (measurable_shearDifference.eNorm.mul
      ((continuous_abs.measurable.comp (measurable_fst.sub measurable_horizontalShearMap)).pow_const
        _).ennreal_ofReal)

/-- The cut `κ` lies below `m₀ - 1`: `(1 + κ)² + 2κ³ ≤ m₀²`. -/
theorem one_add_lt_of_cut {m₀ κ : ℝ} (hm₀ : 1 < m₀) (hκ : 0 < κ)
    (h₁ : 2 * κ ^ 3 + κ ^ 2 + 2 * κ ≤ m₀ ^ 2 - 1) : 1 + κ < m₀ := by
  nlinarith [pow_pos hκ 3]

/-- **The cost of a window by columns**: `shearVerticalWindowCost m₀ m₁ ≤
shearColumnWindowBound κ m₁` for `1 < m₀ ≤ m₁`, `κ > 0` with `(m₀² + 3) κ ≤ 2 (m₀² - 1)` and
`2κ³ + κ² + 2κ ≤ m₀² - 1`. -/
theorem shearVerticalWindowCost_le_columns {m₀ m₁ κ : ℝ} (hm₀ : 1 < m₀) (hm : m₀ ≤ m₁)
    (hκ : 0 < κ) (h₀ : (m₀ ^ 2 + 3) * κ ≤ 2 * (m₀ ^ 2 - 1))
    (h₁ : 2 * κ ^ 3 + κ ^ 2 + 2 * κ ≤ m₀ ^ 2 - 1) :
    shearVerticalWindowCost m₀ m₁ ≤ ENNReal.ofReal (shearColumnWindowBound κ m₁) := by
  have hm₁ : 1 < m₁ := hm₀.trans_le hm
  have hκm : 1 + κ ≤ m₁ := (one_add_lt_of_cut hm₀ hκ h₁).le.trans hm
  have hem : Measurable fun q ↦ if upperShearThreshold q < m₀ then horizontalShearMap m₀ q
      else min (upperShearThreshold q) m₁ :=
    Measurable.ite (measurableSet_lt measurable_upperShearThreshold measurable_const)
      measurable_horizontalShearMap.of_uncurry_left
      (measurable_upperShearThreshold.min measurable_const)
  have hA : Measurable fun q ↦ ∫⁻ p in Ioo (upperShearThreshold q) m₁,
      ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ)) :=
    measurable_shearMidTransport (fun _ ↦ m₁) measurable_const
  -- the transported part
  have hT : ∫⁻ q in Ioi 0, ∫⁻ p in Ioo (upperShearThreshold q) m₁,
      ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (shearTransportPrimitive m₁) := by
    simp only [← Ioi_inter_Iio]
    refine (lintegral_shearTransport_le_columns measurableSet_Iio).trans ?_
    rw [Ioi_inter_Iio]
    refine (lintegral_mono_set Ioo_subset_Ioc_self).trans (le_of_eq ?_)
    rw [lintegral_Ioc_ofReal_deriv hm₁.le
      (continuousOn_shearTransportPrimitive.mono Icc_subset_Ici_self)
      (fun x hx ↦ hasDerivAt_shearTransportPrimitive hx.1)
      (fun x hx ↦ div_nonneg (by linarith [hx.1]) (by positivity)),
      shearTransportPrimitive_one, sub_zero]
  -- the remainder
  have hR : ∫⁻ q in Ioi 0, ∫⁻ p in Ioo 1 (shearMidEdgeBound m₀ m₁ q),
      ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (Real.sqrt (2 * (1 + κ)) * (Real.pi / 4)) +
          ENNReal.ofReal (shearRemainderPrimitive m₁ - shearRemainderPrimitive (1 + κ)) := by
    refine (lintegral_shearRemainder_le_columns hem (measurableSet_Iio (a := m₁)) hκ
      fun q p hq hp he ↦ ?_).trans (add_le_add le_rfl ?_)
    · obtain ⟨h1, h2, h3⟩ := lt_of_lt_shearMidEdgeBound hm hq he
      exact ⟨h1, h2, fun hpκ ↦ lt_sq_of_lt_horizontalShearMap hm₀ hκ h₀ h₁ hq hp hpκ h3⟩
    · rw [Ioi_inter_Iio]
      refine (lintegral_mono_set Ioo_subset_Ioc_self).trans (le_of_eq ?_)
      exact lintegral_Ioc_ofReal_deriv hκm
        (fun z hz ↦ (hasDerivAt_shearRemainderPrimitive (by linarith [hz.1])).continuousAt
          |>.continuousWithinAt)
        (fun z hz ↦ hasDerivAt_shearRemainderPrimitive (by linarith [hz.1]))
        (fun z hz ↦ div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith [hz.1]))
          (mul_nonneg (by linarith [hz.1]) (sq_nonneg _)))
  have hT0 := shearTransportPrimitive_nonneg hm₁.le
  have hR0 := sub_nonneg.2 (shearRemainderPrimitive_mono (by linarith) hκm)
  calc shearVerticalWindowCost m₀ m₁
      = 2 * (2 * (∫⁻ q in Ioi 0, ∫⁻ p in Ioo (upperShearThreshold q) m₁,
          ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ))) +
          ∫⁻ q in Ioi 0, ∫⁻ p in Ioo 1 (shearMidEdgeBound m₀ m₁ q),
            ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ))) := by
        unfold shearVerticalWindowCost shearMidWindowRowCost
        rw [lintegral_add_left (hA.const_mul 2), lintegral_const_mul 2 hA]
    _ ≤ 2 * (2 * ENNReal.ofReal (shearTransportPrimitive m₁) +
          (ENNReal.ofReal (Real.sqrt (2 * (1 + κ)) * (Real.pi / 4)) +
            ENNReal.ofReal (shearRemainderPrimitive m₁ - shearRemainderPrimitive (1 + κ)))) := by
        gcongr
    _ = _ := by
        have h1 : 0 ≤ 2 * shearTransportPrimitive m₁ := mul_nonneg zero_le_two hT0
        have h2 : 0 ≤ Real.sqrt (2 * (1 + κ)) * (Real.pi / 4) :=
          mul_nonneg (Real.sqrt_nonneg _) (div_nonneg Real.pi_pos.le zero_le_four)
        rw [shearColumnWindowBound, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_add (add_nonneg h1 h2) hR0, ENNReal.ofReal_add h1 h2,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

/-- **The cost of the last window by columns**: `shearVerticalTailCost m₀ ≤ shearColumnTailBound κ`
for `m₀ > 1`, `κ > 0` with `(m₀² + 3) κ ≤ 2 (m₀² - 1)` and `2κ³ + κ² + 2κ ≤ m₀² - 1`. -/
theorem shearVerticalTailCost_le_columns {m₀ κ : ℝ} (hm₀ : 1 < m₀) (hκ : 0 < κ)
    (h₀ : (m₀ ^ 2 + 3) * κ ≤ 2 * (m₀ ^ 2 - 1)) (h₁ : 2 * κ ^ 3 + κ ^ 2 + 2 * κ ≤ m₀ ^ 2 - 1) :
    shearVerticalTailCost m₀ ≤ ENNReal.ofReal (shearColumnTailBound κ) := by
  have hem : Measurable fun q ↦ if upperShearThreshold q < m₀ then horizontalShearMap m₀ q
      else upperShearThreshold q :=
    Measurable.ite (measurableSet_lt measurable_upperShearThreshold measurable_const)
      measurable_horizontalShearMap.of_uncurry_left measurable_upperShearThreshold
  have hA : Measurable fun q ↦ ∫⁻ p in Ioi (upperShearThreshold q),
      ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ)) := by
    have e : (fun q ↦ ∫⁻ p in Ioi (upperShearThreshold q),
        ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ))) =
        fun q ↦ ∫⁻ p, {x : ℝ × ℝ | upperShearThreshold x.1 < x.2}.indicator (fun x ↦
          ‖shearDifference x.2 x.1‖ₑ *
            ENNReal.ofReal (|x.2 - horizontalShearMap x.2 x.1| ^ (1 / 2 : ℝ))) (q, p) := by
      ext q
      rw [← lintegral_indicator measurableSet_Ioi]
      rfl
    rw [e]
    refine Measurable.lintegral_prod_right' (Measurable.indicator ?_ ?_)
    · exact (measurable_shearDifference.comp (measurable_snd.prodMk measurable_fst)).eNorm.mul
        ((continuous_abs.measurable.comp (measurable_snd.sub
          (measurable_horizontalShearMap.comp (measurable_snd.prodMk measurable_fst)))).pow_const
            _).ennreal_ofReal
    · exact measurableSet_lt (measurable_upperShearThreshold.comp measurable_fst) measurable_snd
  have hT : ∫⁻ q in Ioi 0, ∫⁻ p in Ioi (upperShearThreshold q),
      ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (3 * Real.sqrt 2 / 4 * (Real.pi / 2)) := by
    have h := lintegral_shearTransport_le_columns MeasurableSet.univ
    simp only [inter_univ] at h
    refine h.trans ((lintegral_Ioi_ofReal_deriv_le continuousOn_shearTransportPrimitive
      (fun x hx ↦ hasDerivAt_shearTransportPrimitive hx)
      (fun x (hx : 1 < x) ↦ div_nonneg (by linarith) (by positivity))
      fun x hx ↦ shearTransportPrimitive_le hx).trans (le_of_eq ?_))
    rw [shearTransportPrimitive_one, sub_zero]
  have hR : ∫⁻ q in Ioi 0, ∫⁻ p in Ioo 1 (if upperShearThreshold q < m₀ then
      horizontalShearMap m₀ q else upperShearThreshold q),
      ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (Real.sqrt (2 * (1 + κ)) * (Real.pi / 4)) +
          ENNReal.ofReal (Real.sqrt 2 * Real.pi / 2 - shearRemainderPrimitive (1 + κ)) := by
    refine (lintegral_shearRemainder_le_columns hem MeasurableSet.univ hκ
      fun q p hq hp he ↦ ?_).trans (add_le_add le_rfl ?_)
    · obtain ⟨h1, h3⟩ := lt_of_lt_shearMidTailEdge hq he
      exact ⟨h1, mem_univ _, fun hpκ ↦ lt_sq_of_lt_horizontalShearMap hm₀ hκ h₀ h₁ hq hp hpκ h3⟩
    · rw [inter_univ]
      exact lintegral_Ioi_ofReal_deriv_le
        (fun z hz ↦ (hasDerivAt_shearRemainderPrimitive (by linarith [mem_Ici.1 hz])).continuousAt
          |>.continuousWithinAt)
        (fun z hz ↦ hasDerivAt_shearRemainderPrimitive (by linarith [mem_Ioi.1 hz]))
        (fun z hz ↦ div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith [mem_Ioi.1 hz]))
          (mul_nonneg (by linarith [mem_Ioi.1 hz]) (sq_nonneg _)))
        fun z hz ↦ shearRemainderPrimitive_le (by linarith [mem_Ici.1 hz])
  have hR0 := sub_nonneg.2 (shearRemainderPrimitive_le (by linarith : (1 : ℝ) < 1 + κ))
  calc shearVerticalTailCost m₀
      = 2 * (2 * (∫⁻ q in Ioi 0, ∫⁻ p in Ioi (upperShearThreshold q),
          ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ))) +
          ∫⁻ q in Ioi 0, ∫⁻ p in Ioo 1 (if upperShearThreshold q < m₀ then
            horizontalShearMap m₀ q else upperShearThreshold q),
            ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ))) := by
        unfold shearVerticalTailCost shearMidTailRowCost
        rw [lintegral_add_left (hA.const_mul 2), lintegral_const_mul 2 hA]
    _ ≤ 2 * (2 * ENNReal.ofReal (3 * Real.sqrt 2 / 4 * (Real.pi / 2)) +
          (ENNReal.ofReal (Real.sqrt (2 * (1 + κ)) * (Real.pi / 4)) +
            ENNReal.ofReal (Real.sqrt 2 * Real.pi / 2 - shearRemainderPrimitive (1 + κ)))) := by
        gcongr
    _ = _ := by
        have h1 : 0 ≤ 2 * (3 * Real.sqrt 2 / 4 * (Real.pi / 2)) := by positivity
        have h2 : 0 ≤ Real.sqrt (2 * (1 + κ)) * (Real.pi / 4) :=
          mul_nonneg (Real.sqrt_nonneg _) (div_nonneg Real.pi_pos.le zero_le_four)
        rw [shearColumnTailBound, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_add (add_nonneg h1 h2) hR0, ENNReal.ofReal_add h1 h2,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

/-- `shearColumnWindowBound κ m₁ ≥ 0` for `κ > 0`, `1 + κ ≤ m₁`. -/
theorem shearColumnWindowBound_nonneg {κ m₁ : ℝ} (hκ : 0 < κ) (hκm : 1 + κ ≤ m₁) :
    0 ≤ shearColumnWindowBound κ m₁ := by
  have hT0 := shearTransportPrimitive_nonneg (by linarith : (1 : ℝ) ≤ m₁)
  have hR0 := sub_nonneg.2 (shearRemainderPrimitive_mono (by linarith) hκm)
  unfold shearColumnWindowBound
  positivity

/-- `shearColumnTailBound κ ≥ 0` for `κ > 0`. -/
theorem shearColumnTailBound_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ shearColumnTailBound κ := by
  have hR0 := sub_nonneg.2 (shearRemainderPrimitive_le (by linarith : (1 : ℝ) < 1 + κ))
  unfold shearColumnTailBound
  positivity

/-! ### The terms of `C₄(τ)` -/

/-- **A term of `C₄(τ)/π` from bounds of its parts**: with `C_out(m₀) ≤ O`, `C_in ≤ Ci`, `X ≤ M`
and `O + τ (Ci + M) ≤ B √2 π`, `(C_out(m₀) + τ (C_in + X))/√2/π ≤ B`. -/
theorem shearVerticalTerm_div_pi_le_of_bounds {τ O Ci M B m₀ : ℝ} {X : ℝ≥0∞} (hτ0 : 0 ≤ τ)
    (hO0 : 0 ≤ O) (hC0 : 0 ≤ Ci) (hM0 : 0 ≤ M)
    (hO : shearVerticalOuterCost m₀ ≤ ENNReal.ofReal O)
    (hin : shearVerticalInnerCost ≤ ENNReal.ofReal Ci) (hX : X ≤ ENNReal.ofReal M)
    (h : O + τ * (Ci + M) ≤ B * Real.sqrt 2 * Real.pi) :
    (shearVerticalOuterCost m₀ + ENNReal.ofReal τ * (shearVerticalInnerCost + X)) /
      ENNReal.ofReal (Real.sqrt 2) / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal B := by
  have hs : 0 < Real.sqrt 2 := by positivity
  calc (shearVerticalOuterCost m₀ + ENNReal.ofReal τ * (shearVerticalInnerCost + X)) /
        ENNReal.ofReal (Real.sqrt 2) / ENNReal.ofReal Real.pi
      ≤ ENNReal.ofReal (O + τ * (Ci + M)) / ENNReal.ofReal (Real.sqrt 2) /
          ENNReal.ofReal Real.pi := by
        rw [ENNReal.ofReal_add hO0 (mul_nonneg hτ0 (add_nonneg hC0 hM0)), ENNReal.ofReal_mul hτ0,
          ENNReal.ofReal_add hC0 hM0]
        gcongr
    _ = ENNReal.ofReal ((O + τ * (Ci + M)) / Real.sqrt 2 / Real.pi) := by
        rw [ENNReal.ofReal_div_of_pos Real.pi_pos, ENNReal.ofReal_div_of_pos hs]
    _ ≤ ENNReal.ofReal B := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_div, div_le_iff₀ (by positivity), ← mul_assoc]
        exact h

end IncompressibleFlow.SharpHolder
