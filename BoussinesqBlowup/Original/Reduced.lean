/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The reduced stage equation

The four-number state `(C, Φ, Θ, V)` of one stage of the construction and its equation (5.1) of the
book, `C' = Φ`, `Φ' = sin(ψ₀ p) / ψ₀`, `Θ' = V / (ψ₀^2 + C^2)`, `V' = τ Θ`, with the control `p`
and the torque `τ = cos(ψ₀ p) - C sin(ψ₀ p) / ψ₀` (`rsField`, `torque`, `feedDen`). Alongside it
are the starting state `rsInit`, the over-tilt `β = C tan(ψ₀ p) / ψ₀`, the hold control
`arctan(ψ₀ / C) / ψ₀` that keeps `β = 1`, the hump profile `bProfile`, the smooth step `flatStep`
with its normalizing constant `flatZ`, the box `InBox` of stage parameters, and a record
`WindowsW` of the landing windows that the main proof does not use.

The smooth step is `C^∞` (`ReducedSystem.flatStep_contDiff`), monotone
(`ReducedSystem.flatStep_monotone`) and symmetric about `1 / 2` (`ReducedSystem.flatStep_symm`),
with every derivative vanishing at the ends (`ReducedSystem.flatStep_iteratedDeriv_endpoints`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff

namespace BoussinesqBlowup

/-- The reduced state of a stage, a vector of four reals `(C, Φ, Θ, V)`. -/
abbrev St := Fin 4 → ℝ

namespace St
/-- `C`, the turn of the new wave vector relative to the old one, times `ψ₀`. -/
@[expose] def C (x : St) : ℝ := x 0
/-- `Φ`, the growth of the old layer's vorticity since the manoeuvre began. -/
@[expose] def Φ (x : St) : ℝ := x 1
/-- `Θ`, the growth factor of the new layer's temperature amplitude. -/
@[expose] def Θ (x : St) : ℝ := x 2
/-- `V`, the new layer's vorticity amplitude in a matching scale, times `ψ₀`. -/
@[expose] def V (x : St) : ℝ := x 3
end St

/-- The torque `cos(ψ₀ p) - C sin(ψ₀ p) / ψ₀` by which temperature makes vorticity. -/
@[expose] def torque (ψ₀ p C : ℝ) : ℝ := cos (ψ₀ * p) - C * sin (ψ₀ * p) / ψ₀

/-- The over-tilt `β = C tan(ψ₀ p) / ψ₀`. The torque is `cos(ψ₀ p)(1 - β)`, so it vanishes exactly
at `β = 1`. -/
@[expose] def overTilt (ψ₀ p C : ℝ) : ℝ := C * tan (ψ₀ * p) / ψ₀

/-- The Biot-Savart factor `ψ₀^2 + C^2`. -/
@[expose] def feedDen (ψ₀ C : ℝ) : ℝ := ψ₀ ^ 2 + C ^ 2

/-- The field of the reduced equation with control value `p`:
`(Φ, sin(ψ₀ p) / ψ₀, V / (ψ₀^2 + C^2), torque · Θ)`. -/
@[expose] def rsField (ψ₀ p : ℝ) (x : St) : St :=
  ![x.Φ, sin (ψ₀ * p) / ψ₀, x.V / feedDen ψ₀ x.C, torque ψ₀ p x.C * x.Θ]

/-- The starting state `(ψ₀ c₀, 0, Θ₀, ψ₀ W₀)`. -/
@[expose] def rsInit (ψ₀ c₀ Θ₀ W₀ : ℝ) : St := ![ψ₀ * c₀, 0, Θ₀, ψ₀ * W₀]

/-- `x` solves the reduced equation with control `p` on `[a, b]`: continuous on `[a, b]` with the
derivative `rsField ψ₀ (p s) (x s)` on `(a, b)`. -/
@[expose] def SolvesRs (ψ₀ : ℝ) (p : ℝ → ℝ) (x : ℝ → St) (a b : ℝ) : Prop :=
  ContinuousOn x (Icc a b) ∧ ∀ s ∈ Ioo a b, HasDerivAt x (rsField ψ₀ (p s) (x s)) s

/-- The hold control `arctan(ψ₀ / C) / ψ₀`, at which the over-tilt is exactly one and the torque
vanishes. -/
@[expose] def holdControl (ψ₀ C : ℝ) : ℝ := arctan (ψ₀ / C) / ψ₀

/-- The hump profile `σ u (1 - u / D)^2`, which starts with slope `σ`, returns to zero at `u = D`
and peaks at `u = D / 3` with height `4 σ D / 27`. -/
@[expose] def bProfile (σv D u : ℝ) : ℝ := σv * u * (1 - u / D) ^ 2

/-- `√(C^2 + ψ₀^2 (1 + b)^2)`. With `b = β - 1` it is the denominator of the cosine and sine of the
tilt that realises the over-tilt `β`. -/
@[expose] def otDen (ψ₀ b C : ℝ) : ℝ := Real.sqrt (C ^ 2 + ψ₀ ^ 2 * (1 + b) ^ 2)

/-- The coefficient `1 / (ψ₀^2 + C^2)` of the Prüfer system. -/
@[expose] def pruferAlpha (ψ₀ C : ℝ) : ℝ := 1 / feedDen ψ₀ C

/-- The state at the crossing: a crossing time `sv`, the state `xv` there and the slope `σv` of the
hump, with the signs the landing needs. -/
structure CrossingData (ψ₀ : ℝ) where
  /-- The crossing time. -/
  sv : ℝ
  /-- The state at the crossing. -/
  xv : St
  /-- The slope of the hump. -/
  σv : ℝ
  /-- The crossing time is positive. -/
  sv_pos : 0 < sv
  /-- `Θ` is positive at the crossing. -/
  Θ_pos : 0 < xv.Θ
  /-- `V` is positive at the crossing. -/
  V_pos : 0 < xv.V
  /-- `C` is positive at the crossing. -/
  C_pos : 0 < xv.C
  /-- `Φ` is nonnegative at the crossing. -/
  Φ_nonneg : 0 ≤ xv.Φ
  /-- The slope of the hump is positive. -/
  σv_pos : 0 < σv

/-- The normalizing constant `∫_0^1 exp(-1 / (y (1 - y))) dy` of the smooth step. -/
@[expose] def flatZ : ℝ := ∫ y in (0 : ℝ)..1, Real.exp (-1 / (y * (1 - y)))

/-- The smooth step: zero for `x ≤ 0`, one for `x ≥ 1`, and the normalized integral of the flat bump
`exp(-1 / (y (1 - y)))` in between. -/
@[expose] def flatStep (x : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..(min (max x 0) 1), Real.exp (-1 / (y * (1 - y)))) / flatZ

/-- The ramp control of a stage, the smooth step itself. -/
@[expose] def flatControl (s : ℝ) : ℝ := flatStep s

/-- The box of stage parameters: `0 < ψ₀ ≤ 1/100`, `c₀ ∈ [0, 1]` and `w ∈ [0, 3/2]`. -/
structure InBox (ψ₀ c₀ w : ℝ) : Prop where
  /-- `ψ₀` is positive. -/
  ψ₀_pos : 0 < ψ₀
  /-- `ψ₀` is at most `1/100`. -/
  ψ₀_le : ψ₀ ≤ 1 / 100
  /-- `c₀ ∈ [0, 1]`. -/
  c₀_mem : c₀ ∈ Icc (0 : ℝ) 1
  /-- `w ∈ [0, 3/2]`. -/
  w_mem : w ∈ Icc (0 : ℝ) (3 / 2)

/-- The numbers a landing produces, in the older form of the windows. -/
structure LandingData where
  /-- The landing root, the hump length at which the swirl vanishes. -/
  Dstar : ℝ
  /-- The length of the stage up to landing. -/
  Sstar : ℝ
  /-- The value bounded by window W1, `Φ` at landing. -/
  cT : ℝ
  /-- The value bounded by window W3, `C` at landing. -/
  GT : ℝ
  /-- The value bounded by window W2, the hold control at landing. -/
  tiltRatio : ℝ
  /-- The value bounded by window W9, the excess `β - 1` of the over-tilt. -/
  bhat : ℝ
  /-- The value bounded by window W6, the Riccati variable before the crossing. -/
  supSlopePre : ℝ
  /-- The value bounded by window W8, the slope of the landing value in the hump length. -/
  drT : ℝ
  /-- The value bounded by window W11, the sensitivity. -/
  J : ℝ

/-- A record of the landing windows of `L`, with fields in the order W7, W1, W2, W3, W4, W6, W8,
W9, W11. The main proof states its windows in `FlatWindowsUndressed` and `LandingWindowsW`
instead. -/
structure WindowsW (L : LandingData) : Prop where
  /-- W7: the landing root lies in `[1.47, 1.60]`. -/
  W7 : L.Dstar ∈ Icc (1.47 : ℝ) 1.60
  /-- W1: `Φ` at landing lies in `[2.12, 2.42]`. -/
  W1 : L.cT ∈ Icc (2.12 : ℝ) 2.42
  /-- W2: the hold control at landing lies in `[0.175, 0.311]`. -/
  W2 : L.tiltRatio ∈ Icc (0.175 : ℝ) 0.311
  /-- W3: `C` at landing lies in `[3.2, 5.7]`. -/
  W3 : L.GT ∈ Icc (3.2 : ℝ) 5.7
  /-- W4: the stage is at most `3.8` long. -/
  W4 : L.Sstar ≤ 3.8
  /-- W6: the Riccati variable before the crossing is at most `0.32`. -/
  W6 : L.supSlopePre ≤ 0.32
  /-- W8: the landing value falls with slope at most `-0.29`. -/
  W8 : L.drT ≤ -0.29
  /-- W9: the over-tilt exceeds one by at most `0.35`. -/
  W9 : L.bhat ≤ 0.35
  /-- W11: the sensitivity is at most `2.5` in absolute value. -/
  W11 : |L.J| ≤ 2.5

/-- The slope `Φ tan ψ₀ / ψ₀` of the over-tilt during the coast, at the state `xv`. -/
@[expose] def coastSigma (ψ₀ : ℝ) (xv : St) : ℝ := xv.Φ * tan ψ₀ / ψ₀

namespace ReducedSystem

/-- The normalising integral `flatZ` of the bump `exp (-1 / (y (1 - y)))` over `[0, 1]` is
positive. -/
theorem flatZ_pos : 0 < flatZ := by
  unfold flatZ
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x _ ↦ Real.exp_pos _) zero_lt_one
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · exact (by fun_prop : Measurable fun y : ℝ ↦ Real.exp (-1 / (y * (1 - y)))).aestronglyMeasurable
  · refine (MeasureTheory.ae_restrict_mem measurableSet_uIoc).mono fun y hy ↦ ?_
    rw [uIoc_of_le zero_le_one] at hy
    change ‖Real.exp (-1 / (y * (1 - y)))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg hy.1.le (by linarith [hy.2]))

/-- On `(0, 1)` the bump `exp (-1 / (y (1 - y)))` equals `expNegInvGlue y * expNegInvGlue (1 - y)`,
a product of Mathlib's smooth function. -/
theorem flatStep_contDiff_aux1 {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-1 / (y * (1 - y))) = expNegInvGlue y * expNegInvGlue (1 - y) := by
  have h1 : 0 < y := hy.1
  have h2 : 0 < 1 - y := by linarith [hy.2]
  simp only [expNegInvGlue, not_le.2 h1, not_le.2 h2, ite_false]
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The product `expNegInvGlue y * expNegInvGlue (1 - y)` vanishes outside `(0, 1)`. -/
theorem flatStep_contDiff_aux2 {y : ℝ} (hy : y ∉ Ioo (0 : ℝ) 1) :
    expNegInvGlue y * expNegInvGlue (1 - y) = 0 := by
  by_cases h : y ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos h, zero_mul]
  · have h' : 1 - y ≤ 0 := by grind
    rw [expNegInvGlue.zero_of_nonpos h', mul_zero]

/-- The product `expNegInvGlue y * expNegInvGlue (1 - y)` is smooth, continuous and nonnegative. -/
theorem flatStep_contDiff_aux3 :
    ContDiff ℝ ∞ (fun y : ℝ ↦ expNegInvGlue y * expNegInvGlue (1 - y)) ∧
    Continuous (fun y : ℝ ↦ expNegInvGlue y * expNegInvGlue (1 - y)) ∧
    ∀ y, 0 ≤ expNegInvGlue y * expNegInvGlue (1 - y) := by
  have h : ContDiff ℝ ∞ (fun y : ℝ ↦ expNegInvGlue y * expNegInvGlue (1 - y)) :=
    expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  exact ⟨h, h.continuous, fun y ↦ mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)⟩

/-- Between two points of `[0, 1]` the integrals of the bump and of the product
`expNegInvGlue y * expNegInvGlue (1 - y)` agree, since the two functions differ only at the
endpoints. -/
theorem flatStep_contDiff_aux4 {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ y in a..b, Real.exp (-1 / (y * (1 - y))) = ∫ y in a..b,
      expNegInvGlue y * expNegInvGlue (1 - y) := by
  apply intervalIntegral.integral_congr_ae
  have hnull : ∀ᵐ y : ℝ, y ∉ ({0, 1} : Set ℝ) :=
    ((Set.finite_singleton (1 : ℝ)).insert 0).countable.ae_notMem _
  refine hnull.mono fun y hy hmem ↦ flatStep_contDiff_aux1 ⟨?_, ?_⟩
  · have h1 : y ∈ uIcc a b := uIoc_subset_uIcc hmem
    rw [mem_uIcc] at h1
    have h0 : 0 ≤ y := by rcases h1 with h1 | h1 <;> linarith [ha.1, hb.1]
    refine lt_of_le_of_ne h0 (fun h ↦ hy ?_)
    rw [← h]
    exact Or.inl rfl
  · have h1 : y ∈ uIcc a b := uIoc_subset_uIcc hmem
    rw [mem_uIcc] at h1
    have h0 : y ≤ 1 := by rcases h1 with h1 | h1 <;> linarith [ha.2, hb.2]
    refine lt_of_le_of_ne h0 (fun h ↦ hy ?_)
    rw [h]
    exact Or.inr rfl

/-- For every `x` the smooth step is
`(∫ y in 0..x, expNegInvGlue y * expNegInvGlue (1 - y)) / flatZ`. The clamping of `x` to `[0, 1]` in
the definition disappears because the integrand vanishes outside. -/
private theorem flatStep_contDiff_aux5 (x : ℝ) :
    flatStep x = (∫ y in (0 : ℝ)..x, expNegInvGlue y * expNegInvGlue (1 - y)) / flatZ := by
  obtain ⟨-, hcont, -⟩ := flatStep_contDiff_aux3
  unfold flatStep
  have hc : min (max x 0) 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  rw [flatStep_contDiff_aux4 ⟨le_rfl, zero_le_one⟩ hc]
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := min (max x 0) 1) (c := x)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  suffices h : ∫ y in (min (max x 0) 1)..x, expNegInvGlue y * expNegInvGlue (1 - y) = 0 by linarith
  rcases le_total x 0 with hx0 | hx0
  · rw [max_eq_right hx0, min_eq_left zero_le_one]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro y hy
    rw [uIcc_of_ge hx0] at hy
    exact flatStep_contDiff_aux2 fun h ↦ by linarith [h.1, hy.2]
  · rw [max_eq_left hx0]
    rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_left hx1, intervalIntegral.integral_same]
    · rw [min_eq_right hx1]
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) ?_, intervalIntegral.integral_zero]
      intro y hy
      rw [uIcc_of_le hx1] at hy
      exact flatStep_contDiff_aux2 fun h ↦ by linarith [h.2, hy.1]

/-- The smooth step `flatStep` is `C^∞` on the whole line. -/
theorem flatStep_contDiff : ContDiff ℝ ∞ flatStep := by
  obtain ⟨hsmooth, hcont, -⟩ := flatStep_contDiff_aux3
  have hrep : flatStep = fun x ↦
      (∫ y in (0 : ℝ)..x, expNegInvGlue y * expNegInvGlue (1 - y)) / flatZ :=
    funext flatStep_contDiff_aux5
  rw [hrep]
  apply ContDiff.div_const
  rw [contDiff_infty_iff_deriv]
  refine ⟨intervalIntegral.differentiable_integral_of_continuous hcont, ?_⟩
  have hd : deriv (fun x ↦ ∫ y in (0 : ℝ)..x, expNegInvGlue y * expNegInvGlue (1 - y)) =
      (fun y : ℝ ↦ expNegInvGlue y * expNegInvGlue (1 - y)) := by
    funext x
    exact Continuous.deriv_integral _ hcont 0 x
  rw [hd]
  exact hsmooth

/-- The smooth step is `0` for `x ≤ 0`. -/
theorem flatStep_of_nonpos (x : ℝ) (hx : x ≤ 0) : flatStep x = 0 := by
  unfold flatStep
  rw [max_eq_right hx, min_eq_left zero_le_one, intervalIntegral.integral_same, zero_div]

/-- The smooth step is `1` for `x ≥ 1`. -/
theorem flatStep_of_one_le (x : ℝ) (hx : 1 ≤ x) : flatStep x = 1 := by
  unfold flatStep
  rw [max_eq_left (by linarith), min_eq_right hx]
  exact div_self flatZ_pos.ne'

/-- Every derivative of order at least one of the smooth step vanishes at `0` and at `1`, so the
ramp switches on and off without a kink in any derivative. -/
theorem flatStep_iteratedDeriv_endpoints (n : ℕ) (hn : 1 ≤ n) :
    iteratedDeriv n flatStep 0 = 0 ∧ iteratedDeriv n flatStep 1 = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hcont : Continuous (iteratedDeriv n flatStep) :=
    flatStep_contDiff.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  have hleft : EqOn (iteratedDeriv n flatStep) (fun _ ↦ 0) (Iio 0) := by
    intro x hx
    have h : flatStep =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ flatStep_of_nonpos y (le_of_lt hy)
    rw [h.iteratedDeriv_eq n, iteratedDeriv_const, ite_eq_right hn0]
  have hright : EqOn (iteratedDeriv n flatStep) (fun _ ↦ 0) (Ioi 1) := by
    intro x hx
    have h : flatStep =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ flatStep_of_one_le y (le_of_lt hy)
    rw [h.iteratedDeriv_eq n, iteratedDeriv_const, ite_eq_right hn0]
  have hl := hleft.closure hcont continuous_const
  have hr := hright.closure hcont continuous_const
  rw [closure_Iio] at hl
  rw [closure_Ioi] at hr
  exact ⟨hl (self_mem_Iic), hr (self_mem_Ici)⟩

/-- At every point the derivative of the smooth step is
`expNegInvGlue x * expNegInvGlue (1 - x) / flatZ`. -/
theorem flatStep_hasDerivAt_aux (x : ℝ) :
    HasDerivAt flatStep (expNegInvGlue x * expNegInvGlue (1 - x) / flatZ) x := by
  obtain ⟨-, hcont, -⟩ := flatStep_contDiff_aux3
  have hrep : flatStep = fun x ↦
      (∫ y in (0 : ℝ)..x, expNegInvGlue y * expNegInvGlue (1 - y)) / flatZ :=
    funext flatStep_contDiff_aux5
  rw [hrep]
  exact (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt.div_const flatZ

/-- On `(0, 1)` the derivative of the smooth step is `exp (-1 / (x (1 - x))) / flatZ`. -/
theorem flatStep_hasDerivAt (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt flatStep (Real.exp (-1 / (x * (1 - x))) / flatZ) x := by
  rw [flatStep_contDiff_aux1 hx]
  exact flatStep_hasDerivAt_aux x

/-- The smooth step is monotone, with nonnegative derivative everywhere. -/
theorem flatStep_monotone : Monotone flatStep ∧ ∀ x, 0 ≤ deriv flatStep x := by
  obtain ⟨-, -, hnn⟩ := flatStep_contDiff_aux3
  have hd : ∀ x, 0 ≤ deriv flatStep x := fun x ↦ by
    rw [(flatStep_hasDerivAt_aux x).deriv]
    exact div_nonneg (hnn x) flatZ_pos.le
  exact ⟨monotone_of_deriv_nonneg (fun x ↦ (flatStep_hasDerivAt_aux x).differentiableAt) hd, hd⟩

/-- The derivative of the smooth step is at most `exp (-4) / flatZ`, the value at `x = 1 / 2` where
`x (1 - x)` is largest. -/
theorem flatStep_deriv_le (x : ℝ) : deriv flatStep x ≤ Real.exp (-4) / flatZ := by
  rw [(flatStep_hasDerivAt_aux x).deriv]
  apply div_le_div_of_nonneg_right _ flatZ_pos.le
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [← flatStep_contDiff_aux1 hx, Real.exp_le_exp]
    have hd : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hd]
    nlinarith [sq_nonneg (2 * x - 1)]
  · rw [flatStep_contDiff_aux2 hx]
    exact (Real.exp_pos _).le

/-- The smooth step is symmetric about `1 / 2`: `flatStep s + flatStep (1 - s) = 1`. -/
theorem flatStep_symm (s : ℝ) : flatStep s + flatStep (1 - s) = 1 := by
  obtain ⟨-, hcont, -⟩ := flatStep_contDiff_aux3
  rw [flatStep_contDiff_aux5, flatStep_contDiff_aux5, ← add_div, div_eq_one_iff_eq flatZ_pos.ne']
  have h1 : ∫ y in (0 : ℝ)..(1 - s), expNegInvGlue y * expNegInvGlue (1 - y) =
      ∫ y in s..1, expNegInvGlue y * expNegInvGlue (1 - y) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun y ↦ expNegInvGlue y * expNegInvGlue (1 - y)) (a := s) (b := 1) 1
    rw [sub_self] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [sub_sub_cancel]
    ring
  rw [h1, intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)]
  unfold flatZ
  exact (flatStep_contDiff_aux4 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).symm

/-- The integral of the smooth step over `[0, 1]` is `1 / 2`, by its symmetry. For small `ψ₀` it is
close to the value of `Φ` at the end of the ramp. -/
theorem flatStep_integral : ∫ s in (0 : ℝ)..1, flatStep s = 1 / 2 := by
  have hcont : Continuous flatStep := flatStep_contDiff.continuous
  have hint : IntervalIntegrable flatStep MeasureTheory.volume 0 1 := hcont.intervalIntegrable _ _
  have hint' : IntervalIntegrable (fun s ↦ flatStep (1 - s)) MeasureTheory.volume 0 1 :=
    (hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hsymm : ∫ s in (0 : ℝ)..1, flatStep (1 - s) = ∫ s in (0 : ℝ)..1, flatStep s := by norm_num
  have hsum : ∫ s in (0 : ℝ)..1, (flatStep s + flatStep (1 - s)) = 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) (fun s _ ↦ flatStep_symm s)]
    simp
  rw [intervalIntegral.integral_add hint hint', hsymm] at hsum
  linarith

end ReducedSystem

end BoussinesqBlowup
