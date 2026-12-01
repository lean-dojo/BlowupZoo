/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.InstanceStatements
public import PDE.Analysis.Calculus.ContDiff
public import PDE.Analysis.Calculus.Deriv
public import PDE.Analysis.Scalar.Discrete
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Scalar.Sums

/-!
# The step phase is a radial phase that vanishes inside the matching ball

With the parameter, the radial phase of the profile moves by a multiple of the step phase
`X(s) = ∫₀^{√s} S(r/(r + L)) dr/r`, where the step profile `S` is zero up to `edge` and one near
`t = 1`. `Breakdown.CellReduction.Instantiation.stepPhase_holds` proves that, for `L > 0`,
`stepPhase L S` is a radial phase and is zero for `s ≤ (L·edge/(1 - edge))²`.
`NavierStokes.Unforced.CellReduction.InstOffsetIdentity` and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` use it.

## Motivation

The radial phase of the profile moves with the parameter by a multiple of the step phase
`X(s) = ∫₀^{√s} S(r/(r + L)) dr/r`, where the step profile `S` is a piecewise polynomial that
is zero up to `edge` and one near `t = 1`. Is `X` a radial phase, so that the moved parameters
are valid? Does it vanish near the origin, so that the profile is affine in the parameter
there? This module proves both. It serves the instantiation of the extended certificate by
shape data, a step of the cell layer (question `unforced`).

## The idea

The pieces of `S` join with two derivatives, so `S` is `C²`. Since `S(t) = 0` for `t ≤ edge`,
the integrand `S(r/(r + L))/r` vanishes for `r ≤ R₀ = L·edge/(1 - edge)`. So there is no
singularity at `r = 0`, and the primitive is `C³` on `(-L, ∞)` and zero on `[0, R₀]`. Hence
`X(s)` is zero for `s ≤ R₀²` and `C³` on the line. For large `s` the step is one and
`X(s) = C + ½ log s`, so `s X'`, `s² X''` and `s³ X'''` are the constants `½`, `-½` and `1`
there. On the bounded range in between they are bounded by continuity.

## Main results

* **all** `Breakdown.CellReduction.Instantiation.stepPhase_holds`: the proposition
  `StepPhaseHolds`: for `L > 0` and a step profile `S` with `IsStepProfile S edge`, the
  function `stepPhase L S` is a radial phase, and it is zero for
  `s ≤ (L·edge/(1 - edge))²`.
* **all** `Breakdown.CellReduction.Instantiation.Internal.stepEval_contDiff`: the evaluation
  of a step profile is `C²`.
* **all** `Breakdown.CellReduction.Instantiation.Internal.stepEval_zero_le`: a step profile is
  zero for `t ≤ edge`.
* **definition** `Breakdown.CellReduction.Instantiation.Internal.stepIntegrand`,
  `Breakdown.CellReduction.Instantiation.Internal.stepPrimitive`: the integrand
  `S(r/(r + L))/r` and its primitive from `0`.
* **all** `Breakdown.CellReduction.Instantiation.Internal.stepPhase_zero`,
  `Breakdown.CellReduction.Instantiation.Internal.stepPhase_contDiff`: the step phase is zero
  for `s ≤ (L·edge/(1 - edge))²`, and it is `C³`.
* **all** `Breakdown.CellReduction.Instantiation.Internal.stepPhase_tail`: there are `x₀ > 0`
  and `C` with `stepPhase L S s = C + (log s)/2` for `s > x₀²`.
* **all** `Breakdown.CellReduction.Instantiation.Internal.stepPhase_scaled`: there is `B` that
  bounds `|s X'(s)|`, `|s² X''(s)|` and `|s³ X'''(s)|` for `s ≥ 0`.

There are 16 further lemmas.

## Relations

The module imports `NavierStokes.Unforced.CellReduction.InstanceStatements`, which states
`Breakdown.CellReduction.Instantiation.StepPhaseHolds`; the step phase
`Breakdown.CellReduction.Instantiation.stepPhase` is defined in
`NavierStokes.Unforced.CertCell.StatementDefs`. The result is used in
`NavierStokes.Unforced.CellReduction.InstOffsetIdentity`, and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes it to
`Breakdown.CellReduction.Instantiation.instantiation_holds_of_open`,
`Breakdown.CellReduction.Instantiation.offsetClause_holds_of` and
`Breakdown.CellReduction.Instantiation.profilePiecesFlow_of`.

The module uses the shared lemmas `PDE.Analysis.contDiff_ite_eval_of_iterate_derivative_eq` of
`PDE.Analysis.Calculus.ContDiff`.

## What stays open

Nothing: the statement is proved for all step profiles and all `L > 0`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellReduction

namespace Instantiation

open CertCell CertCell.GivenShape
open CellCert.GivenFields (cellCount cellIndex)

namespace Internal

theorem stepEval_decomp (S : StepProfile) (hs : S.breaks.Pairwise (· < ·)) (t : ℝ) :
    S.eval t = (S.piece 0).eval t + ∑ i ∈ Finset.range ((S.breaks.drop 1).dropLast).length,
      (if ((S.breaks.drop 1).dropLast).getD i 0 ≤ t then (S.piece (i + 1) - S.piece i).eval t
        else 0) := by
  have hm : ((S.breaks.drop 1).dropLast).Pairwise (· < ·) :=
    List.Pairwise.sublist ((List.dropLast_sublist _).trans (List.drop_sublist _ _)) hs
  rw [sum_range_ite_eq_sum_range_filter t _ hm (fun i => (S.piece (i + 1) - S.piece i).eval t)]
  simp only [Polynomial.eval_sub]
  rw [Finset.sum_range_sub (fun i => (S.piece i).eval t)]
  simp only [StepProfile.eval, cellIndex]
  ring

/-- The evaluation of a step profile is `C²`. -/
theorem stepEval_contDiff (S : StepProfile) (edge : ℝ) (hS : IsStepProfile S edge) :
    ContDiff ℝ 2 S.eval := by
  rw [show S.eval = fun t => (S.piece 0).eval t + ∑ i ∈ Finset.range ((S.breaks.drop 1).dropLast).length,
      (if ((S.breaks.drop 1).dropLast).getD i 0 ≤ t then (S.piece (i + 1) - S.piece i).eval t
        else 0) from funext (stepEval_decomp S hS.sorted)]
  refine (Polynomial.contDiff_aeval _ _).add (ContDiff.sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hlen : i + 2 < S.breaks.length := by
    simp only [List.length_dropLast, List.length_drop] at hi'; omega
  have hg := contDiff_ite_eval_of_iterate_derivative_eq 2 0 (S.piece (i + 1) - S.piece i)
    (((S.breaks.drop 1).dropLast).getD i 0) (fun o ho => by
      have hj := hS.joins (i + 1) (by omega) (by unfold cellCount; omega) o ho
      simp only [Nat.add_sub_cancel] at hj
      rw [getD_dropLast_drop_one _ _ hi', Polynomial.iterate_derivative_zero,
        Polynomial.iterate_derivative_sub, Polynomial.eval_sub, Polynomial.eval_zero, hj, sub_self])
  simpa only [Polynomial.eval_zero, Nat.cast_ofNat] using hg

theorem stepEval_zero_lt (S : StepProfile) (edge : ℝ) (hS : IsStepProfile S edge) (t : ℝ)
    (ht : t < edge) : S.eval t = 0 := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hS.edge_mem
  have hmono : ∀ i j (hi : i < S.breaks.length) (hj : j < S.breaks.length), i < j →
      S.breaks[i] < S.breaks[j] :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hS.sorted i j hi hj hij
  have hfirst : ∀ (l : List ℝ) (h : 0 < l.length), l.head? = some 0 → l[0] = 0 := by
    intro l h hh
    cases l with
    | nil => simp at h
    | cons x xs => simpa using hh
  have hk1 : k ≠ 0 := by
    rintro rfl
    have := hfirst S.breaks hk hS.first
    linarith [hS.edge_pos]
  rw [stepEval_decomp S hS.sorted t]
  have hP0 : S.piece 0 = 0 := by
    apply hS.zero_below 0 (by unfold cellCount; omega)
    rw [List.getD_eq_getElem _ _ (by omega), ← hke]
    rcases Nat.lt_or_ge 1 k with h | h
    · exact le_of_lt (hmono 1 k (by omega) hk h)
    · have : k = 1 := by omega
      subst this
      exact le_rfl
  rw [hP0, Polynomial.eval_zero, zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hlen : i + 2 < S.breaks.length := by
    simp only [List.length_dropLast, List.length_drop] at hi'; omega
  split_ifs with hle
  · rw [getD_dropLast_drop_one _ _ hi', List.getD_eq_getElem _ _ (by omega)] at hle
    have hik : i + 1 < k := by
      by_contra hcon
      have hkle : S.breaks[k] ≤ S.breaks[i + 1] := by
        rcases Nat.lt_or_ge k (i + 1) with h | h
        · exact le_of_lt (hmono k (i + 1) hk (by omega) h)
        · have : k = i + 1 := by omega
          subst this
          exact le_rfl
      linarith
    have hz1 : S.piece i = 0 := hS.zero_below i (by unfold cellCount; omega) (by
      rw [List.getD_eq_getElem _ _ (by omega)]; linarith)
    have hz2 : S.piece (i + 1) = 0 := hS.zero_below (i + 1) (by unfold cellCount; omega) (by
      rw [List.getD_eq_getElem _ _ (by omega), ← hke]
      rcases Nat.lt_or_ge (i + 1 + 1) k with h | h
      · exact le_of_lt (hmono (i + 1 + 1) k (by omega) hk h)
      · have : k = i + 1 + 1 := by omega
        subst this
        exact le_rfl)
    rw [hz1, hz2, sub_zero, Polynomial.eval_zero]
  · rfl

/-- A step profile is zero for `t ≤ edge`. -/
theorem stepEval_zero_le (S : StepProfile) (edge : ℝ) (hS : IsStepProfile S edge) (t : ℝ)
    (ht : t ≤ edge) : S.eval t = 0 := by
  have hc : IsClosed {t : ℝ | S.eval t = 0} :=
    isClosed_eq (stepEval_contDiff S edge hS).continuous continuous_const
  have hsub : closure (Set.Iio edge) ⊆ {t : ℝ | S.eval t = 0} :=
    hc.closure_subset_iff.mpr (fun t ht => stepEval_zero_lt S edge hS t ht)
  rw [closure_Iio] at hsub
  exact hsub ht

def stepIntegrand (L : ℝ) (S : StepProfile) (r : ℝ) : ℝ := S.eval (r / (r + L)) / r

def stepPrimitive (L : ℝ) (S : StepProfile) (x : ℝ) : ℝ := ∫ r in (0 : ℝ)..x, stepIntegrand L S r

theorem stepPhase_eq_primitive (L : ℝ) (S : StepProfile) (s : ℝ) :
    stepPhase L S s = stepPrimitive L S (Real.sqrt s) := rfl

variable {L edge : ℝ} {S : StepProfile}

theorem stepIntegrand_zero (hS : IsStepProfile S edge) (r : ℝ) (hr : -L < r)
    (hR : r ≤ L * edge / (1 - edge)) : stepIntegrand L S r = 0 := by
  unfold stepIntegrand
  rw [stepEval_zero_le S edge hS _ (div_add_le_of_le_mul_div L edge r hS.edge_lt hr hR), zero_div]

theorem stepRadius_pos (hL : 0 < L) (hS : IsStepProfile S edge) : 0 < L * edge / (1 - edge) :=
  div_pos (mul_pos hL hS.edge_pos) (by linarith [hS.edge_lt])

theorem stepIntegrand_contDiffOn (hL : 0 < L) (hS : IsStepProfile S edge) :
    ContDiffOn ℝ 2 (stepIntegrand L S) (Set.Ioi (-L)) := by
  intro r hr
  have hr' : -L < r := hr
  apply ContDiffAt.contDiffWithinAt
  rcases lt_or_ge 0 r with h | h
  · have hχ := stepEval_contDiff S edge hS
    have hden : r + L ≠ 0 := by linarith
    show ContDiffAt ℝ 2 (fun r => S.eval (r / (r + L)) / r) r
    exact ((hχ.contDiffAt).comp r (contDiffAt_id.div (contDiffAt_id.add contDiffAt_const) hden)).div
      contDiffAt_id h.ne'
  · have hR := stepRadius_pos hL hS
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr' (show r < L * edge / (1 - edge) by linarith)] with y hy
    exact stepIntegrand_zero hS y hy.1 hy.2.le

theorem stepIntegrand_intervalIntegrable (hL : 0 < L) (hS : IsStepProfile S edge) (a b : ℝ)
    (ha : -L < a) (hb : -L < b) : IntervalIntegrable (stepIntegrand L S) volume a b := by
  have hc : ContinuousOn (stepIntegrand L S) (Set.Ioi (-L)) :=
    (stepIntegrand_contDiffOn hL hS).continuousOn
  refine (hc.mono ?_).intervalIntegrable
  intro y hy
  rw [Set.mem_uIcc] at hy
  show -L < y
  rcases hy with h | h <;> linarith [h.1, h.2]

theorem stepPrimitive_hasDerivAt (hL : 0 < L) (hS : IsStepProfile S edge) (x : ℝ) (hx : -L < x) :
    HasDerivAt (stepPrimitive L S) (stepIntegrand L S x) x := by
  have hc : ContinuousOn (stepIntegrand L S) (Set.Ioi (-L)) :=
    (stepIntegrand_contDiffOn hL hS).continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    (stepIntegrand_intervalIntegrable hL hS 0 x (by linarith) hx)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hc.continuousAt (Ioi_mem_nhds hx))

theorem stepPrimitive_contDiffOn (hL : 0 < L) (hS : IsStepProfile S edge) :
    ContDiffOn ℝ 3 (stepPrimitive L S) (Set.Ioi (-L)) := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx => (stepPrimitive_hasDerivAt hL hS x hx).differentiableAt.differentiableWithinAt,
    fun h => absurd h (by simp), ?_⟩
  exact (stepIntegrand_contDiffOn hL hS).congr
    (fun x hx => (stepPrimitive_hasDerivAt hL hS x hx).deriv)

theorem stepPrimitive_zero (hL : 0 < L) (hS : IsStepProfile S edge) (x : ℝ) (hx0 : 0 ≤ x)
    (hx : x ≤ L * edge / (1 - edge)) : stepPrimitive L S x = 0 := by
  have heq : Set.EqOn (stepIntegrand L S) (fun _ => (0 : ℝ)) (Set.uIcc 0 x) := by
    intro r hr
    rw [Set.uIcc_of_le hx0] at hr
    exact stepIntegrand_zero hS r (by linarith [hr.1]) (le_trans hr.2 hx)
  unfold stepPrimitive
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

theorem stepPhase_zero (hL : 0 < L) (hS : IsStepProfile S edge) (s : ℝ)
    (hs : s ≤ (L * edge / (1 - edge)) ^ 2) : stepPhase L S s = 0 := by
  rw [stepPhase_eq_primitive]
  apply stepPrimitive_zero hL hS _ (Real.sqrt_nonneg _)
  calc Real.sqrt s ≤ Real.sqrt ((L * edge / (1 - edge)) ^ 2) := Real.sqrt_le_sqrt hs
    _ = _ := Real.sqrt_sq (stepRadius_pos hL hS).le

theorem stepPhase_contDiff (hL : 0 < L) (hS : IsStepProfile S edge) :
    ContDiff ℝ 3 (stepPhase L S) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases lt_or_ge s ((L * edge / (1 - edge)) ^ 2) with hs | hs
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with y hy
    exact stepPhase_zero hL hS y hy.le
  · have hs0 : 0 < s := lt_of_lt_of_le (pow_pos (stepRadius_pos hL hS) 2) hs
    have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    have h1 : ContDiffAt ℝ 3 (stepPrimitive L S) (Real.sqrt s) :=
      (stepPrimitive_contDiffOn hL hS).contDiffAt (Ioi_mem_nhds (by linarith))
    exact h1.comp s (Real.contDiffAt_sqrt hs0.ne')

/-- For `L > 0` and a step profile `S`, there are `x₀ > 0` and `C` with
`stepPhase L S s = C + (log s)/2` for `s > x₀²`. -/
theorem stepPhase_tail (hL : 0 < L) (hS : IsStepProfile S edge) :
    ∃ x₀ > 0, ∃ C : ℝ, ∀ s, x₀ ^ 2 < s → stepPhase L S s = C + Real.log s / 2 := by
  obtain ⟨t₁, ht₁, hone⟩ := hS.one_above
  have ht'1 : max t₁ edge < 1 := max_lt ht₁ hS.edge_lt
  have ht'0 : 0 < max t₁ edge := lt_of_lt_of_le hS.edge_pos (le_max_right _ _)
  have hx₀pos : 0 < L * max t₁ edge / (1 - max t₁ edge) :=
    div_pos (mul_pos hL ht'0) (by linarith)
  have hint : ∀ r, L * max t₁ edge / (1 - max t₁ edge) ≤ r → stepIntegrand L S r = r⁻¹ := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hx₀pos hr
    unfold stepIntegrand
    rw [hone _ (le_trans (le_max_left _ _) (le_div_add_of_mul_div_le L _ r hL ht'1 hr hr0))
      ((div_le_one (by linarith)).mpr (by linarith)), one_div]
  generalize L * max t₁ edge / (1 - max t₁ edge) = x₀ at hx₀pos hint
  refine ⟨x₀, hx₀pos, stepPrimitive L S x₀ - Real.log x₀, fun s hs => ?_⟩
  have hq : x₀ < Real.sqrt s := (Real.lt_sqrt hx₀pos.le).mpr hs
  have hq0 : 0 < Real.sqrt s := lt_trans hx₀pos hq
  have hs0 : 0 < s := lt_trans (pow_pos hx₀pos 2) hs
  have heq : Set.EqOn (stepIntegrand L S) (fun r => r⁻¹)
      (Set.uIcc x₀ (Real.sqrt s)) := by
    intro r hr
    rw [Set.uIcc_of_le hq.le] at hr
    exact hint r hr.1
  rw [stepPhase_eq_primitive]
  unfold stepPrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (stepIntegrand_intervalIntegrable hL hS 0 x₀ (by linarith) (by linarith))
    (stepIntegrand_intervalIntegrable hL hS x₀ (Real.sqrt s) (by linarith) (by linarith)),
    intervalIntegral.integral_congr heq, integral_inv_of_pos hx₀pos hq0,
    Real.log_div hq0.ne' hx₀pos.ne', Real.log_sqrt hs0.le]
  ring

/-- For `L > 0` and a step profile `S`, there is `B` that bounds `|s X'(s)|`, `|s² X''(s)|` and
`|s³ X'''(s)|` for `s ≥ 0`, where `X = stepPhase L S`. -/
theorem stepPhase_scaled (hL : 0 < L) (hS : IsStepProfile S edge) :
    ∃ B : ℝ, ∀ s, 0 ≤ s → |s * deriv (stepPhase L S) s| ≤ B ∧
      |s ^ 2 * iteratedDeriv 2 (stepPhase L S) s| ≤ B ∧
      |s ^ 3 * iteratedDeriv 3 (stepPhase L S) s| ≤ B := by
  have hf := stepPhase_contDiff hL hS
  obtain ⟨x₀, hx₀, C, hC⟩ := stepPhase_tail hL hS
  have hc1 : ContinuousOn (fun s => s * deriv (stepPhase L S) s) (Set.Icc 0 (x₀ ^ 2 + 1)) :=
    (continuous_id.mul (hf.continuous_deriv (by norm_num))).continuousOn
  have hc2 : ContinuousOn (fun s => s ^ 2 * iteratedDeriv 2 (stepPhase L S) s)
      (Set.Icc 0 (x₀ ^ 2 + 1)) :=
    ((continuous_pow 2).mul (hf.continuous_iteratedDeriv 2 (by norm_num))).continuousOn
  have hc3 : ContinuousOn (fun s => s ^ 3 * iteratedDeriv 3 (stepPhase L S) s)
      (Set.Icc 0 (x₀ ^ 2 + 1)) :=
    ((continuous_pow 3).mul (hf.continuous_iteratedDeriv 3 (by norm_num))).continuousOn
  obtain ⟨M1, hStrain⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn hc3
  have hB1 : M1 ≤ max (max M1 M2) (max M3 1) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB2 : M2 ≤ max (max M1 M2) (max M3 1) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB3 : M3 ≤ max (max M1 M2) (max M3 1) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB4 : 1 ≤ max (max M1 M2) (max M3 1) := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨max (max M1 M2) (max M3 1), fun s hs => ?_⟩
  rcases le_or_gt s (x₀ ^ 2 + 1) with hsK | hsK
  · have hmem : s ∈ Set.Icc 0 (x₀ ^ 2 + 1) := ⟨hs, hsK⟩
    have a1 := hStrain s hmem
    have a2 := hM2 s hmem
    have a3 := hM3 s hmem
    rw [Real.norm_eq_abs] at a1 a2 a3
    exact ⟨a1.trans hB1, a2.trans hB2, a3.trans hB3⟩
  · have hev : stepPhase L S =ᶠ[nhds s] fun y => C + Real.log y / 2 := by
      filter_upwards [Ioi_mem_nhds (show x₀ ^ 2 < s by linarith)] with y hy
      exact hC y hy
    obtain ⟨d1, d2, d3⟩ := iteratedDeriv_const_add_log_div_two C s (lt_of_le_of_lt (by positivity) hsK).ne'
    rw [hev.deriv_eq, d1, hev.iteratedDeriv_eq 2, d2, hev.iteratedDeriv_eq 3, d3]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos (by norm_num)]; linarith
    · rw [abs_of_neg (by norm_num)]; linarith
    · rw [abs_one]; exact hB4

end Internal

open Internal in
/-- For `L > 0` and a step profile `S`, `stepPhase L S` is a radial phase and vanishes for
`s ≤ (L·edge/(1 - edge))²`. The proof puts together `stepPhase_contDiff` (the phase is `C³`),
`stepPhase_scaled` (one bound for `s X'`, `s² X''` and `s³ X'''` on `s ≥ 0`) and `stepPhase_zero`.
-/
theorem stepPhase_holds : StepPhaseHolds := by
  intro L edge S hL hS
  refine ⟨⟨⟨1, one_pos, (stepPhase_contDiff hL hS).contDiffOn⟩, stepPhase_scaled hL hS⟩,
    fun s hs => stepPhase_zero hL hS s hs⟩

end Instantiation

end CellReduction

end Breakdown
