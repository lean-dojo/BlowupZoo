/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Reduced
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The certificate checker for the smooth step

Rational arithmetic, checked by the Lean kernel, for bracketing the bump `bumpG` and its derivative
`bumpQ`. Polynomials with rational coefficients are lists evaluated by Horner's rule (`pevalR`,
`pevalQ`), with exact sums, products, derivatives, integrals and interval bounds. The checker
`certOK` walks down from `y = 1/2`, where the bump equals `e^(-4)`, through cells that each carry
an upper and a lower polynomial for the bump, certified by the sign of the residual `dcoefL` of
`y^2 (1 - y)^2 G' = (1 - 2y) G`; the residual `ecoefL` bounds `bumpQ`. `certOK_sound` turns a
successful check into real bounds, and a coarse certificate gives `0.00702 ≤ flatZ ≤ 0.00704`
(`crude_bounds`).
-/

public section

noncomputable section

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup.Lit

/-- The bump `exp(-1 / (y (1 - y)))` whose integral over `[0, 1]` is `flatZ`. -/
@[expose] def bumpG (y : ℝ) : ℝ := Real.exp (-1 / (y * (1 - y)))

/-- The derivative of the bump on `(0, 1)`: `bumpG y (1 - 2y) / (y^2 (1 - y)^2)`. -/
@[expose] def bumpQ (y : ℝ) : ℝ := bumpG y * ((1 - 2 * y) / (y ^ 2 * (1 - y) ^ 2))

/-- The real value at `x` of the polynomial with rational coefficients `l`, lowest degree first,
by Horner's rule. -/
@[expose] def pevalR : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * pevalR cs x

/-- The rational value at `x` of the polynomial with coefficients `l`, by Horner's rule. -/
@[expose] def pevalQ : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, x => c + x * pevalQ cs x

/-- The sum of two coefficient lists. -/
@[expose] def paddL : List ℚ → List ℚ → List ℚ
  | [], m => m
  | c :: cs, [] => c :: cs
  | c :: cs, d :: ds => (c + d) :: paddL cs ds

/-- A rational multiple of a coefficient list. -/
@[expose] def psmulL (a : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => (a * c) :: psmulL a cs

/-- The product of two coefficient lists. -/
@[expose] def pmulL : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | c :: cs, m => paddL (psmulL c m) (0 :: pmulL cs m)

/-- The derivative of a coefficient list. -/
@[expose] def pderivL : List ℚ → List ℚ
  | [] => []
  | _ :: cs => paddL cs (0 :: pderivL cs)

/-- The integral `∫_0^h t^k P(t) dt` of a coefficient list `P` times `t^k`, computed exactly, with
`p` standing for `h^k`. -/
@[expose] def pintL : ℚ → ℕ → ℚ → List ℚ → ℚ
  | _, _, _, [] => 0
  | p, k, h, c :: cs => c * (p * h) / ((k : ℚ) + 1) + pintL (p * h) (k + 1) h cs

/-- A lower and an upper bound for a polynomial on `[0, h]`, by interval arithmetic in Horner's
rule. -/
@[expose] def pbndL (h : ℚ) : List ℚ → ℚ × ℚ
  | [] => (0, 0)
  | c :: cs =>
    let r := pbndL h cs
    (c + min 0 (h * r.1), c + max 0 (h * r.2))

/-- The coefficients of `(b - t)^2 (1 - b + t)^2`, the factor `y^2 (1 - y)^2` at `y = b - t`. -/
@[expose] def qcoefL (b : ℚ) : List ℚ := pmulL (pmulL [b, -1] [b, -1]) (pmulL [1 - b, 1] [1 - b, 1])

/-- The coefficients of `(1 - 2b) + 2t`, the factor `1 - 2y` at `y = b - t`. -/
@[expose] def rcoefL (b : ℚ) : List ℚ := [1 - 2 * b, 2]

/-- The residual `q P' + r P` with `q = (b - t)^2 (1 - b + t)^2` and `r = (1 - 2b) + 2t`. Its sign
on a cell certifies `P` as a bound for the bump. -/
@[expose] def dcoefL (b : ℚ) (P : List ℚ) : List ℚ :=
  paddL (pmulL (qcoefL b) (pderivL P)) (pmulL (rcoefL b) P)

/-- The residual `B q - r P`, whose sign on a cell certifies the bound `bumpQ ≤ B` there. -/
@[expose] def ecoefL (B b : ℚ) (P : List ℚ) : List ℚ :=
  paddL (psmulL B (qcoefL b)) (psmulL (-1) (pmulL (rcoefL b) P))

/-- A rational lower bound for `e^(-4)`. -/
@[expose] def expNeg4Lo : ℚ := 183156388887341802 / 10000000000000000000

/-- A rational upper bound for `e^(-4)`. -/
@[expose] def expNeg4Hi : ℚ := 183156388887341804 / 10000000000000000000

/-- The checker for a list of cells, from the point `b` with brackets `Flo ≤ bumpG b ≤ Fhi` and
running integral bounds `Ilo`, `Ihi`. Each cell `(h, P, Q)` must have `P` above and `Q` below the
bump on `[b - h, b]` by the signs of their residuals, and `P` must also certify `bumpQ ≤ B`.
The checker then moves to `b - h`. -/
@[expose]
def runCells (B : ℚ) : ℚ → ℚ → ℚ → ℚ → ℚ → List (ℚ × List ℚ × List ℚ) → Option (ℚ × ℚ × ℚ × ℚ × ℚ)
  | b, Fhi, Flo, Ihi, Ilo, [] => some (b, Fhi, Flo, Ihi, Ilo)
  | b, Fhi, Flo, Ihi, Ilo, (h, P, Q) :: cs =>
      if 0 < h ∧ 0 < b - h ∧ Fhi ≤ pevalQ P 0 ∧ 0 ≤ (pbndL h (dcoefL b P)).1 ∧
          pevalQ Q 0 ≤ Flo ∧ (pbndL h (dcoefL b Q)).2 ≤ 0 ∧ 0 ≤ (pbndL h (ecoefL B b P)).1 then
        runCells B (b - h) (pevalQ P h) (pevalQ Q h) (Ihi + pintL 1 0 h P) (Ilo + pintL 1 0 h Q) cs
      else none

/-- The certificate check: run the cells from `y = 1/2` with the bracket of `e^(-4)` and check that
the run ends at `a` with the bump at most `Fa` there and integral bounds within `Ilo` and `Ihi`. -/
@[expose] def certOK (B : ℚ) (cs : List (ℚ × List ℚ × List ℚ)) (a Fa Ihi Ilo : ℚ) : Bool :=
  match runCells B (1 / 2) expNeg4Hi expNeg4Lo 0 0 cs with
  | none => false
  | some (a', Fhi', _, Ihi', Ilo') => decide (0 ≤ B ∧ a' = a ∧ Fhi' ≤ Fa ∧ Ihi' ≤ Ihi ∧ Ilo ≤ Ilo')

/-- Real evaluation of a list at a rational point is the cast of its rational evaluation. -/
theorem pevalR_ratCast (l : List ℚ) (x : ℚ) : pevalR l (x : ℝ) = ((pevalQ l x : ℚ) : ℝ) := by
  induction l with
  | nil => simp [pevalR, pevalQ]
  | cons c cs ih =>
    simp only [pevalR, pevalQ, ih]
    push_cast
    ring

/-- Evaluation is additive on coefficient lists. -/
theorem pevalR_paddL (l m : List ℚ) (x : ℝ) : pevalR (paddL l m) x = pevalR l x + pevalR m x := by
  induction l generalizing m with
  | nil => simp [paddL, pevalR]
  | cons c cs ih =>
    cases m with
    | nil => simp [paddL, pevalR]
    | cons d ds =>
      simp only [paddL, pevalR, ih]
      push_cast
      ring

/-- Evaluation commutes with rational multiples. -/
theorem pevalR_psmulL (a : ℚ) (l : List ℚ) (x : ℝ) : pevalR (psmulL a l) x =
    (a : ℝ) * pevalR l x := by
  induction l with
  | nil => simp [psmulL, pevalR]
  | cons c cs ih =>
    simp only [psmulL, pevalR, ih]
    push_cast
    ring

/-- Evaluation is multiplicative on coefficient lists. -/
theorem pevalR_pmulL (l m : List ℚ) (x : ℝ) : pevalR (pmulL l m) x = pevalR l x * pevalR m x := by
  induction l with
  | nil => simp [pmulL, pevalR]
  | cons c cs ih =>
    simp only [pmulL, pevalR_paddL, pevalR_psmulL, pevalR, ih]
    push_cast
    ring

/-- The derivative of a polynomial is the evaluation of `pderivL`. -/
private theorem pevalR_hasDerivAt (l : List ℚ) (x : ℝ) :
    HasDerivAt (pevalR l) (pevalR (pderivL l) x) x := by
  induction l with
  | nil =>
    have h0 : pevalR [] = fun _ ↦ (0:ℝ) := funext fun _ ↦ by simp [pevalR]
    rw [h0]
    simpa [pderivL, pevalR] using hasDerivAt_const x (0:ℝ)
  | cons c cs ih =>
    have hf : pevalR (c :: cs) = fun y ↦ (c:ℝ) + y * pevalR cs y := funext fun y ↦ by rfl
    rw [hf]
    have h := ((hasDerivAt_id' x).mul ih).const_add (c : ℝ)
    simp only [pderivL, pevalR_paddL, pevalR]
    refine h.congr_deriv ?_
    push_cast
    ring

/-- `pintL` computes `∫_0^h t^k P(t) dt` when `p = h^k`. -/
private theorem pevalR_integral (l : List ℚ) (h p : ℚ) (k : ℕ) (hp : p = h ^ k) :
    ∫ t in (0 : ℝ)..(h : ℝ), t ^ k * pevalR l t = ((pintL p k h l : ℚ) : ℝ) := by
  induction l generalizing p k with
  | nil => simp [pevalR, pintL]
  | cons c cs ih =>
    have hcont : Continuous (pevalR cs) :=
      continuous_iff_continuousAt.2 fun t ↦ (pevalR_hasDerivAt cs t).continuousAt
    have h1 : (fun t : ℝ ↦ t ^ k * pevalR (c :: cs) t)
        = fun t ↦ (c:ℝ) * t ^ k + t ^ (k+1) * pevalR cs t := by
      funext t
      simp only [pevalR]
      ring
    rw [h1, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow,
      ih (p * h) (k+1) (by rw [hp]; ring)]
    · subst hp
      simp only [pintL]
      push_cast
      rw [zero_pow (Nat.succ_ne_zero k)]
      ring
    · exact (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
    · exact ((continuous_pow (k+1)).mul hcont).intervalIntegrable _ _

/-- `pintL 1 0 h` computes `∫_0^h P(t) dt`. -/
private theorem pevalR_integral_zero (l : List ℚ) (h : ℚ) :
    ∫ t in (0 : ℝ)..(h : ℝ), pevalR l t = ((pintL 1 0 h l : ℚ) : ℝ) := by
  have h1 := pevalR_integral l h 1 0 (by simp)
  simpa using h1

/-- `pbndL` bounds the polynomial on `[0, h]` from below and above. -/
theorem pbndL_sound (h : ℚ) (l : List ℚ) (hh : 0 ≤ h) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) h) :
    ((pbndL h l).1 : ℝ) ≤ pevalR l t ∧ pevalR l t ≤ ((pbndL h l).2 : ℝ) := by
  induction l with
  | nil => simp [pbndL, pevalR]
  | cons c cs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨ht0, hth⟩ := ht
    have hh' : (0:ℝ) ≤ h := by exact_mod_cast hh
    simp only [pbndL, pevalR]
    push_cast
    constructor
    · have hlo : min (0:ℝ) ((h:ℝ) * ((pbndL h cs).1 : ℝ)) ≤ t * pevalR cs t := by
        by_cases hS : 0 ≤ pevalR cs t
        · exact (min_le_left _ _).trans (mul_nonneg ht0 hS)
        · push Not at hS
          refine (min_le_right _ _).trans ?_
          nlinarith [mul_nonneg (sub_nonneg.2 hth) (neg_nonneg.2 hS.le),
            mul_nonneg hh' (sub_nonneg.2 ih1)]
      linarith
    · have hhi : t * pevalR cs t ≤ max (0:ℝ) ((h:ℝ) * ((pbndL h cs).2 : ℝ)) := by
        by_cases hS : pevalR cs t ≤ 0
        · refine le_trans ?_ (le_max_left _ _)
          nlinarith
        · push Not at hS
          refine le_trans ?_ (le_max_right _ _)
          nlinarith [mul_nonneg hh' (sub_nonneg.2 ih2), mul_nonneg (sub_nonneg.2 hth) hS.le]
      linarith

/-- The real value of the residual `dcoefL`. -/
private theorem pevalR_dcoefL (b : ℚ) (P : List ℚ) (t : ℝ) :
    pevalR (dcoefL b P) t =
      ((b : ℝ) - t) ^ 2 * (1 - b + t) ^ 2 * pevalR (pderivL P) t + ((1 - 2 * (b : ℝ)) + 2 * t) *
        pevalR P t := by
  simp only [dcoefL, qcoefL, rcoefL, pevalR_paddL, pevalR_pmulL, pevalR]
  push_cast
  ring

/-- The real value of the residual `ecoefL`. -/
private theorem pevalR_ecoefL (B b : ℚ) (P : List ℚ) (t : ℝ) :
    pevalR (ecoefL B b P) t =
      (B : ℝ) * (((b : ℝ) - t) ^ 2 * (1 - b + t) ^ 2) - ((1 - 2 * (b : ℝ)) + 2 * t) *
        pevalR P t := by
  simp only [ecoefL, qcoefL, rcoefL, pevalR_paddL, pevalR_pmulL, pevalR_psmulL, pevalR]
  push_cast
  ring

/-- The bump has derivative `bumpQ` on `(0, 1)`. -/
theorem bumpG_hasDerivAt (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : HasDerivAt bumpG (bumpQ y) y := by cas

/-- The bump is interval integrable between any two points of `[0, 1]`. -/
private theorem bumpG_intervalIntegrable (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable bumpG volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · exact (by unfold bumpG; fun_prop : Measurable bumpG).aestronglyMeasurable
  · refine (MeasureTheory.ae_restrict_mem measurableSet_uIoc).mono fun y hy ↦ ?_
    rw [Set.mem_uIoc] at hy
    have hy0 : 0 < y := by rcases hy with hy | hy <;> linarith [ha.1, hb.1, hy.1]
    have hy1 : y ≤ 1 := by rcases hy with hy | hy <;> linarith [ha.2, hb.2, hy.2]
    change ‖bumpG y‖ ≤ 1
    rw [Real.norm_eq_abs, bumpG, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg hy0.le (by linarith))

/-- The bump is symmetric about `1/2` and its derivative antisymmetric. -/
theorem bumpG_symm (y : ℝ) : bumpG (1 - y) = bumpG y ∧ bumpQ (1 - y) = -bumpQ y := by
  have h1 : bumpG (1 - y) = bumpG y := by cas
  refine ⟨h1, ?_⟩
  unfold bumpQ
  rw [h1, show (1 : ℝ) - (1 - y) = y by ring]
  ring

/-- The bump is nondecreasing on `(0, 1/2]`. -/
theorem bumpG_mono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) : bumpG x ≤ bumpG y := by
  unfold bumpG
  apply Real.exp_le_exp.2
  have hx' : 0 < x * (1 - x) := mul_pos hx (by linarith)
  have hxy' : x * (1 - x) ≤ y * (1 - y) := by nlinarith
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact one_div_le_one_div_of_le hx' hxy'

/-- By symmetry, `flatZ` is twice the integral of the bump over `[0, 1/2]`. -/
private theorem flatZ_eq_two_mul : flatZ = 2 * ∫ y in (0 : ℝ)..(1 / 2 : ℝ), bumpG y := by
  have hI : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable bumpG volume a b :=
    bumpG_intervalIntegrable
  have e : flatZ = ∫ y in (0 : ℝ)..1, bumpG y := rfl
  rw [e, ← intervalIntegral.integral_add_adjacent_intervals
    (hI 0 (1 / 2) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩)
    (hI (1 / 2) 1 ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩)]
  have h2 : ∫ y in (1 / 2 : ℝ)..1, bumpG y = ∫ y in (0 : ℝ)..(1 / 2), bumpG y := by
    have h := intervalIntegral.integral_comp_sub_left (fun y ↦ bumpG y) (1 : ℝ)
        (a := 1 / 2) (b := 1)
    rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro y _
    exact ((bumpG_symm y).1).symm
  rw [h2]
  ring

/-- The tail of the integral: `0 ≤ ∫_0^a bumpG ≤ a F` when `bumpG a ≤ F` and `0 < a ≤ 1/2`. -/
theorem bumpG_tail (a F : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 2) (hF : bumpG a ≤ F) :
    0 ≤ ∫ y in (0 : ℝ)..a, bumpG y ∧ ∫ y in (0 : ℝ)..a, bumpG y ≤ a * F := by
  obtain ⟨-, hcont, hnn⟩ := BoussinesqBlowup.ReducedSystem.flatStep_contDiff_aux3
  have e : ∫ y in (0 : ℝ)..a, bumpG y = ∫ y in (0 : ℝ)..a,
      expNegInvGlue y * expNegInvGlue (1 - y) :=
    BoussinesqBlowup.ReducedSystem.flatStep_contDiff_aux4 ⟨le_rfl, zero_le_one⟩ ⟨ha.le, by linarith⟩
  rw [e]
  have hF0 : 0 ≤ F := (Real.exp_pos _).le.trans hF
  constructor
  · exact intervalIntegral.integral_nonneg ha.le fun y _ ↦ hnn y
  · have h : ∫ y in (0 : ℝ)..a, expNegInvGlue y * expNegInvGlue (1 - y) ≤ ∫ _ in (0 : ℝ)..a, F := by
      apply intervalIntegral.integral_mono_on ha.le (hcont.intervalIntegrable _ _)
          intervalIntegrable_const
      intro y hy
      by_cases hy' : y ∈ Ioo (0 : ℝ) 1
      · rw [← BoussinesqBlowup.ReducedSystem.flatStep_contDiff_aux1 hy']
        exact (bumpG_mono y a hy'.1 hy.2 ha').trans hF
      · rw [BoussinesqBlowup.ReducedSystem.flatStep_contDiff_aux2 hy']
        exact hF0
    simpa using h

/-- The derivative of the bump is at most `720 a^4 / (1 - a)^2` on `(0, a]` for `a ≤ 1/2`. -/
private theorem bumpQ_tail (a y : ℝ) (hy : 0 < y) (hya : y ≤ a) (ha : a ≤ 1 / 2) :
    |bumpQ y| ≤ 720 * a ^ 4 / (1 - a) ^ 2 := by
  have h1 : 0 < 1 - y := by linarith
  have ha1 : 0 < 1 - a := by linarith
  have hq : 0 ≤ bumpQ y := by
    unfold bumpQ bumpG
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith) (by positivity))
  rw [abs_of_nonneg hq]
  have hexp : Real.exp (-1 / (y * (1 - y))) ≤ 720 * y ^ 6 := by
    have h2 : Real.exp (-1 / (y * (1 - y))) ≤ Real.exp (-(1 / y)) := by
      rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (mul_pos hy h1) (by nlinarith)
    have h4 := Real.pow_div_factorial_le_exp (x := 1 / y) (by positivity) 6
    have h720 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [h720] at h4
    have h5 : Real.exp (-(1 / y)) ≤ 720 * y ^ 6 := by
      rw [Real.exp_neg]
      calc (Real.exp (1 / y))⁻¹ ≤ ((1 / y) ^ 6 / 720)⁻¹ := inv_anti₀ (by positivity) h4
        _ = 720 * y ^ 6 := by field_simp
    exact h2.trans h5
  have hfrac : (1 - 2 * y) / (y ^ 2 * (1 - y) ^ 2) ≤ 1 / (y ^ 2 * (1 - a) ^ 2) := by
    apply div_le_div₀ zero_le_one (by linarith) (by positivity)
    have : (1 - a) ^ 2 ≤ (1 - y) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  unfold bumpQ bumpG
  calc Real.exp (-1 / (y * (1 - y))) * ((1 - 2 * y) / (y ^ 2 * (1 - y) ^ 2))
      ≤ 720 * y ^ 6 * (1 / (y ^ 2 * (1 - a) ^ 2)) :=
        mul_le_mul hexp hfrac (div_nonneg (by linarith) (by positivity)) (by positivity)
    _ = 720 * y ^ 4 / (1 - a) ^ 2 := by field_simp
    _ ≤ 720 * a ^ 4 / (1 - a) ^ 2 := by gcongr

/-- The bump at `1/2` is `e^(-4)`, and the rationals `expNeg4Lo` and `expNeg4Hi` bracket it. -/
theorem exp_neg_four_mem :
    bumpG (1 / 2) = Real.exp (-4) ∧ ((expNeg4Lo : ℚ) : ℝ) ≤ Real.exp (-4) ∧
    Real.exp (-4) ≤ ((expNeg4Hi : ℚ) : ℝ) := by
  refine ⟨by unfold bumpG; norm_num, ?_⟩
  have h := Real.exp_bound (x := (-1 : ℝ)) (by norm_num) (n := 24) (by norm_num)
  have hlo : (5478005071328128091862887 / 14890761641597746544640000 : ℝ) ≤ Real.exp (-1) := by
    have h2 := (abs_le.1 h).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    linarith
  have hhi : Real.exp (-1) ≤ (5478005071328128091862937 / 14890761641597746544640000 : ℝ) := by
    have h2 := (abs_le.1 h).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    linarith
  have e4 : Real.exp (-4) = Real.exp (-1) ^ 4 := by cas
  rw [e4]
  constructor
  · calc ((expNeg4Lo : ℚ) : ℝ) ≤
          (5478005071328128091862887 / 14890761641597746544640000 : ℝ) ^ 4 := by
          norm_num [expNeg4Lo]
      _ ≤ Real.exp (-1) ^ 4 := pow_le_pow_left₀ (by norm_num) hlo 4
  · calc Real.exp (-1) ^ 4 ≤ (5478005071328128091862937 / 14890761641597746544640000 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hhi 4
      _ ≤ ((expNeg4Hi : ℚ) : ℝ) := by norm_num [expNeg4Hi]

/-- The derivative of `u ↦ P(u) exp(1 / (y (1 - y)))` with `y = b - u`, which brings in the residual
`dcoefL b P`. A step of `cell_upper`. -/
private theorem cell_upper_aux (b : ℚ) (P : List ℚ) (u : ℝ) (hy0 : 0 < (b : ℝ) - u)
    (hy1 : 0 < 1 - ((b : ℝ) - u)) :
    HasDerivAt (fun u : ℝ ↦ pevalR P u * Real.exp (1 / (((b : ℝ) - u) * (1 - ((b : ℝ) - u)))))
      (Real.exp (1 / (((b : ℝ) - u) * (1 - ((b : ℝ) - u)))) /
        (((b : ℝ) - u) ^ 2 * (1 - b + u) ^ 2) *
        pevalR (dcoefL b P) u) u := by
  have hne1 : (b : ℝ) - u ≠ 0 := hy0.ne'
  have hne2 : 1 - ((b : ℝ) - u) ≠ 0 := hy1.ne'
  have hne3 : 1 - (b : ℝ) + u ≠ 0 := by linarith
  have hne : ((b : ℝ) - u) * (1 - ((b : ℝ) - u)) ≠ 0 := mul_ne_zero hne1 hne2
  have hdm : HasDerivAt (fun u : ℝ ↦ ((b : ℝ) - u) * (1 - ((b : ℝ) - u)))
      ((0 - 1) * (1 - ((b : ℝ) - u)) + ((b : ℝ) - u) * (0 - (0 - 1))) u :=
    ((hasDerivAt_const u (b : ℝ)).sub (hasDerivAt_id u)).mul
      ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_const u (b : ℝ)).sub (hasDerivAt_id u)))
  have hexp := ((hasDerivAt_const u (1 : ℝ)).div hdm hne).exp
  simp only [Pi.div_apply] at hexp
  have hφ' := (pevalR_hasDerivAt P u).mul hexp
  refine hφ'.congr_deriv ?_
  rw [pevalR_dcoefL]
  field_simp
  ring

/-- An upper polynomial on one cell: if `bumpG b ≤ P(0)` and the residual `dcoefL b P` is
nonnegative on `[0, h]`, then `bumpG (b - t) ≤ P(t)` on `[0, h]`. -/
theorem cell_upper (b h : ℚ) (P : List ℚ) (hh : 0 < h) (hb0 : 0 < b - h) (hb1 : b ≤ 1 / 2)
    (hP0 : bumpG b ≤ pevalR P 0) (hD : ∀ t ∈ Icc (0 : ℝ) h, 0 ≤ pevalR (dcoefL b P) t) :
    ∀ t ∈ Icc (0 : ℝ) h, bumpG ((b : ℝ) - t) ≤ pevalR P t := by
  intro t ht
  have hb0' : (0 : ℝ) < (b : ℝ) - (h : ℝ) := by cas
  have hb1' : (b : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hb1; push_cast at this; linarith
  set φ : ℝ → ℝ := fun u ↦ pevalR P u * Real.exp (1 / (((b : ℝ) - u) * (1 - ((b : ℝ) - u)))) with hφ
  have hm : ∀ u ∈ Icc (0 : ℝ) h, HasDerivAt φ
      (Real.exp (1 / (((b : ℝ) - u) * (1 - ((b : ℝ) - u)))) /
        (((b : ℝ) - u) ^ 2 * (1 - b + u) ^ 2) *
        pevalR (dcoefL b P) u) u :=
    fun u hu ↦ cell_upper_aux b P u (by linarith [hu.2]) (by linarith [hu.1])
  have hmono : MonotoneOn φ (Icc (0 : ℝ) h) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun u hu ↦ (hm u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hm u (interior_subset hu)).hasDerivWithinAt)
    intro u hu
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le (by positivity)) (hD u (interior_subset hu))
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) h := ⟨le_rfl, by exact_mod_cast hh.le⟩
  have hone : bumpG (b : ℝ) * Real.exp (1 / ((b : ℝ) * (1 - b))) = 1 := by cas
  have hφ0 : 1 ≤ φ 0 := by
    simp only [hφ, sub_zero]
    calc (1 : ℝ) = bumpG (b : ℝ) * Real.exp (1 / ((b : ℝ) * (1 - b))) := hone.symm
      _ ≤ pevalR P 0 * Real.exp (1 / ((b : ℝ) * (1 - b))) :=
          mul_le_mul_of_nonneg_right hP0 (Real.exp_pos _).le
  have hφt : 1 ≤ φ t := hφ0.trans (hmono h0mem ht ht.1)
  have hc : bumpG ((b : ℝ) - t) = (Real.exp (1 / (((b : ℝ) - t) * (1 - ((b : ℝ) - t)))))⁻¹ := by cas
  rw [hc, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  simpa [hφ] using hφt

/-- A lower polynomial on one cell: if `Q(0) ≤ bumpG b` and the residual `dcoefL b Q` is
nonpositive on `[0, h]`, then `Q(t) ≤ bumpG (b - t)` on `[0, h]`. -/
theorem cell_lower (b h : ℚ) (Q : List ℚ) (hh : 0 < h) (hb0 : 0 < b - h) (hb1 : b ≤ 1 / 2)
    (hQ0 : pevalR Q 0 ≤ bumpG b) (hD : ∀ t ∈ Icc (0 : ℝ) h, pevalR (dcoefL b Q) t ≤ 0) :
    ∀ t ∈ Icc (0 : ℝ) h, pevalR Q t ≤ bumpG ((b : ℝ) - t) := by
  intro t ht
  have hb0' : (0 : ℝ) < (b : ℝ) - (h : ℝ) := by cas
  have hb1' : (b : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hb1; push_cast at this; linarith
  set φ : ℝ → ℝ := fun u ↦ pevalR Q u * Real.exp (1 / (((b : ℝ) - u) * (1 - ((b : ℝ) - u)))) with hφ
  have hm : ∀ u ∈ Icc (0 : ℝ) h, HasDerivAt φ
      (Real.exp (1 / (((b : ℝ) - u) * (1 - ((b : ℝ) - u)))) /
        (((b : ℝ) - u) ^ 2 * (1 - b + u) ^ 2) *
        pevalR (dcoefL b Q) u) u :=
    fun u hu ↦ cell_upper_aux b Q u (by linarith [hu.2]) (by linarith [hu.1])
  have hanti : AntitoneOn φ (Icc (0 : ℝ) h) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun u hu ↦ (hm u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hm u (interior_subset hu)).hasDerivWithinAt)
    intro u hu
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.exp_pos _).le (by positivity))
      (hD u (interior_subset hu))
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) h := ⟨le_rfl, by exact_mod_cast hh.le⟩
  have hone : bumpG (b : ℝ) * Real.exp (1 / ((b : ℝ) * (1 - b))) = 1 := by cas
  have hφ0 : φ 0 ≤ 1 := by
    simp only [hφ, sub_zero]
    calc pevalR Q 0 * Real.exp (1 / ((b : ℝ) * (1 - b)))
        ≤ bumpG (b : ℝ) * Real.exp (1 / ((b : ℝ) * (1 - b))) :=
          mul_le_mul_of_nonneg_right hQ0 (Real.exp_pos _).le
      _ = 1 := hone
  have hφt : φ t ≤ 1 := (hanti h0mem ht ht.1).trans hφ0
  have hc : bumpG ((b : ℝ) - t) = (Real.exp (1 / (((b : ℝ) - t) * (1 - ((b : ℝ) - t)))))⁻¹ := by cas
  have key : pevalR Q t * Real.exp (1 / (((b : ℝ) - t) * (1 - ((b : ℝ) - t)))) ≤ 1 := by linarith
  rw [hc]
  have := (le_mul_inv_iff₀ (Real.exp_pos (1 / (((b : ℝ) - t) * (1 - ((b : ℝ) - t)))))).2 key
  simpa using this

/-- A slope bound on one cell: if `P` bounds the bump from above and `ecoefL B b P ≥ 0` on
`[0, h]`, then `bumpQ (b - t) ≤ B` there. -/
private theorem cell_slope (B b h : ℚ) (P : List ℚ) (hb0 : 0 < b - h) (hb1 : b ≤ 1 / 2)
    (hP : ∀ t ∈ Icc (0 : ℝ) h, bumpG ((b : ℝ) - t) ≤ pevalR P t)
    (hE : ∀ t ∈ Icc (0 : ℝ) h, 0 ≤ pevalR (ecoefL B b P) t) :
    ∀ t ∈ Icc (0 : ℝ) h, bumpQ ((b : ℝ) - t) ≤ B := by
  intro t ht
  have hb0' : (0 : ℝ) < (b : ℝ) - (h : ℝ) := by cas
  have hb1' : (b : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hb1; push_cast at this; linarith
  have hy0 : 0 < (b : ℝ) - t := by linarith [ht.2]
  have hy1 : 0 < 1 - (b : ℝ) + t := by linarith [ht.1]
  have hr : 0 ≤ (1 - 2 * (b : ℝ)) + 2 * t := by linarith [ht.1]
  have hq : 0 < ((b : ℝ) - t) ^ 2 * (1 - b + t) ^ 2 := by positivity
  have hE' := hE t ht
  rw [pevalR_ecoefL] at hE'
  have hPt := hP t ht
  unfold bumpQ
  rw [show (1 : ℝ) - 2 * ((b : ℝ) - t) = (1 - 2 * b) + 2 * t by ring,
    show (1 : ℝ) - ((b : ℝ) - t) = 1 - b + t by ring, ← mul_div_assoc, div_le_iff₀ hq]
  nlinarith [mul_le_mul_of_nonneg_right hPt hr]

/-- Soundness of a run of cells: a successful run from `b` to `a` brackets the bump at `a`, brackets
`∫_a^b bumpG` by the accumulated integrals, and gives `bumpQ ≤ B` on `[a, b)`. -/
private theorem runCells_sound (B : ℚ) (cs : List (ℚ × List ℚ × List ℚ)) :
    ∀ (b Fhi Flo Ihi Ilo a Fa Ga Ihi' Ilo' : ℚ),
      runCells B b Fhi Flo Ihi Ilo cs = some (a, Fa, Ga, Ihi', Ilo') →
      0 < b → b ≤ 1 / 2 → bumpG b ≤ Fhi → (Flo : ℝ) ≤ bumpG b →
      0 < a ∧ a ≤ b ∧ bumpG a ≤ Fa ∧ (Ga : ℝ) ≤ bumpG a ∧
        (Ilo' : ℝ) - Ilo ≤ ∫ y in (a : ℝ)..b, bumpG y ∧ ∫ y in (a : ℝ)..b, bumpG y ≤
          (Ihi' : ℝ) - Ihi ∧
        ∀ y ∈ Ico (a : ℝ) b, bumpQ y ≤ B := by
  induction cs with
  | nil =>
    intro b Fhi Flo Ihi Ilo a Fa Ga Ihi' Ilo' hrun hb _ hFhi hFlo
    simp only [runCells, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hrun
    refine ⟨hb, le_rfl, hFhi, hFlo, by simp, by simp, fun y hy ↦ absurd hy.2 (not_lt.2 hy.1)⟩
  | cons c cs ih =>
    intro b Fhi Flo Ihi Ilo a Fa Ga Ihi' Ilo' hrun _ hb1 hFhi hFlo
    obtain ⟨h, P, Q⟩ := c
    simp only [runCells] at hrun
    by_cases hcond : 0 < h ∧ 0 < b - h ∧ Fhi ≤ pevalQ P 0 ∧ 0 ≤ (pbndL h (dcoefL b P)).1 ∧
        pevalQ Q 0 ≤ Flo ∧ (pbndL h (dcoefL b Q)).2 ≤ 0 ∧ 0 ≤ (pbndL h (ecoefL B b P)).1
    · rw [ite_eq_left hcond] at hrun
      obtain ⟨hh, hbh, hP0, hDP, hQ0, hDQ, hEP⟩ := hcond
      have hh' : (0 : ℝ) ≤ h := by exact_mod_cast hh.le
      have hb0' : (0 : ℝ) < (b : ℝ) - (h : ℝ) := by cas
      have hb1' : (b : ℝ) ≤ 1 / 2 := by
        have := (Rat.cast_le (K := ℝ)).2 hb1; push_cast at this; linarith
      have hP0' : bumpG b ≤ pevalR P 0 := by
        have e : pevalR P 0 = ((pevalQ P 0 : ℚ) : ℝ) := by simpa using pevalR_ratCast P 0
        rw [e]; exact hFhi.trans (by exact_mod_cast hP0)
      have hQ0' : pevalR Q 0 ≤ bumpG b := by
        have e : pevalR Q 0 = ((pevalQ Q 0 : ℚ) : ℝ) := by simpa using pevalR_ratCast Q 0
        rw [e]; exact le_trans (by exact_mod_cast hQ0) hFlo
      have hDP' : ∀ t ∈ Icc (0 : ℝ) h, 0 ≤ pevalR (dcoefL b P) t := fun t ht ↦
        le_trans (by exact_mod_cast hDP) (pbndL_sound h _ hh.le t ht).1
      have hDQ' : ∀ t ∈ Icc (0 : ℝ) h, pevalR (dcoefL b Q) t ≤ 0 := fun t ht ↦
        (pbndL_sound h _ hh.le t ht).2.trans (by exact_mod_cast hDQ)
      have hEP' : ∀ t ∈ Icc (0 : ℝ) h, 0 ≤ pevalR (ecoefL B b P) t := fun t ht ↦
        le_trans (by exact_mod_cast hEP) (pbndL_sound h _ hh.le t ht).1
      have hup := cell_upper b h P hh hbh hb1 hP0' hDP'
      have hlo := cell_lower b h Q hh hbh hb1 hQ0' hDQ'
      have hsl := cell_slope B b h P hbh hb1 hup hEP'
      have hmem : ((h : ℚ) : ℝ) ∈ Icc (0 : ℝ) h := ⟨hh', le_rfl⟩
      have hFhi1 : bumpG ((b - h : ℚ) : ℝ) ≤ ((pevalQ P h : ℚ) : ℝ) := by
        rw [← pevalR_ratCast]; push_cast; exact hup h hmem
      have hFlo1 : ((pevalQ Q h : ℚ) : ℝ) ≤ bumpG ((b - h : ℚ) : ℝ) := by
        rw [← pevalR_ratCast]; push_cast; exact hlo h hmem
      have hb1'' : b - h ≤ 1 / 2 := by linarith
      obtain ⟨ha0, hab, hFa, hGa, hIlo, hIhi, hq⟩ := ih (b - h) (pevalQ P h) (pevalQ Q h)
        (Ihi + pintL 1 0 h P) (Ilo + pintL 1 0 h Q) a Fa Ga Ihi' Ilo' hrun hbh hb1'' hFhi1 hFlo1
      have hint : ∫ t in (0 : ℝ)..(h : ℝ), bumpG ((b : ℝ) - t) =
          ∫ y in ((b - h : ℚ) : ℝ)..(b : ℝ), bumpG y := by
        norm_num
      have hcont : ContinuousOn (fun t : ℝ ↦ bumpG ((b : ℝ) - t)) (uIcc (0 : ℝ) h) := by
        intro t ht
        rw [uIcc_of_le hh'] at ht
        have hy : (b : ℝ) - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        exact ((bumpG_hasDerivAt _ hy).continuousAt.comp
          (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
      have hPd : Differentiable ℝ (pevalR P) := fun x ↦ (pevalR_hasDerivAt P x).differentiableAt
      have hQd : Differentiable ℝ (pevalR Q) := fun x ↦ (pevalR_hasDerivAt Q x).differentiableAt
      have hIup : ∫ t in (0 : ℝ)..(h : ℝ), bumpG ((b : ℝ) - t) ≤ ((pintL 1 0 h P : ℚ) : ℝ) := by
        rw [← pevalR_integral_zero]
        exact intervalIntegral.integral_mono_on hh' hcont.intervalIntegrable
          (hPd.continuous.intervalIntegrable _ _) fun t ht ↦ hup t ht
      have hIlo2 : ((pintL 1 0 h Q : ℚ) : ℝ) ≤ ∫ t in (0 : ℝ)..(h : ℝ), bumpG ((b : ℝ) - t) := by
        rw [← pevalR_integral_zero]
        exact intervalIntegral.integral_mono_on hh' (hQd.continuous.intervalIntegrable _ _)
          hcont.intervalIntegrable fun t ht ↦ hlo t ht
      have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
      have hab' : (a : ℝ) ≤ ((b - h : ℚ) : ℝ) := by exact_mod_cast hab
      have hsplit : ∫ y in (a : ℝ)..(b : ℝ), bumpG y =
          (∫ y in (a : ℝ)..((b - h : ℚ) : ℝ), bumpG y) +
            ∫ y in ((b - h : ℚ) : ℝ)..(b : ℝ), bumpG y := by
        push_cast at hab' ⊢
        exact (intervalIntegral.integral_add_adjacent_intervals
          (bumpG_intervalIntegrable _ _ ⟨ha0'.le, by linarith⟩ ⟨by linarith, by linarith⟩)
          (bumpG_intervalIntegrable _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)).symm
      rw [hint] at hIup hIlo2
      push_cast at hIlo hIhi hsplit hIup hIlo2 hab' hq ⊢
      refine ⟨ha0, by linarith, hFa, hGa, ?_, ?_, ?_⟩
      · rw [hsplit]; linarith
      · rw [hsplit]; linarith
      · intro y hy
        by_cases hyb : y < (b : ℝ) - h
        · exact hq y ⟨hy.1, hyb⟩
        · have ht : (b : ℝ) - y ∈ Icc (0 : ℝ) h := ⟨by linarith [hy.2], by linarith [not_lt.1 hyb]⟩
          have := hsl ((b : ℝ) - y) ht
          simpa using this
    · rw [ite_eq_right hcond] at hrun
      exact absurd hrun (by simp)

/-- Soundness of the checker: if `certOK B cs a Fa Ihi Ilo` holds then
`2 Ilo ≤ flatZ ≤ 2 (Ihi + a Fa)`, `0 < a ≤ 1/2`, `bumpG a ≤ Fa`, and `bumpQ ≤ B` on `[a, 1/2]`. -/
theorem certOK_sound (B : ℚ) (cs : List (ℚ × List ℚ × List ℚ)) (a Fa Ihi Ilo : ℚ)
    (hc : certOK B cs a Fa Ihi Ilo = true) :
    (2 * Ilo : ℝ) ≤ flatZ ∧ flatZ ≤ 2 * ((Ihi : ℝ) + a * Fa) ∧ 0 < a ∧ a ≤ 1 / 2 ∧ bumpG a ≤ Fa ∧
      ∀ y ∈ Icc (a : ℝ) (1 / 2), bumpQ y ≤ B := by
  unfold certOK at hc
  rcases hr : runCells B (1 / 2) expNeg4Hi expNeg4Lo 0 0 cs with _ | ⟨a', Fhi', Flo', Ihi', Ilo'⟩
  · rw [hr] at hc
    simp at hc
  · rw [hr] at hc
    simp only [decide_eq_true_eq] at hc
    obtain ⟨hB, rfl, hFa, hIhi, hIlo⟩ := hc
    obtain ⟨e4, hlo4, hhi4⟩ := exp_neg_four_mem
    have hhalf : bumpG (((1 / 2 : ℚ)) : ℝ) = Real.exp (-4) := by linarith
    obtain ⟨ha0, hab, hFa', _, hIlo', hIhi', hq⟩ :=
      runCells_sound B cs (1 / 2) expNeg4Hi expNeg4Lo 0 0
      a' Fhi' Flo' Ihi' Ilo' hr (by norm_num) le_rfl (by rw [hhalf]; exact hhi4)
        (by rw [hhalf]; exact hlo4)
    have ha' : (a' : ℝ) ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).2 hab; push_cast at this; exact this
    have ha0' : (0 : ℝ) < a' := by exact_mod_cast ha0
    have hFaR : bumpG (a' : ℝ) ≤ (Fa : ℝ) := hFa'.trans (by exact_mod_cast hFa)
    obtain ⟨ht0, ht1⟩ := bumpG_tail (a' : ℝ) (Fa : ℝ) ha0' ha' hFaR
    have hZ := flatZ_eq_two_mul
    have hsplit : ∫ y in (0 : ℝ)..(1 / 2), bumpG y =
        (∫ y in (0 : ℝ)..a', bumpG y) + ∫ y in (a' : ℝ)..(1 / 2), bumpG y :=
      (intervalIntegral.integral_add_adjacent_intervals
        (bumpG_intervalIntegrable _ _ ⟨le_rfl, zero_le_one⟩ ⟨ha0'.le, by linarith⟩)
        (bumpG_intervalIntegrable _ _ ⟨ha0'.le, by linarith⟩ ⟨by norm_num, by norm_num⟩)).symm
    push_cast at hIlo' hIhi' hq
    have hIloR : (Ilo : ℝ) ≤ Ilo' := by exact_mod_cast hIlo
    have hIhiR : (Ihi' : ℝ) ≤ Ihi := by exact_mod_cast hIhi
    refine ⟨?_, ?_, ha0, hab, hFaR, ?_⟩
    · rw [hZ, hsplit]; linarith
    · rw [hZ, hsplit]; nlinarith
    · intro y hy
      rcases eq_or_lt_of_le hy.2 with h | h
      · rw [h]
        unfold bumpQ
        norm_num
        exact_mod_cast hB
      · exact hq y ⟨hy.1, h⟩

-- Certificate data, kept in one command.
set_option linter.longDeclaration false in
/-- A coarse certificate, checked by kernel evaluation. -/
private theorem crude_bounds_aux :
    certOK (163 / 2000) [
    (mkRat 1 16, [mkRat 2702911225015691989 147573952589676412928,
      mkRat 3627786036073029431 1237940039285380274899124224,
      mkRat (-21623289800125535911) 73786976294838206464, 0,
      mkRat 2702911225015691989 2305843009213693952, 0,
      mkRat 14415526533417023941 9223372036854775808, 0,
      mkRat (-28831053066834047881) 4611686018427387904, 0,
      mkRat (-20181737146783833517) 576460752303423488],
      [mkRat 21623289800125458385 1180591620717411303424,
        mkRat (-29022288288584131395) 9903520314283042199192993792,
        mkRat (-10811644900062729193) 36893488147419103232, 0,
        mkRat 21623289800125458385 18446744073709551616, 0,
        mkRat 28831053066833944513 18446744073709551616, 0,
        mkRat (-14415526533416972257) 2305843009213693952, 0,
        mkRat (-2522717143347970145) 72057594037927936]),
    (mkRat 1 16, [mkRat 10146529561739615403 590295810358705651712,
      mkRat (-87838768974238809118627481) 2475880078570760549798248448,
      mkRat (-19570508233955532363) 73786976294838206464,
      mkRat 11080294303166815175 36893488147419103232,
      mkRat 11590595821305469007 9223372036854775808, mkRat 4537894372102797519 9223372036854775808,
      mkRat 14074531756701024315 18446744073709551616,
      mkRat (-606135589475470239) 144115188075855872,
      mkRat (-29847769934886848579) 2305843009213693952,
      mkRat (-29563044413345404797) 1152921504606846976,
      mkRat (-7536803704890195047) 144115188075855872,
      mkRat (-6274302962049548331) 144115188075855872],
      [mkRat 5073264672753340511 295147905179352825856,
        mkRat (-175677561441491718395974605) 4951760157141521099596496896,
        mkRat (-19570507816887962907) 73786976294838206464,
        mkRat 11080294067034398037 36893488147419103232,
        mkRat 23181191148596008001 18446744073709551616,
        mkRat 9075788550791243851 18446744073709551616,
        mkRat 28149062913516682255 36893488147419103232,
        mkRat (-19396338449859205821) 4611686018427387904,
        mkRat (-14923884649400154497) 1152921504606846976,
        mkRat (-7390760945831664405) 288230376151711744,
        mkRat (-30147214177092763499) 576460752303423488,
        mkRat (-12548605656675455423) 288230376151711744]),
    (mkRat 1 32, [mkRat 16561890806196727761 1180591620717411303424,
      mkRat (-316145663871175423296734197) 4951760157141521099596496896,
      mkRat (-821796932447727015) 4611686018427387904,
      mkRat 23403349784159669429 36893488147419103232,
      mkRat 12927098911899497989 9223372036854775808,
      mkRat 14251814662804641399 73786976294838206464,
      mkRat (-3693327419807492909) 1152921504606846976,
      mkRat (-9222396084044284621) 576460752303423488,
      mkRat (-10897286966467894381) 288230376151711744,
      mkRat (-17983853763050798765) 288230376151711744],
      [mkRat 16561890047384702505 1180591620717411303424,
        mkRat (-316145693844393369209845011) 4951760157141521099596496896,
        mkRat (-26297500633461173851) 147573952589676412928,
        mkRat 2925418588986777811 4611686018427387904,
        mkRat 12927098319621827473 9223372036854775808,
        mkRat 7125907004916399665 36893488147419103232,
        mkRat (-29546618004729844627) 9223372036854775808,
        mkRat (-18444791323008121349) 1152921504606846976,
        mkRat (-10897286467189612115) 288230376151711744,
        mkRat (-4495963234772262737) 72057594037927936]),
    (mkRat 1 32, [mkRat 28050816707997211803 2361183241434822606848,
      mkRat (-361244606686746780509179159) 4951760157141521099596496896,
      mkRat (-16309027322399208259) 147573952589676412928,
      mkRat 14921070130301303217 18446744073709551616,
      mkRat 25179087389563609487 18446744073709551616,
      mkRat (-3725719640498298185) 4611686018427387904,
      mkRat (-18218505314961257801) 2305843009213693952,
      mkRat (-15965772694231561133) 576460752303423488,
      mkRat (-15980235166666044357) 288230376151711744,
      mkRat (-7767774512543412483) 144115188075855872],
      [mkRat 7012703690081082167 590295810358705651712,
        mkRat (-180622309626675957272973331) 2475880078570760549798248448,
        mkRat (-16309026190002579785) 147573952589676412928,
        mkRat 14921069094275722119 18446744073709551616,
        mkRat 25179085641285609555 18446744073709551616,
        mkRat (-29805755054461440239) 36893488147419103232,
        mkRat (-18218504049982446577) 2305843009213693952,
        mkRat (-7982885792834191219) 288230376151711744,
        mkRat (-7990117028549341115) 144115188075855872,
        mkRat (-7767773973197840557) 144115188075855872]),
    (mkRat 1 32, [mkRat 22474306840261707277 2361183241434822606848,
      mkRat (-95728670159215306490382213) 1237940039285380274899124224,
      mkRat (-7987594299762397725) 295147905179352825856,
      mkRat 4453784276787639967 4611686018427387904, mkRat 10049266862063042541 9223372036854775808,
      mkRat (-13636602754043059431) 4611686018427387904,
      mkRat (-17949038946618666087) 1152921504606846976,
      mkRat (-12256071639334621423) 288230376151711744,
      mkRat (-16508874268907527947) 288230376151711744, mkRat 170698874430798995 2251799813685248],
      [mkRat 22474304718770419283 2361183241434822606848,
        mkRat (-191457337327817713816996855) 2475880078570760549798248448,
        mkRat (-15975187091526187137) 590295810358705651712,
        mkRat 2226891928183453787 2305843009213693952,
        mkRat 20098531826898975911 18446744073709551616,
        mkRat (-27273202933596578773) 9223372036854775808,
        mkRat (-560907414134246845) 36028797018963968,
        mkRat (-12256070482406873099) 288230376151711744,
        mkRat (-8254436355265484999) 144115188075855872,
        mkRat 21849453864634594203 288230376151711744]),
    (mkRat 59681 1048576, [mkRat 33555657681286084031 4722366482869645213696,
      mkRat (-1506825400531112942364950363) 19807040628566084398385987584,
      mkRat 20279017677200005579 295147905179352825856,
      mkRat 9795859279051537369 9223372036854775808, mkRat 6469406866831836867 18446744073709551616,
      mkRat (-15746484747856640889) 2305843009213693952,
      mkRat (-3750041833233294221) 144115188075855872,
      mkRat (-28730202717054777865) 576460752303423488, mkRat 1625401838967622141 72057594037927936,
      mkRat 21376944265384325243 36028797018963968, mkRat 3139991160111175879 1125899906842624,
      mkRat 4826632136555556567 562949953421312, mkRat 19372607282876472509 1125899906842624,
      mkRat 4623679062657222913 1125899906842624, mkRat (-11466372650889952613) 70368744177664],
      [mkRat 16777826807392074717 2361183241434822606848,
        mkRat (-1506825267379852057191416543) 19807040628566084398385987584,
        mkRat 5069753804912813701 73786976294838206464,
        mkRat 19591716183845887609 18446744073709551616,
        mkRat 6469406082825283053 18446744073709551616,
        mkRat (-7873241419795469013) 1152921504606846976,
        mkRat (-1875020689388909325) 72057594037927936,
        mkRat (-14365099617667083945) 288230376151711744,
        mkRat 1625401641990415333 72057594037927936, mkRat 21376941674781392151 36028797018963968,
        mkRat 6279981559171547837 2251799813685248, mkRat 9653263103263148459 1125899906842624,
        mkRat 19372604935172674173 1125899906842624, mkRat 9247357004656938121 2251799813685248,
        mkRat (-11466371261317231063) 70368744177664]),
    (mkRat 37949 1048576, [mkRat 15077557081975624159 4722366482869645213696,
      mkRat (-71968990533669979648354849) 1237940039285380274899124224,
      mkRat 17682258666394817987 73786976294838206464,
      mkRat 14936448008903834737 18446744073709551616,
      mkRat (-3563973260034761677) 1152921504606846976,
      mkRat (-20188030931330356237) 1152921504606846976,
      mkRat (-7400692762154005809) 288230376151711744,
      mkRat 18335453077369425431 144115188075855872, mkRat 9452555956543226767 9007199254740992,
      mkRat 17757362484316155609 4503599627370496, mkRat 15453464836394148825 2251799813685248,
      mkRat (-11978048640109725059) 562949953421312, mkRat (-17702204761546664633) 70368744177664],
      [mkRat 7538777291831017739 2361183241434822606848,
        mkRat (-575751846342624466521064567) 9903520314283042199192993792,
        mkRat 17682255736488675721 73786976294838206464,
        mkRat 1867055691746458423 2305843009213693952,
        mkRat (-7127945338986569819) 2305843009213693952,
        mkRat (-20188027586224001791) 1152921504606846976,
        mkRat (-29602766143510721943) 1152921504606846976,
        mkRat 18335450039230599043 144115188075855872, mkRat 2363138597569572427 2251799813685248,
        mkRat 17757359541965498105 4503599627370496, mkRat 7726731137896791579 1125899906842624,
        mkRat (-1497255831922118957) 70368744177664, mkRat (-8851100914167752085) 35184372088832]),
    (mkRat 26859 1048576, [mkRat 27099187358759518571 18889465931478580854784,
      mkRat (-189909885085674066966244213) 4951760157141521099596496896,
      mkRat 10866656027536736199 36893488147419103232,
      mkRat 4449176053537061455 36893488147419103232,
      mkRat (-29487849443060298897) 4611686018427387904,
      mkRat (-18314503248719515333) 1152921504606846976,
      mkRat 2228447384758376935 36028797018963968, mkRat 11259884532391027981 18014398509481984,
      mkRat 9983836280010930097 4503599627370496, mkRat (-7104524144126556725) 576460752303423488,
      mkRat (-14184812967733699089) 281474976710656, mkRat (-24966078890642840003) 70368744177664],
      [mkRat 6774795415571855333 4722366482869645213696,
        mkRat (-1519278805694184704282629895) 39614081257132168796771975168,
        mkRat 21733307486552502993 73786976294838206464,
        mkRat 17796700473134626607 147573952589676412928,
        mkRat (-29487843244471782713) 4611686018427387904,
        mkRat (-18314499398860279707) 1152921504606846976,
        mkRat 17827575330563245899 288230376151711744, mkRat 11259882165470676911 18014398509481984,
        mkRat 19967668362652836571 9007199254740992,
        mkRat (-7104522650697140729) 576460752303423488,
        mkRat (-14184809985969330827) 281474976710656,
        mkRat (-24966073642567689439) 70368744177664]),
    (mkRat 20189 1048576, [mkRat 6088235281560281795 9444732965739290427392,
      mkRat (-116287194593690615791259337) 4951760157141521099596496896,
      mkRat 20404161915095999803 73786976294838206464,
      mkRat (-11201774017331583693) 18446744073709551616,
      mkRat (-17038886357395770261) 2305843009213693952,
      mkRat 9508742842587334235 2305843009213693952, mkRat 14979861721308917323 72057594037927936,
      mkRat 16468977539683625247 18014398509481984, mkRat (-20403612457318982149) 36028797018963968,
      mkRat (-8704154207471834959) 281474976710656, mkRat (-7252183128756683323) 35184372088832,
      mkRat (-21928705478371829059) 35184372088832],
      [mkRat 12176467461542655895 18889465931478580854784,
        mkRat (-930297346310767151450444459) 39614081257132168796771975168,
        mkRat 20404156717769114903 73786976294838206464,
        mkRat (-11201771164027365609) 18446744073709551616,
        mkRat (-2129860252158546575) 288230376151711744, mkRat 297148138141570461 72057594037927936,
        mkRat 29959715811308263569 144115188075855872, mkRat 8234486672361404215 9007199254740992,
        mkRat (-20403607260132054563) 36028797018963968,
        mkRat (-17408303980717470279) 562949953421312, mkRat (-14504362562976290717) 70368744177664,
        mkRat (-21928699892714794577) 35184372088832]),
    (mkRat 15797 1048576, [mkRat 2671507495642845 9223372036854775808,
      mkRat (-543325915729125592180440581) 39614081257132168796771975168,
      mkRat 16660230262544854873 73786976294838206464,
      mkRat (-20793699397078756459) 18446744073709551616,
      mkRat (-6486604427477729533) 1152921504606846976,
      mkRat 19798326990922104135 576460752303423488, mkRat 5406354773802543997 18014398509481984,
      mkRat 15591820267887271131 72057594037927936, mkRat (-11081635868498556713) 1125899906842624,
      mkRat (-10733735430528654605) 140737488355328, mkRat (-27403786557617782737) 140737488355328],
      [mkRat 10942491427833533857 37778931862957161709568,
        mkRat (-67915721047796926781163067) 4951760157141521099596496896,
        mkRat 16660225277308919621 73786976294838206464,
        mkRat (-10396846587493017299) 9223372036854775808,
        mkRat (-6486602486492942407) 1152921504606846976,
        mkRat 1237395066667148913 36028797018963968, mkRat 10812706312121103397 36028797018963968,
        mkRat 15591815602351352927 72057594037927936, mkRat (-2770408138135956513) 281474976710656,
        mkRat (-10733732218676072469) 140737488355328,
        mkRat (-13701889178795285431) 70368744177664]),
    (mkRat 12729 1048576, [mkRat 19667741889951573781 151115727451828646838272,
      mkRat (-1227497722888790597335681781) 158456325028528675187087900672,
      mkRat 1554939611592289785 9223372036854775808,
      mkRat (-12616781210322123457) 9223372036854775808,
      mkRat (-9384321643499415829) 4611686018427387904,
      mkRat 17321793287561310385 288230376151711744, mkRat 4272295000502768463 18014398509481984,
      mkRat (-3676421867396408447) 2251799813685248, mkRat (-11645122494389704983) 562949953421312,
      mkRat (-18808573758557616421) 281474976710656, mkRat 17228705678797463925 35184372088832],
      [mkRat 19667735129379480429 151115727451828646838272,
        mkRat (-1227497334927195726484122557) 158456325028528675187087900672,
        mkRat 12439512616789852493 73786976294838206464,
        mkRat (-12616776873440978907) 9223372036854775808,
        mkRat (-9384318417741045953) 4611686018427387904,
        mkRat 8660893666691750885 144115188075855872, mkRat 17089174127791548991 72057594037927936,
        mkRat (-29411364829331421527) 18014398509481984,
        mkRat (-5822559245752831345) 281474976710656, mkRat (-9404283646657605957) 140737488355328,
        mkRat 17228699756617507101 35184372088832]),
    (mkRat 5245 524288, [mkRat 17674653364956392365 302231454903657293676544,
      mkRat (-337986009555596498230898453) 79228162514264337593543950336,
      mkRat 4357577749288198115 36893488147419103232,
      mkRat (-1580930729755962563) 1152921504606846976,
      mkRat 4615294476479093429 2305843009213693952, mkRat 20207346353711490897 288230376151711744,
      mkRat 1820075215895183947 288230376151711744, mkRat (-17237871877116571979) 4503599627370496,
      mkRat (-12407704243004065591) 562949953421312, mkRat 19871702142435569173 281474976710656,
      mkRat 8309271143550511203 4398046511104],
      [mkRat 17674646502777369607 302231454903657293676544,
        mkRat (-1351943550381945008290160793) 316912650057057350374175801344,
        mkRat 8715152114919811429 73786976294838206464,
        mkRat (-6323720463840268169) 4611686018427387904,
        mkRat 2307646342296178367 1152921504606846976,
        mkRat 20207338508215152679 288230376151711744,
        mkRat 7280298037006045249 1152921504606846976,
        mkRat (-8618932592258917351) 2251799813685248, mkRat (-6203849712858252949) 281474976710656,
        mkRat 1241980901703312391 17592186044416, mkRat 8309267917478409063 4398046511104]),
    (mkRat 8803 1048576, [mkRat 15884299167909601939 604462909807314587353088,
      mkRat (-1459688589022496385983602307) 633825300114114700748351602688,
      mkRat 11636905569661103009 147573952589676412928,
      mkRat (-11273815124005081441) 9223372036854775808,
      mkRat 12381515582906639041 2305843009213693952, mkRat 35365648404179422815 576460752303423488,
      mkRat (-11277584246440672919) 36028797018963968,
      mkRat (-22836263308264268843) 4503599627370496, mkRat (-5904992597914435723) 1125899906842624,
      mkRat 5644302330219440109 17592186044416, mkRat 1620654919304674009 549755813888],
      [mkRat 31768584587698429575 1208925819614629174706176,
        mkRat (-1459687997009893320738188197) 633825300114114700748351602688,
        mkRat 23273801067390072299 295147905179352825856,
        mkRat (-22547620490338749523) 18446744073709551616,
        mkRat 6190755112352249285 1152921504606846976,
        mkRat 17682816549702905063 288230376151711744,
        mkRat (-11277579365973847677) 36028797018963968,
        mkRat (-11418126712842268923) 2251799813685248,
        mkRat (-1476247510620147587) 281474976710656, mkRat 11288599775202880677 35184372088832,
        mkRat 3241308435906003757 1099511627776]),
    (mkRat 4111 1048576, [mkRat 3568715586039088281 302231454903657293676544,
      mkRat (-387673471007370582634300973) 316912650057057350374175801344,
      mkRat 14956934886225483517 295147905179352825856,
      mkRat (-9254196281068382357) 9223372036854775808,
      mkRat 4328638053000809035 576460752303423488, mkRat 5495933911566166689 144115188075855872,
      mkRat (-5425439838630744237) 9007199254740992, mkRat (-2478299116201413941) 562949953421312,
      mkRat 15786470181570729395 562949953421312],
      [mkRat 3568713882805305935 302231454903657293676544,
        mkRat (-387673305072703951901597231) 316912650057057350374175801344,
        mkRat 14956927747758950003 295147905179352825856,
        mkRat (-9254191864336548631) 9223372036854775808,
        mkRat 4328635987080343907 576460752303423488, mkRat 21983725154130925037 576460752303423488,
        mkRat (-21701748996967498569) 36028797018963968,
        mkRat (-619574483347132277) 140737488355328, mkRat 15786462647193537097 562949953421312])
    ] (3 / 32) (1114330178221 / 144115188075855872) (1037406803127235577 / 295147905179352825856)
      (518703374416477983 / 147573952589676412928) = true := by
  decide +kernel

/-- Coarse bounds `0.00702 ≤ flatZ ≤ 0.00704` and `|bumpQ| ≤ 0.0815` on `(0, 1)`. -/
theorem crude_bounds :
    (0.00702 : ℝ) ≤ flatZ ∧ flatZ ≤ 0.00704 ∧ ∀ y ∈ Ioo (0 : ℝ) 1, |bumpQ y| ≤ 0.0815 := by
  obtain ⟨hZlo, hZhi, _, _, _, hq⟩ := certOK_sound _ _ _ _ _ _ crude_bounds_aux
  push_cast at hZlo hZhi hq
  refine ⟨by norm_num at hZlo ⊢; linarith, by norm_num at hZhi ⊢; linarith, ?_⟩
  have key : ∀ y : ℝ, 0 < y → y ≤ 1 / 2 → |bumpQ y| ≤ 0.0815 := by
    intro y hy0 hyh
    by_cases hya : y ≤ 3 / 32
    · calc |bumpQ y| ≤ 720 * (3 / 32 : ℝ) ^ 4 / (1 - 3 / 32) ^ 2 := bumpQ_tail (3 / 32) y hy0
            hya (by norm_num)
        _ ≤ 0.0815 := by norm_num
    · have hqy := hq y ⟨by norm_num; linarith, hyh⟩
      have hnn : 0 ≤ bumpQ y := by
        unfold bumpQ bumpG
        exact mul_nonneg (Real.exp_pos _).le (div_nonneg (by linarith) (by positivity))
      rw [abs_of_nonneg hnn]
      norm_num at hqy ⊢
      linarith
  intro y hy
  rcases le_or_gt y (1 / 2) with h | h
  · exact key y hy.1 h
  · have h2 := key (1 - y) (by linarith [hy.2]) (by linarith)
    rw [(bumpG_symm y).2, abs_neg] at h2
    exact h2

end BoussinesqBlowup.Lit
