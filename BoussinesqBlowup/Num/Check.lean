/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Num.Expr
import BoussinesqBlowup.Num.Tube
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
# Piece certificates and the tube check

The Boolean checker of chapter 06 of the book and its soundness proof. A `PieceCert` is a tube over
one interval of slow time: for each unknown a lower and an upper wall, polynomials in local time
with integer coefficients on the scale `2^-60`, together with a list of cuts that splits the piece
into leaves. `FieldData` gives the right-hand side as formulas and the auxiliary quantities as
interval functions, and a `FieldSem` ties them to a real field.

The inflow condition on one leaf is proved by a centred form: the margin between a wall's slope and
the field is enclosed at the midpoint by `evalI` and its rate of change over the leaf by `evalD`.
The lemmas `leafOK_sound_aux_*` are the steps of its soundness, which the perturbed leaf check
`pLeafOK` of `BoussinesqBlowup.Num.CheckP` uses. `chainOK` lays pieces end to end, each starting
strictly inside where the last one ends, and `InTube` says that a path stays in the whole chain.
`pChainOK_sound` of `BoussinesqBlowup.Num.CheckP` proves it for the solutions that start in the
initial box.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.Num

/-- A polynomial in local time, as its list of integer coefficients on the scale `2^-60`, constant
term first. -/
abbrev IPoly := List ℤ

/-- The real value of a polynomial, `∑ c_j / 2^60 * t^j`, by Horner's rule. -/
def IPoly.evalR : IPoly → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => (c : ℝ) / 2 ^ 60 + t * IPoly.evalR cs t

/-- The derivative of a polynomial, as a polynomial with integer coefficients. -/
@[expose] def IPoly.deriv : IPoly → IPoly
  | [] => []
  | _ :: cs => go 1 cs
where
  /-- Multiplies the `j`-th coefficient by `k + j`. Applied with `k = 1` to the coefficients after
  the constant term, it gives the derivative of a polynomial. -/
  go : ℕ → IPoly → IPoly
    | _, [] => []
    | k, c :: cs => ((k : ℤ) * c) :: go (k + 1) cs

/-- Interval value of a polynomial at an interval of times, by Horner's rule in interval arithmetic.
-/
@[expose] def IPoly.evalI : IPoly → FixedInterval → FixedInterval
  | [], _ => ⟨0, 0⟩
  | c :: cs, T => FixedInterval.add ⟨c, c⟩ (FixedInterval.mul T (IPoly.evalI cs T))

/-- The enclosures of a wall polynomial on a leaf: its value `e0` and slope `e1` at the midpoint,
and its value `r0`, slope `r1` and second derivative `r2` over the whole leaf. -/
structure PEncl where
  /-- An enclosure of the value of the polynomial at the midpoint of the leaf. -/
  e0 : FixedInterval
  /-- An enclosure of the slope of the polynomial at the midpoint of the leaf. -/
  e1 : FixedInterval
  /-- An enclosure of the value of the polynomial over the whole leaf. -/
  r0 : FixedInterval
  /-- An enclosure of the slope of the polynomial over the whole leaf. -/
  r1 : FixedInterval
  /-- An enclosure of the second derivative of the polynomial over the whole leaf. -/
  r2 : FixedInterval

/-- Encloses a polynomial on the leaf `T` with midpoint `M` and half-width interval `R`: values of
the polynomial and its first three derivatives at `M`, the fourth derivative over `T`, then Taylor
forms around `M` for the value, slope and second derivative over `T`. -/
@[expose] def IPoly.encl (p : IPoly) (T M R : FixedInterval) : PEncl :=
  let p1 := p.deriv
  let p2 := p1.deriv
  let p3 := p2.deriv
  let p4 := p3.deriv
  let e0 := p.evalI M
  let e1 := p1.evalI M
  let e2 := p2.evalI M
  let e3 := p3.evalI M
  let e4 := p4.evalI T
  let r2 := FixedInterval.add e2 (FixedInterval.mul
    (FixedInterval.add e3 (FixedInterval.mul e4 R)) R)
  let r1 := FixedInterval.add e1 (FixedInterval.mul r2 R)
  let r0 := FixedInterval.add e0 (FixedInterval.mul r1 R)
  ⟨e0, e1, r0, r1, r2⟩

/-- `IPoly.evalI` is sound: for `t ∈ T` the value of the polynomial at `t` lies in `p.evalI T`. -/
theorem IPoly.evalI_sound (p : IPoly) {t : ℝ} {T : FixedInterval} (ht : FixedInterval.mem t T) :
    FixedInterval.mem (p.evalR t) (p.evalI T) := by
  induction p with
  | nil => simpa [IPoly.evalR, IPoly.evalI] using FixedInterval.mem_zero
  | cons c cs ih =>
    simp only [IPoly.evalR, IPoly.evalI]
    exact FixedInterval.mem_add (FixedInterval.mem_exact c) (FixedInterval.mem_mul ht ih)

/-- Derivative of `s^(k+1)` times a polynomial, the induction step of `IPoly.deriv_hasDerivAt`. -/
private theorem IPoly.deriv_hasDerivAt_aux (cs : IPoly) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ s ^ (k + 1) * IPoly.evalR cs s)
      (t ^ k * IPoly.evalR (IPoly.deriv.go (k + 1) cs) t) t := by
  induction cs generalizing k with
  | nil =>
    have h0 : (fun s : ℝ ↦ s ^ (k + 1) * IPoly.evalR [] s) = fun _ ↦ (0 : ℝ) := funext fun s ↦ by
      simp [IPoly.evalR]
    rw [h0]
    simpa [IPoly.deriv.go, IPoly.evalR] using hasDerivAt_const t (0 : ℝ)
  | cons c cs ih =>
    have hf : (fun s : ℝ ↦ s ^ (k + 1) * IPoly.evalR (c :: cs) s)
        = fun s ↦ ((c : ℝ) / 2 ^ 60) * s ^ (k + 1) + s ^ (k + 1 + 1) * IPoly.evalR cs s :=
          funext fun s ↦ by
      simp only [IPoly.evalR]
      ring
    rw [hf]
    have h := ((hasDerivAt_pow (k + 1) t).const_mul ((c : ℝ) / 2 ^ 60)).add (ih (k + 1))
    refine h.congr_deriv ?_
    simp only [IPoly.deriv.go, IPoly.evalR, Nat.add_sub_cancel]
    push_cast
    ring

/-- `IPoly.deriv` is the derivative: `p.evalR` has derivative `p.deriv.evalR t` at every `t`. -/
theorem IPoly.deriv_hasDerivAt (p : IPoly) (t : ℝ) : HasDerivAt p.evalR (p.deriv.evalR t) t := by
  cases p with
  | nil =>
    have h0 : IPoly.evalR [] = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp [IPoly.evalR]
    rw [h0]
    simpa [IPoly.deriv, IPoly.evalR] using hasDerivAt_const t (0 : ℝ)
  | cons c cs =>
    have hf : IPoly.evalR (c :: cs) = fun s ↦ (c : ℝ) / 2 ^ 60 + s ^ (0 + 1) * IPoly.evalR cs s :=
      funext fun s ↦ by simp [IPoly.evalR]
    rw [hf]
    have h := (IPoly.deriv_hasDerivAt_aux cs 0 t).const_add ((c : ℝ) / 2 ^ 60)
    simpa [IPoly.deriv] using h

/-- Mean value theorem for a polynomial between two points in either order. -/
private theorem IPoly.encl_sound_aux_mvt (q : IPoly) (a b : ℝ) :
    ∃ ξ, min a b ≤ ξ ∧ ξ ≤ max a b ∧ q.evalR b - q.evalR a = q.deriv.evalR ξ * (b - a) := by
  have hc : ∀ s, ContinuousOn q.evalR s := fun s ↦
    (continuous_iff_continuousAt.2 fun y ↦ (IPoly.deriv_hasDerivAt q y).continuousAt).continuousOn
  rcases lt_trichotomy a b with hab | hab | hab
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope q.evalR q.deriv.evalR hab (hc _)
      (fun y _ ↦ IPoly.deriv_hasDerivAt q y)
    refine ⟨ξ, ?_, ?_, ?_⟩
    · rw [min_eq_left hab.le]; exact hξ.1.le
    · rw [max_eq_right hab.le]; exact hξ.2.le
    · have hne : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
      rw [eq_div_iff hne] at e
      linear_combination -e
  · subst hab
    exact ⟨a, by simp, by simp, by ring⟩
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope q.evalR q.deriv.evalR hab (hc _)
      (fun y _ ↦ IPoly.deriv_hasDerivAt q y)
    refine ⟨ξ, ?_, ?_, ?_⟩
    · rw [min_eq_right hab.le]; exact hξ.1.le
    · rw [max_eq_left hab.le]; exact hξ.2.le
    · have hne : a - b ≠ 0 := sub_ne_zero.2 hab.ne'
      rw [eq_div_iff hne] at e
      linear_combination e

/-- A number between two points of an interval lies in the interval. -/
theorem IPoly.encl_sound_aux_betw {a b ξ : ℝ} {I : FixedInterval} (ha : FixedInterval.mem a I)
    (hb : FixedInterval.mem b I)
    (h1 : min a b ≤ ξ) (h2 : ξ ≤ max a b) : FixedInterval.mem ξ I := by
  have h20 : (0 : ℝ) < 2 ^ 60 := by positivity
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab] at h1
    rw [max_eq_right hab] at h2
    exact ⟨le_trans ha.1 (by nlinarith), le_trans (by nlinarith) hb.2⟩
  · rw [min_eq_right hab] at h1
    rw [max_eq_left hab] at h2
    exact ⟨le_trans hb.1 (by nlinarith), le_trans (by nlinarith) ha.2⟩

/-- For a symmetric interval `R` containing `s - m`, every `ξ - m` with `ξ` between `m` and `s` lies
in `R` as well. -/
private theorem IPoly.encl_sound_aux_symm {m s ξ : ℝ} {R : FixedInterval} (hR : R.lo = -R.hi)
    (hsm : FixedInterval.mem (s - m) R)
    (h1 : min m s ≤ ξ) (h2 : ξ ≤ max m s) : FixedInterval.mem (ξ - m) R := by
  have h0R : FixedInterval.mem 0 R := by
    have h1 := hsm.1
    have h2 := hsm.2
    rw [hR] at h1
    push_cast at h1
    refine ⟨?_, ?_⟩
    · rw [hR]; push_cast; linarith
    · linarith
  rcases le_total m s with hms | hms
  · rw [min_eq_left hms] at h1
    rw [max_eq_right hms] at h2
    exact IPoly.encl_sound_aux_betw h0R hsm
        (by rw [min_eq_left (by linarith : (0 : ℝ) ≤ s - m)]; linarith)
      (by rw [max_eq_right (by linarith : (0 : ℝ) ≤ s - m)]; linarith)
  · rw [min_eq_right hms] at h1
    rw [max_eq_left hms] at h2
    exact IPoly.encl_sound_aux_betw h0R hsm
        (by rw [min_eq_right (by linarith : s - m ≤ 0)]; linarith)
      (by rw [max_eq_left (by linarith : s - m ≤ 0)]; linarith)

/-- Soundness of `IPoly.encl`. For a time `t` in the leaf `T`, a midpoint `m` in `T` and in `M`, and
`t - m` in the symmetric interval `R`, the five intervals contain the value and slope at `m` and the
value, slope and second derivative at `t`. -/
theorem IPoly.encl_sound (p : IPoly) {t m : ℝ} {T M R : FixedInterval} (ht : FixedInterval.mem t T)
    (hmT : FixedInterval.mem m T)
    (hmM : FixedInterval.mem m M)
    (hR : R.lo = -R.hi) (htm : FixedInterval.mem (t - m) R) :
    FixedInterval.mem (p.evalR m) (p.encl T M R).e0 ∧
    FixedInterval.mem (p.deriv.evalR m) (p.encl T M R).e1 ∧
    FixedInterval.mem (p.evalR t) (p.encl T M R).r0 ∧
    FixedInterval.mem (p.deriv.evalR t) (p.encl T M R).r1 ∧
    FixedInterval.mem (p.deriv.deriv.evalR t) (p.encl T M R).r2 := by
  dsimp only [IPoly.encl]
  have he0 := IPoly.evalI_sound p hmM
  have he1 := IPoly.evalI_sound p.deriv hmM
  have he2 := IPoly.evalI_sound p.deriv.deriv hmM
  have he3 := IPoly.evalI_sound p.deriv.deriv.deriv hmM
  have hr2 : ∀ s, FixedInterval.mem s T → FixedInterval.mem (s - m) R →
      FixedInterval.mem (p.deriv.deriv.evalR s)
      (FixedInterval.add (p.deriv.deriv.evalI M)
        (FixedInterval.mul (FixedInterval.add (p.deriv.deriv.deriv.evalI M)
        (FixedInterval.mul (p.deriv.deriv.deriv.deriv.evalI T) R)) R)) := by
    intro s hs hsm
    obtain ⟨ξ, hξ1, hξ2, e1⟩ := IPoly.encl_sound_aux_mvt p.deriv.deriv m s
    obtain ⟨η, hη1, hη2, e2⟩ := IPoly.encl_sound_aux_mvt p.deriv.deriv.deriv m ξ
    have hξT : FixedInterval.mem ξ T := IPoly.encl_sound_aux_betw hmT hs hξ1 hξ2
    have hηT : FixedInterval.mem η T := IPoly.encl_sound_aux_betw hmT hξT hη1 hη2
    have hξR : FixedInterval.mem (ξ - m) R := IPoly.encl_sound_aux_symm hR hsm hξ1 hξ2
    have key : p.deriv.deriv.evalR s = p.deriv.deriv.evalR m +
        (p.deriv.deriv.deriv.evalR m + p.deriv.deriv.deriv.deriv.evalR η * (ξ - m)) * (s - m) := by
      linear_combination e1 + (s - m) * e2
    rw [key]
    exact FixedInterval.mem_add he2 (FixedInterval.mem_mul (FixedInterval.mem_add he3
      (FixedInterval.mem_mul (IPoly.evalI_sound p.deriv.deriv.deriv.deriv hηT) hξR)) hsm)
  have hr1 : ∀ s, FixedInterval.mem s T → FixedInterval.mem (s - m) R →
      FixedInterval.mem (p.deriv.evalR s)
      (FixedInterval.add (p.deriv.evalI M)
        (FixedInterval.mul (FixedInterval.add (p.deriv.deriv.evalI M)
          (FixedInterval.mul (FixedInterval.add (p.deriv.deriv.deriv.evalI M)
        (FixedInterval.mul (p.deriv.deriv.deriv.deriv.evalI T) R)) R)) R)) := by
    intro s hs hsm
    obtain ⟨ξ, hξ1, hξ2, e1⟩ := IPoly.encl_sound_aux_mvt p.deriv m s
    have hξT : FixedInterval.mem ξ T := IPoly.encl_sound_aux_betw hmT hs hξ1 hξ2
    have hξR : FixedInterval.mem (ξ - m) R := IPoly.encl_sound_aux_symm hR hsm hξ1 hξ2
    have key : p.deriv.evalR s = p.deriv.evalR m + p.deriv.deriv.evalR ξ * (s - m) := by
      linear_combination e1
    rw [key]
    exact FixedInterval.mem_add he1 (FixedInterval.mem_mul (hr2 ξ hξT hξR) hsm)
  have hr0 : FixedInterval.mem (p.evalR t)
      (FixedInterval.add (p.evalI M) (FixedInterval.mul
        (FixedInterval.add (p.deriv.evalI M)
          (FixedInterval.mul (FixedInterval.add (p.deriv.deriv.evalI M)
            (FixedInterval.mul (FixedInterval.add (p.deriv.deriv.deriv.evalI M)
        (FixedInterval.mul (p.deriv.deriv.deriv.deriv.evalI T) R)) R)) R)) R)) := by
    obtain ⟨ξ, hξ1, hξ2, e1⟩ := IPoly.encl_sound_aux_mvt p m t
    have hξT : FixedInterval.mem ξ T := IPoly.encl_sound_aux_betw hmT ht hξ1 hξ2
    have hξR : FixedInterval.mem (ξ - m) R := IPoly.encl_sound_aux_symm hR htm hξ1 hξ2
    have key : p.evalR t = p.evalR m + p.deriv.evalR ξ * (t - m) := by
      linear_combination e1
    rw [key]
    exact FixedInterval.mem_add he0 (FixedInterval.mem_mul (hr1 ξ hξT hξR) htm)
  exact ⟨he0, he1, hr0, hr1 t ht htm, hr2 t ht htm⟩

/-- A field in the form the checker reads: the number of unknowns, parameters and auxiliary
quantities, the right-hand side of each unknown as an `Expr`, and an interval function that encloses
the auxiliaries and their time derivatives over an interval of time for a box of parameters. In the
formulas, variables `0 .. nState - 1` are the unknowns, the next `nParam` the parameters and the
next `nAux` the auxiliaries. -/
structure FieldData where
  /-- The number of unknowns. -/
  nState : ℕ
  /-- The number of parameters. -/
  nParam : ℕ
  /-- The number of auxiliary quantities. -/
  nAux : ℕ
  /-- The right-hand side of each unknown, as a formula. -/
  rhs : Fin nState → Expr
  /-- Interval enclosures of the auxiliaries and their time derivatives over a time interval, for a
  box of parameters, or `none` when the box is not accepted. -/
  aux : FixedInterval → Array FixedInterval → Option (Array (FixedInterval × FixedInterval))

/-- The real meaning of a `FieldData`: a side condition `pOK` on the parameters, the real
auxiliaries and their time derivatives, and the proof that the interval function `aux` encloses
both. -/
structure FieldSem (F : FieldData) where
  /-- The side condition on real parameter vectors under which the field is meant. -/
  pOK : (Fin F.nParam → ℝ) → Prop
  /-- The real auxiliary quantities as functions of time and parameters. -/
  auxR : ℝ → (Fin F.nParam → ℝ) → Fin F.nAux → ℝ
  /-- The time derivatives of the auxiliaries. -/
  auxR' : ℝ → (Fin F.nParam → ℝ) → Fin F.nAux → ℝ
  /-- `auxR'` is the derivative of `auxR` in time, for admissible parameters. -/
  aux_hasDeriv : ∀ p, pOK p → ∀ k u, HasDerivAt (fun u ↦ auxR u p k) (auxR' u p k) u
  /-- Whenever `aux` returns enclosures for a time interval and a parameter box, they contain the
  real auxiliaries and their derivatives at every time and admissible parameter in the box. -/
  aux_sound : ∀ p (P : Array FixedInterval), pOK p →
    (∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0, 0⟩)) →
    ∀ (U : FixedInterval) (arr : Array (FixedInterval × FixedInterval)), F.aux U P = some arr →
      ∀ u, FixedInterval.mem u U → ∀ k : Fin F.nAux,
        FixedInterval.mem (auxR u p k) (arr.getD k (⟨0, 0⟩, ⟨0, 0⟩)).1 ∧
        FixedInterval.mem (auxR' u p k) (arr.getD k (⟨0, 0⟩, ⟨0, 0⟩)).2

/-- The real environment of the formulas at time `u`: unknowns first, then parameters, then the
auxiliaries at `u`, and `0` beyond. -/
@[expose] def FieldSem.env {F : FieldData} (S : FieldSem F) (u : ℝ) (x : Fin F.nState → ℝ)
    (p : Fin F.nParam → ℝ) : ℕ → ℝ :=
  fun i ↦ if h : i < F.nState then x ⟨i, h⟩
    else if h' : i - F.nState < F.nParam then p ⟨i - F.nState, h'⟩
    else if h'' : i - F.nState - F.nParam < F.nAux then S.auxR u p ⟨_, h''⟩ else 0

/-- The real right-hand side of unknown `i` at time `u`, state `x` and parameters `p`. -/
@[expose]
def FieldSem.rhsR {F : FieldData} (S : FieldSem F) (i : Fin F.nState) (u : ℝ) (x : Fin F.nState → ℝ)
    (p : Fin F.nParam → ℝ) : ℝ :=
  evalR (F.rhs i) (S.env u x p)

/-- A piece certificate: a tube over the slow-time interval `[u0, u0 + len]` (scale `2^-60`). For
each unknown it gives a lower and an upper wall, polynomials in `t = u - u0`, and `cuts` is the
increasing list of leaf boundaries in local time, from `0` to `len`. -/
structure PieceCert where
  /-- The start time of the piece, in units of `2^-60`. -/
  u0 : ℤ
  /-- The length of the piece, in units of `2^-60`. -/
  len : ℤ
  /-- The lower wall of each unknown, as a polynomial in local time. -/
  lo : Array IPoly
  /-- The upper wall of each unknown, as a polynomial in local time. -/
  hi : Array IPoly
  /-- The leaf boundaries in local time, starting at `0` and ending at `len`. -/
  cuts : List ℤ

/-- The lower wall of unknown `i` at absolute time `u`. -/
@[expose] def PieceCert.loR (pc : PieceCert) (i : ℕ) (u : ℝ) : ℝ :=
  (pc.lo.getD i []).evalR (u - (pc.u0 : ℝ) / 2 ^ 60)
/-- The upper wall of unknown `i` at absolute time `u`. -/
@[expose] def PieceCert.hiR (pc : PieceCert) (i : ℕ) (u : ℝ) : ℝ :=
  (pc.hi.getD i []).evalR (u - (pc.u0 : ℝ) / 2 ^ 60)
/-- The slope of the lower wall of unknown `i` at absolute time `u`. -/
def PieceCert.loR' (pc : PieceCert) (i : ℕ) (u : ℝ) : ℝ :=
  (pc.lo.getD i []).deriv.evalR (u - (pc.u0 : ℝ) / 2 ^ 60)
/-- The slope of the upper wall of unknown `i` at absolute time `u`. -/
def PieceCert.hiR' (pc : PieceCert) (i : ℕ) (u : ℝ) : ℝ :=
  (pc.hi.getD i []).deriv.evalR (u - (pc.u0 : ℝ) / 2 ^ 60)

/-- The walls of a piece are differentiable, with derivatives `loR'` and `hiR'`. -/
theorem PieceCert.hasDerivAt_bounds (pc : PieceCert) (i : ℕ) (u : ℝ) :
    HasDerivAt (pc.loR i) (pc.loR' i u) u ∧ HasDerivAt (pc.hiR i) (pc.hiR' i u) u := by
  constructor
  · have h := HasDerivAt.comp_sub_const u ((pc.u0 : ℝ) / 2 ^ 60)
      (IPoly.deriv_hasDerivAt (pc.lo.getD i []) (u - (pc.u0 : ℝ) / 2 ^ 60))
    exact h
  · have h := HasDerivAt.comp_sub_const u ((pc.u0 : ℝ) / 2 ^ 60)
      (IPoly.deriv_hasDerivAt (pc.hi.getD i []) (u - (pc.u0 : ℝ) / 2 ^ 60))
    exact h

/-- A number between `lo` and `hi` is `lo + θ (hi - lo)` for some `θ ∈ [0, 1]`. -/
private theorem leafOK_sound_aux_theta {lo hi x : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = lo + θ * (hi - lo) := by
  by_cases heq : lo = hi
  · exact ⟨0, le_rfl, zero_le_one, by subst heq; linarith⟩
  · have hlt : lo < hi := lt_of_le_of_ne (h1.trans h2) heq
    have hpos : 0 < hi - lo := sub_pos.2 hlt
    refine ⟨(x - lo) / (hi - lo), div_nonneg (by linarith) hpos.le, ?_, ?_⟩
    · rw [div_le_one hpos]; linarith
    · field_simp
      ring

/-- For `θ ∈ [0, 1]`, the point `a + θ (b - a)` lies between `a` and `b`. -/
theorem leafOK_sound_aux_between {a b θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min a b ≤ a + θ * (b - a) ∧ a + θ * (b - a) ≤ max a b := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    constructor <;> nlinarith
  · rw [min_eq_right hab, max_eq_left hab]
    constructor <;> nlinarith

/-- Reading entry `k < n` of `(Array.range n).map g` gives `g k`. -/
theorem leafOK_sound_aux_getD {α : Type} (g : ℕ → α) (n k : ℕ) (hk : k < n) (z : α) :
    ((Array.range n).map g).getD k z = g k := by
  simp [hk]

/-- For a time `τ` in the leaf `[t1, t2]`, the midpoint lies in the midpoint interval `M` and in the
leaf, and `τ` minus the midpoint lies in the half-width interval `R` that the leaf check builds. -/
theorem leafOK_sound_aux_mid (t1 t2 : ℤ) {τ : ℝ} (hτ : FixedInterval.mem τ ⟨t1, t2⟩) :
    FixedInterval.mem (((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60) ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩ ∧
    FixedInterval.mem (((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60) ⟨t1, t2⟩ ∧
    FixedInterval.mem (τ - ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60)
      ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ := by
  obtain ⟨hτ1, hτ2⟩ := hτ
  dsimp only at hτ1 hτ2
  have e1 : ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 * 2 ^ 60 = ((t1 : ℝ) + (t2 : ℝ)) / 2 := by
    field_simp
  have e2 : (τ - ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60) * 2 ^ 60 =
      τ * 2 ^ 60 - ((t1 : ℝ) + (t2 : ℝ)) / 2 := by
    field_simp
  have hfl : ((t1 + t2) / 2) * 2 ≤ t1 + t2 := fl_mul_le (t1 + t2) (by norm_num)
  have hcl : t1 + t2 ≤ (-((-(t1 + t2)) / 2)) * 2 := by omega
  have hr : t2 - t1 ≤ (-((-(t2 - t1)) / 2)) * 2 := by omega
  have hfl' : (((t1 + t2) / 2 : ℤ) : ℝ) * 2 ≤ (t1 : ℝ) + (t2 : ℝ) := by exact_mod_cast hfl
  have hcl' : (t1 : ℝ) + (t2 : ℝ) ≤ ((-((-(t1 + t2)) / 2) : ℤ) : ℝ) * 2 := by exact_mod_cast hcl
  have hr' : (t2 : ℝ) - (t1 : ℝ) ≤ ((-((-(t2 - t1)) / 2) : ℤ) : ℝ) * 2 := by exact_mod_cast hr
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only; rw [e1]; linarith
  · dsimp only; rw [e1]; linarith
  · dsimp only; rw [e1]; linarith
  · dsimp only; rw [e1]; linarith
  · dsimp only; rw [e2, Int.cast_neg]; linarith
  · dsimp only; rw [e2]; linarith

/-- Membership of `ζ - c` in the leaf interval `[t1, t2]` is membership of `ζ` in the shifted closed
interval `[c + t1 / 2^60, c + t2 / 2^60]`. -/
theorem leafOK_sound_aux_icc (c : ℝ) (t1 t2 : ℤ) (ζ : ℝ) :
    FixedInterval.mem (ζ - c) ⟨t1, t2⟩ ↔
    ζ ∈ Set.Icc (c + (t1 : ℝ) / 2 ^ 60) (c + (t2 : ℝ) / 2 ^ 60) := by
  have h20 : (0 : ℝ) < 2 ^ 60 := by positivity
  rw [Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    dsimp only at h1 h2
    constructor
    · have : (t1 : ℝ) / 2 ^ 60 ≤ ζ - c := by rw [div_le_iff₀ h20]; exact h1
      linarith
    · have : ζ - c ≤ (t2 : ℝ) / 2 ^ 60 := by rw [le_div_iff₀ h20]; exact h2
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · dsimp only
      have : (t1 : ℝ) / 2 ^ 60 ≤ ζ - c := by linarith
      rwa [div_le_iff₀ h20] at this
    · dsimp only
      have : ζ - c ≤ (t2 : ℝ) / 2 ^ 60 := by linarith
      rwa [le_div_iff₀ h20] at this

/-- A polynomial in `s - c` has derivative `q.deriv.evalR (t - c)` at `t`. -/
theorem leafOK_sound_aux_shift (q : IPoly) (c t : ℝ) :
    HasDerivAt (fun s ↦ q.evalR (s - c)) (q.deriv.evalR (t - c)) t :=
  HasDerivAt.comp_sub_const t c (IPoly.deriv_hasDerivAt q (t - c))

/-- The facts about the midpoint `m = c + (t1 + t2) / 2 / 2^60` of a leaf that the mean value steps
of `leafOK_sound_aux_face` use. -/
private theorem leafOK_sound_aux_face_mid (c : ℝ) (t1 t2 : ℤ) (u : ℝ)
    (hu : FixedInterval.mem (u - c) ⟨t1, t2⟩) :
    (⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ : FixedInterval).lo =
      -(⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ : FixedInterval).hi ∧
    c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 ∈
      Set.Icc (c + (t1 : ℝ) / 2 ^ 60) (c + (t2 : ℝ) / 2 ^ 60) ∧
    u ∈ Set.Icc (c + (t1 : ℝ) / 2 ^ 60) (c + (t2 : ℝ) / 2 ^ 60) ∧
    FixedInterval.mem (u - (c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60))
      ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ ∧
    FixedInterval.mem (c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 - c) ⟨t1, t2⟩ ∧
    FixedInterval.mem (c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 - c)
      ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩ ∧
    FixedInterval.mem (c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 - c -
      (c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 - c))
      ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ := by
  obtain ⟨hτmM, hτmT, huR⟩ := leafOK_sound_aux_mid t1 t2 hu
  have h0R := (leafOK_sound_aux_mid t1 t2 hτmT).2.2
  have hmC : c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 - c = ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 := by
    ring
  have hmT : FixedInterval.mem (c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 - c) ⟨t1, t2⟩ := by
    rw [hmC]; exact hτmT
  refine ⟨rfl, (leafOK_sound_aux_icc c t1 t2 _).1 hmT, (leafOK_sound_aux_icc c t1 t2 u).1 hu,
    ?_, hmT, ?_, ?_⟩
  · have e : u - (c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60)
        = u - c - ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 := by ring
    rw [e]; exact huR
  · rw [hmC]; exact hτmM
  · rw [sub_self] at h0R ⊢
    exact h0R

/-- The mean value step of `leafOK_sound_aux_face` on an upper wall `q`: the margin between the
wall slope and a field `Φ` with derivative `w` in `Fd` on the leaf and value in `Fv` at the
midpoint lies in the interval `A + B * R` of the leaf check. -/
private theorem leafOK_sound_aux_face_hi (q : IPoly) (c : ℝ) (t1 t2 : ℤ) (u : ℝ)
    (Φ w : ℝ → ℝ) (Fd Fv : FixedInterval) (hu : FixedInterval.mem (u - c) ⟨t1, t2⟩)
    (hw : ∀ ζ, FixedInterval.mem (ζ - c) ⟨t1, t2⟩ →
      HasDerivAt Φ (w ζ) ζ ∧ FixedInterval.mem (w ζ) Fd)
    (hΦm : FixedInterval.mem (Φ (c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60)) Fv) :
    FixedInterval.mem (q.deriv.evalR (u - c) - Φ u)
      (FixedInterval.add (FixedInterval.sub (q.encl ⟨t1, t2⟩ ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩
          ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩).e1 Fv)
        (FixedInterval.mul (FixedInterval.sub (q.encl ⟨t1, t2⟩
          ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩ ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩).r2 Fd)
          ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩)) := by
  obtain ⟨hR, hm_icc, hu_icc, huR', hmT, hmM, hmR⟩ := leafOK_sound_aux_face_mid c t1 t2 u hu
  obtain ⟨g, hgd⟩ : ∃ g : ℝ → ℝ, g = fun t ↦ q.deriv.evalR (t - c) - Φ t := ⟨_, rfl⟩
  obtain ⟨g', hg'd⟩ : ∃ g' : ℝ → ℝ, g' = fun t ↦ q.deriv.deriv.evalR (t - c) - w t := ⟨_, rfl⟩
  have hg : ∀ ζ ∈ Set.Icc (c + (t1 : ℝ) / 2 ^ 60) (c + (t2 : ℝ) / 2 ^ 60),
      HasDerivAt g (g' ζ) ζ := by
    intro ζ hζ'
    have hζ := (leafOK_sound_aux_icc c t1 t2 ζ).2 hζ'
    rw [hgd, hg'd]
    exact (leafOK_sound_aux_shift q.deriv c ζ).fun_sub (hw ζ hζ).1
  have hA : FixedInterval.mem (g (c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60))
      (FixedInterval.sub (q.encl ⟨t1, t2⟩ ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩
        ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩).e1 Fv) := by
    rw [hgd]
    exact FixedInterval.mem_sub (IPoly.encl_sound q hmT hmT hmM hR hmR).2.1 hΦm
  have hB : ∀ ζ ∈ Set.Icc (c + (t1 : ℝ) / 2 ^ 60) (c + (t2 : ℝ) / 2 ^ 60),
      FixedInterval.mem (g' ζ) (FixedInterval.sub
        (q.encl ⟨t1, t2⟩ ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩
          ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩).r2 Fd) := by
    intro ζ hζ'
    have hζ := (leafOK_sound_aux_icc c t1 t2 ζ).2 hζ'
    obtain ⟨hτmM, hτmT, hζR⟩ := leafOK_sound_aux_mid t1 t2 hζ
    rw [hg'd]
    exact FixedInterval.mem_sub (IPoly.encl_sound q hζ hτmT hτmM hR hζR).2.2.2.2 (hw ζ hζ).2
  obtain ⟨cc, hcc, ecc⟩ := mv_enclosure_slope_aux hg hm_icc hu_icc
  have hmem := FixedInterval.mem_add hA (FixedInterval.mem_mul (hB cc hcc) huR')
  rw [← ecc, hgd] at hmem
  exact hmem

/-- The mean value step of `leafOK_sound_aux_face` on a lower wall `q`, as
`leafOK_sound_aux_face_hi`. -/
private theorem leafOK_sound_aux_face_lo (q : IPoly) (c : ℝ) (t1 t2 : ℤ) (u : ℝ)
    (Φ w : ℝ → ℝ) (Fd Fv : FixedInterval) (hu : FixedInterval.mem (u - c) ⟨t1, t2⟩)
    (hw : ∀ ζ, FixedInterval.mem (ζ - c) ⟨t1, t2⟩ →
      HasDerivAt Φ (w ζ) ζ ∧ FixedInterval.mem (w ζ) Fd)
    (hΦm : FixedInterval.mem (Φ (c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60)) Fv) :
    FixedInterval.mem (Φ u - q.deriv.evalR (u - c))
      (FixedInterval.add (FixedInterval.sub Fv (q.encl ⟨t1, t2⟩
          ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩ ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩).e1)
        (FixedInterval.mul (FixedInterval.sub Fd (q.encl ⟨t1, t2⟩
          ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩ ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩).r2)
          ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩)) := by
  obtain ⟨hR, hm_icc, hu_icc, huR', hmT, hmM, hmR⟩ := leafOK_sound_aux_face_mid c t1 t2 u hu
  obtain ⟨g, hgd⟩ : ∃ g : ℝ → ℝ, g = fun t ↦ Φ t - q.deriv.evalR (t - c) := ⟨_, rfl⟩
  obtain ⟨g', hg'd⟩ : ∃ g' : ℝ → ℝ, g' = fun t ↦ w t - q.deriv.deriv.evalR (t - c) := ⟨_, rfl⟩
  have hg : ∀ ζ ∈ Set.Icc (c + (t1 : ℝ) / 2 ^ 60) (c + (t2 : ℝ) / 2 ^ 60),
      HasDerivAt g (g' ζ) ζ := by
    intro ζ hζ'
    have hζ := (leafOK_sound_aux_icc c t1 t2 ζ).2 hζ'
    rw [hgd, hg'd]
    exact (hw ζ hζ).1.fun_sub (leafOK_sound_aux_shift q.deriv c ζ)
  have hA : FixedInterval.mem (g (c + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60))
      (FixedInterval.sub Fv (q.encl ⟨t1, t2⟩ ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩
        ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩).e1) := by
    rw [hgd]
    exact FixedInterval.mem_sub hΦm (IPoly.encl_sound q hmT hmT hmM hR hmR).2.1
  have hB : ∀ ζ ∈ Set.Icc (c + (t1 : ℝ) / 2 ^ 60) (c + (t2 : ℝ) / 2 ^ 60),
      FixedInterval.mem (g' ζ) (FixedInterval.sub Fd
        (q.encl ⟨t1, t2⟩ ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩
          ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩).r2) := by
    intro ζ hζ'
    have hζ := (leafOK_sound_aux_icc c t1 t2 ζ).2 hζ'
    obtain ⟨hτmM, hτmT, hζR⟩ := leafOK_sound_aux_mid t1 t2 hζ
    rw [hg'd]
    exact FixedInterval.mem_sub (hw ζ hζ).2 (IPoly.encl_sound q hζ hτmT hτmM hR hζR).2.2.2.2
  obtain ⟨cc, hcc, ecc⟩ := mv_enclosure_slope_aux hg hm_icc hu_icc
  have hmem := FixedInterval.mem_add hA (FixedInterval.mem_mul (hB cc hcc) huR')
  rw [← ecc, hgd] at hmem
  exact hmem

/-- The step of `leafOK_sound_aux_face` that encloses the path along the face: on the leaf, every
coordinate `f k` of the state, parameters and auxiliary functions lies in `(σD k).1`, and its
derivative `d k` lies in `(σD k).2`. -/
private theorem leafOK_sound_aux_face_path (F : FieldData) (S : FieldSem F)
    (P : Array FixedInterval) (pc : PieceCert) (t1 t2 : ℤ)
    (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0,0⟩))
    (i : Fin F.nState) (onHi : Bool) (auxU : Array (FixedInterval × FixedInterval))
    (hU : F.aux (FixedInterval.add ⟨pc.u0, pc.u0⟩ ⟨t1, t2⟩) P = some auxU)
    (loE hiE : Array PEncl) (zenc : PEncl)
    (hHI : ∀ k, k < F.nState → hiE.getD k zenc = (pc.hi.getD k []).encl ⟨t1, t2⟩
      ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩ ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩)
    (hLO : ∀ k, k < F.nState → loE.getD k zenc = (pc.lo.getD k []).encl ⟨t1, t2⟩
      ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩ ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩)
    (σD : ℕ → FixedInterval × FixedInterval)
    (hσD : σD = fun k ↦
      if k < F.nState then
        (if k = (i : ℕ) then
          (if onHi then
              ((hiE.getD k zenc).r0, (hiE.getD k zenc).r1) else
               ((loE.getD k zenc).r0, (loE.getD k zenc).r1))
         else (FixedInterval.hull (loE.getD k zenc).r0 (hiE.getD k zenc).r0,
               FixedInterval.hull (loE.getD k zenc).r1 (hiE.getD k zenc).r1))
      else if k - F.nState < F.nParam then (P.getD (k - F.nState) ⟨0, 0⟩, ⟨0, 0⟩)
      else if k - F.nState - F.nParam <
              F.nAux then auxU.getD (k - F.nState - F.nParam) (⟨0, 0⟩, ⟨0, 0⟩)
      else (⟨0, 0⟩, ⟨0, 0⟩))
    (θ : Fin F.nState → ℝ) (hθ0 : ∀ k, 0 ≤ θ k) (hθ1 : ∀ k, θ k ≤ 1)
    (ξ ξ' : Fin F.nState → ℝ → ℝ)
    (hξ : ξ = fun (k : Fin F.nState) t ↦ pc.loR k t + θ k * (pc.hiR k t - pc.loR k t))
    (hξ' : ξ' = fun (k : Fin F.nState) t ↦ pc.loR' k t + θ k * (pc.hiR' k t - pc.loR' k t))
    (hξd : ∀ k t, HasDerivAt (ξ k) (ξ' k t) t)
    (hξi : ∀ t, ξ i t = if onHi then pc.hiR i t else pc.loR i t)
    (hξ'i : ∀ t, ξ' i t = if onHi then pc.hiR' i t else pc.loR' i t)
    (f d : ℕ → ℝ → ℝ) (hf : f = fun k t ↦ S.env t (fun j ↦ ξ j t) p k)
    (hd : d = fun k t ↦
      if hk : k < F.nState then ξ' ⟨k, hk⟩ t
      else if k - F.nState < F.nParam then 0
      else if hk'' : k - F.nState - F.nParam < F.nAux then S.auxR' t p ⟨k -
        F.nState - F.nParam, hk''⟩
      else 0) :
    ∀ ζ, FixedInterval.mem (ζ - (pc.u0 : ℝ) / 2 ^ 60) ⟨t1, t2⟩ →
      ∀ k, FixedInterval.mem (f k ζ) (σD k).1 ∧ HasDerivAt (f k) (d k ζ) ζ ∧
      FixedInterval.mem (d k ζ) (σD k).2 := by
  have hR : (⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ : FixedInterval).lo
      = -(⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ : FixedInterval).hi := rfl
  intro ζ hζ k
  obtain ⟨hτmM, hτmT, hζR⟩ := leafOK_sound_aux_mid t1 t2 hζ
  rw [hσD]; dsimp only
  by_cases hk : k < F.nState
  · simp only [ite_eq_left hk]
    have hfk : f k = ξ ⟨k, hk⟩ := by
      funext t; rw [hf]; simp [FieldSem.env, hk]
    have hdk : d k ζ = ξ' ⟨k, hk⟩ ζ := by rw [hd]; simp [hk]
    rw [hfk, hdk, hHI k hk, hLO k hk]
    obtain ⟨-, -, hlo0, hlo1, -⟩ := IPoly.encl_sound (pc.lo.getD k []) hζ hτmT hτmM hR hζR
    obtain ⟨-, -, hhi0, hhi1, -⟩ := IPoly.encl_sound (pc.hi.getD k []) hζ hτmT hτmM hR hζR
    by_cases hki : k = (i : ℕ)
    · simp only [ite_eq_left hki]
      subst hki
      have hkI : (⟨(i : ℕ), hk⟩ : Fin F.nState) = i := Fin.ext rfl
      rw [hkI]
      refine ⟨?_, hξd i ζ, ?_⟩
      · rw [hξi]; cases onHi
        · simp only [Bool.false_eq_true, ite_false]; exact hlo0
        · simp only [ite_true]; exact hhi0
      · rw [hξ'i]; cases onHi
        · simp only [Bool.false_eq_true, ite_false]; exact hlo1
        · simp only [ite_true]; exact hhi1
    · simp only [ite_eq_right hki]
      refine ⟨?_, hξd ⟨k, hk⟩ ζ, ?_⟩
      · rw [hξ]; dsimp only
        obtain ⟨b1, b2⟩ := leafOK_sound_aux_between (a := pc.loR k ζ)
            (b := pc.hiR k ζ) (hθ0 ⟨k, hk⟩) (hθ1 ⟨k, hk⟩)
        exact FixedInterval.mem_hull_of_between hlo0 hhi0 b1 b2
      · rw [hξ']; dsimp only
        obtain ⟨b1, b2⟩ := leafOK_sound_aux_between (a := pc.loR' k ζ)
            (b := pc.hiR' k ζ) (hθ0 ⟨k, hk⟩) (hθ1 ⟨k, hk⟩)
        exact FixedInterval.mem_hull_of_between hlo1 hhi1 b1 b2
  · simp only [ite_eq_right hk]
    by_cases hk' : k - F.nState < F.nParam
    · simp only [ite_eq_left hk']
      have hfk : f k = fun _ ↦ p ⟨k - F.nState, hk'⟩ := by
        funext t; rw [hf]; simp [FieldSem.env, hk, hk']
      have hdk : d k ζ = 0 := by rw [hd]; simp [hk, hk']
      rw [hfk, hdk]
      exact ⟨hP ⟨k - F.nState, hk'⟩, hasDerivAt_const ζ _, FixedInterval.mem_zero⟩
    · simp only [ite_eq_right hk']
      by_cases hk'' : k - F.nState - F.nParam < F.nAux
      · simp only [ite_eq_left hk'']
        have hfk : f k = fun t ↦ S.auxR t p ⟨k - F.nState - F.nParam, hk''⟩ := by
          funext t; rw [hf]; simp [FieldSem.env, hk, hk', hk'']
        have hdk : d k ζ = S.auxR' ζ p ⟨k - F.nState - F.nParam, hk''⟩ := by
          rw [hd]; simp [hk, hk', hk'']
        rw [hfk, hdk]
        have hζU : FixedInterval.mem ζ (FixedInterval.add ⟨pc.u0, pc.u0⟩ ⟨t1, t2⟩) := by
          have h := FixedInterval.mem_add (FixedInterval.mem_exact pc.u0) hζ
          simpa using h
        have ha := S.aux_sound p P hp hP _ auxU hU ζ hζU ⟨k - F.nState - F.nParam, hk''⟩
        exact ⟨ha.1, S.aux_hasDeriv p hp _ ζ, ha.2⟩
      · simp only [ite_eq_right hk'']
        have hfk : f k = fun _ ↦ 0 := by
          funext t; rw [hf]; simp [FieldSem.env, hk, hk', hk'']
        have hdk : d k ζ = 0 := by rw [hd]; simp [hk, hk', hk'']
        rw [hfk, hdk]
        exact ⟨FixedInterval.mem_zero, hasDerivAt_const ζ _, FixedInterval.mem_zero⟩

/-- The main step of the soundness of the leaf check, for one face. With unknown `i` on its upper
wall (`onHi`) or lower wall, it builds the path through the state along which every other unknown
keeps its relative position between its walls, and shows that the margin between wall slope and
field lies in the interval `A + B * R` that the leaf check computes. -/
theorem leafOK_sound_aux_face (F : FieldData) (S : FieldSem F) (P : Array FixedInterval)
    (pc : PieceCert) (t1 t2 : ℤ)
    (p : Fin F.nParam → ℝ) (hp : S.pOK p)
    (hP : ∀ k : Fin F.nParam, FixedInterval.mem (p k) (P.getD k ⟨0,0⟩))
    (u : ℝ) (hu : FixedInterval.mem (u - (pc.u0 : ℝ) / 2 ^ 60) ⟨t1, t2⟩)
    (x : Fin F.nState → ℝ) (hx : ∀ j : Fin F.nState, pc.loR j u ≤ x j ∧ x j ≤ pc.hiR j u)
    (i : Fin F.nState) (onHi : Bool)
    (hface : x i = if onHi then pc.hiR i u else pc.loR i u)
    (T M R : FixedInterval) (hT : T = ⟨t1, t2⟩) (hM : M = ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩)
    (hRd : R = ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩)
    (auxU auxM : Array (FixedInterval × FixedInterval))
    (hU : F.aux (FixedInterval.add ⟨pc.u0, pc.u0⟩ T) P = some auxU)
    (hMU : F.aux (FixedInterval.add ⟨pc.u0, pc.u0⟩ M) P = some auxM)
    (loE hiE : Array PEncl)
    (hloE : loE = (Array.range F.nState).map fun j ↦ (pc.lo.getD j []).encl T M R)
    (hhiE : hiE = (Array.range F.nState).map fun j ↦ (pc.hi.getD j []).encl T M R)
    (zenc : PEncl) (σD : ℕ → FixedInterval × FixedInterval) (σM : ℕ → FixedInterval)
    (hσD : σD = fun k ↦
      if k < F.nState then
        (if k = (i : ℕ) then
          (if onHi then
              ((hiE.getD k zenc).r0, (hiE.getD k zenc).r1) else
               ((loE.getD k zenc).r0, (loE.getD k zenc).r1))
         else (FixedInterval.hull (loE.getD k zenc).r0 (hiE.getD k zenc).r0,
               FixedInterval.hull (loE.getD k zenc).r1 (hiE.getD k zenc).r1))
      else if k - F.nState < F.nParam then (P.getD (k - F.nState) ⟨0, 0⟩, ⟨0, 0⟩)
      else if k - F.nState - F.nParam <
              F.nAux then auxU.getD (k - F.nState - F.nParam) (⟨0, 0⟩, ⟨0, 0⟩)
      else (⟨0, 0⟩, ⟨0, 0⟩))
    (hσM : σM = fun k ↦
      if k < F.nState then
        (if k = (i : ℕ) then (if onHi then (hiE.getD k zenc).e0 else (loE.getD k zenc).e0)
         else FixedInterval.hull (loE.getD k zenc).e0 (hiE.getD k zenc).e0)
      else if k - F.nState < F.nParam then P.getD (k - F.nState) ⟨0, 0⟩
      else if k - F.nState - F.nParam <
            F.nAux then (auxM.getD (k - F.nState - F.nParam) (⟨0, 0⟩, ⟨0, 0⟩)).1
      else ⟨0, 0⟩)
    (V Fd Fv : FixedInterval) (hD : evalD (F.rhs i) σD = some (V, Fd))
            (hI : evalI (F.rhs i) σM = some Fv) :
    (onHi = true → FixedInterval.mem (pc.hiR' i u - S.rhsR i u x p)
      (FixedInterval.add (FixedInterval.sub (hiE.getD i zenc).e1 Fv)
            (FixedInterval.mul (FixedInterval.sub (hiE.getD i zenc).r2 Fd) R))) ∧
    (onHi = false → FixedInterval.mem (S.rhsR i u x p - pc.loR' i u)
      (FixedInterval.add (FixedInterval.sub Fv (loE.getD i zenc).e1)
            (FixedInterval.mul (FixedInterval.sub Fd (loE.getD i zenc).r2) R))) := by
  subst hT hM hRd
  have hR : (⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ : FixedInterval).lo
      = -(⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ : FixedInterval).hi := rfl
  obtain ⟨hτmM, hτmT, huR⟩ := leafOK_sound_aux_mid t1 t2 hu
  have h0R := (leafOK_sound_aux_mid t1 t2 hτmT).2.2
  have hHI : ∀ k, k < F.nState → hiE.getD k zenc = (pc.hi.getD k []).encl ⟨t1, t2⟩
      ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩ ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ := by
    intro k hk; rw [hhiE]; exact leafOK_sound_aux_getD _ _ _ hk _
  have hLO : ∀ k, k < F.nState → loE.getD k zenc = (pc.lo.getD k []).encl ⟨t1, t2⟩
      ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩ ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ := by
    intro k hk; rw [hloE]; exact leafOK_sound_aux_getD _ _ _ hk _
  choose θ₀ hθ₀0 hθ₀1 hθ₀x using fun k : Fin F.nState ↦ leafOK_sound_aux_theta (hx k).1 (hx k).2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = if onHi then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin F.nState → ℝ, θ = fun k ↦ if k = i then s else θ₀ k := ⟨_, rfl⟩
  have hθ0 : ∀ k, 0 ≤ θ k := by
    intro k; rw [hθ]; dsimp only
    split_ifs
    · rw [hs]; cases onHi <;> simp
    · exact hθ₀0 k
  have hθ1 : ∀ k, θ k ≤ 1 := by
    intro k; rw [hθ]; dsimp only
    split_ifs
    · rw [hs]; cases onHi <;> simp
    · exact hθ₀1 k
  have hθx : ∀ k, x k = pc.loR k u + θ k * (pc.hiR k u - pc.loR k u) := by
    intro k; rw [hθ]; dsimp only
    split_ifs with hki
    · rw [hki, hface, hs]; cases onHi <;> simp
    · exact hθ₀x k
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin F.nState → ℝ → ℝ,
      ξ = fun (k : Fin F.nState) t ↦ pc.loR k t + θ k * (pc.hiR k t - pc.loR k t) := ⟨_, rfl⟩
  obtain ⟨ξ', hξ'⟩ : ∃ ξ' : Fin F.nState → ℝ → ℝ,
      ξ' = fun (k : Fin F.nState) t ↦ pc.loR' k t + θ k * (pc.hiR' k t - pc.loR' k t) := ⟨_, rfl⟩
  have hξd : ∀ k t, HasDerivAt (ξ k) (ξ' k t) t := by
    intro k t; rw [hξ, hξ']; dsimp only
    obtain ⟨h1, h2⟩ := PieceCert.hasDerivAt_bounds pc k t
    exact h1.fun_add ((h2.fun_sub h1).const_mul (θ k))
  have hξx : (fun k ↦ ξ k u) = x := funext fun k ↦ by rw [hξ]; exact (hθx k).symm
  have hξi : ∀ t, ξ i t = if onHi then pc.hiR i t else pc.loR i t := by
    intro t; rw [hξ, hθ]; dsimp only; rw [ite_eq_left rfl, hs]; cases onHi <;> simp
  have hξ'i : ∀ t, ξ' i t = if onHi then pc.hiR' i t else pc.loR' i t := by
    intro t; rw [hξ', hθ]; dsimp only; rw [ite_eq_left rfl, hs]; cases onHi <;> simp
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ → ℝ, f = fun k t ↦ S.env t (fun j ↦ ξ j t) p k := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ → ℝ, d = fun k t ↦
      if hk : k < F.nState then ξ' ⟨k, hk⟩ t
      else if k - F.nState < F.nParam then 0
      else if hk'' : k - F.nState - F.nParam < F.nAux then S.auxR' t p ⟨k -
        F.nState - F.nParam, hk''⟩
      else 0 := ⟨_, rfl⟩
  have hfD := leafOK_sound_aux_face_path F S P pc t1 t2 p hp hP i onHi auxU hU loE hiE zenc hHI
    hLO σD hσD θ hθ0 hθ1 ξ ξ' hξ hξ' hξd hξi hξ'i f d hf hd
  have hmC : (pc.u0 : ℝ) / 2 ^ 60 + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 - (pc.u0 : ℝ) / 2 ^ 60
      = ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 := by ring
  have hmT : FixedInterval.mem ((pc.u0 : ℝ) / 2 ^ 60 + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 -
      (pc.u0 : ℝ) / 2 ^ 60) ⟨t1, t2⟩ := by
    rw [hmC]; exact hτmT
  have hmM : FixedInterval.mem ((pc.u0 : ℝ) / 2 ^ 60 + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 -
      (pc.u0 : ℝ) / 2 ^ 60)
      ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩ := by
    rw [hmC]; exact hτmM
  have hmR : FixedInterval.mem ((pc.u0 : ℝ) / 2 ^ 60 + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 -
      (pc.u0 : ℝ) / 2 ^ 60
      - ((pc.u0 : ℝ) / 2 ^ 60 + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60 - (pc.u0 : ℝ) / 2 ^ 60))
        ⟨-(-((-(t2 - t1)) / 2)), -((-(t2 - t1)) / 2)⟩ := by
    have h := h0R
    rw [sub_self] at h ⊢
    exact h
  have hfM :
      ∀ k, FixedInterval.mem (f k ((pc.u0 : ℝ) / 2 ^ 60 + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60))
        (σM k) := by
    intro k
    rw [hσM]; dsimp only
    by_cases hk : k < F.nState
    · simp only [ite_eq_left hk]
      have hfk : f k = ξ ⟨k, hk⟩ := by
        funext t; rw [hf]; simp [FieldSem.env, hk]
      rw [hfk, hHI k hk, hLO k hk]
      have hlo0 := (IPoly.encl_sound (pc.lo.getD k []) hmT hmT hmM hR hmR).1
      have hhi0 := (IPoly.encl_sound (pc.hi.getD k []) hmT hmT hmM hR hmR).1
      by_cases hki : k = (i : ℕ)
      · simp only [ite_eq_left hki]
        subst hki
        have hkI : (⟨(i : ℕ), hk⟩ : Fin F.nState) = i := Fin.ext rfl
        rw [hkI, hξi]
        cases onHi
        · simp only [Bool.false_eq_true, ite_false]; exact hlo0
        · simp only [ite_true]; exact hhi0
      · simp only [ite_eq_right hki]
        rw [hξ]; dsimp only
        obtain ⟨b1, b2⟩ := leafOK_sound_aux_between
          (a := pc.loR k ((pc.u0 : ℝ) / 2 ^ 60 + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60))
          (b := pc.hiR k ((pc.u0 : ℝ) / 2 ^ 60 + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60))
            (hθ0 ⟨k, hk⟩) (hθ1 ⟨k, hk⟩)
        exact FixedInterval.mem_hull_of_between hlo0 hhi0 b1 b2
    · simp only [ite_eq_right hk]
      by_cases hk' : k - F.nState < F.nParam
      · simp only [ite_eq_left hk']
        have hfk : f k = fun _ ↦ p ⟨k - F.nState, hk'⟩ := by
          funext t; rw [hf]; simp [FieldSem.env, hk, hk']
        rw [hfk]
        exact hP ⟨k - F.nState, hk'⟩
      · simp only [ite_eq_right hk']
        by_cases hk'' : k - F.nState - F.nParam < F.nAux
        · simp only [ite_eq_left hk'']
          have hfk : f k = fun t ↦ S.auxR t p ⟨k - F.nState - F.nParam, hk''⟩ := by
            funext t; rw [hf]; simp [FieldSem.env, hk, hk', hk'']
          rw [hfk]
          have hmU : FixedInterval.mem ((pc.u0 : ℝ) / 2 ^ 60 + ((t1 : ℝ) + (t2 : ℝ)) / 2 / 2 ^ 60)
              (FixedInterval.add ⟨pc.u0, pc.u0⟩ ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩) :=
            FixedInterval.mem_add (FixedInterval.mem_exact pc.u0) hτmM
          exact (S.aux_sound p P hp hP _ auxM hMU _ hmU ⟨k - F.nState - F.nParam, hk''⟩).1
        · simp only [ite_eq_right hk'']
          have hfk : f k = fun _ ↦ 0 := by
            funext t; rw [hf]; simp [FieldSem.env, hk, hk', hk'']
          rw [hfk]
          exact FixedInterval.mem_zero
  have hwex : ∀ ζ, ∃ w : ℝ, FixedInterval.mem (ζ - (pc.u0 : ℝ) / 2 ^ 60) ⟨t1, t2⟩ →
      HasDerivAt (fun t ↦ evalR (F.rhs i) (fun k ↦ f k t)) w ζ ∧ FixedInterval.mem w Fd := by
    intro ζ
    by_cases hζ : FixedInterval.mem (ζ - (pc.u0 : ℝ) / 2 ^ 60) ⟨t1, t2⟩
    · obtain ⟨-, w, h1, h2⟩ := evalD_sound (F.rhs i) (hfD ζ hζ) hD
      exact ⟨w, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hζ⟩
  choose w hw using hwex
  have hΦm := evalI_sound (F.rhs i) hfM hI
  have hfu : (fun k ↦ f k u) = S.env u x p := by
    rw [hf]; dsimp only; rw [hξx]
  cases onHi with
  | true =>
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by simp)⟩
    rw [hHI i i.isLt]
    change FixedInterval.mem (pc.hiR' i u - evalR (F.rhs i) (S.env u x p)) _
    rw [← hfu]
    exact leafOK_sound_aux_face_hi (pc.hi.getD i []) _ t1 t2 u
      (fun t ↦ evalR (F.rhs i) (fun k ↦ f k t)) w Fd Fv hu hw hΦm
  | false =>
    refine ⟨fun h ↦ absurd h (by simp), fun _ ↦ ?_⟩
    rw [hLO i i.isLt]
    change FixedInterval.mem (evalR (F.rhs i) (S.env u x p) - pc.loR' i u) _
    rw [← hfu]
    exact leafOK_sound_aux_face_lo (pc.lo.getD i []) _ t1 t2 u
      (fun t ↦ evalR (F.rhs i) (fun k ↦ f k t)) w Fd Fv hu hw hΦm

/-- The constant coefficient of a polynomial, its value at local time `0`. -/
@[expose] def IPoly.c0 : IPoly → ℤ
  | [] => 0
  | c :: _ => c

/-- The check of a chain of pieces from an initial box: the first piece starts with walls strictly
outside the box, and each later piece starts where the last ends with walls strictly outside the
last piece's walls at its end. The pieces themselves are checked separately, with `pCheckPiece` of
`BoussinesqBlowup.Num.CheckP`. -/
@[expose] def chainOK (F : FieldData) (init : Array FixedInterval) (pcs : List PieceCert) : Bool :=
  match pcs with
  | [] => false
  | pc :: rest =>
    decide (pc.lo.size = F.nState ∧ pc.hi.size = F.nState ∧ init.size = F.nState ∧ 0 < pc.len) &&
    ((List.finRange F.nState).all fun i ↦
      decide ((pc.lo.getD i.val []).c0 < (init.getD i.val ⟨0,0⟩).lo ∧ (init.getD i.val ⟨0,0⟩).hi <
        (pc.hi.getD i.val []).c0)) &&
    go pc rest
where
  /-- Checks that each piece starts at the end of the previous one, with sizes right and walls
  strictly outside the previous walls evaluated at the previous piece's end. -/
  go : PieceCert → List PieceCert → Bool
  | _, [] => true
  | pc, pc' :: rest =>
    decide (pc'.u0 = pc.u0 + pc.len ∧ pc'.lo.size = F.nState ∧
        pc'.hi.size = F.nState ∧ 0 < pc'.len) &&
    ((List.finRange F.nState).all fun i ↦
      decide ((pc'.lo.getD i.val []).c0 < ((pc.lo.getD i.val []).evalI ⟨pc.len, pc.len⟩).lo ∧
              ((pc.hi.getD i.val []).evalI ⟨pc.len, pc.len⟩).hi < (pc'.hi.getD i.val []).c0)) &&
    go pc' rest

/-- A trajectory `x` is in the tube of a list of pieces at time `u`: each piece whose time interval
contains `u` has `x u` between its walls. -/
@[expose] def InTube (n : ℕ) (pcs : List PieceCert) (x : Fin n → ℝ → ℝ) (u : ℝ) : Prop :=
  ∀ pc ∈ pcs, ((pc.u0 : ℤ) : ℝ) / 2 ^ 60 ≤ u → u ≤ ((pc.u0 + pc.len : ℤ) : ℝ) / 2 ^ 60 →
    ∀ i : Fin n, pc.loR i u ≤ x i u ∧ x i u ≤ pc.hiR i u

/-- A polynomial at local time `0` is its constant coefficient divided by `2^60`. -/
theorem chainOK_sound_c0_aux (q : IPoly) : q.evalR 0 = (q.c0 : ℝ) / 2 ^ 60 := by
  cases q with
  | nil => simp [IPoly.evalR, IPoly.c0]
  | cons c cs => simp [IPoly.evalR, IPoly.c0]

/-- `IPoly.evalI` at the point interval `[len, len]` encloses the polynomial at `len / 2^60`. -/
theorem chainOK_sound_end_aux (q : IPoly) (len : ℤ) :
    ((q.evalI ⟨len, len⟩).lo : ℝ) ≤ q.evalR ((len : ℝ) / 2 ^ 60) * 2 ^ 60 ∧
    q.evalR ((len : ℝ) / 2 ^ 60) * 2 ^ 60 ≤ ((q.evalI ⟨len, len⟩).hi : ℝ) := by
  have h2 : (2 : ℝ) ^ 60 ≠ 0 := by positivity
  have hm : FixedInterval.mem ((len : ℝ) / 2 ^ 60) ⟨len, len⟩ := by
    simp only [FixedInterval.mem, div_mul_cancel₀ _ h2, le_refl, and_self]
  exact IPoly.evalI_sound q hm

end BoussinesqBlowup.Num
