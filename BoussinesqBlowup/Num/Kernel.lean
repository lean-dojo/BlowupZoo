/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import CAS.Numerics.GridBall
import CAS.Numerics.Binary64Words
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Fixed-point intervals

The interval arithmetic of the checker. A `FixedInterval` is a pair of integers read on the scale
`2^-60`, and `FixedInterval.mem x I` says that `I.lo ≤ x * 2^60 ≤ I.hi`. Constants, sums,
differences, negations, products, squares, quotients, square roots and hulls of such pairs are
defined with every rounding pushed outward.

The integer operations (`iadd`, `isub`, `ible`, `FixedInterval.mul`, `FixedInterval.div`, ...) are
written by cases on `Int.ofNat` and `Int.negSucc` so that the kernel finishes them in natural-number
arithmetic, which it runs on big integers when it checks a `decide +kernel` proof. Each is proved
equal to the plain operation (`iadd_eq`, `FixedInterval.mul_eq_mul4`,
`FixedInterval.div_eq_reference`,
`fsqrt_eq`). The soundness rules `FixedInterval.mem_const`, `FixedInterval.mem_add`,
`FixedInterval.mem_sub`, `FixedInterval.mem_neg`, `FixedInterval.mem_mul`, `FixedInterval.mem_sqr`,
`FixedInterval.mem_div` and `FixedInterval.mem_sqrt` are the foundation of chapter 06 of the book:
everything above them moves intervals around.

## Implementation notes

The proofs that the kernel forms equal the plain operations use two lemmas of SymLean,
`CAS.Numerics.Binary64Word.ble_eq_decide` and `CAS.Numerics.GridBall.natDiv_eq_div`.

## References

* R. E. Moore, R. B. Kearfott and M. J. Cloud, *Introduction to Interval Analysis*, SIAM,
  Philadelphia, 2009, [doi:10.1137/1.9780898717716](https://doi.org/10.1137/1.9780898717716).
  Chapter 2, The Interval Number System.
* W. Tucker, *Validated Numerics: A Short Introduction to Rigorous Computations*, Princeton
  University Press, 2011, [doi:10.1515/9781400838974](https://doi.org/10.1515/9781400838974).
  Chapter Two, Interval Arithmetic.
-/

public section

namespace BoussinesqBlowup.Num

open CAS.Numerics.GridBall (natDiv_eq_div)

/-- The number of binary digits after the point, 60. -/
@[expose] def prec : ℕ := 60

/-- The integer `2^60`, the fixed-point representation of `1`. -/
@[expose] def ONE : ℤ := 1152921504606846976

/-- The natural number `2^60`, used by the natural-number fast paths. -/
@[expose] def ONEN : ℕ := 1152921504606846976

/-- The natural number `2^60 - 1`, added before a right shift to round up. -/
@[expose] def ONEm1N : ℕ := 1152921504606846975

/-- Floor division `a / d` (Lean's `Int` division, which rounds down for positive `d`). -/
@[expose] def fl (a d : ℤ) : ℤ := a / d

/-- Ceiling division of `a` by `d`, computed as `(a + (d - 1)) / d`. -/
@[expose] def cl (a d : ℤ) : ℤ := (a + (d - 1)) / d

/-- The test `a ≤ b` on integers, by cases on the constructors so that the kernel reduces it to
`Nat.ble`. Equal to `decide (a ≤ b)` by `ible_eq`. -/
@[expose] def ible (a b : ℤ) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

/-- The test `0 ≤ a`, read off the constructor of `a`. -/
def inonneg (a : ℤ) : Bool :=
  match a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

/-- The test `a ≤ 0`, read off the constructor of `a`. -/
def inonpos (a : ℤ) : Bool :=
  match a with
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => true

/-- The integer `-n`, built directly from the constructors. -/
@[expose] def inegOfNat (n : ℕ) : ℤ :=
  match n with
  | 0 => Int.ofNat 0
  | k + 1 => Int.negSucc k

/-- The integer `m - n` for natural numbers `m` and `n`, computed with one natural subtraction. -/
@[expose] def isubNN (m n : ℕ) : ℤ :=
  bif Nat.ble n m then Int.ofNat (Nat.sub m n) else Int.negSucc (Nat.sub (Nat.sub n m) 1)

/-- Integer addition by cases on signs, finished in natural-number arithmetic. Equal to `a + b`. -/
@[expose] def iadd (a b : ℤ) : ℤ :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Int.ofNat (Nat.add m n)
  | Int.ofNat m, Int.negSucc n => isubNN m (Nat.succ n)
  | Int.negSucc m, Int.ofNat n => isubNN n (Nat.succ m)
  | Int.negSucc m, Int.negSucc n => Int.negSucc (Nat.succ (Nat.add m n))

/-- Integer subtraction by cases on signs, finished in natural-number arithmetic. Equal to `a - b`.
-/
@[expose] def isub (a b : ℤ) : ℤ :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => isubNN m n
  | Int.ofNat m, Int.negSucc n => Int.ofNat (Nat.add m (Nat.succ n))
  | Int.negSucc m, Int.ofNat n => Int.negSucc (Nat.add m n)
  | Int.negSucc m, Int.negSucc n => isubNN n m

/-- Integer negation by cases on the constructor. Equal to `-a`. -/
@[expose] def ineg (a : ℤ) : ℤ :=
  match a with
  | Int.ofNat 0 => Int.ofNat 0
  | Int.ofNat (k + 1) => Int.negSucc k
  | Int.negSucc k => Int.ofNat (k + 1)

/-- Shift right by 60 bits, which divides by `2^60` rounding down. -/
def shr (a : ℤ) : ℤ := Int.shiftRight a prec

/-- Divide by `2^60` rounding up: add `2^60 - 1`, then shift right by 60 bits. -/
def shrUp (a : ℤ) : ℤ := Int.shiftRight (a + (ONEm1N : ℤ)) prec

/-- `m * n / 2^60` rounded down, for natural `m` and `n`. -/
@[expose] def pshr (m n : ℕ) : ℤ := Int.ofNat (Nat.shiftRight (Nat.mul m n) prec)

/-- `m * n / 2^60` rounded up, for natural `m` and `n`. -/
@[expose] def pshrUp (m n : ℕ) : ℤ := Int.ofNat (Nat.shiftRight (Nat.add (Nat.mul m n) ONEm1N) prec)

/-- `-(m * n) / 2^60` rounded down, for natural `m` and `n`. -/
@[expose] def nshr (m n : ℕ) : ℤ := inegOfNat (Nat.shiftRight (Nat.add (Nat.mul m n) ONEm1N) prec)

/-- `-(m * n) / 2^60` rounded up, for natural `m` and `n`. -/
@[expose] def nshrUp (m n : ℕ) : ℤ := inegOfNat (Nat.shiftRight (Nat.mul m n) prec)

/-- The maximum of two natural numbers, by `Nat.ble`. -/
@[expose] def nmax (m n : ℕ) : ℕ := bif Nat.ble m n then n else m

/-- The minimum of two integers, by `ible`. -/
@[expose] def imin (a b : ℤ) : ℤ := bif ible a b then a else b

/-- The maximum of two integers, by `ible`. -/
@[expose] def imax (a b : ℤ) : ℤ := bif ible a b then b else a

/-- A fixed-point interval: two integers `lo` and `hi` read on the scale `2^-60`. Nothing forces
`lo ≤ hi`. A pair with `lo > hi` contains no real number. -/
structure FixedInterval where
  /-- The lower end, in units of `2^-60`. -/
  lo : ℤ
  /-- The upper end, in units of `2^-60`. -/
  hi : ℤ
deriving DecidableEq, Repr

/-- Membership of a real number in a fixed-point interval: `I.lo ≤ x * 2^60 ≤ I.hi`. -/
@[expose] def FixedInterval.mem (x : ℝ) (I : FixedInterval) : Prop := (I.lo : ℝ) ≤ x * 2 ^ 60 ∧
    x * 2 ^ 60 ≤ (I.hi : ℝ)

/-- Pass an integer to a continuation after matching on its constructor, so that the kernel
evaluates it before going on. `forceInt a k = k a` by `forceInt_eq`. -/
@[expose] def forceInt {α : Type*} (a : ℤ) (k : ℤ → α) : α :=
  match a with
  | Int.ofNat 0 => k (Int.ofNat 0)
  | Int.ofNat (n+1) => k (Int.ofNat (n+1))
  | Int.negSucc 0 => k (Int.negSucc 0)
  | Int.negSucc (n+1) => k (Int.negSucc (n+1))

/-- Force both ends of an interval before passing it on, as `forceInt` does for one integer. -/
@[expose] def forceDI {α : Type*} (x : FixedInterval) (k : FixedInterval → α) : α :=
  forceInt x.lo fun lo ↦ forceInt x.hi fun hi ↦ k ⟨lo, hi⟩

/-- The point interval `[n, n]` for a mantissa `n`, which contains exactly `n / 2^60`. -/
@[expose] def FixedInterval.ofMant (n : ℤ) : FixedInterval := ⟨n, n⟩

/-- The interval of a rational constant `q = a / b`: the floor and the ceiling of `2^60 a / b`. -/
@[expose] def FixedInterval.const (q : ℚ) : FixedInterval :=
  ⟨fl (q.num * ONE) (q.den : ℤ), cl (q.num * ONE) (q.den : ℤ)⟩

/-- Interval sum: lower ends add, upper ends add. -/
@[expose]
def FixedInterval.add (x y : FixedInterval) : FixedInterval := ⟨iadd x.lo y.lo, iadd x.hi y.hi⟩

/-- Interval difference: subtract the other interval's opposite end. -/
@[expose]
def FixedInterval.sub (x y : FixedInterval) : FixedInterval := ⟨isub x.lo y.hi, isub x.hi y.lo⟩

/-- Interval negation: swap the ends and change their signs. -/
@[expose] def FixedInterval.neg (x : FixedInterval) : FixedInterval := ⟨ineg x.hi, ineg x.lo⟩

/-- Reference interval product: the four products of ends, the smallest shifted down and the largest
shifted up by 60 bits. -/
def FixedInterval.mul4 (x y : FixedInterval) : FixedInterval :=
  let p₁ := x.lo * y.lo
  let p₂ := x.lo * y.hi
  let p₃ := x.hi * y.lo
  let p₄ := x.hi * y.hi
  ⟨shr (imin (imin p₁ p₂) (imin p₃ p₄)), shrUp (imax (imax p₁ p₂) (imax p₃ p₄))⟩

/-- Interval product by the signs of the ends, forming only the products that can be extreme. Agrees
with `FixedInterval.mul4` on ordered intervals (`FixedInterval.mulCases_eq_mul4`). -/
def FixedInterval.mulCases (x y : FixedInterval) : FixedInterval :=
  bif inonneg x.lo then
    bif inonneg y.lo then ⟨shr (Int.mul x.lo y.lo), shrUp (Int.mul x.hi y.hi)⟩
    else bif inonpos y.hi then ⟨shr (Int.mul x.hi y.lo), shrUp (Int.mul x.lo y.hi)⟩
    else ⟨shr (Int.mul x.hi y.lo), shrUp (Int.mul x.hi y.hi)⟩
  else bif inonpos x.hi then
    bif inonneg y.lo then ⟨shr (Int.mul x.lo y.hi), shrUp (Int.mul x.hi y.lo)⟩
    else bif inonpos y.hi then ⟨shr (Int.mul x.hi y.hi), shrUp (Int.mul x.lo y.lo)⟩
    else ⟨shr (Int.mul x.lo y.hi), shrUp (Int.mul x.lo y.lo)⟩
  else
    bif inonneg y.lo then ⟨shr (Int.mul x.lo y.hi), shrUp (Int.mul x.hi y.hi)⟩
    else bif inonpos y.hi then ⟨shr (Int.mul x.hi y.lo), shrUp (Int.mul x.lo y.lo)⟩
    else
      forceInt (Int.mul x.lo y.hi) fun p₂ ↦ forceInt (Int.mul x.hi y.lo) fun p₃ ↦
      forceInt (Int.mul x.lo y.lo) fun p₁ ↦ forceInt (Int.mul x.hi y.hi) fun p₄ ↦
        ⟨shr (imin p₂ p₃), shrUp (imax p₁ p₄)⟩

/-- The interval product the checker uses. Nine sign patterns of the four ends are done with
natural-number products and shifts, every other case falls back to `FixedInterval.mul4`, and
`FixedInterval.mul_eq_mul4` shows the two always agree. -/
@[expose] def FixedInterval.mul (x y : FixedInterval) : FixedInterval :=
  match x.lo, x.hi, y.lo, y.hi with
  | Int.ofNat a, Int.ofNat b, Int.ofNat c, Int.ofNat d =>
      bif Nat.ble a b && Nat.ble c d then ⟨pshr a c, pshrUp b d⟩ else FixedInterval.mul4 x y
  | Int.ofNat a, Int.ofNat b, Int.negSucc c, Int.ofNat d =>
      bif Nat.ble a b then ⟨nshr b (Nat.succ c), pshrUp b d⟩ else FixedInterval.mul4 x y
  | Int.ofNat a, Int.ofNat b, Int.negSucc c, Int.negSucc d =>
      bif Nat.ble a b && Nat.ble d c then
          ⟨nshr b (Nat.succ c), nshrUp a (Nat.succ d)⟩ else FixedInterval.mul4 x y
  | Int.negSucc a, Int.ofNat b, Int.ofNat c, Int.ofNat d =>
      bif Nat.ble c d then ⟨nshr (Nat.succ a) d, pshrUp b d⟩ else FixedInterval.mul4 x y
  | Int.negSucc a, Int.ofNat b, Int.negSucc c, Int.ofNat d =>
      ⟨inegOfNat (Nat.shiftRight
          (Nat.add (nmax (Nat.mul (Nat.succ a) d) (Nat.mul b (Nat.succ c))) ONEm1N) prec),
       Int.ofNat (Nat.shiftRight
          (Nat.add (nmax (Nat.mul (Nat.succ a) (Nat.succ c)) (Nat.mul b d)) ONEm1N) prec)⟩
  | Int.negSucc a, Int.ofNat b, Int.negSucc c, Int.negSucc d =>
      bif Nat.ble d c then
          ⟨nshr b (Nat.succ c), pshrUp (Nat.succ a) (Nat.succ c)⟩ else FixedInterval.mul4 x y
  | Int.negSucc a, Int.negSucc b, Int.ofNat c, Int.ofNat d =>
      bif Nat.ble b a && Nat.ble c d then
          ⟨nshr (Nat.succ a) d, nshrUp (Nat.succ b) c⟩ else FixedInterval.mul4 x y
  | Int.negSucc a, Int.negSucc b, Int.negSucc c, Int.ofNat d =>
      bif Nat.ble b a then
          ⟨nshr (Nat.succ a) d, pshrUp (Nat.succ a) (Nat.succ c)⟩ else FixedInterval.mul4 x y
  | Int.negSucc a, Int.negSucc b, Int.negSucc c, Int.negSucc d =>
      bif Nat.ble b a && Nat.ble d c then ⟨pshr (Nat.succ b) (Nat.succ d),
          pshrUp (Nat.succ a) (Nat.succ c)⟩
      else FixedInterval.mul4 x y
  | _, _, _, _ => FixedInterval.mul4 x y

/-- Interval square by the signs of the ends, with lower end `0` when the interval straddles `0`. -/
@[expose] def FixedInterval.sqr (x : FixedInterval) : FixedInterval :=
  match x.lo, x.hi with
  | Int.ofNat a, Int.ofNat b => ⟨pshr a a, pshrUp b b⟩
  | Int.ofNat a, Int.negSucc b => ⟨pshr a a, pshrUp (Nat.succ b) (Nat.succ b)⟩
  | Int.negSucc a, Int.ofNat 0 => ⟨Int.ofNat 0, pshrUp (Nat.succ a) (Nat.succ a)⟩
  | Int.negSucc a, Int.ofNat (b + 1) =>
      ⟨Int.ofNat 0,
       Int.ofNat (Nat.shiftRight
          (Nat.add (nmax (Nat.mul (Nat.succ a) (Nat.succ a)) (Nat.mul (Nat.succ b) (Nat.succ b)))
         ONEm1N) prec)⟩
  | Int.negSucc a, Int.negSucc b =>
      ⟨pshr (Nat.succ b) (Nat.succ b), pshrUp (Nat.succ a) (Nat.succ a)⟩

/-- `m * 2^60 / d` rounded down, in natural numbers. -/
@[expose] def qfl (m d : ℕ) : ℤ := Int.ofNat (Nat.div (Nat.mul m ONEN) d)

/-- `m * 2^60 / d` rounded up, in natural numbers. -/
@[expose] def qcl (m d : ℕ) : ℤ := Int.ofNat (Nat.div (Nat.add (Nat.mul m ONEN) (Nat.sub d 1)) d)

/-- `-(m * 2^60) / d` rounded down, built from natural-number division. -/
@[expose] def nqfl (m d : ℕ) : ℤ := inegOfNat (Nat.div (Nat.add (Nat.mul m ONEN) (Nat.sub d 1)) d)

/-- `-(m * 2^60) / d` rounded up, built from natural-number division. -/
@[expose] def nqcl (m d : ℕ) : ℤ := inegOfNat (Nat.div (Nat.mul m ONEN) d)

/-- The interval quotient the checker uses. For a divisor with positive ends it picks the two
extreme quotients by the signs of the dividend and divides natural numbers, otherwise it falls back
to `FixedInterval.div.reference`. Equal to `FixedInterval.div.reference` by
`FixedInterval.div_eq_reference`. -/
@[expose] def FixedInterval.div (x y : FixedInterval) : FixedInterval :=
  match y.lo, y.hi with
  | Int.ofNat (c + 1), Int.ofNat d =>
    bif Nat.ble (c + 1) d then
      (match x.lo, x.hi with
       | Int.ofNat a, Int.ofNat b => ⟨qfl a d, qcl b (c + 1)⟩
       | Int.ofNat a, Int.negSucc b => ⟨qfl a d, nqcl (b + 1) d⟩
       | Int.negSucc a, Int.ofNat b => ⟨nqfl (a + 1) (c + 1), qcl b (c + 1)⟩
       | Int.negSucc a, Int.negSucc b => ⟨nqfl (a + 1) (c + 1), nqcl (b + 1) d⟩)
    else reference x y
  | _, _ => reference x y
where
  /-- Reference quotient for a positive divisor: divide `x.lo * 2^60` by both endpoints of `y`
  and take the smaller floor; divide `x.hi * 2^60` likewise and take the larger ceiling. -/
  reference (x y : FixedInterval) : FixedInterval :=
    let q₁ := fl (x.lo * ONE) y.lo
    let q₂ := fl (x.lo * ONE) y.hi
    let q₃ := cl (x.hi * ONE) y.lo
    let q₄ := cl (x.hi * ONE) y.hi
    ⟨imin q₁ q₂, imax q₃ q₄⟩

/-- Integer square root by Newton's iteration `Nat.sqrt.iter`, started from the guess
`(2^60 + n / 2^60) / 2`. Equal to `Nat.sqrt` by `fsqrt_eq`. -/
@[expose] def fsqrt (n : ℕ) : ℕ :=
  bif Nat.ble n 1 then n else Nat.sqrt.iter n (Nat.div (Nat.add ONEN (Nat.div n ONEN)) 2)

/-- Interval square root: the integer square root of `lo * 2^60` below, and that of `hi * 2^60`
rounded up above. -/
@[expose] def FixedInterval.sqrt (x : FixedInterval) : FixedInterval :=
  let a : ℕ := (x.lo * ONE).toNat
  let b : ℕ := (x.hi * ONE).toNat
  let s : ℕ := fsqrt b
  ⟨(fsqrt a : ℤ), if s * s = b then (s : ℤ) else (s : ℤ) + 1⟩

/-- The smallest interval containing two given intervals. -/
@[expose]
def FixedInterval.hull (x y : FixedInterval) : FixedInterval := ⟨imin x.lo y.lo, imax x.hi y.hi⟩

/-- `ONE` is `2^60` as a real number. -/
theorem ONE_eq : ((ONE : ℤ) : ℝ) = 2 ^ 60 := by
  norm_num [ONE]

/-- `ONE` is positive. -/
theorem ONE_pos : 0 < ONE := by
  norm_num [ONE]

/-- `forceInt` only forces its argument: `forceInt a k = k a`. -/
theorem forceInt_eq {α : Type*} (a : ℤ) (k : ℤ → α) : forceInt a k = k a := by
  rcases a with (_ | n) | (_ | n) <;> rfl

/-- `forceDI` only forces its argument: `forceDI x k = k x`. -/
theorem forceDI_eq {α : Type*} (x : FixedInterval) (k : FixedInterval → α) : forceDI x k = k x := by
  obtain ⟨lo, hi⟩ := x
  simp only [forceDI, forceInt_eq]

/-- `ible` decides `a ≤ b`. -/
theorem ible_eq (a b : ℤ) : ible a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases a <;> cases b <;>
    simp only [ible, Nat.ble_eq, Int.ofNat_eq_natCast, Int.negSucc_eq,
      Bool.false_eq_true, false_iff,
      true_iff, Int.not_le] <;> omega

/-- `inonneg` decides `0 ≤ a`. -/
theorem inonneg_eq (a : ℤ) : inonneg a = decide (0 ≤ a) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases a <;>
    simp only [inonneg, Int.ofNat_eq_natCast, Int.negSucc_eq, Bool.false_eq_true,
      false_iff, true_iff,
      Int.not_le] <;> omega

/-- `inonpos` decides `a ≤ 0`. -/
theorem inonpos_eq (a : ℤ) : inonpos a = decide (a ≤ 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  rcases a with (_ | n) | n <;>
    simp only [inonpos, Int.ofNat_eq_natCast, Int.negSucc_eq, Bool.false_eq_true,
      false_iff, true_iff,
      Int.not_le] <;> omega

/-- `shr a` is the floor of `a / 2^60`. -/
theorem shr_eq (a : ℤ) : shr a = a / ONE := by
  change a >>> prec = a / ONE
  rw [Int.shiftRight_eq_div_pow]
  rfl

/-- `shrUp a` is `(a + 2^60 - 1) / 2^60`, the ceiling of `a / 2^60`. -/
theorem shrUp_eq (a : ℤ) : shrUp a = (a + (ONEm1N : ℤ)) / ONE := by
  change (a + (ONEm1N : ℤ)) >>> prec = (a + (ONEm1N : ℤ)) / ONE
  rw [Int.shiftRight_eq_div_pow]
  rfl

/-- `imin` is `min`. -/
theorem imin_eq (a b : ℤ) : imin a b = min a b := by
  unfold imin
  rw [ible_eq, min_def]
  by_cases h : a ≤ b <;> simp [h]

/-- `imax` is `max`. -/
theorem imax_eq (a b : ℤ) : imax a b = max a b := by
  unfold imax
  rw [ible_eq, max_def]
  by_cases h : a ≤ b <;> simp [h]

/-- `inegOfNat n = -n`. -/
theorem inegOfNat_eq (n : ℕ) : inegOfNat n = -(n : ℤ) := by
  cases n <;> rfl

/-- `isubNN m n = m - n` as integers. -/
theorem isubNN_eq (m n : ℕ) : isubNN m n = (m : ℤ) - (n : ℤ) := by
  unfold isubNN
  rw [CAS.Numerics.Binary64Word.ble_eq_decide]
  by_cases h : n ≤ m
  · simp only [h, decide_true, Bool.cond_true, Nat.sub_eq, Int.ofNat_eq_natCast]
    omega
  · simp only [h, decide_false, Bool.cond_false, Nat.sub_eq, Int.negSucc_eq]
    omega

/-- `iadd` is integer addition. -/
theorem iadd_eq (a b : ℤ) : iadd a b = a + b := by
  cases a <;> cases b <;>
    simp only [iadd, isubNN_eq, Nat.add_eq, Nat.succ_eq_add_one,
      Int.ofNat_eq_natCast, Int.negSucc_eq] <;>
    omega

/-- `isub` is integer subtraction. -/
theorem isub_eq (a b : ℤ) : isub a b = a - b := by
  cases a <;> cases b <;>
    simp only [isub, isubNN_eq, Nat.add_eq, Nat.succ_eq_add_one,
      Int.ofNat_eq_natCast, Int.negSucc_eq] <;>
    omega

/-- `ineg` is integer negation. -/
theorem ineg_eq (a : ℤ) : ineg a = -a := by
  rcases a with (_ | n) | n <;> simp only [ineg, Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega

/-- `FixedInterval.add` adds the ends with ordinary integer addition. -/
theorem FixedInterval.add_eq (x y : FixedInterval) : FixedInterval.add x y =
    ⟨x.lo + y.lo, x.hi + y.hi⟩ := by
  simp only [FixedInterval.add, iadd_eq]

/-- `FixedInterval.sub` subtracts opposite ends with ordinary integer subtraction. -/
theorem FixedInterval.sub_eq (x y : FixedInterval) : FixedInterval.sub x y =
    ⟨x.lo - y.hi, x.hi - y.lo⟩ := by
  simp only [FixedInterval.sub, isub_eq]

/-- `FixedInterval.neg` swaps and negates the ends with ordinary integer negation. -/
theorem FixedInterval.neg_eq (x : FixedInterval) : FixedInterval.neg x = ⟨-x.hi, -x.lo⟩ := by
  simp only [FixedInterval.neg, ineg_eq]

/-- `nmax` is `max`. -/
theorem nmax_eq (m n : ℕ) : nmax m n = max m n := by
  unfold nmax
  rw [CAS.Numerics.Binary64Word.ble_eq_decide, Nat.max_def]
  by_cases h : m ≤ n <;> simp only [h, decide_true, decide_false, Bool.cond_true,
      Bool.cond_false, ite_true, ite_false]

/-- The fast product equals `FixedInterval.mulCases` when both intervals are ordered and
`FixedInterval.mul4` otherwise. The proof runs through every sign pattern of the four ends. -/
theorem FixedInterval.mul_eq_guarded (x y : FixedInterval) :
    FixedInterval.mul x y =
      (bif ible x.lo x.hi && ible y.lo y.hi then
        FixedInterval.mulCases x y else FixedInterval.mul4 x y) := by
  obtain ⟨xl, xh⟩ := x
  obtain ⟨yl, yh⟩ := y
  rcases xl with a | a <;> rcases xh with (_ | b) | b <;> rcases yl with c | c <;>
      rcases yh with (_ | d) | d <;>
    dsimp only [FixedInterval.mul, FixedInterval.mulCases, ible, inonneg, inonpos,
      Bool.cond_true, Bool.cond_false] <;>
    simp only [Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      Bool.cond_eq_ite, ite_true, ite_false] <;>
    (try split) <;>
    simp only [pshr, pshrUp, nshr, nshrUp, forceInt_eq, nmax_eq, imin_eq, imax_eq, shr_eq, shrUp_eq,
      inegOfNat_eq, Int.mul, Int.negOfNat_eq, Nat.mul_eq, Nat.add_eq, Nat.shiftRight_eq',
        Nat.shiftRight_eq_div_pow,
      Nat.succ_eq_add_one, Nat.mul_zero, Nat.zero_mul, Int.ofNat_eq_natCast,
        FixedInterval.mk.injEq, ONE,
        ONEm1N, prec] <;>
    omega

/-- On ordered intervals the sign-case product picks the same extreme products as
`FixedInterval.mul4`. -/
theorem FixedInterval.mulCases_eq_mul4 {x y : FixedInterval} (hx : x.lo ≤ x.hi) (hy : y.lo ≤ y.hi) :
    FixedInterval.mulCases x y = FixedInterval.mul4 x y := by
  have m1 : 0 ≤ x.lo → x.lo * y.lo ≤ x.lo * y.hi := fun h ↦ Int.mul_le_mul_of_nonneg_left hy h
  have m2 : x.lo ≤ 0 → x.lo * y.hi ≤ x.lo * y.lo := fun h ↦ Int.mul_le_mul_of_nonpos_left h hy
  have m3 : 0 ≤ x.hi → x.hi * y.lo ≤ x.hi * y.hi := fun h ↦ Int.mul_le_mul_of_nonneg_left hy h
  have m4 : x.hi ≤ 0 → x.hi * y.hi ≤ x.hi * y.lo := fun h ↦ Int.mul_le_mul_of_nonpos_left h hy
  have m5 : 0 ≤ y.lo → x.lo * y.lo ≤ x.hi * y.lo := fun h ↦ Int.mul_le_mul_of_nonneg_right hx h
  have m6 : y.lo ≤ 0 → x.hi * y.lo ≤ x.lo * y.lo := fun h ↦ Int.mul_le_mul_of_nonpos_right hx h
  have m7 : 0 ≤ y.hi → x.lo * y.hi ≤ x.hi * y.hi := fun h ↦ Int.mul_le_mul_of_nonneg_right hx h
  have m8 : y.hi ≤ 0 → x.hi * y.hi ≤ x.lo * y.hi := fun h ↦ Int.mul_le_mul_of_nonpos_right hx h
  unfold FixedInterval.mulCases FixedInterval.mul4
  simp only [inonneg_eq, inonpos_eq, forceInt_eq, imin_eq, imax_eq, Int.mul_def]
  by_cases h1 : 0 ≤ x.lo <;> by_cases h2 : x.hi ≤ 0 <;> by_cases h3 : 0 ≤ y.lo <;>
      by_cases h4 : y.hi ≤ 0 <;>
    simp only [h1, h2, h3, h4, decide_true, decide_false, Bool.cond_true,
      Bool.cond_false, FixedInterval.mk.injEq] <;>
    constructor <;> congr 1 <;> omega

/-- The checker's product `FixedInterval.mul` always equals the four-product rule
`FixedInterval.mul4`, the first step of `FixedInterval.mem_mul`. -/
theorem FixedInterval.mul_eq_mul4 (x y : FixedInterval) : FixedInterval.mul x y =
    FixedInterval.mul4 x y := by
  rw [FixedInterval.mul_eq_guarded]
  by_cases hx : x.lo ≤ x.hi
  · by_cases hy : y.lo ≤ y.hi
    · simp only [ible_eq, hx, hy, decide_true, Bool.and_self, Bool.cond_true]
      exact FixedInterval.mulCases_eq_mul4 hx hy
    · simp only [ible_eq, hy, decide_false, Bool.and_false, Bool.cond_false]
  · simp only [ible_eq, hx, decide_false, Bool.false_and, Bool.cond_false]

/-- `FixedInterval.sqr` rewritten by the signs of the ends, with the natural-number fast paths
replaced by integer products and shifts. -/
theorem FixedInterval.sqr_eq_cases (x : FixedInterval) : FixedInterval.sqr x =
    (bif inonneg x.lo then ⟨shr (Int.mul x.lo x.lo), shrUp (Int.mul x.hi x.hi)⟩
     else bif inonpos x.hi then ⟨shr (Int.mul x.hi x.hi), shrUp (Int.mul x.lo x.lo)⟩
     else forceInt (Int.mul x.lo x.lo) fun a ↦ forceInt (Int.mul x.hi x.hi) fun b ↦
           ⟨0, shrUp (imax a b)⟩) := by
  obtain ⟨xl, xh⟩ := x
  rcases xl with a | a <;> rcases xh with (_ | b) | b <;>
    dsimp only [FixedInterval.sqr, inonneg, inonpos, Bool.cond_true, Bool.cond_false] <;>
    simp only [pshr, pshrUp, forceInt_eq, nmax_eq, imax_eq, shr_eq, shrUp_eq, Int.mul,
      Nat.mul_eq, Nat.add_eq,
      Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, Nat.succ_eq_add_one, Nat.mul_zero,
        Int.ofNat_eq_natCast,
      FixedInterval.mk.injEq, ONE, ONEm1N, prec] <;>
    omega

/-- `FixedInterval.sqr` by the three sign cases, in plain integer arithmetic: both ends nonnegative,
both nonpositive, or straddling `0` with lower end `0`. -/
theorem FixedInterval.sqr_eq (x : FixedInterval) : FixedInterval.sqr x =
    (if 0 ≤ x.lo then ⟨shr (x.lo * x.lo), shrUp (x.hi * x.hi)⟩
     else if x.hi ≤ 0 then ⟨shr (x.hi * x.hi), shrUp (x.lo * x.lo)⟩
     else ⟨0, shrUp (imax (x.lo * x.lo) (x.hi * x.hi))⟩) := by
  rw [FixedInterval.sqr_eq_cases]
  simp only [inonneg_eq, inonpos_eq, forceInt_eq, Int.mul_def]
  by_cases h1 : 0 ≤ x.lo <;> by_cases h2 : x.hi ≤ 0 <;> simp [h1, h2]

/-- Floor division undershoots: `fl a d * d ≤ a` for `d > 0`. -/
theorem fl_mul_le (a : ℤ) {d : ℤ} (hd : 0 < d) : fl a d * d ≤ a := by
  unfold fl
  exact Int.ediv_mul_le a hd.ne'

/-- Ceiling division overshoots: `a ≤ cl a d * d` for `d > 0`. -/
theorem le_cl_mul (a : ℤ) {d : ℤ} (hd : 0 < d) : a ≤ cl a d * d := by
  unfold cl
  have h := Int.lt_ediv_add_one_mul_self (a + (d - 1)) hd
  linarith

/-- For `D > 0`, the floor of `-N / D` is minus the ceiling of `N / D`. -/
theorem neg_ediv_of_pos (N D : ℤ) (hD : 0 < D) : (-N) / D = -((N + (D - 1)) / D) := by
  have h1 := Int.ediv_mul_le (N + (D - 1)) (Int.ne_of_gt hD)
  have h2 := Int.lt_ediv_add_one_mul_self (N + (D - 1)) hD
  rw [Int.add_mul, Int.one_mul] at h2
  have h3 : -((N + (D - 1)) / D) ≤ (-N) / D :=
    Int.le_ediv_of_mul_le hD (by rw [Int.neg_mul]; omega)
  have h4 : (-N) / D ≤ -((N + (D - 1)) / D) :=
    (Int.ediv_le_iff_le_mul hD).2 (by rw [Int.neg_mul]; omega)
  omega

/-- For a nonnegative dividend the smaller of two floor quotients is the one with the larger divisor
`D ≥ C > 0`. -/
theorem imin_fl_of_nonneg {A C D : ℤ} (hA : 0 ≤ A) (hC : 0 < C) (hCD : C ≤ D) :
    imin (fl A C) (fl A D) = fl A D := by
  have hD : 0 < D := Int.lt_of_lt_of_le hC hCD
  have h1 : 0 ≤ A / D := Int.ediv_nonneg hA (Int.le_of_lt hD)
  have h2 : A / D * C ≤ A / D * D := Int.mul_le_mul_of_nonneg_left hCD h1
  have h3 : A / D * D ≤ A := Int.ediv_mul_le A (Int.ne_of_gt hD)
  have h4 : A / D ≤ A / C := Int.le_ediv_of_mul_le hC (Int.le_trans h2 h3)
  rw [imin_eq]
  unfold fl
  omega

/-- For a negative dividend the smaller of two floor quotients is the one with the smaller divisor
`0 < C ≤ D`. -/
theorem imin_fl_of_neg {A C D : ℤ} (hA : A < 0) (hC : 0 < C) (hCD : C ≤ D) :
    imin (fl A C) (fl A D) = fl A C := by
  have hD : 0 < D := Int.lt_of_lt_of_le hC hCD
  have h1 : A / C ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg (Int.le_of_lt hA) hC
  have h2 : A / C * D ≤ A / C * C := Int.mul_le_mul_of_nonpos_left h1 hCD
  have h3 : A / C * C ≤ A := Int.ediv_mul_le A (Int.ne_of_gt hC)
  have h4 : A / C ≤ A / D := Int.le_ediv_of_mul_le hD (Int.le_trans h2 h3)
  rw [imin_eq]
  unfold fl
  omega

/-- For a nonnegative dividend the larger of two ceiling quotients is the one with the smaller
divisor `0 < C ≤ D`. -/
theorem imax_cl_of_nonneg {B C D : ℤ} (hB : 0 ≤ B) (hC : 0 < C) (hCD : C ≤ D) :
    imax (cl B C) (cl B D) = cl B C := by
  have hD : 0 < D := Int.lt_of_lt_of_le hC hCD
  have h1 : 0 ≤ (B + (C - 1)) / C := Int.ediv_nonneg (by omega) (Int.le_of_lt hC)
  have h2 : B ≤ (B + (C - 1)) / C * C := le_cl_mul B hC
  have h3 : (B + (C - 1)) / C * C ≤ (B + (C - 1)) / C * D := Int.mul_le_mul_of_nonneg_left hCD h1
  have h4 : (B + (D - 1)) / D ≤ (B + (C - 1)) / C := (Int.ediv_le_iff_le_mul hD).2 (by omega)
  rw [imax_eq]
  unfold cl
  omega

/-- For a negative dividend the larger of two ceiling quotients is the one with the larger divisor
`D ≥ C > 0`. -/
theorem imax_cl_of_neg {B C D : ℤ} (hB : B < 0) (hC : 0 < C) (hCD : C ≤ D) :
    imax (cl B C) (cl B D) = cl B D := by
  have hD : 0 < D := Int.lt_of_lt_of_le hC hCD
  have h1 : (B + (D - 1)) / D ≤ 0 := (Int.ediv_le_iff_le_mul hD).2 (by omega)
  have h2 : B ≤ (B + (D - 1)) / D * D := le_cl_mul B hD
  have h3 : (B + (D - 1)) / D * D ≤ (B + (D - 1)) / D * C := Int.mul_le_mul_of_nonpos_left h1 hCD
  have h4 : (B + (C - 1)) / C ≤ (B + (D - 1)) / D := (Int.ediv_le_iff_le_mul hC).2 (by omega)
  rw [imax_eq]
  unfold cl
  omega

/-- `qfl` is floor division of `m * 2^60` by `d`. -/
theorem qfl_eq (m d : ℕ) : qfl m d = fl (Int.ofNat m * ONE) (Int.ofNat d) := by rfl

/-- `qcl` is ceiling division of `m * 2^60` by `d`; at `d = 0` both sides are `0`. -/
theorem qcl_eq (m d : ℕ) : qcl m d = cl (Int.ofNat m * ONE) (Int.ofNat d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · unfold qcl cl
    rw [natDiv_eq_div]
    simp
  have h : ((m * ONEN + (d - 1) : ℕ) : ℤ) = Int.ofNat m * ONE + (Int.ofNat d - 1) := by
    simp only [ONE, ONEN, Int.ofNat_eq_natCast]
    omega
  unfold qcl cl
  rw [natDiv_eq_div, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Int.ofNat_eq_natCast, Int.natCast_ediv,
    h]
  rfl

/-- `nqfl (a + 1) d` is floor division of `-(a + 1) * 2^60` by `d`, for `d > 0`. -/
theorem nqfl_eq (a d : ℕ) (hd : 0 < d) :
    nqfl (a + 1) d = fl (Int.negSucc a * ONE) (Int.ofNat d) := by
  have hD : (0 : ℤ) < Int.ofNat d := by simp only [Int.ofNat_eq_natCast]; omega
  have h : Int.negSucc a * ONE = -((((a + 1) * ONEN : ℕ)) : ℤ) := by
    simp only [ONE, ONEN, Int.negSucc_eq]
    omega
  have h2 : ((((a + 1) * ONEN + (d - 1) : ℕ)) : ℤ) = (((a + 1) * ONEN : ℕ) : ℤ) +
      (Int.ofNat d - 1) := by
    simp only [Int.ofNat_eq_natCast]
    omega
  unfold nqfl fl
  rw [inegOfNat_eq, natDiv_eq_div, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Int.natCast_ediv, h2, h,
      neg_ediv_of_pos _ _ hD]
  rfl

/-- `nqcl (b + 1) d` is ceiling division of `-(b + 1) * 2^60` by `d`, for `d > 0`. -/
theorem nqcl_eq (b d : ℕ) (hd : 0 < d) :
    nqcl (b + 1) d = cl (Int.negSucc b * ONE) (Int.ofNat d) := by
  have hD : (0 : ℤ) < Int.ofNat d := by simp only [Int.ofNat_eq_natCast]; omega
  have h : Int.negSucc b * ONE = -((((b + 1) * ONEN : ℕ)) : ℤ) := by
    simp only [ONE, ONEN, Int.negSucc_eq]
    omega
  have h2 := neg_ediv_of_pos ((((b + 1) * ONEN : ℕ) : ℤ) - (Int.ofNat d - 1)) (Int.ofNat d) hD
  rw [show -((((b + 1) * ONEN : ℕ) : ℤ) - (Int.ofNat d - 1)) = -((((b + 1) * ONEN : ℕ)) : ℤ) +
      (Int.ofNat d - 1)
        by omega,
    show (((b + 1) * ONEN : ℕ) : ℤ) - (Int.ofNat d - 1) + (Int.ofNat d - 1) =
      (((b + 1) * ONEN : ℕ) : ℤ)
        by omega] at h2
  unfold nqcl cl
  rw [inegOfNat_eq, natDiv_eq_div, Nat.mul_eq, Int.natCast_ediv, h, h2]
  rfl

/-- The checker's quotient `FixedInterval.div` equals the four-quotient rule
`FixedInterval.div.reference`,
the first step of `FixedInterval.mem_div`. -/
private theorem FixedInterval.div_eq_reference (x y : FixedInterval) : FixedInterval.div x y =
    FixedInterval.div.reference x y := by
  obtain ⟨yl, yh⟩ := y
  rcases yl with (_ | c) | c <;> rcases yh with d | d <;> dsimp only [FixedInterval.div]
  rw [CAS.Numerics.Binary64Word.ble_eq_decide]
  by_cases hcd : c + 1 ≤ d
  · simp only [hcd, decide_true, Bool.cond_true]
    have hC : (0 : ℤ) < Int.ofNat (c + 1) := by simp only [Int.ofNat_eq_natCast]; omega
    have hCD : (Int.ofNat (c + 1) : ℤ) ≤ Int.ofNat d := by simp only [Int.ofNat_eq_natCast]; omega
    obtain ⟨xl, xh⟩ := x
    rcases xl with a | a <;> rcases xh with b | b <;> dsimp only [FixedInterval.div.reference]
    · rw [imin_fl_of_nonneg (by simp only [ONE, Int.ofNat_eq_natCast]; omega) hC hCD,
        imax_cl_of_nonneg (by simp only [ONE, Int.ofNat_eq_natCast]; omega) hC hCD,
        qfl_eq, qcl_eq _ _]
    · rw [imin_fl_of_nonneg (by simp only [ONE, Int.ofNat_eq_natCast]; omega) hC hCD,
        imax_cl_of_neg (by simp only [ONE, Int.negSucc_eq]; omega) hC hCD,
        qfl_eq, nqcl_eq _ _ (by omega)]
    · rw [imin_fl_of_neg (by simp only [ONE, Int.negSucc_eq]; omega) hC hCD,
        imax_cl_of_nonneg (by simp only [ONE, Int.ofNat_eq_natCast]; omega) hC hCD,
        nqfl_eq _ _ (Nat.succ_pos c), qcl_eq _ _]
    · rw [imin_fl_of_neg (by simp only [ONE, Int.negSucc_eq]; omega) hC hCD,
        imax_cl_of_neg (by simp only [ONE, Int.negSucc_eq]; omega) hC hCD,
        nqfl_eq _ _ (Nat.succ_pos c), nqcl_eq _ _ (by omega)]
  · simp only [hcd, decide_false, Bool.cond_false]

/-- `4ab ≤ (a + b)^2` for natural numbers, used to bound Newton's square-root iteration. -/
private theorem am_gm4 (a b : ℕ) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm k a]
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm k b]
    omega

/-- Newton's square-root iteration never overshoots: its result squared is at most `n`. -/
theorem fsqrt_iter_sq_le (n g : ℕ) : Nat.sqrt.iter n g * Nat.sqrt.iter n g ≤ n := by
  unfold Nat.sqrt.iter
  by_cases h : (g + n / g) / 2 < g
  · simp only [h, dite_eq_left]
    exact fsqrt_iter_sq_le n ((g + n / g) / 2)
  · simp only [h, dite_eq_right, not_false_eq_true]
    have hg : g ≤ n / g := by omega
    exact Nat.mul_le_of_le_div g g n hg
termination_by g

/-- Newton's square-root iteration started from a guess `g` with `n < (g + 1)^2` ends at `r` with
`n < (r + 1)^2`. -/
theorem fsqrt_lt_iter_succ_sq (n g : ℕ) (hn : n < (g + 1) * (g + 1)) :
    n < (Nat.sqrt.iter n g + 1) * (Nat.sqrt.iter n g + 1) := by
  unfold Nat.sqrt.iter
  by_cases h : (g + n / g) / 2 < g
  · simp only [h, dite_eq_left]
    have h0 : 0 < g := Nat.lt_of_le_of_lt (Nat.zero_le _) h
    have h1 : n < g * (n / g + 1) := Nat.lt_mul_div_succ n h0
    have h2 := am_gm4 g (n / g + 1)
    have h3 : g + (n / g + 1) ≤ 2 * ((g + n / g) / 2 + 1) := by omega
    have h4 := Nat.mul_self_le_mul_self h3
    have h5 : 2 * ((g + n / g) / 2 + 1) * (2 * ((g + n / g) / 2 + 1))
        = 4 * (((g + n / g) / 2 + 1) * ((g + n / g) / 2 + 1)) := by
      rw [Nat.mul_mul_mul_comm]
    exact fsqrt_lt_iter_succ_sq n ((g + n / g) / 2) (by omega)
  · simp only [h, dite_eq_right, not_false_eq_true]
    exact hn
termination_by g

/-- `fsqrt n` is the integer square root of `n`: its square is at most `n` and the square of its
successor exceeds `n`. -/
theorem fsqrt_spec (n : ℕ) : fsqrt n * fsqrt n ≤ n ∧ n < (fsqrt n + 1) * (fsqrt n + 1) := by
  unfold fsqrt
  rw [CAS.Numerics.Binary64Word.ble_eq_decide]
  by_cases h : n ≤ 1
  · simp only [h, decide_true, Bool.cond_true]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;> decide
  · simp only [h, decide_false, Bool.cond_false]
    refine ⟨fsqrt_iter_sq_le n _, fsqrt_lt_iter_succ_sq n _ ?_⟩
    change n < ((ONEN + n / ONEN) / 2 + 1) * ((ONEN + n / ONEN) / 2 + 1)
    have h1 : n < ONEN * (n / ONEN + 1) := Nat.lt_mul_div_succ n (by decide)
    have h2 := am_gm4 ONEN (n / ONEN + 1)
    have h3 : ONEN + (n / ONEN + 1) ≤ 2 * ((ONEN + n / ONEN) / 2 + 1) := by omega
    have h4 := Nat.mul_self_le_mul_self h3
    have h5 : 2 * ((ONEN + n / ONEN) / 2 + 1) * (2 * ((ONEN + n / ONEN) / 2 + 1))
        = 4 * (((ONEN + n / ONEN) / 2 + 1) * ((ONEN + n / ONEN) / 2 + 1)) := by
      rw [Nat.mul_mul_mul_comm]
    omega

/-- The integer square root is unique: two numbers `r`, `s` with `r^2 ≤ n < (r + 1)^2` and the same
for `s` are equal. -/
theorem nat_sqrt_unique {n r s : ℕ} (hr : r * r ≤ n ∧ n < (r + 1) * (r + 1))
    (hs : s * s ≤ n ∧ n < (s + 1) * (s + 1)) : r = s := by
  rcases Nat.lt_or_ge r s with h | h
  · have h1 : r + 1 ≤ s := h
    have := Nat.mul_self_le_mul_self h1
    omega
  · rcases Nat.lt_or_ge s r with h' | h'
    · have h1 : s + 1 ≤ r := h'
      have := Nat.mul_self_le_mul_self h1
      omega
    · omega

/-- `fsqrt` is `Nat.sqrt`. -/
theorem fsqrt_eq : fsqrt = Nat.sqrt := by
  funext n
  exact nat_sqrt_unique (fsqrt_spec n) ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩

/-- `FixedInterval.sqrt` in terms of `Nat.sqrt`, with the upper end rounded up unless `hi * 2^60` is
a perfect square. -/
theorem FixedInterval.sqrt_eq (x : FixedInterval) : FixedInterval.sqrt x =
    ⟨(Nat.sqrt (x.lo * ONE).toNat : ℤ),
     if Nat.sqrt (x.hi * ONE).toNat * Nat.sqrt (x.hi * ONE).toNat = (x.hi * ONE).toNat
     then (Nat.sqrt (x.hi * ONE).toNat : ℤ) else (Nat.sqrt (x.hi * ONE).toNat : ℤ) + 1⟩ := by
  unfold FixedInterval.sqrt
  rw [fsqrt_eq]

/-- Floor division as a real lower bound: `fl a d ≤ a / d` for `d > 0`. -/
theorem fl_le_div (a : ℤ) {d : ℤ} (hd : 0 < d) : ((fl a d : ℤ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast fl_mul_le a hd

/-- Ceiling division as a real upper bound: `a / d ≤ cl a d` for `d > 0`. -/
theorem div_le_cl (a : ℤ) {d : ℤ} (hd : 0 < d) : (a : ℝ) / (d : ℝ) ≤ ((cl a d : ℤ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast le_cl_mul a hd

/-- `shr a * 2^60 ≤ a` over the reals. -/
theorem shr_mul_le (a : ℤ) : ((shr a : ℤ) : ℝ) * 2 ^ 60 ≤ (a : ℝ) := by
  have h := fl_mul_le a ONE_pos
  unfold fl at h
  rw [shr_eq]
  rw [← ONE_eq]
  exact_mod_cast h

/-- `a ≤ shrUp a * 2^60` over the reals. -/
theorem le_shrUp_mul (a : ℤ) : (a : ℝ) ≤ ((shrUp a : ℤ) : ℝ) * 2 ^ 60 := by
  have e : shrUp a = cl a ONE := by
    rw [shrUp_eq]
    unfold cl ONEm1N ONE
    norm_num
  have h := le_cl_mul a ONE_pos
  rw [← e] at h
  rw [← ONE_eq]
  exact_mod_cast h

/-- A real number in an interval with positive lower end is positive. -/
theorem FixedInterval.pos_of_mem {x : ℝ} {I : FixedInterval} (hx : FixedInterval.mem x I)
    (h : 0 < I.lo) : 0 < x := by
  have h' : (0 : ℝ) < I.lo := by exact_mod_cast h
  have h2 : 0 * 2 ^ 60 < x * (2 : ℝ) ^ 60 := by linarith [hx.1]
  exact lt_of_mul_lt_mul_right h2 (by positivity)

/-- A real number in an interval with nonnegative lower end is nonnegative. -/
theorem FixedInterval.nonneg_of_mem {x : ℝ} {I : FixedInterval} (hx : FixedInterval.mem x I)
    (h : 0 ≤ I.lo) : 0 ≤ x := by
  have h' : (0 : ℝ) ≤ I.lo := by exact_mod_cast h
  have h2 : 0 * 2 ^ 60 ≤ x * (2 : ℝ) ^ 60 := by linarith [hx.1]
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- The point interval `[c, c]` contains `c / 2^60`. -/
theorem FixedInterval.mem_exact (c : ℤ) : FixedInterval.mem ((c : ℝ) / 2 ^ 60) ⟨c, c⟩ := by
  have h : (c : ℝ) / 2 ^ 60 * 2 ^ 60 = c := div_mul_cancel₀ _ (by positivity)
  change (c : ℝ) ≤ (c : ℝ) / 2 ^ 60 * 2 ^ 60 ∧ (c : ℝ) / 2 ^ 60 * 2 ^ 60 ≤ (c : ℝ)
  rw [h]
  exact ⟨le_rfl, le_rfl⟩

/-- The point interval `[0, 0]` contains `0`. -/
theorem FixedInterval.mem_zero : FixedInterval.mem 0 ⟨0, 0⟩ := by
  simpa using FixedInterval.mem_exact 0

/-- `FixedInterval.const q` contains the rational number `q`. -/
theorem FixedInterval.mem_const (q : ℚ) :
    FixedInterval.mem ((q : ℚ) : ℝ) (FixedInterval.const q) := by
  have hd : (0 : ℤ) < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have hq : ((q : ℚ) : ℝ) * 2 ^ 60 = ((q.num * ONE : ℤ) : ℝ) / ((q.den : ℤ) : ℝ) := by
    rw [Rat.cast_def, ← ONE_eq]
    push_cast
    ring
  unfold FixedInterval.mem FixedInterval.const
  dsimp only
  rw [hq]
  exact ⟨fl_le_div _ hd, div_le_cl _ hd⟩

/-- Soundness of the interval sum: `x ∈ I` and `y ∈ J` give `x + y ∈ FixedInterval.add I J`. -/
theorem FixedInterval.mem_add {x y : ℝ} {I J : FixedInterval} (hx : FixedInterval.mem x I)
    (hy : FixedInterval.mem y J) :
    FixedInterval.mem (x + y) (FixedInterval.add I J) := by
  rw [FixedInterval.add_eq]
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  unfold FixedInterval.mem
  push_cast
  constructor <;> linarith

/-- Soundness of the interval difference: `x ∈ I` and `y ∈ J` give
`x - y ∈ FixedInterval.sub I J`. -/
theorem FixedInterval.mem_sub {x y : ℝ} {I J : FixedInterval} (hx : FixedInterval.mem x I)
    (hy : FixedInterval.mem y J) :
    FixedInterval.mem (x - y) (FixedInterval.sub I J) := by
  rw [FixedInterval.sub_eq]
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  unfold FixedInterval.mem
  push_cast
  constructor <;> linarith

/-- Soundness of interval negation: `x ∈ I` gives `-x ∈ FixedInterval.neg I`. -/
theorem FixedInterval.mem_neg {x : ℝ} {I : FixedInterval} (hx : FixedInterval.mem x I) :
    FixedInterval.mem (-x) (FixedInterval.neg I) := by
  rw [FixedInterval.neg_eq]
  obtain ⟨h1, h2⟩ := hx
  unfold FixedInterval.mem
  push_cast
  constructor <;> linarith

/-- If `a ≤ s ≤ b`, then `s * t` is at least `min (a * t) (b * t)`, whatever the sign of `t`. -/
theorem min_mul_le {a b s : ℝ} (ha : a ≤ s) (hb : s ≤ b) (t : ℝ) : min (a * t) (b * t) ≤ s * t := by
  rcases le_total 0 t with ht | ht
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha ht)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb ht)

/-- If `a ≤ s ≤ b`, then `s * t` is at most `max (a * t) (b * t)`, whatever the sign of `t`. -/
theorem mul_le_max {a b s : ℝ} (ha : a ≤ s) (hb : s ≤ b) (t : ℝ) : s * t ≤ max (a * t) (b * t) := by
  rcases le_total 0 t with ht | ht
  · exact (mul_le_mul_of_nonneg_right hb ht).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right ha ht).trans (le_max_left _ _)

/-- Soundness of the interval product: `x ∈ I` and `y ∈ J` give `x * y ∈ FixedInterval.mul I J`.
The proof rewrites `FixedInterval.mul` to `FixedInterval.mul4` and bounds `x * y` between the
extreme products of the ends. -/
theorem FixedInterval.mem_mul {x y : ℝ} {I J : FixedInterval} (hx : FixedInterval.mem x I)
    (hy : FixedInterval.mem y J) :
    FixedInterval.mem (x * y) (FixedInterval.mul I J) := by
  rw [FixedInterval.mul_eq_mul4]
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have hp : (0 : ℝ) < 2 ^ 60 := by positivity
  have hlo : min (min ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi))
      (min ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi))
      ≤ (x * 2 ^ 60) * (y * 2 ^ 60) := by
    have hA := min_mul_le h1 h2 (y * 2 ^ 60)
    have hB : min ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi) ≤ (I.lo : ℝ) * (y * 2 ^ 60) := by
      have h := min_mul_le h3 h4 (I.lo : ℝ)
      simpa only [mul_comm] using h
    have hC : min ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi) ≤ (I.hi : ℝ) * (y * 2 ^ 60) := by
      have h := min_mul_le h3 h4 (I.hi : ℝ)
      simpa only [mul_comm] using h
    exact le_trans (min_le_min hB hC) hA
  have hhi : (x * 2 ^ 60) * (y * 2 ^ 60) ≤
      max (max ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi))
        (max ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi)) := by
    have hA := mul_le_max h1 h2 (y * 2 ^ 60)
    have hB : (I.lo : ℝ) * (y * 2 ^ 60) ≤ max ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi) := by
      have h := mul_le_max h3 h4 (I.lo : ℝ)
      simpa only [mul_comm] using h
    have hC : (I.hi : ℝ) * (y * 2 ^ 60) ≤ max ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi) := by
      have h := mul_le_max h3 h4 (I.hi : ℝ)
      simpa only [mul_comm] using h
    exact le_trans hA (max_le_max hB hC)
  unfold FixedInterval.mem FixedInterval.mul4
  dsimp only
  constructor
  · refine le_of_mul_le_mul_right ((shr_mul_le _).trans ?_) hp
    rw [imin_eq, imin_eq, imin_eq]
    push_cast
    linarith
  · refine le_of_mul_le_mul_right (le_trans ?_ (le_shrUp_mul _)) hp
    rw [imax_eq, imax_eq, imax_eq]
    push_cast
    linarith

/-- Soundness of the interval square: `x ∈ I` gives `x ^ 2 ∈ FixedInterval.sqr I`. -/
theorem FixedInterval.mem_sqr {x : ℝ} {I : FixedInterval} (hx : FixedInterval.mem x I) :
    FixedInterval.mem (x ^ 2) (FixedInterval.sqr I) := by
  obtain ⟨h1, h2⟩ := hx
  have hp : (0 : ℝ) < 2 ^ 60 := by positivity
  rw [FixedInterval.sqr_eq]
  unfold FixedInterval.mem
  split_ifs with hlo hhi
  · have ha : (0 : ℝ) ≤ I.lo := by exact_mod_cast hlo
    have hs : (0 : ℝ) ≤ x * 2 ^ 60 := ha.trans h1
    dsimp only
    constructor
    · refine le_of_mul_le_mul_right ((shr_mul_le _).trans ?_) hp
      push_cast
      linarith [mul_le_mul h1 h1 ha hs]
    · refine le_of_mul_le_mul_right (le_trans ?_ (le_shrUp_mul _)) hp
      push_cast
      linarith [mul_le_mul h2 h2 hs (hs.trans h2)]
  · have hb : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hhi
    have hs : x * 2 ^ 60 ≤ 0 := h2.trans hb
    dsimp only
    constructor
    · refine le_of_mul_le_mul_right ((shr_mul_le _).trans ?_) hp
      push_cast
      linarith [mul_le_mul (neg_le_neg h2) (neg_le_neg h2) (by linarith) (by linarith)]
    · refine le_of_mul_le_mul_right (le_trans ?_ (le_shrUp_mul _)) hp
      push_cast
      linarith [mul_le_mul (neg_le_neg h1) (neg_le_neg h1) (by linarith) (by linarith)]
  · dsimp only
    constructor
    · push_cast
      positivity
    · refine le_of_mul_le_mul_right (le_trans ?_ (le_shrUp_mul _)) hp
      rw [imax_eq]
      push_cast
      rcases le_total (x * 2 ^ 60) 0 with hs | hs
      · refine le_trans ?_ (le_max_left _ _)
        linarith [mul_le_mul (neg_le_neg h1) (neg_le_neg h1) (by linarith) (by linarith)]
      · refine le_trans ?_ (le_max_right _ _)
        linarith [mul_le_mul h2 h2 hs (hs.trans h2)]

/-- Soundness of the interval quotient: `x ∈ I`, `y ∈ J` and `0 < J.lo` give
`x / y ∈ FixedInterval.div I J`. -/
theorem FixedInterval.mem_div {x y : ℝ} {I J : FixedInterval} (hx : FixedInterval.mem x I)
    (hy : FixedInterval.mem y J) (hJ : 0 < J.lo) :
    FixedInterval.mem (x / y) (FixedInterval.div I J) := by
  rw [FixedInterval.div_eq_reference]
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have hp : (0 : ℝ) < 2 ^ 60 := by positivity
  have hc : (0 : ℝ) < J.lo := by exact_mod_cast hJ
  have ht : 0 < y * 2 ^ 60 := hc.trans_le h3
  have hd' : (0 : ℝ) < J.hi := ht.trans_le h4
  have hd : (0 : ℤ) < J.hi := by exact_mod_cast hd'
  have hy0 : 0 < y := lt_of_mul_lt_mul_right (by simpa using ht) hp.le
  have hxy : x / y * 2 ^ 60 = (x * 2 ^ 60) * 2 ^ 60 / (y * 2 ^ 60) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hy0.ne' ht.ne']
    ring
  have hsx : (I.lo : ℝ) * 2 ^ 60 ≤ x * 2 ^ 60 * 2 ^ 60 := mul_le_mul_of_nonneg_right h1 hp.le
  have hxs : x * 2 ^ 60 * 2 ^ 60 ≤ (I.hi : ℝ) * 2 ^ 60 := mul_le_mul_of_nonneg_right h2 hp.le
  unfold FixedInterval.mem FixedInterval.div.reference
  dsimp only
  rw [imin_eq, imax_eq, Int.cast_min, Int.cast_max, hxy]
  constructor
  · have e1 := fl_le_div (I.lo * ONE) hJ
    have e2 := fl_le_div (I.lo * ONE) hd
    push_cast at e1 e2
    rw [ONE_eq] at e1 e2
    rcases le_total 0 (I.lo : ℝ) with ha | ha
    · refine (min_le_right _ _).trans (e2.trans ?_)
      calc (I.lo : ℝ) * 2 ^ 60 / J.hi ≤ (I.lo : ℝ) * 2 ^ 60 / (y * 2 ^ 60) :=
            div_le_div_of_nonneg_left (mul_nonneg ha hp.le) ht h4
        _ ≤ x * 2 ^ 60 * 2 ^ 60 / (y * 2 ^ 60) := div_le_div_of_nonneg_right hsx ht.le
    · refine (min_le_left _ _).trans (e1.trans ?_)
      have hn : 0 ≤ -((I.lo : ℝ) * 2 ^ 60) := by nlinarith
      calc (I.lo : ℝ) * 2 ^ 60 / J.lo ≤ (I.lo : ℝ) * 2 ^ 60 / (y * 2 ^ 60) := by
            have h := div_le_div_of_nonneg_left hn hc h3
            rw [neg_div, neg_div] at h
            linarith
        _ ≤ x * 2 ^ 60 * 2 ^ 60 / (y * 2 ^ 60) := div_le_div_of_nonneg_right hsx ht.le
  · have e3 := div_le_cl (I.hi * ONE) hJ
    have e4 := div_le_cl (I.hi * ONE) hd
    push_cast at e3 e4
    rw [ONE_eq] at e3 e4
    have h5 : x * 2 ^ 60 * 2 ^ 60 / (y * 2 ^ 60) ≤ (I.hi : ℝ) * 2 ^ 60 / (y * 2 ^ 60) :=
      div_le_div_of_nonneg_right hxs ht.le
    rcases le_total 0 (I.hi : ℝ) with hb | hb
    · refine le_trans (h5.trans ?_) ((e3.trans (le_max_left _ _)))
      exact div_le_div_of_nonneg_left (mul_nonneg hb hp.le) hc h3
    · refine le_trans (h5.trans ?_) ((e4.trans (le_max_right _ _)))
      have hn : 0 ≤ -((I.hi : ℝ) * 2 ^ 60) := by nlinarith
      have h := div_le_div_of_nonneg_left hn ht h4
      rw [neg_div, neg_div] at h
      linarith

/-- Soundness of the interval square root: `x ∈ I` and `0 ≤ I.lo` give
`√x ∈ FixedInterval.sqrt I`. -/
theorem FixedInterval.mem_sqrt {x : ℝ} {I : FixedInterval} (hx : FixedInterval.mem x I)
    (hI : 0 ≤ I.lo) :
    FixedInterval.mem (Real.sqrt x) (FixedInterval.sqrt I) := by
  rw [FixedInterval.sqrt_eq]
  obtain ⟨h1, h2⟩ := hx
  have hp : (0 : ℝ) < 2 ^ 60 := by positivity
  have ha : (0 : ℝ) ≤ I.lo := by exact_mod_cast hI
  have hs : 0 ≤ x * 2 ^ 60 := ha.trans h1
  have hx0 : 0 ≤ x := le_of_mul_le_mul_right (by simpa using hs) hp
  have hIhi : 0 ≤ I.hi := by
    have h : (0 : ℝ) ≤ I.hi := hs.trans h2
    exact_mod_cast h
  have hA : (((I.lo * ONE).toNat : ℕ) : ℝ) = (I.lo : ℝ) * 2 ^ 60 := by
    rw [← ONE_eq]
    exact_mod_cast Int.toNat_of_nonneg (mul_nonneg hI ONE_pos.le)
  have hB : (((I.hi * ONE).toNat : ℕ) : ℝ) = (I.hi : ℝ) * 2 ^ 60 := by
    rw [← ONE_eq]
    exact_mod_cast Int.toNat_of_nonneg (mul_nonneg hIhi ONE_pos.le)
  have hxs : Real.sqrt x * 2 ^ 60 = Real.sqrt (x * 2 ^ 60 * 2 ^ 60) := by
    rw [show x * 2 ^ 60 * 2 ^ 60 = x * (2 ^ 60) ^ 2 by ring, Real.sqrt_mul hx0, Real.sqrt_sq hp.le]
  have hSB : x * 2 ^ 60 * 2 ^ 60 ≤ (((I.hi * ONE).toNat : ℕ) : ℝ) := by
    rw [hB]
    exact mul_le_mul_of_nonneg_right h2 hp.le
  unfold FixedInterval.mem
  dsimp only
  rw [hxs]
  constructor
  · have hr : ((Nat.sqrt (I.lo * ONE).toNat : ℕ) : ℝ) * ((Nat.sqrt (I.lo * ONE).toNat : ℕ) : ℝ)
        ≤ (I.lo : ℝ) * 2 ^ 60 := by
      rw [← hA]
      exact_mod_cast Nat.sqrt_le (I.lo * ONE).toNat
    push_cast
    calc ((Nat.sqrt (I.lo * ONE).toNat : ℕ) : ℝ)
        = Real.sqrt (((Nat.sqrt (I.lo * ONE).toNat : ℕ) : ℝ) *
          ((Nat.sqrt (I.lo * ONE).toNat : ℕ) : ℝ)) :=
          (Real.sqrt_mul_self (by positivity)).symm
      _ ≤ Real.sqrt (x * 2 ^ 60 * 2 ^ 60) :=
          Real.sqrt_le_sqrt (hr.trans (mul_le_mul_of_nonneg_right h1 hp.le))
  · split_ifs with hu
    · push_cast
      have hB' : (((I.hi * ONE).toNat : ℕ) : ℝ)
          = ((Nat.sqrt (I.hi * ONE).toNat : ℕ) : ℝ) * ((Nat.sqrt (I.hi * ONE).toNat : ℕ) : ℝ) := by
        exact_mod_cast hu.symm
      calc Real.sqrt (x * 2 ^ 60 * 2 ^ 60) ≤ Real.sqrt (((I.hi * ONE).toNat : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt hSB
        _ = ((Nat.sqrt (I.hi * ONE).toNat : ℕ) : ℝ) := by
            rw [hB', Real.sqrt_mul_self (by positivity)]
    · push_cast
      have hB' : (((I.hi * ONE).toNat : ℕ) : ℝ)
          ≤ (((Nat.sqrt (I.hi * ONE).toNat : ℕ) : ℝ) + 1) *
            (((Nat.sqrt (I.hi * ONE).toNat : ℕ) : ℝ) + 1) := by
        exact_mod_cast (Nat.lt_succ_sqrt (I.hi * ONE).toNat).le
      calc Real.sqrt (x * 2 ^ 60 * 2 ^ 60)
          ≤ Real.sqrt ((((Nat.sqrt (I.hi * ONE).toNat : ℕ) : ℝ) + 1) *
            (((Nat.sqrt (I.hi * ONE).toNat : ℕ) : ℝ) + 1)) :=
            Real.sqrt_le_sqrt (hSB.trans hB')
        _ = ((Nat.sqrt (I.hi * ONE).toNat : ℕ) : ℝ) + 1 := Real.sqrt_mul_self (by positivity)

/-- A number in `I` lies in the hull of `I` and any `J`. -/
theorem FixedInterval.mem_hull_left {x : ℝ} {I : FixedInterval} (hx : FixedInterval.mem x I)
    (J : FixedInterval) : FixedInterval.mem x (FixedInterval.hull I J) := by
  obtain ⟨h1, h2⟩ := hx
  unfold FixedInterval.mem FixedInterval.hull
  dsimp only
  rw [imin_eq, imax_eq, Int.cast_min, Int.cast_max]
  exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩

/-- A number in `J` lies in the hull of any `I` and `J`. -/
theorem FixedInterval.mem_hull_right {y : ℝ} (I : FixedInterval) {J : FixedInterval}
    (hy : FixedInterval.mem y J) : FixedInterval.mem y (FixedInterval.hull I J) := by
  obtain ⟨h1, h2⟩ := hy
  unfold FixedInterval.mem FixedInterval.hull
  dsimp only
  rw [imin_eq, imax_eq, Int.cast_min, Int.cast_max]
  exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩

/-- A number between `x ∈ I` and `y ∈ J` lies in the hull of `I` and `J`. -/
theorem FixedInterval.mem_hull_of_between {x y z : ℝ} {I J : FixedInterval}
    (hx : FixedInterval.mem x I) (hy : FixedInterval.mem y J)
    (h1 : min x y ≤ z) (h2 : z ≤ max x y) : FixedInterval.mem z (FixedInterval.hull I J) := by
  obtain ⟨ha, hb⟩ := hx
  obtain ⟨hc, hd⟩ := hy
  have hp : (0 : ℝ) < 2 ^ 60 := by positivity
  unfold FixedInterval.mem FixedInterval.hull
  dsimp only
  rw [imin_eq, imax_eq, Int.cast_min, Int.cast_max]
  constructor
  · rcases min_le_iff.mp h1 with h | h
    · exact (min_le_left _ _).trans (ha.trans (mul_le_mul_of_nonneg_right h hp.le))
    · exact (min_le_right _ _).trans (hc.trans (mul_le_mul_of_nonneg_right h hp.le))
  · rcases le_max_iff.mp h2 with h | h
    · exact le_trans (mul_le_mul_of_nonneg_right h hp.le) (hb.trans (le_max_left _ _))
    · exact le_trans (mul_le_mul_of_nonneg_right h hp.le) (hd.trans (le_max_right _ _))

end BoussinesqBlowup.Num
