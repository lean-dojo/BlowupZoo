/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import FloatLib.Numerics.Enclosure.Expression.BackendsProof

/-!
# The place of a line `tan β = I / q` in a uniform mesh, checked by FloatLib's evaluator

## Motivation

A certificate on the meridian plane works on the lines `tan β = I / q` and on a mesh in `β` of
step `π / (2N)`; for the November data `q = 5632`, `N = 1410` and `I ≤ 8192`. The place of a
line in the mesh is the number `arctan (I / q) · 2N / π`. The certificate stores a natural
number `ρ` with `ρ / 2^p` close to it. How does the kernel check that it is close?

## The idea

The place is the value of the expression `atan (I / q) * (2N) / (4 * atan 1)`. FloatLib's
evaluator of expressions encloses the value between two integers over `2^prec`, and its
soundness theorem says that the real number lies between them. The check compares the two
integers with `(ρ - 2) / 2^p` and `(ρ + 2) / 2^p` after multiplication by the two powers of
two. So a check that passes proves `|arctan (I / q) · 2N / π - ρ / 2^p| ≤ 2 / 2^p`, and the
check is a closed Boolean term that the kernel evaluates.

FloatLib reduces every argument of `atan` to a series argument of size at most `1/2`: it uses
`π/2 - atan (1/x)` above `1` and `π/4 + atan ((x - 1)/(x + 1))` between `1/2` and `1`. So the
arguments up to `8192 / 5632` need no other form of the expression.

## Main results

Staged for FloatLib (scope: all closed expressions, all precisions, degrees and bounds):

* `FloatLib.Numerics.Kernel.Q.cast_mk`: the real value of `Q.mk num den` is `num / den`.
* `FloatLib.Numerics.Interval.BinaryGrid.cast_scale`: the scale of a grid is `2 ^ precision`.
* `FloatLib.Numerics.Interval.BinaryGrid.dyadicTest` and `bounds_of_dyadicTest`: an interval
  of the grid lies between two dyadic numbers, by two comparisons of integers.
* `FloatLib.Numerics.Interval.Expr.dyadicCheck` and `Expr.bounds_of_dyadicCheck`: the value of
  a closed expression lies between two dyadic numbers, by one evaluation on the grid.

For the lines (scope: all `q`, `N`, `p`, `I`, `ρ`, all precisions and degrees):

* `lineExpr`, `eval_lineExpr`: the expression of the place and its real value.
* `lineCheck`, `abs_arctan_sub_le_of_lineCheck`: the check and the bound `2 / 2^p`.

## Relations

Uses `Interval.Expr.eval?` with `Interval.Backend.binaryGrid`, and the theorems
`Interval.Expr.containsReal_eval?`, `Interval.Backend.binaryGrid_sound` and
`Interval.BinaryGrid.containsReal_iff` of FloatLib. FloatLib's `Expr.check` tests one side of
an inequality against zero and subdivides a box, and its `Expr.gridEnclosure?` returns rational
ends; `Expr.dyadicCheck` is the test of both sides of a closed expression from one evaluation.
The denominator of `lineExpr` is FloatLib's `piExpr`, written out. The user is the certificate
of the bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) inside the ball:
`../../ExactCert/Strain/InnerLines.lean` checks the lines of its bands with
`CAS.Numerics.natAll`, band by band, and `November.Strain.place_of_lineCheck` reads the bound.

## What stays open

The tolerance `2` is fixed in `lineCheck`; `Expr.dyadicCheck` takes any two bounds. The width
of the enclosure, estimated in the docstring of `lineCheck`, is not measured.
-/

@[expose] public section

/-! ### Staged for FloatLib: a closed expression between two dyadic numbers -/

namespace FloatLib.Numerics.Kernel.Q

/-- The real value of the kernel fraction `Q.mk num den` is `num / den`, for every numerator and
every denominator; for `den = 0` both sides are zero. It is `Q.mk_eq` and the rules of the
casts. -/
theorem cast_mk (num : ℤ) (den : ℕ) : ((mk num den : ℚ) : ℝ) = (num : ℝ) / (den : ℝ) := by
  rw [mk_eq, Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]

end FloatLib.Numerics.Kernel.Q

namespace FloatLib.Numerics.Interval

namespace BinaryGrid

/-- The scale of the grid with `precision` fractional bits is `2 ^ precision`, as a real
number. It is `scale_eq_pow` under the cast. -/
theorem cast_scale (precision : ℕ) : ((scale precision : ℤ) : ℝ) = 2 ^ precision := by
  -- the tree has this step for a literal exponent
  -- (NavierStokes/Nonuniqueness/Profile/FiniteRank/EvenMass/Final.lean)
  rw [scale_eq_pow]
  norm_num

/-- The test that an interval `J` of the grid with `prec` fractional bits lies between the
dyadic numbers `lo / 2 ^ p` and `hi / 2 ^ p`. It is two comparisons of integers, each side
multiplied by the scale of the other grid, so no condition relates `p` and `prec`. The body
uses the kernel functions of `Kernel.Z` and core's `Int.ble'`. -/
def dyadicTest (prec p : ℕ) (lo hi : ℤ) (J : Interval Int) : Bool :=
  Bool.and (Int.ble' (Kernel.Z.mul lo (scale prec)) (Kernel.Z.mul J.lo (scale p)))
    (Int.ble' (Kernel.Z.mul J.hi (scale p)) (Kernel.Z.mul hi (scale prec)))

/-- An interval of the grid that passes `dyadicTest` has its two ends between `lo / 2 ^ p` and
`hi / 2 ^ p`. The two comparisons of integers are read in the reals and divided by the product
of the two scales. -/
theorem bounds_of_dyadicTest {prec p : ℕ} {lo hi : ℤ} {J : Interval Int}
    (h : dyadicTest prec p lo hi J = true) :
    (lo : ℝ) / 2 ^ p ≤ value prec J.lo ∧ value prec J.hi ≤ (hi : ℝ) / 2 ^ p := by
  -- `h` becomes `lo * scale prec ≤ J.lo * scale p ∧ J.hi * scale p ≤ hi * scale prec`
  simp only [dyadicTest, Bool.and_eq_true, Kernel.Z.ble'_iff, Kernel.Z.mul_eq] at h
  obtain ⟨h₁, h₂⟩ := h
  have hp : (0 : ℝ) < ((scale p : ℤ) : ℝ) := Int.cast_pos.2 (scale_pos p)
  have hg : (0 : ℝ) < ((scale prec : ℤ) : ℝ) := Int.cast_pos.2 (scale_pos prec)
  have h₁' : (lo : ℝ) * ((scale prec : ℤ) : ℝ) ≤ (J.lo : ℝ) * ((scale p : ℤ) : ℝ) := by
    exact_mod_cast h₁
  have h₂' : (J.hi : ℝ) * ((scale p : ℤ) : ℝ) ≤ (hi : ℝ) * ((scale prec : ℤ) : ℝ) := by
    exact_mod_cast h₂
  -- the rewrite turns both `2 ^ p` of the goal into the cast of `scale p`
  rw [← cast_scale p]
  unfold value
  exact ⟨(div_le_div_iff₀ hp hg).2 h₁', (div_le_div_iff₀ hg hp).2 h₂'⟩

end BinaryGrid

/-- The check that the value of a closed expression lies between `lo / 2 ^ p` and
`hi / 2 ^ p`: the expression is evaluated once on the binary grid with `prec` fractional bits
and elementary functions of the given `degree`, and the enclosure is tested by
`BinaryGrid.dyadicTest`. An expression with a variable, or with an operation that rejects its
input, fails the check. -/
def Expr.dyadicCheck (e : Expr) (prec degree p : ℕ) (lo hi : ℤ) : Bool :=
  Option.casesOn (motive := fun _ ↦ Bool)
    (e.eval? (Backend.binaryGrid { precision := prec, degree := degree }) (fun _ ↦ none))
    false (fun J ↦ BinaryGrid.dyadicTest prec p lo hi J)

/-- **A closed expression between two dyadic numbers.** If `Expr.dyadicCheck` passes, the real
value of the expression is at least `lo / 2 ^ p` and at most `hi / 2 ^ p`, whatever the
precision and the degree. The evaluation returned an enclosure, which contains the value by
`Expr.containsReal_eval?`, and the enclosure passed `BinaryGrid.dyadicTest`. -/
theorem Expr.bounds_of_dyadicCheck {e : Expr} {prec degree p : ℕ} {lo hi : ℤ}
    (h : e.dyadicCheck prec degree p lo hi = true) :
    (lo : ℝ) / 2 ^ p ≤ e.eval (fun _ ↦ 0) ∧ e.eval (fun _ ↦ 0) ≤ (hi : ℝ) / 2 ^ p := by
  unfold Expr.dyadicCheck at h
  cases hJ : e.eval? (Backend.binaryGrid { precision := prec, degree := degree })
      (fun _ ↦ none) with
  | none =>
    -- the pattern of FloatLib's `Expr.checkBoxZero_of_checkBox` (Expression/Check.lean)
    rw [hJ] at h
    exact absurd h Bool.false_ne_true
  | some J =>
    rw [hJ] at h
    -- `h` is `Option.casesOn (some J) false _ = true`, which is this by reduction
    have hw : BinaryGrid.dyadicTest prec p lo hi J = true := h
    obtain ⟨h₁, h₂⟩ := BinaryGrid.bounds_of_dyadicTest hw
    -- as FloatLib's own `contains_of_eval?` (…/Transcendentals/Recommended/Proof.lean)
    have hc := Expr.containsReal_eval? e
      (Backend.binaryGrid_sound { precision := prec, degree := degree })
      (env := fun _ ↦ none) (values := fun _ ↦ 0) (by simp) hJ
    -- `(Backend.binaryGrid _).decode` unifies with `BinaryGrid.decode prec` (by `rfl`).
    obtain ⟨h₃, h₄⟩ := (BinaryGrid.containsReal_iff prec J _).1 hc
    exact ⟨h₁.trans h₃, h₄.trans h₂⟩

end FloatLib.Numerics.Interval

/-! ### The place of a line -/

namespace NavierStokes.Nonuniqueness.Exact.Compensation

open FloatLib.Numerics

/-- The place of the line `tan β = I / q` in the mesh of step `π / (2N)`, as an expression of
FloatLib: `atan (I / q) * (2N) / (4 * atan 1)`. The two fractions are built with `Kernel.Q.mk`,
as FloatLib's enclosures build theirs, and `π` is `4 * atan 1`, as in FloatLib's `piExpr`. -/
def lineExpr (q N I : ℕ) : Interval.Expr :=
  .binary .div
    (.binary .mul (.unary .atan (.const (Kernel.Q.mk (I : ℤ) q)))
      (.const (Kernel.Q.mk ((2 * N : ℕ) : ℤ) 1)))
    (.binary .mul (.const 4) (.unary .atan (.const 1)))

/-- The expression of the place denotes `arctan (I / q) · 2N / π`, for all `q`, `N`, `I`; for
`q = 0` both sides are zero. The constants are read by `Kernel.Q.cast_mk` and the denominator
is `π` by `Real.arctan_one`. -/
theorem eval_lineExpr (q N I : ℕ) (env : ℕ → ℝ) :
    (lineExpr q N I).eval env = Real.arctan ((I : ℝ) / q) * (2 * N) / Real.pi := by
  have h₁ : ((Kernel.Q.mk (I : ℤ) q : ℚ) : ℝ) = (I : ℝ) / q := by
    rw [Kernel.Q.cast_mk, Int.cast_natCast]
  have h₂ : ((Kernel.Q.mk ((2 * N : ℕ) : ℤ) 1 : ℚ) : ℝ) = 2 * (N : ℝ) := by
    rw [Kernel.Q.cast_mk]
    push_cast  -- leaves `2 * ↑N / 1 = 2 * ↑N`
    ring
  have h₃ : ((4 : ℚ) : ℝ) * Real.arctan ((1 : ℚ) : ℝ) = Real.pi := by
    push_cast  -- leaves `4 * Real.arctan 1 = Real.pi`
    rw [Real.arctan_one]
    ring
  -- the unfolding of FloatLib's `eval_powerExpr` (…/Recommended/Proof.lean)
  simp only [lineExpr, Interval.Expr.eval, Interval.UnaryOp.eval, Interval.BinaryOp.eval]
  -- the goal is now
  -- `arctan ↑(Q.mk ↑I q) * ↑(Q.mk ↑(2 * N) 1) / (↑4 * arctan ↑1) = arctan (↑I / ↑q) * … / π`
  rw [h₁, h₂, h₃]

/-- The check of the place of a line: the value of `lineExpr q N I` lies between
`(ρ - 2) / 2 ^ p` and `(ρ + 2) / 2 ^ p`, by `Expr.dyadicCheck`. In the use `q = 5632`,
`N = 1410`, `p = 64`.

The grid has `prec = p + 32` fractional bits by default. By the formulas of `BinaryGrid.mul`,
`BinaryGrid.div?` and `atanBounds` the enclosure is at most about `5 N` steps of the grid wide:
the two ends of `I / q` and the rounding of `atan` give about `3.7` steps, the product with
`2N` multiplies them, and the division by the enclosure of `π`, which is `8` steps wide, adds
about `2.5 N`. This is not measured. A hint `ρ` that is the nearest integer passes when the
width is at most `1.5 · 2 ^ (-p)`, so `N = 1410` needs `13` more bits than `p`, and `32` leave
room for every `N` below `2 ^ 29`.

The degree is `prec / 2` by default. FloatLib's series for `atan` runs at an argument of size at
most `1/2` and keeps `degree + 1` terms. Its remainder `atanRadius` is at most
`(2/3) 4 ^ (-(degree + 1))`, which is at most `2 ^ (-prec) / 3` for this degree. Machin's
enclosure of `π / 4` has the width at most `1 / (12 · 25 ^ degree)`
(`Enclosure.piQuarter_width_le` of FloatLib). -/
def lineCheck (q N p I ρ : ℕ) (prec : ℕ := p + 32) (degree : ℕ := prec / 2) : Bool :=
  (lineExpr q N I).dyadicCheck prec degree p (Kernel.Z.sub (ρ : ℤ) 2) (Kernel.Z.add (ρ : ℤ) 2)

/-- **The place of a line from its check.** If `lineCheck q N p I ρ` passes, at any precision
and degree, then `arctan (I / q) · 2N / π` is within `2 / 2 ^ p` of `ρ / 2 ^ p`. No condition
on `q` or `N` is needed. The proof is `Expr.bounds_of_dyadicCheck` at the expression of the
place, whose value is `eval_lineExpr`. -/
theorem abs_arctan_sub_le_of_lineCheck {q N p I ρ prec degree : ℕ}
    (h : lineCheck q N p I ρ prec degree = true) :
    |Real.arctan ((I : ℝ) / q) * (2 * N) / Real.pi - (ρ : ℝ) / 2 ^ p| ≤ 2 / 2 ^ p := by
  have h' : (lineExpr q N I).dyadicCheck prec degree p (Kernel.Z.sub (ρ : ℤ) 2)
      (Kernel.Z.add (ρ : ℤ) 2) = true := h
  obtain ⟨h₁, h₂⟩ := Interval.Expr.bounds_of_dyadicCheck h'
  -- `simp` closes both, by `Int.cast_sub`, `Int.cast_add`, `Int.cast_natCast` and `Int.cast_ofNat`
  have e₁ : ((Kernel.Z.sub (ρ : ℤ) 2 : ℤ) : ℝ) = (ρ : ℝ) - 2 := by simp [Kernel.Z.sub_eq]
  have e₂ : ((Kernel.Z.add (ρ : ℤ) 2 : ℤ) : ℝ) = (ρ : ℝ) + 2 := by simp [Kernel.Z.add_eq]
  -- `h₁ : ↑ρ / 2 ^ p - 2 / 2 ^ p ≤ A` and `h₂ : A ≤ ↑ρ / 2 ^ p + 2 / 2 ^ p` after the rewrites
  rw [eval_lineExpr, e₁, sub_div] at h₁
  rw [eval_lineExpr, e₂, add_div] at h₂
  rw [abs_le]
  constructor <;> linarith

end NavierStokes.Nonuniqueness.Exact.Compensation
