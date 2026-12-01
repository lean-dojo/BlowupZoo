/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.SymLean.Numerics.TaylorRotation
import CAS.Numerics.Tactic

/-!
# The nodes of Section 7 that are not rational multiples of `π`

## Motivation

Section 7 of arXiv:2509.25116v3 works in `β` with `ρ = κ tan β`, `κ = 22`, and the compensation
matrix lives on `ρ ≤ R₀ = 32` (p. 65). The support boundary is `β = arctan (32/22)`, and a grid
that is uniform in `ρ` has the nodes `β = arctan (ρ/22)`. How does a kernel program get the
trigonometric basis at such nodes?

## The idea

At `β = arctan (a/b)` the cosine and the sine are `b/√(a² + b²)` and `a/√(a² + b²)`. One integer
square root gives them to one unit at any precision, and the rounded rotation powers give
`cos (k β)` and `sin (k β)` for the whole basis. Here this is done for the support boundary, at
`80` bits.

## Main results

* `supportAngle`: the angle `arctan (16/11)` of the support boundary `ρ = 32`.
* `tan_supportAngle`: `22 tan supportAngle = 32`.
* `supportAngle_trig` (one example): the integers `U`, `V` of `supportTrig` are within `1` of
  `2⁸⁰ cos supportAngle` and `2⁸⁰ sin supportAngle`.
* `supportAngle_rotation` (all `k ≤ 2⁸⁰/20`): the rounded rotation powers from this base are
  within `4 k` of `2⁸⁰ cos (k supportAngle)` and `2⁸⁰ sin (k supportAngle)`.
* `supportAngle_fraction_rotation` (one example, all `k ≤ 2¹²⁰/20`): the basis at the nodes
  `k supportAngle/12000` of the code's grid on the support, at `120` bits, within about `13.6 k`
  units.
* `halfAngle_taylor_rotation` (one example, all `k ≤ 2⁸⁰/20`): the basis at the multiples of
  an angle given as a fixed-point number, here `1/2`, from the Taylor base, within `166 k`
  units.
* `abs_compensationArgumentMid_sub_le`, `compensationArgumentMid_rotation` (one example, all
  `k ≤ 2¹²⁰/20`): the argument `(π/2)(22/32) tan β` of the compensation matrix at the middle
  node `β = supportAngle/2` of that grid, enclosed at `120` bits, and the basis at its
  multiples within `346711 k` units.

## Relations

The first two theorems are instances of `CAS.Numerics.abs_arctanTrig_sub_le` and
`CAS.Numerics.rotationIterate_arctan_approx`, which hold for every fraction, and the third of
`CAS.Numerics.rotationRows_arctan_fraction_approx`, which holds for every fraction of such an
angle. The nodes that are
rational multiples of `π` come from `CAS.Numerics.trigPi`. The evaluation of a table at all
angular nodes of one radial node is `CAS.Numerics.factorRow` with the error bound
`CAS.Numerics.abs_sub_factorRow_le`.

## What stays open

These are one node and one grid. A certificate family generates the square roots and the step
bases of its own grids and checks each in the same way. The arguments `(π/2)(κ/R₀) tan β` of the
compensation matrix have one instance here, at the middle node:
`CAS.Numerics.abs_halfPi_mul_tan_sub_le` encloses the argument from the values at `β`, and
`CAS.Numerics.rotationIterate_taylor_approx` takes the base from the fixed-point Taylor sums at
that enclosure. A family does this at each
of its nodes; when the Taylor base fails the test of its modulus, another fixed-point value of
the argument inside the enclosure is taken. On a
grid that is uniform in `ρ/R₀`, the second inner product of p. 65, these arguments are rational
multiples of `π` and need no such base.
-/

@[expose] public section

open CAS.Numerics

namespace NavierStokes.Nonuniqueness.Exact.Numerics

/-- The angle of the support boundary of the compensation matrix: `ρ = κ tan β = 32` with
`κ = 22` (v3, p. 65), so `β = arctan (16/11)`. -/
noncomputable def supportAngle : ℝ := Real.arctan (16 / 11)

/-- At the support angle the radius is `R₀ = 32`: `22 tan supportAngle = 32`. -/
theorem tan_supportAngle : 22 * Real.tan supportAngle = 32 := by
  rw [supportAngle, Real.tan_arctan]
  norm_num

/-- The floor of `2⁸² √377`, where `377 = 16² + 11²`. -/
def supportRoot : ℕ := 93892373898948824067401292

/-- Integers within `1` of `2⁸⁰ cos supportAngle` and `2⁸⁰ sin supportAngle`. -/
def supportTrig : ℕ × ℕ := arctanTrig 80 16 11 supportRoot

/-- **The trigonometric base at the support boundary** (one example). The two integers of
`supportTrig` are within `1` of `2⁸⁰ cos (arctan (16/11))` and `2⁸⁰ sin (arctan (16/11))`. The
kernel checks that `supportRoot` is the floor of `2⁸² √377` with two multiplications. -/
theorem supportAngle_trig :
    |(supportTrig.1 : ℝ) - 2 ^ 80 * Real.cos supportAngle| ≤ 1 ∧
      |(supportTrig.2 : ℝ) - 2 ^ 80 * Real.sin supportAngle| ≤ 1 := by
  have h := abs_arctanTrig_sub_le (p := 80) (a := 16) (b := 11) (r := supportRoot)
    (by norm_num) (by cega) (by cega)
  have e' : ((16 : ℕ) : ℝ) / ((11 : ℕ) : ℝ) = 16 / 11 := by norm_num
  rw [e'] at h
  exact h

/-- **The trigonometric basis at the support boundary** (all `k ≤ 2⁸⁰/20`). The `k`-th rounded
rotation power from the base `supportTrig`, with the bias `2⁸²` removed, is within `4 k` of
`2⁸⁰ cos (k supportAngle)` and `2⁸⁰ sin (k supportAngle)`. -/
theorem supportAngle_rotation {k : ℕ} (hk : 20 * k ≤ 2 ^ 80) :
    |((rotationIterate 80 (2 ^ 82) (supportTrig.1 + 2 ^ 82) (supportTrig.2 + 2 ^ 82) k).1 : ℝ) -
        (2 : ℝ) ^ 82 - 2 ^ 80 * Real.cos (k * supportAngle)| ≤ 4 * (k : ℝ) ∧
      |((rotationIterate 80 (2 ^ 82) (supportTrig.1 + 2 ^ 82) (supportTrig.2 + 2 ^ 82) k).2 : ℝ) -
        (2 : ℝ) ^ 82 - 2 ^ 80 * Real.sin (k * supportAngle)| ≤ 4 * (k : ℝ) := by
  have h := rotationIterate_arctan_approx (p := 80) (a := 16) (b := 11) (r := supportRoot)
    (by norm_num) (by cega) (by cega) hk
  have e : ((2 ^ (80 + 2) : ℕ) : ℝ) = (2 : ℝ) ^ 82 := by norm_num
  have e' : ((16 : ℕ) : ℝ) / ((11 : ℕ) : ℝ) = 16 / 11 := by norm_num
  rw [e, e'] at h
  exact ⟨h.1, h.2.1⟩

/-- The floor of `2¹²² √377`. -/
def supportRoot120 : ℕ := 103235756861386037285669440410610162390

/-- The biased base of the rounded rotation for the angle `supportAngle / 12000`, at `120` bits:
the integers nearest to `2¹²⁰ cos` and `2¹²⁰ sin` of that angle, plus the bias `2¹²²`. The numbers
come from `Computation/Exact/support_fraction_base.py`; the kernel checks them below. -/
def supportStep : ℕ × ℕ :=
  (6646139974595313112449003821903085194, 5317019263910485545734189306220204959)

/-- **The trigonometric basis on the grid of the support** (one example: the grid of `12000`
steps on `[0, arctan (16/11)]` of the code, all `k ≤ 2¹²⁰/20`). The `k`-th rounded rotation power
from the base `supportStep`, with the bias `2¹²²` removed, is within
`13 k + (9/4) · 3001 · k/12000` of `2¹²⁰ cos (k supportAngle/12000)` and
`2¹²⁰ sin (k supportAngle/12000)`. The kernel runs the `12000` steps once and compares the last
power with the base of `arctan (16/11)`: they differ by less than `3000` units. -/
theorem supportAngle_fraction_rotation {k : ℕ} (hk : 20 * k ≤ 2 ^ 120) :
    |((rotationIterate 120 (2 ^ 122) supportStep.1 supportStep.2 k).1 : ℝ) - (2 : ℝ) ^ 122 -
        2 ^ 120 * Real.cos (k * (supportAngle / 12000))| ≤
          13 * (k : ℝ) + 9 / 4 * (3000 + 1) * (k / 12000) ∧
      |((rotationIterate 120 (2 ^ 122) supportStep.1 supportStep.2 k).2 : ℝ) - (2 : ℝ) ^ 122 -
        2 ^ 120 * Real.sin (k * (supportAngle / 12000))| ≤
          13 * (k : ℝ) + 9 / 4 * (3000 + 1) * (k / 12000) := by
  have h := rotationRows_arctan_fraction_approx (p := 120) (b := 2 ^ 122) (U := supportStep.1)
    (V := supportStep.2) (N := 12000) (a := 16) (c := 11) (r := supportRoot120) (d := 3000)
    (w := 124) (by norm_num) (by cega) (by cega) (by cega)
    (by cega) (by norm_num) (by cega) (by norm_num) (by cega)
    (by cega) (by cega) (by cega) (by cega) hk
  have e : ((2 ^ 122 : ℕ) : ℝ) = (2 : ℝ) ^ 122 := by norm_num
  have e1 : ((16 : ℕ) : ℝ) / ((11 : ℕ) : ℝ) = 16 / 11 := by norm_num
  have e2 : ((12000 : ℕ) : ℝ) = 12000 := by norm_num
  have e3 : ((3000 : ℕ) : ℝ) = 3000 := by norm_num
  rw [e, e1, e2, e3] at h
  exact ⟨h.1, h.2.1⟩

/-- The biased Taylor base of the rounded rotation for the angle `1/2`, at `80` bits: the
fixed-point Taylor sums of degree `30` of cosine and sine at `1/2`, plus the bias `2⁸²`. The
kernel checks the two numbers below. -/
def halfAngleStep : ℕ × ℕ := (5896635496371341568622045, 5415293190659787850897713)

/-- **The basis at an angle given as a fixed-point number** (one example: the angle `1/2`,
which is not a node of the paper; all `k ≤ 2⁸⁰/20`). The `k`-th rounded rotation power from
the Taylor base `halfAngleStep`, with the bias `2⁸²` removed, is within `166 k` of
`2⁸⁰ cos (k/2)` and `2⁸⁰ sin (k/2)`. This is the route for the arguments of the compensation
matrix at nodes where they are not rational multiples of `π`: the kernel evaluates the two
Taylor sums and the modulus of the base. -/
theorem halfAngle_taylor_rotation {k : ℕ} (hk : 20 * k ≤ 2 ^ 80) :
    |((rotationIterate 80 (2 ^ 82) halfAngleStep.1 halfAngleStep.2 k).1 : ℝ) - (2 : ℝ) ^ 82 -
        2 ^ 80 * Real.cos (k * (1 / 2))| ≤ 166 * (k : ℝ) ∧
      |((rotationIterate 80 (2 ^ 82) halfAngleStep.1 halfAngleStep.2 k).2 : ℝ) - (2 : ℝ) ^ 82 -
        2 ^ 80 * Real.sin (k * (1 / 2))| ≤ 166 * (k : ℝ) := by
  obtain ⟨h1, h2, -, -⟩ := rotationIterate_taylor_approx (p := 80) (b := 2 ^ 82) (X := 2 ^ 79)
    (d := 30) (U := halfAngleStep.1) (V := halfAngleStep.2) (x := 1 / 2) (τ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by cega) (by cega) (by cega) (by cega)
    (by cega) (by cega) hk
  have e : ((2 ^ 82 : ℕ) : ℝ) = (2 : ℝ) ^ 82 := by norm_num
  rw [e] at h1 h2
  generalize hE : (2 * (((30 : ℕ) : ℝ) + 1) + 2 ^ 80 / ((30 + 1).factorial : ℝ) +
    2 ^ 80 * 0 + 5 : ℝ) = E at h1 h2
  have hE68 : E ≤ 68 := by
    rw [← hE]
    norm_num [Nat.factorial]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hprod := mul_nonneg (sub_nonneg.mpr hE68) hk0
  exact ⟨h1.trans (by nlinarith), h2.trans (by nlinarith)⟩

/-! ### The argument of the compensation matrix at a node -/

/-- The argument of the compensation matrix at the middle node of the grid on the support:
`(π/2)(κ/R₀) tan β` with `κ/R₀ = 22/32` (v3, p. 65) and `β = supportAngle/2`. By the
half-angle formula `tan (supportAngle/2) = (√377 - 11)/16`, so this is not a rational multiple
of `π`; that remark is not proved here and no theorem uses it. -/
noncomputable def compensationArgumentMid : ℝ :=
  Real.pi / 2 * (22 / 32) * Real.tan (supportAngle / 2)

/-- The rounded rotation power `6000` of `supportStep` without its bias: within `81377` of
`2¹²⁰ cos (supportAngle/2)`. -/
def midCos : ℕ := 1176396372956145397320720148543584847

/-- The same for the sine. -/
def midSin : ℕ := 618820360422966360920150987846726922

/-- A fixed-point value of `compensationArgumentMid` at `120` bits. -/
def midArgument : ℕ := 755097403335356134181774872895803046

/-- The biased Taylor base of the rounded rotation for the angle `midArgument / 2¹²⁰`: the
fixed-point Taylor sums of degree `40`, plus the bias `2¹²²`. -/
def midStep : ℕ × ℕ :=
  (6437371084964662143120009781512730145, 6032047261192635531625082883503337784)

/-- **The argument of the compensation matrix at the middle node** (one example).
`compensationArgumentMid` is within `154000 / 2¹²⁰` of `midArgument / 2¹²⁰`. The kernel runs
the `6000` rotation steps to the node, evaluates `piFixed 120` and compares two rational
bounds. -/
theorem abs_compensationArgumentMid_sub_le :
    |compensationArgumentMid - (midArgument : ℝ) / 2 ^ 120| ≤ 154000 / 2 ^ 120 := by
  have hrot := supportAngle_fraction_rotation (k := 6000) (by norm_num)
  have h1 : rotationIterate 120 (2 ^ 122) supportStep.1 supportStep.2 6000 =
      (midCos + 2 ^ 122, midSin + 2 ^ 122) := by cega
  rw [h1] at hrot
  dsimp only at hrot
  have hang : ((6000 : ℕ) : ℝ) * (supportAngle / 12000) = supportAngle / 2 := by
    push_cast
    ring
  rw [hang] at hrot
  obtain ⟨hc, hs⟩ := hrot
  have ec : ((midCos + 2 ^ 122 : ℕ) : ℝ) - (2 : ℝ) ^ 122 = (midCos : ℝ) := by norm_num
  have es : ((midSin + 2 ^ 122 : ℕ) : ℝ) - (2 : ℝ) ^ 122 = (midSin : ℝ) := by norm_num
  rw [ec] at hc
  rw [es] at hs
  have hcos : |(midCos : ℝ) - 2 ^ 120 * Real.cos (supportAngle / 2)| ≤ ((81377 : ℕ) : ℝ) :=
    hc.trans (by norm_num)
  have hsin : |(midSin : ℝ) - 2 ^ 120 * Real.sin (supportAngle / 2)| ≤ ((81377 : ℕ) : ℝ) :=
    hs.trans (by norm_num)
  have h := abs_halfPi_mul_tan_sub_le (p := 120) (a := 11) (q := 16) (C := midCos)
    (S := midSin) (e := 81377) (X := midArgument) (τ := 154000 / 2 ^ 120) hcos hsin
    (by cega) (by cega) (by norm_num) (by cega)
    (by cega) (by cega)
  have e1 : ((11 : ℕ) : ℝ) / ((16 : ℕ) : ℝ) = 22 / 32 := by norm_num
  have e2 : ((154000 / 2 ^ 120 : ℚ) : ℝ) = 154000 / 2 ^ 120 := by norm_num
  rw [e1, e2] at h
  exact h

/-- **The basis of the compensation matrix at the middle node** (one example, all
`k ≤ 2¹²⁰/20`). The `k`-th rounded rotation power from the Taylor base `midStep`, with the
bias `2¹²²` removed, is within `346711 k` of `2¹²⁰ cos (k x)` and `2¹²⁰ sin (k x)` for
`x = compensationArgumentMid`. So the whole route from the grid in `β` to the cosines of the
compensation matrix runs in the kernel at a node that is not a rational multiple of `π`. -/
theorem compensationArgumentMid_rotation {k : ℕ} (hk : 20 * k ≤ 2 ^ 120) :
    |((rotationIterate 120 (2 ^ 122) midStep.1 midStep.2 k).1 : ℝ) - (2 : ℝ) ^ 122 -
        2 ^ 120 * Real.cos (k * compensationArgumentMid)| ≤ 346711 * (k : ℝ) ∧
      |((rotationIterate 120 (2 ^ 122) midStep.1 midStep.2 k).2 : ℝ) - (2 : ℝ) ^ 122 -
        2 ^ 120 * Real.sin (k * compensationArgumentMid)| ≤ 346711 * (k : ℝ) := by
  have hx := abs_compensationArgumentMid_sub_le
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have hXle : (midArgument : ℝ) / 2 ^ 120 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (by cega : midArgument ≤ 2 ^ 120)
  have hXge : (154000 : ℝ) / 2 ^ 120 ≤ (midArgument : ℝ) / 2 ^ 120 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by cega : 154000 ≤ midArgument))
      (by positivity)
  have hτ : (154000 : ℝ) / 2 ^ 120 ≤ 1 := by norm_num
  have hx0 : 0 ≤ compensationArgumentMid := by linarith
  have hx3 : compensationArgumentMid ≤ 3 := by linarith
  obtain ⟨h1, h2, -, -⟩ := rotationIterate_taylor_approx (p := 120) (b := 2 ^ 122)
    (X := midArgument) (d := 40) (U := midStep.1) (V := midStep.2)
    (x := compensationArgumentMid) (τ := 154000 / 2 ^ 120) (by norm_num) (by norm_num)
    (by cega) hx hx0 hx3 (by cega) (by cega) (by cega)
    (by cega) (by cega) (by cega) hk
  have e : ((2 ^ 122 : ℕ) : ℝ) = (2 : ℝ) ^ 122 := by norm_num
  rw [e] at h1 h2
  generalize hE : (2 * (((40 : ℕ) : ℝ) + 1) + 2 ^ 120 / ((40 + 1).factorial : ℝ) +
    2 ^ 120 * (154000 / 2 ^ 120) + 5 : ℝ) = E at h1 h2
  have hE' : E ≤ 154088 := by
    rw [← hE]
    norm_num [Nat.factorial]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hprod := mul_nonneg (sub_nonneg.mpr hE') hk0
  exact ⟨h1.trans (by nlinarith), h2.trans (by nlinarith)⟩

end NavierStokes.Nonuniqueness.Exact.Numerics
