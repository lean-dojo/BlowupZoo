/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialModeData

/-!
# The rate classes of the ball modes

## Motivation

The remainder of the quadrature of an entry of the matrix (6.6) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 63) has a constant that depends on the rates `(l + α) / 32` of the two
modes: `2⁻⁶³` when they add up to at most `4`, against `2⁻⁴³` for all pairs. Which constant
does a given pair of modes have, as a number that a program can compute?

## The idea

A mode gets a class from its degree and the numerator of its root, by comparing integers: class
`0`, `1`, `2`, `3` when the rate is at most `2`, `3`, `4`, `5`, and class `4` otherwise (every
rate is at most `25/4`). A pair of classes gets the exponent of the constant of the smallest of
the five budgets `4`, `6`, `8`, `10`, `25/2` that covers the sum of the two bounds.

## Main results

Definitions only, for all degrees and numerators.

* `rateClass l n`: the class of a mode of degree `l` with root numerator `n` over `2 ^ 64`.
* `rateBound4 c`: four times the bound of the rate in class `c`: `8`, `12`, `16`, `20`, `25`.
* `rateExponent c c'`: the exponent `k` of the remainder constant `2 ^ (-k)` of two classes.
* `evenRateClass`, `oddRateClass`: the classes of the modes of the two sectors (one example).

## Relations

`Pairing/RateClass.lean` proves that the rate of a mode is at most the bound of its class.
`Ball/PairingTable.lean` has the entries of the November matrices with the constant of the
classes. The radial modes are level 8's `evenRadialMode`, `oddRadialMode`
(`Ball/RadialModeData.lean`).

## What stays open

Nothing here: these are programs. This module has no proofs, so that a certificate that
evaluates the classes does not depend on a proof.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Ball.Pairing

open NavierStokes.Nonuniqueness.Ball

/-- The rate class of a mode of degree `l` whose root is within `2 ^ (-64)` of `n / 2 ^ 64`:
`0`, `1`, `2`, `3` when `(l + (n + 1) / 2 ^ 64) / 32` is at most `2`, `3`, `4`, `5`, and `4`
otherwise. -/
def rateClass (l n : ℕ) : ℕ :=
  if l * 2 ^ 64 + n + 1 ≤ 2 * (32 * 2 ^ 64) then 0
  else if l * 2 ^ 64 + n + 1 ≤ 3 * (32 * 2 ^ 64) then 1
  else if l * 2 ^ 64 + n + 1 ≤ 4 * (32 * 2 ^ 64) then 2
  else if l * 2 ^ 64 + n + 1 ≤ 5 * (32 * 2 ^ 64) then 3
  else 4

/-- Four times the bound of the rate of a mode of class `c`: `8`, `12`, `16`, `20` for the
classes `0` to `3` and `25` for the last class. -/
def rateBound4 (c : ℕ) : ℕ :=
  if c = 0 then 8 else if c = 1 then 12 else if c = 2 then 16 else if c = 3 then 20 else 25

/-- The exponent `k` of the remainder constant `2 ^ (-k)` of a pair of modes of classes `c`,
`c'`: `63`, `59`, `54`, `49` when the bounds of the two rates add up to at most `4`, `6`, `8`,
`10`, and `43` otherwise. -/
def rateExponent (c c' : ℕ) : ℕ :=
  if rateBound4 c + rateBound4 c' ≤ 16 then 63
  else if rateBound4 c + rateBound4 c' ≤ 24 then 59
  else if rateBound4 c + rateBound4 c' ≤ 32 then 54
  else if rateBound4 c + rateBound4 c' ≤ 40 then 49
  else 43

/-- The rate class of the even mode `p`. -/
def evenRateClass (p : ℕ) : ℕ :=
  rateClass (evenRadialMode p).degree (evenRadialMode p).numerator

/-- The rate class of the odd mode `p`. -/
def oddRateClass (p : ℕ) : ℕ :=
  rateClass (oddRadialMode p).degree (oddRadialMode p).numerator

end NavierStokes.Nonuniqueness.Exact.Ball.Pairing
