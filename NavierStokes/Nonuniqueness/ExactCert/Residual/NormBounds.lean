/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.NormSums
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Binomials
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RadRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.PolRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.SwRows
public import NavierStokes.Nonuniqueness.ExactCert.Residual.PrRows

/-!
# The bounds of the norms of the factor tables of the November profile

## Motivation

The chain from the row checks to the energy needs a bound of the `ℓ¹` norm of each factor table of
the stored rows, and of the factor tables of small arrays. Which numbers are these for the November
profile?

## The idea

The norm of a factor table is a weighted sum of the absolute data slots (`normNumerator`), and the
bound for small arrays is a product of two weight sums (`normDelta`). The angular weights are the
numerators `profileRadNum` and `profilePolNum` of the angular norms over `2^1400`, computed from the
central binomial coefficients. `normBound` and `deltaBound` are the exact values, computed outside
Lean with integers and rounded up to 30 significant bits; the kernel checks them in `Residual.Norms`
and `Residual.Deltas`.

## Main results

All for one example, the November profile with 700 radial and 350 angular modes.

* `profileRadNum`, `profilePolNum`, `profileRadNum_spec`, `profilePolNum_spec`: the angular
  numerators.
* `normBound`, `deltaBound`: the stored bounds.

## Relations

The sums are `normNumerator` and `normDelta` of `Residual.NormSums`. Level 8 has `refinedNormBound`
and `refinedDeltaBound` (`Profile/RefinedResidualProgram.lean`).

## What stays open

Nothing is proved about the bounds here; the checks are in their own modules.

Written by `Computation/Exact/generate-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig

/-- The numerator of the radial angular norm of the index `l` over `2^1400`. -/
def profileRadNum (l : ℕ) : ℕ := radialAngularNumeratorOf 1408 binomLit 350 l

/-- The radial angular norm of every index `l < 350` is `profileRadNum l` over `2^1400`. -/
theorem profileRadNum_spec : ∀ l < 350,
    radialAngularNorm 350 l = (profileRadNum l : ℝ) / 2 ^ (4 * 350) :=
  fun _ hl ↦ radialAngularNorm_eq_of binomLit_spec (by norm_num) hl

/-- The numerator of the polar angular norm of the index `l` over `2^1400`. -/
def profilePolNum (l : ℕ) : ℕ := polarAngularNumeratorOf 1408 binomLit 350 l

/-- The polar angular norm of every index `l < 350` is `profilePolNum l` over `2^1400`. -/
theorem profilePolNum_spec : ∀ l < 350,
    polarAngularNorm 350 l = (profilePolNum l : ℝ) / 2 ^ (4 * 350) :=
  fun _ hl ↦ polarAngularNorm_eq_of binomLit_spec (by norm_num) hl

/-- The stored bounds of the norm numerators of the 26 factors. -/
def normBound (t : ℕ) : ℕ :=
  List.getD
    [Nat.shiftLeft 687415313 1498, Nat.shiftLeft 1041804279 1501, Nat.shiftLeft 551692295 1507,
     Nat.shiftLeft 625910728 1502, Nat.shiftLeft 1041804279 1501, Nat.shiftLeft 709036076 1506,
     Nat.shiftLeft 679959088 1511, Nat.shiftLeft 850291923 1516, Nat.shiftLeft 923129619 1496,
     Nat.shiftLeft 593282461 1501, Nat.shiftLeft 861684291 1506, Nat.shiftLeft 673143829 1500,
     Nat.shiftLeft 690654529 1505, Nat.shiftLeft 587870427 1510, Nat.shiftLeft 659964601 1515,
     Nat.shiftLeft 861069752 95, Nat.shiftLeft 924581606 97, Nat.shiftLeft 862153767 101,
     Nat.shiftLeft 996197452 97, Nat.shiftLeft 996197452 97, Nat.shiftLeft 1070226327 100,
     Nat.shiftLeft 947076217 105, Nat.shiftLeft 659886885 111, Nat.shiftLeft 922555292 98,
     Nat.shiftLeft 793090770 102, Nat.shiftLeft 586096788 101] t 0

/-- The stored bounds of the products of the weight sums of the 26 factors. -/
def deltaBound (t : ℕ) : ℕ :=
  List.getD
    [Nat.shiftLeft 1003520000 1388, Nat.shiftLeft 686000000 1398, Nat.shiftLeft 625260098 1408,
     Nat.shiftLeft 687960000 1397, Nat.shiftLeft 686000000 1398, Nat.shiftLeft 940570313 1406,
     Nat.shiftLeft 858515351 1415, Nat.shiftLeft 881569389 1424, Nat.shiftLeft 878430684 1396,
     Nat.shiftLeft 601347568 1406, Nat.shiftLeft 548885978 1416, Nat.shiftLeft 801518404 1405,
     Nat.shiftLeft 548695704 1415, Nat.shiftLeft 563363554 1424, Nat.shiftLeft 617020983 1433,
     245000, 171500000, Nat.shiftLeft 625260098 8, 85750000, 85750000, Nat.shiftLeft 937890625 6,
     Nat.shiftLeft 854846482 15, Nat.shiftLeft 876549779 24, 245000, 171500000, 85505000] t 0

end NavierStokes.Nonuniqueness.Exact.Residual
