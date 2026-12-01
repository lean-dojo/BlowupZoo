/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NormSums
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Binomials
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenRadRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPolRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenSwRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPrRows

/-!
# The bounds of the norms of the factor tables of the November eigenfunction

## Motivation

The chain from the row checks to the residual of the eigenpair needs a bound of the `ℓ¹` norm of
each of the 29 factor tables of the stored rows of the eigenfunction, and of the factor tables of
arrays with small entries. Which numbers are these for the November eigenfunction?

## The idea

The norm of a factor table is at most a weighted sum of the absolute data slots
(`eigenNormNumerator`), and the bound for arrays with small entries is a product of two sums of
weights (`eigenNormDelta`). The angular weights are the numerators `eigenAngNum e l` of the weighted
angular norms over `2^600`, computed from the central binomial coefficients of the certificate of
(4.65). `eigenNormBound` and `eigenDeltaBound` are the exact values, computed outside Lean with
integers and rounded up to 30 significant bits; the kernel checks them in `EigenResidual.Norms` and
`EigenResidual.Deltas`.

## Main results

All for one example, the November eigenfunction with 300 radial and 150 angular modes.

* `eigenAngNum`, `eigenAngNum_spec`: the angular numerators.
* `eigenNormBound`, `eigenDeltaBound`: the stored bounds.

## Relations

The sums are `eigenNormNumerator` and `eigenNormDelta` of `EigenResidual.NormSums`, and the
numerators are `oddAngularNumeratorOf` with `oddAngularNorm_eq_of`. The table of central binomial
coefficients is `binomLit` with `binomLit_spec` (`ExactCert/Residual/Binomials.lean`). The
certificate of (4.65) has `normBound` and `deltaBound` (`ExactCert/Residual/NormBounds.lean`).

## What stays open

Nothing is proved about the bounds here; the checks are in their own modules.

Written by `Computation/Exact/generate-eigen-residual.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis CAS.Numerics CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.Residual

/-- The numerator of the weighted angular norm `oddAngularNorm 150 e l` over `2^600`, from the table
`binomLit` of central binomial coefficients. -/
def eigenAngNum (e l : ℕ) : ℕ := oddAngularNumeratorOf 1408 binomLit 150 e l

/-- For every exponent `e` and every index `l < 150`, the weighted angular norm
`oddAngularNorm 150 e l` is `eigenAngNum e l` over `2^600`. -/
theorem eigenAngNum_spec : ∀ e, ∀ l < 150,
    oddAngularNorm 150 e l = (eigenAngNum e l : ℝ) / 2 ^ (4 * 150) :=
  fun _ _ hl ↦ oddAngularNorm_eq_of binomLit_spec (by norm_num) hl

/-- The stored bounds of the norm numerators of the 29 factors. -/
def eigenNormBound (t : ℕ) : ℕ :=
  List.getD
    [Nat.shiftLeft 748526422 689, Nat.shiftLeft 586561947 694, Nat.shiftLeft 803643473 699,
     Nat.shiftLeft 774689090 693, Nat.shiftLeft 586561947 694, Nat.shiftLeft 686337809 698,
     Nat.shiftLeft 627951155 703, Nat.shiftLeft 765822680 708, Nat.shiftLeft 561014402 688,
     Nat.shiftLeft 696496845 693, Nat.shiftLeft 638824320 699, Nat.shiftLeft 590731513 692,
     Nat.shiftLeft 804923325 697, Nat.shiftLeft 712350579 702, Nat.shiftLeft 841229094 707,
     Nat.shiftLeft 634274780 82, Nat.shiftLeft 967524364 86, Nat.shiftLeft 782201553 92,
     Nat.shiftLeft 561441293 87, Nat.shiftLeft 561441293 87, Nat.shiftLeft 1015312980 91,
     Nat.shiftLeft 791040970 97, Nat.shiftLeft 766277196 103, Nat.shiftLeft 586561947 694,
     Nat.shiftLeft 696496845 693, Nat.shiftLeft 967524364 86, Nat.shiftLeft 844435292 89,
     Nat.shiftLeft 789839151 94, Nat.shiftLeft 890068940 93] t 0

/-- The stored bounds of the products of the weight sums of the 29 factors. -/
def eigenDeltaBound (t : ℕ) : ℕ :=
  List.getD
    [Nat.shiftLeft 737280000 586, Nat.shiftLeft 866880000 594, Nat.shiftLeft 678378750 603,
     Nat.shiftLeft 551881905 593, Nat.shiftLeft 866880000 594, Nat.shiftLeft 648892397 601,
     Nat.shiftLeft 797611788 608, Nat.shiftLeft 596031169 616, Nat.shiftLeft 553721512 593,
     Nat.shiftLeft 653218346 601, Nat.shiftLeft 1025756933 609, Nat.shiftLeft 680628725 600,
     Nat.shiftLeft 802929200 608, Nat.shiftLeft 600004710 616, Nat.shiftLeft 995661706 623, 45000,
     13545000, Nat.shiftLeft 678378750 3, 6795000, 6795000, Nat.shiftLeft 1022647500 1,
     Nat.shiftLeft 801606504 9, Nat.shiftLeft 706877621 17, Nat.shiftLeft 866880000 594,
     Nat.shiftLeft 653218346 601, 13545000, 45000, 13545000, 6750000] t 0

end NavierStokes.Nonuniqueness.Exact.EigenResidual
