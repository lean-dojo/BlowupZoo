/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Values
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValuesBalls

/-!
# Balls of the third-jet source sums

The ball mirrors of `ThirdSource.value` and `ThirdSource.sourceSumInterval` at precision `P`:
the checked product entry is read from its slot block and decoded as a pair of natural numbers
(`valueBall_encloses`, `sourceSumBalls_encloses`). `sourceRangeBallCheck P i` tests the
third-source range of the midpoint `i` from the balls, and `fastSourceRangeCheck` the same with
the entries read from slot blocks selected once per block of midpoints.
-/

@[expose] public section

open CAS.Numerics CAS.Continuum
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource

private theorem product_lookup {i : ℕ} (hi : i < 32768) :
    Product.data.lookup i = blockSlot 184 128 Product.dataBlocks i := by
  unfold Product.data
  rw [CoefficientTree.lookup_ofFnBlock _ _ _ (show i < 2 ^ 15 from hi), Nat.zero_add]

/-- The ball of the third-jet source sum from the raw product entry `e` at its address. -/
def valueBallOf (P e : ℕ) : GridBall :=
  pairFracBall P (pairSmul 6 (coefficientPair e)) (sourceDenominator * kernelDenominator)

/-- The raw entry of the third-jet product at the direct or reflected address of `j`. -/
def productEntry (reflected : Bool) (j : ℕ) : ℕ :=
  blockSlot 184 128 Product.dataBlocks (momentIndex reflected j)

/-- The ball of `value reflected j` at precision `P`. -/
def valueBall (P : ℕ) (reflected : Bool) (j : ℕ) : GridBall :=
  valueBallOf P (productEntry reflected j)

private theorem valueBall_encloses (P : ℕ) (reflected : Bool) (j : Fin 8000) :
    (valueBall P reflected j.val).Encloses P (value reflected j) := by
  have hi : momentProductIndex reflected j < 32768 := by
    unfold momentProductIndex
    split <;> omega
  unfold valueBall valueBallOf productEntry value
  rw [momentIndex_eq, product_lookup hi]
  have h := pairFracBall_encloses P
    (pairSmul 6 (coefficientPair (blockSlot 184 128 Product.dataBlocks
      (momentProductIndex reflected j)))) (sourceDenominator * kernelDenominator)
  rw [pairValue_pairSmul, pairValue_coefficientPair] at h
  convert h using 1
  push_cast
  ring

/-- The balls of the third-jet source sum from the raw product entry `e` at its address. -/
def sourceSumBallsOf (P e : ℕ) : IntervalBalls :=
  let v := valueBallOf P e
  ⟨v.sub (momentErrorBall P), v.add (momentErrorBall P)⟩

/-- The balls of `sourceSumInterval reflected j`. -/
def sourceSumBalls (P : ℕ) (reflected : Bool) (j : ℕ) : IntervalBalls :=
  sourceSumBallsOf P (productEntry reflected j)

/-- `sourceSumBalls P reflected j.val` encloses `sourceSumInterval reflected j`. -/
theorem sourceSumBalls_encloses (P : ℕ) (reflected : Bool) (j : Fin 8000) :
    (sourceSumBalls P reflected j.val).Encloses P (sourceSumInterval reflected j) :=
  ⟨GridBall.sub_encloses (valueBall_encloses P reflected j) (momentErrorBall_encloses P),
    GridBall.add_encloses (valueBall_encloses P reflected j) (momentErrorBall_encloses P)⟩

/-- The ball test of the third-source range at the midpoint `i`, from the raw product entries
`ed` and `er` at its direct and reflected addresses, at precision `P`. -/
def sourceRangeBallCheckOf (P i ed er : ℕ) : Bool :=
  !(Nat.blt i 8000) ||
    GridBall.leCertain ((sourceSumBallsOf P ed).add (sourceSumBallsOf P er)).absMax
      (GridBall.ofNat P 2)

/-- The ball test of the third-source range at the midpoint `i`, at precision `P`. -/
def sourceRangeBallCheck (P i : ℕ) : Bool :=
  sourceRangeBallCheckOf P i (productEntry false i) (productEntry true i)

/-- The ball test of the third-source range at the midpoint `128 b + k`, with the product entries
read from the slot blocks selected by the block `b`. -/
def fastSourceRangeCheck (P b k : ℕ) : Bool :=
  sourceRangeBallCheckOf P (128 * b + k) (readDirect 184 Product.dataBlocks b k)
    (readReflected 184 Product.dataBlocks b k)

/-- For `k < 128` and `b ≤ 123`, a true `fastSourceRangeCheck P b k` proves
`sourceRangeBallCheck P (128 * b + k)`. -/
theorem sourceRangeBallCheck_of_fast {P b k : ℕ} (hk : k < 128) (hb : b ≤ 123)
    (h : fastSourceRangeCheck P b k = true) : sourceRangeBallCheck P (128 * b + k) = true := by
  rw [fastSourceRangeCheck, readDirect_eq hk, readReflected_eq hk hb] at h
  exact h

end DeGregorio.Certificates.Residual.Convolution.ThirdSource
