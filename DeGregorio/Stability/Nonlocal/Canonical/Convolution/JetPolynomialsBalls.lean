/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.JetPolynomials
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourcePairs
public import CAS.Numerics.IntervalBalls
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.WindowReads

/-!
# Balls of the source-centered spline coefficients

The source-centered coefficients of a candidate panel are its source numerators over the common
denominator `sourceDenominator` (`sourceNumerator_eq`), and the numerators are computed on pairs
of natural numbers from the stored nodal data (`sourcePairs`). Their balls on the grid `2 ^ -P`
therefore need natural-number operations only: `sourceCoefficientBall P r i` encloses the
coefficient of degree `r` of panel `i`, and `jetValueBall P k i` the value at the panel midpoint of
the derivative of order `k`, the coefficient of degree `k` times `k !`
(`sourceCoefficientBall_encloses`, `jetValueBall_encloses`).

`pointBalls s` gives the two balls of a singleton interval; the ball mirrors of the convolution
evaluators build their inputs from these and from the balls `pairFracBall P a d` of the
rationals `pairValue a / d` (`SourcePairs`). The variants `sourceCoefficientBallOf` and
`jetValueBallOf` take the stored nodal entries of the panel (`NodalEntries`) as arguments, so
that a certificate can read them from slot blocks it has already selected (`fastNodalEntries`);
`nodalEntries i` reads them for panel `i`.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

open CAS.Numerics CAS.Continuum CAS.Splines
open DeGregorio.Certificates.Residual DeGregorio.Profiles

/-- The balls of the singleton interval of the rational enclosed by `s`. -/
def pointBalls (s : GridBall) : IntervalBalls := ⟨s, s⟩

/-- `pointBalls s` encloses the singleton interval of `q` when `s` encloses `q`. -/
theorem pointBalls_encloses {P : ℕ} {s : GridBall} {q : ℚ} (h : s.Encloses P q) :
    (pointBalls s).Encloses P (RationalInterval.const q) :=
  ⟨h, h⟩

/-- The stored value and slope numerators at the two ends of a panel, as raw entries of their
slot tables (each biased by `slotBias 72`). -/
structure NodalEntries where
  /-- The value entry at the left end. -/
  a : ℕ
  /-- The value entry at the right end. -/
  b : ℕ
  /-- The slope entry at the left end. -/
  da : ℕ
  /-- The slope entry at the right end. -/
  db : ℕ

/-- The nodal entries of panel `i`, read from the slot blocks. -/
def nodalEntries (i : ℕ) : NodalEntries :=
  ⟨blockSlot 72 128 GlobalReplay.valueBlocks i, blockSlot 72 128 GlobalReplay.valueBlocks (i + 1),
    blockSlot 72 128 GlobalReplay.slopeBlocks i, blockSlot 72 128 GlobalReplay.slopeBlocks (i + 1)⟩

/-- The source numerators of a panel, from its nodal entries. -/
def sourcePairsOf (N : NodalEntries) : SourcePairs :=
  let a := (N.a, slotBias 72)
  let b := (N.b, slotBias 72)
  let da := (N.da, slotBias 72)
  let db := (N.db, slotBias 72)
  ⟨pairSub (pairAdd (pairSmul 3200 (pairAdd a b)) da) db,
    pairSub (pairSmul 7680000 (pairSub b a)) (pairSmul 1600 (pairAdd da db)),
    pairSmul 2560000 (pairSub db da),
    pairAdd (pairSmul 6553600000000 (pairSub a b)) (pairSmul 4096000000 (pairAdd da db))⟩

/-- The source numerators `sourcePairs i` are `sourcePairsOf` the nodal entries of panel `i`. -/
theorem sourcePairs_eq (i : ℕ) : sourcePairs i = sourcePairsOf (nodalEntries i) := rfl

/-- The nodal entries of the panel `128 b + k`, from the slot blocks selected by the block `b`. -/
def fastNodalEntries (b k : ℕ) : NodalEntries :=
  ⟨readSame 72 GlobalReplay.valueBlocks b k, readNext 72 GlobalReplay.valueBlocks b k,
    readSame 72 GlobalReplay.slopeBlocks b k, readNext 72 GlobalReplay.slopeBlocks b k⟩

/-- For `k < 128`, `fastNodalEntries b k` is `nodalEntries (128 * b + k)`. -/
theorem fastNodalEntries_eq {b k : ℕ} (hk : k < 128) :
    fastNodalEntries b k = nodalEntries (128 * b + k) := by
  simp only [fastNodalEntries, nodalEntries, readSame_eq hk, readNext_eq hk]

/-- The source numerator of degree `r` of a panel with nodal entries `N`, on pairs. -/
def sourcePairOf (r : Fin 4) (N : NodalEntries) : ℕ × ℕ :=
  ![(sourcePairsOf N).n0, (sourcePairsOf N).n1, (sourcePairsOf N).n2, (sourcePairsOf N).n3] r

/-- The source numerator of degree `r` of panel `i`, on pairs. -/
def sourcePair (r : Fin 4) (i : ℕ) : ℕ × ℕ := sourcePairOf r (nodalEntries i)

private theorem pairValue_sourcePair (r : Fin 4) {i : ℕ} (hi : i < 8000) :
    pairValue (sourcePair r i) = sourceNumerator r i := by
  obtain ⟨h0, h1, h2, h3⟩ := pairValue_sourcePairs hi
  fin_cases r
  exacts [h0, h1, h2, h3]

/-- The ball of the source-centered coefficient of degree `r`, from the nodal entries. -/
def sourceCoefficientBallOf (P : ℕ) (r : Fin 4) (N : NodalEntries) : GridBall :=
  pairFracBall P (sourcePairOf r N) sourceDenominator

/-- The ball of the source-centered coefficient of degree `r` of panel `i`. -/
def sourceCoefficientBall (P : ℕ) (r : Fin 4) (i : ℕ) : GridBall :=
  sourceCoefficientBallOf P r (nodalEntries i)

/-- `sourceCoefficientBall P r i.val` encloses `candidateCenteredCoefficients 0 i r`. -/
theorem sourceCoefficientBall_encloses (P : ℕ) (r : Fin 4) (i : Fin 8000) :
    (sourceCoefficientBall P r i.val).Encloses P (candidateCenteredCoefficients 0 i r) := by
  rw [sourceNumerator_eq, ← pairValue_sourcePair r i.isLt]
  exact pairFracBall_encloses P _ _

/-- The factorials `k !` for `k < 4`. -/
def jetFactorial (k : Fin 4) : ℕ := ![1, 1, 2, 6] k

/-- The midpoint value of the derivative of order `k` of panel `i` is `k !` times the centered
coefficient of degree `k`. -/
private theorem candidateCenteredCoefficients_jet (k : Fin 4) (i : Fin 8000) :
    candidateCenteredCoefficients k.val i 0 =
      (jetFactorial k : ℚ) * candidateCenteredCoefficients 0 i k := by
  have h3 : candidateCenteredCoefficients 3 i 0 = (candidateCenteredCoefficients 2 i) 1 := by
    change differentiateCubicCoefficients (candidateCenteredCoefficients 2 i) 0 = _
    rfl
  fin_cases k
  · simp [jetFactorial]
  · simp [jetFactorial, candidateCenteredCoefficients_one]
  · simp [jetFactorial, candidateCenteredCoefficients_two]
  · simp [jetFactorial, h3, candidateCenteredCoefficients_two]

/-- The ball of the midpoint value of the derivative of order `k`, from the nodal entries. -/
def jetValueBallOf (P : ℕ) (k : Fin 4) (N : NodalEntries) : GridBall :=
  pairFracBall P (pairSmul (jetFactorial k) (sourcePairOf k N)) sourceDenominator

/-- The ball of the midpoint value of the derivative of order `k` of panel `i`. -/
def jetValueBall (P : ℕ) (k : Fin 4) (i : ℕ) : GridBall := jetValueBallOf P k (nodalEntries i)

private theorem jetValueBall_encloses (P : ℕ) (k : Fin 4) (i : Fin 8000) :
    (jetValueBall P k i.val).Encloses P (candidateCenteredCoefficients k.val i 0) := by
  have hq : candidateCenteredCoefficients k.val i 0 =
      (pairValue (pairSmul (jetFactorial k) (sourcePair k i.val)) : ℚ) / sourceDenominator := by
    rw [candidateCenteredCoefficients_jet, sourceNumerator_eq, pairValue_pairSmul,
      pairValue_sourcePair k i.isLt]
    push_cast
    ring
  rw [hq]
  exact pairFracBall_encloses P _ _

/-- `jetValueBall P 0 i.val` encloses `candidateCenteredCoefficients 0 i 0`. -/
theorem jetValueBall_encloses_zero (P : ℕ) (i : Fin 8000) :
    (jetValueBall P 0 i.val).Encloses P (candidateCenteredCoefficients 0 i 0) :=
  jetValueBall_encloses P 0 i

/-- `jetValueBall P 1 i.val` encloses `candidateCenteredCoefficients 1 i 0`. -/
theorem jetValueBall_encloses_one (P : ℕ) (i : Fin 8000) :
    (jetValueBall P 1 i.val).Encloses P (candidateCenteredCoefficients 1 i 0) :=
  jetValueBall_encloses P 1 i

/-- `jetValueBall P 2 i.val` encloses `candidateCenteredCoefficients 2 i 0`. -/
theorem jetValueBall_encloses_two (P : ℕ) (i : Fin 8000) :
    (jetValueBall P 2 i.val).Encloses P (candidateCenteredCoefficients 2 i 0) :=
  jetValueBall_encloses P 2 i

/-- `jetValueBall P 3 i.val` encloses `candidateCenteredCoefficients 3 i 0`. -/
theorem jetValueBall_encloses_three (P : ℕ) (i : Fin 8000) :
    (jetValueBall P 3 i.val).Encloses P (candidateCenteredCoefficients 3 i 0) :=
  jetValueBall_encloses P 3 i

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
