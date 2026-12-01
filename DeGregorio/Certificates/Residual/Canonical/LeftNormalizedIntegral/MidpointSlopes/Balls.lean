/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.MidpointSlopes.Basic
public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.DerivativeBalls
public import DeGregorio.Certificates.Residual.BallUnits

/-!
# Ball bounds for the midpoint slope units

`slopeUnitsBound P i` bounds `midpointSlopeUnits i` from the balls of the differentiated quotient
at precision `P`, and `slopeBlockBound P b` the contribution of the fifty-panel block `b`
(`midpointSlopeBlock_le`).
-/

@[expose] public section

open CAS.Numerics CAS.Continuum
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- The ball of `absMax ^ 2 / 800 * 10 ^ 24` for the midpoint slope enclosure of panel `i`. -/
def slopeUnitsBall (P i : ℕ) : GridBall :=
  GridBall.mulFrac (10 ^ 24) 800 (GridBall.sqNonneg P (normalizedResidualDerivBalls P i).absMax)

/-- A natural upper bound for `midpointSlopeUnits i`, from the balls at precision `P`. -/
def slopeUnitsBound (P i : ℕ) : ℕ := ballUnits P (slopeUnitsBall P i)

private theorem midpointSlopeUnits_le {P : ℕ} (i : Fin 800)
    (h : slopeUnitsBound P i.val < unitsSentinel) :
    midpointSlopeUnits i ≤ slopeUnitsBound P i.val := by
  have hS := IntervalBalls.absMax_encloses
    (normalizedResidualDerivBalls_encloses P (i.castAdd 7200))
  have hb := GridBall.mulFrac_encloses (a := 10 ^ 24) (b := 800)
    (GridBall.sqNonneg_encloses hS (RationalInterval.absMax_nonneg _))
  unfold midpointSlopeUnits
  have he : (normalizedResidualDerivInterval (i.castAdd 7200)).absMax ^ 2 / 800 * 10 ^ 24 =
      (normalizedResidualDerivInterval (i.castAdd 7200)).absMax ^ 2 *
        (((10 ^ 24 : ℕ) : ℚ) / ((800 : ℕ) : ℚ)) := by
    push_cast
    ring
  rw [he]
  exact ceil_le_ballUnits hb h

/-- A natural upper bound for `midpointSlopeBlock b`, from the balls at precision `P`. -/
def slopeBlockBound (P b : ℕ) : ℕ := natSum 50 (fun k ↦ slopeUnitsBound P (50 * b + k))

/-- `midpointSlopeBlock b ≤ c` for every `c < unitsSentinel` that is at least the ball bound
`slopeBlockBound P b`. -/
theorem midpointSlopeBlock_le {P : ℕ} (b : Fin 16) {c : ℕ} (h : slopeBlockBound P b.val ≤ c)
    (hc : c < unitsSentinel) : midpointSlopeBlock b ≤ c := by
  have hk (k : Fin 50) : midpointSlopeUnits (midpointSlopePanel b k) ≤
      slopeUnitsBound P (50 * b.val + k.val) := by
    have hv : (midpointSlopePanel b k).val = 50 * b.val + k.val := by
      simp only [midpointSlopePanel, finProdFinEquiv_apply_val]
      ring
    have hle : slopeUnitsBound P (50 * b.val + k.val) ≤ c :=
      (le_natSum (fun k ↦ slopeUnitsBound P (50 * b.val + k)) k.isLt).trans h
    have hu := midpointSlopeUnits_le (P := P) (midpointSlopePanel b k)
      (by rw [hv]; exact lt_of_le_of_lt hle hc)
    rwa [hv] at hu
  calc midpointSlopeBlock b ≤ ∑ k : Fin 50, slopeUnitsBound P (50 * b.val + k.val) :=
        Finset.sum_le_sum fun k _ ↦ hk k
    _ = slopeBlockBound P b.val := by
        rw [slopeBlockBound, natSum_eq_sum, Fin.sum_univ_eq_sum_range
          (fun k ↦ slopeUnitsBound P (50 * b.val + k))]
    _ ≤ c := h

/-- The test that the ball bound of the block `b` is at most `c`. -/
def slopeBlockCheck (P b c : ℕ) : Bool := Nat.ble (slopeBlockBound P b) c

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
