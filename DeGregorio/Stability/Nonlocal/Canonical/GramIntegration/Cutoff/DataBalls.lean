/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff.Data
public import DeGregorio.Profiles.EnergyWeights.CutoffBalls
public import CAS.Numerics.GridBallExp

/-!
# Ball checks of the cutoff nodes

At the node `(3240 + i) / 800` the cutoff exponent is a fraction of natural numbers, so the
exponential enclosure of `nodeExpRange i` has exact point balls (`nodeExpBalls_encloses`), and
the stored node interval has endpoints `L / 10 ^ 9` and `(L + 3) / 10 ^ 9` for the slot `L` of
`lowerEndpointBlocks` (`nodeRange_lo`, `nodeRange_hi`). `nodeBallCheck i` decides `NodeCheck i`
from balls of precision `128` (`nodeCheck_of_ball`).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff

open CAS.Numerics CAS.Continuum RationalInterval Profiles

/-- The stored lower endpoint of node `i`, in units of `10 ^ -9`. -/
def nodeLower (i : ℕ) : ℕ := blockSlot 32 128 lowerEndpointBlocks i

/-- The balls of `nodeExpRange i` at precision `P`. -/
def nodeExpBalls (P i : ℕ) : IntervalBalls :=
  IntervalBalls.expPointFrac P 16 (cutoffExponentNeg (3240 + i)) (cutoffExponentNum (3240 + i))
    (cutoffExponentDen (3240 + i))

/-- The two endpoint comparisons of `NodeCheck i` on balls of precision `128`. -/
def nodeBallCheck (i : ℕ) : Bool :=
  let E := nodeExpBalls 128 i
  GridBall.leCertain (GridBall.mulFrac (nodeLower i) 1000000000 ((GridBall.ofNat 128 1).add E.lo))
      E.lo &&
    GridBall.leCertain E.hi
      (GridBall.mulFrac (nodeLower i + 3) 1000000000 ((GridBall.ofNat 128 1).add E.hi))

/-- The lower end of `nodeRange i` is `nodeLower i / 10⁹`. -/
theorem nodeRange_lo (i : Fin 1521) : (nodeRange i).lo = (nodeLower i.val : ℚ) / 1000000000 := by
  change ((lowerEndpoints[i.val]! : ℤ) : ℚ) / 1000000000 = _
  rw [lowerEndpoints_getElem! i.isLt, Int.cast_natCast]
  rfl

/-- The upper end of `nodeRange i` is `(nodeLower i + 3) / 10⁹`. -/
theorem nodeRange_hi (i : Fin 1521) :
    (nodeRange i).hi = ((nodeLower i.val + 3 : ℕ) : ℚ) / 1000000000 := by
  change ((lowerEndpoints[i.val]! : ℤ) : ℚ) / 1000000000 + 3 / 1000000000 = _
  rw [lowerEndpoints_getElem! i.isLt, Int.cast_natCast]
  push_cast
  ring_nf
  rfl

/-- The balls `nodeExpBalls P i` enclose `nodeExpRange i`, the interval for the exponential of the
cutoff exponent at node `i`. The proof writes the node as `(3240 + i) / 800`, rewrites the exponent
with `cutoffExponent_mesh`, and applies SymLean's `IntervalBalls.expPointFrac_encloses`. -/
private theorem nodeExpBalls_encloses (P : ℕ) (i : Fin 1521) :
    (nodeExpBalls P i.val).Encloses P (nodeExpRange i) := by
  have hm : node i = ((3240 + i.val : ℕ) : ℚ) / 800 := by
    unfold node
    push_cast
    rfl
  unfold nodeExpRange
  rw [hm, cutoffExponent_mesh (by omega) (by omega)]
  exact IntervalBalls.expPointFrac_encloses P 16 _ _ _

/-- A node passing the ball check passes `NodeCheck`. -/
theorem nodeCheck_of_ball (i : Fin 1521) (h : nodeBallCheck i.val = true) : NodeCheck i := by
  simp only [nodeBallCheck, Bool.and_eq_true] at h
  have hE := nodeExpBalls_encloses 128 i
  have h1 : (GridBall.ofNat 128 1).Encloses 128 1 := by
    simpa using GridBall.ofNat_encloses 128 1
  have hl := GridBall.mulFrac_encloses (a := nodeLower i.val) (b := 1000000000)
    (GridBall.add_encloses h1 hE.1)
  have hu := GridBall.mulFrac_encloses (a := nodeLower i.val + 3) (b := 1000000000)
    (GridBall.add_encloses h1 hE.2)
  unfold NodeCheck CutoffEnclosureCheck
  refine ⟨?_, ?_, ?_⟩
  · rw [nodeExpRange, CAS.Numerics.expRangeWith_lo]
    exact le_max_left _ _
  · rw [nodeRange_lo, mul_comm]
    exact GridBall.le_of_leCertain hl hE.1 h.1
  · rw [nodeRange_hi, mul_comm]
    exact GridBall.le_of_leCertain hE.2 hu h.2

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff
