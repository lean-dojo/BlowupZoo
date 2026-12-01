/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Candidates
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Replay
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.MomentsBalls
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff.DerivativeBalls

/-!
# Ball checks of the ordinary signed Gram rows

A stored row entry is the biased slot `s` of a column table, read as `(s - b) / 2 ^ 40` for the
bias `b`; `storedEntryBall` is its ball, exact on the grid, and `storedIntervalBalls` the balls
of the stored interval (`storedIntervalBalls_encloses`). `coversCertain` decides `Covers` from
balls (`covers_of_coversCertain`). `ordinaryBallCheck k` decides
`OrdinaryCheck (16 + k) (ordinaryRow k)` from balls of precision `128` of the inputs, the cutoff
ranges, the weight, the reserve and the six moments (`ordinaryCheck_of_ball`).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics IntervalBalls CAS.Continuum ReserveCells

/-- The ball of a stored entry `(s - slotBias w) / 2 ^ 40` at precision `P`. -/
def storedEntryBall (P w s : ℕ) : GridBall :=
  Convolution.pairFracBall P (s, slotBias w) (2 ^ 40)

/-- The balls of a stored interval with the two biased slots `s` and `t`. -/
def storedIntervalBalls (P w s t : ℕ) : IntervalBalls :=
  ⟨GridBall.min (storedEntryBall P w s) (storedEntryBall P w t),
    GridBall.max (storedEntryBall P w s) (storedEntryBall P w t)⟩

/-- `Covers source target`, decided on balls. -/
def coversCertain (source target : IntervalBalls) : Bool :=
  GridBall.leCertain target.lo source.lo && GridBall.leCertain source.hi target.hi

private theorem storedEntryBall_encloses (P w s : ℕ) :
    (storedEntryBall P w s).Encloses P ((((s : ℤ) - slotBias w : ℤ) : ℚ) / (2 : ℚ) ^ 40) := by
  unfold storedEntryBall
  have h := Convolution.pairFracBall_encloses P (s, slotBias w) (2 ^ 40)
  simpa only [pairValue, Nat.cast_pow, Nat.cast_ofNat] using h

/-- `storedIntervalBalls P w s t` encloses `storedInterval row offset` when the entries of `row`
at `offset` and `offset + 1` are `s` and `t` shifted by `slotBias w`. -/
theorem storedIntervalBalls_encloses (P w : ℕ) {row : Array ℤ} {offset s t : ℕ}
    (hs : row[offset]?.getD 0 = (s : ℤ) - slotBias w)
    (ht : row[offset + 1]?.getD 0 = (t : ℤ) - slotBias w) :
    (storedIntervalBalls P w s t).Encloses P (storedInterval row offset) := by
  have hs' := storedEntryBall_encloses P w s
  have ht' := storedEntryBall_encloses P w t
  rw [← hs] at hs'
  rw [← ht] at ht'
  exact ⟨GridBall.min_encloses hs' ht', GridBall.max_encloses hs' ht'⟩

/-- A true `coversCertain S T` proves `Covers I J` when `S` encloses `I` and `T` encloses `J`. -/
theorem covers_of_coversCertain {P : ℕ} {S T : IntervalBalls} {I J : RationalInterval}
    (hS : S.Encloses P I) (hT : T.Encloses P J) (h : coversCertain S T = true) : Covers I J := by
  simp only [coversCertain, Bool.and_eq_true] at h
  exact ⟨GridBall.le_of_leCertain hT.1 hS.1 h.1, GridBall.le_of_leCertain hS.2 hT.2 h.2⟩

/-- The compact row on an ordinary panel, indexed from panel sixteen. -/
def ordinaryRow (i : Fin 7920) : Array ℤ := ordinaryRows[i.val]?.getD #[]

/-- The balls of entries `c` and `c + 1` of the ordinary row `k`. -/
def ordinaryStoredBalls (P k c : ℕ) : IntervalBalls :=
  storedIntervalBalls P 66 (blockSlot 66 128 (ordinaryColumnBlocks c) k)
    (blockSlot 66 128 (ordinaryColumnBlocks (c + 1)) k)

private theorem ordinaryStoredBalls_encloses (P : ℕ) {k : ℕ} (hk : k < 7920) {c : ℕ}
    (hc : c + 1 < 14) :
    (ordinaryStoredBalls P k c).Encloses P (storedInterval (ordinaryRow ⟨k, hk⟩) c) := by
  have hrow : ordinaryRow ⟨k, hk⟩ = ordinaryCandidateRow k := ordinaryRows_getD hk
  rw [hrow]
  exact storedIntervalBalls_encloses P 66
    (by rw [ordinaryCandidateRow_getD k (by omega)]; exact blockSignedSlot_eq _ _ _ _)
    (by rw [ordinaryCandidateRow_getD k hc]; exact blockSignedSlot_eq _ _ _ _)

/-- The checks of `OrdinaryCheck (16 + k) (ordinaryRow k)` on balls of precision `128`. -/
def ordinaryBallCheck (k : ℕ) : Bool :=
  let i := 16 + k
  let S := inputsBalls 128 i
  let C := Cutoff.panelRangeBalls 128 i
  let W := weightBalls 128 S C
  let Dw := dyadicHull 128 40
    ((reserveBalls 128 S C (Cutoff.derivativePanelBalls 128 i)).mul 128 W)
  validCertain 128 S C && momentsValidCertain 128 S && GridBall.posCertain Dw.lo &&
    GridBall.posCertain (ordinaryStoredBalls 128 k 0).lo &&
    coversCertain Dw (ordinaryStoredBalls 128 k 0) &&
    coversCertain (originMomentBalls 128 S) (ordinaryStoredBalls 128 k 2) &&
    coversCertain (correctedOriginMomentBalls 128 i S C W) (ordinaryStoredBalls 128 k 4) &&
    coversCertain (meanMomentBalls 128 i) (ordinaryStoredBalls 128 k 6) &&
    coversCertain (correctedMeanMomentBalls 128 i C W) (ordinaryStoredBalls 128 k 8) &&
    coversCertain (endpointMomentBalls 128 S) (ordinaryStoredBalls 128 k 10) &&
    coversCertain (correctedEndpointMomentBalls 128 i S C W) (ordinaryStoredBalls 128 k 12)

/-- A row passing the ball check passes the complete ordinary-cell check. -/
theorem ordinaryCheck_of_ball {k : ℕ} (hk : k < 7920) (h : ordinaryBallCheck k = true) :
    OrdinaryCheck ⟨16 + k, by omega⟩ (ordinaryRow ⟨k, hk⟩) := by
  simp only [ordinaryBallCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hm⟩, hd⟩, hw⟩, hcw⟩, h₀⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  have hS := inputsBalls_encloses 128 ⟨16 + k, by omega⟩
  have hC := Cutoff.panelRangeBalls_encloses 128 (16 + k)
  have hD := Cutoff.derivativePanelBalls_encloses 128 (16 + k)
  have hW := weightBalls_encloses hS hC
  have hDw := dyadicHull_encloses (bits := 40) (mul_encloses (reserveBalls_encloses hS hC hD) hW)
  have hst := fun (c : ℕ) (hc : c + 1 < 14) ↦ ordinaryStoredBalls_encloses 128 hk hc
  refine ⟨⟨valid_of_validCertain hS hC hv, momentsValid_of_certain (i := 16 + k) (by omega) hS hm,
    lo_pos_of hDw hd⟩, lo_pos_of (hst 0 (by omega)) hw,
    covers_of_coversCertain hDw (hst 0 (by omega)) hcw, ?_⟩
  rintro ⟨j₁, j₂⟩
  fin_cases j₁ <;> cases j₂
  · exact covers_of_coversCertain (originMomentBalls_encloses (by omega) hS) (hst 2 (by omega)) h₀
  · exact covers_of_coversCertain (correctedOriginMomentBalls_encloses (by omega) hS hC hW)
      (hst 4 (by omega)) h₁
  · exact covers_of_coversCertain (meanMomentBalls_encloses (i := 16 + k) (by omega))
      (hst 6 (by omega)) h₂
  · exact covers_of_coversCertain (correctedMeanMomentBalls_encloses (i := 16 + k) (by omega) hC hW)
      (hst 8 (by omega)) h₃
  · exact covers_of_coversCertain (endpointMomentBalls_encloses (by omega) hS)
      (hst 10 (by omega)) h₄
  · exact covers_of_coversCertain
      (correctedEndpointMomentBalls_encloses (i := 16 + k) (by omega) hS hC hW)
      (hst 12 (by omega)) h₅

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
