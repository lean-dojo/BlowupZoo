/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments.Data
public import DeGregorio.Profiles.EnergyWeights.CutoffBalls
public import CAS.Numerics.GridBallLog

/-!
# Natural-number checks of the transition rows

`transitionBallCheck i` decides `TransitionCheck i (transitionRow i)` from the slot tables: the
two factor comparisons by the natural controls of `factorCheckPair`, and the two cutoff
comparisons by balls of precision `128` of the logarithm of the stored cutoff ratio and of the
cutoff exponent at the panel endpoint (`transitionCheck_of_ball`).
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open CAS.Numerics CAS.Continuum RationalInterval Majorant Profiles

/-- The lower cutoff comparison of `CutoffCheck` for the stored bound `n` of panel `i`. -/
def cutoffLowerBallCheck (i n : ℕ) : Bool :=
  Nat.beq n 0 || (Nat.blt i 1599 && Nat.blt 0 n && Nat.blt n 1000000 &&
    GridBall.leCertain (IntervalBalls.logPointFrac 128 logSeriesTerms n (1000000 - n)).hi
      (cutoffExponentBall 128 (3201 + i)))

/-- The upper cutoff comparison of `CutoffCheck` for the stored bound `n` of panel `i`. -/
def cutoffUpperBallCheck (i n : ℕ) : Bool :=
  Nat.beq n 1000000 || (Nat.blt 0 i && Nat.blt 0 n && Nat.blt n 1000000 &&
    GridBall.leCertain (cutoffExponentBall 128 (3200 + i))
      (IntervalBalls.logPointFrac 128 logSeriesTerms n (1000000 - n)).lo)

/-- `TransitionCheck i (transitionRow i)` on the slot tables. -/
def transitionBallCheck (i : ℕ) : Bool :=
  factorCheckPair 5 0 (3200 + i) (blockSlot 32 128 denominatorLowerBlocks (3200 + i))
      (blockSlot 32 128 transitionOriginUpperBlocks i) &&
    factorCheckPair 3 8000 (3200 + i) (blockSlot 32 128 denominatorLowerBlocks (3200 + i))
      (blockSlot 32 128 transitionEndpointUpperBlocks i) &&
    cutoffLowerBallCheck i (blockSlot 32 128 transitionCutoffLowerBlocks i) &&
    cutoffUpperBallCheck i (blockSlot 32 128 transitionCutoffUpperBlocks i)

/-- The point logarithm of the stored ratio encloses `cutoffLogRange`. -/
private theorem logPointFrac_encloses_cutoffLogRange (P : ℕ) {n : ℕ} (h₁ : 0 < n)
    (h₂ : n < 1000000) :
    (IntervalBalls.logPointFrac P logSeriesTerms n (1000000 - n)).Encloses P
      (cutoffLogRange (n : ℤ)) := by
  have hn : (0 : ℤ) < n ∧ (n : ℤ) < 1000000 := ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  have hq : ((n : ℤ) : ℚ) / (1000000 - ((n : ℤ) : ℚ)) = (n : ℚ) / ((1000000 - n : ℕ) : ℚ) := by
    rw [Nat.cast_sub h₂.le]
    push_cast
    ring
  have hpos : 0 < (n : ℚ) / ((1000000 - n : ℕ) : ℚ) :=
    div_pos (by exact_mod_cast h₁) (by exact_mod_cast (by omega : 0 < 1000000 - n))
  unfold cutoffLogRange logPointInterval
  rw [dite_eq_left hn, logPointIntervalWith_congr hq _ hpos]
  exact IntervalBalls.logPointFrac_encloses P logSeriesTerms n (1000000 - n) hpos

private theorem cutoffCheck_of_ball {i : ℕ} (hi₀ : i < 1600) {r : TransitionRow} {cL cU : ℕ}
    (hL : r.cutoffLower = cL) (hU : r.cutoffUpper = cU)
    (h₁ : cutoffLowerBallCheck i cL = true) (h₂ : cutoffUpperBallCheck i cU = true) :
    CutoffCheck i r := by
  simp only [cutoffLowerBallCheck, cutoffUpperBallCheck, Bool.or_eq_true, Bool.and_eq_true,
    Nat.beq_eq, Nat.blt_eq] at h₁ h₂
  refine ⟨?_, ?_⟩
  · rcases h₁ with h | ⟨⟨⟨hi, hn⟩, hn'⟩, hc⟩
    · left
      rw [hL, h]
      rfl
    · right
      rw [hL]
      refine ⟨hi, by exact_mod_cast hn, by exact_mod_cast hn', ?_⟩
      exact GridBall.le_of_leCertain (logPointFrac_encloses_cutoffLogRange 128 hn hn').2
        (cutoffExponentBall_encloses 128 (m := 3201 + i) (by omega) (by omega)) hc
  · rcases h₂ with h | ⟨⟨⟨hi, hn⟩, hn'⟩, hc⟩
    · left
      rw [hU, h]
      rfl
    · right
      rw [hU]
      refine ⟨hi, by exact_mod_cast hn, by exact_mod_cast hn', ?_⟩
      exact GridBall.le_of_leCertain
        (cutoffExponentBall_encloses 128 (m := 3200 + i) (by omega) (by omega))
        (logPointFrac_encloses_cutoffLogRange 128 hn hn').1 hc

private theorem transitionRow_eq {i : ℕ} (hi : i < 1600) :
    transitionRow i = ⟨blockSlot 32 128 transitionOriginUpperBlocks i,
      blockSlot 32 128 transitionEndpointUpperBlocks i,
      blockSlot 32 128 transitionCutoffLowerBlocks i,
      blockSlot 32 128 transitionCutoffUpperBlocks i⟩ := by
  rw [transitionRow, ite_eq_left hi]

/-- A transition row passing the natural check passes `TransitionCheck`. -/
theorem transitionCheck_of_ball {i : ℕ} (hi : i < 1600) (h : transitionBallCheck i = true) :
    TransitionCheck i (transitionRow i) := by
  simp only [transitionBallCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  have hrow := row_eq (i := 3200 + i) (by omega)
  have hlo : (row (3200 + i)).denominatorLower =
      blockSlot 32 128 denominatorLowerBlocks (3200 + i) := congrArg Row.denominatorLower hrow
  rw [transitionRow_eq hi]
  exact ⟨factorCheck_of_pair 5 0 (by omega) hlo rfl h₁,
    factorCheck_of_pair 3 8000 (by omega) hlo rfl h₂, cutoffCheck_of_ball hi rfl rfl h₃ h₄⟩

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
