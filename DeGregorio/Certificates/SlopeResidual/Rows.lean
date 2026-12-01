/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.RowChecks
public meta import DeGregorio.Certificates.SlopeResidual.RowChecks
public import CAS.Numerics.PairChecks
public import CAS.Numerics.Tactic

/-!
# Slope certificates over the complete mesh

The replay witnesses retain their proofs of agreement with all thirty smoothing
sweeps. Natural-number checks of the exact decoding, signs, finiteness, and residual
budget of every row run block by block, in three ranges of blocks. Generic finite
coverage then transports these checks to the actual profile, including the shorter
last batch.
-/

@[expose] public section

namespace DeGregorio.Profiles.GlobalReplay

open CAS.Numerics

/-- Verified replay windows; their proof fields connect data to the source computation. -/
def replayWindows : Vector {w : SmoothingWindow // w.Matches 30} 63 :=
  Vector.ofFn fun region ↦ ⟨stage region 30, stage_matches region 30 le_rfl⟩

private theorem rows_checked_0 : natAll 21 (fun k ↦ blockRowsCheck (0 + k)) = true := by
  cega [fast]

private theorem rows_checked_1 : natAll 21 (fun k ↦ blockRowsCheck (21 + k)) = true := by
  cega [fast]

private theorem rows_checked_2 : natAll 21 (fun k ↦ blockRowsCheck (42 + k)) = true := by
  cega [fast]

/-- Every proposed row passes the exact arithmetic checks, from natural-number checks of
the blocks in three ranges. -/
private theorem replay_rows_checked : ∀ b : Fin 63,
    BlockCheck (replayWindows.get b).val (b.val * 128)
      (min 128 (8001 - b.val * 128)) := by
  intro b j
  have hb := b.isLt
  have hblock : blockRowsCheck b.val = true := by
    rcases (by omega : b.val < 21 ∨ (21 ≤ b.val ∧ b.val < 42) ∨ 42 ≤ b.val) with h | h | h
    · exact natAll_range_spec rows_checked_0 (by omega) (by omega)
    · exact natAll_range_spec rows_checked_1 h.1 (by omega)
    · exact natAll_range_spec rows_checked_2 h (by omega)
  have hrow := rowCheck_of_block hblock j.isLt
  have hw : (replayWindows.get b).val = stage b 30 := by
    simp [replayWindows, Vector.get]
    rfl
  rw [hw]
  exact rowCheck_sound (b := b) (by have := j.isLt; omega) hrow

/-- Every one of the 8001 source values and corresponding candidate rows is certified: the
numerical checks refer to the actual profile through the replay agreement proofs. -/
theorem all_nodes_certified (i : Fin 8001) : CertifiedNode i := by
  apply forall_of_batchAll (size := 128) (by decide) _ i
  intro b j
  have hb : b.val < 63 := by simpa [batchCount] using b.isLt
  let window := replayWindows.get ⟨b.val, hb⟩
  apply blockCheck_sound window.val (b.val * 128)
    (min 128 (8001 - b.val * 128)) window.property
    (replay_rows_checked ⟨b.val, hb⟩)
  · simp only [batchIndex]
    omega
  · simp only [batchIndex]
    have := j.isLt
    omega

end DeGregorio.Profiles.GlobalReplay
