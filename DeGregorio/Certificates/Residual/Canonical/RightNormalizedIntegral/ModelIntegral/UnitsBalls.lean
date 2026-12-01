/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelIntegral.Units
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelQuadratureBalls
public import DeGregorio.Certificates.Residual.BallUnits

/-!
# Ball bounds for the model integral units

`modelUnitsBound P j` bounds `modelIntegralUnits j` for the ordinary right panel `4000 + j`, from
the balls of its subcell bounds at precision `P` (`modelIntegralUnits_le`); `fastPanelUnits` is the
same bound with the table entries of the panel read from slot blocks selected once per block of
panels (`fastPanelUnits_eq`).
-/

@[expose] public section

open CAS.Numerics DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- A natural upper bound for `modelIntegralUnits j`, from the balls at precision `P`. -/
def modelUnitsBound (P j : ℕ) : ℕ :=
  ballUnits P (GridBall.scaleNat (10 ^ 24) (panelBoundBall P (4000 + j)))

/-- For `j < 3999`, `modelIntegralUnits j ≤ modelUnitsBound P j` when the ball bound
`modelUnitsBound P j` is below `unitsSentinel`. -/
theorem modelIntegralUnits_le {P j : ℕ} (hj : j < 3999)
    (h : modelUnitsBound P j < unitsSentinel) : modelIntegralUnits j ≤ modelUnitsBound P j := by
  unfold modelIntegralUnits
  rw [dite_eq_left hj]
  have hb := GridBall.scaleNat_encloses (c := 10 ^ 24)
    (panelBoundBall_encloses P ⟨4000 + j, by omega⟩)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hb
  exact ceil_le_ballUnits hb h

/-- The ball bound of the units of the panel `128 b + k`, with its table entries read from the slot
blocks selected by the block `b`, and zero outside the ordinary right panels `4000` to `7998`. -/
def fastPanelUnits (P b k : ℕ) : ℕ :=
  cond (Nat.ble 4000 (128 * b + k) && Nat.blt (128 * b + k) 7999)
    (ballUnits P (GridBall.scaleNat (10 ^ 24) (panelBoundBallOf P (128 * b + k)
      (Products.fastDirectEntries b k) (Products.fastReflectedEntries b k) (fastNodalEntries b k)
      (readLogPlus 104 LogTable.logDataBlocks b k) (readLogMinus 104 LogTable.logDataBlocks b k))))
    0

/-- For `k < 128`, `j < 3999` and `128 * b + k = 4000 + j`, `fastPanelUnits P b k` is the ball
bound `modelUnitsBound P j`. -/
theorem fastPanelUnits_eq {P b k j : ℕ} (hk : k < 128) (hj : 128 * b + k = 4000 + j)
    (hj' : j < 3999) : fastPanelUnits P b k = modelUnitsBound P j := by
  have hc : (Nat.ble 4000 (128 * b + k) && Nat.blt (128 * b + k) 7999) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    omega
  rw [fastPanelUnits, hc, Bool.cond_true, Products.fastDirectEntries_eq hk,
    Products.fastReflectedEntries_eq hk (by omega), fastNodalEntries_eq hk, readLogPlus_eq hk,
    readLogMinus_eq hk (by omega), hj]
  rfl

/-- The sum over the ordinary right panels of a function bounded panel by panel by `g` is at most
the sum of `g` over the blocks `31` to `62` of `128` panels. -/
theorem natSum_le_natSum_blocks (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ)
    (hf : ∀ j < 3999, f j = g ((4000 + j) / 128) ((4000 + j) % 128)) :
    natSum 3999 f ≤ natSum 32 (fun b ↦ natSum 128 (fun k ↦ g (31 + b) k)) := by
  have h1 : natSum 3999 f = natSum 3999 (fun j ↦ g ((4000 + j) / 128) ((4000 + j) % 128)) := by
    rw [natSum_eq_sum, natSum_eq_sum]
    exact Finset.sum_congr rfl fun j hj ↦ hf j (Finset.mem_range.mp hj)
  have h2 : natSum 4096 (fun i ↦ g ((3968 + i) / 128) ((3968 + i) % 128)) =
      natSum 32 (fun i ↦ g ((3968 + i) / 128) ((3968 + i) % 128)) +
        natSum 4064 (fun i ↦ g ((4000 + i) / 128) ((4000 + i) % 128)) :=
    natSum_split (fun i ↦ g (i / 128) (i % 128)) 3968 32 4064
  have h3 : natSum 4064 (fun i ↦ g ((4000 + i) / 128) ((4000 + i) % 128)) =
      natSum 3999 (fun i ↦ g ((4000 + i) / 128) ((4000 + i) % 128)) +
        natSum 65 (fun i ↦ g ((7999 + i) / 128) ((7999 + i) % 128)) :=
    natSum_split (fun i ↦ g (i / 128) (i % 128)) 4000 3999 65
  have h4 : natSum 4096 (fun i ↦ g ((3968 + i) / 128) ((3968 + i) % 128)) =
      natSum 32 (fun b ↦ natSum 128 (fun k ↦
        g ((3968 + 128 * b + k) / 128) ((3968 + 128 * b + k) % 128))) :=
    natSum_blocks (fun i ↦ g (i / 128) (i % 128)) 3968 32
  have h5 : natSum 32 (fun b ↦ natSum 128 (fun k ↦
        g ((3968 + 128 * b + k) / 128) ((3968 + 128 * b + k) % 128))) =
      natSum 32 (fun b ↦ natSum 128 (fun k ↦ g (31 + b) k)) := by
    rw [natSum_eq_sum, natSum_eq_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [natSum_eq_sum, natSum_eq_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [show (3968 + 128 * b + k) / 128 = 31 + b by omega,
      show (3968 + 128 * b + k) % 128 = k by omega]
  omega

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
