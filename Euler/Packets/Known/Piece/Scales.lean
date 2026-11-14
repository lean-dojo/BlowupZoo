/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Known.Pieces
public import Euler.Packets.Time.Profiles
public import Euler.Packets.Time.Arithmetic.ShiftArithmetic

/-!
# Shifts and time profiles of the known pieces

The induction of §3.5 bounds the coefficients of grade `p` with the shifts and profiles of
(3.39): the oscillatory velocity `A_p` and the previous corrector `C_{p-1}` have shift
`a_p = 100p - 80` and profile `γ H0^{2p-2}`, while the mean velocity `B_p` has shift
`b_p = 100p - 140` and profile `H0^{2p-2}`. Each known piece gets its shift, profile and envelope
here, together with the two facts the force table after (3.39) needs. The shifts of a product of
two pieces leave room below the force shifts `a_p - 10` and `b_p - 10`, and the product of two
profiles is bounded by the mean or high profile of the output grade.

## Main definitions

* `Euler.PacketCylinderField.KnownPiece.shift`: the derivative shift of a piece at grade `i`.
* `Euler.PacketCylinderField.KnownPiece.profile`: the time profile of a piece at grade `i`.
* `Euler.PacketCylinderField.KnownPiece.envelope`: the high or mean profile bounding it.

## Main results

* `Euler.PacketCylinderField.KnownPiece.slow_shift_room`,
  `Euler.PacketCylinderField.KnownPiece.fast_mean_shift_room`,
  `Euler.PacketCylinderField.KnownPiece.fast_corrector_shift_room`: the shift room below the
  force shifts.
* `Euler.PacketCylinderField.KnownPiece.slow_profile_mean`,
  `Euler.PacketCylinderField.KnownPiece.slow_profile_high`: products of two profiles of total
  grade `p`.
* `Euler.PacketCylinderField.KnownPiece.fast_mean_profile_high`,
  `Euler.PacketCylinderField.KnownPiece.fast_corrector_profile_mean`,
  `Euler.PacketCylinderField.KnownPiece.fast_corrector_profile_high`: products of total grade
  `p + 1`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.KnownPiece

open Euler.PacketTimeProfile Euler.PacketShiftArithmetic

/-- The derivative shift of a known piece at grade `i`: `a_i` for the high
piece, `b_i` for the mean piece, and `a_{i-1}` for the previous corrector.
-/
@[expose] def shift (k : KnownPiece) (i : ℕ) : ℕ :=
  match k with
  | .high => highShift i
  | .mean => meanShift i
  | .corrector => highShift (i-1)

variable {K : Type*} [TopologicalSpace K]

/-- The time profile of a known piece at grade `i`, as in (3.39). -/
@[expose] def profile (k : KnownPiece) (S : Scales K) (i : ℕ) : C(K, ℝ) :=
  match k with
  | .high => S.high i
  | .mean => S.mean i
  | .corrector => S.high (i-1)

/-- The profile envelope of a known piece: the high profile for the high
piece and the corrector, the mean profile for the mean piece. -/
@[expose] def envelope (k : KnownPiece) (S : Scales K) (i : ℕ) : C(K, ℝ) :=
  match k with
  | .high | .corrector => S.high i
  | .mean => S.mean i

/-- Every piece profile is positive. -/
theorem profile_pos (k : KnownPiece) (S : Scales K) (i : ℕ) (t : K) :
    0 < k.profile S i t := by
  cases k <;> first | exact S.high_pos _ _ | exact S.mean_pos _ _

/-- Every piece envelope is positive. -/
private theorem envelope_pos (k : KnownPiece) (S : Scales K) (i : ℕ) (t : K) :
    0 < k.envelope S i t := by
  cases k <;> first | exact S.high_pos _ _ | exact S.mean_pos _ _

/-- Each profile is at most its envelope. -/
theorem profile_le_envelope (k : KnownPiece) (S : Scales K) (i : ℕ) (t : K) :
    k.profile S i t ≤ k.envelope S i t := by
  cases k
  · exact le_rfl
  · exact le_rfl
  · exact S.high_mono (Nat.sub_le i 1) t

/-- The profile of a piece other than the mean one is at most the high
profile. -/
private theorem profile_le_high (k : KnownPiece) (S : Scales K) (i : ℕ) (hk : k ≠ .mean) (t : K) :
    k.profile S i t ≤ S.high i t := by
  cases k
  · exact le_rfl
  · exact (hk rfl).elim
  · exact S.high_mono (Nat.sub_le i 1) t

/-- An active piece has grade at least one. -/
theorem active_one_le (k : KnownPiece) (p i : ℕ) (hi : k.Active p i) : 1 ≤ i := by
  cases k <;> simp only [Active] at hi <;> omega

/-- Every piece shift is at most the high shift `a_i`. -/
theorem shift_le_high (k : KnownPiece) (i : ℕ) : k.shift i ≤ highShift i := by
  cases k <;> dsimp only [shift, highShift, meanShift] <;> omega

/-- For `i + j = p` the shifts of two pieces leave room below the mean force
shift `b_p - 10`. -/
theorem slow_shift_room (k l : KnownPiece) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j = p) :
    k.shift i+l.shift j+1 < meanForceShift p := by
  have hk := k.shift_le_high i
  have hl := l.shift_le_high j
  have hs := slow_high_high_room i j p hi hj hij
  omega

/-- For `i + j = p + 1` a mean piece times any piece leaves room below the
high force shift. -/
theorem fast_mean_shift_room (l : KnownPiece) (i j p : ℕ)
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hij : i + j = p + 1) :
    KnownPiece.mean.shift i+l.shift j+1 < highForceShift p := by
  have hl := l.shift_le_high j
  have hs := fast_mean_high_room i j p hi hj hij
  change meanShift i+_+1 < _
  omega

/-- For `i + j = p + 1` a corrector times any piece leaves room below the
mean force shift. -/
theorem fast_corrector_shift_room (l : KnownPiece) (i j p : ℕ)
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hij : i + j = p + 1) :
    KnownPiece.corrector.shift i+l.shift j+1 < meanForceShift p := by
  have hl := l.shift_le_high j
  have hs := fast_corrector_high_room i j p hi hj hij
  change highShift (i-1)+_+1 < _
  omega

/-- For `i + j = p` the product of two envelopes is at most the mean profile
of grade `p`. -/
private theorem envelope_slow_mean (k l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j = p) (t : K) :
    k.envelope S i t*l.envelope S j t ≤ S.mean p t := by
  have hbound := weighted_mean_mul_le (S.growth t) S.H0
    (S.growth_pos t).le (S.growth_le t) S.H0_one_le
  cases k <;> cases l <;> dsimp only [envelope]
  all_goals first
    | simpa only [Scales.high_apply, Scales.mean_apply, highScale, pow_one, pow_zero, one_mul] using
        hbound 1 1 0 i j p (by omega) (by omega)
    | simpa only [Scales.high_apply, Scales.mean_apply, highScale, pow_one, pow_zero, one_mul] using
        hbound 0 1 0 i j p (by omega) (by omega)
    | simpa only [Scales.high_apply, Scales.mean_apply, highScale, pow_one, pow_zero, one_mul] using
        hbound 0 0 0 i j p (by omega) (by omega)
    | simpa only [Scales.high_apply, Scales.mean_apply, highScale, pow_one, pow_zero, one_mul] using
        hbound 1 0 0 i j p (by omega) (by omega)

/-- For `i + j = p`, unless both pieces are mean pieces, the product of two
envelopes is at most the high profile of grade `p`. -/
private theorem envelope_slow_high (k l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j = p)
    (hhigh : ¬ (k = .mean ∧ l = .mean)) (t : K) :
    k.envelope S i t*l.envelope S j t ≤ S.high p t := by
  have hbound := weighted_mean_mul_le (S.growth t) S.H0
    (S.growth_pos t).le (S.growth_le t) S.H0_one_le
  cases k <;> cases l <;> dsimp only [envelope]
  all_goals first
    | simpa only [Scales.high_apply, Scales.mean_apply, highScale, pow_one, pow_zero, one_mul] using
        hbound 1 1 1 i j p (by omega) (by omega)
    | simpa only [Scales.high_apply, Scales.mean_apply, highScale, pow_one, pow_zero, one_mul] using
        hbound 0 1 1 i j p (by omega) (by omega)
    | simpa only [Scales.high_apply, Scales.mean_apply, highScale, pow_one, pow_zero, one_mul] using
        hbound 1 0 1 i j p (by omega) (by omega)
    | exact (hhigh ⟨rfl, rfl⟩).elim

/-- For `i + j = p` the product of two piece profiles is at most the mean
profile of grade `p`. -/
theorem slow_profile_mean (k l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j = p) (t : K) :
    k.profile S i t*l.profile S j t ≤ S.mean p t :=
  (mul_le_mul (k.profile_le_envelope S i t) (l.profile_le_envelope S j t)
    (l.profile_pos S j t).le (k.envelope_pos S i t).le).trans
      (envelope_slow_mean k l S i j p hi hj hij t)

/-- For `i + j = p`, unless both pieces are mean pieces, the product of two
piece profiles is at most the high profile of grade `p`. -/
theorem slow_profile_high (k l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j = p)
    (hhigh : ¬ (k = .mean ∧ l = .mean)) (t : K) :
    k.profile S i t*l.profile S j t ≤ S.high p t :=
  (mul_le_mul (k.profile_le_envelope S i t) (l.profile_le_envelope S j t)
    (l.profile_pos S j t).le (k.envelope_pos S i t).le).trans
      (envelope_slow_high k l S i j p hi hj hij hhigh t)

/-- For `i + j = p + 1` a mean profile times a non-mean profile is at most
the high profile of grade `p`. -/
theorem fast_mean_profile_high (l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hl : l ≠ .mean) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j = p + 1) (t : K) :
    KnownPiece.mean.profile S i t*l.profile S j t ≤ S.high p t :=
  (mul_le_mul_of_nonneg_left (l.profile_le_high S j hl t) (S.mean_pos i t).le).trans_eq
    (fast_mean_high (S.growth t) S.H0 i j p hi hj hij)

/-- For `i + j = p + 1` a corrector profile times a non-mean profile is at
most the mean profile of grade `p`. -/
theorem fast_corrector_profile_mean (l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hl : l ≠ .mean) (hi : 2 ≤ i) (hj : 1 ≤ j) (hij : i + j = p + 1) (t : K) :
    KnownPiece.corrector.profile S i t*l.profile S j t ≤ S.mean p t := by
  refine (mul_le_mul_of_nonneg_left (l.profile_le_high S j hl t)
    (S.high_pos (i-1) t).le).trans ?_
  simpa only [Scales.high_apply, Scales.mean_apply, highScale, pow_one, pow_zero, one_mul] using
    weighted_mean_mul_le (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t)
      S.H0_one_le 1 1 0 (i-1) j p (by omega) (by omega)

/-- For `i + j = p + 1` a corrector profile times a non-mean profile is at
most the high profile of grade `p`. -/
theorem fast_corrector_profile_high (l : KnownPiece) (S : Scales K) (i j p : ℕ)
    (hl : l ≠ .mean) (hi : 2 ≤ i) (hj : 1 ≤ j) (hij : i + j = p + 1) (t : K) :
    KnownPiece.corrector.profile S i t*l.profile S j t ≤ S.high p t := by
  refine (mul_le_mul_of_nonneg_left (l.profile_le_high S j hl t)
    (S.high_pos (i-1) t).le).trans ?_
  simpa only [Scales.high_apply, Scales.mean_apply, highScale, pow_one, pow_zero, one_mul] using
    weighted_mean_mul_le (S.growth t) S.H0 (S.growth_pos t).le (S.growth_le t)
      S.H0_one_le 1 1 1 (i-1) j p (by omega) (by omega)

end Euler.PacketCylinderField.KnownPiece
