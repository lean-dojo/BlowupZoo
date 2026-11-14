/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Field.Unique

public import Euler.Packets.Known.Piece.Scales
import Euler.Packets.Cylinder.High.PartBounds

/-!
# Bounds on the known pieces

The known forcing (3.36) is built from masked fields. `PrefixBound` records normalized word
bounds of amplitude one for the high, mean and corrector fields of a prefix, and
`PrefixBound.piece` and `PrefixBound.pieceJet` deduce the same bound for every known piece and
its jet.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketProfileRecursion Euler.PacketTimeProfile Euler.PacketShiftArithmetic

variable {P T : ℝ} [Fact (0 < P)] {p : ℕ} {a : ℕ → Profile}

/-- Normalized word bounds of amplitude one for the high, mean and corrector
fields of a prefix, at the shifts of their grades. -/
structure PrefixBound (F : PrefixFields P T p a) (hT : 0 ≤ T)
    (S : Scales (Icc (0 : ℝ) T)) (R : ℝ) : Prop where
  /-- For each oscillatory grade 1 ≤ i < p, normalization by its high scale gives a base-six
  word bound with unit amplitude, radius R and shift 100i-80. -/
  high : ∀ i (hi : i < p), 1 ≤ i →
    ((F.high i hi).normalized hT (S.high i) (S.high_pos i)).WordBound 6 R 1 (highShift i)
  /-- For each mean grade 2 ≤ i < p, normalization by its mean scale gives a base-six word bound
  with unit amplitude, radius R and shift 100i-140. -/
  mean : ∀ i (hi : i < p), 2 ≤ i →
    ((F.mean i hi).normalized hT (S.mean i) (S.mean_pos i)).WordBound 6 R 1 (meanShift i)
  /-- For each corrector grade 1 ≤ i < p, normalization by its high scale gives a base-six word
  bound with unit amplitude, radius R and shift 100i-80. -/
  corrector : ∀ i (hi : i < p), 1 ≤ i →
    ((F.corrector i hi).normalized hT (S.high i) (S.high_pos i)).WordBound 6 R 1 (highShift i)

namespace PrefixBound

variable {F : PrefixFields P T p a} {hT : 0 ≤ T}
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ} (B : PrefixBound F hT S R)

include B

/-- Every normalized known piece has word amplitude one at its shift. Pieces
outside their active grades vanish. -/
theorem piece (hR : 0 ≤ R) (k : KnownPiece) (i : ℕ) :
    ((F.piece k i).normalized hT (k.profile S i) (k.profile_pos S i)).WordBound 6 R 1 (k.shift i) :=
        by
  by_cases hi : k.Active p i
  · cases k with
    | high =>
      have hb := B.high i hi.2 hi.1
      apply hb.of_path_eq
      apply Field.path_eq_of_raw_eq
      intro t x θ
      change (S.high i (projIcc 0 T hT t))⁻¹ • (a i).high (t, (x, θ)) =
        (S.high i (projIcc 0 T hT t))⁻¹ • KnownPiece.high.raw p a i (t, (x, θ))
      simp only [KnownPiece.raw, hi, ite_true]
    | mean =>
      have hb := B.mean i hi.2 hi.1
      apply hb.of_path_eq
      apply Field.path_eq_of_raw_eq
      intro t x θ
      change (S.mean i (projIcc 0 T hT t))⁻¹ • (a i).mean (t, (x, θ)) =
        (S.mean i (projIcc 0 T hT t))⁻¹ • KnownPiece.mean.raw p a i (t, (x, θ))
      simp only [KnownPiece.raw, hi, ite_true]
    | corrector =>
      have hip : i-1 < p := by simp only [KnownPiece.Active] at hi; omega
      have hi1 : 1 ≤ i-1 := by simp only [KnownPiece.Active] at hi; omega
      have hb := B.corrector (i-1) hip hi1
      apply hb.of_path_eq
      apply Field.path_eq_of_raw_eq
      intro t x θ
      change (S.high (i-1) (projIcc 0 T hT t))⁻¹ • (a (i-1)).corrector (t, (x, θ)) =
        (S.high (i-1) (projIcc 0 T hT t))⁻¹ • KnownPiece.corrector.raw p a i (t, (x, θ))
      simp only [KnownPiece.raw, hi, ite_true]
  · have hz : ∀ (t : Icc (0 : ℝ) T) x θ, k.raw p a i (t, (x, θ)) = 0 := by
      intro t x θ
      simp only [KnownPiece.raw, hi, ite_false, Pi.zero_apply]
    exact (Field.wordBound_normalized_of_zero (F.piece k i) hz hT
      (k.profile S i) (k.profile_pos S i) 6 R (k.shift i)).mono_amplitude hR zero_le_one

/-- The normalized jet of a known piece has the same bound as the piece. -/
theorem pieceJet (hR : 0 ≤ R) (O : Operators) (k : KnownPiece) (i : ℕ) :
    ((F.pieceJet O k i).field.normalized hT (k.profile S i) (k.profile_pos S i)).WordBound 6 R 1
      (k.shift i) := B.piece hR k i

end PrefixBound
end Euler.PacketCylinderField
