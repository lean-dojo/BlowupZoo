/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.High.PartBounds

public import Euler.Packets.Known.Piece.Bounds
import Euler.Packets.Profile.CoarseBounds
import Euler.Packets.Cylinder.Budgets.BoundTransfer

/-!
# Bounds on the finite velocity jets

Every known piece of grade `i ≥ 1` is bounded by the coarse profile
`H0^(2i)`. The finite velocity jets, terminal corrector included, then have
word amplitude `3 H0^(2i)` at the high shift of their grade.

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

open Set Euler.PacketPointJets Euler.PacketProfileRecursion Euler.PacketTimeProfile
  Euler.PacketShiftArithmetic

/-- Every known piece profile of grade `i ≥ 1` is bounded by the coarse
profile `H0^(2i)`. -/
private theorem KnownPiece.profile_le_coarse {K : Type*} [TopologicalSpace K]
    (k : KnownPiece) (S : Scales K) (i : ℕ) (hi : 1 ≤ i) (t : K) :
    k.profile S i t ≤ S.H0^(2*i) := by
  apply (k.profile_le_envelope S i t).trans
  cases k <;> first | exact S.high_le_coarse i hi t | exact S.mean_le_coarse i t

namespace PrefixBound

variable {P T : ℝ} [Fact (0 < P)] {p : ℕ} {a : ℕ → Profile}
  {F : PrefixFields P T p a} {hT : 0 ≤ T} {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (B : PrefixBound F hT S R)

include B

/-- A known piece of grade `i ≥ 1` has word amplitude `H0^(2i)` with the
high shift of grade `i`. -/
private theorem wordBound_piece (hR : 1 ≤ R) (k : KnownPiece) (i : ℕ) (hi : 1 ≤ i) :
    (F.piece k i).WordBound 6 R (S.H0^(2*i)) (highShift i) := by
  have h :=
      (B.piece (zero_le_one.trans hR) k i).remove_profile hT (k.profile S i) (k.profile_pos S i)
    (S.H0^(2*i)) (k.profile_le_coarse S i hi)
  have h' : (F.piece k i).WordBound 6 R (S.H0^(2*i)) (k.shift i) := by simpa only [mul_one] using h
  exact h'.mono_shift hR (pow_nonneg S.H0_pos.le _) (k.shift_le_high i)

/-- The known jet of grade `i`, terminal corrector included, has word
amplitude `3 H0^(2i)`. -/
theorem knownJet_bound (O : Operators) (hp : 2 ≤ p) (hR : 1 ≤ R)
    (hc : (a 0).corrector = 0) (hb : (a 1).mean = 0) (i : ℕ) :
    (F.knownJet O (by omega) i).field.WordBound 6 R (3*S.H0^(2*i)) (highShift i) := by
  let J := F.knownJet O (by omega) i
  by_cases hi0 : i = 0
  · subst i
    have hz : ∀ (t : Icc (0 : ℝ) T) x θ, (knownJets O p a (t, (x, θ)) 0).1 = 0 := by
      intro t x θ
      simp [knownJets, history, velocityJet, show 0 < p by omega]
    exact (Field.wordBound_of_zero J.field hz 6 R (highShift 0)).mono_amplitude
      (zero_le_one.trans hR) (by norm_num : (0 : ℝ) ≤ 3*S.H0^(2*0))
  · have hi : 1 ≤ i := by omega
    have hhi := B.wordBound_piece hR .high i hi
    have hme := B.wordBound_piece hR .mean i hi
    have hco := B.wordBound_piece hR .corrector i hi
    have hs := (hhi.add hme).add hco
    have he : S.H0^(2*i)+S.H0^(2*i)+S.H0^(2*i) = 3*S.H0^(2*i) := by ring
    rw [he] at hs
    apply hs.of_raw_eq J.field
    intro t x θ
    exact congrArg Prod.fst (knownJets_eq_pieces O p hp a hc hb (t, (x, θ)) i)

end PrefixBound
end Euler.PacketCylinderField
