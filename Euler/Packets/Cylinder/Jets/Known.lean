/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Jets.Spatial

/-!
# The known jets from the prefix fields

The known jets of grades below `p` in the expansion (3.34) are assembled from the high, mean and
corrector witnesses of the earlier profiles. No grade at or above `p` enters.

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

open Set Euler.PacketPointJets Euler.PacketProfileRecursion

/-- Field witnesses for the high, mean and corrector coefficients of the profiles below grade
`p`. -/
structure PrefixFields (P T : ℝ) [Fact (0 < P)] (p : ℕ) (a : ℕ → Profile) where
  /-- Witnesses of the high coefficients. -/
  high : ∀ i, i < p → Field P T (a i).high
  /-- Witnesses of the mean coefficients. -/
  mean : ∀ i, i < p → Field P T (a i).mean
  /-- Witnesses of the correctors. -/
  corrector : ∀ i, i < p → Field P T (a i).corrector

variable {P T : ℝ} [Fact (0 < P)] {p : ℕ} {a : ℕ → Profile}

/-- The known jet of grade `i` as a spatial jet field, built from the prefix fields. -/
@[expose]
def PrefixFields.knownJet (F : PrefixFields P T p a) (O : Operators) (hp : 1 ≤ p) (i : ℕ) :
    SpatialJetField P T (fun z ↦ knownJets O p a z i) := by
  classical
  by_cases hi : i < p
  · by_cases hz : i = 0
    · refine (SpatialJetField.zero P T).congr ?_
      intro t x θ
      simp [knownJets, history, velocityJet, hz, show 0 < p by omega]
    · let G := ((SpatialJetField.ofField O.interval (F.high i hi)).add
        (SpatialJetField.ofField O.interval (F.mean i hi))).add
        (SpatialJetField.ofField O.interval (F.corrector (i-1) (by omega)))
      refine G.congr ?_
      intro t x θ
      simp only [knownJets, history, hi, ite_true, velocityJet, hz, ite_false]
      rfl
  · by_cases he : i = p
    · refine (SpatialJetField.ofField O.interval (F.corrector (p-1) (by omega))).congr ?_
      intro t x θ
      simp [knownJets, history, he]
    · refine (SpatialJetField.zero P T).congr ?_
      intro t x θ
      simp only [knownJets, history, hi, ite_false, he]
      rfl

end Euler.PacketCylinderField
