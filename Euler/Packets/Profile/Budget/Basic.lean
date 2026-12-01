/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Budgets.BoundTransfer
public import Euler.Packets.Profile.Regularity
public import Euler.Packets.Known.Piece.Bounds

/-!
# Word budgets of a profile

A profile budget bounds every coefficient of a grade `p` profile, and its time derivative, after
division by the time profile of that grade: the high part and corrector by `S.high p` with shift
`highShift p`, the mean by `S.mean p` with shift `meanShift p`. Time-derivative witnesses are
unique on the closed interval, including at both endpoints, so budgets transfer between different
regularity witnesses of the same profile.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

section

namespace Euler.PacketCylinderField.TimeDerivative

open Set Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 < T}
  {raw raw₁ raw₂ : VectorField} {G H : Field P T raw}
  {G₁ : Field P T raw₁} {H₁ : Field P T raw₂}

/-- Two time derivatives of the same path agree pointwise. -/
theorem raw_eq (hG : TimeDerivative hT.le G G₁) (hH : TimeDerivative hT.le H H₁)
    (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) : raw₁ (t, (x, θ)) = raw₂ (t, (x, θ)) :=
  (G.slicedJet_temporal hT G₁ hG t x θ).symm.trans (H.slicedJet_temporal hT H₁ hH t x θ)

end Euler.PacketCylinderField.TimeDerivative

end

section

/-! The field estimates needed to close the recursive packet construction. -/

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketProfileRecursion Euler.PacketTimeProfile Euler.PacketShiftArithmetic

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T} {support : Set ℝ^3} {a : Profile}

/-- Normalized word bounds for all coefficients of a grade `p` profile. -/
structure ProfileBudget (G : ProfileRegularity P T hT support a)
    (S : Scales (Icc (0 : ℝ) T)) (R : ℝ) (p : ℕ) : Prop where
  /-- Word bound for the high coefficient normalized by its time profile. -/
  high : (G.high.normalized hT (S.high p) (S.high_pos p)).WordBound 6 R 1 (highShift p)
  /-- Word bound for the time derivative of the high coefficient. -/
  highDerivative : (G.highDerivative.normalized hT (S.high p) (S.high_pos p)).WordBound 6 R 1
      (highShift p)
  /-- Word bound for the mean coefficient normalized by its time profile. -/
  mean : (G.mean.normalized hT (S.mean p) (S.mean_pos p)).WordBound 6 R 1 (meanShift p)
  /-- Word bound for the time derivative of the mean coefficient. -/
  meanDerivative : (G.meanDerivative.normalized hT (S.mean p) (S.mean_pos p)).WordBound 6 R 1
      (meanShift p)
  /-- Word bound for the corrector. -/
  corrector : (G.corrector.normalized hT (S.high p) (S.high_pos p)).WordBound 6 R 1 (highShift p)
  /-- Word bound for the time derivative of the corrector. -/
  correctorDerivative :
      (G.correctorDerivative.normalized hT (S.high p) (S.high_pos p)).WordBound 6 R 1
    (highShift p)
  /-- Word bound for the high pressure gradient. -/
  pressure : (G.pressure.normalized hT (S.high p) (S.high_pos p)).WordBound 6 R 1 (highShift p)

/-- Word bounds of a normalized field transport along equal time profiles. -/
theorem Field.normalized_wordBound_congr {raw : VectorField}
    (A : Field P T raw) (hT : 0 ≤ T)
    (g k : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t) (hk : ∀ t, 0 < k t)
    (he : g = k) (q d : ℕ) (R C : ℝ)
    (hb : (A.normalized hT k hk).WordBound q R C d) :
    (A.normalized hT g hg).WordBound q R C d := by
  subst k
  exact hb

namespace ProfileBudget

variable {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}

/-- Equal profiles have the same budget, independently of the chosen regularity witnesses. -/
theorem transfer {p : ℕ} {b : Profile} {support' : Set ℝ^3} (hTpos : 0 < T)
    {G : ProfileRegularity P T hT support a} (hG : ProfileBudget G S R p)
    (H : ProfileRegularity P T hT support' b) (he : a = b) : ProfileBudget H S R p := by
  subst b
  exact
    { high := hG.high.normalized_of_raw_eq H.high hT (S.high p) (S.high_pos p) (fun _ _ _ ↦ rfl)
      mean := hG.mean.normalized_of_raw_eq H.mean hT (S.mean p) (S.mean_pos p) (fun _ _ _ ↦ rfl)
      corrector :=
          hG.corrector.normalized_of_raw_eq H.corrector hT (S.high p) (S.high_pos p)
              (fun _ _ _ ↦ rfl)
      pressure :=
          hG.pressure.normalized_of_raw_eq H.pressure hT (S.high p) (S.high_pos p)
              (fun _ _ _ ↦ rfl)
      highDerivative :=
          hG.highDerivative.normalized_of_raw_eq H.highDerivative hT (S.high p) (S.high_pos p)
        (TimeDerivative.raw_eq (hT := hTpos) H.high_time G.high_time)
      meanDerivative :=
          hG.meanDerivative.normalized_of_raw_eq H.meanDerivative hT (S.mean p) (S.mean_pos p)
        (TimeDerivative.raw_eq (hT := hTpos) H.mean_time G.mean_time)
      correctorDerivative :=
          hG.correctorDerivative.normalized_of_raw_eq H.correctorDerivative hT (S.high p)
        (S.high_pos p) (TimeDerivative.raw_eq (hT := hTpos) H.corrector_time G.corrector_time) }

end ProfileBudget
end Euler.PacketCylinderField

end

end
