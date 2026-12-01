/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Correction.Small.Scales
public import Euler.Packets.Field.Sobolev.Budget

/-!
# Residual of a small static field

For a smooth cylinder field `G` scaled by `ε`, the residual of the static approximation `εG` is its
spatial convection `(εG · ∇)(εG)`. From a word bound on `G` at order six, the residual has a word
bound with one derivative shift and the constant `9 C_prod (ε C)²`. At any radius `ρ` with
`ρ R ≤ 1/2` its weighted norm is at most `ε² (1 + 108 C_prod C² R)`, where `108 = 12 · 9` comes from
the geometric sum and the product constant.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.6 and 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5, 10 and 16.1.
-/

public section

noncomputable section

namespace Euler.SmallCorrection

open Set Finset Euler.PacketCylinderField Euler.PacketProfileRecursion Euler.SobolevGevreyOperators
  Euler.CylinderPathProduct Euler.ConstantCorrection Euler.AllOrderCorrectionData

variable (P : ℝ) [Fact (0 < P)]

/-- The residual cost `1 + 108 C_prod C² R`. -/
def residualCost (C R : ℝ) : ℝ := 1+108*productBlockConstant P*C^2*R

/-- The residual cost is positive. -/
theorem residualCost_pos (C R : ℝ) (hR : 0 ≤ R) : 0 < residualCost P C R := by
  have hp := productBlockConstant_nonneg P
  unfold residualCost
  positivity

variable {P} {T : ℝ} {raw : VectorField} (G : Field P T raw)

/-- The residual of the static approximation `εG`: its spatial convection. -/
@[expose] def residual (ε : ℝ) := (G.smul ε).spatialTransport (G.smul ε)

/-- Constant correction data for the approximation `εG` and its convection residual. -/
@[expose] def input (ε : ℝ) : Data P T :=
  data P (G.smul ε).toFieldTower (residual G ε).toFieldTower

/-- A word bound with one factorial shift gives weighted norm at most `12 A R` when `ρ R ≤ 1/2`. -/
private theorem weighted_shift_one {q : ℕ} {R A : ℝ}
    (hG : G.WordBound q R A 1) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (s N : ℕ) (hN : N + q ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (hsmall : ρ * R ≤ 1 / 2) (t : Icc (0 : ℝ) T) :
    weightedNorm P q N ρ (G.toFieldTower.realization s t) ≤ 12*A*R := by
  have h := hG.toFieldTower_weightedNorm_le s N hN ρ hρ t
  simp_rw [Field.weight_majorant_one] at h
  rw [← mul_sum] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (Field.square_geometric_le_twelve (ρ*R) (mul_nonneg hρ.le hR) hsmall (N+1)) hR)
    hA).trans_eq (by ring))

/-- Scaling by `ε ≥ 0` scales the word bound constant by `ε`. -/
theorem scaled_word {C R : ℝ} (hG : G.WordBound 6 R C 0) (ε : ℝ) (hε : 0 ≤ ε) :
    (G.smul ε).WordBound 6 R (ε*C) 0 := by
  simpa only [abs_of_nonneg hε] using hG.smul ε

/-- The convection residual has a word bound with constant `9 C_prod (ε C)²` and one shift. -/
private theorem residual_word {C R : ℝ} (hG : G.WordBound 6 R C 0)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 ≤ ε) :
    (residual G ε).WordBound 6 R (9*productBlockConstant P*(ε*C)*(ε*C)) 1 :=
  (scaled_word G hG ε hε).spatialTransport (scaled_word G hG ε hε) hR
    (mul_nonneg hε hC) (mul_nonneg hε hC)

/-- The weighted norm of the convection residual is at most `ε²` times the residual cost. -/
theorem residual_weighted {C R : ℝ} (hG : G.WordBound 6 R C 0)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 ≤ ε)
    (s N : ℕ) (hN : N + 6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (hsmall : ρ * R ≤ 1 / 2) (t : Icc (0 : ℝ) T) :
    weightedNorm P 6 N ρ ((residual G ε).toFieldTower.realization s t) ≤
      ε^2*residualCost P C R := by
  have hp := productBlockConstant_nonneg P
  have hh := weighted_shift_one (residual G ε) (residual_word G hG hC hR ε hε)
    hR (by positivity) s N hN ρ hρ hsmall t
  apply hh.trans
  unfold residualCost
  nlinarith only [sq_nonneg ε]

end Euler.SmallCorrection
