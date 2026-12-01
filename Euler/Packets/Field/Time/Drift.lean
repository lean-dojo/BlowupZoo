/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Field.Sobolev.Budget
public import Euler.Analysis.Cylinder.Lifted.VelocitySplit

/-!
# Drift norms of packet fields

A bounded linear map `L` acts on each Sobolev coordinate of a packet field by composition, so the
tower of `G.map L` has words `L ∘ w`. The drift operator of the transport velocity `κ m` then
costs at most `3 |κ|` times the corresponding norm, at every level, block and weight. Together
with a separate word bound on the normal component, this gives the small drift budget of the
nonlinear correction.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.CylinderSmoothOrbit Euler.ParameterWordGevrey Euler.LpCylinderTranslation
  Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

/-- The Sobolev word of the tower is the word derivative of the orbit. -/
private theorem toFieldTower_word_eq (G : Field P T raw) (s n : ℕ) (hn : n ≤ s)
    (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) :
    (toJet P (G.toFieldTower.realization s t)).word w =
      wordDerivative standardDirection (fun a : LiftTangent ↦ translate P a (G.path t)) w 0 := by
  rw [toJet_word P _ hn]
  exact sobolev_coordinate P s (G.path t) (path_evaluation_smooth P G.path G.orbit t)
    ⟨⟨n, by omega⟩, w⟩

/-- The Sobolev words of `G.map L` are the words of `G` composed with `L`. -/
private theorem toFieldTower_word_map (G : Field P T raw) (L : ℝ^3 →L[ℝ] ℝ^3)
    (s n : ℕ) (hn : n ≤ s) (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) :
    (toJet P ((G.map L).toFieldTower.realization s t)).word w =
      L.compLpL 2 (liftMeasure P) ((toJet P (G.toFieldTower.realization s t)).word w) := by
  rw [(G.map L).toFieldTower_word_eq s n hn w t, G.toFieldTower_word_eq s n hn w t]
  have he : (fun a : LiftTangent ↦ translate P a ((G.map L).path t)) =
      (Euler.CylinderConstantMap.map P L) ∘ (fun a : LiftTangent ↦ translate P a (G.path t)) := by
    funext a
    exact (Euler.CylinderConstantMap.map_translation P L a (G.path t)).symm
  rw [he]
  exact wordDerivative_comp_clm standardDirection (Euler.CylinderConstantMap.map P L)
    (fun a : LiftTangent ↦ translate P a (G.path t))
    (path_evaluation_smooth P G.path G.orbit t) w 0

end Euler.PacketCylinderField.Field

end

/-! The small drift budget from the packet's spatial and normal
word bounds, with the same radius and no full-velocity substitution. -/

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set Finset Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SobolevDriftNorm Euler.SobolevTransport Euler.FunctionalVelocity Euler.LiftedVelocitySplit
  Euler.PacketProfileRecursion Euler.PacketWeights Euler.SobolevGevreyOperators
  Euler.JetProductBounds Euler.H6Pressure

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

/-- The drift level norm is at most `3 |κ|` times the level norm plus the level norm of the normal
component. -/
private theorem toFieldTower_driftLevel_le (G : Field P T raw) (κ : ℝ) (m : ℝ^3)
    (s n : ℕ) (hn : n ≤ s) (t : Icc (0 : ℝ) T) :
    driftLevelNorm P n (velocityMap (velocityComponents κ m)) (G.toFieldTower.realization s t) ≤
      3 * |κ| * levelNorm P (toJet P (G.toFieldTower.realization s t)) n +
        levelNorm P (toJet P ((G.map (normalComponentMap m)).toFieldTower.realization s t)) n := by
  rw [levelNorm_eq_words, levelNorm_eq_words, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [G.toFieldTower_word_map (normalComponentMap m) s n hn w t]
  exact velocityMap_L2_bound P κ m ((toJet P (G.toFieldTower.realization s t)).word w)

/-- The drift block norm is at most `3 |κ|` times the block norm plus the block norm of the normal
component. -/
private theorem toFieldTower_driftBlock_le (G : Field P T raw) (κ : ℝ) (m : ℝ^3)
    (s q n : ℕ) (hn : n + q ≤ s) (t : Icc (0 : ℝ) T) :
    driftBlockNorm P q n (velocityMap (velocityComponents κ m)) (G.toFieldTower.realization s t) ≤
      3 * |κ| * blockNorm P (toJet P (G.toFieldTower.realization s t)) q n +
        blockNorm P (toJet P ((G.map (normalComponentMap m)).toFieldTower.realization s t)) q n :=
            by
  unfold driftBlockNorm blockNorm
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  exact G.toFieldTower_driftLevel_le κ m s (n+r) (by have := mem_range.mp hr; omega) t

/-- The weighted drift norm is at most `3 |κ|` times the weighted norm plus the weighted norm of
the normal component. -/
private theorem toFieldTower_weightedDrift_le (G : Field P T raw) (κ : ℝ) (m : ℝ^3)
    (s q N : ℕ) (hN : N + q ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (t : Icc (0 : ℝ) T) :
    weightedDriftNorm P q N ρ (velocityMap (velocityComponents κ m))
        (G.toFieldTower.realization s t) ≤
      3 * |κ| * weightedNorm P q N ρ (G.toFieldTower.realization s t) +
        weightedNorm P q N ρ ((G.map (normalComponentMap m)).toFieldTower.realization s t) := by
  unfold weightedDriftNorm weightedNorm
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have h := mul_le_mul_of_nonneg_left
    (G.toFieldTower_driftBlock_le κ m s q n (by have := mem_range.mp hn; omega) t)
    (weight_pos hρ n).le
  exact h.trans_eq (by ring)

/-- For `ρ R ≤ 1/2`, word bounds `A₀` on the field and `A₁` on its normal component bound the
weighted drift norm by `2 (3 |κ| A₀ + A₁)`. -/
theorem WordBound.toFieldTower_weightedDrift_le_two
    {G : Field P T raw} {q : ℕ} {R A₀ A₁ : ℝ}
    (hG : G.WordBound q R A₀ 0) (κ : ℝ) (m : ℝ^3)
    (hNrm : (G.map (normalComponentMap m)).WordBound q R A₁ 0)
    (hR : 0 ≤ R) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (s N : ℕ) (hN : N + q ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ * R ≤ 1 / 2)
    (t : Icc (0 : ℝ) T) :
    weightedDriftNorm P q N ρ (velocityMap (velocityComponents κ m))
      (G.toFieldTower.realization s t) ≤ 2 * (3 * |κ| * A₀ + A₁) := by
  have hz := hG.toFieldTower_weightedNorm_le_two hR hA₀ s N hN ρ hρ hsmall t
  have hn := hNrm.toFieldTower_weightedNorm_le_two hR hA₁ s N hN ρ hρ hsmall t
  exact (G.toFieldTower_weightedDrift_le κ m s q N hN ρ hρ t).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hz (by positivity)) hn).trans_eq (by ring))

end Euler.PacketCylinderField.Field

end
