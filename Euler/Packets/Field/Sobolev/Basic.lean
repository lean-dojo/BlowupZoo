/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Sobolev.Classical.WordBounds

public import Euler.Packets.Field.Tower

/-!
# Word blocks of a packet field as Sobolev blocks

The correction energy measures a field through the level and block norms of its Sobolev jet. For
a packet field these norms are the ordered-word sums and blocks of its translation orbit,
and the Sobolev derivative in direction `i` is the tower of the derivative field. The four
coordinate derivatives together spend one level of the word budget.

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

open Set Finset Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.CylinderSmoothOrbit Euler.PacketProfileRecursion Euler.ParameterWordGevrey
  Euler.LpCylinderTranslation Euler.JetProductBounds Euler.H6Pressure

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

/-- The Sobolev derivative of the tower is the tower of the derivative field. -/
private theorem toFieldTower_derivative (G : Field P T raw) (s : ℕ) (i : Fin 4)
    (t : Icc (0 : ℝ) T) :
    derivativeOperator P s i (G.toFieldTower.realization (s+1) t) =
      (G.derivative i).toFieldTower.realization s t := by
  apply value_injective P
  rw [(G.derivative i).toFieldTower_value]
  exact wordPath_eq_sobolev P G.path G.orbit s (fun _ : Fin 1 ↦ i) t

/-- The level norm of the tower is the word sum of the orbit at that time. -/
private theorem toFieldTower_levelNorm_eq (G : Field P T raw) (s n : ℕ) (hn : n ≤ s)
    (t : Icc (0 : ℝ) T) :
    levelNorm P (toJet P (G.toFieldTower.realization s t)) n =
      wordSum standardDirection (fun a : LiftTangent ↦ translate P a (G.path t)) n 0 := by
  rw [levelNorm_eq_words]
  apply sum_congr rfl
  intro w _
  rw [toJet_word P _ hn]
  exact congrArg norm (sobolev_coordinate P s (G.path t)
    (path_evaluation_smooth P G.path G.orbit t) ⟨⟨n, by omega⟩, w⟩)

/-- The block norm of the tower is the word block of the orbit at that time. -/
private theorem toFieldTower_blockNorm_eq (G : Field P T raw) (s q n : ℕ) (hn : n + q ≤ s)
    (t : Icc (0 : ℝ) T) :
    blockNorm P (toJet P (G.toFieldTower.realization s t)) q n =
      block standardDirection q (fun a : LiftTangent ↦ translate P a (G.path t)) n 0 := by
  rw [block_eq_sum_levels standardDirection q _ (path_evaluation_smooth P G.path G.orbit t)]
  apply sum_congr rfl
  intro r hr
  exact G.toFieldTower_levelNorm_eq s (n+r) (by have := mem_range.mp hr; omega) t

/-- The block norm of the tower at time `t` is at most the word block of the whole path. -/
theorem toFieldTower_blockNorm_le (G : Field P T raw) (s q n : ℕ) (hn : n + q ≤ s)
    (t : Icc (0 : ℝ) T) :
    blockNorm P (toJet P (G.toFieldTower.realization s t)) q n ≤
      block standardDirection q (fun a : LiftTangent ↦ pathTranslate P a G.path) n 0 := by
  rw [G.toFieldTower_blockNorm_eq s q n hn t]
  rw [← classicalBlockSize_eq P q (G.path t) (path_evaluation_smooth P G.path G.orbit t) n]
  exact path_classicalBlockSize_le P q G.path G.orbit t n

/-- The block norms of the four coordinate derivatives sum to at most the word block of the path
one level higher, with no dimension factor. -/
theorem toFieldTower_derivative_block_sum_le (G : Field P T raw) (s q n : ℕ)
    (hn : n + q ≤ s) (t : Icc (0 : ℝ) T) :
    (∑ i : Fin 4, blockNorm P
      (toJet P (derivativeOperator P s i (G.toFieldTower.realization (s+1) t))) q n) ≤
      block standardDirection q (fun a : LiftTangent ↦ pathTranslate P a G.path) (n+1) 0 := by
  calc
    _ ≤ ∑ i : Fin 4, block standardDirection q
        (fun a : LiftTangent ↦ pathTranslate P a (G.derivative i).path) n 0 := by
      apply sum_le_sum
      intro i _
      rw [G.toFieldTower_derivative]
      exact (G.derivative i).toFieldTower_blockNorm_le s q n hn t
    _ = _ := by
      rw [block_succ standardDirection q _ G.orbit]
      apply sum_congr rfl
      intro i _
      have he : (fun a : LiftTangent ↦ pathTranslate P a (G.derivative i).path) =
          directional standardDirection (fun a : LiftTangent ↦ pathTranslate P a G.path) i :=
        funext (derivativePath_translation P G.path G.orbit i)
      rw [he]

end Euler.PacketCylinderField.Field
