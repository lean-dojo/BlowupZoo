/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Gluing.Elapsed.Basic
public import Euler.Analysis.Cylinder.Lp.Paths

/-!
# Naturality of the elapsed-time join

Bounded spatial maps and cylinder translations commute with the join of a history path and a forward
path. So smooth translation orbits of the two pieces give a smooth orbit of the join, and each
Sobolev word block of the join is at most the sum of the blocks of the pieces.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.ElapsedTimePathGluing

open Set ContinuousLinearMap Euler.PacketTimePathGluing Euler.ParameterWordGevrey
open scoped ContDiff

attribute [local instance] Euler.PacketTimePathGluing.compactInterval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
  (u : C(Icc (0 : ℝ) τ, E)) (v : C(Icc (0 : ℝ) (S - τ), E))
  (hm : u ⟨τ, hτ0, le_rfl⟩ = v ⟨0, le_rfl, sub_nonneg.mpr hτS⟩)

/-- A bounded spatial map commutes with the join. -/
private theorem join_map (L : E →L[ℝ] F) :
    L.compLeftContinuous ℝ (Icc (0 : ℝ) S) (join S τ hτ0 hτS u v hm) =
      join S τ hτ0 hτS (L.compLeftContinuous ℝ (Icc (0 : ℝ) τ) u)
        (L.compLeftContinuous ℝ (Icc (0 : ℝ) (S - τ)) v) (congrArg L hm) := by
  apply ContinuousMap.ext
  intro t
  change L (if (t : ℝ) ≤ τ then u (projIcc 0 τ hτ0 t)
    else v (elapsedTime S τ (projIcc τ S hτS t))) =
      if (t : ℝ) ≤ τ then L (u (projIcc 0 τ hτ0 t))
        else L (v (elapsedTime S τ (projIcc τ S hτS t)))
  split <;> rfl

end Euler.ElapsedTimePathGluing

namespace Euler.LpCylinderTranslation

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.ElapsedTimePathGluing
  Euler.ParameterWordGevrey
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (S τ : ℝ) (hτ0 : 0 ≤ τ) (hτS : τ ≤ S)
  (u : C(Icc (0 : ℝ) τ, CylinderL2 P V)) (v : C(Icc (0 : ℝ) (S - τ), CylinderL2 P V))
  (hm : u ⟨τ, hτ0, le_rfl⟩ = v ⟨0, le_rfl, sub_nonneg.mpr hτS⟩)

/-- Translation commutes with the join. -/
private theorem join_translation (a : LiftTangent) :
    pathTranslate P a (join S τ hτ0 hτS u v hm) =
      join S τ hτ0 hτS (pathTranslate P a u) (pathTranslate P a v)
        (congrArg (translate P a) hm) :=
  join_map S τ hτ0 hτS u v hm (translate P a).toContinuousLinearMap

variable (hu : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a u))
  (hv : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a v))

include hu hv in
/-- The translation orbit of the join is smooth when those of the pieces are. -/
theorem join_orbit_contDiff :
    ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (join S τ hτ0 hτS u v hm)) := by
  have he : (fun a ↦ pathTranslate P a (join S τ hτ0 hτS u v hm)) =
      fun a ↦ join S τ hτ0 hτS (pathTranslate P a u) (pathTranslate P a v)
        (congrArg (translate P a) hm) := funext (join_translation P S τ hτ0 hτS u v hm)
  rw [he]
  exact join_contDiff S τ hτ0 hτS (fun a ↦ pathTranslate P a u) (fun a ↦ pathTranslate P a v)
    hu hv (fun a ↦ congrArg (translate P a) hm)

include hu hv in
/-- The word block of the join is at most the sum of the blocks of the pieces. -/
theorem join_orbit_block {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) (q n : ℕ)
    (a : LiftTangent) :
    block directions q (fun b ↦ pathTranslate P b (join S τ hτ0 hτS u v hm)) n a ≤
      block directions q (fun b ↦ pathTranslate P b u) n a +
        block directions q (fun b ↦ pathTranslate P b v) n a := by
  have he : (fun b ↦ pathTranslate P b (join S τ hτ0 hτS u v hm)) =
      fun b ↦ join S τ hτ0 hτS (pathTranslate P b u) (pathTranslate P b v)
        (congrArg (translate P b) hm) := funext (join_translation P S τ hτ0 hτS u v hm)
  rw [he]
  exact join_block_bound S τ hτ0 hτS (fun b ↦ pathTranslate P b u) (fun b ↦ pathTranslate P b v)
    hu hv (fun b ↦ congrArg (translate P b) hm) directions q n a

end Euler.LpCylinderTranslation
