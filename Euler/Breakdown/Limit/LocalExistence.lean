/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Limits.Advection

public import Euler.Construction.Stage
import Euler.Construction.Parent.Evolution.Ordinary
import Euler.LocalTheory.Limits.LocalCauchy
public import Euler.Analysis.Smooth.L2.Series

/-!
# Local existence for the limit datum

A family of stages with convergent initial data gives an Euler solution on a positive time interval
for the limit datum. Only the common packet interval of the stages and their stability are
used. The solution is the limit of the stage solutions on that interval. This is the local
existence `T*(u₀) > 0` at the start of §6.2, which the paper takes from the local theory of §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 6.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.1 and 19.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Finset EulerLpTranslation EulerLpTranslation.SmoothL2Field

/-- Triangle inequality for the tensor norm of differences. -/
private theorem tensorNorm_sub_triangle (A B C : SmoothL2Field ℝ^3) (s : ℕ) :
    tensorNorm s (fieldSub A B) ≤ tensorNorm s (fieldSub A C)+tensorNorm s (fieldSub B C) := by
  simp only [tensorNorm, ← sum_add_distrib, jetLp_fieldSub]
  apply sum_le_sum
  intro n _
  calc
    ‖A.jetLp n-B.jetLp n‖ = ‖(A.jetLp n-C.jetLp n)-(B.jetLp n-C.jetLp n)‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _

end EulerOrdinarySobolev

namespace EulerPacketInduction.Stage

open Set Real Filter MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
  Euler.PhysicalL2Scaling EulerOrdinarySobolev Euler.PacketInductionScales
  Euler.PacketBaseGuardScales Euler.SmoothL2Series
open scoped Topology

variable {c B : ℝ} {S : Scales c B} (P : ∀ n, Stage S n) (u₀ : SmoothL2Field ℝ^3)
  (hinit : ∀ q, Tendsto (fun n ↦ derivativeSum q
    ((fun x ↦ (P n).state.evolution.velocity (0, x)) - u₀.field)) atTop (𝓝 0))

include hinit in
/-- The limit datum has an Euler evolution on a positive interval `[0, L]` with
`L ≤ S_base/12`. Every stage lives on `[0, S_base/12]` (`horizon_lower`), and the evolution is the
limit there of the stage solutions (`EulerOrdinarySobolev.exists_local_evolution_of_cauchy`). -/
theorem exists_local_evolution :
    ∃ L : ℝ, ∃ hL : 0 < L, L ≤ baseHorizon S.J S.X/12 ∧
      ∃ E : Evolution L hL.le, (E.velocity ⟨0, le_rfl, hL.le⟩).field=u₀.field := by
  let T := baseHorizon S.J S.X/12
  have hT : 0 < T := div_pos (baseHorizon_pos S.J S.one_le_J S.x_pos) (by norm_num)
  let V : ℕ → Evolution T hT.le := fun n ↦
    ((P n).state.regularity.ordinaryEvolution).restrictTime T hT.le (P n).horizon_lower.le
  have hv (n : ℕ) : ((V n).velocity ⟨0, le_rfl, hT.le⟩).field=
      fun x ↦ (P n).state.evolution.velocity (0, x) := by
    funext x
    exact ((P n).state.regularity.velocity_match ⟨0, le_rfl, (P n).parent.T_pos.le⟩ x).symm
  have herr (q : ℕ) : Tendsto (fun n ↦ tensorNorm q
      (fieldSub ((V n).velocity ⟨0, le_rfl, hT.le⟩) u₀)) atTop (𝓝 0) := by
    have heq (n : ℕ) : tensorNorm q (fieldSub ((V n).velocity ⟨0, le_rfl, hT.le⟩) u₀)=
        derivativeSum q ((fun x ↦ (P n).state.evolution.velocity (0, x))-u₀.field) := by
      rw [tensorNorm_eq_derivativeSum]
      congr 1
      funext x
      rw [fieldSub_field]
      exact congrArg (fun f : ℝ^3 → ℝ^3 ↦ f x-u₀.field x) (hv n)
    simpa only [heq] using hinit q
  have hCauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i, N ≤ i → ∀ j, N ≤ j →
      tensorNorm 3 (fieldSub ((V i).velocity ⟨0, le_rfl, hT.le⟩)
        ((V j).velocity ⟨0, le_rfl, hT.le⟩)) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((herr 3).eventually_le_const (by positivity : 0 < ε/2))
    refine ⟨N, ?_⟩
    intro i hi j hj
    have h := tensorNorm_sub_triangle ((V i).velocity ⟨0, le_rfl, hT.le⟩)
      ((V j).velocity ⟨0, le_rfl, hT.le⟩) u₀ 3
    linarith only [h, hN i hi, hN j hj]
  have hb : ∀ q, ∃ R : ℝ, ∀ n, tensorNorm q ((V n).velocity ⟨0, le_rfl, hT.le⟩) ≤ R := by
    intro q
    obtain ⟨R, hR⟩ := (herr q).bddAbove_range
    refine ⟨R+tensorNorm q u₀, ?_⟩
    intro n
    exact (tensorNorm_le_sub_add ((V n).velocity ⟨0, le_rfl, hT.le⟩) u₀ q).trans
      (add_le_add (hR (mem_range_self n)) le_rfl)
  have hu : Tendsto (fun n ↦ ((V n).velocity ⟨0, le_rfl, hT.le⟩).toLp) atTop (𝓝 u₀.toLp) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [tensorNorm_zero, toLp_fieldSub] using herr 0
  obtain ⟨L, hL, hLT, E, hE⟩ := exists_local_evolution_of_cauchy V hT hCauchy hb u₀.toLp hu
  refine ⟨L, hL, hLT, E, ?_⟩
  have hae : (E.velocity ⟨0, le_rfl, hL.le⟩).field=ᵐ[volume] u₀.field :=
    (E.velocity ⟨0, le_rfl, hL.le⟩).toLp_ae.symm.trans (hE ▸ u₀.toLp_ae)
  exact Measure.eq_of_ae_eq hae
      (E.velocity ⟨0, le_rfl, hL.le⟩).smooth.continuous u₀.smooth.continuous

end EulerPacketInduction.Stage
