/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.Recurrence

import Euler.Construction.Scales.Source.Choice.FromCosts
public import Euler.Construction.Scales.Costs.PressureSeries

/-!
# Choosing the common scales

One starting index `J` and one final base scale serve all at once: the geometric guards, the
pressure series, and any finite list of further frequency comparisons. The index is chosen
before the tolerance, so no comparison needs its own index. §5.5 of the Euler paper chooses the
starting scale in the same way.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.PacketCommonScaleChoice

open Real Filter Euler.Scale Euler.PacketSourceScaleChoice Euler.PacketSourceScaleNormalForm
  Euler.PacketSourceScaleGuards Euler.PacketPressureScale Euler.PacketGeometryLowBounds
open scoped Topology

/-- One starting index `J ≥ 3` works for every tolerance `η`: there are `X₀ ≥ 8` and
`δ ≤ min(η, 1/2)` such that every base scale `X ≥ X₀` satisfies the geometric bounds, makes each
listed cost series and the bad and good pressure series `δ`-small, and meets the stage guards for
all admissible `a` and `β`. -/
theorem exists_common_guards {ι : Type*} [Finite ι] (s : ι → CostSpec)
    (D : ℕ) (hD : 1000 ≤ D) (C c K CM CMn CHn cP : ℝ)
    (hC : 4 ≤ C) (hc : 0 ≤ c) (hK : 1 ≤ K)
    (hCM : 0 ≤ CM) (hCMn : 0 ≤ CMn) (hCHn : 0 ≤ CHn) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ η : ℝ, 0 < η → ∃ X₀ δ : ℝ,
      8 ≤ X₀ ∧ 0 < δ ∧ δ ≤ η ∧ δ ≤ 1/2 ∧
      ∀ X : ℝ, X₀ ≤ X →
        NormalFormBounds J D C c X δ ∧
        (∀ i, SmallSeries ((s i).cost J (scaleSequence J X)) δ) ∧
        SmallSeries (badCost J C CM CMn CHn cP (scaleSequence J X)) δ ∧
        SmallSeries (fun n ↦ 2*CM*goodRatio*goodCost J (scaleSequence J X) n) δ ∧
        ∀ a β : ℕ → ℝ, (∀ n, 1/2 ≤ a n) → (∀ n, a n ≤ 2) →
          (∀ n, 1/2 ≤ β n*scaleSequence J X n^2) →
          (∀ n, β n*scaleSequence J X n^2 ≤ 2) →
          ∀ n, StageGuards J D C c X K a β n := by
  have hC1 : 1 ≤ C := by linarith only [hC]
  let specs : Sum SourceCost ι → CostSpec
    | .inl i => sourceCostSpec C c hC1 60 i
    | .inr i => s i
  obtain ⟨J, hJ, hchoice⟩ := uniform_choice_all_scales specs D C CM CMn CHn cP
    (zero_le_one.trans hC1) hCM hCMn hCHn
  refine ⟨J, hJ, ?_⟩
  intro η hη
  let δ : ℝ := min η (min (1/2) (1/(1000000*K)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδη : δ ≤ η := min_le_left _ _
  have hδhalf : δ ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδK : 1000000*K*δ ≤ 1 := by
    have hh : δ ≤ 1/(1000000*K) := (min_le_right _ _).trans (min_le_right _ _)
    have hm := (le_div_iff₀ (show 0 < 1000000*K by positivity)).mp hh
    nlinarith only [hm]
  obtain ⟨Y, hY, hbounds⟩ := hchoice (δ/96) (by positivity)
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp
    ((baseErrorCost_tendsto_zero J D (by omega) hD C hC1).eventually_le_const
      (by positivity : 0 < δ/2))
  refine ⟨max Y Z, δ, hY.trans (le_max_left _ _), hδ, hδη, hδhalf, ?_⟩
  intro X hX
  have hXY : Y ≤ X := (le_max_left _ _).trans hX
  have hXZ : Z ≤ X := (le_max_right _ _).trans hX
  have hX8 : 8 ≤ X := hY.trans hXY
  have hX1 : 1 ≤ X := by linarith only [hX8]
  have hb := hbounds X hXY
  have hx1 : ∀ n, 1 ≤ scaleSequence J X n := quadratic_growth_one_le J (by omega)
    (scaleSequence J X) hX1 (scaleSequence_succ J X)
  have hn : UniformBounds J C c 60 (scaleSequence J X) (δ/32) := by
    apply uniformBounds_of_costs J hJ C c (δ/32) hC1 hc 60
      (scaleSequence J X) hx1
    intro i
    have hi := hb.2.2.1 (Sum.inl i)
    convert hi using 1
    ring
  have ha := normalFormBounds_of_uniform J D hJ C c X δ hC1 hc hX1 hδ.le
    hb.1 hb.2.1 (hZ X hXZ) hn
  have hweaken : δ/96 ≤ δ := by linarith only [hδ]
  refine ⟨ha, fun i ↦ (hb.2.2.1 (Sum.inr i)).weaken hweaken,
    hb.2.2.2.1.weaken hweaken, hb.2.2.2.2.weaken hweaken, ?_⟩
  intro a β ha₁ ha₂ hβ₁ hβ₂ n
  exact stage_guards J D hJ C c X K δ hC hX8 hK hδhalf hδK ha
    a β ha₁ ha₂ hβ₁ hβ₂ n

end Euler.PacketCommonScaleChoice
