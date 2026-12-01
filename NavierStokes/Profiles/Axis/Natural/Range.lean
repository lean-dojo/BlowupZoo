/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Axis.Natural.Data.Basic

/-!
# Cutoff choices on the full axis parameter range

The parameter range `NaturalAxisRange.Parameters` of Section B.1 and its qualitative lemmas,
among them the unique zero `η₀` of `H∗` (`NaturalAxisRange.exists_unique_root`) and the bound
`Z∗(η₀) > j/5` for pressures with `P ≤ -1` and `P' ≤ 0` (`NaturalAxisRange.Z_at_root_lower`),
live in `Profiles/Axis/Natural/Data/Basic.lean`. For an ideal-prefix pressure datum,
`ideal_prefix_cutoff_parameters` supplies the cutoff parameters `δ∗, σ∗` of (B.2). The complete
axis source used by the base profile exceeds `2.9` on `[-1, 1]` (`base_source_lower`).

## Main results

* `ideal_prefix_cutoff_parameters`: the cutoff parameters for the ideal-prefix pressure datum.
* `base_source_lower`: the lower bound on the complete axis source `-W∗ - h(1 - 2ηU∗)`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section B.1: the choice of `δ∗` and then `σ∗` in (B.2).
-/

public section

noncomputable section

namespace NavierStokes.NaturalAxisRange

open Set NaturalAxisData
open scoped ContDiff Topology

/-- On the range of Section B.1, the pressure datum with an ideal prefix yields the cutoff
parameters of (B.2). -/
theorem ideal_prefix_cutoff_parameters {h j : ℝ} (p : Parameters h j)
    {g a : ℝ → ℝ} {cap B : ℝ}
    (hp : PressureDatum.Admissible g a cap) (hB : 2 ≤ B)
    (hg : ∀ y ≤ 0, g y = B ^ 2 * Real.exp ((1 / 5 : ℝ) * y))
    (ha : ∀ y ≤ 0, a y = 1) :
    ∃ δ σ : ℝ, 0 < δ ∧ 0 < σ ∧
      (∀ η ∈ Icc (-1 : ℝ) 1,
        |Z h j (PressureDatum.pressure g a) η| ≤ δ → 99 / 100 < chi h j σ η) ∧
      ContDiff ℝ ∞ (chi h j σ) :=
  exists_cutoff_parameters p (pressureData_of_ideal_prefix hp hB hg ha)

/-- On the range of Section B.1, the complete axis source `-W∗ - h(1 - 2ηU∗)` exceeds `2.9`
on `[-1, 1]`. -/
theorem base_source_lower {h j η : ℝ} (p : Parameters h j)
    (hη : η ∈ Icc (-1 : ℝ) 1) :
    (29 / 10 : ℝ) < -W h j η - h * (1 - 2 * η * U j η) := by
  have he : -W h j η - h * (1 - 2 * η * U j η) = 3 - h + j * η := by
    unfold W U d D
    ring
  rw [he]
  have hm := mul_nonneg p.j_pos.le (show 0 ≤ η + 1 by linarith [hη.1])
  nlinarith [p.h_le, p.j_le]

end NavierStokes.NaturalAxisRange
