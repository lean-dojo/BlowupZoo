/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Bounds
public import DeGregorio.Stability.Nonlocal.Canonical.MomentDomains

/-!
# L² domains of the canonical normalized moments

The certified reserve traces at both singular endpoints are positive. Under
pointwise reserve positivity on `(0, 10)`, compactness therefore bounds the
reserve below by a positive constant, so division by its square root is
bounded. Multiplying the weight-only L² vectors by that bounded factor puts all
six fully normalized moments in L² on `(0, 10)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DeGregorio.Stability.Nonlocal.Canonical

open Profiles _root_.DeGregorio.LinearStability VelocityMoments EndpointReserve

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)
local notation "n₀" => numerators 10 (deriv f₀) originCutoff rightCutoff φ

/-- On an interval inside `(0, 10)` where the interaction reserve `R₀` is at least `ρ > 0`, every
numerator `n₀ i` divided by `√(R₀ φ)` is square integrable. The proof writes the quotient as
`(√R₀)⁻¹` times `n₀ i / √φ`: the first factor is bounded by `(√ρ)⁻¹`, and the second is square
integrable by `memLp_numerators_div_sqrt_weight`. -/
private theorem memLp_on_interval_of_reserve_floor {a b ρ : ℝ}
    (hab : Ioo a b ⊆ Ioo 0 10) (hρ : 0 < ρ)
    (hR : ∀ x ∈ Ioo a b, ρ ≤ R₀ x) (i : Fin 3 × Bool) :
    MemLp (fun x ↦ n₀ i x / √(R₀ x * φ x)) 2 (volume.restrict (Ioo a b)) := by
  have hpos (x : ℝ) (hx : x ∈ Ioo a b) : 0 < R₀ x := hρ.trans_le (hR x hx)
  have hc : ContinuousOn (fun x ↦ (√(R₀ x))⁻¹) (Ioo a b) :=
    ((continuousOn_interactionReserve.mono hab).sqrt).inv₀
      (fun x hx ↦ (Real.sqrt_pos.mpr (hpos x hx)).ne')
  have hf : MemLp (fun x ↦ (√(R₀ x))⁻¹) ⊤ (volume.restrict (Ioo a b)) := by
    apply memLp_top_of_bound (hc.aestronglyMeasurable measurableSet_Ioo) (√ρ)⁻¹
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_anti₀ (Real.sqrt_pos.mpr hρ) (Real.sqrt_le_sqrt (hR x hx))
  have hn := (memLp_numerators_div_sqrt_weight i).mono_measure
    (Measure.restrict_mono_set volume hab)
  apply (hf.mul hn).ae_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  dsimp only [Pi.mul_apply]
  rw [Real.sqrt_mul (hpos x hx).le]
  ring

/-- For the canonical profile, pointwise reserve positivity suffices for every
global normalized L² domain. The checked endpoint traces prevent degeneration
at the two ends, so this adds no separate quantitative reserve assumption. -/
theorem memLp_numerators_div_sqrt_reserve_weight
    (hR : ∀ x ∈ Ioo 0 10, 0 < R₀ x) (i : Fin 3 × Bool) :
    MemLp (fun x ↦ n₀ i x / √(R₀ x * φ x)) 2 (volume.restrict (Ioo 0 10)) := by
  have hc := continuousOn_Icc_extendFrom_Ioo continuousOn_interactionReserve
    tendsto_interactionReserve_origin tendsto_interactionReserve_left
  have hp : ∀ x ∈ Icc (0 : ℝ) 10, 0 < extendFrom (Ioo 0 10) R₀ x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hx0 | hx0
    · subst x
      rw [eq_lim_at_left_extendFrom_Ioo (by norm_num : (0 : ℝ) < 10)
        tendsto_interactionReserve_origin]
      linarith [one_lt_origin_reserve_trace]
    rcases eq_or_lt_of_le hx.2 with hx10 | hx10
    · subst x
      rw [eq_lim_at_right_extendFrom_Ioo (by norm_num : (0 : ℝ) < 10)
        tendsto_interactionReserve_left]
      linarith [right_reserve_trace_gt]
    rw [extendFrom_extends continuousOn_interactionReserve x ⟨hx0, hx10⟩]
    exact hR x ⟨hx0, hx10⟩
  obtain ⟨ρ, hρ, hbound⟩ := isCompact_Icc.exists_forall_le' hc hp
  apply memLp_on_interval_of_reserve_floor subset_rfl hρ _ i
  intro x hx
  simpa only [extendFrom_extends continuousOn_interactionReserve x hx] using
    hbound x ⟨hx.1.le, hx.2.le⟩

end DeGregorio.Stability.Nonlocal.Canonical
