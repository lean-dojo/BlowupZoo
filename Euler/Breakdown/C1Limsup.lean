/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Breakdown.C1Breakdown
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Infinite upper limits at the maximal time

The limit `t ↑ T*` in Theorem 1.1 is taken along `endpointFilter`, the pullback of the
left neighborhood filter `𝓝[<] T*` to the time type `[0, T*)`. This filter equals
`atTop`, so its meaning does not depend on a sampling sequence. Unboundedness near `T*`
from `Euler.Breakdown.C1Breakdown` then gives
`limsup_{t ↑ T*} sup |∇u(t)| = ∞`, and the same for the C¹ norm.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev.FiniteLifespan

open Set Filter EulerLpTranslation EulerLpTranslation.SmoothL2Field
open scoped Topology ENNReal

variable {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)

/-- The filter of times `t ↑ T*` on the maximal time interval. -/
def endpointFilter : Filter L.Time :=
  Filter.comap (fun t : L.Time ↦ (t : ℝ)) (𝓝[<] L.duration)

/-- Approaching `T*` from the left is the same as going to the top of `[0, T*)`. -/
theorem endpointFilter_eq_atTop : L.endpointFilter = (atTop : Filter L.Time) :=
  comap_coe_nhdsLT_of_Ioo_subset (fun _ ht ↦ ht.2)
    (fun _ ↦ ⟨0, L.duration_pos, fun _ ht ↦ ⟨ht.1.le, ht.2⟩⟩)

/-- The inclusion `[0, T*) → ℝ` pushes `atTop` forward to `𝓝[<] T*`. -/
theorem map_time_atTop :
    Filter.map (fun t : L.Time ↦ (t : ℝ)) atTop = 𝓝[<] L.duration :=
  map_coe_atTop_of_Ioo_subset (fun _ ht ↦ ht.2)
    (fun _ _ ↦ ⟨0, L.duration_pos, fun _ ht ↦ ⟨ht.1.le, ht.2⟩⟩)

/-- If `f` exceeds every bound after every time below `T*`, then
`limsup_{t ↑ T*} f(t) = ∞` in `ℝ≥0∞`. -/
private theorem ofReal_limsup_eq_top_of_unbounded (f : L.Time → ℝ)
    (hf : ∀ τ : ℝ, τ < L.duration → ∀ K : ℝ, ∃ t : L.Time, τ < t ∧ K < f t) :
    Filter.limsup (fun t ↦ ENNReal.ofReal (f t)) L.endpointFilter = ⊤ := by
  let : Nonempty L.Time := ⟨L.initialTime⟩
  rw [L.endpointFilter_eq_atTop]
  apply top_unique
  apply (Filter.le_limsup_iff).2
  intro b hb
  apply frequently_atTop.mpr
  intro s
  obtain ⟨t, ht, hft⟩ := hf s s.property.2 b.toReal
  exact ⟨t, ht.le, (ENNReal.lt_ofReal_iff_toReal_lt (ne_of_lt hb)).mpr hft⟩

/-- `limsup_{t ↑ T*} sup_x ‖∇u(x,t)‖ = ∞`. -/
theorem maximalGradientNorm_limsup :
    Filter.limsup (fun t : L.Time ↦ ENNReal.ofReal (L.maximalGradientNorm t))
      L.endpointFilter = ⊤ :=
  L.ofReal_limsup_eq_top_of_unbounded L.maximalGradientNorm
    (fun τ hτ K ↦ L.maximalGradientNorm_unbounded_near_endpoint τ K hτ)

/-- `limsup_{t ↑ T*} (sup_x |u(x,t)| + sup_x ‖∇u(x,t)‖) = ∞`. -/
theorem maximalC1Norm_limsup :
    Filter.limsup (fun t : L.Time ↦ ENNReal.ofReal (L.maximalC1Norm t))
      L.endpointFilter = ⊤ :=
  L.ofReal_limsup_eq_top_of_unbounded L.maximalC1Norm
    (fun τ hτ K ↦ L.maximalC1Norm_unbounded_near_endpoint τ K hτ)

end EulerOrdinarySobolev.FiniteLifespan
