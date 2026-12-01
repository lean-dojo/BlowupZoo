/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Divergence of negative powers of the remaining time

Theorem 3.1(iv) gives the growth `u_θ(√(2 X_in τ), 0, 0, 1 - τ) = τ^{-A}(e₀ + O(τ^{2h}))` as
`τ ↓ 0` along a path reaching the singular point, see (3.6). The limit here turns this into
the divergence of the axial speed of the base flow as `t ↑ 1`: a positive scale tending to zero
has a divergent negative power. It is applied to `T - t`, which tends to zero through positive
values as `t` increases to `T` (LeanPDE's `tendsto_const_sub_nhdsLT_nhdsGT`).

## Main results

* `negative_power_tendsto_atTop`: if `q → 0⁺` and `A > 0`, then `q ^ (-A) → ∞`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace NavierStokes.BlowupImplication

/-- A positive scale tending to zero has a divergent negative real power. -/
theorem negative_power_tendsto_atTop {ι : Type*} {l : Filter ι}
    {q : ι → ℝ} {A : ℝ} (hA : 0 < A)
    (hq : Tendsto q l (𝓝[>] (0 : ℝ))) :
    Tendsto (fun t ↦ q t ^ (-A)) l atTop := by
  have h := (tendsto_rpow_atTop hA).comp
    (tendsto_inv_nhdsGT_zero.comp hq)
  refine h.congr' ?_
  filter_upwards [hq.eventually self_mem_nhdsWithin] with t ht
  change (q t)⁻¹ ^ A = q t ^ (-A)
  rw [Real.inv_rpow (le_of_lt ht), Real.rpow_neg (le_of_lt ht)]

end NavierStokes.BlowupImplication
