/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Linear

public import AffineCore.Skeleton.Statement.StageAnalysis.Comparison
import AffineCore.Framework.ODE.Propagator
import AffineCore.Framework.ODE.Mat2Mathlib

/-!
# Lemma 4.4 (c)

We prove `FlowMapNormBoundStatement`: in the setting of Lemma 4.4, a flow map `M` of a strain `D`
whose covector `ζ` has length in `[ζ_lo, ζ_hi]` satisfies
`‖M(t₁)‖ ≤ ζ_hi (1 + 2 ζ_lo⁻² ∫ ‖sym D‖) + ζ_lo⁻¹`, with `sym D` the symmetric part of the strain.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace StageAnalysis

/-- Lemma 4.4 (c), the bound on a flow map by the integral of its symmetric strain. -/
theorem FlowMapNormBoundStatement.proof : FlowMapNormBoundStatement := by
  intro t₀ t₁ ζlo ζhi D M ζ p h
  obtain ⟨hfr, hlo, hp, hpair, hb⟩ := h
  obtain ⟨hle, hD, htr, hMc, hM, hM0⟩ := hfr
  have htrI : ∀ s ∈ Icc t₀ t₁, Mat2.tr (D s) = 0 := fun s hs ↦ by
    rw [Mat2.tr_eq_trace]
    exact htr s hs
  have hdet : ∀ t ∈ Icc t₀ t₁, Mat2.det (M t) ≠ 0 := fun t ht ↦ by
    rw [ODE.det_const_of_traceFree hMc hM (fun s hs ↦ htrI s (Ioo_subset_Icc_self hs)) t ht, hM0,
      Mat2.det_id]
    exact one_ne_zero
  have hζ : ∀ t ∈ Icc t₀ t₁, ζlo ≤ ‖Mat2.cotrans (M t) p‖ ∧ ‖Mat2.cotrans (M t) p‖ ≤
      ζhi := fun t ht ↦ by
    rw [← Mat2.eq_cotrans_of_transpose_apply (M t) (hdet t ht) (ζ t) p (hpair t ht)]
    exact hb t ht
  obtain ⟨-, -, -, hbd⟩ :=
    ODE.triangular_propagator_of_hasDerivAt hlo hD htrI hMc hM hM0 hp hζ t₁ (right_mem_Icc.2 hle)
  exact hbd

end StageAnalysis
end AffineCore
