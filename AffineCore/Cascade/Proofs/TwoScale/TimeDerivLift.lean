/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.TwoScale
import AffineCore.Skeleton.Proofs.TwoScale.MaterialDerivLift

/-!
# Lemma 2.3, part X0: the time derivative at a fixed point

The time derivative of a lift at a fixed point `x`, along flow maps with `M' = D M` and
`(M⁻¹)' = -M⁻¹ D`, written in natural coordinates as `X0At`: `∂_T Φ` minus the pulled back strain
`M⁻¹ D M` acting on the envelope variable `a`, both through the phase (`N p_k ∂_S Φ`) and through
the envelope (`∂_{A k} Φ`). The proof reuses the time chain rule of part I1.
-/

public section

namespace AffineCore.TwoScale

open BoussinesqBlowup

/-- Lemma 2.3 (X0). With `M, M⁻¹` inverse to each other on the convex interval `I`, `tr D = 0`,
`M' = D M`, `(M⁻¹)' = -M⁻¹ D` and `Φ` of class `C^1` near the natural point, the lift of `Φ` at the
fixed point `x` has time derivative `X0At N M M⁻¹ D p Φ` at the natural point. -/
theorem TimeDerivLiftStatement.proof : TimeDerivLiftStatement := by
  intro I M Minv D p N U Φ t x _ ht hinv _ _ hMinv hU hz hΦ
  refine (TwoScale.MaterialDerivLiftStatement.hasDerivWithinAt_natural I Minv (-(Minv t ∘L D)) p N
      U Φ t x hMinv hU
    hz hΦ).congr_deriv ?_
  have hMM : M t (Minv t x) = x := by
    have h := congrArg (fun L : Mat2 ↦ L x) (hinv t ht).2
    simpa using h
  have hE : ∀ k : Fin 2,
      (Minv t (D (M t (e 0)))) k * (Minv t x) 0 + (Minv t (D (M t (e 1)))) k * (Minv t x) 1
        = (Minv t (D x)) k := by
    intro k
    have h := Mat2.apply_coord (Minv t ∘L D ∘L M t) (Minv t x) k
    simp only [Mat2.entry, ContinuousLinearMap.coe_comp, Function.comp_apply, hMM] at h
    rw [h]
  unfold X0At
  simp only [Fin.sum_univ_two, neg_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    inner_neg_right, PiLp.neg_apply, inner_coord]
  rw [← hE 0, ← hE 1]
  ring

end AffineCore.TwoScale
