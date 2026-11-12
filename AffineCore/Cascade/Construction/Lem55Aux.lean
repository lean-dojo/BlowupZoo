/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Levels
import AffineCore.Cascade.Construction.Lem56CDivAux

/-!
# A product rule for separated functions

`dd_sep3` differentiates a product `c(t) P(s) g(a)` of functions of the three variables of `P3`
along a direction `v`. It computes the derivatives of the level zero shape in Lemma 5.5.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.SeparatedProductDeriv

open AffineCore.CascadeClasses

/-- The derivative of `c(t) P(s) g(a)` along `v` is `v_t c' P g + c (v_s P') g + c P (∂_(v_a) g)`.
-/
theorem dd_sep3 {c P : ℝ → ℝ} {g : R2 → ℝ} {x : P3} (hc : DifferentiableAt ℝ c x.1)
    (hP : DifferentiableAt ℝ P x.2.1) (hg : DifferentiableAt ℝ g x.2.2) (v : P3) :
    dd v (fun y ↦ c y.1 * P y.2.1 * g y.2.2) x
      = v.1 * deriv c x.1 * P x.2.1 * g x.2.2 + c x.1 * (v.2.1 * deriv P x.2.1) * g x.2.2
        + c x.1 * P x.2.1 * ddA v.2.2 g x.2.2 := by
  have hct : DifferentiableAt ℝ (tlift c) x := hc.comp x differentiableAt_fst
  have hPs : DifferentiableAt ℝ (slift P) x := hP.comp x differentiableAt_snd.fst
  have hga : DifferentiableAt ℝ (alift g) x := hg.comp x differentiableAt_snd.snd
  have hcp : DifferentiableAt ℝ (fun y ↦ tlift c y * slift P y) x := hct.mul hPs
  rw [show (fun y : P3 ↦ c y.1 * P y.2.1 * g y.2.2) = fun y ↦ (tlift c y * slift P y) * alift g y
    from rfl, SourceMeans.lem_5_6_C_dd_mul hcp hga, SourceMeans.lem_5_6_C_dd_mul hct hPs,
      dd_tlift hc, dd_slift hP, dd_alift hg]
  simp only [tlift, slift, alift]
  ring

end AffineCore.Construction.Cascade.SeparatedProductDeriv
