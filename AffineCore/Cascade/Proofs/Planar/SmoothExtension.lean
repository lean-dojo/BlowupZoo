/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod

public import AffineCore.Design.Statement.Planar
import AffineCore.Cascade.Framework.Planar.SlabCalculus

/-!
# Lemma 3.4: extending to the closed time interval

A function that is smooth on `[0, T) × ℝ²` with every derivative bounded extends to a smooth
function on `[0, T] × ℝ²` with the same bounds on each derivative, and the extension keeps oddness,
evenness and vanishing outside a closed set at time `T`. Two continuous extensions agree
(`SmoothExtensionStatement.proof`). Theorem 7.2 (c) uses it to extend the forces to `[0, T*]`.
-/

public section

noncomputable section
open Set Filter Topology BoussinesqBlowup
open scoped ContDiff NNReal

namespace AffineCore

namespace Planar

open Slab in
/-- Lemma 3.4. For `T > 0` and `g` smooth on `[0, T) × ℝ²` with each derivative `D^k g` bounded,
there is `gbar` smooth on `[0, T] × ℝ²` that equals `g` on `[0, T)`, satisfies every bound
`‖D^k g‖ ≤ M` on the closed interval, is odd or even at time `T` when `g` is, and vanishes off a
closed set `F` at time `T` when `g` does. Any two continuous extensions of `g` to `[0, T] × ℝ²`
coincide. -/
theorem SmoothExtensionStatement.proof : SmoothExtensionStatement := by
  intro T g hT hg hb
  obtain ⟨Q, hQ, hQS, hlim⟩ := taylor_extension hT hg hb
  have hcl : Icc 0 T ×ˢ (univ : Set R2) ⊆ closure (Ico 0 T ×ˢ univ) := by
    rw [closure_prod_eq, closure_Ico hT.ne, closure_univ]
  have hsub : Ico 0 T ×ˢ (univ : Set R2) ⊆ Icc 0 T ×ˢ univ :=
    prod_mono Ico_subset_Icc_self subset_rfl
  have hTmem : ∀ x : R2, ((T, x) : ℝ × R2) ∈ Icc 0 T ×ˢ (univ : Set R2) := fun x ↦
    ⟨⟨hT.le, le_rfl⟩, mem_univ x⟩
  refine ⟨⟨fun z ↦ (Q z 0).curry0, hQ.contDiffOn, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    change (Q z 0).curry0 = g z
    rw [hQS z hz 0]
    rfl
  · intro k M hM z hz
    have : (𝓝[Ico 0 T ×ˢ (univ : Set R2)] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hcl hz)
    rw [← hQ.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast le_top)
      ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hz]
    exact le_of_tendsto (hlim z hz k).norm (eventually_mem_nhdsWithin.mono hM)
  · intro hodd x
    have hc : ContinuousOn (fun z : ℝ × R2 ↦ (Q (z.fst, -x) 0).curry0 + (Q (z.fst, x) 0).curry0)
        (Icc 0 T ×ˢ univ) :=
      ((hQ.contDiffOn.continuousOn.comp (continuous_fst.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨And.left hz, mem_univ _⟩).add
        (hQ.contDiffOn.continuousOn.comp (continuous_fst.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨hz.left, mem_univ _⟩))
    have h0 := eqOn_zero_of_closure hc hsub hcl (fun z hz ↦ by
      simp only [ContinuousMultilinearMap.curry0_apply]
      rw [hQS (z.fst, -x) ⟨hz.left, mem_univ _⟩ 0, hQS (z.fst, x) ⟨hz.left, mem_univ _⟩ 0,
        iteratedFDerivWithin_zero_apply, iteratedFDerivWithin_zero_apply, hodd z.fst hz.left x,
        neg_add_cancel]) (T, x) (hTmem x)
    exact eq_neg_of_add_eq_zero_left h0
  · intro heven x
    have hc : ContinuousOn (fun z : ℝ × R2 ↦ (Q (z.fst, -x) 0).curry0 - (Q (z.fst, x) 0).curry0)
        (Icc 0 T ×ˢ univ) :=
      ((hQ.contDiffOn.continuousOn.comp (continuous_fst.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨And.left hz, mem_univ _⟩).sub
        (hQ.contDiffOn.continuousOn.comp (continuous_fst.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨hz.left, mem_univ _⟩))
    have h0 := eqOn_zero_of_closure hc hsub hcl (fun z hz ↦ by
      simp only [ContinuousMultilinearMap.curry0_apply]
      rw [hQS (z.fst, -x) ⟨hz.left, mem_univ _⟩ 0, hQS (z.fst, x) ⟨hz.left, mem_univ _⟩ 0,
        iteratedFDerivWithin_zero_apply, iteratedFDerivWithin_zero_apply, heven z.fst hz.left x,
        sub_self]) (T, x) (hTmem x)
    exact sub_eq_zero.mp h0
  · intro F _ hF x hx
    have hc : ContinuousOn (fun z : ℝ × R2 ↦ (Q (z.fst, x) 0).curry0) (Icc 0 T ×ˢ univ) :=
      hQ.contDiffOn.continuousOn.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hz.left, mem_univ _⟩
    exact eqOn_zero_of_closure hc hsub hcl (fun z hz ↦ by
      simp only [ContinuousMultilinearMap.curry0_apply]
      rw [hQS (z.fst, x) ⟨hz.left, mem_univ _⟩ 0, iteratedFDerivWithin_zero_apply]
      exact hF z.fst hz.left x hx) (T, x) (hTmem x)
  · intro g₁ g₂ h₁ h₂ e₁ e₂
    exact Set.EqOn.of_subset_closure (fun z hz ↦ (e₁ z hz).trans (e₂ z hz).symm) h₁ h₂ hsub hcl

end Planar

end AffineCore
