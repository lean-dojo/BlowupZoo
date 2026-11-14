/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Uniqueness
import BoussinesqBlowup.Uniqueness.LipschitzSolutions
import BoussinesqBlowup.Lit.PotentialTheory

/-!
# Theorem 7.5: uniqueness in the class `InXClass`

A classical solution with smooth forces, in the Lipschitz class up to every `T' < T` and with
temperature, vorticity and forces vanishing outside a fixed ball, is the only solution of the weak
formulation `SolvesX` in `InXClass` on every `[0, τ]` with `τ < T`
(`XClassUniquenessStatement.proof`). The proof puts the competitor in the Lipschitz class
(`XClassSubLipschitzClass`) and applies the uniqueness theorem of the Boussinesq library for that
class with buoyancy constant `1` (`BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz`).
That theorem tests the weak form against rotated gradients to get an energy estimate for the
differences without the pressure, and closes it with Gronwall's inequality.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

namespace XClassUniquenessStatement

/-- A velocity force whose components are smooth forces on `[0, T)` is continuous on `[0, τ] × ℝ²`
for `τ < T`. -/
private theorem fuContinuousOn {T τ : ℝ} (hτT : τ < T) {fu : ℝ → R2 → R2}
    (hSFu : ∀ i : Fin 2, SmoothForce T (fun z : ℝ × R2 ↦ (fu z.1 z.2) i)) :
    ContinuousOn (fun z : ℝ × R2 ↦ fu z.1 z.2) (Icc 0 τ ×ˢ univ) := by
  have hsubT : Icc 0 τ ×ˢ (univ : Set R2) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono (Icc_subset_Ico_right hτT) subset_rfl
  have h0 := (hSFu 0).smooth.continuousOn.mono hsubT
  have h1 := (hSFu 1).smooth.continuousOn.mono hsubT
  have h := (h0.smul (continuousOn_const (c := (e 0 : R2)))).add
    (h1.smul (continuousOn_const (c := (e 1 : R2))))
  refine h.congr fun z _ ↦ ?_
  change fu z.1 z.2 = fu z.1 z.2 0 • e 0 + fu z.1 z.2 1 • e 1
  ext j; fin_cases j <;> simp [e]

end XClassUniquenessStatement

open Assembly.XClassUniquenessStatement in
/-- Theorem 7.5, from `XClassSubLipschitzClass`. For a classical solution `(θ, u)` with the stated
regularity and support, any `(ϑ, v)` in `InXClass τ` solving `SolvesX` with the same forces and data
agrees with `(θ, u)` on `[0, τ]`. -/
theorem XClassUniquenessStatement.proof (hsub : XClassSubLipschitzClass) :
    XClassUniquenessStatement := by
  intro T θ p fθ u fu hCB hLip hSFθ hSFu hR τ hτ hτT ϑ v hX hS
  have hsubT : Icc 0 τ ×ˢ (univ : Set R2) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono (Icc_subset_Ico_right hτT) subset_rfl
  have hfθc : ContinuousOn (fun z : ℝ × R2 ↦ fθ z.1 z.2) (Icc 0 τ ×ˢ univ) :=
    hSFθ.smooth.continuousOn.mono hsubT
  have hfuc : ContinuousOn (fun z : ℝ × R2 ↦ fu z.1 z.2) (Icc 0 τ ×ˢ univ) :=
    fuContinuousOn hτT hSFu
  obtain ⟨hL, hϑ0, hv0⟩ := hsub τ hτ ϑ fθ v fu (θ 0) (u 0) hfuc hX hS
  have h0T : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hτ.trans hτT⟩
  have hθ0c : Continuous (θ 0) :=
    hCB.smoothθ.continuousOn.comp_continuous (Continuous.prodMk_right 0) fun x ↦ ⟨h0T, mem_univ x⟩
  have hu0c : Continuous (u 0) :=
    hCB.smoothu.continuousOn.comp_continuous (Continuous.prodMk_right 0) fun x ↦ ⟨h0T, mem_univ x⟩
  obtain ⟨R, hRsupp⟩ := hR
  have hsupp : ∀ t ∈ Icc 0 τ, ∀ x : R2, R < ‖x‖ → fθ t x = 0 ∧ fu t x = 0 :=
    fun t ht x hx ↦ ⟨(hRsupp t ⟨ht.1, ht.2.trans_lt hτT⟩ x hx).2.2.1,
      (hRsupp t ⟨ht.1, ht.2.trans_lt hτT⟩ x hx).2.2.2⟩
  exact SolutionConstruction.uniqueness_lipschitz 1 τ hτ θ ϑ u v fθ fu hfuc
    (hLip τ hτT hτ) hL (hϑ0 hθ0c) (hv0 hu0c)

end Assembly

end AffineCore
