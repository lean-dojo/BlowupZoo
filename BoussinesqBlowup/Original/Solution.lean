/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
import BoussinesqBlowup.Original.Num.Cert.Final01

/-!
# The planar Boussinesq blowup

The solution side of the Comparator challenge `ComparatorChallenges.BoussinesqBlowup`:
`BoussinesqBlowup.Original.boussinesq_smooth_force_blowup` states, for every buoyancy constant `κ > 0`, a classical solution
of the forced Boussinesq system with odd data and smooth compactly supported forces whose
temperature gradient blows up at a finite time `T` while the temperature stays bounded, and which
is unique in the Lipschitz class before `T`. It is read off
`BoussinesqBlowup.Num.Cert.gradientBlowup`,
the proof of `Theorem01_Statement`.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

open BoussinesqBlowup in
theorem _root_.BoussinesqBlowup.Original.boussinesq_smooth_force_blowup :
    ∀ κ : ℝ, 0 < κ →
    ∃ (T : ℝ) (_ : 0 < T) (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
      ClassicalBoussinesq κ T θ p u fu fθ ∧
      (∀ t ∈ Ico 0 T, InClassP (θ t) (u t)) ∧ (∀ t ∈ Ico 0 T, InClassP (fθ t) (fu t)) ∧
      HasCompactSupport (θ 0) ∧ HasCompactSupport (u 0) ∧
      SmoothForce T (fun z ↦ fθ z.1 z.2) ∧ (∀ i : Fin 2, SmoothForce T (fun z ↦ (fu z.1 z.2) i)) ∧
      (∃ g : ℝ → ℝ, Tendsto g (𝓝[<] T) atTop ∧ ∀ τ ∈ Ico 0 T, ∃ x, gradSize (θ τ) x ≥ g τ) ∧
      (∃ M : ℝ, ∀ τ ∈ Ico 0 T, ∀ x, |θ τ x| ≤ M) ∧
      (∀ M : ℝ, ∃ᶠ τ in 𝓝[<] T, ∃ x, |curl2 (u τ) x| ≥ M) ∧
      (∀ T' < T, 0 < T' → InLipschitzClass κ T' θ u fθ fu) ∧
      (∀ T' < T, 0 < T' → ∀ θ' u', InLipschitzClass κ T' θ' u' fθ fu →
          θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t) := by
  intro κ hκ
  obtain ⟨T, hT, S, θ, p, fθ, u, fu, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    BoussinesqBlowup.Num.Cert.gradientBlowup κ hκ
  refine ⟨T, hT, θ, p, fθ, u, fu, h1, h2, h3, h5, h6, h7, h8, ?_, h11, h12, h4, h13⟩
  exact ⟨fun τ ↦ S.A (S.stage τ) / 2, h10.atTop_div_const (by norm_num), h9⟩
