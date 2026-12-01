/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.CascIIIAssemblyAux

/-!
# Part (iii) at one stage

`casc_iii_final` turns bounds on the space-time norms of the temperature force and of the vorticity
residual by their three rows, and the bound `CRc` of the operator `Rc` that produces the velocity
force, into part (iii) of the cascade lemma at stage `m`.
-/

public section

noncomputable section
open Real Set
open scoped ENNReal

namespace AffineCore.Construction.Cascade.CascIIIFinalAux

open AffineCore AffineCore.Cascade AffineCore.Construction.Cascade.CascIIIAssemblyAux

/-- Part (iii) of the cascade lemma at stage `m`, from the row bounds of the temperature force and
the vorticity residual at every order `kk ≤ k_m`, the bound `CRc` of `Rc` and the master bound
`3 (1 + CRc kk) Kk kk ≤ N_m^(7/10)`. -/
theorem casc_iii_final (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) (Sc : AffineCore.CascadeClasses.Scales)
    (hN : Sc.N = N P N1 m) {Kk CRc : ℕ → ℝ} (hK : ∀ kk, kk ≤ k m → 1 ≤ Kk kk)
    (hC : ∀ kk, 0 ≤ CRc kk)
    (hH0 : ∀ kk, kk ≤ k m → 3 * (1 + CRc kk) * Kk kk ≤ Sc.N ^ ((7 : ℝ) / 10))
    (hθ : ∀ kk, kk ≤ k m → Planar.cnormST (Ico 0 S.Tstar) kk (layerFTheta P N1 k S m L Y)
      ≤ ENNReal.ofReal (Kk kk * Sc.N ^ (-(29 : ℝ) / 5) + Kk kk * Sc.N ^ (-(31 : ℝ) / 20)
          + Sc.N ^ (-(53 : ℝ) / 10)))
    (hE : ∀ kk, kk ≤ k m → Planar.cnormST (Ico 0 S.Tstar) kk (layerE P N1 k S m L Y)
      ≤ ENNReal.ofReal (Kk kk * Sc.N ^ (-(24 : ℝ) / 5) + Kk kk * Sc.N ^ (-(31 : ℝ) / 20)
          + Sc.N ^ (-(53 : ℝ) / 10)))
    (hRc : ∀ kk, kk ≤ k m → ∀ j : Fin 2,
      Planar.cnormST (Ico 0 S.Tstar) kk (fun t x ↦ layerFu P N1 k S m L Y t x j)
        ≤ ENNReal.ofReal (CRc kk) * Planar.cnormST (Ico 0 S.Tstar) kk (layerE P N1 k S m L Y)) :
    CascadeLemmaIii P N1 k S m L Y := by
  intro kk hkk j
  have hNpos := Sc.N_pos
  set a : ℝ := Kk kk * Sc.N ^ (-(29 : ℝ) / 5) + Kk kk * Sc.N ^ (-(31 : ℝ) / 20)
    + Sc.N ^ (-(53 : ℝ) / 10) with ha
  set b : ℝ := Kk kk * Sc.N ^ (-(24 : ℝ) / 5) + Kk kk * Sc.N ^ (-(31 : ℝ) / 20)
    + Sc.N ^ (-(53 : ℝ) / 10) with hb
  have hK0 : 0 ≤ Kk kk := zero_le_one.trans (hK kk hkk)
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hC0 := hC kk
  have hu : Planar.cnormST (Ico 0 S.Tstar) kk (fun t x ↦ layerFu P N1 k S m L Y t x j)
      ≤ ENNReal.ofReal (CRc kk * b) := by
    refine (hRc kk hkk j).trans ?_
    rw [ENNReal.ofReal_mul hC0]
    exact mul_le_mul_of_nonneg_left (hE kk hkk) bot_le
  have hsum : Planar.cnormST (Ico 0 S.Tstar) kk (layerFTheta P N1 k S m L Y)
      + Planar.cnormST (Ico 0 S.Tstar) kk (fun t x ↦ layerFu P N1 k S m L Y t x j)
        ≤ ENNReal.ofReal (a + CRc kk * b) := by
    rw [ENNReal.ofReal_add ha0 (mul_nonneg hC0 hb0)]
    exact add_le_add (hθ kk hkk) hu
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← hN]
  exact casc_iii_assembly' Sc (hK kk hkk) hC0 (le_of_eq ha) (le_of_eq hb) le_rfl le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl (hH0 kk hkk)

end AffineCore.Construction.Cascade.CascIIIFinalAux
