/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Framework.Periodic
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Reindexing the force rows for part (iii)

With `J = 2k + 8`, the force rows of Lemma 5.5 sum the means over `1 ≤ n ≤ J` and the high levels
over `J < g ≤ 2J + 4`, which is `2k + 9 ≤ g < 4k + 21` (`casc_iii_prep_theta_massage`). The rows
vanish before planting when the ramp source and the sources do (`casc_iii_prep_theta_vanish`,
`casc_iii_prep_omega_vanish`).
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.Cascade.CascIIIPrepAux

open AffineCore AffineCore.Cascade

/-- The temperature force row written with the index ranges `1 ≤ n < 2k + 9` for the means and
`2k + 9 ≤ g < 4k + 21` for the high levels. -/
theorem casc_iii_prep_theta_massage (k : ℕ → ℕ) (m : ℕ) (L : LayerCoeffs) (Y : ℕ → LevelPair) :
    (fun z : CascadeClasses.P3 ↦ SthetaRamp L Y z
        + (∑ n ∈ Finset.Icc 1 (J k m),
            CascadeClasses.smean (Stheta L (truncLv Y (J k m + 1)) n) z)
        + ∑ g ∈ Finset.Ioc (J k m) (2 * J k m + 4), Stheta L (truncLv Y (J k m + 1)) g z)
      = fun z ↦ SthetaRamp L Y z
        + (∑ n ∈ Finset.Ico 1 (2 * k m + 9),
            AffineCore.CascadeClasses.smean (Stheta L (truncLv Y (J k m + 1)) n) z)
        + ∑ n ∈ Finset.Ico (2 * k m + 9) (4 * k m + 21), Stheta L (truncLv Y (J k m + 1)) n z := by
  have h1 : Finset.Icc 1 (J k m) = Finset.Ico 1 (2 * k m + 9) := by rfl
  have h2 : Finset.Ioc (J k m) (2 * J k m + 4) = Finset.Ico (2 * k m + 9) (4 * k m + 21) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico, J]
    omega
  funext z
  rw [h1, h2]

/-- The temperature force row vanishes before planting when the ramp source and the sources of
levels below `4k + 21` lie in the class `YMem`. -/
theorem casc_iii_prep_theta_vanish {k : ℕ → ℕ} {m : ℕ} {S : SkeletonReadout} {L : LayerCoeffs}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair} {kk : ℕ} {Ar : ℝ} {amp : ℕ → ℝ}
    (htin : Sc.toFrame.tin = S.tIn m)
    (hramp : AffineCore.CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) Ar kk (SthetaRamp L Y))
    (hsrc : ∀ n ∈ Finset.Ico 1 (4 * k m + 21),
      AffineCore.CascadeClasses.YMem Sc.toFrame Sc.wt (amp n) kk
        (Stheta L (truncLv Y (J k m + 1)) n)) :
    ∀ z : CascadeClasses.P3, z.1 ≤ S.tIn m →
      SthetaRamp L Y z
        + (∑ n ∈ Finset.Icc 1 (J k m),
            CascadeClasses.smean (Stheta L (truncLv Y (J k m + 1)) n) z)
        + ∑ g ∈ Finset.Ioc (J k m) (2 * J k m + 4), Stheta L (truncLv Y (J k m + 1)) g z = 0 := by
  intro z hz
  have hz' : z.1 ≤ Sc.toFrame.tin := by rw [htin]; exact hz
  have h0 : SthetaRamp L Y z = 0 := hramp.vanish z hz'
  have hmid : ∀ n ∈ Finset.Icc 1 (J k m),
      CascadeClasses.smean (Stheta L (truncLv Y (J k m + 1)) n) z = 0 := by
    intro n hn
    have hn' : n ∈ Finset.Ico 1 (4 * k m + 21) := by
      simp only [Finset.mem_Icc, J] at hn; simp only [Finset.mem_Ico]; omega
    exact CascadeClasses.smean_eq_zero_of
      (fun σ ↦ (hsrc n hn').vanish (CascadeClasses.sAt z σ) hz')
  have htail : ∀ g ∈ Finset.Ioc (J k m) (2 * J k m + 4),
      Stheta L (truncLv Y (J k m + 1)) g z = 0 := by
    intro g hg
    have hg' : g ∈ Finset.Ico 1 (4 * k m + 21) := by
      simp only [Finset.mem_Ioc, J] at hg; simp only [Finset.mem_Ico]; omega
    exact (hsrc g hg').vanish z hz'
  rw [h0, Finset.sum_eq_zero hmid, Finset.sum_eq_zero htail, add_zero, add_zero]

/-- The vorticity force row vanishes before planting when the ramp source and the sources of levels
below `4k + 21` lie in the class `YMem`. -/
theorem casc_iii_prep_omega_vanish {k : ℕ → ℕ} {m : ℕ} {S : SkeletonReadout} {L : LayerCoeffs}
    {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair} {kk : ℕ} {Ar : ℝ} {amp : ℕ → ℝ}
    (htin : Sc.toFrame.tin = S.tIn m) (hN : L.N ≠ 0) (hσ : L.sigma ≠ 0)
    (hramp : AffineCore.CascadeClasses.YMem Sc.toFrame (fun _ ↦ 1) Ar kk (SomegaRamp L Y))
    (hsrc : ∀ n ∈ Finset.Ico 1 (4 * k m + 21),
      AffineCore.CascadeClasses.YMem Sc.toFrame Sc.wt (amp n) kk
        (Stomega L (truncLv Y (J k m + 1)) n)) :
    ∀ z : CascadeClasses.P3, z.1 ≤ S.tIn m →
      SomegaRamp L Y z
        + (∑ n ∈ Finset.Icc 1 (J k m),
            CascadeClasses.smean (Somega L (truncLv Y (J k m + 1)) n) z)
        + ∑ g ∈ Finset.Ioc (J k m) (2 * J k m + 4), Somega L (truncLv Y (J k m + 1)) g z = 0 := by
  intro z hz
  have hz' : z.1 ≤ Sc.toFrame.tin := by rw [htin]; exact hz
  have hω : ∀ n (x : CascadeClasses.P3), Stomega L (truncLv Y (J k m + 1)) n x = 0 →
      Somega L (truncLv Y (J k m + 1)) n x = 0 := by
    intro n x hx
    have hc : L.sigma / L.N ≠ 0 := div_ne_zero hσ hN
    have : L.sigma / L.N * Somega L (truncLv Y (J k m + 1)) n x = 0 := hx
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hc
    · exact h
  have h0 : SomegaRamp L Y z = 0 := hramp.vanish z hz'
  have hmid : ∀ n ∈ Finset.Icc 1 (J k m),
      CascadeClasses.smean (Somega L (truncLv Y (J k m + 1)) n) z = 0 := by
    intro n hn
    have hn' : n ∈ Finset.Ico 1 (4 * k m + 21) := by
      simp only [Finset.mem_Icc, J] at hn; simp only [Finset.mem_Ico]; omega
    exact CascadeClasses.smean_eq_zero_of
      (fun σ ↦ hω n _ ((hsrc n hn').vanish (CascadeClasses.sAt z σ) hz'))
  have htail : ∀ g ∈ Finset.Ioc (J k m) (2 * J k m + 4),
      Somega L (truncLv Y (J k m + 1)) g z = 0 := by
    intro g hg
    have hg' : g ∈ Finset.Ico 1 (4 * k m + 21) := by
      simp only [Finset.mem_Ioc, J] at hg; simp only [Finset.mem_Ico]; omega
    exact hω g z ((hsrc g hg').vanish z hz')
  rw [h0, Finset.sum_eq_zero hmid, Finset.sum_eq_zero htail, add_zero, add_zero]

end AffineCore.Construction.Cascade.CascIIIPrepAux
