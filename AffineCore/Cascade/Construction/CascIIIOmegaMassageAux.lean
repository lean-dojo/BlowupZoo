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
# Rewriting the vorticity force row

The vorticity force row of Lemma 5.5 is rewritten for the bound of part (iii):
`Somega = (N / σ) Stomega`, the odd means vanish (Proposition 5.7 (ii)), the mean of level two is
replaced by its `s` independent form `Φ`, and the remaining means and high levels are regrouped
(`casc_iii_om_point`, `casc_iii_om_main`).
-/

public section

noncomputable section
open Real Set

namespace AffineCore.Construction.Cascade.CascIIIOmegaMassageAux

open AffineCore AffineCore.Cascade

/-- `Somega = (N / σ) Stomega` for nonzero `N` and `σ`. -/
private theorem casc_iii_om_Somega_eq (L : LayerCoeffs) (hN : L.N ≠ 0) (hσ : L.sigma ≠ 0)
    (Y : ℕ → LevelPair) (n : ℕ) (z : CascadeClasses.P3) :
    Somega L Y n z = L.N / L.sigma * Stomega L Y n z := by
  simp only [Stomega]
  field_simp

/-- The `s` mean of `Somega` is `N / σ` times that of `Stomega`. -/
private theorem casc_iii_om_smean_Somega_eq (L : LayerCoeffs) (hN : L.N ≠ 0) (hσ : L.sigma ≠ 0)
    (Y : ℕ → LevelPair) (n : ℕ) (z : CascadeClasses.P3) :
    CascadeClasses.smean (Somega L Y n) z
      = L.N / L.sigma * CascadeClasses.smean (Stomega L Y n) z := by
  have h : CascadeClasses.smean (Stomega L Y n) z
      = L.sigma / L.N * CascadeClasses.smean (Somega L Y n) z := by
    change CascadeClasses.smean (fun x ↦ L.sigma / L.N * Somega L Y n x) z = _
    exact CascadeClasses.smean_sIndep_mul (fun _ _ ↦ rfl) _ z
  rw [h]
  field_simp

/-- On the slab, the vorticity force row equals the ramp source plus `Φ` plus `N / σ` times the
means of the even levels from 4 on and the high levels, when the odd means vanish and the level two
mean equals `Φ`. -/
private theorem casc_iii_om_point {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    {m : ℕ} {L : LayerCoeffs} {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    {Φ : CascadeClasses.P3 → ℝ} (hSc : IsLayerScales P N1 S m Sc) (hN : L.N ≠ 0)
    (hσ : L.sigma ≠ 0)
    (hodd : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * J k m + 4 → Odd n →
      ∀ z ∈ Sc.toFrame.slab, CascadeClasses.smean (Stomega L (truncLv Y (J k m + 1)) n) z = 0)
    (hΦ : EqOn (fun z ↦ CascadeClasses.smean (Somega L (truncLv Y (J k m + 1)) 2) z) Φ
      Sc.toFrame.slab)
    (hplant : ∀ z : CascadeClasses.P3, z.1 ≤ S.tIn m → SomegaRamp L Y z = 0 ∧ Φ z = 0 ∧
      ∀ n, 1 ≤ n → n ≤ 2 * J k m + 4 → Stomega L (truncLv Y (J k m + 1)) n z = 0 ∧
        CascadeClasses.smean (Stomega L (truncLv Y (J k m + 1)) n) z = 0)
    (z : CascadeClasses.P3) (hz : z.1 ∈ Ico 0 S.Tstar) :
    SomegaRamp L Y z
        + (∑ n ∈ Finset.Icc 1 (J k m),
            CascadeClasses.smean (Somega L (truncLv Y (J k m + 1)) n) z)
        + ∑ g ∈ Finset.Ioc (J k m) (2 * J k m + 4), Somega L (truncLv Y (J k m + 1)) g z
      = SomegaRamp L Y z + Φ z
        + (L.N / L.sigma * ∑ n ∈ Finset.Ico 4 (2 * k m + 9),
            CascadeClasses.smean (Stomega L (truncLv Y (J k m + 1)) n) z)
        + L.N / L.sigma * ∑ n ∈ Finset.Ico (2 * k m + 9) (4 * k m + 21),
            Stomega L (truncLv Y (J k m + 1)) n z := by
  have hJ : J k m = 2 * k m + 8 := rfl
  simp only [casc_iii_om_Somega_eq L hN hσ, casc_iii_om_smean_Somega_eq L hN hσ]
  have hIcc : Finset.Icc 1 (J k m) = Finset.Ico 1 (2 * k m + 9) := by
    rw [hJ, ← Finset.Ico_add_one_right_eq_Icc]
    congr 1
  have hIoc : Finset.Ioc (J k m) (2 * J k m + 4) = Finset.Ico (2 * k m + 9) (4 * k m + 21) := by
    rw [hJ, ← Finset.Ico_add_one_add_one_eq_Ioc]
    congr 1; ring
  rw [hIcc, hIoc, ← Finset.mul_sum, ← Finset.mul_sum]
  by_cases ht : z.1 ≤ S.tIn m
  · obtain ⟨_, hΦ0, hrows⟩ := hplant z ht
    have h1 : ∀ n ∈ Finset.Ico 1 (2 * k m + 9),
        CascadeClasses.smean (Stomega L (truncLv Y (J k m + 1)) n) z = 0 := fun n hn ↦ by
      have := Finset.mem_Ico.1 hn
      exact (hrows n this.1 (by rw [hJ]; omega)).2
    have h2 : ∀ n ∈ Finset.Ico (2 * k m + 9) (4 * k m + 21),
        Stomega L (truncLv Y (J k m + 1)) n z = 0 := fun n hn ↦ by
      have := Finset.mem_Ico.1 hn
      exact (hrows n (by omega) (by rw [hJ]; omega)).1
    have h3 : ∀ n ∈ Finset.Ico 4 (2 * k m + 9),
        CascadeClasses.smean (Stomega L (truncLv Y (J k m + 1)) n) z = 0 := fun n hn ↦ by
      have := Finset.mem_Ico.1 hn
      exact (hrows n (by omega) (by rw [hJ]; omega)).2
    rw [Finset.sum_eq_zero h1, Finset.sum_eq_zero h2, Finset.sum_eq_zero h3, hΦ0]
    ring
  · push Not at ht
    have htin : Sc.toFrame.tin = S.tIn m := hSc.1.2.1
    have hzs : z ∈ Sc.toFrame.slab := by
      refine ⟨?_, ?_⟩
      · have h0 : Sc.toFrame.t0 < Sc.toFrame.tin := Sc.toFrame.t0_lt_tin
        rw [htin] at h0
        exact h0.trans ht
      · rw [show Sc.toFrame.Tstar = S.Tstar from hSc.1.2.2.1]; exact hz.2
    have hsplit := Finset.sum_Ico_consecutive
      (fun n ↦ CascadeClasses.smean (Stomega L (truncLv Y (J k m + 1)) n) z)
      (show 1 ≤ 4 by norm_num) (show 4 ≤ 2 * k m + 9 by omega)
    rw [← hsplit]
    have h123 : ∑ n ∈ Finset.Ico 1 4, CascadeClasses.smean (Stomega L (truncLv Y (J k m + 1)) n) z
        = CascadeClasses.smean (Stomega L (truncLv Y (J k m + 1)) 2) z := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hodd 1 le_rfl (by omega) (by decide) z hzs,
        hodd 3 (by norm_num) (by omega) (by decide) z hzs]
      ring
    have h2 : L.N / L.sigma * CascadeClasses.smean (Stomega L (truncLv Y (J k m + 1)) 2) z
        = Φ z := by
      rw [← casc_iii_om_smean_Somega_eq L hN hσ]
      exact hΦ hzs
    rw [h123, mul_add, h2]
    ring

/-- The same rewriting for the lifts, at every point of space and time before `T*`. -/
theorem casc_iii_om_main {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {L : LayerCoeffs} {Sc : CascadeClasses.Scales} {Y : ℕ → LevelPair}
    {Φ : CascadeClasses.P3 → ℝ} (Nn : ℝ) (ζ : ℝ → BoussinesqBlowup.R2) (Mi : ℝ → Mat2)
    (hSc : IsLayerScales P N1 S m Sc) (hN : L.N ≠ 0) (hσ : L.sigma ≠ 0)
    (hodd : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * J k m + 4 → Odd n →
      ∀ z ∈ Sc.toFrame.slab, CascadeClasses.smean (Stomega L (truncLv Y (J k m + 1)) n) z = 0)
    (hΦ : EqOn (fun z ↦ CascadeClasses.smean (Somega L (truncLv Y (J k m + 1)) 2) z) Φ
      Sc.toFrame.slab)
    (hplant : ∀ z : CascadeClasses.P3, z.1 ≤ S.tIn m → SomegaRamp L Y z = 0 ∧ Φ z = 0 ∧
      ∀ n, 1 ≤ n → n ≤ 2 * J k m + 4 → Stomega L (truncLv Y (J k m + 1)) n z = 0 ∧
        CascadeClasses.smean (Stomega L (truncLv Y (J k m + 1)) n) z = 0) :
    ∀ t ∈ Ico 0 S.Tstar, ∀ x : BoussinesqBlowup.R2,
      CascadeClasses.natural Nn ζ Mi (fun z ↦ SomegaRamp L Y z
          + (∑ n ∈ Finset.Icc 1 (J k m),
              CascadeClasses.smean (Somega L (truncLv Y (J k m + 1)) n) z)
          + ∑ g ∈ Finset.Ioc (J k m) (2 * J k m + 4), Somega L (truncLv Y (J k m + 1)) g z) (t, x)
      = CascadeClasses.natural Nn ζ Mi (fun z ↦ SomegaRamp L Y z + Φ z
          + (L.N / L.sigma * ∑ n ∈ Finset.Ico 4 (2 * k m + 9),
              CascadeClasses.smean (Stomega L (truncLv Y (J k m + 1)) n) z)
          + L.N / L.sigma * ∑ n ∈ Finset.Ico (2 * k m + 9) (4 * k m + 21),
              Stomega L (truncLv Y (J k m + 1)) n z) (t, x) :=
  fun _ ht _ ↦ casc_iii_om_point hSc hN hσ hodd hΦ hplant _ ht

end AffineCore.Construction.Cascade.CascIIIOmegaMassageAux
